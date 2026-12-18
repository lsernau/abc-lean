import Lib.Automorphic.FormRing.Generation
import Lib.Automorphic.Degree.HeckeContraction
import Lib.Automorphic.Degree.ParameterEquation
import Lib.Automorphic.Tower.Ring
import Lib.CommAlg.IntegralExtension.Basic
import Lib.CommAlg.IntegralExtension.Conjugate
import Lib.Hermitian.Adele.Correspondence
import Lib.Hermitian.Model.Image

/-!
# The ring of forms over the coordinates of a model

This file compares the ring `D.formRing k` of cusp forms over `ℚ̄` of all levels and constants, on a
hermitian symmetric domain, with its subring `ℚ̄[θ]`. Here `θ` are the coordinates of the *lowest
model* `P`, a projective embedding of the quotient by the principal congruence subgroup of level `M`
by forms of weight `k` (`Model.IsPrincipal`). It is covered by affine charts `θ₀ ≠ 0`
(`Model.WronskianChart`). On a chart the forms of level `M` are polynomials in the `θ_i` and
`1 / θ₀` (`IsHomogeneous.pow_mul_mem_adjoin`), and all forms are integral over these
(`IsHomogeneous.isIntegral_pow_mul`). All forms are integral over the Hecke translates of `θ`
(`isIntegral_adjoin_smul_coord`). These facts hold over `ℂ`: the first as `θ₀` is a boundary form
(`IsBoundaryForm`), the others as a form that is bounded by a power of other forms is integral over
them. The coefficients descend because all values on the rational orbit of the base point are
algebraic. These facts are the input of the Galois theory in `Lib.Automorphic.Tower.Galois` and
`Lib.Automorphic.Tower.Conjugation`.

Reference: Milne, Canonical models of (mixed) Shimura varieties and automorphic vector bundles,
1990, III 7.2; cf. Baily, Borel 1966.
-/

open Asymptotics Filter Matrix
open MvPolynomial hiding IsHomogeneous

noncomputable section

namespace HermitianDatum

open CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {P : D.Model} {k i j M N : ℕ} {F G : D.formRing k}
  {x : D.adelicClosure} {z z' : D.domain × ℂˣ}

/-- A rational automorphism that is congruent to `1` modulo `3` and fixes a point of the domain is
the identity. -/
theorem eq_one_of_ratAct_eq {g : D.rationalGroup}
    (level : D.toAdelicClosure g ∈ D.adelicClosure.level 3) {y : D.domain}
    (fixes : g.1 • y.1 = y) : g = 1 := by
  obtain ⟨γ, hγ, rfl⟩ := exists_autToRational_eq level
  have one : γ = 1 := eq_one_of_act_eq le_rfl hγ y.2 ((toRat_smul γ.1 _).symm.trans fixes)
  rw [one, map_one]

/-! ### Models of principal level -/

/-- A principal model: a projective embedding of the quotient by the principal congruence subgroup
of level `N`, whose coordinates are cusp forms of weight `k` defined over `ℚ̄`. As in
`Model.IsAutomorphic`, the coordinates span the cusp forms of weight `k`, and Wronskian charts
cover the quotient. -/
class Model.IsPrincipal (Q : D.Model) (k N : outParam ℕ) : Prop extends Q.IsAutomorphic k where
  /-- The level is divisible by `3`, so that the group acts freely on the domain. -/
  three_dvd : 3 ∣ N
  level_pos : 0 < N
  /-- The group of the model is the principal congruence subgroup of level `N`. -/
  group_eq : Q.Γ = D.congruenceSubgroup N
  /-- Every rational translate of every coordinate has an algebraic value at the base point. -/
  isAlgebraic : ∀ i (g : D.rationalGroup),
    IsAlgebraic ℚ (D.slash k (g.1.1.map (↑)) (Q.θ · i) D.base)

/-- The standing hypotheses of the Galois theory of the ring of forms: the datum is faithful, it has
a principal model of weight `k` at every level that is divisible by `3`, and its Hecke maps detect
levels (`DetectsLevel`). -/
class HasPrincipalModels (D : HermitianDatum n) (k : ℕ) : Prop where
  /-- No nonzero rational element of the Lie algebra acts trivially on the domain. -/
  isFaithful : D.IsFaithful
  /-- Every positive multiple of `3` is the level of a principal model of weight `k`. -/
  exists_isPrincipal : ∀ {N}, 3 ∣ N → 0 < N → ∃ Q : D.Model, Q.IsPrincipal k N
  /-- Commutators with the Hecke maps of some denominator `N` improve congruences by any given
  factor `p > 0`. -/
  exists_detectsLevel : ∀ p > 0, ∃ N, D.DetectsLevel p N

/-! ### The coordinates of a principal model -/

/-- The group of a principal model of level `M` lies in the adelic Hecke group of level `M`. -/
theorem Model.IsPrincipal.toAdelicClosure_mem_level (hP : P.IsPrincipal k M) {γ}
    (hγ : γ ∈ P.Γ) : D.toAdelicClosure (autToRational γ) ∈ D.adelicClosure.level M :=
  toRat_toAdelic_mem_congruenceSubgroup_iff.2 (hP.group_eq.le hγ)

variable [hP : P.IsPrincipal k M]

variable (P) in
/-- The coordinate `θ_i` of a principal model of weight `k`, as the element `θ_i X` of degree one of
the ring of forms. -/
def Model.coord (i : P.κ) : D.formRing k :=
  ⟨.monomial 1 ⟨_, restrict_mem_holomorphic.2 (P.isHolomorphic i)⟩,
    have ⟨_, _, bounded⟩ := hP.mem_boundedForms i
    monomial_mem_congruenceForms (monomial_mem_smoothPolys hP.level_pos
      ⟨_, by simpa only [mul_one, ← hP.group_eq] using hP.mem_automorphicForms i, rfl⟩)
      (bounded.imp fun _ le y => by simpa only [mul_one] using! le y y.2)
      fun g => by simpa only [IsRealAut.slashHom_apply g.2, mul_one] using! hP.isAlgebraic i g⟩

namespace CongruenceTower

theorem hasValues_coord (i : P.κ) : HasValues (P.coord i) 1 (P.θ · i) := evalAtCone_monomial

/-- The value of the `i`-th coordinate at the point `(y, s)` of the cone is `s θ_i(y)`. -/
theorem evalForm_coord (z : D.domain × ℂˣ) (i : P.κ) :
    evalForm z (P.coord i) = z.2 * P.θ z.1 i := by
  simpa using hasValues_coord i z

/-- The values of the coordinates at the point `(y, s)` of the cone are proportional to `θ(y)`. -/
theorem proportional_evalForm_coord (z : D.domain × ℂˣ) :
    Proportional (P.θ z.1) (evalForm z ∘ P.coord) :=
  ⟨_, z.2.ne_zero, funext (evalForm_coord z)⟩

/-- The coordinates of a principal model of level `M` are forms of level `M`. -/
theorem hasLevel_coord (i : P.κ) : HasLevel M (P.coord i) :=
  (hasLevel_iff hP.level_pos).2 fun _ hγ => Subtype.ext <| heckeHom_monomial_eq_self
    ⟨_, by simpa only [mul_one, ← hP.group_eq] using hP.mem_automorphicForms i, rfl⟩ hγ

/-- If the rational automorphism `g` is inverse to the adelic Hecke map `x` modulo the level `M`,
then `x` acts on the coordinates as `g⁻¹`. -/
theorem inv_smul_coord_eq {g : D.rationalGroup}
    (close : D.toAdelicClosure g * x ∈ D.adelicClosure.level M) (i : P.κ) :
    g⁻¹ • P.coord i = x • P.coord i := by
  have fixed : (D.toAdelicClosure g * x) • P.coord i = P.coord i := hasLevel_coord i _ close
  simpa [mul_smul, inv_smul_eq_iff] using! fixed.symm

/-- **Adelic translates of the coordinates are rational translates.** Let the rational automorphism
`g` be inverse to the adelic Hecke map `x` modulo the level `M`. The values of `x • θ` at a point
`(y, s)` of the cone are proportional to `θ(g y)`. -/
theorem proportional_evalForm_smul_coord {g : D.rationalGroup}
    (close : D.toAdelicClosure g * x ∈ D.adelicClosure.level M) (z : D.domain × ℂˣ) :
    Proportional (P.θ (g.1 • z.1.1)) (evalForm z ∘ (x • P.coord)) := by
  have values : evalForm (coneAct k g z) ∘ P.coord = evalForm z ∘ (x • P.coord) :=
    funext fun i ↦ by simp [evalForm_coneAct, inv_smul_coord_eq close]
  rw [← values]
  exact proportional_evalForm_coord _

/-- A principal model of level `M` separates points with level structure modulo `M`. Let
`z = (y, s)` and `z' = (y', s')` be points of the domain with scalars, `x` an adelic Hecke map, and
suppose that the vectors `(x • θ)(z)` and `θ(z')` are proportional. Then some rational automorphism
congruent to `x` modulo `M` carries `y'` to `y`. -/
theorem exists_ratAct_eq_of_proportional
    (near : Proportional (evalForm z ∘ (x • P.coord)) (evalForm z' ∘ P.coord)) :
    ∃ g, x⁻¹ * D.toAdelicClosure g ∈ D.adelicClosure.level M ∧ g.1 • z'.1.1 = z.1 := by
  -- Write `x = g c` with `c` of level `M`. The points `g⁻¹ y` and `y'` lie in one orbit of the
  -- group.
  obtain ⟨g, c, hc, rfl⟩ := exists_eq_toAdelicClosure_mul x hP.level_pos
  have values : Proportional (P.θ (g⁻¹.1 • z.1.1)) (evalForm z' ∘ P.coord) :=
    (proportional_evalForm_smul_coord (by simpa) z).trans near
  have proportional : Proportional (P.θ z'.1) (P.θ (g⁻¹.1 • z.1.1)) :=
    (proportional_evalForm_coord z').trans values.symm
  obtain ⟨γ, hγ, moves : g⁻¹.1 • z.1.1 = γ • z'.1.1⟩ :=
    (P.proportional_iff _ z'.1.2 _ (g⁻¹.2.mapsTo z.1.2)).1 proportional
  refine ⟨g * autToRational γ, ?_, ?_⟩
  · simpa [mul_assoc] using mul_mem (inv_mem hc) (hP.toAdelicClosure_mem_level hγ)
  · calc _ = g.1 • γ • z'.1.1 := mul_smul ..
      _ = z.1 := by simp [← moves]

/-- The coordinates of a principal model are nonzero forms. -/
theorem coord_ne_zero (i : P.κ) : P.coord i ≠ 0 := fun zero ↦
  hP.restrict_ne_zero i <| funext fun y ↦ by
    simpa [evalForm_coord, HermitianDatum.restrict] using congrArg (evalForm (y, 1)) zero

instance : Nonempty (P.Atlas k) :=
  (hP.exists_wronskianChart _ base_mem_domain).nonempty

/-- An injective homomorphism lies in a chart. -/
theorem exists_chart_of_injective {L : Type*} [Semiring L] {χ : D.formRing k →+* L}
    (injective : Function.Injective χ) : ∃ J : P.Atlas k, χ (P.coord (J 0)) ≠ 0 :=
  ⟨Classical.arbitrary _, (map_ne_zero_iff χ injective).2 (coord_ne_zero _)⟩

/-- The evaluation at a point of the cone lies in a chart. -/
theorem exists_chart_evalForm (z : D.domain × ℂˣ) :
    ∃ J : P.Atlas k, evalForm z (P.coord (J 0)) ≠ 0 := by
  simpa [evalForm_coord] using hP.exists_wronskianChart _ z.1.2

theorem isHomogeneous_coord (i : P.κ) : IsHomogeneous 1 (P.coord i) :=
  (hasValues_coord i).isHomogeneous

/-- The translate of the `i`-th coordinate by `g⁻¹` is `(θ_i ∣ g) X`, with the slash operator of
weight `k`. -/
theorem hasValues_inv_smul_coord (g : D.rationalGroup) (i : P.κ) :
    HasValues (g⁻¹ • P.coord i) 1 (D.slash k (g.1.1.map (↑)) (P.θ · i)) := by
  simpa using (hasValues_coord i).inv_smul_slash g

/-! ### The invariants and the polynomials in the coordinates -/

/-- **The relations between forms are defined over `ℚ̄`.** Let the `F a` be forms of one degree `i`,
given by functions `f_a` on the domain. If a homogeneous complex polynomial vanishes at all values
of `f` but not at a complex point `w`, then a homogeneous polynomial over `ℚ̄` of the same degree
vanishes at `F` but not at `w`. -/
theorem exists_aeval_eq_zero {ι : Type} {q : MvPolynomial ι ℂ} {F : ι → D.formRing k}
    {f : (Fin n → ℝ) → ι → ℂ} {w : ι → ℂ} (values : ∀ a, HasValues (F a) i (f · a))
    (hq : q.IsHomogeneous j) (relation : ∀ y ∈ D.domain, eval (f y) q = 0) (ne : eval w q ≠ 0) :
    ∃ p : MvPolynomial ι (algebraicClosure ℚ ℂ),
      p.IsHomogeneous j ∧ aeval F p = 0 ∧ aeval w p ≠ 0 := by
  -- Some form `p` over `ℚ̄` vanishes at the algebraic zeros of `q`, but not at `w`.
  obtain ⟨p, support, p_ne : aeval w p ≠ 0, imp⟩ :=
    q.exists_aeval_ne_zero_forall_eval_imp (algebraicClosure ℚ ℂ) ne
  -- It vanishes at the values of `F` wherever these are algebraic, so it is a relation.
  refine ⟨p, hq.of_support_subset support, eq_zero_of_forall_algHom fun z α value ↦ ?_, p_ne⟩
  have root := calc
    eval (algebraMap _ ℂ ∘ α ∘ F) q = eval ((z.2 ^ i : ℂ) • f z.1) q :=
      congrArg (eval · q) (funext fun a => (value (F a)).symm.trans (values a z))
    _ = 0 := by rw [hq.eval_smul, relation _ z.1.2, mul_zero]
  exact (comp_aeval_apply F α p).trans (imp _ root)

/-- A form that is a complex polynomial in some forms is a polynomial in them over `ℚ̄`. -/
theorem mem_adjoin_of_eval_eq {ι : Type} {F : ι → D.formRing k} {q : MvPolynomial ι ℂ}
    (eq : ∀ z, eval (evalForm z ∘ F) q = evalForm z G) :
    G ∈ Algebra.adjoin (algebraicClosure ℚ ℂ) (Set.range F) := by
  -- Apply to the coefficients a `ℚ̄`-linear projection `π` of `ℂ` onto `ℚ̄`.
  obtain ⟨π, one⟩ := Module.Projective.exists_dual_eq_one (algebraicClosure ℚ ℂ) (one_ne_zero' ℂ)
  have expansion : ∑ m ∈ q.support, π (q.coeff m) • ∏ a ∈ m.support, F a ^ m a = G := by
    simpa [one] using sum_dual_smul_eq (G := G) (fun z ↦ by simpa [eval_eq] using eq z) π
  rw [← expansion]
  refine Subalgebra.sum_mem _ fun m _ ↦ Subalgebra.smul_mem _ ?_ _
  exact prod_mem fun a _ ↦ pow_mem (Algebra.subset_adjoin (Set.mem_range_self a)) _

variable {ω : ℂ} (J : P.WronskianChart k ω)

/-- **Invariants are polynomials on a chart.** Let `F` of degree `j` be invariant under the group of
the model, and let `θ₀ ≠ 0` be an affine chart of the model, whose coordinates are `θ`. Then
`θ₀ ^ (j + 1) F` lies in the ring `ℚ̄[θ]`. -/
theorem IsHomogeneous.pow_mul_mem_adjoin (hF : IsHomogeneous j F)
    (fixes : ∀ γ ∈ P.Γ, autToRational γ • F = F) :
    P.coord (J 0) ^ (j + 1) * F ∈ Algebra.adjoin (algebraicClosure ℚ ℂ) (Set.range P.coord) := by
  -- If `F = f X ^ j`, then `θ₀ ^ (j + 1) f` is a complex polynomial. It descends to `ℚ̄`.
  obtain ⟨f, form, F_eq⟩ := hF.exists_mem_boundedForms fixes
  obtain ⟨q, hq : q.IsHomogeneous (2 * j + 1),
      f_eq : ∀ y ∈ D.domain, P.θ y (J 0) ^ (j + 1) * f y = eval (P.θ y) q⟩ :=
    hP.exists_pow_mul_eq_eval J.isBoundaryForm j f (boundedForms_le_automorphicForms form)
  refine mem_adjoin_of_eval_eq (q := q) fun z ↦ ?_
  calc _ = eval ((z.2 : ℂ) • P.θ z.1) q := congrArg (eval · q) (funext (evalForm_coord z))
    _ = evalForm z (P.coord (J 0) ^ (j + 1) * F) := by
      rw [hq.eval_smul, ← f_eq _ z.1.2, map_mul, map_pow, evalForm_coord, F_eq]
      ring

/-! ### Integrality over the coordinates and their translates -/

/-- **Forms that decay fast are integral.** Let `B_a = b_a X` be finitely many forms of degree one,
and let `G = g X ^ i` satisfy `|g| = O(max |b_a| ^ (i + j))` in the Petersson norms. Then for each
form `F` of degree `j` and any level, `G F` is integral over each `ℚ̄`-algebra `A` that contains the
`B_a`. -/
theorem IsHomogeneous.isIntegral_mul_of_isBigO {ι : Type} [Fintype ι] [Nonempty ι]
    {B : ι → D.formRing k} {b : (Fin n → ℝ) → ι → ℂ} {g : (Fin n → ℝ) → ℂ}
    (hF : IsHomogeneous j F) (hG : HasValues G i g) (hB : ∀ a, HasValues (B a) 1 (b · a))
    (decay : D.peterssonNorm (k * i) g =O[𝓟 D.domain] (D.peterssonNorm k b · ^ (i + j)))
    {A : Subalgebra (algebraicClosure ℚ ℂ) _} (mem : ∀ a, B a ∈ A) : IsIntegral A (G * F) := by
  -- Write `F = f X ^ j`. As `f` has a bounded Petersson norm, a power of `‖b‖` bounds `g f`.
  obtain ⟨_, -, f, form, F_eq⟩ := hF.exists_mem_forms
  have bound : (g * f) =O[𝓟 D.domain] (‖b ·‖ ^ (i + j)) :=
    mul_isBigO_norm_pow decay form (mul_add ..).symm
  -- The members of `x = (G F, B ^ (i + j))` are `u X ^ (i + j)`, with forms `u` for one group `Γ`.
  let x (o : Option ι) := o.elim (G * F) (B · ^ (i + j))
  have degree : ∀ o, IsHomogeneous (i + j) (x o) :=
    Option.rec (hG.isHomogeneous.mul hF) fun a ↦ by simpa using! (hB a).isHomogeneous.pow (i + j)
  obtain ⟨Γ, _, u, hu, values⟩ := exists_forall_mem_boundedForms degree
  have dominated : (u · none) =O[𝓟 D.domain] (u · ∘ some) := by
    -- Read both bounds on the subtype `D.domain`, where `u` is the vector of values of `x`.
    have u_eq (y : D.domain) : u y = fun o ↦ evalForm (y, 1) (x o) := by simp [values _ _]
    rw [principal_eq_map_coe_top, isBigO_map] at bound ⊢
    simpa [u_eq, x, hG _, F_eq _, hB _ _, Function.comp_def, ← pi_norm_pow] using bound
  -- The bound gives an equation `q` of `x` that fails at `(1, 0)`. It descends to `ℚ̄`.
  obtain ⟨d, q, hq, root, ne : eval (·.elim 1 0) q ≠ 0⟩ :=
    exists_eval_eq_zero_of_isBigO hu dominated
  obtain ⟨p, hp, relation : aeval x p = 0, p_ne⟩ := exists_aeval_eq_zero values hq root ne
  -- The point `(1, 0)` is defined over `ℚ̄`.
  have point : (·.elim 1 0) = algebraMap (algebraicClosure ℚ ℂ) ℂ ∘ (Option.elim · 1 (0 : ι → _)) :=
    by ext (_ | _) <;> simp
  rw [point, Ne, aeval_algebraMap_eq_zero_iff] at p_ne
  exact hp.isIntegral_of_eval_ne_zero p_ne relation fun a ↦ pow_mem (mem a) _

/-- **Integrality on a chart.** If `F` has degree `j` and `θ₀` is the first coordinate of a chart,
then `θ₀ ^ j F` is integral over the ring `ℚ̄[θ]`. -/
theorem IsHomogeneous.isIntegral_pow_mul (hF : IsHomogeneous j F) :
    IsIntegral (Algebra.adjoin (algebraicClosure ℚ ℂ) (Set.range P.coord))
      (P.coord (J 0) ^ j * F) := by
  -- The form `θ₀` decays twice as fast as the vector `θ`.
  have decay : D.peterssonNorm (k * j) ((P.θ · (J 0)) ^ j) =O[𝓟 D.domain]
      (D.peterssonNorm k P.θ · ^ (j + j)) := by
    simpa only [← peterssonNorm_pow, ← pow_mul, two_mul] using (hP.isBigO_sq J.isBoundaryForm).pow j
  exact hF.isIntegral_mul_of_isBigO (fun z ↦ by simp [evalForm_coord, mul_pow]) hasValues_coord
    decay fun i ↦ Algebra.subset_adjoin ⟨i, rfl⟩

/-- **All forms are integral over `ℚ[θ, 1 / θ₀]`.** Let `χ` map the forms to a `ℚ`-algebra `E`, and
the first coordinate `θ₀` of a chart to a unit with the inverse `u`. If `u` and the values of the
coordinates are integral over a `ℚ`-algebra `A`, so are the values of all forms. -/
theorem isIntegral_map_of_mul_coord_eq_one {A E : Type} [CommRing A] [CommRing E] [Algebra ℚ A]
    [Algebra ℚ E] [Algebra A E] {χ : D.formRing k →+* E}
    (coords : ∀ i, IsIntegral A (χ (P.coord i))) {u} (inverse : IsIntegral A u)
    (one : u * χ (P.coord (J 0)) = 1) (F) : IsIntegral A (χ F) := by
  -- The constants are algebraic numbers, and `F = θ₀ ^ j F / θ₀ ^ j` in degree `j`.
  have constants (c : algebraicClosure ℚ ℂ) : IsIntegral A (χ (algebraMap _ _ c)) :=
    .tower_top (R := ℚ) <|
      (Algebra.IsIntegral.isIntegral c).map (χ.comp (algebraMap ..)).toRatAlgHom
  refine apply_mem_of_isHomogeneous (S := (integralClosure A E).toSubring) (fun (j : ℕ) F hF ↦ ?_) F
  have cleared : IsIntegral A (χ (P.coord (J 0) ^ j * F)) := (hF.isIntegral_pow_mul J)
    |>.map_of_generators χ constants (Set.forall_mem_range.2 coords)
  simpa [← mul_assoc, ← mul_pow, one] using! (inverse.pow j).mul cleared

/-- The ring of forms is algebraic over `ℤ[θ]`. -/
instance : Algebra.IsAlgebraic (Algebra.adjoin ℤ (Set.range P.coord)) (D.formRing k) := by
  -- If `F` has degree `j`, then `θ₀ ^ j F` is algebraic, for the first coordinate of a chart.
  obtain ⟨J⟩ : Nonempty (P.Atlas k) := inferInstance
  set A := Algebra.adjoin ℤ (Set.range P.coord)
  refine ⟨apply_mem_of_isHomogeneous (φ := .id _)
    (S := (Subalgebra.algebraicClosure A _).toSubring) fun j F hF => ?_⟩
  have coord : IsAlgebraic A (P.coord (J 0)) := .of_mem (Algebra.subset_adjoin ⟨J 0, rfl⟩)
  exact .of_mul (by simp [coord_ne_zero]) (coord.pow j)
    ((hF.isIntegral_pow_mul J).isAlgebraic.adjoin_restrictScalars ℤ)

/-- The ring of forms is countable, as it is algebraic over `ℤ[θ]`. -/
instance countable_formRing [h : D.HasPrincipalModels k] : Countable (D.formRing k) := by
  obtain ⟨P, hP⟩ := h.exists_isPrincipal dvd_rfl three_pos
  grw [← Cardinal.mk_le_aleph0_iff, Algebra.IsAlgebraic.cardinalMk_le_max
    (Algebra.adjoin ℤ (Set.range P.coord)), Algebra.cardinalMk_adjoin_le]
  simp

/-- **Integrality over the translates of one coordinate.** Let the coordinate `θ_b` (weight `k`) and
`g` (weight `k i`) be forms of bounded Petersson norm for `Γ`, and put `G = g X ^ i`. Then for each
form `F` of degree `j` and any level, `G F` is integral over each `ℚ̄`-algebra `A` that contains the
translates `β⁻¹ θ_b` by the rational automorphisms `β` of denominator at most `σ (s + 420)`. Here
`i > 0` unless `i + j = 0`, so that `g` is a cusp form. The growth scale `σ` is so fast that one
level absorbs Ackermann's function `ack 4`; `σ s` bounds `k`, the datum and the index of `Γ`
(`IsSmallQuotient`), and `i + j ≤ σ (s + 10)`. The offsets `10` and `420` are those of
`IsSmallQuotient.exists_isBigO_slash_pow`. -/
theorem IsHomogeneous.isIntegral_mul_of_inv_smul_coord_mem {Γ : Subgroup D.aut} [Γ.FiniteIndex]
    {σ : GrowthScale} {s b g} (hF : IsHomogeneous j F) (quotient : D.IsSmallQuotient Γ (σ s))
    (hσ : σ.Absorbs (ack 4)) (hk : k ≤ σ s) (degree : i + j ≤ σ (s + 10))
    (cusp : (P.θ · b) ∈ D.boundedForms Γ k) (hG : HasValues G i g)
    (hg : g ∈ D.boundedForms Γ (k * i)) (pos : 0 < i + j → 0 < i)
    {A : Subalgebra (algebraicClosure ℚ ℂ) _}
    (mem : ∀ β : D.rationalGroup, β.1 ∈ D.autDenLE (σ (s + 420)) → β⁻¹ • P.coord b ∈ A) :
    IsIntegral A (G * F) := by
  -- The power `i + j` of finitely many rational translates of `θ_b` bounds `g`.
  obtain ⟨W, below, _, decay :
      D.peterssonNorm (k * i) g =O[𝓟 D.domain] (D.peterssonNorm k _ · ^ (i + j))⟩ :=
    quotient.exists_isBigO_slash_pow ⟨hP.pos, hk⟩ cusp (hP.restrict_ne_zero b) hσ hg
      (mul_pos hP.pos <| pos ·) degree
  let β (w : W) : D.rationalGroup := ⟨w, (below w.2).1⟩
  exact hF.isIntegral_mul_of_isBigO hG (fun w ↦ hasValues_inv_smul_coord (β w) b) decay
    fun w ↦ mem (β w) (below w.2)

/-- **Forms are integral over the Hecke translates of the coordinates.** -/
theorem isIntegral_adjoin_smul_coord (F : D.formRing k) :
    IsIntegral (Algebra.adjoin (algebraicClosure ℚ ℂ)
      (Set.range fun x : D.adelicClosure × P.κ ↦ x.1 • P.coord x.2)) F := by
  -- It suffices to treat `F = f X ^ j`.
  refine apply_mem_of_isHomogeneous (φ := .id _) (S := (integralClosure _ _).toSubring)
    (fun j F hF ↦ ?_) F
  obtain ⟨Λ, _, f, form, values⟩ := hF.exists_mem_forms
  obtain ⟨b⟩ : Nonempty P.κ := inferInstance
  -- Both `f` and a coordinate `θ_b` are cusp forms for one arithmetic group `Γ`.
  let Γ := Λ ⊓ P.Γ
  have cusp : f ∈ D.boundedForms Γ (k * j) := boundedForms_anti inf_le_left form
  have level : (P.θ · b) ∈ D.boundedForms Γ k :=
    boundedForms_anti inf_le_right (hP.mem_boundedForms b)
  -- Some term of a fast growing sequence `σ` bounds the data of `Γ`, the weight and the degree.
  let σ := Size.𝒮
  obtain ⟨s, quotient, large : k + j ≤ σ s⟩ := ((eventually_isSmallQuotient Γ σ).and
    (σ.strictMono.tendsto_atTop.eventually_ge_atTop (k + j))).exists
  -- So `F = F * 1` is integral over the rational translates of `θ_b`.
  rw [← mul_one F]
  exact isHomogeneous_one.isIntegral_mul_of_inv_smul_coord_mem quotient Size.absorbs_ack (by omega)
    (by small) level values cusp id fun β _ ↦
      Algebra.subset_adjoin ⟨(D.toAdelicClosure β⁻¹, b), toAdelicClosure_smul ..⟩

end CongruenceTower

end HermitianDatum
