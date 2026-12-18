import Lib.Automorphic.FormRing.TowerCone
import Lib.Automorphic.HeckeTranslate
import Lib.Field.Automorphism.Galois
import Lib.Hermitian.Datum.Faithful

/-!
# The ring of cusp forms and constants over `ℚ̄`, of all levels

This file constructs a ring over `ℚ̄`, with its Hecke action, that stands in for the homogeneous
coordinate ring of the tower of congruence quotients of a hermitian symmetric domain `D.domain`.
A *form* is a polynomial
`∑ f_j X ^ j` with `f_j` a modular form of weight `k j` and some level with bounded Petersson norm
(a cusp form if `k j > 0`), whose rational translates all have algebraic values at the base point.
It is the function `∑ f_j(y) s ^ j` on the *cone* of pairs
`(y, s)`, `y` in the domain and `s ≠ 0`. The forms are a graded normal domain (`formRing`,
`grading`), and linear equations between them descend from `ℂ` to `ℚ̄` (`sum_dual_smul_eq`). The
rational automorphisms of the domain act on them. Each form is fixed by a congruence subgroup, so
the action extends to their closure in `GL_n(𝔸_f)`, the *adelic Hecke group* `D.adelicClosure`, with
open stabilisers (`isLocallyConstant_adelic_smul`, `exists_hasLevel`). The other files of this
folder develop the Galois theory of this ring.

Reference: Shimura 1979, as in Milne, Canonical models of (mixed) Shimura varieties and automorphic
vector bundles, 1990, III §7; Milne, Introduction to Shimura varieties, 2005, Rem. 4.11(a); Deligne
1979.
-/

open Matrix Filter Topology
open Polynomial hiding algebraMap_apply

noncomputable section

instance : Algebra.IsAlgebraic ℤ (algebraicClosure ℚ ℂ) :=
  (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance

attribute [local instance] Polynomial.algebra in
/-- Let `B` be integrally closed in `K`, let `p` be integral over `S`, and let `φ` send `S` to
polynomials over `K` with coefficients in `B`. Then `φ p` has its coefficients in `B`. -/
theorem IsIntegral.map_mem_range_mapRingHom {S A B K : Type*} [CommRing S] [CommRing A] [CommRing B]
    [CommRing K] [Algebra S A] [Algebra B K] [IsIntegrallyClosedIn B K] {p : A}
    (integral : IsIntegral S p) (φ : A →+* K[X])
    (mem : ∀ a, φ (algebraMap S A a) ∈ (mapRingHom (algebraMap B K)).range) :
    φ p ∈ (mapRingHom (algebraMap B K)).range :=
  have integral : IsIntegral B[X] (φ p) := integral.map_of_forall_isIntegral φ fun a =>
    (mem a).elim fun _ eq => eq ▸ isIntegral_algebraMap
  (mem_map_range _).2 fun j => IsIntegrallyClosedIn.isIntegral_iff.1 (integral.coeff j)

/-- A function that is integral over bounded functions is bounded, since the roots of a monic
polynomial are bounded by its coefficients. -/
instance {α : Type*} {l : Filter α} :
    IsIntegrallyClosedIn (boundedFilterSubalgebra ℂ l (β := ℂ)) (α → ℂ) := by
  refine Subring.isIntegrallyClosedIn_iff.2 fun f integral => ?_
  obtain ⟨n, c, cauchy⟩ := integral.exists_norm_le ℂ
  exact .trans (g := fun y => ∑ i ∈ Finset.range n, ‖(c i).1 y‖)
    (.of_norm_le fun y => cauchy (Pi.evalRingHom _ y)) (.fun_sum fun i _ => (c i).2.norm_left)

/-- The homomorphism `F ↦ t (g • F)`. If `t` is a point, with values in `A`, of the spectrum of `R`,
this is its translate by `g`. -/
abbrev RingHom.compSMul {R A G : Type*} [Semiring R] [Semiring A] [Monoid G] [MulSemiringAction G R]
    (t : R →+* A) (g : G) : R →+* A :=
  t.comp (MulSemiringAction.toRingHom G R g)

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {k i j M N : ℕ} {f : D.holomorphic}
  {p : D.holomorphic[X]}

variable (D k) in
/-- The polynomials `∑ f_j X ^ j` such that each `f_j` has a bounded Petersson norm `|f_j| ρ ^ j` in
weight `k * j`, where `ρ = √K ^ k` for the canonical kernel `K` on the diagonal. Equivalently, all
coefficients are bounded after `ρ X` is put for `X`. -/
def boundedPolys : Subring D.holomorphic[X] :=
  let ρ (y : D.domain) : ℂ := (D.kernelMetric y ^ k : ℝ)
  (mapRingHom (algebraMap (boundedFilterSubalgebra ℂ (⊤ : Filter D.domain) (β := ℂ)) _)).range.comap
    ((compRingHom (C ρ * X)).comp (mapRingHom D.holomorphic.val.toRingHom))

theorem mem_boundedPolys : p ∈ D.boundedPolys k ↔
    ∀ j, ∃ C, ∀ y : D.domain, ‖(p.coeff j).1 y‖ * D.kernelMetric y ^ (k * j) ≤ C := by
  rw [boundedPolys, Subring.mem_comap, mem_map_range]
  refine forall_congr' fun j => (Set.ext_iff.1 Subtype.range_val _).trans ?_
  simp [comp_C_mul_X_coeff, boundedFilterSubalgebra, boundedFilterSubmodule, BoundedAtFilter,
    Asymptotics.isBigO_iff, abs_of_nonneg, pow_mul]

variable (D k) in
/-- The polynomials that are fixed by all rational automorphisms close to `1` in the adelic
topology, that is, by a principal congruence subgroup. -/
def smoothPolys : Subring D.holomorphic[X] where
  carrier := {p | ∀ᶠ g in (𝓝 1).comap D.toAdelicClosure, heckeHom k g p = p}
  mul_mem' hp hq := (hp.out.and hq.out).mono (by simp +contextual)
  add_mem' hp hq := (hp.out.and hq.out).mono (by simp +contextual)
  neg_mem' hp := hp.out.mono (by simp +contextual)
  one_mem' := by simp
  zero_mem' := by simp

variable (D k) in
/-- The congruence forms: the polynomials `∑ f_j X ^ j` such that the `f_j` are forms of weight
`k j` for some principal congruence subgroup with bounded Petersson norm (cusp forms if `k j > 0`),
and the translate `f_j ∣ g` by every rational
automorphism `g` has an algebraic value at the base point. The second condition is what it means
here for a form to be defined over `ℚ̄`. -/
def congruenceForms : Subring D.holomorphic[X] :=
  D.smoothPolys k ⊓ D.boundedPolys k ⊓ ⨅ g,
    (mapRingHom (algebraMap (algebraicClosure ℚ ℂ) ℂ)).range.comap
      ((mapAlgHom (evalAtPoint D.basePoint)).comp (heckeHom k g⁻¹)).toRingHom

/-- A polynomial is a congruence form if and only if it has a level, its coefficients `f_j` have
bounded Petersson norms, and all rational translates `f_j ∣ g` have algebraic values at the base
point. -/
theorem mem_congruenceForms : p ∈ D.congruenceForms k ↔ p ∈ D.smoothPolys k ∧
    (∀ j, ∃ C, ∀ y : D.domain, ‖(p.coeff j).1 y‖ * D.kernelMetric y ^ (k * j) ≤ C) ∧
    ∀ (g : D.rationalGroup) j,
      IsAlgebraic ℚ ((IsRealAut.slashHom g.2 (k * j) (p.coeff j)).1 D.basePoint) := by
  -- The `j`-th coefficient of the translate by `g⁻¹` is `f_j ∣ g`.
  refine and_assoc.trans (and_congr_right' (and_congr mem_boundedPolys ?_))
  exact Subring.mem_iInf.trans <| forall_congr' fun g => by
    rw [Subring.mem_comap, mem_map_range]
    simp [coeff_heckeHom, mem_algebraicClosure_iff, -map_inv]

/-- A monomial `f X ^ j` that has a level is a congruence form if `f` has a bounded Petersson norm
in weight `k j` and its rational translates have algebraic values at the base point. -/
theorem monomial_mem_congruenceForms (smooth : monomial j f ∈ D.smoothPolys k)
    (bounded : ∃ C, ∀ y : D.domain, ‖f.1 y‖ * D.kernelMetric y ^ (k * j) ≤ C)
    (algebraic : ∀ g : D.rationalGroup,
      IsAlgebraic ℚ ((IsRealAut.slashHom g.2 (k * j) f).1 D.basePoint)) :
    monomial j f ∈ D.congruenceForms k := by
  -- The coefficient of degree `j` is `f`, and the others are `0`.
  refine mem_congruenceForms.2 ⟨smooth, fun i => ?_, fun g i => ?_⟩ <;>
    obtain rfl | ne := eq_or_ne j i
  · simpa using bounded
  · exact ⟨0, by simp [ne]⟩
  · simpa using algebraic g
  · simpa [ne] using isAlgebraic_zero

/-- Modular forms of level `N` are fixed by the rational automorphisms close to `1`. -/
theorem monomial_mem_smoothPolys (pos : 0 < N)
    (form : f ∈ D.formSpace (D.congruenceSubgroup N) (k * j)) :
    monomial j f ∈ D.smoothPolys k := by
  -- A rational automorphism close to `1` has level `N`, so it lies in the congruence subgroup.
  filter_upwards [preimage_mem_comap (D.adelicClosure.hasBasis_nhds_one_level.mem_of_mem pos)]
    with g level
  obtain ⟨γ, hγ, rfl⟩ := exists_autToRational_eq level
  exact heckeHom_monomial_eq_self form hγ

/-- The translate of a congruence form by a rational automorphism is a congruence form. -/
theorem heckeHom_mem_congruenceForms (hp : p ∈ D.congruenceForms k) (g : D.rationalGroup) :
    heckeHom k g p ∈ D.congruenceForms k := by
  obtain ⟨g, rfl⟩ := inv_surjective g
  obtain ⟨smooth, bounded, algebraic⟩ := mem_congruenceForms.1 hp
  refine mem_congruenceForms.2 ⟨?_, fun j => ?_, fun g' j => ?_⟩
  · -- If `g'` is close to `1`, so is `g g' g⁻¹`, which then fixes `p`.
    let ι := D.toAdelicClosure
    have close : Tendsto (fun g' => ι (g * g' * g⁻¹)) ((𝓝 1).comap ι) (𝓝 1) := by
      simpa using ((tendsto_comap (f := ι) (x := 𝓝 1)).const_mul (ι g)).mul_const (ι g)⁻¹
    filter_upwards [(tendsto_comap_iff.2 close).eventually smooth] with g' fixes
    simpa [← AlgHom.mul_apply, ← map_mul, mul_assoc] using congrArg (heckeHom k g⁻¹) fixes
  · -- The Petersson norm of `f_j ∣ g` at `y` is that of `f_j` at `g y`.
    refine (bounded j).imp fun C le y => (le ⟨_, g.2.mapsTo y.2⟩).trans_eq' ?_
    obtain ⟨f, -, eq⟩ := exists_isHolomorphic_apply_eq (p.coeff j)
    simpa [peterssonNorm, slash, coeff_heckeHom, IsRealAut.slashHom_apply g.2, eq, -map_inv] using
      (peterssonNorm_slash (f := f) (k := k * j) g.2 y.2).symm
  · -- The translate of `f_j ∣ g` by `g'` is that of `f_j` by `g g'`.
    rw [coeff_heckeHom, IsRealAut.slashHom_slashHom g.2 g'.2]
    simpa only [Subgroup.coe_mul, Units.val_mul, map_mul_ratCast] using! algebraic (g * g') j

variable (D k) in
/-- The ring of forms: the congruence forms of all levels and of weights divisible by `k`, as a
type. -/
def formRing : Type := D.congruenceForms k

/-- The ring structure of the congruence forms. It is made irreducible below, which makes
elaboration faster. -/
instance formRing.commRing : CommRing (D.formRing k) :=
  (inferInstance : CommRing (D.congruenceForms k))

instance : IsDomain (D.formRing k) := inferInstanceAs (IsDomain (D.congruenceForms k))

namespace CongruenceTower

variable {F G : D.formRing k} {x : D.adelicClosure}

/-! ### Constants, values and the rational action -/

/-- The algebraic numbers are the constant forms. -/
instance : Algebra (algebraicClosure ℚ ℂ) (D.formRing k) :=
  RingHom.toAlgebra <| ((algebraMap ℂ _).comp (algebraMap _ ℂ)).codRestrict (D.congruenceForms k)
    fun a => monomial_mem_congruenceForms
      (Set.mem_ofPred.2 (.of_forall fun _ => AlgHom.commutes _ a.1)) ⟨‖a.1‖, by simp⟩
      fun g => by simpa [IsRealAut.slashHom_apply g.2] using mem_algebraicClosure_iff.1 a.2

/-- On the constants, two homomorphisms from the forms to a domain differ by an automorphism of
`ℚ̄`, as `ℚ̄` is normal over `ℚ`. -/
theorem exists_apply_algebraMap_eq {L : Type} [CommRing L] [IsDomain L]
    (χ ξ : D.formRing k →+* L) :
    ∃ σ : Gal(algebraicClosure ℚ ℂ/ℚ), ∀ c, χ (algebraMap _ _ (σ c)) = ξ (algebraMap _ _ c) :=
  let restrict (φ : D.formRing k →+* L) : algebraicClosure ℚ ℂ →+* FractionRing L :=
    (algebraMap L _).comp (φ.comp (algebraMap _ _))
  have ⟨σ, eq⟩ := Normal.exists_algEquiv_comp_eq ℚ (restrict χ) (restrict ξ) (Subsingleton.elim ..)
  ⟨σ, fun c => IsFractionRing.injective L _ (eq c)⟩

/-- The inclusion of the ring of forms in the polynomials with holomorphic coefficients. -/
def toPolynomial : D.formRing k →+* D.holomorphic[X] := (D.congruenceForms k).subtype

/-- The polynomials with holomorphic coefficients are an algebra over their subring of forms. -/
instance : Algebra (D.formRing k) D.holomorphic[X] := toPolynomial.toAlgebra

/-- The value `∑ f_j(y) s ^ j` of the form `∑ f_j X ^ j` at the point `z = (y, s)` of the cone. -/
def evalForm (z : D.domain × ℂˣ) : D.formRing k →+* ℂ := (evalAtCone z).toRingHom.comp toPolynomial

@[simp] theorem evalForm_algebraMap (z : D.domain × ℂˣ) (a : algebraicClosure ℚ ℂ) :
    evalForm z (algebraMap _ (D.formRing k) a) = a :=
  (evalAtCone z).commutes a

/-- A form is determined by its values on the cone. -/
theorem ext_evalForm (eq : ∀ z, evalForm z F = evalForm z G) : F = G :=
  Subtype.ext (ext_evalAtCone eq)

/-- A rational automorphism `g` acts on forms by the Hecke map `F ↦ F ∘ g⁻¹`. -/
instance : MulSemiringAction D.rationalGroup (D.formRing k) :=
  .compHom (M := D.formRing k →+* D.formRing k) _
    { toFun g := (heckeHom k g).toRingHom.restrict _ _ fun _ => (heckeHom_mem_congruenceForms · g)
      map_one' := RingHom.ext fun F => Subtype.ext congr($(map_one (heckeHom k)) F.1)
      map_mul' g g' := RingHom.ext fun F => Subtype.ext congr($(map_mul (heckeHom k) g g') F.1) }

/-- The value of `F` at `g z` is the value of `g⁻¹ • F` at `z`. -/
theorem evalForm_coneAct (g : D.rationalGroup) (z : D.domain × ℂˣ) (F : D.formRing k) :
    evalForm (coneAct k g z) F = evalForm z (g⁻¹ • F) :=
  (evalAtCone_heckeHom g z).symm

/-- **Forms are determined by their algebraic values.** A form is zero if it vanishes at all points
`z` of the cone at which the evaluation of forms is a homomorphism `α` to `ℚ̄`. So equations between
forms descend from `ℂ` to `ℚ̄`. -/
theorem eq_zero_of_forall_algHom (zero : ∀ z (α : D.formRing k →ₐ[algebraicClosure ℚ ℂ]
    algebraicClosure ℚ ℂ), (∀ G, evalForm z G = α G) → α F = 0) : F = 0 := by
  -- It suffices that each coefficient `f_j` vanishes at each rational translate `g y₀` of the base
  -- point, that is, that `f_j ∣ g` vanishes at `y₀`.
  refine Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun j =>
    eq_zero_of_eq_zero_on_orbit D.basePoint fun g => ?_))
  suffices (IsRealAut.slashHom g.2 (k * j) (F.1.coeff j)).1 D.basePoint = 0 from
    (IsRealAut.slashHom_apply_eq_zero_iff g.2).1 this
  -- For a form `G = ∑ G_j X ^ j` the polynomial `Ψ G = ∑ (G_j ∣ g)(y₀) X ^ j` has algebraic
  -- coefficients. Every algebraic `s ≠ 0` is a root of `Ψ F`.
  let Ψ := (mapAlgHom (evalAtPoint D.basePoint)).comp (heckeHom k g⁻¹)
  have root (s : algebraicClosure ℚ ℂ) (ne : s ≠ 0) : (Ψ (toPolynomial F)).IsRoot s := by
    -- The value of `G` at the point `z = g (y₀, s)` of the cone is `(Ψ G)(s)`, which is algebraic.
    let z := coneAct k g (D.basePoint, .mk0 s.1 (by simpa))
    have value (G : D.formRing k) : evalForm z G = (Ψ (toPolynomial G)).eval s.1 :=
      (evalAtCone_heckeHom ..).symm.trans (by simp [evalAtCone_eq_eval_map, Ψ])
    have algebraic (G : D.formRing k) : evalForm z G ∈ algebraicClosure ℚ ℂ := by
      obtain ⟨q, eq : q.map (algebraMap _ ℂ) = Ψ (toPolynomial G)⟩ := Subring.mem_iInf.1 G.2.2 g
      rw [value, ← eq]
      exact Set.mem_of_eq_of_mem (q.eval_map_apply _ s) (q.eval s).2
    -- So evaluation at `z` is a homomorphism to `ℚ̄`, and the hypothesis applies.
    let α : D.formRing k →ₐ[algebraicClosure ℚ ℂ] algebraicClosure ℚ ℂ :=
      ⟨(evalForm z).codRestrict _ algebraic, fun a => Subtype.ext (evalForm_algebraMap z a)⟩
    exact (value F).symm.trans (congrArg Subtype.val (zero z α fun _ => rfl))
  -- So `Ψ F` has infinitely many roots.
  have vanishes : Ψ (toPolynomial F) = 0 := eq_zero_of_infinite_isRoot _ <|
    Set.infinite_of_injOn_mapsTo (s := {0}ᶜ) Subtype.val_injective.injOn root
      (Set.finite_singleton 0).infinite_compl
  simpa [Ψ, coeff_heckeHom] using! congr(($vanishes).coeff j)

/-- **Linear relations between forms descend from `ℂ` to `ℚ̄`.** If `∑ c_a F_a = G` on the cone,
with complex `c_a`, then `∑ π(c_a) F_a = π(1) G` for each `ℚ̄`-linear form `π` on `ℂ`. -/
theorem sum_dual_smul_eq {ι : Type} {s : Finset ι} {c : ι → ℂ} {F : ι → D.formRing k}
    (relation : ∀ z, ∑ a ∈ s, c a * evalForm z (F a) = evalForm z G)
    (π : Module.Dual (algebraicClosure ℚ ℂ) ℂ) : ∑ a ∈ s, π (c a) • F a = π 1 • G := by
  -- At a point where all forms have algebraic values, `π` commutes with these values.
  refine sub_eq_zero.1 (eq_zero_of_forall_algHom fun z α values ↦ ?_)
  have complex : ∑ a ∈ s, α (F a) • c a = α G • 1 := by
    simpa [IntermediateField.smul_def, values, mul_comm] using relation z
  simpa [sub_eq_zero, mul_comm] using congrArg π complex

instance : CharZero (D.formRing k) := (evalForm (k := k) (D.basePoint, 1)).charZero

/-- A form is fixed by all rational automorphisms that are close enough to `1` in the adelic
topology. -/
theorem eventually_smul_eq_self (F : D.formRing k) :
    ∀ᶠ g in (𝓝 1).comap D.toAdelicClosure, g • F = F :=
  have ⟨⟨smooth, _⟩, _⟩ := F.2
  Eventually.mono smooth fun _ eq => Subtype.ext eq

/-- What has a level and is integral over the forms is a congruence form. -/
theorem mem_congruenceForms_of_isIntegral (smooth : p ∈ D.smoothPolys k)
    (integral : IsIntegral (D.formRing k) p) : p ∈ D.congruenceForms k := by
  refine ⟨⟨smooth, Subring.mem_comap.2 ?_⟩, Subring.mem_iInf.2 fun g => Subring.mem_comap.2 ?_⟩
  · exact integral.map_mem_range_mapRingHom _ fun ⟨_, ⟨_, bounded⟩, _⟩ => bounded
  · exact integral.map_mem_range_mapRingHom _ fun ⟨_, _, algebraic⟩ =>
      Subring.mem_iInf.1 algebraic g

/-- **The ring of forms is normal**: the congruence forms of all levels and of weights divisible by
`k` are integrally closed in their field of fractions. -/
instance : IsIntegrallyClosed (D.formRing k) := by
  -- An integral quotient `q = a / b` has holomorphic coefficients.
  let K := FractionRing D.holomorphic[X]
  let ι := algebraMap D.holomorphic[X] K
  refine .of_dvd K fun ⟨a, ha⟩ ⟨b, hb⟩ p ne monic root => ?_
  replace ne : b ≠ 0 := Subtype.coe_ne_coe.2 ne
  have integral : IsIntegral (D.formRing k) (ι a / ι b) :=
    ⟨p, monic, root (ι.comp toPolynomial) (show ι b ≠ 0 by simpa [ι])⟩
  obtain ⟨q, hq⟩ : ∃ q, ι q = ι a / ι b :=
    IsIntegrallyClosed.algebraMap_eq_of_integral integral.tower_top
  rw [← hq, isIntegral_algebraMap_iff] at integral
  obtain rfl : a = b * q := by simpa [ι, div_eq_iff, ne, ← map_mul, mul_comm] using hq.symm
  -- What fixes `b q` and `b` fixes `q`, so `q` has a level.
  have smooth : q ∈ D.smoothPolys k :=
    ((mem_congruenceForms.1 ha).1.out.and (mem_congruenceForms.1 hb).1.out).mono
      fun g ⟨product, factor⟩ => by simpa [factor, ne] using product
  exact ⟨⟨q, mem_congruenceForms_of_isIntegral smooth integral⟩, Subtype.ext rfl⟩

/-! ### The adelic action -/

/-- The action of the rational automorphisms on forms extends to their closure in `GL_n(𝔸_f)`, the
adelic Hecke group: a point acts on a form as do all rational automorphisms close enough to it. -/
instance : MulSemiringAction D.adelicClosure (D.formRing k) :=
  .compHom _ (D.toAdelicClosure.exists_extension_of_smooth denseRange_toAdelicClosure
    (eventually_smul_eq_self (k := k))).choose

/-- A rational automorphism and its adelic image act alike on forms. -/
@[simp] theorem toAdelicClosure_smul (g : D.rationalGroup) (F : D.formRing k) :
    D.toAdelicClosure g • F = g • F :=
  (MonoidHom.exists_extension_of_smooth _ denseRange_toAdelicClosure
    eventually_smul_eq_self).choose_spec.1 g F

/-- Elements of the adelic Hecke group that are close enough act alike on a given form. -/
theorem isLocallyConstant_adelic_smul (F : D.formRing k) :
    IsLocallyConstant fun x : D.adelicClosure ↦ x • F :=
  (MonoidHom.exists_extension_of_smooth _ denseRange_toAdelicClosure
    eventually_smul_eq_self).choose_spec.2 F

/-- On a given form, an element of the adelic Hecke group acts as some rational automorphism. -/
theorem exists_rat_smul_eq (x : D.adelicClosure) (F : D.formRing k) :
    ∃ g : D.rationalGroup, g • F = x • F := by
  simpa using denseRange_toAdelicClosure.exists_mem_open
    ((isLocallyConstant_adelic_smul F).isOpen_fiber (x • F)) ⟨x, rfl⟩

/-- The adelic Hecke group fixes the constants. -/
theorem adelic_smul_algebraMap (x : D.adelicClosure) (a : algebraicClosure ℚ ℂ) :
    x • algebraMap _ (D.formRing k) a = algebraMap _ _ a :=
  (exists_rat_smul_eq x _).elim fun g eq ↦ eq ▸ Subtype.ext ((heckeHom k g).commutes a)

/-! ### The grading -/

/-- The ring map that sends a form `∑ f_j X ^ j` to the holomorphic function `∑ f_j` on the
domain. -/
def formToHolomorphic : D.formRing k →+* D.holomorphic := (evalRingHom 1).comp toPolynomial

theorem formToHolomorphic_apply (F : D.formRing k) (y : D.domain) :
    (formToHolomorphic F).1 y = evalForm (y, 1) F :=
  ((evalAtCone_eq_eval_map y 1 F.1).trans (eval_one_map ..)).symm

/-- The form `F` is the monomial `f X ^ j`, that is, the function `s ^ j f(y)` on the cone. Only the
values of `f` on the domain matter. -/
def HasValues (F : D.formRing k) (j : ℕ) (f : (Fin n → ℝ) → ℂ) : Prop :=
  ∀ z, evalForm z F = z.2 ^ j * f z.1

theorem HasValues.toPolynomial_eq {f} (eq : HasValues F j f) (hf : D.IsHolomorphic f) :
    toPolynomial F = monomial j (D.toHolomorphic f) :=
  ext_evalAtCone fun z => (eq z).trans (by simp [toHolomorphic_apply hf])

/-- If `F = f X ^ j`, then `g⁻¹ • F = (f ∣ g) X ^ j`, with the slash operator of weight `k j`. -/
theorem HasValues.inv_smul_slash {f} (eq : HasValues F j f) (g : D.rationalGroup) :
    HasValues (g⁻¹ • F) j (D.slash (k * j) (g.1.1.map (↑)) f) := fun z => by
  simp [← evalForm_coneAct, eq _, coneAct, slash, div_pow, pow_mul,
    div_mul_eq_mul_div, mul_div_assoc]

variable (D k) in
/-- The forms of degree `j`: the monomials `f X ^ j`. Here `f` is a modular form of weight `k j`. -/
def homogeneousForms (j : ℕ) : Submodule (algebraicClosure ℚ ℂ) (D.formRing k) where
  carrier := {F | F.1 ∈ LinearMap.range (monomial j)}
  add_mem' hF hG := Set.mem_ofPred.2 (add_mem hF.out hG.out)
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' _ _ := fun ⟨_, eq⟩ ↦ ⟨_, (C_mul_monomial ..).symm.trans congr(_ * $eq)⟩

instance : SetLike.GradedMonoid (homogeneousForms D k) where
  one_mem := ⟨1, rfl⟩
  mul_mem _ _ _ _ := fun ⟨f, eq⟩ ⟨g, eq'⟩ ↦
    ⟨f * g, (monomial_mul_monomial ..).symm.trans congr($eq * $eq')⟩

/-- The form `F` is homogeneous of degree `j`. -/
abbrev IsHomogeneous (j : ℕ) (F : D.formRing k) : Prop := F ∈ homogeneousForms D k j

theorem HasValues.isHomogeneous {f} (eq : HasValues F j f) : IsHomogeneous j F :=
  ⟨formToHolomorphic F, ext_evalAtCone fun z =>
    .trans (by simp [formToHolomorphic_apply, eq _]) (eq z).symm⟩

theorem isHomogeneous_one : IsHomogeneous 0 (1 : D.formRing k) := ⟨1, rfl⟩

theorem isHomogeneous_algebraMap (a : algebraicClosure ℚ ℂ) :
    IsHomogeneous 0 (algebraMap _ (D.formRing k) a) := ⟨_, rfl⟩

theorem IsHomogeneous.mul (hF : IsHomogeneous i F) (hG : IsHomogeneous j G) :
    IsHomogeneous (i + j) (F * G) := SetLike.mul_mem_graded hF hG

theorem IsHomogeneous.pow (hF : IsHomogeneous j F) (m : ℕ) : IsHomogeneous (j * m) (F ^ m) :=
  mul_comm j m ▸ SetLike.pow_mem_graded m hF

/-- The rational automorphisms preserve the degree of a homogeneous form. -/
theorem IsHomogeneous.rat_smul (hF : IsHomogeneous j F) (g : D.rationalGroup) :
    IsHomogeneous j (g • F) :=
  hF.elim fun _ eq => ⟨_, (heckeHom_monomial g⁻¹).symm.trans (congrArg (heckeHom k g) eq)⟩

/-- The adelic Hecke group preserves the degree of a homogeneous form. -/
theorem IsHomogeneous.adelic_smul (hF : IsHomogeneous j F) (x : D.adelicClosure) :
    IsHomogeneous j (x • F) :=
  (exists_rat_smul_eq x F).elim fun g eq ↦ eq ▸ hF.rat_smul g

/-- A form of degree `j` satisfies `F(y, s) = s ^ j F(y, 1)`. -/
theorem IsHomogeneous.evalForm_eq (hF : IsHomogeneous j F) (y : D.domain) (s : ℂˣ) :
    evalForm (y, s) F = s ^ j * evalForm (y, 1) F := by
  obtain ⟨f, eq : monomial j f = toPolynomial F⟩ := hF
  simp [evalForm, ← eq]

/-! ### Homogeneous parts -/

/-- Hecke maps keep the degree: the translate of the monomial of degree `j` of `p` is the monomial
of degree `j` of the translate of `p`. -/
theorem heckeHom_monomial_coeff (g : D.rationalGroup) (p : D.holomorphic[X]) (j) :
    heckeHom k g (monomial j (p.coeff j)) = monomial j ((heckeHom k g p).coeff j) := by
  rw [← inv_inv g, heckeHom_monomial, coeff_heckeHom]

/-- The substitution of `X T` for `X` turns a form `∑ f_j X ^ j` into a polynomial in `T` whose
coefficients `f_j X ^ j` are forms. -/
theorem exists_grading : ∃ Δ : D.formRing k →+* (D.formRing k)[X], ∀ F,
    (Δ F).map toPolynomial = ((toPolynomial F).map C).comp (C X * X) := by
  let Φ : D.holomorphic[X] →+* D.holomorphic[X][X] := (compRingHom (C X * X)).comp (mapRingHom C)
  have Φ_coeff (p j) : monomial j (p.coeff j) = (Φ p).coeff j := by
    simp [Φ, comp_C_mul_X_coeff, C_mul_X_pow_eq_monomial]
  -- Each monomial of a form is a form. What fixes the form fixes its monomials.
  have mem (F : D.formRing k) (j) : monomial j (F.1.coeff j) ∈ D.congruenceForms k := by
    obtain ⟨smooth, bounded, algebraic⟩ := mem_congruenceForms.1 F.2
    have fixed : monomial j (F.1.coeff j) ∈ D.smoothPolys k :=
      smooth.out.mono fun g fixes ↦ by rw [heckeHom_monomial_coeff, fixes]
    exact monomial_mem_congruenceForms fixed (bounded j) (algebraic · j)
  -- So on the forms the substitution `Φ` factors through the polynomials over the forms.
  exact RingHom.exists_comp_eq_of_forall_mem_range (C := D.holomorphic[X][X])
    (j := mapRingHom toPolynomial) (map_injective _ Subtype.val_injective) (Φ.comp toPolynomial)
    fun F => (mem_map_range _).2 fun j => ⟨⟨_, mem F j⟩, Φ_coeff ..⟩

/-- The *grading* of the ring of forms: the ring homomorphism that sends a form to the polynomial
whose coefficients are its homogeneous parts of degrees `0, 1, …`. -/
def grading : D.formRing k →+* (D.formRing k)[X] := exists_grading.choose

theorem map_grading (F : D.formRing k) :
    (grading F).map toPolynomial = ((toPolynomial F).map C).comp (C X * X) :=
  exists_grading.choose_spec F

/-- The part of degree `j` of `∑ f_j X ^ j` is the monomial `f_j X ^ j`. -/
theorem toPolynomial_coeff_grading (F : D.formRing k) (j) :
    toPolynomial ((grading F).coeff j) = monomial j ((toPolynomial F).coeff j) := by
  simpa [comp_C_mul_X_coeff, C_mul_X_pow_eq_monomial] using congr(($(map_grading F)).coeff j)

theorem isHomogeneous_coeff_grading (F : D.formRing k) (j) :
    IsHomogeneous j ((grading F).coeff j) :=
  ⟨_, (toPolynomial_coeff_grading F j).symm⟩

/-- A rational automorphism that fixes a form fixes its homogeneous parts. -/
theorem smul_coeff_grading {g : D.rationalGroup} (fixes : g • F = F) (j) :
    g • (grading F).coeff j = (grading F).coeff j := by
  have polynomial : heckeHom k g (toPolynomial F) = toPolynomial F := congrArg toPolynomial fixes
  refine Subtype.ext (show heckeHom k g (toPolynomial _) = toPolynomial _ from ?_)
  rw [toPolynomial_coeff_grading, heckeHom_monomial_coeff, polynomial]

/-- A form is the sum of its homogeneous parts. -/
theorem eval_one_grading (F : D.formRing k) : (grading F).eval 1 = F :=
  Subtype.ext <| by simpa [eval_map] using! congr(($(map_grading F)).eval 1)

/-- A subring that contains the homogeneous parts of a form contains the form. -/
theorem mem_of_coeff_grading_mem {S : Subring (D.formRing k)} (mem : ∀ j, (grading F).coeff j ∈ S) :
    F ∈ S := by
  rw [← eval_one_grading F, eval_eq_sum_range]
  exact sum_mem fun j _ => by simpa using mem j

/-- A ring homomorphism that maps all homogeneous forms into a subring maps all forms into it. -/
theorem apply_mem_of_isHomogeneous {R : Type} [Ring R] {φ : D.formRing k →+* R} {S : Subring R}
    (mem : ∀ j F, IsHomogeneous j F → φ F ∈ S) (F : D.formRing k) : φ F ∈ S :=
  mem_of_coeff_grading_mem (S := S.comap φ) fun j => mem j _ (isHomogeneous_coeff_grading F j)

/-- A homogeneous form has one part only. -/
theorem IsHomogeneous.grading_eq (hF : IsHomogeneous j F) : grading F = monomial j F := by
  obtain ⟨f, eq : monomial j f = toPolynomial F⟩ := hF
  apply map_injective toPolynomial Subtype.val_injective
  simp [map_grading, ← eq, ← C_mul_X_pow_eq_monomial, mul_pow, mul_assoc]

/-- Homogenisation: let `t` have degree one. For every `F` and all large `j` there is a `G` of
degree `j` such that `F` and `G` have the same image under every homomorphism that sends `t` to
`1`. -/
theorem eventually_exists_isHomogeneous_apply_eq {t : D.formRing k} (ht : IsHomogeneous 1 t) (F) :
    ∀ᶠ j in atTop, ∃ G, IsHomogeneous j G ∧
      ∀ {R : Type} [CommRing R] (x : D.formRing k →+* R), x t = 1 → x F = x G := by
  -- Multiply each homogeneous part of `F` by a power of `t`.
  filter_upwards [eventually_gt_atTop (grading F).natDegree] with j lt
  refine ⟨∑ d ∈ Finset.range j, (grading F).coeff d * t ^ (j - d), sum_mem fun d hd => ?_,
    fun x one => ?_⟩
  · simpa [(Finset.mem_range.1 hd).le] using (isHomogeneous_coeff_grading F d).mul (ht.pow (j - d))
  · simpa [eval_eq_sum_range' lt, one] using congrArg x (eval_one_grading F).symm

attribute [irreducible] formRing.commRing

/-! ### Homomorphisms that differ by a scalar -/

/-- Two homomorphisms from the forms to a field are equal up to scale: for one `c ≠ 0` and every
`j`, `χ' = c ^ j χ` on the forms of degree `j`. They then define the same projective point. -/
def IsScalarMultiple {Ω : Type} [Field Ω] (χ χ' : D.formRing k →+* Ω) : Prop :=
  ∃ c : Ω, c ≠ 0 ∧ ∀ (j : ℕ) (F : D.formRing k), IsHomogeneous j F → χ' F = c ^ j * χ F

namespace IsScalarMultiple

variable {Ω Ω' : Type} [Field Ω] [Field Ω'] {χ χ' χ'' : D.formRing k →+* Ω}

theorem of_forall_eq (eq : ∀ F, χ' F = χ F) : IsScalarMultiple χ χ' :=
  ⟨1, one_ne_zero, by simp [eq]⟩

theorem symm (h : IsScalarMultiple χ χ') : IsScalarMultiple χ' χ := by
  obtain ⟨c, hc, eq⟩ := h
  exact ⟨c⁻¹, inv_ne_zero hc, fun j F hF => by simp [eq j F hF, hc]⟩

theorem trans (h : IsScalarMultiple χ χ') (h' : IsScalarMultiple χ' χ'') :
    IsScalarMultiple χ χ'' := by
  obtain ⟨⟨c, hc, eq⟩, c', hc', eq'⟩ := h, h'
  exact ⟨c' * c, mul_ne_zero hc' hc,
    fun j F hF => by rw [eq' j F hF, eq j F hF, mul_pow, mul_assoc]⟩

/-- Equality up to scale is preserved by a homomorphism of the fields of values. -/
theorem map (h : IsScalarMultiple χ χ') (τ : Ω →+* Ω') :
    IsScalarMultiple (τ.comp χ) (τ.comp χ') := by
  obtain ⟨c, hc, eq⟩ := h
  exact ⟨τ c, by simpa, fun j F hF => by simp [eq j F hF]⟩

/-- Homomorphisms that are equal up to scale agree on the constants. -/
theorem apply_algebraMap (h : IsScalarMultiple χ χ') (a : algebraicClosure ℚ ℂ) :
    χ' (algebraMap _ _ a) = χ (algebraMap _ _ a) :=
  h.elim fun _ ⟨_, eq⟩ => by simpa using eq 0 _ (isHomogeneous_algebraMap a)

/-- Homomorphisms that are equal up to scale give the same value to a quotient of two forms of equal
degree. -/
theorem div_eq (h : IsScalarMultiple χ χ') (hF : IsHomogeneous j F)
    (hG : IsHomogeneous j G) :
    χ' F / χ' G = χ F / χ G := by
  obtain ⟨c, hc, eq⟩ := h
  rw [eq j F hF, eq j G hG, mul_div_mul_left _ _ (pow_ne_zero j hc)]

/-- Homomorphisms to `ℂ` that are equal up to scale give proportional values to forms of one
degree. -/
theorem proportional {χ χ' : D.formRing k →+* ℂ} (h : IsScalarMultiple χ χ') {ι : Type}
    {F : ι → D.formRing k} (hF : ∀ i, IsHomogeneous j (F i)) : Proportional (χ ∘ F) (χ' ∘ F) :=
  h.elim fun c ⟨hc, eq⟩ => ⟨c ^ j, pow_ne_zero j hc, funext fun i => eq j _ (hF i)⟩

end IsScalarMultiple

/-- The evaluations at two points of the cone over the same point of the domain are equal up to
scale. -/
theorem isScalarMultiple_evalForm (y : D.domain) (s t : ℂˣ) :
    IsScalarMultiple (k := k) (evalForm (y, s)) (evalForm (y, t)) :=
  ⟨t / s, by simp, fun j F hF => by
    simp [hF.evalForm_eq y t, hF.evalForm_eq y s, div_pow, field]⟩

/-- Let `z = (y, s)` and `z' = (y', s')` be points of the cone. If a rational automorphism `g`
carries `y'` to `y`, then `F ↦ (g • F)(z)` and `F ↦ F(z')` are equal up to scale. -/
theorem isScalarMultiple_compSMul_of_ratAct_eq {g : D.rationalGroup} {z z' : D.domain × ℂˣ}
    (moves : g.1 • z'.1.1 = z.1) :
    IsScalarMultiple (k := k) ((evalForm z).compSMul (D.toAdelicClosure g))
      (evalForm z') := by
  -- Both are evaluations over the point `g⁻¹ y = y'`.
  have back : z'.1 = (coneAct k g⁻¹ z).1 := Subtype.ext (eq_inv_smul_iff.2 moves :)
  exact .trans (.of_forall_eq (by simp [back, evalForm_coneAct]))
    (isScalarMultiple_evalForm z'.1 (coneAct k g⁻¹ z).2 z'.2)

/-! ### Levels -/

/-- The form `F` has level `N`: it is fixed by all elements of the adelic Hecke group that are
congruent to `1` modulo `N`. -/
def HasLevel (N : ℕ) (F : D.formRing k) : Prop := ∀ x ∈ D.adelicClosure.level N, x • F = F

/-- For `N > 0`, a form has level `N` if and only if the principal congruence subgroup of level `N`
fixes it. -/
theorem hasLevel_iff (pos : 0 < N) : HasLevel N F ↔
    ∀ γ ∈ D.congruenceSubgroup N, autToRational γ • F = F := by
  refine ⟨fun level γ hγ => ?_, fun fixed x hx => ?_⟩
  · -- An integral `γ ≡ 1` modulo `N` is also congruent to `1` as an adelic matrix.
    rw [← toAdelicClosure_smul, level _ (toRat_toAdelic_mem_congruenceSubgroup_iff.2 hγ)]
  · -- A rational `g` that is close enough to `x` has level `N` and acts on `F` as `x` does.
    obtain ⟨g, level, acts : D.toAdelicClosure g • F = x • F⟩ :=
      denseRange_toAdelicClosure.exists_mem_open ((Subgroup.isClopen_level pos).2.inter
        ((isLocallyConstant_adelic_smul F).isOpen_fiber (x • F))) ⟨x, hx, rfl⟩
    obtain ⟨γ, hγ, rfl⟩ := exists_autToRational_eq level
    rw [← acts, toAdelicClosure_smul, fixed γ hγ]

/-- A form of degree `j` that a group `Γ` of integral automorphisms fixes is the monomial `f X ^ j`,
where `f` is a modular form of weight `k j` for `Γ` with a bounded Petersson norm. -/
theorem IsHomogeneous.exists_mem_boundedForms {Γ : Subgroup D.aut} (hF : IsHomogeneous j F)
    (fixes : ∀ γ ∈ Γ, autToRational γ • F = F) :
    ∃ f ∈ D.boundedForms Γ (k * j), HasValues F j f := by
  -- Write `F = f X ^ j`, with `f` extended to the Lie algebra. It is bounded by the definition of
  -- forms.
  obtain ⟨f₀, eq : monomial j f₀ = toPolynomial F⟩ := hF
  obtain ⟨f, hf, extension⟩ := exists_isHolomorphic_apply_eq f₀
  have values : HasValues F j f := fun z => by simp [evalForm, ← eq, extension]
  obtain ⟨C, le : ∀ y : D.domain,
      ‖((toPolynomial F).coeff j).1 y‖ * D.kernelMetric y ^ (k * j) ≤ C⟩ :=
    (mem_congruenceForms.1 F.2).2.1 j
  have bounded (y) (hy : y ∈ D.domain) : D.peterssonNorm (k * j) f y ≤ C := by
    simpa [peterssonNorm, ← eq, extension] using le ⟨y, hy⟩
  -- The inverse of `γ` fixes `F`, and it acts on `f` by `∣ γ`.
  have weight : D.HasWeight Γ (k * j) f := fun γ hγ y hy => by
    have slashed : HasValues F j (D.slash (k * j) (D.realMatrix γ) f) := by
      simpa only [inv_smul_eq_iff.2 (fixes γ hγ).symm]
        using! values.inv_smul_slash (autToRational γ)
    simpa using (slashed (⟨y, hy⟩, 1)).symm.trans (values _)
  exact ⟨f, ⟨hf, weight, C, bounded⟩, values⟩

/-- On the domain, a form of degree `j` that a group `Γ` of integral automorphisms fixes is an
automorphic form of weight `k j` for `Γ`. -/
theorem IsHomogeneous.formToHolomorphic_mem_formSpace {Γ : Subgroup D.aut} (hF : IsHomogeneous j F)
    (fixes : ∀ γ ∈ Γ, autToRational γ • F = F) :
    formToHolomorphic F ∈ D.formSpace Γ (k * j) :=
  have ⟨f, form, values⟩ := hF.exists_mem_boundedForms fixes
  ⟨f, boundedForms_le_automorphicForms form, funext fun y => by
    simpa [formToHolomorphic_apply] using! (values (y, 1)).symm⟩

/-- Forms of one degree that are independent over `ℚ̄` are independent over `ℂ`, as functions on the
domain. -/
theorem linearIndependent_formToHolomorphic {ι : Type} {F : ι → D.formRing k}
    (hF : ∀ i, IsHomogeneous j (F i)) (independent : LinearIndependent (algebraicClosure ℚ ℂ) F) :
    LinearIndependent ℂ (formToHolomorphic ∘ F) := by
  rw [linearIndependent_iff'] at independent ⊢
  intro s c zero i hi
  -- A relation on the domain holds on the cone, as all `F a` have the same degree.
  have relation (z) : ∑ a ∈ s, c a * evalForm z (F a) = evalForm (k := k) z 0 := by
    simpa [(hF _).evalForm_eq z.1 z.2, formToHolomorphic_apply, Finset.mul_sum, mul_left_comm]
      using congr(z.2 ^ j * ($zero).1 z.1)
  -- It descends, so each `ℚ̄`-linear form on `ℂ` kills its coefficients.
  refine (Module.forall_dual_apply_eq_zero_iff (algebraicClosure ℚ ℂ) _).1 fun π ↦ ?_
  exact independent s _ (by simpa using sum_dual_smul_eq relation π) i hi

/-- **Every form has a level**: for some `N > 0` it is fixed by the elements of the adelic Hecke
group that are congruent to `1` modulo `N`. -/
theorem exists_hasLevel (F : D.formRing k) : ∃ N, 0 < N ∧ HasLevel N F := by
  -- A neighbourhood of `1` fixes `F`, and it contains a level.
  have near : ∀ᶠ x : D.adelicClosure in 𝓝 1, x • F = F := by
    simpa only [one_smul] using (isLocallyConstant_adelic_smul F).eventually_eq 1
  exact D.adelicClosure.hasBasis_nhds_one_level.eventually_iff.1 near

/-- A form of degree `j` is `f X ^ j` for a form `f` of weight `k j` for some arithmetic group with
bounded Petersson norm (a cusp form if `k j > 0`). -/
theorem IsHomogeneous.exists_mem_forms (hF : IsHomogeneous j F) : ∃ (Γ : Subgroup D.aut)
    (_ : Γ.FiniteIndex), ∃ f ∈ D.boundedForms Γ (k * j), HasValues F j f :=
  have ⟨_, pos, level⟩ := exists_hasLevel F
  ⟨_, finiteIndex_congruenceSubgroup pos, hF.exists_mem_boundedForms ((hasLevel_iff pos).1 level)⟩

/-- Finitely many forms of degree `j` are `f_a X ^ j` with bounded forms `f_a` for one
arithmetic group. -/
theorem exists_forall_mem_boundedForms {ι : Type} [Finite ι] {F : ι → D.formRing k}
    (hF : ∀ a, IsHomogeneous j (F a)) : ∃ (Γ : Subgroup D.aut) (_ : Γ.FiniteIndex)
    (f : (Fin n → ℝ) → ι → ℂ), (∀ a, (f · a) ∈ D.boundedForms Γ (k * j)) ∧
      ∀ a, HasValues (F a) j (f · a) := by
  choose Γ index f form values using fun a ↦ (hF a).exists_mem_forms
  exact ⟨_, Subgroup.finiteIndex_iInf index, fun y a ↦ f a y,
    fun a ↦ boundedForms_anti (iInf_le _ a) (form a), values⟩

/-! ### The forms of a tower -/

/-- The ring of forms of a tower `T` of congruence quotients, in the weight of the coordinates of
its lowest model `T.baseModel`, of which the other quotients are covers. -/
abbrev formRing (T : D.CongruenceTower) : Type := D.formRing T.weight

/-- The algebraic integer `ζ` that generates the field of definition of the lowest model, as an
element of `ℚ̄`. It need not be a root of unity. -/
abbrev zeta (T : D.CongruenceTower) : algebraicClosure ℚ ℂ :=
  ⟨T.ζ, mem_algebraicClosure_iff'.2 T.isIntegral_ζ.tower_top⟩

/-- The generator `ζ` of the field of definition, as a constant in the ring of forms. -/
def zetaForm (T : D.CongruenceTower) : T.formRing := algebraMap _ _ T.zeta

end CongruenceTower

end HermitianDatum
