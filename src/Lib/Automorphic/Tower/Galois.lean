import Lib.Automorphic.Tower.Invariants
import Lib.Field.Automorphism.Complex

/-!
# Galois theory of the ring of forms

This file describes the complex points of the tower of congruence quotients of a hermitian symmetric
domain. Its bottom is the quotient by the principal congruence subgroup of level `M`, with `3 ∣ M`,
embedded in projective space by forms `θ` over `ℚ̄` that span the cusp forms of weight `k`: the
*lowest model* `P` (`IsPrincipal`). The ring `D.formRing k` of cusp forms over `ℚ̄` of all levels
and constants is acted on by the *adelic Hecke group*, the closure in `GL_n(𝔸_f)` of the rational
automorphisms of the domain. Two homomorphisms from the forms to an integral domain that lie in an
affine chart `θ₀ ≠ 0` of the atlas `Model.Atlas` and agree on `ℚ̄[θ]` differ by an element congruent
to `1` modulo `M` (`exists_mem_congruenceSubgroup_eq_apply_smul`). The reason is that these elements
form a compact group whose invariants lie in `ℚ̄[θ, 1 / θ₀]`. Hence a `ℚ̄`-algebra homomorphism to
`ℂ` in a chart is `F ↦ (x • F)(y, s)` with `x` adelic, `y` in the domain and `s ≠ 0`
(`exists_eq_evalForm_smul`). `Lib.Automorphic.Tower.Marking` uses this to let `Aut ℂ` act.

Reference: Milne, Introduction to Shimura varieties, 2005, Rem. 4.11(a), Prop. 4.19; Milne,
Canonical models of (mixed) Shimura varieties and automorphic vector bundles, 1990, II 10.1-10.2;
Piatetski-Shapiro, Shafarevich 1966.
-/

open Matrix FiniteAdele

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {P : D.Model} {k M : ℕ} {x : D.adelicClosure}
  {z z' : D.domain × ℂˣ}

/-- **Modular forms of all levels separate points with level structure.** Let the datum be faithful,
with models of weight `k` at all levels divisible by `3` and Hecke maps that detect levels
(`HasPrincipalModels`). Let `z = (y, s)` and `z' = (y', s')` be points of the domain paired with
nonzero scalars; a form `f` of weight `k j` has the value `s ^ j f(y)` at `z`. Let `x` lie in the
adelic closure of the rational automorphisms. Suppose that for one `c ≠ 0`, all forms `F` of each
weight `k j` satisfy `F(z') = c ^ j (x • F)(z)`. Then `x` is a rational automorphism, and it carries
`y'` to `y`. -/
theorem IsScalarMultiple.exists_eq_toAdelicClosure [h : D.HasPrincipalModels k]
    (multiple : IsScalarMultiple (k := k) ((evalForm z).compSMul x) (evalForm z')) :
    ∃ g, x = D.toAdelicClosure g ∧ g.1 • z'.1.1 = z.1 := by
  -- At every level some rational `g` congruent to `x` carries `z'` to `z`. It does not depend on
  -- the level, because the group of level `3` acts freely.
  have approximate {N} (three_dvd : 3 ∣ N) (pos : 0 < N) :
      ∃ g, x⁻¹ * D.toAdelicClosure g ∈ D.adelicClosure.level N ∧ g.1 • z'.1.1 = z.1 := by
    obtain ⟨Q, hQ⟩ := h.exists_isPrincipal three_dvd pos
    exact exists_ratAct_eq_of_proportional (P := Q) (multiple.proportional isHomogeneous_coord)
  obtain ⟨g, close, moves⟩ := approximate dvd_rfl three_pos
  refine ⟨g, inv_mul_eq_one.1 (Subtype.ext <|
    eq_one_of_forall_mem_congruenceSubgroup fun N pos ↦ ?_), moves⟩
  obtain ⟨g', close', moves'⟩ := approximate (dvd_mul_right 3 N) (by omega)
  have close₃ : x⁻¹ * D.toAdelicClosure g' ∈ D.adelicClosure.level 3 :=
    Subgroup.level_anti (dvd_mul_right 3 N) close'
  have level : D.toAdelicClosure (g⁻¹ * g') ∈ D.adelicClosure.level 3 := by
    simpa [mul_assoc] using mul_mem (inv_mem close) close₃
  have fixes : (g⁻¹ * g').1 • z'.1.1 = z'.1 := by simp [mul_smul, moves', ← moves]
  obtain rfl : g = g' := inv_mul_eq_one.1 (eq_one_of_ratAct_eq level fixes)
  exact Subgroup.level_anti (dvd_mul_left N 3) close'

variable [hP : P.IsPrincipal k M]

variable (P) in
/-- **The Hecke group of level `M` is transitive on the fibres over the lowest model.** If two
homomorphisms `χ`, `χ'` from the forms to an integral domain lie in an affine chart `θ₀ ≠ 0` of the
model and agree on the ring `ℚ̄[θ]` of its coordinates, then `χ' F = χ (x • F)` for all `F`, for
some adelic Hecke map `x` congruent to `1` modulo `M`. -/
theorem exists_mem_congruenceSubgroup_eq_apply_smul {L : Type} [CommRing L] [IsDomain L]
    {χ χ' : D.formRing k →+* L} (interior : ∃ J : P.Atlas k, χ (P.coord (J 0)) ≠ 0)
    (constants : ∀ a : algebraicClosure ℚ ℂ, χ' (algebraMap _ _ a) = χ (algebraMap _ _ a))
    (coords : ∀ i, χ' (P.coord i) = χ (P.coord i)) :
    ∃ x ∈ D.adelicClosure.level M, ∀ F, χ' F = χ (x • F) := by
  -- They agree on the invariants, whose parts are polynomials divided by powers of `θ₀`.
  obtain ⟨J, ne⟩ := interior
  set θ₀ := P.coord (J 0)
  have agree (F) (level : HasLevel M F) : χ' F = χ F := by
    have fixes : ∀ γ ∈ P.Γ, autToRational γ • F = F :=
      hP.group_eq ▸ (hasLevel_iff hP.level_pos).1 level
    refine mem_of_coeff_grading_mem (S := χ'.eqLocus χ) fun j : ℕ ↦ ?_
    let G := θ₀ ^ (j + 1) * (grading F).coeff j
    have mem : G ∈ Algebra.adjoin _ (Set.range P.coord) :=
      (isHomogeneous_coeff_grading F j).pow_mul_mem_adjoin J fun γ hγ ↦
        smul_coeff_grading (fixes γ hγ) j
    have product : χ' G = χ G := RingHom.eqOn_set_closure
      (Set.eqOn_union.2 ⟨Set.forall_mem_range.2 constants, Set.forall_mem_range.2 coords⟩)
      ((Algebra.adjoin_eq_ring_closure _).le mem)
    simpa [G, θ₀, coords, ne] using product
  exact RingHom.exists_mem_eq_comp_smul (isCompact_level hP.level_pos)
    isLocallyConstant_adelic_smul agree

variable (P) in
/-- Let `χ` be an injective homomorphism from the forms to an integral domain. If `χ'` agrees with
`χ` on the constants, and with the translate `F ↦ χ (x • F)` on the coordinates, then `χ'` is the
translate of `χ` by `x c` for some `c` congruent to `1` modulo `M`. -/
theorem exists_eq_apply_mul_smul_of_injective {L : Type} [CommRing L] [IsDomain L]
    {χ χ' : D.formRing k →+* L} (injective : Function.Injective χ)
    (constants : ∀ a : algebraicClosure ℚ ℂ, χ' (algebraMap _ _ a) = χ (algebraMap _ _ a))
    (coords : ∀ i, χ' (P.coord i) = χ (x • P.coord i)) :
    ∃ c ∈ D.adelicClosure.level M, ∀ F, χ' F = χ ((x * c) • F) := by
  -- The translate is injective, so it lies in a chart, and `x` fixes the constants.
  simpa only [mul_smul] using! exists_mem_congruenceSubgroup_eq_apply_smul P (χ := χ.compSMul x)
    (exists_chart_of_injective (injective.comp (MulAction.injective x)))
    (by simpa [adelic_smul_algebraMap] using constants) coords

variable (P) in
/-- Let the datum be faithful, with principal models and Hecke maps that detect levels
(`HasPrincipalModels`). Then an element of the adelic Hecke group fixes all coordinates of the
lowest model if and only if it is congruent to `1` modulo the level `M`. -/
theorem smul_coord_eq_iff_mem_congruenceSubgroup [h : D.HasPrincipalModels k] :
    (∀ i, x • P.coord i = P.coord i) ↔ x ∈ D.adelicClosure.level M := by
  refine ⟨fun fixes ↦ ?_, fun level i ↦ hasLevel_coord i x level⟩
  -- Take a point `y` that only `1 ∈ G(ℚ)` fixes. Some `g ∈ G(ℚ)` congruent to `x` fixes it.
  obtain ⟨y, hy, free⟩ := h.isFaithful.exists_injOn_ratAct
  obtain ⟨g, close, moves : g.1 • y = y⟩ := exists_ratAct_eq_of_proportional (P := P) (x := x)
    (z := (⟨y, hy⟩, 1)) (z' := (⟨y, hy⟩, 1)) (by simp [Function.comp_def, fixes, Proportional.rfl])
  obtain rfl : g = 1 := Subtype.ext (free g.2 (one_mem _) (by simpa))
  simpa using close

/-- A homomorphism that agrees with an injective one on the coordinates is injective, as the ring is
algebraic over `ℤ[θ]`. -/
theorem injective_of_coord_eq {L : Type} [CommRing L] {χ ξ : D.formRing k →+* L}
    (injective : Function.Injective ξ) (coords : ∀ i, χ (P.coord i) = ξ (P.coord i)) :
    Function.Injective χ := by
  -- On `A = ℤ[θ]` it is injective. A nonzero ideal of an algebraic extension meets `A`.
  let A := Algebra.adjoin ℤ (Set.range P.coord)
  have same : Set.EqOn χ.toIntAlgHom ξ.toIntAlgHom A :=
    AlgHom.eqOn_adjoin_iff.2 (Set.forall_mem_range.2 coords)
  algebraize [χ]
  exact Algebra.IsAlgebraic.injective_tower_top (R := A) _
    (injective.injOn.congr same.symm).injective

/-- A tuple that satisfies all relations over `ℚ̄` between the coordinates `θ`, and lies in a
chart, is a point of the cone over the model. -/
theorem mem_cone_of_specializesOver {v}
    (specializes : SpecializesOver (algebraicClosure ℚ ℂ) P.coord v)
    (interior : ∃ J : P.Atlas k, v (J 0) ≠ 0) : v ∈ P.cone := by
  obtain ⟨J, ne⟩ := interior
  refine hP.mem_cone J ne ?_
  -- If a complex equation of the cone failed at `v`, so would one over `ℚ̄`.
  refine mem_zeroLocus_vanishingIdeal_coneOver_iff.2 fun _ _ hq relation ↦ by_contra fun fails ↦ ?_
  obtain ⟨p, -, root, p_ne⟩ := exists_aeval_eq_zero (hasValues_coord (k := k)) hq relation fails
  exact p_ne (specializes p root)

/-- **Away from the cusps, every complex point of the ring of modular forms is an evaluation.** Let
`χ` be a `ℚ̄`-algebra homomorphism from the ring of forms of all levels to `ℂ`. Suppose that `χ`
lies in a chart of the model `P`. Then for each `N > 0` there are a
point `y` of the domain, a scalar `s ≠ 0` and an adelic element `x ≡ 1` modulo `N` such that
`χ F = s ^ j (x • F)(y)` for all forms `F` of each weight `k j`. In the statement, `w = (y, s)`. -/
theorem exists_eq_evalForm_smul {χ : D.formRing k →+* ℂ}
    (constants : ∀ a : algebraicClosure ℚ ℂ, χ (algebraMap _ _ a) = a)
    (interior : ∃ J : P.Atlas k, χ (P.coord (J 0)) ≠ 0) {N : ℕ} (pos : 0 < N) :
    ∃ w, ∃ x ∈ D.adelicClosure.level N, ∀ F, χ F = evalForm w (x • F) := by
  -- The coordinates of `χ` satisfy all relations, so they are those of a point `w` of the cone.
  obtain ⟨y', hy', s, s_ne, coords⟩ : χ ∘ P.coord ∈ P.cone :=
    mem_cone_of_specializesOver (.algHom_comp _ ⟨χ, constants⟩) interior
  let w : D.domain × ℂˣ := (⟨y', hy'⟩, .mk0 s s_ne)
  have same (i) : χ (P.coord i) = evalForm w (P.coord i) :=
    (congrFun coords i).trans (evalForm_coord w i).symm
  obtain ⟨x, -, eq : ∀ F, χ F = evalForm w (x • F)⟩ := exists_mem_congruenceSubgroup_eq_apply_smul
    P (by simpa only [same] using interior) (by simp [constants]) same
  -- Write `x = g c` with `g` rational and `c` of level `N`, and move `w` by `g⁻¹`.
  obtain ⟨g, c, hc, rfl⟩ := exists_eq_toAdelicClosure_mul x pos
  exact ⟨coneAct k g⁻¹ w, c, hc, by simp [eq, evalForm_coneAct, mul_smul]⟩

variable [h : D.HasPrincipalModels k]

/-- Assume `HasPrincipalModels`, and let a homomorphism from the forms to an integral domain lie in
a chart of the model. Then it has the same kernel as the evaluation `F ↦ (x • F)(y, s)`, for some
`y` in the domain, `s ≠ 0` and an adelic `x` congruent to `1` modulo the level `M`. -/
theorem exists_eq_zero_iff_evalForm_smul_eq_zero {L : Type} [CommRing L] [IsDomain L]
    {f : D.formRing k →+* L} (interior : ∃ J : P.Atlas k, f (P.coord (J 0)) ≠ 0) :
    ∃ w, ∃ x ∈ D.adelicClosure.level M, ∀ F, f F = 0 ↔ evalForm w (x • F) = 0 := by
  -- The image is countable. Embed it in `ℂ` and correct the constants.
  let constant := f.rangeRestrict.comp (algebraMap (algebraicClosure ℚ ℂ) _)
  have : CharZero f.range := charZero_of_injective_ringHom constant.injective
  obtain ⟨ι, injective⟩ := Complex.exists_ringHom_injective_of_mk_le_continuum (A := f.range)
    ((Set.countable_range f).le_aleph0.trans Cardinal.aleph0_le_continuum)
  obtain ⟨τ, hτ⟩ := Complex.exists_ringEquiv_apply_eq (ι.comp constant) (algebraMap _ ℂ)
  let χ := τ.toRingHom.comp (ι.comp f.rangeRestrict)
  have zero_iff (F) : f F = 0 ↔ χ F = 0 := by simp [χ, map_eq_zero_iff ι injective, Subtype.ext_iff]
  obtain ⟨w, x, hx, eq⟩ := exists_eq_evalForm_smul (χ := χ) hτ
    (by simpa only [ne_eq, zero_iff] using interior) hP.level_pos
  exact ⟨w, x, hx, fun F ↦ by rw [zero_iff, eq]⟩

variable (D k) in
/-- Let the datum be faithful, with principal models and Hecke maps that detect levels
(`HasPrincipalModels`). Then there is a point `(y, s)` at which no nonzero element of the ring of
forms over `ℚ̄` vanishes. -/
theorem exists_injective_evalForm :
    ∃ z : D.domain × ℂˣ, Function.Injective (evalForm (k := k) z) := by
  -- The ring of forms is a domain, so its identity map has the same kernel as some
  -- `F ↦ (x • F)(w)`. Since `x` acts bijectively, evaluation at `w` is injective as well.
  obtain ⟨P, hP⟩ := h.exists_isPrincipal dvd_rfl three_pos
  obtain ⟨w, x, -, zero_iff : ∀ F : D.formRing k, F = 0 ↔ evalForm w (x • F) = 0⟩ :=
    exists_eq_zero_iff_evalForm_smul_eq_zero (P := P) (f := .id (D.formRing k))
      (exists_chart_of_injective fun _ _ ↦ id)
  have translate : Function.Injective (evalForm (k := k) w ∘ (x • ·)) :=
    (injective_iff_map_eq_zero ((evalForm w).compSMul x)).2 fun F ↦ (zero_iff F).2
  exact ⟨w, translate.of_comp_right (MulAction.surjective x)⟩

end HermitianDatum.CongruenceTower
