import Lib.Theta.Torus.Endomorphism
import Lib.LinearAlgebra.Small.Span
import Lib.Theta.Marking.Existence

/-!
# Fields of moduli and fields of definition of points

This file relates subgroups of `Aut ℂ` to the fields over which a principally polarised torus and
its points are defined. The torus is that of a point `τ` of Siegel space. A marking of `σ ∈ Aut ℂ`
(`IsMarking`) is a matrix over `ℤ̂` that gives the action of `σ` on torsion points, read off from
theta functions; `τ.levelStabilizer N` is the group of the `σ` with a marking from `τ` to `τ`
congruent to `1` modulo `N`, and its fixed field is the field of moduli of level `N`.

By the rigidity of level structures, a marking of a given `σ` between given tori is determined by
its reduction modulo any `n ≥ 3`
(`IsMarking.eq_of_reduce_eq`). The ratios of the theta constants with characteristics `l / M` lie in
the field of moduli of level `2 M²` (`hasRatiosIn_fieldOfModuli`). The torus is embedded in
projective space by the theta functions of level `4`, and markings congruent to `1` modulo
`2 · 4² = 32` do not permute them. So a subgroup `Aut(ℂ/k)` of `τ.levelStabilizer 32` fixes a point
(`fixedBy`) if and only if `k` contains the ratios of its coordinates
(`mem_fixedBy_fixingSubgroup_iff`). This is used for torsion fields and heights.

Reference: for the rigidity of level structures, Minkowski; Serre; Mumford, Abelian Varieties, 1970.
For fields of moduli, Igusa, Theta Functions, 1972; Shimura, On certain reciprocity-laws for theta
functions and modular forms, 1978.
-/

open Matrix ProfiniteInt NumberField Module

namespace SiegelSpace

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {σ : ℂ ≃+* ℂ} {τ τ' : SiegelSpace ι} {u u' : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt}
  {x x' : ι ⊕ ι → ℝ} {τ₁ : SiegelSpace ι'}

/-! ### Rigidity of markings -/

/-- Two markings of `σ` from `τ` to `τ'` that are congruent modulo some `n ≥ 3` are equal. -/
theorem IsMarking.eq_of_reduce_eq (hu : IsMarking σ τ τ' u) (hu' : IsMarking σ τ τ' u') {n : ℕ}
    [NeZero n] (hn : 3 ≤ n) (congr : u.map (reduce n) = u'.map (reduce n)) : u = u' := by
  -- Both `u'⁻¹ u` and `1` are markings of the identity congruent to `1` modulo `n`. By rigidity,
  -- every homomorphism intertwines them; take the identity map.
  have marking : IsMarking 1 τ τ (u'⁻¹ * u) := by simpa using hu.trans hu'.symm
  have eq_one : u'⁻¹ * u = 1 := by
    simpa using τ.isMarking_one.intertwines_of_reduce_eq_one marking hn (by simp)
      (map_reduce_inv_mul hu'.isUnit congr) (isComplexTorusHom_one _)
  rw [← one_mul u, ← hu'.mul_inv, mul_assoc, eq_one, mul_one]

/-- **Rigidity on points.** Let `σ` fix the tori of `τ` and `τ₁` with markings congruent to `1`
modulo `32`. Then `σ` commutes with every homomorphism `φ` between them: if `x'` is a conjugate of
`x`, then `φ x'` is a conjugate of `φ x`. -/
theorem IsConjugatePoint.mulVec_of_reduce_eq_one (hx : IsConjugatePoint σ τ τ u x x')
    (hu : IsMarking σ τ τ u) {u₁} (hu₁ : IsMarking σ τ₁ τ₁ u₁) (congr : u.map (reduce 32) = 1)
    (congr₁ : u₁.map (reduce 32) = 1) {φ}
    (hφ : IsComplexTorusHom τ.complexStructure τ₁.complexStructure φ) :
    IsConjugatePoint σ τ₁ τ₁ u₁ (φ.map (↑) *ᵥ x) (φ.map (↑) *ᵥ x') :=
  hx.mulVec hu hφ hφ (hu.intertwines_of_reduce_eq_one hu₁ (by decide) congr congr₁ hφ)

/-! ### Fields of definition -/

variable {M N : ℕ} [NeZero M] [NeZero N] {k : IntermediateField ℚ ℂ}

/-- Let `M` be a multiple of `largeThetaLevel`, and let the field `k` contain the `2 M²`-th roots of
unity and the ratios of the theta nulls of level `M` of `τ`. Then every automorphism of `ℂ` over `k`
fixes the torus with its structure of level `2 M`. -/
theorem fixingSubgroup_le_levelStabilizer (large : largeThetaLevel (Fintype.card ι) ∣ M)
    (root : thetaRootOfUnity M ∈ k)
    (ratios : HasRatiosIn k (τ.thetaNull M)) :
    fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ) ≤ τ.levelStabilizer (2 * M) :=
  fun _ fixes => exists_isMarking_of_map_thetaNull large (fixes ⟨_, root⟩) <|
    ratios.proportional_comp fixes

variable (τ N) in
/-- The field of moduli of level `N`: the subfield of `ℂ` fixed by the automorphisms that fix the
polarised torus of `τ` with its structure of level `N`. -/
noncomputable abbrev fieldOfModuli : IntermediateField ℚ ℂ :=
  FixedPoints.intermediateField (τ.levelStabilizer N)

/-- The ratios of the theta nulls of level `M` lie in the field of moduli of level `2 M²`. -/
theorem hasRatiosIn_fieldOfModuli : HasRatiosIn (τ.fieldOfModuli (2 * M ^ 2)) (τ.thetaNull M) :=
  fun c c' ⟨_, _, hu, congr⟩ => (hu.proportional_thetaNull congr).map_div_eq c c'

/-- In positive dimension, the field of moduli of level `2 M²` contains the `2 M²`-th roots of
unity. -/
theorem thetaRootOfUnity_mem_fieldOfModuli [Nonempty ι] :
    thetaRootOfUnity M ∈ τ.fieldOfModuli (2 * M ^ 2) := fun ⟨_, _, hu, congr⟩ =>
  (reduce_cyclotomic_eq_one_iff isPrimitiveRoot_thetaRootOfUnity).1
    (hu.reduce_cyclotomic_eq_one τ.isRiemannForm_neg_J.det_ne_zero congr)

/-- If a group contains the automorphisms of `ℂ` over `k`, then `k` contains its fixed field. For
example, if they fix the torus with its structure of level `N`, then `k` contains the field of
moduli of that level. -/
theorem _root_.fixedPoints_le_of_fixingSubgroup_le {H : Subgroup (ℂ ≃+* ℂ)}
    (le : fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ) ≤ H) :
    FixedPoints.intermediateField H ≤ k := fun _ fixed ↦
  k.mem_of_forall_ringEquiv_eq fun σ fixes ↦ fixed ⟨σ, le ((mem_fixingSubgroup_iff _).2 fixes)⟩

/-- The fixed field of a subgroup of `Aut ℂ` of finite index at most `d` is a number field of degree
at most `d`. -/
theorem _root_.numberField_fixedPoints {H : Subgroup (ℂ ≃+* ℂ)} {d : ℕ}
    (index : H.index ∈ Set.Icc 1 d) :
    NumberField (FixedPoints.intermediateField (F := ℚ) (E := ℂ) H) ∧
      finrank ℚ (FixedPoints.intermediateField (F := ℚ) (E := ℂ) H) ≤ d :=
  have : H.FiniteIndex := ⟨Nat.ne_zero_of_lt index.1⟩
  ⟨{}, (IntermediateField.finrank_fixedPoints_le_index H).trans index.2⟩

/-- A torus that is defined over a number field, with some level structure, has algebraic
moduli, as `Aut(ℂ/k)` has finite index `[k : ℚ]`. -/
theorem hasAlgebraicModuli_of_fixingSubgroup_le [FiniteDimensional ℚ k]
    (le : fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ) ≤ τ.levelStabilizer N) : τ.HasAlgebraicModuli :=
  hasAlgebraicModuli_of_finiteIndex le (finrank_pos.trans_eq (k.finrank_eq_index_fixingSubgroup _))

variable (M) in
/-- If `τ` has algebraic moduli, then all its level stabilizers have finite index, so the ratios of
its theta nulls of any level are algebraic numbers. -/
theorem HasAlgebraicModuli.hasRatiosIn (hτ : τ.HasAlgebraicModuli) :
    HasRatiosIn (algebraicClosure ℚ ℂ) (τ.thetaNull M) :=
  -- The index at level `2 M²` is finite (not `0`), at most a multiple of the index at level `1`.
  -- So the field of moduli of level `2 M²`, which contains the ratios, is a number field.
  have index :
      (τ.levelStabilizer (2 * M ^ 2)).index ∈ Set.Icc 1 (_ * (τ.levelStabilizer 1).index) :=
    index_levelStabilizer_mem_Icc_pow_mul _ ⟨hτ.index_ne_zero.bot_lt, le_rfl⟩
  have : NumberField (τ.fieldOfModuli (2 * M ^ 2)) := (numberField_fixedPoints index).1
  fun c c' => le_algebraicClosure ℚ ℂ _ (hasRatiosIn_fieldOfModuli c c')

/-! ### Points fixed by a group -/

variable {H : Subgroup (ℂ ≃+* ℂ)}

variable (τ H) in
/-- The group of the points of the torus, in real coordinates, that are fixed by `H`: each is its
own conjugate under every `σ ∈ H`, for every marking of `σ` from `τ` to `τ` congruent to `1` modulo
`32`. If `H = Aut(ℂ/k)` fixes the structure of level `32`, these are the points defined over `k`.
The modulus is `32 = 2 · 4²` because such a marking does not permute the theta functions of level
`4`. -/
def fixedBy : AddSubgroup (ι ⊕ ι → ℝ) :=
  .ofSub
    {x | ∀ σ ∈ H, ∀ u, IsMarking σ τ τ u → u.map (reduce 32) = 1 → IsConjugatePoint σ τ τ u x x}
    ⟨0, fun _ _ _ _ _ => isConjugatePoint_zero⟩
    fun _ hx _ hy σ hσ u hu congr => (hx σ hσ u hu congr).sub hu (hy σ hσ u hu congr)

/-- A smaller group fixes more points. -/
theorem fixedBy_anti {H' : Subgroup (ℂ ≃+* ℂ)} (le : H ≤ H') : τ.fixedBy H' ≤ τ.fixedBy H :=
  fun _ hx σ hσ => hx σ (le hσ)

/-- One marking decides: `H` fixes `x` if each `σ ∈ H` has some marking congruent to `1` modulo
`32` under which `x` is its own conjugate. By rigidity there is no other such marking. -/
theorem mem_fixedBy_of_exists_isMarking (fixed : ∀ σ ∈ H, ∃ u, IsMarking σ τ τ u ∧
    u.map (reduce 32) = 1 ∧ IsConjugatePoint σ τ τ u x x) : x ∈ τ.fixedBy H := by
  intro σ hσ u hu congr
  obtain ⟨v, hv, level, conj⟩ := fixed σ hσ
  rwa [hu.eq_of_reduce_eq hv (by decide) (congr.trans level.symm)]

/-- If `32 ∣ N`, a group that fixes the structure of level `N` fixes every `N`-torsion point
`l / N`. -/
theorem div_mem_fixedBy (le : H ≤ τ.levelStabilizer N) (dvd : 32 ∣ N) (l : ι ⊕ ι → ℤ) :
    (l · / N : _ → ℝ) ∈ τ.fixedBy H := by
  refine mem_fixedBy_of_exists_isMarking fun σ hσ => ?_
  obtain ⟨u, hu, level⟩ := le hσ
  exact ⟨u, hu, map_reduce_eq_one_of_dvd dvd level,
    hu.isConjugatePoint_div (by rw [MulVecModEq, level, one_mulVec])⟩

/-- Let `σ` have a marking from `τ` to `τ'`. If `σ⁻¹ ρ σ` fixes `τ` with its structure of level `N`,
then `ρ` fixes `τ'` with its structure of level `N`. -/
theorem IsMarking.mem_levelStabilizer_of_conj {ρ} (hu : IsMarking σ τ τ' u)
    (mem : σ⁻¹ * ρ * σ ∈ τ.levelStabilizer N) : ρ ∈ τ'.levelStabilizer N := by
  obtain ⟨w, hw, congr⟩ := mem
  -- The markings `w u⁻¹` of `σ⁻¹ ρ` and `u⁻¹` of `σ⁻¹`, from `τ'` to `τ`, are congruent.
  have marking : IsMarking (σ⁻¹ * ρ) τ' τ (w * u⁻¹) := by simpa using hu.symm.trans hw
  simpa using marking.inv_mul_mem_levelStabilizer hu.symm (by simp [congr])

variable (hx : x ∈ τ.fixedBy H)
include hx

/-- If `H` fixes `x`, and `x'` is a conjugate of `x` under `σ`, then every group `H'` with
`σ⁻¹ H' σ ⊆ H` fixes `x'`. -/
theorem IsConjugatePoint.mem_fixedBy (conj : IsConjugatePoint σ τ τ' u x x')
    (hu : IsMarking σ τ τ' u) {H'}
    (le : ∀ ρ ∈ H', σ⁻¹ * ρ * σ ∈ H) : x' ∈ τ'.fixedBy H' := by
  -- Let `w` mark `ρ ∈ H'`. Go from `x'` back to `x`, which `σ⁻¹ ρ σ` fixes, and on to `x'`.
  intro ρ hρ w hw congr
  have hv : IsMarking (σ⁻¹ * ρ * σ) τ τ (u⁻¹ * (w * u)) := (hu.trans hw).trans hu.symm
  have fixed := hx _ (le ρ hρ) _ hv (map_reduce_inv_mul hu.isUnit (by simp [congr]))
  have back : IsConjugatePoint σ⁻¹ τ' τ u⁻¹ x' x := conj.symm hu.inv_mul
  simpa [mul_assoc, (isUnit_iff_isUnit_det u).1 hu.isUnit] using
    back.trans hu.symm (hv.trans hu) (fixed.trans hv hu conj)

variable (le : H ≤ τ.levelStabilizer 32)
include le

/-- If `H` fixes the structure of level `32` and the point `x`, then the ratios of the projective
coordinates of `x` lie in the fixed field of `H`. -/
theorem hasRatiosIn_of_mem_fixedBy :
    HasRatiosIn (FixedPoints.intermediateField (F := ℚ) (E := ℂ) H) (τ.thetaBasis 4 x) := by
  rintro c c' ⟨σ, hσ⟩
  obtain ⟨u, hu, congr⟩ := le hσ
  exact ((hu.isConjugatePoint_iff_proportional dvd_rfl congr).1 (hx σ hσ u hu congr)).map_div_eq
    c c'

omit hx le in
/-- **Points defined over a field.** Let `Aut(ℂ/k)` fix the structure of level `32`. Then it fixes
`x` if and only if `k` contains the ratios of the projective coordinates of `x`. -/
theorem mem_fixedBy_fixingSubgroup_iff
    (le : fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ) ≤ τ.levelStabilizer 32) :
    x ∈ τ.fixedBy (fixingSubgroup _ (k : Set ℂ)) ↔ HasRatiosIn k (τ.thetaBasis 4 x) := by
  constructor
  · -- The ratios lie in the fixed field of `Aut(ℂ/k)`, which lies in `k`.
    intro fixed
    exact (hasRatiosIn_of_mem_fixedBy fixed le).mono (fixedPoints_le_of_fixingSubgroup_le le_rfl)
  · -- An automorphism `σ` over `k` fixes the ratios, hence the image of `x` in projective space.
    intro ratios σ fixes u hu congr
    have same : Proportional (τ.thetaBasis 4 x) (σ ∘ τ.thetaBasis 4 x) :=
      ratios.proportional_comp fixes
    exact (hu.isConjugatePoint_iff_proportional dvd_rfl congr).2 same

/-- If `H` fixes the structure of level `32` of `τ` and the point `x`, then it fixes the image of
`x` under every homomorphism `φ` to the torus of `τ₁`, in the sense of `fixedBy`: this concerns only
the `σ ∈ H` that also fix the structure of level `32` of `τ₁`. -/
theorem mulVec_mem_fixedBy {φ} (hφ : IsComplexTorusHom τ.complexStructure τ₁.complexStructure φ) :
    φ.map (↑) *ᵥ x ∈ τ₁.fixedBy H := by
  intro σ hσ u₁ hu₁ congr₁
  obtain ⟨u, hu, congr⟩ := le hσ
  exact (hx σ hσ u hu congr).mulVec_of_reduce_eq_one hu hu₁ congr congr₁ hφ

end SiegelSpace
