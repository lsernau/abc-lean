import Lib.Abelian.Period.Lemma
import Lib.Theta.Height.Canonical
import Lib.Theta.Torus.Factor

/-!
# Points of very small height are torsion

This file proves that on a principally polarised abelian variety `A` of dimension `g` over a number
field `k`, the `k`-points of very small Néron–Tate height are torsion of bounded order. Let `X ≥ 2`
bound `[k : ℚ]`, the theta height of `A` and the entries of its complex structure. Then one integer
`N ≤ X ^ c` annihilates all `k`-points of height at most `X ^ (-c)`, where `c` depends only on `g`
(`HasDefinitionFieldOfSmallDegree.exists_nsmul_mem`). Here `A` is the torus `ℝ^{2g} / ℤ^{2g}` with
period matrix `τ`, and `k` is the fixed field of a group `E ≤ Aut ℂ` that fixes `A` with its
level-`32` structure. The statements write `σ s` for `X`, and later terms `σ (s + n)` of the
sequence `σ` (a `GrowthScale`) for its powers.

The proof pairs each point `x` with its complex conjugate `x̄` in `A × Ā`. These pairs form a real
subtorus, the *real diagonal*, and those over `k` are defined over a field of small degree. So a
small multiple of each pair of very small height lies in a complex subtorus of the real diagonal
(`exists_isProjection_of_conjugates_mem_torusKer`). But the real diagonal holds no complex line, as
`x ↦ x̄` is antilinear.

The Lang–Silverman inequality and the bounds for linear relations among points use this height gap.
-/

open Matrix ProfiniteInt NumberField Module AbsoluteValue

noncomputable section

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ τ' : SiegelSpace ι} {E G : Subgroup (ℂ ≃+* ℂ)}
  {σ : GrowthScale} {s : ℕ} {t : ℝ} {g : ℂ ≃+* ℂ}
  {u : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt}

/-! ### Tori with a field of definition of small degree -/

variable (τ E) in
/-- The points of the torus that are fixed by `E` (`fixedBy`) and have canonical height at most `t`.
If `E = Aut(ℂ/k)` fixes `τ` with its level-`32` structure, these are the points over `k` of
Néron–Tate height at most `t`. -/
def pointsOfHeightLE (t : ℝ) : Set (ι ⊕ ι → ℝ) := {x ∈ τ.fixedBy E | τ.CanonicalHeightLE x t}

variable (τ E σ s) in
/-- The standing hypothesis of the height estimates: the principally polarised abelian variety with
period matrix `τ`, with its level-`32` structure, has a *field of definition of small degree*: it is
defined over the fixed field of `E`, a number field of degree at most `σ s`. (This makes the theta
embedding of level `4` rational.) Here `σ` is a `GrowthScale`: increasing bounds `σ s` for sizes and
`σ.dim s` for exponents, with `σ s ^ σ.dim s ≤ σ (s + 1)`. Read `σ (s + n)` as a polynomial in the
degree. Its exponent depends only on `n` and the dimension, but is of Ackermann size in the
latter. -/
structure HasDefinitionFieldOfSmallDegree : Prop where
  /-- Every automorphism in `E` fixes the torus with its level-`32` structure. -/
  le : E ≤ τ.levelStabilizer 32
  /-- The scale grows so fast that `x ≤ σ.dim s'` implies `ack 5 x ≤ σ.dim (s' + 1)`, for every
  `s'`. This serves to bound the exponent and the theta level in Szpiro's inequality. -/
  dimAbsorbs : σ.DimAbsorbs (ack 5)
  /-- The dimension of the torus is at most `σ.dim s`. -/
  card_le_dim : Fintype.card ι ≤ σ.dim s
  /-- The index of `E` is finite and at most `σ s`. (Mathlib's index is `0` when it is infinite.) -/
  index_mem : E.index ∈ Set.Icc 1 (σ s)

namespace HasDefinitionFieldOfSmallDegree

variable (hτ : τ.HasDefinitionFieldOfSmallDegree E σ s)
include hτ

/-- The hypothesis passes to all later steps of the scale. -/
theorem add (n : ℕ) : τ.HasDefinitionFieldOfSmallDegree E σ (s + n) :=
  { hτ with
    card_le_dim := σ.le_dim_of_level_le hτ.card_le_dim le_self_add
    index_mem := Set.Icc_subset_Icc_right (σ.mono le_self_add) hτ.index_mem }

/-- If `0 < N ≤ σ s`, the group that fixes `τ` with its level-`N` structure has finite index at
most `σ (s + 8)` in `Aut ℂ`. -/
theorem index_levelStabilizer_mem {N : ℕ} [NeZero N] (N_le : N ≤ σ s) :
    (τ.levelStabilizer N).index ∈ Set.Icc 1 (σ (s + 8)) :=
  index_levelStabilizer_mem_Icc_size (r := 0) hτ.dimAbsorbs.two_pow_of_ack hτ.card_le_dim
    (Subgroup.index_mem_Icc_of_le hτ.le hτ.index_mem) N_le

/-- The polarised torus has finitely many conjugates under `Aut ℂ`. -/
theorem hasAlgebraicModuli : τ.HasAlgebraicModuli :=
  hasAlgebraicModuli_of_finiteIndex hτ.le hτ.index_mem.1

end HasDefinitionFieldOfSmallDegree

/-! ### The product of a torus and its conjugate -/

/-- An automorphism of `ℂ` that fixes two tori with their structures of level `N` fixes their
product with its structure of level `N`. -/
theorem levelStabilizer_inf_le {N : ℕ} [NeZero N] :
    τ.levelStabilizer N ⊓ τ'.levelStabilizer N ≤ (τ.prod τ').levelStabilizer N :=
  fun _ ⟨⟨_, hu, congr⟩, _, hu₁, congr₁⟩ =>
    ⟨_, hu.prod hu₁, map_directSum_eq_one congr congr₁⟩

/-- The projection from a product of two tori to its first factor. -/
local notation "π" => symplecticComap (ι ⊕ ι) Sum.inl

/-- The projection from a product of two tori to its second factor. -/
local notation "π'" => symplecticComap (ι ⊕ ι) Sum.inr

/-- A group that fixes two points, and their tori with the level-`32` structures, fixes the pair. -/
theorem pair_mem_fixedBy {x x'} (hx : x ∈ τ.fixedBy G) (hx' : x' ∈ τ'.fixedBy G)
    (le : G ≤ τ.levelStabilizer 32) (le' : G ≤ τ'.levelStabilizer 32) :
    pair x x' ∈ (τ.prod τ').fixedBy G := by
  -- The pair is the sum of the images of the points under the two inclusions.
  have sum : π†.map (↑) *ᵥ x + π'†.map (↑) *ᵥ x' = pair x x' := by
    simpa [Matrix.map_add, map_mul_intCast, add_mulVec, ← mulVec_mulVec] using
      congr(($symplecticAdjoint_proj_mul_proj_add).map ((↑) : ℤ → ℝ) *ᵥ pair x x')
  exact sum ▸ add_mem (mulVec_mem_fixedBy hx le isComplexTorusHom_fst.symplecticAdjoint)
    (mulVec_mem_fixedBy hx' le' isComplexTorusHom_snd.symplecticAdjoint)

/-- Let `τ` have algebraic moduli, and let `τ'` be its conjugate under an automorphism `g` of `ℂ`,
which acts on torsion by `u` (`IsMarking`). Then the height of the theta nulls of level four of
`τ × τ'` is at most twice that of `τ`. -/
theorem IsMarking.absLogHeight_thetaNull_prod_le (hu : IsMarking g τ τ' u)
    (hτ : τ.HasAlgebraicModuli) :
    absLogHeight ((τ.prod τ').thetaNull 4) ≤ 2 * absLogHeight (τ.thetaNull 4) := by
  -- Up to a factor, the largest theta constant of the product at a place `w` is the product of
  -- those of `τ` at `w` and at `w ∘ g`.
  obtain ⟨κ, conjugate⟩ := hu.exists_logMaxTheta_eq (M := 4) (by decide)
  -- Apply the comparison of conjugate points at the origin, where `g (f 0) = 1 * f' 0`.
  have origin (w : AbsoluteValue ℂ ℝ) : τ.logMaxTheta (w.comp g.toRingHom.injective) 4 0 =
      Real.log (w κ) + τ'.logMaxTheta w 4 0 := by
    simpa using conjugate one_ne_zero (fun _ _ _ _ conj ↦ conj.apply_zero.trans (one_mul _).symm) w
  have eq (w) : (τ.prod τ').logMaxTheta w 4 0 = τ.logMaxTheta w 4 0 +
      τ.logMaxTheta (w.comp g.toRingHom.injective) 4 0 + Real.log (w κ⁻¹) := by
    rw [← pair_zero, logMaxTheta_pair (by decide), origin]
    simp [add_assoc]
  -- The three terms have degrees at most `h`, `h` and `0`, for the height `h` of `τ`.
  have nulls : arithmeticPlaces.DegreeLE (τ.logMaxTheta · 4 0) (absLogHeight (τ.thetaNull 4)) :=
    (hasDegree_logMaxTheta_zero hτ 4).upper
  have degree : arithmeticPlaces.DegreeLE ((τ.prod τ').logMaxTheta · 4 0)
      (2 * absLogHeight (τ.thetaNull 4)) := by
    simpa only [eq, two_mul, add_zero] using!
      (nulls.add (nulls.comp g)).add (degreeLE_log κ⁻¹)
  -- The theta nulls are bounded by their maximum at each place, so the degree bounds the height.
  simpa using degree.absLogHeight_le
    (fun w _ ↦ apply_unitaryThetaVector_le_exp_logMaxTheta _ w 0)
    (unitaryThetaVector_ne_zero _ (by decide) 0)

/-- The group of the conjugate pairs over a group `Γ` of points of `τ`: the points `(a, a')` of
`τ × τ'` with `a ∈ Γ` and `a'` the image of `a` under the automorphism `g` of `ℂ`, which carries `τ`
to `τ'` and acts on torsion by `u`. It is the graph of `g` on `Γ`. -/
def IsMarking.conjugatePairs (hu : IsMarking g τ τ' u) (Γ : AddSubgroup (ι ⊕ ι → ℝ)) :
    AddSubgroup ((ι ⊕ ι) ⊕ ι ⊕ ι → ℝ) :=
  .ofSub {z | ∃ a ∈ Γ, ∃ a', IsConjugatePoint g τ τ' u a a' ∧ pair a a' = z}
    ⟨0, 0, Γ.zero_mem, 0, isConjugatePoint_zero, pair_zero⟩ <| by
      rintro _ ⟨a, mem_a, a', ha, rfl⟩ _ ⟨b, mem_b, b', hb, rfl⟩
      exact ⟨a - b, sub_mem mem_a mem_b, a' - b', ha.sub hu hb, by simp [eq_add_neg_iff_add_eq]⟩

/-- **Degree bounds pass to the product with a conjugate.** Let `A`, with period matrix
`τ` and its level-`32` structure, be fixed by a group `E ≤ Aut ℂ` of index at most `σ s`. Let
`g ∈ G ≤ Aut ℂ` carry `A` to `A'`, with period matrix `τ'`, acting by the matrix `u` on torsion.
Then some group `E'` of index at most `σ (s + 1)` fixes `A × A'` with its level-`32` structure, and
`E' ⊓ G` fixes the pairs `(a, g a)` over the points `a` that `E ⊓ G` fixes. -/
theorem HasDefinitionFieldOfSmallDegree.exists_prod_conjugate
    (hτ : τ.HasDefinitionFieldOfSmallDegree E σ s) (hu : IsMarking g τ τ' u) (hg : g ∈ G) :
    ∃ E', (τ.prod τ').HasDefinitionFieldOfSmallDegree E' σ (s + 1) ∧
      hu.conjugatePairs (τ.fixedBy (E ⊓ G)) ≤ (τ.prod τ').fixedBy (E' ⊓ G) := by
  -- Take `E ∩ g E g⁻¹`.
  let E' := E ⊓ E.comap (MulAut.conj g).symm.toMonoidHom
  have left : E' ≤ τ.levelStabilizer 32 := inf_le_of_left_le hτ.le
  have right : E' ≤ τ'.levelStabilizer 32 := fun ρ hρ => hu.mem_levelStabilizer_of_conj (hτ.le hρ.2)
  have index : E'.index ∈ Set.Icc 1 (σ s * σ s) :=
    E.index_inf_mem_Icc hτ.index_mem (E.index_comap_mem_Icc _ hτ.index_mem)
  have product : (τ.prod τ').HasDefinitionFieldOfSmallDegree E' σ (s + 1) :=
    { le := (le_inf left right).trans levelStabilizer_inf_le
      dimAbsorbs := hτ.dimAbsorbs
      card_le_dim := by small [hτ.card_le_dim]
      index_mem := Set.Icc_subset_Icc_right (by small) index }
  -- The group fixes both points, so it fixes the pair.
  refine ⟨E', product, ?_⟩
  rintro _ ⟨a, fixed, a', conj, rfl⟩
  have first : a ∈ τ.fixedBy (E' ⊓ G) := fixedBy_anti (inf_le_inf_right G inf_le_left) fixed
  have second : a' ∈ τ'.fixedBy (E' ⊓ G) := conj.mem_fixedBy fixed hu fun ρ hρ =>
    ⟨hρ.1.2, G.mul_mem (G.mul_mem (G.inv_mem hg) hρ.2) hg⟩
  exact pair_mem_fixedBy first second (inf_le_of_left_le left) (inf_le_of_left_le right)

/-! ### The height gap -/

/-- The matrix `diag(1, -1)` of complex conjugation, from the torus of `τ` to that of `-τ̄`. In the
coordinates `z = τ a + b` it is `z ↦ -z̄`, which is conjugation up to the automorphism `-1`. -/
local notation "D" => (fromBlocks 1 0 0 (-1) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)

/-- The pair of a point `x` and its complex conjugate `D x` lies in the real diagonal, the kernel of
`(x, y) ↦ x - D y`, because `D` is an involution. -/
theorem pair_conj_mem_torusKer (x : ι ⊕ ι → ℝ) :
    pair x ((D).map (↑) *ᵥ x) ∈ (π - D * π').torusKer := by
  have involution : (D).map ((↑) : ℤ → ℝ) *ᵥ (D).map (↑) *ᵥ x = x := by
    simp [fromBlocks_map, fromBlocks_mulVec, Matrix.map_neg, neg_mulVec]
  exact ⟨0, by simp [Matrix.map_sub, map_mul_intCast, involution, -mulVec_mulVec]⟩

/-- **An endomorphism into the real diagonal has first component zero.** Let `π`, `π'` be the
projections of the product of `τ` and its complex conjugate `-τ̄` (`negConj`), and `D = diag(1, -1)`
the matrix of conjugation. The real diagonal is the kernel of `ψ = π - D π'`, the map
`(x, y) ↦ x - D y`. If an endomorphism `p` of the product has `ψ p = N ψ`, so that `p - N` has its
values in the real diagonal, then `π p = N π`: the first component of `p - N` is zero. -/
theorem fst_mul_eq_nsmul {p} {N : ℕ} (hp : p ∈ (τ.prod τ.negConj).endomorphismRing)
    (fixes : (π - D * π') * p = N • (π - D * π')) : π * p = N • π := by
  -- As maps to `τ`, `(x, y) ↦ x` is linear and `(x, y) ↦ D y` is antilinear. They agree on the
  -- values of `p - N`, so the first component of `p - N` is both linear and antilinear.
  let j := (τ.prod τ.negConj).complexStructure
  have linear : IsComplexTorusHom j τ.complexStructure (π * p - N • π) :=
    (isComplexTorusHom_fst.mul hp).sub (isComplexTorusHom_fst.smul N)
  have conj : IsComplexTorusHom j (-τ.complexStructure) (D * π') :=
    τ.isComplexTorusHom_negConj.mul isComplexTorusHom_snd
  have antilinear : IsComplexTorusHom j (-τ.complexStructure) (D * π' * p - N • (D * π')) :=
    (conj.mul hp).sub (conj.smul N)
  have agree : π * p - N • π = D * π' * p - N • (D * π') := by
    rwa [Matrix.sub_mul, smul_sub, sub_eq_sub_iff_sub_eq_sub] at fixes
  rw [← agree] at antilinear
  exact sub_eq_zero.1 (linear.eq_zero_of_antilinear antilinear τ.complexStructure_mul_self)

/-- A bound for the entries of the complex structure of `τ` is one for those of `τ × (-τ̄)`. -/
theorem abs_complexStructure_prod_negConj_le (le : ∀ i j, |τ.complexStructure i j| ≤ σ s) (i j) :
    |(τ.prod τ.negConj).complexStructure i j| ≤ σ s := by
  -- The complex structures `j` of `τ` and `j'` of `-τ̄` have the same entries up to sign, since
  -- `-j D = D j'` and `D` is diagonal with entries `±1`.
  have same (i j) : |τ.negConj.complexStructure i j| = |τ.complexStructure i j| := by
    let D' : Matrix _ _ ℝ := (D).map (↑)
    have entry : (D' * τ.negConj.complexStructure) i j = (-τ.complexStructure * D') i j :=
      congrFun₂ τ.isComplexTorusHom_negConj.symm i j
    rcases i with i | i <;> rcases j with j | j <;>
      simpa [D', Matrix.mul_apply, Matrix.one_apply, apply_ite] using congrArg abs entry
  -- The structure of the product is block diagonal, with the blocks `j` and `j'`.
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [complexStructure_prod, directSum_apply, same, le]

/-- **Points of very small height are torsion.** Let the torus `τ` be defined over the fixed field
`k` of `E`. Let `σ s`, a term of a `GrowthScale`, bound the degree of `k`, the entries of the
complex structure and the height of the theta constants of level `4`. Let the dimension be at
most `σ.dim s`, and let `σ.dim` absorb `ack 5` (`HasDefinitionFieldOfSmallDegree`). Then one integer
`1 ≤ N ≤ σ (s + 40)` kills all points `x` over `k` of canonical height at most
`t ≤ 1 / σ (s + 40)`: the vector `N x` lies in the lattice. -/
theorem HasDefinitionFieldOfSmallDegree.exists_nsmul_mem
    (hτ : τ.HasDefinitionFieldOfSmallDegree E σ s) (height_le : absLogHeight (τ.thetaNull 4) ≤ σ s)
    (entry_le : ∀ i j, |τ.complexStructure i j| ≤ σ s) (tiny : σ (s + 40) * t ≤ 1) :
    ∃ N ∈ Set.Icc 1 (σ (s + 40)), ∀ x ∈ τ.pointsOfHeightLE E t, N • x ∈ intVectors _ := by
  -- The pairs `(x, D x)` on the product `P` are fixed by a group `E'`. All bounds hold for `P` and
  -- `E'` with `σ (s + 9)`.
  let P := τ.prod τ.negConj
  obtain ⟨E', hP : P.HasDefinitionFieldOfSmallDegree E' σ (s + 9), pairs⟩ :=
    (hτ.add 8).exists_prod_conjugate τ.isMarking_conj (Subgroup.mem_top _)
  replace tiny : t + t ≤ 1 / σ (s + 39) :=
    calc t + t ≤ 2 * (1 / σ (s + 40)) := by grw [two_mul, (le_div_iff₀' (σ.cast_pos _)).2 tiny]
      _ ≤ 1 / σ (s + 39) := σ.mul_div_le zero_le_one (by small) (by omega)
  have null_le : absLogHeight (P.thetaNull 4) ≤ σ (s + 9) :=
    calc absLogHeight (P.thetaNull 4) ≤ 2 * σ s := by
          grw [τ.isMarking_conj.absLogHeight_thetaNull_prod_le hτ.hasAlgebraicModuli, height_le]
      _ ≤ σ (s + 9) := by small
  -- The pairs form the real diagonal, the kernel of `ψ (x, y) = x - D y`. So there is a small
  -- projection `p` whose kernel lies in the real diagonal and that kills the low points all of
  -- whose conjugates under `E'` lie there.
  let ψ := π - D * π'
  have ψ_le (k i) : |(ψ k i : ℝ)| ≤ σ (s + 9) := by
    -- The entries are `0` and `±1`.
    rcases k with k | k <;> rcases i with (i | i) | (i | i) <;>
      simp [ψ, symplecticComap, Matrix.mul_apply, Matrix.one_apply, σ.one_le,
        apply_ite (|·| ≤ (σ (s + 9) : ℝ))]
  obtain ⟨p, N, N_le : N ≤ σ (s + 34), hp, fixes : ψ * p = N • ψ,
      kills : ∀ z ∈ P.conjugatesIn E' ψ.torusKer,
        P.CanonicalHeightLE z (1 / σ (s + 39)) → z ∈ p.torusKer⟩ :=
    exists_isProjection_of_conjugates_mem_torusKer hP.card_le_dim null_le
      (abs_complexStructure_prod_negConj_le (by small)) ψ_le hP.le hP.index_mem
  -- The pair `z` of a point `x` lies in the real diagonal and is its own conjugate, so `p` kills
  -- it.
  refine ⟨N, ⟨hp.pos, by small⟩, fun x hx => ?_⟩
  let z := pair x ((D).map (↑) *ᵥ x)
  have real : z ∈ ψ.torusKer := pair_conj_mem_torusKer x
  have conj := τ.isConjugatePoint_conj x
  have fixed : z ∈ P.fixedBy (E' ⊓ ⊤) := pairs ⟨x, fixedBy_anti inf_le_left hx.1, _, conj, rfl⟩
  have conjugates : z ∈ P.conjugatesIn E' ψ.torusKer :=
    fun g hg u hu congr => ⟨z, real, fixed g ⟨hg, trivial⟩ u hu congr⟩
  have low : P.CanonicalHeightLE z (t + t) :=
    hx.2.pair (conj.canonicalHeightLE τ.isMarking_conj hx.2)
  have killed : z ∈ p.torusKer := kills z conjugates (low.trans_le tiny)
  -- So `p z` is a period, and its first component is `N x`.
  have period : z ∈ (π * p).torusKer := torusKer_le_torusKer_mul π p killed
  have multiple : N • z ∈ (π).torusKer := by
    rwa [fst_mul_eq_nsmul hp.hom fixes, mem_torusKer_nsmul] at period
  simpa [z, -nsmul_eq_mul] using multiple

end SiegelSpace

