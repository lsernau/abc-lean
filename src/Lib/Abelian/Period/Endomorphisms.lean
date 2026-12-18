import Lib.Theta.SmallHeight.MatrixLemma
import Lib.Abelian.Period.Lemma
import Lib.Theta.Torus.Power
import Lib.Theta.Height.Canonical

/-!
# The endomorphism estimate of Masser and Wüstholz

This file bounds the endomorphism ring of a principally polarised abelian variety in terms of its
degree and height. The variety is the torus of a reduced point `τ` of Siegel space of dimension `g`,
and `End τ` is a ring of integer matrices of size `2 g`. Bounds are measured on a scale `σ`
(`GrowthScale`), where each step from `σ s` to `σ (s + 1)` allows raising to a power that depends on
the dimension; small means at most `σ (s + c)` with `c` constant.

If the degree of the field of moduli and the height of the theta constants are small, then `End τ`
has a small trace denominator `N`: the projection onto its span, orthogonal for `tr (x y)`, maps
integer matrices into `N⁻¹ End τ` (`endomorphism_estimate`). The degree and the height bound the
periods. The points of the power `A^{2g}` are square matrices, and the period lemma gives a small
multiple of the projection along the largest subtorus of trace zero. Its blocks are small
endomorphisms of `A` (`period_lemma_trace`). Its rows are small matrices whose commutant is `End τ`,
and Cramer's rule gives `N`. The blocks are also used in `Lib.Abelian.Height.LinearRelations`, the
denominator in `New.Shimura.CMTorsion` and `New.Abelian.FaltingsHeight`.

Masser and Wüstholz bound the discriminant of `End A` for the Rosati form `tr (x y†)` by a power of
the Faltings height. Here `N` kills the discriminant group, so the discriminant divides
`N ^ (4 g²)`; this last step is not needed and not formalised. The height is the theta height.

Reference: Masser, Wüstholz, Endomorphism estimates for abelian varieties, 1994, as in Bost,
Bourbaki 795, 1996, Thm 3.7; Gaudron, Rémond, Nouveaux théorèmes d'isogénie, 2023, Thm 1.9(3).
-/

open Matrix Module NumberField ProfiniteInt

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {σ : GrowthScale} {s : ℕ}

/-- The projection from a power of a torus to its `l`-th factor. -/
local notation:max "π " l:max => symplecticComap (ι × _) fun i ↦ (i, l)

/-- Let the torus `A` of `τ` have algebraic moduli, and let `p` be `n` times an orthogonal
projection of the power `A^κ` (`IsProjection`). Embed `A` as the factor `l`, apply `p` and project
to the factor `k`. This endomorphism of `A` maps a point of canonical height at most `t` to one of
height at most `n² t`. -/
theorem CanonicalHeightLE.block_mulVec {κ : Type} [Fintype κ] [DecidableEq κ] {x t}
    (hx : τ.CanonicalHeightLE x t) (hτ : τ.HasAlgebraicModuli) {p n}
    (hp : (τ.power κ).IsProjection p n) (k l : κ) :
    τ.CanonicalHeightLE ((π k * (p * (π l)†)).map (↑) *ᵥ x) (n * n * t) := by
  -- For each of the three maps `φ` the product `φ† φ` is a projection, of level `1` or `n²`.
  have power : (τ.power κ).HasAlgebraicModuli :=
    @Subgroup.finiteIndex_of_le _ _ _ _ hτ (τ.levelStabilizer_le_power 1)
  let i := (π l)†
  have one : τ.IsProjection (i† * i) 1 := by
    simpa [i, symplecticAdjoint_symplecticAdjoint, (τ.isPolarizedQuotient_summand l).mul_adjoint]
      using τ.isProjection_one
  have square : (τ.power κ).IsProjection (p† * p) (n * n) := by
    simpa only [hp.adjoint, hp.mul_self] using hp.nsmul hp.pos
  have included : (τ.power κ).CanonicalHeightLE (i.map (↑) *ᵥ x) t := by
    simpa using hx.mulVec (τ.isPolarizedQuotient_summand l).hom.symplecticAdjoint one hτ
  have projected : (τ.power κ).CanonicalHeightLE (p.map (↑) *ᵥ i.map (↑) *ᵥ x) (n * n * t) :=
    mod_cast included.mulVec hp.hom square power
  simpa [map_mul_intCast] using
    projected.mulVec (τ.isPolarizedQuotient_summand k).hom
      (τ.isPolarizedQuotient_summand k).isProjection power

/-- Multiplying on the right by the inclusion of the factor `l` of a power selects the columns that
belong to this factor. -/
theorem mul_symplecticAdjoint_summand {κ μ : Type} [Fintype κ] [DecidableEq κ]
    (X : Matrix μ (ι × κ ⊕ ι × κ) ℤ) (l) : X * (π l)† = X.submatrix id (powerSummand l) := by
  rw [symplecticAdjoint_symplecticComap, symplecticComap, transpose_submatrix, transpose_one]
  exact mul_submatrix_one (.refl _) _ X

variable (ι) in
/-- The trace as a row of small integers. Read a vector of `(ℝ^{2g})^{2g}`, with `g` the number of
elements of `ι`, as the square matrix whose column `l` is its component in the factor `l`. There is
a row `ℓ` of integers of absolute value at most `1` whose restriction to the factor `l`, along the
inclusion `(π l)†`, is the coordinate `l`. So `ℓ` adds up the diagonal entries. -/
theorem exists_trace_row : ∃ ℓ : Matrix Unit (ι × (ι ⊕ ι) ⊕ ι × (ι ⊕ ι)) ℤ,
    (∀ k q, |(ℓ k q : ℝ)| ≤ 1) ∧ ∀ l : ι ⊕ ι, ℓ * (π l)† = single () l 1 := by
  -- The coefficients are `1` on the diagonal, where the entry `l` of the column `l` stands.
  classical
  let ℓ : Matrix Unit (ι × (ι ⊕ ι) ⊕ ι × (ι ⊕ ι)) ℤ :=
    of fun _ q ↦ if ∃ l, q = powerSummand l l then 1 else 0
  refine ⟨ℓ, fun k q ↦ by simp [ℓ, apply_ite (|·| ≤ (1 : ℝ))], fun l ↦ ?_⟩
  -- The entry `j` of the column `l` is on the diagonal exactly if `l = j`.
  have entry (j) : ℓ () (powerSummand l j) = if l = j then 1 else 0 := by
    cases j <;> simp [ℓ, eq_comm]
  ext _ j
  simpa [mul_symplecticAdjoint_summand, single] using entry j

attribute [-simp] Fintype.sum_sum_type zsmul_eq_mul in
/-- **Small endomorphisms that separate vectors**, by the period lemma of Masser and Wüstholz
(`period_lemma`) for the trace, a linear form on the points of `A^{2g}`, which are real square
matrices of size `2 g`. There are `(2 g)²` endomorphisms `e k l` of `A` with the following
properties, in the order of the statement.
* Their entries are at most `σ (s + 35)`.
* They raise canonical heights from `σ s` to at most `σ (s + 35)`.
* They have no common kernel: if `e k l w = 0` for a real vector `w` and all `k`, `l`, then `w = 0`.
* Every endomorphism `φ` satisfies the linear equations `e k l φ = ∑ φ l i • e k i`.
The term `σ s` of the scale `σ` bounds the number of conjugates of `A` with its structure of level
`32`, the height of its theta constants of level `4` and the entries of its complex structure;
`σ.dim s` bounds the dimension of `A^{2g}`. -/
theorem period_lemma_trace (card_le : Fintype.card (ι × (ι ⊕ ι)) ≤ σ.dim s)
    (height_le : absLogHeight (τ.thetaNull 4) ≤ σ s)
    (entry_le : ∀ i j, |τ.complexStructure i j| ≤ σ s)
    (index : (τ.levelStabilizer 32).index ∈ Set.Icc 1 (σ s)) :
    ∃ e : ι ⊕ ι → ι ⊕ ι → Matrix _ _ ℤ,
      (∀ k l, e k l ∈ τ.endomorphismRing) ∧
      (∀ k l a j, (e k l a j).natAbs ≤ σ (s + 35)) ∧
      (∀ k l x, τ.CanonicalHeightLE x (σ s) →
        τ.CanonicalHeightLE ((e k l).map (↑) *ᵥ x) (σ (s + 35))) ∧
      (∀ w : _ → ℝ, (∀ k l, (e k l).map (↑) *ᵥ w = 0) → w = 0) ∧
      ∀ φ ∈ τ.endomorphismRing, ∀ k l, e k l * φ = ∑ i, φ l i • e k i := by
  -- A point of `P = A^{2g}` is a square matrix `m`. The `e k l` are the blocks of the projection
  -- `p` along the subtori of trace zero, which has `p (φ m) = p (m φ)`.
  have algebraic : τ.HasAlgebraicModuli := hasAlgebraicModuli_of_finiteIndex le_rfl index.1
  -- The power satisfies the same bounds with `σ (s + 2)`.
  let P := τ.power (ι ⊕ ι)
  have rank_le : Fintype.card (ι ⊕ ι) ≤ σ.dim s :=
    card_le.trans' (by simp [mul_add, add_le_add, Nat.le_mul_self])
  have null_le : absLogHeight (P.thetaNull 4) ≤ σ (s + 2) := by
    grw [funext (τ.thetaNull_power 4), absLogHeight_prod_le (algebraic.hasRatiosIn 4), height_le]
    small
  have power_le (i j) : |P.complexStructure i j| ≤ σ s := by
    rw [complexStructure_power]
    exact tensorOne_apply_induction (p := (|·| ≤ (σ s : ℝ))) (by simp) entry_le i j
  -- Let `c l` include `A` as the `l`-th column, and apply the period lemma to the trace `ℓ`.
  let c (l : ι ⊕ ι) := (π l)†
  have hom (l) : IsComplexTorusHom _ _ (c l) :=
    (τ.isPolarizedQuotient_summand l).hom.symplecticAdjoint
  obtain ⟨ℓ, ℓ_le, ℓ_eq : ∀ l, ℓ * c l = single () l 1⟩ := exists_trace_row ι
  -- The projection `p / n` fixes `ℓ`; its kernel is the largest subtorus on which `ℓ` vanishes. The
  -- period lemma costs `25` steps of the scale.
  obtain ⟨p, n, n_le : n ≤ σ (s + 2 + 25), hp, fixes : ℓ * p = n • ℓ,
      largest : ∀ f, IsComplexTorusHom _ _ f → ℓ * f = 0 → p * f = 0⟩ :=
    period_lemma (by small) null_le (by small) (fun k q ↦ (ℓ_le k q).trans (σ.one_le_cast _))
      (τ.levelStabilizer_le_power 32) ⟨index.1, by small [index.2]⟩
  -- The entries of `p` are small, as `n` and the complex structure are.
  have p_le : ∀ i j, (p i j).natAbs ≤ σ (s + 35) :=
    hp.natAbs_le_of_abs_complexStructure_le (by small) (by small) (by small)
  let e (k l : ι ⊕ ι) := π k * (p * c l)
  have block (k l) : e k l = p.submatrix (powerSummand k) (powerSummand l) := by
    simp only [e, c, mul_symplecticAdjoint_summand]
    exact one_submatrix_mul _ (.refl _) _
  refine ⟨e, fun k l ↦ (τ.isPolarizedQuotient_summand k).hom.mul (hp.hom.mul (hom l)),
    by simp [block, p_le], fun k l x hx ↦ ?_,
    fun w blocks ↦ funext fun l ↦ ?_, fun φ hφ k l ↦ ?_⟩
  · -- Heights grow by the factor `n²`.
    exact (hx.block_mulVec algebraic hp k l).trans_le (by small)
  · -- The matrix `p (c l w)` has the columns `e k l w`, so is zero, and its trace is `n w l`.
    have zero : (p * c l).map (↑) *ᵥ w = 0 := funext_powerSummand fun k ↦ by
      simpa only [e, map_mul_intCast, ← mulVec_mulVec, symplecticComap_mulVec] using! blocks k l
    have trace : ℓ * (p * c l) = n • single () l 1 := by rw [← ℓ.mul_assoc, fixes, ℓ.smul_mul, ℓ_eq]
    refine (mul_eq_zero_iff_left (Nat.cast_pos.2 hp.pos).ne').1 ?_
    calc n * w l = ((ℓ * (p * c l)).map (↑) *ᵥ w) () := by simp [trace, mulVec, dotProduct, single]
      _ = 0 := by rw [map_mul_intCast, ← mulVec_mulVec, zero, mulVec_zero, Pi.zero_apply]
  · -- If `m` has the one column `w`, in place `l`, then `f w = φ m - m φ` has trace zero: both
    -- terms of `ℓ f` are the row `l` of `φ`.
    let f := c l * φ - ∑ i, φ l i • c i
    have traceless : ℓ * f = 0 :=
      calc ℓ * f = single () l (1 : ℤ) * φ - ∑ i, φ l i • single () i 1 := by
            simp only [f, ℓ.mul_sub, ℓ.mul_sum, ℓ.mul_smul, ← ℓ.mul_assoc, ℓ_eq]
        _ = 0 := ext fun _ _ ↦ by simp [Matrix.sum_apply, single_apply]
    -- So `p` kills the image of `f`; take the component `k`.
    have zero : p * f = 0 := largest f (((hom l).mul hφ).sub (.sum_smul hom _)) traceless
    rw [p.mul_sub, sub_eq_zero] at zero
    calc e k l * φ = π k * (p * (c l * φ)) := by simp only [e, Matrix.mul_assoc]
      _ = π k * (p * ∑ i, φ l i • c i) := by rw [zero]
      _ = ∑ i, φ l i • e k i := by simp only [e, Matrix.mul_sum, Matrix.mul_smul]

attribute [-simp] Fintype.sum_sum_type zsmul_eq_mul in
/-- **Endomorphism estimate** (Masser and Wüstholz). The ring `End τ` has a polynomially bounded
denominator `N > 0`, a multiple of the exponent of its discriminant group: `N` times the projection
onto its span, orthogonal for `tr (x y)`, maps integer matrices into `End τ`. Here `τ` is a
reduced period matrix, and `σ s` bounds the degree of the field of moduli of level `32` and the
height of the theta constants of level `4`. The bound `N ≤ σ (s + 70)` stands for a power of `σ s`:
each step of the sequence `σ` allows an exponent `σ.dim`, which is at least `g` and is exponentiated
at each step: `2 ^ σ.dim t ≤ σ.dim (t + 1)` for all `t` (`hσ`). -/
theorem endomorphism_estimate (reduced : τ.IsReduced)
    (hσ : σ.DimAbsorbs (2 ^ ·)) (card_le : Fintype.card ι ≤ σ.dim s)
    (index : (τ.levelStabilizer 32).index ∈ Set.Icc 1 (σ s))
    (height_le : absLogHeight (τ.thetaNull 4) ≤ σ s) :
      ∃ N ≤ σ (s + 70), HasTraceDenominator τ.endomorphismRing N := by
  -- The entries of the complex structure `J` are small, by the matrix lemma.
  let J := τ.complexStructure
  have entry_le : ∀ i j, |J i j| ≤ σ (s + 20) :=
    reduced.abs_complexStructure_le_of_height_le card_le index height_le
  -- Of the `70` steps, `25` bound the hypotheses, `35` the `e k l` and `10` the denominator.
  obtain ⟨e, e_mem, e_le, -, separates, equations⟩ :=
    period_lemma_trace (s := s + 25) (by small) (by small) (by small) ⟨index.1, by small [index.2]⟩
  -- The equations characterise the endomorphisms: they make `e k l φ` complex linear, so `e k l`
  -- kills the commutator of `φ` with `J`.
  have converse (φ) (eq : ∀ k l, e k l * φ = ∑ i, φ l i • e k i) : φ ∈ τ.endomorphismRing := by
    have kills (w k l) : (e k l).map (↑) *ᵥ (J * φ.map (↑) - φ.map (↑) * J) *ᵥ w = 0 := by
      have product := IsComplexTorusHom.sum_smul (e_mem k) (φ l)
      rw [← eq, IsComplexTorusHom, map_mul_intCast, ← Matrix.mul_assoc, e_mem k l] at product
      simp [J, Matrix.mul_sub, ← Matrix.mul_assoc, product]
    exact sub_eq_zero.1 <| ext_iff_mulVec.2 fun w ↦ by simpa using separates _ (kills w)
  -- Read the rows of the `e k l` as small square matrices `r (k, a)`. The equations say that `φ`
  -- commutes with them.
  let r (a : (ι ⊕ ι) × (ι ⊕ ι)) := of (e a.1 · a.2)
  have commutant : Subring.centralizer (.range r) = τ.endomorphismRing := by
    ext φ
    refine Iff.trans ?_ ⟨converse φ, equations φ⟩
    rw [Subring.mem_centralizer_iff, Set.forall_mem_range, Prod.forall]
    refine forall_congr' fun k ↦ ?_
    simpa [r, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.sum_apply, -Sum.forall] using forall_comm
  -- The trace form is nondegenerate on this commutant, by the positivity of the Rosati involution.
  have adjoint_mem (z) (hz : z ∈ τ.endomorphismRing) : z† ∈ τ.endomorphismRing :=
    IsComplexTorusHom.symplecticAdjoint hz
  have regular :=
    eq_zero_of_forall_trace_mul_eq_zero adjoint_mem mul_mul_mem_spanOver_endomorphismRing
  have r_le (a l j) : (r a l j).natAbs ≤ σ (s + 60) := e_le a.1 l a.2 j
  rw [← commutant] at regular ⊢
  exact exists_hasTraceDenominator_centralizer (s := s + 60) (a := 1) (by small)
    (Set.forall_mem_range.2 (by simp [r_le])) regular

end SiegelSpace
