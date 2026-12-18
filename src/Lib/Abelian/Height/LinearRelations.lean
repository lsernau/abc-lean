import Lib.Abelian.Period.Endomorphisms
import Lib.Abelian.Height.TinyHeightTorsion
import Lib.GeometryOfNumbers.SmallKernel

/-!
# Linear relations among points of small height on an abelian variety

This file bounds the endomorphisms that define the least torsion coset through a rational point of
an abelian variety, a known result in effective form. Let `A` be the principally polarised complex
torus of a point `τ` of Siegel space; its points are real vectors modulo the integer vectors, its
endomorphisms integer matrices. *Rational* means fixed by a group `E` of automorphisms of `ℂ` over
whose fixed field `A` and its level-`32` structure are defined (`HasDefinitionFieldOfSmallDegree`).
Bounds are levels `σ s` of a scale `σ`, a fast-growing sequence of integers (`GrowthScale`); here `σ
s` bounds the degree of the field and `σ.dim s` the dimension `g` of `A`. *Small* means at most
`σ (s + c)` for a numeral `c`; read it as a polynomial in `σ s`, with an exponent of Ackermann size
in `g`.

Let the height of `τ`, the matrix of its complex structure and the Néron–Tate height of a rational
point `x` be small. Then the least torsion coset through `x` has small generators and small order
(`HasDefinitionFieldOfSmallDegree.exists_least_torsion_coset`). The period lemma gives small
endomorphisms. They map `x` to points of small height, and the rows of an endomorphism that makes
`x` torsion give relations among these, up to torsion. Rational points of very small height are
torsion of small order, so small relations span all relations over `ℚ`. Hence the small
endomorphisms that kill `x` cut out the direction of the coset.
The period bound (`New.Mixed.Heights.PeriodBound`) uses this.

Reference: Habegger, Pila, O-minimality and certain atypical intersections, arXiv 1409.0771, Prop.
9.1, Lemmas 9.4, 9.5, Thm 9.2 (Masser, Small values…); Masser, Linear relations on algebraic groups,
1988, Thm E (elliptic).
-/

open Matrix NumberField Module

namespace SiegelSpace

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {τ : SiegelSpace ι} {σ : GrowthScale}
  {s : ℕ} {E : Subgroup (ℂ ≃+* ℂ)} {z : κ → ι ⊕ ι → ℝ}

variable (hτ : τ.HasDefinitionFieldOfSmallDegree E σ s)
    (small : ∀ i j, |τ.complexStructure i j| ≤ σ s)
  (null_le : absLogHeight (τ.thetaNull 4) ≤ σ s)
include hτ small null_le

/-- **Small relations among points of small height** (Masser). Let the points `z a` of the torus of
`τ` be rational (fixed by `E`), of height at most `σ s`, and at most `σ.dim s` in number, the bound
for dimensions at that level of the scale `σ`. Let `σ s` also bound the degree (with the other
conditions of `HasDefinitionFieldOfSmallDegree`), the entries of the complex structure and the theta
height of `τ`. A *relation* among them is an integer vector `c` such that `∑ c a • z a` is an
integer vector, so zero on the torus. If the relations with entries at most `σ (s + 47)` hold among
some real vectors `w a`, then so does every `c` that makes `∑ c a • z a` torsion. The numeral adds
up the steps of the sequence `σ` lost in the lower bound for heights and in Masser's lemma. -/
theorem HasDefinitionFieldOfSmallDegree.sum_smul_eq_zero_of_small_relations {w : κ → ι ⊕ ι → ℝ}
    (card_le : Fintype.card κ ≤ σ.dim s) (low : ∀ a, z a ∈ τ.pointsOfHeightLE E (σ s))
    (zero : ∀ c : κ → ℤ, ∑ a, c a • z a ∈ intVectors _ → (∀ a, (c a).natAbs ≤ σ (s + 47)) →
      ∑ a, c a • w a = 0)
    {c : κ → ℤ} (torsion : IsTorsionPoint (∑ a, c a • z a)) : ∑ a, c a • w a = 0 := by
  -- The points `Z c = ∑ c a • z a` are rational, and `Λ` is the group of relations. By the height
  -- gap one small `e` kills the points of height at most `t`.
  let Z := (Fintype.linearCombination ℤ z).toAddMonoidHom
  let Λ := (intVectors _).comap Z
  let t : ℝ := 1 / σ (s + 40)
  obtain ⟨e, ⟨e_pos, e_le⟩, kills : ∀ x ∈ τ.pointsOfHeightLE E t, e • x ∈ intVectors _⟩ :=
    hτ.exists_nsmul_mem null_le small (mul_one_div_cancel (σ.cast_pos _).ne').le
  have gap {c} (tiny : τ.CanonicalHeightLE (Z c) t) : e • c ∈ Λ := by
    rw [AddSubgroup.mem_comap, map_nsmul]
    exact kills _ ⟨sum_mem fun a _ ↦ zsmul_mem (low a).1 (c a), tiny⟩
  -- The hypothesis of Masser's lemma: if `N c - d` is a relation, with `d` much smaller than `N`,
  -- then a small multiple of `c` is a relation.
  have isolated (c d : κ → ℤ) (N : ℕ) (pos : 0 < N) (near : N • c - d ∈ Λ)
      (d_le : ∀ a, (|d a| : ℝ) ≤ N / σ (s + 43)) : ∃ e ∈ Set.Icc 1 (σ (s + 43)), e • c ∈ Λ := by
    -- Up to a period `l` the point `N • Z c` is `∑ d a • z a`. The triangle inequality bounds its
    -- height by `N² t`, so `Z c` has height at most `t`.
    obtain ⟨l, l_eq : (↑) ∘ l = Z (N • c - d)⟩ := near
    have split : N • Z c = ∑ a, d a • z a + (↑) ∘ l := by
      rw [l_eq, map_sub, map_nsmul]
      exact (add_sub_cancel (Z d) _).symm
    let u : ℝ := (N / σ (s + 43)) ^ 2 * σ s
    have term (a) : τ.CanonicalHeightLE (d a • z a) u := by
      refine ((low a).2.zsmul _).trans_le ?_
      grw [← sq_abs, d_le]
    have triangle : τ.CanonicalHeightLE (N • Z c) (Fintype.card κ ^ 2 * u) := by
      rw [split]
      exact .add_torsion (.sum hτ.hasAlgebraicModuli term) (isTorsionPoint_intCast l)
    have cleared : Fintype.card κ ^ 2 * σ s * σ (s + 40) ≤ σ (s + 43) ^ 2 :=
      (Nat.le_self_pow two_ne_zero _).trans' (by small)
    have budget : Fintype.card κ ^ 2 * u ≤ N ^ 2 * t := by
      simpa [t, u, div_pow, field, σ.cast_pos, pos] using (Nat.cast_le (α := ℝ)).2 cleared
    exact ⟨e, ⟨e_pos, by small⟩, gap (.of_nsmul pos.ne' (triangle.trans_le budget))⟩
  -- A torsion point has height zero, so `e c` is a relation. By the lemma it holds among the `w a`.
  have relation : e • c ∈ Λ := gap (torsion.canonicalHeightLE.trans_le (by positivity))
  have multiple : ∑ a, (e • c) a • w a = 0 :=
    Λ.sum_smul_eq_zero_of_small_relations (by small) isolated zero relation
  simpa only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum,
    nsmul_eq_zero_iff_right (Nat.ne_zero_of_lt e_pos)] using multiple

attribute [-simp] zsmul_eq_mul in
/-- **Small endomorphisms generate the annihilator of a point up to isogeny.** Let the term `σ s` of
a `GrowthScale` bound the degree of a field of definition of `A` (with the other conditions of
`HasDefinitionFieldOfSmallDegree`), its theta height and complex
structure, and the height of a point `x` over that field. Call an endomorphism *small* if its
entries are at most `σ (s + 114)`, a crude later term of the scale. If the small endomorphisms that
kill `x` on the torus all kill the real vector `w`, so does every endomorphism `ψ` that makes `x`
torsion. -/
theorem HasDefinitionFieldOfSmallDegree.mulVec_eq_zero_of_small_annihilators {x w : ι ⊕ ι → ℝ}
    (low : x ∈ τ.pointsOfHeightLE E (σ s))
    (zero : ∀ f ∈ τ.endomorphismRing, x ∈ f.torusKer → (∀ a j, (f a j).natAbs ≤ σ (s + 114)) →
      f.map (↑) *ᵥ w = 0)
    {ψ} (hψ : ψ ∈ τ.endomorphismRing) (torsion : IsTorsionPoint (ψ.map (↑) *ᵥ x)) :
    ψ.map (↑) *ᵥ w = 0 := by
  -- The period lemma gives small endomorphisms `e k l`, and it suffices that all `e k i ψ w`
  -- vanish.
  have rank_le := hτ.card_le_dim
  have absorbs := hτ.dimAbsorbs.two_pow_of_ack
  obtain ⟨e, e_mem : ∀ k l, e k l ∈ τ.endomorphismRing,
      e_le : ∀ k l a j, (e k l a j).natAbs ≤ σ (s + 45),
      heights : ∀ k l y, τ.CanonicalHeightLE y (σ (s + 10)) →
        τ.CanonicalHeightLE ((e k l).map (↑) *ᵥ y) (σ (s + 45)),
      separates : ∀ v : _ → ℝ, (∀ k l, (e k l).map (↑) *ᵥ v = 0) → v = 0,
      equations : ∀ φ ∈ τ.endomorphismRing, ∀ k l, e k l * φ = ∑ i, φ l i • e k i⟩ :=
    period_lemma_trace (s := s + 10) (by small) (by small) (by small)
      (Subgroup.index_mem_Icc_of_le hτ.le (hτ.add 10).index_mem)
  refine separates _ fun k i ↦ ?_
  -- The product `e k i ψ` is one of the combinations `F c` of the `e k l`; its coefficients are
  -- `ψ i`.
  let F (c : ι ⊕ ι → ℤ) := ∑ l, c l • e k l
  have apply (c) (v : ι ⊕ ι → ℝ) : ∑ l, c l • (e k l).map (↑) *ᵥ v = (F c).map (↑) *ᵥ v := by
    simp only [F, ← smul_mulVec, ← sum_mulVec, ← Int.coe_castAddHom,
      ← AddMonoidHom.mapMatrix_apply, map_sum, map_zsmul]
  have row (v : ι ⊕ ι → ℝ) :
      ∑ l, ψ i l • (e k l).map (↑) *ᵥ v = (e k i).map (↑) *ᵥ ψ.map (↑) *ᵥ v := by
    rw [apply, mulVec_mulVec, ← map_mul_intCast, equations ψ hψ]
  -- If `c` is a small relation among the points `e k l x`, then `F c` is small and kills `x`, so
  -- `w`.
  have small_relations (c : ι ⊕ ι → ℤ) (relation : ∑ l, c l • (e k l).map (↑) *ᵥ x ∈ intVectors _)
      (c_le : ∀ l, (c l).natAbs ≤ σ (s + 45 + 47)) : ∑ l, c l • (e k l).map (↑) *ᵥ w = 0 := by
    have F_le (a j) : (F c a j).natAbs ≤ σ (s + 114) :=
      calc _ = (∑ l, c l * e k l a j).natAbs := by simp [F, Matrix.sum_apply]
        _ ≤ _ := by small
    rw [apply] at relation ⊢
    exact zero _ (IsComplexTorusHom.sum_smul (e_mem k) c) relation F_le
  -- These points have small height, so the same follows for `ψ i`, a relation up to torsion.
  have images (l) : (e k l).map (↑) *ᵥ x ∈ τ.pointsOfHeightLE E (σ (s + 45)) :=
    ⟨mulVec_mem_fixedBy low.1 hτ.le (e_mem k l), heights k l _ (low.2.trans_le (by small))⟩
  have relation : IsTorsionPoint (∑ l, ψ i l • (e k l).map (↑) *ᵥ x) := row x ▸ torsion.intMulVec _
  rw [← row]
  exact (hτ.add 45).sum_smul_eq_zero_of_small_relations (by small) (by small) (by small) images
    small_relations relation

/-- **The least torsion coset through a point has small complexity** (Habegger–Pila, here uniform in
the abelian variety `A` of `τ` for bounded dimension). Let the term `σ s` of a fast-growing sequence
(`GrowthScale`) bound the degree of a field of definition of `A` with its level-`32` structure, its
height and complex structure,
and the height of a point `x` over that field. Let `dim A ≤ σ.dim s`, and let the exponents `σ.dim`
grow as fast as iterates of an Ackermann function (both are part of
`HasDefinitionFieldOfSmallDegree`). Call a rational subspace *complex* if the complex structure
keeps its real span. Then a multiple `t x` lies on the subtorus of a complex subspace `B`, and `σ (s
+ 122)`, a crude later term, bounds `t ≥ 1` and integer generators of `B` (`IsTorsionCosetThrough`).
If `x` lies in `U_ℝ + ℚ^{2g}` for a complex subspace `U`, so that a torsion coset of the abelian
subvariety of `U` holds the point, then `B ≤ U`. -/
theorem HasDefinitionFieldOfSmallDegree.exists_least_torsion_coset {x : ι ⊕ ι → ℝ}
    (low : x ∈ τ.pointsOfHeightLE E (σ s)) :
    ∃ B : Submodule ℚ (ι ⊕ ι → ℚ), (∀ w ∈ B.realSpan, τ.complexStructure *ᵥ w ∈ B.realSpan) ∧
      B.IsTorsionCosetThrough x (σ (s + 122)) ∧
      ∀ U : Submodule ℚ (ι ⊕ ι → ℚ), (∀ w ∈ U.realSpan, τ.complexStructure *ᵥ w ∈ U.realSpan) →
        ∀ u : ι ⊕ ι → ℚ, x - (↑) ∘ u ∈ U.realSpan → B ≤ U := by
  -- Let `B` be the common kernel of the small endomorphisms that kill `x`. Their rows are small
  -- linear forms with integer values at `x`.
  have rank_le := hτ.card_le_dim
  let R := {f ∈ τ.endomorphismRing | x ∈ f.torusKer ∧ ∀ a j, (f a j).natAbs ≤ σ (s + 114)}
  let rows : Matrix (R × (ι ⊕ ι)) (ι ⊕ ι) ℤ := of fun (f, a) ↦ f.1 a
  let B := (rows.map ((↑) : ℤ → ℚ)).mulVecLin.ker
  have coset : B.IsTorsionCosetThrough x (σ (s + 114 + 8)) := Submodule.isTorsionCosetThrough_ker
    (by small) (fun (⟨_, _, _, le⟩, a) ↦ le a) fun (⟨_, _, ⟨n, eq⟩, _⟩, a) ↦ ⟨n a, congrFun eq a⟩
  have mem_B (w) : w ∈ B.realSpan ↔ ∀ f ∈ R, f.map (↑) *ᵥ w = 0 := by
    simp [B, rows, Submodule.piBaseChange_ker, funext_iff, mulVec, dotProduct]
  have stable (w) (hw : w ∈ B.realSpan) : τ.complexStructure *ᵥ w ∈ B.realSpan :=
    (mem_B _).2 fun f hf ↦ IsComplexTorusHom.mulVec_eq_zero hf.1 ((mem_B w).1 hw f hf)
  -- A complex subspace `U` is the kernel of an endomorphism `ψ`, and `ψ x = ψ u` is torsion. So `ψ`
  -- kills `B`.
  refine ⟨B, stable, coset, fun U U_stable u near ↦
    Submodule.piBaseChange_le_piBaseChange_iff.1 fun w (hw : w ∈ B.realSpan) ↦ ?_⟩
  obtain ⟨ψ, hψ, ker_eq⟩ := exists_isComplexTorusHom_ker_eq U_stable
  have mem_U (w) : w ∈ U.realSpan ↔ ψ.map (↑) *ᵥ w = 0 := by
    simp [← ker_eq, Submodule.piBaseChange_ker, Function.comp_def]
  rw [mem_U, mulVec_sub, sub_eq_zero] at near
  have torsion : IsTorsionPoint (ψ.map (↑) *ᵥ x) := near ▸ IsTorsionPoint.intMulVec ⟨u, rfl⟩ ψ
  exact (mem_U w).2 <| hτ.mulVec_eq_zero_of_small_annihilators small null_le low
    (fun f hf kills le ↦ (mem_B w).1 hw f ⟨hf, kills, le⟩) hψ torsion

end SiegelSpace
