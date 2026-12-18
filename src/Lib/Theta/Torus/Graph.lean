import Lib.Theta.Torus.Factor

/-!
# Graphs in a product of two tori

This file recognises an abelian subvariety of a product as containing the graph of an isomorphism.
Let `τ`, `τ'` be period matrices of the same genus, and `φ†` the adjoint of a matrix for the
standard symplectic forms. The subvariety is the kernel of a projection `q` of level `N` of
`τ × τ'`, an endomorphism such that `q / N` is an orthogonal projection. A set is dense up to level
`B` if no nonzero projection of level at most `B` annihilates it (`IsDenseUpToLevel`).

Suppose that the image of the kernel in `τ` is dense up to level `N²`, that the Riemann forms of `τ`
and `τ'` pull back to the same form on the kernel, and that a matrix with the denominator `N` whose
graph lies in the kernel is integral. Then the kernel contains the graph of a symplectic isomorphism
(`IsProjection.exists_graph`): the agreement of the forms produces a projection of `τ` that
annihilates the image. This is used to show that the theta constants determine `τ` up to their
stabiliser in `Sp(2g, ℤ)`, and for the Lang–Silverman inequality.
-/

open Matrix

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ τ' : SiegelSpace ι} {N : ℕ}

/-- In genus `g`, no nonzero projection of level less than `m / 2 g` annihilates all `m`-torsion
points. -/
theorem isDenseUpToLevel_torsion_of_lt {m : ℕ} [NeZero m] (lt : N * Fintype.card (ι ⊕ ι) < m) :
    τ.IsDenseUpToLevel (.range fun (a : ι ⊕ ι → ℤ) s => a s / m) N := by
  -- Such a projection `e` of level `n` is divisible by `m`, and so is its trace. But the traces of
  -- `e` and `n - e` are not negative, so `0 < tr e ≤ 2 g n < m` unless `e = 0`.
  intro e n he le kills
  obtain ⟨χ, eq : e = m • χ⟩ := exists_eq_nsmul fun a => kills ⟨a, rfl⟩
  have small : e.trace < m := calc
    _ ≤ ((n * Fintype.card (ι ⊕ ι) : ℕ) : ℤ) := by
      simpa [← diagonal_natCast, mul_comm] using he.compl.trace_nonneg
    _ < m := by grw [le, lt]
  exact by_contra fun ne => small.not_ge <|
    Int.le_of_dvd (he.trace_pos ne) ⟨χ.trace, by rw [eq, trace_smul, nsmul_eq_mul]⟩

/-- **A subvariety of a product that contains the graph of an isomorphism.** Let `q / N` be an
orthogonal projection of `τ × τ'`. Its kernel contains the graph of an integral symplectic matrix
`γ` with `τ' = γ τ`, under the following conditions.
* No nonzero projection of `τ` of level at most `N²` annihilates all the points `x` over which the
  kernel has a point `(x, x')` modulo periods (`dense`).
* The symplectic forms of the two factors agree on the kernel: they have the same pull-back along
  every homomorphism `(A, A')` from a complex torus into it (`forms`).
* If the kernel contains the graph of `C / N` for an integer matrix `C`, then `C / N` is an integer
  matrix (`divisible`). -/
theorem IsProjection.exists_graph {q} (hq : (τ.prod τ').IsProjection q N)
    (dense : τ.IsDenseUpToLevel {x | ∃ x', pair x x' ∈ q.torusKer} (N * N))
    (forms : ∀ {κ : Type} [Fintype κ] {j : Matrix κ κ ℝ} A A',
      IsComplexTorusHom j τ.complexStructure A → IsComplexTorusHom j τ'.complexStructure A' →
      (∀ y : _ → ℝ, q.map (↑) *ᵥ pair (A.map (↑) *ᵥ y) (A'.map (↑) *ᵥ y) = 0) →
      A'ᵀ * J ι ℤ * A' = Aᵀ * J ι ℤ * A)
    (divisible : ∀ C : Matrix _ _ ℤ,
      (∀ x : _ → ℝ, q.map (↑) *ᵥ pair (N • x) (C.map (↑) *ᵥ x) = 0) → ∃ ψ, C = N • ψ) :
    ∃ γ : symplecticGroup ι ℤ, τ' = γ • τ ∧
      ∀ x : _ → ℝ, q.map (↑) *ᵥ pair x (γ.1.map (↑) *ᵥ x) = 0 := by
  -- Let `p`, `p'` be the projections to the factors. The kernel contains the pairs
  -- `r y = (A y, A' y)`, where `r = N - q`. As the two pulled back forms agree, each is half of
  -- their sum.
  let p := symplecticComap (ι ⊕ ι) .inl
  let p' := symplecticComap (ι ⊕ ι) .inr
  let r := N • 1 - q
  have hr : (τ.prod τ').IsProjection r N := hq.compl
  let A := p * r
  let A' := p' * r
  have hA : IsComplexTorusHom _ τ.complexStructure A := isComplexTorusHom_fst.mul hr.hom
  have hA' : IsComplexTorusHom _ τ'.complexStructure A' := isComplexTorusHom_snd.mul hr.hom
  have kernel (y : _ → ℝ) : q.map (↑) *ᵥ pair (A.map (↑) *ᵥ y) (A'.map (↑) *ᵥ y) = 0 := by
    have components : pair (A.map (↑) *ᵥ y) (A'.map (↑) *ᵥ y) = r.map (↑) *ᵥ y := by
      simp [A, A', p, p', map_mul_intCast, ← mulVec_mulVec]
    exact components ▸ hq.mulVec_compl_mulVec y
  have agree : A'† * A' = A† * A := by
    simp only [symplecticAdjoint_mul_self, forms A A' hA hA' kernel]
  have half : 2 • (A† * A) = N • r :=
    calc _ = A† * A + A'† * A' := by rw [agree, two_nsmul]
      _ = r† * (p† * p + p'† * p') * r := by
          simp only [A, A', symplecticAdjoint_mul, mul_add, add_mul, Matrix.mul_assoc]
      _ = N • r := by rw [symplecticAdjoint_proj_mul_proj_add, mul_one, hr.adjoint, hr.mul_self]
  -- So `A B A = N A` for `B = 2 p†`, and `A B` is a projection. Its complement `e` annihilates
  -- `A = N p - p q`. By density `e = 0`.
  let B := 2 • p†
  have hB : IsComplexTorusHom τ.complexStructure (τ.prod τ').complexStructure B :=
    isComplexTorusHom_fst.symplecticAdjoint.smul _
  have fixes : A * B * A = N • A :=
    calc _ = p * 2 • (A† * A) := by
          simp [A, B, symplecticAdjoint_mul, hr.adjoint, Matrix.mul_assoc, -nsmul_eq_mul]
      _ = _ := by rw [half, Matrix.mul_smul]
  have projection : τ.IsProjection (A * B) N :=
    { hom := hA.mul hB
      pos := hq.pos
      adjoint := by
        simp [A, B, symplecticAdjoint_mul, symplecticAdjoint_symplecticAdjoint, hr.adjoint,
          Matrix.mul_assoc, -nsmul_eq_mul]
      mul_self := by rw [← Matrix.mul_assoc, fixes, Matrix.smul_mul] }
  let e := N • 1 - A * B
  have kills : e * A = 0 := by simp [e, Matrix.sub_mul, fixes, -nsmul_eq_mul, -nsmul_one]
  have factor : N • e * p = e * p * q := by
    simpa [A, r, Matrix.mul_sub, sub_eq_zero, ← Matrix.mul_assoc, -nsmul_eq_mul, -nsmul_one]
      using kills
  have zero : N • e = 0 := dense (projection.compl.nsmul hq.pos) le_rfl fun x ⟨x', mem⟩ => by
    -- The point `N e x = N e p (x, x')` is the image under `e p` of the period `q (x, x')`.
    have period : pair x x' ∈ (e * p * q).torusKer := torusKer_le_torusKer_mul _ q mem
    rwa [← factor, mem_torusKer_mul, symplecticComap_mulVec, pair_comp_inl] at period
  have scalar : N • 1 = A * B := by rwa [smul_eq_zero_iff_right hq.pos.ne', sub_eq_zero] at zero
  -- Hence the kernel contains the pairs `(A B x, A' B x) = (N x, A' B x)`, and `A' B = N ψ`.
  have := NeZero.mk hq.pos.ne'
  have multiple (x : _ → ℝ) : q.map (↑) *ᵥ pair (N • x) ((A' * B).map (↑) *ᵥ x) = 0 := by
    simpa [← map_mul_intCast, ← scalar, Matrix.map_natCast] using! kernel (B.map (↑) *ᵥ x)
  obtain ⟨ψ, eq : A' * B = N • ψ⟩ := divisible _ multiple
  have graph : ∀ x : _ → ℝ, q.map (↑) *ᵥ pair x (ψ.map (↑) *ᵥ x) = 0 :=
    (nsmul_surjective N).forall.2 fun x => by
      rw [← multiple x, eq, Matrix.map_smul _ _ (by simp), smul_mulVec, mulVec_smul]
  -- The matrix `ψ` is a homomorphism, and symplectic as the forms agree on its graph.
  have hψ : IsComplexTorusHom τ.complexStructure τ'.complexStructure ψ := by
    simpa [IsComplexTorusHom, eq, map_intCast_nsmul_eq_smul, smul_right_inj,
      NeZero.ne, -nsmul_eq_mul]
      using hA'.mul hB
  have symplectic : ψᵀ * J ι ℤ * ψ = J ι ℤ := by
    simpa using forms 1 ψ (isComplexTorusHom_one _) hψ (by simpa using graph)
  exact ⟨⟨ψ, SymplecticGroup.mem_iff'.2 symplectic⟩, eq_smul_of_isComplexTorusHom hψ, graph⟩

end SiegelSpace
