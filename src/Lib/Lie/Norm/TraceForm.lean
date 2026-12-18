import Lib.Lie.Root.Frame
import Lib.Lie.Norm.Grading
import Lib.Lie.Subalgebra.Reductive
import Lib.Lie.Subalgebra.Simple

/-!
# Bounds from traces

This file bounds the projection onto an ideal. Let `𝔤 = Kⁿ` be a Lie algebra with integer structure
constants and nondegenerate Killing form `B`. For a nonarchimedean absolute value `v` of `K`, the
norm of a vector or matrix is the largest absolute value of an entry. Projections are orthogonal
for `B`.

Let `K` be algebraically closed, and let `x` normalise the semisimple subalgebra `𝔭`, with the
component `a ∈ 𝔭`. On each eigenspace of `ad (x - a)` the trace of `ad a` is zero, so in
characteristic zero or greater than `n` the eigenvalue is a mean of eigenvalues of `ad x`
(`exists_eigenvalues_sum_eq`). This bounds `B(x - a, x)`. With good reduction up to a bound, by
polarisation and duality, the projection onto `𝔭` is bounded in terms of that onto any `𝔪` of which
`𝔭` is an ideal (`IsSemisimpleSubalgebra.matrixNorm_proj_le`). In characteristic zero, so is the
projection onto the centraliser in `𝔪` of a grading that normalises `𝔪` and has bounded norm and
degrees (`HasGoodReductionUpTo.matrixNorm_proj_inf_kerAd_le`); a grading is an `h` with `ad h`
diagonalisable and integer eigenvalues, the degrees. Used in `New.Period`.
-/

open Matrix Submodule

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {𝔪 𝔭 : Submodule K (Fin n → K)}

/-- The projection onto `𝔭 ≤ 𝔪` factors through the projection onto `𝔪`. -/
theorem proj_proj_of_le (h𝔭 : (L.killing K).NondegenerateOn 𝔭)
    (h𝔪 : (L.killing K).NondegenerateOn 𝔪) (le : 𝔭 ≤ 𝔪) (x : Fin n → K) :
    L.proj 𝔭 *ᵥ L.proj 𝔪 *ᵥ x = L.proj 𝔭 *ᵥ x := by
  rw [eq_comm, ← sub_eq_zero, ← mulVec_sub, h𝔭.orthogonalProj_eq_zero_iff]
  exact killingPerp_antitone le (h𝔪.sub_orthogonalProj_mem x)

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **An eigenvalue of `x - a` is a mean of eigenvalues of `x`.** Let `x` act on the semisimple
subalgebra `𝔭` as `a ∈ 𝔭`. Let `c` be an eigenvalue of `ad (x - a)`, with an eigenvector `z`. There
is a multiset `s` of eigenvalues of `ad x` with `1 ≤ #s ≤ n` and the sum `#s · c`. So their mean is
`c`, unless `#s` vanishes in `K`. If `z` is also an eigenvector of `ad x`, its eigenvalue is in
`s`. -/
theorem IsSemisimpleSubalgebra.exists_eigenvalues_sum_eq [IsAlgClosed K]
    (h𝔭 : L.IsSemisimpleSubalgebra 𝔭) {a x} (mem : a ∈ 𝔭) (acts : x - a ∈ 𝔭.centralizer) {c : K} {z}
    (ne : z ≠ 0) (eigen : ⁅x - a, z⁆ = c • z) : ∃ s : Multiset K, s.card ∈ Set.Icc 1 n ∧
      s.sum = s.card * c ∧ (∀ μ ∈ s, μ ∈ spectrum K (L.ad K x)) ∧ ∀ μ, ⁅x, z⁆ = μ • z → μ ∈ s := by
  -- The eigenspace `M` is a representation `ρ` of `𝔭`. Its trace vanishes on the brackets, which
  -- span `𝔭`.
  let P := h𝔭.ad_mem.toLieSubalgebra
  let E := Module.End.eigenspace (L.ad K (x - a)).mulVecLin c
  have keeps : 𝔭 ≤ E.normalizer := fun y hy ↦ Module.End.mapsTo_genEigenspace_of_comm
    ((commute_ad_of_lie_eq_zero (acts y hy)).map toLinAlgEquiv') c 1
  let M : LieSubmodule K P (Fin n → K) := ⟨E, fun {y} ↦ keeps y.2 _⟩
  let ρ := LieModule.toEnd K P M
  have kills : ⁅𝔭, 𝔭⁆ ≤ (LinearMap.trace K M ∘ₗ ρ.toLinearMap).ker.map P.subtype :=
    lie_le_iff.2 fun y hy z hz ↦ ⟨(⁅(⟨y, hy⟩ : P), ⟨z, hz⟩⁆ : P), by simp, rfl⟩
  obtain ⟨b, zero : (ρ b).trace K M = 0, b_eq : b = a⟩ := kills (h𝔭.perfect.ge mem)
  -- On `M` the element `x` acts as `A = ρ a + c`. Take the roots of the characteristic polynomial.
  let A := ρ b + c • 1
  have A_eq (y : M) : A y = ⁅x, y.1⁆ := by
    simp [A, ρ, b_eq, ← Module.End.mem_eigenspace_iff.1 y.2]
  have card : A.charpoly.roots.card = Module.finrank K M :=
    IsAlgClosed.card_roots_eq_natDegree.trans A.charpoly_natDegree
  have mem_iff (μ) : μ ∈ A.charpoly.roots ↔ ∃ y : M, ⁅x, y.1⁆ = μ • y.1 ∧ y.1 ≠ 0 := by
    rw [Polynomial.mem_roots A.charpoly_monic.ne_zero,
      ← Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff,
      Submodule.ne_bot_iff]
    simp_rw [Module.End.mem_eigenspace_iff, ne_eq, Subtype.ext_iff, A_eq]
    rfl
  have z_mem : z ∈ E := by simpa [E] using eigen
  refine ⟨A.charpoly.roots, ?card, ?sum, fun μ hμ ↦ ?spectrum,
    fun μ eq ↦ (mem_iff μ).2 ⟨⟨z, z_mem⟩, eq, ne⟩⟩
  case card =>
    exact card ▸ ⟨one_le_finrank_iff.2 (E.ne_bot_iff.2 ⟨z, z_mem, ne⟩),
      by simpa using! E.finrank_le⟩
  case sum => simp [← Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _),
      card, A, zero, mul_comm]
  case spectrum =>
    obtain ⟨y, eq, y_ne⟩ := (mem_iff μ).1 hμ
    exact mem_spectrum_iff_exists_mulVec_eq.2 ⟨y, y_ne, eq⟩

variable [IsAlgClosed K] {v : AbsoluteValue K ℝ} [Fact (IsNonarchimedean v)] {d : ℕ} {b : ℝ}
  (good : L.HasGoodReductionUpTo v d b)
include good

omit [IsAlgClosed K] in
/-- Let `K` have characteristic zero, let the Killing form be nondegenerate on `𝔪`, and let the
grading `h` with degrees in `[-d, d]` normalise `𝔪`. Let `b` bound `‖h‖` and the inverse of `(2 d)!`
times the Killing discriminant, where `n < d`. Then the norm of the projection onto the centraliser
of `h` in `𝔪` is at most `b ^ (4 d)` times that of the projection onto `𝔪`. -/
theorem HasGoodReductionUpTo.matrixNorm_proj_inf_kerAd_le [CharZero K] {h} (le : v.supNorm h ≤ b)
    (graded : L.IsBoundedGrading d h) (h𝔪 : (L.killing K).NondegenerateOn 𝔪)
    (normal : h ∈ 𝔪.normalizer) :
    v.matrixNorm (L.proj (𝔪 ⊓ L.kerAd h)) ≤ b ^ (4 * d) * v.matrixNorm (L.proj 𝔪) := by
  -- Compare the two projections of a vector `x` of degree `k`. They agree if `k = 0`, and otherwise
  -- `x` is orthogonal to the centraliser.
  have regular := good.isKilling.nondegenerateOn_inf_kerAd h𝔪 graded.isSemisimple_ad normal
  refine good.matrixNorm_le_of_homogeneous le graded le_rfl v.matrixNorm_nonneg fun k _ x hx ↦ ?_
  grw [← v.supNorm_mulVec_le]
  obtain rfl | ne := eq_or_ne k 0
  · have mem : L.proj 𝔪 *ᵥ x ∈ 𝔪 ⊓ L.kerAd h :=
      proj_mem_inf_kerAd normal (mem_degreePart_zero.1 hx)
    rw [← proj_proj_of_le regular h𝔪 inf_le_left, regular.orthogonalProj_eq_self_iff.2 mem]
  · have zero : L.proj (𝔪 ⊓ L.kerAd h) *ᵥ x = 0 := regular.orthogonalProj_eq_zero_iff.2 <|
      mem_perp.2 fun a ha ↦ killing_eq_zero_of_mem_degrees (mem_degreePart_zero.2 ha.2) hx
    exact (v.supNorm_eq_zero.2 zero).trans_le v.supNorm_nonneg

/-- Let `K` be algebraically closed, and let `x` act on the semisimple subalgebra `𝔭` as `a ∈ 𝔭`.
With good reduction up to `b` (`good`), so that `b` bounds the inverses of `1, …, n`, each
eigenvalue `c` of `ad (x - a)` has `|c| ≤ b ‖x‖`. -/
theorem IsSemisimpleSubalgebra.abs_le_of_mem_spectrum_sub (h𝔭 : L.IsSemisimpleSubalgebra 𝔭) {a x}
    (mem : a ∈ 𝔭) (acts : x - a ∈ 𝔭.centralizer) (c) (hc : c ∈ spectrum K (L.ad K (x - a))) :
    v c ≤ b * v.supNorm x := by
  -- It is the mean of at most `n` eigenvalues of `ad x`. The largest, `μ`, is at most `‖x‖`.
  obtain ⟨z, ne, eigen⟩ := mem_spectrum_iff_exists_mulVec_eq.1 hc
  obtain ⟨s, card, sum : s.sum = s.card * c, eigenvalue, -⟩ :=
    h𝔭.exists_eigenvalues_sum_eq mem acts ne eigen
  obtain ⟨μ, hμ, largest⟩ : ∃ μ ∈ s, v s.sum ≤ v μ := by
    simpa using IsNonarchimedean.multiset_image_add_of_nonempty (f := v) id Fact.out
      (Multiset.card_pos.1 card.1)
  have sum_le : v s.sum ≤ v.supNorm x := by
    grw [largest, abs_le_matrixNorm_of_mem_spectrum (eigenvalue μ hμ), matrixNorm_ad_le]
  have pos := good.bound_pos
  grw [good.abs_le_mul_abs_natCast_mul (Nat.dvd_factorial card.1 (by grind [good.dim_lt])) c, ← sum,
    sum_le]

omit [IsAlgClosed K] in
/-- **Polarisation.** Let the matrix `R` be self-adjoint for the Killing form `B`, and let `r` bound
`B(x, R x)` for all integral `x`. With good reduction up to `b`, so that `b` bounds the inverses
of `4` and of the Killing discriminant, `R` has norm at most `b² r`. -/
theorem HasGoodReductionUpTo.matrixNorm_le_of_killing_self_le {R : Matrix (Fin n) (Fin n) K} {r}
    (symm : (L.killing K * R).IsSymm)
    (square : ∀ x, v.supNorm x ≤ 1 → v (x ⬝ᵥ (L.killing K * R) *ᵥ x) ≤ r) :
    v.matrixNorm R ≤ b * (b * r) := by
  have pos := good.bound_pos
  have nonneg : 0 ≤ r := by simpa using square 0 (by simp [AbsoluteValue.supNorm])
  -- Four times an entry of the symmetric matrix `G = B R` is a difference of values of its
  -- quadratic form.
  set G := L.killing K * R
  have entry (j k) : v (G j k) ≤ b * r := by
    let x : Fin n → K := Pi.single j 1 + Pi.single k 1
    let y : Fin n → K := Pi.single j 1 - Pi.single k 1
    have polar : 4 * G j k = x ⬝ᵥ G *ᵥ x - y ⬝ᵥ G *ᵥ y := by
      simp [x, y, mulVec_add, mulVec_sub, symm.apply j k]
      ring
    have multiple : v (4 * G j k) ≤ r := polar ▸ IsNonarchimedean.abs_sub_le Fact.out
      (square x (v.supNorm_add_le_max.trans (by simp [v.supNorm_single])))
      (square y (v.supNorm_sub_le_max.trans (by simp [v.supNorm_single])))
    grw [← multiple]
    exact good.abs_le_mul_abs_natCast_mul
      (Nat.dvd_factorial four_pos (by grind [good.dim_lt, j.pos])) _
  -- By duality this bounds `R`.
  refine v.matrixNorm_le_of_forall_supNorm_mulVec_le (by positivity) fun x ↦ ?_
  grw [good.supNorm_le_mul_supNorm_killing, mulVec_mulVec,
    v.supNorm_mulVec_le_of_le ((v.matrixNorm_le_iff (by positivity)).2 entry), mul_assoc b (b * r)]

/-- **The projection onto an ideal is bounded.** Let `K` be algebraically closed, and let the
semisimple `𝔭` be an ideal of `𝔪`, on which the Killing form is nondegenerate. If `b` bounds the
projection onto `𝔪` and the inverse of `(2 d)!` times the Killing discriminant, where `n < d`, then
the projection onto `𝔭` has norm at most `b ^ 5`. -/
theorem IsSemisimpleSubalgebra.matrixNorm_proj_le (h𝔭 : L.IsSemisimpleSubalgebra 𝔭)
    (ideal : 𝔭.IsIdeal 𝔪) (regular : (L.killing K).NondegenerateOn 𝔪)
    (bounded : v.matrixNorm (L.proj 𝔪) ≤ b) : v.matrixNorm (L.proj 𝔭) ≤ b ^ 5 := by
  -- By polarisation it suffices to bound `B(x, a)`, for an integral `x` and its projection `a` to
  -- `𝔭`.
  have symm : (L.killing K * L.proj 𝔭).IsSymm := by
    rw [IsSymm, transpose_mul, L.isSymm_killing,
      transpose_orthogonalProj_mul (.inl L.isSymm_killing)]
  rw [show b ^ 5 = b * (b * (b * b * b)) by ring]
  refine good.matrixNorm_le_of_killing_self_le symm fun x integral ↦ ?_
  -- The projection `y` of `x` to `𝔪` has the same projection `a`, and `y - a` commutes with `𝔭`.
  let y := L.proj 𝔪 *ᵥ x
  let a := L.proj 𝔭 *ᵥ y
  have mem : a ∈ 𝔭 := orthogonalProj_mem y
  have acts : y - a ∈ 𝔭.centralizer :=
    h𝔭.sub_proj_mem_centralizer (ideal.normalizes (orthogonalProj_mem x))
  have commute : ⁅y - a, y⁆ = 0 := by simpa using acts a mem
  have split : x ⬝ᵥ (L.killing K * L.proj 𝔭) *ᵥ x =
      y ⬝ᵥ L.killing K *ᵥ y - (y - a) ⬝ᵥ L.killing K *ᵥ y := by
    rw [← mulVec_mulVec, ← proj_proj_of_le h𝔭.nondegenerate regular ideal.le, killing_comm,
      ← regular.dotProduct_orthogonalProj (ideal.le mem), sub_dotProduct, sub_sub_cancel]
  -- Both terms are bounded, as `y` has norm at most `b`.
  have one_le := good.one_le_bound
  have y_le : v.supNorm y ≤ b := by grw [v.supNorm_mulVec_le_of_le bounded, integral, mul_one]
  have nonneg : 0 ≤ v.supNorm y := v.supNorm_nonneg
  refine split ▸ IsNonarchimedean.abs_sub_le Fact.out ?_ ?_
  · grw [abs_killing_le_supNorm, y_le, y_le]
    bound
  · grw [abs_killing_le_of_commute commute (by positivity)
      (h𝔭.abs_le_of_mem_spectrum_sub good mem acts), y_le, y_le]

end LieLattice

