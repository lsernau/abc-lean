import Lib.Complex.Plurisubharmonic.Harnack
import Lib.Hermitian.HodgeSystem.Basic

/-!
# Metrics close to a Hodge metric on a disc

A Hodge metric is a family `H` of positive definite real matrices with `dH(w) = H dK(i w)`, where
`K` is skew and `|K v|² ≤ k |v|²` (`IsHodgeMetricAt`). A metric is nearly Hodge (`IsNearlyHodge`) if
for `|u| ≤ 1/2` it is within a factor `(1 + 1 / T) ^ k` of a Hodge metric on the disc that varies
slowly, as the Schwarz lemma ensures along holomorphic discs in a hermitian domain. Let `N` be the
squared length of a vector in a tensor power. For small `ε` a superharmonic function lies between
`g = N ^ (-ε)` and `(1 + |u| + 1 / T) g 0` (`IsNearlyHodge.isNearlySuperharmonic_tensorPower`). A
family of forms on a space is a nearly Hodge metric (`IsNearlyHodgeMetric`) if it is invariant under
a group, nearly Hodge along given discs, and near a standard form at their centres; such families
pull back along equivariant maps and pass to the linear maps between two lattices of the same rank.
This is used for the theorem of the fixed part with bounds in
`New.Shimura.GaloisOrbit.Families.ShortSpan`.
-/

open Matrix Metric Real Set Topology SeveralVariables
open scoped Kronecker Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] {k T N N' : ℕ} {H H' : ℂ → Matrix ι ι ℝ}

variable (k T H) in
/-- `H` is nearly a Hodge metric: there is a Hodge metric `H₀` on the disc, with bound `k`, such
that for `|u| ≤ 1/2` the form `H₀ u` agrees with `H₀ 0` up to the factor `(1 + |u|) ^ k` and with
`H u` up to the factor `(1 + 1 / T) ^ k`. No regularity of `H` is required. -/
def IsNearlyHodge : Prop :=
  ∃ K H₀, (∀ u ∈ ball 0 1, IsHodgeMetricAt k K H₀ u) ∧
    (∀ u ∈ closedBall 0 2⁻¹, IsComparable ((1 + ‖u‖) ^ k) (H₀ 0) (H₀ u)) ∧
    ∀ u ∈ closedBall 0 2⁻¹, IsComparable ((1 + (T : ℝ)⁻¹) ^ k) (H u) (H₀ u)

namespace IsNearlyHodge

variable [DecidableEq ι] (h : IsNearlyHodge k T H)
include h

/-- If `H` and `H'` are nearly Hodge with bound `k`, the metric `H⁻¹ ⊗ H'` on matrices is nearly
Hodge with bound `4 k`. -/
theorem inv_kronecker (h' : IsNearlyHodge k T H') :
    IsNearlyHodge (4 * k) T fun u ↦ (H u)⁻¹ ⊗ₖ H' u := by
  obtain ⟨⟨K, H₀, hodge, slow, close⟩, K', H₀', hodge', slow', close'⟩ := And.intro h h'
  have square {a : ℝ} (ha : 1 ≤ a) : a ^ k * a ^ k ≤ a ^ (4 * k) :=
    pow_add a k k ▸ pow_le_pow_right₀ ha (by omega)
  exact ⟨_, _, fun u hu ↦ (hodge u hu).inv.kronecker (hodge' u hu),
    fun u hu ↦ ((slow u hu).inv.kronecker (slow' u hu)).mono (square (by simp)),
    fun u hu ↦ ((close u hu).inv.kronecker (close' u hu)).mono (square (by simp))⟩

omit [DecidableEq ι] in
/-- For a nearly Hodge metric with bound `k` and `|u| ≤ 1/2`, each of the forms `H u` and `H 0` is
at most `6 ^ k` times the other. -/
theorem isComparable {u : ℂ} (hu : u ∈ closedBall 0 2⁻¹) : IsComparable (6 ^ k) (H u) (H 0) := by
  obtain ⟨K, H₀, -, slow, close⟩ := h
  -- Pass from `H u` to `H₀ u`, to `H₀ 0` and to `H 0`; the factors multiply.
  refine (((close u hu).trans (slow u hu).symm).trans (close 0 (by simp)).symm).mono ?_
  have error : 1 + (T : ℝ)⁻¹ ≤ 2 := by linarith [T.cast_inv_le_one (α := ℝ)]
  calc _ ≤ (2 ^ k * (1 + 2⁻¹) ^ k * 2 ^ k : ℝ) := by
        grw [error, error, mem_closedBall_zero_iff.1 hu]
    _ = 6 ^ k := by norm_num [← mul_pow]

/-- **A small negative power of the length of a tensor is nearly superharmonic.** On the disc
`|u| ≤ 1/2` let `H u` be within the factor `(1 + 1 / T) ^ k` of a slowly varying Hodge metric with
bound `k`. Let `N u` be the squared length of a tensor `v ≠ 0` of order `r`, and let `ε ≥ 0` satisfy
`ε 4 ^ r k ≤ 1`. Then for any constant `c ≥ 0` a superharmonic function lies
between `g = c N ^ (-ε)` and `(1 + |u| + η) g 0`, where `η ≥ 1 / T`; the term `η` pays for passing
to the Hodge metric and back. -/
theorem isNearlySuperharmonic_tensorPower {r : ℕ} {v : (Fin r → ι) → ℝ} (ne : v ≠ 0) {ε η c : ℝ}
    (hε : 0 ≤ ε) (small : ε * (4 ^ r * k : ℕ) ≤ 1)
    (hη : (T : ℝ)⁻¹ ≤ η) (hc : 0 ≤ c) :
    IsNearlySuperharmonic η fun u ↦ c * (v ⬝ᵥ (H u).tensorPower (Fin r) *ᵥ v) ^ (-ε) := by
  -- For comparable forms the values of `g` are close.
  let g (Q : Matrix ι ι ℝ) := c * (v ⬝ᵥ Q.tensorPower (Fin r) *ᵥ v) ^ (-ε)
  have g_le {Q Q' : Matrix ι ι ℝ} {b : ℝ} (near : IsComparable b Q Q') :
      g Q' ≤ (b ^ r) ^ ε * g Q := by
    unfold g
    grw [(near.tensorPower r).rpow_neg_le ne hε, mul_left_comm]
  -- For the nearby Hodge metric `H₀` the function is superharmonic and varies slowly.
  obtain ⟨K, H₀, hodge, slow, close⟩ := h
  set a := 1 + (T : ℝ)⁻¹
  refine ⟨fun u ↦ ((a ^ k) ^ r) ^ ε * g (H₀ u), fun u hu ↦
    ⟨?superharmonic, g_le (close u hu).symm, ?slow⟩⟩
  case superharmonic =>
    obtain ⟨_, power⟩ := IsHodgeMetricAt.tensorPower hodge r
    replace power :=
      (isOpen_ball.eventually_mem (closedBall_subset_ball (by norm_num) hu)).mono power
    have nonpos := IsHodgeMetricAt.leviFormDiag_rpow_nonpos power 1 ne hε small
    simp only [SuperharmonicAt, g, ← mul_assoc, leviFormDiag_const_mul]
    exact ⟨contDiffAt_const.mul (power.self_of_nhds.analyticAt_rpow ne _).contDiffAt,
      mul_nonpos_of_nonneg_of_nonpos (by positivity) nonpos⟩
  case slow =>
    have near : IsComparable (a ^ k * (1 + ‖u‖) ^ k) (H 0) (H₀ u) :=
      (close 0 (by simp)).trans (slow u hu)
    have pos : 0 < v ⬝ᵥ (H 0).tensorPower (Fin r) *ᵥ v :=
      (near.left.tensorPower r).dotProduct_mulVec_pos ne
    -- Each of the three factors is at most `w ^ k` for `w = 1 + |u| + η`, and `3 r ≤ 4 ^ r`.
    set w := 1 + ‖u‖ + η
    have error : a ≤ w := by linarith [norm_nonneg u]
    have rate : 1 + ‖u‖ ≤ w := le_add_of_nonneg_right (hη.trans' (by positivity))
    have one_le : 1 ≤ w := rate.trans' (by simp)
    have factors := calc (a ^ k) ^ r * (a ^ k * (1 + ‖u‖) ^ k) ^ r
      _ ≤ (w ^ k) ^ r * (w ^ k * w ^ k) ^ r := by gcongr
      _ = w ^ (3 * r * k) := by ring
      _ ≤ w ^ (4 ^ r * k) := by grw [← Nat.mul_le_pow (show 4 ≠ 1 by norm_num), Nat.le_succ 3]
    calc ((a ^ k) ^ r) ^ ε * g (H₀ u) ≤ (w ^ (4 ^ r * k)) ^ ε * g (H 0) := by
          grw [g_le near, ← mul_assoc, ← mul_rpow (by positivity) (by positivity), factors]
      _ = w ^ (ε * (4 ^ r * k : ℕ)) * g (H 0) := by
        rw [mul_comm ε, rpow_natCast_mul (by positivity)]
      _ ≤ w * g (H 0) := by grw [small, rpow_one]

end IsNearlyHodge

/-! ### Invariant metrics on a lattice -/

variable {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X] [DecidableEq ι]
  {τ τ' : Γ →* Matrix ι ι ℤ} {H H' : X → Matrix ι ι ℝ} {𝒟 : (ℂ → X) → Prop}
  {𝓐 : Subgroup (GL ι ℤ)}

/-- If `Q` and `Q'` agree with `|a v|²` and `|a' v|²` up to the factors `c` and `c'`
(`IsComparable c`: each form is at most `c` times the other; `gramCols 1 a` is `aᵀ a`), then the
form `Q⁻¹ ⊗ Q'` on matrices `z` agrees with `|a' z a⁻¹|²` up to `c c'`. -/
theorem Matrix.IsComparable.inv_kronecker {Q Q' : Matrix ι ι ℝ} {a a' : GL ι ℤ} {c c' : ℝ}
    (h : IsComparable c Q (gramCols 1 a.1)) (h' : IsComparable c' Q' (gramCols 1 a'.1)) :
    IsComparable (c * c') (Q⁻¹ ⊗ₖ Q') (gramCols 1 (a⁻¹.1ᵀ ⊗ₖ a'.1)) := by
  simpa [← gramCols_kronecker] using h.inv.kronecker h'

variable (k T N τ H 𝒟 𝓐) in
/-- An effective substitute for the Hodge metric of an integral variation of Hodge structure: a
continuous family `H` of positive forms on `ℝ^ι`, indexed by the points of a space `X` and invariant
under a group `Γ` that acts on the lattice `ℤ^ι` through `τ`. It is controlled along the discs of a
class `𝒟`, the holomorphic discs that stay away from the boundary. The example is the metric
`|a + b z|² / im z` on `ℝ²`, for `z` in the upper half-plane. -/
structure IsNearlyHodgeMetric : Prop where
  continuous : Continuous H
  posDef x : (H x).PosDef
  /-- The matrix `τ γ` is an isometry from `H x` to `H (γ • x)`. -/
  invariant γ x : (H (γ • x)).gramCols (τ γ) = H x
  /-- On the inner half of a disc of the class, `H` is a Hodge metric with bound `k` up to the
  factor `(1 + 1 / T) ^ k`. At the centre it agrees with `|a v|²` up to the factor `N`, for some `a`
  in the group `𝓐` of admitted changes of basis. -/
  disc c : 𝒟 c → IsNearlyHodge k T (H ∘ c) ∧ ∃ a ∈ 𝓐, IsComparable N (H (c 0)) (gramCols 1 a.1)

namespace IsNearlyHodgeMetric

variable (metric : IsNearlyHodgeMetric k T N τ H 𝒟 𝓐) {p p' : X} {c : ℝ}
include metric

/-- The pull-back along a continuous equivariant map that takes discs to discs. -/
theorem comp {G Y : Type} [Group G] [TopologicalSpace Y] [MulAction G Y] {f : Y → X}
    (hf : Continuous f) {ρ : G →* Γ} (equivariant : ∀ γ y, f (γ • y) = ρ γ • f y)
    {𝒟' : (ℂ → Y) → Prop} (maps : ∀ c, 𝒟' c → 𝒟 (f ∘ c)) :
    IsNearlyHodgeMetric k T N (τ.comp ρ) (H ∘ f) 𝒟' 𝓐 where
  continuous := metric.continuous.comp hf
  posDef _ := metric.posDef _
  invariant γ y := by simpa [equivariant] using metric.invariant (ρ γ) (f y)
  disc c hc := metric.disc _ (maps c hc)

/-- **The metric on linear maps is nearly Hodge.** The form `(H x)⁻¹ ⊗ H' x` is the norm of a matrix
as a map from the lattice with the metric `H x` to that with `H' x`, of the same rank. The bound `k`
becomes `4 k`, the factor `N` is squared, and all changes of basis are admitted. -/
theorem hom (metric' : IsNearlyHodgeMetric k T N τ' H' 𝒟 𝓐) (hN : (N * N : ℝ) ≤ N') :
    IsNearlyHodgeMetric (4 * k) T N' (τ.onMatrices τ') (fun x ↦ (H x)⁻¹ ⊗ₖ H' x) 𝒟 ⊤ where
  continuous :=
    have inverse := metric.continuous.matrix_inv fun _ ↦ (metric.posDef _).det_pos.ne'
    continuous_matrix fun _ _ ↦ (inverse.matrix_elem ..).mul (metric'.continuous.matrix_elem ..)
  posDef _ := (metric.posDef _).inv.kronecker (metric'.posDef _)
  invariant γ x := (gramCols_kronecker _ _ (τ.toHomUnits γ) _).trans
    congr($(metric.invariant γ x)⁻¹ ⊗ₖ $(metric'.invariant γ x))
  disc c hc := by
    -- Frames `a`, `a'` at the centre give the frame `z ↦ a' z a⁻¹`.
    obtain ⟨hodge, a, -, frame⟩ := metric.disc c hc
    obtain ⟨hodge', a', -, frame'⟩ := metric'.disc c hc
    exact ⟨hodge.inv_kronecker hodge',
      (((isUnit_transpose _).2 a⁻¹.isUnit).kronecker a'.isUnit).unit, trivial,
      (frame.inv_kronecker frame').mono hN⟩

theorem isComparable_smul (near : IsComparable c (H p) (H p')) (g : Γ) :
    IsComparable c (H (g • p)) (H (g • p')) := by
  simpa only [← metric.invariant g⁻¹ (g • _), inv_smul_smul] using!
    near.of_gramCols_eq (a := τ.toHomUnits g⁻¹) rfl

/-- If `g` moves the metric at `p` by a factor of at most `c`, then `g ^ k` moves it by at most
`c ^ k`. -/
theorem isComparable_pow_smul {g : Γ} (near : IsComparable c (H p) (H (g • p))) (k : ℕ) :
    IsComparable (c ^ k) (H p) (H (g ^ k • p)) := by
  induction k with
  | zero => simpa using .refl (metric.posDef p) le_rfl
  | succ k ih => simpa only [pow_succ, mul_smul] using ih.trans (metric.isComparable_smul near _)

/-- If the metrics at `p'` and `g p` agree up to the factor `c`, the matrix `τ g` has squared length
at most `c` times the rank for the form `(H p)⁻¹ ⊗ H p'`. -/
theorem dotProduct_vec_le {g : Γ} (near : IsComparable c (H p') (H (g • p))) :
    (↑) ∘ vec (τ g) ⬝ᵥ ((H p)⁻¹ ⊗ₖ H p') *ᵥ (↑) ∘ vec (τ g) ≤ c * Fintype.card ι := by
  have isometry : (↑) ∘ vec (τ g) ⬝ᵥ ((H p)⁻¹ ⊗ₖ H (g • p)) *ᵥ (↑) ∘ vec (τ g) =
      Fintype.card ι := by
    rw [← vec_map, (metric.posDef p).vec_dotProduct_kronecker, ← gramCols, metric.invariant,
      nonsing_inv_mul _ (metric.posDef p).det_pos.ne'.isUnit, trace_one]
  simpa [← isometry] using (IsComparable.refl (metric.posDef p).inv le_rfl).kronecker_le near _

end IsNearlyHodgeMetric
