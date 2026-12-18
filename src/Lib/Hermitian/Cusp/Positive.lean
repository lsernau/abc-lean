import Lib.Hermitian.Slice.SpecialPoint
import Lib.Hermitian.BoundedDomain.Bounds
import Lib.Lie.Norm.Basic

/-!
# Imaginary translations and nonnegative elements

This file prepares the proof that for suitable nilpotent `N` the map `exp (i ad N)`, the analogue of
`w ↦ w + i` on the upper half plane, keeps a hermitian symmetric domain (`Cusp.exists_isTranslate`,
in a later file). The domain lies in the real Lie algebra `𝔤` of a hermitian datum `D`, with Killing
form `B`, Cartan involutions `θ_x` and tangent spaces `[x, 𝔤]`. Call `N` nonnegative if
`B(N, ·) ≥ 0` on the domain.

In a polydisc at `x` the translation by `∑ l_j e j` is computed in each half plane
(`Polydisc.isTranslate_point`, imported). Here a nonnegative isotropic `N` is shown to be such a sum
(`exists_eq_combination`). An abelian inner ideal, an abelian subspace `V` with `[V, [V, 𝔤]] ⊆ V`,
is the eigenspace of `ad H`, `H = [2 e, x]`, for the eigenvalue two, where `e`, the unit of `V` for
the product `[[v, x], w]`, is `∑ e j` in a suitable polydisc (`exists_topPart_eq`), and its elements
near `e` are nonnegative. Both facts on the cone come from `B(N, [v, [v, ·]]) ≥ 0` for `v ∈ V`
(`killing_lie_lie_nonneg`). The gradings `H` of nested inner ideals commute
(`Polydisc.grading_lie_grading`). This is used for the cusps (`Lib.Hermitian.Cusp.Family`) and the
descent from them.

Reference: Viviani, *A tour on Hermitian symmetric manifolds*, 2013, Thms 4.8, 4.10, §4.3; for inner
ideals, Benkart, 1977; for the cone, Paneitz, 1981.
-/

open Matrix Complex

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {x u v H N : Fin n → ℝ} {r : ℝ}

/-! ### Degrees -/

/-- Vectors of different degrees for a tangent vector at `x` are orthogonal for the Hodge form at
`x`. -/
theorem hodgeForm_eq_zero_of_mem_degrees {S : Set ℤ} {k : ℤ} (hx : x ∈ D.domain)
    (hH : H ∈ D.tangent x) (hu : u ∈ D.degrees H S) (hv : v ∈ D.degreePart H k) (ne : k ∉ S) :
    u ⬝ᵥ D.hodgeForm x *ᵥ v = 0 := by
  -- The Cartan involution at `x` changes the sign of the degree.
  have reflected : D.cartanInvolution x *ᵥ v ∈ D.degreePart H (-k) := D.mem_degreePart.2 <| by
    simpa using D.lie_cartanInvolution_mulVec (mem_periodPoints hx) hH (D.mem_degreePart.1 hv)
  simpa [LieLattice.hodgeForm, neg_mulVec] using D.killing_eq_zero_of_mem_degrees hu reflected

/-- For a tangent vector `H` at `x`, the Hodge form at `exp (ad H) x` pairs with `v` as the Hodge
form at `x` pairs with `exp (-2 ad H) v`. -/
theorem hodgeForm_innerAut_mulVec (hx : x ∈ D.domain) (hH : H ∈ D.tangent x) :
    D.hodgeForm (D.innerAut ℝ H *ᵥ x) = D.hodgeForm x * D.innerAut ℝ ((-2 : ℝ) • H) := by
  -- The Cartan involution there is `exp (2 ad H) θ_x = θ_x exp (-2 ad H)`, as `θ_x H = -H`.
  have period := mem_periodPoints hx
  have reflected : D.cartanInvolution x *ᵥ (-2 : ℝ) • H = (2 : ℝ) • H := by
    rw [mulVec_smul, D.cartanInvolution_mulVec_of_mem_tangent period hH, neg_smul_neg]
  simp only [LieLattice.hodgeForm, D.cartanInvolution_innerAut_mulVec period hH, neg_mul, mul_assoc,
    (isRealAut_cartanInvolution hx).isHom.mul_innerAut, reflected]

/-! ### Nonnegative elements -/

/-- The cone of *nonnegative* elements, those `N` whose Killing pairing with every point of the
domain is nonnegative: the dual cone of the domain. The automorphisms of the domain keep it. For
`𝔰𝔩₂` it is one half of the solid light cone. -/
def nonnegCone (D : HermitianDatum n) : PointedCone ℝ (Fin n → ℝ) :=
  .dual ((dotProductBilin ℝ ℝ).flip ∘ₗ (D.killing ℝ).mulVecLin) D.domain

/-- For `v` of degree two in a grading with the degrees `-2` to `2`, the series of `exp (ad v)`
stops after the square. -/
theorem _root_.LieLattice.IsBoundedGrading.innerAut_eq {L : LieLattice n} {𝕜 : Type} [RCLike 𝕜]
    {H v : Fin n → 𝕜} (grading : L.IsBoundedGrading 2 H) (hv : v ∈ L.degreePart H 2) :
    L.innerAut 𝕜 v = 1 + L.ad 𝕜 v + (2⁻¹ : 𝕜) • L.ad 𝕜 v ^ 2 := by
  -- The cube raises degrees by six.
  refine L.innerAut_eq_of_ad_cube_eq_zero (ext_iff_mulVec.2 fun a => ?_)
  have twice : ⁅v, ⁅v, a⁆⁆ ∈ L.degreeGE H 2 :=
    L.lie_mem_degrees hv (L.lie_mem_degrees (U := .Ici 0) hv (grading.ge trivial))
  simpa [pow_three, ← mulVec_mulVec] using grading.lie_eq_zero hv twice

/-- Let `v` have degree two in a grading with the degrees `-2` to `2`, and let the Killing product
`B(N, ·)` be nonnegative on the domain. Then `B(N, [v, [v, z]]) ≥ 0` for each point `z` of the
domain, as `[v, [v, z]]` is the axis of the parabola `exp (s ad v) z`, which lies in the domain. -/
theorem killing_lie_lie_nonneg (grading : D.IsBoundedGrading 2 H) (hv : v ∈ D.degreePart H 2)
    (hN : N ∈ D.nonnegCone) {z} (hz : z ∈ D.domain) : 0 ≤ N ⬝ᵥ D.killing ℝ *ᵥ ⁅v, ⁅v, z⁆⁆ := by
  -- The pairing of `N` with the point `exp (s ad v) z` is a quadratic `a s² / 2 + b s + c ≥ 0`.
  let B (w) := N ⬝ᵥ D.killing ℝ *ᵥ w
  let a := B ⁅v, ⁅v, z⁆⁆
  have parabola (s : ℝ) : 0 ≤ a / 2 * (s * s) + B ⁅v, z⁆ * s + B z := by
    have point : 0 ≤ B (D.innerAut ℝ (s • v) *ᵥ z) := hN ((isRealAut_innerAut _).mapsTo hz)
    refine point.trans_eq ?_
    simp [a, B, grading.innerAut_eq (Submodule.smul_mem _ s hv), add_mulVec, smul_mulVec, sq,
      ← mulVec_mulVec, mulVec_add, mulVec_smul]
    ring
  -- Add the values at `s` and `-s`. If `a < 0`, then `a s² + 2 c` is negative for large `s`.
  refine le_of_not_gt fun (neg : a < 0) => ?_
  obtain ⟨s, -, large⟩ := exists_lt_mul_self (-2 * B z / a)
  linarith [parabola s, parabola (-s), (div_lt_iff_of_neg neg).1 large]

/-- If `∑ l_j e j` has Hodge norm at most `r` at `x`, then each `l_j` is at most `r / 2`. -/
theorem Polydisc.le_half_of_hodgeNormSq_le (P : D.Polydisc x) {l} (hr : 0 ≤ r)
    (short : D.hodgeNormSq x (P.combination l) ≤ r ^ 2) (j) : l j ≤ r / 2 := by
  -- The squared norm is `4 ∑ l_j² a_j` with weights `a_j ≥ 1`.
  have term_le : l j * l j ≤ ∑ i, (l * l) i * P.weight i :=
    P.le_sum_mul_weight (f := l * l) (fun i ↦ mul_self_nonneg (l i)) j
  have sq_le : l j ^ 2 ≤ (r / 2) ^ 2 := by linarith [P.hodgeNormSq_combination l]
  exact le_of_sq_le_sq sq_le (by positivity)

/-! ### The grading of a polydisc

A polydisc at `x` has the vector `e = ∑ e j` and the tangent vector `H = [2 e, x]`, of speed two in
each half plane. The point `(i / 2, …, i / 2)` is `2 ^ (-ad H / 2) x`. -/

/-- Let `x` be a point of the domain. An idempotent `u` for the product `v w = [[v, x], w]` is the
sum `∑ e j` of the vectors of some polydisc at `x` (`Polydisc.unit`). -/
theorem exists_polydisc_of_idempotent (hx : x ∈ D.domain) (idempotent : ⁅⁅u, x⁆, u⁆ = u) :
    ∃ P : D.Polydisc x, P.unit = u := by
  -- The goal is a family `e` of nonzero orthogonal idempotents with `∑ e j = u`.
  simp only [Polydisc.unit, Polydisc.combination_apply]
  by_cases zero : u = 0
  · -- Take the empty family.
    exact ⟨{ mem := hx, ι := Empty, e := nofun, ne := nofun, lie_lie_eq := nofun }, by simp [zero]⟩
  · -- Take the family with the one member `u`.
    exact ⟨{ mem := hx, ι := Unit, e _ := u, ne _ := zero, lie_lie_eq := by simp [idempotent] },
      by simp⟩

namespace Polydisc

variable (P : D.Polydisc x)

/-- One has `[M, [M, x]] = -∑ l_j² e j` for `M = ∑ l_j e j`. -/
theorem combination_lie_lie (l) :
    ⁅P.combination l, ⁅P.combination l, x⁆⁆ = -P.combination (l * l) :=
  (lie_skew ..).symm.trans (congrArg Neg.neg (P.flatVector_lie_combination l l).1)

/-- The automorphism `2 ^ (-ad H / 2)`. It takes `x` to the point `(i / 2, …, i / 2)`
(`isTranslate_half`). -/
abbrev halving : Matrix (Fin n) (Fin n) ℝ := D.innerAut ℝ (-(Real.log 2 / 2) • P.grading)

/-- The automorphism `2 ^ (-ad H / 2)` halves the vectors of degree two for `H`. -/
theorem halving_mulVec (hv : v ∈ P.topPart) : P.halving *ᵥ v = (2⁻¹ : ℝ) • v := by
  rw [D.innerAut_mulVec_of_lie_eq_smul (a := -Real.log 2), Real.exp_neg, Real.exp_log two_pos]
  simp [D.mem_degreePart.1 hv, smul_smul]

/-- The vectors of degree two for `H` are twice as long at `2 ^ (-ad H / 2) x` as at `x`. -/
theorem hodgeNormSq_halving_mulVec (hv : v ∈ P.topPart) :
    D.hodgeNormSq (P.halving *ᵥ x) v = 2 ^ 2 * D.hodgeNormSq x v := by
  rw [← (D.isAutomorphism_innerAut _).hodgeNormSq_mulVec x, P.halving_mulVec hv,
    hodgeNormSq_smul_eq]
  ring

/-- If `v` has degree two for `H`, then `[e, [e, θ v]] = 2 v` for the Cartan involution `θ` at
`x`. -/
theorem unit_lie_lie_cartanInvolution (hv : v ∈ P.topPart) :
    ⁅P.unit, ⁅P.unit, D.cartanInvolution x *ᵥ v⁆⁆ = (2 : ℝ) • v := by
  -- Let `h = [e, x]` and `u = [x, v]`, so `θ v = v + 2 [x, u]`. Then `[e, v] = 0` and `[e, u] = v`.
  have unit : ⁅⁅P.unit, x⁆, v⁆ = v := P.mem_topPart_iff.1 hv
  have kills : ⁅P.unit, v⁆ = 0 := P.isBoundedGrading.lie_eq_zero P.unit_mem_topPart hv
  have once : ⁅P.unit, ⁅x, v⁆⁆ = v := by rw [leibniz_lie, unit, kills, lie_zero, add_zero]
  -- So `[e, [x, u]] = [h, u] + u`, and `[e, [h, u]] = -[e, u] + [h, v] = 0`.
  have zero : ⁅P.unit, ⁅⁅P.unit, x⁆, ⁅x, v⁆⁆⁆ = 0 := by
    rw [leibniz_lie, P.combination_lie_lie, mul_one, neg_lie, once, unit, neg_add_cancel]
  simp [D.cartanInvolution_mulVec_eq, leibniz_lie P.unit x ⁅x, v⁆, kills, once, zero, -lie_lie]

section Nested

variable {Q : D.Polydisc x} (nested : Q.unit ∈ P.topPart)
include nested

/-- If the unit `∑ e j` of a second polydisc at `x` has degree two for the grading of `P`, the two
gradings commute. -/
theorem grading_lie_grading : ⁅P.grading, Q.grading⁆ = 0 := by
  -- Let `H`, `H'` be the gradings, `H' = 2 [u, x]`. For `H` the unit `u` has degree two and `x` has
  -- degrees `≥ -2`, so `H'` has degrees `≥ 0`, and `[H, H']` has degrees `≥ 1`.
  have nonneg : Q.grading ∈ D.degreeGE P.grading 0 := Q.grading_eq ▸
    Submodule.smul_mem _ _ (D.lie_mem_degrees nested (P.isBoundedGrading.ge trivial))
  have positive : ⁅P.grading, Q.grading⁆ ∈ D.degreeGE P.grading 1 :=
    D.lie_mem_degreeGE_one nonneg
  -- So `[H, H']` is isotropic. As a bracket of tangent vectors it commutes with `x`, and the
  -- Killing form is negative definite on the centraliser of `x`.
  have period := mem_periodPoints P.mem
  have commute : ⁅x, ⁅P.grading, Q.grading⁆⁆ = 0 :=
    D.lie_lie_eq_zero_of_mem_tangent period P.grading_mem_tangent Q.grading_mem_tangent
  exact D.eq_zero_of_killing_nonneg period commute
    (D.killing_eq_zero_of_mem_degrees positive positive).ge

/-- If the unit `u = ∑ e j` of a second polydisc `Q` at `x` has degree two for the grading `H` of
`P`, then `u / 2` is the unit of a polydisc at `2 ^ (-ad H / 2) x` with the grading of `Q`. -/
theorem exists_polydisc_halving : ∃ R : D.Polydisc (P.halving *ᵥ x),
    R.unit = (2⁻¹ : ℝ) • Q.unit ∧ R.grading = Q.grading := by
  -- The automorphism `g = 2 ^ (-ad H / 2)` takes the idempotent `u` at `x` to the idempotent
  -- `g u = u / 2` at `g x`.
  set g := P.halving
  have aut : D.IsRealAut g := D.isRealAut_innerAut _
  have idempotent : ⁅⁅g *ᵥ Q.unit, g *ᵥ x⁆, g *ᵥ Q.unit⁆ = g *ᵥ Q.unit := by
    simp only [← aut.isHom.mulVec_lie, Q.mem_topPart_iff.1 Q.unit_mem_topPart]
  obtain ⟨R, unit⟩ := exists_polydisc_of_idempotent (aut.mapsTo P.mem) idempotent
  refine ⟨R, unit.trans (P.halving_mulVec nested), ?_⟩
  -- The new grading is the image under `g` of the grading of `Q`, which commutes with `H`.
  calc R.grading = g *ᵥ Q.grading := by
        rw [R.grading_eq, unit, Q.grading_eq, mulVec_smul, aut.isHom.mulVec_lie]
    _ = Q.grading := D.innerAut_mulVec_of_commute (by simp [P.grading_lie_grading nested])

end Nested

/-- The vector `e` has squared length at most `4 n`, as it is `4 ∑ a_j` with the weights `a_j`. -/
theorem hodgeNormSq_unit_le : D.hodgeNormSq x P.unit ≤ 4 * n := by
  simpa [P.hodgeNormSq_combination] using P.sum_weight_le

/-- If `v` has degree two for `H` and `|v|_x ≤ r`, then `B(v + r e / 2, ·) ≥ 0` on the domain. -/
theorem add_smul_mem_nonnegCone (hv : v ∈ P.topPart) (hr : 0 ≤ r)
    (short : D.hodgeNormSq x v ≤ r ^ 2) :
    v + (r / 2) • P.unit ∈ D.nonnegCone := fun z hz => by
  -- The vector `u = θ v - r x` is nonnegative, as `|θ v|_x ≤ r`. Now `[e, [e, u]] = 2 v + r e`.
  let u := D.cartanInvolution x *ᵥ v - r • x
  have nonneg : u ∈ D.nonnegCone := fun p hp => by
    simpa [u] using neg_le_of_abs_le (abs_killing_le_mul hp P.mem hr
      ((D.hodgeNormSq_cartanInvolution (mem_periodPoints P.mem) v).trans_le short))
  have image : v + (r / 2) • P.unit = (2⁻¹ : ℝ) • ⁅P.unit, ⁅P.unit, u⁆⁆ := by
    simp only [u, lie_sub, lie_smul, P.unit_lie_lie_cartanInvolution hv, P.combination_lie_lie,
      mul_one]
    module
  simpa [image, D.lie_dotProduct_killing, -lie_skew] using
    killing_lie_lie_nonneg P.isBoundedGrading P.unit_mem_topPart nonneg hz

/-- **The halving step.** The translation by `e / 2` takes the point `z = 2 ^ (-ad H / 2) x` back to
`x`, and the Hodge norms at the two points agree up to the factor two. -/
theorem isTranslate_half :
    D.IsTranslate (D.imaginaryTranslation ((2⁻¹ : ℝ) • P.unit)) (P.halving *ᵥ x) x ∧
      D.HodgeNormsComparable 2 x (P.halving *ᵥ x) := by
  -- The point `z` is `(i / 2, …, i / 2)`, as `-(log 2) H / 2` has the speeds `log (1 / 2)`.
  have speeds : -(Real.log 2 / 2) • P.grading = P.flatVector fun _ => Real.log 2⁻¹ := by
    simp [grading, flatVector, ← smul_lie, ← map_smul, Pi.smul_def, -neg_smul]
  have pos (j : P.ι) : 0 < (2⁻¹ : P.ι → ℝ) j := by simp
  rw [show P.halving *ᵥ x = P.point 2⁻¹ from congrArg (D.innerAut ℝ · *ᵥ x) speeds]
  constructor
  · -- The translation by `-e / 2` takes `x` to `z`. Apply its inverse.
    have eq : -((2⁻¹ : ℝ) • P.unit) = P.combination (2⁻¹ - 1) := by
      rw [← map_smul, ← map_neg]
      exact congrArg _ (funext (by norm_num))
    simpa using (P.isTranslate_point pos eq).1.neg
  · -- The coordinates `1 / 2` of `z` lie in `[1 / 2, 2]`.
    exact (P.hodgeNormsComparable_point_iff pos one_le_two).2 (by norm_num)

end Polydisc

/-- A nonnegative vector `N` with `B(N, N) = 0` is a combination `∑ l_j e j` of the vectors `e j` of
a polydisc at `x`, with positive `l_j`. -/
theorem exists_eq_combination (hN : N ∈ D.nonnegCone) (null : N ⬝ᵥ D.killing ℝ *ᵥ N = 0)
    (hx : x ∈ D.domain) :
    ∃ (P : D.Polydisc x) (l : P.ι → ℝ), N = P.combination l ∧ ∀ j, 0 < l j := by
  -- Write `H = [N, x]` as `[M, x]` with `M = ∑ l_j e j`.
  obtain ⟨P, l, pos, eq : ⁅N, x⁆ = _⟩ :=
    exists_eq_flatVector hx (Submodule.lie_mem_comm.1 lie_mem_tangent)
  let M := P.combination l
  -- The vector `N - M` commutes with `x`, but `B(N - M, N - M) = -2 B(N, M) ≥ 0`, as
  -- `-M = [R, [R, x]]` for `R = ∑ √l_j e j`. So it is zero.
  have commute : ⁅x, N - M⁆ = 0 := lie_eq_zero_comm.1 ((sub_lie ..).trans (sub_eq_zero.2 eq))
  have isotropic : M ⬝ᵥ D.killing ℝ *ᵥ M = 0 := P.killing_combination_self l
  let R := P.combination fun j => √(l j)
  have square : ⁅R, ⁅R, x⁆⁆ = -M := by simp [R, M, P.combination_lie_lie, Pi.mul_def, (pos _).le]
  have nonpos : 0 ≤ N ⬝ᵥ D.killing ℝ *ᵥ -M :=
    square ▸ killing_lie_lie_nonneg P.isBoundedGrading (P.combination_mem_topPart _) hN hx
  have nonneg : 0 ≤ (N - M) ⬝ᵥ D.killing ℝ *ᵥ (N - M) := by
    simpa [mulVec_sub, mulVec_neg, null, isotropic, D.killing_comm M N] using nonpos
  have zero : N - M = 0 := D.eq_zero_of_killing_nonneg (mem_periodPoints hx) commute nonneg
  exact ⟨P, l, sub_eq_zero.1 zero, pos⟩

/-! ### Inner ideals -/

variable {V : Submodule ℝ (Fin n → ℝ)} (hx : x ∈ D.domain)
  (abelian : ∀ v ∈ V, ∀ w ∈ V, ⁅v, w⁆ = 0)
  (inner : ∀ v ∈ V, ∀ w ∈ V, ∀ a, ⁅v, ⁅w, a⁆⁆ ∈ V)
include hx abelian inner

/-- **The unit of an abelian inner ideal.** Let `x` be a point of the domain, and let `V` be an
abelian subspace of `𝔤` with `[V, [V, 𝔤]] ⊆ V`; in `sl₂` the line through a nonzero nilpotent
element is one. Then some `e ∈ V` has `[[e, x], v] = v` for all `v ∈ V`: it is a unit for the
commutative product `v w = [[v, x], w]` on `V`. -/
theorem exists_unit_of_lie_lie_mem : ∃ e ∈ V, ∀ v ∈ V, ⁅⁅e, x⁆, v⁆ = v := by
  -- Let `π` be the projection onto `V` that is orthogonal for the Hodge form `Q`. Take
  -- `e = π (-2 x)`.
  have period := mem_periodPoints hx
  set Q := D.hodgeForm x
  let π := Q.orthogonalProj V
  let e := π *ᵥ ((-2 : ℝ) • x)
  have he : e ∈ V := orthogonalProj_mem _
  refine ⟨e, he, fun v hv => ?_⟩
  -- The multiplication `A` by `v` keeps `V` and is self-adjoint, so it commutes with `π`.
  let A := D.ad ℝ ⁅v, x⁆
  have keeps (w) (hw : w ∈ V) : A *ᵥ w ∈ V := Submodule.lie_mem_comm.1 (inner w hw v hv x)
  have adjoint : Aᵀ * Q = Q * A := D.transpose_ad_mul_hodgeForm_of_mem_tangent period
    (Submodule.lie_mem_comm.1 lie_mem_tangent)
  have commute : A * π = π * A :=
    mul_orthogonalProj_comm .rfl keeps fun _ => mulVec_mem_perp adjoint.symm keeps
  -- The vector `v` is nilpotent and commutes with each `w ∈ V`, so `Q(w, θ v) = -B(w, v) = 0`.
  have cube : D.ad ℝ v ^ 3 = 0 := ext_iff_mulVec.2 fun a => by
    simpa [pow_three, ← mulVec_mulVec] using abelian v hv _ (inner v hv v hv a)
  have perp : D.cartanInvolution x *ᵥ v ∈ Q.perp V := mem_perp.2 fun w hw => by
    simpa [Q, LieLattice.hodgeForm, mul_assoc, D.cartanInvolution_mul_self period, neg_mulVec] using
      D.killing_eq_zero_of_isNilpotent ⟨3, cube⟩ (abelian w hw v hv)
  -- The product is commutative, and `-2 [[v, x], x] = v - θ v`.
  calc ⁅⁅e, x⁆, v⁆ = ⁅⁅v, x⁆, e⁆ := by
        rw [lie_lie, abelian e he v hv, lie_zero, sub_zero, ← lie_skew, ← neg_lie, lie_skew]
    _ = π *ᵥ ⁅⁅v, x⁆, (-2 : ℝ) • x⁆ := by simpa only [← mulVec_mulVec] using! congr($commute *ᵥ _)
    _ = π *ᵥ (v - D.cartanInvolution x *ᵥ v) := by simp [D.lie_lie_self_eq, -lie_lie]
    _ = v := ((posDef_hodgeForm hx).nondegenerateOn V).orthogonalProj_eq_iff.2
        ⟨hv, by simpa using perp⟩

/-- **An abelian inner ideal is the part of degree two for a polydisc.** Here `V` is an abelian
subspace with `[V, [V, 𝔤]] ⊆ V`. -/
theorem exists_topPart_eq : ∃ P : D.Polydisc x, P.topPart = V := by
  -- Take the polydisc of the unit `e`. The part of degree two lies in `[e, [e, 𝔤]]`.
  obtain ⟨e, he, unit⟩ := exists_unit_of_lie_lie_mem hx abelian inner
  obtain ⟨P, rfl⟩ := exists_polydisc_of_idempotent hx (unit e he)
  have le : P.topPart ≤ V := fun v hv => by
    rw [← V.smul_mem_iff (two_ne_zero' ℝ), ← P.unit_lie_lie_cartanInvolution hv]
    exact inner _ he _ he _
  exact ⟨P, le.antisymm fun v hv => P.mem_topPart_iff.2 (unit v hv)⟩

end HermitianDatum
