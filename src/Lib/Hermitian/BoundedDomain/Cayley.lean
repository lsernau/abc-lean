import Lib.Analysis.Calculus.Matrix
import Lib.Hermitian.SymmetricSpace.Geodesic

/-!
# Harish-Chandra's realisation of the domain as a bounded domain

This file proves that a hermitian symmetric domain is the open unit ball of a norm on a complex
vector space, as the upper half-plane is the unit disc.
The domain lies in the real Lie algebra `𝔤_ℝ`, with
Killing form `B`. For a point `y`, let `θ_y` be the Cartan involution, `𝔭_y = [y, 𝔤_ℝ]` the tangent
space, and `𝔭⁺_y`, `𝔭⁻_y` the eigenspaces of `ad y` in `𝔤_ℂ` for `i` and `-i`. The *spectral norm*
of `Z ∈ 𝔭⁻_y` (`spectralNorm`) is the supremum of `|Q(v, [Z, v])|` over the real `v` with
`Q(v, v) ≤ 1`, where `Q = -B(·, θ_y ·)` is the Hodge form. It is the largest eigenvalue of `ad b`,
`b` the real part of `Z`, so the largest absolute value of a speed of `b` on a polydisc
(`Polydisc.spectralNorm_eq`).

On a polydisc about `y`, the point `x = (i c_j)` solves `x - [b, x] = y + [b, y]` for the vector `b`
with the speeds `(c_j - 1) / (c_j + 1)`, which is the real part of the Harish-Chandra
coordinate `Z` of `x`. So the norm of `Z` measures the distance from `y`
(`hodgeNormsComparable_iff_spectralNorm_le`), and the coordinate maps the domain onto the
open unit ball (`image_harishChandraCoord`). The inverse is the *Cayley transform*
`Z ↦ (1 - ad b)⁻¹ (1 + ad b) y`. For a rational subalgebra `U` normalised by `y`, the points with
coordinate in `U ⊗ ℂ` lie in the weakly special subdomain of `U` through `y` (`slice`).

Reference: Viviani, A tour on Hermitian symmetric manifolds, 2013, Thms 2.22, 2.25, (2.8), (2.17)
(Harish-Chandra, Hermann), where the ball is described by the operator `[Z, ·] : 𝔭⁺ → 𝔨_ℂ`.
-/

open Matrix Complex Cocharacter Topology
open scoped BoundedContinuousFunction

noncomputable section

namespace HermitianDatum

variable {n : ℕ} (D : HermitianDatum n)

open Classical in
/-- The function `v ↦ Q(v, [Z, v])` on the unit ball of `𝔤_ℝ` for the Hodge form `Q` at a point `y`
of the domain, extended bilinearly to `𝔤_ℂ`. Its supremum norm is the spectral norm of `Z`. As it is
complex linear in `Z`, Schwarz's lemma applies to it. It is zero if `y` is not in the domain. -/
def rayleighQuotient (y : Fin n → ℝ) : (Fin n → ℂ) →L[ℂ] {v | D.hodgeNormSq y v ≤ 1} →ᵇ ℂ :=
  if hy : y ∈ D.domain then
    have : CompactSpace {v | D.hodgeNormSq y v ≤ 1} :=
      isCompact_iff_compactSpace.1 ((posDef_hodgeForm hy).isCompact_setOf_dotProduct_le 1)
    LinearMap.toContinuousLinearMap
      { toFun Z := .mkOfCompact <| .restrict _
          ⟨fun v => ofReal ∘ v ⬝ᵥ (D.hodgeForm y).map ofReal *ᵥ ⁅Z, ofReal ∘ v⁆,
            by simp only [← ad_mulVec, Function.comp_def]; fun_prop⟩
        map_add' Z W := by ext; simp [mulVec_add]
        map_smul' c Z := by ext; simp [mulVec_smul] }
  else 0

/-- The *spectral norm* at a point `y` of the domain: the supremum of `|Q(v, [Z, v])|` over the real
`v` with `Q(v, v) ≤ 1`, for the Hodge form `Q` at `y`. For `Z ∈ 𝔭⁻_y` it is the largest eigenvalue
of the self-adjoint map `ad (re Z)` (`spectralNorm_le_iff`); on the unit disc it is the absolute
value. -/
def spectralNorm (y : Fin n → ℝ) : Seminorm ℂ (Fin n → ℂ) :=
  (normSeminorm ℂ _).comp (D.rayleighQuotient y).toLinearMap

/-- The Cayley transform `(1 - ad b)⁻¹ (1 + ad b) y` of `Z`, where `b` is the real part of `Z`. For
`Z` in the unit ball of `𝔭⁻_y` it is the point of the domain with the Harish-Chandra coordinate
`Z`. -/
def cayley (y : Fin n → ℝ) (Z : Fin n → ℂ) : Fin n → ℝ :=
  ((1 - D.ad ℝ (re ∘ Z))⁻¹ * (1 + D.ad ℝ (re ∘ Z))) *ᵥ y

/-- The automorphism `exp (-t ad y)`: the rotation by the angle `t` about the point `y` of the
domain. For the base point it is `z ↦ e^(it) z` in a chart (`Chart.coord_rotation`). -/
def rotation (t : ℝ) (y : Fin n → ℝ) := D.innerAut ℝ (-t • y)

variable {D} {x y : Fin n → ℝ} {Z : Fin n → ℂ} {r : ℝ} {U : Submodule ℚ (Fin n → ℚ)}

theorem isRealAut_rotation (t y) : D.IsRealAut (D.rotation t y) := D.isRealAut_innerAut _

/-- The rotation by `t` about `y` multiplies `𝔭⁻_y` by `e^(it)`. -/
theorem rotation_mulVec (hZ : Z ∈ D.pMinus y) (t : ℝ) :
    (D.rotation t y).map ofReal *ᵥ Z = exp (t * I) • Z := by
  have smul_eq : ofReal ∘ (-t • y) = (-t : ℂ) • ofReal ∘ y := funext (by simp)
  rw [rotation, D.map_innerAut, LieLattice.innerAut, exp_eq_exp_ℂ, exp_mulVec_eq_smul]
  rw [LieLattice.ad_mulVec, smul_eq, smul_lie, D.mem_pMinus_iff_lie.1 hZ, smul_smul, neg_mul_neg]

/-! ### The spectral norm -/

section Spectral

variable (hy : y ∈ D.domain) (hZ : Z ∈ D.pMinus y)
include hy hZ

/-- The spectral norm of `Z ∈ 𝔭⁻_y` is at most `r ≥ 0` if and only if every eigenvalue of
`ad (re Z)` is at most `r`. -/
theorem spectralNorm_le_iff (hr : 0 ≤ r) :
    D.spectralNorm y Z ≤ r ↔ ∀ a ∈ spectrum ℝ (D.ad ℝ (re ∘ Z)), a ≤ r := by
  -- The real part of `Q(v, [W, v])` is `Q(v, [re W, v])`: in coordinates only `W` is not real.
  have period := mem_periodPoints hy
  have real (W v) :
      (D.rayleighQuotient y W v).re = v ⬝ᵥ (D.hodgeForm y * D.ad ℝ (re ∘ W)) *ᵥ v := by
    rw [← mulVec_mulVec, ad_mulVec]
    simp [rayleighQuotient, hy, dotProduct, mulVec, LieLattice.lie_apply]
  refine (BoundedContinuousFunction.norm_le hr).trans ⟨fun le a ha => ?_, fun le v => ?_⟩
  · -- Test the bound at an eigenvector of length one.
    obtain ⟨w, ne, eigen⟩ := mem_spectrum_iff_exists_mulVec_eq.1 ha
    let v := (√(D.hodgeNormSq y w))⁻¹ • w
    have unit : D.hodgeNormSq y v = 1 := by
      have pos : 0 < D.hodgeNormSq y w := period.2.dotProduct_mulVec_pos ne
      simp [v, hodgeNormSq_smul_eq, pos.le, pos.ne']
    calc a = a * D.hodgeNormSq y v := by rw [unit, mul_one]
      _ = (D.rayleighQuotient y Z ⟨v, unit.le⟩).re := by
          rw [real, ← mulVec_mulVec, mulVec_smul, eigen, smul_comm, mulVec_smul, dotProduct_smul]
          rfl
      _ ≤ r := (re_le_norm _).trans (le _)
  -- A factor `exp (i θ)` turns the value at `v` onto the positive real axis. It replaces `Z` by its
  -- image `W` under a rotation `g` about `y`, so `ad (re W)` is conjugate to `ad (re Z)`.
  obtain ⟨c, unit, turned⟩ := exists_norm_eq_mul_self (D.rayleighQuotient y Z v)
  obtain ⟨θ, rfl⟩ := (norm_eq_one_iff c).1 unit
  let W := exp (θ * I) • Z
  have aut := isRealAut_rotation θ y (D := D)
  have image : D.rotation θ y *ᵥ re ∘ Z = re ∘ W := by
    rw [← re_comp_map_ofReal_mulVec, rotation_mulVec hZ]
  have same : spectrum ℝ (D.ad ℝ (re ∘ W)) = spectrum ℝ (D.ad ℝ (re ∘ Z)) := by
    rw [← image, aut.isHom.ad_mulVec_eq_conj _ aut.isUnit.mul_val_inv]
    exact spectrum.units_conjugate (u := aut.isUnit.unit)
  have adjoint := D.transpose_ad_mul_hodgeForm_of_mem_tangent period
    (re_mem_tangent hy (Submodule.smul_mem _ (exp (θ * I)) hZ))
  calc _ = (D.rayleighQuotient y W v).re := by simpa [W] using congrArg re turned
    _ = v ⬝ᵥ (D.hodgeForm y * D.ad ℝ (re ∘ W)) *ᵥ v := real W v
    _ ≤ r * D.hodgeNormSq y v := period.2.form_le_of_spectrum_le adjoint (by rwa [same]) v
    _ ≤ r := mul_le_of_le_one_right hr v.2

/-- The eigenvalues of `ad (re Z)` are at most the spectral norm of `Z ∈ 𝔭⁻_y`. -/
theorem le_spectralNorm : ∀ a ∈ spectrum ℝ (D.ad ℝ (re ∘ Z)), a ≤ D.spectralNorm y Z :=
  (spectralNorm_le_iff hy hZ (apply_nonneg ..)).1 le_rfl

omit hy in
/-- If the real part of `Z ∈ 𝔭⁻_y` is tangent to a polydisc, the spectral norm of `Z` is the largest
absolute value of its speeds. -/
theorem Polydisc.spectralNorm_eq (P : D.Polydisc y) {t} (eq : re ∘ Z = P.flatVector t) :
    D.spectralNorm y Z = ‖t‖ := by
  have le_iff {r} (hr : 0 ≤ r) : D.spectralNorm y Z ≤ r ↔ ‖t‖ ≤ r := by
    simp only [spectralNorm_le_iff P.mem hZ hr, eq, P.forall_mem_spectrum_le_iff t hr,
      pi_norm_le_iff_of_nonneg hr, Real.norm_eq_abs]
  exact le_antisymm ((le_iff (norm_nonneg t)).2 le_rfl) ((le_iff (apply_nonneg ..)).1 le_rfl)

/-- For `Z ∈ 𝔭⁻_y`, the squared Hodge norm of `re Z` is at most `n` times the square of the spectral
norm of `Z`. -/
theorem hodgeNormSq_re_le : D.hodgeNormSq y (re ∘ Z) ≤ n * D.spectralNorm y Z ^ 2 :=
  D.hodgeNormSq_le_of_forall_mem_spectrum_le (mem_periodPoints hy) (re_mem_tangent hy hZ)
    (le_spectralNorm hy hZ)

/-- The spectral norm is a norm on `𝔭⁻_y`. -/
theorem eq_zero_of_spectralNorm_eq_zero (zero : D.spectralNorm y Z = 0) : Z = 0 :=
  have norm_eq : D.hodgeNormSq y (re ∘ Z) = 0 :=
    (hodgeNormSq_nonneg hy _).antisymm' (by simpa [zero] using hodgeNormSq_re_le hy hZ)
  injOn_re_pMinus hy hZ (zero_mem _)
    (eq_zero_of_hodgeNormSq_eq_zero hy norm_eq)

end Spectral

/-! ### The Harish-Chandra coordinate -/

section Coordinate

/-- The point `(i c_j)` of a polydisc about `y` has a Harish-Chandra coordinate whose real part is
`∑ τ_j [e j, y]` (`flatVector`), with the speeds `τ_j = (c_j - 1) / (c_j + 1)`. -/
theorem Polydisc.re_harishChandraCoord_point (P : D.Polydisc y) {c} (hc : ∀ j, 0 < c j) :
    re ∘ D.harishChandraCoord y (P.point c) = P.flatVector ((c - 1) / (c + 1)) := by
  -- The Cayley equation `y - x = [x + y, b]` is to be checked, for `b` the vector of speeds `τ`.
  -- For any `τ` the bracket `[x + y, b]` has the coefficients `τ (c + 1) / 2` at `e j` and
  -- `-τ (c⁻¹ + 1) / 2` at `θ (e j)`, while `y - x` has `(c - 1) / 2` and `(c⁻¹ - 1) / 2`.
  set τ := (c - 1) / (c + 1)
  refine (re_harishChandraCoord_eq_iff P.point_mem P.mem).2 ⟨P.flatVector_mem_tangent τ, ?_⟩
  have bracket : ⁅P.point c + y, P.flatVector τ⁆ = (2⁻¹ : ℝ) • (P.combination (τ * (c + 1)) -
      D.cartanInvolution y *ᵥ P.combination (τ * (c⁻¹ + 1))) := by
    rw [← lie_skew]
    simp only [P.point_eq hc, lie_sub, lie_smul, lie_add, P.flatVector_lie_combination]
    simp [flatVector, D.lie_lie_self_eq, mul_sub, mul_add, mulVec_sub, mulVec_add, neg_mulVec]
    module
  obtain ⟨up, down⟩ : τ * (c + 1) = c - 1 ∧ τ * (c⁻¹ + 1) = -(c⁻¹ - 1) := by
    constructor <;> ext j <;> simp [τ] <;> field [(hc j).ne', (add_pos (hc j) one_pos).ne']
  rw [bracket, up, down]
  simp [P.point_eq hc, mulVec_neg, -neg_sub]

/-- If all `c_j > 1`, the coordinate of the point `(i c_j)` of a polydisc about `y` has the spectral
norm `max |(c_j - 1) / (c_j + 1)|`. -/
theorem Polydisc.spectralNorm_harishChandraCoord_point (P : D.Polydisc y) {c} (hc : ∀ j, 1 < c j) :
    D.spectralNorm y (D.harishChandraCoord y (P.point c)) = ‖(c - 1) / (c + 1)‖ :=
  P.spectralNorm_eq (harishChandraCoord_mem_pMinus P.point_mem P.mem)
    (P.re_harishChandraCoord_point fun j ↦ one_pos.trans (hc j))

variable (hx : x ∈ D.domain) (hy : y ∈ D.domain)
include hx hy

/-- For `κ ≥ 1`, the Hodge norms at `y` and `x` agree up to `κ` if and only if the Harish-Chandra
coordinate of `x`, centred at `y`, has spectral norm at most
`(κ - 1) / (κ + 1) = tanh ((log κ) / 2)`. -/
theorem hodgeNormsComparable_iff_spectralNorm_le {κ : ℝ} (hκ : 1 ≤ κ) :
    D.HodgeNormsComparable κ y x ↔ D.spectralNorm y (D.harishChandraCoord y x) ≤
      (κ - 1) / (κ + 1) := by
  -- On a polydisc both sides say `c_j ≤ κ`, as `(c - 1) / (c + 1)` increases with `c`.
  obtain ⟨P, c, hc, rfl⟩ := exists_eq_point hx hy
  rw [P.hodgeNormsComparable_point_iff_le hc hκ, P.spectralNorm_harishChandraCoord_point hc,
    pi_norm_le_iff_of_nonneg (by bound)]
  refine forall_congr' fun j ↦ ?_
  calc c j ≤ κ ↔ (c j - 1) / (c j + 1) ≤ (κ - 1) / (κ + 1) := by
        rw [div_le_div_iff₀ (by linarith [hc j]) (by positivity)]
        constructor <;> intro <;> linarith
    _ ↔ |(c j - 1) / (c j + 1)| ≤ _ := by rw [abs_of_nonneg (by bound [hc j])]

/-- The Harish-Chandra coordinate of a point of the domain has spectral norm less than one. -/
theorem spectralNorm_harishChandraCoord_lt_one :
    D.spectralNorm y (D.harishChandraCoord y x) < 1 := by
  -- On a polydisc its speeds `(c_j - 1) / (c_j + 1)` lie between `0` and `1`.
  obtain ⟨P, c, hc, rfl⟩ := exists_eq_point hx hy
  rw [P.spectralNorm_harishChandraCoord_point hc, pi_norm_lt_iff one_pos]
  exact fun j ↦ show |(c j - 1) / (c j + 1)| < 1 by
    rw [abs_of_nonneg] <;> bound [hc j]

end Coordinate

/-- **Harish-Chandra's realisation and Hermann's convexity theorem.** The coordinate centred at `y`
maps the domain onto the open unit ball of `𝔭⁻_y` for the spectral norm: the convex set of the `Z`
for which all eigenvalues of `ad (re Z)` are less than one (`spectralNorm_le_iff`). -/
theorem image_harishChandraCoord (hy : y ∈ D.domain) :
    D.harishChandraCoord y '' D.domain = {Z ∈ D.pMinus y | D.spectralNorm y Z < 1} := by
  refine (Set.MapsTo.image_subset fun _ hx => ?_).antisymm fun Z hZ => ?_
  · exact ⟨harishChandraCoord_mem_pMinus hx hy, spectralNorm_harishChandraCoord_lt_one hx hy⟩
  -- The real part of `Z` has speeds `τ_j < 1` on a polydisc. Take `c_j = (1 + τ_j) / (1 - τ_j)`.
  obtain ⟨P, τ, pos, eq⟩ := exists_eq_flatVector hy (re_mem_tangent hy hZ.1)
  have norm_lt : ‖τ‖ < 1 := P.spectralNorm_eq hZ.1 eq ▸ hZ.2
  have lt (j) : τ j < 1 := lt_of_abs_lt ((norm_le_pi_norm τ j).trans_lt norm_lt)
  let c := (1 + τ) / (1 - τ)
  have hc (j) : 0 < c j := div_pos (add_pos one_pos (pos j)) (sub_pos.2 (lt j))
  have inverse : (c - 1) / (c + 1) = τ := funext fun j ↦ by
    simp only [c, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]
    field [(sub_pos.2 (lt j)).ne']
  -- The coordinate of the point `(i c_j)` has the real part of `Z`, so it is `Z`.
  have same : re ∘ D.harishChandraCoord y (P.point c) = re ∘ Z := by
    rw [P.re_harishChandraCoord_point hc, inverse, eq]
  exact ⟨_, P.point_mem, injOn_re_pMinus hy
    (harishChandraCoord_mem_pMinus P.point_mem hy) hZ.1 same⟩

/-! ### The Cayley transform -/

section Cayley

variable (hx : x ∈ D.domain) (hy : y ∈ D.domain)
include hx hy

theorem isUnit_one_sub_ad : IsUnit (1 - D.ad ℝ (re ∘ D.harishChandraCoord y x)) := by
  -- The eigenvalues of `ad (re Z)` are at most the spectral norm of `Z`, which is less than one.
  simpa using spectrum.notMem_iff.1 fun mem => (spectralNorm_harishChandraCoord_lt_one hx hy).not_ge
    (le_spectralNorm hy (harishChandraCoord_mem_pMinus hx hy) 1 mem)

open scoped Matrix.Norms.Operator in
/-- The Cayley transform is real analytic at the coordinate of each point of the domain. -/
theorem analyticAt_cayley : AnalyticAt ℝ (D.cayley y) (D.harishChandraCoord y x) := by
  have ad : AnalyticAt ℝ (fun Z => D.ad ℝ (re ∘ Z)) (D.harishChandraCoord y x) :=
    (D.analyticAt_ad _).comp ((ContinuousLinearMap.piMap fun _ : Fin n => reCLM).analyticAt _)
  exact (((analyticAt_const.sub ad).matrix_inv (isUnit_one_sub_ad hx hy)).mul
    (analyticAt_const.add ad)).mulVec analyticAt_const

/-- A point of the domain is the Cayley transform of its Harish-Chandra coordinate. -/
theorem cayley_harishChandraCoord : D.cayley y (D.harishChandraCoord y x) = x := by
  -- The point `x` solves the Cayley equation `(1 + ad b) y = (1 - ad b) x`.
  have : Invertible (1 - D.ad ℝ _) := (isUnit_one_sub_ad hx hy).invertible
  rw [cayley, ← mulVec_mulVec, inv_mulVec_eq_vec]
  have equation := ((re_harishChandraCoord_eq_iff hx hy).1 rfl).2
  rw [← lie_skew, lie_add] at equation
  simp only [sub_mulVec, add_mulVec, one_mulVec, ad_mulVec]
  linear_combination equation

end Cayley

/-! ### Properties of the coordinate -/

/-- A morphism `φ` maps the coordinate of `x` centred at `y` to the coordinate of `φ x` centred at
`φ y`. -/
theorem IsMorphism.harishChandraCoord_mulVec {n' : ℕ} {D' : HermitianDatum n'}
    {φ : Matrix (Fin n') (Fin n) ℝ} (hφ : D.IsMorphism D' φ) (hx : x ∈ D.domain)
    (hy : y ∈ D.domain) :
    D'.harishChandraCoord (φ *ᵥ y) (φ *ᵥ x) = φ.map ofReal *ᵥ D.harishChandraCoord y x := by
  -- The complexification of `φ` maps Hodge gradings to Hodge gradings.
  have complex : D.IsHom D'.toLieLattice (φ.map ofReal) := hφ.isHom.map ofRealHom
  apply (isTransversal_hodgeCocharacter hx hy).harishChandraCoord_map (φ.map ofReal).mulVecLin
    (isTransversal_hodgeCocharacter (hφ.mapsTo hx) (hφ.mapsTo hy)) <;>
    simp [LieLattice.hodgeCocharacter_mulVec, complex.mulVec_lie, mulVec_sub]

/-! ### Slices -/

namespace IsNormalisedSubalgebra

variable (hU : D.IsNormalisedSubalgebra U y)
include hU

/-- Translation by a complexified subalgebra does not leave its weakly special subdomain. Let `U` be
a rational Lie subalgebra normalised by the point `y` of the domain: its real span is stable under
`ad y`. Let `Z ∈ U ⊗ ℂ`, and suppose that `exp (ad Z)`, acting on the compact dual, maps `y` to a
point `x` of the domain. Then `x - y ∈ U ⊗ ℝ`, that is, `x` lies in the slice of `U` through `y`. -/
theorem mem_slice_of_isTranslate (hZ : Z ∈ U.complexSpan)
    (h : D.IsTranslate (D.innerAut ℂ Z) y x) : x ∈ D.slice U y := by
  -- The map `exp (ad Z)` moves `-i y` along `U ⊗ ℂ`, to a `ν` congruent to `-i x` modulo `𝔭⁺_x`.
  have closed := hU.isSubalgebra.piBaseChange ℂ
  have stable := hodgeCocharacter_lie_mem_iff.2 hU.ad_mem
  set ν := D.innerAut ℂ Z *ᵥ hodgeCocharacter y
  let w := hodgeCocharacter x - ν
  have congruent : w ∈ D.pPlus x := h.sub_mem_pPlus (D.isAutomorphism_innerAut Z)
  have along : ν - hodgeCocharacter y ∈ U.complexSpan :=
    D.innerAut_mulVec_sub_mem (closed Z hZ) (Submodule.lie_mem_comm.1 (stable Z hZ))
  have normal : ν ∈ U.complexSpan.normalizer := by
    simpa using add_mem (closed.le_normalizer along) stable
  -- So the orthogonal projection `π` onto `U ⊗ ℂ` keeps `𝔭⁺_x`, the part of degree one for `ν`.
  have regular := D.nondegenerateOn_piBaseChange hU.nondegenerateOn_killing ℂ
  set π := D.proj U.complexSpan
  have keeps : π *ᵥ w ∈ D.pPlus x := by
    rw [mem_pPlus_iff_of_sub_mem h.1 congruent, ← D.orthogonalProj_ad_comm normal,
      (mem_pPlus_iff_of_sub_mem h.1 congruent).1 congruent]
  -- Hence `1 - π` takes `-i (x - y)` into `𝔭⁺_x`. As `π` is real, it fixes `x - y`.
  have π_eq : (D.proj U.realSpan).map ofReal = π :=
    (D.map_proj _ ℂ).trans (by rw [U.piBaseChange_piBaseChange])
  have fixed : x - y = D.proj U.realSpan *ᵥ (x - y) := D.eq_of_sub_mem_pPlus <| by
    have split : hodgeCocharacter (x - y) = w + (ν - hodgeCocharacter y) := by simp [w]
    rw [LieLattice.hodgeCocharacter_mulVec, π_eq, split, mulVec_add,
      regular.orthogonalProj_eq_self_iff.2 along, add_sub_add_right_eq_sub]
    exact sub_mem congruent keeps
  exact ⟨h.1, hU.nondegenerateOn_killing_realSpan.orthogonalProj_eq_self_iff.1 fixed.symm⟩

/-- Let `U` be a rational subalgebra normalised by `y`. A point of the domain whose Harish-Chandra
coordinate centred at `y` lies in `U ⊗ ℂ` lies in the slice through `y` in the direction of `U`. -/
theorem mem_slice_of_harishChandraCoord_mem (hx : x ∈ D.domain)
    (mem : D.harishChandraCoord y x ∈ U.complexSpan) : x ∈ D.slice U y :=
  hU.mem_slice_of_isTranslate mem (isTranslate_harishChandraCoord hx hU.mem)

end IsNormalisedSubalgebra

end HermitianDatum
