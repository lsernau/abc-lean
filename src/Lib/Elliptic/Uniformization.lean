import Lib.Complex.Uniformization.Descent
import Lib.Elliptic.WeierstrassP

/-!
# Lattices and the uniformisation of elliptic curves

This file identifies the group of complex points of an elliptic curve with `ℂ` modulo its period
lattice. Let `W` be an elliptic curve over `ℂ` and `L` a lattice with `g₂ = c₄ / 12` and
`g₃ = c₆ / 216` (`IsPeriodPair`). The map `z ↦ (x, y)`, with `x = ℘ z - b₂ / 12` and
`y = (℘' z - a₁ x - a₃) / 2`, is a homomorphism of `ℂ` onto the points of `W` with kernel `L`
(`IsPeriodPair.point_add`, `point_surjective`, `point_eq_zero_iff`), and `W` determines the lattice
(`IsPeriodPair.lattice_eq`). Additivity and the last claim follow from Euler's addition theorem:
since `dz` is the invariant differential, the sum of the points with parameters `z + t` and `w - t`
has derivative zero in `t`.

For `τ` in the upper half plane, `weierstrassCurve τ` is the curve with `c₄ = E₄ τ` and `c₆ = E₆ τ`;
its period lattice is `2 π (ℤ + ℤ τ)` (`exists_isPeriodPair`), so its points form the group
`ℂ / (ℤ + ℤ τ)` (`exists_uniformisation`). The files of `Lib.Modular` use these results for
isogenies and torsion points.

Reference: Silverman, The Arithmetic of Elliptic Curves, 2nd ed., 2009; Euler's addition theorem.
-/

open UpperHalfPlane ModularForm Real Filter Topology

/-! ### The lattice `ℤ + ℤ τ` -/

namespace Modular

/-- The lattice `ℤ + ℤ τ`, with the periods `τ` and `1`. -/
noncomputable def periodPair (τ : ℍ) : PeriodPair where
  ω₁ := τ
  ω₂ := 1
  indep := LinearIndependent.pair_iff.2 fun s t h => by
    have hs : s = 0 := by simpa [τ.im_pos.ne'] using congrArg Complex.im h
    simpa [hs] using h

/-- The lattice point with the coordinates `(m, n)` is `m τ + n`. -/
theorem coe_latticeEquivProd_symm (τ : ℍ) (x : ℤ × ℤ) :
    ((periodPair τ).latticeEquivProd.symm x : ℂ) = x.1 * τ + x.2 :=
  ((periodPair τ).latticeEquiv_symm_apply x).trans (by simp [periodPair])

/-- The point `v₀ - v₁ τ` of the lattice `ℤ + ℤ τ`. The sign is chosen so that a matrix `γ` of
`SL(2, ℤ)` with bottom row `(c, d)` gives
`latticePoint (γ τ) (γ v) = latticePoint τ v / (c τ + d)`. -/
noncomputable def latticePoint (τ : ℍ) : (Fin 2 → ℤ) →+ ℂ :=
  .mk' (fun v => v 0 - v 1 * (τ : ℂ)) fun v w => by
    push_cast [Pi.add_apply]
    ring

@[simp] theorem latticePoint_apply (τ : ℍ) (v : Fin 2 → ℤ) :
    latticePoint τ v = v 0 - v 1 * (τ : ℂ) := rfl

/-- A point `v₀ - v₁ τ` determines its integer coordinates `v`. -/
theorem latticePoint_injective (τ : ℍ) : Function.Injective (latticePoint τ) := by
  refine (injective_iff_map_eq_zero _).2 fun v h => ?_
  have second : v 1 = 0 := by simpa [τ.im_pos.ne'] using congrArg Complex.im h
  simpa [funext_iff, second] using h

/-- The lattice `ℤ + ℤ τ` consists of the points `v₀ - v₁ τ` with integers `v₀`, `v₁`. -/
theorem mem_periodPair_lattice {τ : ℍ} {z : ℂ} :
    z ∈ (periodPair τ).lattice ↔ ∃ v, latticePoint τ v = z := by
  rw [PeriodPair.mem_lattice]
  exact ⟨fun ⟨m, n, h⟩ => ⟨![n, -m], by simpa [periodPair, add_comm] using h⟩,
    fun ⟨v, h⟩ => ⟨-v 1, v 0, by simpa [periodPair, neg_add_eq_sub] using h⟩⟩

/-- For `k ≥ 3` the Eisenstein sum of weight `k` of `ℤ + ℤ τ` is `2 ζ(k) E_k(τ)`. -/
theorem periodPair_G {k : ℕ} (hk : 3 ≤ k) (τ : ℍ) :
    (periodPair τ).G k = 2 * riemannZeta k * E hk τ := by
  let e := (finTwoArrowEquiv ℤ).trans (periodPair τ).latticeEquivProd.symm.toEquiv
  calc (periodPair τ).G k = ∑' v : Fin 2 → ℤ, EisensteinSeries.eisSummand k v τ := by
        simp [PeriodPair.G, ← e.tsum_eq, e, coe_latticeEquivProd_symm, EisensteinSeries.eisSummand]
    _ = 2 * riemannZeta k * (1 / 2 * eisensteinSeries (N := 1) 0 k τ) := by
        rw [tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk]
        ring

/-- Euler's value of `ζ(6)`, from the Bernoulli number `B₆ = 1 / 42`. -/
theorem _root_.riemannZeta_six : riemannZeta 6 = π ^ 6 / 945 := by
  have bernoulli_six : bernoulli 6 = 1 / 42 := by decide +kernel
  have euler := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  norm_num [bernoulli_six, Nat.factorial] at euler
  linear_combination euler

end Modular

/-! ### The points of a curve -/

namespace WeierstrassCurve

open PeriodPair

variable (W : WeierstrassCurve ℂ) (L : PeriodPair) {z w : ℂ}

/-- The lattice `L` has the invariants `g₂ = c₄ / 12` and `g₃ = c₆ / 216`, so it is the period
lattice of the invariant differential of `W`. -/
def IsPeriodPair : Prop := L.g₂ = W.c₄ / 12 ∧ L.g₃ = W.c₆ / 216

/-- The abscissa `℘ z - b₂ / 12` of the point of `W` with parameter `z`. The value is junk on the
lattice, where `℘` has its poles. -/
noncomputable def uniformisingX (z : ℂ) : ℂ := ℘[L] z - W.b₂ / 12

/-- The ordinate `(℘' z - a₁ x - a₃) / 2` of the point of `W` with parameter `z` and abscissa
`x`. The value is junk on the lattice. -/
noncomputable def uniformisingY (z : ℂ) : ℂ := (℘'[L] z - W.a₁ * W.uniformisingX L z - W.a₃) / 2

/-- Every complex number is the abscissa of a parameter outside the lattice. -/
theorem exists_uniformisingX_eq (x : ℂ) : ∃ z ∉ L.lattice, W.uniformisingX L z = x := by
  simpa [uniformisingX, sub_eq_iff_eq_add] using L.exists_weierstrassP_eq (x + W.b₂ / 12)

/-- The parameter `z` integrates the invariant differential: `dx / dz = 2 y + a₁ x + a₃`. -/
theorem hasDerivAt_uniformisingX (hz : z ∉ L.lattice) : HasDerivAt (W.uniformisingX L)
    (2 * W.uniformisingY L z + W.a₁ * W.uniformisingX L z + W.a₃) z :=
  ((L.hasDerivAt_weierstrassP hz).sub_const _).congr_deriv (by grind [uniformisingY])

namespace IsPeriodPair

variable {W L} (h : W.IsPeriodPair L)
include h

/-- For `z` outside a period lattice `L` of `W`, the derivative of the ordinate is
`dy / dz = 3 x ^ 2 + 2 a₂ x + a₄ - a₁ y`. -/
theorem hasDerivAt_uniformisingY (hz : z ∉ L.lattice) : HasDerivAt (W.uniformisingY L)
    (3 * W.uniformisingX L z ^ 2 + 2 * W.a₂ * W.uniformisingX L z + W.a₄ -
      W.a₁ * W.uniformisingY L z) z := by
  have dx := (W.hasDerivAt_uniformisingX L hz).const_mul W.a₁
  refine ((((L.hasDerivAt_derivWeierstrassP hz).sub dx).sub_const _).div_const 2).congr_deriv ?_
  simp only [h.1, uniformisingX, c₄, b₂, b₄]
  ring

variable [W.IsElliptic]

/-- For `z` outside a period lattice `L` of the elliptic curve `W`, the coordinates with parameter
`z` form a nonsingular point of `W`. -/
theorem nonsingular (hz : z ∉ L.lattice) :
    W.toAffine.Nonsingular (W.uniformisingX L z) (W.uniformisingY L z) := by
  -- Completing the square and the cube turns the equation of `W` into that of `℘`.
  have cubic := L.derivWeierstrassP_sq z hz
  simp only [h.1, h.2, c₄, c₆, b₂, b₄, b₆] at cubic
  rw [← Affine.equation_iff_nonsingular, Affine.equation_iff, uniformisingY, uniformisingX, b₂]
  linear_combination cubic / 4

open Classical in
/-- The uniformisation of `W`: the point of the curve with parameter `z`. It is the point at
infinity if `z` lies in the lattice, and `(uniformisingX z, uniformisingY z)` otherwise. -/
noncomputable def point (z : ℂ) : W.toAffine.Point :=
  if hz : z ∈ L.lattice then 0 else .some _ _ (h.nonsingular hz)

/-- Outside the lattice the uniformisation is given by `uniformisingX` and `uniformisingY`. -/
theorem point_of_notMem (hz : z ∉ L.lattice) : h.point z = .some _ _ (h.nonsingular hz) :=
  dite_eq_right hz

/-- The kernel of the uniformisation is the lattice. -/
theorem point_eq_zero_iff : h.point z = 0 ↔ z ∈ L.lattice := by
  by_cases hz : z ∈ L.lattice <;> simp [point, hz, Affine.Point.some_ne_zero]

/-- The uniformisation is periodic. -/
theorem point_add_of_mem (z : ℂ) (hw : w ∈ L.lattice) : h.point (z + w) = h.point z := by
  by_cases hz : z ∈ L.lattice <;> simp [point, hz, uniformisingX, uniformisingY,
    L.lattice.add_mem_iff_left hw, L.weierstrassP_add_coe z ⟨w, hw⟩,
    L.derivWeierstrassP_add_coe z ⟨w, hw⟩]

/-- Every point of the curve has a parameter. -/
theorem point_surjective : Function.Surjective h.point := by
  rintro (_ | ⟨x, y, hxy⟩)
  · exact ⟨0, h.point_eq_zero_iff.2 (zero_mem _)⟩
  -- Some `z` gives the abscissa, and the points with this abscissa have the parameters `± z`.
  obtain ⟨z, hz, rfl⟩ := W.exists_uniformisingX_eq L x
  obtain rfl | rfl := Affine.Y_eq_of_X_eq hxy.1 (h.nonsingular hz).1 rfl
  · exact ⟨z, h.point_of_notMem hz⟩
  · use -z
    simp [point, hz, uniformisingX, uniformisingY]
    ring

/-! ### The group law -/

/-- **Euler's addition theorem.** Let `L` and `L'` be period lattices of `W`, and let `z ∉ L` and
`w ∉ L'` give points with different abscissae. Then the sum of the points with the parameters
`z + t` for `L` and `w - t` for `L'` is constant for `t` near `0`. -/
theorem eventually_point_add_add_point_sub_eq {L' : PeriodPair} (h' : W.IsPeriodPair L')
    (hz : z ∉ L.lattice) (hw : w ∉ L'.lattice)
    (ne : W.uniformisingX L z ≠ W.uniformisingX L' w) :
    ∀ᶠ t in 𝓝 0, h.point (z + t) + h'.point (w - t) = h.point z + h'.point w := by
  -- The chord through `(x₁, y₁)` and `(x₂, y₂)` has the slope `m` and the third point `(x₃, y₃)`.
  let x₁ t := W.uniformisingX L (z + t)
  let y₁ t := W.uniformisingY L (z + t)
  let x₂ t := W.uniformisingX L' (w - t)
  let y₂ t := W.uniformisingY L' (w - t)
  let m t := (y₁ t - y₂ t) / (x₁ t - x₂ t)
  let x₃ t := W.toAffine.addX (x₁ t) (x₂ t) (m t)
  let y₃ t := W.toAffine.negAddY (x₁ t) (x₂ t) (y₁ t) (m t)
  have chord : ∀ᶠ t in 𝓝 0, z + t ∉ L.lattice ∧ w - t ∉ L'.lattice ∧ x₁ t - x₂ t ≠ 0 := by
    have off {L : PeriodPair} {f : ℂ → ℂ} (hf : Continuous f) (start : f 0 ∉ L.lattice) :
        ∀ᶠ t in 𝓝 0, f t ∉ L.lattice :=
      (L.isClosed_lattice.preimage hf).isOpen_compl.eventually_mem start
    have analytic : AnalyticAt ℂ (x₁ - x₂) 0 := by
      unfold x₁ x₂ uniformisingX
      fun_prop (disch := simpa)
    refine (off (by fun_prop) (by simpa)).and ((off (by fun_prop) (by simpa)).and ?_)
    exact analytic.continuousAt.eventually_ne (by simpa [x₁, x₂, sub_eq_zero])
  -- By the equations of the two points, the slope has the derivative `x₁ - x₂`, and the third point
  -- is at rest.
  have velocity : ∀ᶠ t in 𝓝 0, HasDerivAt (fun t ↦ (x₃ t, y₃ t)) 0 t := by
    filter_upwards [chord] with t ⟨h₁, h₂, ne⟩
    have eq₁ := (Affine.equation_iff ..).1 (h.nonsingular h₁).1
    have eq₂ := (Affine.equation_iff ..).1 (h'.nonsingular h₂).1
    have dx₁ := (W.hasDerivAt_uniformisingX L h₁).comp_const_add
    have dy₁ := (h.hasDerivAt_uniformisingY h₁).comp_const_add
    have dx₂ := (W.hasDerivAt_uniformisingX L' h₂).comp_const_sub
    have dy₂ := (h'.hasDerivAt_uniformisingY h₂).comp_const_sub
    have dm : HasDerivAt m (x₁ t - x₂ t) t :=
      ((dy₁.fun_sub dy₂).fun_div (dx₁.fun_sub dx₂) ne).congr_deriv <|
        div_eq_of_eq_mul (pow_ne_zero 2 ne) (by linear_combination 2 * (eq₂ - eq₁))
    have dx₃ : HasDerivAt x₃ 0 t :=
      (((((dm.fun_pow 2).add (dm.const_mul _)).sub_const _).sub dx₁).sub dx₂).congr_deriv (by grind)
    have dy₃ : HasDerivAt y₃ 0 t := ((dm.fun_mul (dx₃.fun_sub dx₁)).add dy₁).congr_deriv <| by
      simp only [x₃, m, Affine.addX]
      field_simp
      linear_combination eq₂ - eq₁
    exact dx₃.prodMk dy₃
  -- The sum is the negative of the third point.
  filter_upwards [chord, Complex.eventually_eq_of_hasDerivAt_zero velocity]
    with t ⟨h₁, h₂, ne'⟩ (rest : (x₃ t, y₃ t) = (x₃ 0, y₃ 0))
  simp (disch := grind) only [point_of_notMem, Affine.Point.add_of_X_ne',
    Affine.slope_of_X_ne, neg_inj, Affine.Point.some.injEq]
  simpa [x₃, y₃, m, x₁, y₁, x₂, y₂] using rest

/-- The difference of two affine points depends only on the difference `w` of their parameters. It
does not depend on the period lattice either. -/
theorem point_add_sub_point_eq {L' : PeriodPair} (h' : W.IsPeriodPair L') {u v : ℂ}
    (hu : u ∉ L.lattice ∧ u + w ∉ L.lattice) (hv : v ∉ L'.lattice ∧ v + w ∉ L'.lattice) :
    h.point (u + w) - h.point u = h'.point (v + w) - h'.point v := by
  -- Move both starting points by `t`. Their difference `f` is locally constant: add to both points
  -- a third one that moves backwards, and apply Euler's theorem.
  let f (t : ℂ) := h.point (u + t) - h'.point (v + t)
  have near (t) (ht : u + t ∉ L.lattice ∧ v + t ∉ L'.lattice) : ∀ᶠ t' in 𝓝 t, f t' = f t := by
    obtain ⟨x, hx⟩ :=
      Infinite.exists_notMem_finset {W.uniformisingX L (u + t), W.uniformisingX L' (v + t)}
    obtain ⟨z, hz, rfl⟩ := W.exists_uniformisingX_eq L x
    rw [← map_add_left_nhds_zero, eventually_map]
    filter_upwards [h.eventually_point_add_add_point_sub_eq h ht.1 hz (by grind),
      h'.eventually_point_add_add_point_sub_eq h ht.2 hz (by grind)] with s left right
    simp only [f, ← add_assoc]
    linear_combination (norm := abel) left - right
  -- So it is constant on the connected set of these `t`.
  have constant : f w = f 0 := eq_of_germ_isConstant_on (fun t ht ↦ ⟨f t, near t ht⟩)
    (L.isConnected_notMem_lattice L' u v).2 ⟨hu.2, hv.2⟩ (by simp [hu, hv])
  simpa [f, sub_eq_sub_iff_sub_eq_sub] using constant

/-- The uniformisation respects the difference of `z` and `w` if the point of `z` is neither zero
nor the point of `w`. -/
theorem point_sub_of_ne (ne_zero : h.point z ≠ 0) (ne : h.point z ≠ h.point w) :
    h.point (z - w) = h.point z - h.point w := by
  by_cases hw : w ∈ L.lattice
  · simpa [h.point_eq_zero_iff.2 hw] using (h.point_add_of_mem (z - w) hw).symm
  -- Write the difference of the points as the point of `v + (z - w)`. Then `v` lies in the lattice:
  -- otherwise the last theorem shows that the point of `v` is zero.
  obtain ⟨v, hv⟩ : ∃ v, h.point (v + (z - w)) = h.point z - h.point w :=
    h.point_surjective.comp (add_right_surjective (z - w)) _
  suffices mem : v ∈ L.lattice by rw [← hv, add_comm, h.point_add_of_mem _ mem]
  by_contra off
  have off' : v + (z - w) ∉ L.lattice := by rwa [← h.point_eq_zero_iff, hv, sub_eq_zero]
  have same : h.point (v + (z - w)) - h.point v = h.point (w + (z - w)) - h.point w :=
    h.point_add_sub_point_eq h ⟨off, off'⟩ ⟨hw, by simpa [← h.point_eq_zero_iff]⟩
  have zero : h.point v = 0 := by simpa [hv] using same
  exact off (h.point_eq_zero_iff.1 zero)

/-- **The uniformisation is a homomorphism** from `ℂ` to the group of points of the curve. -/
theorem point_add (z w : ℂ) : h.point (z + w) = h.point z + h.point w := by
  -- Subtract `z + w` from a general parameter `t`, at once and in two steps.
  have : Infinite W.toAffine.Point := .of_surjective (·.xRep 0) fun x ↦ by
    obtain ⟨t, ht, rfl⟩ := W.exists_uniformisingX_eq L x
    exact ⟨h.point t, by simp [h.point_of_notMem ht]⟩
  obtain ⟨P, general⟩ :=
    Infinite.exists_notMem_finset {0, h.point z, h.point (z + w), h.point z + h.point w}
  obtain ⟨t, rfl⟩ := h.point_surjective P
  have first : h.point (t - z) = h.point t - h.point z := h.point_sub_of_ne (by grind) (by grind)
  refine sub_right_injective (b := h.point t) ?_
  calc h.point t - h.point (z + w) = h.point (t - z - w) := by
        rw [sub_sub, h.point_sub_of_ne] <;> grind
    _ = h.point t - (h.point z + h.point w) := by rw [h.point_sub_of_ne] <;> grind

/-- **The equation of an elliptic curve determines its period lattice.** -/
theorem lattice_eq {L' : PeriodPair} (h' : W.IsPeriodPair L') : L.lattice = L'.lattice := by
  -- Write `w` as a difference of parameters outside each lattice: the two uniformisations agree.
  ext w
  have general (L : PeriodPair) : ∃ u, u ∉ L.lattice ∧ u + w ∉ L.lattice := by
    simpa [add_comm] using! (L.isConnected_notMem_lattice L 0 w).nonempty
  obtain ⟨u, hu⟩ := general L
  obtain ⟨v, hv⟩ := general L'
  have agree : h.point w = h'.point w := by
    simpa [point_add] using h.point_add_sub_point_eq h' hu hv
  rw [← h.point_eq_zero_iff, ← h'.point_eq_zero_iff, agree]

end IsPeriodPair

end WeierstrassCurve

/-! ### The curve of a point of the upper half plane -/

namespace Modular

variable (τ : ℍ)

/-- The Weierstrass curve `y ^ 2 = x ^ 3 - (E₄ τ / 48) x - E₆ τ / 864`, whose invariants are
`c₄ = E₄ τ` and `c₆ = E₆ τ`. Its points form the group `ℂ / (ℤ + ℤ τ)`. -/
noncomputable def weierstrassCurve : WeierstrassCurve ℂ := ⟨0, 0, 0, -E₄ τ / 48, -E₆ τ / 864⟩

@[simp] theorem weierstrassCurve_c₄ : (weierstrassCurve τ).c₄ = E₄ τ := by
  grind [weierstrassCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

@[simp] theorem weierstrassCurve_c₆ : (weierstrassCurve τ).c₆ = E₆ τ := by
  grind [weierstrassCurve, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₆]

@[simp] theorem weierstrassCurve_Δ : (weierstrassCurve τ).Δ = discriminant τ := by
  have relation : 1728 * (weierstrassCurve τ).Δ = E₄ τ ^ 3 - E₆ τ ^ 2 := by
    simpa using (weierstrassCurve τ).c_relation
  simp [discriminant_eq_E₄_cube_sub_E₆_sq, ← relation]

instance : (weierstrassCurve τ).IsElliptic := ⟨by simp [discriminant_ne_zero]⟩

open WeierstrassCurve PeriodPair in
/-- If `W` comes from the curve of `τ` by a change of variables with the scaling `u`, then
`2 π u (ℤ + ℤ τ)` is the period lattice of `W`. -/
theorem exists_isPeriodPair {τ : ℍ} {W : WeierstrassCurve ℂ} {C : VariableChange ℂ}
    (hC : C • weierstrassCurve τ = W) :
    ∃ L, W.IsPeriodPair L ∧ ∀ z, 2 * π * C.u.1 * z ∈ L.lattice ↔ z ∈ (periodPair τ).lattice := by
  have ne : 2 * π * C.u.1 ≠ 0 := by simp
  obtain ⟨L, hL⟩ := exists_mul_mem_iff (periodPair τ) ne
  -- The sums `G k` have weight `k` in the lattice; `c₄`, `c₆` have weights `4`, `6` in `u`.
  -- The values `ζ(4) = π ^ 4 / 90` and `ζ(6) = π ^ 6 / 945` cancel the powers of `π`.
  have G_eq k (hk : 3 ≤ k) : L.G k = 2 * riemannZeta k * E hk τ / (2 * π * C.u.1) ^ k := by
    rw [G_eq_div_of_mul_mem_iff ne hL, periodPair_G]
  subst hC
  refine ⟨L, ⟨?_, ?_⟩, hL⟩
  · suffices 60 * L.G 4 = C.u⁻¹ ^ 4 * E₄ τ / 12 by simpa [variableChange_c₄]
    simp [G_eq, riemannZeta_four]
    field
  · suffices 140 * L.G 6 = C.u⁻¹ ^ 6 * E₆ τ / 216 by simpa [variableChange_c₆]
    simp [G_eq, riemannZeta_six]
    field

open WeierstrassCurve PeriodPair in
/-- **Uniformisation by `τ`.** Let `W` come from the curve of `τ` by a change of variables with
the scaling `u`. Then there is a homomorphism `φ` of `ℂ` onto the points of `W` with the kernel
`ℤ + ℤ τ`, such that `φ z` has the abscissa `℘ z / (2 π u) ^ 2 - b₂ / 12` outside the kernel. That
every elliptic curve over `ℂ` comes from some `τ` is not proved here; it follows from
`jInvariant_surjective` in `Lib.Modular.Expansions.JInvariant`. -/
theorem exists_uniformisation {τ : ℍ} {W : WeierstrassCurve ℂ} [W.IsElliptic] {C : VariableChange ℂ}
    (hC : C • weierstrassCurve τ = W) :
    ∃ φ : ℂ →+ W.toAffine.Point, Function.Surjective φ ∧
      (∀ z, φ z = 0 ↔ z ∈ (periodPair τ).lattice) ∧ ∀ z ∉ (periodPair τ).lattice, ∃ y hxy,
        φ z = .some (℘[periodPair τ] z / (2 * π * C.u.1) ^ 2 - W.b₂ / 12) y hxy := by
  -- Scale the parameter by `2 π u`. The function `℘` is homogeneous of degree `-2`.
  obtain ⟨L, h, mem_iff⟩ := exists_isPeriodPair hC
  have hc : 2 * π * C.u.1 ≠ 0 := by simp
  refine ⟨.mk' (fun z => h.point (2 * π * C.u.1 * z)) fun z z' => by rw [mul_add, h.point_add],
    h.point_surjective.comp (mul_left_surjective₀ hc),
    fun z => h.point_eq_zero_iff.trans (mem_iff z), fun z hz => ?_⟩
  rw [← weierstrassP_mul hc mem_iff]
  exact ⟨_, _, h.point_of_notMem ((mem_iff z).not.2 hz)⟩

end Modular
