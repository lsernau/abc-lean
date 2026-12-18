import Mathlib

/-!
# Sectors of the plane

This file gives a criterion for a path in the plane to stay eventually in a given sector. A *sector*
(`IsPlaneSector`) is the set of the points of `ℝ × ℝ` with polar coordinates `r ≥ 0` and
`s ≤ θ ≤ t`, where `s < t`; this set is `Real.sector s t`. It is a cone with interior points, and
its angle `t - s` may exceed `π`.

Let each linear form have eventually a constant sign along a path, or more generally along a filter.
If the path returns to a sector again and again, then it lies in it eventually
(`IsPlaneSector.eventually_mem_of_frequently`). Indeed the path is eventually inside or eventually
outside each half-plane. A sector of angle less than `π` is the intersection of two half-planes, and
a wider sector is the union of its halves. The first section shows that polynomials have eventually
constant signs, and that so do the linear combinations of two functions of eventually constant sign
of which one dominates the other.

The results are used in `New.Corollaries.IntegerValues`, on the values of a polynomial in two
variables at the integer points of a sector.
-/

open Asymptotics Filter Set SignType
open scoped Polynomial

/-! ### Signs -/

/-- A rational number keeps its sign when it is read as a real number. -/
theorem Rat.sign_cast (q : ℚ) : sign (q : ℝ) = sign q := by simp [sign_apply]

section

variable {ι K : Type*} [NormedField K] [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K]

/-- Asymptotically equivalent functions eventually have the same sign. -/
theorem Asymptotics.IsEquivalent.eventually_sign_eq {l : Filter ι} {u v : ι → K}
    (near : u ~[l] v) : ∀ᶠ i in l, sign (u i) = sign (v i) := by
  obtain ⟨φ, φ_pos, eq⟩ := near.exists_pos_eq_mul
  filter_upwards [φ_pos, eq] with i φ_pos eq
  simp [eq, sign_mul, φ_pos]

/-- Let `u = o(v)`, and let `u` and `v` eventually have constant signs. Then every linear
combination `α u + β v` eventually has a constant sign (which may be `0`). -/
theorem Asymptotics.IsLittleO.eventuallyConst_sign {l : Filter ι} {u v : ι → K} (small : u =o[l] v)
    (hu : l.EventuallyConst fun i ↦ sign (u i)) (hv : l.EventuallyConst fun i ↦ sign (v i))
    (α β : K) : l.EventuallyConst fun i ↦ sign (α * u i + β * v i) := by
  obtain rfl | hβ := eq_or_ne β 0
  · simpa [sign_mul] using! hu.comp (sign α * ·)
  -- Otherwise the term `β v` dominates.
  have dominant : l.EventuallyConst fun i ↦ sign (β * v i) := by
    simpa [sign_mul] using! hv.comp (sign β * ·)
  have near : (β * v ·) ~[l] fun i ↦ α * u i + β * v i :=
    .symm (((small.const_mul_left α).const_mul_right hβ).add_isEquivalent .refl)
  exact dominant.congr near.eventually_sign_eq

/-- For large positive `t`, a polynomial has at `t` the sign of its leading coefficient. -/
theorem Polynomial.eventually_sign_eval_atTop (r : K[X]) :
    ∀ᶠ t in atTop, sign (r.eval t) = sign r.leadingCoeff := by
  filter_upwards [r.isEquivalent_atTop_lead.eventually_sign_eq, eventually_gt_atTop 0]
    with t same pos
  simp [same, sign_mul, pos]

end

/-! ### Sectors -/

namespace Real

/-- The closed sector of the plane between the polar angles `s` and `t`: the points
`(r cos θ, r sin θ)` with `0 ≤ r` and `s ≤ θ ≤ t`. It is empty for `t < s`. -/
def sector (s t : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ r θ : ℝ, 0 ≤ r ∧ s ≤ θ ∧ θ ≤ t ∧ z = (r * cos θ, r * sin θ)}

variable {s t : ℝ}

/-- A sector of positive angle less than `π` is the intersection of the closed half-plane to the
left of its first side and the closed half-plane to the right of its second side. -/
theorem sector_eq_inter (hst : s < t) (narrow : t - s < π) : sector s t =
    {z | 0 ≤ -sin s * z.1 + cos s * z.2} ∩ {z | 0 ≤ sin t * z.1 + -cos t * z.2} := by
  -- In polar coordinates the two linear forms are `r sin (θ - s)` and `r sin (t - θ)`.
  have sides (r θ : ℝ) : -sin s * (r * cos θ) + cos s * (r * sin θ) = r * sin (θ - s) ∧
      sin t * (r * cos θ) + -cos t * (r * sin θ) = r * sin (t - θ) := by grind [sin_sub]
  ext z
  constructor
  · rintro ⟨r, θ, hr, hsθ, hθt, rfl⟩
    simp only [mem_inter_iff, mem_ofPred_eq, sides]
    constructor <;> exact mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  · rintro ⟨left, right⟩
    -- By continuity `z` lies on the line of some angle between `s` and `t`.
    obtain ⟨θ, ⟨hsθ, hθt⟩, on_line⟩ : ∃ θ ∈ Icc s t, -sin θ * z.1 + cos θ * z.2 = 0 :=
      intermediate_value_Icc' hst.le (by fun_prop) ⟨by grind, left⟩
    obtain ⟨r, rfl⟩ : ∃ r, z = (r * cos θ, r * sin θ) :=
      ⟨z.1 * cos θ + z.2 * sin θ, by grind [sin_sq_add_cos_sq θ]⟩
    -- One of the two sines is positive, so `r ≥ 0`.
    simp only [mem_ofPred_eq, sides] at left right
    refine ⟨r, θ, ?_, hsθ, hθt, rfl⟩
    obtain rfl | lt := hsθ.eq_or_lt
    · exact nonneg_of_mul_nonneg_left right (sin_pos_of_pos_of_lt_pi (sub_pos.2 hst) narrow)
    · exact nonneg_of_mul_nonneg_left left (sin_pos_of_pos_of_lt_pi (sub_pos.2 lt) (by linarith))

theorem sector_union {m : ℝ} (hsm : s ≤ m) (hmt : m ≤ t) :
    sector s m ∪ sector m t = sector s t := by
  simp only [sector, ← ofPred_or, ← exists_or]
  -- An angle between `s` and `t` lies on one side of `m`.
  grind

end Real

open Real hiding sign

/-- A set is a closed sector of the plane, with vertex at the origin and positive angle: it is the
set `sector s t` of the points `(r cos θ, r sin θ)` with `0 ≤ r` and `s ≤ θ ≤ t`, for some `s < t`.
It need not be convex, as the union of three quadrants shows. The whole plane is a sector too. -/
def IsPlaneSector (S : Set (ℝ × ℝ)) : Prop := ∃ s t, s < t ∧ S = sector s t

namespace IsPlaneSector

variable {S : Set (ℝ × ℝ)}

/-- The whole plane is a sector, of angle `2 π`. -/
theorem univ : IsPlaneSector univ := by
  refine ⟨-π, π, neg_lt_self pi_pos, (eq_univ_of_forall fun z ↦ ?_).symm⟩
  let w : ℂ := ⟨z.1, z.2⟩
  exact ⟨‖w‖, w.arg, norm_nonneg w, w.neg_pi_lt_arg.le, w.arg_le_pi, by simp [w]⟩

/-- A sector is stable under multiplication by nonnegative numbers. -/
theorem smul_mem (h : IsPlaneSector S) {z : ℝ × ℝ} (hz : z ∈ S) {c : ℝ} (hc : 0 ≤ c) :
    c • z ∈ S := by
  obtain ⟨s, t, -, rfl⟩ := h
  obtain ⟨r, θ, hr, hsθ, hθt, rfl⟩ := hz
  exact ⟨c * r, θ, mul_nonneg hc hr, hsθ, hθt, by simp [mul_assoc]⟩

/-- The interior of a sector is stable under multiplication by positive numbers. -/
theorem smul_mem_interior (h : IsPlaneSector S) {z : ℝ × ℝ} (hz : z ∈ interior S) {c : ℝ}
    (hc : 0 < c) : c • z ∈ interior S :=
  (isOpenMap_smul₀ hc.ne').mapsTo_interior (fun _ hz ↦ h.smul_mem hz hc.le) hz

/-- A sector has interior points. -/
theorem interior_nonempty (h : IsPlaneSector S) : (interior S).Nonempty := by
  -- The exponential map is open, and it takes a strip into the sector.
  obtain ⟨s, t, hst, rfl⟩ := h
  let polar : ℂ → ℝ × ℝ := Complex.equivRealProdCLM ∘ Complex.exp
  have open_map : IsOpenMap polar := Complex.equivRealProdCLM.isOpenMap.comp Complex.isOpenMap_exp
  have strip : MapsTo polar (Complex.im ⁻¹' Icc s t) (sector s t) := fun w hw ↦
    ⟨exp w.re, w.im, exp_nonneg _, hw.1, hw.2, by simp [polar, Complex.exp_re, Complex.exp_im]⟩
  obtain ⟨θ, between⟩ := exists_between hst
  exact ⟨polar ⟨0, θ⟩, open_map.mapsTo_interior strip (by simpa [Complex.interior_preimage_im])⟩

/-- Let every linear form have eventually a constant sign along a filter `l` on the plane. If a
sector meets every member of `l`, then it is a member of `l`. -/
theorem eventually_mem_of_frequently (h : IsPlaneSector S) {l : Filter (ℝ × ℝ)}
    (mem : ∃ᶠ z in l, z ∈ S) (signs : ∀ a b, l.EventuallyConst fun z ↦ sign (a * z.1 + b * z.2)) :
    ∀ᶠ z in l, z ∈ S := by
  -- It is enough that membership in `S` is eventually constant. This holds for a half-plane, and
  -- it passes to intersections and unions.
  refine (eventuallyConst_pred.1 ?_).resolve_right mem
  clear mem
  have half_plane (a b : ℝ) : l.EventuallyConst fun z ↦ 0 ≤ a * z.1 + b * z.2 := by
    simpa [Function.comp_def] using (signs a b).comp (0 ≤ ·)
  obtain ⟨s, t, hst, rfl⟩ := h
  -- If `t - s < 2 ^ n`, then `n` bisections bring the angle below one, which is less than `π`.
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t - s) one_lt_two
  induction n generalizing s t with
  | zero =>
    -- A narrow sector is the intersection of two half-planes.
    rw [sector_eq_inter hst (by linarith [two_le_pi])]
    exact (half_plane ..).comp₂ And (half_plane ..)
  | succ n ih =>
    -- A wider sector is the union of its two halves.
    rw [pow_succ] at hn
    rw [← sector_union (m := (s + t) / 2) (by linarith) (by linarith)]
    exact (ih s _ (by linarith) (by linarith)).comp₂ Or (ih _ t (by linarith) (by linarith))

end IsPlaneSector
