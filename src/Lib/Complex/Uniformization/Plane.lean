import Lib.Complex.Holomorphic.LogDerivBound
import Lib.Complex.Uniformization.Covering

/-!
# Surfaces that are covered by the plane

This file treats the case of the uniformisation theorem in which the universal cover of a Riemann
surface `Y` is `ℂ`. The deck transformations are translations. Composing with the exponential
function if necessary, which omits a point of `Y`, and scaling, the covering has the period one.
If `Y` has a puncture, all periods are real. A lift of a puncture that avoids the real line is a map
to a half plane, to which `Uniformization.Covering` applies
(`IsHolomorphicCovering.exists_lift_of_plane`).
`Uniformization.Cusp` deduces that an affine curve that is covered by the plane contains arbitrarily
large discs about its point at infinity.

Reference: Forster, Lectures on Riemann Surfaces, 1981, §27.
-/

open Complex Filter Function Metric Set Topology
open UpperHalfPlane hiding I im re
open scoped ContDiff Manifold Real

/-- An entire function with an entire left inverse is affine. -/
theorem Differentiable.exists_eq_mul_add_of_leftInverse {d e : ℂ → ℂ} (hd : Differentiable ℂ d)
    (he : Differentiable ℂ e) (inverse : LeftInverse e d) : ∃ a, ∀ w, d w = a * w + d 0 := by
  -- The quotient `r w = w / (d w - d 0)` is a slope of `e`, so it is entire.
  let r := dslope e (d 0) ∘ d
  have r_eq (w) : (d w - d 0) * r w = w := by
    simpa [r, inverse _] using sub_smul_dslope e (d 0) (d w)
  -- As `d` is proper, the slope `1 / (d w - d 0) - r 0 / w` of `r` tends to zero at infinity.
  have proper : Tendsto d (cocompact ℂ) (cocompact ℂ) :=
    (inverse.isClosedEmbedding he.continuous hd.continuous).tendsto_cocompact
  have small : Tendsto (fun w ↦ (d w - d 0)⁻¹ - r 0 * w⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← cobounded_eq_cocompact] at proper ⊢
    simpa [comp_def] using
      (tendsto_inv₀_cobounded.comp ((tendsto_sub_const_cobounded (d 0)).comp proper)).sub
        (tendsto_inv₀_cobounded.const_mul (r 0))
  have zero (w) : dslope r 0 w = 0 := by
    refine (((he.dslope _).comp hd).dslope 0).apply_eq_of_tendsto_cocompact w (small.congr' ?_)
    filter_upwards [isCompact_singleton.compl_mem_cocompact] with w (ne : w ≠ 0)
    grind [dslope_of_ne, slope_def_field]
  -- By Liouville's theorem it is zero, so `r` is constant.
  have constant (w) : r w = r 0 := by
    simpa [zero, sub_eq_zero] using (sub_smul_dslope r 0 w).symm
  exact ⟨(r 0)⁻¹, fun w ↦ by grind [r_eq 1]⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {Y : Set X} {p : ℂ → X} {d : ℍ → X}

/-- A covering by the plane with a period `b ≠ 0` has the period one in the variable `z / b`. -/
theorem IsHolomorphicCovering.comp_mul (hp : IsHolomorphicCovering p Y) {b : ℂ} (ne : b ≠ 0)
    (period : Periodic p b) : IsHolomorphicCovering (p <| · * b) Y ∧ Periodic (p <| · * b) 1 :=
  ⟨hp.comp_homeomorph (.mulRight₀ b ne) (contMDiff_id.mul contMDiff_const),
    fun z ↦ by simp [add_mul, period _]⟩

variable (hp : IsHolomorphicCovering p Y)
include hp

/-- The deck transformations of a holomorphic covering `p` by the plane are translations: if
`p z = p z'`, then `z - z'` is a period of `p`. -/
theorem IsHolomorphicCovering.periodic {z z' : ℂ} (eq : p z = p z') :
    Periodic p (z - z') := by
  -- The deck transformation `g` from `z'` to `z` has an inverse, so it is affine.
  obtain ⟨g, g', hg, hg', inverse, lifts, rfl⟩ := hp.exists_leftInverse hp eq
  obtain ⟨a, affine⟩ := (hg.contDiff.differentiable (by simp)).exists_eq_mul_add_of_leftInverse
    (hg'.contDiff.differentiable (by simp)) inverse
  -- Unless `a = 1`, the map `g` fixes `g 0 / (1 - a)`. Then it is the identity, so `a = 1`.
  obtain rfl : a = 1 := by_contra fun ne ↦ by
    have fixed : g (g 0 / (1 - a)) = g 0 / (1 - a) :=
      (affine _).trans (by field [sub_ne_zero.2 (Ne.symm ne)])
    simpa [hp.eq_of_apply_eq hg.continuous continuous_id lifts fixed, Ne.symm ne] using affine 1
  exact fun w ↦ (congrArg p (by linear_combination affine z' - affine w)).trans (lifts w)

/-- If the plane covers a set `Y` with a finite complement (`hp`), then it covers some subset `Y'`
of `Y` with a finite complement by a map with the period one. -/
theorem IsHolomorphicCovering.exists_periodic (finite : Yᶜ.Finite) :
    ∃ Y' ⊆ Y, Y'ᶜ.Finite ∧ ∃ f : ℂ → X, IsHolomorphicCovering f Y' ∧ Periodic f 1 := by
  -- Take `Y` less a point if `p` is injective, and `Y` itself otherwise.
  by_cases injective : Injective p
  · -- Then `p` maps `ℂ ∖ 0` homeomorphically onto an open set, which `p ∘ exp` covers.
    have embedding := hp.contMDiff.isOpenEmbedding injective
    have covers : IsCoveringMapOn (p ∘ exp) (p '' {0}ᶜ) := .of_isCoveringMap_subtype
      (embedding.isOpenMap _ isOpen_compl_singleton) (⟨_, exp_ne_zero ·, rfl⟩)
      (isCoveringMap_exp.homeomorph_comp (embedding.homeomorphImage {0}ᶜ) :)
    have holomorphic : CMDiff ω (p ∘ exp) := hp.contMDiff.comp contDiff_exp.contMDiff
    -- This set is `Y` less a point, and `2 π i` is a period.
    have image : p '' {0}ᶜ = Y \ {p 0} := by
      simp [← hp.range_eq, image_compl_eq_range_sdiff_image injective]
    exact ⟨_, image.trans_le sdiff_subset, by simpa [image, compl_sdiff] using finite, _,
      comp_mul ⟨holomorphic, covers, by rw [range_comp, range_exp]⟩ two_pi_I_ne_zero
        (exp_periodic.comp p)⟩
  · -- Otherwise the difference of two points of a fibre is a period that is not zero.
    obtain ⟨z, w, eq, ne⟩ := not_injective_iff.1 injective
    exact ⟨Y, .rfl, finite, _, hp.comp_mul (sub_ne_zero.2 ne) (hp.periodic eq)⟩

variable (period : Periodic p 1) (hd : IsPuncturedDiscIn Y d)
include period hd

/-- Let the plane cover `Y` by a map with the period one. If `Y` has a puncture, then all periods
are real. -/
theorem IsHolomorphicCovering.im_eq_zero_of_periodic {b : ℂ} (hb : Periodic p b) : b.im = 0 := by
  -- Otherwise the periods `1` and `b` span a lattice `L`, and `Y` is the image of a torus.
  -- But the puncture leaves each compact set.
  by_contra ne
  let L : PeriodPair := ⟨1, b, (LinearIndependent.pair_iff' one_ne_zero).2 fun s real ↦
    ne (by simp [← real])⟩
  have invariant (w v) (hv : v ∈ L.lattice) : p (w + v) = p w := by
    obtain ⟨m, n, rfl⟩ := L.mem_lattice.1 hv
    exact (period.int_mul m).add_period (hb.int_mul n) w
  have torus : IsCompact Y := hp.range_eq ▸
    IsZLattice.isCompact_range_of_periodic _ p hp.contMDiff.continuous invariant
  simpa [hd.mem] using (hd.eventually_notMem torus .rfl).exists

/-- **The lift of a puncture to the plane.** Let the plane cover the set `Y` by a map with the
period one. Let `d` be a punctured disc in `Y`, read as a map on the half plane
(`IsPuncturedDiscIn`), that misses the image of the real line. Then `d = f ∘ φ` for another covering
`f` with the period one and a self-map `φ` of the half plane with `im (φ w) ≥ im w`. -/
theorem IsHolomorphicCovering.exists_lift_of_plane (off : ∀ w, d w ∉ range fun t : ℝ ↦ p t) :
    ∃ (f : ℂ → X) (φ : ℍ → ℍ),
      (IsHolomorphicCovering f Y ∧ Periodic f 1) ∧ (f <| φ ·) = d ∧ ∀ w, w.im ≤ (φ w).im := by
  -- A lift `ψ` of `d` is not real. After the reflection `z ↦ -z`, if need be, it is a map `χ` to
  -- the upper half plane.
  obtain ⟨ψ, hψ, lifts : ∀ w, p (ψ w) = d w⟩ := hp.exists_forall_apply_eq hd.contMDiff hd.mem
  replace off (w) : (ψ w).im ≠ 0 := fun zero ↦ by
    lift ψ w to ℝ using zero with t real
    exact off w ⟨t, by simp [real, lifts]⟩
  wlog upper : ∀ w, 0 < (ψ w).im generalizing p ψ
  · -- The sign of `im ψ` is constant, so it is negative. Replace `p z` by `p (-z)` and `ψ` by `-ψ`.
    have lower : ∀ w, (ψ w).im < 0 := by
      simpa [MapsTo, upper] using isPreconnected_univ.mapsTo_Ioi_or_Iio
        (Complex.continuous_im.comp hψ.continuous).continuousOn fun w _ ↦ off w
    obtain ⟨covers : IsHolomorphicCovering (p <| · * -1) Y, periodic⟩ :=
      hp.comp_mul (by simp) period.neg
    exact this covers periodic (-ψ) hψ.neg (lifts := by simpa using lifts)
      (off := by simpa using off) (upper := by simpa using lower)
  obtain ⟨χ, hχ, eq : ∀ w, χ w = ψ w⟩ := hψ.exists_coe_eq upper
  obtain rfl : (p ∘ (↑)) ∘ χ = d := funext (by simp [eq, lifts])
  -- As lifts are unique, `χ (w + 1) = χ w + m` for a period `m`, which is real and not zero.
  have m_period : Periodic p (χ ((1 : ℝ) +ᵥ .I) - χ .I) := hp.periodic (hd.periodic .I)
  lift (χ ((1 : ℝ) +ᵥ .I) - χ .I : ℂ) to ℝ
    using hp.im_eq_zero_of_periodic period hd m_period with m m_eq
  have continuous := hχ.continuous
  have closed (w) : p (χ ((1 : ℝ) +ᵥ w)) = p (m + χ w) := by
    simpa [add_comm, m_period _] using hd.periodic w
  have turn (w) : χ ((1 : ℝ) +ᵥ w) = m +ᵥ χ w := UpperHalfPlane.ext <|
    hp.eq_of_apply_eq (by fun_prop) (by fun_prop) closed (eq_add_of_sub_eq m_eq.symm) w
  have ne : m ≠ 0 :=
    hd.ne_zero_of_comp (hp.contMDiff.continuous.comp continuous_coe)
      (fun _ ↦ hp.mem _) hχ turn
  -- Divide by the period `a = |m|`: take `f z = p (z a)` and `φ = χ / a`.
  let a : {a : ℝ // 0 < a} := ⟨|m|, abs_pos.2 ne⟩
  have a_period : Periodic p a :=
    abs_by_cases (fun t : ℝ ↦ Periodic p t) m_period (by simpa using m_period.neg)
  have above (w : ℍ) : w.im ≤ (a⁻¹ • χ w).im := by
    simpa [le_inv_mul_iff₀ a.2] using hχ.abs_mul_im_le turn w
  exact ⟨(p <| · * a), (a⁻¹ • χ ·), hp.comp_mul (mod_cast a.2.ne') a_period,
    funext (by simp [inv_mul_eq_div, a.2.ne']), above⟩
