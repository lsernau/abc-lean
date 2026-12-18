import Lib.Hermitian.BoundedDomain.Automorphy

/-!
# The action of automorphisms in a chart

This file writes the action of automorphisms of a hermitian symmetric domain in complex coordinates.
The domain is that of `D`, a Lie algebra over `ℤ` with a base point (`HermitianDatum`). A
Harish-Chandra chart `c` identifies it with a bounded convex open set `c.target ⊆ ℂ^N`, `N = D.dim`,
and the base point with `0`, as the Cayley transform does for the half-plane and the disc. A *real
automorphism* `g` (`IsRealAut`), an automorphism of the real Lie algebra that maps the domain into
itself, acts on `c.target` by `c.act g`.

The action is holomorphic in the point (`analyticOnNhd_act`) and jointly continuous (`tendsto_act`),
and by Schwarz's lemma all automorphisms are equicontinuous at `0` (`eventually_norm_act_sub_lt`).
For a monoid with dense orbits (`HasDenseOrbits`), continuous maps that agree on the orbit of `0`
agree (`eq_of_eventually_orbit`). Used in `Lib.Hermitian.BoundedDomain.Rotation`,
`Lib.Automorphic.Holomorphic` and `New.Shimura.SmallForms.Deformation`.
-/

open Matrix Set Complex

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {g g' : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
  {z : Fin D.dim → ℂ}

variable (D) in
/-- The members `w` of a monoid, called *words*, act on the domain by real automorphisms `π w`, and
all orbits are dense. An example is `SL₂(ℤ[1/p])` on the upper half-plane. -/
structure HasDenseOrbits {W : Type} [Monoid W] (π : W →* Matrix (Fin n) (Fin n) ℝ) : Prop where
  isRealAut (w) : D.IsRealAut (π w)
  /-- The orbit of each point of the domain is dense in the domain. -/
  dense : ∀ {x}, x ∈ D.domain → D.domain ⊆ closure (range (π · *ᵥ x))

namespace Chart

variable (c : D.Chart)

/-- The base point is the origin of each chart. -/
@[simp] theorem coord_base : c.coord D.base = 0 :=
  c.injective <| by
    rw [c.basis_mulVec_harishChandraCoord base_mem_domain, harishChandraCoord_self, mulVec_zero]

@[simp] theorem point_zero : c.point 0 = D.base := by
  rw [← c.coord_base, c.point_coord base_mem_domain]

theorem target_mem_nhds : c.target ∈ nhds 0 :=
  c.isOpen_target.mem_nhds (by simpa using c.coord_mem base_mem_domain)

/-- The action of a matrix `g` on the domain in the coordinates of the chart,
`z ↦ coord (g · point z)`. For the disc it is a Möbius map. -/
protected noncomputable def act (g : Matrix (Fin n) (Fin n) ℝ) (z : Fin D.dim → ℂ) :
    Fin D.dim → ℂ :=
  c.coord (g *ᵥ c.point z)

theorem act_mem (hg : D.IsRealAut g) : MapsTo (c.act g) c.target c.target :=
  fun _ hz ↦ c.coord_mem (hg.mapsTo (c.point_mem hz))

theorem point_act (hg : D.IsRealAut g) (hz : z ∈ c.target) : c.point (c.act g z) = g *ᵥ c.point z :=
  c.point_coord (hg.mapsTo (c.point_mem hz))

protected theorem act_mul (hg' : D.IsRealAut g') (hz : z ∈ c.target) :
    c.act (g * g') z = c.act g (c.act g' z) := by
  rw [Chart.act, ← mulVec_mulVec, ← c.point_act hg' hz, ← Chart.act]

protected theorem act_one (hz : z ∈ c.target) : c.act 1 z = z := by
  rw [Chart.act, one_mulVec, c.coord_point hz]

theorem analyticOnNhd_act (hg : D.IsRealAut g) : AnalyticOnNhd ℂ (c.act g) c.target :=
  c.isHolomorphic_coord.analyticOnNhd_comp (c.isHolomorphicMap_point.mulVec hg.toIsMorphism)

/-- The action is continuous in the matrix and the point together, at each pair of a real
automorphism and a point of the chart. -/
theorem tendsto_act (hg : D.IsRealAut g) (hz : z ∈ c.target) :
    Filter.Tendsto c.act.uncurry (nhds (g, z)) (nhds (c.act g z)) :=
  have point := (c.isHolomorphicMap_point.analyticOnNhd z hz).continuousAt
  have moved : ContinuousAt (fun p : Matrix _ _ ℝ × _ ↦ p.1 *ᵥ c.point p.2) (g, z) := by fun_prop
  (c.analyticOnNhd_coord _ (hg.mapsTo (c.point_mem hz))).continuousAt.tendsto.comp moved

/-- A real automorphism that takes `0` to a point `z` near `0` has an automorphy factor of absolute
value at most `2` at the base point. -/
theorem eventually_norm_automorphyFactor_le : ∀ᶠ z in nhds 0, ∀ {g}, D.IsRealAut g →
    c.act g 0 = z → ‖D.automorphyFactor (g.map ofReal) D.base‖ ≤ 2 := by
  -- It is the inverse of the metric at the image of the base point, which is near `1`.
  have kernel : ContinuousAt (fun z => (D.kernelMetric (c.point z) : ℝ)) 0 :=
    (continuousOn_kernelMetric.comp c.isHolomorphicMap_point.continuousOn
      fun _ => c.point_mem).continuousAt c.target_mem_nhds
  filter_upwards [kernel.eventually_const_le (u := 2⁻¹) (by norm_num [kernelMetric_base])]
    with _ large g hg rfl
  have inverse : D.kernelMetric (g *ᵥ D.base) * ‖D.automorphyFactor (g.map ofReal) D.base‖ = 1 := by
    simpa [kernelMetric_base] using hg.kernelMetric_mul_norm_automorphyFactor base_mem_domain
  rw [c.point_act hg (mem_of_mem_nhds c.target_mem_nhds), point_zero] at large
  exact (eq_inv_of_mul_eq_one_right inverse).trans_le (inv_le_of_inv_le₀ two_pos large)

/-- If `x` is near `0`, the images of `x` and `0` under every real automorphism are within `r` of
each other. This is Schwarz's lemma, as the domain is bounded. -/
theorem eventually_norm_act_sub_lt {r} (pos : 0 < r) :
    ∀ᶠ x in nhds 0, ∀ {g}, D.IsRealAut g → ‖c.act g x - c.act g 0‖ < r := by
  obtain ⟨M, le⟩ := c.isBounded_target.exists_norm_le
  exact (SeveralVariables.eventually_norm_sub_lt _ c.target_mem_nhds M pos).mono fun x close g hg ↦
    close _ (c.analyticOnNhd_act hg).differentiableOn fun z hz ↦ le _ (c.act_mem hg hz)

variable {W} [Monoid W] {π : W →* Matrix (Fin n) (Fin n) ℝ} (dense : D.HasDenseOrbits π)
include dense

/-- If the orbits are dense in the domain, they are dense in the image of the chart. -/
theorem target_subset_closure (hz : z ∈ c.target) :
    c.target ⊆ closure (range fun w ↦ c.act (π w) z) := fun x hx ↦ by
  simpa [c.coord_point hx, ← range_comp] using! mem_closure_image
    (c.analyticOnNhd_coord _ (c.point_mem hx)).continuousAt
    (dense.dense (c.point_mem hz) (c.point_mem hx))

/-- Two maps that are continuous at `z` and agree on the orbit of `0` near `z` agree at `z`. -/
theorem eq_of_eventually_orbit {F} [TopologicalSpace F] [T2Space F] {f g : _ → F}
    (hz : z ∈ c.target) (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (eq : ∀ᶠ x in nhds z, ∀ w, c.act (π w) 0 = x → f x = g x) : f z = g z :=
  tendsto_nhds_unique_of_frequently_eq hf hg <| (mem_closure_iff_frequently.1 <|
    c.target_subset_closure dense (mem_of_mem_nhds c.target_mem_nhds) hz).mp <|
      eq.mono fun _ eq ⟨w, hw⟩ ↦ eq w hw

end Chart

end HermitianDatum
