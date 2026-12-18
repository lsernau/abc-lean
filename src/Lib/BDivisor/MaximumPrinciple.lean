import Lib.BDivisor.Duality
import Lib.BDivisor.Metric
import Lib.Complex.Multivalued.Model
import Lib.Complex.Plurisubharmonic.BernsteinWalsh
import Lib.Complex.RiemannDomain.Plurisubharmonic

/-!
# A plurisubharmonic weight makes a b-divisor nonnegative on movable curves

This file proves the main step in showing that a divisor with a singular metric of semipositive
curvature is pseudo-effective. Let `M` be an étale model of a function field `K / k`, with `k ⊆ ℂ`
algebraically closed in `K`, and let `w` be a weight on a b-divisor `D` (`IsWeightOn`), the
potential of a metric.

If `w` is plurisubharmonic and finite at a generic point, then `D` has nonnegative degree on each
curve through the generic point, that is, on each `K / F` of transcendence degree one: it is
nonnegative on movable curves (`IsWeightOn.isNonnegOnMovableCurves`). Otherwise a section `t` of a
multiple of `-D` makes the subharmonic function `r w + log |t|` bounded above, and small near the
zeros of a coordinate, against Liouville's theorem (`IsPotential.apply_mul_coord_eq_zero`). The
proof takes place on the universal cover, so `w` may be multivalued
(`IsPotential.isNonnegOnMovableCurves`, used in `Lib.Height.Transfer.EtaleModel`). The duality of
`Lib.BDivisor.Duality` then shows that `D` is pseudo-effective. `Lib.BDivisor.Mass` refines this to
a lower bound for the volume.

Reference: Demailly, Singular hermitian metrics on positive line bundles, 1992, as stated in
Boucksom, Demailly, Păun, Peternell, The pseudo-effective cone of a compact Kähler manifold,
2004/2013, Prop 1.2.
-/

open FunctionField CartierBDivisor ComplexPoint Filter Topology Set

namespace EtaleModel

variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] [Fintype σ]
  {η : σ → K} {M : EtaleModel k η}

/-- **The maximum principle on a curve.** Let `N` be a curve with the coordinate `ξ`, and `u`, `v`
the potentials of two families of regular functions with the hyperplane divisors `A`, `B`, where `v`
is nowhere `-∞`. Let `w` be subharmonic on the universal cover `Z`, with `w ≤ u - v + C`. If the
regular function `s` is a section of `B - A - (ξ)`, with `(ξ)` the divisor of poles of `ξ`, then
`s ξ` vanishes wherever `w` is finite. -/
theorem IsPotential.apply_mul_coord_eq_zero {ξ : Unit → K} {N : EtaleModel k ξ}
    {Z : N.Cover} {u v A B}
    (hu : N.IsPotential u A) (hv : N.IsPotential v B) (ne_bot : ∀ x, v x ≠ ⊥) {w}
    (hw : Z.p.Plurisubharmonic w) {C : ℝ} (bound : ∀ z, w z + v (Z z) ≤ u (Z z) + C)
    {s : N.ring} (mem : ↑s ∈ (B - A - poleDivisor k ξ).sections) {z : Z.Y}
    (finite : w z ≠ ⊥) : Z z (s * N.coord ()) = 0 := by
  -- For a section `t` of `B - A` add `log |t| + u ≤ v + c` to the bound and cancel `v`.
  have bounded (t : N.ring) (ht : ↑t ∈ (B - A).sections) :
      ∃ C' : ℝ, ∀ z, w z + ENNReal.log ‖Z z t‖ₑ ≤ C' := by
    obtain ⟨c, le⟩ := hu.exists_add_le_of_mem_sections hv ht
    refine ⟨c + C, fun z ↦ ?_⟩
    obtain ⟨b, hb⟩ := CanLift.prf (β := ℝ) (v (Z z)) ⟨by cases hv; simp, ne_bot _⟩
    rw [← (EReal.addLECancellable_coe b).add_le_add_iff_right, hb]
    calc w z + ENNReal.log ‖Z z t‖ₑ + v (Z z) ≤ ENNReal.log ‖Z z t‖ₑ + u (Z z) + C := by
          grw [add_right_comm, bound, add_comm, add_assoc]
      _ ≤ ↑(c + C) + v (Z z) := by grw [le, add_assoc, add_comm, EReal.coe_add]
  -- As `s ξ` and `s` are sections, `W = w + log |s ξ|` is bounded above and `W ≤ log |ξ| + O(1)`.
  let W (z) := w z + ENNReal.log ‖Z z (s * N.coord ())‖ₑ
  obtain ⟨s_mem, mul_mem⟩ := mem_sections_sub_poleDivisor.1 mem
  obtain ⟨C₀, W_le : ∀ z, W z ≤ C₀⟩ := bounded (s * N.coord ()) (mul_mem ())
  obtain ⟨C₁, s_le⟩ := bounded s s_mem
  have decay (z) : W z ≤ ENNReal.log ‖Z.p z 0‖ₑ + C₁ := by
    simpa [W, ENNReal.log_mul_add, add_assoc, add_comm _ (C₁ : EReal), ← Z.branch.apply_eq] using!
      add_le_add_left (s_le z) (ENNReal.log ‖Z z (N.coord ())‖ₑ)
  -- So the subharmonic function `W` is `-∞` by Liouville's theorem.
  have hW : Z.p.Plurisubharmonic W :=
    fun z ↦ (hw z).add_log_enorm ((Z.apply_mem_moderateGrowth _).1 z)
  have bot : W z = ⊥ := hW.eq_bot_of_le_log_add W_le decay z
  simpa [W, finite] using bot

/-- Let `u`, `v` be the potentials of two families of regular functions with the hyperplane divisors
`A`, `B`. Let `w` be plurisubharmonic on the universal cover `Y` of the complex points, with
`w ≤ u - v + C`. If `w` is finite at a point above the generic point given by an embedding
`φ : K → ℂ`, then `A - B` has degree at least zero on all curves through the generic point. -/
theorem IsPotential.isNonnegOnMovableCurves {Y : M.Cover} {u v A B} (hu : M.IsPotential u A)
    (hv : M.IsPotential v B) {w} (hw : Y.p.Plurisubharmonic w) {C : ℝ}
    (bound : ∀ y, w y + v (Y y) ≤ u (Y y) + C) {φ y₀} (above : Y y₀ = M.genericPoint φ)
    (finite : w y₀ ≠ ⊥) : (A - B).IsNonnegOnMovableCurves := by
  -- Let `ξ` be a coordinate on a curve `K / F`. Let `s` be a section of `r (B - A) - (ξ)`. Embed
  -- `F` by `φ`.
  refine .of_sections_eq_zero fun F _ _ _ _ _ _ ξ hξ r _ s mem ↦ ?_
  let := (φ.comp (IsScalarTower.toAlgHom k F K)).toAlgebra
  -- Take a model `ρ : N → M` of the curve on which `s` is regular and `r v ≠ -∞`.
  obtain ⟨a, -, nonneg⟩ := (hv.nsmul r).exists_nonneg_add F K
  obtain ⟨N, regular, ring_le⟩ := M.ring.exists_etaleModel hξ {s, a}
  lift s to N.ring using regular (by simp)
  let ρ := restrict ring_le
  have ne_bot (x) : r * v (ρ x) ≠ ⊥ := fun bot ↦ by
    simpa [ρ, bot] using nonneg ring_le (regular (by simp)) x
  -- Map the universal cover `Z` of `N` to `Y`, taking a point `z₀` above `φ` to `y₀`.
  obtain ⟨Z⟩ : Nonempty N.Cover := inferInstance
  obtain ⟨z₀, start⟩ := Z.surjective (N.genericPoint ⟨φ, fun _ ↦ rfl⟩)
  have below : Y y₀ = ρ (Z z₀) := start ▸ above
  obtain ⟨j, -, rfl, lifts, -, hj⟩ := Y.exists_map Z ring_le below
  replace lifts (z) : Y (j z) = ρ (Z z) := congrFun lifts z
  -- On the curve `r w` is subharmonic and `r w ≤ r u - r v + r C`.
  have subharmonic : Z.p.Plurisubharmonic fun z ↦ r * w (j z) :=
    (hw.comp j.continuous hj).const_mul r.cast_nonneg
  have multiple (z) :
      r * w (j z) + r * v (ρ (Z z)) ≤ r * u (ρ (Z z)) + (r * C : ℝ) := by
    simpa [nsmul_add, EReal.nsmul_eq_mul, lifts] using nsmul_le_nsmul_right (bound (j z)) r
  -- As `r w` is finite at `z₀`, the maximum principle gives `φ (s ξ) = 0`.
  have zero : Z z₀ (s * N.coord ()) = 0 :=
    ((hu.nsmul r).comp_restrict ring_le).apply_mul_coord_eq_zero
      ((hv.nsmul r).comp_restrict ring_le) ne_bot subharmonic multiple
      (by simpa [smul_sub] using mem)
      (by simp [EReal.mul_eq_bot, finite, hw.ne_top])
  rw [start] at zero
  exact (mul_eq_zero.1 ((map_eq_zero φ).1 zero)).resolve_right (hξ.1.ne_zero ())

/-- Let `k` be algebraically closed in `K`, and let `w` be a plurisubharmonic weight on `D` that is
finite at a generic point. Then `D` has degree at least zero on all curves through the generic
point. -/
theorem IsWeightOn.isNonnegOnMovableCurves [IsIntegrallyClosedIn k K] {w D} (h : M.IsWeightOn w D)
    (hw : M.etale.domain.Plurisubharmonic w) {φ} (finite : w (M.genericPoint φ) ≠ ⊥) :
    D.IsNonnegOnMovableCurves := by
  -- Pull the weight back to the universal cover.
  obtain ⟨hu, hv, C, bound⟩ := h
  obtain ⟨Y⟩ : Nonempty M.Cover := inferInstance
  obtain ⟨y₀, above⟩ := Y.surjective (M.genericPoint φ)
  have pulled : Y.p.Plurisubharmonic (w ∘ Y) :=
    hw.comp Y.branch.1.continuous Y.branch.holomorphic
  exact hu.isNonnegOnMovableCurves hv pulled (fun _ ↦ bound _) above (by simpa [above])

end EtaleModel
