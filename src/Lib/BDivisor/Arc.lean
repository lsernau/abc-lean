import Lib.BDivisor.Valuation
import Lib.Birational.LocalCoordinates
import Lib.Complex.ArcMonodromy
import Lib.Complex.Germ.Place

/-!
# The valuation of an arc

This file bounds growth along a complex arc by the coefficients of a divisor. Let `K / k` be a
field extension with `k` embedded in `ℂ`, and `R` a subalgebra of `K`, thought of as the ring of an
affine variety. An *arc* (`ComplexPoint.Arc`) is a meromorphic germ of a curve `s ↦ c(s)` on this
variety, Zariski dense over `k`, together with the Laurent expansions of all elements of `K` along
it.
The real valuation of the ring of holomorphic germs at `s = 0` restricts to a real valuation
`v = exp (-order)` of `K`.

Along the arc a section in `R` of a b-divisor `X` is `O(|s| ^ (-X v))`
(`ComplexPoint.Arc.isBigO_rpow`). Arcs describe the ends of affine curves
(`Lib.Curve.ComplexArc`) and are used in `New.Curves.SharpMordell.MilnorWood`.
-/

open Asymptotics Complex Filter FunctionField CartierBDivisor meromorphicGerms Topology

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- For the real valuation of the ring of a place `P` we have `log |f| = -ord_P f`. -/
theorem Curve.Place.log_realValuation (P : Place k K) (f : K) :
    Real.log ((P.ring.realValuation k).1 f) = -P.ord f := by
  rw [FunctionField.log_realValuation P.algebraMap_mem_ring, P.ord_ring]

variable {R : Subalgebra k K} [Algebra k ℂ]

variable (R) in
/-- An arc on the affine variety with ring `R`: a meromorphic germ at `s = 0` of a curve of complex
points, with the expansions of all elements of `K` along it. It is Zariski dense over `k`, because
the expansion is a homomorphism from a field and so is injective. -/
structure ComplexPoint.Arc where
  /-- The complex point at the parameter `s`; only the germ at `s = 0` matters. -/
  point : ℂ → ComplexPoint k R
  /-- The expansion of a rational function along the arc, as a meromorphic germ at `0`. -/
  germ : K →ₐ[k] meromorphicGerms
  /-- The expansion of a function of `R` is the germ of its values along the arc. -/
  represents (a : R) : (germ a).val.HasSumNearZero (point · a)

namespace ComplexPoint.Arc

variable (c : Arc R) (N : ℕ+)

/-- The valuation of an arc: the real valuation `exp (-order)` of `K`, where `order` is the order of
vanishing along the arc at `s = 0`. -/
noncomputable def valuation : RealValuation k K := (holomorphic.realValuation ℂ).comap c.germ

/-- The logarithm of the valuation of `f` is minus the order of the Laurent series of `f` along the
arc. -/
theorem log_valuation (f : K) : Real.log (c.valuation.1 f) = -(c.germ f).val.order := by
  rw [show (c.germ f).val.order = place.ord (c.germ f) from isExpansionAlong_val.order_map _]
  exact place.log_realValuation (c.germ f)

/-- If some function has a simple zero along the arc, then orders along the arc are orders at the
ring of the functions without a pole along it. -/
theorem ord_comap_holomorphic (transversal : ∃ π, place.ord (c.germ π) = 1) (f : K) :
    ord (holomorphic.comap c.germ) f = place.ord (c.germ f) :=
  have ⟨_, simple⟩ := transversal
  (place.1.comap c.germ.toRingHom).ord_valuationSubring simple f

/-- The image of an arc in the variety of a smaller ring `R₀ ⊆ R`, over smaller constants `k₀`. -/
noncomputable def map {k₀ K₀ : Type} [Field k₀] [Field K₀] [Algebra k₀ K₀] [Algebra k₀ ℂ]
    [Algebra k₀ k] [Algebra K₀ K] [Algebra k₀ K] [IsScalarTower k₀ k ℂ] [IsScalarTower k₀ k K]
    [IsScalarTower k₀ K₀ K] {R₀ : Subalgebra k₀ K₀} (le : Set.MapsTo (algebraMap K₀ K) R₀ R) :
    Arc R₀ where
  point := restrict le ∘ c.point
  germ :=
    have : IsScalarTower k₀ k meromorphicGerms := .to₁₂₄ k₀ k ℂ _
    (c.germ.restrictScalars k₀).comp (IsScalarTower.toAlgHom k₀ K₀ K)
  represents a := c.represents ⟨_, le a.2⟩

/-- The ramified arc `s ↦ c (s ^ N)`. -/
noncomputable def expand : Arc R where
  point s := c.point (s ^ (N : ℕ))
  germ := ((meromorphicGerms.expand N).restrictScalars k).comp c.germ
  represents a := (c.represents a).substXPow N

/-- Substituting `s ^ N` for the parameter multiplies by `N` the coefficient of every b-divisor at
the valuation of the arc. -/
theorem apply_valuation_expand (X : CartierBDivisor k K) :
    X (c.expand N).valuation = (N : ℕ) * X c.valuation := by
  refine apply_eq_mul_of_log_eq (fun f ne ↦ ?_) X
  have order : ((c.expand N).germ f).val.order = N * (c.germ f).val.order :=
    ((LaurentSeries.startsWith_order _).substXPow N).order_eq (by simpa)
  simp [log_valuation, order]

/-- **Poles along an arc.** Let `v` be the valuation of the arc. A section `f ∈ R` of `X` is
`O(|s| ^ (-X v))` at the point `γ ζ` with parameter `s = exp ζ → 0`. -/
theorem isBigO_rpow {γ : ℂ → ComplexPoint k R} (along : γ =ᶠ[atBot.comap re] c.point ∘ exp)
    {X : CartierBDivisor k K} {f : R} (hf : ↑f ∈ X.sections) :
    (γ · f) =O[atBot.comap re] (‖exp ·‖ ^ (-X c.valuation)) := by
  -- A function `f ≠ 0` is `O(s ^ n)` for its order `n ≥ -X v`.
  obtain rfl | ne := eq_or_ne f 0
  · simp [isBigO_zero]
  let n := (c.germ f).val.order
  have order : -n ≤ X c.valuation := by
    rw [← log_valuation]
    exact (Real.log_le_iff_le_exp (by simpa [pos_iff_ne_zero])).2 (hf _)
  have leading :
      Tendsto (fun s ↦ c.point s f / s ^ n) (𝓝[≠] 0) (𝓝 ((c.germ f).val.coeff n)) := by
    simpa [inv_mul_eq_div] using
      (c.represents f).tendsto_zpow_mul (LaurentSeries.startsWith_order _)
  calc (γ · f) =ᶠ[atBot.comap re] fun ζ ↦ c.point (exp ζ) f := along.fun_comp (· f)
    _ =O[atBot.comap re] fun ζ ↦ ‖exp ζ ^ n‖ :=
      (isBigO_of_div_tendsto_nhds (by simp [zpow_ne_zero]) _
        (leading.comp map_exp_comap_re_atBot.le)).norm_right
    -- Where `|s| ≤ 1`, the smaller exponent `-X v ≤ n` gives the larger power.
    _ =O[atBot.comap re] _ := .of_norm_eventuallyLE <|
      (tendsto_comap.eventually_le_atBot 0).mono fun ζ nonpos ↦ by
        simpa using Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.2 (exp_ne_zero ζ))
          (by simpa [norm_exp]) (neg_le.1 order)

end ComplexPoint.Arc

