import Lib.StableReduction.Stability.Semistable

/-!
# Logarithmic sections

This file proves a maximum principle for pluricanonical forms on a curve over a valuation ring. Let
`L` be the function field of a curve over an algebraically closed field `K`, `R → K` a ring of
constants and `T` a finite set of places. The form `y ωⁿ` is a logarithmic section over `R`
(`IsLogSection`) if it has poles only on `T`, of order at most `n`, and has norm at most one at the
Gauss points over all valuation rings of `K` that contain the image of `R`.

Let `M` be a model over the valuation ring `W` that is semistable for `T`. Then it suffices to bound
the norm on the components of `M`: by Hartogs' lemma the form is at each point a regular multiple of
`θⁿ` for a generator `θ = c du / u` of `ω(T)`. The space of valuation rings of `L` is compact, so
the form is then a logarithmic section over every subring that contains a suitable finite subset of
`W` (`Model.IsSemistable.eventually_isLogSection`). This is used for the unit ball of the canonical
norm (`CanonicalNorm.Model`, `CurveFamily.HodgeBundle`) and for families of curves
(`Families.Polarization`).

Reference: Temkin, *Metrization of differential pluriforms on Berkovich analytic spaces*, 2016,
Theorems 5.1.8 and 8.2.4; Temkin, *Stable modification of relative curves*, 2010, §3.2.
-/

namespace Curve

variable {K L : Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [IsFunctionField K L]
  {R : Type*} [CommRing R] [Algebra R K]
  {T : Finset (Place K L)} {y : L} {ω θ : Ω[L⁄K]} {n : ℕ}

namespace IsLogSection

variable (hy : IsLogSection R T ω n y)
include hy

/-- Being a logarithmic section depends only on the form `y ωⁿ`: the condition also holds when the
form is written as `y (ω / θ)ⁿ θⁿ` with a nonzero differential `θ`. -/
theorem mul_formRatio_pow (hθ : θ ≠ 0) : IsLogSection R T θ n (y * formRatio ω θ ^ n) where
  mem_sections := by
    have ratio : formRatio ω θ ∈ (divForm θ - divForm ω).sections :=
      fun Q ↦ by simpa using Q.valuation_formRatio_le hθ ω
    convert Divisor.mul_mem_sections hy.mem_sections (Divisor.pow_mem_sections ratio n) using 2
    module
  norm_le_one W hW V := (V.norm_mul_formRatio_pow hθ ω).trans_le (hy.norm_le_one W hW V)

/-- The product of two logarithmic sections is one; the degrees add. -/
theorem mul {y' : L} {n' : ℕ} (hy' : IsLogSection R T ω n' y') :
    IsLogSection R T ω (n + n') (y * y') where
  mem_sections := by
    rw [add_nsmul]
    exact Divisor.mul_mem_sections hy.mem_sections hy'.mem_sections
  norm_le_one W hW V := by
    rw [map_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_one' (hy.norm_le_one W hW V) (hy'.norm_le_one W hW V)

end IsLogSection

/-! ### The maximum principle -/

namespace Model

variable {W : ValuationSubring K} {M : Model W L}
  (poles : y ∈ (n • (divForm ω + .ofSet T)).sections)
  (integral : ∀ V ∈ M.components, V.norm y * V.formNorm ω ^ n ≤ 1)
include poles integral

/-- **The maximum principle for forms.** Let `M` be semistable for `T` over `W`. Let `y ωⁿ` have
poles only on `T`, of order at most `n`, and norm at most one on the components of `M`. Then it is a
logarithmic section over every subring that contains a suitable finite subset of `W`. -/
theorem IsSemistable.eventually_isLogSection (hM : M.IsSemistable T) :
    ∀ᶠ R : Subring K in W.toSubring.zariskiNhds, IsLogSection R T ω n y := by
  -- A valuation ring `U` that contains `W` contains a point of `M`. So the form is `d θⁿ`, where
  -- `θ = c du / u` and `c, d ∈ U`. Nearby valuation rings contain `c` and `d` too.
  have near : ∀ᶠ R : Subring K in W.toSubring.zariskiNhds, ∀ U : ValuationSubring L,
      U.IsOver R → ∃ θ ≠ 0, IsIntegralLogForm U θ ∧ y * formRatio ω θ ^ n ∈ U := by
    refine ValuationSubring.eventually_zariskiNhds_forall fun U hU ↦ ?_
    obtain ⟨b, hb, subset⟩ := M.exists_point_subset hU
    obtain ⟨θ, hθ⟩ := hM.exists_isDualisingGeneratorAt b hb
    obtain ⟨c, hc, eq⟩ := hθ.isIntegralLogForm U subset
    have hd : y * formRatio ω θ ^ n ∈ U :=
      subset <| hθ.mul_formRatio_pow_mem b.liesOver (fun V hV _ ↦ integral V hV) fun Q _ ↦ poles Q
    filter_upwards [U.eventually_mem hc, U.eventually_mem hd] with U' hc hd
    exact ⟨θ, hθ.ne_zero, ⟨c, hc, eq⟩, hd⟩
  -- At a Gauss point such a form has norm at most one.
  refine near.mono fun R multiple ↦ ⟨poles, fun W' hW' V ↦ ?_⟩
  obtain ⟨θ, ne, log, mem⟩ := multiple V.ring fun a ↦ V.liesOver.ge (hW' a)
  exact log.norm_mul_pow_le_one ne mem

/-- On a semistable model over `W`, a form with poles only on `T`, of order at most `n`, and of norm
at most one on the components is a logarithmic section over `W`. -/
theorem IsSemistable.isLogSection (hM : M.IsSemistable T) : IsLogSection W T ω n y :=
  Subring.of_eventually_zariskiNhds (hM.eventually_isLogSection poles integral)

end Model

end Curve
