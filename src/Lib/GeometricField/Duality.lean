import Lib.BDivisor.MeanValue
import Lib.Field.Automorphism.Complex
import Lib.Field.Embedding
import Lib.GeometricField.PlaceSum

/-!
# Testing the degree of a divisor on curves by points over `ℂ(t)^alg`

This file gives a criterion for a divisor `D` on a variety to have nonnegative degree on all curves
through the generic point. It is used to transfer height inequalities from function fields to number
fields (`Lib.Height.Transfer.Places`). The variety is given by its function field `K` over a
countable field `k` of characteristic zero, and the curves are the extensions `K / F` of
transcendence degree one with `k ⊆ F ⊆ K`. The divisor is a *Cartier b-divisor*: a `ℚ`-Cartier
divisor on some projective model, read on all models at once as a function on the real valuations.

The criterion tests `D` at points with values in `Ω = ℂ(t)^alg`, that is, at embeddings of `K` in
`Ω` that take `k` into `ℂ`. The divisor `D` then gives a real number at each place of `Ω`. Suppose
that for each such embedding this function has degree at least zero (`PlaceSystem.DegreeGE`). Then
so has `D` on each curve
(`isNonnegOnMovableCurves_of_degreeGE`). Indeed, otherwise `-n D` minus the poles of `t` has a
section on some curve, so that `n D` has degree at most `-1`.

Reference: Boucksom, Demailly, Păun, Peternell 2013; Ben Yaacov, Hrushovski, Globally valued
function fields: existential closure, arXiv 2212.07269, 2022, Cor. 10.10.
-/

open Real FunctionField CartierBDivisor

namespace GeometricField

/-- Let `K` be a finitely generated extension of a countable field `k` of characteristic zero, and
let `D` be a Cartier b-divisor of `K / k`, read as a real function of the valuations of `K`. An
embedding `χ` of `K` in `Ω = ℂ(t)^alg` that takes `k` into `ℂ` restricts each place `v` of `Ω / ℂ`
to a valuation `w v` of `K / k`. Suppose that for each such `χ` the function `v ↦ D (w v)`, regarded
as a divisor on a cover of the `t`-line, has degree at least `0` (`DegreeGE`). Then `D` has
nonnegative degree on each curve `K / F` with `k ⊆ F ⊆ K`. -/
theorem isNonnegOnMovableCurves_of_degreeGE {k K : Type} [Field k] [CharZero k] [Countable k]
    [Field K] [Algebra k K] [Algebra.EssFiniteType k K] {D : CartierBDivisor k K}
    (h : ∀ (χ : K →+* Ω) (w : Place → RealValuation k K), (∀ v a, v.abs (χ a) = (w v).1 a) →
      (places ℂ).DegreeGE (fun v ↦ D (w v)) 0) :
    D.IsNonnegOnMovableCurves := by
  -- Suppose that on a curve `K / F` some `-n D - (x)_∞` has a section `f ≠ 0`. At a point with
  -- `x = t` the product formula for `f` shows that `n D` has degree at most `-1`.
  refine .of_sections_eq_zero fun F _ _ _ _ _ _ x hx n _ f hf ↦ ?_
  by_contra f_ne
  -- The countable field `F` embeds in `ℂ`, and this extends to `e : K → Ω` with `x ↦ t`.
  have : CharZero F := Algebra.charZero_of_charZero k F
  have : Countable K := Algebra.EssFiniteType.countable k K
  have : Countable F := (algebraMap F K).injective.countable
  obtain ⟨ι : F →+* ℂ⟩ := Complex.nonempty_ringHom_of_countable F
  algebraize [ι, (algebraMap ℂ Ω).comp ι]
  obtain ⟨e : K →ₐ[F] Ω, he⟩ := hx.exists_algHom_comp_eq (x := fun _ ↦ gen)
    (isTranscendenceBasis_gen.1.restrictScalars ι.injective)
  have e_x : e (x ()) = gen := congrFun he ()
  -- Let `ψ v` be the coefficient of `D` at the restriction `w v` of a place `v`.
  let w (v : Place) := RealValuation.comap (k' := ℂ) ⟨v.valuation, v.isTrivialOn⟩ e
  have abs_eq (v a) : (w v).1 a = v.abs (e a) := rfl
  let ψ (v : Place) := D ((w v).comap (.id k K))
  have lower : (places ℂ).DegreeGE (n * ψ ·) 0 := by
    simpa using! (h e _ fun _ _ ↦ rfl).const_mul n
  -- But `n ψ ≤ -log |f| - log⁺ |t|`, as `f` is a section of `-n D - (x)_∞`. This has degree `-1`.
  refine neg_one_lt_zero.not_ge
    (lower.le (((places ℂ).degreeLE_log_add (e f⁻¹) (-1)).of_le fun v _ ↦ ?_))
  have pole : poleDivisor F x (w v) = (places ℂ).infinity v := by
    simp [poleDivisor_apply, maxValue, abs_eq, e_x]
  have bound : log (v.abs (e f)) ≤ n * -ψ v - poleDivisor F x (w v) :=
    (log_le_iff_le_exp (by simpa)).2 (by simpa using! hf (w v))
  rw [map_inv₀, map_inv₀, log_inv]
  linarith

end GeometricField
