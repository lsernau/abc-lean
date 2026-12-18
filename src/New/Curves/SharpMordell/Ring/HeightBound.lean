import Lib.Curve.Pointed.Expansion
import New.Curves.SharpMordell.PointedCurve.HeightBound.Main

/-!
# The height bound for pointed curves given as rings of Laurent series

This file carries the height bound for Weierstrass coordinates (`IsModuliPoint.radiiHeightLE`) over
to curves over a number field `F`. A curve of genus `g` with a rational point `∞` and a uniformiser
`X` is given by the ring `A ⊆ F⸨X⸩` of the functions regular off `∞`; its `n` *marks* are points
`χ i : A → Ω` in an algebraic closure. A *radius* at a place is a factor `r` of `X` that makes a
Weierstrass form integral, as when `|a₄| ≤ |r|⁴`, `|a₆| ≤ |r|⁶` for an elliptic curve.

**Result** (`HasNormalForm.radiiHeightLE`): let `s` bound `g + n` and `[F : ℚ]`, and put
`ε = 1 / (s + 1)`. If the reduction is good outside the finite set `S` of primes, then for some
radii the average of `log |r|` is less than
`(1 + ε) (∑ v ∈ S, log N v + log |discr F|) / [F : ℚ] + ack 6 (s + 2)`. Ackermann's function `ack`
only makes the constant explicit. Indeed the normal form is defined over the field that the marks
generate over `F`, whose degree is bounded. The result is used in `Pair.HeightBound`.
-/

open NumberField Module Size IsDedekindDomain PointedCurve
open scoped LaurentSeries

namespace SharpMordell

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
  {A : Subalgebra F F⸨X⸩} {g n s : ℕ} {S : Set (HeightOneSpectrum (𝓞 F))}

/-- **The constant `ack 6 (s + 2)` absorbs the two error terms**, if `s` bounds the genus `g`:
* `𝒮 (𝒮 (s + 1455))` with `𝒮 = ack 5`, the constant in the height bound for Weierstrass equations
  (the number `1455` counts its elementary steps; see `HasNormalForm.radiiHeightLE`);
* `discLoss g = 1 + 2 log (9 q²)`, with a prime `q ≤ 8 g + 4`, the loss in passing from Weierstrass
  equations to discs of Laurent series. -/
theorem add_discLoss_le_ack (hg : g ≤ s) : 𝒮 (𝒮 (s + 1455)) + discLoss g ≤ ack 6 (s + 2) := by
  -- The errors are a few levels above `e = 𝒮 (s + 1455)` on the scale `𝒮 = ack 5`. A sum or a
  -- product costs one level (the tactic `small`).
  have s_le : s ≤ 𝒮 s := 𝒮.strictMono.le_apply
  have le_e : s + 1455 ≤ 𝒮 (s + 1455) := 𝒮.strictMono.le_apply
  set e := 𝒮 (s + 1455)
  have loss_le : discLoss g ≤ 𝒮 (s + 20) := by
    grw [discLoss, Real.log_le_self (by positivity), baseOrder_le]
    small [absorbs_id, hg.trans s_le]
  calc _ ≤ (𝒮 e + 𝒮 (s + 20) : ℝ) := by grw [loss_le]
    _ ≤ 𝒮 (e + 2) := by small
    _ ≤ ack 6 (s + 2) := mod_cast Growth.ack_ack_add_le_ack_succ (by omega)

/-- **The height bound for Weierstrass equations of a marked curve.** Let `x` be the coefficients of
the normalised Weierstrass equations of a pointed curve of genus `g` over `F` with `n` marked points
over `Ω`, all the zeros of an ideal `I`, where `2 g + n ≥ 2`. Let `s` bound `g + n` and `[F : ℚ]`.
Suppose that the coefficients are unramified at the primes outside the finite set `S`, and that
the curve has good reduction at those that do not
divide `weightMultiple g`, a factorial that depends only on `g`. Then at each place the uniformiser
can be multiplied by a number (the radius) so that the curve has Weierstrass equations whose
coefficients in the pole orders from `2 g` on are at most one, and the logarithms of the radii are
at most `(1 + 1 / (s + 1)) (∑ l ∈ S, log N l + log |discr F|) / [F : ℚ] + ack 6 (s + 2)`, less
`discLoss g`, on average. The margin
`discLoss g`, a constant of the genus, is spent in passing from equations to Laurent series. -/
theorem HasNormalForm.radiiHeightLE [Algebra.IsAlgebraic F Ω] {χ : Fin n → A →ₐ[F] Ω}
    {x : WeierstrassCoord g n → Ω} (point : HasNormalForm χ x) {I : Ideal A} (zeros : AreZeros I χ)
    (hs : g + n ≤ s) (hF : finrank ℚ F ≤ s) (finite : S.Finite)
    (good : ∀ l ∉ S, ∀ W : ValuationSubring Ω,
      W.LiesOver l.valuationRing → IsGoodOver F x W) :
    RadiiHeightLE x ((1 + 1 / (s + 1)) * (truncatedCount S + Real.log (rootDiscr F)) +
      ack 6 (s + 2) - discLoss g) := by
  -- The coordinates `x` lie in the field `M` of the marks, of degree at most `n ^ n`.
  obtain ⟨M, _, degree_le, values⟩ := zeros.exists_finrank_le_pow
  have : IsGalois F Ω := have : IsAlgClosure F Ω := ⟨‹_›, ‹_›⟩; inferInstance
  have curve : IsModuliPoint x := point.elim fun C _ ↦ C.isNormalForm.isModuliPoint
  -- The height bound `IsModuliPoint.radiiHeightLE` at a level `t ≥ g + n + 1000` asks that both
  -- degrees and `s = 1 / ε - 1` be at most `𝒮 t`, with `𝒮 = ack 5`. Its constant is
  -- `𝒮 (𝒮 (t + 455))`. A power costs one level.
  let t := s + 1000
  have s_le : s ≤ 𝒮 t := 𝒮.strictMono.le_apply.trans' (by omega)
  have n_le : n ≤ 𝒮 (s + 999) := 𝒮.strictMono.le_apply.trans' (by omega)
  have hM : finrank F M ≤ 𝒮 t :=
    calc _ ≤ n ^ n := degree_le
      _ ≤ 𝒮 t := 𝒮.pow_le_size_succ_of_le_dim n_le n_le
  have radii : RadiiHeightLE x ((1 + 1 / (s + 1)) *
      (truncatedCount S + Real.log (rootDiscr F)) + 𝒮 (𝒮 (t + 455))) :=
    curve.radiiHeightLE (point.mem_of_forall_mem values) (by omega) hM (hF.trans s_le) s_le
      finite good
  exact radii.mono (by linarith [add_discLoss_le_ack (show g ≤ s by omega)])

end SharpMordell
