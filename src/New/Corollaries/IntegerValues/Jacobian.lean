import Lib.CommAlg.Affine.JacobianCriterion
import Lib.Resolution.LogExtension
import New.Corollaries.IntegerValues.Fibres
import New.Corollaries.IntegerValues.JacobianBound
import New.Corollaries.IntegerValues.Rigid

/-!
# A section or a Jacobian bound at a point with typical value

This file gives the inequality from which the descent in `Main` starts. In `Hyperrat L` (see
`Derivations`) the numbers with a small denominator imitate polynomials, `log growthRate` the
degree, the low numbers the constants, and a typical number the variable. Let `z` be a point with
small denominators, not low, let `s = f(z)` be typical, and write `w g` for `growthRate (g(z))`.
Main result (`IsTypical.exists_section_or_hasJacobianBound`): either `z = q(s)` for rational
polynomials `q` with `f(q(T)) = T`, or `f ≠ 0`, `w g ≥ 1` for `g ≠ 0` (so `z` lies on no curve
over `ℚ`) and `w f * w (Jac (g, h)) ≤ w g * w h` for all `g`, `h` (`HasJacobianBound`).

Both cases rest on the relation `Jac (g, h) df = Jac (g, f) dh - Jac (h, f) dg`.

1. Let `w g < w (Jac (g, f))` for some `g`, so `θ w g < w (Jac (g, f))` for some `θ > 1`. By
   `Rigid`, `z = q(s)` follows if each derivation `δ` with `δ s = 0` that makes no poles and raises
   growth rates by at most `θ` on `g(z)`, `z₀`, `z₁` vanishes on them. By the relation
   `δ = c Jac (·, f)`, and `growthRate c < 1`. As `c f_x(z)` and `c f_y(z)` have small denominators
   and `f_x(z)`, `f_y(z)` are coprime, `c` has a small denominator
   (`IsTypical.mem_of_mul_pderiv_mem` in `Fibres`). So `c = 0`, like a polynomial of negative
   degree.
2. Otherwise read the relation on a derivation `E` with `E s = s` that does not raise `w g`, `w h`.
   This gives the bound.
-/

open MvPolynomial Set Hyperrat
open FunctionField (jacobian jacobian_fin_two)
open scoped Polynomial Topology

namespace BinaryValues

variable {ι : Type} {U : Ultrafilter ι} {L : U.Scale} {s : Hyperrat L} {f g : Poly}
  {z : Fin 2 → Hyperrat L}

/-- **Euler's operator `s d/ds` lifts.** Let `s` be transcendental, with a small denominator. For
each finite set `T` some derivation `E` has `E s = s` and `growthRate (E t) ≤ growthRate t` for `t ∈
T`. -/
theorem exists_apply_eq_self_growthRate_le (near : s ∈ smallDenominatorRing L)
    (hs : Transcendental ℚ s) (T : Set (Hyperrat L)) [Finite T] :
    ∃ E : Derivation ℚ _ _, E s = s ∧ ∀ t ∈ T, growthRate (E t) ≤ growthRate t := by
  -- On `ℚ[s]` the growth rate, called `v`, grows with the degree, which `s d/ds` does not raise.
  let v := growthRate.comap (Polynomial.aeval (R := ℚ) s).toRingHom
  have one_le (P : ℚ[X]) (hP : P ≠ 0) : 1 ≤ v P :=
    one_le_growthRate ((smallDenominatorRing L).aeval_mem near P)
      (mt (transcendental_iff.1 hs P) hP)
  have slow (P : ℚ[X]) (hP : P ≠ 0) :
      P.derivative.aeval s * s / P.aeval s ∈ growthRate.valuationSubring := by
    have le : v P.derivative * v .X ≤ v P :=
      v.map_mul_le_of_degree_lt one_le (P.degree_derivative_lt hP)
    simpa [v] using div_le_one_of_le₀ le zero_le
  have infinity : IsPlace (growthRate (L := L)).valuationSubring := .inl rfl
  obtain ⟨E, euler, log : ∀ t ∈ T, growthRate (E t / t) ≤ 1⟩ :=
    FunctionField.exists_apply_eq_self_logDeriv_mem (infinity.isOver.of_tower ℚ) T hs slow
  exact ⟨E, euler, fun t ht ↦ (Valuation.logDeriv_le_iff.1 (log t ht)).trans_eq (one_mul _)⟩

/-- The relation `Jac (g, h) df = Jac (g, f) dh - Jac (h, f) dg` between three differentials in the
plane, at the point `z` and on a derivation `D`. -/
theorem apply_mul_jacobian (D : Derivation ℚ (Hyperrat L) (Hyperrat L)) (f g h : Poly) :
    D (aeval z f) * aeval z (jacobian pderiv ![g, h]) =
      aeval z (jacobian pderiv ![g, f]) * D (aeval z h) -
        D (aeval z g) * aeval z (jacobian pderiv ![h, f]) := by
  simp [Derivation.map_aeval_eq_sum_pderiv, jacobian_fin_two]
  ring

/-- **From one Jacobian to all.** Let `s = f(z)` be transcendental, with a small denominator, and
write `w a` for `growthRate (a(z))`. If `w (Jac (a, f)) ≤ w a` for all `a`, then
`w f * w (Jac (g, h)) ≤ w g * w h`. -/
theorem mul_jacobian_le (near : aeval z f ∈ smallDenominatorRing L)
    (hs : Transcendental ℚ (aeval z f))
    (le : ∀ a : Poly, growthRate (aeval z (jacobian pderiv ![a, f])) ≤ growthRate (aeval z a))
    (g h : Poly) :
    growthRate (aeval z f) * growthRate (aeval z (jacobian pderiv ![g, h])) ≤
      growthRate (aeval z g) * growthRate (aeval z h) := by
  -- Read the relation between `df`, `dg`, `dh` on a lift `E` of `s d/ds`.
  obtain ⟨E, euler, slow⟩ := exists_apply_eq_self_growthRate_le near hs {aeval z g, aeval z h}
  rw [← euler, ← map_mul, apply_mul_jacobian]
  apply growthRate.map_sub_le <;> grw [map_mul, le, slow _ (by simp)]

namespace IsTypical

variable (typical : IsTypical (aeval z f)) (mem : ∀ l, z l ∈ smallDenominatorRing L)
include typical mem

/-- **A point with a large Jacobian is rigid.** Let the denominators of the coordinates of `z` have
height `o(L)`, let `s = f(z)` be in general position (`IsTypical`), and write `w a` for the order of
magnitude `growthRate (a(z))`. If `w g < w (Jac (g, f))`, then `{g(z), z₀, z₁}` is rigid over `ℚ(s)`
(`IsRigidOver`): a derivation with `δ s = 0` that makes no poles and raises growth rates by at
most a factor `θ` near one on these numbers vanishes on them. -/
theorem isRigidOver_of_lt_jacobian
    (lt : growthRate (aeval z g) < growthRate (aeval z (jacobian pderiv ![g, f]))) :
    IsRigidOver ℚ (aeval z f) (aeval z '' insert g (range X)) := by
  -- The strict inequality leaves room for a factor `θ` near one.
  have room : ∀ᶠ θ in 𝓝 1,
      θ * growthRate (aeval z g) < growthRate (aeval z (jacobian pderiv ![g, f])) :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  refine ⟨toFinite _, image_subset_iff.2 fun a _ ↦
    eval₂_mem (fun _ _ ↦ Subalgebra.algebraMap_mem ..) mem, room.mono fun θ lt δ fixes short ↦ ?_⟩
  -- As `δ s = 0`, we have `δ = c Jac (·, f)`. Here `c` has growth rate less than one, since `δ`
  -- raises that of `g` by at most `θ`.
  let c := δ (aeval z g) / aeval z (jacobian pderiv ![g, f])
  have multiple (a : Poly) : c * aeval z (jacobian pderiv ![a, f]) = δ (aeval z a) := by
    rw [div_mul_eq_mul_div, div_eq_iff (growthRate.pos_iff.1 lt.pos)]
    linear_combination apply_mul_jacobian δ f g a - aeval z (jacobian pderiv ![g, a]) * fixes
  have small : growthRate c < 1 := by
    rw [map_div₀, div_lt_one₀ lt.pos]
    exact (short _ ⟨g, by simp, rfl⟩).2.trans_lt lt
  -- As `z` is smooth on its fibre, `c` has a small denominator. So it is zero.
  have moved (l) : c * aeval z (jacobian pderiv ![X l, f]) ∈ smallDenominatorRing L :=
    multiple _ ▸ (short _ ⟨X l, by simp, rfl⟩).1
  have integral : c ∈ smallDenominatorRing L := typical.mem_of_mul_pderiv_mem mem <|
    Fin.forall_fin_two.2 (.symm (by simpa [jacobian_fin_two] using moved))
  have zero : c = 0 := by_contra fun ne ↦ small.not_ge (one_le_growthRate integral ne)
  exact forall_mem_image.2 fun a _ ↦ by rw [← multiple, zero, zero_mul]

/-- **A section or the Jacobian bound.** Let `f ∈ ℚ[x, y]` (`Poly`), and let `z` be a family of
rational points of height `O(L)`. Let their denominators have height `o(L)`, but not the coordinate
`z o`, and let `s = f(z)` be in general position (`IsTypical`). Then either `z = q(s)`
for rational polynomials `q` with `f(q(X)) = X`, or `f ≠ 0` and the order of magnitude
`w g = lim |g(z)| ^ (1 / L)` has `w g ≥ 1` for `g ≠ 0` and `w f * w (Jac (g, h)) ≤ w g * w h`. For
`w = 2 ^ degree` this bound says `deg f ≤ 2`. The infinitely many integer points of the sector that
`IsSection` also asks for are supplied in `Main`. -/
theorem exists_section_or_hasJacobianBound {o : Fin 2} (high : z o ∉ smallHeightField L) :
    (∃ q : Fin 2 → ℚ[X], aeval q f = .X ∧ ∀ l, (q l).aeval (aeval z f) = z l) ∨
      HasJacobianBound pderiv (growthRate.comap (aeval z).toRingHom) f := by
  set s := aeval z f
  by_cases! slope : ∃ g : Poly, growthRate (aeval z g) <
    growthRate (aeval z (jacobian pderiv ![g, f]))
  · -- If `Jac (·, f)` raises a growth rate, `z` is rigid. So it is `q(s)`, and `f(q(X))` and `X`
    -- agree at `s`.
    obtain ⟨g, lt⟩ := slope
    let Y := aeval z '' insert g (range X)
    have rigid : IsRigidOver ℚ s Y := typical.isRigidOver_of_lt_jacobian mem lt
    have coord (l) : z l ∈ Y := ⟨X l, by simp, aeval_X z l⟩
    have large : s ∉ smallHeightField L :=
      fun low ↦ high (rigid.subset_smallHeightField low (coord o))
    have polynomial : Y ⊆ Algebra.adjoin ℚ {s} :=
      rigid.subset_adjoin typical large fun _ ↦ exists_eq_ratCast_of_isAlgebraic
    choose q hq using fun l ↦ Algebra.adjoin_mem_exists_aeval ℚ s (polynomial (coord l))
    have same : (aeval q f).aeval s = Polynomial.X.aeval (R := ℚ) s := by
      rw [comp_aeval_apply, Polynomial.aeval_X, _root_.funext hq]
    exact .inl ⟨q, transcendental_iff_injective.1 typical.transcendental same, hq⟩
  -- Otherwise the bound holds. So the derivatives `Jac (a, y)` and `-Jac (a, x)` of a relation `a`
  -- are relations, and `z` is generic.
  have area := mul_jacobian_le typical.mem typical.transcendental slope
  have generic : AlgebraicIndependent ℚ z := .of_aeval_pderiv_eq_zero fun l a zero ↦ by
    have vanishes (b) : aeval z (jacobian pderiv ![a, b]) = 0 := by
      simpa [zero, typical.transcendental.ne_zero, s] using area a b
    fin_cases l
    · simpa [jacobian_fin_two] using vanishes (X 1)
    · simpa [jacobian_fin_two] using vanishes (X 0)
  have one_le (g : Poly) (hg : g ≠ 0) : 1 ≤ growthRate (aeval z g) :=
    one_le_growthRate (eval₂_mem (fun _ _ ↦ Subalgebra.algebraMap_mem ..) mem)
      (mt (generic.eq_zero_of_aeval_eq_zero g) hg)
  exact .inr ⟨fun zero ↦ typical.transcendental.ne_zero (by simp [s, zero]), one_le, area⟩

end IsTypical

end BinaryValues
