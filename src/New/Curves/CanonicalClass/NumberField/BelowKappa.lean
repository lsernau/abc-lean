import Lib.NumberField.Place.Degree
import New.Curves.CanonicalClass.FunctionField.KappaBound

/-!
# Comparing arithmetic and geometric degrees place by place

A curve over a number field has no `κ = ω²` of a family, but its local invariants can be compared,
place by place, with those of families that have the same equations. This file defines the
comparison (`IsBelowKappa`); `NumberField.KappaBound` then bounds each number below `κ` by the
discriminant and the bad primes, up to a small part of a large bound for the heights of the `b i`
below (`IsBelowKappa.le_kappaBound_add`). Let `C` be a curve of genus at least two over
`k = k̄ ⊇ ℚ`, with a map to the line whose finite branch values are among `b i`. A *copy* of
`C` is a curve `C'` over `Ω = ℂ(t)^alg` given by the same formulas in constants that satisfy the
same integer equations of bounded size. Places `w` of `k` and `v` of `Ω` are `ε`-*close* if small
fractions in the constants have equal absolute values up to the factor `exp ε` (`Cover.Copy`).

A real `a` is *below `κ`* if there are a function `α` of `w` and, for each copy, a function `φ` of
`v` with
  `a ≤ degree of α`, `α w ≤ φ v + a small error` at close places, `degree of φ ≤ κ` of the copy.
**Main result** (`isBelowKappa_absLogHeight₁`): for `k = ℚ̄` and an invariant `b i` of the curve,
like `j`, a share `h(b i) / m` of the height is below `κ`. So are the difference `d₂ - d₁` of
arithmetic degrees, which stands for `ω²`, and a multiple of the node sum `∑ m log N 𝔓`
(`isBelowKappa_detDegree_sub`, `isBelowKappa_nodeSum` in `Main`).
-/

open Set Curve Size NumberField GeometricField AbsoluteValue
open Real (log exp)
open scoped Real

noncomputable section

namespace CanonicalClass

namespace BranchedCover

/-! The *degree* of a function of the places stands for its sum over the places of `Ω`, and for its
average over those of `k`: over a number field `L`, each place counts with its local degree divided
by `[L : ℚ]`, so that `log⁺ |z|` has the height `h(z)` as its degree. Only bounds are defined.
* `(places ℂ).DegreeLE φ a`: the degree of `φ` on `Ω` is at most `a`.
* `arithmeticPlaces.DegreeLE α a`: the same on `k`.
* `DegreeGE α a`: the degree is at least `a`, that is, `-α` has degree at most `-a`.

An archimedean place, or a place above a small prime `p`, can be `ε`-close to a place of `Ω` only if
`ε` is at least `log 2` or `log p`. This still says much when the logarithms of the numbers are huge
against the size of the formulas, and the error `O(ε)` then pays for all constants at that place.
Example: let the complex number `b` have `0 < |b| ≤ 2 ^ (-m - 1)`, let `t` be its partner, take the
place at `t = 0` with `|t|_v = |b|`. If a polynomial of size `m` has the lowest term `c X ^ e`, its
values at `b` and at `t` have the size `|b| ^ e`, the first up to a factor `2 ^ (m + 1)`. So
`ε = O(m)` serves however small `b` is. This imitates the limit, on the scale of `log |b|`, of a
degenerating family of complex curves. On `y² = x (x - 1) (x - b)` the mass `∫ |dx / y|²` grows like
`log (1 / |b|)`, less than every power of `1 / |b|`, while `dx / y` has the canonical norm one on
the copy. `Cover.Volume` proves the comparison of such norms
(`IsCloseFreimanCopy.log_localVolume_le`).

A copy whose partners all lie in `ℂ` has `κ = 0`, yet it does not force `a ≤ 0`. At its places each
nonzero partner has the absolute value one, so `w` is `ε`-close to them only if `ε ≥ |log |z|_w|`
for the nonzero constants `z` of `C`. The allowed error, a large multiple of `ε`, then has a degree
above the heights of the constants, and the condition says little. On an isotrivial copy the same
holds for the moduli among the constants.

The size of the formulas is at most `𝒮 s`, a term of a fast growing sequence (glossary in
`Cover.Defs`). Copies are taken at the index `s + 100`, which leaves room for the vectors that
replace `db/dt` in `NumberField.KappaBound`. Closeness is asked for fractions of size
`𝒮 (s + 1400)`, which is enough for residues, norms and local bounds. A comparison may lose
`𝒮 (s + 900) ε`, the loss of bounds for depths (`boundsDepths`); the height transfer theorem allows
`𝒮 (s + 1400) ε`. -/

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [CharZero k]
    [IsFunctionField k K]
  {N g : ℕ} (C : BranchedCover k K N g)

/-- The number `a` is *below `κ`*: `a ≤ deg α`, `α ≲ φ` at close places, and `deg φ ≤ κ`. Precisely,
some function `α` of the places `w` of `k` has degree at least `a` and this property. Replace the
constants in the equations of `C` by functions in `Ω = ℂ(t)^alg` with the same integer relations of
bounded size (`IsFreimanCopy`; `G` lists the pairs). The resulting family `C'` has a function `φ` of
the places `v` of `Ω`, of degree at most `κ = ω²`, with `α w ≤ φ v` up to two errors if `w` and `v`
are `ε`-close (`IsCloseFreimanCopy`). The errors are a fixed multiple of `ε` and a small part of
`∑ |log |b i - b j||`, lost in comparing volumes at infinity. One `α` has to serve all copies, since
the transfer theorem between places (`arakelovDegreeLE_of_degreeLE`) bounds one function on `k`
by testing it against all families. -/
def IsBelowKappa (s : ℕ) (a : ℝ) : Prop :=
  ∃ α, arithmeticPlaces.DegreeGE α a ∧
  ∀ ⦃K' : Type⦄ [Field K'] [Algebra Ω K'] [IsFunctionField Ω K'] ⦃C' : BranchedCover Ω K' N g⦄ ⦃G⦄,
    IsFreimanCopy (s + 100) (s + 1400) G C C' →
    ∃ φ, (places ℂ).DegreeLE φ (kappaDegree C'.x) ∧
      ∀ ⦃ε v w⦄, w.IsPlace → C.IsCloseFreimanCopy C' (s + 100) (s + 1400) ε G w v.abs →
        α w ≤ φ v + 𝒮 (s + 900) * ε + C.logDistanceSum w / 𝒮 (s + 139)

variable {C} {s : ℕ}

/-- **A share of the height of a modulus is below `κ`.** Let `k = ℚ̄`, and let `b i` be an invariant
of the curve, like `j`: it has an equation of size `𝒮 s` over the coefficients of the plane
projections of the tricanonical curve (`moduliOfSize`). Let `𝒮 s` also bound the genus, and put
`m = 𝒮 (s + 20)`. Then `h(b i) / m` is below `κ` (`IsBelowKappa`), with
`α = log⁺ |b i| / m`, because the partner of `b i` on each copy has height at most `m κ`
(`height_le_mul_kappaDegree`). -/
theorem isBelowKappa_absLogHeight₁ [Algebra.IsAlgebraic ℚ k] (genus_le : g ≤ 𝒮 s) {i}
    (modulus : C.b i ∈ moduliOfSize k C.x (𝒮 s)) :
    C.IsBelowKappa s (absLogHeight₁ (C.b i) / 𝒮 (s + 20)) := by
  -- The local terms are `log⁺ |b i| / m`, on both sides.
  set m := 𝒮 (s + 20)
  have average : arithmeticPlaces.DegreeGE (fun w ↦ log⁺ (w (C.b i)) / m)
      (absLogHeight₁ (C.b i) / m) := by
    simpa [neg_div] using!
      (hasDegree_posLog (Algebra.IsAlgebraic.isAlgebraic (C.b i))).lower.div_const m
  -- This is `α`. It remains to find `φ` on each copy `C'`.
  refine ⟨_, average, fun K' _ _ _ C' G (copy : IsFreimanCopy (s + 100) (s + 1400) G C C') ↦ ?_⟩
  -- On a copy `b i` is again a modulus, so its local terms have degree at most `κ`.
  have modulus' : C'.b i ∈ moduliOfSize Ω C'.x (𝒮 s) :=
    copy.mem_moduliOfSize (copy.b_mem i) modulus (𝒮.mono le_self_add)
  have share_le : height (C'.b i) / m ≤ kappaDegree C'.x :=
    (div_le_iff₀' (𝒮.cast_pos _)).2 <| height_le_mul_kappaDegree C'.transcendental
      C'.two_le_genus (C'.genus_eq.trans_le genus_le) modulus'
  have degree : (places ℂ).DegreeLE (fun v ↦ log⁺ (v.abs (C'.b i)) / m) (height (C'.b i) / m) :=
    (hasDegree_height _).upper.div_const m
  -- This is `φ`. It remains to compare `α w` with `φ v` at close places `w` and `v`, where `b i`
  -- and its partner have nearly the same size.
  refine ⟨_, degree.trans_le share_le,
    fun ε v w _ (close : C.IsCloseFreimanCopy C' (s + 100) (s + 1400) ε G w v.abs) ↦ ?_⟩
  have pos := close.pos
  have size : log⁺ (w (C.b i)) ≤ ε + log⁺ (v.abs (C'.b i)) := by
    grw [close.abs_le_of_sameFraction (.of_mem (t := s + 100) (close.b_mem i)), Real.posLog_mul,
      Real.posLog_eq_log (by simpa using pos.le), Real.log_exp]
    exact neg_one_lt_zero.le.trans (w.nonneg _)
  calc log⁺ (w (C.b i)) / m
    _ ≤ log⁺ (v.abs (C'.b i)) / m + ε / m := by grw [size, add_div, add_comm]
    _ ≤ log⁺ (v.abs (C'.b i)) / m + 𝒮 (s + 900) * ε := by
      grw [← 𝒮.one_le_cast (s + 900), one_mul, div_le_self pos.le (𝒮.one_le_cast _)]
    _ ≤ log⁺ (v.abs (C'.b i)) / m + 𝒮 (s + 900) * ε + C.logDistanceSum w / 𝒮 (s + 139) :=
      le_add_of_nonneg_right (by positivity)

end BranchedCover

end CanonicalClass
