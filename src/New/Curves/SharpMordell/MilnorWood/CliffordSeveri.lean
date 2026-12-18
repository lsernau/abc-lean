import New.Curves.SharpMordell.MilnorWood.MeromorphicLevels

/-!
# Many sections in a tower of covers force a large volume

This file proves the upper bound for sections from which `MilnorWood.Pseudoeffective` derives the
Milnor–Wood bound in every dimension. Let `K / k` be a function field of dimension `n > 0`,
with `k ⊆ ℂ` algebraically closed and uncountable and `ℂ / k` of infinite transcendence degree. Let
the *levels* `E` be the Galois extensions given by finite quotients of the monodromy of a flat
circle bundle with the Euler class `ψ` (`AlgebraicMonodromyTower`), and let the tower be generically
large (`IsGenericallyLarge`). Main result (`eventually_ell_lt_of_volume_lt`): if `c > vol (N - ψ /
2)`, where `vol D = lim n! h⁰(m D) / mⁿ`, then `n! h⁰(E, N) < c [E : K]` for all large `E`. Like the
inequalities of Clifford (`h⁰ ≤ deg / 2 + 1` for special divisors) and Severi, it bounds sections by
a degree. On a curve a large `N` has at most about `deg N - deg ψ / 2` sections per sheet; with
Riemann–Roch this gives the Milnor–Wood inequality.

Work on a large level, where Seshadri constants are large (`BDivisor.SeshadriTower`). Vanishing to
order `t` above a general point costs about `tⁿ / n!` sections per sheet and lowers the volume of
`N - ψ / 2` by `tⁿ`. While sections remain, the lowered class is pseudo-effective
(`MilnorWood.Variety`), so one can repeat. With `c / n!` sections per sheet this would use up a
volume `c`, more than there is.
-/

open Filter Module MvPowerSeries
open scoped Cardinal

namespace FunctionField.AlgebraicMonodromyTower

open CartierBDivisor

variable {k K : Type} [Field k] [IsAlgClosed k] [Uncountable k] [Algebra k ℂ]
  [Fact (ℵ₀ ≤ Algebra.trdeg k ℂ)] [Field K] [Algebra k K] {n : ℕ} [NeZero n] [HasDimension k K n]
  {ψ : CartierBDivisor k K} {Δ : Set (ValuationSubring K)} (T : AlgebraicMonodromyTower ψ Δ) {c : ℝ}

section BlowUp

variable {ξ : Fin n → K} {M : EtaleModel k ξ} (A : OrderedMonodromy M ψ Δ) {s : ℕ}
  {N U : CartierBDivisor k K} (big : U.IsBig) {C : Type} [Field C] [Algebra k C] [FinTrdeg k C]
  {τ : K →ₐ[k] MvPowerSeries (Fin n) C} (hs : 0 < s)
  (isolated : IsIsolatedOrigin (τ.sectionGerms U) ((s + n) * s))
include big hs isolated

/-- **One blow-up.** Let `K / k` have dimension `n`, let the monodromy `A` have the Euler class `ψ`
(`OrderedMonodromy`), and let `N` have many sections with density `c > 0`: at least `c #Q` on covers
with finite groups `Q` that approximate the monodromy group (`HasManySections`). Let `s > 0` and
`μ = (s + n) s`. Let `U` be big, and let `τ` expand the functions in power series over an extension
`C` of `k` of finite transcendence degree, as at the generic point, such that the origin is isolated
among the common zeros of the germs of sections of `U` that vanish to order at least `μ`
(`IsIsolatedOrigin`). Then some divisor `X` has density `c - (s + n - 1).choose n`, while the volume
of `(s + n) (X - ψ / 2) + U + U` is at least `μⁿ` below that for `N`. The loss of density is the
number of monomials of degree below `s` in `n` variables, the cost of a zero of order `s`. -/
theorem exists_hasManySections_volume_add_pow_le (many : A.HasManySections A.ρ N c) (pos : 0 < c) :
    ∃ X, A.HasManySections A.ρ X (c - (s + n - 1).choose n) ∧
      ((s + n) • (X - (2⁻¹ : ℚ) • ψ) + U + U).volume + ((s + n) * s : ℕ) ^ n ≤
        ((s + n) • (N - (2⁻¹ : ℚ) • ψ) + U + U).volume := by
  -- The divisor `X` imposes zeros of order `s` above a general point.
  -- By Milnor–Wood and duality `(s + n) (N - ψ / 2) + U` is big.
  set ψ' := (2⁻¹ : ℚ) • ψ
  have milnor_wood : (N - ψ').IsNonnegOnMovableCurves :=
    have ⟨_, ne, hΦ, poles⟩ := many.exists_ne_zero pos
    A.isNonnegOnMovableCurves_sub ne hΦ poles
  let L (N : CartierBDivisor k K) := (s + n) • (N - ψ') + U + U
  have N_big : (L N - U).IsBig := by simpa [L] using (milnor_wood.nsmul (s + n)).add_isBig big
  -- So a zero of order `μ` at a general point lowers the volume of `L N` by `μⁿ`: this holds for
  -- each `Z ≤ L N` with `Z ≤ L 0 + μ [g]`, where `g` vanishes at the point (`general`).
  set μ := (s + n) * s
  obtain ⟨S, general⟩ := exists_finset_volume_add_pow_le (μ := μ) N_big (by positivity) (L 0)
  -- A point is general if the functions `S` are regular there. Specialise the generic point to such
  -- a point, with the expansion `σ`; the values `χ` of functions are the constant terms.
  obtain ⟨G, generates⟩ := M.ring.fg_iff_finiteType.2 inferInstance
  obtain ⟨B, σ, regular, σ_isolated : IsIsolatedOrigin (σ.sectionGerms U) μ⟩ :=
    τ.exists_specialisation isolated (Set.toFinite (S ∪ G))
  rw [Set.union_subset_iff] at regular
  have le : M.ring ≤ B := generates.ge.trans (Algebra.adjoin_le regular.2)
  let χ : M.ring →ₐ[k] k := ⟨constantCoeff.comp (σ.comp (Subalgebra.inclusion le)).toRingHom,
    by simp [MvPowerSeries.algebraMap_apply]⟩
  -- Pass to the sections with a zero of order `s` above `χ`, those of `X = min (N, s [g])`.
  obtain ⟨α, _, g, ne, vanishes : ∀ a, χ (g a) = 0, left⟩ := many.exists_blowUp χ hs.ne'
  set E := hyperplaneDivisor k (g · : α → K)
  set X := N ⊓ s • E
  replace left : A.HasManySections A.ρ X (c - (s + n - 1).choose n) := by simpa using left
  have ⟨X_le, lower⟩ : X ≤ N ∧ X ≤ s • E := le_inf_iff.1 le_rfl
  have order :=
    calc L X = L 0 + (s + n) • X := by module
      _ ≤ L 0 + μ • E := by grw [lower, smul_smul]
  -- So `general` applies to `Z = L X`.
  have gain : (L X).volume + μ ^ n ≤ (L N).volume :=
    general σ regular.1 σ_isolated (fun a ↦ ⟨g a, le (g a).2⟩) ne vanishes (L X)
      (by unfold L; grw [X_le]) order
  exact ⟨X, left, gain⟩

/-- **Many sections force a large volume.** Let the monodromy `A` on a model of `K` have the Euler
class `ψ` (the translation numbers of its loops), and let `N` have `c #Q` independent sections on
covers with large finite groups `Q` (`HasManySections`). Let `τ` be the Taylor expansion at the
generic point. Let `U` be big, and let this point be isolated among the common zeros of those
sections of `U` that vanish there to the order `μ = (s + n) s > 0`; `n > 0` is the dimension. Then
`n! c sⁿ ≤ vol ((s + n) (N - ψ / 2) + U + U)`. Here `s` is the order of the zeros that are imposed,
each of which takes at most `(s + n)ⁿ / n!` from `c` and `μⁿ` from the volume. One `U` makes a
pseudo-effective class big, the other gives the Seshadri constant `μ`, and a large `s` makes both
negligible. -/
theorem factorial_mul_le_volume_of_isIsolatedOrigin (many : A.HasManySections A.ρ N c) :
    n.factorial * c * s ^ n ≤ ((s + n) • (N - (2⁻¹ : ℚ) • ψ) + U + U).volume := by
  -- Blow up one point after another, `c / J` times, where `J` is the number of monomials of degree
  -- below `s`. Induct on the integer above `c`.
  set J : ℝ := ↑((s + n - 1).choose n)
  have one_le : 1 ≤ J := Nat.one_le_cast.2 (Nat.choose_pos (by lia))
  have jets : n.factorial * J ≤ (s + n : ℕ) ^ n :=
    (le_div_iff₀' (by positivity)).1 (by unfold J; grw [Nat.choose_le_pow_div, Nat.sub_le])
  let vol (N : CartierBDivisor k K) := ((s + n) • (N - (2⁻¹ : ℚ) • ψ) + U + U).volume
  induction hm : ⌈c⌉₊ using Nat.strong_induction_on generalizing N c with | _ m ih =>
  obtain nonpos | pos := le_or_gt c 0
  · grw [nonpos, mul_zero, zero_mul, ← volume_nonneg]
  -- One blow-up takes `J` from `c` and `((s + n) s)ⁿ` from the volume.
  obtain ⟨X, left, gain : vol X + ((s + n) * s : ℕ) ^ n ≤ vol N⟩ :=
    exists_hasManySections_volume_add_pow_le A big hs isolated many pos
  have smaller : ⌈c - J⌉₊ < m := by
    grw [← one_le, Nat.ceil_sub_one, ← hm]
    exact Nat.sub_one_lt (Nat.ceil_pos.2 pos).ne'
  have rest : n.factorial * (c - J) * s ^ n ≤ vol X := ih _ smaller left rfl
  calc _ = n.factorial * (c - J) * s ^ n + n.factorial * J * s ^ n := by ring
    _ ≤ vol X + ((s + n) * s : ℕ) ^ n := by grw [rest, jets, ← mul_pow, ← Nat.cast_mul]
    _ ≤ vol N := gain

end BlowUp

/-- **An inequality of Clifford–Severi type.** Let `T` be a generically large tower of Galois
extensions `E` with Euler class `ψ`, over an algebraically closed, uncountable `k` such that `ℂ / k`
has infinite transcendence degree. If `c > vol (N - ψ / 2)`, then `N` has fewer than
`c [E : K] / n!` independent sections on all large levels `E`, where `n > 0` is the
dimension. -/
theorem eventually_ell_lt_of_volume_lt (large : IsGenericallyLarge k K T.Ω)
    {N : CartierBDivisor k K} (lt : (N - (2⁻¹ : ℚ) • ψ).volume < c) :
    ∀ᶠ E : T.Level in atTop, n.factorial * (pullback k E N).ell < c * finrank K E := by
  -- Otherwise `N` has many sections. Let `X = N - ψ / 2`, and let `U ≥ N` be the divisor of poles
  -- of coordinates `y`. For large `s` the class `Z = (s + n) X + 2 U` has volume below `c sⁿ`.
  by_contra! often
  have many : ∃ᶠ E : T.Level in atTop,
      c / n.factorial * finrank K E ≤ (pullback k E N).ell :=
    often.mono fun E lots ↦ by rwa [div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
  set X := N - (2⁻¹ : ℚ) • ψ
  have hc : 0 < c := (volume_nonneg _).trans_lt lt
  obtain ⟨y, hy, N_le⟩ := N.exists_isTranscendenceBasis_le_poleDivisor (n := n)
  set U := poleDivisor k y
  have big : U.IsBig := isBig_poleDivisor hy.isAlgebraic
  obtain ⟨s, hs, upper⟩ :=
    ((eventually_gt_atTop 0).and (eventually_volume_add_lt lt (n • X + 2 • U))).exists
  let Z := (s + n) • X + U + U
  have small : Z.volume < c * s ^ n := by
    rwa [show Z = s • X + (n • X + 2 • U) by module]
  -- Expand functions at the generic point. On some level `F` it is isolated among the zeros of the
  -- sections of `U` of order `(s + n) s`.
  let χ : T.Ω →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  obtain ⟨τ, hτ⟩ := hy.algebraMap_comp.exists_expansion (χ.restrictScalars k)
  have many_U : ∃ᶠ E : T.Level in atTop,
      c / n.factorial * finrank K E ≤ (pullback k E U).ell :=
    many.mono fun E lots ↦ lots.trans (by grw [pullback_mono N_le])
  have := FinTrdeg.trans k K (AlgebraicClosure K)
  obtain ⟨F, isolated⟩ := large.exists_isIsolatedOrigin (by positivity) many_U poleDivisor_nonneg
    (fun i ↦ ⟨y i, mem_sections_poleDivisor i, _, hτ i⟩) ((s + n) * s)
  have d_pos : (0 : ℝ) < finrank K F := Nat.cast_pos.2 finrank_pos
  have : HasDimension k F n := .of_finite K _
  -- Blow up points on `F`.
  obtain ⟨_, M, _, A, many_F⟩ := T.exists_hasManySections F many
  have points := factorial_mul_le_volume_of_isIsolatedOrigin A (big.pullback hy.algebraMap_comp) hs
    isolated many_F
  apply points.not_gt
  calc _ = (pullback k F Z).volume := by simp only [Z, X, map_add, map_nsmul, map_sub, map_smul]
    _ < finrank K F * (c * s ^ n) := by
        rw [volume_pullback]
        gcongr
    _ = n.factorial * (c / n.factorial * finrank K F) * s ^ n := by field

end FunctionField.AlgebraicMonodromyTower
