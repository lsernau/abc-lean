import New.Curves.SharpMordell.MilnorWood.Halving
import New.Curves.SharpMordell.MilnorWood.CliffordSeveri

/-!
# A Milnor–Wood bound in every dimension

This main file of the folder gives the geometric input of the sharp Mordell inequality (statement
17). On a hyperbolic punctured curve the Euler number of a flat circle bundle is at most the degree
of the log canonical class (Milnor–Wood); here is an analogue for a function field `K / k` of
dimension `n`, `k ⊆ ℂ`. Let `T` be an *algebraic monodromy tower*, or *tower*
(`AlgebraicMonodromyTower`), of finite covers `E / K`, like the covering of a flat circle bundle on
a model of `K`, unramified off a boundary `Δ`. Its *Euler class* `ψ` lists the translation numbers
of the loops round the boundary; let the tower be generically large, as it is if some big divisor is
positive only where `ψ ≠ 0`. **Main theorem** (`milnor_wood_volume_pos`): if `k` is algebraically
closed, `#k = 𝔠` and `ℂ / k` has infinite transcendence degree, then `K_Δ - ψ` is pseudo-effective
on each projective model, for `K_Δ = div (dz) + Δ`. `PointedCurve.Positive`, which writes `K + D`
for `K_Δ`, uses the section of `OrderedMonodromy.adjoint_nonvanishing`.

The proof compares two counts of sections on the covers. `MilnorWood.CliffordSeveri` gives
`h⁰(E, X) ≲ [E : K] vol (X - ψ / 2) / n!`. On a curve Riemann–Roch gives
`h⁰(E, Λ + K_Δ / 2) ≳ [E : K] deg Λ` for each integral `Λ`, where `K_Δ / 2` stands for `θ + Δ / 2`
with a theta characteristic `θ`; hence `deg ψ ≤ deg K_Δ`. In general
`MilnorWood.Halving` gives this count in the mean for two parts `s` and `K_Δ - s`, where `s` depends
on `Λ` but, after rounding, lies in a finite set. So for `S` near `K_Δ - ψ` and `a = s - ψ / 2` one
has `2 vol Λ ≤ vol (Λ + a) + vol (Λ + S - a)` for `Λ` integral off `Δ`, with finitely many `a`.

Now walk at random: at `Λ` toss a coin to add its `a` or `S - a`, in the mean `S / 2`. Fix a number
`q`. Start at a large multiple `t W` of a big divisor `W` above all steps, and take `2 q t` steps.
The end is `t W + q t S + ∑ d_a (a - S / 2)`, where `d_a` counts the steps `a` less the steps
`S - a`. The volume does not fall in the mean and grows at most by a factor `O(qⁿ)`, so it is
positive at the end with probability at least about `q⁻ⁿ`. By Chebyshev's inequality some `|d_a|`
exceeds `t` only with probability `O(q / t)`. So for `t` large against `qⁿ⁺¹` some walk ends at a
positive volume and below `t (q S + C)`, with `C = W + ∑ |a - S / 2|` independent of `q`. Hence all
`q S + C` are big, and `S` is pseudo-effective (`exists_forall_pos_add_nsmul`). The formal proof
finds this walk without coins: for a suitable `η > 0` one of the two steps lowers
`vol - η ∑ d_a²` by at most `η`.
-/

namespace FunctionField

open CartierBDivisor Filter Module Submodule
open scoped Cardinal

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Δ : Set (ValuationSubring K)}

/-!
### Rounding on a model

A *b-divisor* is a `ℚ`-Cartier divisor on some model, read as a function on all valuations. The
divisor `K_Δ` need not be one, so we work on a projective model `M`, with the prime divisors
`M.primes`.
* `M.trace X` is the Weil divisor formed by the coefficients of the b-divisor `X` at these primes,
  and `M.volume X` is its volume. The b-divisor `M.hull X` has the sections of this Weil divisor.
* `M.integralOff Δ` consists of the real Weil divisors that have integer coefficients outside `Δ`;
  the subring `⊥` of `ℝ` is `ℤ`.
-/

/-- **Rounding on the boundary.** Let the b-divisor `δ` have the trace `Δ`, and fix b-divisors `X`,
`Y` and a number `N > 0`. There is a finite set `𝒯` of b-divisors with this property. If a real Weil
divisor `x` on the model lies between `X` and `Y` and is integral off `Δ`, then some `s ∈ 𝒯` is
integral off `Δ` and has `x ≤ s ≤ x + δ / N` on the model. -/
theorem ProjectiveModel.exists_finite_rounding [CharZero k] {n : ℕ} [HasDimension k K n]
    {M : ProjectiveModel k K} {δ : CartierBDivisor k K} (hδ : ∀ O, M.trace δ O = Δ.indicator 1 O.1)
    (X Y : CartierBDivisor k K) {N : ℕ} (hN : 0 < N) :
    ∃ 𝒯 : Finset (CartierBDivisor k K), ∀ x ∈ Set.Icc (M.trace X) (M.trace Y),
      x ∈ M.integralOff Δ → ∃ s ∈ 𝒯, M.trace s ∈ M.integralOff Δ ∧
        x ≤ M.trace s ∧ M.trace s ≤ x + M.trace ((N : ℚ)⁻¹ • δ) := by
  -- Round `x` up to a multiple `s` of `1 / N`. This changes nothing off `Δ`, and adds less than
  -- `1 / N` on `Δ`.
  obtain ⟨𝒯, covers⟩ := M.exists_finite_trace_eq_ceil X Y N
  refine ⟨𝒯, fun x between integer ↦ ?_⟩
  obtain ⟨s, hs, eq : ∀ O, M.trace s O = ⌈N * x O⌉ / N⟩ := covers x between
  have pos : (0 : ℝ) < N := mod_cast hN
  have above : x ≤ M.trace s := fun O ↦ by
    grw [eq, ← Int.le_ceil, mul_div_cancel_left₀ _ pos.ne']
  have same (O) (off : O.1 ∉ Δ) : M.trace s O = x O := by
    obtain ⟨a, a_eq⟩ := Subring.mem_bot.1 (mul_mem (natCast_mem _ N) (integer O off))
    rw [eq, ← a_eq, Int.ceil_intCast, a_eq, mul_div_cancel_left₀ _ pos.ne']
  have error : M.trace s ≤ x + M.trace ((N : ℚ)⁻¹ • δ) := fun O ↦ by
    by_cases on : O.1 ∈ Δ
    · grw [eq, Int.ceil_lt_add_one]
      simp [hδ, on, Rat.smul_def, add_div, pos.ne']
    · simp [same O on, hδ, on]
  exact ⟨s, hs, fun O off ↦ Set.mem_of_eq_of_mem (same O off) (integer O off), above, error⟩

/-!
### Pseudo-effectivity on a tower of dimension `n > 0`

Let `z` be a transcendence basis. The log canonical divisor `K_Δ` has a coefficient at each prime
divisor (`logCanonicalOrder k z Δ`).
* `κ` is a b-divisor whose trace on the model `M` is `K_Δ` (the hypothesis `hκ`); it is not the `κ`
  of `CanonicalClass`. The boundary `Δ` is a set of valuation rings of the base `K`, not of marks.
* `T.Ω` is the union of the fields of the covers, and a *level* `E : T.Level` is one of them.
* `logCanonicalSections z Δ m X` is the set of the sections of `m K_Δ + X` on all models.
* `[1 : z]` is the divisor of poles of `z` (`poleDivisor k z`).

The field `k` is algebraically closed. It has the cardinality `𝔠` for the reduction modulo primes in
`MilnorWood.Halving`, and `ℂ / k` has infinite transcendence degree so that generic points are
complex points.
-/

namespace AlgebraicMonodromyTower

variable [IsAlgClosed k] [Algebra k ℂ] {n : ℕ} [NeZero n] [HasDimension k K n]
  {ψ : CartierBDivisor k K} (T : AlgebraicMonodromyTower ψ Δ) {z : Fin n → K}
      (hz : IsTranscendenceBasis k z)
  [card : Fact (#k = 𝔠)] [Fact (ℵ₀ ≤ Algebra.trdeg k ℂ)]
  {M : ProjectiveModel k K} {κ : CartierBDivisor k K}
  (hκ : ∀ O, M.trace κ O = logCanonicalOrder k z Δ O)
  (large : IsGenericallyLarge k K T.Ω)
include hz hκ large

/-- **The mean value inequality for volumes.** Let the tower `T` be generically large, with the
Euler class `ψ`, and let `δ` have the trace `Δ`. Fix `N > 0` and put `S = K_Δ + Δ / N - ψ`. There is
a finite set `𝒯` of b-divisors such that for each `Λ` that is integral off `Δ` some
`a ∈ 𝒯` has `2 vol Λ ≤ vol (Λ + a) + vol (Λ + S - a)`, and `a`, `S - a` are integral off `Δ`.
The term `Δ / N` comes from rounding the two parts into which `MilnorWood.Halving` splits `K_Δ` to
multiples of `1 / N`, which leaves finitely many. -/
theorem exists_two_mul_volume_le {δ : CartierBDivisor k K}
    (hδ : ∀ O, M.trace δ O = Δ.indicator 1 O.1) {N : ℕ} (hN : 0 < N) :
    letI S := κ + (N : ℚ)⁻¹ • δ - ψ
    letI I := (M.integralOff Δ).comap M.trace.toAddMonoidHom
    ∃ 𝒯 : Finset (CartierBDivisor k K), ∀ Λ ∈ I, ∃ a ∈ 𝒯, a ∈ I ∧ S - a ∈ I ∧
      2 * M.volume Λ ≤ M.volume (Λ + a) + M.volume (Λ + (S - a)) := by
  -- Halving splits `κ' = κ + δ / N` into `s` and `κ' - s`, for finitely many `s`. Subtract
  -- `χ = ψ / 2` from both parts.
  classical
  -- The upper bound for sections needs very general points over `k`.
  have : Uncountable k :=
    Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_eq card.out.symm)
  set κ' := κ + (N : ℚ)⁻¹ • δ
  set χ := (2⁻¹ : ℚ) • ψ
  set I := (M.integralOff Δ).comap M.trace.toAddMonoidHom
  let Z := n • poleDivisor k z
  obtain ⟨𝒯, rounding⟩ := M.exists_finite_rounding hδ (-Z) (κ + Z) hN
  refine ⟨𝒯.image (· - χ), fun Λ integral ↦ ?_⟩
  -- On each level find two halves `x`, `κ - x` with many sections, and round them.
  let ℓ (E : T.Level) (X) := (pullback k E (M.hull X)).ell
  have halves (E : T.Level) : ∃ s ∈ 𝒯, s ∈ I ∧
      2 * (finrank K E * M.volume Λ) ≤ n.factorial * (ℓ E (Λ + s) + ℓ E (Λ + (κ' - s))) := by
    obtain ⟨x, between, integer, many⟩ := M.exists_logCanonical_halves hz hκ
      (fun O ↦ T.exists_hasRamificationIndex_one E (M.isDivisorial O)) integral
    obtain ⟨s, hs, s_mem, first, error⟩ := rounding x between integer
    have second : M.trace κ - x ≤ M.trace (κ' - s) := by
      grw [map_sub, map_add, error, add_sub_add_right_eq_sub]
    exact ⟨s, hs, s_mem, many s _ first second⟩
  -- One `s` serves arbitrarily large levels. By the upper bound for sections the volumes of this
  -- pair are not too small.
  obtain ⟨s, hs, often⟩ := 𝒯.frequently_exists.1 (.of_forall (f := atTop) halves)
  obtain ⟨-, s_mem, -⟩ := often.exists
  have upper (X) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ E : T.Level in atTop,
      n.factorial * ℓ E X < (M.volume (X - χ) + ε) * finrank K E := by
    have le : (M.hull X - χ).volume ≤ M.volume (X - χ) := by
      simpa using M.volume_le_pow_mul (m := 1) (by simp [χ])
    exact T.eventually_ell_lt_of_volume_lt large (lt_add_of_le_of_pos le hε)
  have mean : 2 * M.volume Λ ≤ M.volume (Λ + s - χ) + M.volume (Λ + (κ' - s) - χ) := by
    refine le_of_not_gt fun lt ↦ ?_
    have gap := half_pos (sub_pos.2 lt)
    have few := (upper (Λ + s) gap).and (upper (Λ + (κ' - s)) gap)
    obtain ⟨E, ⟨-, many⟩, first, second⟩ := (often.and_eventually few).exists
    linarith
  -- The steps `s - χ` and `κ' - s - χ` are integral off `Δ`.
  have κ'_mem : κ' ∈ I := fun O (off : O.1 ∉ Δ) ↦ by simp [κ', hκ, hδ, off]
  have χ_mem : χ ∈ I := fun O off ↦ by
    have zero : M.trace ψ O = 0 := T.monodromy.coeff_eq_zero (M.isDivisorial O) off
    simp [χ, zero]
  refine ⟨_, Finset.mem_image_of_mem _ hs, ?_⟩
  rw [show κ' - ψ - (s - χ) = κ' - s - χ by module]
  exact ⟨sub_mem s_mem χ_mem, sub_mem (sub_mem κ'_mem s_mem) χ_mem,
    by simpa only [add_sub_assoc] using mean⟩

/-! #### The main theorem and a section that it gives -/

/-- **The Milnor–Wood bound: `K_Δ - ψ` is pseudo-effective on each model.** Let `k ⊆ ℂ` be
algebraically closed with `#k = 𝔠` and `ℂ / k` of infinite transcendence degree. Let the tower `T`
over `K / k` be unramified off `Δ` and have the Euler class `ψ`: the monodromy `g` round each prime
divisor has the coefficient of `ψ` as translation number `lim gᵐ(0) / m`. Let it be generically
large. Then for each big `B` and each `m` the Weil divisor `m (K_Δ - ψ) + B` on the projective model
`M` has positive volume, where `K_Δ = div (dz) + Δ` is the trace of `κ`. -/
theorem milnor_wood_volume_pos {B : CartierBDivisor k K} (big : B.IsBig) (m : ℕ) :
    0 < M.volume (m • (κ - ψ) + B) := by
  -- The boundary is the difference `δ` of `K_Δ` and `K_∅ = div (dz)`.
  obtain ⟨κ₀, hκ₀⟩ := M.exists_trace_eq_logCanonicalOrder hz (Δ := ∅) ⟨∅, fun _ _ ↦ id⟩
  let δ := κ - κ₀
  have hδ (O) : M.trace δ O = Δ.indicator 1 O.1 := by
    simp [δ, hκ, hκ₀, logCanonicalOrder, Set.indicator]
  -- Let `N B - m δ` be big, and put `S = κ + δ / N - ψ`. The steps of the mean value inequality
  -- keep the volume, so all `C + q S` are big, by a long walk.
  obtain ⟨N, hN, slack : (N • B - m • δ).IsBig⟩ := big.exists_nsmul_sub _
  let S := κ + (N : ℚ)⁻¹ • δ - ψ
  let I := (M.integralOff Δ).comap M.trace.toAddMonoidHom
  obtain ⟨𝒯, mean : ∀ Λ ∈ I, ∃ a ∈ 𝒯, a ∈ I ∧ S - a ∈ I ∧
      2 * M.volume Λ ≤ M.volume (Λ + a) + M.volume (Λ + (S - a))⟩ :=
    T.exists_two_mul_volume_le hz hκ large hδ hN
  have scale (X Y) (l : ℕ) (le : X ≤ l • Y) : M.volume X ≤ l ^ n * M.volume Y :=
    M.volume_le_pow_mul (by grw [M.trace_hull, le, map_nsmul])
  -- Each b-divisor lies below a divisor of poles, which has integer coefficients.
  have cofinal (X) : ∃ W ∈ I, X ≤ W :=
    have ⟨_, _, le⟩ := X.exists_le_poleDivisor
    ⟨_, M.hyperplaneDivisor_mem_integralOff _, le⟩
  have start : 0 < M.volume B := M.volume_pos big (m := 1) (by simp)
  obtain ⟨C, walk : ∀ q : ℕ, 0 < M.volume (C + q • S)⟩ :=
    exists_forall_pos_add_nsmul scale start cofinal mean
  -- So `S` is pseudo-effective, and `N m S + (N B - m δ) = N (m (κ - ψ) + B)` has positive volume.
  have multiple : 0 < M.volume ((N * m) • S + (N • B - m • δ)) :=
    M.volume_nsmul_add_pos walk slack (N * m)
  have eq : (N * m) • S + (N • B - m • δ) = N • (m • (κ - ψ) + B) := by
    unfold S
    match_scalars <;> field
  exact M.volume_pos (m := N) multiple (by rw [M.trace_hull, eq, map_nsmul])

omit hκ in
/-- **Adjoint non-vanishing.** Let the tower `T` be generically large, with the Euler class `ψ` and
the boundary `Δ`, and let each member of `Δ` be a pole of one of finitely many functions. Let `X` be
integral off `Δ` on each model and let `X + m ψ - n [1 : z]` be big, where `[1 : z]` is the divisor
of poles of the `n` coordinates `z`. Then `(m + 1) K_Δ + X` has a nonzero section. -/
theorem adjoint_nonvanishing (bounded : ∃ S : Finset K, HasPolesAlong ↑S Δ)
    {X : CartierBDivisor k K} {m : ℕ} (big : (X + m • ψ - n • poleDivisor k z).IsBig)
    (integral : ∀ M : ProjectiveModel k K, M.trace X ∈ M.integralOff Δ) :
    ∃ f ∈ logCanonicalSections z Δ (m + 1) X, f ≠ 0 := by
  -- On a model that tests these sections `Λ = m K_Δ + X - n [1 : z]` has positive volume.
  obtain ⟨M, κ, hκ, tests⟩ := exists_sections_hull_subset hz bounded X (m + 1)
  let Z := n • poleDivisor k z
  let Λ := m • κ + X - Z
  have pos : 0 < M.volume Λ := by
    rw [show Λ = m • (κ - ψ) + (X + m • ψ - Z) by module]
    exact T.milnor_wood_volume_pos hz hκ large big m
  have Λ_mem : M.trace Λ ∈ M.integralOff Δ := by
    have κ_mem : M.trace κ ∈ M.integralOff Δ := fun O _ ↦ by simp [hκ]
    simp only [Λ, Z, map_sub, map_add, map_nsmul]
    exact sub_mem (add_mem (nsmul_mem κ_mem m) (integral M))
      (nsmul_mem (M.hyperplaneDivisor_mem_integralOff _) _)
  -- Halve on `K` itself. Both halves are at most `K_Δ + n [1 : z]`.
  obtain ⟨x, ⟨lower : M.trace (-Z) ≤ x, first : x ≤ M.trace (κ + Z)⟩, -, many⟩ :=
    M.exists_logCanonical_halves (L := K) hz hκ (fun O _ ↦ ⟨O, rfl, one_pos, by simp⟩) Λ_mem
  have second : M.trace κ - x ≤ M.trace (κ + Z) := by
    grw [← lower, map_neg, map_add, sub_neg_eq_add]
  -- So `Λ + K_Δ + n [1 : z] = (m + 1) K_Δ + X` has a positive number of sections.
  have ne_bot : (pullback k K (M.hull ((m + 1) • κ + X))).sections ≠ ⊥ := by
    refine fun bot ↦ (many _ _ first second).not_gt ?_
    rw [show Λ + (κ + Z) = (m + 1) • κ + X by module, ell, bot, finrank_bot]
    simp [pos]
  obtain ⟨f, hf, ne⟩ := exists_mem_ne_zero_of_ne_bot ne_bot
  exact ⟨f, tests (mem_sections_of_pullback hf), ne⟩

end AlgebraicMonodromyTower

end FunctionField

/-!
### Descent to the given constants

In the application `k` is countable and only the monodromy is given (`OrderedMonodromy`). An
extension of the constants provides an algebraic monodromy tower and the cardinalities used above
(`exists_algebraicMonodromyTower`); the section found there is a combination of sections over `k`.
-/

open FunctionField CartierBDivisor

variable {k K ι : Type} [Field k] [Countable k] [Algebra k ℂ] [Field K] [Algebra k K]
  [Fintype ι] {n : ℕ} [NeZero n] [HasDimension k K n]
  {ψ : CartierBDivisor k K} {Δ : Set (ValuationSubring K)}

/-- **Adjoint non-vanishing over the countable field `k`.** Let `K / k` have dimension `n > 0` and
the coordinates `z`. Let `A` be a monodromy on a model of `K`, trivial off `Δ`, whose translation
numbers round the prime divisors are the coefficients of `ψ` (`OrderedMonodromy`). Let each member
of `Δ` be a pole of one of finitely many functions. If `X + m ψ - n [1 : z]` is big, then
`(m + 1) K_Δ + X` has a nonzero section, provided that `X = -[1 : y]` where `ψ` vanishes, for one
divisor of poles `[1 : y]`; here `K_Δ = div (dz) + Δ`. This condition is used twice. The big class
`X + m ψ` is positive only where `ψ ≠ 0`, so the tower of covers that `A` defines is generically
large (`IsGenericallyLarge`). And `X` has integer coefficients off `Δ`, also after an extension of
the constants. -/
theorem OrderedMonodromy.adjoint_nonvanishing {ξ : Fin n → K} {M : EtaleModel k ξ}
    (A : OrderedMonodromy M ψ Δ) (bounded : ∃ S : Finset K, HasPolesAlong ↑S Δ)
    {z : Fin n → K} (hz : IsTranscendenceBasis k z) {X : CartierBDivisor k K} {y : ι → K} {m : ℕ}
    (off : ∀ v, ψ v = 0 → X v = -poleDivisor k y v)
    (big : (X + m • ψ - n • poleDivisor k z).IsBig) :
    ∃ f ∈ logCanonicalSections z Δ (m + 1) X, f ≠ 0 := by
  classical
  -- Extend the constants to a field `k'` such that `K' = K k'` has a tower `levels`.
  obtain ⟨k', _, _, _, tower⟩ := A.exists_algebraicMonodromyTower
  obtain ⟨K', _, _, _, _, incl, ext⟩ := exists_isFieldBaseChange k K k'
  let := incl.toAlgebra
  obtain ⟨levels⟩ := tower K' ext
  have image : IsTranscendenceBasis k' (algebraMap K K' ∘ z) := ext.isTranscendenceBasis hz
  have : HasDimension k' K' n := image.hasDimension levels.model.fg_field
  -- The hypotheses of adjoint non-vanishing carry over to `K'`, and give a section there.
  let Δ' : Set (ValuationSubring K') := {O | O.comap (algebraMap K K') ∈ Δ}
  obtain ⟨S, has_pole⟩ := bounded
  have bounded' : ∃ S' : Finset K', HasPolesAlong ↑S' Δ' :=
    ⟨S.image (algebraMap K K'), fun O hO ↦ has_pole _ (by simpa using hO)⟩
  have big' : (pullback k' K' X + m • pullback k' K' ψ -
      n • poleDivisor k' (algebraMap K K' ∘ z)).IsBig := by
    simpa only [map_sub, map_add, map_nsmul, pullback_poleDivisor] using big.pullback image
  have integral (M : ProjectiveModel k' K') :
      M.trace (pullback k' K' X) ∈ M.integralOff Δ' := fun O out ↦ by
    have zero : M.trace (pullback k' K' ψ) O = 0 :=
      levels.monodromy.coeff_eq_zero (M.isDivisorial O) out
    have eq : M.trace (pullback k' K' X) O = -M.trace (pullback k' K' (poleDivisor k y)) O :=
      off _ zero
    rw [eq, pullback_poleDivisor]
    exact neg_mem (M.hyperplaneDivisor_mem_integralOff _) O out
  -- The big class `X + m ψ` is at most zero where `ψ` vanishes, so the tower is generically large.
  have sum_big : (X + m • ψ).IsBig := big.mono (sub_le_self _ (nsmul_nonneg poleDivisor_nonneg _))
  have support (v) (zero : ψ v = 0) : (X + m • ψ) v ≤ 0 := by
    simpa [zero, off v zero] using poleDivisor_nonneg v
  have large := levels.isGenericallyLarge (sum_big.pullback image) fun _ ↦ support _
  obtain ⟨g, hg, ne⟩ := levels.adjoint_nonvanishing image large bounded' big' integral
  -- It is a combination of sections over `k`, so these are not all zero.
  have descends : g ∈ Submodule.span k' (algebraMap K K' '' logCanonicalSections z Δ _ X) :=
    logCanonicalSections_subset_span hz ext (has_pole ⊤ fun _ _ ↦ trivial) hg
  simpa [Submodule.span_eq_bot] using (Submodule.ne_bot_iff _).2 ⟨g, descends, ne⟩


