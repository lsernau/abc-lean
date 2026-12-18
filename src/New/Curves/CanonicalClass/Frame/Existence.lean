import Lib.Curve.PlaneModel.Basic
import Lib.Elimination.Arithmetic.Height
import Lib.Elimination.Root.PrimitiveElement
import Lib.Field.Adjoin
import Lib.Field.PointSpecialization
import Lib.Height.Discriminant
import Lib.Elimination.Specialization.GenericUpTo
import New.Curves.CanonicalClass.Frame.Defs
import New.Vojta.Derivations.Main

/-!
# Existence of small velocity families

This is the main file of `Frame`. It constructs, for algebraic numbers `b i`, the substitute for the
derivative `db/dt` of the branch values that the bound for `ω²` needs, from the arithmetic
derivations theorem. A *small velocity family* with the bound `Λ`
(`Frame.Defs`) is a Galois equivariant family of vectors `u a` whose *slopes*
`(u a i - u a j) / (b i - b j)` are at most `exp Λ` at the complex places and have simple poles of
rank one at primes. Let `V` (`relationTangentSpace`) be the Zariski tangent space at `b` to the
integer equations of `b` of bounded size.

Main result (`exists_isSmallVelocityFamily`): bound `[ℚ(b) : ℚ]` and the number of `b i`, and let
`ε > 0`. There is `A` such that, for each `H ≥ A` above the heights of the `b i`, the space `V`
for the size `A` lies in the span of such a family of height at most `A H` with `Λ = ε H`. The use
(`NumberField.KappaBound`): let functions `b'`, `u'` in `ℂ(t)^alg` satisfy the same small equations
as `b`, `u`. Differentiating the equations of `b'` puts `db'/dt` in the space `V'` at `b'`, which
lies in the span of the `u' a`; so the geometric bound applies. There `H` is linear in the main
term, so `Λ` is a small error.
-/

open MvPolynomial NumberField IsDedekindDomain Module Real Size Growth Vojta Curve LogTangent
  IntermediateField

namespace CanonicalClass

variable {E k σ τ : Type} [Field E] [NumberField E] [Field k] [Fintype σ] {s : ℕ}

/-! ### From short log tangent vectors to small velocity families

Sizes of equations are terms `𝒮 s` of the scale `𝒮`, and a *root of size* `g` over a set has an
equation of size `g` over it (glossary in `Cover.Defs`). For algebraic numbers `x l` with small
equations over `n` of them, `Vojta.exists_arithmeticDerivations` gives `n` equivariant vectors `U a`
that imitate derivatives of the `x l`; the `U a l / x l` have at most simple poles. Their entries at
the `n` numbers span a space that contains the tangent space `V`. Here the `n` numbers are the
`b i`, so the index `a` runs through the index set of `b`, and the `x l` are the `b i` and the
`b i - b j` (`pointsAndDifferences`). The theorem is applied to `E = ℚ(b)` over `ℚ`: so poles are
measured by `p`, and the `U a` are equivariant for all embeddings of `E`. -/

omit [Fintype σ] in
/-- The points and their differences are roots of polynomials of size `𝒮 (s + 10)` over the
points. -/
theorem pointsAndDifferences_mem_smallPolyRoots {b : σ → k} :
    ∀ l, pointsAndDifferences b l ∈ smallPolyRoots (𝒮 (s + 10)) (Set.range b)
  | .inl i => mem_smallPolyRoots_of_mem ⟨i, rfl⟩
  | .inr q =>
    sub_mem_smallPolyRoots (mem_smallPolyRoots_of_mem ⟨q.1, rfl⟩)
      (mem_smallPolyRoots_of_mem ⟨q.2, rfl⟩)

/-- **The slopes at a prime.** Let `x` be the tuple of the points `b i` and their differences, and
`U a` the same tuple for the vector `u a`. The quotients `ξ a l = U a l / x l` imitate logarithmic
derivatives; those at the differences are the slopes `(u a i - u a j) / (b i - b j)`. At a prime
above `p` with uniformiser `π` the hypothesis `short` (`IsShortOver`) gives three bounds, one for
each field of `HasRankOnePole`.
* `|ξ a l| ≤ p`, so the slopes have at most a simple pole.
* `|ξ a l - r a * c l| ≤ 1` for some `r a`, `c l`, so up to integers their matrix has rank one.
* `|ξ a l - ρ a * ord (x l)| ≤ |π / p|` for some `ρ a`, so the slopes of two pairs at the same
  distance differ by less than `p`. -/
theorem hasRankOnePole_of_isShortOver {b : σ → E} {u : τ → σ → E} {Λ : ℝ}
    (short : IsShortOver ℚ (fun _ ↦ Λ) (pointsAndDifferences b) fun a ↦ pointsAndDifferences (u a))
    (𝔭 : HeightOneSpectrum (𝓞 E)) :
    HasRankOnePole (Place.finite 𝔭).abs 𝔭.p b u := by
  -- A simple pole over `ℚ` has size `p`.
  set w := Place.finite 𝔭
  have simple : exp (w.under ℚ).valueGroupStep = 𝔭.p := by
    rw [Place.valueGroupStep_under_rat, exp_log (mod_cast 𝔭.prime_p.pos)]
  -- The slopes are, by definition, the quotients `ξ a (.inr q)` at the differences.
  let ξ (a) := pointsAndDifferences (u a) / pointsAndDifferences b
  refine ⟨fun a q ↦ ?slope_le, ⟨le_rfl, fun B one_le le a a' q q' ↦ ?rank_one⟩,
    fun a q q' equidistant ↦ ?slope_sub_lt⟩
  case slope_le =>
    calc w.abs (ξ a (.inr q)) ≤ exp (w.under ℚ).valueGroupStep := by
          simpa [w, ξ] using short.abs_div_le w a (.inr q)
      _ = 𝔭.p := simple
  case rank_one =>
    -- A pole of rank one counts once in each minor of size two.
    have minor : w.abs (Matrix.of fun i j ↦ ξ (![a, a'] i) (.inr (![q, q'] j))).det ≤ B :=
      short.abs_det_le 𝔭 _ _ one_le fun _ _ ↦ le ..
    rw [exp_zero, one_mul]
    rwa [Matrix.det_fin_two] at minor
  case slope_sub_lt =>
    -- For differences of equal size the poles along `ord` cancel: a factor `|π|` is gained.
    calc w.abs (ξ a (.inr q) - ξ a (.inr q')) ≤ logTangentNorm (pointsAndDifferences b) w (ξ a) :=
          abs_sub_le_logTangentNorm equidistant
      _ ≤ exp ((w.under ℚ).valueGroupStep - w.valueGroupStep) := by
        simpa [w] using short.logTangentNorm_le w a
      _ < 𝔭.p := by simpa [← simple] using Place.valueGroupStep_finite_pos 𝔭

/-- Let the log tangent vectors `U a` at `x` be short over `ℚ` (`IsShortOver`), with the quotients
`U a / x` at most `exp Λ` at infinity and `Λ ≥ 0`. Then these quotients have height at most
`2 h(x l) + log |D_E| / [E : ℚ] + Λ`. The discriminant comes from the ramified primes. -/
theorem absLogHeight₁_div_le_of_isShortOver {ι : Type} [Fintype ι] {x : ι → E} {U : τ → ι → E}
    {Λ : ℝ} (short : IsShortOver ℚ (fun _ ↦ Λ) x U) (hΛ : 0 ≤ Λ) (a : τ) (l : ι) :
    absLogHeight₁ (U a l / x l) ≤ 2 * absLogHeight₁ (x l) + (log (rootDiscr E) + Λ) := by
  -- Average the local bounds, with Dedekind's bound for the ramification.
  obtain ⟨finite_ram, ram_nonneg, ram_le⟩ := isEffectiveOfDegreeLE_valueGroupStep_under_sub E ℚ
  grw [absLogHeight₁_le_placeAverage (fun w ↦ by positivity [ram_nonneg w])
    (short.abs_div_le_exp_abs_log · a l), placeAverage_add, placeAverage_add,
    placeAverage_abs_log_abs, ram_le, placeAverage_arch_mul, log_rootDiscr_rat, sub_zero]

/-! ### Existence -/

/-- Let the `b i` and `u a i` lie in a number field `E`, with the bounds `short` at its places as in
`hasRankOnePole_of_isShortOver`. Then in each extension `k` of `E` the slopes
`(u a i - u a j) / (b i - b j)` are at most `exp Λ` at infinity and have simple poles of rank one at
primes. With Galois equivariance, these are the fields of `IsSmallVelocityFamily`. -/
theorem isSmallVelocityFamily_of_isShortOver [Algebra E k] {b : σ → E} {u : τ → σ → E} {Λ : ℝ}
    (short : IsShortOver ℚ (fun _ ↦ Λ) (pointsAndDifferences b) fun a ↦ pointsAndDifferences (u a))
    (equivariant : ∀ (γ : k →+* k) i j, γ (algebraMap E k (b i)) = algebraMap E k (b j) →
      ∀ a, γ (algebraMap E k (u a i)) = algebraMap E k (u a j)) :
    IsSmallVelocityFamily Λ (algebraMap E k ∘ b) (algebraMap E k ∘ u ·) := by
  -- The slopes lie in `E`, so restrict each place of `k` to `E`.
  have slope_eq (a q) : slope (algebraMap E k ∘ b) (algebraMap E k ∘ u a) q =
      algebraMap E k (slope b (u a) q) := by simp [Curve.slope]
  refine ⟨equivariant, fun φ a q ↦ ?infinite, fun hv ↦ ?finite⟩
  case infinite =>
    let w : Place E := .infinite (.mk (φ.comp (algebraMap E k)))
    calc ‖φ (slope _ _ q)‖ = w.abs (slope b (u a) q) := by simp [w, slope_eq]
      _ ≤ exp ((w.under ℚ).valueGroupStep + w.arch * Λ) := short.abs_div_le w a (.inr q)
      _ = exp Λ := by simp [w]
  case finite =>
    obtain ⟨𝔭, rfl, below⟩ := hv.exists_liesOver E
    obtain ⟨slope_le, rank_one, slope_sub_lt⟩ := hasRankOnePole_of_isShortOver short 𝔭
    -- Each of the three bounds is the same bound at the prime `𝔭` below.
    constructor <;> simpa only [rankOneErrors, slope_eq, Function.comp_apply, ← map_mul,
      ← map_sub, below.apply]

/-- **Existence of small velocity families.** Let `𝒮 s` bound the number of algebraic numbers `b i`
and the degree `[ℚ(b) : ℚ]`, and put `A = 𝒮 (s + 40)`, and let `H ≥ A` bound their
heights. There are Galois equivariant vectors `u a` of height at most `A H` whose slopes
`(u a i - u a j) / (b i - b j)` are at most `exp (H / 𝒮 s)` at infinity and have simple poles of
rank one at primes (`IsSmallVelocityFamily`). Their span contains the vectors tangent at `b` to all
its integer equations of size `A`. Raising `s` makes the share `ε = 1 / 𝒮 s` small and `A` large.
The numerals are not sharp. -/
theorem exists_isSmallVelocityFamily [CharZero k] [Algebra.IsAlgebraic ℚ k] {b : σ → k}
    (card : Fintype.card σ ≤ 𝒮 s) (degree_le : finrank ℚ (adjoin ℚ (Set.range b)) ≤ 𝒮 s)
    {H : ℝ} (large : 𝒮 (s + 40) ≤ H) (low : ∀ i, absLogHeight₁ (b i) ≤ H) : ∃ u : σ → σ → k,
    relationTangentSpace (𝒮 (s + 40)) b ≤ .span k (Set.range u) ∧
      IsSmallVelocityFamily (H / 𝒮 s) b u ∧ ∀ a i, absLogHeight₁ (u a i) ≤ 𝒮 (s + 40) * H := by
  -- Work in `E = ℚ(b)`. Generators of small degree and height bound its discriminant.
  set E := adjoin ℚ (Set.range b)
  let b' (i) : E := ⟨b i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  have top : adjoin ℚ (Set.range b') = ⊤ := adjoin_range_coord_eq_top ℚ b
  have one_le : 1 ≤ H := (𝒮.one_le_cast _).trans large
  have nonneg : 0 ≤ H := zero_le_one.trans one_le
  have low' (i) : absLogHeight₁ (b' i) ≤ H := (absLogHeight₁_coe E _).ge.trans (low i)
  have discr_le : log (rootDiscr E) ≤ 8 * finrank ℚ E ^ 4 * H := calc
    _ ≤ 4 * finrank ℚ E ^ 4 * (H + H) := by
      grw [log_rootDiscr_le_log_abs_discr,
        log_abs_discr_le_of_generators_height_le top nonneg (Set.forall_mem_range.2 low')]
      gcongr
    _ = _ := by ring
  -- Take arithmetic derivations of the points and differences, which are roots of size
  -- `B = 𝒮 (s + 20)` over `b`. The constant of that theorem lies twenty levels higher.
  let B := 𝒮 (s + 20)
  have dim_le : Fintype.card σ + finrank ℚ E ≤ 𝒮 (s + 20) := by small
  have card_le : Fintype.card (σ ⊕ σ × σ) ≤ 𝒮 (s + 20) := by small
  have constant_le : inequalityConstant B B ≤ 𝒮 (s + 40) := inequalityConstant_le_size
  have error_le : 𝒮 (s + 40) * degreeDiscrError ℚ (𝒮 (s + 40)) ≤ H := by
    simpa [degreeDiscrError_rat] using large
  let x := pointsAndDifferences b'
  obtain ⟨U, spans : relationTangentSpace _ b' ≤ .span E (Set.range fun a ↦ U a ∘ .inl),
      tangent : ∀ a, U a ∈ relationTangentSpace B x,
      short : IsShortOver ℚ (fun _ ↦ H / (B + B) ^ 2) x U, equivariant⟩ :=
    exists_arithmeticDerivations ℚ (x := x) (e := .inl) pointsAndDifferences_mem_smallPolyRoots
      dim_le (le_add_right card_le) constant_le low' error_le
  -- By the chain rule the derivations move each difference by the difference of the velocities.
  let u (a) := U a ∘ .inl
  have chain_rule (a) : U a = pointsAndDifferences (u a) :=
    eq_pointsAndDifferences (s := s + 18) (tangent a)
  have le_sq : (𝒮 s : ℝ) ≤ (B + B) ^ 2 :=
    mod_cast (𝒮.mono le_self_add).trans (le_self_add.trans (Nat.le_self_pow two_ne_zero _))
  replace short : IsShortOver ℚ (fun _ ↦ H / 𝒮 s) x fun a ↦ pointsAndDifferences (u a) := by
    simpa only [← chain_rule] using
      short.mono fun _ ↦ div_le_div_of_nonneg_left nonneg (𝒮.cast_pos s) le_sq
  -- The vectors `u a` have all properties over `E`. Pass to `k`.
  refine ⟨(algebraMap E k ∘ u ·), ?spans,
    isSmallVelocityFamily_of_isShortOver short fun γ i j eq a ↦ ?equivariant, fun a i ↦ ?height⟩
  case spans =>
    rw [Set.range_comp' (algebraMap E k ∘ ·) u, ← Submodule.piBaseChange_span]
    exact (relationTangentSpace_algebraMap (y := b')).trans_le (Submodule.piBaseChange_mono spans)
  case equivariant =>
    -- Compare the inclusion of `E` in `k` with its composition with `γ`.
    exact equivariant (γ.toRatAlgHom.comp E.val) E.val a (.inl i) (.inl j) eq
  case height =>
    have zero : b' i = 0 → u a i = 0 := apply_eq_zero_of_eq_zero (tangent a) (𝒮.one_le _) (.inl i)
    calc absLogHeight₁ (algebraMap E k (u a i))
      _ = absLogHeight₁ (b' i * (u a i / b' i)) := by simp [mul_div_cancel_of_imp' zero]
      _ ≤ absLogHeight₁ (b' i) + (2 * absLogHeight₁ (b' i) + (log (rootDiscr E) + H / 𝒮 s)) :=
        (absLogHeight₁_mul_le ..).trans <| add_le_add_right
          (absLogHeight₁_div_le_of_isShortOver short (by positivity) a (.inl i)) _
      _ ≤ (4 + 8 * finrank ℚ E ^ 4) * H := by
        linarith [discr_le, low' i, div_le_self nonneg (𝒮.one_le_cast s)]
      _ ≤ 𝒮 (s + 40) * H := mul_le_mul_of_nonneg_right (by small) nonneg

end CanonicalClass
