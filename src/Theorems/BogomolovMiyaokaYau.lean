import Definitions.Curve.Arakelov
import Definitions.NumberField.Radical
import New.Curves.CanonicalClass.Bounds

/-!
# Inequalities of arithmetic Bogomolov–Miyaoka–Yau type

Let `C` be a curve of genus `g ≥ 2` over a number field `F` of discriminant `D`, and let `𝒳` be a
stable model over `𝓞 E` of its base change `C'` to a finite extension `E`, with dualising sheaf `ω`.
Two numbers are bounded by `D` and the primes of bad reduction:
* `κ = (deg det H⁰(ω²) - deg det H⁰(ω)) / [E : F]`, a difference of Arakelov degrees for the norms
  `(∫ |φ| ^ (2 / m)) ^ (m / 2)` of `m`-fold differentials at infinity (`hodgeDegree`);
* `δ = (∑ m log N(P)) / [E : F]`, summed over the geometric nodes `x y = π ^ m` above the primes `P`
  of `E` (`nodeSum`).

For a non-isotrivial stable family over a complex curve of genus `q ≥ 1` the analogue of `κ` is the
intersection number `ω · ω`, by Riemann–Roch. The Bogomolov–Miyaoka–Yau inequality bounds it by
`(2 g - 2) (2 q - 2) + 3 δ`, and Vojta's canonical class inequality by `(2 g - 2) (2 q - 2 + s)`
for `s` singular fibres; `log |D|` is the analogue of `2 q - 2`. Over number fields `κ` is
classically `ω · ω / [E : F]` up to archimedean terms, for which no estimate is given here. Neither
number takes a default value (`Theorems.hodgeDegree_spec`, `Theorems.isThick_spec`).
-/

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Module Real NodalModel

namespace Theorems

/-- **An inequality of arithmetic Bogomolov–Miyaoka–Yau type**, of the shape proposed by Parshin
(1988). For `g ≥ 2`, `d` and `ε > 0` there is a constant `A` as follows; it is not claimed to be
linear in `d`. Let `C` be a curve of genus `g` over a number field `F` of degree at most `d`, with
good reduction outside a finite set `S` of primes, and over the local ring of `F` at each `l ∈ S` a
nodal model with at most `ν l` geometric nodes. Then
`κ ≤ (2 g - 2 + ε) log |D| + (3 + ε) ∑_{l ∈ S} ν l log N(l) + A`, where
`κ = (deg det H⁰(ω²) - deg det H⁰(ω)) / [E : F]` on a stable model over `𝓞 E`. A node counts once,
whatever its thickness; a regular model gives the classical count of double points. Arakelov's
intersection number and metric do not appear, and Parshin's inequality for them is not claimed.
That every such `C` acquires a stable model over some `E` (the stable reduction theorem) is not
proved here; `Theorems.exists_isStable` gives one example. -/
theorem bogomolov_miyaoka_yau {g : ℕ} (two_le : 2 ≤ g) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))) (ν : HeightOneSpectrum (𝓞 F) → ℕ)
      (C' : SmoothCurve E) (p : C'.X ⟶ C.X) (𝒳 : Scheme) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C'.X ⟶ 𝒳),
      finrank ℚ F ≤ d → C.genus = g → C.IsGoodOutside S →
      (∀ l ∈ S, ∃ (𝒴 : Scheme) (h : 𝒴 ⟶ Spec (.of (l.valuation F).valuationSubring))
        (j : C.X ⟶ 𝒴), IsModel C h j ∧ Nat.card (Node h (IsLocalRing.maximalIdeal _)) ≤ ν l) →
      SmoothCurve.IsBaseChange p → IsStable C' f i →
      (hodgeDegree C' f i 2 - hodgeDegree C' f i 1) / finrank F E ≤
        (2 * g - 2 + ε) * log |(discr F : ℝ)| + (3 + ε) * ∑ l ∈ S, ν l * l.logNorm + A := by
  -- Take `s` large in the weighted bound. The weights vanish outside `S` and are at most `3 ν`.
  obtain ⟨n, hn⟩ := exists_nat_ge ((2 * g + 1) / ε)
  refine ⟨ack 6 (g + d + n + 2), ?_⟩
  rintro F E _ _ _ _ _ C S ν C' p 𝒳 f i degree rfl good nodes base stable
  set s := C.genus + d + n
  have s_pos : (0 : ℝ) < s := mod_cast by omega
  have g_ge : (2 : ℝ) ≤ C.genus := mod_cast two_le
  have share : (2 * C.genus + 1) / s ≤ ε :=
    (div_le_comm₀ s_pos hε).2 (hn.trans (mod_cast by omega))
  have sum_le : ∑ᶠ l, reductionWeight C l * l.logNorm ≤ 3 * ∑ l ∈ S, ν l * l.logNorm := by
    rw [finsum_eq_sum_of_support_subset (s := S) _ (Function.support_subset_iff'.2 fun l hl ↦ by
      simp [CanonicalClass.reductionWeight_eq_zero two_le (good l hl)]), Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    obtain ⟨𝒴, h, j, model, card⟩ := nodes l hl
    have pos := l.logNorm_pos
    grw [CanonicalClass.reductionWeight_le_three_mul_card two_le model, card, mul_assoc]
  have Δ_nonneg := log_abs_discr_nonneg F
  have sum_nonneg : 0 ≤ ∑ l ∈ S, ν l * l.logNorm :=
    Finset.sum_nonneg fun l _ ↦ by positivity [l.logNorm_pos]
  have first : (2 * C.genus - 2) / s ≤ ε := le_trans (by gcongr; linarith) share
  have second : 3 / s ≤ ε := le_trans (by gcongr; linarith) share
  grw [le_of_max_le_left (CanonicalClass.max_le_weighted two_le base stable (s := s) (by omega)),
    sum_le]
  linear_combination first * log |(discr F : ℝ)| + second * ∑ l ∈ S, ν l * l.logNorm

/-- **An arithmetic canonical class inequality**, of the shape of Vojta's inequality (1988) over
function fields. For `g ≥ 2`, `d` and `ε > 0` there is a constant `A` as follows. Let `C` be a curve
of genus `g` over a number field `F` of degree at most `d`, with good reduction outside a finite set
`S` of primes. Then `κ ≤ (2 g - 2 + ε) (log |D| + ∑_{l ∈ S} log N(l)) + A`, with `κ` as in
`Theorems.bogomolov_miyaoka_yau`. The reduction at the primes of `S` need not be semistable. -/
theorem canonical_class_inequality {g : ℕ} (two_le : 2 ≤ g) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))) (C' : SmoothCurve E)
      (p : C'.X ⟶ C.X) (𝒳 : Scheme) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C'.X ⟶ 𝒳),
      finrank ℚ F ≤ d → C.genus = g → C.IsGoodOutside S →
      SmoothCurve.IsBaseChange p → IsStable C' f i →
      (hodgeDegree C' f i 2 - hodgeDegree C' f i 1) / finrank F E ≤
        (2 * g - 2 + ε) * (log |(discr F : ℝ)| + ∑ l ∈ S, l.logNorm) + A := by
  obtain ⟨A, bound⟩ := CanonicalClass.exists_max_le_of_isGoodOutside two_le d hε
  exact ⟨A, fun F E _ _ _ _ _ C S C' p 𝒳 f i degree genus good base stable ↦
    le_of_max_le_left (bound F E C S C' p 𝒳 f i degree genus good base stable)⟩

/-- **Both inequalities for `κ`, with weighted primes and an explicit constant.** Let `C` have
genus `g ≥ 2` over `F` and let `g + [F : ℚ] ≤ s`. Then
`κ ≤ (1 + 1 / s) ((2 g - 2) log |D| + ∑ τ_l log N(l)) + ack 6 (s + 2)`, with the Ackermann function
`ack`. The weight `τ_l` (`reductionWeight`) of a prime `l` of `F` is at most `2 g - 2`, at most
three times the number of geometric nodes of a nodal model at `l`, and zero at the primes of good
reduction (`Theorems.reductionWeight_le`); so the sum is finite
(`Theorems.exists_isGoodOutside`). -/
theorem bogomolov_miyaoka_yau_explicit {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] {C : SmoothCurve F} (two_le : 2 ≤ C.genus) {C' : SmoothCurve E}
    {p : C'.X ⟶ C.X} (base : SmoothCurve.IsBaseChange p) {𝒳 : Scheme} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
    {i : C'.X ⟶ 𝒳} (stable : IsStable C' f i) {s : ℕ} (le_s : C.genus + finrank ℚ F ≤ s) :
    (hodgeDegree C' f i 2 - hodgeDegree C' f i 1) / finrank F E ≤
      (1 + 1 / s) * ((2 * C.genus - 2) * log |(discr F : ℝ)| +
        ∑ᶠ l, reductionWeight C l * l.logNorm) + ack 6 (s + 2) :=
  le_of_max_le_left (CanonicalClass.max_le_weighted two_le base stable le_s)

/-- **A Szpiro inequality in genus `g ≥ 2`.** For `g ≥ 2`, `d` and `ε > 0` there is a constant `A`
as follows. Let `C` be a curve of genus `g` over a number field `F` of degree at most `d`, with good
reduction outside a finite set `S` of primes. Then the degree of the nodes of a stable model over
`𝓞 E` satisfies `δ ≤ (4 g + 2 + ε) (log |D| + ∑_{l ∈ S} log N(l)) + A`. For `g = 1` the factor would
be the `6 + ε` of Szpiro's conjecture; over function fields `4 g + 2` follows from the canonical
class inequality, Noether's formula and the slope inequality of Cornalba–Harris and Xiao. -/
theorem szpiro_higher_genus {g : ℕ} (two_le : 2 ≤ g) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))) (C' : SmoothCurve E)
      (p : C'.X ⟶ C.X) (𝒳 : Scheme) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C'.X ⟶ 𝒳),
      finrank ℚ F ≤ d → C.genus = g → C.IsGoodOutside S →
      SmoothCurve.IsBaseChange p → IsStable C' f i →
      nodeSum f / finrank F E ≤
        (4 * g + 2 + ε) * (log |(discr F : ℝ)| + ∑ l ∈ S, l.logNorm) + A := by
  -- The bound for `κ` holds for `c δ` as well, where `c = (g - 1) / (2 g + 1)`.
  have pos : (0 : ℝ) < g - 1 := sub_pos.2 (mod_cast two_le)
  have c_pos : (0 : ℝ) < (g - 1) / (2 * g + 1) := by positivity
  obtain ⟨A, bound⟩ := CanonicalClass.exists_max_le_of_isGoodOutside two_le d (mul_pos c_pos hε)
  refine ⟨(2 * g + 1) / (g - 1) * A, ?_⟩
  intro F E _ _ _ _ _ C S C' p 𝒳 f i degree genus good base stable
  have le := le_of_max_le_right (bound F E C S C' p 𝒳 f i degree genus good base stable)
  exact le_of_mul_le_mul_left (le.trans_eq (by field)) c_pos

/-- **The Szpiro inequality in genus `g ≥ 2` with weighted primes and an explicit constant.** Let
`C` have genus `g ≥ 2` over `F` and let `g + [F : ℚ] ≤ s`. Then `δ` is at most `(2 g + 1) / (g - 1)`
times the bound `(1 + 1 / s) ((2 g - 2) log |D| + ∑ τ_l log N(l)) + ack 6 (s + 2)` of
`Theorems.bogomolov_miyaoka_yau_explicit`. -/
theorem szpiro_higher_genus_explicit {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] {C : SmoothCurve F} (two_le : 2 ≤ C.genus) {C' : SmoothCurve E}
    {p : C'.X ⟶ C.X} (base : SmoothCurve.IsBaseChange p) {𝒳 : Scheme} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
    {i : C'.X ⟶ 𝒳} (stable : IsStable C' f i) {s : ℕ} (le_s : C.genus + finrank ℚ F ≤ s) :
    nodeSum f / finrank F E ≤ (2 * C.genus + 1) / (C.genus - 1) *
      ((1 + 1 / s) * ((2 * C.genus - 2) * log |(discr F : ℝ)| +
        ∑ᶠ l, reductionWeight C l * l.logNorm) + ack 6 (s + 2)) := by
  have pos : (0 : ℝ) < C.genus - 1 := sub_pos.2 (mod_cast two_le)
  grw [← le_of_max_le_right (CanonicalClass.max_le_weighted two_le base stable le_s)]
  exact le_of_eq (by field)

end Theorems
