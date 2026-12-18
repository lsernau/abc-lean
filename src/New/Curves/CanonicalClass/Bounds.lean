import New.Curves.CanonicalClass.Main

/-!
# The bounds of arithmetic Bogomolov–Miyaoka–Yau type, free of frames

Let `C` be a curve of genus `g ≥ 2` over a number field `F`, with a stable model over `𝓞 E` for a
finite extension `E`. Let `dⱼ` be the Arakelov degree of `det Γ(ωʲ)` (`hodgeDegree`) and `δ` the sum
of `m log N 𝔓` over the geometric nodes of thickness `m` (`nodeSum`), here divided by `[E : F]`.
This file rewrites `detDegree_sub_le_and_nodeSum_le` as a bound for `d₂ - d₁` and
`(g - 1) δ / (2 g + 1)`, first with the weights `τ_l` of the primes (`reductionWeight`) and an
explicit constant (`max_le_weighted`), then in terms of the primes of bad reduction alone
(`exists_max_le_of_isGoodOutside`). `Theorems.BogomolovMiyaokaYau` reads both.
-/

open CategoryTheory AlgebraicGeometry NodalModel NumberField IsDedekindDomain Module Size
open SmoothCurve (IsBaseChange)
open Real (log)

namespace CanonicalClass

variable {E : Type} [Field E] [NumberField E] {C' : SmoothCurve E} {𝒳 : Scheme.{0}}
  {f : 𝒳 ⟶ Spec (.of (𝓞 E))} {i : C'.X ⟶ 𝒳}

/-- On a nodal model and for `m > 0`, every frame computes the Arakelov degree of `det Γ(ω ^ m)`. -/
theorem hodgeDegree_eq (model : IsModel C' f i) {m n : ℕ} (hm : 0 < m)
    {ξ : Fin n → GlobalSections C' f i m} {s t} (frame : IsFrame C' f i m ξ s t) :
    hodgeDegree C' f i m = detDegree C' 2 ξ s t := by
  -- One pseudo-basis computes the degrees for all frames.
  obtain ⟨B⟩ := model.nonempty_pseudoBasis frame.coordinate frame.rank
  refine IsGreatest.csSup_eq ⟨⟨n, ξ, s, t, frame, rfl⟩, ?_⟩
  rintro _ ⟨n', ξ', s', t', frame', rfl⟩
  obtain rfl : n' = n := frame'.rank.symm.trans frame.rank
  rw [detDegree_eq model frame frame.coordinate B hm two_pos,
    detDegree_eq model frame' frame.coordinate B hm two_pos]

/-- Let `C` have genus `g ≥ 2`, let `g + [F : ℚ] ≤ s`, and let `f` be a stable model of the base
change of `C` to `E`. Then `d₂ - d₁` and `(g - 1) δ / (2 g + 1)`, divided by `[E : F]`, are at most
`(1 + 1 / s) ((2 g - 2) log |D_F| + ∑ τ_l log N l) + ack 6 (s + 2)`. -/
theorem max_le_weighted {F : Type} [Field F] [NumberField F] [Algebra F E] {C : SmoothCurve F}
    (hg : 2 ≤ C.genus) {p : C'.X ⟶ C.X} (base : IsBaseChange p) (stable : IsStable C' f i) {s : ℕ}
    (hs : C.genus + finrank ℚ F ≤ s) :
    max ((hodgeDegree C' f i 2 - hodgeDegree C' f i 1) / finrank F E)
        ((C.genus - 1) / (2 * C.genus + 1) * (nodeSum f / finrank F E)) ≤
      (1 + 1 / s) * ((2 * C.genus - 2) * log |(discr F : ℝ)| +
        ∑ᶠ l, reductionWeight C l * l.logNorm) + ack 6 (s + 2) := by
  -- Choose frames, and multiply the bound for degrees divided by `[E : ℚ]` by `d = [F : ℚ] ≤ s`.
  obtain ⟨t, ht, -⟩ := Curve.IsFunctionField.exists_isSeparating (k := E) (K := C'.field)
  obtain ⟨_, ξ₁, s₁, frame₁⟩ := stable.1.exists_isFrame (m := 1) ht
  obtain ⟨_, ξ₂, s₂, frame₂⟩ := stable.1.exists_isFrame (m := 2) ht
  have bound := detDegree_sub_le_and_nodeSum_le hg stable base frame₁ frame₂ hs
  rw [← hodgeDegree_eq stable.1 one_pos frame₁, ← hodgeDegree_eq stable.1 two_pos frame₂] at bound
  have constant_le : 𝒮 (𝒮 (s + 6430) + 0) ≤ ack 6 (s + 2) :=
    Growth.ack_ack_add_le_ack_succ (by omega)
  have d_pos : (0 : ℝ) < finrank ℚ F := mod_cast finrank_pos
  have s_pos : (0 : ℝ) < s := mod_cast by omega
  have d_le : (finrank ℚ F : ℝ) / s ≤ 1 := (div_le_one s_pos).2 (mod_cast by omega)
  have div_eq (a : ℝ) : a / finrank F E = finrank ℚ F * (a / finrank ℚ E) := by
    rw [← finrank_mul_finrank ℚ F E, Nat.cast_mul, mul_div_assoc', mul_div_mul_left _ _ d_pos.ne']
  calc _ = finrank ℚ F *
        max (hodgeDegree C' f i 2 / finrank ℚ E - hodgeDegree C' f i 1 / finrank ℚ E)
          ((C.genus - 1) / (2 * C.genus + 1) * (nodeSum f / finrank ℚ E)) := by
        rw [mul_max_of_nonneg _ _ d_pos.le, div_eq, div_eq, sub_div, mul_left_comm]
    _ ≤ finrank ℚ F * (kappaBound C + (kappaBound C + 𝒮 (𝒮 (s + 6430))) / s) := by gcongr
    _ = (1 + 1 / s) * ((2 * C.genus - 2) * log |(discr F : ℝ)| +
          ∑ᶠ l, reductionWeight C l * l.logNorm) + finrank ℚ F / s * 𝒮 (𝒮 (s + 6430)) := by
        rw [kappaBound, log_rootDiscr, primeAverage]
        field
    _ ≤ _ := by
        grw [d_le, one_mul]
        exact add_le_add_right (Nat.cast_le.2 constant_le) _

/-- For `g ≥ 2`, `d` and `ε > 0` there is a constant `A` as follows. Let `C` be a curve of genus `g`
over a number field `F` of degree at most `d`, with good reduction outside `S`. On a stable model
over `𝓞 E`, `d₂ - d₁` and `(g - 1) δ / (2 g + 1)`, divided by `[E : F]`, are at most
`(2 g - 2 + ε) (log |D_F| + ∑_{l ∈ S} log N l) + A`. -/
theorem exists_max_le_of_isGoodOutside {g : ℕ} (hg : 2 ≤ g) (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (C : SmoothCurve F) (S : Finset (HeightOneSpectrum (𝓞 F))) (C' : SmoothCurve E)
      (p : C'.X ⟶ C.X) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C'.X ⟶ 𝒳),
      finrank ℚ F ≤ d → C.genus = g → C.IsGoodOutside S → IsBaseChange p → IsStable C' f i →
      max ((hodgeDegree C' f i 2 - hodgeDegree C' f i 1) / finrank F E)
          ((g - 1) / (2 * g + 1) * (nodeSum f / finrank F E)) ≤
        (2 * g - 2 + ε) * (log |(discr F : ℝ)| + ∑ l ∈ S, l.logNorm) + A := by
  -- Take `s` large. The weights vanish outside `S` and are at most `2 g - 2`.
  obtain ⟨n, hn⟩ := exists_nat_ge ((2 * g - 2) / ε)
  refine ⟨ack 6 (g + d + n + 2), ?_⟩
  rintro F E _ _ _ _ _ C S C' p 𝒳 f i degree_le rfl good base stable
  set s := C.genus + d + n
  have s_pos : (0 : ℝ) < s := mod_cast by omega
  have share : (2 * C.genus - 2) / s ≤ ε :=
    (div_le_comm₀ s_pos hε).2 (hn.trans (mod_cast by omega))
  have sum_le : ∑ᶠ l, reductionWeight C l * l.logNorm ≤ (2 * C.genus - 2) * ∑ l ∈ S, l.logNorm := by
    rw [finsum_eq_sum_of_support_subset (s := S) _ (Function.support_subset_iff'.2 fun l hl ↦ by
      simp [reductionWeight_eq_zero hg (good l hl)]), Finset.mul_sum]
    gcongr with l
    · exact l.logNorm_pos.le
    · exact reductionWeight_le_two_mul_genus_sub_two hg l
  have nonneg : 0 ≤ log |(discr F : ℝ)| + ∑ l ∈ S, l.logNorm :=
    add_nonneg (log_abs_discr_nonneg F) (Finset.sum_nonneg fun l _ ↦ l.logNorm_pos.le)
  grw [max_le_weighted hg base stable (s := s) (by omega), sum_le, ← share]
  exact le_of_eq (by ring)

end CanonicalClass
