import New.GeneralType.BigPairs.LogTensorBound

/-!
# Boundary primes and relative heights

This file has two tools for the height bounds of generic points over a number field `F` of degree
`d`; the words are those of `BigPairs.LogTensorBound`. These bounds have the form `h ≪ N + η`, where
`N = ∑ log N𝔭 / d` over the primes where the point meets the boundary `Δ`, and
`η = (1 + log d) ^ b + log |D_F| / d` for a bounded `b`.

For a boundary cut out by forms `B j`, a point `y` meets it at the primes whose valuation rings lie
in `commonZeroValuations y B e`. If the quotients `yᵢ ^ deg (B j) / B j` have bounded level and
some form does not vanish at `y`, these primes satisfy the hypothesis `MeetsBoundaryOnlyAt` of the
bounds (`IsGenericAtLevel.meetsBoundaryOnlyAt_commonZeroValuations`).
`finrank_mul_le_of_le_degreeDiscrError` converts `h ≪ N + η` into
`d h ≤ a · d N + a' (1 + log |D_F|)`, where only `a'` depends on `d`. This is the shape of
`RelativeHeightLE` in `New.GeneralType.Heights.General`.
-/

open Set Size NumberField IsDedekindDomain MvPolynomial

namespace FunctionField.AffineModel.IsGenericAtLevel

/-! ### The boundary primes -/

variable {k K F ν ρ : Type} [Field k] [Field K] [Algebra k K] [Field F] [Algebra k F] [Finite ν]
  {B : ρ → MvPolynomial ν k} {e : ρ → ℕ} {𝔠 : Finset k} {X : AffineModel k K ν 𝔠}
  {σ : GrowthScale} {s t : ℕ} {z : Specialization K F}

-- Standing hypotheses: the coordinates `f` have level `s`, and so have the quotients `f ^ n / g`,
-- where `g` is the value of one of the forms `B j` and `n` its degree (`small`; they are zero if
-- `g = 0`).
variable (tame : X.IsGenericAtLevel σ s t z) (hom : IsAlgHomOn k z z.domain)
  (small : ∀ i j, X.x i ^ e j / aeval X.x (B j) ∈ X.smallFunctions σ s)
include tame hom small

/-- **Where a point is off the boundary, the small functions with integral values have poles along
it.** Let the quotients in `small` have level `s`, let `z` be generic up to level `t ≥ s + 100`, and
`V` a valuation ring of its field of values at which `z` does not reduce into the common zeros of
the forms `B j` (`off`). Then no ring centred on these zeros contains all functions of level `s`
whose values are in `V`. For example, let the one form be `t` on the line with coordinates
`(1 : t)`. If `z t` is not in the maximal ideal of `V`, then `1 / t` has its value in `V`, and a
pole at `t = 0`. -/
theorem hasPolesAlong_commonZeroValuations {V : ValuationSubring F}
    (off : V ∉ commonZeroValuations (z ∘ X.x) B e) (room : s + 100 ≤ t := by omega) :
    HasPolesAlong {a ∈ X.smallFunctions σ s | z a ∈ V} (commonZeroValuations X.x B e) := by
  -- Suppose that such a ring `O` contains these functions. For each form it has `|g| < |f| ^ n` for
  -- some coordinate `f`. We show the same for the values at `V`, against `off`.
  refine fun O contains on ↦ off fun j ↦ ?_
  obtain ⟨i, lt : O.valuation (aeval X.x (B j)) < O.valuation (X.x i) ^ e j⟩ := on j
  have defined (i) : X.x i ∈ z.domain := tame.mem_domain (tame.x_mem i)
  set f := X.x i
  set g := aeval X.x (B j)
  suffices V.valuation (z g) < V.valuation (z f) ^ e j from
    ⟨i, by rwa [hom.map_aeval defined] at this⟩
  by_contra! ge
  -- If `z g = 0`, then `z f ^ n = 0`, and so `f ^ n = 0` as the point is generic.
  have value_ne : z g ≠ 0 := fun zero ↦ by
    obtain ⟨root, pos⟩ : z f = 0 ∧ e j ≠ 0 := by simpa [zero] using ge
    exact tame.map_ne_zero (tame.x_mem i) (fun zero : f = 0 ↦ by simp [zero, pos] at lt) room root
  have ne : g ≠ 0 := fun zero ↦ by simp [zero] at value_ne
  -- So the small function `f ^ n / g` has its value in `V`. But it has a pole at `O`.
  have value : z (f ^ e j / g) = z f ^ e j / z g := by
    rw [eq_div_iff value_ne, ← z.map_mul (tame.mem_domain (small i j)) (hom.aeval_mem defined _),
      div_mul_cancel₀ _ ne, z.map_pow (defined i)]
  have integral : z (f ^ e j / g) ∈ V := by
    rwa [value, ← V.valuation_le_iff_div_mem value_ne, Valuation.map_pow]
  have pole : f ^ e j / g ∉ O := by
    rwa [← O.valuation_le_iff_div_mem ne, Valuation.map_pow, not_le]
  exact pole (contains ⟨small i j, integral⟩)

/-- **A point meets the common zeros of forms only at its boundary primes**, the primes modulo which
it reduces into them. These are finite in number if some form does not vanish at the point (`off`).
For the single form `y₀ y₁ (y₀ + y₁)` on the line they are the primes of the radical in the abc
conjecture. The point is generic up to level `t ≥ s + 100`, and the quotients in `small` have level
`s`. -/
theorem meetsBoundaryOnlyAt_commonZeroValuations [NumberField F]
    (off : ∃ j, aeval (z ∘ X.x) (B j) ≠ 0) (room : s + 100 ≤ t := by omega) :
    X.MeetsBoundaryOnlyAt σ s (commonZeroValuations X.x B e) z
      {v | v.valuationRing ∈ commonZeroValuations (z ∘ X.x) B e} where
  off _ off := tame.hasPolesAlong_commonZeroValuations hom small off
  finite := by
    -- A boundary prime is a pole of one of the numbers `a i`, and each has finitely many poles.
    set y := z ∘ X.x
    obtain ⟨j, ne⟩ := off
    let a (i) := y i ^ e j / aeval y (B j)
    refine (finite_iUnion (HeightOneSpectrum.Support.finite (𝓞 F) <| a ·)).subset fun v on ↦ ?_
    obtain ⟨i, lt : v.valuation F (aeval y (B j)) < v.valuation F (y i) ^ e j⟩ :=
      valuationSubring_mem_commonZeroValuations.1 on j
    suffices 1 < v.valuation F (a i) from mem_iUnion.2 ⟨i, this⟩
    rwa [map_div₀, Valuation.map_pow, one_lt_div₀ ((Valuation.pos_iff _).2 ne)]

end FunctionField.AffineModel.IsGenericAtLevel

/-! ### Relative heights -/

open Module Real in
/-- **From absolute to relative heights.** Let `F` have degree `d` and discriminant `D`, let
`H ≥ 0`, and let `h ≤ σ t (H + η)` with the error term `η = (1 + log d) ^ σ t + log |D| / d`. Here
`σ t` is a member of a sequence of bounds with `σ r ≤ σ.dim (r + 1)` for all `r` (`hσ`). Then
`d h ≤ a · d H + b (1 + log |D|)` for all `a ≥ σ t` and `b ≥ σ (t + d + 20)`. The shift by `d + 20`
pays for the factor `d · σ t · d ^ σ t`, which comes from `η ≤ d ^ σ t (1 + log |D|)`.

In the main use `d h` is the height relative to `F`, `H` is the count `N`, so that
`d H = ∑ log N(v)` over the boundary primes, and `a = G g`, `b = G (g + d)` for data of size `g`.
The conclusion is then `RelativeHeightLE G g` of `New.GeneralType.Heights.General`. -/
theorem GrowthScale.Absorbs.finrank_mul_le_of_le_degreeDiscrError {F : Type} [Field F]
    [NumberField F] {σ : GrowthScale} (hσ : σ.Absorbs id) {t a b : ℕ} {h H : ℝ} (hH : 0 ≤ H)
    (le : h ≤ σ t * (H + degreeDiscrError F (σ t))) (ha : σ t ≤ a)
    (hb : σ (t + finrank ℚ F + 20) ≤ b) :
    finrank ℚ F * h ≤ a * (finrank ℚ F * H) + b * (1 + log |(discr F : ℝ)|) := by
  set d := finrank ℚ F
  set L := 1 + log |(discr F : ℝ)|
  have L_nonneg : 0 ≤ L := by positivity [log_abs_discr_nonneg F]
  have power_le : (d * σ t * d ^ σ t : ℝ) ≤ σ (t + d + 20) := by small
  calc d * h ≤ σ t * (d * H) + d * σ t * d ^ σ t * L := by
        grw [le, degreeDiscrError_le_finrank_pow_mul]
        exact le_of_eq (by ring)
    _ ≤ _ := by grw [power_le, ha, hb]
