import New.Vojta.Foliation.SecondFundamentalForm

/-!
# Exterior derivatives of logarithmic one-forms

This file bounds the exterior derivative of a logarithmic one-form on its kernel at every place of
a number field `k`; `Foliation.Darboux` uses the bound to lower the rank of a foliation (step 10 of
the overview). The point `t ∈ k ^ U` is *generic*: it has no polynomial relation of small degree and
height. *Small algebraic* numbers are roots of small polynomials over `t`; they imitate algebraic
functions and have derivatives along tangent vectors `u ∈ k ^ U`. Heights are bounded by multiples
of a large real `J`; "few" means at most a term `𝓈 n` of a rapidly growing sequence, negligible
against `J` (`Foliation.GenericPoint`). For numbers `f`, the seminorm `‖u‖_f` (`dlogNorm`) is
the maximum norm at `w` of the vector `df (u) / f`, except that at a prime `π` its unit ball also
holds `ord f / π`, a simple pole with residues the valuations of `f`.

Main result (`exists_abs_dWedge_le`): for few forms `θ = ∑ γ a · dlog (f a)` with very few terms (at
most `𝓈.dim n`) and small algebraic `γ`, `f` there are a few more numbers `g` and a loss
`δ ≥ 0` of average a small fraction of `J`, with `|dθ (u, u')|_w ≤ exp (δ w) ‖u‖_(f, g) ‖u'‖_(f, g)`
on `ker θ` wherever all `|γ a|_w ≤ 1`.

Idea: if `f a = π ^ e a · unit`, then `θ = η dlog π + regular` with the *residue* `η = ∑ γ a · e a`,
and `dθ = η dlog η ∧ dlog π + regular`. Put `η` among the `g`. Then `dlog η` is regular up to a
multiple of `dlog π`, which drops out of the wedge, and `η dlog π` is regular on `ker θ`
(`abs_dWedge_le`). Valuations `|e a| ≤ R` give few residues; at a prime with a larger valuation,
`-log |π|` is below `∑ |log |f a|| / R`, so a pole costs little (`exists_pole_direction`).
-/

open NumberField Set LogTangent Module Submodule Matrix Real
open AdelicNorm (supNorm)

namespace Foliation

variable {k : Type} [Field k] [NumberField k] {U ι κ : Type} [Fintype ι] [Fintype κ]

/-- **At each place the poles have one direction, with small entries.** Given numbers `f l`, a place
`w`, a real `μ ≥ 0` and an integer `R > 0`, there is an integer vector `e` with `|e l| ≤ R` for each
`l` with `|log |f l|_w| ≤ μ`, such that every vector `ξ` differs from a multiple of `e` by entries
of size at most `exp (μ / R)` times the norm of `ξ`. The norm is the maximum norm modulo simple
poles along `ord f` (`logTangentNorm`). Without the bound `R` the vector `e = ord f` would serve,
with no loss. -/
theorem exists_pole_direction (f : ι → k) (w : Place k) {μ : ℝ} (hμ : 0 ≤ μ) {R : ℕ} (hR : 0 < R) :
    ∃ e : ι → ℤ, (∀ l, |log (w.abs (f l))| ≤ μ → (e l).natAbs ≤ R) ∧
      ∀ ξ, ∃ c, ∀ l, w.abs (ξ l - c * e l) ≤ exp (μ / R) * logTangentNorm f w ξ := by
  obtain step_le | lt := le_or_gt w.valueGroupStep (μ / R)
  · -- If `-log |π| ≤ μ / R`, the loss pays for a simple pole in each coordinate.
    refine ⟨0, by simp, fun ξ ↦ ⟨0, fun l ↦ ?_⟩⟩
    grw [zero_mul, sub_zero, abs_le_exp_valueGroupStep_mul_logTangentNorm (x := f), step_le]
  · -- Otherwise the valuations are small.
    rw [div_lt_iff₀' (mod_cast hR)] at lt
    refine ⟨(w.ord <| f ·), fun l le ↦ (Place.natAbs_ord_lt_of_abs_log_lt (le.trans_lt lt)).le,
      fun ξ ↦ ?_⟩
    obtain ⟨c, -, le⟩ := logTangentNorm_le_iff.1 (le_refl (logTangentNorm f w ξ))
    exact ⟨c, fun l ↦ by grw [le, ← one_le_exp (by positivity), one_mul]⟩

namespace DegreeHeightScale.GenericPoint

variable [Fintype U] {Λ : DegreeHeightScale k} {P : Λ.GenericPoint U}
  {𝓈 : GrowthScale} {n : ℕ} {f : ι → k}

/-! ### Heights of equations -/

/-- **A subspace of height at most `0` has equations of height `O(J)`.** Let `f` be at most `𝓈 n`
small algebraic numbers of complexity (count of operations) `𝓈 n` and height at most `𝓈 n · J`
(`IsSmallAlgebraicFamily`). Let the subspace `M` of `k ^ ι` be spanned by vectors of complexity
`𝓈 (n + 8)`, a bound within the range `P.room` where `t` counts as generic, and have height at most
`0` (Arakelov degree at least `0`) for the norm `logTangentNorm f`. Then the coefficients of
the linear equation of `M` given by a column `l` of an echelon basis (`EchelonBasis.equation`) have
number, complexity and height over `J` at most `𝓈 (n + 13)`. `Foliation.Darboux` applies
`exists_abs_dWedge_le` to these equations. -/
theorem IsSmallAlgebraicFamily.equation (hf : P.IsSmallAlgebraicFamily (𝓈 n) f)
    (hA : 𝓈 (n + 8) ≤ P.room) {M : Submodule k (ι → k)}
    (hM : M.IsSpannedBy (P.IsSmallAlgebraic (𝓈 (n + 8))))
    (volume : (logTangentNorm f).height M ≤ 0) (E : M.EchelonBasis) (l : ι) :
    P.IsSmallAlgebraicFamily (𝓈 (n + 13)) (E.equation l) := by
  -- The Plücker coordinates of `M` have height `O(J)`, as the numbers `f` have.
  have J_pos := Λ.J_pos
  have count := hf.card_le
  have height : (supNorm k ι).height M ≤ 𝓈 (n + 8) * Λ.J :=
    calc _ ≤ Fintype.card ι * (2 * ∑ l, absLogHeight₁ (f l) + Fintype.card ι * 1) := by
          linarith [height_supNorm_le (x := f) M]
      _ ≤ Fintype.card ι * (2 * 𝓈 n ^ 2 + Fintype.card ι) * Λ.J := by
          grw [𝓈.sum_le_size_mul_of_card_le count (by positivity) hf.height_le, Λ.one_le_J]
          exact le_of_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by small) J_pos.le
  -- So have the entries of the basis. The coefficients are `1` and such entries, up to sign.
  have entries : P.IsSmallAlgebraicFamily (𝓈 (n + 10)) (Function.uncurry E.row) :=
    isSmallAlgebraicFamily_echelonBasis (by small) hA hM height E
  exact entries.of_mem_smallPolyValues (by small [M.finrank_le_card.trans count]) fun
    | none => Size.one_mem_smallPolyValues
    | some b => show -Function.uncurry E.row (b, l) ∈ _ by small

/-! ### Exterior derivatives -/

/-- **The poles of `dθ` cancel on the kernel of `θ`**, at one place `w`. Let
`θ = ∑ γ a · dlog (f (j a))` be a one-form with `#κ` terms, where `j` selects some of the numbers
`f l`, and let `dθ = ∑ dγ a ∧ dlog (f (j a))` be its exterior derivative (`dWedge`). Then for
`u, u'` in the kernel of `θ` we have `|dθ (u, u')|_w ≤ exp (2 μ / R) ‖u‖_f ‖u'‖_f`, times
`exp (4 #κ)` at an infinite place (`w.arch` is `1` there and `0` at primes). The seminorm `‖·‖_f`
(`dlogNorm`) allows a simple pole, so a single term of `dθ (u, u')` may have a pole.
The hypotheses: `μ ≥ 0` bounds the `|log |f (j a)|_w|`; the coefficients `γ a` are small algebraic
with `|γ a|_w ≤ 1`; each possible residue `∑ γ a · e a` of `θ`, with integers `|e a| ≤ R`, is one of
the `f l` (`among`), so that `‖·‖_f` bounds its logarithmic derivative. The numbers `#κ`, `R` and
the complexity of `γ` are at most `P.room`, the range in which the rules of calculus hold at `t`. -/
theorem abs_dWedge_le (card : Fintype.card κ ≤ P.room) {γ : κ → k}
    (sized : P.IsSmallAlgebraic P.room γ) {R : ℕ} (hR : R ∈ Icc 1 P.room)
    (among : ∀ e : κ → ℤ, (∀ a, (e a).natAbs ≤ R) → γ ⬝ᵥ (e ·) ∈ range f) {w : Place k}
    (hγ : ∀ a, w.abs (γ a) ≤ 1) {j : κ → ι} {μ : ℝ} (hμ : 0 ≤ μ)
    (log_le : ∀ a, |log (w.abs (f (j a)))| ≤ μ)
    {u u' : U → k} (hu : γ ⬝ᵥ P.dlog (f ∘ j) u = 0) (hu' : γ ⬝ᵥ P.dlog (f ∘ j) u' = 0) :
    w.abs (P.dWedge γ (P.dlog (f ∘ j)) u u') ≤
      exp (2 * (μ / R) + (Fintype.card κ * 4 : ℕ) * w.arch) *
        P.dlogNorm f w u * P.dlogNorm f w u' := by
  -- Write `dlog f (u) = c u • e + x u` with `x u` regular, that is, at most `ρ u`. The residue
  -- `γ · e` is some `f l`. Then `dθ` is a combination of products of regular terms.
  classical
  let ρ (u) := exp (μ / R) * P.dlogNorm f w u
  obtain ⟨e, e_le, pole⟩ := exists_pole_direction f w hμ hR.1
  choose c regular using fun u ↦ pole (P.dlog f u)
  let x (u l) := P.dlog f u l - c u * e l
  have x_le (u l) : w.abs (x u l) ≤ ρ u := regular u l
  replace e_le (a) : (e (j a)).natAbs ≤ R := e_le _ (log_le a)
  obtain ⟨l, eq⟩ : ∃ l, f l = γ ⬝ᵥ (e <| j ·) := among _ e_le
  have residue (u) : P.deriv u ∘ γ ⬝ᵥ (e <| j ·) = f l * P.dlog f u l := by
    rw [mul_dlog, eq, deriv_dotProduct_intCast card sized fun a ↦ (e_le a).trans hR.2]
  -- The poles cancel, by the equations `θ u = θ u' = 0` and that for the derivative of the residue.
  let y (u) := P.deriv u ∘ γ - x u l • γ
  have cancel : P.dWedge γ (P.dlog (f ∘ j)) u u' = y u ⬝ᵥ x u' ∘ j - y u' ⬝ᵥ x u ∘ j := by
    have part (u) : x u ∘ j = P.dlog (f ∘ j) u - c u • fun a ↦ (e (j a) : k) := rfl
    simp only [dWedge_apply, y, part, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, hu, hu', residue, ← eq]
    simp only [x, smul_eq_mul]
    ring
  -- Each `γ a` is the residue for a unit vector, and is integral at `w`. So its derivative is
  -- regular, and so is `y`.
  have derivative_le (u a) : w.abs (P.deriv u (γ a)) ≤ ρ u := by
    obtain ⟨l, eq⟩ : γ a ∈ range f := by
      simpa [dotProduct, Pi.single_apply] using among (Pi.single a 1) (by grind)
    calc _ = w.abs (f l * P.dlog f u l) := by rw [mul_dlog, eq]
      _ ≤ P.dlogNorm f w u := abs_mul_le_logTangentNorm (eq ▸ hγ a)
      _ ≤ ρ u := le_mul_of_one_le_left (by positivity) (one_le_exp (by positivity))
  have y_le (u a) : w.abs (y u a) ≤ 2 ^ w.arch * ρ u := by
    show w.abs (P.deriv u (γ a) - x u l * γ a) ≤ _
    exact w.abs.sub_le_two_pow_arch_mul (derivative_le u a) (by grw [map_mul, hγ, x_le, mul_one])
  -- So each half of `dθ` is a sum of `#κ` products of regular numbers.
  have half_le (u u') :
      w.abs (y u ⬝ᵥ x u' ∘ j) ≤ Fintype.card κ ^ w.arch * (2 ^ w.arch * (ρ u * ρ u')) :=
    w.abs.sum_le_card_pow_arch_mul (by positivity) fun a _ ↦ by
      grw [map_mul, Function.comp, x_le, y_le, mul_assoc]
  calc _ ≤ 2 ^ w.arch * (Fintype.card κ ^ w.arch * (2 ^ w.arch * (ρ u * ρ u'))) := by
        rw [cancel]
        exact w.abs.sub_le_two_pow_arch_mul (half_le u u') (by grw [half_le, mul_comm (ρ u)])
    _ = (Fintype.card κ * (2 * 2) : ℕ) ^ w.arch * (ρ u * ρ u') := by
        simp only [Nat.cast_mul, mul_pow]
        ring
    _ ≤ exp ((Fintype.card κ * 4 : ℕ) * w.arch) * (ρ u * ρ u') := by grw [w.natCast_pow_arch_le]
    _ = _ := by
        simp only [ρ, two_mul, exp_add]
        ring

/-- **Integral forms have integral derivatives, up to a small loss.** Let `γ i` be at most `𝓈 n`
vectors of coefficients, indexed by a set `κ` of at most `𝓈.dim n` terms. There are numbers `g`
and a function `δ ≥ 0` on the places, of finite support and average at most `J / 𝓈 n`, as
follows. For each `i`, each choice `j` of members of `f` and each place `w` with
all `|γ i a|_w ≤ 1`, the form `θ = ∑ γ i a · dlog (f (j a))` has
`|dθ (u, u')|_w ≤ exp (δ w) ‖u‖_(f, g) ‖u'‖_(f, g)` on its kernel, in the seminorm `dlogNorm` of the
joint family `(f, g)`.
The number, the complexity (count of operations over `t`) and the heights divided by `J` are bounded
by `𝓈 n` for `f` and each `γ i`, and by `𝓈 (n + 13)` for `g` (`IsSmallAlgebraicFamily`);
`hA` puts these bounds within the range `P.room` where `t` counts as generic. The number of terms
has the far smaller bound `𝓈.dim` because it is an exponent in the number of the `g`. -/
theorem exists_abs_dWedge_le (hf : P.IsSmallAlgebraicFamily (𝓈 n) f) (hA : 𝓈 (n + 15) ≤ P.room)
    {σ : Type} [Fintype σ] (few : Fintype.card σ ≤ 𝓈 n) (terms : Fintype.card κ ≤ 𝓈.dim n)
    {γ : σ → κ → k} (hγ : ∀ i, P.IsSmallAlgebraicFamily (𝓈 n) (γ i)) :
    ∃ (τ : Type) (_ : Fintype τ) (g : τ → k) (δ : Place k → ℝ),
      P.IsSmallAlgebraicFamily (𝓈 (n + 13)) g ∧ IsEffectiveOfDegreeLE (Λ.J / 𝓈 n) δ ∧
      ∀ (w : Place k) (i : σ), (∀ a, w.abs (γ i a) ≤ 1) →
      ∀ {j : κ → ι} {u u' : U → k},
        γ i ⬝ᵥ P.dlog (f ∘ j) u = 0 → γ i ⬝ᵥ P.dlog (f ∘ j) u' = 0 →
        w.abs (P.dWedge (γ i) (P.dlog (f ∘ j)) u u') ≤
          exp (δ w) * P.dlogNorm (Sum.elim f g) w u * P.dlogNorm (Sum.elim f g) w u' := by
  -- Take for `g` the residues `γ i · e`, for the integer vectors `e` with entries at most `R`. They
  -- are few, and polynomials in the coefficients.
  classical
  let R := 𝓈 (n + 5)
  let Coefficient := Finset.Icc (-R : ℤ) R
  have coefficient_le (c : Coefficient) : c.1.natAbs ≤ 𝓈 (n + 5) := by grind [Finset.mem_Icc.1 c.2]
  have interval : Coefficient.card ≤ 𝓈 (n + 7) :=
    le_trans (b := 2 * 𝓈 (n + 5) + 1) (by grind [Int.card_Icc]) (by small)
  let g (i) (e : κ → Coefficient) := γ i ⬝ᵥ fun a ↦ (e a : ℤ)
  have residues (i) : P.IsSmallAlgebraicFamily (𝓈 (n + 11)) (g i) :=
    (hγ i).mono.of_mem_smallPolyValues (by small) fun e ↦ by
      unfold g dotProduct
      small
  have among (i) (e : κ → ℤ) (he : ∀ a, (e a).natAbs ≤ R) :
      γ i ⬝ᵥ (e ·) ∈ range (Sum.elim f (Sigma.uncurry g)) :=
    ⟨.inr ⟨i, fun a ↦ ⟨e a, by grind⟩⟩, rfl⟩
  -- The loss is a small share of the local height, which covers the primes where some
  -- `|ord (f l)|` exceeds `R`, and the number of terms at infinity.
  let δ (w : Place k) := 2 * (torusLocalHeight f w / R) + (Fintype.card κ * 4 : ℕ) * w.arch
  have share : IsEffectiveOfDegreeLE (2 * 𝓈 n ^ 2 * (Λ.J / R)) fun w ↦ torusLocalHeight f w / R :=
    isEffectiveOfDegreeLE_torusLocalHeight_div hf.card_le Λ.J_pos.le hf.height_le
  have sum_le : 2 * (2 * 𝓈 n ^ 2) * (Λ.J / R) + (Fintype.card κ * 4 : ℕ) ≤ Λ.J / 𝓈 n :=
    mul_J_div_add_le hA (mod_cast by small) (by small)
  have cost : IsEffectiveOfDegreeLE (Λ.J / 𝓈 n) δ :=
    ((share.const_mul zero_le_two).add (isEffectiveOfDegreeLE_arch.const_mul (by positivity))).mono
      (by linarith)
  have hR : R ∈ Icc 1 P.room := ⟨𝓈.one_le _, (𝓈.mono (by omega)).trans hA⟩
  refine ⟨_, _, _, δ, .sigma residues (by small), cost, fun w i integral j u u' ↦ ?_⟩
  -- With the residues among the numbers, the poles of `dθ` cancel.
  have log_le (a) : |log (w.abs (f (j a)))| ≤ torusLocalHeight f w := abs_log_le_torusLocalHeight ..
  exact abs_dWedge_le (le_trans (by small) hA) (hγ i).isSmallAlgebraic.mono hR (among i) integral
    (j := .inl ∘ j) (torusLocalHeight_nonneg f w) log_le

end DegreeHeightScale.GenericPoint

end Foliation
