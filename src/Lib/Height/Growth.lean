import Lib.NumberField.Place.Degree

/-!
# A height bound from growth at all places

This file bounds the height of a complex number `z` that is dominated at every place by the `D`-th
power of the largest of `1` and the coordinates of a point `y`, which are algebraic numbers in `ℂ`.
The valuation rings of `ℂ` stand for the finite places, and the automorphisms of `ℂ` for the
infinite ones, where a further factor `exp B` with `B ≥ 0` is allowed.

Then `z` is algebraic and `h(z) ≤ D h(y) + B`, with `h` the absolute logarithmic affine height
(`NumberField.isAlgebraic_and_absLogHeight₁_le`). Indeed the local bounds form a function of the
places of this Arakelov degree (`Lib.NumberField.Place.Degree`). The bound is used in
`Lib.Modular.Galois.FewPoles`, `Lib.Padic.Place.Liouville` and `New.Corollaries.Serre`.
-/

open Real AbsoluteValue Set

/-- **Local bounds give a height bound.** Let `y` be a point of affine space with algebraic
coordinates, and let `B ≥ 0`. Suppose that `s ^ D z` lies in a valuation ring of `ℂ` whenever `s`
and all `s yⱼ` do, and that `|σ z| ≤ exp B · max (1, maxⱼ |σ yⱼ|) ^ D` for every automorphism `σ` of
`ℂ`. Then `z` is algebraic, and its absolute logarithmic height satisfies `h(z) ≤ D h(y) + B`. -/
theorem NumberField.isAlgebraic_and_absLogHeight₁_le {κ : Type} [Finite κ] {z : ℂ} {y : κ → ℂ}
    (hy : ∀ j, IsAlgebraic ℚ (y j)) {D : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (finite : ∀ (O : ValuationSubring ℂ), ∀ s ∈ O, (∀ j, s * y j ∈ O) → s ^ D * z ∈ O)
    (infinite : ∀ σ : ℂ ≃+* ℂ, ∀ l ≥ 0, (∀ j, log⁺ ‖σ (y j)‖ ≤ l) →
      ‖σ z‖ ≤ exp (D * l + B)) :
    IsAlgebraic ℚ z ∧ absLogHeight₁ z ≤ D * affineAbsLogHeight y + B := by
  -- Let `x = (1 : y)`. The function `F` of the places has degree at most `D h(y) + B`. So it is
  -- enough that it bounds the coordinates of the point `(z : 1)`.
  let x (o : Option κ) := o.elim 1 y
  have hx : ∀ o, IsAlgebraic ℚ (x o) := Option.forall.2 ⟨isAlgebraic_one, hy⟩
  let F (w : AbsoluteValue ℂ ℝ) := D * log (⨆ o, w (x o)) + B * w.arch
  have degree : arithmeticPlaces.DegreeLE F (D * affineAbsLogHeight y + B) := by
    have height := hasDegree_log_iSup fun j k ↦ ((hx j).mul (hx k).inv).isIntegral
    exact (height.upper.const_mul D).add (degreeLE_mul_arch B)
  suffices le : ∀ w, w.IsPlace → ∀ k, w (![z, 1] k) ≤ exp (F w) by
    rw [absLogHeight₁_eq_absLogHeight]
    exact ⟨by simpa using degree.isAlgebraic_div le 0 1, degree.absLogHeight_le le (by simp)⟩
  -- Let `x o` be a largest coordinate at the place `w`.
  intro w hw
  obtain ⟨o, sup_eq⟩ : ∃ o, w (x o) = ⨆ k, w (x k) := exists_eq_ciSup_of_finite
  obtain ⟨one_le, largest⟩ : 1 ≤ w (x o) ∧ ∀ k, w (y k) ≤ w (x o) := by
    simpa [Option.forall, x] using fun k ↦ (Finite.le_ciSup _ k).trans sup_eq.ge
  suffices w z ≤ exp (D * log (w (x o)) + B * w.arch) by
    simpa [Fin.forall_fin_two, F, ← sup_eq, this] using by positivity [log_nonneg one_le]
  obtain σ | padic := hw
  · -- On the countable field `K` of `z` and `y` the embedding `σ` acts as an automorphism `τ`.
    let K := Subfield.closure (insert z (range y))
    have : Countable K := Subfield.countable_closure ((countable_range y).insert z)
    obtain ⟨τ, agrees⟩ : ∃ τ : ℂ ≃+* ℂ, ∀ a : K, τ a = σ a :=
      Complex.exists_ringEquiv_apply_eq K.subtype (σ.comp K.subtype)
    have at_z : τ z = σ z := agrees ⟨z, Subfield.subset_closure (by simp)⟩
    have at_y (k) : τ (y k) = σ (y k) := agrees ⟨y k, Subfield.subset_closure (by simp)⟩
    have y_le (k) : log⁺ ‖τ (y k)‖ ≤ log (place σ (x o)) := by
      grw [at_y, posLog_eq_log_max_one (norm_nonneg _), ← max_le one_le (largest k)]
      rfl
    simpa [at_z] using infinite τ _ (log_nonneg one_le) y_le
  · -- Division by `x o` clears the poles.
    have pos : 0 < w (x o) := one_pos.trans_le one_le
    have quotient : w ((x o)⁻¹ ^ D * z) ≤ 1 :=
      finite (w.valuationSubring padic.isNonarchimedean) _ (by simp [inv_le_one₀, pos, one_le])
        (by simp [inv_mul_le_one₀, pos, largest])
    simpa [arch, padic.isNonarchimedean, exp_nat_mul, exp_log, inv_mul_le_one₀, pos] using quotient
