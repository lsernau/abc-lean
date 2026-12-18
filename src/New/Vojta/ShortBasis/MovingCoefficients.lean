import Lib.Elimination.Polynomial.Support
import Lib.Growth.Exponential
import Lib.NumberField.House.BallSize
import New.Vojta.Foliation.GenericPoint
import New.Vojta.TangentLifting.Main

/-!
# Moving the coefficients of a variety of low height

This file is the last ingredient of the short basis theorem (Span, step 10 of the overview);
`ShortBasis.Main` has the theorem and the plan of the folder, this file the glossary. Let `x` be a
point of large height over a number field `k`. Write `T_g(x)` for the tangent space of its integer
relations of size `g`, so `T_E(x) ≤ T_g(x)` for `E ≥ g`. It has to be shown that each form of very
negative height on `T_g(x) / x` vanishes on `T_E(x) / x`.

Sizes and heights are those of a ladder `Λ` (`DegreeHeightScale`) with the unit of height `J`. Let
`g` be the size of a level `i` far below the top but large against the number of the `x l`,
`E = 2 ^ D` for the size `D` of the top, and let `g J` bound the heights of the `x l`. Let `θ` have
height below `-J / g` and vanish along the variety `Z` through `x` whose equations may involve
constants; the foliations show the vanishing if the height is far lower still.
Main result (`logTangentSpace_le_ker_of_isShortForm`): then
`θ (u / x) = 0` for `u ∈ T_E(x)`. Let the coefficients `c` of the equations vary, so that `Z` is a
fibre of a family over `ℚ`. Tangent vectors at `c` are spanned by constant ones, and such a vector
lifts at each place `w` to some `v` at `x` with norm at most `exp (μ w)`, `μ` of mean at most
`J / g` (`exists_forall_lift_logTangentNorm_le`). Two lifts differ by a vector tangent to the fibre,
so `θ` has one value `a` at all of them. Now `log |a|_w ≤ μ w + log ‖θ‖_w`, of negative mean, so
`a = 0` by the product formula. Example: let `x = (t, c t)` have no relation of size `g`, and let
`Z` be the line `Y = c X`. The fibre gives `u / x = (1, 1)`, so `θ ξ = a (ξ₂ - ξ₁)`. The velocity
`c′ = c` has the lifts `v / x = (λ, λ + 1)`, and `(0, 1)` has norm at most `1` at all places. So
`|a|_w ≤ ‖θ‖_w`, and `θ = 0`.

## Glossary

* *size `g`* (`PolySizeLE`): degree at most `g` and `ℓ¹`-norm at most `2 ^ g`; a *relation* of `x`
  is a polynomial that vanishes at `x`, with integer coefficients unless constants are named.
* `T_g(x)` (`relationTangentSpace g x`): the vectors along which all relations of size `g` have
  derivative zero. In `T_g(x; C)` (`relationTangentSpace g x C`) the relations may involve constants
  from `C ⊆ k`, which do not move.
* *growth scale* (`GrowthScale`): bounds `σ.dim s ≤ σ s` for numbers of variables and for sizes,
  such as `2 ^ (s + 1)` and `2 ^ 2 ^ (s + 1) ^ 2`, with `σ (s + 1) ≥ σ s ^ σ.dim s`; an algebraic
  operation costs a bounded number of *levels* `s`. Also `σ.exp 2 s = 2 ^ σ s`. The ladder uses the
  scale `slowest`, with `slowest i = 2 ^ 2 ^ (i ^ 2 + i)`; in `ShortBasis.Main`, `𝓈` is a second
  scale.
* *constants* of level `i` (`Λ.constants i`): the elements of `k` of absolute logarithmic height at
  most `Λ.heightThreshold i`, far below `J`; the relations of size `g` over them define `Z`. Small
  algebraic expressions in them are constants of level `i + 1`
  (`mem_constants_of_mem_smallPolyRoots`).
* *norm* (`logTangentNorm x`): at each place, the maximum norm of `u / x`; at a prime `π`, multiples
  of the vector `ord x / π` by integers of the completion count as integral.
* *mean*: over the places, weighted as in the product formula; `IsEffectiveOfDegreeLE K μ` says that
  `μ ≥ 0` has finite support and mean at most `K`.
* *short*, of length `ℓ` (`IsShort x ℓ u`): the norm is at most `1` at all primes and at most
  `exp ℓ` at all infinite places; `ℓ` may be negative.
* *height* of a form, at most `ℓ` (`IsFormOfHeightLE`): its log operator norms have mean at most
  `ℓ`. For a nonzero form this mean is minus the Arakelov degree of the line it spans in the dual,
  and may be negative; a form of very negative height is a quotient line of very negative degree.
* *error term* (`degreeDiscrError k B`): `(1 + log d) ^ B + log |D| / d`, for the degree `d` and the
  discriminant `D` of `k`.
-/

open MvPolynomial NumberField Real LogTangent Size Set Foliation DegreeHeightScale
open GrowthScale (slowest)

namespace Vojta

variable {k ι γ : Type} [Field k] [NumberField k] [Fintype ι] [Fintype γ] {x : ι → k}

omit [NumberField k] in
/-- Few equations, hence few coefficients `c`, cut out a tangent space. Let `x` have at most
`σ.dim s` coordinates. There are at most `σ (s + 5)` numbers `c`, values at the constants `C` of
integer polynomials of size `σ s`, such that a vector tangent to the relations of `x` of size
`σ (s + 10)` over `c` is tangent to those of size `σ s` over `C`. -/
theorem exists_relationTangentSpace_range_le {σ : GrowthScale} {s : ℕ}
    (card : Fintype.card ι ≤ σ.dim s) (C : Set k) : ∃ (γ : Type) (_ : Fintype γ) (c : γ → k),
    Fintype.card γ ≤ σ (s + 5) ∧ (∀ j, c j ∈ smallPolyValues (σ s) C) ∧
      relationTangentSpace (σ (s + 10)) x (range c) ≤ relationTangentSpace (σ s) x C := by
  -- Few relations `ρ` cut out the tangent space. Let `c` list their coefficients.
  classical
  obtain ⟨ρ, small, -, cuts⟩ :=
    exists_tangentSpace_le (R := smallPolysOver (σ s) C ι) zero_mem_smallPolyValues x
  let γ := Σ l, (ρ l).support
  let c (j : γ) : k := (ρ j.1).coeff j.2
  have degree (l) : (ρ l).totalDegree ≤ σ s := totalDegree_le_of_mem_smallPolysOver (small l)
  have card_γ : Fintype.card γ ≤ σ (s + 5) := by
    have few (l) : (ρ l).support.card ≤ σ (s + 2) :=
      card_support_le_of_totalDegree_le card (degree l)
    rw [Fintype.card_sigma]
    small
  have over_c (l) : ρ l ∈ smallPolysOver (σ (s + 10)) (range c) ι :=
    mem_smallPolysOver_of_totalDegree_le (degree l)
      (fun m hm ↦ mem_smallPolyValues_self le_rfl ⟨⟨l, m, hm⟩, rfl⟩) (by small)
  exact ⟨γ, _, c, card_γ, fun j ↦ coeff_mem_smallPolyValues (small j.1) _,
    fun u hu ↦ cuts (forall_mem_range.2 fun l ↦ hu _ (over_c l))⟩

variable {Λ : DegreeHeightScale k} {i : ℕ}

/-- **Logarithmic derivatives along a constant vector have low height.** Let `c` and `q` be tuples
of at most `b = slowest r` constants of level `i`, that is, numbers of height at most
`Λ.heightThreshold i`. Let `S` be at most `b` polynomials of size `b` (degree at most `b`, `ℓ¹`-norm
at most `2 ^ b`), with the values `s` at `c` and the derivatives `s′` along `q`. Then the point
`s′ / s` has height at most `Λ.heightThreshold (i + 2)`. By `le_top` each of these thresholds
exceeds the one before by a factor far above `2 ^ b`. -/
theorem affineLogHeight_derivAlong_div_le {r : ℕ} (le_top : i + r + 20 ≤ Λ.top) {c q : γ → k}
    (card_γ : Fintype.card γ ≤ slowest r) (hc : ∀ j, c j ∈ Λ.constants i)
    (hq : ∀ j, q j ∈ Λ.constants i) {S : Finset (MvPolynomial γ ℤ)} (card_S : S.card ≤ slowest r)
    (size : ∀ P ∈ S, PolySizeLE (slowest r) P) :
    affineAbsLogHeight (fun P : S ↦ derivAlong c q P.1 / aeval c P.1) ≤
      Λ.heightThreshold (i + 2) := by
  -- The logarithmic derivatives `ξ` along `q` are quotients of polynomials in constants, so
  -- constants of the next level.
  let ξ (P : S) := derivAlong c q P.1 / aeval c P.1
  have constant (P : S) : ξ P ∈ Λ.constants (i + 1) := by
    have subset : range c ⊆ Λ.constants i := range_subset_iff.2 hc
    have slope (j) : aeval c (pderiv j P.1) ∈ smallPolyValues (slowest (r + 1)) (range c) :=
      ((size P P.2).pderiv j).aeval_mem c
    have velocity : derivAlong c q P.1 ∈ smallPolyValues (slowest (r + 5)) (Λ.constants i) := by
      rw [derivAlong_apply]
      small
    have quotient : ξ P ∈ smallPolyRoots (slowest (r + 16)) (Λ.constants i) :=
      div_mem_smallPolyRoots (by small) (by small [(size P P.2).aeval_mem c])
    exact mem_constants_of_mem_smallPolyRoots quotient le_top
  have nonneg : 0 ≤ Λ.heightThreshold (i + 1) := zero_le_one.trans one_le_heightThreshold
  calc affineAbsLogHeight ξ
    _ ≤ slowest.exp 2 r * Λ.heightThreshold (i + 1) :=
        affineAbsLogHeight_le_mul (show _ ≤ 2 ^ _ by small) constant nonneg
    _ ≤ Λ.heightThreshold (i + 2) := mul_heightThreshold_le_succ (by omega)

/-! From here on `x` has `n` coordinates of height at most `slowest i * J`, where `slowest i` is the
size of the equations of level `i` (see the glossary). We need `i ≥ 33 n + 20`, as the tangent
lifting theorem raises the level by `33` for each coordinate and is to end below `2 i`. The bound
`Λ.top` for all levels is at least `5 i`, so the numbers called constants have heights far below
`J`. -/

variable (card : 33 * Fintype.card ι + 20 ≤ i) (le_top : 5 * i ≤ Λ.top)
  (height_le : ∀ l, absLogHeight₁ (x l) ≤ slowest i * Λ.J)
include card le_top height_le

/-- **A constant tangent vector at constants has lifts of small norm.** Write `T_g(y)` for the
vectors tangent at `y` to the hypersurfaces with integer equations of size `g`, and `σ` for
`slowest`. Let `c` be at most `σ (i + 5)` constants, and let the entries of `q ∈ T_{σ (2 i)}(c)` be
constants too, all of level `i + 1`. Then at each place `w` some `(q, v)` lies in
`T_{σ (i + 10)}(c, x)` and `v / x` has norm at most `exp (μ w)`, where `μ ≥ 0` has average at most
`J / σ i` over the places. -/
theorem exists_forall_lift_logTangentNorm_le {c q : γ → k}
    (card_γ : Fintype.card γ ≤ slowest (i + 5)) (hc : ∀ j, c j ∈ Λ.constants (i + 1))
    (hq : ∀ j, q j ∈ Λ.constants (i + 1)) (keeps : q ∈ relationTangentSpace (slowest (2 * i)) c) :
    ∃ μ, IsEffectiveOfDegreeLE (Λ.J / slowest i) μ ∧
      ∀ w, ∃ v ∈ relationTangentSpace (slowest (i + 10)) (Sum.elim c x), v ∘ .inl = q ∧
        logTangentNorm x w (v ∘ .inr / x) ≤ exp (μ w) := by
  -- The tangent lifting theorem bounds a lift of `q` by the logarithmic derivatives of a few
  -- polynomials in `c`. First, all coordinates of `(c, x)` have height at most `slowest i * J`.
  have J_pos := Λ.J_pos
  have c_le (j) : absLogHeight₁ (c j) ≤ slowest i * Λ.J := by
    grw [← slowest.one_le_cast, one_mul]
    exact (hc j).trans Λ.heightThreshold_le_J
  have le_mul (a) : absLogHeight₁ (Sum.elim c x a) ≤ slowest (i + 6) * Λ.J := by
    grw [← slowest.mono le_self_add]
    exact a.rec c_le height_le
  -- The lifting theorem gives polynomials `S` of size `b` in `c` that control lifts to `x`, up to a
  -- factor `exp (m w)`. The loss is a share `ε` of `J` and the number `2 ^ b`.
  let ε := Λ.J / slowest (i + 9)
  let b := slowest (2 * i)
  obtain ⟨S, m, m_cost : IsEffectiveOfDegreeLE (ε + 2 ^ b) m,
      controls : LiftsTangentVectors (slowest (i + 10)) b m (Sum.elim c x) .inl S⟩ :=
    exists_liftsTangentVectors_of_height_le (s := i + 6) _ (by small) one_le_J le_mul le_rfl
      (slowest.mono (show _ ≤ 2 * i by omega))
  -- Their logarithmic derivatives `ξ` along `q` have local heights `μ` of mean at most `η`.
  let ξ (P : S) := derivAlong c q P.1 / aeval c P.1
  let η := Λ.heightThreshold (i + 3)
  obtain ⟨μ, μ_cost, abs_le : ∀ w P, w.abs (ξ P) ≤ exp (μ w)⟩ :=
    exists_isEffectiveOfDegreeLE_abs_le ξ
  replace μ_cost : IsEffectiveOfDegreeLE η μ := μ_cost.mono <|
    affineLogHeight_derivAlong_div_le (by omega) (by small) hc hq controls.card_le controls.small
  -- The means of `m` and `μ` add up to at most `3 ε`, as `2 ^ b ≤ η ≤ ε`.
  have le_η := calc (2 ^ b : ℝ)
    _ ≤ slowest.exp 2 (2 * i) * Λ.heightThreshold (i + 2) :=
        mod_cast le_mul_of_one_le_right (Nat.cast_nonneg _) one_le_heightThreshold
    _ ≤ η := mul_heightThreshold_le_succ (by omega)
  have η_le : η ≤ ε := J_div_le (by small)
  have budget := calc ε + 2 ^ b + η
    _ ≤ 3 * ε := by linarith
    _ ≤ Λ.J / slowest i := mul_J_div_le (by small)
  refine ⟨m + μ, (m_cost.add μ_cost).mono budget, fun w ↦ ?_⟩
  -- At `w` lift `q` to a vector `v`, and forget the coordinates `c`.
  obtain ⟨v, tangent, above, norm_le : _ ≤ exp (m w) * exp (μ w)⟩ :=
    controls.exists_logTangentNorm_le_mul keeps (m_cost.nonneg w)
      (logTangentNorm_le_of_forall_le (abs_le w))
  refine ⟨v, tangent, above, ?_⟩
  calc _ ≤ logTangentNorm (Sum.elim c x) w (v / Sum.elim c x) := logTangentNorm_comp_le .inr
    _ ≤ _ := norm_le.trans_eq (exp_add ..).symm

/-- **A form of very negative height that vanishes on a fibre vanishes on the family.** Write
`T_g(x)` for the vectors tangent at `x` to the hypersurfaces with integer equations of size `g`, and
take `g = slowest i`. Let a linear form `θ` have very negative height on `T_g(x) / x`: its log
operator norms have average at most `-ℓ < -J / g` (`short`). Let it vanish along the subvariety
whose equations of size `g` may involve the constants of level `i` (`kills`). Then it vanishes on
`T_E(x) / x` for `E = 2 ^ slowest Λ.top`. -/
theorem logTangentSpace_le_ker_of_isShortForm {ℓ : ℝ} (hℓ : Λ.J / slowest i < ℓ) {θ}
    (short : (logTangentNorm x).IsFormOfHeightLE (logTangentSpace (slowest i) x) (-ℓ) θ)
    (kills : logTangentSpace (slowest i) x (Λ.constants i) ≤ θ.ker) :
    logTangentSpace (2 ^ slowest Λ.top) x ≤ θ.ker := by
  -- The coefficients `c` of the equations of the fibre are constants.
  obtain ⟨γ, _, c, card_γ, values, cuts⟩ :=
    exists_relationTangentSpace_range_le (σ := slowest) (s := i) (x := x) (by small) (Λ.constants i)
  have hc (j) : c j ∈ Λ.constants (i + 1) :=
    mem_constants_of_mem_smallPolyRoots (mem_smallPolyRoots_of_mem_smallPolyValues (values j))
      (by omega)
  set K := relationTangentSpace (slowest (i + 10)) (Sum.elim c x)
  -- Let `ψ` send `(q, v)` to `v / x`. It maps `K` into the space `U` on which the form is short.
  -- Two vectors of `K` with the same `q` differ by one along the fibre, where `θ` vanishes.
  let ψ : (γ ⊕ ι → k) →ₗ[k] ι → k := .mulLeft k x⁻¹ ∘ₗ .funLeft k k .inr
  set U := logTangentSpace (slowest i) x
  have mem_U {z} (mem : z ∈ K) : ψ z ∈ U :=
    logTangentSpace_anti (by small) le_rfl ⟨_, comp_mem_relationTangentSpace mem .inr, rfl⟩
  have differ {z z'} (mem : z ∈ K) (mem' : z' ∈ K) (eq : z ∘ .inl = z' ∘ .inl) :
      ψ (z - z') ∈ U ⊓ θ.ker :=
    have along : (z - z') ∘ .inr ∈ relationTangentSpace (slowest (i + 10)) x (range c) :=
      comp_mem_relationTangentSpace_of_comp_eq_zero (sub_mem mem mem') (sub_eq_zero.2 eq :) .inr
    ⟨mem_U (sub_mem mem mem'), kills ⟨_, cuts along, rfl⟩⟩
  -- Let `L` be the space of the `q` with a lift at which the form vanishes. It contains each
  -- constant tangent vector `q` at `c`.
  let L := (K ⊓ (θ ∘ₗ ψ).ker).map (.funLeft k k .inl)
  let T := relationTangentSpace (slowest (2 * i)) c
  have zero (q) (keeps : q ∈ T) (hq : ∀ j, q j ∈ Λ.constants (i + 1)) : q ∈ L := by
    -- There is a small lift `z w` at each place `w`. Fix one of them, `z₀`.
    obtain ⟨μ, cost, lifts⟩ :=
      exists_forall_lift_logTangentNorm_le card le_top height_le card_γ hc hq keeps
    choose z mem above norm_le using lifts
    let z₀ := z (.infinite (Classical.arbitrary _))
    -- It differs from the others by vectors along the fibre, so `ψ z₀` is near the kernel of `θ`.
    have near : (logTangentNorm x).MeanLogDistLE (U ⊓ θ.ker) (Λ.J / slowest i) (ψ z₀) := by
      refine ⟨μ, cost.hasFiniteSupport, cost.placeAverage_le, fun w ↦
        ⟨ψ (z w - z₀), differ (mem w) (mem _) ((above w).trans (above _).symm), ?_⟩⟩
      simpa [div_eq_inv_mul] using! norm_le w
    -- By the product formula it lies in the kernel.
    have killed : θ (ψ z₀) = 0 := by
      by_contra ne
      have nonneg : 0 ≤ -ℓ + Λ.J / slowest i := short.add_nonneg near (mem_U (mem _)) ne
      linarith
    exact ⟨z₀, ⟨mem _, killed⟩, above _⟩
  -- The space `T` is spanned by vectors with small polynomial entries, which are constants.
  have base : T ≤ L := by
    refine (isSpannedBy_relationTangentSpace (by small)).trans
      (Submodule.span_le.2 fun q ⟨keeps, q_small⟩ ↦ zero q keeps fun j ↦ ?_)
    have value : q j ∈ smallPolyValues (slowest (2 * i + 5)) (Λ.constants i) :=
      mem_smallPolyValues_trans (by simpa using q_small j) (show range c ⊆ _ by small)
    exact mem_constants_of_mem_smallPolyRoots
      (mem_smallPolyRoots_of_mem_smallPolyValues value) (by omega)
  -- A vector `u ∈ T_E(x)` extends to a tangent vector `z` at `(c, x)`. Here the number of variables
  -- is a size, so a dimension on the exponential scale.
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨z, keeps : z ∈ relationTangentSpace (2 ^ slowest (2 * i + 1)) (Sum.elim c x),
      rfl : z ∘ .inr = u⟩ :=
    relationTangentSpace_comp_le_map_funLeft (σ := slowest.exp 2) (y := Sum.elim c x) (e := .inr)
      (show _ ≤ slowest (2 * i + 1) by small) ((slowest.exp 2).mono (by omega)) hu
  have mem_K : z ∈ K := relationTangentSpace_anti (by small) le_rfl keeps
  have mem_T : z ∘ .inl ∈ T :=
    relationTangentSpace_anti (by small) le_rfl (comp_mem_relationTangentSpace keeps .inl)
  -- It differs by a vector along the fibre from a lift `z'` at which the form vanishes.
  obtain ⟨z', ⟨mem, killed : θ (ψ z') = 0⟩, eq : z' ∘ .inl = z ∘ .inl⟩ := base mem_T
  calc θ (ψ z) = θ (ψ (z - z')) := by simp [killed]
    _ = 0 := (differ mem_K mem eq.symm).2

end Vojta

