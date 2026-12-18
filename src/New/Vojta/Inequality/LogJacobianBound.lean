import Lib.Elimination.Derivation.Jacobian
import New.Vojta.Derivations.Main
import New.Vojta.Inequality.Projective

/-!
# The log Jacobian bound

This file proves the log Jacobian bound (V, step 12 of the overview), the local estimate on which
Vojta's inequality rests: `exists_logJacobiansLE_of_not_hasSmallRelation`. Let `k₀ ⊆ F ⊆ L` be
number fields with `L / F` Galois (first read `L = F`). Fix the degree and a dimension `n`, then
`B` (with `1 / B` the
`ε` of the inequality), then a much larger size `E`. Let `x` be a point over `L` whose coordinates
are roots of integer polynomials of size `B` over `n` of them, which have height at most `J` and no
relation of size `E`. On the tangent vectors dual to these `n` coordinates every form
`dlog x₁ ∧ ⋯ ∧ dlog xₙ` is at most `exp (γ w)` at each place `w`, up to one simple pole. The average
of `γ` is at most `δ_F - δ_{k₀} + (J + error) / B`, for `δ_F` the log root discriminant of `F`. The
proof applies `Determinant` to the vectors of `exists_arithmeticDerivations`. For `k₀ = ℚ` the
discriminant has coefficient one; for `k₀ = F` it enters only through the error. Example: at
`(x, 1 - x)` the vector is `(1, -1)`, so `|1 / x|_w` and `|1 / (1 - x)|_w` are at most `exp (γ w)`,
times `|π|⁻¹` where `x` or `1 - x` is no unit. Averaging bounds the height of `(1 - x : x)` by that
of `γ` plus the log radical; this is abc.

The corollary `exists_abs_logJacobian_le` is the form for values of functions in a function field
`K / k`, used in `Scheme.Main` (with `V.K`, `g + [F : k₀]` and `n` for `K`, `a` and `B`) and for the
sharp Mordell inequality. `canonicalClassHeightLE_log_rootDiscr` is the form for projective points.
"No relation of size `E`" is `¬ HasSmallRelation E ∅`, and `IsGenericUpTo g` says that the functions
that are roots of size `g` have values. Offsets as in `σ (s + 40)`, for a fast-growing sequence `σ`
(`GrowthScale`), only mean "much larger than `σ s`".
The class `HasSmallInterpolants k₀`, through which the Witt vanishing theorem enters, holds for
every number field (`WittVanishing.Range`).
-/

open Set NumberField IsDedekindDomain Real Module Size FunctionField LogTangent

namespace Vojta

variable {k K F : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Field F] [NumberField F]
  {n : ℕ}

variable {τ : Fin n → K} {σ : GrowthScale} {s : ℕ}

variable (k₀ : Type) {L : Type} [Field k₀] [NumberField k₀] [Field L] [NumberField L] [Algebra k₀ F]
  [Algebra F L] [Algebra k₀ L] [IsScalarTower k₀ F L] [IsGalois F L]

variable (F) [WittVanishing.HasSmallInterpolants k₀] {a B E : ℕ} {J : ℝ}

/-- **The log Jacobian bound.** Let `L / F` be Galois, and let `x` have at most `B + a` coordinates,
all roots of polynomials of size `B > 0` (degree at most `B`, `ℓ¹`-norm at most `2 ^ B`) over
coordinates `x ∘ c` that have heights at most `J` and no relation of size `E`. Then there are
vectors tangent to the relations of size `B` and dual to `x ∘ c` on which each wedge of forms
`dlog (x l)` is at most `exp (γ w)` up to one simple pole (`LogJacobiansLE`), with `γ` of average at
most `δ_F - δ_{k₀} + (J + E η) / B`. So `1 / B` is the `ε` of Vojta's inequality. Here `δ` is the
log root discriminant, `η = degreeDiscrError k₀ E` is `(1 + log [k₀ : ℚ]) ^ E + δ_{k₀}`,
`a ≥ #κ + [L : k₀]`, and `E ≥ inequalityConstant a B`, three exponentials of a power of
`B + a + 2`. -/
theorem exists_logJacobiansLE_of_not_hasSmallRelation {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {x : ι → L} {c : κ → ι}
    (small : ∀ l, x l ∈ smallPolyRoots B (range (x ∘ c)))
    (dim_le : Fintype.card κ + finrank k₀ L ≤ a)
    (B_pos : 0 < B) (card_le : Fintype.card ι ≤ B + a) (hE : inequalityConstant a B ≤ E)
    (free : ¬ HasSmallRelation E ∅ (x ∘ c)) (hJ : 0 ≤ J)
    (height_le : ∀ i, absLogHeight₁ (x (c i)) ≤ J) :
    ∃ v : κ → ι → L, (∀ b, v b ∈ relationTangentSpace B x) ∧
      (∀ b i, v b (c i) = if b = i then 1 else 0) ∧
      LogJacobiansLE F x
        (log (rootDiscr F) - log (rootDiscr k₀) + (J + E * degreeDiscrError k₀ E) / B) v := by
  -- Take the vectors `u` of the arithmetic derivations for the bound `J + η` of the heights.
  set η := E * degreeDiscrError k₀ E with hη
  have one_le := one_le_degreeDiscrError k₀ E
  replace height_le (i) : absLogHeight₁ (x (c i)) ≤ J + η :=
    le_add_of_le_of_nonneg (height_le i) (by positivity)
  let ℓ := (J + η) / (B + a) ^ 2
  obtain ⟨u, spans : relationTangentSpace E (x ∘ c) ≤ .span L (range fun b ↦ u b ∘ c), tangent,
      motion : IsShortOver k₀ (fun _ ↦ ℓ) x u, equivariant⟩ :=
    exists_arithmeticDerivations k₀ small dim_le card_le hE height_le (le_add_of_nonneg_left hJ)
  -- An automorphism that fixes a coordinate fixes its derivatives.
  have fixed (φ : Gal(L/F)) (b l) : φ (x l) = x l → φ (u b l) = u b l :=
    equivariant (φ.restrictScalars k₀) (.id k₀ L) b l l
  -- The square of their number `N` counts as one more length `ℓ`.
  let N := Fintype.card κ
  have N_lt : (N + 1 : ℝ) ≤ B + a := mod_cast by omega
  have le_η : (B + a) ^ 4 ≤ η := by
    grw [hη, ← one_le, mul_one]
    exact mod_cast (pow_four_le_inequalityConstant a B).trans hE
  have square_le := calc (N ^ 2 : ℝ)
    _ ≤ (B + a) ^ 2 := by gcongr; linarith
    _ ≤ ℓ := (le_div_iff₀ (by positivity)).2 (by linarith [le_η])
  have length_le := calc ∑ _b : κ, ℓ + N ^ 2
    _ ≤ (N + 1) * ℓ := by simpa [N, add_mul] using square_le
    _ ≤ (B + a) * ℓ := by grw [N_lt]
    _ = (J + η) / (B + a) := by unfold ℓ; field
    _ ≤ (J + η) / B := by gcongr; simp
  have jacobians : LogJacobiansLE F x (log (rootDiscr F) - log (rootDiscr k₀) + (J + η) / B) u :=
    motion.logJacobiansLE F fixed length_le
  -- As `x ∘ c` has no relation, the `N` vectors `u b ∘ c` span `κ → L`. Pass to the dual basis.
  rw [relationTangentSpace_eq_top free] at spans
  have independent : LinearIndependent L fun b ↦ u b ∘ c :=
    linearIndependent_of_top_le_span_of_card_eq_finrank spans (by simp)
  exact jacobians.exists_dual tangent
    (Matrix.nonsingular_iff_det_ne_zero.1 (.of_linearIndependent_row independent))

/-- **The log Jacobian bound for functions.** Let `τ` be a transcendence basis of `K / k`, and let
`z` be evaluation at a point over `L` where `τ` has heights at most `J` and all roots of size `E`
over `τ` (of integer polynomials of degree at most `E` and `ℓ¹`-norm at most `2 ^ E`) have values.
Then for all tuples `u` from a set `Φ` of at most `B` functions the logarithmic Jacobian
`dlog u₁ ∧ ⋯ ∧ dlog uₙ / dτ` is at most `exp (γ w)` at each place `w`, up to one simple pole, for
one function `γ` of average at most `δ_F - δ_{k₀} + (J + E η) / B`. Here `δ` is the log root
discriminant, `η = degreeDiscrError k₀ E`, `a ≥ n + [L : k₀]` and `E > inequalityConstant a B`.

* The functions in `Φ` are roots over `τ` of size `σ s`. Their derivatives have the larger size
  `σ (s + 40)`, which is at most `B`.
* The pole (`LEUpToSimplePole`) adds `-log |π|_w` to the exponent, for a uniformiser `π` of `F` (`0`
  at infinity). If the values of `u` are unramified over `F`, a bound `μ ≥ 0` for the
  `|log |u i|_w|` may be added instead. -/
theorem exists_abs_logJacobian_le {z : Specialization K L} {Φ : Set K}
    (hτ : IsTranscendenceBasis k τ) (small : Φ ⊆ smallPolyRoots (σ s) (range τ))
    (dim_le : n + finrank k₀ L ≤ a)
    (card_le : Φ.ncard ≤ B) (size_le : σ (s + 40) ≤ B) (hE : inequalityConstant a B < E)
    (generic : z.IsGenericUpTo E (range τ)) (hJ : 0 ≤ J)
    (height_le : ∀ i, absLogHeight₁ (z (τ i)) ≤ J) :
    ∃ γ : Place L → ℝ, γ.HasFiniteSupport ∧
      placeAverage γ ≤
        log (rootDiscr F) - log (rootDiscr k₀) + (J + E * degreeDiscrError k₀ E) / B ∧
      ∀ u : Fin n → K, (∀ i, u i ∈ Φ) → ∀ w,
        LEUpToSimplePole F w (z ∘ u) (γ w) (z (logJacobian (partials k τ) u)) := by
  -- Apply the inequality at the point `z ∘ x` of the values of `τ` and `Φ`.
  have free : ¬ HasSmallRelation (inequalityConstant a B) ∅ (z ∘ τ) :=
    generic.not_hasSmallRelation hτ.1 hE
  have defined : z.IsGenericUpTo (σ (s + 40)) (range τ) :=
    generic.mono (by grw [size_le, ← hE, ← le_inequalityConstant]) le_rfl
  lift Φ to Finset K using (finite_smallPolyRoots (finite_range τ)).subset small
  let x : Fin n ⊕ Φ → K := Sum.elim τ (↑)
  have x_small : ∀ l, x l ∈ smallPolyRoots (σ s) (range τ)
    | .inl i => mem_smallPolyRoots_of_mem ⟨i, rfl⟩
    | .inr f => small f.2
  have root (l) : z (x l) ∈ smallPolyRoots B (range ((z ∘ x) ∘ .inl)) :=
    smallPolyRoots_mono (size_le.trans' (by small)) (range_comp z τ).ge
      (defined.val_mem_smallPolyRoots (x_small l))
  have count : Fintype.card (Fin n ⊕ Φ) ≤ B + a := by
    simp at card_le ⊢
    omega
  obtain ⟨v, tangent : ∀ b, v b ∈ relationTangentSpace B (z ∘ x),
      dual : ∀ b i, v b (.inl i) = if b = i then 1 else 0, γ, finite, average_le, det_le⟩ :=
    exists_logJacobiansLE_of_not_hasSmallRelation F k₀ root (dim_le := by simpa using dim_le)
      (B_pos := (σ.one_le _).trans size_le) count le_rfl free hJ height_le
  refine ⟨γ, finite, average_le.trans ?error_le, fun u hu ↦ ?_⟩
  case error_le =>
    -- The error term `E η` grows when `inequalityConstant a B` is raised to `E`.
    grw [mul_degreeDiscrError_mono hE.le hE.le]
  -- By the chain rule the tangent vectors `v`, dual to `τ`, are the values of the derivations
  -- `∂/∂τ`.
  have chain_rule (b l) : v b l = z (partials k τ b (x l)) :=
    calc v b l = ∑ j, v b (.inl j) * z (partials k τ j (x l)) :=
          hτ.apply_eq_sum_of_mem_relationTangentSpace (e := .inl) (S := ∅) rfl (by simpa)
            (relationTangentSpace_anti (size_le.trans' (by small)) (by simp) (tangent b))
            (by simpa using x_small l)
      _ = z (partials k τ b (x l)) := by simp [dual]
  -- So the value of the Jacobian of `u` is the determinant of the `v b` at the coordinates `u i`.
  rw [z.map_logJacobian hτ (fun i ↦ small (hu i)) defined, ← Matrix.det_transpose]
  simpa only [chain_rule] using! det_le fun i ↦ .inr ⟨u i, hu i⟩

variable {F} in
/-- **The canonical class of a projective point**: `h_K ≤ δ_F + ε h(y) + O(1)`, Vojta's inequality
with empty divisor, for a point `y` that is algebraic of bounded size over `n` of its coordinates,
`y ∘ e`, which have no relation of a much larger size. Here `δ_F` is the log root discriminant.

Precisely, let `y a = 1`, let each coordinate be a root of a polynomial of size `𝒮 s` over `y ∘ e`,
and let these have no relation of size `𝒮 r`, where `𝒮 t = ack 5 t`; the degree of `F` and the
number of coordinates are at most `𝒮 s`. For `r ≥ s + 32` the size `𝒮 r` exceeds
`inequalityConstant`. Then there are vectors dual to `y ∘ e` and tangent to the integer relations of
`y` of size `𝒮 (s + 12)`, on which the `n × n` minors of the forms `y_l dy_m - y_m dy_l` have height
at most `2 n h(y) + δ_F + (h(y) + 𝒮 r) / 𝒮 (s + 12)` (`CanonicalClassHeightLE`). -/
theorem canonicalClassHeightLE_log_rootDiscr {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {y : ι → F} {a : ι} (ha : y a = 1) {e : κ ↪ ι}
    (card_ι : Fintype.card ι ≤ 𝒮 s) (degree_le : finrank ℚ F ≤ 𝒮 s)
    (root : ∀ l, y l ∈ smallPolyRoots (𝒮 s) (range (y ∘ e)))
    {r : ℕ} (le : s + 32 ≤ r) (free : ¬ HasSmallRelation (𝒮 r) ∅ (y ∘ e)) :
    CanonicalClassHeightLE y ∅ (𝒮 (s + 12))
      (log (rootDiscr F) + (absLogHeight y + 𝒮 r) / 𝒮 (s + 12)) e := by
  -- Apply the inequality over `ℚ` at the point `q` of all ratios, among them the `y l = y l / y a`,
  -- with all bounds equal to `B`.
  let q (p : ι × ι) := y p.2 / y p.1
  rw [show y ∘ e = q ∘ (a, e ·) from funext (by simp [q, ha])] at root free
  let B := 𝒮 (s + 12)
  have constant_le : inequalityConstant B B ≤ 𝒮 r := inequalityConstant_le_size
  have dim_le : Fintype.card κ + finrank ℚ F ≤ B := by
    small [(Fintype.card_le_of_embedding e).trans card_ι]
  have ratio_root (p) : q p ∈ smallPolyRoots B (range (q ∘ (a, e ·))) := by
    small [root p.2, root p.1]
  have nonneg := absLogHeight_nonneg y
  obtain ⟨u, tangent : ∀ b, u b ∈ relationTangentSpace B q, dual, jacobians⟩ :=
    exists_logJacobiansLE_of_not_hasSmallRelation F ℚ ratio_root dim_le (𝒮.one_le _)
      (card_le := le_add_right (by small)) constant_le free nonneg
      fun _ ↦ absLogHeight₁_div_le_absLogHeight ..
  -- The field `ℚ` has discriminant and error term `1`.
  replace jacobians :
      LogJacobiansLE F q (log (rootDiscr F) + (absLogHeight y + 𝒮 r) / B) u := by
    simpa [degreeDiscrError] using jacobians
  exact jacobians.canonicalClassHeightLE ha (by positivity [log_rootDiscr_nonneg F]) tangent dual

end Vojta
