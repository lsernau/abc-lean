import Lib.NumberField.Discriminant.Bounds
import Lib.NumberField.Galois.Inertia
import Lib.Elimination.Derivation.SmallRelations
import New.Vojta.RootVelocity.ShortOverSubfield

/-!
# Logarithmic Jacobians on short tangent vectors

This file begins step 12 of the overview, Vojta's inequality; `Scheme.Main` has the main theorem,
the plan of the folder and the standing letters. Over a function field `dlog x₁ ∧ ⋯ ∧ dlog xₙ` has
simple poles. At a point that `n` derivations move in all `n` directions, counting the zeros and
poles of its value on them gives the inequality. Here arithmetic derivations take their place, and
this file bounds the determinant.

Let `k₀ ⊆ F` be number fields (`k₀` is the `k` of `Derivations`), with uniformisers `π_{k₀}`, `π_F`
at a prime. For vectors `u₁, …, uₙ` at a point `x` over `F` consider the `n × n` minors of
`A b l = u b l / x l`. Let the vectors be short over `k₀` (`IsShortOver`): at infinity row `b` is at
most `exp (t b)`, and at a prime `A` is integral plus a matrix of rank one, with entries at most
`|π_{k₀}|⁻¹`, and at most `|π_F / π_{k₀}|` where `x l` is a unit. A pole of rank one counts once in
a determinant. So `|minor| ≤ |π_F / π_{k₀}| · |π_F|⁻¹`, and the last factor is absent if the `x l`
are units. The truncated counting function pays for `|π_F|⁻¹`, and the different for
`|π_F / π_{k₀}|`: by Dedekind's theorem its logarithm averages at most `δ_F - δ_{k₀}`, where
`δ_F = log |D_F| / [F : ℚ]` (`IsShortOver.logJacobiansLE`, the main result). The model is
`π_{k₀} = π_F ^ 2 = s` with the derivation `∂/∂s`, where `dlog √s = 1 / (2 s)` and
`dlog (1 + √s) = 1 / (2 √s (1 + √s))`. The statements allow `x` over a Galois extension `L` of `F`,
for the sharp Mordell inequality (`New.Curves.SharpMordell`), which counts primes of `F`; then
"unit" means a unit in the inertia field over `F`, and each automorphism over `F` that fixes `x l`
must fix the `u b l`. For `L = F` these conditions hold trivially.

*Size* `g` means degree at most `g` and `ℓ¹`-norm at most `2 ^ g`, and `Place.valueGroupStep` is
`-log |π|` for a uniformiser `π`, and `0` at infinity.
-/

open Set NumberField IsDedekindDomain Real Size LogTangent Matrix

namespace Vojta

variable (k₀ F : Type) {L ι κ : Type} [Field k₀] [NumberField k₀] [Field F] [NumberField F]
  [Field L] [NumberField L] [Algebra F L] [Fintype κ] [DecidableEq κ] {x : ι → L} {c : κ → ι}
  {C : ℝ}

/-- The number `Δ` is at most `exp γ` at the place `w` of `L`, up to one simple pole at the zeros
and poles of the numbers `y i`. The model is a logarithmic differential `dy / y` on a curve, with
a simple pole at each zero and pole of `y` and no other pole. For `L = F` the inertia field is `F`,
and `μ = 0` gives `|Δ|_w ≤ exp γ` where the `y i` are units. Where the `y i` lie in the inertia
field, the loss against `exp γ` is
at most the minimum of `-log |π_F|_w` and a local height of `y`, a term of the truncated counting
function in Vojta's inequality. -/
structure LEUpToSimplePole (w : Place L) (y : κ → L) (γ : ℝ) (Δ : L) : Prop where
  /-- Always `|Δ|_w ≤ exp γ / |π_F|_w`, for a uniformiser `π_F` of `F` (`|π_F|_w = 1` at
  infinity). -/
  le_pole : w.abs Δ ≤ exp (γ + (w.under F).valueGroupStep)
  /-- For `μ ≥ 0` we have `|Δ|_w ≤ exp (γ + μ)`, provided that, if `w` is a prime, the `y i` lie in
  the inertia field over `F` and have `|log |y i|_w| ≤ μ`. -/
  le_of_unramified : ∀ μ ≥ 0,
    (∀ p, w = .finite p → ∀ i, |log (w.abs (y i))| ≤ μ ∧ y i ∈ p.valuationRing.inertiaField F) →
      w.abs Δ ≤ exp (γ + μ)

omit [Fintype κ] [DecidableEq κ] in
variable {F} in
/-- For `L = F` the condition on inertia fields is void: `|Δ|_w ≤ exp (γ + μ)` if `μ ≥ 0` bounds
all `|log |y i|_w|`. -/
theorem LEUpToSimplePole.le_of_abs_log_le {w : Place F} {y : κ → F} {γ μ : ℝ} {Δ : F}
    (h : LEUpToSimplePole F w y γ Δ) (hμ : 0 ≤ μ) (le : ∀ i, |log (w.abs (y i))| ≤ μ) :
    w.abs Δ ≤ exp (γ + μ) :=
  h.le_of_unramified μ hμ fun _ _ i ↦ ⟨le i, IntermediateField.algebraMap_mem _ _⟩

variable (x C) in
/-- The logarithmic Jacobians of `x` on the vectors `v b` are bounded up to one simple pole. There
is a function `γ` on the places of `L`, of finite support and average at most `C`, such that for
every choice `I` of as many coordinates as vectors the value of `⋀ dlog (x (I i))` on the `v b` is
at most `exp (γ w)` at each place `w`, up to one simple pole at the zeros and poles of the
`x (I i)` (`LEUpToSimplePole`). -/
def LogJacobiansLE (v : κ → ι → L) : Prop :=
  ∃ γ : Place L → ℝ, γ.HasFiniteSupport ∧ placeAverage γ ≤ C ∧ ∀ (I : κ → ι) w,
    LEUpToSimplePole F w (x ∘ I) (γ w) (of fun b i ↦ v b (I i) / x (I i)).det

variable {F} in
/-- Linear combinations of the vectors have the same bound `C` for the average: the Jacobians are
multiplied by `det M`, and `log |det M|` has average zero by the product formula. -/
theorem LogJacobiansLE.mul {m : κ → ι → L} (h : LogJacobiansLE F x C m) (M : Matrix κ κ L) :
    LogJacobiansLE F x C (M * of m) := by
  obtain ⟨γ, finite, average_le, det_le⟩ := h
  refine ⟨fun w ↦ log (w.abs M.det) + γ w, by fun_prop,
    by rwa [placeAverage_add, placeAverage_log_abs, zero_add], fun I w ↦ ?_⟩
  let A := of fun b i ↦ m b (I i) / x (I i)
  have rows : (of fun b i ↦ (M * of m) b (I i) / x (I i)) = M * A := by
    ext
    simp [A, Matrix.mul_apply, Finset.sum_div, mul_div_assoc]
  -- Each bound for a determinant of `m` is multiplied by `|det M|`.
  have scale {s} (le : w.abs A.det ≤ exp (γ w + s)) :
      w.abs (M * A).det ≤ exp (log (w.abs M.det) + γ w + s) := by
    grw [det_mul, map_mul, le, add_assoc, exp_add (log _), ← le_exp_log]
  obtain ⟨pole, unramified⟩ := det_le I w
  rw [rows]
  exact ⟨scale pole, fun μ μ_nonneg good ↦ scale (unramified μ μ_nonneg good)⟩

variable {F} in
/-- Vectors `m b` in a subspace `T` with bounded logarithmic Jacobians and a nonzero determinant on
the coordinates `c` can be replaced by vectors of `T` dual to these coordinates, with the same bound
`C` for the average. -/
theorem LogJacobiansLE.exists_dual {m : κ → ι → L} (h : LogJacobiansLE F x C m)
    {T : Submodule L (ι → L)} (mem : ∀ b, m b ∈ T) (det_ne : (of fun b i ↦ m b (c i)).det ≠ 0) :
    ∃ v : κ → ι → L, (∀ b, v b ∈ T) ∧ (∀ b i, v b (c i) = if b = i then 1 else 0) ∧
      LogJacobiansLE F x C v := by
  -- Take `v = M⁻¹ m`, where `M` is the matrix of the `m b (c i)`.
  set M := of fun b i ↦ m b (c i)
  refine ⟨M⁻¹ * of m, fun b ↦ ?_, congrFun₂ (M.nonsing_inv_mul det_ne.isUnit), h.mul M⁻¹⟩
  simpa only [mul_apply_eq_vecMul, vecMul_eq_sum] using! T.sum_smul_mem _ fun j _ ↦ mem j

/-! ### Determinants of short tangent vectors -/

section Poles

variable [Algebra k₀ F] [Algebra k₀ L] [IsScalarTower k₀ F L] [IsGalois F L]

omit [Fintype κ] [DecidableEq κ] in
variable {k₀ F} in
/-- In the inertia field the pole of a logarithmic derivative is smaller by a uniformiser of `F`.
Let `π_{k₀}` and `π_F` be uniformisers of `k₀` and `F` below `p` (the `valueGroupStep` is
`-log |π|`), and let the vectors `u b` at `x` be short over `k₀` (`IsShortOver`: their logarithmic
poles are at most simple over `k₀`; the lengths `t b` at infinity play no part). If `x l` and
`u b l` lie in the inertia field of `p` over `F`, then
`|u b l / x l| ≤ |π_F / π_{k₀}| · exp |log |x l||`. For a unit `x l` this leaves only the
ramification `|π_F / π_{k₀}| ≥ 1` of `F / k₀`. -/
theorem IsShortOver.abs_div_le_of_mem_inertiaField [Fintype ι] {u : κ → ι → L} {t : κ → ℝ}
    (short : IsShortOver k₀ t x u) {p : HeightOneSpectrum (𝓞 L)} {b l}
    (x_mem : x l ∈ p.valuationRing.inertiaField F)
    (u_mem : u b l ∈ p.valuationRing.inertiaField F) :
    (Place.finite p).abs (u b l / x l) ≤ exp (((Place.finite p).under k₀).valueGroupStep -
      ((Place.finite p).under F).valueGroupStep + |log ((Place.finite p).abs (x l))|) := by
  -- Members of the inertia field have the sizes of numbers in `F`, at the place `v` below `p`. In
  -- the value group of `v` a strict inequality gains a step.
  obtain ⟨a, a_eq⟩ := p.exists_abs_eq_of_mem_inertiaField (div_mem u_mem x_mem)
  obtain ⟨c, c_eq⟩ := p.exists_abs_eq_of_mem_inertiaField x_mem
  set w := Place.finite p
  set v := w.under F
  -- The norm of `u b / x` is below a step of `k₀`, as `w` has a positive step.
  have gain : w.abs (u b l / x l) < exp ((w.under k₀).valueGroupStep + |log (w.abs (x l))|) :=
    (short.abs_div_le_exp_abs_log w b l).trans_lt
      (by simpa [w, add_comm] using Place.valueGroupStep_finite_pos p)
  -- A step of `k₀` is a whole number of steps of `v`, and so is `log |x l|`.
  have step_mem : (w.under k₀).valueGroupStep ∈ v.valueGroup := by
    rw [← w.under_under (K := F), Place.under_finite p, Place.valueGroupStep_under]
    exact v.natCast_mul_mem v.valueGroupStep_mem _
  have log_mem : |log (w.abs (x l))| ∈ v.valueGroup := by simp [← c_eq]
  rw [sub_add_eq_add_sub]
  rw [← a_eq] at gain ⊢
  exact v.abs_le_exp_sub_valueGroupStep (add_mem step_mem log_mem) gain

variable {k₀} in
/-- **Short vectors have small logarithmic Jacobians.** Let `k₀ ⊆ F ⊆ L`, with `L` Galois over `F`,
and let the vectors `u b` at a point `x` over `L` be short over `k₀` of lengths `t b`
(`IsShortOver`): the matrix `u b l / x l` has row `b` at most `exp (t b)` at infinity, and at each
prime is integral plus a matrix of rank one, with poles at most simple over `k₀`. Let
`∑ t b + #κ ^ 2 ≤ C`, the square covering the factorial in a determinant, and let each automorphism
over `F` that fixes `x l` fix `u b l`. Then the `#κ × #κ` minors of this matrix are
at most `exp γ` up to one simple pole over `F` (`LogJacobiansLE`), for a function `γ` on the places
of average at most `C + log |D_F| / [F : ℚ] - log |D_{k₀}| / [k₀ : ℚ]`. -/
theorem IsShortOver.logJacobiansLE [Fintype ι] {u : κ → ι → L} {t : κ → ℝ}
    (motion : IsShortOver k₀ t x u)
    (fixed : ∀ (σ : Gal(L/F)) b l, σ (x l) = x l → σ (u b l) = u b l)
    (le : ∑ b, t b + Fintype.card κ ^ 2 ≤ C) :
    LogJacobiansLE F x (log (rootDiscr F) - log (rootDiscr k₀) + C) u := by
  -- The bound is the ramification plus the total length at infinity.
  let ram (w : Place L) : ℝ := (w.under k₀).valueGroupStep - (w.under F).valueGroupStep
  let γ (w : Place L) : ℝ := ram w + w.arch * C
  -- This is Dedekind's bound on the places of `F`, read on the places of `L` above them.
  have ⟨finite_ram, ram_nonneg, ram_le⟩ :
      IsEffectiveOfDegreeLE (log (rootDiscr F) - log (rootDiscr k₀)) ram := by
    simpa only [Place.under_under] using
      (isEffectiveOfDegreeLE_valueGroupStep_under_sub F k₀).comp_under (F := L)
  have average_le : placeAverage γ ≤ log (rootDiscr F) - log (rootDiscr k₀) + C := by
    grw [placeAverage_add, ram_le, placeAverage_arch_mul]
  refine ⟨γ, by fun_prop, average_le, fun I w ↦ ?_⟩
  let A := of fun b i ↦ u b (I i) / x (I i)
  change LEUpToSimplePole F w (x ∘ I) (γ w) A.det
  obtain v | p := w
  · -- At infinity the Leibniz expansion gives both bounds, with no pole.
    set w := Place.infinite v
    have row_le (b i) : w.abs (A b i) ≤ exp (t b + 0) := by
      simpa [A, w] using motion.abs_div_le w b (I i)
    have det_le : w.abs A.det ≤ exp (γ w) :=
      calc w.abs A.det
        _ ≤ exp (∑ b, t b + log (Fintype.card κ).factorial) := by
          simpa [w] using w.abs.det_le_exp row_le
        _ ≤ exp C := by grw [log_factorial_le_sq, le]
        _ = exp (γ w) := by simp [γ, ram, w]
    exact ⟨by simpa [w] using det_le, fun μ μ_nonneg _ ↦ det_le.trans (by bound)⟩
  · -- At a prime it is enough to bound the entries, since the poles have rank one.
    set w := Place.finite p
    have det_le {s} (s_nonneg : 0 ≤ s) (entry_le : ∀ b i, w.abs (A b i) ≤ exp (ram w + s)) :
        w.abs A.det ≤ exp (γ w + s) := by
      simpa [γ, w] using motion.abs_det_le p id I
        (one_le_exp (add_nonneg (ram_nonneg w) s_nonneg)) entry_le
    -- The entries have at most a simple pole over `k₀`.
    have pole (b i) : w.abs (A b i) ≤ exp (ram w + (w.under F).valueGroupStep) :=
      calc w.abs (u b (I i) / x (I i))
        _ ≤ exp (w.under k₀).valueGroupStep := by simpa [w] using motion.abs_div_le w b (I i)
        _ = exp (ram w + (w.under F).valueGroupStep) := by rw [sub_add_cancel]
    refine ⟨det_le (Place.valueGroupStep_nonneg _) pole,
      fun μ μ_nonneg good ↦ det_le μ_nonneg fun b i ↦ ?_⟩
    -- The inertia group fixes `x (I i)`, so it fixes `u b (I i)`.
    obtain ⟨log_le : |log (w.abs (x (I i)))| ≤ μ, x_mem⟩ := good p rfl i
    have u_mem : u b (I i) ∈ p.valuationRing.inertiaField F := fun σ ↦ fixed σ b _ (x_mem σ)
    calc w.abs (u b (I i) / x (I i))
      _ ≤ exp (ram w + |log (w.abs (x (I i)))|) :=
        motion.abs_div_le_of_mem_inertiaField x_mem u_mem
      _ ≤ exp (ram w + μ) := by gcongr

end Poles

end Vojta
