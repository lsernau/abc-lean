import Lib.Analysis.Fourier.Sobolev

/-!
# Elliptic operators on Schwartz space

This file proves Rellich's lemma and regularity for elliptic operators on the Schwartz functions
from a Euclidean space `E` to a Hermitian space `V` of finite dimension. Write `Y_z` for the
operator `Y` seen from the point `z` of phase space (`SchwartzL2.recentre`). A family of operators
is *bounded* if it is a finite sum of fixed operators times bounded functions (`boundedFamilies`).
The operators `Y j` are *elliptic*, uniformly in `j`, if `‖z‖ = B Y_z + C` with bounded families `B`
and `C` indexed by `(j, z)` (`IsElliptic`).

Test this identity with wave packets: at each `z`, finitely many inner products for `u` and `Y u`
bound `‖z‖` times an inner product for `u`. Integrating over `z` gives an a priori estimate in `L²`,
and Rellich's compactness lemma (`IsElliptic.exists_subseq_tendsto`); iterating gives rapid decay,
so weak solutions in `L²` are Schwartz (`IsElliptic.mem_range`). See `Lib.Hodge.Variation.Elliptic`.
Ellipticity is checked on principal symbols (`boundedFamilies.symbolPairs`, `exists_parametrix`).

Reference: Shubin, Pseudodifferential Operators and Spectral Theory, 2nd ed., 2001, §§24-25;
Córdoba, Fefferman, Wave packets and Fourier integral operators, 1978.
-/

open MeasureTheory Adjointable Asymptotics Filter Topology
open scoped InnerProductSpace NNReal

/-! ### Bounded families in an algebra -/

/-- The families of elements of a star algebra `A` that are finite sums `∑ pᵢ(z) aᵢ` with bounded
complex functions `pᵢ`: the bounded maps to finite-dimensional subspaces of `A`. -/
def boundedFamilies (Z A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] :
    StarSubalgebra ℂ (Z → A) where
  carrier := {F | ∃ (ι : Type) (_ : Fintype ι) (p : ι → Z → ℂ) (a : ι → A),
    (∀ i, BoundedAtFilter ⊤ (p i)) ∧ ∀ z, F z = ∑ i, p i z • a i}
  add_mem' := fun ⟨ι, _, p, a, hp, eq⟩ ⟨ι', _, p', a', hp', eq'⟩ ↦
    ⟨ι ⊕ ι', inferInstance, Sum.elim p p', Sum.elim a a', by simp [hp, hp'], by simp [eq, eq']⟩
  mul_mem' := fun ⟨ι, _, p, a, hp, eq⟩ ⟨ι', _, p', a', hp', eq'⟩ ↦
    ⟨ι × ι', inferInstance, fun (i, j) ↦ p i * p' j, fun (i, j) ↦ a i * a' j,
      fun (i, j) ↦ (hp i).mul (hp' j),
      by simp [eq, eq', Finset.sum_mul_sum, Fintype.sum_prod_type, smul_smul, mul_comm]⟩
  algebraMap_mem' c :=
    ⟨Unit, inferInstance, 1, fun _ ↦ algebraMap ℂ A c, fun _ ↦ const_boundedAtFilter _ 1, by simp⟩
  star_mem' := fun ⟨ι, _, p, a, hp, eq⟩ ↦ ⟨ι, inferInstance, star p, star a,
    fun i ↦ .trans (isBigO_of_le _ (by simp)) (hp i), by simp [eq]⟩

namespace boundedFamilies

variable {Z A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {F Y σ : Z → A}
  {f p s t : Z → ℂ}

local notation "𝓑" => boundedFamilies Z A

theorem const_mem (a : A) : (fun _ ↦ a) ∈ 𝓑 :=
  ⟨Unit, inferInstance, 1, fun _ ↦ a, fun _ ↦ const_boundedAtFilter _ 1, by simp⟩

/-- A bounded family times a bounded function is a bounded family. -/
theorem smul_mem (hp : BoundedAtFilter ⊤ p) (hF : F ∈ 𝓑) : p • F ∈ 𝓑 := by
  -- It is the product of `F` with the family of scalars `p`.
  have scalar : p • (1 : Z → A) ∈ 𝓑 := ⟨Unit, inferInstance, fun _ ↦ p, 1, fun _ ↦ hp, by simp⟩
  simpa using mul_mem scalar hF

variable (A) in
/-- The pairs `(Y, σ)` of bounded families that agree to leading order where the bounded real
function `t` is small: `Y = σ + t R` for a bounded family `R`. Think of `σ` as the principal symbol
of `Y`. The pairs form a star algebra: the symbol of a sum, a product or an adjoint is the sum, the
product or the adjoint of the symbols. -/
def symbolPairs (ht : BoundedAtFilter ⊤ t) (real : ∀ z, star (t z) = t z) :
    StarSubalgebra ℂ ((Z → A) × (Z → A)) where
  carrier := {P | P.2 ∈ 𝓑 ∧ ∃ R ∈ 𝓑, P.1 = P.2 + t • R}
  add_mem' := fun ⟨hσ, R, hR, eq⟩ ⟨hσ', R', hR', eq'⟩ ↦
    ⟨add_mem hσ hσ', R + R', add_mem hR hR', by simp [eq, eq', add_add_add_comm]⟩
  mul_mem' := fun {P P'} ⟨hσ, R, hR, eq⟩ ⟨hσ', R', hR', eq'⟩ ↦
    ⟨mul_mem hσ hσ', P.2 * R' + R * (P'.2 + t • R'),
      add_mem (mul_mem hσ hR') (mul_mem hR (add_mem hσ' (smul_mem ht hR'))),
      by simp [eq, eq', add_mul, mul_add P.2, add_assoc]⟩
  algebraMap_mem' c := ⟨const_mem _, 0, zero_mem _, by simp⟩
  star_mem' := fun ⟨hσ, R, hR, eq⟩ ↦
    ⟨star_mem hσ, star R, star_mem hR, funext (by simp [eq, real, -RCLike.star_def])⟩

variable {ht : BoundedAtFilter ⊤ t} {real : ∀ z, star (t z) = t z}

/-- A bounded family is its own symbol. -/
theorem self_mem_symbolPairs (hF : F ∈ 𝓑) : (F, F) ∈ symbolPairs A ht real :=
  ⟨hF, 0, zero_mem _, by simp⟩

/-- **Parametrix.** Let `Y` be a family in `A` such that `t ^ k Y` has the symbol `σ`. Let `σ²` be
a scalar function `s`, and let `t² + s` have a bounded inverse `p`. Then every function `f` with
`t ^ k f` bounded is `B Y + C` for bounded families `B` and `C`. -/
theorem exists_parametrix {k : ℕ} (symbol : (t ^ k • Y, σ) ∈ symbolPairs A ht real)
    (square : σ ^ 2 = s • 1) (hp : BoundedAtFilter ⊤ p)
    (inverse : p * (t ^ 2 + s) = 1) (hf : BoundedAtFilter ⊤ (t ^ k * f)) :
    ∃ B ∈ 𝓑, ∃ C ∈ 𝓑, ∀ z, f z • 1 = B z * Y z + C z := by
  -- The family `p σ` inverts `t ^ k Y` up to an error `t C`.
  obtain ⟨hσ, R, hR, leading : t ^ k • Y = σ + t • R⟩ := symbol
  let C := p • (t • 1 - σ * R)
  have hC : C ∈ 𝓑 := smul_mem hp (sub_mem (smul_mem ht (one_mem _)) (mul_mem hσ hR))
  have error : p • σ * t ^ k • Y = 1 - t • C := by
    simp only [C, leading, mul_add, smul_mul_assoc, mul_smul_comm, ← sq, square]
    linear_combination (norm := module) inverse • (1 : Z → A)
  -- A geometric sum makes the error `t ^ k C ^ k`.
  let B := (∑ i ∈ .range k, (t • C) ^ i) * p • σ
  have hB : B ∈ 𝓑 := mul_mem (sum_mem fun i _ ↦ pow_mem (smul_mem ht hC) i) (smul_mem hp hσ)
  have parametrix : B * t ^ k • Y = 1 - t ^ k • C ^ k := by
    rw [mul_assoc, error, geom_sum_mul_neg, smul_pow]
  refine ⟨_, smul_mem hf hB, _, smul_mem hf (pow_mem hC k), fun z ↦ ?_⟩
  simpa [smul_sub, smul_smul, mul_comm, sub_eq_iff_eq_add] using congr(f z • $parametrix z).symm

end boundedFamilies

/-- A bounded sequence in a separable complex Hilbert space has a weakly convergent subsequence. -/
theorem exists_subseq_tendsto_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {u : ℕ → H} {R : ℝ}
    (le : ∀ i, ‖u i‖ ≤ R) : ∃ (h : H) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ w, Tendsto (fun i ↦ ⟪w, u (φ i)⟫_ℂ) atTop (𝓝 ⟪w, h⟫_ℂ) := by
  -- Apply the Banach–Alaoglu theorem in the dual space, which is `H` by Riesz's theorem.
  obtain ⟨g, -, φ, mono, weak⟩ := WeakDual.isSeqCompact_closedBall ℂ H 0 R
    (x := fun i ↦ StrongDual.toWeakDual (innerSL ℂ (u i))) (by simpa using le)
  obtain ⟨h, rfl⟩ := (InnerProductSpace.toDual ℂ H).surjective g
  refine ⟨h, φ, mono, fun w ↦ ?_⟩
  have limit : Tendsto (fun i ↦ ⟪u (φ i), w⟫_ℂ) atTop (𝓝 ⟪h, w⟫_ℂ) :=
    ((WeakDual.eval_continuous w).tendsto _).comp weak
  simpa using limit.star

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

namespace SchwartzL2

local notation "𝒮" => SchwartzL2 E V
local notation "L²" => Lp V 2 (volume : Measure E)
local notation "W" => packetTransform

variable {κ : Type*} {Y : κ → Adjointable (SchwartzL2 E V)}

variable (Y) in
/-- The operators `Y j` are *globally elliptic*, uniformly in `j`: the distance `‖z‖` from
the origin of phase space is `B Y_z + C`, where `Y_z = recentre z (Y j)` and the families `B`, `C`,
indexed by `(j, z)`, are bounded. So `Y j` controls both decay and smoothness. An example is
`Y = d/dy + y`, which has `Y_z = Y + (x + 2 π i η)` at `z = (x, η)`. -/
def IsElliptic : Prop :=
  ∃ B ∈ boundedFamilies _ (Adjointable 𝒮), ∃ C ∈ boundedFamilies _ (Adjointable 𝒮),
    ∀ w : κ × E × E, (‖w.2‖ : ℂ) • 1 = B w * recentre w.2 (Y w.1) + C w

/-- The function `h ∈ L²` is a *weak solution* of `X h = f`, for a Schwartz function `f`: the
equation holds when it is tested with Schwartz functions. -/
def IsWeakSolution (X : Adjointable 𝒮) (h : L²) (f : 𝒮) : Prop :=
  ∀ u, ⟪toL2 (star X u), h⟫_ℂ = ⟪u, f⟫_ℂ

/-- Among Schwartz functions the weak solutions are the solutions. -/
theorem isWeakSolution_toL2_iff {X : Adjointable 𝒮} {v f} :
    IsWeakSolution X (toL2 v) f ↔ X v = f := by
  simp [IsWeakSolution, inner_star_left, ext_iff_inner_left ℂ (x := X v)]

/-- A bounded family `F` of operators moves a window `ψ` in a bounded set of finite dimension. So
the wave packet transforms `W` for finitely many windows `φ i` bound those for all windows
`F w ψ`. -/
theorem exists_norm_packetTransform_le {F} (hF : F ∈ boundedFamilies κ (Adjointable 𝒮)) (ψ) :
    ∃ (ι : Type) (_ : Fintype ι) (φ : ι → 𝒮), ∀ w h z, ‖W (F w ψ) h z‖ ≤ ∑ i, ‖W (φ i) h z‖ := by
  -- Write `F = ∑ pᵢ aᵢ` with `|pᵢ| ≤ Cᵢ`, and take the windows `Cᵢ aᵢ ψ`.
  obtain ⟨ι, _, p, a, hp, eq⟩ := hF
  choose C le using fun i ↦ isBigO_top.1 (hp i)
  refine ⟨ι, inferInstance, fun i ↦ (C i : ℂ) • a i ψ, fun w h z ↦ ?_⟩
  calc _ = ‖∑ i, star (p i w) * W (a i ψ) h z‖ := by
        simp [eq, packetTransform, sum_inner, inner_smul_left]
    _ ≤ _ := norm_sum_le_of_le _ fun i _ ↦ by
        grw [norm_mul, norm_star, le, le_abs_self (C i)]
        simp [packetTransform, inner_smul_left, -Complex.coe_smul]

namespace IsElliptic

variable (hY : IsElliptic Y) (ψ : SchwartzL2 E V)
include hY

/-- **The estimate at a point of phase space.** For each window `ψ` there are finitely many windows
`φ i` such that `‖z‖ |W ψ h z| ≤ ∑ (|W (φ i) h z| + |W (φ i) f z|)`, where `W` is the wave packet
transform, whenever `h ∈ L²` is a weak solution of `Y h = f` for some `Y` in the family. -/
theorem exists_norm_mul_le : ∃ (ι : Type) (_ : Fintype ι) (φ : ι → 𝒮), ∀ {j h f},
    IsWeakSolution (Y j) h f →
      ∀ z, ‖z‖ * ‖W ψ h z‖ ≤ ∑ i, (‖W (φ i) h z‖ + ‖W (φ i) (toL2 f) z‖) := by
  -- Apply the adjoint of `‖z‖ = B Y_z + C` to `ψ`, shift to `z` and take the inner product with
  -- `h`.
  obtain ⟨B, hB, C, hC, eq⟩ := hY
  obtain ⟨_, _, φ, le⟩ := exists_norm_packetTransform_le (star_mem hB) ψ
  obtain ⟨_, _, φ', le'⟩ := exists_norm_packetTransform_le (star_mem hC) ψ
  refine ⟨_, inferInstance, Sum.elim φ φ', fun {j h f} weak z ↦ ?_⟩
  have adjoint : ‖z‖ • ψ =
      recentre z (star (Y j)) (star B (j, z) ψ) + star C (j, z) ψ := by
    simpa [← map_star, -Complex.coe_smul] using! congr(star $(eq (j, z)) ψ)
  -- The shift turns `(Y_z)*` into `Y*`, which passes from `h` to `f`.
  have transforms : ‖z‖ * W ψ h z = W (star B (j, z) ψ) (toL2 f) z + W (star C (j, z) ψ) h z := by
    simpa [packetTransform, inner_add_left, inner_smul_left, shift_recentre, weak _,
      ← Complex.coe_smul] using congr(W $adjoint h z)
  calc _ = ‖‖z‖ * W ψ h z‖ := by simp
    _ ≤ ∑ i, ‖W (φ i) (toL2 f) z‖ + ∑ i, ‖W (φ' i) h z‖ := by
      grw [transforms, norm_add_le, le, le']
    _ ≤ _ := by
      rw [Fintype.sum_sum_type]
      gcongr <;> simp

variable [FiniteDimensional ℂ V]

/-- **The a priori estimate.** For each window `ψ`, the `L²` norm of `‖z‖` times the wave packet
transform of `u` is at most `A (‖u‖ + ‖Y u‖)`, with the same constant for all `Y` in the family. -/
theorem exists_eLpNorm_le : ∃ A : ℝ≥0, ∀ j u,
    eLpNorm (fun z ↦ ‖z‖ • W ψ (toL2 u) z) 2 ≤ (‖u‖ₑ + ‖Y j u‖ₑ) * A := by
  -- Integrate the estimate at `z`, by Minkowski's inequality and Moyal's identity.
  obtain ⟨ι, _, φ, le⟩ := hY.exists_norm_mul_le ψ
  refine ⟨∑ i, ‖φ i‖₊, fun j u ↦ ?_⟩
  let h := toL2 u
  let f := toL2 (Y j u)
  calc _ ≤ eLpNorm (∑ i, ((‖W (φ i) h ·‖) + (‖W (φ i) f ·‖))) 2 := by
        refine eLpNorm_mono_real (by fun_prop) fun z ↦ ?_
        simpa using le (isWeakSolution_toL2_iff.2 rfl) z
    _ ≤ ∑ i, (‖h‖ₑ * ‖φ i‖ₑ + ‖f‖ₑ * ‖φ i‖ₑ) := by
        grw [eLpNorm_sum_le one_le_two]
        gcongr
        grw [eLpNorm_add_le one_le_two, ← eLpNorm_packetTransform_le, ← eLpNorm_packetTransform_le]
        simp (disch := fun_prop) only [eLpNorm_norm, le_rfl]
    _ = _ := by simp [h, f, Finset.mul_sum, add_mul, eNorm_eq_nnNorm]

/-- **Rellich's lemma.** A bounded sequence `u i` with bounded images under operators `Y (j i)` of
the family has a subsequence that converges in `L²`. -/
theorem exists_subseq_tendsto {j : ℕ → κ} {u : ℕ → 𝒮} {R C : ℝ}
    (norm_le : ∀ i, ‖u i‖ ≤ R) (image_le : ∀ i, ‖Y (j i) (u i)‖ ≤ C) :
    ∃ (h : L²) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun i ↦ toL2 (u (φ i))) atTop (𝓝 h) := by
  -- Along a subsequence with a weak limit `h` the wave packet transforms converge at each point. It
  -- is enough to see that they do so in `L²`.
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  obtain ⟨h, φ, mono, weak⟩ := exists_subseq_tendsto_inner (u := (toL2 <| u ·)) norm_le
  refine ⟨h, φ, mono, tendsto_of_tendsto_packetTransform h fun ψ ↦ ?_⟩
  let v (i) := toL2 (u (φ i))
  -- They are uniformly bounded, and by the a priori estimate they are uniformly small outside a
  -- large ball. So Vitali's convergence theorem applies.
  have uniform : UnifIntegrable (fun i ↦ W ψ (v i)) 2 volume := by
    obtain ⟨M, lt⟩ := exists_nat_gt (‖ψ‖ * R)
    have bound (i z) : ‖W ψ (v i) z‖₊ < M := by
      grw [← NNReal.coe_lt_coe, coe_nnNorm, norm_packetTransform_le, toL2.norm_map, norm_le]
      exact lt
    exact unifIntegrable_of one_le_two (by simp) (by fun_prop) fun _ _ ↦
      ⟨M, by simp [(bound _ _).not_ge]⟩
  have tight : UnifTight (fun i ↦ W ψ (v i)) 2 volume := fun ε pos ↦ by
    obtain ⟨A, estimate⟩ := hY.exists_eLpNorm_le ψ
    obtain ⟨δ, δ_pos, small⟩ :=
      ENNReal.exists_nnreal_pos_mul_lt (a := (.ofReal R + .ofReal C) * A) (by finiteness) pos.ne'
    refine ⟨Metric.ball 0 δ⁻¹, measure_ball_lt_top.ne, fun i ↦ ?_⟩
    calc _ ≤ δ • eLpNorm (fun z ↦ ‖z‖ • W ψ (v i) z) 2 := by
          refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
            (.indicator (by fun_prop) measurableSet_ball.compl) (.of_forall fun z ↦ ?_) 2
          by_cases near : z ∈ Metric.ball 0 (δ : ℝ)⁻¹
          · simp [near]
          · have large : 1 ≤ δ * ‖z‖₊ := (inv_le_iff_one_le_mul₀' δ_pos).1 (by simpa using! near)
            grw [Set.indicator_of_mem (s := _ᶜ) near, nnNorm_smul, nnNorm_norm, ← mul_assoc,
              ← large, one_mul]
      _ ≤ ε := by
          grw [estimate (j (φ i)), ← ofReal_norm, ← ofReal_norm, norm_le, image_le]
          exact small.le
  have square : MemLp (W ψ h) 2 := (eLpNorm_packetTransform_le ψ h).trans_lt (by finiteness)
  exact tendsto_Lp_of_tendsto_ae one_le_two (by simp) (by fun_prop) square uniform tight
    (.of_forall fun z ↦ weak _)

/-- **Elliptic regularity.** Let `Y` belong to the family, and let `f` be a Schwartz function. A
weak solution `h ∈ L²` of `Y h = f` is itself a Schwartz function. -/
theorem mem_range {j h f} (weak : IsWeakSolution (Y j) h f) : h ∈ Set.range toL2 := by
  -- The wave packet transforms decay like `‖z‖ ^ -m`, by induction on `m`.
  refine mem_range_toL2_of_decay fun m ψ ↦ ?_
  induction m generalizing h f ψ with
  | zero => exact isBigO_of_le' _ (c := ‖ψ‖ * ‖h‖) (by simp [norm_packetTransform_le])
  | succ m ih =>
    -- The claim for `m` holds for `h` and for `f`, which solves an equation of the same kind.
    obtain ⟨ι, _, φ, gain⟩ := hY.exists_norm_mul_le ψ
    have sum : BoundedAtFilter ⊤
        fun z ↦ ‖z‖ ^ m * ∑ i, (‖W (φ i) h z‖ + ‖W (φ i) (toL2 f) z‖) := by
      simp only [mul_add, Finset.mul_sum]
      exact .fun_sum fun i _ ↦ (ih weak _).add (ih (isWeakSolution_toL2_iff.2 rfl) _)
    refine .trans (.of_norm_le fun z ↦ ?_) sum
    grw [Real.norm_of_nonneg (by positivity), pow_succ, mul_assoc, gain weak]

end IsElliptic

end SchwartzL2
