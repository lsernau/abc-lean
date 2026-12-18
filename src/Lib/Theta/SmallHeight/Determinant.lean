import Lib.LinearAlgebra.Determinant.BestBasis
import Lib.NumberField.Place.Degree
import Lib.Theta.Height.Canonical
import Lib.Theta.Torus.ZeroEstimate

/-!
# Minors of the values of theta functions

This file uses determinants to limit how much larger a theta function can be at one point than on a
coset of a subgroup. Let `τ` be a principally polarised torus and `w` an absolute value of `ℂ`. A
theta function of *order* `D` is a section `f` of the `D`-th power of the polarisation with the
trivial semicharacter; for odd `D` and positive dimension there is none but zero.
Its *canonical norm* (`canonicalNorm`) at `x` is `|f(x)|_w exp (-D q(x))`, with `q` the canonical
local height. It is a *peak section*, or has a *peak*, of *gain* `ε` at `y` over a set `A` if
`f(y) ≠ 0` and this norm is at least `e^ε` times larger at `y` than on `A` (`IsPeakSection`). A
*minor* is a nonzero determinant `det (θⱼ(xᵢ))` of values of theta functions of bounded canonical
norm. Its *deficit* is `log (U / |det|_w)`, where `U` is the bound obtained by estimating each
entry.

If `τ` has algebraic moduli, then by the product formula the average of the deficit over the places
is bounded in terms of the heights of the `xᵢ` (`ThetaMinor.degreeLE_deficit`). But a peak
of large gain at `c + ξ` over a coset `c + Γ` makes the deficit large for a minor at points of `Γ`
that has full rank on a group containing `Γ` and `ξ`. Some function has a peak over the points of
the minor and any few further points (`HasPeakOverCoset.exists_isPeakSection`). So points can be
exchanged for peaks many times; each exchange lowers the deficit (`ThetaMinor.exists_exchange`),
which cannot become negative (`ThetaMinor.mul_le_deficit`). So gains are small on average, as
`Lib.Theta.SmallHeight.DeterminantInequality` shows.

Reference: for the method, Looper, Yap, Uniform boundedness of small points on abelian varieties
over function fields, arXiv 2603.23396, §§1.2, 3.
-/

open Matrix NumberField Module Submodule AbsoluteValue Heisenberg

noncomputable section

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {w : AbsoluteValue ℂ ℝ}
  {M D D' r : ℕ} [NeZero M] {f g : (ι ⊕ ι → ℝ) → ℂ}
  {Γ Z : AddSubgroup (ι ⊕ ι → ℝ)} {y ξ : ι ⊕ ι → ℝ}
  {A B : Set (ι ⊕ ι → ℝ)} {T : Finset (ι ⊕ ι → ℝ)} {ε ε' : ℝ}

/-! ### Peak sections -/

variable (τ w D f) in
/-- The canonical norm `|f(x)|_w exp (-D q(x))` of a theta function `f` of order `D` at the point
`x`, with `q` the canonical local height at `w`. It depends on `x` modulo periods only: it is the
norm of a section in the canonical metric of the `D`-th power of the polarisation. -/
abbrev canonicalNorm (x : ι ⊕ ι → ℝ) : ℝ := w (f x) / Real.exp (D * τ.canonicalLocalHeight w x)

variable (τ w D f y A ε) in
/-- The theta function `f` of order `D` is a *peak section*, or has a *peak*, of gain `ε` at `y`
over `A`: it is not zero at `y`, and its canonical norm at `y` is at least `e^ε` times that at any
point of `A`. The gain may be negative. This imitates the peak sections of complex geometry. -/
structure IsPeakSection : Prop where
  /-- The function `f` is a theta function of order `D`. -/
  mem : f ∈ τ.thetaSpace D
  ne_zero : f y ≠ 0
  le : ∀ x ∈ A, τ.canonicalNorm w D f x ≤ Real.exp (-ε) * τ.canonicalNorm w D f y

variable (τ w D Γ ξ ε) in
/-- For some point `c`, some theta function of order `D` has a peak of gain `ε` at `c + ξ` over the
coset `c + Γ`. For large `ε` this expresses that `ξ` is far from the subgroup `Γ` at `w`. -/
def HasPeakOverCoset : Prop := ∃ f c, τ.IsPeakSection w D f (c + ξ) ((c + ·) '' Γ) ε

/-- A peak over `A` is a peak over every set whose points are zeros of `f` or lie in `A`. -/
theorem IsPeakSection.mono (hf : τ.IsPeakSection w D f y A ε) (subset : ∀ x ∈ B, f x ≠ 0 → x ∈ A) :
    τ.IsPeakSection w D f y B ε where
  __ := hf
  le x hx := by
    by_cases zero : f x = 0
    · simpa [canonicalNorm, zero] using by positivity
    · exact hf.le x (subset x hx zero)

/-- The canonical norm of a product is the product of the canonical norms. -/
theorem canonicalNorm_mul : τ.canonicalNorm w (D + D') (f * g) y =
    τ.canonicalNorm w D f y * τ.canonicalNorm w D' g y := by
  simp [canonicalNorm, add_mul, Real.exp_add, div_mul_div_comm]

/-- In a product of two peak sections at `y` over `A`, the orders and the gains add
up. -/
theorem IsPeakSection.mul (hf : τ.IsPeakSection w D f y A ε) (hg : τ.IsPeakSection w D' g y A ε') :
    τ.IsPeakSection w (D + D') (f * g) y A (ε + ε') where
  mem := SetLike.mul_mem_graded hf.mem hg.mem
  ne_zero := mul_ne_zero hf.ne_zero hg.ne_zero
  le x hx := by
    grw [canonicalNorm_mul, canonicalNorm_mul, hf.le x hx, hg.le x hx, neg_add, Real.exp_add,
      mul_mul_mul_comm]

/-- Taking the `j`-th power multiplies the order and the gain of a peak by `j`. -/
theorem IsPeakSection.pow (hf : τ.IsPeakSection w D f y A ε) (j : ℕ) :
    τ.IsPeakSection w (j * D) (f ^ j) y A (j * ε) where
  mem := SetLike.pow_mem_graded j hf.mem
  ne_zero := pow_ne_zero j hf.ne_zero
  le x hx := by
    simpa [canonicalNorm, mul_pow, div_pow, ← Real.exp_nat_mul, mul_assoc] using
      pow_le_pow_left₀ (by positivity) (hf.le x hx) j

variable (w) in
/-- On a finite set `A` on which it is not zero, a theta function has a peak of gain zero: the point
at which its canonical norm is largest. -/
theorem exists_isPeakSection_zero (finite : A.Finite) (hf : f ∈ τ.thetaSpace D) (hy : y ∈ A)
    (ne : f y ≠ 0) : ∃ z ∈ A, τ.IsPeakSection w D f z A 0 := by
  obtain ⟨z, hz, largest⟩ := A.exists_max_image (τ.canonicalNorm w D f) finite ⟨y, hy⟩
  have pos : 0 < τ.canonicalNorm w D f z :=
    (div_pos (w.pos ne) (Real.exp_pos _)).trans_le (largest y hy)
  exact ⟨z, hz, hf, by simpa [Real.exp_pos] using pos, by simpa using largest⟩

/-- If `ξ` is far from the group `Γ` (`HasPeakOverCoset`), then so is `y - ξ` for `y` in `Γ`. -/
theorem HasPeakOverCoset.sub (coset : τ.HasPeakOverCoset w D Γ ξ ε) (hy : y ∈ Γ) :
    τ.HasPeakOverCoset w D Γ (y - ξ) ε := by
  -- Reflect in the origin: `f(-x)` has a peak at `-(c + ξ)` over the coset of `-(c + y)`.
  obtain ⟨f, c, peak⟩ := coset
  have mirror (x) : -(c + y) + x = -(c + (y - x)) := by abel
  refine ⟨fun x => f (-x), -(c + y), comp_neg_mem_thetaFunctions peak.mem, ?_,
    Set.forall_mem_image.2 fun x hx => ?_⟩
  · simpa only [mirror, neg_neg, sub_sub_cancel] using peak.ne_zero
  · simpa only [canonicalNorm, mirror, neg_neg, sub_sub_cancel, QuadraticMap.map_neg] using
      peak.le _ ⟨y - x, sub_mem hy hx, rfl⟩

/-- Let `M` be even and `d(M x) ≥ d(M y) + ε` for all `x` in `A`. Then some theta function of order
`M²` has a peak of gain `ε` at `y` over `A`. Here `d` is the local height difference of level two:
up to a constant, the canonical minus the naive local height. The function is
`x ↦ θ(M x)`, for the theta function `θ` of level two that is largest at `M y`. -/
theorem exists_isPeakSection_of_localHeightDiff_le (even : Even M)
    (le : ∀ x ∈ A, ε + τ.localHeightDiff w 2 (M • y) ≤ τ.localHeightDiff w 2 (M • x)) :
    ∃ g, τ.IsPeakSection w (M ^ 2) g y A ε := by
  -- Take `g x = θ(M x)`. Its canonical norm is at most `exp (n x)`, with equality at `y`.
  obtain ⟨c, largest⟩ := τ.exists_apply_unitaryThetaVector_eq_exp_logMaxTheta w even_two (M • y)
  let g (x) := τ.thetaBasis M x (c.raiseLevel M)
  have g_eq (x) : g x = τ.unitaryThetaVector 2 (M • x) c :=
    τ.unitaryThetaVector_raiseLevel even.two_dvd ..
  let n (x) := τ.logMaxTheta w 2 (M • x) - (M ^ 2 : ℕ) * τ.canonicalLocalHeight w x
  refine ⟨g, thetaBasis_mem_thetaFunctions even _, w.pos_iff.1 ?_, fun x hx => ?_⟩
  · rw [g_eq, largest]
    positivity
  -- As `q(M x) = M² q(x)`, the exponent `n x` is a constant minus `d(M x)`.
  have n_eq (x) : n x = τ.logThetaBound w - τ.localHeightDiff w 2 (M • x) := by
    rw [localHeightDiff, QuadraticMap.map_nsmul_eq]
    grind
  calc _ ≤ Real.exp (n x) := by
        grw [canonicalNorm, g_eq, apply_unitaryThetaVector_le_exp_logMaxTheta, Real.exp_sub]
    _ ≤ Real.exp (-ε + n y) := by
        gcongr
        linarith [n_eq x, n_eq y, le x hx]
    _ = _ := by rw [Real.exp_add, canonicalNorm, g_eq, largest, Real.exp_sub]

/-- **Translation by the theorem of the square.** Let `M` be even, let the canonical norm of `f`, of
order `M²`, be `e^ε` times larger at `a + y` than on `a + A` (`IsPeakSection`). Then for some `g`
the product `f(a + x) g(a - x)` is a theta function of order `2 M²` whose canonical norm is
`e^(ε - E)` times larger at `y` than on `A`. Here `E = localHeightError` measures the gap between
canonical and naive local height. -/
theorem IsPeakSection.exists_isPeakSection_translate {a}
    (hf : τ.IsPeakSection w (M ^ 2) f (a + y) ((a + ·) '' A) ε) (even : Even M) :
    ∃ g : _ → ℂ, τ.IsPeakSection w (2 * M ^ 2) (fun x => f (a + x) * g (a - x)) y A
      (ε - τ.localHeightError w 2) := by
  -- Let `g` be nowhere much larger than at `a - y`.
  obtain ⟨g, hg⟩ : ∃ g, τ.IsPeakSection w (M ^ 2) g (a - y) .univ (-τ.localHeightError w 2) :=
    exists_isPeakSection_of_localHeightDiff_le even fun x _ => by
      grw [τ.localHeightDiff_le_localHeightError w (M • (a - y)) even_two, neg_add_cancel,
        ← τ.localHeightDiff_nonneg w _ even_two]
  have square : (fun x => f (a + x) * g (a - x)) ∈ τ.thetaSpace (2 * M ^ 2) := by
    simpa only [thetaSpace, mul_smul, div_one] using
      add_mul_sub_mem_thetaFunctions (by simp [-nsmul_eq_mul]) hf.mem hg.mem a
  refine ⟨g, square, mul_ne_zero hf.ne_zero hg.ne_zero, fun x hx => ?_⟩
  -- By the parallelogram law the canonical norms multiply, up to a constant factor.
  have product (x) : τ.canonicalNorm w (2 * M ^ 2) (fun x => f (a + x) * g (a - x)) x =
      τ.canonicalNorm w (M ^ 2) f (a + x) * τ.canonicalNorm w (M ^ 2) g (a - x) *
        Real.exp (M ^ 2 * (2 * τ.canonicalLocalHeight w a)) := by
    simp only [canonicalNorm, div_mul_div_comm, ← Real.exp_add, ← mul_add,
      QuadraticMap.map_add_add_map_sub]
    simp [mul_add, Real.exp_add, field]
  grw [product, product, hf.le _ ⟨x, hx, rfl⟩, hg.le (a - x) trivial, sub_eq_add_neg ε, neg_add,
    Real.exp_add, mul_mul_mul_comm, mul_assoc]

/-! ### Minors -/

variable (τ D r) in
/-- A nonzero `r × r` determinant of values of theta functions of order `D`, like an interpolation
determinant. It is given by functions (the rows) and points of the torus (the columns). The
functions are normalised: they obey the same bound as the functions `thetaBasis M` of order `M²`,
which are the example. -/
structure ThetaMinor where
  /-- The points, one for each column. -/
  point : Fin r → ι ⊕ ι → ℝ
  /-- The functions, one for each row, as the matrix of their values at all points. -/
  fn : Matrix (Fin r) (ι ⊕ ι → ℝ) ℂ
  mem (i) : fn i ∈ τ.thetaSpace D
  /-- The canonical norms of the functions are at most `exp logThetaBound` at every place. -/
  canonicalNorm_le (w : AbsoluteValue ℂ ℝ) (i x) :
    τ.canonicalNorm w D (fn i) x ≤ Real.exp (τ.logThetaBound w)
  det_ne_zero : fn.maximalMinor point ≠ 0

variable (τ D A) in
/-- The rank on `A`: the dimension of the space of restrictions to `A` of theta functions of order
`D`. -/
def thetaRank : ℕ := finrank ℂ ((τ.thetaSpace D).map (.funLeft ℂ ℂ ((↑) : A → _)))

/-- The rank in order `M²` is at most `M ^ (2 g)`, with `g` the dimension of the torus. -/
theorem thetaRank_le : τ.thetaRank (M ^ 2) A ≤ M ^ (2 * Fintype.card ι) := by
  grw [thetaRank, finrank_map_le, finrank_thetaSpace_le, pow_mul]

/-- The logarithm of the rank in order `M²` is at most `2 g M`, with `g` the dimension. -/
theorem log_thetaRank_le : Real.log (τ.thetaRank (M ^ 2) A) ≤ 2 * Fintype.card ι * M := by
  obtain zero | pos := (τ.thetaRank (M ^ 2) A).eq_zero_or_pos
  · simpa [zero] using by positivity
  grw [thetaRank_le, Nat.cast_pow, Real.log_pow, Real.log_le_self M.cast_nonneg, Nat.cast_mul,
    Nat.cast_two]

/-- For even `M` the rank in order `M²` on a group is positive, as the basis functions have no
common zero. -/
theorem thetaRank_pos (even : Even M) : 0 < τ.thetaRank (M ^ 2) Z :=
  have ⟨f, hf, ne⟩ := (τ.isAmpleFamily_thetaBasis even).exists_apply_ne_zero 0
  one_le_finrank_iff.2 <| (Submodule.ne_bot_iff _).2
    ⟨_, ⟨f, hf, rfl⟩, Function.ne_iff.2 ⟨⟨0, zero_mem Z⟩, ne⟩⟩

/-- If every theta function of order `D` that vanishes on `A` vanishes on `B`, then the rank on `B`
is at most the rank on `A`. -/
theorem thetaRank_le_thetaRank [NeZero D]
    (zero : ∀ f ∈ τ.thetaSpace D, (∀ x ∈ A, f x = 0) → ∀ z ∈ B, f z = 0) :
    τ.thetaRank D B ≤ τ.thetaRank D A := by
  -- The rank on a set is the codimension of the space `W` of the functions that vanish on it.
  let W (A : Set (ι ⊕ ι → ℝ)) := τ.thetaSpace D ⊓ (LinearMap.funLeft ℂ ℂ ((↑) : A → _)).ker
  have codim (A) : τ.thetaRank D A + finrank ℂ (W A) = finrank ℂ (τ.thetaSpace D) :=
    finrank_map_add_finrank_inf_ker ..
  have le : W A ≤ W B := fun f ⟨hf, on_A⟩ =>
    ⟨hf, funext fun z => zero f hf (congrFun on_A ⟨·, ·⟩) z z.2⟩
  linarith [codim A, codim B, finrank_mono le]

/-- If `T` has fewer points than the rank in order `D` on `B`, then some theta function of this
order vanishes on `T` but not on `B`. -/
theorem exists_apply_ne_zero_of_card_lt [NeZero D] (few : T.card < τ.thetaRank D B) :
    ∃ f ∈ τ.thetaSpace D, (∀ x ∈ T, f x = 0) ∧ ∃ z ∈ B, f z ≠ 0 := by
  by_contra! zero
  have le : τ.thetaRank D T ≤ T.card := (finrank_le _).trans_eq (by simp)
  exact few.not_ge ((thetaRank_le_thetaRank zero).trans le)

/-- For even `M` there are minors of order `M²` with points in `A` of each size up to the rank on
`A`. -/
theorem exists_thetaMinor_of_le_thetaRank (even : Even M) (le : r ≤ τ.thetaRank (M ^ 2) A) :
    ∃ X : τ.ThetaMinor (M ^ 2) r, ∀ b, X.point b ∈ A := by
  -- Take that many basis functions `I i` that are independent on `A`.
  rw [thetaRank, ← span_thetaBasis even, map_span, ← Set.range_comp] at le
  set restrictions := Set.range _
  have := Module.Finite.span_of_finite ℂ restrictions.toFinite
  obtain ⟨v, mem, -, independent⟩ := exists_fun_fin_finrank_span_eq ℂ restrictions
  choose I eq using fun i => mem (.castLE le i)
  have on_A : LinearIndependent ℂ fun i (x : A) => τ.thetaBasis M x (I i) := by
    simpa only [Function.comp_def, ← eq] using! independent.comp _ (Fin.castLE_injective le)
  obtain ⟨x, det_ne⟩ := linearIndependent_iff_exists_det_ne_zero.1 on_A
  have norm_le (w : AbsoluteValue ℂ ℝ) (i z) :
      τ.canonicalNorm w (M ^ 2) (τ.thetaBasis M · (I i)) z ≤ Real.exp (τ.logThetaBound w) := by
    grw [canonicalNorm, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add, thetaBasis,
      apply_unitaryThetaVector_le, QuadraticMap.map_nsmul_eq, Nat.cast_pow]
  exact ⟨⟨(x ·), of fun i z => τ.thetaBasis M z (I i),
    fun _ => thetaBasis_mem_thetaFunctions even _, norm_le, det_ne⟩, fun b => (x b).2⟩

namespace ThetaMinor

variable (X : τ.ThetaMinor D r)

variable (w) in
/-- The deficit of the minor at `w`: the logarithm of the trivial bound for the determinant divided
by its absolute value. It measures how nearly dependent the columns are. The determinant has at most
`r ^ r` terms, which counts only if `w` is archimedean, and the entries in the column of a point `x`
have logarithmic size at most `D` times the canonical local height of `x` plus the constant
`logThetaBound`. -/
def deficit : ℝ :=
  ∑ b, (Real.log r * w.arch + τ.logThetaBound w + D * τ.canonicalLocalHeight w (X.point b)) -
    Real.log (w (X.fn.maximalMinor X.point))

/-- **Product formula for a minor.** Let `τ` have algebraic moduli, and let the `r` points of `X`
have canonical height at most `t`. Then the average of its deficit over the places is at most
`r (log r + heightDiffBound + D t)`. Here `heightDiffBound` bounds the difference of the naive and
the canonical height, and the average is taken in the sense of `arithmeticPlaces.DegreeLE`. -/
theorem degreeLE_deficit (hτ : τ.HasAlgebraicModuli) {t : ℝ}
    (low : ∀ b, τ.CanonicalHeightLE (X.point b) t) :
    arithmeticPlaces.DegreeLE X.deficit (r * (Real.log r + τ.heightDiffBound + D * t)) := by
  -- Add up the bounds for the columns; the logarithm of the determinant itself has average zero.
  have column (b) : arithmeticPlaces.DegreeLE (fun w => Real.log r * w.arch + τ.logThetaBound w +
      D * τ.canonicalLocalHeight w (X.point b)) (Real.log r + τ.heightDiffBound + D * t) :=
    ((degreeLE_mul_arch _).add (degreeLE_heightDiffBound hτ).1).add
      ((low b).const_mul _)
  exact ((PlaceSystem.DegreeLE.sum column .univ).sub_log _).trans_le (by simp [mul_add])

/-- The deficit is not negative, as the trivial bound for the determinant holds. -/
theorem deficit_nonneg : 0 ≤ X.deficit w := by
  -- An entry in the column of `x` is at most `exp (logThetaBound + D q(x))`, by `canonicalNorm_le`.
  -- Bound the determinant by its largest term.
  rw [deficit, sub_nonneg, Real.log_le_iff_le_exp (w.pos X.det_ne_zero), maximalMinor]
  grw [w.det_le_exp fun i b => by
      simpa only [Real.exp_add, ← div_le_iff₀ (Real.exp_pos _)] using! X.canonicalNorm_le w i _,
    Nat.factorial_le_pow]
  simp [Finset.sum_add_distrib, add_comm, add_assoc, mul_comm, mul_left_comm]

variable [NeZero D]

/-- **Interpolation by Cramer's rule.** Let the `r` points of `X` lie in a set `A` on which the
theta functions of order `D` span a space of dimension at most `r` (`thetaRank`). Then the value of
such a function at a point `y` of `A` is a combination of its values at the points of `X`. The
coefficient of a point is the determinant with `y` in its place, divided by that of `X`. -/
theorem maximalMinor_mul_apply (rank_le : τ.thetaRank D A ≤ r) (mem : ∀ b, X.point b ∈ A)
    (hf : f ∈ τ.thetaSpace D) (hy : y ∈ A) : X.fn.maximalMinor X.point * f y =
      ∑ b, f (X.point b) * X.fn.maximalMinor (Function.update X.point b y) := by
  -- The `r` functions of `X` are independent on `A`, so they span the space of restrictions.
  let θ (i) (z : A) := X.fn i z
  have independent : LinearIndependent ℂ θ :=
    linearIndependent_iff_exists_det_ne_zero.2 ⟨fun b => ⟨_, mem b⟩, X.det_ne_zero⟩
  have spans : span ℂ (.range θ) = (τ.thetaSpace D).map (.funLeft ℂ ℂ (↑)) :=
    eq_of_le_of_finrank_le (span_le.2 (Set.range_subset_iff.2 fun i => ⟨_, X.mem i, rfl⟩))
      (by simpa [finrank_span_eq_card independent] using! rank_le)
  obtain ⟨α, expand⟩ := (mem_span_range_iff_exists_fun ℂ).1 (spans.ge ⟨f, hf, rfl⟩)
  have value {z} (hz : z ∈ A) : f z = (α ᵥ* X.fn) z := by
    simpa [vecMul_eq_sum] using! (congrFun expand ⟨z, hz⟩).symm
  -- The new determinants are entries of `adj B * X.fn`, for the matrix `B` of the minor.
  let B := X.fn.submatrix id X.point
  calc B.det * f y = (α ᵥ* B ᵥ* (B.adjugate * X.fn)) y := by
        simp [← Matrix.mul_assoc, mul_adjugate, vecMul_smul, value hy]
    _ = _ := by
        simp only [value (mem _), ← adjugate_submatrix_mul_apply_eq_maximalMinor]
        rfl

/-- **Exchange of a point.** Let the `r` points of the minor `X` lie in `S`, and let `y` and `S` lie
in a set `A` on which the theta functions of order `D` span a space of dimension at most `r`
(`thetaRank`). Let the canonical norm of such a function be `e^ε` times larger at `y` than on `S`
(`IsPeakSection`). Then some minor of the same size, with points in `S ∪ {y}`, has a
`deficit` that is lower by at least `ε`, or `ε - log r` if `w` is archimedean. In the proof `y`
takes the place of one point. -/
theorem exists_exchange {S} (rank_le : τ.thetaRank D A ≤ r) (subset : insert y S ⊆ A)
    (mem : ∀ b, X.point b ∈ S) (peak : τ.IsPeakSection w D f y S ε) :
    ∃ Y : τ.ThetaMinor D r, (∀ b, Y.point b ∈ insert y S) ∧
      Y.deficit w + ε ≤ X.deficit w + Real.log r * w.arch := by
  -- Interpolate `f y`, and take the largest term. The tuple `new b` has `y` as its `b`-th point.
  let det := X.fn.maximalMinor
  let new (b) := Function.update X.point b y
  let term (b) := f (X.point b) * det (new b)
  have expand : ∑ b, term b = det X.point * f y :=
    (X.maximalMinor_mul_apply rank_le (subset <| .inr <| mem ·) peak.mem (subset (.inl rfl))).symm
  have ne : det X.point * f y ≠ 0 := mul_ne_zero X.det_ne_zero peak.ne_zero
  obtain ⟨b, -, largest⟩ := Finset.univ.exists_max_image (w <| term ·)
    (Finset.nonempty_of_sum_ne_zero (expand.trans_ne ne))
  have le : w (det X.point * f y) ≤ r ^ w.arch * w (term b) := by
    simpa [expand] using w.sum_le_card_pow_arch_mul (w.nonneg _) largest
  obtain ⟨f_ne, det_ne⟩ : f (X.point b) ≠ 0 ∧ det (new b) ≠ 0 :=
    mul_ne_zero_iff.1 fun zero : term b = 0 => (w.pos ne).not_ge (by simpa [zero] using le)
  refine ⟨{ X with point := new b, det_ne_zero := det_ne },
    fun i => by by_cases eq : i = b <;> simp [new, eq, mem], ?_⟩
  -- Take logarithms. In this term `f` is small, so the new determinant is large.
  let L (z) := Real.log (w z)
  let q (x) := D * τ.canonicalLocalHeight w x
  have large : L (det X.point) + L (f y) ≤
      w.arch * Real.log r + (L (f (X.point b)) + L (det (new b))) := by
    simpa [term, Real.log_mul, mul_ne_zero_iff.1 ne, f_ne, det_ne, b.pos.ne'] using
      Real.log_le_log (w.pos ne) le
  have small : L (f (X.point b)) - q (X.point b) ≤ -ε + (L (f y) - q y) := by
    simpa [Real.log_mul, Real.log_div, f_ne, peak.ne_zero] using
      Real.log_le_log (div_pos (w.pos f_ne) (Real.exp_pos _)) (peak.le _ (mem b))
  -- In the trivial bound only the column `b` changes.
  have same (i : {i // i ≠ b}) : new b i = X.point i := Function.update_of_ne i.2 ..
  have changed : new b b = y := Function.update_self ..
  simp only [deficit, Fintype.sum_eq_add_sum_subtype_ne _ b, same, changed]
  linarith

/-- **Repeated exchange.** Let the `r` points of the minor `X` lie in a subset `S` of `A`, where the
theta functions of order `D` span a space of dimension at most `r` on `A` (`thetaRank`). For each
set `T` of fewer than `n` points, let the canonical norm of such a function be `e^ε` times larger
at some point of `A` than on `S ∪ T` (`IsPeakSection`). Then `X` is small: the logarithm of the
factor by which it falls below its entrywise bound (`deficit`) is at least `n ε`, or `n (ε - log r)`
if `w` is archimedean. -/
theorem mul_le_deficit {S n} (rank_le : τ.thetaRank D A ≤ r) (subset : S ⊆ A)
    (mem : ∀ b, X.point b ∈ S) (peaks : ∀ T : Finset (ι ⊕ ι → ℝ), T.card < n →
      ∃ y ∈ A, ∃ f, τ.IsPeakSection w D f y (S ∪ T) ε) :
    n * (ε - Real.log r * w.arch) ≤ X.deficit w := by
  -- Bring in a peak `y` over `S`, add it to `S`, and repeat. The last deficit is not negative.
  classical
  induction n generalizing X S with
  | zero => simpa using X.deficit_nonneg
  | succ n ih =>
    obtain ⟨y, hy, f, peak⟩ := peaks ∅ n.succ_pos
    have larger : insert y S ⊆ A := Set.insert_subset hy subset
    obtain ⟨Y, points, drop⟩ := X.exists_exchange rank_le larger mem (by simpa using peak)
    have rest : n * (ε - Real.log r * w.arch) ≤ Y.deficit w :=
      ih Y larger points fun T few => by
        simpa [Set.insert_union] using peaks (insert y T) (by grw [Finset.card_insert_le, few])
    push_cast
    linarith

end ThetaMinor

/-- **Product of two translated peaks.** Let `M` be even and `A` a subset of the group `Γ`. For some
`c` let a theta function of order `M²` be `e^ε` times larger at `c + y` than on `c + Γ`, in
canonical norm at `w`. Let another one, `f`, vanish on `a + B` but not at `a + y`, and be at least
as large at `a + y` as on `a + A`. Then some theta function of order `(2 M)²` is `e^(ε - 2 E)`
times larger at `y` than on `A ∪ B`. Here `E = localHeightError` is the cost of one translation. -/
theorem HasPeakOverCoset.exists_isPeakSection_union (far : τ.HasPeakOverCoset w (M ^ 2) Γ y ε)
    (even : Even M) (subset : A ⊆ Γ) (f : _ → ℂ) (a) (zero : ∀ x ∈ B, f (a + x) = 0)
    (largest : τ.IsPeakSection w (M ^ 2) f (a + y) ((a + ·) '' A) 0) :
    ∃ F, τ.IsPeakSection w ((2 * M) ^ 2) F y (A ∪ B) (ε - 2 * τ.localHeightError w 2) := by
  -- Move both peaks to `y`, at the cost `E` each, and multiply.
  set E := τ.localHeightError w 2
  obtain ⟨s, c, peak⟩ := far
  obtain ⟨g, f_moved⟩ := largest.exists_isPeakSection_translate even
  obtain ⟨g', s_moved⟩ := peak.exists_isPeakSection_translate even
  let F (x) := f (a + x) * g (a - x) * (s (c + x) * g' (c - x))
  have product : τ.IsPeakSection w (2 * M ^ 2 + 2 * M ^ 2) F y A (0 - E + (ε - E)) :=
    f_moved.mul (s_moved.mono fun x hx _ => subset hx)
  refine ⟨F, .mono ?_ fun x hx ne => hx.resolve_right fun hx => ne (by simp [F, zero x hx])⟩
  convert product using 1 <;> ring

/-- **A peak over a coset survives a few more points.** Let `M` be even, and for some `c` let a
theta function of order `M²` be `e^ε` times larger at `c + ξ` than on `c + Γ`, in canonical norm at
`w`. Let the group `Z` contain `Γ` and `ξ`, and let `A ⊆ Γ` be finite. Restrict the functions of
this order to `Γ`, and let `T` have less than half as many points as the dimension of this space
(`thetaRank`). Then some theta function of order `(2 M)²` is `e^(ε - 2 E)` times larger at a point
of `Z` than on `A ∪ T`. Here `E = localHeightError` is the cost of one translation. -/
theorem HasPeakOverCoset.exists_isPeakSection (coset : τ.HasPeakOverCoset w (M ^ 2) Γ ξ ε)
    (even : Even M) (le : Γ ≤ Z) (hξ : ξ ∈ Z) (finite : A.Finite) (subset : A ⊆ Γ)
    (few : 2 * T.card < τ.thetaRank (M ^ 2) Γ) :
    ∃ y ∈ Z, ∃ F, τ.IsPeakSection w ((2 * M) ^ 2) F y (A ∪ T) (ε - 2 * τ.localHeightError w 2) := by
  -- Some `u` vanishes on `T` and on `ξ + T`, but not at a point `z` of `Γ`.
  classical
  obtain ⟨u, hu, zero, z, hz, ne⟩ := exists_apply_ne_zero_of_card_lt
    (T := T ∪ T.image (ξ + ·)) (by grw [Finset.card_union_le, Finset.card_image_le, ← two_mul, few])
  -- Among `z` and the points of `A` and `ξ + A`, take the one at which `u` is largest.
  obtain ⟨p, hp | ⟨x, hx, rfl⟩, largest⟩ := exists_isPeakSection_zero w
    ((finite.insert z).union (finite.image (ξ + ·))) hu (.inl (.inl rfl)) ne
  · -- If it is a point `p` of `Γ`, then `u(ξ + ·)` is largest at `p - ξ`.
    replace hp : p ∈ Γ := Set.insert_subset hz subset hp
    exact ⟨p - ξ, sub_mem (le hp) hξ, (coset.sub hp).exists_isPeakSection_union even subset u ξ
      (by simp +contextual [zero]) (by simpa using largest.mono fun _ mem _ => .inr mem)⟩
  · -- Else it is `ξ + x = x - (0 - ξ)`, with `x` in `Γ`. Take `u` itself.
    have far : τ.HasPeakOverCoset w (M ^ 2) Γ (ξ + x) ε := by
      simpa [add_comm] using (coset.sub Γ.zero_mem).sub (subset hx)
    exact ⟨ξ + x, add_mem hξ (le (subset hx)), far.exists_isPeakSection_union even subset u 0
      (by simp +contextual [zero]) (by simpa using largest.mono fun _ mem _ => .inl (.inr mem))⟩

end SiegelSpace

end
