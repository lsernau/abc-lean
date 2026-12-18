import Lib.Birational.LinearSystem
import Lib.CommAlg.Etale.UnramifiedNormal
import Lib.CommAlg.Localization.AdjoinInv
import Lib.CommAlg.Submodule.Pow
import Lib.Elimination.Root.Basic
import Lib.Elimination.Variety.Noether
import Lib.Field.LinearDisjointness.RegularExtension
import Lib.Field.Transcendence.Basis
import Lib.LinearAlgebra.Subspace.Coordinates
import Lib.Valuation.Ball
import Lib.Valuation.Discrete.Order
import Lib.Valuation.Gauss.Family

/-!
# Growth of the spaces of functions with bounded poles

This file proves the estimate `h⁰(m D) = O(mⁿ)` in the language of valuations, without a model. Let
`K / k` be a function field of dimension `n` in characteristic zero. For a finite family `x` in `K`,
the space `polesLE k x m` consists of the functions whose pole at every valuation ring over `k` is
at most `m` times the largest pole of the `x i`.

These spaces have dimension `O(mⁿ)` (`exists_finrank_polesLE_le`): the coordinates of their members
over a purely transcendental subfield are traces, and so, up to a denominator, polynomials of degree
`O(m)`. The same proof works over a normal noetherian domain `A` with the fraction field `k`; it
shows that `polesLE A x m` is a finite module, as `Lib.NodalModel.Sections` needs for sections on a
proper model. Conversely, if subsets of the spaces span dimension at least `c mⁿ` for infinitely
many `m`, with `c > 0`, then `K` is algebraic over the ratios of one of these subsets
(`exists_isAlgebraic_fieldOfRatios`). This links the two definitions of a big divisor, by growth and
by generically finite maps (`Lib.Scheme.SmoothProper.Presentation`).

Reference: Lazarsfeld, *Positivity in Algebraic Geometry I*, 2004.
-/

open Filter IntermediateField MvPolynomial Module Set Submodule

namespace FunctionField

variable {A k K σ τ : Type*} [CommRing A] [Field K] [Algebra A K] {x : σ → K} {y : τ → K} {a : K}
  {m : ℕ}

/-! ### The filtration by poles -/

variable (A x m) in
/-- The functions whose poles are at most `m` times those of the family `x`: at each valuation ring
`O` over `A`, if `γ ∈ O` multiplies all `x i` into `O`, then `γ ^ m` multiplies the function into
`O`. For the variables `x` of a rational function field over a field `A` these are the polynomials
of degree at most `m`. -/
def polesLE : Submodule A K where
  carrier := {a
    | ∀ O : ValuationSubring K, O.IsOver A → ∀ γ ∈ O, (∀ i, γ * x i ∈ O) → γ ^ m * a ∈ O}
  zero_mem' := by simp
  add_mem' ha hb O hO γ hγ cancels :=
    mul_add (γ ^ m) .. ▸ add_mem (ha O hO γ hγ cancels) (hb O hO γ hγ cancels)
  smul_mem' c _ ha O hO γ hγ cancels :=
    mul_smul_comm c (γ ^ m) _ ▸ hO.toSubalgebra.smul_mem (ha O hO γ hγ cancels) c

theorem one_mem_polesLE : 1 ∈ polesLE A x m := fun _ _ _ hγ _ ↦ by simpa using pow_mem hγ m

/-- The bounds `m` on the poles add up in products. -/
instance : SetLike.GradedMonoid (polesLE A x) where
  one_mem := one_mem_polesLE
  mul_mem _ _ _ _ ha hb O hO γ hγ cancels := by
    simpa only [pow_add, mul_mul_mul_comm] using
      mul_mem (ha O hO γ hγ cancels) (hb O hO γ hγ cancels)

theorem polesLE_mono : Monotone (polesLE A x) := monotone_nat_of_le_succ fun _ _ ha ↦ by
  simpa using SetLike.mul_mem_graded ha (one_mem_polesLE (m := 1))

/-- A family allows at least the poles of a subfamily. -/
theorem polesLE_comp_le (e : τ → σ) : polesLE A (x ∘ e) m ≤ polesLE A x m :=
  fun _ ha O hO γ hγ cancels ↦ ha O hO γ hγ (cancels <| e ·)

theorem pow_mem_polesLE (i : σ) : x i ^ m ∈ polesLE A x m :=
  fun _ _ γ _ cancels ↦ mul_pow γ .. ▸ pow_mem (cancels i) m

theorem self_mem_polesLE (i : σ) : x i ∈ polesLE A x 1 := pow_one (x i) ▸ pow_mem_polesLE i

/-- A polynomial of degree at most `m` in `x` has at most `m` times the poles of `x`. -/
theorem aeval_mem_polesLE {P : MvPolynomial σ A} (degree : P.totalDegree ≤ m) :
    aeval x P ∈ polesLE A x m :=
  aeval_mem_of_mem_weightLE _ polesLE_mono self_mem_polesLE
    (mem_weightLE_one_iff_totalDegree_le.2 degree)

/-- A function with poles only where `x` has poles is integral over `A[x]`. -/
theorem isIntegral_of_mem_polesLE (ha : a ∈ polesLE A x m) :
    IsIntegral (Algebra.adjoin A (range x)) a :=
  isIntegral_adjoin_iff_forall_valuationSubring.2 fun O hO subset ↦ by
    simpa using ha O hO 1 O.one_mem fun j ↦ by simpa using subset ⟨j, rfl⟩

/-- Let `g` and the `g * y i` have at most `e` times the poles of `x`. If `a` has at most `m` times
the poles of `y`, then `g ^ m * a` has at most `e * m` times the poles of `x`. -/
theorem pow_mul_mem_polesLE {g : K} {e : ℕ} (hg : g ∈ polesLE A x e)
    (clears : ∀ i, g * y i ∈ polesLE A x e) (ha : a ∈ polesLE A y m) :
    g ^ m * a ∈ polesLE A x (e * m) := fun O hO γ hγ cancels ↦ by
  -- Where `γ` cancels the poles of `x`, the function `γᵉ g` cancels those of `y`.
  have on_y (i) : γ ^ e * g * y i ∈ O := mul_assoc _ g _ ▸ clears i O hO γ hγ cancels
  simpa only [mul_pow, pow_mul, mul_assoc] using ha O hO _ (hg O hO γ hγ cancels) on_y

/-- A function lies in `polesLE A x m` if at each valuation ring over `A` its value is at most that
of some member of this space. -/
theorem mem_polesLE_of_forall_valuation_le
    (h : ∀ O : ValuationSubring K, O.IsOver A → ∃ g ∈ polesLE A x m,
      O.valuation a ≤ O.valuation g) :
    a ∈ polesLE A x m := fun O hO γ hγ cancels ↦ by
  obtain ⟨g, hg, le⟩ := h O hO
  grw [← O.valuation_le_one_iff, map_mul, le, ← map_mul,
    O.valuation_le_one ⟨_, hg O hO γ hγ cancels⟩]

/-- Let `a` have at most `m` times the poles of `x` at a valuation `v`: if `β` and the `β xᵢ` are
regular, so is `β^m a`. If `v` is at most `γ` on `1` and `x`, then it is at most `γ ^ m` on `a`. -/
theorem valuation_le_pow_of_poles_le [Finite σ] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (ha : ∀ β ∈ v.valuationSubring, (∀ i, β * x i ∈ v.valuationSubring) →
      β ^ m * a ∈ v.valuationSubring) {γ : Γ} (hγ : 1 ≤ γ) (le : ∀ i, v (x i) ≤ γ) :
    v a ≤ γ ^ m := by
  -- The inverse of a largest member `c` of `1, x` cancels the poles.
  obtain ⟨o, largest⟩ := Finite.exists_max fun o : Option σ ↦ v (o.elim 1 x)
  set c := o.elim 1 x
  have pos : 0 < v c := (largest none).trans_lt' (by simp)
  have cancels (o : Option σ) : c⁻¹ * o.elim 1 x ∈ v.valuationSubring := by
    simpa [inv_mul_le_iff₀ pos] using largest o
  have regular : c⁻¹ ^ m * a ∈ v.valuationSubring :=
    ha _ (by simpa using cancels none) (cancels <| some ·)
  calc v a ≤ v c ^ m := by simpa [inv_mul_le_iff₀, pos] using regular
    _ ≤ γ ^ m := pow_le_pow_left' (by cases o <;> simp [c, hγ, le]) m

/-- **Cauchy's bound.** If the coefficients of a polynomial lie in `polesLE A x m`, so does the
product of the leading coefficient with any root. -/
theorem leadingCoeff_mul_mem_polesLE {p : Polynomial K} (mem : ∀ i, p.coeff i ∈ polesLE A x m)
    (root : p.IsRoot a) : p.leadingCoeff * a ∈ polesLE A x m :=
  mem_polesLE_of_forall_valuation_le fun O _ ↦ by
    -- The value of the product is at most that of a largest coefficient.
    obtain ⟨_, ⟨i, rfl⟩, largest⟩ :=
      exists_max_image _ O.valuation p.coeff.finite_range (range_nonempty _)
    have le : O.valuation p.leadingCoeff * O.valuation a ≤ O.valuation (p.coeff i) :=
      O.valuation.map_leadingCoeff_mul_root_le (φ := .id K) (largest _ ⟨·, rfl⟩) root
    exact ⟨_, mem i, (map_mul ..).trans_le le⟩

open Size in
/-- **Common denominators.** Let `n` functions `y i` be roots of polynomials of size (degree and
logarithmic height) `g` in the constants `S` and the functions `x`, and let `n g ≤ d`. Some
polynomial `H ≠ 0` of size `d` in `S` and `x`, and the products `H * y i`, have at most `d` times
the poles of `x`. -/
theorem _root_.Size.exists_mul_mem_polesLE_of_mem_smallPolyRoots [Fintype τ] {S : Set A} {g d : ℕ}
    (hy : ∀ i, y i ∈ smallPolyRoots g (algebraMap A K '' S ∪ range x))
    (le : Fintype.card τ * g ≤ d) :
    ∃ H ∈ smallPolyValues d (algebraMap A K '' S ∪ range x), H ≠ 0 ∧ H ∈ polesLE A x d ∧
      ∀ i, H * y i ∈ polesLE A x d := by
  -- They are roots of one small polynomial `Q`, whose coefficients have poles of small order. By
  -- Cauchy's bound so have the roots times the leading coefficient.
  obtain ⟨Q, small, ne, root⟩ :=
    exists_forall_isRoot_of_mem_smallPolyRoots (I := .univ) (fun i _ ↦ hy i) le
  have coeff (i) : Q.coeff i ∈ smallPolyValues d (algebraMap A K '' S ∪ range x) :=
    polynomial_coeff_mem_smallPolyValues small i
  have bounded (i) : Q.coeff i ∈ polesLE A x d := by
    obtain ⟨P, hP, eq⟩ := mem_smallPolyValues_iff_exists_aeval.1 (coeff i)
    exact eq ▸ aeval_mem_polesLE (totalDegree_le_of_mem_smallPolysOver hP)
  exact ⟨_, coeff _, Polynomial.leadingCoeff_ne_zero.2 ne, bounded _,
    fun i ↦ leadingCoeff_mul_mem_polesLE bounded (root i (Finset.mem_univ i))⟩

open Size in
/-- For finitely many functions `y b` algebraic over `A[x]` there are a polynomial `P` with
`P(x) ≠ 0` and an `e` such that `P(x)` and all `P(x) * y b` have poles at most `e` times those of
`x`. -/
theorem exists_mul_mem_polesLE [Fintype τ]
    (hy : ∀ b, IsAlgebraic (Algebra.adjoin A (range x)) (y b)) :
    ∃ P : MvPolynomial σ A, aeval x P ≠ 0 ∧ ∃ e : ℕ, aeval x P ∈ polesLE A x e ∧
      ∀ b, aeval x P * y b ∈ polesLE A x e := by
  -- The `y b` are roots of polynomials of some size `g`, so they have a common denominator `H`,
  -- which is a polynomial in `x`.
  obtain ⟨g, size⟩ := exists_forall_mem_smallPolyRoots hy
  obtain ⟨H, small, ne, poles, clears⟩ := exists_mul_mem_polesLE_of_mem_smallPolyRoots size le_rfl
  obtain ⟨P, -, rfl⟩ := mem_smallPolyValues_iff_exists_aeval.1 small
  exact ⟨P, ne, _, poles, clears⟩

/-! ### Traces and growth

Let `A` be a normal domain with the fraction field `k`. The main case is `A = k`. For the growth
bounds `A` is noetherian and `k` has characteristic zero. -/

variable [Field k] [Algebra A k] [Algebra k K] [IsScalarTower A k K]

/-- Let `K` be finite over a subfield `F` that contains the family `ξ`. If a function has poles at
most `m` times those of `ξ`, so has its trace to `F`. -/
theorem trace_mem_polesLE {F : IntermediateField k K} [FiniteDimensional F K] {ξ : σ → F}
    (ha : a ∈ polesLE A (ξ · : σ → K) m) :
    Algebra.trace F K a ∈ polesLE A ξ m := fun O hO γ hγ cancels ↦ by
  -- Where `γ` cancels the poles of `ξ`, the function `γ ^ m a` is integral, and so is its trace.
  have integral : IsIntegral O (γ ^ m • a) := isIntegral_iff_forall_mem_valuationSubring.2
    fun V hV ↦ ha V (hV ⟨_, hO ·⟩) γ (hV ⟨γ, hγ⟩) fun j ↦ hV ⟨γ * ξ j, cancels j⟩
  simpa using O.isIntegral_iff_mem.1 (Algebra.isIntegral_trace (L := F) integral)

variable [IsDomain A] [IsIntegrallyClosed A] [IsFractionRing A k]

open scoped NNReal in
/-- In a rational function field `k(x)`, a function with poles at most `m` times those of the
variables `x` is a polynomial over `A` of degree at most `m`. -/
theorem exists_aeval_eq_of_mem_polesLE [Finite σ] (hx : AlgebraicIndependent k x)
    (top : adjoin k (range x) = ⊤)
    (ha : a ∈ polesLE A x m) : ∃ P : MvPolynomial σ A, P.totalDegree ≤ m ∧ aeval x P = a := by
  -- The function is integral over `A[x]`, so it is a polynomial `P`.
  classical
  obtain ⟨P, rfl⟩ : ∃ P : MvPolynomial σ A, aeval x P = a :=
    hx.exists_aeval_eq_of_isIntegral (isIntegral_of_mem_polesLE ha) (top.ge mem_top)
  -- Degrees add in products, and the degree of a sum is at most the larger degree. So
  -- `2 ^ totalDegree` is a valuation of polynomials.
  let norm : Valuation (MvPolynomial σ A) ℝ≥0 :=
    { toFun Q := if Q = 0 then 0 else 2 ^ Q.totalDegree
      map_zero' := by simp
      map_one' := by simp
      map_mul' Q R := by
        by_cases Q = 0 <;> by_cases R = 0 <;> simp [*, totalDegree_mul_of_isDomain, pow_add]
      map_add_le_max' Q R := by
        have := totalDegree_add Q R
        split_ifs <;> simp_all [pow_le_pow_iff_right₀] }
  -- It extends to a valuation `v` of `K`, the field of fractions of `B = A[x]`.
  replace hx : AlgebraicIndependent A x := hx.restrictScalars (IsFractionRing.injective A k)
  let B := Algebra.adjoin A (range x)
  have : IsFractionRing B K := B.isFractionRing_of_adjoin_eq_top top Algebra.subset_adjoin
  obtain ⟨v, extension⟩ := Valuation.exists_comap_eq_of_isFractionRing K
    (norm.comap (hx.aevalEquiv.symm : B →+* MvPolynomial σ A)) (by ext; simp [norm])
  have value (Q : MvPolynomial σ A) : v (aeval x Q) = norm Q := by
    simpa using congr($extension (hx.aevalEquiv Q))
  have le_iff (Q : MvPolynomial σ A) (n : ℕ) : v (aeval x Q) ≤ 2 ^ n ↔ Q.totalDegree ≤ n := by
    by_cases Q = 0 <;> simp [norm, pow_le_pow_iff_right₀, *]
  have constants : v.valuationSubring.IsOver A := fun c ↦ by simpa using le_iff (C c) 0
  have bound : v (aeval x P) ≤ 2 ^ m := valuation_le_pow_of_poles_le v (ha _ constants) one_le_two
    fun i ↦ by simpa using le_iff (X i) 1
  exact ⟨P, (le_iff P m).1 bound, rfl⟩

/-- Let `x` be a transcendence basis. If a function has at most `m` times the poles of `x`, then its
trace to `k(x)` is a polynomial in `x` over `A` of degree at most `m`. -/
theorem _root_.IsTranscendenceBasis.exists_aeval_eq_trace [Finite σ]
    (hx : IsTranscendenceBasis k x) [FiniteDimensional (adjoin k (range x)) K]
    (ha : a ∈ polesLE A x m) : ∃ P : MvPolynomial σ A, P.totalDegree ≤ m ∧
      aeval x P = Algebra.trace (adjoin k (range x)) K a := by
  -- The trace has bounded poles in the rational function field `F`, with the variables `ξ`.
  let F := adjoin k (range x)
  let ξ (i) : F := ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have poles : Algebra.trace F K a ∈ polesLE A ξ m := trace_mem_polesLE (ξ := ξ) ha
  obtain ⟨P, degree, trace⟩ := exists_aeval_eq_of_mem_polesLE (hx.1.of_comp (x := ξ) F.val)
    (adjoin_range_coord_eq_top k x) poles
  have value : aeval x P = (aeval ξ P : F) := (comp_aeval_apply ξ (F.val.restrictScalars A) P).symm
  exact ⟨P, degree, by rw [value, trace]⟩

variable [CharZero k] [IsNoetherianRing A]

/-- **Growth of sections**, explicit form. Let `x` be a transcendence basis of `n` members, and `b`
a basis over `k(x)` of `d` functions with at most `c` times the poles of `x`. Let `g ≠ 0` and the
`g * y i` have at most `e` times the poles of `x`. Then the functions with at most `m` times the
poles of `y` form a finite module of rank at most `d (e + c + 1)ⁿ (m + 1)ⁿ`. -/
theorem finrank_polesLE_le [Fintype σ] (hx : IsTranscendenceBasis k x) {c d e : ℕ}
    (b : Basis (Fin d) (adjoin k (range x)) K) (hb : ∀ i, b i ∈ polesLE A x c) {g : K} (ne : g ≠ 0)
    (hg : g ∈ polesLE A x e) (clears : ∀ i, g * y i ∈ polesLE A x e) (m : ℕ) :
    Module.Finite A (polesLE A y m) ∧ finrank A (polesLE A y m) ≤
      d * (e + c + 1) ^ Fintype.card σ * (m + 1) ^ Fintype.card σ := by
  -- Let `φ` combine the basis dual to `b' = gᵐ b` with polynomials in `x` of degree at most
  -- `e m + c`.
  have := b.finiteDimensional_of_finite
  let b' := Units.mk0 g ne ^ m • b
  let V := restrictTotalDegree σ A (e * m + c)
  let φ : (Fin d → V) →ₗ[A] K :=
    .lsum A _ A fun i ↦ .mulRight A (b'.traceDual i) ∘ₗ (aeval x).toLinearMap.domRestrict V
  have φ_apply (P) : φ P = ∑ i, aeval x (P i).1 * b'.traceDual i := by simp [φ]
  -- The power `gᵐ` clears the poles of a member `a`. Its coordinates are the traces of the
  -- `a b' i`, which are such polynomials.
  have le : polesLE A y m ≤ φ.range := fun a ha ↦ by
    have cleared (i) : a * b' i ∈ polesLE A x (e * m + c) := by
      simpa [b', Units.smul_def, mul_left_comm a, mul_assoc] using
        SetLike.mul_mem_graded (pow_mul_mem_polesLE hg clears ha) (hb i)
    choose P degree trace using fun i ↦ hx.exists_aeval_eq_trace (cleared i)
    use fun i ↦ ⟨P i, (mem_restrictTotalDegree ..).2 (degree i)⟩
    calc _ = ∑ i, b'.traceDual.repr a i • b'.traceDual i := by
          simp [φ_apply, trace, Algebra.smul_def]
      _ = a := b'.traceDual.sum_repr a
  -- Count the polynomials.
  have : Module.Free A V := .of_basis (basisRestrictSupport A _)
  have degree : e * m + c + 1 ≤ (e + c + 1) * (m + 1) := by grind
  refine ⟨.of_injective _ (inclusion_injective le), ?_⟩
  calc _ ≤ finrank A (Fin d → V) := (finrank_mono le).trans φ.finrank_range_le
    _ = d * finrank A V := by simp [finrank_pi_fintype]
    _ ≤ _ := by grw [finrank_restrictTotalDegree_le, degree, mul_pow, mul_assoc]

variable [Fintype τ] [Algebra.EssFiniteType k K] {n : ℕ} {z : Fin n → K}

variable (A y) in
/-- **Growth of sections.** Let `K / k` have transcendence degree `n`, and let `y` be a finite
family in `K`. There is a `C` such that for all `m > 0` the functions with poles at most `m` times
those of `y` form a finite `A`-module of rank at most `C mⁿ`. -/
theorem exists_finrank_polesLE_le (hz : IsTranscendenceBasis k z) : ∃ C : ℕ, ∀ m > 0,
    Module.Finite A (polesLE A y m) ∧ finrank A (polesLE A y m) ≤ C * m ^ n := by
  -- Clear the poles of `y` and of a basis `b` of `d` functions over `F = k(z)`.
  have := hz.finiteDimensional_adjoin
  let F := adjoin k (range z)
  let b := finBasis F K
  have := IsLocalization.isAlgebraic k (nonZeroDivisors A)
  have over_A : IsTranscendenceBasis A z := (Algebra.IsAlgebraic.isTranscendenceBasis_iff A k).2 hz
  obtain ⟨P, ne, e, poles, clears⟩ :=
    exists_mul_mem_polesLE (y := Sum.elim y b) fun _ ↦ over_A.isAlgebraic.isAlgebraic _
  -- The explicit form for the basis `P(z) b` gives `d (2 e + 1)ⁿ (m + 1)ⁿ`, and `m + 1 ≤ 2 m`.
  refine ⟨finrank F K * (e + e + 1) ^ n * 2 ^ n, fun m pos ↦ ?_⟩
  obtain ⟨finite, bound⟩ := finrank_polesLE_le (y := y) hz (Units.mk0 _ ne • b) (clears <| .inr ·)
    ne poles (clears <| .inl ·) m
  use finite
  grw [bound, Fintype.card_fin, show m + 1 ≤ 2 * m by omega, mul_pow, ← mul_assoc]

/-! ### Generically finite systems -/

omit [Algebra.EssFiniteType k K] [CharZero k] in
/-- If the spaces `U aʲ` with `j < m` lie in a space of dimension less than `m · dim U`, then `a` is
algebraic over the field of ratios of `U`. -/
theorem isAlgebraic_of_finrank_lt {U S : Submodule k K} [FiniteDimensional k U]
    [FiniteDimensional k S] (lt : finrank k S < m * finrank k U)
    (mem : ∀ f ∈ U, ∀ j < m, f * a ^ j ∈ S) : IsAlgebraic (fieldOfRatios k (U : Set K)) a := by
  -- By the count of dimensions there is a relation `∑ fⱼ aʲ = 0` with `fⱼ ∈ U` and some `fᵢ ≠ 0`.
  let φ : (Fin m → U) →ₗ[k] S := .lsum k _ k fun j ↦ .restrict (.mulRight k _) (mem · · j j.2)
  obtain ⟨f, kernel, ne⟩ := exists_mem_ne_zero_of_ne_bot
    (φ.ker_ne_bot_of_finrank_lt (by simpa [finrank_pi_fintype] using lt))
  have relation : ∑ j, f j * a ^ j.1 = 0 := by simpa [φ, Subtype.ext_iff] using! kernel
  obtain ⟨i, ne : f i ≠ 0⟩ := Function.ne_iff.1 ne
  -- Divide it by `fᵢ` to get a relation over the field of ratios, with `cᵢ = 1`.
  let c (j) : fieldOfRatios k (U : Set K) := ⟨f j / f i, div_mem_fieldOfRatios (f j).2 (f i).2⟩
  have divided : ∑ j, c j • a ^ j.1 = 0 := by
    simp [c, Algebra.smul_def, div_mul_eq_mul_div, ← Finset.sum_div, relation]
  -- If `a` were transcendental, its powers would be linearly independent.
  by_contra transcendental
  have independent : LinearIndependent _ fun j : Fin m ↦ a ^ j.1 :=
    (transcendental_iff_linearIndependent_pow.1 transcendental).comp _ Fin.val_injective
  have zero : c i = 0 := Fintype.linearIndependent_iff.1 independent c divided i
  simp [c, ne, Subtype.ext_iff] at zero

/-- **Maximal growth gives a generically finite map.** Let `K / k` have transcendence degree `n`.
Let the functions in `W m` have poles at most `m` times those of a finite family `y`, and span a
space of dimension at least `c mⁿ` for infinitely many `m`, where `c > 0`. Then some `W m` with
`m > 0` has a nonzero member, and `K` is algebraic over its field of ratios. -/
theorem exists_isAlgebraic_fieldOfRatios (hz : IsTranscendenceBasis k z) {W : ℕ → Set K}
    (hW : ∀ m : ℕ, W m ⊆ polesLE k y m) {c : ℝ} (hc : 0 < c)
    (big : ∃ᶠ m : ℕ in atTop, c * m ^ n ≤ finrank k (span k (W m))) :
    ∃ m, 0 < m ∧ (∃ g ∈ W m, g ≠ 0) ∧ Algebra.IsAlgebraic (fieldOfRatios k (W m)) K := by
  -- For some `m` the set `W m` spans a space of dimension `d`, while the space `S` of functions
  -- with poles at most `2 m` times those of `y` and `z` has dimension less than `m d`.
  let b := Sum.elim y z
  obtain ⟨C, growth⟩ := exists_finrank_polesLE_le k b hz
  obtain ⟨m, large, lt : (C * 2 ^ n : ℝ) < m * c⟩ := (big.and_eventually
    ((tendsto_natCast_atTop_atTop.atTop_mul_const hc).eventually_gt_atTop _)).exists
  have m_pos : 0 < m := Nat.cast_pos.1 (pos_of_mul_pos_left (lt.trans_le' (by positivity)) hc.le)
  let S := polesLE k b (m + m)
  obtain ⟨_, finrank_le : finrank k S ≤ C * (m + m) ^ n⟩ := growth (m + m) (by omega)
  set d := finrank k (span k (W m))
  have count : (finrank k S : ℝ) < m * d :=
    calc _ ≤ (C * 2 ^ n * m ^ n : ℝ) := by
          rw [mul_assoc, ← mul_pow, two_mul]
          exact_mod_cast finrank_le
      _ < m * c * m ^ n := by gcongr
      _ ≤ m * d := by grw [mul_assoc, large]
  have d_pos : 0 < d := Nat.cast_pos.1 (large.trans_lt' (by positivity))
  have := Module.finite_of_finrank_pos d_pos
  have nonzero : ∃ g ∈ W m, g ≠ 0 := by simpa using one_le_finrank_iff.1 d_pos
  -- Each `z i` is algebraic over the ratios, since `S` contains the products `f * z i ^ j` of a
  -- function `f` in the span of `W m` with `j < m`.
  refine ⟨m, m_pos, nonzero, ?_⟩
  rw [← fieldOfRatios_span]
  exact hz.isAlgebraic_iff.2 fun i ↦
    isAlgebraic_of_finrank_lt (S := S) (mod_cast count) fun f hf j lt ↦
      SetLike.mul_mem_graded (polesLE_comp_le (x := b) .inl (span_le.2 (hW m) hf))
        (polesLE_mono lt.le (pow_mem_polesLE (x := b) (.inr i)))

end FunctionField
