import Lib.Elimination.Ball
import Lib.Valuation.Congruence

/-!
# The chain rule for two polynomials as a polynomial identity

This file expresses the chain rule for two polynomials by an algebraic identity with bounded
coefficients, so that it applies to maps that only resemble derivations. Let `A` and `Q` have degree
at most `d` over a field with an absolute value or valuation, in which `d! ≠ 0`. At a point `y` let
`Q'(y) ≠ 0`, and let `Q` have the shorter *Newton step*: `|Q(y) / Q'(y)| ≤ |A(y) / A'(y)|`.

Then there are multiples `ℓ₀` of `A`, `ℓ₁` of `Q` and `ℓ₂, …, ℓₙ₊₁` of their derivatives, with
`n < d` and `|ℓᵣ(y)| ≤ 1`, that satisfy a multilinear identity `Φ(ℓ₀, …, ℓₙ₊₁) = 0`. Its
coefficients are bounded in terms of `d`, and its gradient at the values `ℓᵣ(y)` is
`(d!, *, 0, …, 0)` (`Polynomial.exists_taylor_relation`). So a first-order change of these values
that preserves `Φ = 0` and fixes `ℓ₁(y)` also fixes `d! ℓ₀(y)`. The proof takes, in each order, the
larger of the Taylor terms of `ℓ₀` and `ℓ₁` at `y`. Taylor's formulas for the `ℓᵣ` form a square
linear system that these terms solve, and `Φ` is a multiple of its determinant. The result is used
in `Lib.Valuation.Derivation.LogChainRule` and `New.Vojta.TangentLifting.OneVariable`.

Reference: elementary (Taylor's formula, Cramer's rule); cf. Flenner, *Relative decidability and
definability in henselian valued fields*, 2011.
-/

open Matrix Order Size TrivSqZeroExt DualNumber
open scoped Nat Polynomial

/-- The determinant with the rows `Z r • E r + T r` is a multilinear polynomial in the `Z r`. The
coefficient for a set `I` of rows is the determinant with the rows of `E` in `I` and of `T`
elsewhere. -/
theorem Matrix.det_mul_add_eq_sum {ι K R : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    [CommRing R] [Algebra K R] (E T : ι → ι → K) (Z : ι → R) :
    det (of fun r m ↦ Z r * algebraMap K R (E r m) + algebraMap K R (T r m)) =
      ∑ I : Finset ι, det (of (I.piecewise E T)) • ∏ r ∈ I, Z r := by
  refine (detRowAlternating.map_add_univ (fun r m ↦ Z r * algebraMap K R (E r m)) _).trans
    (Finset.sum_congr rfl fun I _ ↦ ?_)
  rw [Algebra.smul_def, mul_comm, RingHom.map_det, ← Fintype.prod_ite_mem, ← det_mul_column]
  refine congrArg det (ext fun r m ↦ ?_)
  by_cases mem : r ∈ I <;> simp [mem]

variable {n d : ℕ} {K : Type*} [Field K] {y : K}

/-- Let `Φ(Z) = ∑ τ I ∏_{r ∈ I} Z r` be the multilinear polynomial with the coefficients `τ I`. It
is a *chain rule* for the polynomials `ℓ r` at the point `y`, with the factor `f`, if `Φ(ℓ) = 0`
and the gradient of `Φ` at the values `ℓ r (y)` is `(f, -g, 0, …, 0)` for some `g`. Differentiating
`Φ = 0` gives `f dℓ₀ = g dℓ₁`, as the usual chain rule does, but for all first-order changes of the
values that preserve `Φ = 0`, not only for those that come from moving `y`. For example, if
`ℓ₀ = g ℓ₁` with a constant `g`, then `Φ = Z₀ - g Z₁` is a chain rule with `f = 1`. -/
structure IsChainRule (ℓ : Fin (n + 2) → K[X]) (y f : K) (τ : Finset (Fin (n + 2)) → K) :
    Prop where
  /-- The identity `Φ(ℓ) = 0`. -/
  relation : ∑ I, τ I • ∏ r ∈ I, ℓ r = 0
  /-- The gradient is `(f, *, 0, …, 0)`: at dual numbers `Z r = ℓ r (y) + ε m r` with `m 1 = 0`,
  the coefficient of `ε` in `Φ(Z)` is `f * m 0`. -/
  gradient (Z : Fin (n + 2) → K[ε]) : (∀ r, (Z r).fst = (ℓ r).eval y) → (Z 1).snd = 0 →
    (∑ I, τ I • ∏ r ∈ I, Z r).snd = f * (Z 0).snd

/-- A multiple of a chain rule is a chain rule. -/
theorem IsChainRule.smul {ℓ : Fin (n + 2) → K[X]} {f : K} {τ} (h : IsChainRule ℓ y f τ) (q : K) :
    IsChainRule ℓ y (f * q) (q • τ) where
  relation := by simp [mul_smul, ← Finset.smul_sum, h.relation]
  gradient Z value rests := by
    simp [mul_smul, ← Finset.smul_sum, h.gradient Z value rests, mul_assoc, mul_left_comm]

/-- **A triangular system gives a chain rule.** Let a vector `u ≠ 0` of polynomials satisfy the
`n + 2` linear equations `ℓ r * u (r - 1) = ∑ T r m • u m`, where `0 - 1 = 0`. Let `T r m = 0` for
`m < r - 1`, and let `T r (r - 1)` be the value `ℓ r (y)`. Let the `T r m` have *size* `g` over a
set `S`, that is, be sums of at most `2 ^ g` signed products of at most `g` members of `S`. Then the
`ℓ r` satisfy a multilinear relation whose gradient at their values is `(-f, *, 0, …, 0)`, for
`f = ∏_{r > 0} T r r` (`IsChainRule`). Its coefficients are determinants of order `n + 2` and have
size `(n + 2) (g + n + 2)` over `S`. -/
theorem exists_isChainRule_of_system {ℓ u : Fin (n + 2) → K[X]} (ne : u ≠ 0) {T : _ → _ → K}
    (system : ∀ r, ℓ r * u (pred r) = ∑ m, T r m • u m) (low : ∀ r, ∀ m < pred r, T r m = 0)
    (value : ∀ r, (ℓ r).eval y = T r (pred r)) {S : Set K} {g : ℕ}
    (small : ∀ r m, T r m ∈ smallPolyValues g S) :
    ∃ τ, (∀ I, τ I ∈ smallPolyValues ((n + 2) * (g + (n + 2))) S) ∧
      IsChainRule ℓ y (-∏ r : Fin (n + 1), T r.succ r.succ) τ := by
  -- The relation is the determinant of the system: subtract a variable from each entry
  -- `(r, pred r)` of `T`, and expand.
  let E (r m : Fin (n + 2)) : K := if m = pred r then -1 else 0
  let τ (I : Finset _) := det (of (I.piecewise E T))
  have E_small (r m) : E r m ∈ smallPolyValues g S :=
    ite_mem.2 ⟨fun _ ↦ neg_mem_smallPolyValues one_mem_smallPolyValues,
      fun _ ↦ zero_mem_smallPolyValues⟩
  have τ_small (I) : τ I ∈ smallPolyValues ((n + 2) * (g + (n + 2))) S :=
    det_mem_smallPolyValues_of_le (g := g) fun r m ↦ by by_cases r ∈ I <;> simp [*]
  -- At the `ℓ r` the matrix annihilates `u`.
  have singular : ∑ I, τ I • ∏ r ∈ I, ℓ r = 0 := by
    rw [← det_mul_add_eq_sum, ← exists_mulVec_eq_zero_iff]
    refine ⟨u, ne, ?_⟩
    funext r
    simp [mulVec, dotProduct, add_mul, E, Finset.sum_add_distrib, system, Algebra.smul_def,
      apply_ite Polynomial.C]
  refine ⟨τ, τ_small, singular, fun Z fst_eq snd_eq ↦ ?_⟩
  -- At the dual numbers `Z r` the entries up to `(r, pred r)` are infinitesimal.
  let N := of fun r m ↦ Z r * algebraMap K _ (E r m) + algebraMap K _ (T r m)
  have entry (r m) (le : m ≤ pred r) : N r m = inr (E r m * (Z r).snd) := by
    obtain rfl | lt := le.eq_or_lt
    · ext <;> simp [N, E, fst_eq, value, algebraMap_eq_inl]
    · simp [N, E, lt.ne, low r m lt]
  -- So the first column has only one entry, and its cofactor is triangular up to infinitesimals.
  have corner : N 0 0 = inr (-(Z 0).snd) := by simp [entry 0 0 bot_le, E]
  have column (r : Fin (n + 1)) : N r.succ 0 = 0 := by
    rw [entry _ 0 bot_le]
    cases r using Fin.cases <;> simp [snd_eq, E, Fin.ext_iff]
  have triangular (r m : Fin (n + 1)) (lt : m < r) : (N r.succ m.succ).fst = 0 := by
    simp [entry r.succ m.succ (by simpa)]
  have cofactor : (N.submatrix .succ .succ).det.fst = ∏ r : Fin (n + 1), T r.succ r.succ := by
    rw [← fstHom_apply K, AlgHom.map_det, det_of_isUpperTriangular (by exact triangular)]
    simp [N, E, Fin.ext_iff, algebraMap_eq_inl]
  calc (∑ I, τ I • ∏ r ∈ I, Z r).snd = N.det.snd := by rw [det_mul_add_eq_sum]
    _ = (N 0 0 * (N.submatrix .succ .succ).det).snd := by
      simp [det_succ_column_zero N, ↓Fin.sum_univ_succ (n := n + 1), column]
    _ = _ := by simp [corner, cofactor, mul_comm]

namespace Polynomial

/-- **Taylor's formula for a Hasse derivative.** With `x = X - y` and `D j = (d/dx) ^ j / j!`, the
operator `x ^ j D j` multiplies the Taylor coefficient of order `m` by `m.choose j`. -/
theorem coeff_taylor_hasseDeriv_mul_pow (B : K[X]) (j m : ℕ) :
    (taylor y (hasseDeriv j B * (X - C y) ^ j)).coeff m = m.choose j * (taylor y B).coeff m := by
  rw [taylor_mul, taylor_pow, taylor_X_sub_C, coeff_mul_X_pow']
  split_ifs with le
  · -- The coefficient is a value of `D (m - j) (D j B)`, which is a multiple of `D m B`.
    have comp : hasseDeriv (m - j) (hasseDeriv j B) = m.choose j • hasseDeriv m B := by
      simpa [le, Nat.choose_symm] using congr($(hasseDeriv_comp (m - j) j) B)
    simp [taylor_coeff, comp]
  · simp [Nat.choose_eq_zero_of_lt (not_le.1 le)]

/-- The binomial coefficients of consecutive members of an increasing sequence `s 0 ≤ ⋯ ≤ s n` have
a product that divides `(s n)!`, as a multinomial coefficient does. -/
theorem _root_.Nat.prod_choose_dvd_factorial {s : Fin (n + 1) → ℕ} (mono : Monotone s) :
    ∏ r : Fin n, (s r.succ).choose (s r.castSucc) ∣ (s (.last n))! := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- The earlier factors divide `a!`, and `a!` times `b.choose a` divides `b!`.
    let a := s (Fin.last n).castSucc
    let b := s (Fin.last n).succ
    have earlier : ∏ r : Fin n, (s r.succ.castSucc).choose (s r.castSucc.castSucc) ∣ a ! :=
      ih (mono.comp Fin.strictMono_castSucc.monotone)
    have last : b.choose a * a ! ∣ b ! :=
      Dvd.intro _ (Nat.choose_mul_factorial_mul_factorial (mono Fin.castSucc_lt_succ.le))
    rw [Fin.prod_univ_castSucc, mul_comm]
    exact (mul_dvd_mul_left _ earlier).trans last

/-- **Taylor's formulas give a chain rule.** Let the Taylor expansions at `y` of the polynomials
`B r` have only the orders `s 0 < ⋯ < s (n + 1) ≤ d`. Let their coefficients of order `s m`, divided
by `γ m ≠ 0`, lie in a set `S`, and let `B r` have the coefficient `γ r` in the order `s r` for
`r > 0`. Let `ℓ r` be the Hasse derivative `(d/dx) ^ j / j!` of `B r` of the preceding order
`j = s (r - 1)`, where `0 - 1 = 0`, divided by `γ (r - 1)`. Then `ℓ r (y) ∈ S`, and the `ℓ r`
satisfy a multilinear relation whose gradient at these values is `(d!, *, 0, …, 0)`
(`IsChainRule`). Its coefficients are sums of at most `2 ^ g` signed products of at most
`g = 3 (d + 1) ^ 2` members of `S`. -/
theorem exists_isChainRule_of_taylor (lt : n < d) {s : Fin (n + 2) ↪o ℕ} (s_le : ∀ m, s m ≤ d)
    {γ : Fin (n + 2) → K} (γ_ne : ∀ m, γ m ≠ 0) {B ℓ : Fin (n + 2) → K[X]}
    (support : ∀ r, ↑(taylor y (B r)).support ⊆ Set.range s)
    (own : ∀ r : Fin (n + 1), (taylor y (B r.succ)).coeff (s r.succ) = γ r.succ)
    {S : Set K} (small : ∀ r m, (taylor y (B r)).coeff (s m) / γ m ∈ S)
    (hℓ : ∀ r, ℓ r = (γ (pred r))⁻¹ • hasseDeriv (s (pred r)) (B r)) :
    (∀ r, (ℓ r).eval y ∈ S) ∧
      ∃ τ, (∀ I, τ I ∈ smallPolyValues (3 * (d + 1) ^ 2) S) ∧ IsChainRule ℓ y d ! τ := by
  -- Taylor's formulas for the `ℓ r` are a triangular linear system for the monomials `u m`. Let
  -- `w r m` be the coordinates of `B r` in these monomials.
  let u (m) : K[X] := γ m • (X - C y) ^ s m
  let w (r m) := (taylor y (B r)).coeff (s m) / γ m
  have value (r) : (ℓ r).eval y = w r (pred r) := by simp [hℓ, w, taylor_coeff, div_eq_inv_mul]
  have expansion (r) : B r = ∑ m, w r m • u m := by
    -- Compare the Taylor coefficients of order `j`. Both vanish unless `j` is listed.
    apply taylor_injective y
    ext j
    obtain ⟨m, rfl⟩ | unlisted := em (j ∈ Set.range s)
    · simp [u, w, taylor_pow, coeff_X_pow, γ_ne]
    · have ne (m) : j ≠ s m := fun eq ↦ unlisted ⟨m, eq.symm⟩
      simpa [u, taylor_pow, coeff_X_pow, ne] using mt (support r ·) unlisted
  -- The operator `(X - y) ^ j D j` multiplies each monomial by a binomial coefficient.
  have eigen (j m) : hasseDeriv j (u m) * (X - C y) ^ j = ((s m).choose j : K) • u m := by
    apply taylor_injective y
    ext e
    rw [coeff_taylor_hasseDeriv_mul_pow]
    by_cases order : e = s m <;> simp [u, taylor_pow, coeff_X_pow, order]
  let T (r m) := (s m).choose (s (pred r)) * w r m
  have system (r) : ℓ r * u (pred r) = ∑ m, T r m • u m :=
    calc _ = hasseDeriv (s (pred r)) (B r) * (X - C y) ^ s (pred r) := by
          simp [hℓ, u, smul_smul, γ_ne]
      _ = _ := by simp [expansion r, Finset.sum_mul, eigen, smul_smul, T, mul_comm (w r _)]
  have triangular (r m) (lt : m < pred r) : T r m = 0 := by
    simp [T, Nat.choose_eq_zero_of_lt (s.strictMono lt)]
  have T_small (r m) : T r m ∈ smallPolyValues (d + 1) S :=
    mul_mem_smallPolyValues_add
      (natCast_mem_smallPolyValues_of_le_two_pow (by grw [Nat.choose_le_two_pow, s_le]))
      (mem_smallPolyValues_self le_rfl (small r m))
  have u_ne : u ≠ 0 := fun zero ↦ γ_ne 0 (by simpa [u, X_sub_C_ne_zero] using congr($zero 0))
  obtain ⟨τ, τ_small, chain⟩ :=
    exists_isChainRule_of_system (y := y) u_ne system triangular (by simp [T, value]) T_small
  -- The factor in this chain rule is `-f` for a product `f` of binomial coefficients, which
  -- divides `d!`. Multiply the relation by `-q` for the quotient `q`.
  let f := ∏ r : Fin (n + 1), (s r.succ).choose (s r.castSucc)
  have factor : ∏ r : Fin (n + 1), T r.succ r.succ = f := by simp [T, w, f, own, γ_ne]
  obtain ⟨q, hq : d ! = f * q⟩ :=
    (Nat.prod_choose_dvd_factorial s.monotone).trans (Nat.factorial_dvd_factorial (s_le _))
  have q_small : (q : K) ∈ smallPolyValues (d * d) S :=
    natCast_mem_smallPolyValues_of_le_two_pow <| by
      grw [Nat.le_of_dvd d.factorial_pos (Dvd.intro_left f hq.symm), d.factorial_le_pow,
        d.pow_le_two_pow_mul]
  have size_le : d * d + (n + 2) * (d + 1 + (n + 2)) ≤ 3 * (d + 1) ^ 2 := by nlinarith
  refine ⟨fun r ↦ (value r).symm ▸ small r _, -(q : K) • τ, fun I ↦ ?_, ?_⟩
  · exact smallPolyValues_mono size_le le_rfl
      (mul_mem_smallPolyValues_add (neg_mem_smallPolyValues q_small) (τ_small I))
  · simpa [hq, factor] using chain.smul (-q)

variable {F Γ : Type*} [CommGroupWithZero Γ] [LinearOrder Γ] [PosMulStrictMono Γ]
  [FunLike F K Γ] [MonoidWithZeroHomClass F K Γ] {v : F}

variable (v d y) in
/-- A *Taylor relation* at the point `y` expresses the chain rule for two polynomials `A 0` and
`A 1` of degree at most `d` as a polynomial identity `∑ τ I ∏_{r ∈ I} ℓ r = 0` between `n + 2`
scaled derivatives `ℓ r`. Its gradient at the values `ℓ r (y)` is `(d!, *, 0, …, 0)`
(`IsChainRule`): to first order only `ℓ 0` and `ℓ 1` occur. Write `|x| = v x`.
* `k` selects the derivatives: `k r = (i, j)` stands for the `j`-th derivative of `A i`, `j < d`.
* `c` scales them: `ℓ r` is `c r` times the derivative `k r`, and `|ℓ r (y)| ≤ 1`.
* `a` is the prescribed first scalar: `ℓ 0 = a • A 0`. Also `ℓ 1` is a multiple of `A 1`.
* `τ I` are the coefficients of the identity; they are bounded in terms of `d`. -/
structure IsTaylorRelation (A : Fin 2 → K[X]) (a : K) (k : Fin (n + 2) ↪ Fin 2 × Fin d)
    (c : Fin (n + 2) → K) (τ : Finset (Fin (n + 2)) → K) : Prop
    extends IsChainRule (fun r ↦ c r • derivative^[(k r).2] (A (k r).1)) y d ! τ where
  /-- The polynomial `ℓ 0` is `a • A 0`. -/
  first : (k 0).1 = 0 ∧ (k 0).2.val = 0 ∧ c 0 = a
  /-- The polynomial `ℓ 1` is a multiple of `A 1`. -/
  second : (k 1).1 = 1 ∧ (k 1).2.val = 0
  /-- The value of `ℓ 1` at `y` is `0` or `1`. -/
  scaled : c 1 * (A 1).eval y ∈ ({0, 1} : Set K)
  /-- The values of the `ℓ r` at `y` have absolute value at most `1`. -/
  integral (r) : v (c r * (derivative^[(k r).2] (A (k r).1)).eval y) ≤ 1
  /-- Each coefficient is a sum of at most `2 ^ g` signed products of at most `g` elements of
  absolute value at most `1`. Here `g = 3 (d + 1) ^ 2`, which covers a divisor of `d!` times a
  determinant of order at most `d + 1` whose entries are such elements times binomial coefficients
  up to `2 ^ d`. -/
  small (I) : τ I ∈ smallPolyValues (3 * (d + 1) ^ 2) {q | v q ≤ 1}

variable [NonnegHomClass F K Γ]

/-- **The shortest Newton step.** Among finitely many pairs `(x i, x' i)`, not all with `x' i = 0`,
there is one with `x' j ≠ 0` and the least `|x j / x' j|`, in the sense that
`|x' i * x j| ≤ |x i * x' j|` for all `i`. In the applications `x i` and `x' i` are the values of a
polynomial and of its derivative. -/
theorem _root_.Set.Finite.exists_shortest_step {ι : Type*} {I : Set ι} (finite : I.Finite)
    (x : ι → K) {x' : ι → K} (ne : ∃ i ∈ I, x' i ≠ 0) :
    ∃ j ∈ I, x' j ≠ 0 ∧ ∀ i ∈ I, v (x' i * x j) ≤ v (x i * x' j) := by
  obtain ⟨j, ⟨mem, slope⟩, least⟩ :=
    Set.exists_min_image _ (fun i ↦ v (x i / x' i)) (finite.sep _) ne
  refine ⟨j, mem, slope, fun i hi ↦ ?_⟩
  obtain flat | steep := eq_or_ne (x' i) 0
  · simpa [flat] using apply_nonneg v (x i * x' j)
  · simpa [div_le_div_iff₀, (apply_nonneg v _).lt_iff_ne', slope, steep, mul_comm]
      using least i ⟨hi, steep⟩

/-- **Scaling the polynomial with the shorter Newton step `|z / z'|`.** Think of `x`, `z` as the
values of two polynomials and of `x'`, `z'` as those of their derivatives. Let `z' ≠ 0`,
`|x' z| ≤ |x z'|` and `|a x| ≤ 1`. Then there is `b ≠ 0` such that `b z` is `0` or `1` and
`|a x'| ≤ |b z'|`. So after scaling both values are at most `1`, and the second polynomial has the
larger derivative. -/
theorem exists_steeper_multiple {a x x' z z' : K} (integral : v (a * x) ≤ 1) (slope : z' ≠ 0)
    (shorter : v (x' * z) ≤ v (x * z')) :
    ∃ b ≠ 0, b * z ∈ ({0, 1} : Set K) ∧ v (a * x') ≤ v (b * z') := by
  obtain rfl | ne := eq_or_ne z 0
  · obtain flat | steep := eq_or_ne (a * x') 0
    · exact ⟨1, by simp [flat]⟩
    · exact ⟨a * x' / z', div_ne_zero steep slope, by simp [slope]⟩
  refine ⟨z⁻¹, inv_ne_zero ne, by simp [ne], ?_⟩
  calc v (a * x') = v (a / z) * v (x' * z) := by simp [mul_comm x', ← mul_assoc, ne]
    _ ≤ v (a / z) * v (x * z') := mul_le_mul_of_nonneg_left shorter (apply_nonneg v _)
    _ = v (z⁻¹ * z') * v (a * x) := by simp [div_eq_inv_mul, mul_assoc, mul_comm, mul_left_comm]
    _ ≤ _ := mul_le_of_le_one_right (apply_nonneg v _) integral

variable [ZeroLEOneClass Γ]

/-- **A common basis of monomials for two polynomials.** Let `W 0` and `W 1` have constant terms of
absolute value at most `1`. Let the coefficient of `X` in `W 1` be nonzero and at least as large as
that in `W 0`. Then both are linear combinations of nonzero monomials `γ m X ^ s m`, with
coefficients of absolute value at most `1`. Here `0 = s 0 < s 1 < …` lists `0` and the exponents
that occur, `γ 0 = 1`, and for `m > 0` the number `γ m` is the larger of the two coefficients of
`X ^ s m`, namely that of `W (i m)`. Moreover `i 1 = 1`, and `i 0 = 0` by convention. -/
theorem exists_larger_terms {W : Fin 2 → K[X]} (integral : ∀ i, v ((W i).coeff 0) ≤ 1)
    (slope : (W 1).coeff 1 ≠ 0) (steeper : v ((W 0).coeff 1) ≤ v ((W 1).coeff 1)) :
    ∃ (n : ℕ) (s : Fin (n + 2) ↪o ℕ) (γ : Fin (n + 2) → K) (i : Fin (n + 2) → Fin 2),
      (s 0 = 0 ∧ γ 0 = 1 ∧ i 0 = 0 ∧ i 1 = 1) ∧
      (∀ l, ↑(W l).support ⊆ Set.range s) ∧ (∀ m, γ m ≠ 0) ∧
      (∀ m : Fin (n + 1), (W (i m.succ)).coeff (s m.succ) = γ m.succ) ∧
      ∀ l m, v ((W l).coeff (s m) / γ m) ≤ 1 := by
  -- Let `t` list the orders above `1` that occur, and let `s` be the list `0, 1, t 0, t 1, …`.
  let M := (Finset.univ.biUnion (W · |>.support)).filter (1 < ·)
  let t := M.orderEmbOfFin rfl
  have listed (r) : (∃ l, (W l).coeff (t r) ≠ 0) ∧ 1 < t r := by
    simpa [M, -Fin.exists_fin_two, -Finset.orderEmbOfFin_mem] using M.orderEmbOfFin_mem rfl r
  have increasing : StrictMono (vecCons 0 (vecCons 1 t)) := strictMono_vecCons.2
    ⟨one_pos, Fin.strictMono_cons.2 ⟨fun r ↦ (listed r).2, t.strictMono⟩⟩
  let s := OrderEmbedding.ofStrictMono _ increasing
  have range : Set.range s = {0} ∪ ({1} ∪ M) := by simp [s, t, range_cons]
  -- An order that occurs is `0`, `1` or a member of `M`.
  have support (l) : ↑(W l).support ⊆ Set.range s := by grind
  -- For each higher order `t r` let `W (j r)` have the larger coefficient, which is not zero.
  have winner (r) : ∃ j, (W j).coeff (t r) ≠ 0 ∧
      ∀ l, v ((W l).coeff (t r)) ≤ v ((W j).coeff (t r)) :=
    exists_ne_zero_forall_map_le v (Function.ne_iff.2 (listed r).1)
  choose j ne larger using winner
  -- In the order `0` compare with `1`, and in the order `1` take `W 1`.
  let i := vecCons 0 (vecCons 1 j)
  let γ := vecCons 1 (vecCons ((W 1).coeff 1) fun r ↦ (W (j r)).coeff (t r))
  have γ_ne : ∀ m, γ m ≠ 0 := Fin.cases one_ne_zero (Fin.cases slope ne)
  -- The orders `0`, `1` and `t r` are covered by `integral`, `steeper` and `larger`.
  have largest (l) : ∀ m, v ((W l).coeff (s m)) ≤ v (γ m) := by
    fin_cases l <;> simp [s, γ, Fin.forall_fin_succ, integral, steeper, larger]
  have small (l m) : v ((W l).coeff (s m) / γ m) ≤ 1 := by
    rw [map_div₀, div_eq_inv_mul]
    exact inv_mul_le_one_of_le₀ (largest l m) (apply_nonneg v _)
  -- The equations for `s`, `γ` and `i` hold by definition.
  exact ⟨M.card, s, γ, i, ⟨rfl, rfl, rfl, rfl⟩, support, γ_ne, Fin.cases rfl fun _ ↦ rfl, small⟩

/-- In `Fin (n + 2)` only `0` and `1` have the same predecessor. So an element is determined by its
predecessor and a label that tells `0` and `1` apart. -/
theorem _root_.Fin.eq_of_orderPred_eq {α : Type*} {i : Fin (n + 2) → α} (ne : i 0 ≠ i 1)
    {r r' : Fin (n + 2)} (order : pred r = pred r') (label : i r = i r') : r = r' := by
  cases r using Fin.cases <;> cases r' using Fin.cases <;> simp_all [eq_comm]

/-- **The chain rule as a polynomial identity.** Let `|x| = v x` be an absolute value or a valuation
on a field in which `d! ≠ 0`. Let the polynomials `A₀`, `A₁` have degree at most `d`. Let
`A₁'(y) ≠ 0`, `|a A₀(y)| ≤ 1` and `|A₀'(y) A₁(y)| ≤ |A₀(y) A₁'(y)|`. Then `n + 2 ≤ d + 1` multiples
`ℓ r` of derivatives of `A₀` and `A₁` with `|ℓ r (y)| ≤ 1`, among them `ℓ 0 = a • A₀` and a multiple
`ℓ 1` of `A₁`, satisfy an identity `∑ τ I ∏_{r ∈ I} ℓ r = 0` whose coefficients `τ I` are bounded in
terms of `d`. At the values `ℓ r (y)` its partial derivative for `r = 0` is `d!`,
and those for `r ≥ 2` vanish (`IsTaylorRelation`). -/
theorem exists_taylor_relation (tame : (d ! : K) ≠ 0) {A : Fin 2 → K[X]}
    (degree : ∀ i, (A i).natDegree ≤ d) {a : K} (integral : v (a * (A 0).eval y) ≤ 1)
    (slope : (A 1).derivative.eval y ≠ 0) (shorter :
      v ((A 0).derivative.eval y * (A 1).eval y) ≤ v ((A 0).eval y * (A 1).derivative.eval y)) :
    ∃ n < d, ∃ k c, ∃ τ : Finset (Fin (n + 2)) → K, IsTaylorRelation d y v A a k c τ := by
  -- Expand both polynomials at `y` in a common basis of monomials, with coefficients at most `1`,
  -- and apply `exists_isChainRule_of_taylor`. First scale `A 1` so that at `y` its value is `0` or
  -- `1` and its derivative is at least as large as that of `a • A 0`.
  obtain ⟨b, b_ne, unit : b * (A 1).eval y ∈ ({0, 1} : Set K), steeper⟩ :=
    exists_steeper_multiple integral slope shorter
  have b_le : v (b * (A 1).eval y) ≤ 1 := by rcases unit with eq | eq <;> rw [eq] <;> simp
  let scale := ![a, b]
  let W (l) : K[X] := taylor y (scale l • A l)
  have W_integral : ∀ l, v ((W l).coeff 0) ≤ 1 := by simpa [W, scale] using And.intro integral b_le
  have W_slope : (W 1).coeff 1 ≠ 0 := by simp [W, scale, b_ne, slope]
  have W_steeper : v ((W 0).coeff 1) ≤ v ((W 1).coeff 1) := by simpa [W, scale] using steeper
  -- Of the two Taylor expansions `W l` take the larger term of each order `s m`. It has the
  -- coefficient `γ m ≠ 0` and belongs to `W (i m)`.
  obtain ⟨n, s, γ, i, ⟨s_zero, γ_zero, i_zero, i_one⟩, support, γ_ne,
      own : ∀ m : Fin (n + 1), (W (i m.succ)).coeff (s m.succ) = γ m.succ,
      small : ∀ l m, v ((W l).coeff (s m) / γ m) ≤ 1⟩ :=
    exists_larger_terms W_integral W_slope W_steeper
  -- The order `s m` is `0` or occurs in `W (i m)`.
  have s_le : ∀ m, s m ≤ d := Fin.cases (by simp [s_zero]) fun m ↦ by
    grw [le_natDegree_of_ne_zero ((own m).trans_ne (γ_ne _)), natDegree_taylor, natDegree_smul_le,
      degree]
  -- The `n + 2` orders are distinct members of `{0, …, d}`.
  have lt : n < d := by
    simpa using Finset.card_le_card_of_injOn s (s := .univ) (t := .Iic d)
      (fun m _ ↦ by simpa using s_le m) s.injective.injOn
  -- For the term `r` take the derivative of `A (i r)` of the preceding order, times `c r`. This
  -- order is below the last one.
  have order_lt (r) : s (pred r) < d := (s.strictMono (pred_lt_top r)).trans_le (s_le ⊤)
  let k (r) : Fin 2 × Fin d := (i r, ⟨s (pred r), order_lt r⟩)
  have injective (r r') (eq : k r = k r') : r = r' :=
    have order : pred r = pred r' := s.injective congr(($eq).2.val)
    Fin.eq_of_orderPred_eq (by simp [i_zero, i_one]) order congr(($eq).1)
  let c (r) := (γ (pred r))⁻¹ * scale (i r) / (s (pred r))!
  let ℓ (r) := c r • derivative^[s (pred r)] (A (i r))
  -- The factor `1 / j!` in `c r` makes the `j`-th derivative a Hasse derivative.
  have iterate (j) (P : K[X]) : derivative^[j] P = (j ! : K) • hasseDeriv j P := by
    simp [← factorial_smul_hasseDeriv, Nat.cast_smul_eq_nsmul]
  have ne (m) : ((s m)! : K) ≠ 0 :=
    ne_zero_of_dvd_ne_zero tame (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (s_le m)))
  have hasse (r) : ℓ r = (γ (pred r))⁻¹ • hasseDeriv (s (pred r)) (scale (i r) • A (i r)) := by
    simp [ℓ, c, iterate, smul_smul, ne]
  obtain ⟨bounded : ∀ r, v ((ℓ r).eval y) ≤ 1, τ, τ_small, chain : IsChainRule ℓ y d ! τ⟩ :=
    exists_isChainRule_of_taylor (S := {q | v q ≤ 1}) lt s_le γ_ne (support <| i ·) own
      (small <| i ·) hasse
  -- The first two derivatives have order zero: `ℓ 0 = a • A 0` and `ℓ 1 = b • A 1`.
  have start {r l} (zero : pred r = 0) (eq : i r = l) : c r = scale l := by
    simp [c, zero, eq, s_zero, γ_zero]
  exact ⟨n, lt, ⟨k, injective⟩, c, τ,
    { toIsChainRule := chain
      first := ⟨i_zero, s_zero, start rfl i_zero⟩
      second := ⟨i_one, s_zero⟩
      scaled := by rwa [start rfl i_one]
      integral r := by simpa [ℓ] using! bounded r
      small := τ_small }⟩

end Polynomial

