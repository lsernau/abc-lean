import Lib.LinearAlgebra.Rank.Basic
import Lib.Elimination.Arithmetic.SmallDenominator
import Lib.Derivation.Triangular

/-!
# Heights by interpolation, with a bordered determinant

The period bound needs heights that are linear in the degree, and this file supplies the
interpolation step. Numbers have *logarithmic height* at most `e` if a common denominator and the
numerators are algebraic integers with conjugates at most `2 ^ e` (`HasSmallDenominator`). Let `z`
be coordinates, among them `1`, in a `ℂ`-algebra `R`, on a variety of dimension `N`. They *dominate*
an element in degree `d` at the *cost* `e` if it is at most `|z| ^ d` at all valuations, and so
integral over `ℤ[z]`, and at most `2 ^ e |z| ^ d`
under every map to `ℂ` (`IntegrallyDominates`; `IntegrallyDominatesUpToDenominator` allows one
factor, an algebraic integer with conjugates at most `2 ^ e`). The `τ s` are terms of a growth scale
(`GrowthScale`); for a fixed `N`, think of `τ (s + c)` as a power of `τ s`.

Main result (`integrallyDominatesUpToDenominator_of_values`): let the degree of the variety be at
most `τ s`, and `N ≤ τ.dim s`. Let `N` of the `z i` be étale coordinates at a point with values in a
ring `S`, and let the Taylor coefficients of monomials at this point cost `τ s` times their order,
as in Bernstein's inequality. Let polynomials `φ` in `z`, of degree `K < e` with `K ≤ 2 ^ τ s`, have
values of logarithmic height `e` at enough complex points of height `τ s`. Then the values of the
`φ` in `S`, times one such factor, have the cost `e τ (s + 10)`. Cramer's rule gives only `r e`, for
`r` coefficients. At the generic point, `S = R`, this says that `z` dominates the `φ` (used for
modular forms in `Interpolation`). At a point of affine space of height `τ s`, `S = ℂ`, it bounds
the height of their values (`MvPolynomial.hasSmallDenominator_eval`, used in `Torus` and `Jets`).
-/

open Matrix Module Size MvPolynomial Pointwise Set Submodule

/-!
### The idea in one variable

Let `φ` have degree `K`. The matrix of the `(d/dx) ^ μ (x ^ ν φ) / μ!`, `0 ≤ μ, ν ≤ K`, has the
determinant `φ ^ (K + 1)` (`det_coeff_prod_pow_mul`). It is a product `C L`, where `C` holds the
coefficients of the `x ^ ν φ` and `L` the derivatives of the monomials of degree at most `2 K`. The
coefficients are not known to be small. Let `E` be the matrix of the values of these monomials at
`2 K + 1` nodes, and *border* it to the block matrix `(E, L; -C E, 0)`, of determinant
`det E · det (C L)`. There `C` occurs only in `C E`, the values of the `x ^ ν φ` at the nodes. So
the order is `3 K + 2` and all entries have a cost `O(e)`
(`integrallyDominatesUpToDenominator_det`). The `(K + 1)`-th root divides the cost `O(K e)` of the
determinant by `K + 1`.
-/

section Nodes

variable {κ κ' R S Y ι : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] {z : κ → R}
  {w : κ' → S} {ψ : Y → R →ₐ[ℂ] ℂ}

/-- **Determinants are bounded by values at points.** Let `m` elements `b j` of `R` be linearly
independent as functions on the points `ψ y`. Let the `u i ν` lie in their span, for `n` indices
`ν`, where `m + n ≤ 2 ^ B`. At each point let the values of all these have a common denominator and
conjugates at most `2 ^ B`. Take `n` linear maps `ℓ μ` to `S` such that, for each `μ` and up to such
a denominator, `w` dominates the `ℓ μ (b j)` in degree `d` at the cost `B`. Then the
determinants of the `ℓ μ (u i ν)`, times one nonzero algebraic integer, are integral over `ℤ[w]`
and at most `2 ^ (2 (m + n) B) |w| ^ (n d)`. Cramer's rule would give an exponent of the order
`m n B`; the proof instead borders the matrix of the values of `b` by `n` more rows and columns. In
the example above the `b j` are the monomials, the `u i ν` the `x ^ ν φ i` and the `ℓ μ` the
derivatives over the factorials. -/
theorem Size.integrallyDominatesUpToDenominator_det {β : Type} [Fintype β] [DecidableEq β]
    {m B d : ℕ} {b : Fin m → R} {u : ι → β → R} {ℓ : β → R →ₗ[ℂ] S}
    (independent : LinearIndependent ℂ fun j y => ψ y (b j))
    (mem : ∀ i ν, u i ν ∈ span ℂ (range b))
    (values : ∀ y, HasSmallDenominator B (ψ y <| Sum.elim b u.uncurry ·))
    (columns : ∀ μ, IntegrallyDominatesUpToDenominator B d w (ℓ μ <| b ·))
    (few : m + Fintype.card β ≤ 2 ^ B) :
    IntegrallyDominatesUpToDenominator ((m + Fintype.card β) * (B + B)) (Fintype.card β * d) w
      fun i => (of fun ν μ => ℓ μ (u i ν)).det := by
  -- At some points `y l` the matrix of the values of `b` is invertible. Clear the denominators of
  -- its columns, to get a matrix `E`.
  obtain ⟨y, invertible⟩ := linearIndependent_iff_exists_det_ne_zero.1 independent
  choose c c_ne _ clears using fun l => values (y l)
  let E := of fun j l => c l * ψ (y l) (b j)
  have det_ne : E.det ≠ 0 :=
    (det_mul_row c _).trans_ne (mul_ne_zero (by simp [Finset.prod_eq_zero_iff, c_ne]) invertible)
  have small : IsSmallInteger (m * (B + B)) E.det := by
    simpa using IntegrallyDominates.det (M := E) (fun j l => clears l (.inl j))
      (by simpa using le_of_add_le_left few)
  -- The common factor is `det E` times the denominators `q μ` of the maps `ℓ μ`.
  choose q q_ne q_small dominated using columns
  have product : IsSmallInteger (Fintype.card β * B) (∏ μ, q μ) := by
    simpa using IntegrallyDominates.prod (I := .univ) fun μ _ => q_small μ
  refine ⟨E.det * ∏ μ, q μ, by simp [det_ne, Finset.prod_eq_zero_iff, q_ne],
    .mono (small.mul product) (by lia), fun i => ?_⟩
  -- Let `C` hold the coordinates of the `u i ν`. Border `E` by their values `C E` and by the
  -- matrix `L` of the `ℓ μ (b j)`, with its columns cleared. All entries are small, so the
  -- determinant is.
  choose C sum_eq using fun ν => (mem_span_range_iff_exists_fun ℂ).1 (mem i ν)
  let f := algebraMap ℂ S
  let L := of fun j μ => q μ • ℓ μ (b j)
  let M := fromBlocks (E.map f) L (-((of C).map f * E.map f)) 0
  have entries : ∀ j l, IntegrallyDominates B (l.elim 0 fun _ => d) w (M j l)
    | .inl j, .inl l => (clears l (.inl j)).map_of_empty f
    | .inl j, .inr μ => dominated μ j
    | .inr ν, .inl l => by
      simpa [M, E, Matrix.mul_apply, ← sum_eq, Finset.mul_sum, mul_left_comm] using
        ((clears l (.inr (i, ν))).map_of_empty f).neg
    | .inr _, .inr _ => .zero
  have bordered : IntegrallyDominates ((m + Fintype.card β) * (B + B)) (Fintype.card β * d) w
      M.det := by
    simpa using IntegrallyDominates.det entries (by simpa)
  -- A row operation shows that it is `det E` times the determinant of `C L`, the matrix of the
  -- `q μ • ℓ μ (u i ν)`.
  have pairings : (of C).map f * L = of fun ν μ => f (q μ) * ℓ μ (u i ν) := by
    ext
    simp [L, f, Matrix.mul_apply, ← sum_eq, ← Algebra.smul_def, Finset.smul_sum, smul_comm (q _)]
  have factors : M = fromBlocks 1 0 (-(of C).map f) 1 *
      fromBlocks (E.map f) L 0 ((of C).map f * L) := by
    simp [M, fromBlocks_multiply]
  have det_eq : M.det = (E.det * ∏ μ, q μ) • (of fun ν μ => ℓ μ (u i ν)).det := by
    simpa [factors, pairings, Algebra.smul_def, f.map_det, f, mul_assoc] using!
      congr(_ * $(det_mul_row ..))
  exact det_eq ▸ bordered

/-- **Functions with values of small height are bounded at all places.** Let `z` be coordinates,
among them `1`, on a variety of dimension `N ≤ τ.dim s` and degree at most `τ s`, as measured by the
Hilbert function. Let the points `ψ y`, the *nodes*, have coordinates of logarithmic height at most
`τ s`, and determine the polynomials of degree `(N + 1) K` in `z`. Let polynomials `φ i` of degree
`K` have values of logarithmic height at most `e` at each node, where `K < e` and `K ≤ 2 ^ τ s`.

Let `T` be a Taylor expansion at a point with values in a ring `S`: an algebra map to power series
over `S` in `N` variables that takes coordinates `t_j = z (J j)` to `a_j + X_j`. Let `w` be a family
in `S` and `|w| = max |w i|`. For each exponent `μ` of degree `r ≤ N K`, let the
coefficients of `X ^ μ` in the expansions of the monomials of degree `(N + 1) K` be, up to one
factor, dominated by `w` in degree `d` at the cost `r τ s`. Then the values of the `φ i` at this
point, the constant terms, times one nonzero algebraic integer, are integral over `ℤ[w]` and at most
`2 ^ (e τ (s + 10)) |w| ^ d` under every map to `ℂ`. The term `τ (s + 10)` of the scale bounds a
polynomial in `τ s` and `(N + 1) ^ N`; what matters is that the exponent is linear in `e`. -/
theorem Size.integrallyDominatesUpToDenominator_of_values [Finite κ] {τ : GrowthScale}
    {s N K d e : ℕ} {σ : Type} [Fintype σ] (hN : Fintype.card σ = N) (one_mem : 1 ∈ range z)
    {J : σ → κ} {T : R →ₐ[ℂ] MvPowerSeries σ S} {a : σ → S}
    (etale : ∀ j, T (z (J j)) = .C (a j) + .X j)
    (coefficients : ∀ μ : σ →₀ ℕ, μ.degree ≤ N * K →
      IntegrallyDominatesUpToDenominator (μ.degree * τ s) d w fun r : ↥(range z ^ ((N + 1) * K)) =>
        (T r).coeff μ)
    (le : K ≤ 2 ^ τ s) (dim_le : N ≤ τ.dim s)
    (hilbert : ∀ j : ℕ, finrank ℂ (span ℂ (range z) ^ j :) ≤ τ s * (j + 1) ^ N)
    (points : ∀ y, HasSmallDenominator (τ s) (ψ y ∘ z))
    (detects : ∀ r ∈ span ℂ (range z) ^ ((N + 1) * K), (∀ y, ψ y r = 0) → r = 0)
    (lt : K < e) {φ : ι → R} (mem : ∀ i, φ i ∈ span ℂ (range z) ^ K)
    (values : ∀ y, HasSmallDenominator e (ψ y ∘ φ)) :
    IntegrallyDominatesUpToDenominator (e * τ (s + 10)) d w fun i => (T (φ i)).constantCoeff := by
  -- Let `μ`, `ν` run over the `n` exponents with entries at most `K`, so of degree at most `N K`.
  -- Let `x ν = t ^ ν`, and let `ℓ μ` be the Taylor coefficient of `X ^ μ`.
  classical
  have degree_le (μ : σ → Fin (K + 1)) : (boxExponent μ).degree ≤ N * K := by
    simpa [Finsupp.degree_eq_sum, hN] using Finset.univ.sum_le_card_nsmul _ K fun j _ => (μ j).is_le
  let x (ν : σ → Fin (K + 1)) := ∏ j, z (J j) ^ (ν j : ℕ)
  have monomial (ν) : x ν ∈ range z ^ (N * K) := by
    apply Set.pow_subset_pow_right one_mem (degree_le ν)
    rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    exact finsetProd_mem_finsetProd _ _ _ fun j _ => Set.pow_mem_pow ⟨_, rfl⟩
  let ℓ (μ : σ → Fin (K + 1)) : R →ₗ[ℂ] S := .proj (boxExponent μ) ∘ₗ T.toLinearMap
  let n := Fintype.card (σ → Fin (K + 1))
  -- The `n`-th powers of the values are the determinants of the `ℓ μ (x ν φ i)`, the coefficients
  -- of the `(a + X) ^ ν T (φ i)`. Bound them as bordered determinants, with entries of the cost
  -- `B`.
  have power (f) : (of fun ν μ => ℓ μ (x ν * f)).det = (T f).constantCoeff ^ n := by
    simpa only [← etale, ← map_pow, ← map_prod, ← map_mul] using!
      (T f).det_coeff_prod_pow_mul a (K + 1)
  set B := e * τ (s + 5) with hB
  have budget : (N + 1) * K * τ s + (N * K * τ s + e) ≤ B := by
    grw [hB, dim_le, τ.dim_le_size, lt, ← show 1 + (τ s + 1) * (2 * τ s) ≤ τ (s + 5) by small]
    lia
  -- Some monomials `b j` form a basis of the forms of degree `(N + 1) K`. The nodes detect them.
  have finrank_le := hilbert ((N + 1) * K)
  have finite := Module.Finite.of_fg ((fg_span (R := ℂ) (finite_range z)).pow ((N + 1) * K))
  rw [span_pow] at detects mem finrank_le finite
  set G := range z ^ ((N + 1) * K) with hG
  obtain ⟨b, b_mem, span_eq, basis⟩ := exists_fun_fin_finrank_span_eq ℂ G
  have independent : LinearIndependent ℂ fun j y => ψ y (b j) :=
    basis.map (f := .pi fun y => (ψ y).toLinearMap) <| disjoint_def.2 fun r hr zero =>
      detects r (span_eq.le hr) (congrFun zero)
  -- The `x ν φ i` are such forms, and all of them have small values at the nodes.
  have rows (i ν) : x ν * φ i ∈ span ℂ (range b) := by
    rw [span_eq, hG, add_one_mul, pow_add, ← span_mul_span]
    exact Submodule.mul_mem_mul (subset_span (monomial ν)) (mem i)
  have products (y) : HasSmallDenominator (N * K * τ s + e)
      fun q : ι × _ => ψ y (x q.2 * φ q.1) := by
    simpa using! ((points y).of_mem_pow fun q : ι × _ => monomial q.2).mul
      ((values y).comp Prod.fst)
  have monomials (y) : HasSmallDenominator ((N + 1) * K * τ s) fun j => ψ y (b j) :=
    (points y).of_mem_pow b_mem
  have heights (y) :
      HasSmallDenominator B (ψ y <| Sum.elim b (fun q : ι × _ => x q.2 * φ q.1) ·) :=
    .mono (HasSmallDenominator.of_sum (monomials y) (products y)) budget
  have columns (μ) : IntegrallyDominatesUpToDenominator B d w (ℓ μ <| b ·) :=
    ((coefficients _ (degree_le μ)).comp fun j => ⟨b j, b_mem j⟩).mono (by grw [degree_le]; lia)
  -- The bordered matrix has at most `n τ (s + 4)` rows.
  have card : n = (K + 1) ^ N := by simp [n, hN]
  have order := calc finrank ℂ (span ℂ G) + n
    _ ≤ τ s * ((K + 1) * (N + 1)) ^ N + n := by
      grw [finrank_le, show (N + 1) * K + 1 ≤ (K + 1) * (N + 1) by lia]
    _ = n * (τ s * (N + 1) ^ N + 1) := by rw [mul_pow, ← card, mul_add_one, mul_left_comm]
    _ ≤ n * τ (s + 4) := by grw [show τ s * (N + 1) ^ N + 1 ≤ τ (s + 4) by small]
  have few : n * τ (s + 4) ≤ 2 ^ B := by
    grw [card, hB, ← Nat.le_mul_of_pos_left (τ (s + 5)) lt.pos]
    small
  have powers : IntegrallyDominatesUpToDenominator (n * (τ (s + 4) * (B + B))) (n * d) w
      fun i => (T (φ i)).constantCoeff ^ n := by
    simpa only [power] using
      (integrallyDominatesUpToDenominator_det independent rows heights columns
      (order.trans few)).mono (by grw [← mul_assoc, ← order])
  -- Take `n`-th roots.
  have cost : τ (s + 4) * (B + B) ≤ e * τ (s + 10) := by
    grw [hB, ← show τ (s + 4) * 2 * τ (s + 5) ≤ τ (s + 10) by small]
    lia
  exact (powers.of_pow Fintype.card_pos).mono cost

end Nodes

namespace MvPolynomial

variable {σ α ι : Type}

/-- **Grids lie on no hypersurface of small degree.** Let the columns of `A` span the space. A
polynomial `Q` that is zero at the points `A n`, for all vectors `n` of integers from `1` to
`deg Q + 1`, is zero. -/
theorem eq_zero_of_forall_eval_mulVec [Fintype α] {A : Matrix σ α ℂ} (onto : A.mulVec.Surjective)
    {Q : MvPolynomial σ ℂ}
    (zero : ∀ n : α → ℕ, (∀ a, n a ∈ Ioc 0 (Q.totalDegree + 1)) → eval (A *ᵥ (n ·)) Q = 0) :
    Q = 0 := by
  -- The linear substitution `T` turns the points into a box, on which only `0` vanishes.
  let T := A.toMvPolynomial
  have value (z) : eval z (aeval T Q) = eval (A *ᵥ z) Q :=
    (comp_aeval_apply T (aeval z) Q).trans (by simp [T, toMvPolynomial_eval_eq_apply])
  have degree_le : (aeval T Q).totalDegree ≤ Q.totalDegree :=
    (totalDegree_aeval_le_mul (toMvPolynomial_totalDegree_le _) Q).trans_eq (mul_one _)
  -- It reaches each point, so takes `Q ≠ 0` to a nonzero polynomial.
  by_contra ne
  have substituted : aeval T Q ≠ 0 := fun eq =>
    ne (funext (onto.forall.2 fun z => by rw [← value, eq, map_zero, map_zero]))
  obtain ⟨n, n_le, value_ne⟩ :=
    exists_eval_add_natCast_ne_zero substituted degree_le Nat.cast_injective.injOn 1
  exact value_ne ((value _).trans (by simpa using zero (1 + n ·) (by grind)))

variable [Fintype σ]

/-- **Interpolation of polynomials.** Let `τ` be a growth scale and `N ≤ τ.dim t`. Let the points
`y n` of `ℂ ^ N` have logarithmic height at most `τ t`: the coordinates have a common denominator,
and it and the numerators are algebraic integers with conjugates at most `2 ^ τ t`
(`HasSmallDenominator`). Let them lie on no hypersurface of degree `(N + 1) K`; a large grid is an
example. Take polynomials of degree at most `K`, where `K < e` and `K ≤ 2 ^ τ t`, whose values at
each `y n` have height at most `e`. Then their values at any point `x` of height at most `τ t` have
height at most `e τ (t + 20)`. -/
theorem hasSmallDenominator_eval {τ : GrowthScale} {t K e : ℕ} (card_le : Fintype.card σ ≤ τ.dim t)
    {P : ι → MvPolynomial σ ℂ} (degree : ∀ i, (P i).totalDegree ≤ K) (lt : K < e)
    (le : K ≤ 2 ^ τ t) {y : α → σ → ℂ} (points : ∀ n, HasSmallDenominator (τ t) (y n))
    (detects : ∀ Q : MvPolynomial σ ℂ, Q.totalDegree ≤ (Fintype.card σ + 1) * K →
      (∀ n, eval (y n) Q = 0) → Q = 0)
    (values : ∀ n, HasSmallDenominator e fun i => eval (y n) (P i))
    {x : σ → ℂ} (point : HasSmallDenominator (τ t) x) :
    HasSmallDenominator (e * τ (t + 20)) fun i => eval x (P i) := by
  -- Take the coordinates `z = (1, X - x)` centred at `x`. At the nodes they have small values.
  set N := Fintype.card σ
  let z (c : σ → ℂ) (o : Option σ) : MvPolynomial σ ℂ := o.elim 1 fun j => X j - C (c j)
  have coordinates (n) : HasSmallDenominator (τ (t + 10)) (aeval (y n) ∘ z x) := by
    obtain ⟨d, ne, small, clears⟩ := (points n).of_sum (x := Sum.elim (y n) x) point
    refine .mono (e := _ + 1) ⟨d, ne, small.mono le_self_add, ?_⟩ (by small)
    simpa [z, Option.forall, small.mono, mul_sub] using fun j =>
      (clears (.inl j)).sub (clears (.inr j))
  -- The forms of degree `d` in `z` are the polynomials of degree at most `d`.
  have centre (c c') : span ℂ (range (z c)) ≤ span ℂ (range (z c')) := by
    have mem (o) : z c' o ∈ span ℂ (range (z c')) := subset_span ⟨o, rfl⟩
    refine span_le.2 (range_subset_iff.2 (Option.rec (mem none) fun j => ?_))
    simpa [z, smul_eq_C_mul] using add_mem (mem j) (smul_mem _ (c' j - c j) (mem none))
  have forms_eq (d : ℕ) : span ℂ (range (z x)) ^ d = restrictTotalDegree σ ℂ d := by
    rw [← map_dehomogenize_homogeneousSubmodule, dehomogenize, map_homogeneousSubmodule_aeval,
      (centre x 0).antisymm (centre 0 x)]
    simp +unfoldPartialApp [z]
  have hilbert (d : ℕ) : finrank ℂ (span ℂ (range (z x)) ^ d :) ≤ τ (t + 10) * (d + 1) ^ N := by
    grw [forms_eq, finrank_restrictTotalDegree_le, ← τ.one_le, one_mul]
  -- The Taylor expansion at `x` of a monomial in `z` is a monomial, with coefficients `0` and `1`.
  let T := (coeToMvPowerSeries.algHom ℂ).comp (taylor x).toAlgHom
  have coefficients (μ d e) :
      HasSmallDenominator e fun Q : ↥(range (z x) ^ d) => (T Q).coeff μ := by
    refine .of_integrallyDominates fun ⟨Q, mem⟩ => ?_
    obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.1 mem
    choose o eq using hf
    have factor (o) : T (z x o) = .monomial (o.elim 0 (.single · 1)) 1 := by
      cases o <;> simp [T, z, MvPowerSeries.X_def]
    classical
    simp [← eq, factor, MvPowerSeries.prod_monomial, MvPowerSeries.coeff_monomial, apply_ite,
      IntegrallyDominates.one, IntegrallyDominates.zero]
  -- Interpolate at `x`. The constant terms of the expansions are the values there.
  have etale (j) : T (z x (some j)) = .C 0 + .X j := by simp [T, z]
  simp only [← mem_restrictTotalDegree, ← forms_eq] at degree detects
  have interpolated : HasSmallDenominator (e * τ (t + 20)) fun i => (T (P i)).constantCoeff :=
    integrallyDominatesUpToDenominator_of_values (ψ := (aeval <| y ·)) rfl ⟨none, rfl⟩ etale
      (fun μ _ => coefficients μ ..) (le := by small) (dim_le := by small) hilbert coordinates
      detects lt degree values
  simpa [T, ← constantCoeff_taylor] using! interpolated

end MvPolynomial


