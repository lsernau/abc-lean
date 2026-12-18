import Lib.Curve.Differential.Expansion
import Lib.Curve.Pointed.Punctured
import Lib.Curve.PlaneModel.Monic
import Lib.Curve.Weierstrass.Equation

/-!
# Monic functions at a rational place and the Weierstrass gap theorem

This file studies the functions on a curve that have a single pole, and the equation between two of
them. Let `x` be a place of degree one of a function field `L / K` of genus `g`, and `t` a
uniformiser at `x`. A function is *monic* of order `k` if it is `t ^ (-k) + ⋯` at `x` and has no
other pole (`IsMonic`); this depends only on `t` modulo `t ^ 2`, that is, on a tangent vector. The
orders that occur are the *pole orders*, and the other natural numbers are the *gaps*.

Over a perfect field there are exactly `g` gaps, by Riemann–Roch (`encard_compl_poleOrders`). Monic
functions `y`, `f` of coprime positive orders `q`, `k` have coprime degrees, so they generate `L`,
and they satisfy a Weierstrass equation `f ^ q + ⋯ = y ^ k` (`IsWeierstrassPair`). Any two Laurent
series `X ^ (-q) + ⋯` and `X ^ (-k) + ⋯` that solve it are the expansions of `y` and `f` in some
parameter (`IsWeierstrassPair.exists_isExpansionAlong_smul`), and each such equation occurs if `K`
is perfect and `q ≠ 0` in `K` (`exists_isWeierstrassPair`). The file also defines curves with a
distinguished place and `n` marked places (`Pointed`), whose equations are the subject of
`Lib.Curve.Weierstrass.Form`.

Reference: the Weierstrass gap theorem; Miura's canonical form, as in Ayano, Sigma functions for
telescopic curves, Osaka J. Math. 51 (2014), §1; Baker, Abelian Functions, 1897, ch. V; Krichever's
dictionary, as in Mumford, 1978, §2.
-/

open IntermediateField LaurentSeries Module Weierstrass WithZero
open scoped LaurentSeries Polynomial Polynomial.Bivariate

noncomputable section

/-- Bézout's identity in natural numbers: `q j = k i + 1` is solvable for coprime positive `q`,
`k`. -/
theorem Nat.Coprime.exists_mul_eq_mul_add_one {q k : ℕ} (coprime : q.Coprime k)
    (hq : 0 < q) (hk : 0 < k) :
    ∃ i j, q * j = k * i + 1 := by
  obtain ⟨i, euler⟩ :=
    (Nat.modEq_iff_exists_eq_add (Nat.one_le_pow _ _ hq)).1 (Nat.ModEq.pow_totient coprime).symm
  exact ⟨i, _, by rw [mul_pow_sub_one (Nat.totient_pos.2 hk).ne', euler, add_comm]⟩

namespace Curve

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {j k q n : ℕ}

namespace Place

variable (x : Place K L) (t u : L)

/-- The Weierstrass semigroup at `x`: the orders of the poles at `x` of the nonzero functions that
are regular off `x`. It contains `0`, the order of the constants. -/
def poleOrders : Set ℕ := {k | ∃ f ∈ x.affineRing, x.1 f = exp (k : ℤ)}

/-- The functions `t` and `u` have the same leading term at `x`: the quotient `u / t` has the value
one there. For uniformisers this says that they define the same tangent vector. -/
def IsTangent : Prop := x ∈ fibre K (u / t) 1

/-- The function `f` is *monic* of order `k` with respect to the uniformiser `t`: it is
`t ^ (-k) + ⋯` at `x` and has no other pole. On the line, with `x = ∞` and `t = 1 / z`, these
are the monic polynomials in `z` of degree `k`. -/
@[mk_iff]
structure IsMonic (k : ℕ) (f : L) : Prop where
  /-- The function `t` is a uniformiser. -/
  ord_eq : x.ord t = 1
  /-- The function has no pole other than `x`. -/
  regular : f ∈ x.affineRing
  /-- The leading term at `x` is `t ^ (-k)`: the product `f t ^ k` has the value one there. -/
  leading : x ∈ fibre K (f * t ^ k) 1

/-- At the rational place `x` the functions `y = t ^ (-q) + ⋯` and `f = t ^ (-k) + ⋯` have coprime
pole orders and no other pole, and `c` lists the coefficients of their Weierstrass equation. They
map the curve birationally onto a plane curve with one point at infinity. -/
structure IsWeierstrassPair (y f : L) (c : Term q k → K) : Prop where
  /-- The place is rational. -/
  deg_eq : x.deg = 1
  pos_fst : 0 < q
  pos_snd : 0 < k
  coprime : q.Coprime k
  isMonic_fst : x.IsMonic t q y
  isMonic_snd : x.IsMonic t k f
  /-- The equation `f ^ q + ∑ c (i, j) f ^ i y ^ j = y ^ k` holds. -/
  isRoot : IsRoot c y f

variable {x t u} {f h y : L} {ι : L →ₐ[K] K⸨X⸩} {μ : K}

theorem zero_mem_poleOrders : 0 ∈ x.poleOrders := ⟨1, one_mem _, by simp⟩

theorem mem_poleOrders_iff : k ∈ x.poleOrders ↔ ∃ f ∈ x.affineRing, x.ord f = -k := by
  refine ⟨fun ⟨f, regular, pole⟩ ↦ ⟨f, regular, x.ord_eq_neg_of_valuation_eq_exp pole⟩,
    fun ⟨f, regular, ord_eq⟩ ↦ ?_⟩
  obtain rfl | ne := eq_or_ne f 0
  · exact (by simpa using ord_eq : k = 0) ▸ zero_mem_poleOrders
  · exact ⟨f, regular, by simp [x.valuation_eq_exp_neg_ord ne, ord_eq]⟩

/-! ### Leading terms -/

theorem isTangent_refl (ht : t ≠ 0) : x.IsTangent t t := by
  simp [IsTangent, mem_fibre, ht]

namespace IsTangent

variable (tangent : x.IsTangent t u)
include tangent

theorem ne_zero : t ≠ 0 := fun zero ↦ by simp [IsTangent, mem_fibre, zero] at tangent

theorem ord_eq : x.ord u = x.ord t := x.1.ord_congr <| by
  simpa [div_eq_one_iff_eq, tangent.ne_zero] using fibre.valuation_eq_one tangent one_ne_zero

theorem symm : x.IsTangent u t := by simpa [IsTangent] using inv_mem_fibre tangent one_ne_zero

theorem smul (hμ : μ ≠ 0) : x.IsTangent (μ • t) (μ • u) := by
  simpa [IsTangent, Algebra.smul_def, mul_div_mul_left, hμ] using tangent

end IsTangent

/-- A unit at a rational place has a nonzero constant multiple with the value one. -/
theorem exists_smul_mem_fibre (hx : x.deg = 1) (unit : x.1 f = 1) :
    ∃ c ≠ (0 : K), x ∈ fibre K (c • f) 1 :=
  have ne := x.value_ne_zero hx unit
  ⟨(x.value f)⁻¹, inv_ne_zero ne,
    by simpa [ne] using smul_mem_fibre (x.mem_fibre_value hx unit.le) (x.value f)⁻¹⟩

/-- Two uniformisers at a rational place have the same leading term up to a nonzero constant
factor. -/
theorem exists_isTangent_smul (hx : x.deg = 1) (ht : x.ord t = 1) (hu : x.ord u = 1) :
    ∃ μ ≠ (0 : K), x.IsTangent (μ • t) u := by
  obtain ⟨μ, ne, value⟩ := exists_smul_mem_fibre (f := t / u) hx
    (by simp [x.valuation_eq_exp_neg_one_of_ord_eq_one, ht, hu])
  exact ⟨μ, ne, .symm (by rwa [IsTangent, smul_div_assoc])⟩

/-! ### Expansions -/

namespace IsExpansionAlong

variable (hι : x.IsExpansionAlong t ι)
include hι

/-- The derivative of `t = X + ⋯` is `1 + ⋯`. -/
theorem startsWith_derivative : StartsWith (derivative K (ι t)) 0 1 := by
  simpa [-derivative_apply] using hι.startsWith.derivative

/-- The function `u` has the same leading term as `t` if and only if its expansion is `X + ⋯`. -/
theorem isTangent_iff : x.IsTangent t u ↔ StartsWith (ι u) 1 1 := by
  simp [hι.startsWith_iff, IsTangent]

/-- An expansion along `t` is also one along each `u` with the same leading term. -/
theorem of_isTangent (tangent : x.IsTangent t u) : x.IsExpansionAlong u ι :=
  ⟨hι.valuation_map, hι.isTangent_iff.1 tangent⟩

/-- Let `ι` and `κ` be expansions along `t` and `μ t`. If `ι f = c X ^ m + ⋯`, then
`κ f = c (X / μ) ^ m + ⋯`. -/
theorem startsWith_smul {κ} (hκ : x.IsExpansionAlong (μ • t) κ) {m : ℤ} {c : K}
    (start : StartsWith (ι f) m c) : StartsWith (κ f) m (μ⁻¹ ^ m * c) := by
  have same : f / (μ • t) ^ m = μ⁻¹ ^ m • (f / t ^ m) := by
    simp [Algebra.smul_def, mul_zpow, div_eq_mul_inv, mul_assoc, mul_comm]
  rw [hκ.startsWith_iff, same]
  exact smul_mem_fibre (hι.startsWith_iff.1 start) _

/-- Substituting `b X` for `X` in an expansion with `t = X + ⋯` gives an expansion with
`t / b = X + ⋯`. -/
theorem rescale_comp (b : Kˣ) : x.IsExpansionAlong (b.1⁻¹ • t) ((rescale b).comp ι) := by
  refine x.isExpansionAlong_of_zero_le_orderTop ?_ fun f hf ↦ ?_
  · simpa [algHom_smul] using (hι.startsWith.rescale_unit b).smul b.1⁻¹
  · exact le_orderTop_of_coeff_eq_zero (hι.valuation_le_exp_iff_le_orderTop.1 hf)

end IsExpansionAlong

/-! ### Monic functions -/

theorem valuation_mul_pow (ht : x.ord t = 1) : x.1 (f * t ^ k) = x.1 f / exp (k : ℤ) := by
  simp [x.valuation_eq_exp_neg_one_of_ord_eq_one ht, ← exp_nsmul, div_eq_mul_inv]

/-- A function is monic of order `k` if and only if it is regular off `x` and its expansion along
`t` is `X ^ (-k) + ⋯`. -/
theorem IsExpansionAlong.isMonic_iff (hι : x.IsExpansionAlong t ι) :
    x.IsMonic t k f ↔ f ∈ x.affineRing ∧ StartsWith (ι f) (-k) 1 := by
  simp [Place.isMonic_iff, hι.startsWith_iff, hι.ord_eq]

/-- A function that is regular off `x` is monic of order `k` if its expansion comes from a series
`s` over a field `E` that has the order `-k` and the leading coefficient one. -/
theorem IsExpansionAlong.isMonic_of_eq_mapRingHom (hι : x.IsExpansionAlong t ι) {E : Type*}
    [Field E] {ε : E →+* K} {s : E⸨X⸩} (regular : f ∈ x.affineRing)
    (series : ι f = mapRingHom ε s) (order : s.order = -k) (leading : s.leadingCoeff = 1) :
    x.IsMonic t k f :=
  hι.isMonic_iff.2 ⟨regular, by
    simpa [series] using ((startsWith_iff_order_eq one_ne_zero).2 ⟨order, leading⟩).map ε⟩

theorem isMonic_one (ht : x.ord t = 1) : x.IsMonic t 0 1 :=
  ⟨ht, one_mem _, by simp [mem_fibre]⟩

namespace IsMonic

variable (hf : x.IsMonic t k f)
include hf

theorem mul (hh : x.IsMonic t j h) : x.IsMonic t (k + j) (f * h) :=
  ⟨hf.ord_eq, mul_mem hf.regular hh.regular,
    by simpa [pow_add, mul_mul_mul_comm] using mul_mem_fibre hf.leading hh.leading⟩

theorem pow (j : ℕ) : x.IsMonic t (k * j) (f ^ j) :=
  ⟨hf.ord_eq, pow_mem hf.regular j, by simpa [mul_pow, pow_mul] using pow_mem_fibre hf.leading j⟩

/-- If `f` is monic of order `k` with respect to `t`, then `μ ^ k f` is so with respect to
`t / μ`. -/
theorem smul (hμ : μ ≠ 0) : x.IsMonic (μ⁻¹ • t) k (μ ^ k • f) :=
  ⟨(x.ord_smul (inv_ne_zero hμ) t).trans hf.ord_eq, Subalgebra.smul_mem _ hf.regular _,
    by simpa [smul_pow, smul_smul, hμ] using hf.leading⟩

/-- Along the parameter `X = μ t + ⋯` a function `t ^ (-k) + ⋯` has the expansion
`(μ / X) ^ k + ⋯`. -/
theorem startsWith_smul (hι : x.IsExpansionAlong (μ • t) ι) : StartsWith (ι f) (-k) (μ ^ k) := by
  simpa [hι.startsWith_iff, smul_pow] using smul_mem_fibre hf.leading (μ ^ k)

theorem of_isTangent (tangent : x.IsTangent t u) : x.IsMonic u k f :=
  ⟨tangent.ord_eq.trans hf.ord_eq, hf.regular, by
    simpa [mul_assoc, ← mul_pow, mul_div_cancel₀ u tangent.ne_zero] using
      mul_mem_fibre hf.leading (pow_mem_fibre tangent k)⟩

/-- If `f` and `h` are monic of the orders `k` and `k + 1`, then `f / h` has the same leading term
as `t`. -/
theorem isTangent_div (hh : x.IsMonic t (k + 1) h) : x.IsTangent t (f / h) := by
  have ne : t ≠ 0 := fun zero ↦ by simpa [zero] using hf.ord_eq
  have quotient : f / h / t = f * t ^ k * (h * t ^ (k + 1))⁻¹ := by field
  simpa [IsTangent, quotient] using
    mul_mem_fibre hf.leading (inv_mem_fibre hh.leading one_ne_zero)

theorem valuation_eq : x.1 f = exp (k : ℤ) := by
  simpa [valuation_mul_pow hf.ord_eq, div_eq_one_iff_eq, -map_mul] using
    fibre.valuation_eq_one hf.leading one_ne_zero

theorem mem_poleOrders : k ∈ x.poleOrders := ⟨f, hf.regular, hf.valuation_eq⟩

/-- A monic function of positive order has a pole at `x`. -/
theorem one_lt_valuation (hk : 0 < k) : 1 < x.1 f := by simpa [hf.valuation_eq, ← exp_zero]

/-- A place at which a monic function of positive order is regular is not `x`. -/
theorem ne_of_mem (hk : 0 < k) {P : Place K L} (mem : P.1 f ≤ 1) : P ≠ x :=
  fun eq ↦ (hf.one_lt_valuation hk).not_ge (eq ▸ mem)

/-- A monic function of positive order is not constant. -/
theorem transcendental (hk : 0 < k) : Transcendental K f :=
  x.transcendental_of_ord_ne_zero (x.one_lt_valuation_iff.1 (hf.one_lt_valuation hk)).ne

/-- A monic function of order `k` remains one after adding a function that is regular off `x` and
has a pole of order less than `k`. -/
theorem add (regular : h ∈ x.affineRing) (lt : x.1 h < exp (k : ℤ)) : x.IsMonic t k (f + h) :=
  have small : x.1 (h * t ^ k) < 1 := by rwa [valuation_mul_pow hf.ord_eq, div_lt_one₀ exp_pos]
  ⟨hf.ord_eq, add_mem hf.regular regular,
    by simpa [mem_fibre, add_mul, add_sub_right_comm] using x.1.map_add_lt hf.leading small⟩

/-- The difference of two monic functions of order `k` has a pole of order less than `k`. -/
theorem valuation_sub_lt (hh : x.IsMonic t k h) : x.1 (f - h) < exp (k : ℤ) := by
  rw [← div_lt_one₀ exp_pos, ← valuation_mul_pow hf.ord_eq, sub_mul]
  simpa using x.1.map_sub_lt hf.leading hh.leading

/-- If `f` is monic of order `k`, the monic functions of order `k` form the coset
`f + L((k - 1) x)`. -/
theorem isMonic_iff_sub_mem :
    x.IsMonic t k h ↔ h - f ∈ Divisor.sections (.single x (k - 1 : ℤ)) := by
  rw [x.mem_sections_single_iff, ← lt_exp_iff_le_exp_sub_one]
  exact ⟨fun hh ↦ ⟨sub_mem hh.regular hf.regular, hh.valuation_sub_lt hf⟩,
    fun ⟨regular, lt⟩ ↦ by simpa using hf.add regular lt⟩

end IsMonic

/-! ### Gaps -/

namespace IsExpansionAlong

variable [IsFunctionField K L] (hι : x.IsExpansionAlong t ι) (regular : f ∈ x.affineRing)
include hι regular

/-- The expansion of a function regular off `x` starts in a degree `-j`, where `j` is a pole
order. -/
theorem exists_order_eq : ∃ j ∈ x.poleOrders, (ι f).order = -j := by
  -- Only the function zero vanishes at `x`.
  have nonpos : x.ord f ≤ 0 := le_of_not_gt fun pos ↦ by
    simp [eq_zero_of_mem_affineRing regular (x.valuation_lt_one_of_ord_pos pos)] at pos
  obtain ⟨j, eq⟩ := Int.exists_eq_neg_ofNat nonpos
  exact ⟨j, mem_poleOrders_iff.2 ⟨f, regular, eq⟩, (hι.order_map f).trans eq⟩

/-- Let `f = c X ^ m + ⋯` be regular off `x`. If `-m` is not a pole order, then `c = 0`. -/
theorem eq_zero_of_startsWith {m : ℤ} {c : K} (start : StartsWith (ι f) m c)
    (gap : ∀ j ∈ x.poleOrders, -(j : ℤ) ≠ m) : c = 0 := by
  obtain ⟨j, hj, eq⟩ := hι.exists_order_eq regular
  exact by_contra fun ne ↦ gap j hj (eq.symm.trans (start.order_eq ne))

/-- A function regular off `x` is zero if its coefficient of `X ^ (-j)` vanishes for every pole
order `j`. -/
theorem eq_zero_of_coeff_poleOrders (zero : ∀ j ∈ x.poleOrders, (ι f).coeff (-j) = 0) : f = 0 := by
  obtain ⟨j, hj, eq⟩ := hι.exists_order_eq regular
  rw [← map_eq_zero ι, ← HahnSeries.coeff_order_eq_zero, eq, zero j hj]

end IsExpansionAlong

/-- Over a perfect field `K`, a monic function whose order is nonzero in `K` is separating. -/
theorem IsMonic.isSeparating [IsFunctionField K L] [PerfectField K] (hf : x.IsMonic t k f)
    (tame : (k : K) ≠ 0) : IsSeparating K f :=
  isSeparating_iff_diff_ne_zero.2 <| x.diff_ne_zero_of_ord_ne_zero
    (by simpa [x.ord_eq_neg_of_valuation_eq_exp hf.valuation_eq] using tame)

section Rational

variable (hx : x.deg = 1)
include hx

/-- A function with a pole of order exactly `k` at a rational place and no other pole has a nonzero
constant multiple that is monic. -/
theorem exists_isMonic_smul (ht : x.ord t = 1) (regular : f ∈ x.affineRing)
    (pole : x.1 f = exp (k : ℤ)) :
    ∃ c ≠ (0 : K), x.IsMonic t k (c • f) := by
  obtain ⟨c, ne, value⟩ := exists_smul_mem_fibre (f := f * t ^ k) hx
    (by rw [valuation_mul_pow ht, pole, div_self exp_ne_zero])
  exact ⟨c, ne, ht, Subalgebra.smul_mem _ regular c, by rwa [smul_mul_assoc]⟩

/-- Each pole order at a rational place is the order of a monic function. -/
theorem exists_isMonic (ht : x.ord t = 1) : k ∈ x.poleOrders → ∃ f, x.IsMonic t k f :=
  fun ⟨_, regular, pole⟩ ↦ (exists_isMonic_smul hx ht regular pole).elim fun _ monic ↦ ⟨_, monic.2⟩

variable [IsFunctionField K L]

open Classical in
/-- The dimension of the Riemann–Roch space `L(k x)` exceeds that of `L((k - 1) x)` by one if `k` is
a pole order, and equals it otherwise. -/
theorem ell_single_eq_add_ite (k : ℕ) : Divisor.ell (.single x k) =
    Divisor.ell (.single x (k - 1)) + if k ∈ x.poleOrders then 1 else 0 := by
  -- The dimension grows by at most the degree of `x`, and it grows exactly at the pole orders.
  let D : Divisor K L := .single x k
  have le : D - .single x 1 ≤ D := sub_le_self _ (by simp)
  have le_add : (D.ell : ℤ) ≤ (D - .single x 1).ell + 1 := by
    simpa [hx] using Divisor.ell_le_ell_add_deg_sub le
  have jump : (D - .single x 1).ell < D.ell ↔ k ∈ x.poleOrders := by
    grind [Divisor.ell_sub_single_lt_iff, mem_sections_single_iff, poleOrders]
  rw [Finsupp.single_sub]
  grind [Divisor.ell_mono le]

section Perfect

variable [PerfectField K]

/-- **Riemann–Roch for multiples of a rational place**, over a perfect field: `ℓ(m x) = m + 1 - g`
for `m ≥ 2 g - 1`. -/
theorem ell_single_of_le {m : ℤ} (hm : 2 * genus K L - 1 ≤ m) :
    (Divisor.ell (.single x m) : ℤ) = m + 1 - genus K L := by
  have := x.isIntegrallyClosedIn_of_deg_eq_one hx
  simpa [hx] using
    Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (D := .single x m) (by simpa [hx] using hm)

/-- At a rational place of a function field of genus `g` over a perfect field, every `k ≥ 2 g` is a
pole order: the dimension of `L(k x)` exceeds that of `L((k - 1) x)`. -/
theorem mem_poleOrders_of_le (hk : 2 * genus K L ≤ k) : k ∈ x.poleOrders := by
  grind [ell_single_eq_add_ite hx k, ell_single_of_le hx]

open Finset in
/-- **Weierstrass gap theorem.** At a rational place of a function field over a perfect field, the
number of natural numbers that are not pole orders is the genus. -/
theorem encard_compl_poleOrders : x.poleOrdersᶜ.encard = genus K L := by
  -- Each number below `k` is a gap or adds one to the dimension of `L((k - 1) x)`. For `k = 2 g`
  -- this dimension is `g`, and no gaps follow.
  classical
  set g := genus K L
  have count (k : ℕ) :
      Divisor.ell (.single x (k - 1)) + #{j ∈ range k | j ∉ x.poleOrders} = k := by
    induction k with
    | zero => simpa using Divisor.ell_eq_zero_of_deg_neg (by simp [hx])
    | succ k ih =>
      rw [Nat.cast_succ, add_sub_cancel_right, ell_single_eq_add_ite hx]
      grind [card_filter, sum_range_succ]
  have ell_eq : (Divisor.ell (.single x ((2 * g : ℕ) - 1)) : ℤ) = g := by
    grind [ell_single_of_le hx]
  have gaps : x.poleOrdersᶜ = ↑{j ∈ range (2 * g) | j ∉ x.poleOrders} := by
    ext j
    grind [mem_poleOrders_of_le hx (k := j)]
  rw [gaps, Set.encard_coe_eq_coe_finsetCard, Nat.cast_inj]
  grind [count (2 * g)]

/-- Over a perfect field, if some function has a simple pole at a rational place and no other pole,
its powers leave no gap, so the genus is zero. -/
theorem genus_eq_zero_of_one_mem_poleOrders (one : 1 ∈ x.poleOrders) : genus K L = 0 := by
  obtain ⟨τ, regular, pole⟩ := one
  have no_gap : x.poleOrders = Set.univ :=
    Set.eq_univ_of_forall fun j ↦ ⟨τ ^ j, pow_mem regular j, by simp [pole, ← exp_nsmul]⟩
  simpa [no_gap] using (encard_compl_poleOrders hx).symm

omit hx in
/-- Over a perfect field, a function field of genus zero with a rational place `x` is generated by a
function whose only pole is a simple one at `x`: there is no gap, and such a function has degree
one. -/
theorem _root_.Curve.exists_adjoin_eq_top_of_genus_eq_zero (hg : genus K L = 0) (hx : x.deg = 1) :
    ∃ t ∈ x.affineRing, x.1 t = exp 1 ∧ K⟮t⟯ = ⊤ :=
  have ⟨t, regular, pole⟩ := mem_poleOrders_of_le hx (k := 1) (by omega)
  ⟨t, regular, pole, finrank_eq_one_iff_eq_top.1 (x.finrank_adjoin_eq hx regular pole)⟩

end Perfect

namespace IsMonic

variable (hy : x.IsMonic t q y)
include hy

/-- A monic function `y` of order `q` has degree `q`: this is the degree of `L` over `K(y)`. -/
theorem finrank_eq : finrank K⟮y⟯ L = q := x.finrank_adjoin_eq hx hy.regular hy.valuation_eq

/-- Two monic functions of coprime orders generate the function field. -/
theorem adjoin_eq_top (hf : x.IsMonic t k f) (coprime : q.Coprime k) : K⟮y, f⟯ = ⊤ :=
  finrank_eq_one_iff_eq_top.1 <| Nat.eq_one_of_dvd_coprimes coprime
    (hy.finrank_eq hx ▸ finrank_dvd_of_le_left (adjoin.mono K _ _ (by simp)))
    (hf.finrank_eq hx ▸ finrank_dvd_of_le_left (adjoin.mono K _ _ (by simp)))

variable (hq : 0 < q) (hf : x.IsMonic t k f) (hk : 0 < k) (coprime : q.Coprime k)
include hq hf hk coprime

omit hk in
/-- Functions `y = t ^ (-q) + ⋯` and `f = t ^ (-k) + ⋯` without other poles, of coprime orders with
`q > 0`, are the coordinates of a plane model whose equation is monic of degree `q` in `f`. -/
theorem exists_isMonicPlaneModel : ∃ G : K[X][Y], IsMonicPlaneModel G y f ∧ G.natDegree = q := by
  -- The function `f` is regular wherever `y` is.
  obtain ⟨G, monic, equation⟩ := exists_monic_isIrreducibleEquation (hy.transcendental hq)
    fun P finite ↦ hf.regular P (hy.ne_of_mem hq finite)
  have model : IsMonicPlaneModel G y f :=
    ⟨⟨equation, hy.adjoin_eq_top hx hf coprime⟩, monic⟩
  refine ⟨G, model, ?_⟩
  rw [← Polynomial.Bivariate.degreeOf_one_equivMvPolynomial, ← model.finrank_eq_degreeOf,
    hy.finrank_eq hx]

open Finset Polynomial in
/-- Functions `y = t ^ (-q) + ⋯` and `f = t ^ (-k) + ⋯` without other poles, of coprime orders,
satisfy an equation `f ^ q + ∑ c (i, j) f ^ i y ^ j = y ^ k` with `i k + j q < k q`. -/
theorem exists_isWeierstrassPair : ∃ c : Term q k → K, x.IsWeierstrassPair t y f c := by
  -- By the monic equation `G` the function `y ^ k - f ^ q` is a combination of the monomials
  -- `m (i, j) = f ^ i y ^ j` with `i < q`.
  obtain ⟨G, model, degree⟩ := hy.exists_isMonicPlaneModel hx hq hf coprime
  let m (p : Fin q × ℕ) := f ^ (p.1 : ℕ) * y ^ p.2
  obtain ⟨d, eq⟩ : ∃ d : _ →₀ K, (d.sum fun p r ↦ r • m p) = y ^ k - f ^ q := by
    let M := Submodule.span K (.range m)
    -- Expand a polynomial `a` in `y`.
    have term (i : Fin q) (a : K[X]) : a.aeval y * f ^ (i : ℕ) ∈ M := by
      rw [aeval_eq_sum_range, sum_mul]
      exact sum_mem fun j _ ↦ by
        simpa [m, mul_comm] using M.smul_mem (a.coeff j) (Submodule.subset_span ⟨(i, j), rfl⟩)
    have relation : -f ^ q = ∑ i : Fin q, (G.coeff i).aeval y * f ^ (i : ℕ) := by
      simpa [degree, sum_range, neg_eq_iff_add_eq_zero, eval_finsetSum] using
        congr(aevalAeval y f $model.monic.as_sum).symm.trans model.aevalAeval_eq_zero
    rw [← Finsupp.mem_span_range_iff_exists_finsupp, sub_eq_add_neg, relation]
    exact add_mem (by simpa using term ⟨0, hq⟩ (X ^ k)) (sum_mem fun i _ ↦ term i _)
  -- Their pole orders `w p` are distinct, so the largest is that of the sum, which is below `k q`.
  let w (p : Fin q × ℕ) := p.1 * k + p.2 * q
  have distinct : w.Injective := coprime.mul_add_mul_injective
  have size {p} (hp : p ∈ d.support) : x.1 (d p • m p) = exp (w p : ℤ) := by
    simpa [x.valuation_smul (d.mem_support_iff.1 hp), m, w, mul_comm] using
      ((hf.pow p.1).mul (hy.pow p.2)).valuation_eq
  have small {p} (hp : p ∈ d.support) : p.1 * k + p.2 * q < k * q := by
    obtain ⟨r, hr, largest⟩ := d.support.exists_max_image w ⟨p, hp⟩
    have leading : x.1 (∑ s ∈ d.support, d s • m s) = x.1 (d r • m r) := by
      refine x.1.map_sum_eq_of_lt hr fun s hs ↦ ?_
      rw [mem_sdiff, notMem_singleton] at hs
      rw [size hs.1, size hr, exp_lt_exp]
      exact_mod_cast (largest s hs.1).lt_of_ne (distinct.ne hs.2)
    have lower : x.1 (y ^ k - f ^ q) < exp (k * q : ℕ).cast :=
      (mul_comm q k ▸ hy.pow k).valuation_sub_lt (hf.pow q)
    rw [← eq, Finsupp.sum, leading, size hr, exp_lt_exp] at lower
    exact (largest p hp).trans_lt (mod_cast lower)
  -- So these are the terms of a Weierstrass equation.
  have mem : y ^ k - f ^ q ∈ Submodule.span K (.range fun p : Term q k ↦ m (p.1.1, p.1.2)) := by
    refine eq ▸ sum_mem fun p hp ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    have lt : p.2 < k := by nlinarith [small hp]
    exact ⟨⟨(p.1, ⟨p.2, lt⟩), small hp⟩, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 mem
  exact ⟨c, hx, hq, hk, coprime, hy, hf, add_eq_of_eq_sub' hc⟩

end IsMonic

/-- Over a perfect field, each rational place has two functions with poles of coprime orders there
alone. -/
theorem exists_isWeierstrassPair [PerfectField K] (ht : x.ord t = 1) :
    ∃ (q k : ℕ) (y f : L) (c : Term q k → K), x.IsWeierstrassPair t y f c := by
  -- All large numbers are pole orders.
  let q := 2 * genus K L + 1
  obtain ⟨y, hy⟩ := exists_isMonic hx ht (mem_poleOrders_of_le (k := q) hx (by omega))
  obtain ⟨f, hf⟩ := exists_isMonic hx ht (mem_poleOrders_of_le (k := q + 1) hx (by omega))
  exact ⟨_, _, y, f, hy.exists_isWeierstrassPair hx (by omega) hf q.succ_pos (by simp)⟩

end Rational

/-- Let an embedding `ι` in `K⸨X⸩` take `y` to `X ^ (-q) + ⋯` and `f` to `X ^ (-k) + ⋯`, and let
`q j = k i + 1`. Then `f ^ i / y ^ j` goes to `X + ⋯`, so `ι` is an expansion along it at a
place. -/
theorem exists_isExpansionAlong_div (fst : StartsWith (ι y) (-q) 1) (snd : StartsWith (ι f) (-k) 1)
    {i j : ℕ} (bezout : q * j = k * i + 1) :
    ∃ P : Place K L, P.IsExpansionAlong (f ^ i / y ^ j) ι :=
  have exponent : (-(i * k) + j * q : ℤ) = 1 := by grind
  exists_isExpansionAlong_of_startsWith
    (by simpa [exponent] using (snd.pow i).div (fst.pow j) (by simp))

namespace IsWeierstrassPair

variable {c : Term q k → K} (pair : x.IsWeierstrassPair t y f c)
include pair

theorem ord_eq : x.ord t = 1 := pair.isMonic_fst.ord_eq

theorem swap : x.IsWeierstrassPair t f y (-c ∘ Term.swap) :=
  ⟨pair.deg_eq, pair.pos_snd, pair.pos_fst, pair.coprime.symm, pair.isMonic_snd, pair.isMonic_fst,
    pair.isRoot.swap⟩

/-- The functions `μ ^ q y` and `μ ^ k f` are a pair for the uniformiser `t / μ`. A coefficient of
weight `w` is multiplied by `μ ^ w`. -/
theorem smul (hμ : μ ≠ 0) : x.IsWeierstrassPair (μ⁻¹ • t) (μ ^ q • y) (μ ^ k • f)
    fun p ↦ μ ^ p.weight * c p :=
  { pair with
    isMonic_fst := pair.isMonic_fst.smul hμ
    isMonic_snd := pair.isMonic_snd.smul hμ
    isRoot := pair.isRoot.smul μ }

/-- The expansions of `y` and `f` are series `X ^ (-q) + ⋯` and `X ^ (-k) + ⋯` that solve the
equation. -/
theorem series (hι : x.IsExpansionAlong t ι) :
    StartsWith (ι y) (-q) 1 ∧ StartsWith (ι f) (-k) 1 ∧ IsRoot c (ι y) (ι f) :=
  ⟨(hι.isMonic_iff.1 pair.isMonic_fst).2, (hι.isMonic_iff.1 pair.isMonic_snd).2,
    pair.isRoot.algHom ι⟩

/-- If the series of `y` and `f` have their coefficients in a subring, so has the equation. -/
theorem coeff_mem (hι : x.IsExpansionAlong t ι) {σ : Type*} [SetLike σ K] [SubringClass σ K] {R : σ}
    (fst : ∀ m, (ι y).coeff m ∈ R) (snd : ∀ m, (ι f).coeff m ∈ R) (p) : c p ∈ R :=
  have ⟨monic, monic', solves⟩ := pair.series hι
  solves.coeff_mem (O := .ofClass R) monic monic' pair.coprime fst snd p

/-- If `q j = k i + 1`, then `f ^ i / y ^ j` has the same leading term as `t`. -/
theorem isTangent_div {i j : ℕ} (bezout : q * j = k * i + 1) : x.IsTangent t (f ^ i / y ^ j) :=
  (pair.isMonic_snd.pow i).isTangent_div (bezout ▸ pair.isMonic_fst.pow j)

/-- **Two functions determine the place and its tangent vector.** Let `t` be a uniformiser at `x`,
and let `y = t ^ (-q) + ⋯` and `f = t ^ (-k) + ⋯` have coprime positive pole orders and no other
pole. An embedding in `K⸨X⸩` that takes them to `X ^ (-q) + ⋯` and `X ^ (-k) + ⋯` preserves the
orders at `x` and takes `t` to `X + ⋯`. -/
theorem isExpansionAlong (fst : StartsWith (ι y) (-q) 1) (snd : StartsWith (ι f) (-k) 1) :
    x.IsExpansionAlong t ι := by
  -- The map `ι` is an expansion along a quotient `f ^ i / y ^ j` at a place, which is the pole of
  -- `y`.
  obtain ⟨i, j, bezout⟩ := pair.coprime.exists_mul_eq_mul_add_one pair.pos_fst pair.pos_snd
  obtain ⟨P, along⟩ : ∃ P : Place K L, P.IsExpansionAlong (f ^ i / y ^ j) ι :=
    exists_isExpansionAlong_div fst snd bezout
  obtain rfl : P = x := by_contra fun ne ↦ by
    simpa [fst.coeff_eq, pair.pos_fst] using
      along.coeff_eq_zero_of_neg (pair.isMonic_fst.regular P ne) (m := -q)
  exact along.of_isTangent (pair.isTangent_div bezout).symm

/-- In characteristic zero let `ι` be an expansion in a parameter `X = μ t + ⋯`. Then `ι f` is the
only series `(μ / X) ^ k + ⋯` that solves the equation together with `ι y`. -/
theorem eq_of_isRoot [CharZero K] (hι : x.IsExpansionAlong (μ • t) ι)
    {s : K⸨X⸩} (hs : s.StartsWith (-k) (μ ^ k)) (solves : IsRoot c (ι y) s) : ι f = s := by
  -- After the substitution of `μ X` for `X` both are monic solutions.
  lift μ to Kˣ using Ne.isUnit fun zero ↦ by simpa [zero] using hι.ord_eq
  obtain ⟨fst, snd, root⟩ := pair.series (by simpa using hι.rescale_comp μ)
  have monic : StartsWith (rescale μ s) (-k) 1 := by simpa using hs.rescale_unit μ
  exact (rescale μ).injective <|
    (solves.algHom (rescale μ)).eq fst monic (by simp [pair.pos_fst.ne']) root snd

variable [IsFunctionField K L]

/-- Over a perfect field, the two functions have only one Weierstrass equation. -/
theorem coeff_eq [PerfectField K] {c'} (root : IsRoot c' y f) : c' = c :=
  have ⟨fst, snd, solves⟩ := pair.series (isExpansionAlong_expansion pair.deg_eq pair.ord_eq)
  solves.coeff_eq fst snd pair.coprime (root.algHom _)

/-- If `K` is perfect and `q` is invertible, the equation has only one solution `f` over `y` that is
monic of order `k`. -/
theorem snd_eq [PerfectField K] (unit : IsUnit (q : K)) {f'}
    (pair' : x.IsWeierstrassPair t y f' c) : f' = f :=
  have along := isExpansionAlong_expansion pair.deg_eq pair.ord_eq
  have ⟨fst, snd, solves⟩ := pair.series along
  have ⟨_, snd', solves'⟩ := pair'.series along
  RingHom.injective _ (solves.eq fst snd unit solves' snd')

/-- A Weierstrass equation between monic functions `y` and `f` of coprime positive orders is a plane
model of `L` that is monic in `f`; in particular it is irreducible. -/
theorem isMonicPlaneModel : IsMonicPlaneModel (polynomial c) y f := by
  obtain ⟨hx, hq, -, coprime, hy, hf, root⟩ := pair
  obtain ⟨G, model, degree⟩ := hy.exists_isMonicPlaneModel hx hq hf coprime
  have monic := isMonicOfDegree_polynomial (c := c) hq
  rwa [Polynomial.eq_of_monic_of_dvd_of_natDegree_le model.monic monic.monic
    (model.aevalAeval_eq_zero_iff_dvd_of_irreducible.1 (aevalAeval_polynomial_eq_zero.2 root))
      (monic.natDegree_eq.trans degree.symm).le]

/-- Series `r = (μ / X) ^ q + ⋯` and `s = (μ / X) ^ k + ⋯` that solve the Weierstrass equation of
`y` and `f` are their expansions in a parameter `X = μ t + ⋯`, where `t` is the uniformiser at
`x`. -/
theorem exists_isExpansionAlong_smul (hμ : μ ≠ 0) {r s : K⸨X⸩}
    (hr : r.StartsWith (-q) (μ ^ q)) (hs : s.StartsWith (-k) (μ ^ k)) (solves : IsRoot c r s) :
    ∃ ι, x.IsExpansionAlong (μ • t) ι ∧ ι y = r ∧ ι f = s := by
  -- The pair `(r, s)` is a generic point of the plane model, so it is the image of `(y, f)`.
  have model := pair.isMonicPlaneModel
  have generic : IsIrreducibleEquation _ r s :=
    ⟨model.irreducible, hr.transcendental (by simp [pair.pos_fst.ne']) (pow_ne_zero q hμ),
      (Polynomial.Bivariate.aeval_equivMvPolynomial ..).trans
        (aevalAeval_polynomial_eq_zero.2 solves)⟩
  obtain ⟨ι, rfl, rfl⟩ := model.exists_algHom generic
  -- The functions `y / μ ^ q` and `f / μ ^ k` are monic for `μ t`, and their series are monic.
  refine ⟨ι, inv_inv μ ▸ (pair.smul (inv_ne_zero hμ)).isExpansionAlong ?_ ?_, rfl, rfl⟩
  · simpa [algHom_smul, hμ] using hr.smul (μ⁻¹ ^ q)
  · simpa [algHom_smul, hμ] using hs.smul (μ⁻¹ ^ k)

/-- If `q` is invertible, there is a parameter `X` with `t = X + ⋯` in which `y` is `X ^ (-q)`. -/
theorem exists_isExpansionAlong_single (unit : IsUnit (q : K)) :
    ∃ ι, x.IsExpansionAlong t ι ∧ ι y = .single (-q : ℤ) 1 := by
  -- The equation has a solution `s = X ^ (-k) + ⋯` over `X ^ (-q)`.
  obtain ⟨s, monic, solves⟩ := exists_startsWith_isRoot c fun _ ↦ (unit.pow 2).dvd
  obtain ⟨ι, along, fst, -⟩ := pair.exists_isExpansionAlong_smul one_ne_zero
    (by simpa using startsWith_single ..) (by simpa) solves
  exact ⟨ι, by simpa using along, fst⟩

end IsWeierstrassPair

end Place

open Polynomial in
/-- If `y` and `f` generate `L` and solve a Weierstrass equation, which is monic of degree `q > 0`
in `f`, then `L` has degree at most `q` over `K(y)`. -/
theorem _root_.Weierstrass.IsRoot.finrank_le {c : Term q k → K} {y f : L} (root : IsRoot c y f)
    (hq : 0 < q) (top : K⟮y, f⟯ = ⊤) : FiniteDimensional K⟮y⟯ L ∧ finrank K⟮y⟯ L ≤ q := by
  let G := (polynomial c).map (aeval (AdjoinSimple.gen K y)).toRingHom
  have ⟨degree_eq, monic⟩ : (polynomial c).IsMonicOfDegree q := isMonicOfDegree_polynomial hq
  have zero : aeval f G = 0 :=
    (aeval_map_eq_aevalAeval ..).trans (aevalAeval_polynomial_eq_zero.2 root)
  have integral : IsIntegral K⟮y⟯ f := ⟨G, monic.map _, zero⟩
  let powers := PowerBasis.ofAdjoinSimpleEqTop integral (adjoin_pair_eq_top_iff.1 top)
  refine ⟨powers.finite, ?_⟩
  grw [powers.finrank, powers.dim_le_natDegree_of_root (monic.map _).ne_zero (by simpa [powers]),
    natDegree_map_le, degree_eq]

/-- **Each Weierstrass equation is that of a curve**, the normalisation of its plane curve. Let `q`
and `k > 0` be coprime, with `q ≠ 0` in the perfect field `K`. Then each equation
`f ^ q + ∑ e (i, j) f ^ i y ^ j = y ^ k` is solved by functions `y = t ^ (-q) + ⋯` and
`f = t ^ (-k) + ⋯` on a curve, which have no pole but at a place `x` with the uniformiser `t`. -/
theorem exists_isWeierstrassPair {K : Type} [Field K] [PerfectField K] (unit : (q : K) ≠ 0)
    (hk : 0 < k) (coprime : q.Coprime k) (e : Term q k → K) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : IsFunctionField K L) (x : Place K L)
      (t y f : L), x.IsWeierstrassPair t y f e := by
  -- By Hensel's lemma, series `y = X ^ (-q)` and `f = X ^ (-k) + ⋯` solve the equation. Let `L` be
  -- the field that they generate.
  have hq : 0 < q := pos_of_ne_zero fun zero ↦ by simp [zero] at unit
  obtain ⟨s, snd, solves⟩ := exists_startsWith_isRoot e fun _ ↦ (unit.isUnit.pow 2).dvd
  have fst : StartsWith (.single (-q : ℤ) 1 : K⸨X⸩) (-q) 1 := startsWith_single ..
  let L := K⟮.single (-q : ℤ) 1, s⟯
  let y : L := ⟨_, subset_adjoin _ _ (.inl rfl)⟩
  let f : L := ⟨s, subset_adjoin _ _ (.inr rfl)⟩
  have top : K⟮y, f⟯ = ⊤ :=
    map_injective L.val (by simp [adjoin_map, ← AlgHom.fieldRange_eq_map, L, y, f])
  have root : IsRoot e y f := .of_map (e := .id K) L.val.commutes L.val.injective solves
  -- The equation has degree `q` over `K(y)`, so `y` has at most `q` poles.
  obtain ⟨_, degree : finrank K⟮y⟯ L ≤ q⟩ := root.finrank_le hq top
  have : IsFunctionField K L :=
    .of_finiteDimensional (x := y) (mt (·.algHom L.val) (fst.transcendental (by omega)))
  -- A quotient `t` is `X + ⋯`, so the inclusion in `K⸨X⸩` is an expansion along `t` at a place `x`.
  obtain ⟨i, j, bezout⟩ := coprime.exists_mul_eq_mul_add_one hq hk
  let t := f ^ i / y ^ j
  obtain ⟨x, along⟩ : ∃ x : Place K L, x.IsExpansionAlong t L.val :=
    Place.exists_isExpansionAlong_div fst snd bezout
  -- The pole at `x` uses up the degree of `y`. So `y` has no other pole, and neither has `f`, which
  -- is integral over `K[y]`.
  have y_regular : y ∈ x.affineRing :=
    x.mem_affineRing_of_finrank_le along.deg_eq_one (by simp [← along.order_map, y]) degree
  have f_regular : f ∈ x.affineRing := fun P ne ↦
    root.mem_valuationSubring hq (fun _ ↦ P.algebraMap_mem_ring _) (y_regular P ne)
  exact ⟨L, _, _, this, x, t, y, f, along.deg_eq_one, hq, hk, coprime,
    along.isMonic_iff.2 ⟨y_regular, fst⟩, along.isMonic_iff.2 ⟨f_regular, snd⟩, root⟩

variable (K L) in
/-- A pointed curve with `n` marks, given on its function field `L / K`: a distinguished place of
degree one, the *centre*, and `n` further places of degree one, the *marks*. The marks differ from
the centre and from each other. -/
structure Pointed (n : ℕ) where
  /-- The distinguished place, at which functions are expanded and may have poles. -/
  centre : Place K L
  /-- The marked places. -/
  marked : Fin n → Place K L
  /-- The centre is a rational point. -/
  deg_centre : centre.deg = 1
  /-- Each mark is a rational point. -/
  deg_marked (j : Fin n) : (marked j).deg = 1
  /-- No mark is the centre. -/
  marked_ne (j : Fin n) : marked j ≠ centre
  /-- The marks are distinct. -/
  injective : marked.Injective

/-- Evaluation at the `i`-th mark, as a `K`-algebra homomorphism on the functions regular off the
centre. -/
abbrev Pointed.character (D : Pointed K L n) (i : Fin n) : D.centre.affineRing →ₐ[K] K :=
  Place.character ⟨D.marked i, D.marked_ne i⟩ (D.deg_marked i)

section Over

variable (D : Pointed K L n) {σ : Type*} [SetLike σ K] [SubringClass σ K] (R : σ)
  (ι : L →ₐ[K] K⸨X⸩)

/-- For a subring `R` of `K`, the `R`-algebra of the functions that have no pole except at the
distinguished place `D.centre`, and whose Laurent coefficients in the expansion `ι` and values at
the marked places lie in `R`. It serves to show that the equations of the pointed curve are defined
over `R`. -/
def Pointed.functionsOver : Subalgebra R L where
  carrier := {f | f ∈ D.centre.affineRing ∧ (∀ m, (ι f).coeff m ∈ R) ∧
    ∀ i, (D.marked i).value f ∈ R}
  mul_mem' := fun ⟨hf, f_coeff, f_value⟩ ⟨hh, h_coeff, h_value⟩ ↦
    ⟨mul_mem hf hh, map_mul ι _ _ ▸ (Modular.coeffSubring (.ofClass R)).mul_mem f_coeff h_coeff,
      fun i ↦ Set.mem_of_eq_of_mem (map_mul (D.character i) ⟨_, hf⟩ ⟨_, hh⟩)
        (mul_mem (f_value i) (h_value i))⟩
  add_mem' := fun ⟨hf, f_coeff, f_value⟩ ⟨hh, h_coeff, h_value⟩ ↦
    ⟨add_mem hf hh, by simpa using fun m ↦ add_mem (f_coeff m) (h_coeff m),
      by simpa using fun i ↦ add_mem (f_value i) (h_value i)⟩
  algebraMap_mem' r := by
    change algebraMap K L r ∈ _
    refine ⟨algebraMap_mem _ _, fun m ↦ ?_, fun i ↦ by simp⟩
    by_cases zero : m = 0 <;> simp [zero, LaurentSeries.algebraMap_apply]

end Over

end Curve
