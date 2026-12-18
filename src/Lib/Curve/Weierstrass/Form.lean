import Lib.Curve.Pointed.Monic
import Lib.Elimination.Tactic

/-!
# Weierstrass forms of a pointed curve

This file describes a pointed curve by finitely many numbers, as `a₁, …, a₆` describe an elliptic
curve. Let `L / K` be a function field of genus `g`, let `D` consist of a rational place `x` (the
centre) and `n` other rational places (the marks), `2 g + n ≥ 2`, and let `t` be a uniformiser at
`x`. A function is *monic* of order `k` if it is `t ^ (-k) + ⋯` at `x` and has no other pole; one
exists unless `k` is one of the `g` gaps. Let `q = baseOrder g` be the least prime above `4 g + 2`.
A *Weierstrass form* (`IsWeierstrassForm`) consists of a monic `f k` for each non-gap `0 < k ≤ q`;
the last one, `f q`, is the *base function*. As `q` is prime, there are equations
`(f k) ^ q + ⋯ = (f q) ^ k` for the non-gaps `0 < k < q`. Their coefficients and the values of the
functions at the marks are the *coordinates* `z` of the form (`WeierstrassCoord`).

Over a perfect field of zero or large characteristic forms exist
(`IsOfGenus.exists_isWeierstrassForm`). In the parameter `X` with `f q = X ^ (-q)`
(`Place.IsWeierstrassPair.exists_isExpansionAlong_single`) each `f k` is the unique solution
`X ^ (-k) + ⋯` of its equation, so the coordinates determine the expansions. The files on normal
forms, discs and good reduction in this folder build on these notions.
-/

open Finset LaurentSeries Size Weierstrass
open scoped LaurentSeries Pointwise

noncomputable section

namespace PointedCurve

variable {g n k : ℕ}

/-- The pole order `q` of the base function of a Weierstrass form: the least prime above `4 g + 2`.
Each number from `q` on is a sum of two smaller ones above `2 g`, so the functions `f k` with
`k < q` generate all functions with a pole at the centre alone. -/
def baseOrder (g : ℕ) : ℕ := Nat.find (Nat.bertrand (4 * g + 2) (by omega))

theorem prime_baseOrder (g : ℕ) : (baseOrder g).Prime :=
  (Nat.find_spec (Nat.bertrand (4 * g + 2) (by omega))).1

theorem lt_baseOrder (g : ℕ) : 4 * g + 2 < baseOrder g :=
  (Nat.find_spec (Nat.bertrand (4 * g + 2) (by omega))).2.1

/-- By Bertrand's postulate the base order is at most `8 g + 4`. -/
theorem baseOrder_le (g : ℕ) : baseOrder g ≤ 2 * (4 * g + 2) :=
  (Nat.find_spec (Nat.bertrand (4 * g + 2) (by omega))).2.2

theorem baseOrder_mem_Ioc : baseOrder g ∈ Set.Ioc 0 (baseOrder g) :=
  ⟨(prime_baseOrder g).pos, le_rfl⟩

theorem baseOrder_lt_sq (g : ℕ) : baseOrder g < baseOrder g ^ 2 :=
  lt_self_pow₀ (prime_baseOrder g).one_lt one_lt_two

/-- The orders `0 < k < q`, where `q = baseOrder g`. For each of them that is not a gap, a
Weierstrass form has an equation `(f k) ^ q + ⋯ = (f q) ^ k`. Its coefficients are called the
row `k`. -/
abbrev equationOrders (g : ℕ) : Set ℕ := .Ioo 0 (baseOrder g)

theorem coprime_baseOrder (k : equationOrders g) : (baseOrder g).Coprime k :=
  Nat.coprime_of_lt_prime k.2.1.ne' k.2.2 (prime_baseOrder g)

/-- The factorial of `q ^ 2`, for `q = baseOrder g`. The pole orders and weights of a Weierstrass
form are at most `q ^ 2` (`WeierstrassCoord.weight_le`), so this is a common multiple of them. It is
invertible in a field exactly if the characteristic is zero or exceeds `q ^ 2`. -/
def weightMultiple (g : ℕ) : ℕ := (baseOrder g ^ 2).factorial

theorem weightMultiple_pos (g : ℕ) : 0 < weightMultiple g := Nat.factorial_pos _

theorem weightMultiple_ne_zero {R : Type*} [CommRing R] [CharZero R] (g : ℕ) :
    (weightMultiple g : R) ≠ 0 :=
  Nat.cast_ne_zero.2 (weightMultiple_pos g).ne'

/-- If `weightMultiple g` is a unit in a ring, so is each order `0 < k ≤ q`, which divides it. -/
theorem isUnit_natCast_of_mem_Ioc {R : Type*} [CommRing R] {g k : ℕ}
    (hR : IsUnit (weightMultiple g : R)) (hk : k ∈ Set.Ioc 0 (baseOrder g)) : IsUnit (k : R) :=
  have dvd : k ∣ weightMultiple g := Nat.dvd_factorial hk.1 (hk.2.trans (baseOrder_lt_sq g).le)
  isUnit_of_dvd_unit (Nat.cast_dvd_cast dvd) hR

/-- The index set of the coordinates of a Weierstrass form of genus `g` with `n` marks. It
generalises the indices of the coefficients `a₁, …, a₆` of an elliptic curve. -/
inductive WeierstrassCoord (g n : ℕ)
  /-- A coefficient of the equation of `f k` over the base function. -/
  | coeff (k : equationOrders g) (p : Term (baseOrder g) k)
  /-- The value of `f k` at the `i`-th mark. -/
  | value (k : Set.Ioc 0 (baseOrder g)) (i : Fin n)
  deriving Fintype

/-- The weight of a coordinate: the exponent `w` such that it is multiplied by `μ ^ w` when the
uniformiser `t` is replaced by `t / μ`, as `aᵢ` has the weight `i` for an elliptic curve. -/
def WeierstrassCoord.weight : WeierstrassCoord g n → ℕ
  | coeff _ p => p.weight
  | value k _ => k

/-- The pole order `k` of the function `f k` to which a coordinate belongs. -/
def WeierstrassCoord.poleOrder : WeierstrassCoord g n → ℕ
  | coeff k _ => k
  | value k _ => k

theorem WeierstrassCoord.poleOrder_mem : ∀ p : WeierstrassCoord g n,
    p.poleOrder ∈ Set.Ioc 0 (baseOrder g)
  | coeff k _ => Set.Ioo_subset_Ioc_self k.2
  | value k _ => k.2

theorem WeierstrassCoord.weight_pos : ∀ p : WeierstrassCoord g n, 0 < p.weight
  | coeff _ p => p.weight_pos
  | value k _ => k.2.1

theorem WeierstrassCoord.weight_le : ∀ p : WeierstrassCoord g n, p.weight ≤ baseOrder g ^ 2
  | coeff k _ => (Nat.sub_le ..).trans (by grw [k.2.2.le, sq])
  | value k _ => k.2.2.trans (baseOrder_lt_sq g).le

variable (g n) in
/-- The coordinates that belong to the functions `f k` of pole order `k ≥ 2 g`. These orders are
never gaps, so these coordinates have a meaning on every curve of genus `g`. -/
abbrev High : Type := {p : WeierstrassCoord g n // 2 * g ≤ p.poleOrder}

/-- The orders `q`, `q - 1` and `q - 2`, where `q = baseOrder g`, exceed `2 g`. They belong to three
functions `y`, `a`, `b` of a Weierstrass form, which in general embed the curve, less its centre,
in affine space. -/
theorem baseOrder_sub_mem (i : Fin 3) : baseOrder g - i ∈ Set.Ioc (2 * g) (baseOrder g) := by
  grind [lt_baseOrder g]

variable (g) in
/-- The orders `q - 1` (for `i = 0`) and `q - 2` (for `i = 1`), where `q = baseOrder g`, as indices
of equations of a Weierstrass form. The equations `G(y, a) = 0` and `H(y, b) = 0` of `a = f (q - 1)`
and `b = f (q - 2)` over `y = f q` cut out the curve in the space of `(y, a, b)` near general
points. -/
abbrev spaceRow (i : Fin 2) : equationOrders g :=
  ⟨baseOrder g - i.succ, by grind [lt_baseOrder g]⟩

/-- If `weightMultiple g` is a unit in a ring, so are the orders `q - 1` and `q - 2`. -/
theorem isUnit_spaceRow {R : Type*} [CommRing R] (hR : IsUnit (weightMultiple g : R)) (i : Fin 2) :
    IsUnit (spaceRow g i : R) :=
  isUnit_natCast_of_mem_Ioc hR (Set.Ioo_subset_Ioc_self (spaceRow g i).2)

/-- The coordinates of a Weierstrass form that are the coefficients of the equation of
`f (q - 1)` (for `i = 0`) or `f (q - 2)` (for `i = 1`) over `f q`. -/
abbrev spaceCoeff (i : Fin 2) (p : Term (baseOrder g) (spaceRow g i)) : High g n :=
  ⟨.coeff _ p, (baseOrder_sub_mem i.succ).1.le⟩

variable (g) in
/-- The coordinate of a Weierstrass form that is the value at the `j`-th mark of `f (q - i)`, for
`i = 0, 1, 2`: the `i`-th coordinate of the mark in affine space. -/
abbrev spaceValue (i : Fin 3) (j : Fin n) : High g n :=
  ⟨.value ⟨_, (baseOrder_sub_mem i).1.pos, (baseOrder_sub_mem i).2⟩ j, (baseOrder_sub_mem i).1.le⟩

/-- The bound `q ^ 2` for the weights is at most `𝒮 s` from `s = g + 10` on, where `𝒮` is the
fixed fast growing sequence of bounds (`Size.𝒮`, a `GrowthScale`). -/
theorem baseOrder_sq_le {s : ℕ} (hs : g + 10 ≤ s := by omega) :
    baseOrder g ^ 2 ≤ 𝒮 s := by
  have le : g ≤ 𝒮 g := 𝒮.strictMono.le_apply
  refine 𝒮.le_size_of_level_le ?_ hs
  grw [baseOrder_le]
  small

theorem baseOrder_le_size {s : ℕ} (hs : g + 10 ≤ s := by omega) :
    baseOrder g ≤ 𝒮 s :=
  (baseOrder_lt_sq g).le.trans (baseOrder_sq_le hs)

/-- A Weierstrass form of genus `g` with `n` marks has at most `𝒮 (g + n + 15)` coordinates, where
`𝒮` is the fast growing sequence `Size.𝒮`. The bound is crude: the number is at most `q³ + q n` for
`q = baseOrder g`, and the offset `15` pays for the bound on `q` and for these products. -/
theorem card_weierstrassCoord_le : Fintype.card (WeierstrassCoord g n) ≤ 𝒮 (g + n + 15) := by
  -- There are `q - 1` equations, each with at most `q * q` terms, and `q * n` values.
  let q := baseOrder g
  have base_le : q ≤ 𝒮 (g + n + 10) := baseOrder_le_size
  have marks_le : n ≤ 𝒮 (g + n + 10) := le_trans (by omega) 𝒮.strictMono.le_apply
  calc Fintype.card (WeierstrassCoord g n)
      = ∑ k : equationOrders g, Fintype.card (Term q k) + q * n := by
        simp [q, ← Fintype.card_congr (proxy_equiv% (WeierstrassCoord g n))]
    _ ≤ ∑ _ : equationOrders g, q * q + q * n := by
        gcongr with k
        grw [Term.card_le, k.2.2.le]
    _ = (q - 1) * (q * q) + q * n := by simp [q]
    _ ≤ 𝒮 (g + n + 15) := by
        grw [Nat.sub_le]
        small

/-- The weighted action of `μ` on coordinate vectors: a coordinate of weight `w` is multiplied by
`μ ^ w`. It corresponds to replacing the uniformiser `t` by `t / μ` (`IsWeierstrassForm.scale`). -/
def scale {R : Type*} [Monoid R] (μ : R) (z : WeierstrassCoord g n → R) (p : WeierstrassCoord g n) :
    R :=
  μ ^ p.weight * z p

/-- The rate at which a coordinate `p` of weight `w` changes when a multiple of `t ^ (w - j) + ⋯` is
added to the member `f j` of a Weierstrass form. A *move* of weight `w` adds functions
`b j * t ^ (w - j) + ⋯` without other poles to all members, so it changes `p` by
`∑ j, p.slope j * b j`. With `q = baseOrder g` this is `k * b q - q * b k` for a coefficient of the
equation of `f k`, and `b k` for a value of `f k`. -/
def WeierstrassCoord.slope : WeierstrassCoord g n → ℕ →₀ ℚ
  | coeff k _ => .single (baseOrder g) k.1 - .single k.1 (baseOrder g)
  | value k _ => .single k.1 1

variable (g n) in
open Classical in
/-- The pivots of weight `w` on a curve with the set of pole orders `Γ`. A function
`t ^ (w - j) + ⋯` without other poles exists only if `j ∈ w +ᵥ Γ`, so only the slopes at these `j`
matter. The pivots are coordinates of weight `w` off the gaps, chosen once, whose vectors of such
slopes are a basis of the span of all of these vectors. So a move of weight `w` can change the
pivots freely, and its effect on them determines its effect on all coordinates of weight `w`. -/
def pivots (Γ : Set ℕ) (w : ℕ) : Set (WeierstrassCoord g n) :=
  (linearIndepOn_empty ℚ fun p : WeierstrassCoord g n ↦ p.slope.filter (· ∈ w +ᵥ Γ)).extend
    (Set.empty_subset {p | p.weight = w ∧ p.poleOrder ∈ Γ})

end PointedCurve

namespace Curve.Pointed

open PointedCurve

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {g n k : ℕ} (D : Pointed K L n)
    (t : L) (f : ℕ → L)
  (z : WeierstrassCoord g n → K)

variable (g) in
/-- The standing hypotheses for Weierstrass forms: the pointed curve `D`, with `n` marks, has genus
`g`, `2 g + n ≥ 2`, and the characteristic is zero or exceeds `baseOrder g ^ 2`. -/
structure IsOfGenus (D : Pointed K L n) : Prop where
  genus_eq : genus K L = g
  /-- The curve is not a line with at most one mark. -/
  two_le : 2 ≤ 2 * g + n
  /-- The characteristic is zero or exceeds `baseOrder g ^ 2`. -/
  weightMultiple_ne_zero : (weightMultiple g : K) ≠ 0

/-- The functions `f k = t ^ (-k) + ⋯`, without poles off the centre, are a Weierstrass form of `D`
with the coordinates `z`: these are the coefficients of the equations of the `f k` over the base
function `f q`, `q = baseOrder g`, and the values of the `f k` at the marks. If `k` is a gap, there
is no condition on `f k`, and its coordinates are zero. The notion imitates the functions `x`, `y`
and the coefficients `a₁, …, a₆` of an elliptic curve. -/
structure IsWeierstrassForm : Prop extends D.IsOfGenus g where
  /-- Unless `0 < k ≤ q` is a gap, `f k` is `t ^ (-k) + ⋯` at the centre and has no other pole. -/
  monic : ∀ k ∈ Set.Ioc 0 (baseOrder g), k ∈ D.centre.poleOrders → D.centre.IsMonic t k (f k)
  /-- The pair `(f q, f k)` solves the Weierstrass equation whose coefficients are given by `z`. -/
  isRoot (k : equationOrders g) : k.1 ∈ D.centre.poleOrders →
    IsRoot (z ∘ .coeff k) (f (baseOrder g)) (f k)
  /-- The values of `f k` at the marks are given by `z`. -/
  mem_fibre (k : Set.Ioc 0 (baseOrder g)) (i : Fin n) : k.1 ∈ D.centre.poleOrders →
    D.marked i ∈ fibre K (f k) (z (.value k i))
  /-- The coordinates that belong to gaps vanish. -/
  eq_zero (p : WeierstrassCoord g n) : p.poleOrder ∉ D.centre.poleOrders → z p = 0

/-- The vector `z` lists the coordinates of a Weierstrass form for `t`, and those that the moves
can set freely are zero. Such a form, the *normal form*, plays the part of the short
equation `y² = x³ + a x + b` of an elliptic curve, in which the coefficients `a₁`, `a₂`, `a₃` that a
change of variables can set freely are zero. -/
structure IsNormalForm : Prop extends D.IsOfGenus g where
  exists_form : ∃ f, D.IsWeierstrassForm t f z
  /-- The coordinates vanish at the pivots of each weight `w`. -/
  pivot_eq_zero (w) : ∀ p ∈ pivots g n D.centre.poleOrders w, z p = 0

variable {D t f z} {u : L} {μ : K}

variable (D) in
/-- A function with no pole off the centre has a value at each mark. -/
theorem mem_fibre_value (regular : u ∈ D.centre.affineRing) (i) :
    D.marked i ∈ fibre K u ((D.marked i).value u) :=
  (D.marked i).mem_fibre_value (D.deg_marked i) (regular _ (D.marked_ne i))

/-- The base order is invertible in the field of constants. -/
theorem IsOfGenus.isUnit_baseOrder (h : D.IsOfGenus g) : IsUnit (baseOrder g : K) :=
  isUnit_natCast_of_mem_Ioc h.weightMultiple_ne_zero.isUnit baseOrder_mem_Ioc

theorem IsWeierstrassForm.value_eq (h : D.IsWeierstrassForm t f z) (k : Set.Ioc 0 (baseOrder g))
    (i) (pole : k.1 ∈ D.centre.poleOrders) : (D.marked i).value (f k) = z (.value k i) :=
  fibre.value_eq (h.mem_fibre k i pole)

/-- For `μ ≠ 0` the functions `μ ^ k • f k` are a Weierstrass form for the uniformiser `t / μ`. A
coordinate of weight `w` is multiplied by `μ ^ w`. -/
theorem IsWeierstrassForm.scale (h : D.IsWeierstrassForm t f z) (hμ : μ ≠ 0) :
    D.IsWeierstrassForm (μ⁻¹ • t) (fun k ↦ μ ^ k • f k) (scale μ z) where
  toIsOfGenus := h.toIsOfGenus
  monic k hk pole := (h.monic k hk pole).smul hμ
  isRoot k pole := (h.isRoot k pole).smul μ
  mem_fibre k i pole := smul_mem_fibre (h.mem_fibre k i pole) _
  eq_zero p gap := mul_eq_zero_of_right _ (h.eq_zero p gap)

/-- Normality depends only on the gaps and on which coordinates vanish. Let `D` have a normal form
with the coordinates `z`, and let `D'` have the same gaps. Then a Weierstrass form of `D'` is normal
if its coordinates vanish wherever those of `z` do. -/
theorem IsNormalForm.of_isWeierstrassForm (h : D.IsNormalForm t z) {K' L' : Type*} [Field K']
    [Field L'] [Algebra K' L'] {D' : Pointed K' L' n} {t' f'} {z' : WeierstrassCoord g n → K'}
    (form : D'.IsWeierstrassForm t' f' z') (gaps : D'.centre.poleOrders = D.centre.poleOrders)
    (zero : ∀ p, z p = 0 → z' p = 0) : D'.IsNormalForm t' z' :=
  ⟨form.toIsOfGenus, ⟨f', form⟩, fun w p pivot ↦ zero p (h.pivot_eq_zero w p (gaps ▸ pivot))⟩

/-- Rescaling a normal form by `μ ≠ 0` gives a normal form for the uniformiser `t / μ`. -/
theorem IsNormalForm.scale (h : D.IsNormalForm t z) (hμ : μ ≠ 0) :
    D.IsNormalForm (μ⁻¹ • t) (scale μ z) :=
  have ⟨_, form⟩ := h.exists_form
  h.of_isWeierstrassForm (form.scale hμ) rfl fun _ ↦ mul_eq_zero_of_right _

/-- A Weierstrass form for `t` is one for each uniformiser `u = t + ⋯` with the same leading
term. -/
theorem IsWeierstrassForm.of_isTangent (h : D.IsWeierstrassForm t f z)
    (tangent : D.centre.IsTangent t u) : D.IsWeierstrassForm u f z :=
  { h with monic k hk pole := (h.monic k hk pole).of_isTangent tangent }

/-- A normal form for `t` is one for each uniformiser `u = t + ⋯`. -/
theorem IsNormalForm.of_isTangent (h : D.IsNormalForm t z) (tangent : D.centre.IsTangent t u) :
    D.IsNormalForm u z :=
  { h with exists_form := h.exists_form.imp fun _ form ↦ form.of_isTangent tangent }

/-- In genus zero, under the standing hypotheses (`IsOfGenus`), let `u` be a monic function of order
one and `c` a constant. There is a Weierstrass form whose equations have no lower terms and whose
values at the marks are the powers of those of `u - c`. The proof takes the powers of `u - c`. -/
theorem IsOfGenus.exists_isWeierstrassForm_pow (h : D.IsOfGenus 0)
    (monic : D.centre.IsMonic t 1 u) (c : K) {z : WeierstrassCoord 0 n → K}
    (coeff : ∀ l p, z (.coeff l p) = 0)
    (value : ∀ (k : Set.Ioc 0 (baseOrder 0)) i, z (.value k i) = ((D.marked i).value u - c) ^ k.1) :
    ∃ f, D.IsWeierstrassForm t f z := by
  let v := u + algebraMap K L (-c)
  have shifted : D.centre.IsMonic t 1 v := monic.add (algebraMap_mem ..)
    ((D.centre.algebraMap_mem_ring _).trans_lt (by simp))
  have power (l) : D.centre.IsMonic t l (v ^ l) := by simpa using shifted.pow l
  exact ⟨(v ^ ·), { h with
    monic l _ _ := power l
    isRoot l _ := by simp [IsRoot, coeff, ← pow_mul, mul_comm]
    mem_fibre l i _ := by
      simpa [value, v, sub_eq_add_neg] using pow_mem_fibre (D.mem_fibre_value shifted.regular i) l
    eq_zero _ gap := (gap (power _).mem_poleOrders).elim }⟩

variable [IsFunctionField K L] [PerfectField K]

/-- Over a perfect field, under the standing hypotheses `IsOfGenus`, no `k ≥ 2 g` is a gap. -/
theorem IsOfGenus.mem_poleOrders (h : D.IsOfGenus g) (hk : 2 * g ≤ k) : k ∈ D.centre.poleOrders :=
  Place.mem_poleOrders_of_le D.deg_centre (h.genus_eq ▸ hk)

theorem IsOfGenus.baseOrder_sub_mem_poleOrders (h : D.IsOfGenus g) (i : Fin 3) :
    baseOrder g - i ∈ D.centre.poleOrders :=
  h.mem_poleOrders (baseOrder_sub_mem i).1.le

theorem IsOfGenus.baseOrder_mem (h : D.IsOfGenus g) : baseOrder g ∈ D.centre.poleOrders :=
  h.baseOrder_sub_mem_poleOrders 0

theorem IsWeierstrassForm.monic_base (h : D.IsWeierstrassForm t f z) :
    D.centre.IsMonic t (baseOrder g) (f (baseOrder g)) :=
  h.monic _ baseOrder_mem_Ioc h.baseOrder_mem

/-- The function `t` of a Weierstrass form is a uniformiser at the centre. -/
theorem IsWeierstrassForm.ord_eq (h : D.IsWeierstrassForm t f z) : D.centre.ord t = 1 :=
  h.monic_base.ord_eq

/-- The function `t` of a normal form is a uniformiser at the centre. -/
theorem IsNormalForm.ord_eq (h : D.IsNormalForm t z) : D.centre.ord t = 1 :=
  h.exists_form.elim fun _ form ↦ form.ord_eq

theorem IsWeierstrassForm.value_eq_spaceValue (h : D.IsWeierstrassForm t f z) (i : Fin 3) (j) :
    (D.marked j).value (f (baseOrder g - i)) = z (spaceValue g i j) :=
  h.value_eq ⟨_, _⟩ j (h.baseOrder_sub_mem_poleOrders i)

/-- The base function and each other member of the form give a plane model. -/
theorem IsWeierstrassForm.pairAt (h : D.IsWeierstrassForm t f z) (k : equationOrders g)
    (pole : k.1 ∈ D.centre.poleOrders) :
    D.centre.IsWeierstrassPair t (f (baseOrder g)) (f k) (z ∘ .coeff k) :=
  ⟨D.deg_centre, (prime_baseOrder g).pos, k.2.1, coprime_baseOrder k, h.monic_base,
    h.monic k (Set.Ioo_subset_Ioc_self k.2) pole, h.isRoot k pole⟩

/-- The plane models given by `f (q - 1)` and by `f (q - 2)` over `f q`, `q = baseOrder g`. -/
theorem IsWeierstrassForm.pair (h : D.IsWeierstrassForm t f z) (i) : D.centre.IsWeierstrassPair t
    (f (baseOrder g)) (f (spaceRow g i)) (z ∘ .coeff (spaceRow g i)) :=
  h.pairAt _ (h.baseOrder_sub_mem_poleOrders i.succ)

/-- Over a perfect field, under the standing hypotheses `IsOfGenus`, monic functions `f k`, one for
each non-gap `0 < k ≤ baseOrder g`, are a Weierstrass form for suitable coordinates. -/
theorem IsOfGenus.exists_isWeierstrassForm_of_isMonic (h : D.IsOfGenus g)
    (monic : ∀ k ∈ Set.Ioc 0 (baseOrder g), k ∈ D.centre.poleOrders → D.centre.IsMonic t k (f k)) :
    ∃ z : WeierstrassCoord g n → K, D.IsWeierstrassForm t f z := by
  -- List the coefficients `c k` of the equations and the values, and put zeros at the gaps.
  classical
  have base := monic _ baseOrder_mem_Ioc h.baseOrder_mem
  have equation (k : equationOrders g) (pole : k.1 ∈ D.centre.poleOrders) :
      ∃ c, D.centre.IsWeierstrassPair t (f (baseOrder g)) (f k) c :=
    base.exists_isWeierstrassPair D.deg_centre (prime_baseOrder g).pos
      (monic k (Set.Ioo_subset_Ioc_self k.2) pole) k.2.1 (coprime_baseOrder k)
  choose! c pair using equation
  let z : WeierstrassCoord g n → K
    | .coeff k p => c k p
    | .value k i => (D.marked i).value (f k)
  exact ⟨fun p ↦ if p.poleOrder ∈ D.centre.poleOrders then z p else 0, { h with
    monic
    isRoot k pole := by
      simpa [Function.comp_def, WeierstrassCoord.poleOrder, pole] using (pair k pole).isRoot
    mem_fibre k i pole := by
      simpa [WeierstrassCoord.poleOrder, pole] using D.mem_fibre_value (monic k k.2 pole).regular i
    eq_zero p gap := ite_eq_right gap }⟩

/-- **Weierstrass forms exist** over a perfect field of characteristic zero or above
`baseOrder g ^ 2`, if `2 g + n ≥ 2` (`IsOfGenus`). Given a uniformiser `t` at the centre and any
functions `f k`, there is a form that agrees with `f` at each `k` for which `f k` is monic of order
`k`. -/
theorem IsOfGenus.exists_isWeierstrassForm (h : D.IsOfGenus g) (ht : D.centre.ord t = 1)
    (f : ℕ → L) :
    ∃ (f' : ℕ → L) (z : WeierstrassCoord g n → K), D.IsWeierstrassForm t f' z ∧
      ∀ k, D.centre.IsMonic t k (f k) → f' k = f k := by
  classical
  choose! e monic using fun k ↦ Place.exists_isMonic (k := k) D.deg_centre ht
  obtain ⟨z, form⟩ := h.exists_isWeierstrassForm_of_isMonic (t := t)
    (f := fun k ↦ if D.centre.IsMonic t k (f k) then f k else e k) (by grind)
  exact ⟨_, z, form, by simp +contextual⟩

/-- Let the base function and, unless `k` is a gap, `f k` have their Laurent coefficients and their
values at the marks in a subring `R` of `K`. Then the coordinates that belong to `f k` lie in
`R`. -/
theorem IsWeierstrassForm.coord_mem (h : D.IsWeierstrassForm t f z)
    {σ : Type*} [SetLike σ K] [SubringClass σ K] {R : σ} {ι} (hι : D.centre.IsExpansionAlong t ι)
    (base : f (baseOrder g) ∈ D.functionsOver R ι) (p : WeierstrassCoord g n)
    (mem : p.poleOrder ∈ D.centre.poleOrders → f p.poleOrder ∈ D.functionsOver R ι) : z p ∈ R := by
  obtain gap | hp := em' (p.poleOrder ∈ D.centre.poleOrders)
  · simp [h.eq_zero p gap]
  obtain ⟨-, coeffs, values⟩ := mem hp
  obtain ⟨k, p⟩ | ⟨k, i⟩ := p
  · exact (h.pairAt k hp).coeff_mem hι base.2.1 coeffs p
  · exact h.value_eq k i hp ▸ values i

end Curve.Pointed

