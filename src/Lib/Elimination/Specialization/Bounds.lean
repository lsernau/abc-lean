import Lib.Elimination.Ideal.Cramer
import Lib.Elimination.Polynomial.CauchyInequality
import Lib.Elimination.Quotient
import Lib.Elimination.Root.Bound
import Lib.LinearAlgebra.Subspace.EchelonBasis

/-!
# Extending a correspondence that respects equations and upper bounds

This file is the core of an effective quantifier elimination for algebraically closed valued fields.
Let `K`, `K'` be algebraically closed, with absolute values (valuations or the usual one on `ℂ`). A
finite set `G ⊆ K × K'` matches numbers `y` with *partners* `y'`. An integer polynomial has *size*
`g` if its degree and the binary logarithm of its `ℓ¹`-norm are at most `g`; values, quotients and
roots of size `g` over a set come from such polynomials in its members. Sizes are terms `σ s` of a
fast growing sequence (`GrowthScale`), and *small* means of size `σ s` for the `s` at hand.

Fix finitely many pairs `(u, u')`, the *bounds*, and `E ≥ 1`. Unless both absolute values are
valuations, one bound has to be `(τ ^ N, τ' ^ (-N))`, for the constants `τ`, `τ'` of the triangle
inequalities and a large `N` that depends on `#G` (`PartnerBounds`). The bounds *admit* a pair
`(x, x')` of nonzero numbers if `|x| ≤ |u|` implies `|x'| ≤ E |u'|` for products `u` of few bounds.
The set `G` *obeys* them at size `g` if the `y` and `y'` satisfy the same equations of size `g` and
the nonzero quotients of size `g` are admitted. Main result, `IsObeyedBy.exists_union_pairs`: if `σ`
grows like a tower of exponentials (`Absorbs id`), a small number of further `z ∈ K` have partners
`z'` such that the larger set obeys the bounds, with `s` lowered by a constant. The `z'` are roots
of a size that also depends on `#G`. Add one `z` at a time: a small root is matched by Cramer's
rule, and any `z` by copying the nearest small root and the distance to it. Used in
`Specialization.SmallPartner` and `Lib.Height.Transfer.Close`.

Reference: Kuhlmann, Lombardi, Perdry, Dynamic computations inside the algebraic closure of a valued
field, 2003, §3; Weispfenning, 1984; Robinson, Complete Theories, 1956.
-/

open Set Polynomial Pointwise

/-! ### Polynomials and linear relations over pairs -/

namespace Size

variable {K K' Γ Γ' ι κ : Type*} [Field K] [Field K'] [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ'] [Fintype ι] {σ : GrowthScale} {s t g g' k m n N : ℕ}
  {G H : Set (K × K')}

/-- The Taylor coefficients at `α` of a polynomial of size `σ s` in `X` and constants from `S` have
size `σ (s + 3)` over `S ∪ {α}`. -/
theorem taylor_coeff_mem_smallPolyValues {A : Type*} [CommRing A] {S : Set A} {P : A[X]}
    (small : P ∈ smallUnivariatePolys (σ s) S) (α : A) (k : ℕ) :
    (taylor α P).coeff k ∈ smallPolyValues (σ (s + 3)) (insert α S) := by
  refine polynomial_coeff_mem_smallPolyValues (mem_smallPolyValues_trans
    (map_mem_smallPolyValues (taylorAlgHom α) (mapsTo_image ..) (by small)) ?_) k
  rintro _ ⟨_, rfl | ⟨b, hb, rfl⟩, rfl⟩ <;> simp [-image_insert_eq] <;> small

local notation "ψ" => map (RingHom.snd K K')

/-- A polynomial of size `g` has degree at most `g` over `K'`. -/
theorem map_snd_mem_degreeLT {P : (K × K')[X]} (small : P ∈ smallUnivariatePolys g G) :
    ψ P ∈ degreeLT K' (g + 1) := by
  grw [mem_degreeLT, degree_map_le, degree_le_natDegree, natDegree_le_of_mem_smallPolyValues small,
    Nat.cast_lt, g.lt_succ_self]

/-- **Cramer's rule for pairs**: a linear relation over `K'` lifts to `K × K'`. Let `w` and
finitely many polynomials `u l` over `K × K'` have size `σ s` in `X` and `G`. Let their images
over `K'` satisfy `ψ w = ∑ y l • ψ (u l)`, with the `ψ (u l)` independent. Then `w = ∑ a l • u l`
for quotients `a l` of size `σ (s + 6)` over `G` with the second entries `y l`. Both entries of `G`
are assumed to satisfy the same equations of size `σ (s + 6)`, which bounds the size of this
identity with its denominator cleared. -/
theorem SameSmallRelations.cramer (alike : SameSmallRelations (σ (s + 6)) G)
    {u : Fin n → (K × K')[X]} (hu : ∀ l, u l ∈ smallUnivariatePolys (σ s) G) {w : (K × K')[X]}
    (hw : w ∈ smallUnivariatePolys (σ s) G)
    (independent : LinearIndependent K' fun l ↦ ψ (u l)) {y : Fin n → K'}
    (eq : ∑ l, y l • ψ (u l) = ψ w) :
    ∃ a : Fin n → K × K', (∀ l, a l ∈ smallFractions (σ (s + 6)) G ∧ (a l).2 = y l) ∧
      ∑ l, a l • u l = w := by
  -- There are few terms, as they are independent and have small degree.
  have count : n ≤ σ s + 1 := by
    let u' (l) : degreeLT K' (σ s + 1) := ⟨ψ (u l), map_snd_mem_degreeLT (hu l)⟩
    have independent' : LinearIndependent K' u' := .of_comp (Submodule.subtype _) independent
    simpa [(degreeLTEquiv ..).finrank_eq] using independent'.fintype_card_le_finrank
  have few : n < σ (s + 1) :=
    (Nat.succ_le_succ count).trans (GrowthScale.add_le le_rfl (σ.two_le s))
  -- Apply Cramer's rule to the sequences of coefficients in `K'`: `y l = e' l / q'`.
  have rule : HasSmallLinearRelations (σ (s + 1))
      (RingHom.snd K K' '' Size.smallPolyValues (σ (s + 3)) G)
      (ψ '' smallUnivariatePolys (σ (s + 1)) G) := by
    rw [image_smallPolyValues, image_polynomialMap_smallPolyValues]
    exact (hasSmallLinearRelations_repr (Polynomial.basisMonomials _) le_rfl
      (σ.two_mul_sq_le _)).mono le_rfl fun _ ↦ polynomial_coeff_mem_smallPolyValues
  obtain ⟨_, ⟨q, hq, rfl⟩, ne : q.2 ≠ 0,
      multiple : ∀ l, ∃ e ∈ Size.smallPolyValues (σ (s + 3)) G, e.2 = q.2 * y l⟩ :=
    rule.exists_mul_mem (c := y) (by simpa) (fun l ↦ ⟨u l, by small, rfl⟩) independent
      ⟨-w, neg_mem_smallPolyValues (by small), by simp [eq]⟩
  choose e he partner using multiple
  -- The relation with its denominator cleared is small and holds over `K'`, so it holds.
  have small : ∑ l, e l • u l - q • w ∈ smallUnivariatePolys (σ (s + 6)) G := by
    simp only [smul_eq_C_mul]
    small
  have second : ψ (∑ l, e l • u l - q • w) = 0 := by
    simp [partner, ← eq, Finset.smul_sum, mul_smul, Polynomial.map_sum]
  have relation : ∑ l, e l • u l = q • w := sub_eq_zero.1 (alike.eq_zero_of_map_snd small second)
  -- Divide it by `q`.
  have unit : IsUnit q :=
    alike.isUnit_of_mem_smallPolyValues_of_ne_zero (by small) (ne_of_apply_ne Prod.snd ne)
  have fraction (l) : e l / q ∈ smallFractions (σ (s + 6)) G :=
    ⟨e l, by small, q, by small, unit, unit.mul_div_cancel _⟩
  refine ⟨(e · / q), fun l ↦ ⟨fraction l, by simp [partner, ne]⟩, unit.smul_left_cancel.1 ?_⟩
  simp only [← relation, Finset.smul_sum, smul_smul, unit.mul_div_cancel]

/-! ### Bounds for partners -/

variable (K K' Γ Γ' N) in
/-- The data of upper bounds for a correspondence between numbers `x ∈ K` and their *partners*
`x' ∈ K'`: two absolute values, finitely many pairs `(u, u')` and a factor `E`. The requirement
(`IsObeyedBy`) is that `|x| ≤ |u|` implies `|x'| ≤ E |u'|` for products `(u, u')` of these pairs.
For two valuations, no pairs and `E = 1`, the empty product says that partners of integral elements
are integral. One of the bounds pays for `N` uses of the triangle inequality on each side. -/
structure PartnerBounds where
  /-- The absolute value on `K`: a multiplicative map, related to addition only by `add_le`. -/
  abs : K →*₀ Γ
  /-- The absolute value on `K'`, in the same sense. -/
  abs' : K' →*₀ Γ'
  /-- The pairs `(u, u')` of a bound in `K` and the bound in `K'` that corresponds to it. -/
  bounds : Set (K × K')
  finite : bounds.Finite
  /-- The bounds `u'` in `K'` are not zero. -/
  ne_zero : ∀ u ∈ bounds, u.2 ≠ 0
  /-- The factor `E` by which a partner may exceed its bound. -/
  tolerance : Γ'
  one_le : 1 ≤ tolerance
  /-- The number whose absolute value is the constant in `add_le`: `1` for a valuation, and `2` in
  `ℂ`. -/
  τ : K
  /-- The triangle inequality on `K`, in Artin's form. -/
  add_le : ∀ a b, abs (a + b) ≤ abs τ * max (abs a) (abs b)
  /-- The same number for `K'`. -/
  τ' : K'
  add_le' : ∀ a b, abs' (a + b) ≤ abs' τ' * max (abs' a) (abs' b)
  /-- The pair `(τ ^ N, τ' ^ (-N))` is a bound, or `(1, 1)`. -/
  pow_mem : (τ, τ'⁻¹) ^ N ∈ insert 1 bounds

namespace PartnerBounds

variable {ℬ : PartnerBounds K K' Γ Γ' N} {z : K} {p q u x y : K × K'}

local notation "v" => ℬ.abs
local notation "v'" => ℬ.abs'
local notation "V" => ℬ.bounds
local notation "E" => ℬ.tolerance
local notation "c" => ℬ.abs ℬ.τ
local notation "c'" => ℬ.abs' ℬ.τ'

variable (ℬ g G) in
/-- The correspondence `y ↦ y'` listed by the pairs `G` *obeys the bounds* at size `g`: it respects
the equations given by integer polynomials of degree and logarithmic height at most `g`, and the
upper bounds for their quotients by products of at most `g` members of `V = ℬ.bounds`, up to the
factor `E = ℬ.tolerance`. The number of factors grows with `g`, so that a larger `g` leaves room for
the losses in the triangle inequality. -/
@[mk_iff isObeyedBy_def]
structure IsObeyedBy : Prop where
  /-- Such a polynomial vanishes at the first entries if and only if it does at the second. -/
  sameSmallRelations : SameSmallRelations g G
  /-- If a quotient `(x, x')` of two values of such polynomials and a product `(u, u')` of at most
  `g` bounds have `|x| ≤ |u|`, then `|x'| ≤ E |u'|`. -/
  le : ∀ x ∈ smallFractions g G, ∀ k ≤ g, ∀ u ∈ V ^ k, v x.1 ≤ v u.1 → v' x.2 ≤ E * v' u.2

variable (ℬ m x) in
/-- The bounds *admit* the pair `(x, x') ∈ K × K'` if both entries are nonzero and `x'` is not too
large for `x`: `|x| ≤ |u|` implies `|x'| ≤ E |u'|` for the products `(u, u')` of at most `m` members
of `V = ℬ.bounds`, where `E = ℬ.tolerance`. For two valuations, `E = 1` and `m = 0` this says that
`x'` is integral if `x` is. Asked of quotients of polynomials, this one condition covers equations,
inequations and upper bounds (`isObeyedBy_insert`). -/
structure Admits : Prop where
  fst_ne : x.1 ≠ 0
  snd_ne : x.2 ≠ 0
  /-- A bound for `x` gives the corresponding bound for `x'`, up to the factor `E`. -/
  le : ∀ k ≤ m, ∀ u ∈ V ^ k, v x.1 ≤ v u.1 → v' x.2 ≤ E * v' u.2

/-- The second entry of a product of bounds is not zero. -/
theorem snd_ne_zero (hu : u ∈ V ^ k) : u.2 ≠ 0 := by
  obtain ⟨f, hf, rfl⟩ := mem_pow_iff_prod.1 hu
  simp [Prod.snd_prod, Finset.prod_eq_zero_iff, ℬ.ne_zero _ (hf _)]

/-- Let `(y, y')` be admitted, and let `x' ≠ 0`. If `|y| ≤ |u x|` and `|u' x'| ≤ |y'|` for a product
`(u, u')` of `k` bounds, then `(x, x')` is admitted, with `k` bounds less. -/
theorem Admits.of_mem_pow (h : ℬ.Admits n y) (hu : u ∈ V ^ k) (ne : x.2 ≠ 0)
    (fst_le : v y.1 ≤ v u.1 * v x.1) (snd_le : v' u.2 * v' x.2 ≤ v' y.2) (le : k + m ≤ n) :
    ℬ.Admits m x where
  fst_ne := ne_zero_of_map_le_mul fst_le h.fst_ne
  snd_ne := ne
  le j hj w hw below := by
    have product : v' y.2 ≤ E * v' (u * w).2 := h.le (k + j) (by omega) (u * w)
      (by simpa only [pow_add] using mul_mem_mul hu hw)
      (by grw [fst_le, below, Prod.fst_mul, map_mul])
    have pos : 0 < v' u.2 := by simpa [zero_lt_iff] using snd_ne_zero hu
    refine le_of_mul_le_mul_left ?_ pos
    grw [snd_le, product, Prod.snd_mul, map_mul, mul_left_comm]

/-- A pair with the same absolute values as an admitted pair is admitted, with as many bounds or
fewer: the case of the empty product. -/
theorem Admits.congr (h : ℬ.Admits n x) (fst : v y.1 = v x.1) (snd : v' y.2 = v' x.2)
    (le : m ≤ n := by rfl) : ℬ.Admits m y :=
  h.of_mem_pow (k := 0) rfl (by simpa only [← map_ne_zero v', snd] using h.snd_ne)
    (by simp [fst]) (by simp [snd]) (by simpa)

/-- Let `(y, y')` be admitted. If `|y| ≤ c ^ N |x|` and `|1 / y'| ≤ c' ^ N |1 / x'|`, for the
constants `c`, `c'` of the triangle inequalities, then `(x, x')` is admitted, with one bound less.
-/
theorem Admits.of_le_pow_mul (h : ℬ.Admits n y) (first : v y.1 ≤ c ^ N * v x.1)
    (second : v' y.2⁻¹ ≤ c' ^ N * v' x.2⁻¹) (lt : m < n) : ℬ.Admits m x := by
  -- The pair `(c ^ N, c' ^ (-N))` comes from `(1, 1)`, the product of no bounds, or from one bound.
  obtain ⟨k, hk, mem⟩ : ∃ k ≤ 1, (ℬ.τ, ℬ.τ'⁻¹) ^ N ∈ V ^ k := by
    simpa [Nat.le_one_iff_eq_zero_or_eq_one] using ℬ.pow_mem
  have ne : x.2 ≠ 0 := by simpa using ne_zero_of_map_le_mul second (inv_ne_zero h.snd_ne)
  have pos : 0 < v' y.2 := by simpa [zero_lt_iff] using h.snd_ne
  rw [map_inv₀] at second
  exact h.of_mem_pow mem ne (by simpa using first)
    (by simpa [mul_comm] using inv_le_of_inv_le₀ pos second) (by omega)

/-- If a nonempty product of `k` pairs is admitted with `k m` bounds, then some member `x i` of
the family is admitted with `m` bounds. -/
theorem Admits.exists_of_prod {I : Finset κ} {x : κ → K × K'}
    (h : ℬ.Admits (I.card * m) (∏ i ∈ I, x i)) (nonempty : I.Nonempty) : ∃ i, ℬ.Admits m (x i) := by
  induction nonempty using Finset.Nonempty.cons_induction with
  | singleton i => exact ⟨i, by simpa using h⟩
  | cons i I _ _ ih =>
    -- If the first factor exceeds a bound `u`, it can be divided out.
    rw [Finset.prod_cons] at h
    by_contra! none
    refine none i ⟨left_ne_zero_of_mul h.fst_ne, left_ne_zero_of_mul h.snd_ne,
      fun k hk u hu below ↦ not_lt.1 fun exceeds ↦ ?_⟩
    have above : v' u.2 ≤ v' (x i).2 := by grw [← exceeds, ← ℬ.one_le, one_mul]
    have rest : ℬ.Admits (I.card * m) (∏ i ∈ I, x i) :=
      h.of_mem_pow hu (right_ne_zero_of_mul h.snd_ne) (by grw [Prod.fst_mul, map_mul, below])
        (by grw [Prod.snd_mul, map_mul, above]) (by simpa [add_mul, add_comm])
    exact (ih rest).elim none

/-- If `G` obeys the bounds at size `g`, they admit each quotient `(x, x')` of this size with
`x ≠ 0`. -/
theorem IsObeyedBy.admits (h : ℬ.IsObeyedBy g G) (hx : x ∈ smallFractions g G) (ne : x.1 ≠ 0) :
    ℬ.Admits g x :=
  ⟨ne, (h.sameSmallRelations.eq_zero_iff_of_mem_smallFractions hx).not.1 ne, h.le x hx⟩

/-- Conversely, `G ∪ {x}` obeys the bounds at size `g` if they admit the quotients `P(x) / Q(x)` of
polynomials of this size in `X` and `G`, whenever `Q(x)` is nonzero in `K` and `P(x)` in `K'`. -/
theorem isObeyedBy_insert (h : ∀ P ∈ smallUnivariatePolys g G, ∀ Q ∈ smallUnivariatePolys g G,
    (Q.eval x).1 ≠ 0 → (P.eval x).2 ≠ 0 → ℬ.Admits g (P.eval x / Q.eval x)) :
    ℬ.IsObeyedBy g (insert x G) := by
  have admits : ∀ p ∈ smallPolyValues g (insert x G), ∀ q ∈ smallPolyValues g (insert x G),
      q.1 ≠ 0 → p.2 ≠ 0 → ℬ.Admits g (p / q) := by
    simpa only [← image_eval_smallUnivariatePolys x, forall_mem_image]
  -- If one entry of `p` is not zero, then `1 / p` or `p / 1` is admitted, so neither entry is zero.
  have alike : SameSmallRelations g (insert x G) := fun p hp ↦ not_iff_not.1
    ⟨fun ne ↦ by simpa using (admits 1 one_mem_smallPolyValues p hp ne one_ne_zero).snd_ne,
      fun ne ↦ by simpa using (admits p hp 1 one_mem_smallPolyValues one_ne_zero ne).fst_ne⟩
  refine ⟨alike, fun y hy ↦ ?_⟩
  obtain zero | ne := eq_or_ne y.2 0
  · -- The partner zero is below every bound.
    simp [zero]
  obtain ⟨p, hp, q, hq, rfl⟩ := alike.smallFractions_eq_div.le hy
  have ⟨p_ne, q_ne⟩ : p.2 ≠ 0 ∧ q.2 ≠ 0 := div_ne_zero_iff.1 ne
  exact (admits p hp q hq ((alike q hq).not.2 q_ne) p_ne).le

theorem IsObeyedBy.mono (h : ℬ.IsObeyedBy g' H) (hg : g ≤ g') (sub : G ⊆ H) : ℬ.IsObeyedBy g G :=
  ⟨h.sameSmallRelations.mono hg sub, fun x hx k hk ↦
    h.le x (smallFractions_mono hg sub hx) k (hk.trans hg)⟩

/-! ### Partners of roots -/

local notation "φ" => eval₂ (RingHom.fst K K') z

/-- **A linear relation over `K'` has a term whose coefficient is not too small.** Let `G` respect
equations and upper bounds of size `σ (s + 6)` (`IsObeyedBy`). Let `w` and at most `N` further
polynomials `u i` over `K × K'` have size `σ s` in `X` and `G`. Suppose that their images `ψ` over
`K'` satisfy `ψ w = ∑ x i • ψ (u i)`, with arbitrary `x i`, and that `φ w ≠ 0`, where `φ` evaluates
the image over `K` at a number `z`. Then for some `i` both `φ (u i)` and `x i` are nonzero, and
`|φ (u i) / φ w| ≤ |b|` implies `|1 / x i| ≤ E |b'|` for products `(b, b')` of at most `σ s` bounds
(`Admits`). -/
theorem IsObeyedBy.exists_admits_of_sum_eq (h : ℬ.IsObeyedBy (σ (s + 6)) G)
    (card : Fintype.card ι ≤ N) {u : ι → (K × K')[X]} {w : (K × K')[X]}
    (hu : ∀ i, u i ∈ smallUnivariatePolys (σ s) G) (hw : w ∈ smallUnivariatePolys (σ s) G)
    {x : ι → K'} (eq : ∑ i, x i • ψ (u i) = ψ w) (ne : φ w ≠ 0) :
    ∃ i, ℬ.Admits (σ s) (φ (u i) / φ w, (x i)⁻¹) := by
  -- Expand the terms `t i` in a best basis among them. This leaves few independent terms, whose
  -- coefficients `y l` are at most `c' ^ N` times the old ones.
  let t (i) := x i • ψ (u i)
  obtain ⟨n, ξ, p, best, expand⟩ : ∃ (n : ℕ) (ξ : Fin n → ι → K') (p : Fin n → ι),
      LinearIndependent K' (t ∘ p) ∧
        ∀ i, (∀ l, v' (ξ l i) ≤ 1) ∧ t i = ∑ l, ξ l i • t (p l) :=
    Module.exists_linearIndependent_coeff_le_one v' t
  let y (l) := (∑ i, ξ l i) * x (p l)
  have bounded (l) : v' (y l) ≤ c' ^ N * v' (x (p l)) := by
    have one_le := one_le_of_map_add_le ℬ.add_le'
    grw [map_mul, map_sum_le_pow_card_mul ℬ.add_le' fun i _ ↦ (expand i).1 l, mul_one,
      Finset.card_univ, card]
  have short : ∑ l, y l • ψ (u (p l)) = ψ w := by
    rw [← eq, Finset.sum_congr rfl fun i _ ↦ (expand i).2, Finset.sum_comm]
    simp only [y, t, mul_smul, Finset.sum_smul]
  have independent : LinearIndependent K' fun l ↦ ψ (u (p l)) :=
    (LinearIndependent.units_smul_iff _ fun l ↦
      .mk0 _ (left_ne_zero_of_smul (best.ne_zero l))).1 best
  -- The short relation has small coefficients and holds at `z`. Take its largest term.
  obtain ⟨a, ha, relation⟩ := h.sameSmallRelations.cramer (hu <| p ·) hw independent short
  have at_z : ∑ l, (a l).1 * φ (u (p l)) = φ w := by
    simpa [eval₂_finsetSum, eval₂_smul] using congr(φ $relation)
  obtain ⟨l, -, term_ne, largest : v (φ w) ≤ c ^ N * v ((a l).1 * φ (u (p l)))⟩ :=
    exists_map_le_pow_mul_of_sum_eq ℬ.add_le at_z ne
      ((Fintype.card_le_of_injective p best.injective.of_comp).trans card)
  have a_ne : (a l).1 ≠ 0 := left_ne_zero_of_mul term_ne
  -- The small fraction `1 / a l` is admitted, and with it the pair of this term.
  have first : v (a l).1⁻¹ ≤ c ^ N * v (φ (u (p l)) / φ w) := by
    simpa [← mul_div_assoc, le_div_iff₀, inv_mul_le_iff₀, zero_lt_iff, a_ne, ne, mul_left_comm]
      using largest
  have admitted : ℬ.Admits (σ (s + 6)) (a l)⁻¹ :=
    h.admits (h.sameSmallRelations.inv_mem_smallFractions (ha l).1) (inv_ne_zero a_ne)
  exact ⟨p l, admitted.of_le_pow_mul first (by simpa [ha] using bounded l) (by small)⟩

/-- **A congruence over `K'` has a term whose coefficient is not too small.** Let `G` respect
equations and upper bounds of size `σ (s + 9)` (`IsObeyedBy`). Let `f`, `w` and at most
`N - (σ s + 1)` further polynomials `u i` over `K × K'` have size `σ s` in `X` and `G`. Suppose that
over `K` the polynomial `f` vanishes at `z` and `w` does not, and that over `K'` we have
`w ≡ ∑ x i • u i` modulo `f ≠ 0`. Then for some `i` both `u i (z)` and `x i` are nonzero, and
`|u i (z) / w (z)| ≤ |b|` implies `|1 / x i| ≤ E |b'|` for products `(b, b')` of at most `σ (s + 3)`
bounds (`Admits`). -/
theorem IsObeyedBy.exists_admits_of_dvd (h : ℬ.IsObeyedBy (σ (s + 9)) G)
    (card : Fintype.card ι + (σ s + 1) ≤ N) {u : ι → (K × K')[X]} {w f : (K × K')[X]}
    (hu : ∀ i, u i ∈ smallUnivariatePolys (σ s) G) (hw : w ∈ smallUnivariatePolys (σ s) G)
    (hf : f ∈ smallUnivariatePolys (σ s) G) (f_ne : ψ f ≠ 0) (root : φ f = 0)
    {x : ι → K'} (dvd : ψ f ∣ ψ w - ∑ i, x i • ψ (u i)) (ne : φ w ≠ 0) :
    ∃ i, ℬ.Admits (σ (s + 3)) (φ (u i) / φ w, (x i)⁻¹) := by
  -- Add the terms `f X ^ l` to the relation. They vanish at `z`, so they are not admitted.
  obtain ⟨a, eq⟩ := dvd
  have degree : a.degree < (σ s + 1 : ℕ) := by
    grw [degree_le_mul_left a f_ne, mul_comm, ← eq, ← mem_degreeLT]
    exact sub_mem (map_snd_mem_degreeLT hw)
      (sum_mem fun i _ ↦ Submodule.smul_mem _ _ (map_snd_mem_degreeLT (hu i)))
  let u' : ι ⊕ Fin (σ s + 1) → (K × K')[X] := Sum.elim u (f * X ^ ·.1)
  have relation : ∑ i, Sum.elim x (a.coeff ·.1) i • ψ (u' i) = ψ w := by
    rw [sub_eq_iff_eq_add'.1 eq]
    conv_rhs => rw [← a.sum_C_mul_X_pow_eq, ← sum_fin _ (by simp) degree, Finset.mul_sum]
    simp [u', smul_eq_C_mul, mul_left_comm]
  have small : ∀ i, u' i ∈ smallUnivariatePolys (σ (s + 3)) G := by
    rintro (i | l) <;> simp only [u', Sum.elim_inl, Sum.elim_inr]
    · small
    · small [l.is_le]
  obtain ⟨i | l, admitted⟩ := h.exists_admits_of_sum_eq (by simpa) small (by small) relation ne
  · exact ⟨i, admitted⟩
  · simpa [u', root] using admitted.fst_ne

/-- **Partners of roots.** Let `K'` be algebraically closed. Let `z` be a root of a nonzero
polynomial over `K` that is an integer polynomial of degree and logarithmic height at most `σ s` in
`X` and the first entries of `G`. If the correspondence `G` respects equations and upper bounds of
size `σ (s + 12)` (`IsObeyedBy`) and `2 ^ σ (s + 5) ≤ N`, then `G ∪ {(z, z')}` respects those of
size `σ s` for some `z' ∈ K'`, a partner of `z`. -/
theorem IsObeyedBy.exists_insert_of_mem_smallPolyRoots [IsAlgClosed K']
    (h : ℬ.IsObeyedBy (σ (s + 12)) G) (large : 2 ^ σ (s + 5) ≤ N)
    (root : z ∈ smallPolyRoots (σ s) (Prod.fst '' G)) :
    ∃ z', ℬ.IsObeyedBy (σ s) (insert (z, z') G) := by
  -- Let `f(z) = 0`, and suppose that each root `β` of `ψ f` fails at some fraction `p β / q β`.
  classical
  obtain ⟨f, hf, ne : ψ f ≠ 0, root : φ f = 0⟩ :=
    (h.sameSmallRelations.mono (by small) le_rfl).exists_lift_root root
  by_contra! none
  have fails (β : (ψ f).roots) :
      ∃ p ∈ smallUnivariatePolys (σ s) G, ∃ q ∈ smallUnivariatePolys (σ s) G,
        (q.eval (z, β.1)).1 ≠ 0 ∧ (p.eval (z, β.1)).2 ≠ 0 ∧
          ¬ ℬ.Admits (σ s) (p.eval (z, β.1) / q.eval (z, β.1)) := by
    by_contra! admitted
    exact none β (isObeyedBy_insert admitted)
  choose p hp q hq q_ne p_ne not_admitted using fails
  simp only [eval_prodMk, ← eval_map (RingHom.snd K K')] at q_ne p_ne
  -- Then `β` is a root of `b β • p β + q β`, so `ψ f` divides the product of these. Expand it.
  let b (β) := -((ψ (q β)).eval β.1 / (ψ (p β)).eval β.1)
  let u (I : Finset (ψ f).roots) := (∏ β ∈ I, p β) * ∏ β ∈ Iᶜ, q β
  have dvd : ψ f ∣ ∏ β, (b β • ψ (p β) + ψ (q β)) := by
    conv_lhs => rw [(IsAlgClosed.splits (ψ f)).eq_prod_roots, ← Multiset.map_univ]
    rw [C_mul_dvd (by simpa)]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun β _ ↦ dvd_iff_isRoot.2 (by simp [b, p_ne])
  have expansion : ∏ β, (b β • ψ (p β) + ψ (q β)) =
      ψ (u ∅) - ∑ I : {I // I ≠ ∅}, (-∏ β ∈ I.1, b β) • ψ (u I) := by
    rw [Fintype.prod_add, Fintype.sum_eq_add_sum_subtype_ne _ (∅ : Finset _)]
    simp [u, Finset.prod_smul, Polynomial.map_prod]
  have few (I : Finset (ψ f).roots) : I.card ≤ σ s := by
    grw [I.card_le_univ, Multiset.card_coe, card_roots', natDegree_map_le,
      natDegree_le_of_mem_smallPolyValues hf]
  have u_small (I) : u I ∈ smallUnivariatePolys (σ (s + 3)) G := by
    simp only [u]
    small
  have count :
      Fintype.card {I : Finset (ψ f).roots // I ≠ ∅} + (σ (s + 3) + 1) ≤ 2 ^ σ (s + 5) := by
    grw [Fintype.card_subtype_le, Fintype.card_finset, ← Finset.card_univ, few]
    small
  -- Some term is admitted. Up to a sign it is a product of the pairs that fail, which is absurd.
  obtain ⟨⟨I, nonempty⟩, admitted⟩ :=
    h.exists_admits_of_dvd (count.trans large) (u_small ·.1) (u_small ∅) (by small) ne root
      (by rwa [expansion] at dvd)
      (by simp [u, eval₂_finsetProd, Finset.prod_eq_zero_iff, q_ne])
  have quotient : φ (u I) / φ (u ∅) = ∏ β ∈ I, φ (p β) / φ (q β) := by
    simp [u, eval₂_finsetProd, ← I.prod_mul_prod_compl, mul_div_mul_right, q_ne,
      Finset.prod_eq_zero_iff]
  have sign (a : K') : v' (-a) = v' a := ℬ.abs'.toMonoidHom.map_neg a
  have product : ℬ.Admits (I.card * σ s) (∏ β ∈ I, (p β).eval (z, β.1) / (q β).eval (z, β.1)) :=
    admitted.congr (by simp [quotient, eval_prodMk, Prod.fst_prod])
      (by simp [b, sign, eval_prodMk, eval_map, Prod.snd_prod]) (by small)
  exact (product.exists_of_prod (I.nonempty_of_ne_empty nonempty)).elim not_admitted

/-! ### Partners of other numbers -/

variable {r : K} {θ : K'} {l : ℕ} {α d : K × K'}

/-- Let `G` obey the bounds at size `σ (s + 2)`. Let `|y / r ^ l| ≤ |u|` and `y' / θ ^ l = u'` for
a nonzero quotient `(y, y')` of size `σ s` over `G`, a product `(u, u')` of at most `σ s` bounds and
`0 < l ≤ σ s`. Then `θ` is not too large to be a partner of `r`: the bounds admit the pairs
`(x r ^ k, x' θ ^ k)` for `0 ≤ k ≤ σ s` and all nonzero quotients `(x, x')` of size `σ s`. -/
theorem IsObeyedBy.admits_mul_pow (h : ℬ.IsObeyedBy (σ (s + 2)) G) (r_ne : r ≠ 0)
    (hy : y ∈ smallFractions (σ s) G) (y_ne : y.1 ≠ 0) (hm : m ≤ σ s) (hu : u ∈ V ^ m)
    (pos : 0 < l) (hl : l ≤ σ s) (le : v (y.1 / r ^ l) ≤ v u.1) (eq : y.2 / θ ^ l = u.2) :
    ∀ x ∈ smallFractions (σ s) G, x.1 ≠ 0 → ∀ k ≤ σ s, ℬ.Admits (σ s) (x * (r, θ) ^ k) := by
  -- The small quotient `y ^ k * x ^ l` is admitted. It is `(y / (r, θ) ^ l) ^ k * w ^ l`, where `w`
  -- is the pair in question.
  intro x hx x_ne k hk
  set w := x * (r, θ) ^ k
  have fraction : y ^ k * x ^ l ∈ smallFractions (σ (s + 2)) G :=
    smallFractions_mono (by small) le_rfl
      (mul_mem_smallFractions (pow_mem_smallFractions hy k) (pow_mem_smallFractions hx l))
  have θ_ne : θ ^ l ≠ 0 := (div_ne_zero_iff.1 (eq.trans_ne (snd_ne_zero hu))).2
  have product : ℬ.Admits (σ (s + 2)) ((y / (r, θ) ^ l) ^ k * w ^ l) := by
    convert h.admits fraction (by simp [y_ne, x_ne]) using 1
    ext <;> simp [w, mul_pow, div_pow, pow_right_comm _ k, field]
  -- Divide by the first factor, which is bounded by `u ^ k`, and take the `l`-th root.
  have bound : u ^ k ∈ V ^ (m * k) := by simpa only [pow_mul] using pow_mem_pow hu
  have power : ℬ.Admits (l * σ s) (w ^ l) :=
    product.of_mem_pow bound (right_ne_zero_of_mul product.snd_ne)
      (by simpa using mul_le_mul_left (pow_le_pow_left' le k) _) (by simp [eq]) (by small)
  simpa using Admits.exists_of_prod (m := σ s) (x := fun _ ↦ w) (by simpa using power)
    (Finset.nonempty_range_iff.2 pos.ne')

variable [IsAlgClosed K']

/-- **A number of the right absolute value for a partner of `r`.** Let `K'` be algebraically closed,
let the finite set `G` respect equations and upper bounds of size `σ (s + 2)` (`IsObeyedBy`), and
let `r ≠ 0` in `K`. Then some `ρ` in `K'` is neither too large nor too small: `|x r ^ k| ≤ |u|`
implies `|x' ρ ^ k| ≤ E |u'|` for all integers `|k| ≤ σ s`, nonzero quotients `(x, x')` of size
`σ s` over `G` and products `(u, u')` of at most `σ s` bounds (`Admits`). Both `ρ` and `1 / ρ` are
roots of polynomials of size `σ (s + 26)` in the second entries of `G` and of the bounds. -/
theorem IsObeyedBy.exists_forall_admits_mul_zpow (h : ℬ.IsObeyedBy (σ (s + 2)) G)
    (finite : G.Finite) (r_ne : r ≠ 0) :
    ∃ ρ, {ρ, ρ⁻¹} ⊆ smallPolyRoots (σ (s + 26)) (Prod.snd '' (G ∪ V)) ∧
      ∀ x ∈ smallFractions (σ s) G, x.1 ≠ 0 →
        ∀ k : ℤ, k.natAbs ≤ σ s → ℬ.Admits (σ s) (x * (r, ρ) ^ k) := by
  -- We may replace `r` by its inverse, so let `|r| ≥ 1`.
  wlog one_le : v r⁻¹ ≤ 1 generalizing r
  · obtain ⟨ρ, small, powers⟩ := this (inv_ne_zero r_ne)
      (by simpa [one_le_inv₀, zero_lt_iff, r_ne] using le_of_not_ge one_le)
    refine ⟨ρ⁻¹, by rwa [inv_inv, pair_comm], fun x hx ne k hk ↦ ?_⟩
    simpa using powers x hx ne (-k) (by simpa)
  -- Let `Θ` be the set of small roots that serve as `ρ` for all exponents `k ≥ 0`. It contains `1`,
  -- since `|1 / r| ≤ 1`. Let `ρ` be its largest member.
  let Θ := {θ ∈ smallPolyRoots (σ (s + 24)) (Prod.snd '' (G ∪ V)) | ∀ x ∈ smallFractions (σ s) G,
    x.1 ≠ 0 → ∀ k ≤ σ s, ℬ.Admits (σ s) (x * (r, θ) ^ k)}
  have one : 1 ∈ Θ := ⟨one_mem_smallPolyRoots, h.admits_mul_pow (y := 1) (u := 1) r_ne (by small)
    one_ne_zero zero_le rfl one_pos (σ.one_le s) (by simpa using one_le) (by simp)⟩
  obtain ⟨ρ, ⟨small, powers⟩, largest⟩ := exists_max_image Θ v'
    ((finite_smallPolyRoots ((finite.union ℬ.finite).image _)).sep _) ⟨1, one⟩
  have ρ_ne : ρ ≠ 0 := fun zero ↦ by simpa [zero] using largest 1 one
  refine ⟨ρ, pair_subset (by small) (by small), fun x hx x_ne k hk ↦ ?_⟩
  obtain k | k := k
  · simpa using powers x hx x_ne k hk
  · -- For a negative exponent each bound `u` asks for `|ρ| ≥ |θ|` with some `θ ∈ Θ`.
    suffices ℬ.Admits (σ s) (x.1 / r ^ (k + 1), x.2 / ρ ^ (k + 1)) by simpa [div_eq_mul_inv]
    have x'_ne : x.2 ≠ 0 := (h.admits (by small) x_ne).snd_ne
    refine ⟨div_ne_zero x_ne (pow_ne_zero _ r_ne), div_ne_zero x'_ne (pow_ne_zero _ ρ_ne),
      fun m hm u hu below ↦ ?_⟩
    obtain ⟨θ, power⟩ := IsAlgClosed.exists_pow_nat_eq (x.2 / u.2) k.succ_pos
    -- It is a small root, being a radical of a quotient of two small roots.
    have quotient : θ ^ (k + 1) ∈ smallPolyRoots (σ (s + 12)) (Prod.snd '' (G ∪ V)) := by
      obtain ⟨f, hf, rfl⟩ := mem_pow_iff_prod.1 hu
      have second {a} (ha : a ∈ smallFractions (σ (s + 1)) (G ∪ V)) :
          a.2 ∈ smallPolyRoots (σ (s + 2)) (Prod.snd '' (G ∪ V)) :=
        mem_smallPolyRoots_of_mem_smallFractions
          (map_mem_smallFractions (.snd K K') (mapsTo_image ..) ha)
      exact power ▸ div_mem_smallPolyRoots
        (second (smallFractions_mono (by small) le_sup_left hx)) (second (by small))
    have θ_le : v' θ ≤ v' ρ := largest θ
      ⟨mem_smallPolyRoots_of_pow_mem_smallPolyRoots quotient k.succ_pos (by small),
        h.admits_mul_pow r_ne hx x_ne hm hu k.succ_pos hk below
          (by rw [power, div_div_cancel₀ x'_ne])⟩
    calc v' (x.2 / ρ ^ (k + 1)) = v' ((θ / ρ) ^ (k + 1) * u.2) := by
          rw [div_pow, power, div_mul_eq_mul_div, div_mul_cancel₀ _ (snd_ne_zero hu)]
      _ ≤ E * v' u.2 := by
          grw [map_mul, map_pow, map_div₀, div_le_one_of_le₀ θ_le zero_le, one_pow, ← ℬ.one_le]

variable [IsAlgClosed K]

/-- **Adding `α + d` when no small root is much nearer to it than `α`.** Let `K` and `K'` be
algebraically closed, and let `α` and `d` be pairs in
`K × K'`. Then `G ∪ {α + d}` respects equations and upper bounds of size `σ s` (`IsObeyedBy`) if the
following hold. A pair `(x, x')` respects the bounds if `|x| ≤ |u|` implies `|x'| ≤ E |u'|` for
short products `(u, u')` of the given pairs `ℬ.bounds`.
* On both sides `|d| ≤ c ^ n |α + d - y|` for the roots `y` of polynomials of size `σ s` over `G`,
  where `c` is the constant of the triangle inequality.
* Both entries of `G ∪ {α}` satisfy the same equations of size `σ (s + 3)`. The pairs `x * d ^ k`
  respect the upper bounds (`Admits`), for the nonzero quotients `x` of this size and the integers
  `|k| ≤ σ (s + 3)`.
* The number `N` of prepaid triangle inequalities (`PartnerBounds`) is at least
  `σ s * (n + 2) + σ s + 1`. This covers the loss in comparing the values of two polynomials at
  `α + d` with their Taylor terms at `α`. -/
theorem isObeyedBy_insert_add (large : σ s * (n + 2) + (σ s + 1) ≤ N)
    (far : ∀ y ∈ smallPolyRoots (σ s) (Prod.fst '' G), v d.1 ≤ c ^ n * v (d.1 + α.1 - y))
    (far' : ∀ y ∈ smallPolyRoots (σ s) (Prod.snd '' G), v' d.2 ≤ c' ^ n * v' (d.2 + α.2 - y))
    (alike : SameSmallRelations (σ (s + 3)) (insert α G))
    (powers : ∀ x ∈ smallFractions (σ (s + 3)) (insert α G), x.1 ≠ 0 →
      ∀ k : ℤ, k.natAbs ≤ σ (s + 3) → ℬ.Admits (σ (s + 3)) (x * d ^ k)) :
    ℬ.IsObeyedBy (σ s) (insert (d + α) G) := by
  -- On both sides the value of a small polynomial is about its largest Taylor term at `α`. So a
  -- fraction `P / Q` is admitted if a certain quotient of two terms is.
  refine isObeyedBy_insert fun P hP Q hQ Q_ne P_ne ↦ ?_
  -- Take the largest term `q_l d ^ l` of `Q` in `K` and the largest term `p_k d ^ k` of `P` in
  -- `K'`. Their quotient `T` has `|T| ≤ c ^ N |P / Q|` (`first`) and `|1 / T'| ≤ c' ^ N |Q' / P'|`
  -- (`second`).
  obtain ⟨l, hl, q_ne, first⟩ :=
    exists_forall_map_taylor_div_le ℬ.add_le (.fst K K') far large hQ Q_ne
  obtain ⟨k, hk, p_ne, second⟩ :=
    exists_forall_map_taylor_div_le ℬ.add_le' (.snd K K') far' large hP P_ne
  let term (P : (K × K')[X]) (k : ℕ) := (taylor α P).coeff k * d ^ k
  suffices terms : ℬ.Admits (σ (s + 3)) (term P k / term Q l) from
    terms.of_le_pow_mul (first P hP k) (by simpa [term] using second Q hQ l) (by small)
  -- This is a quotient of Taylor coefficients times a power of `d`, whose entries are not zero.
  obtain ⟨ne, ne', -⟩ : ℬ.Admits (σ (s + 3)) d := by
    simpa using powers 1 (by small) one_ne_zero 1 (σ.one_le _)
  have quotient : term P k / term Q l =
      (taylor α P).coeff k / (taylor α Q).coeff l * d ^ (k - l : ℤ) := by
    ext <;> simp [term, zpow_sub₀, ne, ne', field]
  have hp := taylor_coeff_mem_smallPolyValues hP α k
  have hq := taylor_coeff_mem_smallPolyValues hQ α l
  rw [quotient]
  exact powers _ (alike.smallFractions_eq_div.ge (div_mem_div hp hq))
    (div_ne_zero ((alike _ hp).not.2 p_ne) q_ne) _ ((σ.mono (s.le_add_right 3)).trans' (by omega))

section SlowScale

variable {τ : GrowthScale} (hσ : σ.Absorbs id) (large : σ (s + 11) ≤ N)
include hσ large

/-- **A partner for one number.** Let `K` and `K'` be algebraically closed.
Let a set `G` of at most `σ s` pairs `(y, y')` respect equations
and upper bounds of size `τ (k + 17) ≤ σ (s + 1)` (`IsObeyedBy`), where `τ` is a second scale. Let
`σ` grow fast (`hσ`) and `σ (s + 11) ≤ N`. Then each `z ∈ K` has a partner `z' ∈ K'`: the set
`G ∪ {(z, z')}` respects those of size `τ k`. Moreover `z'` is a root of a polynomial of size
`τ (k + 60)` in the `y'`, the second entries of the bounds and the roots of integer polynomials of
size `N`. As `z'` has to stay away from all roots of size `τ k` over the `y'`, the parameter `N` of
the bounds has to exceed their number (`large`). The offsets `17` and `60` are crude counts of
steps. -/
theorem IsObeyedBy.exists_insert (h : ℬ.IsObeyedBy (τ (k + 17)) G) (level : τ (k + 17) ≤ σ (s + 1))
    (finite : G.Finite) (few : G.ncard ≤ σ s) (z : K) :
    ∃ z' ∈ smallPolyRoots (τ (k + 60)) (Prod.snd '' (G ∪ V) ∪ smallPolyRoots N ∅),
      ℬ.IsObeyedBy (τ k) (insert (z, z') G) := by
  -- Let `a` be the small root nearest to `z = r + a`, and `a'` its partner.
  obtain ⟨a, root, nearest⟩ := exists_min_image _ (v <| z - ·)
    (finite_smallPolyRoots (g := τ k) (finite.image Prod.fst)) ⟨0, zero_mem_smallPolyRoots⟩
  obtain ⟨r, rfl⟩ : ∃ r, z = r + a := ⟨z - a, by simp⟩
  have power : 2 ^ τ (k + 10) ≤ N :=
    large.trans' (by small [(τ.mono (by omega : k + 10 ≤ _)).trans level])
  obtain ⟨a', obeys⟩ : ∃ a', ℬ.IsObeyedBy (τ (k + 5)) (insert (a, a') G) :=
    h.exists_insert_of_mem_smallPolyRoots power (by small)
  have a'_small : a' ∈ smallPolyRoots (τ (k + 5)) (Prod.snd '' (G ∪ V)) :=
    obeys.sameSmallRelations.mem_smallPolyRoots (.inl rfl)
      (forall_mem_image.2 fun q hq ↦ ⟨_, ⟨q, .inl hq, rfl⟩, .inr hq⟩) (by small)
  obtain rfl | r_ne := eq_or_ne r 0
  · exact ⟨a', by small, by simpa using obeys.mono (by small) le_rfl⟩
  -- Match the distance `r` by a number `ρ`: the pairs `(x r ^ j, x' ρ ^ j)` are admitted.
  obtain ⟨ρ, over_a', powers⟩ := obeys.exists_forall_admits_mul_zpow (finite.insert _) r_ne
  have ρ_small : ρ ∈ smallPolyRoots (τ (k + 39)) (Prod.snd '' (G ∪ V)) := by
    rw [insert_union, image_insert_eq] at over_a'
    exact mem_smallPolyRoots_insert_trans (over_a' (mem_insert ..)) (by small)
  -- Turn it by a root of unity `ζ` away from the roots of size `σ (s + 1) ≥ τ k`. This changes no
  -- absolute value.
  obtain ⟨finite_roots, count⟩ := ncard_le_of_subset_smallPolyRoots hσ (finite.image Prod.snd)
    (hσ _ _ ((ncard_image_le finite).trans few)) subset_rfl
  obtain ⟨ζ, ζ_small, unit, away⟩ : ∃ ζ ∈ smallPolyRoots (σ (s + 8)) ∅, v' ζ = 1 ∧
      ∀ y ∈ smallPolyRoots (σ (s + 1)) (Prod.snd '' G),
        v' ρ ≤ c' ^ σ (s + 8) * v' (ρ * ζ + a' - y) :=
    exists_forall_radius_le_pow_mul ℬ.add_le' finite_roots
      (by small) a' ρ
  replace level : τ k ≤ σ (s + 1) := (τ.mono le_self_add).trans level
  replace ζ_small : ζ ∈ smallPolyRoots N ∅ :=
    smallPolyRoots_mono (large.trans' (by small)) le_rfl ζ_small
  -- No small root is nearer to `r + a` than `a`, or much nearer to `ρ ζ + a'` than `a'`. So `r + a`
  -- and `ρ ζ + a'` are partners.
  have partners : ℬ.IsObeyedBy (τ k) (insert ((r, ρ * ζ) + (a, a')) G) :=
    isObeyedBy_insert_add (n := σ (s + 8)) (large.trans' (by small))
      (fun y hy ↦ by simpa using (nearest y hy).trans (le_pow_mul_of_map_add_le ℬ.add_le))
      (fun y hy ↦ by simpa [unit] using away y (smallPolyRoots_mono level le_rfl hy))
      (obeys.sameSmallRelations.mono (by small) le_rfl) fun x hx ne j hj ↦
      (powers x hx ne j hj).congr (by simp) (by simp [unit])
  exact ⟨ρ * ζ + a', by small, partners⟩

/-- **Partners for `n` numbers, one after the other.** Let `K` and `K'` be algebraically closed.
Let a finite set `G` of pairs `(y, y')`
respect equations and upper bounds of size `τ (17 n) ≤ σ (s + 1)` (`IsObeyedBy`), where `τ` is a
second scale. Let `σ` grow fast (`hσ`), `#G + n ≤ σ s` and `σ (s + 11) ≤ N`. Then some `H ⊇ G`
respects those of size `τ 0` and contains a pair `(z i, z')` for each of `n` given numbers `z i`.
Each `z'` is a root of a polynomial of size `τ (17 n + 60)` in the `y'`, the second entries of the
bounds and the roots of integer polynomials of size `N`. -/
theorem IsObeyedBy.exists_superset_forall_mem (z : κ → K) {I : Finset κ}
    (h : ℬ.IsObeyedBy (τ (17 * I.card)) G) (level : τ (17 * I.card) ≤ σ (s + 1))
    (finite : G.Finite) (few : G.ncard + I.card ≤ σ s) :
    ∃ H ⊇ G, ℬ.IsObeyedBy (τ 0) H ∧ ∀ i ∈ I,
      ∃ z' ∈ smallPolyRoots (τ (17 * I.card + 60)) (Prod.snd '' (G ∪ V) ∪ smallPolyRoots N ∅),
        (z i, z') ∈ H := by
  induction I using Finset.cons_induction generalizing G with
  | empty => exact ⟨G, le_rfl, h, by simp⟩
  | cons j I _ ih =>
    -- Find a partner `b` for the first number, then partners for the others.
    rw [Finset.card_cons] at h level few ⊢
    obtain ⟨b, b_small, first : ℬ.IsObeyedBy (τ (17 * I.card)) (insert (z j, b) G)⟩ :=
      h.exists_insert (k := 17 * I.card) hσ large level finite (by omega) (z j)
    obtain ⟨H, subset, obeys, partners⟩ := ih first ((τ.mono (by omega)).trans level)
      (finite.insert _) (by grind [ncard_insert_le])
    refine ⟨H, (subset_insert ..).trans subset, obeys,
      (Finset.forall_mem_cons ..).2 ⟨⟨b, by small, subset (mem_insert ..)⟩, fun i hi ↦ ?_⟩⟩
    -- The other partners are small over `b`, which is small itself.
    obtain ⟨z', root, mem⟩ := partners i hi
    rw [insert_union, image_insert_eq, insert_union] at root
    exact ⟨z', by small [mem_smallPolyRoots_insert_trans root b_small], mem⟩

end SlowScale

/-- **Extension of a correspondence that obeys bounds.** Let `K`, `K'` be algebraically closed, and
let `σ` grow like a tower of exponentials (`Absorbs id`). Let a finite set `G` of pairs `(y, y')`
obey the bounds at size `σ (t + 11)`: the `y` and the `y'` satisfy the same integer equations of
this degree and logarithmic height, and `|R(y)| ≤ |u|` implies `|R(y')| ≤ E |u'|` for rational
functions `R` of this size and products `(u, u')` of at most so many bounds. Take at most `σ t`
numbers `z` in `K`, and `s ≥ t + 10` with `#G + #z ≤ σ s`. Let a bound pay for `N = σ (s + 11)` uses
of the triangle inequality (`PartnerBounds`). Then there are `z'` in `K'`, roots of size
`σ (s + 21)` over the `y'` and the `u'`, such that `G` with the pairs `(z, z')` obeys the bounds at
size `σ t`. -/
theorem IsObeyedBy.exists_union_pairs {ℬ : PartnerBounds K K' Γ Γ' (σ (s + 11))}
    (h : ℬ.IsObeyedBy (σ (t + 11)) G) (hσ : σ.Absorbs id) (finite : G.Finite)
    (card : Fintype.card ι ≤ σ t) (le : t + 10 ≤ s) (few : G.ncard + Fintype.card ι ≤ σ s)
    (z : ι → K) : ∃ z', ℬ.IsObeyedBy (σ t) (G ∪ pairs z z') ∧
      range z' ⊆ smallPolyRoots (σ (s + 21)) (Prod.snd '' (G ∪ ℬ.bounds)) := by
  -- Add the numbers one by one on a slow scale `τ` that starts above `σ t`; each costs 17 terms of
  -- `τ`, and the size of the partners takes 60 terms more. As `σ` absorbs exponentials, there is
  -- room for the terms `τ 0, …, τ (n + 60)` below `σ (t + 11)`.
  let n := 17 * Fintype.card ι
  have length : n + 60 + 1 ≤ σ (t + 6) :=
    le_trans (by omega) (by small : 17 * (Fintype.card ι + 4) ≤ _)
  have room : 2 ^ (n + 60 + 1) ^ 2 ≤ σ.dim (t + 10) := by
    grw [length]
    small
  obtain ⟨τ, start, below⟩ :
      ∃ τ : GrowthScale, (∀ k, σ t ≤ τ k) ∧ ∀ k ≤ n + 60, τ k ≤ σ (t + 11) :=
    GrowthScale.exists_growthScale_le_size room
  have slow : τ n ≤ σ (t + 11) := below n le_self_add
  let T := Prod.snd '' (G ∪ ℬ.bounds) ∪ smallPolyRoots (σ (s + 11)) ∅
  obtain ⟨H, subset, obeys, partners⟩ : ∃ H ⊇ G, ℬ.IsObeyedBy (τ 0) H ∧
      ∀ i ∈ Finset.univ, ∃ z' ∈ smallPolyRoots (τ (n + 60)) T, (z i, z') ∈ H :=
    (h.mono slow le_rfl).exists_superset_forall_mem hσ le_rfl z
      (slow.trans (σ.mono (by omega))) finite few
  choose z' roots mem using fun i ↦ partners i (Finset.mem_univ i)
  -- Return to the scale `σ`, and absorb the small constants in `T` by transitivity.
  refine ⟨z', obeys.mono (start 0) (union_subset subset (range_subset_iff.2 mem)), ?_⟩
  rintro _ ⟨i, rfl⟩
  have root : z' i ∈ smallPolyRoots (σ (t + 11)) T :=
    smallPolyRoots_mono (below _ le_rfl) le_rfl (roots i)
  have constants : T ⊆ smallPolyRoots (σ (s + 11)) (Prod.snd '' (G ∪ ℬ.bounds)) := by small
  exact mem_smallPolyRoots_of_subset_smallPolyRoots hσ root constants

end PartnerBounds

end Size
