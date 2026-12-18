import Lib.Combinatorics.CardBound
import Lib.Elimination.Tactic

/-!
# Perron's algorithm

This file finds a basis of positive vectors of the lattice `ℤ^J` in which given vectors have all
their coordinates of one sign, with a bound for the basis. Here "positive" means membership in a set
`N` that contains `a` or `-a` for every vector `a`. Such a basis is a *Perron basis*
(`IsPerronBasis`). Let `σ` be a sequence of bounds (a scale, `GrowthScale`) whose steps outgrow
towers of twos. In rank at most `σ s`, the vectors with entries at most `σ s` in absolute value have
a Perron basis that is bounded by a later term of `σ`, a fixed number of steps on
(`exists_isPerronBasis`).

If a vector has coordinates of both signs, take the two basis vectors at its largest and its
smallest coordinate, and subtract one from the other so that the basis stays positive. One of the
two coordinates becomes their sum, which lies strictly between them, and vectors whose coordinates
had one sign stay so. The coordinate never returns to its old value, which bounds the number of
steps. In `Lib.Resolution.Toric` the positive vectors are the exponents of the monomials in a
valuation ring.

Reference: Knaf–Kuhlmann, Abhyankar places admit local uniformization in any characteristic, 2005,
Lemma 4.2, which cites Elliott, On totally ordered groups, Theorem 2.2; Zariski 1940, Section B.
-/

open Module Function

variable {J : Type} {N W : Set (J → ℤ)} {g : ℕ} {e : Basis J ℤ (J → ℤ)}

variable (N W g e) in
/-- The basis `e` of `ℤ^J` is a Perron basis for `W` with the bound `g`: it consists of positive
vectors (members of `N`), it and its dual are bounded by `g`, and each member of `W` lies in the
cone that it spans or in the opposite cone. -/
structure IsPerronBasis : Prop where
  /-- The basis vectors are positive. -/
  mem (l) : e l ∈ N
  /-- Their entries are at most `g` in absolute value. -/
  abs_le (l j) : |e l j| ≤ g
  /-- The bound for the dual basis: entries at most `b` give coordinates at most `g * b`. -/
  abs_repr_le {a : J → ℤ} {b : ℕ} : (∀ j, |a j| ≤ b) → ∀ l, |e.repr a l| ≤ g * b
  /-- The coordinates of a member of `W` are all nonnegative or all nonpositive. -/
  sign : ∀ w ∈ W, (∀ l, 0 ≤ e.repr w l) ∨ ∀ l, e.repr w l ≤ 0

namespace IsPerronBasis

variable (h : IsPerronBasis N W g e)
include h

theorem mono {g' : ℕ} (le : g ≤ g') : IsPerronBasis N W g' e :=
  { h with
    abs_le l j := by grw [h.abs_le, le]
    abs_repr_le ha l := by grw [h.abs_repr_le ha, le] }

variable (total : ∀ a, a ∈ N ∨ -a ∈ N)
include total

/-- **One step of Perron's algorithm.** One of the vectors `e i - e j` and `e j - e i` is positive;
put it in the place of its first term. This gives a Perron basis with the bound `2 g`. One of the
coordinates `i` and `j` of each vector becomes the sum of both, and the others are unchanged. -/
theorem exists_repr_eq_add [DecidableEq J] {i j : J} (ne : i ≠ j) :
    ∃ t, (t = i ∨ t = j) ∧ ∃ e', IsPerronBasis N W (2 * g) e' ∧
      ∀ a l, e'.repr a l = if l = t then e.repr a i + e.repr a j else e.repr a l := by
  wlog larger : e i - e j ∈ N generalizing i j
  · simpa only [or_comm, add_comm (e.repr _ j)] using
      this ne.symm (by simpa [larger] using total (e i - e j))
  -- Put `e i - e j` in the place of `e i`.
  let e' := e.map (LinearEquiv.transvection (f := e.coord i) (v := -e j) (by simp [ne]))
  have vector (l) : e' l = if l = i then e i - e j else e l := by
    simp [e', LinearEquiv.transvection, LinearMap.transvection, Finsupp.single_apply]
    grind
  have coordinate (a l) : e'.repr a l = if l = j then e.repr a i + e.repr a j else e.repr a l := by
    simp [e', LinearEquiv.transvection, LinearMap.transvection, Finsupp.single_apply, -zsmul_eq_mul]
    grind
  exact ⟨j, .inr rfl, e',
    { mem l := by grind [h.mem]
      abs_le l t := by
        rw [vector, ite_apply, Pi.sub_apply]
        grind [h.abs_le l t, h.abs_le j t]
      abs_repr_le ha l := by grind [h.abs_repr_le ha l, h.abs_repr_le ha i]
      sign w hw := by grind [h.sign w hw] }, coordinate⟩

/-- **Perron's algorithm for one vector.** Take a Perron basis for `W` with the bound `g`, and a
vector `w`. Let `S` hold all pairs `(l, c)` where `c` is the `l`-th coordinate of `w` or lies
strictly between two coordinates: these are the values that the coordinate can take in the course of
the algorithm. Then `W` together with `w` has a Perron basis with the bound `2 ^ #S * g`. -/
theorem exists_insert [Finite J] {w : J → ℤ} {S : Finset (J × ℤ)}
    (values : ∀ l c, (c = e.repr w l ∨ ∃ i j, e.repr w j < c ∧ c < e.repr w i) → (l, c) ∈ S) :
    ∃ e', IsPerronBasis N (insert w W) (2 ^ S.card * g) e' := by
  -- Each step replaces the largest or the smallest coordinate by their sum. That coordinate never
  -- returns to its old value, so `S` loses a pair.
  classical
  induction S using Finset.eraseInduction generalizing g e with | _ S ih
  set x := e.repr w
  by_cases! mixed : (∀ l, 0 ≤ x l) ∨ ∀ l, x l ≤ 0
  · exact ⟨e, .mono { h with sign := Set.forall_mem_insert.2 ⟨mixed, h.sign⟩ }
      (Nat.le_mul_of_pos_left g (by positivity))⟩
  obtain ⟨⟨l, neg⟩, l', pos⟩ := mixed
  have : Nonempty J := ⟨l⟩
  obtain ⟨i, largest⟩ := Finite.exists_max x
  obtain ⟨j, smallest⟩ := Finite.exists_min x
  have between : x j < x i + x j ∧ x i + x j < x i := by grind [smallest l, largest l']
  obtain ⟨t, ht, e', he', new⟩ := h.exists_repr_eq_add total (i := i) (j := j) (by grind)
  have old : (t, x t) ∈ S := values t _ (.inl rfl)
  rw [← Finset.card_erase_add_one old, pow_succ, mul_assoc]
  refine ih _ old he' ?_
  -- The numbers strictly between the old extremes remain. They include the new coordinate and all
  -- numbers between two of the new coordinates.
  have inside (l c) (hc : x j < c ∧ c < x i) : (l, c) ∈ S.erase (t, x t) := by
    grind [values l c (.inr ⟨i, j, hc⟩)]
  rintro l c (rfl | ⟨a, b, hc⟩)
  · grind [values l (x l), inside t _ between]
  · exact inside l c (by grind [largest a, smallest b])

end IsPerronBasis

variable [Fintype J] (total : ∀ a, a ∈ N ∨ -a ∈ N)
include total

/-- In a lattice of rank at most `b`, a finite set `W` of vectors with entries at most `b` in
absolute value has a Perron basis with the bound `τ (b + 20 #W)`, for a scale `τ` that absorbs
exponentials (`hτ`). Twenty steps are ample for the treatment of one vector. -/
theorem exists_isPerronBasis_finset {τ : GrowthScale} (hτ : τ.Absorbs id) {b : ℕ}
    (card : Fintype.card J ≤ b) (W : Finset (J → ℤ)) (bound : ∀ w ∈ W, ∀ j, |w j| ≤ b) :
    ∃ e, IsPerronBasis N W (τ (b + 20 * W.card)) e := by
  -- Start from the unit vectors with suitable signs, and treat the members of `W` one by one.
  classical
  induction W using Finset.induction with
  | empty =>
    have sign (l : J) : ∃ ε : ℤˣ, ε • Pi.single l 1 ∈ N :=
      (total (Pi.single l 1)).elim (fun h ↦ ⟨1, by simpa⟩) fun h ↦ ⟨-1, by simpa⟩
    choose ε mem using sign
    have abs_ε (l) : |(ε l : ℤ)| = 1 := Int.isUnit_iff_abs_eq.1 (ε l).isUnit
    refine ⟨(Pi.basisFun ℤ J).unitsSMul ε, .mono ?_ (τ.one_le _)⟩
    exact
      { mem := by simpa [Basis.unitsSMul_apply]
        abs_le l j := by
          by_cases same : j = l <;> simp [Basis.unitsSMul_apply, Units.smul_def, same, abs_ε]
        abs_repr_le ha l := by simpa [Units.smul_def, abs_mul, abs_ε] using ha l
        sign := by simp }
  | insert w W notMem ih =>
    rw [Finset.forall_mem_insert] at bound
    obtain ⟨e, he⟩ := ih bound.2
    set g := τ (b + 20 * W.card)
    -- The coordinates of `w` are at most `g b` in absolute value, and so is each number between
    -- them.
    have bounds (l) : |e.repr w l| ≤ g * b := he.abs_repr_le bound.1 l
    let S : Finset (J × ℤ) := .univ ×ˢ .Icc (-(g * b)) (g * b)
    obtain ⟨e', he'⟩ : ∃ e', IsPerronBasis N (insert w W) (2 ^ S.card * g) e' :=
      he.exists_insert total (by grind)
    -- The new bound comes from `g`, `b` and `#J` by a few sums and products and one power. Twenty
    -- levels of the scale are ample for these.
    have S_card : S.card = Fintype.card J * (g * b + 1 + g * b) := by
      simp [S, -mul_eq_mul_left_iff]
      norm_cast
    have size : 2 ^ S.card * g ≤ τ (b + 20 * W.card + 20) := by
      rw [S_card]
      unfold g
      small
    rw [Finset.card_insert_of_notMem notMem, Finset.coe_insert]
    exact ⟨e', he'.mono size⟩

/-- **Perron's algorithm.** Let each step of the scale `σ` outgrow a tower of twos. In a lattice of
rank at most `σ s`, a set `W` of vectors with entries at most `σ s` in absolute value has a Perron
basis with the bound `σ (s + 32)`. The number `32` is a generous allowance for counting these
vectors and for a tower whose height is linear in their number. -/
theorem exists_isPerronBasis {σ : GrowthScale} {s : ℕ} (hσ : σ.Absorbs (ack 4))
    (card : Fintype.card J ≤ σ s) (bound : ∀ w ∈ W, ∀ j, |w j| ≤ σ s) :
    ∃ e, IsPerronBasis N W (σ (s + 32)) e := by
  -- The cardinality of `W` is at most a power of small numbers, so the number of levels of a slower
  -- scale `τ` that serves for `W` is small, and costs two more steps of `σ`.
  obtain ⟨W, rfl, W_card⟩ := (Set.injOn_id W).exists_finset_card_le_of_abs_le bound
  have levels : σ s + 20 * W.card ≤ σ (s + 30) := by
    grw [W_card]
    small [hσ.id_of_ack]
  obtain ⟨τ, hτ, τ_le⟩ := hσ.exists_absorbs_id
  obtain ⟨e, he⟩ := exists_isPerronBasis_finset total hτ card W bound
  exact ⟨e, he.mono (τ_le levels)⟩
