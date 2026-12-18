import Lib.Curve.Determined.Pair
import Lib.Curve.Pointed.Monic

/-!
# Places of a curve and of its copy

This file matches the places of two plane curves over algebraically closed fields `k` and `k'`. They
form a pair (`IsPlaneModelPair A s t ξ ξ'`): a curve and its copy, given by one polynomial in
pairs of constants `A` whose two sides satisfy the same integer equations of bounded size. Bounds
are counted in levels `s`, `t`, `u` of the growth scale `𝒮`; the results ask that `t` exceed `s`
and `u` by a fixed margin, at most `210`. Two functions correspond, and one is the copy of the
other, if they are the same fraction in the constants and the coordinates `ξ = (x, y)`
(`SameFunction`).

Places `P` and `P'` of the two curves are matched if they are the only poles of two corresponding
functions (`IsPointedPair`). Any `𝒮 (s + 4)` places have matches after an enlargement of `A` that
depends on them (`IsPlaneModelPair.exists_superset_isPointedPair`). At matched places corresponding
functions have the same orders (`IsPointedPair.valuation_eq`), and so have the differentials `dx` if
both characteristics are zero or exceed the degree of `x` (`IsPointedPair.ordForm_eq`). All this
rests on one fact: `f` has as many poles at the poles of `g` as its copy has at those of the copy of
`g` (`IsPlaneModelPair.deg_filter_poles_copy_eq`). For this number is
`deg f + deg (g ^ N) - deg (g ^ N + f)` if `N > deg f`, and degrees pass to the copy. So matched
places have the same Weierstrass semigroup (`IsPointedPair.poleOrders_eq`), and the curves have the
same genus, the number of gaps (`IsPlaneModelPair.genus_eq`). The results serve to transfer
Weierstrass forms and, by way of `IsPlaneModelPair.exists_place_valuation_eq`, branch values and
regular forms (`Lib.Curve.Determined.Forms`).

Reference: cf. Grothendieck, EGA IV, 1966, §9; cf. van den Dries, Schmidt, Bounds in the theory of
polynomial rings over fields. A nonstandard approach, 1984.
-/

open IntermediateField Module MvPolynomial Set Size

namespace Curve

variable {k K k' K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K']
  {s t u : ℕ} {A A' : Set (k × k')} {ξ : K × K} {ξ' : K' × K'}
  {f g : K} {f' g' : K'} {P : Place k K} {P' : Place k' K'} {ι : Type*}

/-- A curve and its copy (`IsPlaneModelPair`) with base points `P` and `P'`. These are tied by one
quotient of integer polynomials, of degree and logarithmic height at most `𝒮 s`, in the constants
and coordinates: it has its only pole at `P` on the first curve and at `P'` on the second. This
imitates a place and its image under an isomorphism of curves. The model case is an elliptic curve
and its conjugate under an isomorphism `k ≃ k'`, with their points at infinity, the only poles of
`x`. -/
structure IsPointedPair (A : Set (k × k')) (s t : ℕ) (ξ : K × K) (ξ' : K' × K')
    (P : Place k K) (P' : Place k' K') : Prop extends IsPlaneModelPair A s t ξ ξ' where
  /-- Two functions that correspond at level `s` have their only poles at `P` and at `P'`. -/
  exists_only_poles : ∃ p p', SameFunction A ξ ξ' s p p' ∧
    (∀ Q : Place k K, 1 < Q.1 p ↔ Q = P) ∧ ∀ Q' : Place k' K', 1 < Q'.1 p' ↔ Q' = P'

namespace IsPointedPair

variable (h : IsPointedPair A s t ξ ξ' P P')
include h

theorem symm : IsPointedPair (Prod.swap ⁻¹' A) s t ξ' ξ P' P :=
  have ⟨p, p', hp, only⟩ := h.exists_only_poles
  ⟨h.toIsPlaneModelPair.swap, p', p, hp.symm, only.symm⟩

/-- The base points stay when pairs of constants are added. -/
theorem mono {s' t' : ℕ} (subset : A ⊆ A') (pair : IsPlaneModelPair A' s' t' ξ ξ')
    (le : s ≤ s' := by omega) : IsPointedPair A' s' t' ξ ξ' P P' :=
  have ⟨p, p', hp, only⟩ := h.exists_only_poles
  ⟨pair, p, p', hp.enlarge subset, only⟩

end IsPointedPair

variable [IsFunctionField k K]

/-- **Common poles from degrees.** If `N` exceeds the degree of `f`, then the part of the divisor of
poles of `f` at the poles of `g` has the degree `deg f + deg (g ^ N) - deg (g ^ N + f)`. -/
theorem deg_filter_poles {N : ℕ} (lt : finrank k⟮f⟯ K < N) :
    Divisor.deg ((poles k f).filter (1 < ·.1 g)) =
      finrank k⟮f⟯ K + finrank k⟮g ^ N⟯ K - finrank k⟮g ^ N + f⟯ K := by
  -- The sum `g ^ N + f` has the poles of `g ^ N`, and those of `f` where `g` is regular.
  suffices (poles k f).filter (1 < ·.1 g) + poles k (g ^ N + f) = poles k f + poles k (g ^ N) by
    simpa [deg_poles_eq_finrank, eq_sub_iff_add_eq] using congr(Divisor.deg $this)
  -- Compare at a place `Q`, where the pole of a function `a` has the size `max (Q.1 a) 1`.
  ext Q
  refine WithZero.exp_injective ?_
  obtain pole | regular := lt_or_ge 1 (Q.1 g)
  · -- At a pole of `g` the power `g ^ N` has the higher pole, of order at least `N > deg f`.
    have higher := calc
      Q.1 f ≤ .exp (poles k f Q) := mem_sections_poles f Q
      _ < .exp N := WithZero.exp_lt_exp.2 (by grind [poles_apply, Q.abs_ord_le_finrank f])
      _ ≤ .exp (-Q.ord (g ^ N)) := by
        simpa using by nlinarith [Q.one_lt_valuation_iff.1 pole]
      _ = Q.1 (g ^ N) :=
        (Q.valuation_eq_exp_neg_ord (pow_ne_zero N (Q.1.pos_iff.1 pole.pos))).symm
    have sum : Q.1 (g ^ N + f) = Q.1 (g ^ N) := Q.1.map_add_eq_of_lt_left higher
    simp [pole, exp_poles, sum]
  · -- Elsewhere `g ^ N` is regular, so it does not change the pole of `f`.
    have power : Q.1 (g ^ N) ≤ 1 := pow_mem (S := Q.ring) regular N
    have sum : max (Q.1 (g ^ N + f)) 1 = max (Q.1 f) 1 := by
      obtain pole | finite := lt_or_ge 1 (Q.1 f)
      · rw [Q.1.map_add_eq_of_lt_right (power.trans_lt pole)]
      · rw [max_eq_right finite, max_eq_right (Q.1.map_add_le power finite)]
    simp [regular, exp_poles, power, sum, -map_pow]

/-- Each pole of `f` is one of `g` if and only if the poles of `f` at those of `g` make up its
degree. -/
theorem poles_subset_iff : (∀ Q : Place k K, 1 < Q.1 f → 1 < Q.1 g) ↔
    Divisor.deg ((poles k f).filter (1 < ·.1 g)) = finrank k⟮f⟯ K := by
  have le : (poles k f).filter (1 < ·.1 g) ≤ poles k f := fun Q ↦ by
    grind [Finsupp.filter_apply, poles_apply]
  calc _ ↔ (poles k f).filter (1 < ·.1 g) = poles k f := by
        simp [Finsupp.filter_eq_self_iff, poles_apply, Place.one_lt_valuation_iff]
    _ ↔ _ := by
        rw [← deg_poles_eq_finrank]
        exact ⟨congrArg _, fun eq ↦ Divisor.eq_of_le_of_deg_le le eq.ge⟩

variable [IsAlgClosed k] [IsAlgClosed k']

namespace IsPlaneModelPair

variable (h : IsPlaneModelPair A s t ξ ξ')
include h

omit [IsAlgClosed k'] in
/-- Each place `P` of the first curve is the only pole of a function of degree at most
`𝒮 (s + 4)`. -/
theorem exists_only_pole (P : Place k K) :
    ∃ f : K, (∀ Q : Place k K, 1 < Q.1 f ↔ Q = P) ∧ finrank k⟮f⟯ K ≤ 𝒮 (s + 4) := by
  -- Take a pole of order `2 g + 1`. The genus `g` is bounded by the degree of the plane equation.
  obtain ⟨f, regular, pole⟩ := Place.mem_poleOrders_of_le P.deg_eq_one (Nat.le_succ _)
  have at_P : 1 < P.1 f := pole ▸ WithZero.exp_lt_exp.2 (show 0 < _ by omega)
  refine ⟨f, fun Q ↦ by grind [regular Q, not_lt], ?_⟩
  grw [P.finrank_adjoin_eq P.deg_eq_one regular pole, Nat.succ_eq_add_one, h.genus_le]
  small

variable [IsFunctionField k' K']

omit [IsAlgClosed k'] in
/-- **Common poles pass to the copy.** Take two plane curves with one equation, in two families of
constants that satisfy the same integer equations of degree and logarithmic height at most `𝒮 t`;
the second curve is called the copy. Let `f`, `g` on the curve and `f'`, `g'` on the copy be the
same quotients of integer polynomials in the constants and coordinates, with the bound `𝒮 u`. Then
`f'` has as many poles at the poles of `g'` as `f` has at those of `g`, counted with their orders.
The gap `90` between `u` and `t` lets the degree of `g ^ N + f` pass to the copy. -/
theorem deg_filter_poles_copy_eq (hf : SameFunction A ξ ξ' u f f') (hg : SameFunction A ξ ξ' u g g')
    (le : s ≤ u ∧ u + 90 ≤ t := by omega) :
    Divisor.deg ((poles k' f').filter (1 < ·.1 g')) =
      Divisor.deg ((poles k f).filter (1 < ·.1 g)) := by
  -- Both numbers are given by the degrees of three functions that correspond.
  let N := 𝒮 (u + 13)
  have lt : finrank k⟮f⟯ K < N :=
    (h.finrank_le_of_sameFraction hf).trans_lt (𝒮.strictMono (by omega))
  have power : SameFunction A ξ ξ' (u + 19) (g ^ N) (g' ^ N) := by corresponds
  have sum : SameFunction A ξ ξ' (u + 20) (g ^ N + f) (g' ^ N + f') := by corresponds
  have degree := h.finrank_eq_of_sameFunction hf
  rw [deg_filter_poles lt, deg_filter_poles (degree.trans_lt lt), degree,
    h.finrank_eq_of_sameFunction power, h.finrank_eq_of_sameFunction sum]

omit [IsAlgClosed k'] in
/-- Each pole of `f` is one of `g` if and only if the same holds for their copies. -/
theorem poles_subset_iff_copy (hf : SameFunction A ξ ξ' u f f') (hg : SameFunction A ξ ξ' u g g')
    (le : s ≤ u ∧ u + 90 ≤ t := by omega) :
    (∀ Q : Place k K, 1 < Q.1 f → 1 < Q.1 g) ↔ ∀ Q' : Place k' K', 1 < Q'.1 f' → 1 < Q'.1 g' := by
  rw [poles_subset_iff, poles_subset_iff, h.deg_filter_poles_copy_eq hf hg,
    h.finrank_eq_of_sameFunction hf]

omit [IsAlgClosed k'] in
/-- If a function has a pole, so has its copy. -/
theorem exists_pole (hf : SameFunction A ξ ξ' u f f') (pole : 1 < P.1 f)
    (le : s ≤ u ∧ u + 90 ≤ t := by omega) : ∃ P' : Place k' K', 1 < P'.1 f' := by
  -- The poles of `f` are not among those of `1`.
  simpa using (h.poles_subset_iff_copy hf .one).not.1 fun subset ↦ by simpa using subset P pole

/-- **The only pole of a function has a match.** Let `f` and `f'` on the two curves of a pair be the
same quotient of integer polynomials, of degree and logarithmic height at most `𝒮 s`, in the
constants and coordinates. If `P` is the only pole of `f`, then some place `P'` of the second curve
makes `P`, `P'` the base points of a pointed pair (`IsPointedPair`) at the same levels. The margin
`130` leaves room to carry a function from the second curve to the first and to compare poles. -/
theorem exists_isPointedPair (hf : SameFunction A ξ ξ' s f f')
    (only : ∀ Q : Place k K, 1 < Q.1 f ↔ Q = P) (le : s + 130 ≤ t := by omega) :
    ∃ P', IsPointedPair A s t ξ ξ' P P' := by
  -- Let `P'` be a pole of `f'`; it will be the only one. Copy back a function `p'` whose only pole
  -- is `P'`.
  obtain ⟨P', pole'⟩ := h.exists_pole hf ((only P).2 rfl)
  obtain ⟨p', only', deg⟩ := h.swap.exists_only_pole P'
  obtain ⟨B, subset, back, p, hp⟩ := h.swap.exists_superset_sameFunction deg
  have hf' := hf.symm.enlarge (t := s + 24) subset
  -- The poles of `p'` are among those of `f'`. So the copy `p` has a pole, which can only be `P`.
  have at_P : 1 < P.1 p := by
    obtain ⟨Q, pole⟩ := back.exists_pole hp ((only' P').2 rfl)
    have pole_f : 1 < Q.1 f :=
      (back.poles_subset_iff_copy hp hf').1 (by simpa [only']) Q pole
    rwa [← (only Q).1 pole_f]
  -- So the poles of `f` are among those of `p`, and the poles of `f'` among those of `p'`.
  have poles_subset : ∀ Q' : Place k' K', 1 < Q'.1 f' → 1 < Q'.1 p' :=
    (back.poles_subset_iff_copy hf' hp).2 (by simpa [only])
  exact ⟨P', h, f, f', hf, only,
    fun Q' ↦ ⟨fun pole ↦ (only' Q').1 (poles_subset Q' pole), fun eq ↦ eq ▸ pole'⟩⟩

/-- **Places have counterparts.** Let `s + 170 ≤ t`. Then at most `𝒮 (s + 4)` places `Q i` of the
first curve are base points, at the level `s + 24`, once `A` is enlarged to a set `B`. The two sides
of `B` satisfy the same equations of size `𝒮 (t - 11)`. -/
theorem exists_superset_isPointedPair [Fintype ι] (card : Fintype.card ι ≤ 𝒮 (s + 4))
    (Q : ι → Place k K) (le : s + 170 ≤ t := by omega) :
    ∃ B ⊇ A, ∃ Q' : ι → Place k' K', ∀ i, IsPointedPair B (s + 24) (t - 11) ξ ξ' (Q i) (Q' i) := by
  -- Copy functions whose only poles are the `Q i`.
  choose f only deg using fun i ↦ h.exists_only_pole (Q i)
  obtain ⟨B, subset, enlarged, f', hf⟩ :=
    h.exists_superset_sameFraction_of_finrank_le card deg
  replace enlarged := enlarged.mono (s' := s + 24) subset_rfl enlarged.1 le_self_add
  exact ⟨B, subset, Classical.skolem.1 fun i ↦ enlarged.exists_isPointedPair (hf i) (only i)⟩

end IsPlaneModelPair

/-! ### Orders at the base points -/

namespace IsPointedPair

variable [IsFunctionField k' K'] (h : IsPointedPair A s t ξ ξ' P P')
include h

omit [IsAlgClosed k'] in
/-- If `f` and `f'` correspond, then `f` is regular off `P` if and only if `f'` is regular off
`P'`. -/
theorem mem_affineRing_iff (hf : SameFunction A ξ ξ' u f f')
    (le : s ≤ u ∧ u + 90 ≤ t := by omega) : f ∈ P.affineRing ↔ f' ∈ P'.affineRing := by
  obtain ⟨p, p', hp, only, only'⟩ := h.exists_only_poles
  simpa [Place.affineRing, only, only', ← not_lt, not_imp_not] using
    h.poles_subset_iff_copy hf (hp.of_le le.1)

/-- **Corresponding functions have the same order at the base points**, if they correspond at a
level `u` with `max s u + 90 ≤ t`. -/
theorem ord_eq (hf : SameFunction A ξ ξ' u f f') (le : max s u + 90 ≤ t := by omega) :
    P'.ord f' = P.ord f := by
  -- Count the poles at those of `p` and `p'`, which are `P` and `P'`. Do so for `f` and `1 / f`.
  obtain ⟨p, p', hp, only, only'⟩ := h.exists_only_poles
  have pole {f f'} (hf : SameFunction A ξ ξ' u f f') : max (-P'.ord f') 0 = max (-P.ord f) 0 := by
    simpa [Divisor.deg_filter, only, only', poles_apply] using
      h.deg_filter_poles_copy_eq (hf.of_le le_sup_right) (hp.of_le le_sup_left)
  grind [pole hf, pole hf.inv, Valuation.ord_inv]

/-- Corresponding functions have the same valuation at the base points. -/
theorem valuation_eq (hf : SameFunction A ξ ξ' u f f') (le : max s u + 90 ≤ t := by omega) :
    P'.1 f' = P.1 f := by
  have zero : f = 0 ↔ f' = 0 := h.eq_zero_iff (hf.of_le (le_max_right s u))
  obtain rfl | ne := eq_or_ne f 0
  · simp [zero.1 rfl]
  · rw [P.valuation_eq_exp_neg_ord ne, P'.valuation_eq_exp_neg_ord (zero.not.1 ne), h.ord_eq hf]

/-- **The differentials `dx` have the same order at the base points.** Take two plane curves with
one equation of size `𝒮 s` (degree and logarithmic height), in constants that satisfy the same
integer equations of size `𝒮 t`. Let `P` and `P'` be the only poles of one rational expression on
the two curves (`IsPointedPair`), and let both characteristics be zero or exceed the degree of `x`.
Then the order of `dx'` at `P'` is that of `dx` at `P`, where `x = ξ.1` and `x' = ξ'.1`. The margin
`151` is not sharp; it leaves room to add the value of `x` at `P` to the constants. -/
theorem ordForm_eq [IsTame k ξ.1] [IsTame k' ξ'.1] (le : s + 151 ≤ t := by omega) :
    P'.ordForm (diff k' ξ'.1) = P.ordForm (diff k ξ.1) := by
  -- The value `c` of `x` at `P` has a partner `c'`. Then `x - c` and `x' - c'` have the same order
  -- `e ≠ 0`, and both forms have the order `e - 1`.
  let c := P.value ξ.1
  obtain ⟨c', pair⟩ := h.exists_union_pairs (ι := Fin 1) (𝒮.one_le s) ![c]
  have hc : SameFraction 𝒮 (A ∪ pairs ![c] c') s c (c' 0) := .of_mem (.inr ⟨0, rfl⟩)
  have same : P'.ord (ξ'.1 - algebraMap k' K' (c' 0)) = P.ord (ξ.1 - algebraMap k K c) :=
    (h.mono subset_union_left pair).ord_eq (sameFunction_fst.sub hc.algebraMap)
  have ne : P.ord (ξ.1 - algebraMap k K c) ≠ 0 := P.ord_sub_value_ne_zero h.transcendental.1
  rw [P.ordForm_diff_of_tame ne, P'.ordForm_diff_of_tame (same.trans_ne ne), same]

/-- Let the functions `f`, `f'` and the constants `c`, `c'` correspond at level `u`. Then `f` has
the value `c` at `P` if and only if `f'` has the value `c'` at `P'`. -/
theorem mem_fibre_iff (hf : SameFunction A ξ ξ' u f f') {c : k} {c' : k'}
    (hc : SameFraction 𝒮 A u c c') (le : max s u + 140 ≤ t := by omega) :
    P ∈ fibre k f c ↔ P' ∈ fibre k' f' c' := by
  rw [mem_fibre, mem_fibre, h.valuation_eq (hf.sub hc.algebraMap)]

/-- Let `Q` and `Q'` be base points too. Then `Q = P` if and only if `Q' = P'`. -/
theorem eq_iff_eq {Q Q'} (hQ : IsPointedPair A s t ξ ξ' Q Q') (le : s + 90 ≤ t := by omega) :
    Q = P ↔ Q' = P' := by
  obtain ⟨p, p', hp, only, only'⟩ := h.exists_only_poles
  rw [← only, ← only', hQ.valuation_eq hp]

/-! ### The Weierstrass semigroup and the genus -/

/-- Let `f = π ^ (-l) + ⋯` at `P`, with no other pole and `l ≤ 𝒮 u`. If `f` and `π` correspond to
`f'` and `π'`, then `f' = π' ^ (-l) + ⋯` at `P'`, with no other pole. -/
theorem isMonic {π : K} {π' : K'} {l : ℕ} (monic : P.IsMonic π l f) (l_le : l ≤ 𝒮 u)
    (hf : SameFunction A ξ ξ' u f f') (hπ : SameFunction A ξ ξ' u π π')
    (le : s ≤ u ∧ u + 150 ≤ t := by omega) : P'.IsMonic π' l f' :=
  ⟨(h.ord_eq hπ).trans monic.ord_eq, (h.mem_affineRing_iff hf).1 monic.regular,
    (h.mem_fibre_iff (u := u + 3) (by corresponds) .one).1 monic.leading⟩

/-- **The Weierstrass semigroup passes to the second curve.** Let `P` and `P'` be base points of two
plane curves with one equation of size `𝒮 s`, in constants that satisfy the same integer equations
of size `𝒮 t`. If `s + 170 ≤ t`, each order of a function with its only pole at `P` is the order of
one with its only pole at `P'`. The margin `170` carries over a function of degree below twice the
genus; it is not sharp. -/
theorem poleOrders_subset (le : s + 170 ≤ t := by omega) : P.poleOrders ⊆ P'.poleOrders := by
  -- From twice the genus on there are no gaps. Below, the function has small degree, so it has a
  -- copy.
  rintro l ⟨f, regular, pole⟩
  obtain large | small := le_or_gt (2 * genus k' K') l
  · exact Place.mem_poleOrders_of_le P'.deg_eq_one large
  have degree : finrank k⟮f⟯ K ≤ 𝒮 (s + 4) := by
    grw [P.finrank_adjoin_eq P.deg_eq_one regular pole, small, h.swap.genus_le]
    small
  obtain ⟨B, subset, pair, f', hf⟩ := h.exists_superset_sameFunction degree
  have enlarged : IsPointedPair B s (t - 11) ξ ξ' P P' := h.mono subset pair
  exact ⟨f', (enlarged.mem_affineRing_iff hf).1 regular, (enlarged.valuation_eq hf).trans pole⟩

/-- The base points of a curve and of its copy have the same Weierstrass semigroup. -/
theorem poleOrders_eq (le : s + 170 ≤ t := by omega) : P'.poleOrders = P.poleOrders :=
  h.symm.poleOrders_subset.antisymm h.poleOrders_subset

end IsPointedPair

/-- **Each place of the copy has a counterpart.** Let both characteristics be zero or exceed the
degree of `x`, and let `s ≤ u ≤ t - 200`. For each place `P'` of the second curve there is a place
`P` of the first such that `dx` has the same order at both, and functions that correspond at level
`u` have the same valuation. -/
theorem IsPlaneModelPair.exists_place_valuation_eq [IsFunctionField k' K'] [IsTame k ξ.1]
    [IsTame k' ξ'.1] (h : IsPlaneModelPair A s t ξ ξ') (u : ℕ) (P' : Place k' K')
    (le : s ≤ u ∧ u + 200 ≤ t := by omega) :
    ∃ P : Place k K, P.ordForm (diff k ξ.1) = P'.ordForm (diff k' ξ'.1) ∧
      ∀ {f f'}, SameFunction A ξ ξ' u f f' → P.1 f = P'.1 f' := by
  -- Take a base point `P` that is matched with `P'` over a larger set of pairs `B`.
  obtain ⟨B, subset, P, matched⟩ :=
    h.swap.exists_superset_isPointedPair (ι := Unit) (𝒮.one_le _) fun _ ↦ P'
  exact ⟨P (), (matched ()).ordForm_eq,
    fun hf ↦ (matched ()).valuation_eq (hf.symm.enlarge subset le_rfl)⟩

/-- **A copy has the same genus.** Let two plane curves have one equation of size `𝒮 s`, in
constants that satisfy the same integer equations of the far larger size `𝒮 t`, `t ≥ s + 210`. Then
they have the same genus. -/
theorem IsPlaneModelPair.genus_eq [IsFunctionField k' K'] (h : IsPlaneModelPair A s t ξ ξ')
    (le : s + 210 ≤ t := by omega) : genus k' K' = genus k K := by
  -- The genus is the number of gaps at any place, and matched places have the same gaps.
  obtain ⟨P⟩ : Nonempty (Place k K) := inferInstance
  obtain ⟨B, -, P', matched⟩ := h.exists_superset_isPointedPair (ι := Unit) (𝒮.one_le _) fun _ ↦ P
  rw [← Nat.cast_inj (R := ℕ∞), ← P.encard_compl_poleOrders P.deg_eq_one,
    ← (P' ()).encard_compl_poleOrders (Place.deg_eq_one _), (matched ()).poleOrders_eq]

end Curve
