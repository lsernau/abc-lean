import Lib.Curve.Determined.Place
import Lib.Curve.Weierstrass.Good
import Lib.Elimination.Specialization.SmallPartner

/-!
# Transferring Weierstrass forms to another field of constants

This file shows that whether given numbers are the coefficients of the Weierstrass equations, in
normal form, of a curve depends only on the integer polynomial equations of bounded size that they
satisfy.

A pointed curve has a base point (the centre), with a uniformiser `t`, and `n` other points (the
marks). A Weierstrass form is a list of functions `f l = t ^ (-l) + ⋯` with no other pole. Its
coordinates are the coefficients of the equations between the `f l` and their values at the marks;
in a normal form enough of them vanish to fix the functions in characteristic zero, as in
`y² = x³ + a x + b`. Size means degree and logarithmic height. It is bounded by terms `𝒮 s` of a
fast growing sequence (`Size.𝒮`).

Let `k`, `k'` be algebraically closed, and let the two sides of a finite set `A ⊆ k × k'` satisfy
the same integer equations up to a large size. Replacing first entries by second entries in a
Weierstrass equation of a curve over `k` gives a curve over `k'`, its copy. Functions on the two
correspond if one rational expression gives both. The centre and each mark have a place on the copy
where functions that correspond at a bounded size have the same order (`IsPointedPair`).
So if `A` contains the coordinates of a normal form and of a second form for the same `t`, their
partners are the coordinates of two such forms of the copy (`Pointed.IsNormalForm.exists_copy`). A
criterion for good reduction carries over from a valuation ring `O` to `O'` if, moreover, each
rational expression of bounded size with its first value in `O` has its second in `O'`
(`IsCertificate.of_preservesIntegrality`). Both are used in
`New.Curves.SharpMordell.PointedCurve.Defs`.
-/

open IntermediateField Module Set Size

/-- The common weight `(q ^ 2)!`, `q = baseOrder g`, is at most `𝒮 s` from `s = g + 12` on. -/
theorem PointedCurve.weightMultiple_le_size {g s : ℕ} (hs : g + 12 ≤ s := by omega) :
    weightMultiple g ≤ 𝒮 s :=
  𝒮.le_size_of_level_le (𝒮.factorial_le (absorbs_id.le_dim_succ_of_le_size baseOrder_sq_le)) hs

namespace Curve

variable {k K k' K' : Type} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K']
  {s u : ℕ} {A : Set (k × k')} {ξ : K × K} {ξ' : K' × K'}

/-! ### The size of a Weierstrass equation -/

section Equation

open Weierstrass

variable {q l : ℕ} (q_le : q ≤ 𝒮 s) (l_le : l ≤ 𝒮 s)
include q_le l_le

/-- For `q, l ≤ 𝒮 s` a Weierstrass equation has few terms, of small degree. -/
theorem card_term_le : Fintype.card (Term q l) ≤ 𝒮 (s + 1) ∧
    ∀ p : Term q l, p.val.fst ≤ 𝒮 s ∧ p.val.fst - 1 ≤ 𝒮 s ∧ p.val.snd ≤ 𝒮 s := by
  refine ⟨?_, by omega⟩
  grw [Term.card_le]
  small

/-- For `q, l ≤ 𝒮 s`, a Weierstrass equation between two functions is a condition of bounded size
on the functions and the coefficients. So it holds on one side of `G` if and only if on the
other, if the two sides satisfy the same integer equations of size `𝒮 (s + 20)` (`Agree`). -/
theorem agree_isRoot {G : Set (K × K')} {c : Term q l → k} {c' : Term q l → k'} {a a' b b'}
    (hc : ∀ p, SameFraction 𝒮 G s (algebraMap k K (c p)) (algebraMap k' K' (c' p)))
    (ha : SameFraction 𝒮 G s a a') (hb : SameFraction 𝒮 G s b b') :
    Agree 𝒮 G (s + 20) (Weierstrass.IsRoot c a b) (Weierstrass.IsRoot c' a' b') := by
  obtain ⟨_, _⟩ := card_term_le q_le l_le
  simp only [Weierstrass.IsRoot, Term.monomial, Algebra.smul_def]
  corresponds

open Polynomial Bivariate in
/-- For `q, l ≤ 𝒮 s` a Weierstrass equation is an integer polynomial of size `𝒮 (s + 7)` in the two
variables and the coefficients. -/
theorem polynomial_mem_smallPolysOver {c : Term q l → k} {S : Set k} (hc : ∀ p, c p ∈ S) :
    equivMvPolynomial k (polynomial c) ∈ smallPolysOver (𝒮 (s + 7)) S (Fin 2) := by
  -- It is a sum of few monomials of small degree. Each sum, product or power costs a level.
  obtain ⟨few, small_degree⟩ := card_term_le q_le l_le
  simp only [polynomial, Term.monomial, map_add, map_sub, map_sum, map_smul, map_mul, map_pow,
    equivMvPolynomial_C_X, equivMvPolynomial_X, MvPolynomial.smul_eq_C_mul]
  small

/-- For `q, l ≤ 𝒮 s`, being a critical point of a Weierstrass equation is a condition of bounded
size on the point and the coefficients. So it holds on one side of `A` if and only if on the
other, if the two sides satisfy the same integer equations of size `𝒮 (s + 30)` (`Agree`). -/
@[corresponds]
theorem agree_mem_criticalPoints {c : Term q l → k} {c' a a' b b'}
    (hc : ∀ p, SameFraction 𝒮 A s (c p) (c' p)) (ha : SameFraction 𝒮 A s a a')
    (hb : SameFraction 𝒮 A s b b') :
    Agree 𝒮 A (s + 30) ((a, b) ∈ criticalPoints c) ((a', b') ∈ criticalPoints c') := by
  obtain ⟨_, _⟩ := card_term_le q_le l_le
  simp only [criticalPoints, mem_ofPred_eq, Weierstrass.IsRoot, Term.monomial, different_eq,
    smul_eq_mul]
  corresponds

end Equation

/-! ### Copies of Weierstrass forms -/

namespace Pointed

open PointedCurve Weierstrass

variable {g n v : ℕ} {D : Pointed k K n} {D' : Pointed k' K' n} {t : K} {f : ℕ → K}
  {z : WeierstrassCoord g n → k} {z' : WeierstrassCoord g n → k'}

variable [IsAlgClosed k] [IsAlgClosed k'] [IsFunctionField k K]

/-- **A Weierstrass form has a copy.** Let `D'` be a copy of the pointed curve `D` over the pairs of
constants `A`: the base points match, and so do the `i`-th marked points (`IsPointedPair`). Take
functions `f l = t ^ (-l) + ⋯` on `D` with no pole off the base point, and let `z` list the
coefficients of their equations and their values at the marked points (`IsWeierstrassForm`). If `A`
pairs `z` with `z'`, and one rational expression of degree and logarithmic height at most `𝒮 s`
gives `t` and `t'`, then `D'` has such functions for `t'` with the list `z'`. The two sides of `A`
satisfy the same integer equations up to the bound `𝒮 v`, where `g + 10 ≤ s` and `s + 815 ≤ v`; the
numeral `815` is not sharp. -/
theorem IsWeierstrassForm.exists_of_isPointedPair [IsFunctionField k' K'] {t' : K'}
    (form : D.IsWeierstrassForm t f z) (h : IsPointedPair A s v ξ ξ' D.centre D'.centre)
    (marks : ∀ i, IsPointedPair A s v ξ ξ' (D.marked i) (D'.marked i))
    (ht : SameFunction A ξ ξ' s t t') (hz : pairs z z' ⊆ A)
    (le : g + 10 ≤ s ∧ s + 815 ≤ v := by omega) : ∃ f', D'.IsWeierstrassForm t' f' z' := by
  -- Both curves have the same gaps. Read the conditions on the form with those of the copy.
  have gaps : D'.centre.poleOrders = D.centre.poleOrders := h.poleOrders_eq
  have ⟨curve, monic, root, value, zero⟩ := form
  rw [← gaps] at monic root value zero
  -- The functions `f l` are few and of small degree. So they have copies `f' l` over some `B ⊇ A`.
  classical
  let I := {l : Set.Ioc 0 (baseOrder g) // l.1 ∈ D'.centre.poleOrders}
  have card : Fintype.card I ≤ 𝒮 s := by
    grw [Fintype.card_subtype_le]
    simpa using baseOrder_le_size
  have degree (l : I) : finrank k⟮f l⟯ K ≤ 𝒮 s := by
    obtain ⟨⟨l, order⟩, pole⟩ := l
    grw [(monic l order pole).finrank_eq D.deg_centre, order.2, baseOrder_le_size le.1]
  obtain ⟨B, subset, enlarged, e, he⟩ : ∃ B ⊇ A, IsPlaneModelPair B s (v - 11) ξ ξ' ∧
      ∃ e : I → K', ∀ l : I, SameFunction B ξ ξ' (s + 20) (f l) (e l) :=
    h.exists_superset_sameFraction_of_finrank_le card degree
  have copied (l) (hl : l ∈ Set.Ioc 0 (baseOrder g)) (mem : l ∈ D'.centre.poleOrders) :
      ∃ e', SameFunction B ξ ξ' (s + 20) (f l) e' := ⟨_, he ⟨⟨l, hl⟩, mem⟩⟩
  choose! f' hf using copied
  replace h := h.mono subset enlarged
  replace marks (i) := (marks i).mono subset enlarged
  -- Each condition on a form speaks of orders, values or equations of functions of bounded size,
  -- and these are the same on the curve and on its copy.
  have base_le : baseOrder g ≤ 𝒮 (s + 20) := baseOrder_le_size
  have paired (p) : SameFraction 𝒮 B (s + 20) (z p) (z' p) := .of_mem (subset (hz ⟨p, rfl⟩))
  have base : SameFunction B ξ ξ' (s + 20) (f (baseOrder g)) (f' (baseOrder g)) :=
    hf _ baseOrder_mem_Ioc (gaps.ge form.baseOrder_mem)
  -- An equation between functions of level `s + 20` is a condition of level `s + 40`.
  have alike : SameSmallRelationsAt 𝒮 (pairedGenerators B ξ ξ') (s + 40) :=
    h.sameSmallRelationsAt (s + 40)
  exact ⟨f',
    { genus_eq := h.genus_eq.trans curve.genus_eq
      two_le := curve.two_le
      weightMultiple_ne_zero :=
        h.factorial_ne_zero (s := s) baseOrder_sq_le curve.weightMultiple_ne_zero
      monic l hl mem :=
        h.isMonic (monic l hl mem) (hl.2.trans base_le) (hf l hl mem) (ht.enlarge subset)
      isRoot l mem := alike.transfer (root l mem) <|
        agree_isRoot base_le (l.2.2.le.trans base_le) (fun _ ↦ (paired _).algebraMap) base
          (hf l (Ioo_subset_Ioc_self l.2) mem)
      mem_fibre l i mem := ((marks i).mem_fibre_iff (hf l l.2 mem) (paired _)).1 (value l i mem)
      eq_zero p gap :=
        (h.sameSmallRelations.eq_zero_iff (subset (hz ⟨p, rfl⟩))).1 (zero p gap) }⟩

/-- **Transfer of the criterion for good reduction.** Let `z` be the coordinates of a Weierstrass
form over `k`, and let the finite set of pairs `A ⊆ k × k'` pair `z` with a vector `z'` over `k'`.
Let the two sides of `A` satisfy the same integer equations of degree and logarithmic height at most
`𝒮 u`, and let each rational expression within this bound that has its first value in the valuation
ring `O` have its second in `O'` (`PreservesIntegrality`). If `z` satisfies the criterion for good
reduction over `O` (`IsCertificate`), then `z'` satisfies it over `O'`. The level `u` has to exceed
`g` by enough to bound the number of critical values; the numeral `131` is not sharp. -/
theorem _root_.PointedCurve.IsCertificate.of_preservesIntegrality {O O'}
    (certificate : IsCertificate O z) (form : D.IsWeierstrassForm t f z)
    (keeps : PreservesIntegrality 𝒮 u O O' A) (hz : pairs z z' ⊆ A)
    (le : g + 131 ≤ u := by omega) : IsCertificate O' z' := by
  -- The critical values `e` of `z` are few, so they have partners `w e` that keep integrality, at
  -- the cost of `11` levels.
  let S := criticalValues z
  have base_le : baseOrder g ≤ 𝒮 (g + 10) := baseOrder_le_size
  have order_le (i) : baseOrder g - i ≤ 𝒮 (g + 10) := (Nat.sub_le ..).trans base_le
  have few (l) : (S l).encard ≤ ↑(spaceRow g l * baseOrder g) :=
    form.encard_criticalValues_le l
  have finite (l) := (finite_of_encard_le_coe (few l)).fintype
  have card : Fintype.card (Σ l, S l) ≤ 𝒮 (g + 120) := by
    -- Each of the two numbers is a product of two factors at most `𝒮 (g + 10)`.
    simp only [← coe_fintypeCard, Nat.cast_le] at few
    grw [Fintype.card_sigma, Fin.sum_univ_two, few, few]
    small
  obtain ⟨B, subset, keeps, w, values : ∀ e : Σ l, S l, SameFraction 𝒮 B 0 e.2 (w e)⟩ :=
    (keeps.of_level_le le).exists_partners _ card
  rw [Sigma.forall] at values
  have coordinates (p) : SameFraction 𝒮 B 0 (z p) (z' p) := .of_mem (subset (hz ⟨p, rfl⟩))
  -- That a critical value is missing from the list is a statement of bounded size, with three
  -- quantifiers over numbers. It is false for `z`, so the `w e` are all those of `z'`.
  have agree (l) : Agree 𝒮 B (g + 120) (∃ b ∈ criticalValues z l, ∀ e : S l, b ≠ e)
      (∃ b ∈ criticalValues z' l, ∀ e, b ≠ w ⟨l, e⟩) := by
    simp only [criticalValues, mem_image, Prod.exists, Pi.neg_def]
    corresponds
  have listed (l) : ∀ b ∈ criticalValues z' l, ∃ e, b = w ⟨l, e⟩ := by
    simpa using (agree l keeps.1).not.1 fun ⟨b, hb, missing⟩ ↦ missing ⟨b, hb⟩ rfl
  -- Each condition compares the valuation of a number with `1`, and this passes to its partner.
  refine ⟨fun p ↦ ?_, fun ne ↦ ?_, fun a ha b hb ↦ ?_, ?_⟩
  · exact keeps.mem _ ((coordinates p).of_le zero_le keeps.1) (certificate.integral p)
  · exact keeps.one_le_valuation ((coordinates _).sub (coordinates _)) (certificate.marks ne)
  · obtain ⟨a, rfl⟩ := listed 0 a ha
    obtain ⟨b, rfl⟩ := listed 1 b hb
    exact keeps.one_le_valuation ((values 0 a).sub (values 1 b)) (certificate.apart a a.2 b b.2)
  · have unit : 1 ≤ O'.valuation (weightMultiple g) := keeps.one_le_valuation
      (.natCast (weightMultiple_le_size le_rfl)) ((O.valuation_eq_one_iff _).1 certificate.tame).ge
    exact (O'.valuation_eq_one_iff _).2 ((O'.valuation_le_one _).antisymm unit)

/-- **Transfer of Weierstrass equations.** Take a curve of genus `g` over `k` with a base point and
`n` marked points, and two lists of functions `t ^ (-l) + ⋯` with no pole off the base point
(Weierstrass forms), the first normalised like `y² = x³ + a x + b`. Let `x` and `z` list the
coefficients of their equations and their values at the marked points. Let the lists `x'`, `z'` in
`k'` satisfy the same integer equations as `x`, `z`, of degree and logarithmic height at most `𝒮 v`
for some `v ≥ g + n + 980`; the numeral is not sharp. Then some curve over `k'`, a copy, has a
normal form with the list `x'` (`CurveOf`) and a form with the list `z'`. -/
theorem IsNormalForm.exists_copy {x : WeierstrassCoord g n → k} {x' : WeierstrassCoord g n → k'}
    (normal : D.IsNormalForm t x) (form : D.IsWeierstrassForm t f z)
    {G : Set (k × k')} (alike : SameSmallRelations (𝒮 v) G) (hx : ∀ p, (x p, x' p) ∈ G)
    (hz : ∀ p, (z p, z' p) ∈ G) (le : g + n + 980 ≤ v := by omega) :
    ∃ (C : CurveOf x') (f' : _), C.D.IsWeierstrassForm C.t f' z' := by
  -- Copy a plane equation of the curve, then the places, then both forms. The coordinates of the
  -- plane are `a = f q` and `b = f l`, with `q = baseOrder g` and `l = q - 1`.
  let A := pairs x x' ∪ pairs z z'
  replace alike : SameSmallRelationsAt 𝒮 A v :=
    ⟨absorbs_id, (finite_range _).union (finite_range _),
    alike.mono le_rfl (union_subset (range_subset_iff.2 hx) (range_subset_iff.2 hz))⟩
  replace hz : pairs z z' ⊆ A := subset_union_right
  have base_le : baseOrder g ≤ 𝒮 (g + n + 10) := baseOrder_le_size
  let l := spaceRow g 0
  have succ : l + 1 = baseOrder g := Nat.sub_add_cancel (prime_baseOrder g).pos
  let a := f (baseOrder g)
  let b := f l
  have row : D.centre.IsWeierstrassPair t a b (z ∘ .coeff l) := form.pair 0
  have coeff_mem (p) : z (.coeff l p) ∈ Prod.fst '' A := ⟨_, hz ⟨.coeff l p, rfl⟩, rfl⟩
  obtain ⟨K', _, _, _, a', b', plane : IsPlaneModelPair A (g + n + 17) v (a, b) (a', b')⟩ :=
    row.isMonicPlaneModel.exists_isPlaneModelPair
      (polynomial_mem_smallPolysOver base_le (by omega) coeff_mem) alike
  -- Enlarge `A` to `B`, so that the places `Q`, the centre and the marks, have counterparts `Q'`.
  let Q : Option (Fin n) → Place k K := Option.elim' D.centre D.marked
  obtain ⟨B, subset : A ⊆ B, Q', matched :
      ∀ i, IsPointedPair B (g + n + 41) (v - 11) (a, b) (a', b') (Q i) (Q' i)⟩ :=
    plane.exists_superset_isPointedPair (le_trans (by simp +arith) 𝒮.strictMono.le_apply) Q
  have same (i j) : Q i = Q j ↔ Q' i = Q' j := (matched j).eq_iff_eq (matched i)
  let D' : Pointed k' K' n :=
    { centre := Q' none
      marked i := Q' i
      deg_centre := Place.deg_eq_one _
      deg_marked _ := Place.deg_eq_one _
      marked_ne i := (same ..).not.1 (D.marked_ne i)
      injective i j eq := D.injective ((same ..).2 eq) }
  -- The orders are consecutive, so `b / a` is a uniformiser; it corresponds to `b' / a'`.
  -- Regard both forms as forms for this uniformiser. Then they have copies.
  have tangent : D.centre.IsTangent t (b / a) :=
    row.isMonic_snd.isTangent_div (by simpa [succ] using row.isMonic_fst)
  have ratio : SameFunction B (a, b) (a', b') (g + n + 41) (b / a) (b' / a') :=
    .div (.of_mem (.inr ⟨1, rfl⟩)) sameFunction_fst
  have copy {f z z'} (form : D.IsWeierstrassForm t f z) (hz : pairs z z' ⊆ A) :
      ∃ f', D'.IsWeierstrassForm (g := g) (b' / a') f' z' :=
    (form.of_isTangent tangent).exists_of_isPointedPair (matched none) (matched <| some ·) ratio
      (hz.trans subset)
  obtain ⟨f₀, form₀ : D.IsWeierstrassForm t f₀ x⟩ := normal.exists_form
  obtain ⟨f₀', form₀' : D'.IsWeierstrassForm (b' / a') f₀' x'⟩ := copy form₀ subset_union_left
  -- The copy of the normal form is normal, as it has the same gaps and zero coordinates.
  have normal' : D'.IsNormalForm (b' / a') x' :=
    normal.of_isWeierstrassForm form₀' (matched none).poleOrders_eq fun p ↦
      (alike.sameSmallRelations.eq_zero_iff (.inl ⟨p, rfl⟩)).1
  exact ⟨{ F := K', D := D', t := b' / a', isNormalForm := normal' }, copy form hz⟩

end Pointed

end Curve
