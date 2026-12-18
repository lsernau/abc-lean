import Lib.Elimination.Quotient
import Lib.Combinatorics.CardBound
import Lib.Combinatorics.MonomialsOfDegree
import Lib.Definable.Basic
import Lib.Definable.Correspond.Attr

/-!
# Transfer of formulas between families with the same small relations

This file gives an effective form of quantifier elimination in algebraically closed fields, as a
calculus for carrying statements from one family of numbers to another. Let `G ⊆ K × K'` be a finite
set of pairs, that is, two families in the fields `K` and `K'`. They have the same relations at
level `t` (`SameSmallRelationsAt σ G t`) if the same integer polynomials of size `σ t` (a bound for
the degree and the logarithmic height) vanish at both, where `σ` is a fast-growing sequence. Two
numbers *correspond* at level `t` (`SameFraction`) if under this premise they are one quotient of
such polynomials, evaluated in the two families. Two statements *agree* (`Agree`) if under this
premise they are equivalent.

Both relations pass from the parts of an expression or formula to the whole. A field operation
raises the level by at most two, any integer polynomial of the size of the level by three
(`SameFraction.of_mem_smallPolyValues_sameFraction`), and a quantifier over algebraically closed
fields by eleven (`Agree.exists_vector`, by back and forth). The tactic `corresponds` applies these
rules. Its main use is to show that a set defined by a formula is constructible of bounded size
(`IsConstructibleOfSize.of_agree`).

Reference: Tarski, Chevalley; Heintz, Definability and fast quantifier elimination in algebraically
closed fields, TCS 1983.
-/

open MvPolynomial Set

namespace Size

variable {K K' : Type*} [Field K] [Field K'] (σ : GrowthScale) (G : Set (K × K')) (t : ℕ)

/-- The numbers `x` and `x'` correspond at level `t`: they are one quotient of integer polynomials
of size `σ t`, evaluated at the first and at the second members of the pairs in `G`, provided these
two families satisfy the same integer equations of size `σ t`. For example, `a / b` and `a' / b'`
correspond for `(a, a'), (b, b') ∈ G`. -/
def SameFraction (x : K) (x' : K') : Prop :=
  SameSmallRelationsAt σ G t → (x, x') ∈ smallFractions (σ t) G

/-- The statements `p` and `p'` *agree*: they are equivalent, provided that the first and the second
members of the pairs in `G` satisfy the same integer polynomial equations of degree at most `σ t`
and `ℓ¹`-norm at most `2 ^ σ t`. Here `σ` is a fast-growing sequence of bounds, and the index `t`,
the *level*, measures the complexity of the statements. (The proviso, `SameSmallRelationsAt`,
includes that `G` is finite and that `σ` grows fast enough.) For example, `a = 0` and `a' = 0` agree
for `(a, a') ∈ G`. The notion serves to eliminate quantifiers with bounds. -/
def Agree (p p' : Prop) : Prop := SameSmallRelationsAt σ G t → (p ↔ p')

variable {σ G t} {H : Set (K × K')} {u : ℕ} {x y : K} {x' y' : K'} {ι : Type*} [Fintype ι]

/-- If the two families have the same relations at level `t`, a true statement implies every
statement that agrees with it at that level. -/
theorem SameSmallRelationsAt.transfer {p p' : Prop} (h : SameSmallRelationsAt σ G t) (hp : p)
    (agree : Agree σ G t p p') : p' :=
  (agree h).1 hp

/-! ### Corresponding numbers -/

namespace SameFraction

theorem mono (h : SameFraction σ G t x x') (sub : G ⊆ H) (le : t ≤ u) : SameFraction σ H u x x' :=
  fun alike => smallFractions_mono (σ.mono le) sub (h (alike.mono sub le))

theorem of_le (h : SameFraction σ G t x x') (le : t ≤ u) : SameFraction σ G u x x' :=
  h.mono Subset.rfl le

theorem of_mem_smallPolyValues (mem : (x, x') ∈ smallPolyValues (σ t) G) :
    SameFraction σ G t x x' :=
  fun _ => mem_smallFractions_of_mem_smallPolyValues mem

theorem of_mem (mem : (x, x') ∈ G) : SameFraction σ G t x x' :=
  of_mem_smallPolyValues (mem_smallPolyValues_of_mem mem)

/-- If the families have the same relations at level `t`, numbers that correspond at level `t` are
`p / q` in the two families, for integer polynomials `p`, `q` of size `σ t`. -/
theorem exists_mem_smallPolyValues_eq_div (hx : SameFraction σ G t x x')
    (h : SameSmallRelationsAt σ G t) : ∃ p ∈ smallPolyValues (σ t) G,
      ∃ q ∈ smallPolyValues (σ t) G, x = p.1 / q.1 ∧ x' = p.2 / q.2 := by
  obtain ⟨p, hp, q, hq, eq⟩ := h.sameSmallRelations.smallFractions_eq_div.le (hx h)
  exact ⟨p, hp, q, hq, Prod.ext_iff.1 eq.symm⟩

theorem swap (h : SameFraction σ G t x x') : SameFraction σ (Prod.swap ⁻¹' G) t x' x := fun alike =>
  map_mem_smallFractions (RingEquiv.prodComm : K × K' ≃+* K' × K).toRingHom (fun _ => id)
    (h alike.swap)

/-- Corresponding numbers still correspond after embedding the two fields in larger ones, for any
set of pairs that contains the image of `G`. -/
theorem map {L L' : Type*} [Field L] [Field L'] {H : Set (L × L')} (h : SameFraction σ G t x x')
    {φ : K →+* L} {ψ : K' →+* L'} (sub : Prod.map φ ψ '' G ⊆ H) :
    SameFraction σ H t (φ x) (ψ x') := fun alike =>
  map_mem_smallFractions (φ.prodMap ψ) (image_subset_iff.1 sub)
    (h ((SameSmallRelationsAt.image_prodMap_iff φ ψ).1 (alike.mono sub le_rfl)))

@[corresponds]
theorem zero : SameFraction σ G t (0 : K) 0 := of_mem_smallPolyValues zero_mem_smallPolyValues

@[corresponds]
theorem one : SameFraction σ G t (1 : K) 1 := of_mem_smallPolyValues one_mem_smallPolyValues

@[corresponds]
theorem natCast {m : ℕ} (le : m ≤ σ t) : SameFraction σ G t (m : K) m :=
  of_mem_smallPolyValues (natCast_mem_smallPolyValues le)

@[corresponds]
theorem intCast {m : ℤ} (le : m.natAbs ≤ σ t) : SameFraction σ G t (m : K) m :=
  of_mem_smallPolyValues (intCast_mem_smallPolyValues (GrowthScale.le_two_pow_of_le le))

theorem agree_eq_zero (hx : SameFraction σ G t x x') : Agree σ G t (x = 0) (x' = 0) :=
  fun h => h.sameSmallRelations.eq_zero_iff_of_mem_smallFractions (hx h)

@[corresponds]
theorem inv (hx : SameFraction σ G t x x') : SameFraction σ G t x⁻¹ x'⁻¹ :=
  fun h => h.sameSmallRelations.inv_mem_smallFractions (hx h)

@[corresponds]
theorem neg (hx : SameFraction σ G t x x') : SameFraction σ G t (-x) (-x') :=
  fun h => neg_mem_smallFractions (hx h)

@[corresponds]
protected theorem ite {c : Prop} [Decidable c] (hx : SameFraction σ G t x x')
    (hy : SameFraction σ G t y y') :
    SameFraction σ G t (if c then x else y) (if c then x' else y') := by
  split_ifs <;> assumption

@[corresponds]
theorem add (hx : SameFraction σ G t x x') (hy : SameFraction σ G t y y') :
    SameFraction σ G (t + 2) (x + y) (x' + y') := fun h =>
  smallFractions_mono (by small) subset_rfl
    (add_mem_smallFractions (hx (h.of_le le_self_add)) (hy (h.of_le le_self_add)))

@[corresponds]
theorem sub (hx : SameFraction σ G t x x') (hy : SameFraction σ G t y y') :
    SameFraction σ G (t + 2) (x - y) (x' - y') := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

@[corresponds]
theorem mul (hx : SameFraction σ G t x x') (hy : SameFraction σ G t y y') :
    SameFraction σ G (t + 1) (x * y) (x' * y') := fun h =>
  smallFractions_mono (by small) subset_rfl
    (mul_mem_smallFractions (hx (h.of_le le_self_add)) (hy (h.of_le le_self_add)))

@[corresponds]
theorem div (hx : SameFraction σ G t x x') (hy : SameFraction σ G t y y') :
    SameFraction σ G (t + 1) (x / y) (x' / y') := by
  simpa only [div_eq_mul_inv] using hx.mul hy.inv

@[corresponds]
theorem pow {m : ℕ} (hx : SameFraction σ G t x x') (le : m ≤ σ t) :
    SameFraction σ G (t + 1) (x ^ m) (x' ^ m) := fun h =>
  smallFractions_mono (by small) subset_rfl
    (pow_mem_smallFractions (hx (h.of_le le_self_add)) m)

/-- **Polynomials preserve correspondence.** Evaluate an integer polynomial of size `σ t` at the
first and at the second members of any pairs that correspond at a level `u ≤ t` (`SameFraction`).
The two values correspond at level `t + 3`. -/
theorem of_mem_smallPolyValues_sameFraction
    (mem : (x, x') ∈ smallPolyValues (σ t) {z | SameFraction σ G u z.1 z.2})
    (le : u ≤ t := by omega) : SameFraction σ G (t + 3) x x' := by
  intro h
  -- The polynomial involves only few pairs `T`.
  obtain ⟨T, subset, few : T.card ≤ σ t * 2 ^ σ t, over_T⟩ :=
    IsSignedMonomialSum.exists_card_le (φ := id) (V := ∅) (by simpa using! mem)
  -- A power `d` of the product of their denominators is a denominator of `(x, x')`.
  obtain ⟨d, small, unit, clears⟩ := exists_mapsTo_mul_smallPolyValues (z := id)
    (fun z hz => (subset hz).of_le le (h.of_le le_self_add)) (σ t)
  have fraction : (x, x') ∈ smallFractions (σ t * (T.card * σ t + 1)) G :=
    ⟨d * (x, x'), clears (by simpa using! over_T), d, small, unit, rfl⟩
  refine smallFractions_mono ?_ subset_rfl fraction
  calc σ t * (T.card * σ t + 1) ≤ σ t * (σ t * 2 ^ σ t * σ t + σ t * 2 ^ σ t) := by
        gcongr
        exact one_le_mul (σ.one_le t) Nat.one_le_two_pow
    _ = σ t * σ t * (σ t + 1) * 2 ^ σ t := by ring
    _ ≤ σ (t + 3) := by small [h.absorbs]

variable {β : Type*} {I : Finset β} {f : β → K} {f' : β → K'}

@[corresponds]
theorem sum (card : I.card ≤ σ t) (hf : ∀ i, SameFraction σ G t (f i) (f' i)) :
    SameFraction σ G (t + 4) (∑ i ∈ I, f i) (∑ i ∈ I, f' i) := by
  refine of_mem_smallPolyValues_sameFraction ?_ t.le_succ
  rw [prod_mk_sum]
  exact sum_mem_smallPolyValues (by small) fun i _ => mem_smallPolyValues_of_mem (hf i)

@[corresponds]
theorem prod (card : I.card ≤ σ t) (hf : ∀ i, SameFraction σ G t (f i) (f' i)) :
    SameFraction σ G (t + 4) (∏ i ∈ I, f i) (∏ i ∈ I, f' i) := by
  refine of_mem_smallPolyValues_sameFraction ?_ t.le_succ
  rw [prod_mk_prod]
  exact prod_mem_smallPolyValues (by small) fun i _ => mem_smallPolyValues_of_mem (hf i)

/-- Let two square matrices have at most `σ t` rows, for the sequence of bounds `σ`, and entries
that correspond at level `t`: they are the same fractions of size `σ t` in the two families `G`
(`SameFraction`). Then their determinants correspond at level `t + 5`. -/
@[corresponds]
theorem det [DecidableEq ι] {A : Matrix ι ι K} {A' : Matrix ι ι K'} (card : Fintype.card ι ≤ σ t)
    (hA : ∀ i j, SameFraction σ G t (A i j) (A' i j)) :
    SameFraction σ G (t + 5) A.det A'.det := by
  let M : Matrix ι ι (K × K') := .of fun i j => (A i j, A' i j)
  have det_eq : M.det = (A.det, A'.det) := Matrix.det_prodRingEquiv_symm (A, A')
  refine of_mem_smallPolyValues_sameFraction ?_ le_self_add
  rw [← det_eq]
  exact det_mem_smallPolyValues card fun i j => mem_smallPolyValues_of_mem (hA i j)

end SameFraction

/-- Let the finitely many pairs `G` have the same relations at level `u`, and let each quotient of
size `σ u` over them that is integral on the first side be integral on the second. Let `(x, x')` and
`(y, y')` be the values in the two families of quotients of size `σ t`, `t < u`. Then `|x| ≤ |y|`
implies `|x'| ≤ |y'|`. -/
theorem PreservesIntegrality.valuation_le {O O'} (h : PreservesIntegrality σ u O O' G)
    (hx : SameFraction σ G t x x') (hy : SameFraction σ G t y y')
    (le : O.valuation x ≤ O.valuation y) (lt : t < u := by omega) :
    O'.valuation x' ≤ O'.valuation y' := by
  have alike : SameSmallRelationsAt σ G t := h.of_le lt.le
  -- The quotient `x / y` is integral, so `x' / y'` is.
  have quotient : x' / y' ∈ O' := h.mem _ ((hx.div hy).of_le lt h.1) (O.div_mem_of_valuation_le le)
  -- If `y' = 0`, then `y = 0`, so `x = 0` and `x' = 0`. Hence `x' = x' / y' * y'` always.
  have zero (eq : y' = 0) : x' = 0 :=
    (hx.agree_eq_zero alike).1 (by simpa [(hy.agree_eq_zero alike).2 eq] using le)
  exact (O'.valuation_le_iff ..).2 ⟨⟨x' / y', quotient⟩, div_mul_cancel_of_imp zero⟩

/-- The case `|1| ≤ |x|` of `PreservesIntegrality.valuation_le`. -/
theorem PreservesIntegrality.one_le_valuation {O O'} (h : PreservesIntegrality σ u O O' G)
    (hx : SameFraction σ G t x x') (le : 1 ≤ O.valuation x) (lt : t < u := by omega) :
    1 ≤ O'.valuation x' := by
  simpa using h.valuation_le .one hx (by simpa)

/-- **Adding finitely many numbers.** Let both fields be algebraically closed, and let the pairs `G`
keep the integer equations of size `σ (t + 11)` and the integrality of their quotients
(`PreservesIntegrality`). Then at most `σ t` further numbers `z i` of `K` correspond at level `0` to
numbers `z' i` of `K'`, over a set `H ⊇ G` that does the same for `σ t`. -/
theorem PreservesIntegrality.exists_partners [IsAlgClosed K] [IsAlgClosed K'] {O O'}
    (h : PreservesIntegrality σ (t + 11) O O' G) (z : ι → K) (card : Fintype.card ι ≤ σ t) :
    ∃ H ⊇ G, PreservesIntegrality σ t O O' H ∧
      ∃ z' : ι → K', ∀ i, SameFraction σ H 0 (z i) (z' i) :=
  have ⟨z', keeps⟩ := h.exists_union_pairs card z
  ⟨G ∪ pairs z z', subset_union_left, keeps, z', fun i => .of_mem (.inr ⟨i, rfl⟩)⟩

/-! ### Agreeing statements -/

namespace Agree

variable {p p' q q' : Prop}

theorem refl (p : Prop) : Agree σ G t p p := fun _ => Iff.rfl

@[corresponds]
theorem eq (hx : SameFraction σ G t x x') (hy : SameFraction σ G t y y') :
    Agree σ G (t + 2) (x = y) (x' = y') := by
  simpa only [sub_eq_zero] using (hx.sub hy).agree_eq_zero

@[corresponds]
protected theorem not (hp : Agree σ G t p p') : Agree σ G t (¬ p) (¬ p') :=
  fun alike => (hp alike).not

@[corresponds]
protected theorem and (hp : Agree σ G t p p') (hq : Agree σ G t q q') :
    Agree σ G t (p ∧ q) (p' ∧ q') := fun alike => (hp alike).and (hq alike)

@[corresponds]
protected theorem iff (hp : Agree σ G t p p') (hq : Agree σ G t q q') :
    Agree σ G t (p ↔ q) (p' ↔ q') := fun alike => iff_congr (hp alike) (hq alike)

/-- Two implications agree if their hypotheses agree and, where these hold, their conclusions
agree. -/
@[corresponds]
protected theorem imp (hp : Agree σ G t p p') (hq : p → p' → Agree σ G t q q') :
    Agree σ G t (p → q) (p' → q') :=
  fun alike => imp_congr_ctx (hp alike) fun h' => hq ((hp alike).2 h') h' alike

theorem forall_congr {β : Sort*} {p p' : β → Prop} (h : ∀ b, Agree σ G t (p b) (p' b)) :
    Agree σ G t (∀ b, p b) (∀ b, p' b) := fun alike => forall_congr' fun b => h b alike

variable [IsAlgClosed K] [IsAlgClosed K']

/-- **Eliminating an existential quantifier, with bounds.** Statements *agree at level `u`* over a
set of pairs if they are equivalent once its two families satisfy the same integer equations of
degree and height bounded by `σ u`. Let `z`, `z'` range over vectors with at most `σ u` coordinates
in two algebraically closed fields. Let `p z` and `p' z'` agree at level `u` over each `H ⊇ G` whose
two families give `z i` and `z' i` by one fraction, bounded by `σ 0` (`SameFraction`). Then
`∃ z, p z` and `∃ z', p' z'` agree over `G` at level `u + 11`. -/
@[corresponds]
theorem exists_vector {p : (ι → K) → Prop} {p' : (ι → K') → Prop} (card : Fintype.card ι ≤ σ u)
    (h : ∀ H, G ⊆ H → ∀ z z', (∀ i, SameFraction σ H 0 (z i) (z' i)) → Agree σ H u (p z) (p' z')) :
    Agree σ G (u + 11) (∃ z, p z) (∃ z, p' z) := by
  intro alike
  have agree (z z') : Agree σ (G ∪ pairs z z') u (p z) (p' z') :=
    h _ subset_union_left z z' fun i => .of_mem (.inr ⟨i, rfl⟩)
  exact ⟨fun ⟨z, hz⟩ => (alike.exists_union_pairs card z).imp fun z' both => (agree z z' both).1 hz,
    fun ⟨z', hz'⟩ => (alike.exists_union_pairs_left card z').imp fun z both =>
      (agree z z' both).2 hz'⟩

/-- The form of `exists_vector` for a universal quantifier over vectors. -/
@[corresponds]
theorem forall_vector {p : (ι → K) → Prop} {p' : (ι → K') → Prop} (card : Fintype.card ι ≤ σ u)
    (h : ∀ H, G ⊆ H → ∀ z z', (∀ i, SameFraction σ H 0 (z i) (z' i)) → Agree σ H u (p z) (p' z')) :
    Agree σ G (u + 11) (∀ z, p z) (∀ z, p' z) := by
  simpa using (exists_vector card fun H sub z z' hz => (h H sub z z' hz).not).not

/-- The form of `exists_vector` for an existential quantifier over one number. -/
@[corresponds]
theorem exists_scalar {p : K → Prop} {p' : K' → Prop}
    (h : ∀ H, G ⊆ H → ∀ a a', SameFraction σ H 0 a a' → Agree σ H u (p a) (p' a')) :
    Agree σ G (u + 11) (∃ a, p a) (∃ a, p' a) := by
  rw [(Equiv.funUnique Unit K).surjective.exists, (Equiv.funUnique Unit K').surjective.exists]
  exact exists_vector (by small) fun H sub z z' hz => h H sub _ _ (hz ())

end Agree

/-! ### Constructible sets -/

namespace IsConstructibleOfSize

variable {κ : Type*} {S : Set K} {G : Set (K × K)} {g : ℕ} {A : Set (κ → K)}

/-- Let `σ` absorb `id`, and let `S` and the set `κ` of coordinates be finite. If the statements
`z ∈ A` and `z' ∈ A` agree at level `t` whenever the constants in `S` correspond to themselves and
the coordinates of `z` and `z'` correspond at level `0`, then `A` is constructible of size `σ t`
over `S`. -/
theorem of_agree [Finite κ] (hσ : σ.Absorbs id) (finite : S.Finite)
    (h : ∀ G, (∀ c ∈ S, SameFraction σ G 0 c c) → ∀ z z' : κ → K,
      (∀ i, SameFraction σ G 0 (z i) (z' i)) → Agree σ G t (z ∈ A) (z' ∈ A)) :
    IsConstructibleOfSize (σ t) S A := by
  intro z z' alike
  -- Apply the hypothesis to the pairs `(c, c)` for `c ∈ S` and `(z i, z' i)`.
  let G := graphOn id S ∪ pairs z z'
  have same : SameSmallRelationsAt σ G t := ⟨hσ, (finite.image _).union (finite_range _), alike⟩
  have agree : Agree σ G t (z ∈ A) (z' ∈ A) :=
    h G (fun c hc => .of_mem (.inl ⟨c, hc, rfl⟩)) z z' fun i => .of_mem (.inr ⟨i, rfl⟩)
  exact (agree same).1

/-- Let `A` be constructible of size `g ≤ σ t` over constants that correspond to themselves at level
`t` (`SameFraction`). If the coordinates of `z` and `z'` correspond at level `t`, then the
statements `z ∈ A` and `z' ∈ A` agree at level `t + 3` (`Agree`). So membership in a constructible
set may occur in a formula that is transferred. -/
theorem agree_mem (hA : IsConstructibleOfSize g S A) (le : g ≤ σ t)
    (hS : ∀ c ∈ S, SameFraction σ G t c c)
    {z z' : κ → K} (hz : ∀ i, SameFraction σ G t (z i) (z' i)) :
    Agree σ G (t + 3) (z ∈ A) (z' ∈ A) := by
  intro h
  have sub : graphOn id S ∪ pairs z z' ⊆ {a | SameFraction σ G t a.1 a.2} :=
    union_subset (image_subset_iff.2 hS) (range_subset_iff.2 hz)
  -- The values of a small polynomial at the two points correspond, so they vanish together.
  have alike : SameSmallRelations g (graphOn id S ∪ pairs z z') := fun a ha =>
    have same : SameFraction σ G (t + 3) a.1 a.2 :=
      .of_mem_smallPolyValues_sameFraction (smallPolyValues_mono le sub ha)
    same.agree_eq_zero h
  exact hA.mem_iff_of_sameSmallRelations alike

end IsConstructibleOfSize

/-! ### The tactic -/

/-- Proves `SameFraction` or `Agree` at a level that ends in `+ numeral` by recursion on the
expression or formula, with the rules tagged `@[corresponds]`. Leaves are closed by hypotheses at
lower levels and over fewer pairs, and by a hypothesis that a set is `IsConstructibleOfSize`. The
premises of a hypothesis, such as `c ∈ S` for a constant, are closed by another hypothesis or by
`small`, and bounds on cardinalities by `small`. Vectors and matrices, and equations between them,
are read entry by entry. What it cannot prove is left as goals. -/
macro "corresponds" : tactic => `(tactic| focus
  repeat' first
    | with_reducible intro _
    | ((with_reducible show (_ : ℕ) ≤ _)
       solve | with_reducible assumption | omega | small)
    | (with_reducible apply SameFraction.mono
       (apply_assumption (transparency := .reducible) -exfalso -symm) <;>
         solve | assumption | apply_assumption (transparency := .reducible) -exfalso -symm | small
       with_reducible (repeat' first | exact Set.Subset.rfl | refine Set.Subset.trans ?_ ‹_›) <;>
         done
       omega)
    | with_reducible exact Agree.refl _
    | apply_assumption (transparency := .reducible) -exfalso -symm only
        using $(Lean.mkIdent `corresponds)
    | with_reducible first | apply Agree.forall_congr | apply IsConstructibleOfSize.agree_mem ‹_›
    | simp only [funext_iff, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Matrix.trace, Matrix.diag_apply,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply,
        Matrix.of_apply, Matrix.transpose_apply, Matrix.col_apply, Matrix.submatrix_apply,
        Matrix.one_apply, Matrix.zero_apply, Ring.lie_def, Pi.smul_apply, Pi.add_apply,
        Pi.sub_apply, Pi.zero_apply, Pi.single_apply, smul_eq_mul, Function.comp_apply, id_eq,
        Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_image, Set.mem_preimage])

/-- If the entries of two `m × m` matrices correspond at level `t`, and `m ≤ σ t`, then the entries
of their inverses correspond at level `t + 13`. The extra levels cover the determinants and the
division in Cramer's rule. -/
@[corresponds]
theorem SameFraction.inv_apply {m} {A : Matrix (Fin m) (Fin m) K} {A' : Matrix (Fin m) (Fin m) K'}
    (le : m ≤ σ t) (same : ∀ i j, SameFraction σ G t (A i j) (A' i j)) (i j) :
    SameFraction σ G (t + 13) (A⁻¹ i j) (A'⁻¹ i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.adjugate_apply]
  corresponds
  -- The entries of the last determinant are `0`, `1` or entries of the matrix.
  simp only [Matrix.updateRow_apply]
  corresponds

end Size

