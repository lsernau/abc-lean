import Lib.Curve.LowGenus.GenericPoint
import Lib.Pluricanonical.PlaneCurve
import New.Corollaries.RationalValues.HilbertIrreducibility
import New.Corollaries.RationalValues.LogForms

/-!
# No polynomial maps `ℚ²` bijectively onto `ℚ`

This main file of the folder proves a corollary of the short tangent theorem: no `f ∈ ℚ[x, y]` is a
bijection `ℚ² → ℚ` (`not_bijective_eval`, read by `Theorems.not_bijective_eval_rat`). The
glossary of the words made for this proof is in `LogForms`. Along an ultrafilter choose, in
this order: integers `tᵢ → ∞`; integers `mᵢ` that are *typical* (outside every set with
`O(N / √(log N))` elements up to `N`; the complements of these sets form the filter `coLandau`) and
so large that `h(tᵢ) = o(h(mᵢ))`; by surjectivity, points with `f(zᵢ) = tᵢ + 1 / mᵢ`; and the height
`L` of `(mᵢ, zᵢ)`. Then `z`, `m` and `t` lie in the field `K = Hyperrat L` of the families of
rationals of height `O(L)`, and `f` is still injective on `K²`. The unbounded `t` lies in the
subfield `k` of the *low* numbers, of height `o(L)`, and is transcendental over `ℚ`, so `f = t` is
the generic fibre.

If `f` is injective over the function field of a fibre, as it is over a subfield of `K`, then the
fibre has a single point over that field (`eq_of_specializesOver`), hence genus at least two
(`two_le_genus_of_forall_specializesOver`). So it carries two independent regular 1-forms, and the
plane two independent 2-forms with a simple pole along `f = t` (`one_lt_rank_pluriforms_plane`). But
an integral point that is generic over `k` makes all such forms proportional (`LogForms`). So the
fibres over low numbers have only low points (`mem_smallHeightField_of_aeval_mem`). As `L` is the
height of `(m, z)`, these numbers are not all low; hence neither `f(z)` nor `m` is. And `z` is not
generic, since `1 / (f(z) - t) = m` is an integer (`not_algebraicIndependent_of_inv_sub_mem`). Thus
`z` is algebraic over `k(f(z)) = k(m)`. By Hilbert's irreducibility theorem for a typical `m`, what
is algebraic over `k(m)` in `K` lies in `k(m)` (`IsTypical.hilbert_irreducibility`). So `z` is a
*rational section* of `f`, a point defined over `k(f(z))`, which an injective `f` cannot have
(`not_forall_mem_adjoin`).
-/

open Polynomial Filter Function IntermediateField Hyperrat BinaryValues FunctionField Curve

namespace RationalValues

-- The letter `L` denotes a field, except in `Hyperrat L` and `smallHeightField L`, where it is the
-- scale of the heights.
variable {f : MvPolynomial (Fin 2) ℚ} {W L M : Type} [Field W] [CharZero W] [Field L] [CharZero L]
  [Field M] [CharZero M]

variable (f L) in
/-- The polynomial `f ∈ ℚ[x, y]` is injective as a map `L² → L`, for a field `L` of characteristic
zero. The proof carries this property from `ℚ` to larger fields. -/
abbrev IsInjectiveOver : Prop := Injective fun z : Fin 2 → L ↦ f.aeval z

/-- If `f` is injective on `M²` and `L` embeds in `M`, then `f` is injective on `L²`. -/
theorem isInjectiveOver_of_ringHom (φ : L →+* M) (hf : IsInjectiveOver f M) :
    IsInjectiveOver f L := fun z w eq ↦
  φ.injective.comp_left (hf (by simp only [← φ.map_aeval, eq]))

/-- If `f` is injective on `ℚ²`, it is injective on `K²` for a field `K` of families of rational
numbers. -/
theorem isInjectiveOver_hyperrat {ι : Type} {U : Ultrafilter ι} (L : U.Scale)
    (hf : IsInjectiveOver f ℚ) : IsInjectiveOver f (Hyperrat L) := fun z w eq ↦ by
  have terms (z : Fin 2 → Hyperrat L) := coe_aeval (fun l ↦ coe_term (a := z l)) f
  have same_value : ∀ᶠ i in U, f.aeval (point z i) = f.aeval (point w i) :=
    (eq_iff (terms z) (terms w)).1 eq
  exact funext fun l ↦
    (eq_iff coe_term coe_term).2 (same_value.mono fun i same ↦ congrFun (hf same) l)

omit [CharZero W] [CharZero L] in
/-- A pair that is not generic over `W` is algebraic over `W(r)` for each of its transcendental
values `r = P(z)`. -/
theorem isAlgebraic_adjoin_of_not_algebraicIndependent [Algebra W L] {z : Fin 2 → L} {r : L}
    (dependent : ¬ AlgebraicIndependent W z) (hr : Transcendental W r)
    {P : MvPolynomial (Fin 2) W} (eq : P.aeval z = r) (l) : IsAlgebraic W⟮r⟯ (z l) :=
  by_contra fun free ↦ dependent <| Transcendental.algebraicIndependent_of_aeval_eq
    (r := AdjoinSimple.gen W r) (mt isAlgebraic_iff.1 hr) eq free

/-! ### Curves with a single point over their function field -/

section SinglePoint

variable [Algebra W L] {x : Fin 2 → L} {l : Fin 2}
  (alone : ∀ y : Fin 2 → L, SpecializesOver W x y → y = x)
  (hx : Transcendental W (x l))
include alone hx
omit [CharZero L]

/-- Let `W` have characteristic zero. Let the point `x` of the plane generate `L / W`, have a
transcendental coordinate and no other specialization over `W` in `L²`. Then `L` is a function field
of one variable. -/
theorem isFunctionField_of_forall_specializesOver (top : adjoin W (Set.range x) = ⊤) :
    IsFunctionField W L := by
  -- The point is algebraic over `W(x l)`, as a generic point of the plane specializes to `0`.
  have dependent : ¬ AlgebraicIndependent W x := fun generic ↦
    hx.ne_zero (congrFun (alone 0 (generic.specializesOver 0)) l).symm
  have algebraic (i) : IsAlgebraic W⟮x l⟯ (x i) :=
    isAlgebraic_adjoin_of_not_algebraicIndependent dependent hx (MvPolynomial.aeval_X x l) i
  have : Algebra.IsAlgebraic W⟮x l⟯ L :=
    W⟮x l⟯.toSubalgebra.isAlgebraic_of_adjoin_eq_top top (Set.forall_mem_range.2 algebraic)
  have : Algebra.EssFiniteType W L := .of_adjoin_eq_top (Set.finite_range x) top
  exact .of_trdeg_eq_one (trdeg_eq_one_of_isAlgebraic_adjoin hx)

/-- **A curve with a single point over its own function field has genus at least two.** Let `L` be a
function field of one variable with exact field of constants `W` of characteristic zero, and
`x ∈ L²` a point with a transcendental coordinate and no other specialization over `W` in `L²`. Then
`L` has genus at least two. On an elliptic curve the negative of the generic point is a second
point. A fibre of a polynomial that is injective on `L²`, for the fibre's own function field `L`, is
such a curve (`eq_of_specializesOver`; Sawin, see Bresciani 2021, §4). -/
theorem two_le_genus_of_forall_specializesOver [IsIntegrallyClosedIn W L] [IsFunctionField W L] :
    2 ≤ genus W L := by
  by_contra! genus_lt
  obtain ⟨y, specializes : SpecializesOver W x y, ne : y l ≠ x l⟩ :=
    exists_specializesOver_and_ne (Nat.le_of_lt_succ genus_lt) (.id W L) hx
  exact ne (congrFun (alone y specializes) l)

/-- **Two independent regular forms.** Let `W` have characteristic zero, and let `L / W` be the
function field of the plane curve with the generic point `x`, whose coordinate `xₗ` is
transcendental. Let `x` be the only point of this curve over `L`, so that its genus is at least two.
Then the regular forms `a dxₗ` make up a space of dimension at least two over `W`. -/
theorem one_lt_rank_pluriforms_curve (top : adjoin W (Set.range x) = ⊤) :
    1 < Module.rank W (pluriforms W (fun _ : Fin 1 ↦ x l) 1) := by
  -- Over its exact field of constants `C` the curve has genus at least two.
  let C := algebraicClosure W L
  have moves : Transcendental C (x l) := hx.extendScalars C
  replace alone (y) (specializes : SpecializesOver C x y) : y = x :=
    alone y (specializes.restrictScalars W)
  have : IsFunctionField C L :=
    isFunctionField_of_forall_specializesOver alone moves (adjoin_eq_top_of_adjoin_eq_top W top)
  have curve : 2 ≤ Module.finrank C (pluricanonical C (x l) 1) := by
    rw [finrank_pluricanonical_one moves.diff_ne_zero]
    exact two_le_genus_of_forall_specializesOver alone moves
  rw [pluricanonical_eq_pluriforms moves.diff_ne_zero] at curve
  -- Its regular forms are regular over `W` too, since vector fields over `W` vanish on `C`.
  have kills (δ : Derivation W L L) (c : C) : δ c = 0 :=
    δ.apply_eq_zero_of_mem_algebraicClosure c.2
  have regular : (pluriforms C (fun _ : Fin 1 ↦ x l) 1).restrictScalars W ≤ pluriforms W _ 1 :=
    fun _ ha O hO δ ↦ ha O hO.extendScalars fun i ↦ (δ i).extendScalars C (kills _)
  calc 1 < Module.rank C _ := Module.one_lt_rank_of_one_lt_finrank curve
    _ ≤ Module.rank W _ := Module.rank_top_le_rank_of_isScalarTower W C _
    _ ≤ _ := Submodule.rank_mono regular

end SinglePoint

/-! ### The fibres -/

section Fibres

variable [Algebra W L] (hf : IsInjectiveOver f L)
include hf

/-- An injective polynomial is not constant on a vertical line: for `a` in a subfield `W` of `L`
there is a polynomial `P` of positive degree over `W` such that `f(x, y) = P(y)` at all points with
`x = a`, over all extensions of `W`. -/
theorem exists_natDegree_ne_zero (a : W) :
    ∃ P : W[X], P.natDegree ≠ 0 ∧ ∀ {A : Type} [Field A] [CharZero A] [Algebra W A] (z : Fin 2 → A),
      z 0 = algebraMap W A a → f.aeval z = aeval (z 1) P := by
  let P : W[X] := f.aeval ![C a, X]
  have value {A : Type} [Field A] [CharZero A] [Algebra W A] (z : Fin 2 → A)
      (hz : z 0 = algebraMap W A a) : f.aeval z = aeval (z 1) P :=
    (congrArg (f.aeval ·) (List.ofFn_inj.1 (by simp [hz]))).trans
      (MvPolynomial.comp_aeval_apply _ ((aeval (z 1)).restrictScalars ℚ) f).symm
  refine ⟨P, fun constant ↦ ?_, value⟩
  have same : f.aeval ![algebraMap W L a, 0] = f.aeval ![algebraMap W L a, 1] := by
    rw [value _ rfl, value _ rfl, eq_C_of_natDegree_eq_zero constant, aeval_C, aeval_C]
  simpa using hf same

/-- An injective polynomial has no rational section: if `f` is injective on `L²`, and `t = f(z)` is
transcendental over a subfield `W`, then not both coordinates of `z` lie in `W(t)`. -/
theorem not_forall_mem_adjoin {z : Fin 2 → L} (ht : Transcendental W (f.aeval z)) :
    ¬ ∀ l, z l ∈ W⟮f.aeval z⟯ := fun mem ↦ by
  -- Take a constant `c ≠ z₀` and substitute `f(c, t)` for `t`: the section passes through `(c, t)`.
  let t := f.aeval z
  let x (l) : W⟮t⟯ := ⟨z l, mem l⟩
  have hx : AdjoinSimple.gen W t = f.aeval x :=
    Subtype.ext (W⟮t⟯.val.toRingHom.map_aeval x f).symm
  obtain ⟨c, hc⟩ : ∃ c, algebraMap W L c ≠ z 0 := (algebraMap W L).injective.exists_ne _
  -- The substitution `τ` is `W(t) ≅ W(X) ≅ W(r)`, where `r = f(c, t)` is transcendental.
  let r := f.aeval ![algebraMap W L c, t]
  obtain ⟨P, nonconstant, value⟩ := exists_natDegree_ne_zero hf c
  have hr : r = aeval t P := value _ rfl
  have moves : Transcendental W r := hr ▸ ht.aeval P nonconstant (by aesop)
  let e := (RatFunc.algEquivOfTranscendental t ht).symm.trans
    (RatFunc.algEquivOfTranscendental r moves)
  let τ : W⟮t⟯ →ₐ[W] L := W⟮r⟯.val.comp e
  have hτ : τ (f.aeval x) = r := by simp [τ, e, ← hx]
  have passes : τ ∘ x = ![algebraMap W L c, t] :=
    hf ((τ.toRingHom.map_aeval x f).symm.trans hτ)
  -- So the abscissa of the section is `c`.
  have same : algebraMap W _ c = x 0 := τ.injective (by simpa using (congrFun passes 0).symm)
  exact hc (congrArg Subtype.val same)

variable {s : W} {x : Fin 2 → L}

/-- A point `x ∈ L²` with a constant value `f(x) = s ∈ W` has no other specialization over `W` in
`L²`, since a specialization lies on the same fibre of the injective `f`. -/
theorem eq_of_specializesOver (eq : f.aeval x = algebraMap W L s) (y : Fin 2 → L)
    (specializes : SpecializesOver W x y) : y = x := by
  -- The equation `G = f - s` of the fibre vanishes at `x`, hence at `y`.
  let G := f.map (algebraMap ℚ W) - .C s
  have root_iff (z : Fin 2 → L) : G.aeval z = 0 ↔ f.aeval z = algebraMap W L s := by
    simp [G, sub_eq_zero, MvPolynomial.aeval_map_algebraMap]
  have root : G.aeval y = 0 := specializes G ((root_iff x).2 eq)
  exact hf (((root_iff y).1 root).trans eq.symm)

/-- **Two forms on the plane with a simple pole along the generic fibre.** Let `W = ℚ(t)` with `t`
transcendental, and let `L` be the function field of the plane over `W`, with the transcendence
basis `x`. Let `f` be injective on `L²`, so that the fibre `f = t` has genus at least two. Then the
forms `R dx₀ ∧ dx₁` with at most simple poles along this fibre and no other poles (`pluriforms`)
make up a space of dimension at least two. -/
theorem one_lt_rank_pluriforms_plane [Algebra.EssFiniteType W L] {t : W}
    (ht : Transcendental ℚ t) (top : ℚ⟮t⟯ = ⊤) (basis : IsTranscendenceBasis W x) :
    1 < Module.rank W (pluriforms W x 1 {O | (f.aeval x - algebraMap W L t)⁻¹ ∉ O}) := by
  -- Over the field `B = W(ξ)` of the line, with `ξ = x₀`, the fibre has the equation `P = 0`.
  let B := W⟮x 0⟯
  let ξ : B := AdjoinSimple.gen W (x 0)
  have hξ : Transcendental W ξ := mt isAlgebraic_iff.1 (basis.1.transcendental 0)
  have line : W⟮ξ⟯ = ⊤ := adjoin_gen_eq_top W (x 0)
  obtain ⟨Q, nonconstant, value⟩ := exists_natDegree_ne_zero hf ξ
  let P := Q - C (algebraMap W B t)
  have pos : P.natDegree ≠ 0 := by simpa [P]
  -- Adjoin a root `y'`. The point `p = (ξ, y')` of the fibre generates `E = B(y')`.
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure B) P
    (degree_ne_of_natDegree_ne pos)
  let E := B⟮η⟯
  let y' : E := AdjoinSimple.gen B η
  have primitive : B⟮y'⟯ = ⊤ := adjoin_gen_eq_top B η
  have root : aeval y' P = 0 := Subtype.ext ((AdjoinSimple.coe_aeval_gen_apply B η P).trans hη)
  let p := ![algebraMap B E ξ, y']
  have on_fibre : f.aeval p = algebraMap W E t := by simpa [P, value p rfl, sub_eq_zero] using! root
  have moves : Transcendental W (p 0) := (transcendental_algebraMap_iff (RingHom.injective _)).2 hξ
  have generates : adjoin W (Set.range p) = ⊤ := by
    simpa [p] using! adjoin_image_union_eq_top line primitive
  -- Over `ℚ` it is generic, as `x` is, and generates `t = f(p)`. So `E` embeds in `L`, `f` is
  -- injective on `E²`, and `p` has no other specialization there.
  have hp : AlgebraicIndependent ℚ p := ht.algebraicIndependent_of_aeval_eq on_fibre moves
  have hx : AlgebraicIndependent ℚ x := basis.1.restrictScalars (algebraMap ℚ W).injective
  have t_mem : f.aeval p ∈ adjoin ℚ (Set.range p) :=
    algebra_adjoin_le_adjoin _ _ (by simp [Algebra.adjoin_range_eq_range_aeval])
  have rational : adjoin ℚ (Set.range p) = ⊤ := by
    rw [eq_top_iff, ← adjoin_image_union_eq_top top generates, adjoin_le_iff]
    exact Set.union_subset (by simpa [← on_fibre]) (subset_adjoin ..)
  obtain ⟨j : E →ₐ[ℚ] L, -⟩ :=
    (hp.specializesOver x).exists_algHom_comp_eq (hx.specializesOver p) rational
  have alone : ∀ y, SpecializesOver W p y → y = p :=
    eq_of_specializesOver (isInjectiveOver_of_ringHom j.toRingHom hf) on_fibre
  -- So the fibre is a curve over the line, and has two independent regular forms.
  have : IsFunctionField W E := isFunctionField_of_forall_specializesOver alone moves generates
  have curve : IsTranscendenceBasis W fun _ : Fin 1 ↦ p 0 :=
    moves.isTranscendenceBasis _ (IsFunctionField.trdeg_eq W E)
  have forms : 1 < Module.rank W (pluriforms W (fun _ : Fin 1 ↦ p 0) 1) :=
    one_lt_rank_pluriforms_curve alone moves generates
  -- Lift them to the plane with the coordinates `ξ`, `x₁`, where `P(x₁) = f(x) - t`.
  have free : Transcendental B (x 1) := by
    rw [transcendental_adjoin_iff, ← Set.image_singleton]
    exact basis.1.transcendental_adjoin (by simp)
  have equation : f.aeval x - algebraMap W L t = aeval (x 1) P := by
    simp [P, value x rfl, ← IsScalarTower.algebraMap_apply]
  rw [equation]
  exact forms.trans_le <| rank_pluriforms_curve_le_plane curve line rfl basis root free
    (ne_zero_of_natDegree_gt pos.pos) primitive

end Fibres

/-! ### Points over the field of the families of bounded height -/

section Families

variable {ι : Type} {U : Ultrafilter ι} {L : U.Scale} {z : Fin 2 → Hyperrat L}
  (injective : IsInjectiveOver f (Hyperrat L))
include injective

/-- **A height bound for the points of the fibres.** Let `z` be a family of rational points `zᵢ` of
height `O(Lᵢ)`, where `Lᵢ → ∞` along an ultrafilter, and let `f` be injective on such families. If
the values `f(zᵢ)` have height `o(Lᵢ)`, that is, lie in `smallHeightField L`, so have the `zᵢ`. This
is an analogue of Mordell's conjecture: a point of larger height would be the generic point of a
fibre of genus at least two. -/
theorem mem_smallHeightField_of_aeval_mem (low : f.aeval z ∈ smallHeightField L) (l) :
    z l ∈ smallHeightField L := by
  -- Otherwise `E = k(z)` is the function field of a fibre over `k`.
  by_contra high
  let k := smallHeightField L
  let E := adjoin k (Set.range z)
  let p (l) : E := ⟨z l, subset_adjoin _ _ ⟨l, rfl⟩⟩
  have free : Transcendental k (z l) := mt mem_smallHeightField_of_isAlgebraic high
  have moves : Transcendental k (p l) := mt isAlgebraic_iff.1 free
  have on_fibre : f.aeval p = algebraMap k E ⟨_, low⟩ :=
    Subtype.ext (E.val.toRingHom.map_aeval p f)
  have alone : ∀ y, SpecializesOver k p y → y = p :=
    eq_of_specializesOver (isInjectiveOver_of_ringHom E.val.toRingHom injective) on_fibre
  have top := adjoin_range_coord_eq_top k z
  have : IsFunctionField k E := isFunctionField_of_forall_specializesOver alone moves top
  -- As `z` is a generic point of the curve over `k`, its regular forms make up a space of dimension
  -- at most one (take the empty boundary, `g = 0`). But two of them are independent.
  have basis : IsTranscendenceBasis k fun _ : Fin 1 ↦ p l :=
    moves.isTranscendenceBasis _ (IsFunctionField.trdeg_eq k E)
  have generic : AlgebraicIndependent k fun _ : Fin 1 ↦ z l :=
    algebraicIndependent_unique_type_iff.2 free
  have at_most_one := rank_pluriforms_le_one (g := 0) basis E.val generic (by simp)
    fun a low ↦ ⟨⟨a, low⟩, rfl⟩
  exact at_most_one.not_gt <| (one_lt_rank_pluriforms_curve alone moves top).trans_le
    (Submodule.rank_mono (pluriforms_mono (by simp)))

/-- **Integral points off a general fibre are not generic.** Let `z` be a family of rational points
`zᵢ` of height `O(Lᵢ)`, and let `f` be injective on such families. Let `k` be the field of the
families of height `o(L)`, and `t ∈ k` transcendental. Let `z` be almost integral off the fibre
`f = t`: the denominators of the rationals `1 / (f(zᵢ) - tᵢ)` have height `o(Lᵢ)`. Then the
coordinates of `z` are algebraically dependent over `k`. -/
theorem not_algebraicIndependent_of_inv_sub_mem {t : smallHeightField L} (ht : Transcendental ℚ t)
    (near : (f.aeval z - t)⁻¹ ∈ smallDenominatorRing L) :
    ¬ AlgebraicIndependent (smallHeightField L) z := fun generic ↦ by
  -- Otherwise `M = F(z)` is the function field of the plane over `F = ℚ(t)`.
  let F := ℚ⟮t⟯
  let M := adjoin F (Set.range z)
  let x (l) : M := ⟨z l, subset_adjoin _ _ ⟨l, rfl⟩⟩
  have free : AlgebraicIndependent F z := generic.restrictScalars (RingHom.injective _)
  have basis : IsTranscendenceBasis F x :=
    isTranscendenceBasis_of_isAlgebraic free fun _ ↦ .of_mem
  -- The point is integral off the poles of `g = 1 / (f - t)`, and `F(z) ∩ k = F`.
  let τ : F := AdjoinSimple.gen ℚ t
  let g : M := (f.aeval x - algebraMap F M τ)⁻¹
  have value : (f.aeval x : M) = f.aeval z := M.val.toRingHom.map_aeval x f
  have integral : M.val g ∈ smallDenominatorRing L := by simpa [g, value] using! near
  have constants (a : M) (low : ↑a ∈ smallHeightField L) : a ∈ Set.range (algebraMap F M) := by
    obtain ⟨c, eq⟩ := generic.mem_range_of_mem_adjoin_range (k := F) (a := ⟨a, low⟩) a.2
    exact ⟨c, Subtype.ext (congrArg Subtype.val eq :)⟩
  -- So the forms with simple poles only there make up a space of dimension at most one.
  have at_most_one := rank_pluriforms_le_one basis M.val generic integral constants
  -- But two of them are independent, as `f` is injective on `M²` and `τ` generates `F`.
  have on_M : IsInjectiveOver f M := isInjectiveOver_of_ringHom M.val.toRingHom injective
  have at_least_two := one_lt_rank_pluriforms_plane (t := τ) on_M (mt isAlgebraic_iff.1 ht)
    (adjoin_gen_eq_top ℚ t) basis
  exact at_most_one.not_gt at_least_two

end Families

/-! ### The theorem -/

open Asymptotics NumberField in
/-- Along some ultrafilter on the pairs `(t, m)` of natural numbers, `t` leaves every finite set,
`m` leaves every set with `O(N / √(log N))` elements up to `N`, and the height of `t` is small
against that of `m`. -/
theorem exists_tendsto_coLandau_and_isLittleO : ∃ U : Ultrafilter (ℕ × ℕ),
    Tendsto (·.1 : ℕ × ℕ → ℚ) U cofinite ∧ Tendsto (·.2 : ℕ × ℕ → ℚ) U coLandau ∧
      (fun i : ℕ × ℕ ↦ absLogHeight₁ (i.1 : ℚ)) =o[U] fun i ↦ absLogHeight₁ (i.2 : ℚ) := by
  -- Take both numbers along an ultrafilter `V` that leaves these sets: first `t`, then `m`.
  obtain ⟨V, leaves, -⟩ := exists_tendsto_coLandau fun few ↦
    few.not_range_natCast_subset Set.image_univ.ge
  have infinite := leaves.mono_right coLandau_le_cofinite
  obtain ⟨U, eq⟩ : ∃ U : Ultrafilter (ℕ × ℕ), U.1 = V.1.curry V.1 :=
    ⟨V.bind fun t ↦ V.map (t, ·), rfl⟩
  use U
  rw [eq]
  refine ⟨infinite.comp (tendsto_fst.mono_left curry_le_prod),
    leaves.comp (tendsto_snd.mono_left curry_le_prod), .of_bound fun c pos ↦ ?_⟩
  -- The height of `m` tends to infinity by Northcott's theorem. So for each `t` the constant `h(t)`
  -- is small against it.
  have northcott : Tendsto (absLogHeight₁ : ℚ → ℝ) cofinite atTop :=
    (northcott_iff_tendsto _).1 ⟨finite_setOf_absLogHeight₁_le ℚ⟩
  refine eventually_curry_iff.2 (.of_forall fun t ↦ ?_)
  have small : (fun _ ↦ absLogHeight₁ (t : ℚ)) =o[V] fun m : ℕ ↦ absLogHeight₁ (m : ℚ) :=
    (isLittleO_const_id_atTop _).comp_tendsto (northcott.comp infinite)
  exact small.bound pos

/-- **No polynomial maps `ℚ²` bijectively onto `ℚ`.** For every `f ∈ ℚ[x, y]` the map
`(x, y) ↦ f(x, y)` from `ℚ × ℚ` to `ℚ` is not bijective. -/
theorem not_bijective_eval (f : MvPolynomial (Fin 2) ℚ) :
    ¬ Bijective fun z : ℚ × ℚ ↦ f.eval ![z.1, z.2] := by
  -- Solve `f(z) = t + 1 / m` with `t` in the field `k` of the low numbers and `m` typical. We show
  -- that `z` is defined over `k(f(z))`, though an injective `f` has no section.
  intro bijective
  obtain ⟨injective_rat, surjective⟩ : Bijective fun z : Fin 2 → ℚ ↦ f.aeval z :=
    ((finTwoArrowEquiv ℚ).symm.bijective_comp _).1 bijective
  obtain ⟨U, large, leaves, slow⟩ := exists_tendsto_coLandau_and_isLittleO
  choose y (value : ∀ i : ℕ × ℕ, f.aeval (y i) = i.1 + (i.2 : ℚ)⁻¹) using fun i ↦ surjective _
  -- Let `L` be the height of the triples `(i.2, y i)`, which leave every finite set as `i.2` does.
  -- They are the terms of a triple `w = (m, z)` that is not low, while the much smaller `i.1` are
  -- the terms of a low number `t`.
  let triple : Option (Fin 2) → ℕ × ℕ → ℚ := (Option.elim · (·.2) (flip y))
  have escapes : Tendsto (fun i ↦ (triple · i)) U cofinite := .of_tendsto_comp
    (g := Function.eval none) (leaves.mono_right coLandau_le_cofinite) (comap_cofinite_le _)
  obtain ⟨L, w, at_w : ∀ o, triple o = (w o).1, o, high : w o ∉ smallHeightField L⟩ :=
    exists_notMem_smallHeightField escapes
  let k := smallHeightField L
  let m : Hyperrat L := w none
  let z : Fin 2 → Hyperrat L := w ∘ some
  -- Here `x = a.1` says that the sequence `x` represents the number `a`.
  have at_m : (·.2 : ℕ × ℕ → ℚ) = m.1 := at_w none
  have at_value : (fun i ↦ f.aeval (y i)) = (f.aeval z).1 := coe_aeval (at_w <| some ·) f
  obtain ⟨t, at_t⟩ : ∃ t : k, (·.1 : ℕ × ℕ → ℚ) = (t : Hyperrat L).1 :=
    exists_smallHeightField_of_isLittleO (slow.trans_isBigO (isBigO_of_coe_eq at_m))
  -- Properties of the terms pass to the numbers.
  have at_sum : (fun i : ℕ × ℕ ↦ i.1 + (i.2 : ℚ)⁻¹) = (t + m⁻¹ : Hyperrat L).1 :=
    congr($at_t + ($at_m)⁻¹)
  have eq : f.aeval z = t + m⁻¹ := (eq_iff at_value at_sum).2 (.of_forall value)
  have typical : IsTypical m :=
    ⟨integers_le_smallDenominatorRing ⟨(·.2), at_m⟩, leaves.congr' (term_eq at_m)⟩
  have injective : IsInjectiveOver f (Hyperrat L) := isInjectiveOver_hyperrat L injective_rat
  have ht : Transcendental ℚ t := mt isAlgebraic_iff.1 (transcendental_of_tendsto at_t large)
  -- If `f(z)` were low, so would be `m` and `z`. Hence neither `f(z)` nor `m` is low.
  have low_iff : f.aeval z ∈ k ↔ m ∈ k := by rw [eq, add_mem_cancel_left t.2, inv_mem_iff]
  have value_high : f.aeval z ∉ k := fun low ↦ high <| match o with
    | none => low_iff.1 low
    | some l => mem_smallHeightField_of_aeval_mem injective low l
  -- So `f(z)` is transcendental over `k`. As `z` is not generic, it is algebraic over `k(f(z))`.
  have transcendental : Transcendental k (f.aeval z) :=
    mt mem_smallHeightField_of_isAlgebraic value_high
  have dependent : ¬ AlgebraicIndependent k z :=
    not_algebraicIndependent_of_inv_sub_mem injective ht (by simpa [eq] using typical.mem)
  have algebraic (l) : IsAlgebraic k⟮f.aeval z⟯ (z l) :=
    isAlgebraic_adjoin_of_not_algebraicIndependent dependent transcendental
      (MvPolynomial.aeval_map_algebraMap k z f) l
  -- By Hilbert's theorem its coordinates lie in `k(m) = k(f(z))`. So `z` is a section of `f`.
  have same : k⟮f.aeval z⟯ = k⟮m⟯ := by
    rw [show f.aeval z = m⁻¹ + algebraMap k _ t from eq.trans (add_comm ..),
      adjoin_simple_add_algebraMap, adjoin_simple_inv]
  refine not_forall_mem_adjoin injective transcendental fun l ↦ ?_
  rw [same] at algebraic ⊢
  exact typical.hilbert_irreducibility (mt low_iff.2 value_high) (algebraic l)

end RationalValues

