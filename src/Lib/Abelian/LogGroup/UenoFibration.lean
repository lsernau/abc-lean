import Lib.Curve.Defs
import Lib.Birational.Canonical
import Lib.Abelian.LogGroup.LogDeriv
import Lib.Valuation.Place.SpecializationExtension

/-!
# The Ueno fibration of a subvariety of a commutative group, by jets

This file fibres a subvariety of a group variety into cosets, and proves the bound for poles behind
the classical fact that the base has many logarithmic pluricanonical forms. `G` is a commutative
group variety with invariant logarithmic one-forms `ω` over `k` of characteristic zero, `P ∈ G(L)`
is the generic point of the subvariety, and `D` is a basis of the `n` derivations of `L / k`, as a
rule a dual frame: dual to `n` of the forms. The jets are the values `ω(P)(D j)` and their iterated
`D`-derivatives. The jet field `C`, the function field of the base, consists of the elements of `L`
algebraic over the jets of order at most `n`.

As the `D j` preserve `C` and `ω(P)(D j) ∈ C`, the point `P` is a primitive over `C` in Kolchin's
sense. For any field with these two properties that is algebraically closed in `L`, the difference
of two independent copies of `P` over `C` is a generic point of a subgroup `H`, and `a + H` lies in
the subvariety if the second copy specializes to `a` (`exists_addSubgroup_coset_specializes`). If
the `ω(P)(D j)` are constant, the field of constants serves, and a subvariety of positive dimension
is a union of infinite cosets. If the forms are closed, a power of a nonzero `L`-multiple of a
top-degree form of the base clears the poles of the jets of order at most `n` on regular vector
fields (`IsDualFrame.exists_mul_jacobian_pow_mul_mem`, a form of Ueno's theorem). All three are used
for the effective Faltings theorem in `New.Faltings.Cosets`.

Reference: Abramovich, Subvarieties of semiabelian varieties, 1994, Thm 3 and §2; Kolchin, Algebraic
groups and algebraic dependence, 1968.
-/

open Module Set IntermediateField FunctionField Function Matrix

variable {k E L M ι σ : Type} [Field k] [Field E] [Field L] [Field M] [Algebra k E] [Algebra k L]
  [Algebra k M]

variable (k E L M) in
/-- A field `L ⊇ k` that is algebraically closed in `M` holds each algebraic extension `E` of `k` in
`M`. -/
theorem IsIntegrallyClosedIn.exists_isScalarTower [Algebra.IsAlgebraic k E] [Algebra E M]
    [IsScalarTower k E M] [Algebra L M] [IsScalarTower k L M] [IsIntegrallyClosedIn L M] :
    ∃ (_ : Algebra E L) (_ : IsScalarTower k E L), IsScalarTower E L M := by
  -- The image of `E` in `M` is integral over `L`, so it lies in `L`.
  obtain ⟨f, hf⟩ := (IsScalarTower.toAlgHom k L M).exists_comp_eq_of_forall_mem_range
    (algebraMap L M).injective (IsScalarTower.toAlgHom k E M) fun c ↦
      IsIntegrallyClosedIn.isIntegral_iff.1
        (Algebra.IsIntegral.isIntegral (R := k) c).algebraMap.tower_top
  algebraize [f.toRingHom]
  exact ⟨_, .of_algHom f, .of_algebraMap_eq fun c ↦ (hf c).symm⟩

/-- Let `E` be an algebraic closure of `k`, and `M` an algebraically closed field over `k`. If a
tuple `x` in `M` specializes over `k` to a tuple `y` in `E`, it does so over `E` for some
`k`-embedding of `E` in `M`. -/
theorem SpecializesOver.exists_algebra [IsAlgClosed E] [IsAlgClosed M] [Algebra.IsAlgebraic k E]
    {x : ι → M} {y : ι → E} (h : SpecializesOver k x y) :
    ∃ (_ : Algebra E M) (_ : IsScalarTower k E M), SpecializesOver E x y := by
  -- It does so over the algebraic closure `C` of `k` in `M`, for some embedding of `C` in `E`.
  let C := algebraicClosure k M
  obtain ⟨_, _, over_C⟩ := h.exists_algebra_values C
  -- As `C` is algebraically closed, it is all of `E`. So `E` embeds in `M` through `C`.
  obtain ⟨_, _, _ : IsScalarTower E C E⟩ := IsIntegrallyClosedIn.exists_isScalarTower k E C E
  let j : E →ₐ[k] M := C.val.comp (IsScalarTower.toAlgHom k E C)
  algebraize [j.toRingHom]
  have : IsScalarTower E C M := .of_algebraMap_eq fun _ ↦ rfl
  exact ⟨_, .of_algHom j, over_C.restrictScalars E⟩

namespace Faltings.GroupWithLogForms.Point

variable [CharZero k] {r : ℕ} {G : GroupWithLogForms k r}

/-- **A constant point specializes over the larger field.** Let `k ⊆ L ⊆ M`, and let every
derivation of `L / k` extend to one of `M` for which the point `R` is constant: its logarithmic
derivative is zero. A specialization of `R` over an algebraically closed field `E` between `k` and
`M` is one over `L`. -/
theorem Specializes.extendScalars_of_forall_derivation_extends [IsAlgClosed E] [Algebra E M]
    [IsScalarTower k E M] [Algebra L M] [IsScalarTower k L M] {R c : G.Point M}
    (h : R.Specializes E c)
    (extend : ∀ δ : Derivation k L L, ∃ w : Derivation k M M, w.Extends δ ∧ G.logDeriv R w = 0) :
    R.Specializes L c := by
  -- The field `K` of constants of `L` lies in `E`. If `z` are coordinates of `R`, then `K(z)` and
  -- `L` are linearly disjoint over `K`.
  let K := algebraicClosure k L
  obtain ⟨_, -, _ : IsScalarTower K E M⟩ := IsIntegrallyClosedIn.exists_isScalarTower k K E M
  obtain ⟨_, z, y, hz, hy, over_K : SpecializesOver K z y⟩ :=
    (h.restrictScalars K).exists_specializesOver
  have disjoint : (adjoin K (range z)).LinearDisjoint L := by
    refine linearDisjoint_of_forall_derivation_extends (R := k) fun δ ↦ ?_
    obtain ⟨w, extension, zero⟩ := extend (δ.restrictScalars k)
    have on_K (a : K) : w (algebraMap K M a) = 0 :=
      (extension a).trans (by simpa using δ.map_algebraMap a)
    have on_z (l) : w (z l) = 0 := hz.apply_eq_zero_of_logDeriv_eq_zero zero l
    exact ⟨w, extension,
      fun _ ↦ (w.extendScalars K on_K).apply_eq_zero_of_mem_adjoin (forall_mem_range.2 on_z)⟩
  -- So the specialization of `z` over `K` is one over `L`.
  exact specializes_of_specializesOver hz.hasCoordinates hy
    (over_K.extendScalars_of_linearDisjoint disjoint)

/-! ### The difference of two independent copies -/

variable [Fintype ι] {P : G.Point L} {D : Basis ι L (Derivation k L L)}
  {o : Fin (r + 1)} {x : Fin (r + 1) → L}

section Copies

variable {C : IntermediateField k L} [Algebra C M] [IsScalarTower k C M] {χ : Fin 2 → L →ₐ[C] M}
  (free : IsFreeFamily C χ) (primitive : P.IsPrimitiveOver D C)
include free primitive

/-- **Two primitives differ by a constant** (Kolchin). Let `P` be a primitive over `C`
(`IsPrimitiveOver`), and let `χ 0`, `χ 1` be embeddings of `L` with algebraically disjoint images
over `C`. Each derivation `δ` of `L` extends along `χ 1` to a derivation of `M` for which the
difference of the two copies of `P` is constant: its logarithmic derivative is zero. -/
theorem exists_logDeriv_sub_eq_zero (δ : Derivation k L L) : ∃ w : Derivation k M M,
    (∀ a, w (χ 1 a) = χ 1 (δ a)) ∧ G.logDeriv (P.map (χ 0) - P.map (χ 1)) w = 0 := by
  -- Each `D l` extends along both embeddings to one derivation `Δ l`. It annihilates the
  -- difference, as the embeddings agree on the values of the forms on `D l`.
  choose Δ acts using fun l ↦ free.exists_extension fun _ ↦ primitive.apply_mem l
  have agree (l) : χ 0 ∘ G.logDeriv P (D l) = χ 1 ∘ G.logDeriv P (D l) := funext fun a ↦
    have mem := primitive.logDeriv_mem l a
    ((χ 0).commutes ⟨_, mem⟩).trans ((χ 1).commutes ⟨_, mem⟩).symm
  have constant (l) : G.logDeriv (P.map (χ 0) - P.map (χ 1)) (Δ l) = 0 := by
    simp [P.logDeriv_map _ (acts l _), agree]
  -- Combine the `Δ l` with the coordinates of `δ`, in which the logarithmic derivative is linear.
  exact ⟨∑ l, χ 1 (D.repr δ l) • Δ l, by simp [acts, D.derivation_apply_eq_sum_repr_mul δ],
    (map_sum (isLinearMap_logDeriv _).mk' ..).trans (by simp [constant, -map_sub])⟩

/-! ### The fibres are cosets -/

variable [Algebra E M] [IsScalarTower k E M]

/-- **Translates of a generic point of the fibre.** Let `P` be a primitive over `C`: the basis `D`
of derivations preserves `C`, and the values of the forms on it lie in `C`. The fibre, the locus of
`P` over `C`, consists of the specializations of `P` over `C`, such as its copies `χ i P` under two
embeddings with algebraically disjoint images over `C`. If their difference specializes to `c` over
an algebraically closed field `E` between `k` and `M`, then the translate `χ 1 P + c` lies on the
fibre. -/
theorem specializes_translate [IsAlgClosed E] {c : G.Point M}
    (hc : (P.map (χ 0) - P.map (χ 1)).Specializes E c) :
    P.Specializes C (P.map (χ 1) + c) := by
  -- Regard `χ 1` as an inclusion, so that the second copy is the point `P` over `L`. Each
  -- derivation of `L` extends to one for which the difference is constant, so the difference
  -- specializes over `L`; translate by `P`.
  algebraize [(χ 1).toRingHom]
  have : IsScalarTower k L M := .of_algHom ((χ 1).restrictScalars k)
  have over_L : (P.map (χ 0) - P.map (χ 1)).Specializes L c :=
    hc.extendScalars_of_forall_derivation_extends (exists_logDeriv_sub_eq_zero free primitive)
  have constant : (-P).Specializes L ((-P).map (χ 1)) := ((-P).specializes_map (Algebra.ofId L M)).1
  have translate : (P.map (χ 0)).Specializes L (P.map (χ 1) + c) := by
    simpa [add_comm] using over_L.sub constant constant
  exact (P.specializes_map (χ 0)).1.trans (translate.restrictScalars _)

variable [Algebra.IsAlgebraic k E] [IsIntegrallyClosedIn C L]

omit [Fintype ι] primitive in
/-- Let `C` be algebraically closed in `L`. The difference of two independent copies `χ i P`
specializes to the difference of any two points of the fibre (specializations of `P` over `C`). This
holds over each algebraic extension `E` of `k`. -/
theorem sub_specializes_of_mem_fibre {R S : G.Point M} (hR : P.Specializes C R)
    (hS : P.Specializes C S) : (P.map (χ 0) - P.map (χ 1)).Specializes E (R - S) := by
  -- The copies stay independent over the algebraic closure `F ⊇ E` of `C`.
  let F := algebraicClosure C M
  obtain ⟨_, -, _ : IsScalarTower E F M⟩ := IsIntegrallyClosedIn.exists_isScalarTower k E F M
  have free_F : IsFreeFamily F χ := fun _ _ hz ↦ (free hz).algebraicClosure
  -- Coordinates `x`, `x'` of `P` specialize over `C` to coordinates `y` of `R` and `y'` of `S`.
  obtain ⟨o, x, y, hx : P.InChart o x, hy, to_R⟩ := hR.exists_specializesOver
  obtain ⟨o', x', y', hx' : P.InChart o' x', hy', to_S⟩ := hS.exists_specializesOver
  have each : ∀ i, SpecializesOver C (![x, x'] i) (![y, y'] i) := Fin.forall_fin_two.2 ⟨to_R, to_S⟩
  -- By independence, the two specializations can be made together.
  have joint : SpecializesOver F (Sum.elim (χ 0 ∘ x) (χ 1 ∘ x')) (Sum.elim y y') := by
    simpa only [Sum.comp_elim] using! (free_F.specializesOver each).comp (Sum.elim (0, ·) (1, ·))
  exact sub_specializes_sub (hx.hasCoordinates.map _) (hx'.hasCoordinates.map _) hy hy'
    (joint.restrictScalars E)

variable [IsAlgClosed E]

variable (E) in
/-- **The cosets of Ueno's fibration lie in the subvariety.** Let `E` be an algebraic closure of
`k`, and let `P` be a primitive over `C`, which is algebraically closed in `L`. The specializations
in `G(E)` of the difference of two independent copies of `P` over `C` form a subgroup `H`. If the
second copy specializes to `a`, then `P` specializes over `k` to every point of `a + H`. -/
theorem exists_addSubgroup_coset_specializes : ∃ H : AddSubgroup (G.Point E),
    (∀ c, c ∈ H ↔ (P.map (χ 0) - P.map (χ 1)).Specializes E c) ∧
      ∀ a, (P.map (χ 1)).Specializes E a → ∀ c ∈ H, P.Specializes k (a + c) := by
  -- If the difference `R` specializes to `c` and `d` in `G(M)`, the second copy plus `c` or `d`
  -- lies on the fibre. So `R` specializes to the difference `c - d` of these two points.
  set R := P.map (χ 0) - P.map (χ 1)
  have fibre {c : G.Point M} (hc : R.Specializes E c) : P.Specializes C (P.map (χ 1) + c) :=
    specializes_translate free primitive hc
  have sub_mem {c d : G.Point M} (hc : R.Specializes E c) (hd : R.Specializes E d) :
      R.Specializes E (c - d) := by
    simpa using sub_specializes_of_mem_fibre free (fibre hc) (fibre hd)
  let H := AddSubgroup.ofSub {c : G.Point M | R.Specializes E c} ⟨R, .refl⟩ fun c hc d hd ↦
    sub_eq_add_neg c d ▸ sub_mem hc hd
  -- Take the points over `E` of this subgroup of `G(M)`. A point `c` of `G(E)` and its image in
  -- `G(M)` specialize to each other.
  let i := Algebra.ofId E M
  have image_iff (c : G.Point E) : R.Specializes E (c.map i) ↔ R.Specializes E c :=
    ⟨(·.trans (c.specializes_map i).2), (·.trans (c.specializes_map i).1)⟩
  refine ⟨H.comap (map i), image_iff, fun a ha c hc ↦ ?_⟩
  -- So `P` specializes to the second copy plus `c` on the fibre, and this point to `a + c`.
  have translate : (P.map (χ 1) + c.map i).Specializes E (a + c) := by
    simpa using ha.sub ((-c).specializes_map i).1 .refl
  exact ((fibre hc).restrictScalars k).trans (translate.restrictScalars k)

end Copies

/-- **A subvariety with constant tangent spaces is a union of infinite cosets.** Let `P`, with
affine coordinates `x` that generate `L`, be the generic point of a subvariety `Y` of positive
dimension, and let the invariant forms of `G` have constant values on a basis `D` of the vector
fields. Let `p` be a point of `Y` over an algebraic closure `E` of `k`, that is, a specialization of
`P`. Then there is an infinite subgroup `B` of `G(E)` with `p + B ⊆ Y`: `P` specializes to each of
its points. -/
theorem InChart.exists_infinite_addSubgroup_specializes_coset (h : P.InChart o x)
    (top : adjoin k (range x) = ⊤) [Algebra.Transcendental k L]
    (constant : ∀ j a, G.logDeriv P (D j) a ∈ algebraicClosure k L) [IsAlgClosed E]
    [Algebra.IsAlgebraic k E] {p : G.Point E} (hp : P.Specializes k p) :
    ∃ B : AddSubgroup (G.Point E), Infinite B ∧ ∀ b ∈ B, P.Specializes k (p + b) := by
  -- The point is a primitive over the field `C` of constants.
  let C := algebraicClosure k L
  have primitive : P.IsPrimitiveOver D C :=
    ⟨fun j _ ha ↦ by simp [(D j).apply_eq_zero_of_mem_algebraicClosure ha], constant⟩
  -- Take two independent copies. The second specializes to `p`, over `E` suitably embedded.
  have fg : Algebra.EssFiniteType k L := .of_adjoin_eq_top (finite_range x) top
  obtain ⟨χ, free⟩ := exists_isFreeFamily (k := C) C (Fin 2) fg.tower_top
  have over_k : (P.map (χ 1)).Specializes k p :=
    ((P.specializes_map (χ 1)).2.restrictScalars k).trans hp
  obtain ⟨_, z, y, hz, hy, special⟩ := over_k.exists_specializesOver
  obtain ⟨_, _, over_E : SpecializesOver E z y⟩ := special.exists_algebra
  have to_p := specializes_of_specializesOver hz.hasCoordinates hy over_E
  obtain ⟨B, mem_B, stable⟩ := exists_addSubgroup_coset_specializes E free primitive
  refine ⟨B, not_finite_iff_infinite.1 fun finite ↦ ?_, stable p to_p⟩
  -- If `B` were finite, the difference of the copies would equal its specialization
  -- `χ 1 P - χ 1 P`.
  have second := (P.specializes_map (χ 1)).1
  have equal : P.map (χ 0) = P.map (χ 1) := sub_left_injective <|
    (sub_specializes_of_mem_fibre free second second).eq_of_finite
      ((toFinite B).subset fun c ↦ (mem_B c).2)
  have same : χ 0 ∘ x = χ 1 ∘ x := (h.map (χ 0)).unique (equal.symm ▸ h.map (χ 1))
  have agree : (χ 0).restrictScalars k = (χ 1).restrictScalars k :=
    algHom_ext_of_adjoin_eq_top top (forall_mem_range.2 (congrFun same))
  -- But the two copies of a member `i` of a transcendence basis are independent, so different.
  obtain ⟨s, basis⟩ := exists_isTranscendenceBasis k L
  obtain ⟨i⟩ := basis.nonempty_iff_transcendental.2 ‹_›
  exact (free ((Algebra.IsAlgebraic.isTranscendenceBasis_iff k C).1 basis)).injective.ne
    (a₁ := (0, i)) (a₂ := (1, i)) (by simp) congr($agree i)

/-! ### Logarithmic pluricanonical forms on the base -/

/-- **The forms are constant on a dual frame along the fibre.** Let the invariant forms be closed,
and let `P` be a primitive over the subfield `C` for a basis `D` of the derivations of `L / k`: the
`D i` map `C` into itself, and the values of the forms on them lie in `C`. Then the values of the
forms on a dual frame `V` over `C` are algebraic over `k`. In geometric terms `C` is the function
field of the base of a fibration, and the `V j` are vector fields tangent to its fibres. -/
theorem IsDualFrame.isAlgebraic_logDeriv {C : IntermediateField k L}
    {V : Basis σ L (Derivation C L L)} (vertical : P.IsDualFrame V) (closed : G.HasClosedForms)
    (primitive : P.IsPrimitiveOver D C) (j a) :
    IsAlgebraic k (G.logDeriv P ((V j).restrictScalars k) a) := by
  -- The bracket `β` of `D i` and `V j` vanishes on `C`, which `D i` preserves. As the forms are
  -- closed, their values `ω` on `β` are the derivatives of those on `V j`.
  classical
  let ω (δ : Derivation C L L) := G.logDeriv P (δ.restrictScalars k)
  have kills (a) (ha : a ∈ C) : (V j).restrictScalars k a = 0 := (V j).map_algebraMap ⟨a, ha⟩
  have constant (i) : D i (ω (V j) a) = 0 := by
    let β := ⁅D i, (V j).restrictScalars k⁆.extendScalars C fun c ↦ by
      simp [Derivation.commutator_apply, kills, primitive.apply_mem]
    have lie (a) := calc ω β a
      _ = D i (ω (V j) a) - (V j).restrictScalars k (G.logDeriv P (D i) a) := closed P (D i) _ a
      _ = D i (ω (V j) a) := by rw [kills _ (primitive.logDeriv_mem i a), sub_zero]
    -- So the coordinates of `β` are derivatives of zeros and ones.
    have coordinates (m) : V.coord m β = 0 :=
      have ⟨q, dual⟩ := vertical m
      calc V.repr β m = D i (V.repr (V j) m) := by rw [dual, dual, ← lie]
        _ = 0 := by simp [Finsupp.single_apply, apply_ite (D i)]
    rw [← lie, V.forall_coord_eq_zero_iff.1 coordinates]
    exact congrFun P.isLinearMap_logDeriv.map_zero a
  exact Derivation.isAlgebraic_of_forall_apply_eq_zero fun δ ↦ by
    simp [D.derivation_apply_eq_sum_repr_mul δ, constant, ω]

variable (P D) in
/-- The vector field `δ` is regular at the valuation ring `O`, as far as the invariant forms and the
jets can tell. The model is `d/dt` at `t = 0`, which turns a pole of order `e ≥ 1` into one of
order `e + 1 ≤ 2 e`. -/
structure IsRegularField (O : ValuationSubring L) (δ : Derivation k L L) : Prop where
  /-- The invariant forms have values in `O` on the field. -/
  logDeriv_mem (a : G.α) : G.logDeriv P δ a ∈ O
  /-- The field at most doubles the pole orders of the jets. -/
  sq_mul_apply_mem {a b : L} :
    a ∈ P.jets D (Fintype.card ι) → b ∈ O → b * a ∈ O → b ^ 2 * δ a ∈ O

namespace IsDualFrame

variable (frame : P.IsDualFrame D)
include frame

omit [CharZero k] in
/-- **Powers of the determinant clear the poles of the jets.** Let `w` be the determinant, in the
dual frame `D`, of fields that are regular at the valuation ring `O`. Then `w ^ 3 ^ m` lies in `O`
and clears the poles of the jets of order `m`, up to the size of the frame: each derivative triples
the exponent. -/
theorem det_pow_mul_mem [DecidableEq ι] {O : ValuationSubring L} {θ : ι → Derivation k L L} {m}
    (regular : ∀ l, P.IsRegularField D O (θ l)) (hm : m ≤ Fintype.card ι) :
    ∀ a ∈ insert 1 (P.jets D m), D.det θ ^ 3 ^ m * a ∈ O := by
  -- By Cramer's rule the determinant `w`, and so each of its powers, clears the poles of the frame.
  obtain ⟨mem, cramer⟩ := frame.det_mem_and_det_mul_mem fun l ↦ (regular l).logDeriv_mem
  set w := D.det θ
  have clears (m j) (f : Dual L _) (hf : ∀ l, f (θ l) ∈ O) : w ^ 3 ^ m * f (D j) ∈ O := by
    rw [← pow_sub_one_mul (by positivity), mul_assoc]
    exact mul_mem (pow_mem mem _) (cramer f hf j)
  refine forall_mem_insert.2 ⟨by simpa using pow_mem mem _, fun a ha ↦ ?_⟩
  induction ha with
  | base m ha =>
    obtain ⟨⟨j, a⟩, rfl⟩ := ha
    exact clears m j (.proj a ∘ₗ P.isLinearMap_logDeriv.mk') fun l ↦ (regular l).logDeriv_mem a
  | @deriv m a j ha ih =>
    -- If `b` clears the pole of `a`, then `b ^ 2` clears the `θ l a`, and `b ^ 3` clears `D j a`.
    let b := w ^ 3 ^ m
    have square (l) : b ^ 2 * θ l a ∈ O := (regular l).sq_mul_apply_mem
      (Derivation.monotone_jets (by omega) ha) (pow_mem mem _) (ih (by omega))
    let eval : Dual L (Derivation k L L) := ⟨⟨(· a), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have cube : b * (b ^ 2 * D j a) ∈ O := clears m j (b ^ 2 • eval) square
    exact mem_of_eq_of_mem (by ring) cube

/-- **A form of Ueno's theorem**, for closed forms and a point `P` whose affine coordinates `x`
generate `L`. The *jets* of order `m` are the values of the forms on the dual frame `D` and their
`D`-derivatives of order at most `m`; those of order `n`, the size of `D`, generate the jet field
up to algebraic elements. Let `t` be a transcendence basis of this field and
`dt` the wedge product of its differentials. There is `γ ≠ 0` in `L` such that, for fields `δ` that
are regular at a valuation ring `O ⊇ k`, the power `(γ dt(δ)) ^ 3 ^ n` and its products with the
jets of order `n` lie in `O`. So these jets are ratios of `L`-multiples of a power of `dt` whose
values on such fields `δ` are integral. Classically, these are pluricanonical forms on the base,
whose function field is the jet field, and the base is of logarithmic general type; here `γ` is not
shown to lie in the jet field. -/
theorem exists_mul_jacobian_pow_mul_mem [Fintype σ] [DecidableEq σ] (closed : G.HasClosedForms)
    (h : P.InChart o x) (top : adjoin k (range x) = ⊤) {t : σ → P.jetField D}
    (ht : IsTranscendenceBasis k t) :
    ∃ γ ≠ (0 : L), ∀ O : ValuationSubring L, O.IsOver k →
      ∀ δ : σ → Derivation k L L, (∀ s, P.IsRegularField D O (δ s)) →
        ∀ a ∈ insert 1 (P.jets D (Fintype.card ι)),
          (γ * jacobian δ (algebraMap _ L ∘ t)) ^ 3 ^ Fintype.card ι * a ∈ O := by
  -- Take coordinates `u` of the fibre and a dual frame `V` along it; there the forms are constant.
  -- Index the coordinates `y = (t, u)` of `L` like the frame.
  classical
  have fg : Algebra.EssFiniteType k L := .of_adjoin_eq_top (finite_range x) top
  obtain ⟨n, u, hu⟩ := exists_isTranscendenceBasis_fin (k := P.jetField D) fg.tower_top
  obtain ⟨W, vertical⟩ := h.exists_isDualFrame top hu
  let V (j) := (W j).restrictScalars k
  have ne : jacobian V u ≠ 0 := hu.jacobian_ne_zero W.linearIndependent
  have kills (j a) (ha : a ∈ P.jetField D) : V j a = 0 := (W j).map_algebraMap ⟨a, ha⟩
  have constant (j a) : IsAlgebraic k (G.logDeriv P (V j) a) :=
    vertical.isAlgebraic_logDeriv closed (P.isPrimitiveOver_jetField D) j a
  let y := Sum.elim (algebraMap _ L ∘ t) u
  have hy : IsTranscendenceBasis k y := ht.sumElim_algebraMap hu
  obtain ⟨B, -⟩ := hy.exists_basis_eq_partials
  let e := D.indexEquiv B
  have d_ne : jacobian D (y ∘ e) ≠ 0 := (hy.comp_equiv e).jacobian_ne_zero D.linearIndependent
  refine ⟨jacobian V u / jacobian D (y ∘ e), div_ne_zero ne d_ne, fun O hO δ hδ ↦ ?_⟩
  -- Constants are integral, so the `V j` are regular. They complete `δ` to a family `θ`, whose
  -- determinant in the frame is `γ dt(δ)`, as they vanish on `t`.
  have hV (j) : P.IsRegularField D O (V j) :=
    ⟨fun a ↦ hO.mem_of_isIntegral (constant j a).isIntegral,
      fun ha ↦ by simp [kills j _ (subset_algebraicHull ha)]⟩
  let θ := Sum.elim δ V ∘ e
  have regular : ∀ i, P.IsRegularField D O (Sum.elim δ V i) := Sum.forall.2 ⟨hδ, hV⟩
  have product := calc jacobian D (y ∘ e) * D.det θ
    _ = jacobian (Sum.elim δ V) y := by
        rw [← D.jacobian_eq_jacobian_mul_det, jacobian_comp_equiv]
    _ = jacobian δ (algebraMap _ L ∘ t) * jacobian V u :=
        jacobian_sumElim_of_apply_eq_zero (fun i j ↦ kills j _ (t i).2) u
  have det_eq : jacobian V u / jacobian D (y ∘ e) * jacobian δ (algebraMap _ L ∘ t) = D.det θ := by
    rw [div_mul_eq_mul_div, mul_comm, ← product, mul_div_cancel_left₀ _ d_ne]
  rw [det_eq]
  exact frame.det_pow_mul_mem (fun l ↦ regular (e l)) le_rfl

end IsDualFrame

end Faltings.GroupWithLogForms.Point
