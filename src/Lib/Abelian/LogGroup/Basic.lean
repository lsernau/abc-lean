import Definitions.AbelianVariety.GroupWithLogForms
import Lib.Elimination.Size
import Lib.Polynomial.Homogeneous.Basic
import Lib.Field.Automorphism.Complex
import Lib.Field.Transcendence.Derivation
import Lib.Projective.Cone.Proportional

/-!
# Commutative group varieties with invariant logarithmic forms

This file studies the points of the explicit group varieties for which the effective Faltings
theorem is proved; abelian varieties and tori are examples. A `GroupWithLogForms k r` is a
commutative group variety over a field `k`, embedded in `ℙ^r`, with invariant one-forms that
span the cotangent space and have logarithmic poles along the *boundary*, the complement of the
group in its closure. The group law is given by *subtraction laws*: vectors of polynomials in the
coordinates of `P` and `Q` that are coordinates of `P - Q` wherever they are not zero. A form is
recorded by its values at a point over a field `L` on the derivations of `L`, which serve as tangent
vectors.

A point `P` *specializes* to `p` over `K` if every homogeneous polynomial over `K` that vanishes at
`P` vanishes at `p`. The main result is that specialization of pairs commutes with subtraction
(`Point.sub_specializes_sub`), because a law that is nonzero at the special pair is nonzero at the
generic pair. The other files of `Lib.Abelian.LogGroup` build on this one, and so do those of
`New.Faltings.Cosets`.
-/

open MvPolynomial
open scoped LinearAlgebra.Projectivization

/-! ### Homogeneous coordinates in projective space -/

namespace Projectivization

variable {K L ι : Type*} [Field K] [Field L] {p q : ℙ L (ι → L)} {x y : ι → L}

/-- The chosen representative of a point is a vector of coordinates of it. -/
theorem hasCoordinates_rep (p : ℙ L (ι → L)) : p.HasCoordinates p.rep := ⟨p.rep_ne_zero, p.mk_rep⟩

namespace HasCoordinates

variable (h : p.HasCoordinates x)
include h

theorem ne_zero : x ≠ 0 := h.1

/-- A point is determined by its coordinates. -/
theorem ext (hq : q.HasCoordinates x) : p = q := h.2.symm.trans hq.2

theorem smul {t : L} (ht : t ≠ 0) : p.HasCoordinates (t • x) :=
  ⟨smul_ne_zero ht h.1, ((mk_eq_mk_iff' ..).2 ⟨t, rfl⟩).trans h.2⟩

/-- Homogeneous coordinates of `p`, divided by a nonzero one among them, are again coordinates of
`p`. -/
theorem div {b} (hb : x b ≠ 0) : p.HasCoordinates fun j => x j / x b := by
  simpa only [Pi.smul_def, smul_eq_mul, inv_mul_eq_div] using h.smul (inv_ne_zero hb)

/-- Two vectors of coordinates of a point are proportional. -/
theorem proportional (hy : p.HasCoordinates y) : Proportional x y :=
  have ⟨t, eq⟩ := (mk_eq_mk_iff' ..).1 (hy.2.trans h.2.symm)
  ⟨t, left_ne_zero_of_smul (eq ▸ hy.1), eq.symm⟩

/-- Whether a homogeneous polynomial vanishes at a point can be read off any coordinates. -/
theorem aeval_rep_eq_zero_iff [Algebra K L] {f : MvPolynomial ι K} {e : ℕ}
    (hf : f.IsHomogeneous e) : aeval p.rep f = 0 ↔ aeval x f = 0 := by
  obtain ⟨t, ht, rfl⟩ := p.hasCoordinates_rep.proportional h
  rw [hf.aeval_smul_eq_pow_mul, mul_eq_zero_iff_left (pow_ne_zero e ht)]

end HasCoordinates

end Projectivization

namespace Faltings

namespace GroupWithLogForms

variable {k : Type} [Field k] {r : ℕ} {G : GroupWithLogForms k r} {K L M N : Type} [Field K]
  [Field L] [Field M] [Field N] [Algebra k L] [Algebra k M] [Algebra k N]

/-! ### Coordinates of a point -/

section

variable {P : G.Point L} {x : Fin (r + 1) → L} (h : (G.proj P).HasCoordinates x)
include h

/-- The coordinates of a point of the group satisfy the equations of the group. -/
theorem _root_.Projectivization.HasCoordinates.aeval_equation (i : G.ι) :
    aeval x (G.equation i) = 0 :=
  (G.exists_has_iff.mp ⟨P, h⟩).1 i

/-- A point of the group lies in some chart without boundary. -/
theorem _root_.Projectivization.HasCoordinates.exists_interior :
    ∃ o, G.boundaryCoords o = ∅ ∧ x o ≠ 0 :=
  (G.exists_has_iff.mp ⟨P, h⟩).2

end

namespace Point

/-- The point `P` has the affine coordinates `x` in the standard chart `x o ≠ 0` of `ℙ^r`, and this
chart does not meet the boundary. The boundary is the complement of the group in its projective
closure; in each chart it is cut out by the vanishing of some coordinates (`boundaryCoords`), and
here there are none. So in this chart the group is exactly the zero set of its equations, and the
invariant forms have no poles. For an abelian variety every chart has this property. -/
structure InChart (P : G.Point L) (o : Fin (r + 1)) (x : Fin (r + 1) → L) : Prop where
  /-- The chart `o` does not meet the boundary: no coordinate is listed as cutting it out. -/
  interior : G.boundaryCoords o = ∅
  /-- The vector `x` gives homogeneous coordinates of `P`. -/
  hasCoordinates : (G.proj P).HasCoordinates x
  /-- It is scaled so that its `o`-th entry is `1`. -/
  eq_one : x o = 1

/-- Every point has affine coordinates in some chart without boundary. -/
theorem exists_inChart (P : G.Point L) : ∃ o x, P.InChart o x :=
  have ⟨o, interior, ne⟩ := (G.proj P).hasCoordinates_rep.exists_interior
  ⟨o, _, interior, (G.proj P).hasCoordinates_rep.div ne, div_self ne⟩

/-- The affine coordinates of a point in a chart are unique. -/
theorem InChart.unique {P : G.Point L} {o x y} (hx : P.InChart o x) (hy : P.InChart o y) :
    x = y := by
  obtain ⟨t, -, rfl⟩ := hx.hasCoordinates.proportional hy.hasCoordinates
  obtain rfl : t = 1 := by simpa [hx.eq_one] using hy.eq_one
  simp

variable [Algebra K L] [Algebra K M] [Algebra K N] {P Q : G.Point L} {p q : G.Point M}

/-! ### Specialization -/

variable (K) in
/-- `P` specializes to `p` over `K`: every homogeneous polynomial over `K` that vanishes at `P`
vanishes at `p`, that is, `p` lies in the Zariski closure of `P` over `K`. -/
def Specializes (P : G.Point L) (p : G.Point M) : Prop :=
  ∀ (q : MvPolynomial (Fin (r + 1)) K) (e : ℕ), q.IsHomogeneous e → aeval (G.proj P).rep q = 0 →
    aeval (G.proj p).rep q = 0

/-- Specialization of points is specialization of their homogeneous coordinates. -/
theorem specializes_iff {x} (has : (G.proj P).HasCoordinates x) :
    P.Specializes K p ↔ FunctionField.IsProjectiveSpecialization K x (G.proj p).rep :=
  .trans (forall₃_congr fun _ _ form ↦ by rw [has.aeval_rep_eq_zero_iff form])
    (and_iff_right (G.proj p).rep_ne_zero).symm

theorem Specializes.refl : P.Specializes K P := fun _ _ _ ↦ id

theorem Specializes.trans {p' : G.Point N} (h : P.Specializes K p) (h' : p.Specializes K p') :
    P.Specializes K p' := fun q e hq h0 => h' q e hq (h q e hq h0)

theorem Specializes.restrictScalars (K₀ : Type) [Field K₀] [Algebra K₀ K] [Algebra K₀ L]
    [Algebra K₀ M] [IsScalarTower K₀ K L] [IsScalarTower K₀ K M] (h : P.Specializes K p) :
    P.Specializes K₀ p := by
  intro f e hf
  simpa only [aeval_map_algebraMap] using h (f.map (algebraMap K₀ K)) e (hf.map _)

/-- If homogeneous coordinates of `P` specialize over `K` to homogeneous coordinates of `p`, then
`P` specializes to `p` over `K`. -/
theorem specializes_of_specializesOver {x y} (hx : (G.proj P).HasCoordinates x)
    (hy : (G.proj p).HasCoordinates y) (h : SpecializesOver K x y) : P.Specializes K p := by
  intro f e hf
  rw [hx.aeval_rep_eq_zero_iff hf, hy.aeval_rep_eq_zero_iff hf]
  exact h f

/-- If `P` specializes to `p` over `K`, then the affine coordinates of `P` in some chart without
boundary specialize over `K` to coordinates of `p`. -/
theorem Specializes.exists_specializesOver (h : P.Specializes K p) :
    ∃ o x y, P.InChart o x ∧ (G.proj p).HasCoordinates y ∧ SpecializesOver K x y := by
  -- A chart containing `p` contains `P`: if the form `X o` vanished at `P`, it would vanish at `p`.
  obtain ⟨o, interior, special_ne⟩ := (G.proj p).hasCoordinates_rep.exists_interior
  have ne : (G.proj P).rep o ≠ 0 := by simpa [special_ne] using h _ _ (isHomogeneous_X K o)
  exact ⟨o, _, _, ⟨interior, (G.proj P).hasCoordinates_rep.div ne, div_self ne⟩,
    (G.proj p).hasCoordinates_rep.div special_ne,
    .div_of_forall_isHomogeneous h special_ne⟩

variable [Algebra k K]

/-- If a point `a` over `K` itself specializes over `K` to `p`, then `p` has the coordinates of `a`,
as constants keep their values. -/
theorem Specializes.hasCoordinates {a : G.Point K} (h : a.Specializes K p) {x}
    (has : (G.proj a).HasCoordinates x) : (G.proj p).HasCoordinates (algebraMap K M ∘ x) := by
  -- Some coordinates `z` of `a` specialize to coordinates of `p`, and `x` is a multiple of `z`.
  obtain ⟨_, z, y, hz, hy, special : SpecializesOver K z y⟩ := h.exists_specializesOver
  obtain rfl : y = algebraMap K M ∘ z := funext fun _ ↦ special.apply_eq_algebraMap rfl
  obtain ⟨t, ht, rfl⟩ := hz.hasCoordinates.proportional has
  simpa [Function.comp_def, -algebraMap_smul] using! hy.smul ((map_ne_zero (algebraMap K M)).2 ht)

/-- A point over `K` has at most one specialization over `K` in a given field. -/
theorem Specializes.unique {a : G.Point K} (hp : a.Specializes K p) (hq : a.Specializes K q) :
    p = q :=
  have has := (G.proj a).hasCoordinates_rep
  G.proj.injective ((hp.hasCoordinates has).ext (hq.hasCoordinates has))

variable [IsScalarTower k K L] [IsScalarTower k K M]

/-- Every specialization of the affine coordinates of a point `P`, in a chart that misses the
boundary, is a vector of coordinates of a point of the group, and `P` specializes to that point. -/
theorem InChart.exists_specializes {x o} (h : P.InChart o x) {y : Fin (r + 1) → M}
    (hxy : SpecializesOver K x y) :
    ∃ p : G.Point M, (G.proj p).HasCoordinates y ∧ P.Specializes K p := by
  have one : y o = 1 := by simpa using hxy.apply_eq_algebraMap (c := 1) (by simp [h.eq_one])
  obtain ⟨p, hp⟩ := G.exists_has_iff.2
    ⟨fun i => hxy.restrictScalars k _ (h.hasCoordinates.aeval_equation i), o, h.interior,
      ne_zero_of_eq_one one⟩
  exact ⟨p, hp, specializes_of_specializesOver h.hasCoordinates hp hxy⟩

/-! ### The group law commutes with specialization -/

/-- **Subtraction commutes with specialization.** If the coordinates of the pair `(P, Q)` specialize
jointly over `K` to those of `(p, q)`, then `P - Q` specializes to `p - q` over `K`. -/
theorem sub_specializes_sub {x y a b} (hP : (G.proj P).HasCoordinates x)
    (hQ : (G.proj Q).HasCoordinates y) (hp : (G.proj p).HasCoordinates a)
    (hq : (G.proj q).HasCoordinates b) (h : SpecializesOver K (Sum.elim x y) (Sum.elim a b)) :
    (P - Q).Specializes K (p - q) := by
  -- A law that is nonzero at `(p, q)` is nonzero at `(P, Q)`, so it gives both differences.
  obtain ⟨j, l, special_ne⟩ := (G.complete hp hq).exists_ne_zero
  have generic_ne := mt (h.restrictScalars k (G.law j l)) special_ne
  refine specializes_of_specializesOver ((G.complete hP hQ).has j l generic_ne)
    ((G.complete hp hq).has j l special_ne) ?_
  simpa only [aeval_map_algebraMap] using h.aeval fun i => (G.law j i).map (algebraMap k K)

/-- **Translation by a point over `K` commutes with specialization over `K`.** Let `Q` and `q` be
one point `c` over `K`, seen in `L` and in `M`. If `P` specializes to `p`, then `P - Q` specializes
to `p - q`. -/
theorem Specializes.sub (h : P.Specializes K p) {c : G.Point K} (hQ : c.Specializes K Q)
    (hq : c.Specializes K q) : (P - Q).Specializes K (p - q) := by
  obtain ⟨_, x, a, hP, hp, special : SpecializesOver K x a⟩ := h.exists_specializesOver
  -- The coordinates of `c` are constants, which may be appended to a specialization.
  have has := (G.proj c).hasCoordinates_rep
  exact sub_specializes_sub hP.hasCoordinates (hQ.hasCoordinates has) hp (hq.hasCoordinates has)
    fun q ↦ by simpa only [aeval_sumElim] using special (aeval (Sum.elim X (C ∘ _)) q)

/-! ### Images of points under embeddings of fields -/

section Map

variable (f : L →ₐ[K] M)

/-- Applying an embedding `f` of fields to the coordinates of points is a homomorphism of groups. -/
theorem exists_addMonoidHom_hasCoordinates_comp : ∃ φ : G.Point L →+ G.Point M,
    ∀ P y, (G.proj P).HasCoordinates y → (G.proj (φ P)).HasCoordinates (f ∘ y) := by
  -- Regard `f` as an inclusion. The image `φ P` is the one specialization of `P` over `L`.
  let := (f.restrictScalars k).toAlgebra
  have image (P : G.Point L) : ∃ Q : G.Point M, P.Specializes L Q := by
    obtain ⟨o, x, h⟩ := P.exists_inChart
    have special : SpecializesOver L x (f ∘ x) := .algHom_comp x (Algebra.ofId L M)
    exact (h.exists_specializes special).imp fun _ ↦ And.right
  choose φ special using image
  have difference (P Q : G.Point L) : (P - Q).Specializes L (φ P - φ Q) :=
    (special P).sub .refl (special Q)
  exact ⟨.ofMapSub φ fun P Q ↦ (special _).unique (difference P Q),
    fun P _ ↦ (special P).hasCoordinates⟩

/-- The homomorphism on points induced by an embedding `f` of fields: apply `f` to the
coordinates. -/
noncomputable def map : G.Point L →+ G.Point M := (exists_addMonoidHom_hasCoordinates_comp f).choose

theorem _root_.Projectivization.HasCoordinates.map {x} (h : (G.proj P).HasCoordinates x) :
    (G.proj (P.map f)).HasCoordinates (f ∘ x) :=
  (exists_addMonoidHom_hasCoordinates_comp f).choose_spec P x h

theorem InChart.map {o x} (h : P.InChart o x) : (P.map f).InChart o (f ∘ x) :=
  ⟨h.interior, h.hasCoordinates.map f, by simp [h.eq_one]⟩

variable (P) in
/-- A point and its image under an embedding over `K` specialize to each other over `K`. -/
theorem specializes_map : P.Specializes K (P.map f) ∧ (P.map f).Specializes K P :=
  have has := (G.proj P).hasCoordinates_rep
  ⟨specializes_of_specializesOver has (has.map f) (.algHom_comp _ f),
    specializes_of_specializesOver (has.map f) has (.of_injective _ f f.injective)⟩

end Map

/-- Let `K` be algebraically closed. A point with only finitely many specializations among the
points over `K` specializes, in its own field, to itself only. -/
theorem Specializes.eq_of_finite [IsAlgClosed K] (h : P.Specializes K Q)
    (finite : {b : G.Point K | P.Specializes K b}.Finite) : P = Q := by
  -- It is enough that some point `b` over `K` specializes to `P`, and so to `Q`.
  suffices ∃ b : G.Point K, b.Specializes K P from
    this.elim fun b back ↦ back.unique (back.trans h)
  -- Otherwise each `b` has an equation `q b` that fails at `P`.
  by_contra! none
  simp only [Specializes, not_forall] at none
  choose q e form zero ne using none
  -- The product over the finitely many points vanishes at all specializations `z` of the affine
  -- coordinates `x` of `P`, so at `x` by the Nullstellensatz.
  obtain ⟨o, x, hx⟩ := P.exists_inChart
  have vanishes : aeval x (∏ b ∈ finite.toFinset, q b) = 0 := by
    refine (vanishingIdeal_setOf_specializesOver K x).le fun z hz ↦ ?_
    obtain ⟨b, has, to_b : P.Specializes K b⟩ := hx.exists_specializes hz
    rw [map_prod, Finset.prod_eq_zero (finite.mem_toFinset.2 to_b)
      ((has.aeval_rep_eq_zero_iff (form b)).1 (zero b))]
  simp [Finset.prod_eq_zero_iff, ← hx.hasCoordinates.aeval_rep_eq_zero_iff (form _), ne] at vanishes

end Point

end GroupWithLogForms

end Faltings
