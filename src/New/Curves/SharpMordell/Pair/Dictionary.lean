import Lib.Curve.Pointed.Punctured
import Lib.Curve.Pointed.Splitting
import Lib.Curve.Pointed.Expansion

/-!
# The dictionary between pointed curves and rings of Laurent series

This folder proves the height bound of the sharp Mordell inequality for *pairs*: a smooth projective
curve over a field `F` with a rational *base point* `x` and a reduced divisor `Δ` off `x`. The bound
is first proved for Weierstrass equations (`PointedCurve`) and for rings of Laurent series (`Ring`).
Here it is carried over to schemes, for heights defined by expansions and by differentials. Read
`Dictionary`, `Disc`, `GoodReduction`, `Sections` and the main file `HeightBound`.

This file turns a pair into a ring of Laurent series (Krichever's dictionary, known). An *expansion*
`j` at `x` (`IsExpansion`) sends each rational function to its Laurent series in a uniformiser at
`x`, and `regularOff j ⊆ F⸨X⸩` consists of the series of the functions regular off `x`; for an
elliptic curve it is `F[℘, ℘']`. The divisor has an ideal `I` in this ring (`Pair.IsIdeal`), of
codimension at most `deg Δ` (`Pair.exists_ideal_finrank_quotient_le_degree`). Over an algebraically
closed field `E` of characteristic zero, evaluation at the points of `Δ` gives `deg Δ` distinct
`F`-algebra maps to `E` that kill `I`. So the codimension is `deg Δ`, and these are all the zeros:
this is the main result, `Split.areZeros`.

Reference: Krichever's dictionary: Mumford 1978, §2; Segal, Wilson, Loop groups and equations of KdV
type, 1985, §6 (over ℂ); Polishchuk, Moduli of curves, Gröbner bases, and the Krichever map, 2017,
Thm D.
-/

open DiscHeight AlgebraicGeometry LaurentSeries Module
open SharpMordell CategoryTheory
open IsLocalRing (closedPoint)
open scoped LaurentSeries
open AlgebraicGeometry.Scheme (localRing VanishesAt)

noncomputable section

variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}

namespace SmoothCurve

variable {C : SmoothCurve F}

/-! ### Expansions -/

/-- The two notions of an expansion at `x` agree. That for schemes (`IsExpansion x j`) asks that
some `j t` have order one, and
that `j f` have no pole exactly if `f` is regular at `x`. That for places
(`Place.IsExpansionAlong`) asks that some `j t` be `X + ⋯`, and that the `X`-adic valuation of `j f`
be the valuation of `f` at the place of `x`, for all `f`. -/
theorem isExpansion_iff {x : C.Point} {j : C.field →ₐ[F] F⸨X⸩} :
    IsExpansion x j ↔ ∃ t, x.place.IsExpansionAlong t j := by
  simp only [IsExpansion, x.mem_localRing_centre]
  constructor
  · -- Scale `t` to the leading coefficient one.
    rintro ⟨⟨t, order⟩, regular⟩
    obtain ⟨c, start : (j (c • t)).StartsWith 1 1⟩ :=
      exists_startsWith_smul (fun zero ↦ by simp [zero] at order) order
    have no_pole (f) (hf : f ∈ x.place.ring) : 0 ≤ (j f).orderTop :=
      (startsWith_order _).le_orderTop ((regular f).2 hf)
    exact ⟨c • t, x.place.isExpansionAlong_of_zero_le_orderTop start no_pole⟩
  · -- The order of `j f` is the order of `f` at `x`.
    rintro ⟨t, hj⟩
    refine ⟨⟨t, hj.startsWith.order_eq one_ne_zero⟩, fun f ↦ ?_⟩
    rw [hj.order_map, x.place.valuation_le_one_iff]

/-- A curve over a perfect field has an expansion at each rational point. -/
theorem exists_isExpansion [PerfectField F] (x : C.Point) : ∃ j, IsExpansion x j :=
  ⟨_, isExpansion_iff.2 ⟨_, x.place.isExpansionAlong_expansion x.deg_place x.place.ord_uniformizer⟩⟩

namespace IsExpansion

variable {x : C.Point} {j : C.field →ₐ[F] F⸨X⸩} (hj : IsExpansion x j)
include hj

/-- The function regular off `x` whose expansion at `x` is a given member of `regularOff j`. -/
abbrev regularFunction : regularOff j ≃ₐ[F] x.place.affineRing :=
  (regularOffEquiv (isExpansion_iff.1 hj).choose_spec).symm

@[simp]
theorem apply_regularFunction (a : regularOff j) : j (hj.regularFunction a) = a :=
  congr($(hj.regularFunction.symm_apply_apply a).1)

end IsExpansion

/-!
### Values at the points of the divisor

A *splitting* `σ : P.Split E n` of the pair `P` is a base change to `E` over which the divisor
consists of `n` rational points, together with a numbering of them. It has the curve `σ.C` with the
projection `σ.p` and the pull-back `σ.change.fieldMap` of functions, the point `σ.x` above the base
point, and the *marks* `σ.y i` above the divisor. The function field of `σ.C`, with the places of
these points, is `σ.pointed`; there the place of the base point is called `centre`. The set
`P.points E` consists of the `E`-valued points of the divisor.
-/

namespace Pair

variable {P : Pair F} {q : Spec (.of E) ⟶ P.C.X}

/-- The functions regular off the base point are regular at each point of the divisor. -/
theorem affineRing_subset_localRing {y : P.C.X} (hy : y ∈ P.Δ) :
    (P.x.place.affineRing : Set P.C.field) ⊆ localRing y := by
  obtain ⟨Q, rfl⟩ := isClosed_singleton_iff.1 (P.closed y hy)
  have ne : Q ≠ P.x.place := fun same ↦ P.off (by rwa [← P.x.point_place, ← same])
  exact fun f hf ↦ mem_localRing_point.2 (hf Q ne)

/-- Evaluation of the functions regular off the base point at an `E`-valued point of the divisor. -/
def evalHom (hq : q ∈ P.points E) : P.x.place.affineRing →ₐ[F] E :=
  (isAlgHomOn_evalAt hq.1).toAlgHom (affineRing_subset_localRing hq.2)

/-- A function has the value zero at `q` if and only if it vanishes at the image of `q`. -/
theorem evalHom_eq_zero_iff (hq : q ∈ P.points E) (a : P.x.place.affineRing) :
    evalHom hq a = 0 ↔ VanishesAt (q (closedPoint E)) a.1 :=
  evalAt_eq_zero_iff (affineRing_subset_localRing hq.2 a.2)

variable (P) in
/-- **Vanishing on the divisor imposes at most `deg Δ` conditions.** Let an `F`-algebra `R` map to
the functions regular off the base point. The elements whose image vanishes on the divisor form an
ideal of codimension at most the degree of the divisor. -/
theorem exists_ideal_finrank_quotient_le_degree {R : Type} [CommRing R] [Algebra F R]
    (ρ : R →ₐ[F] P.x.place.affineRing) :
    ∃ I : Ideal R, (∀ a, a ∈ I ↔ ∀ y ∈ P.Δ, VanishesAt y (ρ a).1) ∧
      Module.Finite F (R ⧸ I) ∧ finrank F (R ⧸ I) ≤ P.degree := by
  -- It is the kernel of the evaluation `φ` in the residue fields `κ c` of the points of the
  -- divisor.
  let κ (c : P.Δ) := P.C.X.residueField c
  let ι (c : P.Δ) : Spec (.of (κ c)) ⟶ P.C.X := P.C.X.fromSpecResidueField c
  have image_ι (c) : ι c (closedPoint _) = c := P.C.X.fromSpecResidueField_apply c _
  have mem (c) : ι c ∈ P.points (κ c) :=
    ⟨isPointOver_fromSpecResidueField _, by simp [image_ι]⟩
  let φ : R →ₐ[F] ∀ c, κ c := (AlgHom.pi fun c ↦ evalHom (mem c)).comp ρ
  have mem_ker (a) : a ∈ RingHom.ker φ ↔ ∀ y ∈ P.Δ, VanishesAt y (ρ a).1 := by
    simp [φ, funext_iff, evalHom_eq_zero_iff, image_ι]
  have injective : Function.Injective (Ideal.kerLiftAlg φ).toLinearMap :=
    Ideal.kerLiftAlg_injective φ
  have finrank_eq : finrank F (∀ c, κ c) = P.degree := by
    rw [finrank_pi_fintype, degree_eq_sum]
  exact ⟨_, mem_ker, .of_injective _ injective,
    finrank_eq ▸ LinearMap.finrank_le_finrank_of_injective injective⟩

/-- The points of a splitting give `E`-valued points of the divisor. -/
theorem Split.mem_points (σ : P.Split E n) (i : Fin n) : (σ.y i).1 ≫ σ.p ∈ P.points E :=
  (bijOn_points σ.change).mapsTo (σ.divisor.ge ⟨i, rfl⟩)

/-- The value of a function at a point of a splitting is the value of its pull-back at the place of
that point. -/
theorem Split.value_fieldMap (σ : P.Split E n) (i : Fin n) (a : P.x.place.affineRing) :
    (σ.y i).place.value (σ.change.fieldMap a) = evalHom (σ.mem_points i) a :=
  σ.change.value_fieldMap _ (affineRing_subset_localRing (σ.mem_points i).2 a.2)

/-! ### The ideal of the divisor in the ring of Laurent series -/

variable {j : P.C.field →ₐ[F] F⸨X⸩} (hj : IsExpansion P.x j) {I : Ideal (regularOff j)}
include hj

/-- The ideal of the divisor (`Pair.IsIdeal`) consists of the series whose function vanishes on the
divisor. -/
theorem isIdeal_iff :
    P.IsIdeal j I ↔ ∀ a, a ∈ I ↔ ∀ y ∈ P.Δ, VanishesAt y (hj.regularFunction a).1 := by
  refine ⟨fun hI a ↦ hI _ a (by simp), fun hI f a eq ↦ ?_⟩
  obtain rfl : f = hj.regularFunction a := j.injective (by simpa)
  exact hI a

/-- The divisor of a pair has an ideal in `regularOff j`. -/
theorem exists_isIdeal : ∃ I, P.IsIdeal j I :=
  (P.exists_ideal_finrank_quotient_le_degree hj.regularFunction.toAlgHom).imp
    fun _ h ↦ (isIdeal_iff hj).2 h.1

/-- Let `σ` be a *splitting* (`Pair.Split`): a base change of the curve to `E` on which the divisor
consists of `n` distinct rational points `σ.y i`, the *marks*. This is evaluation at the `i`-th
mark, as an `F`-algebra map to `E` (a *character*) of the ring `regularOff j` of the Laurent series
of the functions regular off the base point. These maps stand for the marks when the curve is given
by this ring. -/
def Split.character (σ : P.Split E n) (i : Fin n) : regularOff j →ₐ[F] E :=
  (evalHom (σ.mem_points i)).comp hj.regularFunction.toAlgHom

variable [CharZero F]

/-- Let `F` have characteristic zero. After extension of the constants to `E`, the ring
`regularOff j` becomes the ring of the functions on the split curve that are regular off the base
point, and the characters become the evaluations at the marks (`IsRingOf`). Here `s` is a
uniformiser over `F` at the base point, `ι` is an expansion on the split curve that takes it to
`X + ⋯`, and `e` sends a series in `regularOff j` to the function on the split curve with this
expansion. -/
theorem Split.exists_isRingOf (σ : P.Split E n) :
    ∃ s ι e, IsRingOf (σ.character hj) σ.pointed (σ.change.fieldMap s) ι e :=
  have ⟨_, along⟩ := isExpansion_iff.1 hj
  ⟨_, SharpMordell.exists_isRingOf (D := σ.pointed) (σ.change.isExtension σ.point) along
    fun i _ ↦ σ.value_fieldMap i _⟩

/-- **The zeros of the ideal are the points of the divisor.** Let `I` be the ideal of the divisor in
the ring `regularOff j` of the Laurent series of the functions regular off the base point. Split the
divisor into points over an algebraically closed field of characteristic zero. The evaluations at
these points (`Split.character`) are distinct, they vanish on `I`, and their number is the
codimension of `I`; this is what `AreZeros` says. -/
theorem Split.areZeros [IsAlgClosed E] (σ : P.Split E n) (hI : P.IsIdeal j I) :
    AreZeros I (σ.character hj) := by
  -- The codimension is at most `n`, and there are `n` distinct zeros.
  have vanish (i a) (ha : a ∈ I) : σ.character hj i a = 0 :=
    (evalHom_eq_zero_iff (σ.mem_points i) _).2
      (((isIdeal_iff hj).1 hI a).1 ha _ (σ.mem_points i).2)
  have injective : (σ.character hj).Injective := fun i l eq ↦ by
    -- The functions that come from the pair separate the marked places.
    let D := σ.pointed
    refine σ.injective (Point.place_injective ((σ.change.isExtension σ.point).eq_of_value_eq
      P.x.deg_place (D.marked_ne i) (D.marked_ne l) fun a ↦ ?_))
    simpa [σ.value_fieldMap, character] using congr($eq (hj.regularFunction.symm a))
  obtain ⟨J, mem_iff, finite, finrank_le : finrank F (regularOff j ⧸ J) ≤ P.degree⟩ :=
    P.exists_ideal_finrank_quotient_le_degree hj.regularFunction.toAlgHom
  obtain rfl : I = J := Ideal.ext fun a ↦ ((isIdeal_iff hj).1 hI a).trans (mem_iff a).symm
  exact ⟨finite, (finrank_le.trans σ.eq_degree.ge).antisymm
    (le_finrank_of_injective injective vanish), injective, vanish⟩

end Pair

end SmoothCurve
