import Definitions.Variety.Presentation
import Lib.CommAlg.Smooth.Normal
import Lib.Scheme.Variety
import Lib.Valuation.Place.Specialization
import Lib.Valuation.ZariskiRiemann.Compact

/-!
# Smooth proper varieties through their function fields

This file describes the varieties, divisors and points of `Definitions.Variety.SmoothProper` by
subrings of the function field, so that they can be studied with valuations.

Let `V` be a smooth proper integral variety over a field `k`, with function field `V.K`. Its local
rings (`localRing`) and the rings of its affine open sets are subrings of `V.K`, and a divisor is
given by a local equation at each point. If `k` is a number field, then by the valuative criterion
of properness every valuation ring of `V.K` that contains `ℚ` contains the local ring of a closed
point (`Atlas.exists_localRing_le`). The support of a divisor is closed
(`Divisor.isClosed_support`), and a local equation clears the poles of its sections
(`Divisor.IsSection.mul_pow_mem_localRing`). A point with values in a field `F` gives a homomorphism
from its local ring to `F` (`Point.specialization`). The other files of this folder and
`New.Vojta.Inequality.Scheme` build on this description.
-/

open AlgebraicGeometry CategoryTheory Module Set FunctionField

namespace SmoothProperVariety

variable {k : Type} [Field k] {V : SmoothProperVariety k}

variable (V) in
/-- A variety is a model of its function field: an integral `k`-scheme with a schematically dense
`V.K`-point, the generic point. -/
theorem isModel : IsModel (K := V.K) V.toBase (V.X.fromSpecStalk (genericPoint V.X)) :=
  isModel_fromSpecStalk V.algebraMap_eq

instance : Algebra.EssFiniteType k V.K := V.isModel.essFiniteType

instance : IsNoetherian V.X := V.toBase.isNoetherian_source

/-- The `dim V` distinguished coordinates `τ` of an atlas form a transcendence basis of the function
field over the number field `k`. -/
theorem Atlas.isTranscendenceBasis [NumberField k] {q s : ℕ} (𝒜 : V.Atlas q s) :
    IsTranscendenceBasis k 𝒜.τ :=
  (𝒜.independent.extendScalars k).isTranscendenceBasis_of_trdeg_le_of_finite
    (by simp [V.isModel.trdeg_eq_of_smoothOfRelativeDimension V.dim])

/-- **A variety is quasi-compact.** Let each point `x` have a chart `U x` around it. Then the charts
of a finite nonempty list of points cover `V`. -/
theorem exists_fin_cover {U : V.X → V.X.affineOpens} (mem : ∀ x, x ∈ (U x).1) :
    ∃ (q : ℕ) (p : Fin (q + 1) → V.X), ∀ x, ∃ i, x ∈ (U (p i)).1 := by
  obtain ⟨T, cover⟩ := CompactSpace.elim_nhds_subcover _ fun x ↦ (U x).1.isOpen.mem_nhds (mem x)
  obtain ⟨q, p, -, range_eq : range p = T⟩ := T.finite_toSet.fin_param
  -- The generic point is put in front only to make the list nonempty.
  refine ⟨q, Fin.cons (genericPoint _) p, fun x ↦ ?_⟩
  obtain ⟨_, ⟨i, rfl⟩, hx⟩ : ∃ y ∈ range p, x ∈ (U y).1 := by
    simpa [range_eq] using cover.ge (mem_univ x)
  exact ⟨i.succ, hx⟩

/-! ### Local rings -/

/-- The local ring of `V` at `x`, as a subalgebra of the function field. Its members are
those of `Scheme.localRing x`, and `Scheme.IsUnitAt x f` unfolds to `IsUnitIn (localRing x) f`. -/
noncomputable def localRing (x : V.X) : Subalgebra k V.K :=
  (V.isModel.stalk x).copy (Scheme.localRing x)
    (Set.ext fun _ ↦ (mem_stalk_fromSpecStalk_iff V.isModel).symm)

variable {x : V.X} {f g : V.K}

theorem localRing_eq : localRing x = V.isModel.stalk x := Subalgebra.copy_eq ..

instance : IsLocalRing (localRing x) := localRing_eq (x := x) ▸ inferInstance

instance : IsFractionRing (localRing x) V.K := localRing_eq (x := x) ▸ inferInstance

instance : Algebra.EssFiniteType k (localRing x) := localRing_eq (x := x) ▸ inferInstance

instance : Algebra.FormallySmooth k (localRing x) :=
  have := SmoothOfRelativeDimension.smooth V.dim V.toBase
  localRing_eq (x := x) ▸ inferInstance

variable (V) in
/-- **Valuative criterion of properness** (existence). Let `k` be a number field, so that `V` is
proper over `ℚ`. A point `q` of `V` with values in a field `L` has a reduction modulo each
valuation ring of `L` that contains `ℚ`. -/
theorem exists_isCentre [NumberField k] {L : Type} [Field L] (q : Spec (.of L) ⟶ V.X)
    {W : ValuationSubring L} (hW : ∀ r : ℚ, (r : L) ∈ W) : ∃ y, IsCentre q W y :=
  exists_isCentre_of_ratCast_mem (V.toBase ≫ Spec.algebraMap ℚ k) q hW

/-- Let `k` be a number field. Every valuation ring of the function field that contains `ℚ` contains
the local ring of a closed point, which lies in some chart of a given atlas. -/
theorem Atlas.exists_localRing_le [NumberField k] {q s : ℕ} (𝒜 : V.Atlas q s)
    {O : ValuationSubring V.K} (hO : O.IsOver ℚ) :
    ∃ i, ∃ x ∈ (𝒜.U i).1, IsClosed {x} ∧ (localRing x : Set V.K) ⊆ O := by
  obtain ⟨y, centre⟩ := V.exists_isCentre (V.X.fromSpecStalk (genericPoint V.X)) hO
  obtain ⟨x, hx, closed⟩ := isClosed_closure.exists_closed_singleton (singleton_nonempty y).closure
  obtain ⟨i, hi⟩ := 𝒜.covers x
  exact ⟨i, x, hi, closed, fun f hf ↦ (V.isModel.dominates_stalk centre).subset <|
    localRing_eq.le (localRing_le_of_specializes (specializes_iff_mem_closure.2 hx) hf)⟩

/-! ### Coordinates -/

/-- The functions `t` are coordinates on an affine chart `U` iff they generate its ring. -/
theorem isCoordinates_iff {U : V.X.affineOpens} {A} (chart : V.isModel.IsAffineChart U.1 A) {s : ℕ}
    {t : Fin s → V.K} : IsCoordinates U t ↔ A = Algebra.adjoin k (range t) := by
  simp only [SetLike.ext_iff, chart.mem_iff_forall_mem_stalk, ← localRing_eq]
  rfl

namespace IsCoordinates

variable {U : V.X.affineOpens} {s : ℕ} {t : Fin s → V.K} (ht : IsCoordinates U t) (hx : x ∈ U.1)
include ht hx

theorem apply_mem_localRing (j : Fin s) : t j ∈ localRing x :=
  (ht _).2 (Algebra.subset_adjoin (mem_range_self j)) x hx

/-- If `t` are coordinates on the nonempty set `U`, then `U` is an affine chart with the ring
`k[t]`. -/
theorem isAffineChart : V.isModel.IsAffineChart U.1 (Algebra.adjoin k (range t)) :=
  have ⟨_, chart⟩ := V.isModel.exists_isAffineChart_of_isAffineOpen U.2 hx
  (isCoordinates_iff chart).1 ht ▸ chart

end IsCoordinates

/-! ### Divisors -/

namespace Divisor

variable {D : V.Divisor} {U : V.X.affineOpens}

theorem eqn_ne_zero (D : V.Divisor) (x : V.X) : D.eqn x ≠ 0 := by
  obtain ⟨U, hx, unit⟩ := D.locally x
  obtain ⟨ne, -⟩ := unit x hx
  exact (div_ne_zero_iff.1 ne).1

/-- A point lies outside the support of `D` iff an equation `f` of `D` at the point is a unit
there. -/
theorem notMem_support_iff (hf : IsUnitIn (localRing x) (f / D.eqn x)) :
    x ∉ D.support ↔ IsUnitIn (localRing x) f := by
  refine not_not.trans ⟨fun unit ↦ ?_, fun unit ↦ ?_⟩
  · simpa [D.eqn_ne_zero x] using hf.mul unit
  · simpa [unit.ne_zero] using! unit.div hf

theorem isClosed_support (D : V.Divisor) : IsClosed D.support := by
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_)
  -- Near `x` the equation at `x` is still an equation, and still a unit.
  obtain ⟨U, hxU, ratio⟩ := D.locally x
  exact ⟨U ∩ {y | IsUnitIn (localRing y) (D.eqn x)},
    fun y ⟨hyU, unit⟩ ↦ (notMem_support_iff (ratio y hyU)).2 unit,
    U.isOpen.inter (isOpen_setOf_isUnitIn _), hxU, not_not.1 hx⟩

/-- At each point of `U`, an equation of `D` on `U` is a unit times the given equation there. -/
theorem IsEquationOn.isUnitIn_div (hf : D.IsEquationOn U f) (hx : x ∈ U.1) :
    IsUnitIn (localRing x) (f / D.eqn x) :=
  hf x hx

theorem IsEquationOn.ne_zero (hf : D.IsEquationOn U f) (hx : x ∈ U.1) : f ≠ 0 :=
  (div_ne_zero_iff.1 (hf.isUnitIn_div hx).ne_zero).1

/-- An equation of `D` on `U` is a unit at each point of `U` outside the support of `D`. -/
theorem IsEquationOn.isUnitIn (hf : D.IsEquationOn U f) (hx : x ∈ U.1) (notMem : x ∉ D.support) :
    IsUnitIn (localRing x) f :=
  (notMem_support_iff (hf.isUnitIn_div hx)).1 notMem

/-- If `g` is a section of `m D` and `f` an equation of `D` on `U`, then `g f ^ m` is regular on
`U`. -/
theorem IsSection.mul_pow_mem_localRing {m : ℕ} (hg : D.IsSection m g) (hf : D.IsEquationOn U f)
    (hx : x ∈ U.1) : g * f ^ m ∈ localRing x := by
  rw [← mul_div_cancel₀ f (D.eqn_ne_zero x), mul_pow, ← mul_assoc]
  exact mul_mem (hg x) (pow_mem (hf.isUnitIn_div hx).mem m)

/-- At a valuation ring above a point of `U`, a section of `m D` has at most `m` times the pole of
`1 / f`, for an equation `f` of `D` on `U`. -/
theorem IsSection.valuation_le {m : ℕ} (hg : D.IsSection m g) (hf : D.IsEquationOn U f)
    (hx : x ∈ U.1) {O : ValuationSubring V.K} (hO : (localRing x : Set V.K) ⊆ O) :
    O.valuation g ≤ O.valuation (f⁻¹ ^ m) :=
  (O.valuation_le_iff_div_mem (by simp [hf.ne_zero hx])).2
    (by simpa using hO (hg.mul_pow_mem_localRing hf hx))

end Divisor

/-! ### Values at a point -/

namespace Point

variable {F : Type} [Field F] [Algebra k F] (P : V.Point F)

/-- A point with values in `F` comes from a morphism `Spec F ⟶ V` with the same image and the same
values of functions. -/
theorem exists_evalAt_eq :
    ∃ p : Spec (.of F) ⟶ V.X, p (IsLocalRing.closedPoint F) = P.pt ∧ evalAt p = P.value := by
  -- Such morphisms correspond to the points `x` with a local homomorphism `φ` from the stalk to
  -- `F`.
  obtain ⟨x, eval, isLocalHom, _⟩ := P
  obtain ⟨φ, rfl⟩ : ∃ φ : _ ⟶ CommRingCat.of F, φ.hom = eval := ⟨CommRingCat.ofHom eval, rfl⟩
  obtain ⟨p, ⟨⟩⟩ := (SpecToEquivOfLocalRing V.X (.of F)).surjective ⟨x, φ, isLocalHom⟩
  exact ⟨p, rfl, rfl⟩

/-- Evaluation at `P`, as a specialization of the function field: a ring homomorphism to `F` from a
subring of `V.K`, here the local ring of `P`. As a function it is `P.value`. -/
noncomputable def specialization : Specialization V.K F where
  domain := (localRing P.pt).toSubring
  toFun := P.value
  toIsRingHomOn := by
    obtain ⟨p, pt_eq, value_eq⟩ := P.exists_evalAt_eq
    simpa only [pt_eq, value_eq] using! isRingHomOn_evalAt p

variable {P} in
/-- A unit of the local ring at `P` has a nonzero value. -/
theorem specialization_ne_zero (hf : IsUnitIn (localRing P.pt) f) : P.specialization f ≠ 0 :=
  P.specialization.map_ne_zero hf.mem hf.inv_mem hf.ne_zero

end Point

end SmoothProperVariety
