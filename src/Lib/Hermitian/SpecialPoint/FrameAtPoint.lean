import Lib.Elimination.Root.Family
import Lib.Elimination.Root.PrimitiveElement
import Lib.Definable.Correspond.Basic
import Lib.Hermitian.SpecialPoint.Cocharacter
import Lib.LinearAlgebra.Spectrum.Integer
import Lib.Hermitian.Datum.Faithful
import Lib.Lie.Root.SplitElement
import Lib.Lie.Padic.Exponential
import Lib.Lie.Automorphism.InnerGroup

/-!
# Frames at special points

This file puts the Lie algebra at a special base point `y` into standard form, by a matrix of
bounded degree and height. A frame at the point `y` is an isomorphism from a split Lie algebra with
a Chevalley basis onto `𝔤_ℂ` that takes the standard Cartan subalgebra to a rational maximal torus
through `y`, and a minuscule coweight to the Hodge cocharacter `-i y`. Bounds are values `σ s` of a
growth scale, a fast increasing sequence indexed by the level `s`; a quantity with such a bound is
called small.

A small datum whose base point lies on a torus with small generators has a small frame at that point
(`IsSmallWithSpecialBasePoint.exists_frameAtPoint`). Indeed some maximal torus through it has small
generators. The frames whose Cartan subalgebra is this torus are the solutions of a system with
small coefficients, so one of them is small (`IsCartanIn.exists_cartan_eq_mem_smallPolyRoots`).
These frames are used in `SpecialPoint.NormCocharacter` and for the integral models of `New.Period`.

Reference: Milne, Shimura varieties and moduli, 2011, §2; Bourbaki, Groupes et algèbres de Lie,
Chapitres VII et VIII, 1975, VIII §2.1, Déf. 1.
-/

open Matrix Submodule

namespace HermitianDatum

variable {n : ℕ} (D : HermitianDatum n)

/-- A *frame at the base point* `y`: an isomorphism from a split Lie algebra with a Chevalley
basis onto `𝔤_ℂ` that takes the standard Cartan subalgebra to a rational maximal torus `𝔱` through
`y`, and a minuscule coweight `μ` to the Hodge cocharacter. It diagonalises the torus. -/
structure FrameAtPoint extends D.Frame ℂ where
  /-- The Lie algebra of the maximal torus. -/
  𝔱 : Submodule ℚ (Fin n → ℚ)
  /-- The Hodge cocharacter, given by its values on the simple roots. -/
  μ : Fin H.rank → ℤ
  /-- The Cartan subalgebra of the frame is the complexified torus, which is therefore maximal. -/
  cartan_eq : toFrame.cartan = 𝔱.complexSpan
  /-- The frame takes `μ` to the Hodge cocharacter `-i y`. -/
  coweight_eq : toFrame.coweight μ = hodgeCocharacter D.base

namespace FrameAtPoint

variable {D} (F : D.FrameAtPoint)

/-- The torus fixes the base point, as it is commutative and contains the Hodge cocharacter. -/
theorem isTorusAt : D.IsTorusAt F.𝔱 D.base := by
  have commutative : F.𝔱.complexSpan ≤ F.𝔱.complexSpan.centralizer :=
    F.cartan_eq ▸ F.isCartanIn.le_centralizer
  rw [D.centralizer_piBaseChange, piBaseChange_le_piBaseChange_iff] at commutative
  refine isTorusAt_of_mem_realSpan base_mem_domain commutative ?_
  rw [← hodgeCocharacter_mem_complexSpan_iff, ← F.coweight_eq, ← F.cartan_eq]
  exact F.coweight_mem_cartan _

/-- The coweights of the frame are cocharacters of the torus. -/
theorem coweight_mem_cocharacters (ν) : F.coweight ν ∈ D.cocharacters F.𝔱.complexSpan :=
  ⟨F.cartan_eq.le (F.coweight_mem_cartan ν), F.isGradingElement_coweight ν⟩

/-- A field that contains the entries of the frame contains those of its coweights. -/
theorem coweight_apply_mem {E : IntermediateField ℚ ℂ} (mem : ∀ i j, F.P.1 i j ∈ E) (ν i) :
    F.coweight ν i ∈ E :=
  sum_mem (t := .univ) fun j _ ↦ mul_mem (mem i j) (F.H.coweight_apply_mem E ν j)

/-- The entries of the matrix of the frame and of its inverse are algebraic numbers of bounded
degree and height: roots of nonzero integer polynomials of size at most `g`. -/
structure SizeLE (g : ℕ) : Prop where
  /-- The entries of the matrix of the frame have size at most `g`. -/
  frame : ∀ i j, F.P.1 i j ∈ Size.smallPolyRoots g ∅
  /-- The entries of its inverse have size at most `g`. -/
  frame_inv : ∀ i j, F.P⁻¹.1 i j ∈ Size.smallPolyRoots g ∅

end FrameAtPoint

variable {D} {σ : GrowthScale} {s : ℕ}

/-! ### Small frames at the base point -/

open Size in
/-- **Small frames.** Let the dimension and the structure constants of a semisimple Lie lattice be
at most `σ s`, and let `T` be a rational Cartan subalgebra spanned by integer vectors with entries
at most `σ s`. Then `T_ℂ` is the Cartan subalgebra of a frame whose entries are roots of nonzero
integer polynomials of size at most `σ (s + 144)`. Here `σ` is a growth scale, and `hσ` says that
the bound `σ s` for sizes is at most the bound `σ.dim (s + 1)` for exponents and numbers of
variables. -/
theorem _root_.LieLattice.IsCartanIn.exists_cartan_eq_mem_smallPolyRoots {L : LieLattice n}
    {T : Submodule ℚ (Fin n → ℚ)} (maximal : L.IsCartanIn ⊤ T) (hL : L.IsKilling)
    (size : L.SizeLE (σ s)) (hσ : σ.Absorbs id) (small : T.SpanSizeLE (σ s)) :
    ∃ F : L.Frame ℂ, F.cartan = T.complexSpan ∧
      ∀ i j, F.φ i j ∈ smallPolyRoots (σ (s + 144)) ∅ := by
  -- There is a frame `F₀` with Cartan subalgebra `T_ℂ`.
  have cartan : L.IsCartanIn ⊤ T.complexSpan := by simpa using maximal.piBaseChange (K := ℂ)
  obtain ⟨F₀, cartan₀⟩ : ∃ F₀ : L.Frame ℂ, F₀.cartan = T.complexSpan :=
    cartan.exists_cartan_eq hL.isSemisimpleSubalgebra_top (by simp)
  -- The matrices `P e` of the frames of the type of `F₀` with Cartan subalgebra in `T_ℂ` form a
  -- set `A`.
  let P (e : Fin n × Fin n → ℂ) := of fun i j ↦ e (i, j)
  let IsFrame (e) := F₀.H.IsHom L (P e) ∧ Function.Injective (P e).mulVec
  let A := {e | IsFrame e ∧ (F₀.H.weightSpace ℂ {0}).map (P e).mulVecLin ≤ T.complexSpan}
  -- Write `T` as the range of an integer matrix `Q`. The second condition says that `P e` maps each
  -- vector of weight zero into the range of `Q`.
  have dim_le := size.dim_le
  obtain ⟨Q, Q_le, rfl⟩ := small.exists_range_eq
  let MapsInto (e) := ∀ a, (∀ j, F₀.H.wt j ≠ 0 → a j = 0) → ∃ b, Q.map Int.cast *ᵥ b = P e *ᵥ a
  have coordinates (e) : e ∈ A ↔ IsFrame e ∧ MapsInto e := by
    simp [A, MapsInto, complexSpan, piBaseChange_range, IsConcreteLE.le_iff,
      ChevalleyLattice.mem_weightSpace_iff, Function.comp_def]
  have definable : IsConstructibleOfSize (σ (s + 102)) ∅ A := by
    -- Both conditions agree at points `e`, `e'` whose coordinates correspond.
    refine .of_agree hσ Set.finite_empty fun Γ _ e e' same ↦ ?_
    have size' : F₀.H.SizeLE (σ (s + 2)) := F₀.H.sizeLE_dim_add_three.mono (by small)
    have frame : Agree σ Γ (s + 102) (IsFrame e) (IsFrame e') :=
      (size.mono (by small)).agree_isHom size' fun i j ↦ same (i, j)
    -- The second is a formula in `n` variables with the small coefficients `Q i j`.
    have into : Agree σ Γ (s + 102) (MapsInto e) (MapsInto e') := by
      simp only [MapsInto, P]
      corresponds
    simpa only [coordinates] using frame.and into
  -- So it has a small point, which is a frame `F` as an injective square matrix is invertible.
  obtain ⟨e, ⟨⟨hom, injective⟩, le⟩, root⟩ :=
    definable.exists_mem_smallPolyRoots Set.finite_empty hσ (by simpa using by small)
      ⟨F₀.φ.uncurry, ⟨F₀.isHom, F₀.injective⟩, cartan₀.le⟩
  let F := LieLattice.IsHom.frame (P := (mulVec_injective_iff_isUnit.1 injective).unit) hom
  -- Its Cartan subalgebra lies in the Cartan subalgebra `T_ℂ`, so the two are equal.
  exact ⟨F, F.isCartanIn.eq_of_le le_top cartan.le_centralizer le, fun i j ↦ root (i, j)⟩

/-- Let the rank, the structure constants and the norm of the base point of the datum be at most
`σ s`, and let the base point lie on a rational torus spanned by integer vectors with entries at
most `σ s`. Then it lies on a maximal torus with generators bounded by `σ (s + 76)`: the centraliser
of the torus costs `20` levels, and a maximal torus in it `56`. Here `σ` is a growth scale, and `hσ`
says that its bound `σ s` for sizes is at most its bound `σ.dim (s + 1)` for exponents and numbers
of variables. -/
theorem IsSmallWithSpecialBasePoint.exists_isCartanIn (hD : D.IsSmallWithSpecialBasePoint (σ s))
    (hσ : σ.Absorbs id) :
    ∃ T : Submodule ℚ (Fin n → ℚ),
      D.base ∈ T.realSpan ∧ D.IsCartanIn ⊤ T ∧ T.SpanSizeLE (σ (s + 76)) := by
  -- Take a maximal torus `T` of the centraliser `Z` of the given torus `U`.
  obtain ⟨size, U, small, commutative, mem⟩ := hD
  have hU : D.IsTorusAt U D.base := isTorusAt_of_mem_realSpan base_mem_domain commutative mem
  let Z := U.centralizer
  have Z_small : Z.SpanSizeLE (σ (s + 20)) :=
    D.spanSizeLE_centralizer (size.toSizeLE.mono (by small)) (small.mono (by small))
  obtain ⟨_, -, -, T, -, cartan : D.IsCartanIn Z T, T_small⟩ :=
    hU.isNormalisedSubalgebra.centralizer.exists_isTorusAt
      (size.toSizeLE.mono (by small)).sizeIn Z_small
  -- It contains `U`, so its centraliser lies in `Z`.
  have commute : U ≤ T.centralizer := le_transporter_comm.1 cartan.le
  have le : U ≤ T := (le_inf hU.le_centralizer commute).trans_eq cartan.inf_centralizer
  refine ⟨T, piBaseChange_mono le mem, ⟨?_, cartan.isSemisimple⟩, T_small⟩
  rw [top_inf_eq, ← inf_of_le_right (centralizer_antitone le), cartan.inf_centralizer]

/-- **Small frames at special points.** If the datum has size at most `σ s` and its base point lies
on a rational torus spanned by integer vectors with entries at most `σ s`, then there is a frame at
the base point of size at most `σ (s + 290)`. Here `σ` is a growth scale, and `hσ` says that its
bound `σ s` for sizes is at most its bound `σ.dim (s + 1)` for exponents and numbers of
variables. -/
theorem IsSmallWithSpecialBasePoint.exists_frameAtPoint (hD : D.IsSmallWithSpecialBasePoint (σ s))
    (hσ : σ.Absorbs id) :
    ∃ F : D.FrameAtPoint, F.SizeLE (σ (s + 290)) := by
  -- Take a maximal torus `T` with small generators.
  obtain ⟨T, base_mem, maximal, T_small⟩ := hD.exists_isCartanIn hσ
  -- It is the Cartan subalgebra of a small frame `F`.
  obtain ⟨F, cartan_eq, F_small⟩ := maximal.exists_cartan_eq_mem_smallPolyRoots (s := s + 121)
    D.isKilling (hD.sizeLE.toSizeLE.mono (by small)) hσ (T_small.mono (by small))
  -- The Hodge cocharacter is a grading in the Cartan subalgebra, so it is a coweight.
  obtain ⟨μ, eq⟩ : ∃ μ, hodgeCocharacter D.base = F.coweight μ :=
    F.exists_eq_coweight (cartan_eq.ge (hodgeCocharacter_mem_complexSpan_iff.2 base_mem))
      (isBoundedGrading_hodgeCocharacter D.base_mem_domain)
  exact ⟨{ F with 𝔱 := _, μ, cartan_eq, coweight_eq := eq.symm },
    fun i j ↦ Size.mem_smallPolyRoots_of_le (F_small i j) (by omega),
    by simpa using Size.inv_apply_mem_smallPolyRoots (by small [hD.sizeLE.dim_le]) F_small⟩

end HermitianDatum
