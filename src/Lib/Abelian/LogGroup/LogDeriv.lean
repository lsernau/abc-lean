import Lib.Field.Transcendence.DifferentialField
import Lib.LinearAlgebra.Subspace.EchelonBasis
import Lib.Abelian.LogGroup.Basic

/-!
# The logarithmic derivative of a point and its jets

This file studies Kolchin's logarithmic derivative of a point of a group variety, and a differential
field built from it. Let `G` be a commutative group variety over `k` with invariant forms, and `P` a
point over a field `L`. A derivation `δ` of `L` gives a tangent vector at `P`, and `G.logDeriv P δ`
lists the values of the forms on it; on the multiplicative group this is `δ x / x`.

In characteristic zero, if the coordinates of `P` generate `L`, the derivations over any field
between `k` and `L` have a basis dual to some of the forms, a *dual frame*
(`InChart.exists_isDualFrame`). For a basis `D` of the derivations over `k`, the *jets* are the
entries of the `G.logDeriv P (D j)` and their derivatives along `D`, and the *jet field* consists of
the elements of `L` algebraic over the jets of order at most the size of `D`. The `D j` map it into
itself, as the transcendence degree of the jets stops growing by that order; so `P` is a primitive
over it (`isPrimitiveOver_jetField`). `Lib.Abelian.LogGroup.UenoFibration` shows that the generic
fibre over such a field, if it is algebraically closed in `L`, is a coset.

Reference: Kolchin, *Algebraic groups and algebraic dependence*, 1968; for jets, Abramovich,
*Subvarieties of semiabelian varieties*, 1994, §2.1.
-/

open MvPolynomial Module Set IntermediateField FunctionField

variable {k L M ι : Type} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M]

namespace Faltings.GroupWithLogForms.Point

variable {r : ℕ} {G : GroupWithLogForms k r} {P : G.Point L} {o : Fin (r + 1)}
  {x : Fin (r + 1) → L} {δ : Derivation k L L}

/-! ### The logarithmic derivative -/

namespace InChart

variable (h : P.InChart o x)
include h

/-- In a chart without boundary, the value of the `a`-th form on `δ` is the sum of its coefficients
at `x` times the `δ (x l)`. -/
theorem logDeriv_eq_sum (δ : Derivation k L L) (a : G.α) :
    G.logDeriv P δ a = ∑ l, aeval x (G.formCoeff a o l) * δ (x l) := by
  simpa [h.interior] using G.value_eq h.hasCoordinates h.eq_one δ a

/-- If the forms vanish on a derivation, it annihilates the affine coordinates of the point. -/
theorem apply_eq_zero_of_logDeriv_eq_zero (zero : G.logDeriv P δ = 0) (l) : δ (x l) = 0 := by
  obtain ⟨y, has, fixed : ∀ l, δ (y l) = 0⟩ := G.spanning P _ zero
  obtain ⟨t, ht, rfl⟩ := h.hasCoordinates.proportional has
  have constant : δ t = 0 := by simpa [h.eq_one] using fixed o
  simpa [constant, ht] using fixed l

end InChart

/-- The values of the forms at a point are linear in the derivation. -/
theorem isLinearMap_logDeriv (P : G.Point L) : IsLinearMap L (G.logDeriv P) := by
  obtain ⟨o, x, h⟩ := P.exists_inChart
  refine ⟨fun δ δ' ↦ funext fun a ↦ ?_, fun c δ ↦ funext fun a ↦ ?_⟩
  · simp [h.logDeriv_eq_sum, mul_add, Finset.sum_add_distrib]
  · simp [h.logDeriv_eq_sum, Finset.mul_sum, mul_left_comm]

variable (P δ) in
/-- Naturality: if the derivation `u` extends `δ` along an embedding `f` of fields, the logarithmic
derivative of `f P` along `u` is the image of that of `P` along `δ`. -/
theorem logDeriv_map {K : Type} [Field K] [Algebra k K] [Algebra K L] [Algebra K M]
    [IsScalarTower k K L] [IsScalarTower k K M] {f : L →ₐ[K] M} {u : Derivation k M M}
    (extension : ∀ a, u (f a) = f (δ a)) : G.logDeriv (P.map f) u = f ∘ G.logDeriv P δ := by
  obtain ⟨o, x, h⟩ := P.exists_inChart
  have coefficient (q : MvPolynomial _ k) : aeval (f ∘ x) q = f (aeval x q) :=
    (comp_aeval_apply x (f.restrictScalars k) q).symm
  ext a
  simp [h.logDeriv_eq_sum, (h.map f).logDeriv_eq_sum, extension, coefficient]

/-! ### Dual frames and jets -/

variable [Fintype ι]

section Base

variable {K : Type} [Field K] [Algebra k K] [Algebra K L] [IsScalarTower k K L]

variable (P) in
/-- `D` is a dual frame at `P` over the field `K`, between `k` and `L`: a basis of the derivations
of `L / K` that is dual to some of the invariant forms. That is, the `j`-th coordinate of a
derivation is the value on it of one form `a`. For the generic point of a torus and `K = k` this is
the basis `x j * ∂/∂x j`. -/
def IsDualFrame (D : Basis ι L (Derivation K L L)) : Prop :=
  ∀ j, ∃ a, ∀ δ, D.repr δ j = G.logDeriv P (δ.restrictScalars k) a

/-- Let the affine coordinates `x` of `P`, in a chart `o` without boundary, generate `L`. In
characteristic zero the derivations of `L / K` have a basis dual to some of the invariant forms,
indexed like any transcendence basis `u` of `L / K`. -/
theorem InChart.exists_isDualFrame [CharZero K] (h : P.InChart o x)
    (top : adjoin k (range x) = ⊤) {u : ι → L} (hu : IsTranscendenceBasis K u) :
    ∃ D : Basis ι L (Derivation K L L), P.IsDualFrame D := by
  -- The values `ω a δ` of the forms are linear in `δ` and determine it, so some of them serve as
  -- coordinates.
  classical
  have linear : IsLinearMap L (G.logDeriv P) := P.isLinearMap_logDeriv
  let ω (a) : Dual L (Derivation K L L) :=
    { toFun δ := G.logDeriv P (δ.restrictScalars k) a
      map_add' δ δ' := congrFun (linear.map_add (δ.restrictScalars k) (δ'.restrictScalars k)) a
      map_smul' c δ := congrFun (linear.map_smul c (δ.restrictScalars k)) a }
  have separate (δ : Derivation K L L) (zero : ∀ a, ω a δ = 0) : δ = 0 := by
    -- Such a `δ` annihilates the coordinates, which generate `L`.
    have fixed (l) : δ.restrictScalars k (x l) = 0 :=
      h.apply_eq_zero_of_logDeriv_eq_zero (funext zero) l
    ext f
    have mem : f ∈ adjoin k (range x) := by simp [top]
    exact (δ.restrictScalars k).apply_eq_zero_of_mem_adjoin (forall_mem_range.2 fixed) mem
  -- The partial derivatives `B` along `u` show that the space has a basis indexed by `ι`.
  obtain ⟨B : Basis ι L (Derivation K L L), -⟩ := hu.exists_basis_eq_partials
  obtain ⟨D, -, dual : range D.coord ⊆ range ω⟩ :=
    B.exists_range_coord_subset separate (linearIndepOn_empty ..) (empty_subset _)
  refine ⟨D, fun j ↦ ?_⟩
  obtain ⟨a, eq : ω a = D.coord j⟩ := dual (mem_range_self j)
  exact ⟨a, fun δ ↦ (DFunLike.congr_fun eq δ).symm⟩

end Base

/-- **Cramer's rule in a dual frame.** Let the forms have values in the valuation ring `O` on the
fields `θ`. Then the determinant `w` of `θ` in a dual frame `D`, the value of the wedge product of
the dual forms, lies in `O`, and `w` clears the poles of the frame: if a linear form `f` has values
in `O` on `θ`, then each `w * f (D j)` lies in `O`. -/
theorem IsDualFrame.det_mem_and_det_mul_mem [DecidableEq ι] {D : Basis ι L (Derivation k L L)}
    (frame : P.IsDualFrame D) {O : ValuationSubring L} {θ : ι → Derivation k L L}
    (hθ : ∀ l a, G.logDeriv P (θ l) a ∈ O) :
    D.det θ ∈ O ∧
      ∀ f : Dual L (Derivation k L L), (∀ l, f (θ l) ∈ O) → ∀ j, D.det θ * f (D j) ∈ O := by
  -- The matrix `A` of `θ` in the frame consists of values of forms.
  let A := D.toMatrix θ
  have integral (b l) : A b l ∈ O :=
    have ⟨a, dual⟩ := frame b
    mem_of_eq_of_mem (dual _) (hθ l a)
  refine ⟨Matrix.det_mem_of_forall_mem integral, fun f hf j ↦ ?_⟩
  -- Put the values of `f`, a combination of the rows, in place of the `j`-th row.
  have row : f ∘ θ = ∑ b, f (D b) • A b := funext fun l ↦ by
    simpa [A, D.toMatrix_apply, mul_comm, -Basis.sum_repr] using
      congr(f $(D.sum_repr (θ l))).symm
  have replaced : (A.updateRow j (f ∘ θ)).det = D.det θ * f (D j) := by
    rw [row, Matrix.det_updateRow_sum, smul_eq_mul, mul_comm, D.det_apply]
  exact replaced ▸ Matrix.det_mem_of_forall_mem
    (by simp [Matrix.updateRow_apply, ite_mem, hf, integral])

variable (P) (D : Basis ι L (Derivation k L L))

/-- The jets of order `m` of the point `P`: the entries of its logarithmic derivatives
`G.logDeriv P (D j)` along a basis `D` of derivations, with their iterated derivatives of order at
most `m` along the `D j`. For `m` the size of `D` they generate the jet field up to algebraic
elements. -/
noncomputable abbrev jets : ℕ → Set L :=
  Derivation.jets D (range fun p : ι × G.α ↦ G.logDeriv P (D p.1) p.2)

/-- The jet field of `P`: the elements of `L` that are algebraic over `k` and the jets of order at
most the size of the basis `D`. In characteristic zero, jets of higher order add nothing
(`isPrimitiveOver_jetField`); and if `P` is the generic point of a subvariety and `D` is dual to
invariant forms, the fibres of the subvariety over this field are cosets. -/
noncomputable abbrev jetField : IntermediateField k L := algebraicHull k (P.jets D (Fintype.card ι))

/-- `P` is a primitive over the differential field `C` (Kolchin): the derivations `D j` map `C` into
itself, and `C` holds the values of the forms on them. The model is an `x` with `x' / x ∈ C`. -/
structure IsPrimitiveOver (C : IntermediateField k L) : Prop where
  /-- The field `C` is stable under the derivations. -/
  apply_mem (j : ι) {a : L} : a ∈ C → D j a ∈ C
  /-- It holds the values of the forms on them. -/
  logDeriv_mem (j : ι) (a : G.α) : G.logDeriv P (D j) a ∈ C

/-- **The jet field is a differential field**: in characteristic zero each derivation `D j` of the
basis maps it into itself. So `P` is a primitive over it. -/
theorem isPrimitiveOver_jetField [CharZero k] : P.IsPrimitiveOver D (P.jetField D) where
  apply_mem := Derivation.apply_mem_algebraicHull_jets D
  logDeriv_mem j a := subset_algebraicHull (.base _ ⟨(j, a), rfl⟩)

end Faltings.GroupWithLogForms.Point
