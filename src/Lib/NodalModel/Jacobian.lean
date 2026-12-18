import Definitions.Curve.Nodal
import Lib.CommAlg.Affine.JacobianCriterion
import Lib.CommAlg.Etale.Presentation

/-!
# The dualising derivation of a complete intersection curve

This file describes the dualising module `ω` of an affine complete intersection curve by a
derivation. Let `A` be a commutative ring and `B = S / (f₁, …, fₙ)`, where `S` has étale coordinates
`x₀, …, xₙ` (functions that define an étale map to affine space). The Jacobian determinant
`p ↦ det ∂(p, f₁, …, fₙ) / ∂x` induces an `A`-derivation `δ` of `B`. It is called a dualising
derivation (`IsDualising`), since on a complete intersection curve it is `d / θ` for a generator
`θ` of `ω`.

The main result is that for every `a` the ideal `(δ a)` does not depend on the presentation
(`IsDualising.apply_dvd_apply`). Indeed `δ a` is the determinant of a square presentation matrix of
`Ω / (da)`, and Fitting's lemma compares such determinants. Every derivation is proportional to `δ`,
so if `B` is a domain, a nonzero `δ` is unique up to a unit (`IsDualising.exists_isUnit_mul`).
A curve with a dualising derivation also has one, possibly different, for which `S` is a polynomial
ring (`IsDualising.exists_polynomial_jacobian`). In
`Lib.NodalModel.Basic` the singular locus is defined by the vanishing of the values of `δ`.

Reference: Fitting, Die Determinantenideale eines Moduls, 1936; Kunz, Kähler Differentials, 1986,
ch. 10; Liu, Algebraic Geometry and Arithmetic Curves, 2002.
-/

open MvPolynomial Matrix
open Algebra (CoordinatePresentation IsEtaleCoordinates)
open FunctionField (jacobian partials partials_X)

noncomputable section

open Submodule in
/-- **Fitting's lemma.** Let a module be presented by the square matrix `M`. If the rows of a square
matrix `J` are relations between generators `e` of this module, then `det M` divides `det J`. -/
theorem Matrix.det_dvd_det_of_generators_relations {R ι κ : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {M : Matrix ι ι R} {J : Matrix κ κ R} {e : κ → (ι → R) ⧸ span R (.range M.row)}
    (spans : ∀ i, mkQ _ (Pi.single i 1) ∈ span R (.range e))
    (relation : ∀ j, ∑ l, J j l • e l = 0) :
    M.det ∣ J.det := by
  -- Lift the generators to the rows of `P`. Then `J P = V M` and `1 - P' P = U M`.
  let q := mkQ (span R (.range M.row))
  obtain ⟨P, lifts⟩ : ∃ P : Matrix κ ι R, ∀ l, q (P l) = e l :=
    Classical.skolem.1 fun l ↦ mkQ_surjective _ (e l)
  obtain ⟨P', generates⟩ : ∃ P' : Matrix ι κ R, ∀ i, ∑ l, P' i l • e l = q (Pi.single i 1) :=
    Classical.skolem.1 fun i ↦ (mem_span_range_iff_exists_fun R).1 (spans i)
  have rows {c} (zero : q c = 0) : ∃ v, v ᵥ* M = c := by simpa [q, ← range_vecMulLinear] using zero
  choose V hV using fun j ↦ rows (c := J j ᵥ* P) (by simp [vecMul_eq_sum, lifts, relation])
  choose U hU using fun i ↦ rows (c := Pi.single i 1 - P' i ᵥ* P)
    (by simp [vecMul_eq_sum, lifts, generates])
  replace hV : of V * M = J * P := funext hV
  replace hU : of U * M = 1 - P' * P :=
    ext fun i j ↦ by simpa [one_eq_pi_single] using! congrFun (hU i) j
  have blocks : fromBlocks (of U) (-P') (of V) J * fromBlocks M 0 0 1 =
      fromBlocks 1 (-P') 0 J * fromBlocks 1 0 P 1 := by
        simp [fromBlocks_multiply, hU, hV, sub_eq_add_neg]
  exact Dvd.intro_left _ (by simpa using congr(det $blocks))

namespace Curve

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}
  {δ : Derivation A B B}

/-- The derivation `δ` is dualising if it is `p ↦ det ∂(p, f₁, …, fₙ) / ∂x` for some presentation
`B = S / (f₁, …, fₙ)`, where `S` has étale coordinates `x₀, …, xₙ`. On a complete intersection curve
this is `d / θ` for a generator `θ` of the dualising module. For a plane curve `f(x, y) = 0` it is
`f_y ∂/∂x - f_x ∂/∂y`, and `θ = dx / f_y`. -/
def IsDualising (δ : Derivation A B B) : Prop :=
  ∃ (n : ℕ) (P : CoordinatePresentation A B (n + 1) n),
    ∀ p, δ (P.π p) = P.π (jacobian (partials A P.coord) (Fin.cons p P.relation))

/-- If `B = S / (f₁, …, fₙ)` and `S` has étale coordinates `x₀, …, xₙ`, then
`p ↦ det ∂(p, f₁, …, fₙ) / ∂x` descends to a derivation of `B`. -/
theorem exists_isDualising_apply_eq (P : CoordinatePresentation A B (n + 1) n) :
    ∃ δ : Derivation A B B, IsDualising δ ∧
      ∀ p, δ (P.π p) = P.π (jacobian (partials A P.coord) (Fin.cons p P.relation)) := by
  -- The determinant is linear in `dp`. It vanishes at each `f i`: a row is repeated.
  algebraize [P.π.toRingHom]
  let d := KaehlerDifferential.D A P.Ring
  let D := (P.etale.basis.det.toLinearMap (d ∘ Fin.cons 0 P.relation) 0).compDer d
  have expand (p) : D p = jacobian (partials A P.coord) (Fin.cons p P.relation) := by
    simp [D, d, P.etale.jacobian_eq_det, Fin.comp_cons]
  have kills (i) : D (P.relation i) = 0 := (expand _).trans (det_zero_of_row_eq i.succ_ne_zero rfl)
  obtain ⟨δ, hδ⟩ :=
    ((Algebra.linearMap P.Ring B).compDer D).exists_descend P.surjective P.ker_eq (by simp [kills])
  have apply_eq (p) := (hδ p).trans (congrArg P.π (expand p))
  exact ⟨δ, ⟨n, P, apply_eq⟩, apply_eq⟩

/-! ### Presentations by polynomials -/

/-- A derivation that is the Jacobian determinant for a presentation by polynomials
(`Derivation.IsDualising`) is dualising. By definition `jacobianWith f p` is
`jacobian pderiv (Fin.cons p f)`. -/
theorem IsDualising.of_presentation (hδ : δ.IsDualising) : IsDualising δ :=
  have ⟨n, P, eq⟩ := hδ
  ⟨n, .ofPresentation P, by rwa [partials_X]⟩

/-- A curve with a dualising derivation has one that comes from a presentation by polynomials, as
`Derivation.IsDualising` asks. -/
theorem IsDualising.exists_polynomial_jacobian (hδ : IsDualising δ) :
    ∃ δ' : Derivation A B B, δ'.IsDualising := by
  -- The space `S` has a presentation `P` with `n + 1` more variables than equations. Over `S` the
  -- curve has a presentation `R` with no variable and `n` equations.
  obtain ⟨n, ⟨S, x, hx, π, onto, f, ker_eq⟩, -⟩ := hδ
  obtain ⟨ι, σ, _, _, P, dimension : Nat.card ι - Nat.card σ = Nat.card (Fin (n + 1))⟩ :=
    hx.isStandardSmoothOfRelativeDimension.out
  algebraize [π.toRingHom]
  let G : Algebra.Generators S B PEmpty.{1} := .ofSurjectiveAlgebraMap onto
  have restrict : G.ker.comap C = Ideal.span (.range f) := by
    ext; simp [← ker_eq, G.ker_eq_ker_aeval_val, RingHom.algebraMap_toAlgebra]
  let R : Algebra.Presentation S B _ (Fin n) := ⟨G, C ∘ f, by
    rw [Set.range_comp, ← Ideal.map_span, ← restrict]
    exact Ideal.map_comap_of_surjective _ (C_surjective _) _⟩
  -- So their composite has one more variable than it has equations. Number both.
  have count : Nat.card (PEmpty.{1} ⊕ ι) = Nat.card (Fin n ⊕ σ) + 1 := by
    simp at dimension ⊢
    omega
  let Q := (R.comp P.toPresentation).reindex (Finite.equivFinOfCardEq count).symm
    (Finite.equivFin _).symm
  obtain ⟨δ', -, eq⟩ := exists_isDualising_apply_eq (.ofPresentation Q)
  exact ⟨δ', _, Q, by rwa [partials_X] at eq⟩

namespace IsDualising

variable (hδ : IsDualising δ)
include hδ

theorem finitePresentation : Algebra.FinitePresentation A B :=
  have ⟨_, P, _⟩ := hδ
  have := P.etale.smooth
  .of_surjective P.surjective (Submodule.fg_def.2 ⟨_, Set.finite_range _, P.ker_eq.symm⟩)

/-! ### Tangent vectors -/

/-- **Cramer's rule.** Every derivation `d` of `B` is proportional to a dualising derivation `δ`:
`δ u • d v = δ v • d u` for all `u` and `v`. -/
theorem smul_comm {M : Type*} [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    (d : Derivation A B M) (u v : B) : δ u • d v = δ v • d u := by
  obtain ⟨n, P, apply_eq⟩ := hδ
  obtain ⟨p, rfl⟩ := P.surjective u
  obtain ⟨q, rfl⟩ := P.surjective v
  -- Apply Cramer's rule to `(p, f)`. The equations vanish on `B`, so only the term of `p` remains.
  simpa [apply_eq, Fin.sum_univ_succ] using P.etale.jacobian_smul P.π d (Fin.cons p P.relation) q

open KaehlerDifferential in
/-- Map `B` to a field `L` and the base to constants `k`. If `δ b ≠ 0` in `L`, then `db / δ b` is
the form dual to `δ`: one has `da = δ a • (db / δ b)` for all `a`. -/
theorem D_eq_smul (k : Type*) {L : Type*} [CommRing k] [Field L] [Algebra A k] [Algebra A L]
    [Algebra B L] [Algebra k L] [IsScalarTower A k L] [IsScalarTower A B L] {b : B}
    (ne : algebraMap B L (δ b) ≠ 0) (a : B) : D k L (algebraMap B L a) =
      algebraMap B L (δ a) • (algebraMap B L (δ b))⁻¹ • D k L (algebraMap B L b) := by
  rw [SMulCommClass.smul_comm, eq_inv_smul_iff₀ ne]
  simpa using hδ.smul_comm (((D k L).restrictScalars A).compAlgebraMap B) b a

/-- If `δ a` vanishes at a prime `p` of `B`, then there is a nonzero tangent vector `D` at `p` with
`D a = 0`. -/
theorem exists_derivation_apply_eq_zero (p : Ideal B) [p.IsPrime] {a : B} (ha : δ a ∈ p) :
    ∃ D : Derivation A B p.ResidueField, D ≠ 0 ∧ D a = 0 := by
  obtain ⟨n, P, apply_eq⟩ := hδ
  obtain ⟨s, rfl⟩ := P.surjective a
  obtain ⟨D, ne, kills⟩ := P.exists_derivation_ne_zero_of_jacobian_mem
    (y := Fin.cons s P.relation) (by simp) (by rwa [← apply_eq])
  exact ⟨D, ne, kills 0⟩

/-! ### Independence of the presentation -/

variable {δ' : Derivation A B B} (hδ' : IsDualising δ')
include hδ'

open Submodule in
/-- **Independence of the presentation.** Let `δ` and `δ'` be the Jacobian derivations of two
presentations of the curve. Then `δ a` divides `δ' a` for every function `a`. Indeed each of them is
the determinant of a square matrix of relations that defines the module `Ω / (da)`. -/
theorem apply_dvd_apply (a : B) : δ a ∣ δ' a := by
  -- In two presentations let `G`, `G'` be the matrices of the gradients of `a` and of the
  -- equations.
  obtain ⟨n, P, apply_eq⟩ := hδ
  obtain ⟨n', P', apply_eq'⟩ := hδ'
  obtain ⟨p, rfl⟩ := P.surjective a
  obtain ⟨p', hp'⟩ := P'.surjective (P.π p)
  let y : Fin (n + 1) → P.Ring := Fin.cons p P.relation
  let y' : Fin (n' + 1) → P'.Ring := Fin.cons p' P'.relation
  let G := of fun j ↦ P.gradient (y j)
  let G' := of fun j ↦ P'.gradient (y' j)
  -- The gradient modulo the rows of `G` is a derivation `d` with `d a = 0`.
  let q := mkQ (span B (.range G.row))
  have rows (j) : ∑ i, G j i • q (Pi.single i 1) = 0 :=
    calc _ = q (G j) := by simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']
      _ = 0 := (Quotient.mk_eq_zero _).2 (subset_span ⟨j, rfl⟩)
  obtain ⟨d, hd⟩ : ∃ d : Derivation A B _, ∀ i, d (P.π (P.coord i)) = q (Pi.single i 1) :=
    P.exists_derivation_of_tangent (rows ·.succ)
  have kills : d (P.π p) = 0 := by simpa only [P.etale.apply_algHom P.π d p, hd] using! rows 0
  -- By the chain rule its values at the other coordinates span, with the rows of `G'` as relations.
  have zero : ∀ j, d (P'.π (y' j)) = 0 := by simp [Fin.forall_fin_succ, y', hp', kills]
  have spans : ∀ b, d b ∈ span B (.range fun i ↦ d (P'.π (P'.coord i))) :=
    (P'.forall_apply_mem_iff d).2 fun i ↦ subset_span ⟨i, rfl⟩
  calc δ (P.π p) = G.det := (apply_eq p).trans (P.π.map_det _)
    _ ∣ G'.det := det_dvd_det_of_generators_relations (fun i ↦ hd i ▸ spans _)
      fun j ↦ (P'.etale.apply_algHom P'.π d _).symm.trans (zero j)
    _ = δ' (P.π p) := by rw [← hp', apply_eq']; exact (P'.π.map_det _).symm

/-- Two dualising derivations of an integral curve differ by a unit, if one of them has a nonzero
value `δ a`. -/
theorem exists_isUnit_mul [IsDomain B] {a : B} (ha : δ a ≠ 0) :
    ∃ u, IsUnit u ∧ ∀ b, δ b = δ' b * u := by
  -- Their values at `a` divide each other, and they are proportional.
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd (hδ'.apply_dvd_apply hδ a) (hδ.apply_dvd_apply hδ' a)
  have cramer (b) : δ a * δ' b = δ b * δ' a := hδ.smul_comm δ' a b
  exact ⟨u, u.isUnit, fun b ↦ mul_left_cancel₀ ha (by linear_combination -δ b * hu - u * cramer b)⟩

end IsDualising

end Curve
