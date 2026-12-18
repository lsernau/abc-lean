import Lib.Pluricanonical.Basic
import Lib.Birational.LinearSystem
import Lib.Elimination.Ideal.Saturation
import Lib.Valuation.Place.SpecializationExtension
import Lib.Valuation.ZariskiRiemann.Chart
import Lib.Valuation.Derivation.Coordinates
import Lib.Height.Roots
import Lib.Polynomial.Derivative.Bivariate
import Lib.Projective.Smooth.System

/-!
# Smooth projective models of a function field

This file describes a smooth projective variety by its generic point. Let `R` be a field over a
domain `A` with field of fractions `k`, and `x : ι → R` homogeneous coordinates. The chart `b` is
the ring `A[x / x b]`. The point `x` is a smooth model of dimension `n` (`IsSmoothModel`) if each
valuation ring of `R` over `A` contains a chart whose local ring at its centre has `n` of the ratios
`x i / x b` as coordinates: a transcendence basis whose differentials generate all differentials.
`HasLocalCoordinates` forgets the embedding; it holds for any smooth proper model.

The Jacobian criterion (`isSmoothModel_of_isSmoothSystem`) gives a smooth model if the ratios
generate `R`, the transcendence degree is at least `n`, and the forms vanishing at `x` have tangent
spaces of dimension at most `n + 1`. Indeed the tangent space of a chart lies in that of the cone
and omits the radial direction, and Nakayama's lemma applies. A power of a smooth model is a smooth
model, by the Segre embedding (`IsSmoothModel.segre`). The files on the Shafarevich
theorems, on rigid varieties and on pluricanonical moduli use this notion.
-/

namespace FunctionField

open MvPolynomial Matrix.Module Set Module

variable {A k R ι : Type} [CommRing A] [Field k] [Field R] [Algebra k R] [Algebra A R] {n d : ℕ}
  {x : ι → R} {b : ι} {G : Set (MvPolynomial ι A)}

variable [Fintype ι]

instance : Algebra.FiniteType A (chart A x b) :=
  inferInstanceAs (Algebra.FiniteType A (Algebra.adjoin A (range _)))

/-! ### Smooth equations -/

/-- The substitution of an invertible matrix `g` takes equations of `x` to equations of `g⁻¹ x`. -/
theorem mapsTo_vanishingForms_inv_smul [DecidableEq ι] (g : GL ι A) :
    MapsTo (aeval g.val.toMvPolynomial) (vanishingForms A d x) (vanishingForms A d (g⁻¹ • x)) :=
  fun _ ⟨⟨e, le, form⟩, root⟩ ↦
    ⟨⟨e, le, isHomogeneous_aeval_toMvPolynomial _ form⟩, by rwa [← aeval_smul, smul_inv_smul]⟩

namespace IsSmoothSystem

/-- Let the forms `G` be a smooth system with bound `n + 1` that vanishes at a point `p` with
`p b = 1`. Then the tangent vectors at `p` whose coordinate `b` is zero, that is, those of the
affine chart, form a space of dimension at most `n`. -/
theorem finrank_inf_ker_le [Algebra A k] (hG : IsSmoothSystem (n + 1) G) {p : ι → k}
    (mem : G ⊆ vanishingForms A d p)
    (one : p b = 1) : finrank k ↥(zariskiTangentSpace G p ⊓ LinearMap.ker (.proj b)) ≤ n := by
  set T := zariskiTangentSpace G p
  have euler : p ∈ T := fun f hf root ↦ by
    obtain ⟨e, -, form⟩ := (mem hf).1
    simpa [derivAlong_apply, root] using congrArg (aeval p) form.sum_X_mul_pderiv
  have lt : T ⊓ LinearMap.ker (.proj b) < T := inf_lt_left.2 fun le ↦ by simpa [one] using le euler
  have le : finrank k T ≤ n + 1 :=
    hG k p (Function.ne_iff.2 ⟨b, by simp [one]⟩) fun f hf ↦ (mem hf).2
  exact Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt lt).trans_le le)

/-- If the equations of degree at most `d` of `x` are a smooth system, so are those of `g • x` for
an invertible matrix `g` over `A`. -/
theorem vanishingForms_smul [DecidableEq ι] (hx : IsSmoothSystem n (vanishingForms A d x))
    (g : GL ι A) : IsSmoothSystem n (vanishingForms A d (g • x)) :=
  (hx.aeval_toMvPolynomial g⁻¹).mono (mapsTo_vanishingForms_inv_smul g⁻¹).image_subset

end IsSmoothSystem

/-! ### Smooth models -/

variable (A) in
/-- The homogeneous coordinates `x` give a projective model of the field `R` that is smooth of
dimension `n` over `A`. Precisely, each valuation ring `O` over `A` contains some chart
`A[x / x b]`, and the local ring of this chart at the centre of `O` has `n` of the ratios
`x i / x b` as coordinates (`IsLocalCoordinates`); these are étale coordinates if `A` is normal. -/
def IsSmoothModel {ι : Type} (n : ℕ) (x : ι → R) : Prop :=
  ∀ O : ValuationSubring R, O.IsOver A → ∃ b, InChart x b O ∧
    ∃ u : Fin n → ι, IsLocalCoordinates (localAt (chart A x b) O) fun i ↦ x (u i) / x b

variable (A R n) in
/-- Each valuation ring of `R` over `A` contains a ring with `n` coordinates (`IsLocalCoordinates`),
as the local ring at its centre on a smooth proper model over `A` is. -/
def HasLocalCoordinates : Prop :=
  ∀ O : ValuationSubring R, O.IsOver A →
    ∃ (B : Subalgebra A R) (u : Fin n → R), (B : Set R) ⊆ O ∧ IsLocalCoordinates B u

omit [Fintype ι] in
/-- The local rings of a smooth model have coordinates. -/
theorem IsSmoothModel.hasLocalCoordinates (hx : IsSmoothModel A n x) : HasLocalCoordinates A R n :=
  fun O hO ↦ have ⟨_, hb, _, chart⟩ := hx O hO
    ⟨_, _, (hb.dominates_localAt hO).subset, chart⟩

/-- A field with `n` local coordinates over `k` has transcendence degree `n`. -/
theorem HasLocalCoordinates.trdeg_eq (h : HasLocalCoordinates k R n) : Algebra.trdeg k R = n := by
  obtain ⟨B, u, -, chart⟩ := h ⊤ ValuationSubring.isOver_top
  simpa using chart.basis.trdeg_eq_fintypeCard

variable [IsDomain A] [Algebra A k] [IsFractionRing A k]

omit [Algebra k R] [Fintype ι] in
/-- **A power of a smooth model is a smooth model.** Let `x` be a smooth model of dimension `n`. Let
the images of `m` embeddings `j a : R → L` generate `L` over `k`, of transcendence degree at least
`m * n`. Then the Segre coordinates, the products of one coordinate of each factor, are a smooth
model of `L` of dimension `m * n`. -/
theorem IsSmoothModel.segre (hx : IsSmoothModel A n x) {L : Type} [Field L] [Algebra A L]
    [Algebra k L] [IsScalarTower A k L] {m : ℕ}
    {j : Fin m → R →ₐ[A] L} (top : IntermediateField.adjoin k (⋃ a, range (j a)) = ⊤)
    (le_trdeg : ↑(m * n) ≤ Algebra.trdeg k L) :
    IsSmoothModel A (m * n) fun c : Fin m → ι ↦ ∏ a, j a (x (c a)) := by
  -- At `V` take a chart `c a` of each factor, with the local ring `C a` and the coordinates `u a`.
  intro V hV
  set X := fun c : Fin m → ι ↦ ∏ a, j a (x (c a))
  let O (a) := V.comap (j a : R →+* L)
  choose c hc u hu using fun a ↦ hx (O a) ((V.isOver_comap_iff (j a)).2 hV)
  let C (a) := localAt (chart A x (c a)) (O a)
  -- The affine coordinates of the chart `c` are the products of those of the factors.
  have product (c') : X c' / X c = ∏ a, j a (x (c' a) / x (c a)) := by simp [X]
  have factor (a i) : X (Function.update c a i) / X c = j a (x i / x (c a)) := by
    rw [product, Fintype.prod_eq_single a fun a' ne ↦ by simp [ne, (hc a').1], Function.update_self]
  have inChart : InChart X c V :=
    ⟨Finset.prod_ne_zero_iff.2 fun a _ ↦ (map_ne_zero _).2 (hc a).1,
      fun c' ↦ product c' ▸ prod_mem fun a _ ↦ (hc a).2 _⟩
  -- So its local ring `S` is also that of the ring `B` that the `C a` generate.
  let S := localAt (chart A X c) V
  let B := Algebra.adjoin A (⋃ a, j a '' C a)
  have chart_le : chart A X c ≤ B := chart_le_iff.2 fun c' ↦ product c' ▸ prod_mem fun a _ ↦
    Algebra.subset_adjoin (mem_iUnion_of_mem a ⟨_, (hc a).localAt.2 _, rfl⟩)
  have factor_le (a) : C a ≤ S.comap (j a) := by
    have le : chart A x (c a) ≤ (chart A X c).comap (j a) := chart_le_iff.2 fun i ↦
      show j a _ ∈ chart A X c from factor a i ▸ Algebra.subset_adjoin ⟨_, rfl⟩
    rintro f ⟨s, hs, unit, cleared⟩
    exact ⟨j a s, le hs, (V.valuation_comap_eq_one_iff _).1 unit, map_mul (j a) s f ▸ le cleared⟩
  have same : localAt B V = S :=
    (localAt_le_localAt <| Algebra.adjoin_le <| iUnion_subset fun a ↦
      image_subset_iff.2 (factor_le a)).antisymm (localAt_mono chart_le V)
  -- The coordinates of the factors are coordinates on `B`.
  let e : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  have coordinates :
      IsLocalCoordinates B fun q ↦ j (e q).1 (x (u (e q).1 (e q).2) / x (c (e q).1)) :=
    (IsLocalCoordinates.prod hu top (by simpa using le_trdeg)).comp_equiv e
  refine ⟨c, inChart, fun q ↦ Function.update c (e q).1 (u (e q).1 (e q).2), ?_⟩
  simpa only [factor, same] using coordinates.localAt V

variable [IsScalarTower A k R]

/-- **Jacobian criterion.** Let the ratios of the coordinates of `x ≠ 0` generate `R`, of
transcendence degree at least `n` over `k`. If the forms of degree at most `d` over `A` that
vanish at `x` have tangent spaces of dimension at most `n + 1` at all their nonzero zeros, then `x`
is a smooth model of dimension `n` over `A`. -/
theorem isSmoothModel_of_isSmoothSystem (smooth : IsSmoothSystem (n + 1) (vanishingForms A d x))
    (ne : x ≠ 0) (birational : IsBirationalSystem k (range x)) (le_trdeg : n ≤ Algebra.trdeg k R) :
    IsSmoothModel A n x := by
  -- Let `p` be the closed point of the local ring `S` of a chart `b`, with the affine coordinates
  -- `y`.
  intro O hO
  set G := vanishingForms A d x
  obtain ⟨b, hb⟩ := exists_inChart ne O
  have : IsFractionRing (chart A x b) R := Subalgebra.isFractionRing_of_adjoin_eq_top
    (birational.adjoin_div_eq_top hb.1) Algebra.subset_adjoin
  let S := localAt (chart A x b) O
  have : IsLocalRing S := (hb.dominates_localAt hO).isLocalRing
  let F := IsLocalRing.ResidueField S
  have : IsLocalHom (algebraMap S F) := inferInstanceAs (IsLocalHom (IsLocalRing.residue S))
  let y (l) : S := ⟨x l / x b, hb.localAt.2 l⟩
  let p := algebraMap S F ∘ y
  have one : y b = 1 := Subtype.ext (div_self hb.1)
  have root {f} (hf : f ∈ G) : aeval y f = 0 := by
    obtain ⟨⟨e, -, form⟩, zero⟩ := hf
    have ratios : aeval (x · / x b) f = 0 := by rw [form.aeval_div, zero, zero_div]
    exact Subtype.ext ((comp_aeval_apply y S.val _).trans ratios)
  have value (f : MvPolynomial ι A) : aeval p f = algebraMap S F (aeval y f) :=
    aeval_algebraMap_apply ..
  -- The part `W` of the tangent space `T` in the chart has dimension at most `n`.
  let T := zariskiTangentSpace G p
  let W := T ⊓ LinearMap.ker (.proj b)
  have at_p : G ⊆ vanishingForms A d p := fun f hf ↦ ⟨hf.1, by simp [value, root hf]⟩
  have le : finrank F W ≤ n := smooth.finrank_inf_ker_le at_p (by simp [p, one])
  -- Each derivation `δ` from `S` to its residue field gives a member of `W`.
  have tangent (ξ) (δ : Derivation A S F) (eq : ∀ l, δ (y l) = (1 : S) • ξ l) : ξ ∈ W := by
    obtain rfl : δ ∘ y = ξ := funext (by simpa using eq)
    refine ⟨fun f hf _ ↦ ?_, by simp [one]⟩
    simpa [derivAlong_apply, value, root hf, Algebra.smul_def, mul_comm] using
      (δ.map_aeval_eq_sum_pderiv y f).symm
  -- So `n` of the `y l` are coordinates.
  obtain ⟨u, chart, -⟩ := exists_isLocalCoordinates_of_finrank_le (k := k) (ι := Fin n)
    (span_range_eq_top_of_eq_localAt (y := y) rfl) tangent (by simpa) (by simpa)
  exact ⟨b, hb, u, chart⟩

end FunctionField
