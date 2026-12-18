import Mathlib
import Lib.NodalModel.Node.Ideal
import Lib.Curve.Scheme.OfFunctionField
import Lib.Derivation.Wronskian
import Lib.Curve.CanonicalNorm.Defs
import Lib.Curve.SmoothAffine
import Lib.Curve.VectorField.LogarithmicForm
import Lib.Curve.VectorField.TangentField

/-!
# Generators of the dualising sheaf

This file proves two facts on an affine nodal curve `B` over a ring `A` that are applied to the
charts of a model. Its derivation is `δ b = db / θ` for a generator `θ` of the dualising module. An
example is `A[x, y]/(x y - c)` with `θ = dx / x`.

On one open set of a model two such forms `θ` differ by a unit, by Fitting's lemma
(`IsNodal.isUnitIn_formRatio`). A chart restricts to a smaller affine open set with the same form
(`IsNodal.exists_dual_of_le`), so two charts are compared on their intersection.
`Lib.NodalModel.Scheme` applies this to the affine open sets of a proper model.

Reference: Deligne, Mumford, The irreducibility of the space of curves of given genus, 1969, §1; for
the generator at a node, Mumford, Stability of projective varieties, 1977, proof of Theorem 5.10;
The Stacks project, Lemma 109.19.3.
-/

open FunctionField AlgebraicGeometry

noncomputable section

namespace Curve

variable {R A F K : Type} [CommRing R] [CommRing A] [Field F] [Field K] [Algebra R K] [Algebra F K]
  {X : Scheme.{0}} {t : X ⟶ Spec (.of R)} {η : Spec (.of K) ⟶ X} {V : X.Opens} {θ θ' : Ω[K⁄F]}

/-- **Restriction of a nodal chart.** Let the ring `B` of an affine chart `U` of a model over `R` be
a nodal curve over an `R`-algebra `A` for a derivation dual to the form `θ`. Let `V ≤ U` be a
non-empty affine open set whose sections are an `A`-algebra, compatibly with values in `K`. Then `V`
is a nodal curve for a derivation dual to `θ`, over each étale extension `A'` of `A` that acts on
its sections. -/
theorem IsNodal.exists_dual_of_le [Algebra R A] [Algebra A K]
    [IsScalarTower R A K] {B : Subalgebra A K} {δ : Derivation A B B} (hδ : IsNodal δ)
    {h : IsModel t η} {U : X.Opens} (hU : h.IsAffineChart U (B.restrictScalars R))
    (dual : ∀ b, diff F (algebraMap B K b) = algebraMap B K (δ b) • θ)
    (hV : IsAffineOpen V) (le : V ≤ U) (mem : ⊤ ≤ η ⁻¹ᵁ V) [Algebra A Γ(X, V)]
    (value : ∀ a, sectionValue η V (algebraMap A _ a) = algebraMap A K a) (A' : Type) [CommRing A']
    [Algebra A A'] [Algebra A' Γ(X, V)] [IsScalarTower A A' Γ(X, V)] [Algebra.Etale A A'] :
    ∃ d : Derivation A' Γ(X, V) Γ(X, V), IsNodal d ∧
      ∀ s, diff F (sectionValue η V s) = sectionValue η V (d s) • θ := by
  -- The restriction `φ` of functions is an étale map of `A`-algebras.
  obtain ⟨φ, hφ, φ_value⟩ : ∃ φ : B →+* Γ(X, V), φ.Etale ∧
      ∀ b, sectionValue η V (φ b) = algebraMap B K b := hU.exists_etale hV le mem
  have commutes (a) : φ (algebraMap A B a) = algebraMap A _ a :=
    h.sectionValue_injective mem ((φ_value _).trans (value a).symm)
  exact hδ.exists_dual_of_etale A' (φ := ⟨φ, commutes⟩) hφ (sectionValueHom mem)
    (by simpa [sectionValueHom_apply, φ_value] using! dual)

/-- **Two generators of the dualising sheaf.** Let the sections over an open set `V` of a model be a
nodal curve over `A` for two derivations, dual to the forms `θ ≠ 0` and `θ'`. Then `θ' / θ` is a
unit at each point of `V`. -/
theorem IsNodal.isUnitIn_formRatio (h : IsModel t η) [Algebra A Γ(X, V)]
    {d d' : Derivation A Γ(X, V) Γ(X, V)} (hd : IsNodal d) (hd' : IsNodal d') (hθ : θ ≠ 0)
    (dual : ∀ s, diff F (sectionValue η V s) = sectionValue η V (d s) • θ)
    (dual' : ∀ s, diff F (sectionValue η V s) = sectionValue η V (d' s) • θ') {y : X} (hy : y ∈ V) :
    IsUnitIn (h.stalk y) (formRatio θ' θ) := by
  -- By Fitting's lemma `d = d' u` for a unit `u`. Compare the two expressions for `ds`.
  have mem := h.top_le_preimage_of_mem hy
  have := h.isIntegral
  have : Nonempty V := ⟨⟨y, hy⟩⟩
  obtain ⟨s, hs⟩ := hd.exists_apply_ne_zero
  obtain ⟨u, unit, multiple⟩ := hd.isDualising.exists_isUnit_mul hd'.isDualising hs
  replace hs : d' s ≠ 0 := left_ne_zero_of_mul ((multiple s).symm.trans_ne hs)
  let ρ := sectionValueHom mem
  have compare : ρ (d' s) • θ' = ρ (d' s) • ρ u • θ := by
    rw [← mul_smul, ← map_mul, ← multiple]
    exact (dual' s).symm.trans (dual s)
  rw [smul_right_injective _ ((map_ne_zero_iff ρ (h.sectionValue_injective mem)).2 hs) compare,
    formRatio_smul_self hθ]
  exact (h.mem_basicOpen_iff hy u).1 (by rwa [X.basicOpen_of_isUnit unit])

end Curve
