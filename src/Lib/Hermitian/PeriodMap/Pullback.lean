import Lib.Complex.LocalEmbedding
import Lib.Complex.Multivalued.Galois

/-!
# Lifting a map from an algebraic base through a uniformisation

This file lifts a map into a quotient `Γ \ X` to an equivariant map into `X`, as one does for the
period map of a family. The group `Γ` acts freely on `X`, and the quotient is embedded in projective
space. The source is the set of complex points of an algebra `B`, a finite étale cover of the
complement of a hypersurface in `ℂ^σ`, with universal cover `Y` and fundamental group `G`. A map
whose homogeneous coordinates are elements of `B` has a holomorphic lift `Y → X`, equivariant for
the monodromy `G → Γ`
(`ChartedSet.IsLocalEmbedding.exists_equivariant_lift`). This is used for the Ax–Schanuel theorem,
for branches of subvarieties and for monodromy in the tower of levels.
-/

open Set

/-- **Holomorphic lifting.** Let `θ` be a local embedding of `X` in projective space that identifies
`Γ \ X` with its image (`IsUniformization`). Let `e` be a universal cover of the complex points of
`B`, and let elements `g` of `B` map these points to the affine cone over the image of `θ`. Then `g`
has, up to scalars, a holomorphic lift from the cover to `X` that takes a given point `y₀` to any
given point `x₀` over its image, and the lift is equivariant for a homomorphism from the
fundamental group to `Γ`. -/
theorem ChartedSet.IsLocalEmbedding.exists_equivariant_lift {P V κ Γ σ k B : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℂ V] [Fintype κ]
    {X : Set P} {c : P → P → V} {θ : P → κ → ℂ} [HasGlobalChart X c]
    (h : IsLocalEmbedding X c θ) [Group Γ] [MulAction Γ X]
    (uniform : IsUniformization Γ fun x : X => θ x) [Fintype σ] [Field k] [Algebra k ℂ] [CommRing B]
    [Algebra k B] {z : σ → B} {Δ : MvPolynomial σ k} (e : ComplexPoint.Cover z Δ) {g : κ → B}
    (above : ∀ y : ComplexPoint k B, y ∘ g ∈ coneOver θ X)
    {y₀} {x₀ : X} (start : Proportional (θ x₀) (e y₀ ∘ g)) :
    ∃ (F : C(e.Y, X)) (ρ : e.group →* Γ), F y₀ = x₀ ∧ (∀ γ y, F (γ • y) = ρ γ • F y) ∧
      (∀ y, Proportional (θ (F y)) (e y ∘ g)) ∧
        ∀ y, IsHolomorphicMap X c (F <| e.p.sheet y ·) (e.p.sheet y).source := by
  -- The values of `g` on the cover are holomorphic and invariant under the fundamental group.
  have hg : e.p.Holomorphic (e · ∘ g) := e.holomorphic_comp g
  obtain ⟨F, ρ, through, moves, lift⟩ := uniform.exists_equivariant_lift (H := e.group)
    hg.continuous (by simp) (fun y => by simpa [coneOver] using above (e y)) start
  -- On each sheet the lift is continuous and has the holomorphic homogeneous coordinates `g`.
  refine ⟨F, ρ, through, moves, lift, fun y => ?_⟩
  let s := e.p.sheet y
  exact h.isHolomorphicMap
    { continuousAt _ hξ := F.continuous.continuousAt.comp (s.continuousAt hξ)
      exists_analyticAt _ hξ := ⟨_, hg.analyticAt_comp_sheet hξ, .of_forall fun ξ => lift (s ξ)⟩ }
