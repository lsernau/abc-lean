import Lib.Abelian.LogGroup.Abelian
import New.Faltings.Cosets.Finite

/-!
# Finitely many cosets in a subvariety of an abelian variety

An abelian variety `A` in `ℙ^r` over a number field `K` is a group with closed invariant forms and
without boundary (`AbelianVariety.groupWithLogForms`), so all its points are integral. Hence
finitely many cosets inside a closed subset `X` carry the points of `X` over a number field
`F ⊇ K` (`AbelianVariety.exists_finite_cosets`). This gives `Theorems.faltings` and
`Theorems.mordell_lang`.
-/

namespace AbelianVariety

variable {K E : Type} [Field K] [NumberField K] [Field E] [Algebra K E] {A : AbelianVariety K}
  {r : ℕ} (c : A.ClosedEmbedding (r + 1))

/-- Finitely many cosets inside the closed subset `X` contain all its points with coordinates in the
number field `F`. -/
theorem exists_finite_cosets (F : Type) [Field F] [NumberField F] [Algebra K F] [Algebra F E]
    [IsScalarTower K F E] [IsAlgClosure F E] {X : Set A.toOver.left} (closed : IsClosed X) :
    ∃ C : Finset (A.points (algebraMap K E) × AddSubgroup (A.points (algebraMap K E))),
      (∀ d ∈ C, ∀ b ∈ d.2, d.1 + b ∈ A.pointsIn X E) ∧ ∀ P ∈ A.pointsIn X E, ∀ z,
        (proj c P).HasCoordinates (algebraMap F E ∘ z) → ∃ d ∈ C, P - d.1 ∈ d.2 := by
  obtain ⟨m, e, cuts⟩ := exists_cutsOut c closed
  have subvariety : (groupWithLogForms c).CutsOutSubvariety e (A.pointsIn X E) :=
    (cuts E).zeroSet_eq ▸ ⟨(cuts E).homogeneous, (cuts E).aeval_equation, .rfl⟩
  obtain ⟨C, inside, -, cover⟩ :=
    (groupWithLogForms c).exists_finite_cosets F (hasClosedForms_groupWithLogForms c) subvariety ∅
  -- At each prime the point reduces into the chart of its largest coordinate.
  exact ⟨C, inside, fun P mem z has ↦ cover P mem z has fun v _ ↦
    (Finite.exists_max fun o ↦ v.valuation F (z o)).imp fun _ ↦ .intro rfl⟩

end AbelianVariety
