import Lib.Elimination.Root.FieldOfDefinition
import Lib.Projective.Hypersurface.Isomorphism
import Lib.Projective.Hypersurface.Orbit

/-!
# Moduli of a form

This file finds invariants, with bounds, of a form `F` of degree `d` in `n` variables, over a field
`K` of characteristic zero, under linear substitutions `F ↦ F ∘ g`. The *moduli* of `F` are the
elements that are constant along the orbit: every derivation that sends `F` to a tangent vector of
its orbit vanishes on them (`moduli`).

Let `X` be a matrix of indeterminates. The numbers of `K` that are needed to write down the
relations between the coefficients of `F ∘ X` are moduli (`definingConstants_subset_moduli`),
because a derivation along the orbit extends to one that fixes `F ∘ X`. The file is used in
`Lib.Projective.Hypersurface.LogModuli` and `New.Faltings.Shafarevich.Hypersurfaces.SmallTranslate`,
for Shafarevich's theorem for hypersurfaces.

Reference: for the field of moduli, Matsusaka 1958 and Koizumi 1972; for the generic orbit, without
bounds, Weil, Foundations of Algebraic Geometry, 1946, and Rosenlicht, Some basic theorems on
algebraic groups, 1956, Thm 2.
-/

open MvPolynomial Set FunctionField Size

namespace Hypersurface

open Form Matrix

variable {K L : Type} [Field K] [Field L] {n d s : ℕ} {σ : GrowthScale} {F : Form K n d}
  [CharZero K]

variable (F) in
/-- The moduli of a form: the elements on which every derivation vanishes that, applied to the
coefficients, sends the form to a tangent vector of its orbit. Examples are the values at `F` of the
rational invariants of `GL_n` over `ℚ`, such as the `j`-invariant of a plane cubic. -/
def moduli : Set K := {a | ∀ D : Derivation ℚ K K, D ∘ F ∈ F.orbitTangent → D a = 0}

/-- Moduli stay moduli over an extension field. -/
theorem mapsTo_moduli [CharZero L] [Algebra K L] :
    MapsTo (algebraMap K L) (moduli F) (moduli (algebraMap K L ∘ F)) := by
  -- Each coordinate of a derivation along the orbit is a derivation of `K` along the orbit.
  refine fun a ha D tangent ↦ (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ ↦ ?_
  exact ha (φ.compDer (D.compAlgebraMap K))
    (Submodule.comp_mem_of_mem_piBaseChange (F.orbitTangent_eq_piBaseChange.le tangent) φ)

/-- The moduli of a form are moduli of its translates. -/
theorem moduli_subset_pullback (g : GL (Fin n) K) : moduli F ⊆ moduli (F.pullback g) := by
  refine fun _ ha D tangent ↦ ha D ?_
  have back := derivation_comp_pullback_sub_mem (F := F.pullback g) (D := D) (ξ := 0)
    (by rwa [sub_zero]) g⁻¹
  rwa [pullback_pullback_inv, map_zero, sub_zero] at back

/-- **The generic translate is defined over the moduli.** Let `F` be a form over a field `K` of
characteristic zero, and let the entries of the matrix `X` be algebraically independent over `K`.
Let `V` be a set of rational functions over `ℚ` in the coefficients of `F ∘ X`. Then the linear
relations over `K` between the members of `V` are defined over the moduli of `F`: the constants of
definition of `V` (`definingConstants`) are moduli, for any bound `m` on the number of terms. -/
theorem definingConstants_subset_moduli [CharZero L] [Algebra K L] {X : Matrix (Fin n) (Fin n) L}
    (free : AlgebraicIndependent K X.uncurry) {V : Set L}
    (hV : V ⊆ IntermediateField.adjoin ℚ (range (pullback X (algebraMap K L ∘ F)))) (m : ℕ) :
    definingConstants K m V ⊆ moduli F := by
  -- Let `δ` be a derivation along the orbit, say `δ F = Z · F`.
  set ι := algebraMap K L
  rintro _ ⟨m, -, v, c, hv, independent, relation, i, rfl⟩ δ ⟨Z, hZ⟩
  -- Extend it to a derivation `Δ` of `L` with `Δ X = -Z X`. By the chain rule it kills `F ∘ X`.
  obtain ⟨Δ, on_K : ∀ a, Δ (ι a) = ι (δ a), on_X⟩ := δ.exists_extends free (-Z.map ι * X).uncurry
  have moves_X : X.map Δ + X * 0 = -Z.map ι * X := Matrix.ext fun i j ↦ by simpa using! on_X (i, j)
  have moves_F : Δ ∘ ι ∘ F = infinitesimalAction (ι ∘ F) (Z.map ι) := by
    rw [← comp_infinitesimalAction, hZ]
    exact funext fun α ↦ on_K (F α)
  have fixes : Δ ∘ pullback X (ι ∘ F) = 0 := by
    simpa [moves_F] using derivation_comp_pullback (F := ι ∘ F) moves_X
  have kills {a} (ha : a ∈ V) : Δ a = 0 :=
    Δ.apply_eq_zero_of_mem_adjoin (forall_mem_range.2 (congrFun fixes)) (hV ha)
  -- Differentiate the relation.
  have derived : ∑ j, δ (c j) • v j = 0 := by
    simpa [Algebra.smul_def, on_K, kills (hv _), mul_comm, ι] using kills relation
  exact Fintype.linearIndependent_iff.1 independent _ derived i

/-- **Some translate is algebraic over the moduli and parameters, with bounds.** An integer
polynomial has *size* `e` if its degree is at most `e` and its `ℓ¹`-norm at most `2 ^ e`; `σ` is a
fast-growing sequence of bounds that absorbs `id`, with `n + d ≤ σ s`. Let `F` be a form over a
field of characteristic zero, and `C` the set of its moduli that are roots of polynomials of size
`σ (s + 96)` in the coefficients of `F`. Over some extension field, the coefficients of some
translate of `F` are roots of polynomials of size `σ (s + 73)` in `C` and in independent parameters
(`IsSmallFamily`). The offsets come from the field of definition. -/
theorem exists_isSmallFamily_pullback (hσ : σ.Absorbs id) (size : n + d ≤ σ s) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (g : GL (Fin n) L),
      IsSmallFamily σ (s + 73) (smallPolyRoots (σ (s + 96)) (range F) ∩ moduli F)
        (range (pullback g.val (algebraMap K L ∘ F))) := by
  -- Translate by a matrix `g` of indeterminates, and take these as parameters.
  let A := MvPolynomial (Fin n × Fin n) K
  let L := FractionRing A
  let g := (mvPolynomialX (Fin n) (Fin n) K).map (algebraMap A L)
  have ne : g.det ≠ 0 := ((algebraMap A L).map_det _).symm.trans_ne
    ((map_ne_zero_iff _ (IsFractionRing.injective A L)).2 (det_mvPolynomialX_ne_zero _ K))
  have free : AlgebraicIndependent K g.uncurry := (algebraicIndependent_X _ K).map'
    (f := IsScalarTower.toAlgHom K A L) (IsFractionRing.injective A L)
  let G := pullback g (algebraMap K L ∘ F)
  -- The coefficients of `G` are few, and they are small polynomials in those of `F` and in the
  -- `n ^ 2` parameters. So `G` is a small family over `F`.
  have few_parameters : Fintype.card (Fin n × Fin n) ≤ σ.dim (s + 10) :=
    hσ.le_dim_succ_of_le_size (by small)
  have few : (range G).ncard ≤ σ.dim (s + 10) :=
    hσ.le_dim_succ_of_le_size (by small [card_exponent_le hσ size])
  have small (α) :
      G α ∈ smallPolyValues (σ (s + 4)) (algebraMap K L '' range F ∪ range g.uncurry) :=
    pullback_mem_smallPolyValues size (fun β ↦ Or.inl (mem_image_of_mem _ (mem_range_self β)))
      (fun i j ↦ Or.inr (mem_range_self (i, j))) α
  have family : IsSmallFamily σ (s + 10) (range F) (range G) :=
    .of_algebraicIndependent free few_parameters (finite_range G) few <|
      range_subset_iff.2 fun α ↦
        mem_smallPolyRoots_of_le (mem_smallPolyRoots_of_mem_smallPolyValues (small α)) (by omega)
  -- It is small over the constants `C` that define the linear relations between small polynomials
  -- in the coefficients of `G`. These constants are small over `F`, and they are moduli.
  let C := definingConstants K (σ (s + 35)) (smallPolyValues (σ (s + 35)) (range G))
  have over_C : IsSmallFamily σ (s + 73) C (range G) := family.over_definingConstants
  have C_small : C ⊆ smallPolyRoots (σ (s + 96)) (range F) :=
    family.definingConstants_subset hσ (by omega) (smallPolyValues_mono le_rfl subset_union_right)
  have C_moduli : C ⊆ moduli F := definingConstants_subset_moduli free
    (smallPolyValues_subset_subring (IntermediateField.subset_adjoin ℚ _)) _
  exact ⟨L, _, _, .mkOfDetNeZero g ne,
    over_C.mono le_rfl (subset_inter C_small C_moduli) subset_rfl⟩

end Hypersurface
