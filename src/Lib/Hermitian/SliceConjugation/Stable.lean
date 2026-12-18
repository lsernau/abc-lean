import Lib.Optimal.ClosedSets.Quotient
import Lib.Hermitian.SliceConjugation.Hecke
import Lib.Lie.Root.SplitElement

/-!
# Galois conjugates of subalgebras normalised by a point

This file shows that Galois conjugation on `Γ\X` respects the rational subalgebras that are
sub-Hodge structures at a point `y`, that is, are normalised by `y`. A marking `u` from `y` to `y'`
is an automorphism of `𝔤 ⊗ 𝔸_f` that records how an automorphism `σ` of `ℂ`, which takes `y` to
`y'`, moves the level structures. It identifies each subalgebra normalised by `y` with one
normalised by `y'` (`exists_isNormalisedSubalgebra_isAdelicImage`). For the subalgebra is the sum of
the direction of its weakly special subdomain and a part of the stabiliser (the rational elements
that commute with `y`), and these are treated in `SliceConjugation.Slice` and
`SliceConjugation.Hecke`.

A marking from `y` to itself permutes these subalgebras. Since markings are congruent to one modulo
`4`, it preserves each of them (`Marking.isAdelicImage_self`); it fixes the stabiliser
pointwise. This is used to study Galois orbits and the image of the Galois representation at a
point.

Reference: Orr, Galois conjugates of special points and special subvarieties in Shimura varieties,
2021, Thm 5.2, Cor 5.3, Prop 6.2; for rigidity modulo `4`, the lemma of Minkowski and Serre.
-/

open Matrix Set Submodule FiniteAdele

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ : ℂ ≃+* ℂ} {y y' : Fin n → ℝ}
    {u : T.K}
  {U : Submodule ℚ (Fin n → ℚ)}

/-! ### Stabilisers -/

/-- A marking from `y` to `y'` identifies each rational subspace that commutes with `y` with a
rational subspace that commutes with `y'`. -/
theorem exists_isAdelicImage_of_le_stabilizer (marking : T.Marking σ y y' u)
    (le : U ≤ D.stabilizer y) : ∃ U' ≤ D.stabilizer y', U.IsAdelicImage u.1 U' := by
  -- The marking sends each `a ∈ U` to a rational vector `b a`. Take their span.
  choose! b mem image using fun a (ha : a ∈ U) => exists_mulVec_eq_of_mem_stabilizer marking (le ha)
  refine ⟨span ℚ (b '' U), span_le.2 (image_subset_iff.2 mem), (map_span ..).trans ?_⟩
  rw [adelicSpan, piBaseChange_span, image_image, image_image]
  exact congrArg _ (image_congr image)

/-- A marking from `y` to `y'` maps the stabiliser of `y` onto that of `y'`, after extension of
scalars. -/
theorem Marking.isAdelicImage_stabilizer (marking : T.Marking σ y y' u) :
    (D.stabilizer y).IsAdelicImage u.1 (D.stabilizer y') := by
  obtain ⟨K', le', forth⟩ := exists_isAdelicImage_of_le_stabilizer marking le_rfl
  obtain ⟨K, le, back⟩ := exists_isAdelicImage_of_le_stabilizer (T.marking_symm marking) le_rfl
  rwa [← le'.antisymm (back.symm.mono forth le)]

/-- Let `σ` take `y` to `y'` and move the level structures by `u ∈ Aut (𝔤 ⊗ 𝔸_f)`. The complex
matrices obtained from `u` by two ring homomorphisms `𝔸_f → ℂ` agree on the complex span of the
stabiliser of `y`, since `u` is rational there. -/
theorem Marking.map_mulVec_eq (marking : T.Marking σ y y' u) (f f' : FiniteAdele →+* ℂ) {b}
    (hb : b ∈ (D.stabilizer y).complexSpan) : u.1.1.map f *ᵥ b = u.1.1.map f' *ᵥ b := by
  refine LinearMap.eqOn_span (f := mulVecLin _) (g := mulVecLin _)
    (forall_mem_image.2 fun a ha ↦ ?_) hb
  obtain ⟨c, -, eq⟩ := exists_mulVec_eq_of_mem_stabilizer marking ha
  have image (f : FiniteAdele →+* ℂ) : u.1.1.map f *ᵥ (↑) ∘ a = (↑) ∘ c := by
    simpa [Function.comp_def] using (f.comp_mulVec ..).symm.trans congr(f ∘ $eq)
  exact (image f).trans (image f').symm

/-! ### Subalgebras normalised by a point -/

/-- Let `σ` take `y` to `y'` and move the level structures by `u ∈ Aut (𝔤 ⊗ 𝔸_f)`. For each rational
subalgebra `U` normalised by `y` there is one, `U'`, normalised by `y'` with
`u (U ⊗ 𝔸_f) = U' ⊗ 𝔸_f`. -/
theorem exists_isNormalisedSubalgebra_isAdelicImage (marking : T.Marking σ y y' u)
    (stable : D.IsNormalisedSubalgebra U y) :
    ∃ U', D.IsNormalisedSubalgebra U' y' ∧ U.IsAdelicImage u.1 U' := by
  -- `U` is the sum of the direction of its slice and a part that fixes `y`. Carry both.
  obtain ⟨E', stable', direction, -⟩ := exists_isAdelicImage_slice marking stable.isSliceDirection
  obtain ⟨K', compact, rest⟩ :=
    exists_isAdelicImage_of_le_stabilizer marking (U := D.stabilizer y ⊓ U) inf_le_left
  have image : U.IsAdelicImage u.1 (E' ⊔ K') := by
    simpa only [stable.rationalDirection_sup_stabilizer_inf] using direction.sup rest
  exact ⟨E' ⊔ K', stable'.sup_of_le_stabilizer compact (image.isSubalgebra stable.isSubalgebra),
    image⟩

/-! ### Markings from a point to itself -/

/-- **Rigidity.** A marking from `y` to itself preserves every rational subalgebra normalised by
`y`, as its powers are markings from `y` to itself. -/
theorem Marking.isAdelicImage_self (marking : T.Marking σ y y u)
    (stable : D.IsNormalisedSubalgebra U y) : U.IsAdelicImage u.1 U :=
  isAdelicImage_self_of_pow fun k ↦
    exists_isNormalisedSubalgebra_isAdelicImage (marking_pow marking k) stable

variable (marking : T.Marking σ y y u)
include marking

/-- Markings commute with morphisms. Let the morphism `α` of hermitian data take `y` to `z`. Let the
automorphism `σ` of `ℂ` fix `y` and `z`, with markings `u` and `u'`. Then `u' α = α u` over `𝔸_f`,
as `(u, u')` preserves the graph of `α`, which `(y, z)` normalises. -/
theorem Marking.mul_map_eq {n' : ℕ} {D' : HermitianDatum n'} {T' : D'.CongruenceTower} {u' z}
    {α : Matrix _ _ ℚ} (hα : D.IsMorphism D' (α.map (↑))) (maps : α.map (↑) *ᵥ y = z)
    (marking' : T'.Marking σ z z u') : u'.1.1 * α.map ofRat = α.map ofRat * u.1.1 := by
  subst maps
  have graph := hα.isNormalisedSubalgebra_graphOn (T.mem_of_marking marking).1
  have keeps : (graphOn ⊤ α).IsAdelicImage (.directSum (u.1, u'.1)) (graphOn ⊤ α) :=
    (marking_prod marking marking').isAdelicImage_self graph
  rw [IsAdelicImage, adelicSpan, piBaseChange_graphOn, piBaseChange_top] at keeps
  exact directSum_smul_graphOn_eq_iff.1 keeps

/-- Let `σ` fix `y` and move the level structures by `u ∈ Aut (𝔤 ⊗ 𝔸_f)`. Then, after any ring
homomorphism from `𝔸_f` to `ℂ`, it fixes every element of the complex span of the rational elements
that commute with `y`. -/
theorem mulVec_eq_self_of_mem_stabilizer (f : FiniteAdele →+* ℂ) {b}
    (hb : b ∈ (D.stabilizer y).complexSpan) : u.1.1.map f *ᵥ b = b := by
  -- By linearity it is enough to treat the rational points `a` of the stabiliser. The marking
  -- commutes with the rational automorphisms that fix `y`, and `ad a` is a polynomial in one of
  -- them.
  let g := u.1.map f
  let j := algebraMap ℚ ℂ
  suffices fixed : ∀ a ∈ D.stabilizer y, g.1 *ᵥ j ∘ a = j ∘ a from
    LinearMap.eqOn_span (f := g.1.mulVecLin) (g := .id) (forall_mem_image.2 fixed) hb
  intro a ha
  obtain ⟨α, hα, fixes : α.1.map (↑) *ᵥ y = y, mem⟩ :=
    exists_mem_rationalGroup_ad_mem_adjoin (T.mem_of_marking marking).1 ha
  have commutes : Commute g.1 (α.1.map j) := by
    simpa [Matrix.map_mul, Function.comp_def] using!
      congr($(marking.mul_map_eq hα.toIsMorphism fixes marking).map f)
  have polynomial : D.ad ℂ (j ∘ a) ∈ Algebra.adjoin ℂ {α.1.map j} := by
    simpa only [D.map_ad, Set.image_singleton] using map_mem_adjoin j mem
  exact D.isKilling.mulVec_eq_of_ad_mem_adjoin (u.2.1.map f) commutes polynomial

end HermitianDatum.CongruenceTower
