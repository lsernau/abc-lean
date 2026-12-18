import Lib.Hermitian.PeriodMap.Branch
import Lib.Hermitian.SliceConjugation.Graph

/-!
# Period maps with conjugate monodromy

This file proves that the monodromy of a period map with Zariski dense image determines the map up
to a rational automorphism. Let `X ⊆ 𝔤_ℝ` be a hermitian symmetric domain with Lie algebra `𝔤` over
`ℚ`. Let `f 0` and `f 1` be holomorphic maps to `X` from the universal cover of the complement of an
affine hypersurface. Let them be equivariant for homomorphisms `ρ 0` and `ρ 1` from a subgroup of
finite index of the deck group (`UniversalCover`) to the integral automorphisms of `X`.

Suppose that the direction of the image of `f 0`, the least rational subspace whose real span
contains the differences of its points, is `𝔤`. This holds if the image is Zariski dense in an
arithmetic quotient `Γ \ X` and `𝔤` has no compact rational factor
(`IsBranch.rationalDirection_eq`). Suppose that an automorphism `η` of `𝔤 ⊗ K`, for a field `K`
of characteristic zero, conjugates `ρ 0` to `ρ 1`. Then `f 1 = α ∘ f 0` for a rational automorphism
`α` of `𝔤` that preserves `X` (`exists_ratAct_eq_of_monodromy`). Apply the linear substitute for
the monodromy theorem of Deligne and André (`Lib.Hermitian.PeriodMap.Branch`) to the
pair `(f 0, f 1)` in `X × X`. The graph of an automorphism is its own normaliser. The monodromy
keeps the graph of `η`, so the direction of the image lies in the graph. It projects onto `𝔤`. So
`η` is rational and the direction is its graph. The points of the image normalise it, hence lie in
it. The result is used in `Lib.Automorphic.Tower.Monodromy`.

Reference: André, Mumford-Tate groups of mixed Hodge structures and the theorem of the fixed part,
1992, §5, Thm 1; Deligne, Théorie de Hodge II, 1971, 4.1.2.
-/

open Matrix Set Submodule

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n}

/-- The graph of an automorphism `η` of `𝔤` contains its normaliser in `𝔤 × 𝔤`. -/
theorem _root_.LieLattice.IsAutomorphism.normalizer_graphOn_le {R : Type} [Field R] [CharZero R]
    {η : Matrix (Fin n) (Fin n) R} (aut : D.IsAutomorphism η) :
    (graphOn ⊤ η).normalizer ≤ graphOn ⊤ η := by
  -- The image of `η` is `𝔤`, which has no centre.
  have onto : η.mulVecLin.range = ⊤ :=
    LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 aut.isUnit)
  have centerless := (D.isKilling.isSemisimpleSubalgebra_top (K := R)).disjoint_centralizer
  exact (normalizer_graphOn (fun a _ b _ ↦ aut.isHom.mulVec_lie a b)
    (by simpa [onto] using centerless)).trans_le (map_mono le_top)

/-- **Period maps with conjugate monodromy differ by a rational automorphism.** Let `p` be the
universal cover of the complement of an affine hypersurface, and `G` a subgroup of finite index of
its deck group. Let `f 0` and `f 1` be holomorphic maps from the cover to the domain `X`,
equivariant for homomorphisms `ρ 0` and `ρ 1` from `G` to the integral automorphisms of `X`. Let the
differences of the values of `f 0` lie in the real span of no proper rational subspace of `𝔤`. If an
automorphism `η` of `𝔤 ⊗ K`, for a field `K` of characteristic zero, conjugates `ρ 0` to `ρ 1`, then
`f 1 = α ∘ f 0` for a rational automorphism `α` of `𝔤` that preserves `X`. -/
theorem exists_ratAct_eq_of_monodromy {K σ : Type} [Field K] [CharZero K]
    {η : Matrix (Fin n) (Fin n) K} [Fintype σ] {p : UniversalCover σ}
    {G : Subgroup (deck p)} [G.FiniteIndex] {f : Fin 2 → p.Y → D.domain} {ρ : Fin 2 → G →* D.aut}
    (aut : D.IsAutomorphism η)
    (hf : ∀ i y, D.IsHolomorphicMap ((f i ·) ∘ p.sheet y) (p.sheet y).source)
    (equivariant : ∀ i δ y, f i (δ • y) = ρ i δ • f i y)
    (conj : ∀ δ, η * D.autMatrix K (ρ 0 δ) = D.autMatrix K (ρ 1 δ) * η)
    (full : rationalDirection (range (f 0 · |>.1)) = ⊤) :
    ∃ α : D.rationalGroup, ∀ y, α.1 • (f 0 y).1 = (f 1 y).1 := by
  -- The image `B` of the pair `F` of the two maps, with monodromy `π`, is a branch in `X × X`. Its
  -- direction `E` will be the graph of `η`, and the points of `B` normalise it.
  let F (z) : (D.prod D).domain :=
    ⟨Fin.append (f 0 z) (f 1 z), append_mem_domain_prod.2 ⟨(f 0 z).2, (f 1 z).2⟩⟩
  let π := prodAut.comp ((ρ 0).prod (ρ 1))
  let B := range (F · |>.1)
  let E := rationalDirection B
  have F_smul (δ z) : F (δ • z) = π δ • F z :=
    Subtype.ext (by simpa only [F, equivariant] using! (prodAut_smul_append ..).symm)
  have branch : (D.prod D).IsBranch π.range B :=
    isBranch_range (ρ := π.rangeRestrict) (fun z ↦ .append (hf 0 z) (hf 1 z)) F_smul
  -- The monodromy keeps the graph of `η`: it moves `(v, η v)` by `(w, η w)` for `w = ρ 0 δ v - v`.
  have keeps (δ v) : (D.prod D).autMatrix K (π δ) *ᵥ Fin.append v (η *ᵥ v) -
      Fin.append v (η *ᵥ v) ∈ graphOn ⊤ η := by
    have blocks : (D.prod D).autMatrix K (π δ) =
        directSum finSumFinEquiv (D.autMatrix K (ρ 0 δ), D.autMatrix K (ρ 1 δ)) :=
      map_directSum Int.cast_zero
    simp [blocks, directSum_mulVec_append, Fin.append_sub_append, append_mem_graphOn, mulVec_sub,
      conj]
  -- So `E` normalises the graph, and lies in it.
  have graph : E.piBaseChange K ≤ graphOn ⊤ η := fun z hz ↦ by
    refine aut.normalizer_graphOn_le <| forall_mem_graphOn.2 fun v _ ↦ branch.lie_mem ?_ hz
    rintro _ ⟨⟨δ, rfl⟩, -⟩
    exact keeps δ v
  -- The projection `pr` to the first factor maps `B` onto the image of `f 0`, hence `E` onto `𝔤`.
  let pr : Matrix (Fin n) (Fin (n + n)) ℚ := submatrix 1 (Fin.castAdd n) id
  have image : (pr.map (↑)).mulVec '' B = range (f 0 · |>.1) := by
    simp [pr, B, F, ← range_comp, map_submatrix_one_mulVec, Function.comp_def]
  have onto : E.map pr.mulVecLin = ⊤ := by rw [← rationalDirection_image, image, full]
  -- So `E` has at least the dimension of the graph, and spans it.
  have span : E.piBaseChange K = graphOn ⊤ η := eq_of_le_of_finrank_le graph <|
    calc _ ≤ Module.finrank K (⊤ : Submodule K (Fin n → K)) := finrank_map_le ..
      _ = Module.finrank ℚ (E.map pr.mulVecLin) := by
        rw [onto]
        simp
      _ ≤ Module.finrank ℚ E := finrank_map_le ..
      _ = _ := (finrank_piBaseChange E).symm
  -- Therefore `η` is a rational matrix `α`, and `E` is its graph.
  obtain ⟨α, direction : E = graphOn ⊤ α, rfl⟩ := exists_eq_graphOn span
  -- The graph is its own normaliser, and the real span of the normaliser contains `B`.
  replace aut : D.IsAutomorphism α := aut.of_map D.isKilling (algebraMap ℚ K).injective
  have mem (y) : (F y).1 ∈ (graphOn ⊤ α).realSpan :=
    piBaseChange_mono aut.normalizer_graphOn_le <| by
      simpa only [← direction] using (branch.isSliceDirection ⟨y, rfl⟩).1.mem_realSpan_normalizer
  let A := α.map (algebraMap ℚ ℝ)
  have real : D.IsAutomorphism A := aut.map (algebraMap ℚ ℝ)
  have eq (y) : A *ᵥ f 0 y = f 1 y := (append_mem_realSpan_graphOn.1 (mem y)).2.symm
  obtain ⟨y⟩ : Nonempty p.Y := inferInstance
  exact ⟨⟨aut.isUnit.unit, isRealAut_of_mulVec_mem real (f 0 y).2 (eq y ▸ (f 1 y).2)⟩, eq⟩

end HermitianDatum
