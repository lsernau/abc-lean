import Lib.Abelian.Form.InvariantField
import Lib.Complex.Germ.Ultrapower
import Lib.Complex.Variety.FiniteEtale
import Lib.Valuation.Place.SpecializationExtension

/-!
# The complex points of an abelian variety

This file proves the two global facts on the group `A(ℂ)` that the uniformisation theorem needs.
Here `A` is an abelian variety over a subfield `K` of `ℂ`, and `A(ℂ)` has the complex topology.

The first fact is compactness: each ultrafilter on `A(ℂ)` converges to some point `P`. All points
together are one point with values in an ultrapower of `ℂ`, and `P` is its reduction at the place
given by limits. The second fact takes the place of
connectedness: the group is divisible (`exists_nsmul_eq`), because each point is a reduction of `n`
times the generic point.
`Lib.Abelian.Analytic.Uniformization` uses both.
-/

open AlgebraicGeometry CategoryTheory Filter Topology

noncomputable section

namespace AbelianVariety

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}

/-- **`A(ℂ)` is divisible.** -/
theorem exists_nsmul_eq {n : ℕ} (hn : n ≠ 0) (P : A.points (algebraMap K ℂ)) : ∃ Q, n • Q = P := by
  -- The multiple `n ξ` of the generic point is a generic point `χ`. Some place `φ` takes the values
  -- at `χ` of the sections near `P` to those at `P`. So `P` is the reduction of `χ = n ξ`.
  obtain ⟨χ, multiple⟩ := nsmul_mem_range_pointOfEmbedding A hn
  obtain ⟨U, hU, mem⟩ := P.exists_isAffineOpen_pointMem
  have := mem.nonempty
  have generic := pointMem_pointOfEmbedding (U := U) χ
  have injective := (mem_range_pointOfEmbedding_iff hU generic).1 ⟨χ, rfl⟩
  obtain ⟨φ, value⟩ := (valueAlgHom generic).exists_placeOver (valueAlgHom mem)
    fun s zero ↦ by rw [(map_eq_zero_iff _ injective).1 zero, map_zero]
  have reduces : A.reduction φ (A.pointOfEmbedding χ) = P := by
    simpa only [mapPoints_universalPoint] using reduction_mapPoints _ value (universalPoint hU)
  exact ⟨_, by rw [← reduces, multiple, map_nsmul]⟩

/-- The complex topology of `A(ℂ)`: the coarsest topology in which, for each Zariski open set `U`,
the set `U(ℂ)` is open and the functions on `U` are continuous on `U(ℂ)`. -/
instance : TopologicalSpace (A.points (algebraMap K ℂ)) :=
  .generateFrom {T | ∃ U s O, IsOpen O ∧ T = {P | PointMem P U ∧ pointValue P U s ∈ O}}

/-- Points tend to `P` if and only if, for each open set `U` about `P`, they come to lie in `U` and
the values of the functions on `U` tend to their values at `P`. -/
theorem tendsto_nhds_iff {I : Type} {l : Filter I} {p : I → _} {P : A.points (algebraMap K ℂ)} :
    Tendsto p l (𝓝 P) ↔ ∀ U, PointMem P U → (∀ᶠ i in l, PointMem (p i) U) ∧
      ∀ s, Tendsto (fun i ↦ pointValue (p i) U s) l (𝓝 (pointValue P U s)) := by
  refine TopologicalSpace.tendsto_nhds_generateFrom_iff.trans
    ⟨fun near U mem ↦ ⟨?_, fun s ↦ tendsto_nhds.2 fun O isOpen value ↦ ?_⟩, ?_⟩
  · -- The set `U(ℂ)` is a generator: take `s = 0` and `O = ℂ`.
    exact mem_of_superset (near _ ⟨U, 0, _, isOpen_univ, rfl⟩ ⟨mem, trivial⟩) fun _ ↦ And.left
  · -- The points come to lie in the generator given by `s` and `O`.
    exact mem_of_superset (near _ ⟨U, s, O, isOpen, rfl⟩ ⟨mem, value⟩) fun _ ↦ And.right
  · -- Conversely, the two conditions put the points in each generator about `P`.
    rintro near _ ⟨U, s, O, isOpen, rfl⟩ ⟨mem, value⟩
    exact (near U mem).1.and ((near U mem).2 s (isOpen.mem_nhds value))

/-- The coordinates of an étale chart at `P` are injective on a neighbourhood of `P`. -/
theorem EtaleChart.exists_injOn_coord {P : A.points (algebraMap K ℂ)} (c : EtaleChart P) :
    ∃ T ∈ 𝓝 P, T.InjOn (pointValue · c.U ∘ c.coord) := by
  -- A point of the chart is a complex point of its ring. For these the coordinates are injective on
  -- a set `T` that is given by a neighbourhood `V` of the values at `P`.
  obtain ⟨T, hT, injective⟩ := isLocallyInjective_iff_nhds.1
    c.etale.domain.isLocalHomeomorph.isLocallyInjective (valueAlgHom c.mem)
  obtain ⟨V, hV, subset⟩ := (mem_nhds_induced ..).1 hT
  have near : ∀ᶠ Q in 𝓝 P, ∃ mem : PointMem Q c.U, valueAlgHom mem ∈ T := by
    obtain ⟨inside, values⟩ := tendsto_nhds_iff.1 tendsto_id _ c.mem
    filter_upwards [inside, tendsto_pi_nhds.2 values (by simpa using hV)] with Q mem mem_V
    exact ⟨mem, subset (by simpa using mem_V)⟩
  refine ⟨_, near, fun Q ⟨hQ, Q_mem⟩ R ⟨hR, R_mem⟩ same ↦ ?_⟩
  have eq : valueAlgHom hQ = valueAlgHom hR := injective Q_mem R_mem (by simpa using! same)
  exact points_ext c.isAffineOpen hQ hR fun s ↦ by simpa using congr($eq s)

/-- **`A(ℂ)` is compact.** -/
instance : CompactSpace (A.points (algebraMap K ℂ)) := by
  -- We show that each ultrafilter `𝒰` on `A(ℂ)` converges to some point.
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ ↦ ?_⟩
  -- The limit along `𝒰` is a place of the ultrapower `Ω` of `ℂ`. The class of a constant family has
  -- that constant as limit, so it is a place `φ` over `K`.
  let Ω := 𝒰.Product fun _ ↦ ℂ
  let : Algebra K Ω := (𝒰.classOf.comp (algebraMap K (_ → ℂ))).toAlgebra
  have fixes (a) : algebraMap K Ω a ∈ 𝒰.limit.ring ∧
      𝒰.limit.toSpecialization (algebraMap K Ω a) = algebraMap K ℂ a :=
    𝒰.tendsto_iff_limit.1 tendsto_const_nhds
  let φ : FunctionField.PlaceOver K Ω ℂ :=
    { 𝒰.limit with
      algebraMap_mem a := (fixes a).1
      hom_algebraMap a := (𝒰.limit.toSpecialization_coe _).symm.trans (fixes a).2 }
  -- The family `p` of all points is one point `Ξ` over `Ω`. It lies over `K`, as all members do.
  have : IsNoetherian A.toOver.left := A.toOver.hom.isNoetherian_source
  let p (Q : A.points (algebraMap K ℂ)) := Q.toMul.left
  have over_K : limitPoint 𝒰 p ≫ A.toOver.hom = Spec.algebraMap K Ω := by
    simpa only [← limitPoint_comp, p, Over.w, Category.comp_id] using!
      limitPoint_specMap_comp (fun _ ↦ algebraMap K ℂ) (𝟙 _)
  let Ξ : A.points (algebraMap K Ω) := .ofMul (Over.homMk _ over_K)
  -- Let `U` be an open set about the reduction of `Ξ`. It contains `Ξ`, so almost all points.
  refine ⟨A.reduction φ Ξ, trivial, tendsto_nhds_iff.2 fun U near ↦ ?_⟩
  obtain ⟨mem, limit⟩ := near.of_reduction
  simp only [pointMem_iff_closedPoint_mem] at mem ⊢
  refine ⟨limitPoint_mem_iff.1 mem, fun s ↦ 𝒰.tendsto_iff_limit.2 ?_⟩
  -- The class of the values of a section `s` is its value at `Ξ`. The place takes it to the value
  -- at the reduction, which is therefore the limit.
  have value : pointValue Ξ U s = 𝒰.classOf (pointValue · U s) := sectionValue_limitPoint mem s
  exact value ▸ limit s

end AbelianVariety

end
