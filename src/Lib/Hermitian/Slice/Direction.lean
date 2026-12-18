import Lib.Hermitian.Slice.Basic
import Lib.Lie.Subalgebra.Semisimple

/-!
# Directions of slices and Mumford–Tate algebras

This file determines which rational subalgebras define the same weakly special subdomain. Let
`X ⊆ 𝔤_ℝ` be the domain of the datum `D` and `U` a rational subalgebra normalised by `y ∈ X`; its
slice through `y` is `X ∩ (y + U_ℝ)`. The direction of a set is the least rational subspace whose
real span contains the differences of its points. The direction of a slice is the least subalgebra
with this slice (`slice_rationalDirection_slice`, `IsNormalisedSubalgebra.isSliceDirection`). A
slice depends only on `[y, U_ℝ]`. So `U` and `[U, U]` have the same slice
(`IsNormalisedSubalgebra.slice_bracket`), directions of slices are semisimple
(`IsSliceDirection.isSemisimpleSubalgebra`), and `U` differs from the direction of its slice by
elements that commute with `y` (`IsNormalisedSubalgebra.rationalDirection_sup_stabilizer_inf`). The
last section applies this to the Mumford–Tate algebra of `y`, the least rational subalgebra whose
real span contains `y`. Directions are used for monodromy and for Galois conjugates of slices.
-/

open Matrix Submodule

section Direction

variable {ι : Type*} {S : Set (ι → ℝ)} {U : Submodule ℚ (ι → ℚ)} {x y : ι → ℝ}

variable (S) in
/-- The direction of `S`: the least rational subspace whose real span contains the differences of
the points of `S`. For a single point it is zero; for a slice it is the least subalgebra with that
slice. -/
noncomputable def rationalDirection : Submodule ℚ (ι → ℚ) :=
  sInf {U | ∀ x ∈ S, ∀ y ∈ S, x - y ∈ U.realSpan}

/-- If `S` lies in `y + U_ℝ` for some `y`, the direction of `S` lies in `U`. -/
theorem rationalDirection_le (sub_mem : ∀ x ∈ S, x - y ∈ U.realSpan) : rationalDirection S ≤ U :=
  sInf_le fun x hx z hz => by simpa using U.realSpan.sub_mem (sub_mem x hx) (sub_mem z hz)

/-- The difference of two points of `S` lies in the real span of the direction of `S`. -/
theorem sub_mem_realSpan_rationalDirection [Fintype ι] (hx : x ∈ S) (hy : y ∈ S) :
    x - y ∈ (rationalDirection S).realSpan :=
  Submodule.mem_piBaseChange_sInf.2 fun _ hU => hU x hx y hy

/-- The direction of `S` lies in `U` if and only if `U_ℝ` contains the differences of its points. -/
theorem rationalDirection_le_iff [Fintype ι] :
    rationalDirection S ≤ U ↔ ∀ x ∈ S, ∀ y ∈ S, x - y ∈ U.realSpan :=
  ⟨fun le _ hx _ hy ↦ piBaseChange_mono le (sub_mem_realSpan_rationalDirection hx hy), (sInf_le ·)⟩

/-- A larger set has a larger direction. -/
theorem rationalDirection_mono {S'} (subset : S ⊆ S') :
    rationalDirection S ≤ rationalDirection S' :=
  sInf_le_sInf fun _ hU _ hx _ hy ↦ hU _ (subset hx) _ (subset hy)

/-- A rational linear map sends the direction of `S` onto that of the image of `S`. -/
theorem rationalDirection_image {κ : Type*} [Fintype ι] [Fintype κ] (α : Matrix κ ι ℚ) :
    rationalDirection ((α.map (↑)).mulVec '' S) = (rationalDirection S).map α.mulVecLin :=
  eq_of_forall_ge_iff fun U ↦ by
    simp [rationalDirection_le_iff, map_le_iff_le_comap, realSpan_comap, mulVec_sub]

/-- A rational linear map that sends `S` into `S'` sends the direction of `S` into that of `S'`. -/
theorem rationalDirection_le_comap {κ : Type*} [Fintype ι] [Fintype κ] {S' : Set (κ → ℝ)}
    {α : Matrix κ ι ℚ} (maps : S.MapsTo (α.map (↑)).mulVec S') :
    rationalDirection S ≤ (rationalDirection S').comap α.mulVecLin :=
  map_le_iff_le_comap.1 <|
    (rationalDirection_image α).ge.trans (rationalDirection_mono maps.image_subset)

end Direction

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {U : Submodule ℚ (Fin n → ℚ)} {x y b : Fin n → ℝ}
  {a : Fin n → ℚ} {S : Set (Fin n → ℝ)}

/-! ### Directions -/

/-- If `[a, S]` lies in the real span of the direction of `S`, then `a` normalises this
direction. -/
theorem mem_normalizer_rationalDirection
    (tangent : ∀ x ∈ S, ⁅(↑) ∘ a, x⁆ ∈ (rationalDirection S).realSpan) :
    a ∈ (rationalDirection S).normalizer :=
  -- The set `S` lies in the real span of the preimage of its direction under `ad a`.
  have le : rationalDirection S ≤ (rationalDirection S).comap (D.ad ℚ a).mulVecLin :=
    rationalDirection_le (y := 0) <| by
      simpa only [realSpan_comap, ← Rat.coe_castHom, D.map_ad, sub_zero] using! tangent
  le

/-- The direction of a subset of a slice of `U` lies in `U`. -/
theorem rationalDirection_le_of_subset_slice (subset : S ⊆ D.slice U y) : rationalDirection S ≤ U :=
  rationalDirection_le fun _ hz => (subset hz).2

/-- A subset of the domain lies in the slice of its direction through any of its points. -/
theorem subset_slice_rationalDirection (subset : S ⊆ D.domain) (hy : y ∈ S) :
    S ⊆ D.slice (rationalDirection S) y :=
  fun _ hx => ⟨subset hx, sub_mem_realSpan_rationalDirection hx hy⟩

/-- A slice through `y` is the slice of its own direction through `y`. -/
theorem slice_rationalDirection_slice (hy : y ∈ D.domain) :
    D.slice (rationalDirection (D.slice U y)) y = D.slice U y :=
  (slice_mono (rationalDirection_le_of_subset_slice subset_rfl)).antisymm
    (subset_slice_rationalDirection (Set.sep_subset ..) (self_mem_slice hy))

/-- For `b ∈ U_ℝ` and `x` in the slice of `U`, the bracket `[b, x]` lies in the real span of the
direction of the slice. -/
theorem IsNormalisedSubalgebra.lie_mem_rationalDirection (hU : D.IsNormalisedSubalgebra U y)
    (hb : b ∈ U.realSpan) (hx : x ∈ D.slice U y) :
    ⁅b, x⁆ ∈ (rationalDirection (D.slice U y)).realSpan := by
  -- The bracket is the velocity of the curve `exp (t ad b) x`, which stays in the slice.
  have curve (t : ℝ) : D.innerAut ℝ (t • b) *ᵥ x ∈ D.slice U y :=
    (slice_eq_of_mem hx).le ((hU.of_mem_slice hx).innerAut_mulVec_mem_slice (smul_mem _ t hb))
  simpa [D.innerAut_zero] using (isClosed_of_finiteDimensional _).mem_of_tendsto
    (D.hasDerivAt_innerAut_smul_mulVec b x 0).tendsto_slope
    (.of_forall fun t ↦ smul_mem _ _ (sub_mem_realSpan_rationalDirection (curve t) (curve 0)))

/-! ### Algebras with the same slice -/

/-- If `y` normalises the subalgebra `U`, it normalises the derived algebra `[U, U]`. -/
theorem IsNormalisedSubalgebra.bracket (hU : D.IsNormalisedSubalgebra U y) :
    D.IsNormalisedSubalgebra ⁅U, U⁆ y :=
  hU.of_isIdeal hU.isSubalgebra.isIdeal_lie

/-- If a point of the domain normalises the subalgebra `U`, then `U` is reductive, so `[U, U]` is
semisimple. -/
theorem IsNormalisedSubalgebra.isSemisimpleSubalgebra_bracket (hU : D.IsNormalisedSubalgebra U y) :
    D.IsSemisimpleSubalgebra ⁅U, U⁆ :=
  (LieLattice.reductive_of_nondegenerateOn hU.isSubalgebra hU.nondegenerateOn_killing).1

/-- A subalgebra `U` normalised by `y` has the same slice through `y` as its derived algebra
`[U, U]`. -/
theorem IsNormalisedSubalgebra.slice_bracket (hU : D.IsNormalisedSubalgebra U y) :
    D.slice ⁅U, U⁆ y = D.slice U y := by
  -- The normaliser `U + Z(U)` brackets `U` into `[U, U]`, and its real span contains `y`.
  have acts : U.normalizer ≤ U.transporter ⁅U, U⁆ := hU.normalizer_eq_sup_centralizer.trans_le
    (sup_le (lie_le_iff.1 le_rfl) (transporter_mono le_rfl bot_le))
  have tangent : ∀ b ∈ U.realSpan, ⁅y, b⁆ ∈ ⁅U, U⁆.realSpan :=
    fun _ ↦ D.lie_mem_of_mem_piBaseChange acts hU.mem_realSpan_normalizer
  exact (slice_mono (lie_le_iff.2 hU.isSubalgebra)).antisymm
    (hU.slice_subset_of_lie_mem hU.bracket tangent)

variable (D U y) in
/-- The point `y` normalises the rational subalgebra `U`, and `U` is the least rational subspace
along which the slice `X ∩ (y + U_ℝ)` extends. This says that `U` is semisimple without compact
rational factor; it is the Lie algebra of the algebraic monodromy group of the image of the slice in
an arithmetic quotient. For the whole domain the example is `domainDirection`. -/
structure IsSliceDirection : Prop extends D.IsNormalisedSubalgebra U y where
  /-- `U` is the least rational subspace whose real span holds the differences of points. -/
  rationalDirection_eq : rationalDirection (D.slice U y) = U

/-- Let `E` be the direction of a subset `S` of the domain. If `[E_ℝ, S] ⊆ E_ℝ`, then `E` is a slice
direction at each point of `S`. -/
theorem isSliceDirection_rationalDirection (subset : S ⊆ D.domain) (hy : y ∈ S)
    (tangent : ∀ b ∈ (rationalDirection S).realSpan, ∀ x ∈ S,
      ⁅b, x⁆ ∈ (rationalDirection S).realSpan) :
    D.IsSliceDirection (rationalDirection S) y where
  mem := subset hy
  isSubalgebra _ ha :=
    mem_normalizer_rationalDirection (tangent _ (algebraMap_comp_mem_piBaseChange_iff.2 ha))
  ad_mem b hb := lie_mem_comm.1 (tangent b hb y hy)
  rationalDirection_eq := (rationalDirection_le_of_subset_slice subset_rfl).antisymm
    (rationalDirection_mono (subset_slice_rationalDirection subset hy))

/-- The least rational subspace along which the slice of `U` through `y` extends is a slice
direction at `y`. -/
theorem IsNormalisedSubalgebra.isSliceDirection (hU : D.IsNormalisedSubalgebra U y) :
    D.IsSliceDirection (rationalDirection (D.slice U y)) y :=
  isSliceDirection_rationalDirection (Set.sep_subset ..) (self_mem_slice hU.mem) fun _ hb _ ↦
    hU.lie_mem_rationalDirection
      (piBaseChange_mono (rationalDirection_le_of_subset_slice subset_rfl) hb)

/-- The direction `U` of a slice is semisimple: it equals `[U, U]`, which has the same slice. -/
theorem IsSliceDirection.isSemisimpleSubalgebra (hU : D.IsSliceDirection U y) :
    D.IsSemisimpleSubalgebra U := by
  refine ⟨le_antisymm (Submodule.lie_le_iff.2 hU.isSubalgebra) ?_, hU.nondegenerateOn_killing⟩
  exact hU.rationalDirection_eq.ge.trans (rationalDirection_le_of_subset_slice hU.slice_bracket.ge)

/-- A subalgebra `U` normalised by `y` is the sum of the direction of its slice and the elements of
`U` that commute with `y`. -/
theorem IsNormalisedSubalgebra.rationalDirection_sup_stabilizer_inf
    (hU : D.IsNormalisedSubalgebra U y) :
    rationalDirection (D.slice U y) ⊔ D.stabilizer y ⊓ U = U := by
  -- For `a ∈ U` the tangent vector `[a, y]` lies in the real span of the direction.
  rw [← sup_inf_assoc_of_le _ (rationalDirection_le_of_subset_slice subset_rfl), inf_eq_right]
  exact fun a ha ↦ hU.isSliceDirection.mem_sup_stabilizer <|
    hU.lie_mem_rationalDirection (algebraMap_comp_mem_piBaseChange_iff.2 ha)
      (self_mem_slice hU.mem)

/-! ### Mumford–Tate algebras

We write `mt y` for the Mumford–Tate algebra of `y`. -/

/-- A point of the domain normalises its Mumford–Tate algebra. -/
theorem isNormalisedSubalgebra_mumfordTateAlgebra (hy : y ∈ D.domain) :
    D.IsNormalisedSubalgebra (D.mumfordTateAlgebra y) y :=
  isNormalisedSubalgebra_of_mem_realSpan hy isSubalgebra_mumfordTateAlgebra
    mem_realSpan_mumfordTateAlgebra

/-- If the rational subalgebra `U` is normalised by the point `y` of the domain, then the complex
span of the Mumford–Tate algebra of `y` normalises the complex span of `U`. -/
theorem IsNormalisedSubalgebra.mumfordTateAlgebra_normalizes_complexSpan
    (hU : D.IsNormalisedSubalgebra U y) :
    (D.mumfordTateAlgebra y).complexSpan ≤ U.complexSpan.normalizer := fun _ ha _ ↦
  D.lie_mem_of_mem_piBaseChange (fun _ ha ↦ hU.mumfordTateAlgebra_le_normalizer ha) ha

/-- If `U` commutes with `y`, the slice of `U` through `y` has no point but `y`, since points of the
domain that commute are equal. -/
theorem eq_of_mem_slice_of_le_stabilizer (hy : y ∈ D.domain) (le : U ≤ D.stabilizer y) {x}
    (hx : x ∈ D.slice U y) : x = y :=
  eq_of_lie_eq_lie hx.1 hy hy (by simpa using lie_eq_zero_of_le_stabilizer le hx.2)

/-- If the real span of the subalgebra `U` contains `y`, the normaliser of `U` has the same slice
through `y` as `U`, since it brackets `y` into `U_ℝ`. -/
theorem IsNormalisedSubalgebra.slice_normalizer (hU : D.IsNormalisedSubalgebra U y)
    (mem : y ∈ U.realSpan) : D.slice U.normalizer y = D.slice U y := by
  refine Set.Subset.antisymm ?_ (slice_mono hU.le_normalizer)
  exact hU.normalizer.slice_subset_of_lie_mem hU fun _ hb ↦
    lie_mem_comm.1 (D.transporter_piBaseChange.ge hb y mem)

/-- The normaliser of `mt y` has the same slice through `y` as `mt y`. -/
theorem slice_normalizer_mumfordTateAlgebra (hy : y ∈ D.domain) :
    D.slice (D.mumfordTateAlgebra y).normalizer y = D.slice (D.mumfordTateAlgebra y) y :=
  (isNormalisedSubalgebra_mumfordTateAlgebra hy).slice_normalizer mem_realSpan_mumfordTateAlgebra

end HermitianDatum
