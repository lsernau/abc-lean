import New.Shimura.GaloisOrbit.UniformizedModel.DiscLifting

/-!
# Fibre products and pull-backs of covers

The step "Dichotomy" needs level structures of controlled size on each variety to which it is
applied. On a product of Shimura varieties, or a mixed one, they are put together from simpler ones
by the two constructions of this file. Let `M`, `M'` be uniformised models (`UniformizedModel`):
free quotients embedded in projective space over a number field. A cover (`Cover`) is given by
finitely many coordinate functions and by its *twists*, the self-maps of their index set that give
the points of a fibre. It is unramified away from an integer `N`, and its *size* bounds its degree
and the growth of its coordinates.

The fibre product of two covers takes their coordinates together (`Cover.fiberProduct`); the sizes
multiply. A cover pulls back, with the same size, along a map that is in each chart a projection to
some of the affine coordinates and respects the fields of definition and reduction off the boundary
(`Projection`, `Cover.comap`). So *level covers* (`HasLevelCovers`: covers of size polynomial in
`2 ^ j` on which conjugate points have the same level structure modulo `2 ^ j`) pull back and
combine (`HasLevelCovers.comap`, `HasLevelCovers.and`). Thus level covers of both factors give level
covers of a product (`CanonicalTower.EffectiveTower`); `New.Mixed.Dichotomy.LevelCovers` treats the
mixed case.
-/

open Set Size

noncomputable section

namespace UniformizedModel

variable {Pt Pt' : Type} [TopologicalSpace Pt] [TopologicalSpace Pt'] {M : UniformizedModel Pt}
  {M' : UniformizedModel Pt'} {σ : ℂ ≃+* ℂ} {x x' : Pt}

/-! ### Fibre products -/

namespace Cover

variable (Λ Λ' : M.Cover)

/-- The fibre product of two covers over the model: its coordinates are those of both covers, its
twists are pairs of twists, its size is the product of the sizes, and it is unramified away from the
product of the two integers. -/
def fiberProduct : M.Cover where
  Index := Λ.Index ⊕ Λ'.Index
  value i₀ x := Sum.elim (Λ.value i₀ x) (Λ'.value i₀ x)
  twists := image2 Sum.map Λ.twists Λ'.twists
  id_mem := ⟨_, Λ.id_mem, _, Λ'.id_mem, Sum.map_id_id⟩
  exists_map_value h := by
    obtain ⟨⟨π, mem, twist⟩, π', mem', twist'⟩ := Λ.exists_map_value h, Λ'.exists_map_value h
    exact ⟨_, mem_image2_of_mem mem mem', fun i₀ ↦ Sum.rec (twist i₀) (twist' i₀)⟩
  continuousAt_value ne := Sum.rec (Λ.continuousAt_value ne) (Λ'.continuousAt_value ne)
  size := Λ.size * Λ'.size
  ncard_twists_le := by
    grw [← image_prod, ncard_image_le, ncard_prod, Λ.ncard_twists_le, Λ'.ncard_twists_le]
  isIntegralOfGrowth_value ne :=
    have le := Nat.le_mul_of_pos_right Λ.size Λ'.size_pos
    have le' := Nat.le_mul_of_pos_left Λ'.size Λ.size_pos
    Sum.rec (Λ.isIntegralOfGrowth_value ne · |>.mono le le)
      (Λ'.isIntegralOfGrowth_value ne · |>.mono le' le')
  N := Λ.N * Λ'.N
  separated {_ _ O _ _} ne off unit := by
    rintro ⟨π, mem, π', mem', rfl⟩ ⟨ρ, other, ρ', other', rfl⟩ close
    have unit {k : ℕ} (dvd : k ∣ Λ.N * Λ'.N) := O.valuation.map_natCast_eq_one_of_dvd dvd unit
    rw [Λ.separated ne off (unit (dvd_mul_right ..)) mem other fun a ↦ close (.inl a),
      Λ'.separated ne off (unit (dvd_mul_left ..)) mem' other' fun a ↦ close (.inr a)]

variable {Λ Λ'}

/-- Points that are conjugate on the fibre product are conjugate on both factors. -/
theorem IsConjugate.of_fiberProduct (h : (Λ.fiberProduct Λ').IsConjugate σ x x') :
    Λ.IsConjugate σ x x' ∧ Λ'.IsConjugate σ x x' :=
  ⟨⟨h.1, fun i₀ a ↦ h.map_value i₀ (.inl a)⟩, h.1, fun i₀ a ↦ h.map_value i₀ (.inr a)⟩

end Cover

/-! ### Pull-backs -/

variable (M M') in
/-- A continuous map of uniformised models that is, in each chart, the projection to some of the
affine coordinates; covers pull back along it. The example is the map from a Segre product, with the
coordinates `θ_i θ'_j`, to its first factor. There `chart (i₀, j₀) = i₀` and
`index (i₀, j₀) i = (i, j₀)`, because `θ_i θ'_{j₀} / (θ_{i₀} θ'_{j₀}) = θ_i / θ_{i₀}`. -/
structure Projection where
  /-- The map of points. -/
  toFun : Pt → Pt'
  /-- The chart of `M'` into which a chart of `M` is mapped. -/
  chart : M.κ → M'.κ
  /-- On the chart `i₀`, the `i`-th affine coordinate of the image is that of index `index i₀ i` of
  the point. -/
  index : M.κ → M'.κ → M.κ
  continuous : Continuous toFun
  /-- What fixes the field of definition of `M` fixes that of `M'`. -/
  map_ζ {σ : ℂ ≃+* ℂ} : σ M.ζ = M.ζ → σ M'.ζ = M'.ζ
  /-- The chart `i₀` is mapped into the chart `chart i₀`. -/
  θ_ne_zero {i₀ x} : M.θ x i₀ ≠ 0 → M'.θ (toFun x) (chart i₀) ≠ 0
  /-- The affine coordinates of the image are among those of the point. -/
  ratio_eq {i₀ x} : M.θ x i₀ ≠ 0 → ∀ i, M.ratio i₀ x (index i₀ i) = M'.ratio (chart i₀) (toFun x) i
  /-- If a point reduces off the boundary at a place, so does its image. -/
  isOffZeroLocus {x : Pt} {O : ValuationSubring ℂ} : IsOffZeroLocus M.boundary (M.θ x) O →
    IsOffZeroLocus M'.boundary (M'.θ (toFun x)) O

instance : CoeFun (M.Projection M') fun _ ↦ Pt → Pt' := ⟨Projection.toFun⟩

/-- The projections of conjugate points are conjugate. -/
theorem IsConjugate.map (h : M.IsConjugate σ x x') (φ : M.Projection M') :
    M'.IsConjugate σ (φ x) (φ x') := by
  obtain ⟨i₀, ne⟩ := Function.ne_iff.1 (M.ne_zero x)
  have ne' := h.θ_ne_zero ne
  refine isConjugate_of_map_ratio (φ.θ_ne_zero ne) (φ.map_ζ h.map_ζ) fun i ↦ ?_
  simpa [← φ.ratio_eq ne, ← φ.ratio_eq ne'] using congrFun (h.comp_ratio i₀) _

namespace Cover

variable (Λ : M'.Cover) (φ : M.Projection M')

/-- The pull-back of a cover of `M'` along a projection: its coordinates are composed with the
projection, and the twists, the size and `N` are unchanged. -/
def comap : M.Cover where
  __ := Λ
  value i₀ x := Λ.value (φ.chart i₀) (φ x)
  exists_map_value h := (Λ.exists_map_value (h.map φ)).imp fun _ ↦ .imp_right fun twist _ ↦ twist _
  continuousAt_value ne a :=
    (Λ.continuousAt_value (φ.θ_ne_zero ne) a).comp φ.continuous.continuousAt
  -- The coordinates of `φ x` are among those of `x`.
  isIntegralOfGrowth_value ne a :=
    (Λ.isIntegralOfGrowth_value (φ.θ_ne_zero ne) a).of_range_subset <|
    range_subset_iff.2 fun i ↦ ⟨_, φ.ratio_eq ne i⟩
  separated ne off := Λ.separated (φ.θ_ne_zero ne) (φ.isOffZeroLocus off)

variable {Λ φ} in
/-- The projections of points that are conjugate on the pull-back are conjugate on the cover. -/
theorem IsConjugate.of_comap (h : (Λ.comap φ).IsConjugate σ x x') :
    Λ.IsConjugate σ (φ x) (φ x') := by
  obtain ⟨i₀, ne⟩ := Function.ne_iff.1 (M.ne_zero x')
  exact Λ.isConjugate_of_map_value (h.map φ) (φ.θ_ne_zero ne) (h.map_value i₀)

end Cover

/-! ### Level covers -/

namespace HasLevelCovers

variable {Level₁ Level₂ : ∀ (r : ℕ) [NeZero r], (ℂ ≃+* ℂ) → Pt → Pt → Prop} {b : ℕ}

/-- Level covers of `M'` pull back to covers of `M` on which conjugate points have projections that
satisfy the relation `Level'`. -/
theorem comap {Level'} (h : M'.HasLevelCovers Level' b) (φ : M.Projection M') :
    M.HasLevelCovers (fun r _ σ x x' ↦ Level' r σ (φ x) (φ x')) b := fun j ↦
  have ⟨Λ, size, N_le, level⟩ := h j
  ⟨Λ.comap φ, size, N_le, fun _ _ _ conjugate ↦ level conjugate.of_comap⟩

/-- **Fibre products of level covers.** If there are level covers (`HasLevelCovers`) for each of
two relations, then their fibre products are level covers for both together. The sizes and the
integers `N` multiply, so the exponents add. -/
theorem and {b'} (h₁ : M.HasLevelCovers Level₁ b) (h₂ : M.HasLevelCovers Level₂ b') :
    M.HasLevelCovers (fun r _ σ x x' ↦ Level₁ r σ x x' ∧ Level₂ r σ x x') (b + b') := by
  intro j
  obtain ⟨⟨Λ₁, size₁, N_le₁, level₁⟩, Λ₂, size₂, N_le₂, level₂⟩ := h₁ j, h₂ j
  rw [pow_add, pow_add]
  exact ⟨Λ₁.fiberProduct Λ₂, Nat.mul_le_mul size₁ size₂, Nat.mul_le_mul N_le₁ N_le₂,
    fun _ _ _ conjugate ↦ conjugate.of_fiberProduct.imp (level₁ ·) (level₂ ·)⟩

end HasLevelCovers

end UniformizedModel
