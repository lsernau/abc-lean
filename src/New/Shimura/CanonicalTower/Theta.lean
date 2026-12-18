import Lib.Hermitian.Siegel.Tower
import New.Shimura.SiegelVariety.Bounds
import New.Shimura.CanonicalTower.EffectiveTower
import New.Shimura.CanonicalTower.Graph
import New.Shimura.CanonicalTower.Small
import New.Shimura.SmallForms.Model.Size

/-!
# The tower of theta nulls is effective

The embedding of a Siegel modular variety by theta constants is an effective tower. This is
`CongruenceTower.IsSmall.isEffective` with classical coordinates, which `New.Mixed` needs. The genus
`g` is the cardinality of the index type `ι`, and the level `M` is *large* if it is a multiple of
`largeThetaLevel g`; then the theta nulls of level `M` embed `Γ \ ℍ_g`, for their stabiliser `Γ`.
This one embedding appears in three forms: `thetaNullModel`, on Siegel space; `model`, on the
isomorphic domain in `𝔰𝔭_{2g}(ℝ)` (`datum ι`); and `tower`, which adds the action of `Aut ℂ` on
level structures, given by theta values at torsion points. *Small* means at most `σ (s + c)`, `c`
absolute, in a fast growing sequence (`GrowthScale`; each theorem states the rate it needs).

**Main results.** If `g, M ≤ σ s`, the index, growth and equations of the embedding are small
(`sizeLE_model`). If `g ≤ σ s` and `M = (σ (s + 2700 + 15000))!`, the tower is *effective*
(`isEffective_tower`): also the root of unity of the field of definition is small, a point at
distance `exp (-Y)` from the boundary has a translate of norm polynomial in `Y`, covers of size
polynomial in `2 ^ j` determine the level structures modulo `2 ^ j`, and the Szpiro bound holds. The
covers and equations are those of Siegel space, pulled back along the period matrix; the Szpiro
bound is the general one for models of deep level (`Model.SizeLE.hasSzpiroBound`).

Reference: theta nulls embed Siegel quotients: Igusa, Theta Functions, 1972; Mumford, On the
equations defining abelian varieties, 1966-67, II §6.
-/

open Matrix HermitianDatum SiegelSpace

noncomputable section

namespace Siegel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]
  (large : largeThetaLevel (Fintype.card ι) ∣ M)

/-- The identification `y ↦ periodMatrix y` of the domain in `𝔰𝔭_{2g}(ℝ)` with Siegel space, as a
map of models: both have the theta nulls of level `M` as coordinates. It serves to pull back covers.
-/
def toThetaNullModel : (tower large).toUniformizedModel.Projection (thetaNullModel large) where
  toFun x := periodMatrix x.1
  chart := id
  index _ := id
  continuous := continuous_induced_rng.2 <| continuous_matrix fun i j ↦
    (isHolomorphic_periodMatrix i j).continuousOn.domRestrict
  map_ζ := id
  θ_ne_zero := id
  ratio_eq _ _ := rfl
  isOffZeroLocus := id

/-- **Level covers of the tower of theta nulls.** The tower has level covers with exponent
`b = 40 (g + 1)²` (`HasLevelCovers`), as on Siegel space. That is, for each `j` there is
a finite cover, of degree and growth exponent at most `(2 · 2 ^ j) ^ b` and unramified away from an
integer at most `2 ^ b`, that determines the level structure modulo `2 ^ j`. On Siegel space this
means that an automorphism of `ℂ` that carries one point of the cover to another matches the
`2 ^ j`-torsion of their abelian varieties. It then acts on `𝔰𝔭 ⊗ ℤ̂` by an automorphism (its
*marking*) that is `≡ 1` modulo `2 ^ j`. -/
theorem hasLevelCovers_tower : (tower large).HasLevelCovers (40 * (Fintype.card ι + 1) ^ 2) := by
  -- Pull back the covers of Siegel space. They give a marking (the symplectic similitude by which
  -- `σ` acts on torsion points) `v ≡ 1` modulo `2 M` and modulo `r`. Conjugation by `v` has the
  -- same levels, and is a marking in the tower.
  refine ((hasLevelCovers large).comap (toThetaNullModel large)).imp ?_
  rintro r _ σ x x' conjugate ⟨v, marking, base, level⟩
  obtain ⟨g, g_eq : g.1 = conjMatrix v, mem⟩ := exists_eq_conjMatrix_of_isMarking marking
  have in_tower : (tower large).Marking σ x x' ⟨g.map FiniteAdele.ofProfinite, mem (2 * M) base⟩ :=
    ⟨v, conjugate.map_ζ, ⟨x.2, x'.2, conjugate.proportional⟩, marking, base, g_eq ▸ rfl⟩
  exact ⟨_, in_tower, (mem r level).2⟩

theorem cone_model : (model large).cone = thetaNullCone ι M := by
  -- Both are cones over theta nulls, and `periodMatrix` maps the domain onto Siegel space.
  ext x
  constructor
  · rintro ⟨y, -, same : Proportional ((periodMatrix y).thetaNull M) x⟩
    exact ⟨periodMatrix y, trivial, same⟩
  · rintro ⟨τ, -, same⟩
    exact ⟨periodPoint τ, periodPoint_mem_domain τ, by simpa [model] using! same⟩

variable {σ : GrowthScale} {s : ℕ} (hσ : σ.Absorbs id) (hι : Fintype.card ι ≤ σ s) (hM : M ≤ σ s)
include hσ hι hM

/-- **Explicit bounds for the embedding by theta nulls.** The theta constants with characteristics
in `M⁻¹ ℤ ^ (2 g)` embed `Γ \ ℍ_g` in projective space, where `Γ` is the group of symplectic
matrices `≡ 1` modulo `2 M` that fix these theta functions. Let `σ` be a fast growing sequence (by
`hσ`, `σ t` may serve as an exponent at step `t + 1`) and let `g, M ≤ σ s`. Then `σ (s + 984)`
bounds the Lie algebra `𝔰𝔭_{2g}` with its base point, the index of `Γ`, the number of theta
nulls, their order of polynomial growth, and the degree and logarithmic height of the equations
of the image. -/
theorem sizeLE_model : (model large).SizeLE (σ (s + 984)) :=
  have equations : (thetaNullModel large).HasEquationsOfSize (σ (s + 984)) :=
    (hasEquationsOfSize_thetaNullModel large hσ hι hM).mono (by small)
  { sizeLE := sizeLE_datum (by small)
    index_le := (index_map_thetaNullStabilizer hσ hι hM).2.trans (by small)
    card_le := equations.card_le
    mem_growthLE c := growthLE_mono (σ.le_size_of_level_le hι (by omega))
      (by simpa [model, thetaNull] using! theta_periodMatrix_mem_growthLE c.toReal)
    isSmallConstructible := cone_model large ▸ equations.isSmallConstructible }

omit hM in
/-- **The tower of theta nulls is effectively proper.** Let `σ t` serve as an exponent at step
`t + 1` (`hσ`), let the genus be at most `σ s`, and put `b = σ (s + 19)`. A point at distance at
least `exp (-Y)` from the boundary has a translate under the symplectic group whose norm in `𝔰𝔭` is
at most `b (1 + Y) ^ b`. -/
theorem isEffectivelyProper_tower : (tower large).IsEffectivelyProper (σ (s + 19)) := by
  -- Take the translate with a reduced period matrix. Its complex structure has small entries.
  intro y hy Y hY far
  obtain ⟨δ, reduced⟩ := (periodMatrix y).exists_isReduced_smul
  have entry_le (i j) : |(δ • periodMatrix y).complexStructure i j| ≤
      σ (s + 19) * (1 + Y) ^ σ (s + 19) := by
    grw [reduced.abs_complexStructure_le_of_isFarFromZeroLocus
      (four_dvd_of_largeThetaLevel_dvd large) (hσ.le_dim_succ_of_le_size hι) hY far, ← pow_mul]
    gcongr
    · exact le_add_of_nonneg_right hY
    · small
  use symplecticAut δ
  rw [← periodPoint_periodMatrix hy, symplecticAut_smul_periodPoint]
  exact norm_periodPoint_le entry_le (by positivity)

omit hσ hM in
/-- **The tower of theta nulls is effective.** Let the genus be at most `σ s`, where one step of `σ`
outgrows Ackermann's function `ack 6`, and let the level be `M = (σ (s + 2700 + 15000))!`, that of
the towers of `exists_congruenceTower_isSmall`. Such an `M` is large; the argument `large` only
serves to form the tower. Then `σ (s + 10 ^ 8)` bounds the embedding, the root of unity `ζ`, the
norm of a translate of a point far from the boundary, the covers of level `2 ^ j` and the constant
in the Szpiro bound (see `CongruenceTower.IsEffective`). -/
theorem isEffective_tower (hσ : σ.Absorbs (ack 6))
    (hM : M = (σ (s + 2700 + 15000)).factorial) :
    (tower large).IsEffective (σ (s + 10 ^ 8)) := by
  -- Each property is known with a constant below `σ (s + 10 ^ 8)`.
  have hid := hσ.id_of_ack
  have M_le : M ≤ σ (s + 17800) := hM ▸ by small
  have size : (tower large).baseModel.SizeLE (σ (s + 17800 + 984)) :=
    sizeLE_model large hid (by small) M_le
  have covers : (tower large).HasLevelCovers (σ (s + 10)) :=
    (hasLevelCovers_tower large).mono (by small)
  have deep : (model large).Γ ≤ (datum ι).congruenceSubgroup (σ (s + 2700 + 15000)).factorial :=
    map_thetaNullStabilizer_le_congruenceSubgroup (hM.symm.dvd.mul_left 2)
  exact
    { sizeLE_baseModel := size.of_le (by omega)
      ζ_mem_smallPolyRoots :=
        Size.mem_smallPolyRoots_of_le (thetaRootOfUnity_mem_smallPolyRoots M_le) (by omega)
      exists_norm_le := (isEffectivelyProper_tower large hid hι).mono (σ.mono (by omega))
      hasLevelCovers := covers.mono (σ.mono (by omega))
      hasSzpiroBound := (size.hasSzpiroBound hσ (isSmallWithSpecialBasePoint_datum (by small))
        (by omega) deep).mono (σ.mono (by omega)) }

end Siegel
