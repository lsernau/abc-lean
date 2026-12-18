import Lib.Hermitian.Datum.Image
import Lib.Hermitian.BoundedDomain.Bounds

/-!
# The domain of a product of hermitian data

This file proves the basic properties of products of hermitian data. A datum is a Lie algebra over
`ℤ` with a hermitian symmetric domain in its real points, and a morphism is a homomorphism of the
real Lie algebras that maps domain into domain.

The domain of a product of data is the product of the domains (`domain_prod`): the two projections
are morphisms, and the product of the domains is connected. A map to the product is holomorphic if
and only if its two components are, so a function of polynomial growth on the product has no larger
growth in the second point when the first is fixed (`comp_append_mem_growthLE`). If the ranks,
structure constants and base points of the factors are bounded by `g`, those of the product are
bounded by `2 g` (`SizeLE.prod`). Products of models and of mixed domains, and Poincaré series of
functions of two points, use these facts.

Reference: Viviani, A tour on Hermitian symmetric manifolds, 2013, Rem. 2.17.
-/

open Matrix

noncomputable section

namespace HermitianDatum

variable {n n' : ℕ} {D : HermitianDatum n} {D' : HermitianDatum n'}
  {x : Fin n → ℝ} {x' : Fin n' → ℝ}

/-- The projection of a product to its first factor is a morphism: it preserves brackets and maps
the base point to the base point. -/
theorem isMorphism_fst :
    (D.prod D').IsMorphism D (((1 : Matrix _ _ ℚ).submatrix (Fin.castAdd n') id).map (↑)) := by
  refine (LieLattice.isHom_iff_mulVec.2 ?_).isMorphism base_mem_domain ?_ <;>
    simp only [map_submatrix_one_mulVec, Function.comp_def]
  · -- It preserves brackets, as `⁅(x, x'), (y, y')⁆ = (⁅x, y⁆, ⁅x', y'⁆)`.
    simp [Fin.forall_append, LieLattice.append_lie_append]
  · -- It maps the base point, the pair of the base points, to `D.base ∈ D.domain`.
    simp [base_mem_domain]

/-- The projection of a product to its second factor is a morphism. -/
theorem isMorphism_snd :
    (D.prod D').IsMorphism D' (((1 : Matrix _ _ ℚ).submatrix (Fin.natAdd n) id).map (↑)) := by
  refine (LieLattice.isHom_iff_mulVec.2 ?_).isMorphism base_mem_domain ?_ <;>
    simp only [map_submatrix_one_mulVec, Function.comp_def]
  · -- It preserves brackets, as `⁅(x, x'), (y, y')⁆ = (⁅x, y⁆, ⁅x', y'⁆)`.
    simp [Fin.forall_append, LieLattice.append_lie_append]
  · -- It maps the base point, the pair of the base points, to `D'.base ∈ D'.domain`.
    simp [base_mem_domain]

/-- A pair lies in the domain of a product if and only if its members lie in the two domains. -/
theorem append_mem_domain_prod :
    Fin.append x x' ∈ (D.prod D').domain ↔ x ∈ D.domain ∧ x' ∈ D'.domain := by
  -- The projections are morphisms, and the product is a connected set of period points.
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · simpa [map_submatrix_one_mulVec, Function.comp_def] using
      And.intro (isMorphism_fst.mapsTo hp) (isMorphism_snd.mapsTo hp)
  · have connected : IsPreconnected (D.domain ×ˢ D'.domain) :=
      isPreconnected_connectedComponentIn.prod isPreconnected_connectedComponentIn
    refine (connected.image _ (Fin.continuous_append n n').continuousOn).subset_connectedComponentIn
      ⟨(_, _), ⟨base_mem_domain, base_mem_domain⟩, rfl⟩ ?_ ⟨(x, x'), hp, rfl⟩
    rintro _ ⟨q, hq, rfl⟩
    exact LieLattice.append_mem_periodPoints (mem_periodPoints hq.1) (mem_periodPoints hq.2)

/-- The domain of a product is the product of the domains. -/
theorem domain_prod : (D.prod D').domain = Set.image2 Fin.append D.domain D'.domain := by
  simp [Set.ext_iff, Fin.forall_append, append_mem_domain_prod, Fin.append_inj]

/-- A vector lies in the domain of a product if and only if its two components lie in the domains of
the factors. -/
theorem mem_domain_prod {p : Fin (n + n') → ℝ} : p ∈ (D.prod D').domain ↔
    p ∘ Fin.castAdd n' ∈ D.domain ∧ p ∘ Fin.natAdd n ∈ D'.domain := by
  simp only [← append_mem_domain_prod, Function.comp_def, Fin.append_castAdd_natAdd]

/-! ### Holomorphic maps and functions -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {β : E → Fin (n + n') → ℝ} {s : Set E}

/-- The first component of a holomorphic map to the product is holomorphic. -/
theorem _root_.ChartedSet.IsHolomorphicMap.fst (hβ : (D.prod D').IsHolomorphicMap β s) :
    D.IsHolomorphicMap (fun z => β z ∘ Fin.castAdd n') s := by
  simpa only [Function.comp_def, map_submatrix_one_mulVec] using hβ.mulVec isMorphism_fst

/-- The second component of a holomorphic map to the product is holomorphic. -/
theorem _root_.ChartedSet.IsHolomorphicMap.snd (hβ : (D.prod D').IsHolomorphicMap β s) :
    D'.IsHolomorphicMap (fun z => β z ∘ Fin.natAdd n) s := by
  simpa only [Function.comp_def, map_submatrix_one_mulVec] using hβ.mulVec isMorphism_snd

/-- A pair of holomorphic maps is a holomorphic map to the product. -/
theorem _root_.ChartedSet.IsHolomorphicMap.append {β : E → Fin n → ℝ} {β' : E → Fin n' → ℝ}
    (hβ : D.IsHolomorphicMap β s) (hβ' : D'.IsHolomorphicMap β' s) :
    (D.prod D').IsHolomorphicMap (fun z ↦ Fin.append (β z) (β' z)) s := by
  set γ := fun z ↦ Fin.append (β z) (β' z)
  have near (z) (hz : z ∈ s) : ∀ᶠ w in nhds z, γ w ∈ (D.prod D').domain :=
    ((hβ.eventually_mem z hz).and (hβ'.eventually_mem z hz)).mono fun _ ↦ append_mem_domain_prod.2
  -- Let `Z` be the Harish-Chandra coordinate of the pair `γ`. It commutes with morphisms `π`, so
  -- `π Z` is analytic if `π γ` is holomorphic. Apply this to the two projections.
  let Z := (D.prod D').harishChandraCoord (D.prod D').base ∘ γ
  have part {m} {F : HermitianDatum m} {π} (hπ : (D.prod D').IsMorphism F π)
      (holomorphic : F.IsHolomorphicMap (π *ᵥ γ ·) s) :
      AnalyticOnNhd ℂ (π.map (↑) *ᵥ Z ·) s := fun z hz ↦
    (analyticOnNhd_harishChandraCoord_comp (hπ.mapsTo base_mem_domain) holomorphic z hz).congr <|
      (near z hz).mono fun _ ↦ (hπ.harishChandraCoord_mulVec · base_mem_domain)
  have left := part isMorphism_fst (by simpa [γ, map_submatrix_one_mulVec, Function.comp_def])
  have right := part isMorphism_snd (by simpa [γ, map_submatrix_one_mulVec, Function.comp_def])
  -- Each entry of `Z` is an entry of one of its projections.
  have analytic : ∀ i, AnalyticOnNhd ℂ (Z · i) s := by
    simpa [analyticOnNhd_pi_iff, Fin.forall_fin_add, ← submatrix_map, one_submatrix_mulVec] using
      And.intro left right
  exact (D.prod D').periodDomain.isHolomorphicMap_of_analyticOnNhd base_mem_domain near
    (analyticOnNhd_pi_iff.2 analytic)

end

variable {a : ℕ} {G : (Fin (n + n') → ℝ) → ℂ}

/-- The supremum norm of a pair of vectors is the larger of their norms. -/
theorem _root_.Fin.norm_append (x : Fin n → ℝ) (x' : Fin n' → ℝ) :
    ‖Fin.append x x'‖ = max ‖x‖ ‖x'‖ :=
  (Fin.appendIsometry n n').isometry.norm_map_of_map_zero (Fin.append_eq_zero_iff.2 ⟨rfl, rfl⟩)
    (x, x')

/-- A function of growth `a` on the product is `O((1 + ‖x‖) ^ a (1 + ‖x'‖) ^ a)`. -/
theorem exists_norm_comp_append_le (hG : G ∈ (D.prod D').growthLE a) :
    ∃ C : ℝ, ∀ x ∈ D.domain, ∀ x' ∈ D'.domain,
      ‖G (Fin.append x x')‖ ≤ C * (1 + ‖x‖) ^ a * (1 + ‖x'‖) ^ a := by
  obtain ⟨C, hC, le⟩ := exists_nonneg_norm_le_of_mem_growthLE hG
  refine ⟨C, fun x hx x' hx' ↦ ?_⟩
  have norm_le : ‖Fin.append x x'‖ ≤ ‖x‖ + ‖x'‖ := by simp [Fin.norm_append]
  grw [le _ (append_mem_domain_prod.2 ⟨hx, hx'⟩), norm_le, mul_assoc, ← mul_pow]
  gcongr
  nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg x')]

/-- A function of growth at most `a` on the product has growth at most `a` as a function of the
second point. -/
theorem comp_append_mem_growthLE (hG : G ∈ (D.prod D').growthLE a) (hx : x ∈ D.domain) :
    G ∘ Fin.append x ∈ D'.growthLE a :=
  have ⟨_, le⟩ := exists_norm_comp_append_le hG
  mem_growthLE_of_le
    ⟨fun hβ ↦ hG.1.analyticOnNhd_comp (.append (isHolomorphicMap_const hx) hβ)⟩ _ (le x hx)

/-! ### Sizes -/

/-- If the ranks and structure constants of two Lie lattices are at most `g` in absolute value,
those of their direct sum are at most `2 g`. -/
theorem _root_.LieLattice.SizeLE.prod {L : LieLattice n} {L' : LieLattice n'} {g : ℕ}
    (hL : L.SizeLE g) (hL' : L'.SizeLE g) : (L.prod L').SizeLE (2 * g) where
  dim_le := by linarith only [hL.dim_le, hL'.dim_le]
  natAbs_le := by
    -- A structure constant of the product is one of a factor, or zero.
    grw [← Nat.le_mul_of_pos_left g two_pos]
    simp [Fin.forall_fin_add, LieLattice.prod, directSum_apply, hL.natAbs_le, hL'.natAbs_le]

/-- The product of two data of size at most `g` has size at most `2 g`. The size bounds the rank,
the structure constants and the norm of the base point. -/
theorem SizeLE.prod {g : ℕ} (hD : D.SizeLE g) (hD' : D'.SizeLE g) :
    (D.prod D').SizeLE (2 * g) where
  toSizeLE := hD.toSizeLE.prod hD'.toSizeLE
  norm_base_le := by
    grw [← Nat.le_mul_of_pos_left g two_pos]
    exact (Fin.norm_append ..).trans_le (max_le hD.norm_base_le hD'.norm_base_le)

end HermitianDatum
