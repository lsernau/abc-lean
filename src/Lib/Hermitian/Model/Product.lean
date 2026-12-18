import Lib.Hermitian.Datum.Product
import Lib.Hermitian.Model.Image
import Lib.Projective.Cone.Segre

/-!
# The product of two arithmetic quotients in projective space

This file embeds the product of two arithmetic quotients `Γ \ X` and `Γ' \ X'` of hermitian
symmetric domains in projective space. The domains belong to the hermitian data `D` and `D'` (Lie
algebras over `ℤ` of ranks `n` and `n'`, with base points). A point of the product is
`Fin.append y y'`, and `Γ × Γ'` acts by block diagonal matrices (`prodAut`).

The Segre product of two models is a model of the product (`Model.prod`). It is semiproper at a
matrix (`IsSemiproperAt`) if the factors are semiproper at a column and at a row of it
(`isSemiproperAt_segreMap`), and products of boundary monomials cut out its boundary. The group
`Γ × Γ'` has finite index among the integral automorphisms of the product because an
automorphism congruent to `1` modulo three is block diagonal: its diagonal blocks are invertible and
the two factors commute (`congruenceSubgroup_three_le_range_prodAut`). The results are used for
products of towers (`Lib.Hermitian.Model.TowerProduct`) and of mixed domains, for rigidity and for
the size of a model.
-/

open Matrix MvPolynomial

noncomputable section

namespace HermitianDatum

variable {n n' : ℕ} {D : HermitianDatum n} {D' : HermitianDatum n'}
  {γ : GL (Fin n) ℤ} {γ' : GL (Fin n') ℤ} {y : Fin n → ℝ} {y' : Fin n' → ℝ}
  {Γ : Subgroup D.aut} {Γ' : Subgroup D'.aut}

/-! ### Reduced points of a product -/

/-- A pair of points lies in the Siegel set `siegelSet 1 b` of the product if both points lie in the
Siegel sets of the factors. The Hodge form of the pair is block diagonal. -/
theorem append_mem_siegelSet_one {b : ℝ} (hy : y ∈ D.siegelSet 1 b)
    (hy' : y' ∈ D'.siegelSet 1 b) : Fin.append y y' ∈ (D.prod D').siegelSet 1 b := by
  rw [mem_siegelSet_one_iff] at *
  refine ⟨append_mem_domain_prod.2 ⟨hy.1, hy'.1⟩, ?_⟩
  rw [LieLattice.hodgeForm_prod]
  exact (hy.2.fromBlocks_zero hy'.2).submatrix finSumFinEquiv.symm

/-! ### Automorphisms and holomorphic maps of a product -/

/-- A block diagonal matrix preserves the bracket of the product if and only if both blocks preserve
the brackets of the factors. -/
theorem isEndomorphism_directSum {R : Type} [CommRing R] {L : LieLattice n} {L' : LieLattice n'}
    {g : Matrix (Fin n) (Fin n) R} {g' : Matrix (Fin n') (Fin n') R} :
    (L.prod L').IsEndomorphism (directSum finSumFinEquiv (g, g')) ↔
      L.IsEndomorphism g ∧ L'.IsEndomorphism g' := by
  simp only [LieLattice.IsHom, Fin.forall_append, directSum_mulVec_append, LieLattice.ad_prod,
    ← map_mul, Prod.mk_mul_mk, directSum_inj, forall_and, forall_const]

/-- A block diagonal matrix acts on a pair of vectors componentwise. -/
theorem act_directSum_append {K : Type} [Field K] {y : Fin n → K} {y' : Fin n' → K} :
    GeneralLinearGroup.directSum (γ, γ') • Fin.append y y' =
      Fin.append (γ • y) (γ' • y') :=
  (congrArg (· *ᵥ _) (map_directSum Int.cast_zero)).trans (directSum_mulVec_append ..)

/-- A block diagonal matrix is an automorphism of the product if and only if its blocks are
automorphisms of the factors. -/
theorem directSum_mem_aut :
    GeneralLinearGroup.directSum (γ, γ') ∈ (D.prod D').aut ↔ γ ∈ D.aut ∧ γ' ∈ D'.aut := by
  simp only [mem_aut_iff_act_base_mem, act_directSum_append, append_mem_domain_prod,
    GeneralLinearGroup.coe_directSum, isEndomorphism_directSum]
  exact and_and_and_comm

/-- A pair of automorphisms of the factors, as a block diagonal automorphism of the product. -/
def prodAut : D.aut × D'.aut →* (D.prod D').aut :=
  (GeneralLinearGroup.directSum.comp (D.aut.subtype.prodMap D'.aut.subtype)).codRestrict _
    fun γ ↦ directSum_mem_aut.2 ⟨γ.1.2, γ.2.2⟩

@[simp] theorem coe_prodAut (γ : D.aut) (γ' : D'.aut) :
    (prodAut (γ, γ')).1.1 = directSum finSumFinEquiv (γ.1.1, γ'.1.1) := rfl

/-- A pair of automorphisms acts on a pair of points componentwise. -/
theorem prodAut_smul_append (γ : D.aut) (γ' : D'.aut) :
    prodAut (γ, γ') • Fin.append y y' = Fin.append (γ • y) (γ' • y') :=
  act_directSum_append

theorem map_prodAut_le_congruenceSubgroup {N : ℕ} (le : Γ ≤ D.congruenceSubgroup N)
    (le' : Γ' ≤ D'.congruenceSubgroup N) :
    (Γ.prod Γ').map prodAut ≤ (D.prod D').congruenceSubgroup N := by
  rintro _ ⟨⟨γ, γ'⟩, ⟨hγ, hγ'⟩, rfl⟩
  exact map_directSum_eq_one (le hγ) (le' hγ') Int.cast_zero

/-- Let the integer matrix `A` be congruent to `1` modulo three. If the image of `B` commutes with
that of `A`, then `B = 0`: the determinant of `A` is not zero, and the Lie algebra has no centre. -/
theorem eq_zero_of_lie_mulVec_eq_zero {A : Matrix (Fin n) (Fin n) ℤ} {B : Matrix (Fin n) (Fin n') ℤ}
    (one : A.map ((↑) : ℤ → ZMod 3) = 1) (zero : ∀ x x', ⁅B *ᵥ x', A *ᵥ x⁆ = 0) : B = 0 := by
  have det : A.det ≠ 0 := fun eq ↦ by simpa [one, eq] using Int.cast_det (R := ZMod 3) A
  have regular := isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero det).left
  refine ext_iff_mulVec.2 fun x' ↦ D.isKilling.ad_injective ℤ (regular.right ?_)
  simpa [ext_iff_mulVec, ← mulVec_mulVec] using (zero · x')

/-- An automorphism of a product that is congruent to `1` modulo three is the block sum of
automorphisms of the factors. -/
theorem congruenceSubgroup_three_le_range_prodAut :
    (D.prod D').congruenceSubgroup 3 ≤ prodAut.range := by
  -- Write `g` in blocks. The images of the two factors commute, so the blocks `B` and `C` vanish.
  rintro ⟨g, aut⟩ (one : g.1.map ((↑) : ℤ → ZMod 3) = 1)
  obtain ⟨A, B, C, E, blocks⟩ :
      ∃ A B C E, g.1 = reindex finSumFinEquiv finSumFinEquiv (fromBlocks A B C E) :=
    ⟨_, _, _, _, (Equiv.symm_apply_eq _).1 (fromBlocks_toBlocks _).symm⟩
  have reduces : (fromBlocks A B C E).map ((↑) : ℤ → ZMod 3) = 1 := by
    simpa [blocks, ← submatrix_map] using congr(($one).submatrix finSumFinEquiv finSumFinEquiv)
  rw [fromBlocks_map, ← fromBlocks_one, fromBlocks_inj] at reduces
  obtain ⟨A_one, -, -, E_one⟩ := reduces
  have commute (x x') : ⁅B *ᵥ x', A *ᵥ x⁆ = 0 ∧ ⁅E *ᵥ x', C *ᵥ x⁆ = 0 := by
    have hom := aut.1.mulVec_lie (Fin.append 0 x') (Fin.append x 0)
    simpa [blocks, reindex_fromBlocks_mulVec_append, LieLattice.append_lie_append,
      Fin.append_inj, eq_comm, -reindex_apply] using hom
  obtain rfl : B = 0 := eq_zero_of_lie_mulVec_eq_zero A_one fun x x' ↦ (commute x x').1
  obtain rfl : C = 0 :=
    eq_zero_of_lie_mulVec_eq_zero E_one fun x' x ↦ lie_eq_zero_comm.1 (commute x x').2
  obtain ⟨⟨γ, rfl⟩, γ', rfl⟩ : IsUnit A ∧ IsUnit E := by simpa [blocks] using g.isUnit
  obtain rfl : g = GeneralLinearGroup.directSum (γ, γ') := Units.ext blocks
  obtain ⟨hγ, hγ'⟩ := directSum_mem_aut.1 aut
  exact ⟨(⟨γ, hγ⟩, ⟨γ', hγ'⟩), rfl⟩

/-- If `Γ` and `Γ'` have finite indices `a` and `a'`, then `Γ × Γ'` has finite index at most
`a a' 3 ^ ((n + n') ^ 2)` in the automorphism group of the product. The last factor is the number of
square matrices of size `n + n'` modulo three. -/
theorem index_map_prodAut_mem_Icc [Γ.FiniteIndex] [Γ'.FiniteIndex] :
    ((Γ.prod Γ').map prodAut).index ∈ Set.Icc 1 (Γ.index * Γ'.index * 3 ^ (n + n') ^ 2) := by
  -- Pass through the block diagonal automorphisms, which contain those of level three.
  have inner : (Γ.prod Γ').index ∈ Set.Icc 1 (Γ.index * Γ'.index) := by
    rw [Subgroup.index_prod]
    exact ⟨mul_pos Γ.index_pos Γ'.index_pos, le_rfl⟩
  exact Subgroup.index_map_mem_Icc inner <| Subgroup.index_mem_Icc_of_le
    congruenceSubgroup_three_le_range_prodAut
    ⟨Subgroup.index_pos, index_congruenceSubgroup_le_pow three_pos⟩

/-- If `f` and `f'` are holomorphic on two domains and are `O((1 + ‖y‖) ^ a)` and
`O((1 + ‖y'‖) ^ b)`, then `f(y) f'(y')` is holomorphic on the product and is
`O((1 + ‖(y, y')‖) ^ (a + b))`. -/
theorem mul_mem_growthLE_prod {a b : ℕ} {f : (Fin n → ℝ) → ℂ} {f' : (Fin n' → ℝ) → ℂ}
    (hf : f ∈ D.growthLE a) (hf' : f' ∈ D'.growthLE b) :
    (fun p => f (p ∘ Fin.castAdd n') * f' (p ∘ Fin.natAdd n)) ∈ (D.prod D').growthLE (a + b) := by
  simpa only [Function.comp_def, map_submatrix_one_mulVec] using! SetLike.mul_mem_graded
    (isMorphism_fst.comp_mem_growthLE hf) (isMorphism_snd.comp_mem_growthLE hf')

/-! ### The Segre product -/

/-- The product of two maps to projective space, followed by the Segre embedding: a pair of points
`(y, y')` goes to the vector of all products `Φ y i * Ψ y' j`. -/
def segreMap {κ κ' : Type} (Φ : (Fin n → ℝ) → κ → ℂ) (Ψ : (Fin n' → ℝ) → κ' → ℂ)
    (p : Fin (n + n') → ℝ) : κ × κ' → ℂ :=
  segreProduct (Φ (p ∘ Fin.castAdd n')) (Ψ (p ∘ Fin.natAdd n))

@[simp] theorem segreMap_append {κ κ' : Type} {Φ : (Fin n → ℝ) → κ → ℂ}
    {Ψ : (Fin n' → ℝ) → κ' → ℂ} : segreMap Φ Ψ (Fin.append y y') = segreProduct (Φ y) (Ψ y') := by
  simp [segreMap, Function.comp_def]

section

open Filter Topology

variable {κ κ' : Type} {θ : (Fin n → ℝ) → κ → ℂ} {θ' : (Fin n' → ℝ) → κ' → ℂ}

/-- The entries of a Segre product of holomorphic maps are holomorphic. -/
theorem isHolomorphic_segreMap (h : ∀ i, D.IsHolomorphic (θ · i))
    (h' : ∀ j, D'.IsHolomorphic (θ' · j)) (l) : (D.prod D').IsHolomorphic (segreMap θ θ' · l) :=
  ⟨fun hβ => ((h l.1).analyticOnNhd_comp hβ.fst).mul ((h' l.2).analyticOnNhd_comp hβ.snd)⟩

/-- The cone over a product of two sets consists of the multiples of the Segre products of points of
the two cones. -/
theorem coneOver_segreMap {S S'} : coneOver (segreMap θ θ') (Set.image2 Fin.append S S') =
    {z | ∃ a ∈ coneOver θ S, ∃ b ∈ coneOver θ' S', Proportional (segreProduct a b) z} := by
  ext z
  constructor
  · rintro ⟨_, ⟨y, hy, y', hy', rfl⟩, above⟩
    exact ⟨_, ⟨y, hy, .rfl⟩, _, ⟨y', hy', .rfl⟩, by simpa using above⟩
  · rintro ⟨a, ⟨y, hy, ha⟩, b, ⟨y', hy', hb⟩, above⟩
    exact ⟨_, ⟨y, hy, y', hy', rfl⟩, by simpa using (ha.segreProduct hb).trans above⟩

/-- A map to projective space is semiproper at `x` if a compact set contains a preimage of each
point of the image near `x` (`IsSemiproperAt`). A Segre product is semiproper at the matrix `x` if
its factors are semiproper at a column and at a row of `x`. -/
theorem isSemiproperAt_segreMap {x : κ × κ' → ℂ} {i j}
    (h : IsSemiproperAt θ D.domain (x ∘ (·, j))) (h' : IsSemiproperAt θ' D'.domain (x ∘ (i, ·))) :
    IsSemiproperAt (segreMap θ θ') (D.prod D').domain x where
  point_ne_zero zero := h.point_ne_zero (by simp [zero])
  exists_isCompact := by
    -- Take the product of the two compact sets.
    obtain ⟨K, subset, compact, near⟩ := h.exists_isCompact
    obtain ⟨K', subset', compact', near'⟩ := h'.exists_isCompact
    refine ⟨Set.image2 Fin.append K K', (Set.image2_subset subset subset').trans domain_prod.ge,
      Set.image_prod _ ▸ (compact.prod compact').image (by fun_prop), ?_⟩
    -- Let `v` be near `x` and a multiple of `θ y ⊗ θ' y'`. Its column and its row are multiples of
    -- the factors, so these lie over `K` and `K'`.
    filter_upwards [(Pi.continuous_precomp (·, j)).continuousAt.eventually near,
      (Pi.continuous_precomp (i, ·)).continuousAt.eventually near'] with v in_K in_K' p hp line
    obtain ⟨hy, hy'⟩ := mem_domain_prod.1 hp
    obtain ⟨column, row⟩ := column_and_row_mem_span line
    exact coneOver_segreMap.ge ⟨_, in_K _ hy (column j), _, in_K' _ hy' (row i), .rfl⟩

/-- Let the monomials with the index sets `T ∈ 𝓑` and `T' ∈ 𝓑'` cut out the boundaries of the two
images (`IsBoundary`). Then the monomials with the index sets `T × T'` cut out the boundary of the
image of the product. -/
theorem isBoundary_segreMap {𝓑 𝓑'} (h : IsBoundary θ D.domain 𝓑)
    (h' : IsBoundary θ' D'.domain 𝓑') :
    IsBoundary (segreMap θ θ') (D.prod D').domain (Set.image2 (· ×ˢ ·) 𝓑 𝓑') where
  isOffZeroLocus _ hp := (h.isOffZeroLocus _ (mem_domain_prod.1 hp).1).segreProduct
    (h'.isOffZeroLocus _ (mem_domain_prod.1 hp).2)
  isSemiproperAt _ off :=
    have ⟨_, _, column, row⟩ := off.exists_column_and_row h.nonempty h'.nonempty
    isSemiproperAt_segreMap (h.isSemiproperAt _ column) (h'.isSemiproperAt _ row)

end

/-- **The product of two models.** If `P` and `P'` embed `Γ \ X` and `Γ' \ X'` in projective space,
then the products of their coordinates embed the quotient of `X × X'` by `Γ × Γ'` (the Segre
embedding). -/
@[reducible] def Model.prod (P : D.Model) (P' : D'.Model) : (D.prod D').Model where
  κ := P.κ × P'.κ
  θ := segreMap P.θ P'.θ
  Γ := (P.Γ.prod P'.Γ).map prodAut
  le_congruenceSubgroup :=
    map_prodAut_le_congruenceSubgroup P.le_congruenceSubgroup P'.le_congruenceSubgroup
  finiteIndex := ⟨Nat.ne_of_gt index_map_prodAut_mem_Icc.1⟩
  exists_mem_growthLE :=
    have ⟨_, growth⟩ := P.exists_mem_growthLE
    have ⟨_, growth'⟩ := P'.exists_mem_growthLE
    ⟨_, fun i => mul_mem_growthLE_prod (growth i.1) (growth' i.2)⟩
  proportional_iff p hp q hq := by
    obtain ⟨x, hx, x', hx', rfl⟩ := domain_prod.subset hp
    obtain ⟨y, hy, y', hy', rfl⟩ := domain_prod.subset hq
    simp [proportional_segreProduct_iff (P.ne_zero x hx) (P'.ne_zero x' hx'),
      P.proportional_iff x hx y hy, P'.proportional_iff x' hx' y' hy', Subgroup.mem_prod,
      prodAut_smul_append, Fin.append_inj, and_and_and_comm (a := _ ∈ P.Γ) (b := _ ∈ P'.Γ),
      -Subtype.exists]
  isLocalEmbedding.isHolomorphic := isHolomorphic_segreMap P.isHolomorphic P'.isHolomorphic
  isLocalEmbedding.ne_zero p hp :=
    segreProduct_ne_zero.2 ((mem_domain_prod.1 hp).imp (P.ne_zero _) (P'.ne_zero _))
  isLocalEmbedding.immersion {_ _ _ β s w v}
      (hβ : (D.prod D').IsHolomorphicMap β s) hw radial := by
    -- The Segre map is an immersion, so both projections of `β` are stationary.
    obtain ⟨left, right⟩ := fderiv_mem_span_of_segreProduct
      (hβ.fst.analyticOnNhd_pi P.isLocalEmbedding.isHolomorphic w hw).differentiableAt
      (hβ.snd.analyticOnNhd_pi P'.isLocalEmbedding.isHolomorphic w hw).differentiableAt
      (P.ne_zero _ (hβ.fst.mapsTo hw)) (P'.ne_zero _ (hβ.snd.mapsTo hw)) radial
    have part {m} (e : Fin m → Fin (n + n')) : fderiv ℝ β w v ∘ e = fderiv ℝ (β · ∘ e) w v :=
      ((LinearMap.funLeft ℝ ℝ e).fderiv_comp_apply (hβ.analyticOnNhd w hw) v).symm
    exact funext <| Fin.addCases
      (congrFun ((part _).trans (P.isLocalEmbedding.immersion hβ.fst hw left)))
      (congrFun ((part _).trans (P'.isLocalEmbedding.immersion hβ.snd hw right)))
  exists_isSemiproperAt_off_hypersurface := by
    -- Multiply the polynomials that serve for the column and the row through a nonzero entry.
    rintro x ⟨p, hp, above⟩
    obtain ⟨hy, hy'⟩ := mem_domain_prod.1 hp
    obtain ⟨⟨i, j⟩, ne : x (i, j) ≠ 0⟩ :=
      Function.ne_iff.1 (above.ne_zero (segreProduct_ne_zero.2 ⟨P.ne_zero _ hy, P'.ne_zero _ hy'⟩))
    obtain ⟨F, F_ne, proper⟩ := P.exists_isSemiproperAt_off_hypersurface _
      ⟨_, hy, (above.column_and_row_of_segreProduct ne).1⟩
    obtain ⟨F', F'_ne, proper'⟩ := P'.exists_isSemiproperAt_off_hypersurface _
      ⟨_, hy', (above.column_and_row_of_segreProduct ne).2⟩
    refine ⟨rename (·, j) F * rename (i, ·) F', by simp [eval_rename, *], fun v off => ?_⟩
    simp only [map_mul, eval_rename, mul_ne_zero_iff] at off
    exact isSemiproperAt_segreMap (proper _ off.1) (proper' _ off.2)

end HermitianDatum
