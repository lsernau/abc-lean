import Lib.Lie.Padic.Group

/-!
# Two `l`-adic actions of one group on a Lie algebra

This file gives a criterion for two actions of a group on an `l`-adic Lie algebra to be conjugate.
Let a topological group `Γ` act continuously by automorphisms in two ways `ρ₁`, `ρ₂` on a semisimple
Lie algebra `𝔤` over `ℚ_l` with integer structure constants, and let `H` be a compact open subgroup.

Let the logarithms of `ρ₂ H` span `ad 𝔤`, and near `1` let `ρ₁ γ = 1` imply `ρ₂ γ = 1`. Then an
automorphism of `𝔤` conjugates `ρ₁` to `ρ₂` on all of `Γ`
(`LieLattice.exists_mem_autGroup_semiconj`). This is a form of the theorem that a continuous
homomorphism of `l`-adic Lie groups has a differential: the Lie algebra of the group of
pairs `(ρ₁ h, ρ₂ h)`, `h ∈ H`, is the graph of the automorphism.
`Lib.Hermitian.Adele.Correspondence` uses the result.

Reference: Serre, Lie Algebras and Lie Groups, 1965, Part II; Lazard, Groupes analytiques p-adiques,
1965.
-/

open Matrix NormedSpace Padic Filter Function Module Topology
open scoped Matrix.Norms.Elementwise

variable {n l : ℕ} [Fact l.Prime] {L : LieLattice n} {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] {H : Subgroup Γ}

/-- **Two actions with nested kernels are conjugate.** Let `𝔤 ⊗ ℚ_l` have a nondegenerate Killing
form, and let `Γ` act on it continuously by automorphisms in two ways `ρ₁`, `ρ₂`. Let the Lie
algebra of `ρ₂ H` be all of `𝔤 ⊗ ℚ_l`, for a compact open subgroup `H`, and let each `γ` near `1`
that is trivial in the first action be trivial in the second. Then an automorphism `u` of `𝔤 ⊗ ℚ_l`
satisfies `u (ρ₁ γ) = (ρ₂ γ) u` for all `γ ∈ Γ`. -/
theorem LieLattice.exists_mem_autGroup_semiconj (hL : L.IsKilling) {ρ₁ ρ₂ : Γ →* GL (Fin n) ℚ_[l]}
    (continuous₁ : Continuous fun γ ↦ (ρ₁ γ).1) (continuous₂ : Continuous fun γ ↦ (ρ₂ γ).1)
    (aut₁ : ∀ γ, ρ₁ γ ∈ L.autGroup _) (aut₂ : ∀ γ, ρ₂ γ ∈ L.autGroup _)
    (compact : IsCompact (H : Set Γ)) (isOpen : IsOpen (H : Set Γ))
    (dense : ∀ y, y ∈ (H.map ρ₂).padicLie (L.ad _))
    (graph : ∀ᶠ γ in 𝓝 1, ρ₁ γ = 1 → ρ₂ γ = 1) :
    ∃ u ∈ L.autGroup ℚ_[l], ∀ γ, u * ρ₁ γ = ρ₂ γ * u := by
  -- Let `𝔪 ⊆ 𝔤 × 𝔤` be the Lie algebra of the pairs `(ρ₁ h, ρ₂ h)`. It meets `0 × 𝔤` in `0`.
  let ρ := MulEquiv.prodUnits.symm.toMonoidHom.comp (ρ₁.prod ρ₂)
  let ad₂ := (L.ad ℚ_[l]).prodMap (L.ad ℚ_[l])
  let 𝔪 := (H.map ρ).padicLie ad₂
  have injective : Injective (LinearMap.fst .. ∘ₗ 𝔪.subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨(x, y), mem⟩ zero ↦ ?_
    obtain rfl : x = 0 := zero
    -- The exponential of a multiple of `(0, ad y)` is some `ρ h`, as `ρ H` is closed. So
    -- `ρ₁ h = 1`.
    obtain ⟨t, ne, small, limit⟩ := exists_exp_smul_mem_closure mem
    rw [Subgroup.coe_map, Set.image_image] at limit
    obtain ⟨h, hh, eq : ((ρ₁ h).1, (ρ₂ h).1) = exp (t • ad₂ (0, y))⟩ :=
      (compact.image (continuous₁.prodMk continuous₂)).isClosed.closure_subset limit
    have first : (ρ₁ h).1 = exp (t • L.ad _ 0) := congr($eq.1).trans <|
      map_exp_of_mem_ball (RingHom.fst ..) continuous_fst _ (mem_eball_expSeries small)
    have second : HasPadicLog l (ρ₂ h).1 (t • L.ad _ y) := (eq ▸ hasPadicLog_exp small).snd_nhds
    -- A power of `h` is near `1`, so `ρ₂ h` has finite order, and its logarithm is zero.
    obtain ⟨m, pos, imp : ρ₁ (h ^ m) = 1 → ρ₂ (h ^ m) = 1⟩ := compact.exists_pos_pow_mem hh graph
    have log : HasPadicLog l (ρ₂ (h ^ m)).1 (m • t • L.ad _ y) := by simpa using second.pow m
    rw [imp (Units.ext (by simp [first]))] at log
    have ad_eq : L.ad ℚ_[l] y = L.ad ℚ_[l] 0 := by
      simpa [ne, pos.ne', -nsmul_eq_mul] using log.unique .one
    simpa using hL.ad_injective _ ad_eq
  -- It projects onto the second factor, as each element of `H` has a logarithm in the first.
  have surjective : Surjective (LinearMap.snd .. ∘ₗ 𝔪.subtype) := fun y ↦ by
    suffices y ∈ 𝔪.map (.snd ..) by simpa
    refine Submodule.span_le.2 ?_ (dense y)
    rintro y ⟨_, ⟨h, hh, rfl⟩, hB : HasPadicLog l (ρ₂ h).1 (L.ad _ y)⟩
    obtain ⟨x, hA : HasPadicLog l (ρ₁ h).1 (L.ad _ x)⟩ :=
      hL.exists_hasPadicLog_ad (aut₁ h) (compact.exists_hasPadicLog hh continuous₁)
    exact ⟨(x, y), Subgroup.mem_padicLie ⟨h, hh, rfl⟩ (hA.prodMk_nhds hB), rfl⟩
  -- So `𝔪` has the dimension of `𝔤`, both projections are bijective, and `𝔪` is the graph of an
  -- invertible matrix `u`.
  have rank : finrank ℚ_[l] 𝔪 = finrank ℚ_[l] (Fin n → ℚ_[l]) :=
    (LinearMap.finrank_le_finrank_of_injective injective).antisymm
      (LinearMap.finrank_le_finrank_of_surjective surjective)
  have iff {f} := LinearMap.injective_iff_surjective_of_finrank_eq_finrank rank (f := f)
  obtain ⟨e, eq⟩ := 𝔪.exists_equiv_eq_graph ⟨injective, iff.1 injective⟩
    ⟨iff.2 surjective, surjective⟩
  obtain ⟨u, u_eq⟩ : ∃ u : GL (Fin n) ℚ_[l], u.1.mulVecLin = e :=
    ⟨GeneralLinearGroup.toLin.symm (.ofLinearEquiv e), toLin'_toMatrix' _⟩
  have mem {x y} : (x, y) ∈ 𝔪 ↔ y = u.1 *ᵥ x := by simp [eq, ← u_eq]
  -- The group preserves `𝔪`, so `u` intertwines the actions.
  have conj (γ) : u * ρ₁ γ = ρ₂ γ * u := Units.ext <| ext_iff_mulVec.2 fun x ↦ by
    -- Conjugation by `γ` takes a power of each `h ∈ H` into `H`, as `H` is compact and open.
    have normal ⦃h⦄ (hh : h ∈ H) : ∃ m > 0, ρ γ * ρ h ^ m * (ρ γ)⁻¹ ∈ H.map ρ := by
      obtain ⟨m, pos, inside⟩ := compact.exists_conj_pow_mem hh isOpen γ⁻¹
      exact ⟨m, pos, _, inside, by simp⟩
    let T := (ρ₁ γ).1.mulVecLin.prodMap (ρ₂ γ).1.mulVecLin
    have ad_conj (a) : ad₂ (T a) = ρ γ * ad₂ a * (ρ γ)⁻¹.1 :=
      Prod.ext ((aut₁ γ).ad_mulVec_eq_conj _ (ρ₁ γ).mul_inv)
        ((aut₂ γ).ad_mulVec_eq_conj _ (ρ₂ γ).mul_inv)
    have moved : T (x, u.1 *ᵥ x) ∈ 𝔪 :=
      (H.map ρ).map_mem_padicLie T ad_conj (Set.forall_mem_image.2 normal) (mem.2 rfl)
    simpa [T] using (mem.1 moved).symm
  -- The pairs `(A, B)` with `u A = B u` form a closed subalgebra `S`. It contains the `ρ h`, hence
  -- their logarithms. So `u` is an automorphism.
  let S : Subalgebra ℚ_[l] (_ × _) :=
    { carrier := {A | SemiconjBy u.1 A.1 A.2}
      mul_mem' := .mul_right
      add_mem' := .add_right
      algebraMap_mem' c := (Algebra.commutes c u.1).symm }
  have le : 𝔪 ≤ S.toSubmodule.comap ad₂ := Submodule.span_le.2 fun A ⟨_, ⟨h, _, rfl⟩, hA⟩ ↦
    hA.mem_subalgebra (S := S) S.toSubmodule.isClosed_of_finiteDimensional
      (Units.ext_iff.1 (conj h))
  have hom (x) : u.1 * L.ad ℚ_[l] x = L.ad ℚ_[l] (u.1 *ᵥ x) * u.1 := le (mem.2 rfl)
  exact ⟨u, hom, conj⟩
