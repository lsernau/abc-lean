import Lib.Chevalley.Hodge.Displacement
import Lib.Chevalley.Hodge.Faithful
import Lib.Padic.Display.Basic

/-!
# Contraction by the Hodge cocharacter

Let `𝔤 = 𝔤₋₁ + 𝔤₀ + 𝔤₁` be a minuscule Chevalley lattice, `M` its Levi subgroup, `p` a large prime
(`IsLargeCharacteristic`) and `s = μ(p)⁻¹`. Conjugation by `s` contracts the translations `exp z`,
`z ∈ 𝔤₋₁ ⊗ ℚ_p`, and fixes `M`. So an automorphism whose conjugates by the powers of `s` are
integral is `exp(z) m`, and its conjugates converge to `m` (`exists_eq_translation_mul`). The file
also has the compactness of `G(ℤ_p)`, limits of powers in compact groups and the Iwasawa
decomposition. Read by `Frobenius.Differential`, `Frobenius.Rigidity` and
`Crystalline.Correspondence`.

Reference: Baumgartner, Willis, Contraction groups and scales of automorphisms of totally
disconnected locally compact groups, 2004, §3.
-/

open Matrix LieLattice ChevalleyLattice Filter Topology GeneralLinearGroup PadicInt

noncomputable section

variable {n d p : ℕ} [Fact p.Prime]

local notation "𝐊" => Subring.generalLinear (Fin n) (PadicInt.subring p)
local notation "ι" => algebraMap ℤ_[p] ℚ_[p]

/-- The group `GL_n(ℤ_p)` is open in `GL_n(ℚ_p)`. -/
theorem PadicInt.isOpen_generalLinear : IsOpen {g | g ∈ 𝐊} :=
  have : IsOpen (PadicInt.subring p : Set ℚ_[p]) := by
    simpa using PadicInt.isOpenEmbedding_coe.isOpen_range
  (this.matrix.preimage Units.continuous_val).inter (this.matrix.preimage Units.continuous_coe_inv)

section Group

open Pointwise

variable {G : Type} [Group G] {S : Set G} {K Γ : Subgroup G} {a γ γ' δ σ : G}

/-- If `σ` and `δ` commute and their product lies in `K`, then `δ⁻¹ ^ N` and `σ ^ N` conjugate the
same elements into `K`. -/
theorem Commute.conj_pow_mem_iff (commute : Commute σ δ) (unit : δ * σ ∈ K) (N : ℕ) :
    (δ ^ N)⁻¹ * γ * δ ^ N ∈ K ↔ σ ^ N * γ * (σ ^ N)⁻¹ ∈ K := by
  rw [← mul_mem_cancel_left (pow_mem unit N), ← mul_mem_cancel_right (inv_mem (pow_mem unit N))]
  simp [← commute.eq, commute.mul_pow, mul_assoc]

theorem MulAction.mem_stabilizer_iff_mapsTo :
    γ ∈ stabilizer G S ↔ S.MapsTo (γ * ·) S ∧ S.MapsTo (γ⁻¹ * ·) S := by
  rw [mem_stabilizer_iff, subset_antisymm_iff, Set.subset_smul_set_iff]
  simp only [Set.smul_set_subset_iff, Set.MapsTo, smul_eq_mul]

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The stabiliser of a closed set under left multiplication is closed. -/
theorem IsClosed.stabilizer (closed : IsClosed S) :
    IsClosed (MulAction.stabilizer G S : Set G) := by
  have keeps : IsClosed {γ | S.MapsTo (γ * ·) S} :=
    closed.setOfPred_mapsTo fun x _ ↦ continuous_mul_const x
  convert keeps.inter keeps.inv
  exact Set.ext fun _ ↦ MulAction.mem_stabilizer_iff_mapsTo

variable (compact : IsCompact (K : Set G))
include compact

/-- In a compact group the powers of `a` come near each `a ^ j`. -/
theorem IsCompact.exists_tendsto_pow (ha : a ∈ K) (j : ℤ) :
    ∃ 𝒰 : Ultrafilter ℕ, 𝒰.1 ≤ atTop ∧ Tendsto (a ^ ·) 𝒰.1 (𝓝 (a ^ j)) :=
  have := isCompact_iff_compactSpace.1 compact
  (mapClusterPt_iff_ultrafilter.1 (mapClusterPt_self_zpow_atTop_pow (⟨a, ha⟩ : K) j)).imp
    fun _ ↦ .imp_right (continuous_subtype_val.tendsto _).comp

/-- Let `γ` and `γ'` map the closed set `S` to itself, and let their product lie in a compact group.
Then `γ` maps `S` onto itself, as the inverse of the product is a limit of its powers. -/
theorem IsCompact.mem_stabilizer (closed : IsClosed S) (mem : γ * γ' ∈ K)
    (maps : S.MapsTo (γ * ·) S)
    (maps' : S.MapsTo (γ' * ·) S) : γ ∈ MulAction.stabilizer G S := by
  obtain ⟨𝒰, -, near⟩ := compact.exists_tendsto_pow mem (-1)
  refine MulAction.mem_stabilizer_iff_mapsTo.2 ⟨maps, fun x hx ↦ ?_⟩
  have powers (N : ℕ) : γ' * ((γ * γ') ^ N * x) ∈ S := by
    simpa [Function.comp_def, ← mul_assoc] using maps' ((maps.comp maps').iterate N hx)
  simpa [mul_assoc] using closed.mem_of_tendsto ((near.mul_const x).const_mul γ')
    (.of_forall powers)

/-- Let `σ` commute with a member `δ` of the closed subgroup `Γ`, and let `δ σ` lie in a compact
group. Then a limit of conjugates of members `g N` of `Γ` by `σ ^ N` lies in `Γ`. -/
theorem IsCompact.mem_of_tendsto_conj (closed : IsClosed (Γ : Set G)) (hδ : δ ∈ Γ)
    (commute : Commute σ δ) (unit : δ * σ ∈ K) {g : ℕ → G} (mem : ∀ᶠ N in atTop, g N ∈ Γ)
    (tendsto : Tendsto (fun N : ℕ ↦ σ ^ N * g N * (σ ^ N)⁻¹) atTop (𝓝 γ)) : γ ∈ Γ := by
  -- Conjugate by the powers of `δ⁻¹` instead. The powers of `δ σ` come near `1`.
  obtain ⟨𝒰, le, near⟩ := compact.exists_tendsto_pow unit 0
  have conj (N) (hN : g N ∈ Γ) : ((δ * σ) ^ N)⁻¹ * (σ ^ N * g N * (σ ^ N)⁻¹) * (δ * σ) ^ N ∈ Γ := by
    simpa [← commute.eq, commute.mul_pow, mul_assoc] using
      mul_mem (mul_mem (inv_mem (pow_mem hδ N)) hN) (pow_mem hδ N)
  simpa using closed.mem_of_tendsto ((near.inv.mul (tendsto.mono_left le)).mul near)
    ((mem.mono conj).filter_mono le)

end Group

namespace MinusculeChevalleyLattice

variable {H : MinusculeChevalleyLattice n d} (good : H.IsLargeCharacteristic ℤ_[p])

local notation "s" => stepDown H p
local notation "𝒢" => padicIntegralGroup p H

/-- Over `ℚ_p`, the translation `exp (ad z)` depends continuously on the tangent vector `z`. -/
theorem continuous_translation : Continuous (H.translation (A := ℚ_[p])) := by
  have val : Continuous fun z ↦ (H.translation (A := ℚ_[p]) z).1 := by
    simp only [translation, Polynomial.aeval_truncatedExp, val_expAdUnit
      H.isLargeCharacteristic_of_charZero.isUnit_factorial_two_mul ad_tangentVector_pow]
    have := (H.tangentVector (A := ℚ_[p])).continuous_of_finiteDimensional
    fun_prop
  exact Units.continuous_iff.2
    ⟨val, by simpa only [← translation_neg] using val.comp' continuous_neg⟩

/-- Conjugation by `s = μ(p)⁻¹` multiplies tangent vectors by `p`. -/
theorem stepDown_conj_translation (j : ℤ) (z : Fin d → ℚ_[p]) :
    s ^ j * H.translation z * (s ^ j)⁻¹ = H.translation ((p : ℚ_[p]) ^ j • z) := by
  rw [stepDown, cocharacterAtPrime, cocharacter_neg, _root_.inv_zpow, inv_inv, mul_assoc,
    inv_mul_eq_iff_eq_mul, ← map_zpow, ← cocharacter_mul_translation_smul]
  simp

/-- It also fixes the Levi subgroup. -/
theorem stepDown_conj_translation_mul {m} (levi : m ∈ H.levi ℚ_[p] H.μ) (z : Fin d → ℚ_[p])
    (N : ℕ) :
    s ^ N * (H.translation z * m) * (s ^ N)⁻¹ = H.translation ((p : ℚ_[p]) ^ N • z) * m := by
  simp [← zpow_natCast, ← stepDown_conj_translation, mul_assoc,
    ((commute_stepDown levi).zpow_left N).inv_left.eq]

theorem commute_of_mul_stepDown_mem {b} (hb : b * s ∈ H.levi ℚ_[p] H.μ) : Commute s b :=
  mul_right_cancel ((mul_assoc ..).trans (commute_stepDown hb))

/-- If `b s` lies in `M(ℤ_p)`, then `s b` is integral, as `b` commutes with `s`. -/
theorem stepDown_mul_mem {b} (hb : b * s ∈ H.padicIntegralLevi p) : s * b ∈ 𝒢 :=
  (commute_of_mul_stepDown_mem hb.2).eq ▸ hb.1

include good

/-- The group `G(ℤ_p)` is compact. -/
theorem isCompact_padicIntegralGroup :
    IsCompact (H.padicIntegralGroup p : Set (GL (Fin n) ℚ_[p])) := by
  -- Whether an automorphism keeps the class of `μ` is read modulo `p`, so it is a closed condition.
  let 𝔪 := IsLocalRing.maximalIdeal ℤ_[p]
  have : DiscreteTopology (ℤ_[p] ⧸ 𝔪) :=
    QuotientAddGroup.discreteTopology (IsLocalRing.isOpen_maximalIdeal _)
  let π := GeneralLinearGroup.map (n := Fin n) (Ideal.Quotient.mk 𝔪)
  have reduction : (H.conjClassStabilizer ℤ_[p] : Set _) =
      (H.autGroup ℤ_[p] : Set _) ∩ π ⁻¹' H.conjClassStabilizer (ℤ_[p] ⧸ 𝔪) :=
    Set.ext fun g ↦ ⟨fun hg ↦ ⟨hg.1, (good.map_mem_classStabilizer_iff _ hg.1).2 hg⟩,
      fun ⟨aut, hg⟩ ↦ (good.map_mem_classStabilizer_iff _ aut).1 hg⟩
  have closed : IsClosed (H.conjClassStabilizer ℤ_[p] : Set (GL (Fin n) ℤ_[p])) :=
    reduction ▸ (H.isClosed_autGroup _).inter
      ((isClosed_discrete _).preimage continuous_quot_mk.generalLinearGroup_map)
  -- The group is the image of this closed subset of the compact group `GL_n(ℤ_p)`.
  have : CompactSpace (Matrix (Fin n) (Fin n) ℤ_[p]) := Pi.compactSpace
  exact closed.isCompact.image continuous_subtype_val.generalLinearGroup_map

/-- For large `p` the translation `exp z` is integral if and only if `z` is. -/
theorem translation_mem_iff {z : Fin d → ℚ_[p]} : H.translation z ∈ 𝒢 ↔ ∃ y, ι ∘ y = z := by
  constructor
  · rintro ⟨u, -, eq⟩
    use H.translationPart u
    rw [← translationPart_map, eq, translationPart_translation (good.map ι)]
  · rintro ⟨y, rfl⟩
    exact ⟨_, translation_mem_classStabilizer, map_translation good ι⟩

/-- An integral translation fixes the lattice `s o` if and only if it is trivial modulo `p`. -/
theorem conj_translation_mem_iff {y : Fin d → ℤ_[p]} :
    s⁻¹ * H.translation (ι ∘ y) * s ∈ 𝒢 ↔ toZMod ∘ y = 0 := by
  simpa [QuotientGroup.eq, map_translation good, cocharacter_neg, mul_assoc, funext_iff,
    translation_mem_filtered_iff (good.map toZMod)] using!
    good.mk_eq_mk_mul_iff (g := 1) H.mem_minuscule (translation_mem_classStabilizer (Z := y))

/-- Let `p` be large. If the conjugates of `g` by the powers of `μ(p)⁻¹` are integral, then `g` is
an integral translation times a Levi element, to which the conjugates converge. -/
theorem exists_eq_translation_mul {g} (mem : ∀ N : ℕ, s ^ N * g * (s ^ N)⁻¹ ∈ 𝒢) :
    ∃ z, ∃ m ∈ H.padicIntegralLevi p, g = H.translation (ι ∘ z) * m ∧
      Tendsto (fun N : ℕ ↦ s ^ N * g * (s ^ N)⁻¹) atTop (𝓝 m) := by
  -- The element is integral and lies in the opposite parabolic subgroup, so it is `exp(z) m`.
  obtain ⟨g, lower : g ∈ H.parabolic ℤ_[p] (-H.μ), rfl⟩ := mem_parabolic_of_conj_mem mem
  obtain ⟨z, m, hm, rfl⟩ := exists_translation_mul_eq good lower
  have levi : m.rationalize ∈ H.levi ℚ_[p] H.μ := map_mem_gradedAut _ hm
  have integral : m.rationalize ∈ 𝒢 := ⟨m, gradedAut_le_classStabilizer hm, rfl⟩
  rw [map_mul, map_translation good]
  refine ⟨z, m.rationalize, ⟨integral, levi⟩, rfl, ?_⟩
  -- The conjugates are `exp(p^N z) m`, and `p^N z` tends to zero.
  simp only [stepDown_conj_translation_mul levi]
  have small : Tendsto (fun N : ℕ ↦ (p : ℚ_[p]) ^ N • ι ∘ z) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).zero_smul_const _
  have limit : Tendsto (fun N : ℕ ↦ H.translation ((p : ℚ_[p]) ^ N • ι ∘ z)) atTop (𝓝 1) :=
    (continuous_translation.tendsto' 0 1 (by simp)).comp small
  simpa using limit.mul_const m.rationalize

/-- **Iwasawa's decomposition**, for large `p`: each element of `G(ℚ_p)` is a translation times an
element of the Levi subgroup times an element of `G(ℤ_p)`. -/
theorem exists_translation_mul_mul_eq {g} (hg : g ∈ H.conjClassStabilizer ℚ_[p]) :
    ∃ z, ∃ m ∈ H.levi ℚ_[p] H.μ, ∃ k ∈ 𝒢, H.translation z * m * k = g := by
  -- Some member `q` of the opposite parabolic subgroup makes `g⁻¹ q` integral.
  have hO : H.IsLargeCharacteristic (NormedField.unitBall ℚ_[p]) := good
  obtain ⟨q, parabolic, ⟨inner, -⟩, integral : g⁻¹ * q ∈ 𝐊⟩ := hO.exists_mem_parabolic_mul_mem
    (Λ := ⊤) (hO.hasSelfDualLattice (inv_mem hg).1) (by simp) (-H.μ)
  obtain ⟨z, m, hm, eq : _ = q⟩ := exists_translation_mul_eq (good.map ι) parabolic
  exact ⟨z, m, hm, q⁻¹ * g, good.mem_padicIntegralGroup
    (mul_mem (identityComponent_le_classStabilizer (inv_mem inner)) hg) integral.2, by simp [eq]⟩

end MinusculeChevalleyLattice
