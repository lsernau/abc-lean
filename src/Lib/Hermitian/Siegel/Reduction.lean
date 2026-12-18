import Lib.Growth.Ackermann
import Lib.Group.IndexBound
import Lib.Hermitian.ArithmeticGroup.Representative
import Lib.Theta.Height.Canonical
import Lib.Abelian.Torus.Rosati
import Lib.Theta.Estimates.Size
import Lib.Theta.Transformation.EvenLevel
import Lib.Theta.NullCone.Basic
import Lib.Theta.SiegelSpace.Reduction
import Lib.Hermitian.Siegel.Pointed

/-!
# Reduction theory for the Siegel datum

This file compares reduced period matrices `τ` of genus `g = |ι|` with reduced points of the same
space, viewed as the hermitian domain of the Lie algebra `𝔰𝔭(ℤ)`. A positive form `Q` is *weakly
reduced* if `|Q(m, eᵢ)| ≤ C Q(m, m)` for all integer vectors `m` and basis vectors `eᵢ`.

There are two results. If the polarisation form of `τ` is weakly reduced, so is the Hodge form
`-B(x, θx)` on `𝔰𝔭`, where `B` is the Killing form and `θ` the Cartan involution at `τ`
(`periodPoint_mem_siegelSet_one`); this serves to count points on mixed domains. The subgroup of
`Sp(ℤ)` that fixes the theta constants of level `M` has an image of bounded index in the
automorphism group of `𝔰𝔭(ℤ)` and its domain (`index_map_thetaNullStabilizer`), because reduced
points in the orbit of the base point are bounded; this serves for the embedding by theta constants.

The bounds are effective. They are terms of a rapidly increasing sequence `σ` (`GrowthScale`): data
at most `σ s` give a bound `σ (s + c)` with `c` an absolute constant. The hypothesis `σ.Absorbs id`
is a growth condition on `σ`; it gives `σ s ^ σ s ≤ σ (s + 2)`.

Reference: Orr, Height bounds and the Siegel property, 2018, Theorem 1.2; for the converse, Bakker,
Grimm, Schnell and Tsimerman, 2021.
-/

open Matrix HermitianDatum

noncomputable section

namespace Siegel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M] {σ : GrowthScale} {s : ℕ}

/-- Reduced period matrices give points of a Siegel set for `𝔰𝔭(ℤ)`. Call a form `Q` weakly reduced
with constant `C` if `|Q(m, eᵢ)| ≤ C Q(m, m)` for all integer vectors `m` and all `i`;
`siegelSet 1 C` is the set of points whose Hodge form is so. If the genus is at most `σ s` and the
polarisation form of `τ` is weakly reduced with constant `σ s`, then the point of `τ` lies in
`siegelSet 1 (σ (s + 60))`. Here `σ` is an increasing sequence of bounds, which by `hσ` grows so
fast that `σ s ^ σ s ≤ σ (s + 2)`; the number `60` is not sharp. -/
theorem periodPoint_mem_siegelSet_one (hσ : σ.Absorbs id) (hι : Fintype.card ι ≤ σ s)
    {τ : SiegelSpace ι} (hτ : τ.polarizationForm.IsWeaklyReduced (σ s)) :
    periodPoint τ ∈ (datum ι).siegelSet 1 (σ (s + 60)) := by
  -- Let `h` be the squared Hodge norm of an integer vector `m`. The Hodge form takes `m` to `-B z`,
  -- where `z = θ m`. So it suffices to show that the coordinates of `z` are `O(h)`.
  set L := lieLattice ι
  set Q := τ.polarizationForm with hQ
  have size : L.SizeLE (σ.dim (s + 30)) :=
    (sizeLE_datum (hσ.le_dim_succ_of_le_size (by small))).toSizeLE
  have period := periodPoint_mem_periodPoints τ
  refine HermitianDatum.mem_siegelSet_one_iff.2 ⟨periodPoint_mem_domain τ, period.2, fun m i => ?_⟩
  let z := L.cartanInvolution (periodPoint τ) *ᵥ (↑) ∘ m
  set h := (↑) ∘ m ⬝ᵥ (datum ι).hodgeForm (periodPoint τ) *ᵥ (↑) ∘ m
  have nonneg : 0 ≤ h := period.2.posSemidef.dotProduct_mulVec_nonneg _
  -- The integer matrix `A` of `m` has squared Hilbert–Schmidt norm `O(h)` for the form `Q`.
  let A : Matrix _ _ ℝ := (toMatrix m).map (↑)
  have real : A = toMatrix ((↑) ∘ m) := toMatrix_map (Int.castRingHom ℝ) m
  have basis_le (k a b) : |toMatrix (ι := ι) (Pi.single k (1 : ℝ)) a b| ≤ σ (s + 30) :=
    (norm_toMatrix_apply_le (Pi.single k (1 : ℝ)) a b).trans
      (by simpa [Pi.norm_single] using σ.one_le _)
  have trace_le : (-toMatrix z * A).trace ≤ σ (s + 40) * h := by
    rw [trace_mul_comm, real]
    exact size.sizeIn.trace_map_mul_le period toMatrix_lie (by small) basis_le _
  -- Its adjoint is the matrix of `-z`. As `Q` is weakly reduced, the adjoint has entries `O(h)`.
  have adjoint : (-toMatrix z)ᵀ * Q = Q * A := by
    simp [hQ, transpose_toMatrix_mul, z, L, LieLattice.cartanInvolution_mul_self period, real]
  have reduced : Q.IsWeaklyReduced (σ (s + 30)) := hτ.mono (by small)
  let C : ℝ := σ (s + 34) * σ s * (σ (s + 40) * h)
  have entry_le : ∀ a b, |(-toMatrix z) a b| ≤ C :=
    reduced.abs_le_of_adjoint (hσ.le_dim_succ_of_le_size (by small)) hτ adjoint trace_le
  have z_le (k) : |z k| ≤ C := by
    obtain ⟨a, b, eq⟩ := exists_abs_ofMatrix (toMatrix z) k
    simpa [← eq] using entry_le a b
  calc _ = |(L.killing ℝ *ᵥ z) i| := by
        simp [z, L, datum, LieLattice.hodgeForm, neg_mulVec]
    _ ≤ Fintype.card (Fin (spDim ι)) * (σ (s + 33) * C) :=
        abs_dotProduct_le_card_mul (size.sizeIn.abs_killing_le i) z_le
    _ ≤ σ (s + 60) * h := by
        simp only [C, ← mul_assoc]
        gcongr
        small [size.dim_le]

/-! ### The index of the stabiliser of the theta nulls -/

/-- A bound for the entries of the complex structure of `τ` is a bound for the sup norm of its
period point. -/
theorem norm_periodPoint_le {τ : SiegelSpace ι} {t : ℝ} (le : ∀ a b, |τ.complexStructure a b| ≤ t)
    (nonneg : 0 ≤ t) : ‖periodPoint τ‖ ≤ t := by
  refine (pi_norm_le_iff_of_nonneg nonneg).2 fun i => ?_
  obtain ⟨a, b, eq⟩ := exists_abs_ofMatrix τ.complexStructure i
  have half : ‖periodPoint τ i‖ = 2⁻¹ * |τ.complexStructure a b| := by simp [periodPoint, eq]
  linarith [le a b]

/-- If the period point of `τ` is the image of the base point under an integral automorphism of the
Siegel datum, then `det (Im τ) ≤ 1`. -/
theorem det_imPart_le_one_of_act_base_eq {τ : SiegelSpace ι} {α : (datum ι).aut}
    (eq : α • (datum ι).base = periodPoint τ) : τ.imPart.det ≤ 1 := by
  -- Twice the base point is an integer vector. So the complex structure of `τ` is an integer
  -- matrix.
  obtain ⟨m, -, base_eq⟩ := exists_base_eq (ι := ι)
  let v := -(α.1.1 *ᵥ m)
  have point : (-2 : ℝ) • periodPoint τ = Int.castRingHom ℝ ∘ v := by
    simp [← eq, base_eq, v, aut_smul_def, mulVec_smul, ← intCast_comp_mulVec, funext_iff]
  have integral : τ.complexStructure = (toMatrix v).map (Int.castRingHom ℝ) := by
    simp [toMatrix_map, ← point, toMatrix_periodPoint, -Int.coe_castRingHom]
  -- One of its blocks is `(Im τ)⁻¹`. So `det (Im τ)` is the inverse of an integer.
  calc τ.imPart.det = τ.complexStructure.toBlocks₁₂.det⁻¹ := by
        simp [τ.complexStructure_eq_fromBlocks rfl rfl]
    _ = ((toMatrix v).toBlocks₁₂.det : ℝ)⁻¹ := by
        rw [integral, Int.cast_det]
        rfl
    _ ≤ 1 := inv_le_one_iff₀.2 (mod_cast le_or_gt _ 0)

/-- Every integral automorphism of the Siegel datum has bounded entries after multiplication by a
suitable element of `Sp(ℤ)`. If `g ≤ σ s`, the bound is `σ (s + 60)`. Here `σ` is an increasing
sequence of bounds, which by `hσ` grows so fast that `σ s ^ σ s ≤ σ (s + 2)`; the number `60` is not
sharp. -/
theorem exists_natAbs_symplecticAut_mul_le (hσ : σ.Absorbs id) (hι : Fintype.card ι ≤ σ s)
    (α : (datum ι).aut) : ∃ δ, ∀ i j, ((symplecticAut δ * α).1.1 i j).natAbs ≤ σ (s + 60) := by
  -- Choose `δ` so that the product moves the base point to a reduced point. That point is bounded,
  -- and hence so is the product.
  have size : (datum ι).SizeLE (σ.dim (s + 30)) :=
    sizeLE_datum (hσ.le_dim_succ_of_le_size (by small))
  obtain ⟨τ, eq⟩ := range_periodPoint.ge (act_mem_domain α base_mem_domain)
  obtain ⟨δ, reduced⟩ := τ.exists_isReduced_smul
  have moved : (symplecticAut δ * α) • (datum ι).base = periodPoint (δ • τ) := by
    rw [mul_smul, ← eq, symplecticAut_smul_periodPoint]
  have norm_le : ‖periodPoint (δ • τ)‖ ≤ σ (s + 40) := by
    refine norm_periodPoint_le (fun a b => ?_) (by positivity)
    grw [reduced.abs_complexStructure_le, det_imPart_le_one_of_act_base_eq moved]
    small [reductionConstant_le σ (hσ.le_dim_succ_of_le_size hι)]
  have aut := isRealAut_coe (symplecticAut δ * α)
  refine ⟨δ, fun i j => Int.natAbs_le_iff_abs_cast_le.2 ?_⟩
  calc _ ≤ σ (s + 39) * ((1 + ‖(datum ι).base‖) * (1 + ‖periodPoint (δ • τ)‖)) :=
        moved ▸ aut.abs_apply_le size.toSizeLE.sizeIn base_mem_domain i j
    _ ≤ _ := by small [(size.mono (σ.dim_le_size _)).norm_base_le]

/-- The image of `Sp(ℤ)` has finite index in the group of integral automorphisms of the Siegel
datum. If `g ≤ σ s`, the index is at most `σ (s + 64)`, which bounds the number of integer matrices
with entries at most `σ (s + 60)`; the growth condition `hσ` gives `σ s ^ σ s ≤ σ (s + 2)`. -/
theorem index_range_symplecticAut_mem_Icc (hσ : σ.Absorbs id) (hι : Fintype.card ι ≤ σ s) :
    (symplecticAut (ι := ι)).range.index ∈ Set.Icc 1 (σ (s + 64)) := by
  -- For each automorphism `α` choose `δ` in `Sp(ℤ)` such that `δ α⁻¹` is small. The small matrix
  -- determines the coset of `α`.
  have dim_le : Fintype.card (Fin (spDim ι)) ≤ σ.dim (s + 60) :=
    hσ.le_dim_succ_of_le_size ((Fintype.card_fin _).trans_le (spDim_le.trans (by small)))
  obtain ⟨T, card_le, mem⟩ := exists_finset_card_le_forall_mem_of_natAbs_le dim_le
  choose δ entry_le using fun α : (datum ι).aut =>
    exists_natAbs_symplecticAut_mul_le hσ hι α⁻¹
  refine Subgroup.index_mem_Icc_of_mem_finset card_le (fun α ↦ mem _ (entry_le α)) fun a b same ↦ ?_
  have eq : symplecticAut (δ a) * a⁻¹ = symplecticAut (δ b) * b⁻¹ := Subtype.ext (Units.ext same)
  exact ⟨(δ b)⁻¹ * δ a, by simp [mul_inv_eq_iff_eq_mul.1 eq, mul_assoc]⟩

/-- The image of the stabiliser of the theta nulls of level `M` has finite index in the group of
integral automorphisms of the Siegel datum. If `g, M ≤ σ s`, the index is at most `σ (s + 130)`.
Here `σ` is an increasing sequence of bounds, which by `hσ` grows so fast that
`σ s ^ σ s ≤ σ (s + 2)`; the number `130` is not sharp. -/
theorem index_map_thetaNullStabilizer (hσ : σ.Absorbs id) (hι : Fintype.card ι ≤ σ s)
    (hM : M ≤ σ s) :
    ((thetaNullStabilizer ι M).map symplecticAut).index ∈ Set.Icc 1 (σ (s + 130)) := by
  -- The stabiliser contains the congruence subgroup of level `2 M²`.
  have level : (thetaNullStabilizer ι M).index ∈
      Set.Icc 1 ((2 * M ^ 2) ^ Fintype.card (ι ⊕ ι) ^ 2) :=
    Subgroup.index_mem_Icc_of_le congruenceSubgroup_le_thetaNullStabilizer
      (MonoidHom.index_congruenceSubgroup_mem_Icc (NeZero.pos _))
  refine Set.Icc_subset_Icc_right ?_
    (Subgroup.index_map_mem_Icc level (index_range_symplecticAut_mem_Icc hσ hι))
  rw [Fintype.card_sum]
  small

end Siegel
