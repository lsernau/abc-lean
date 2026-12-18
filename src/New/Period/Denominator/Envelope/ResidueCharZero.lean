import Lib.Lie.Nilpotent.BorelTits
import Lib.Lie.Norm.IntegralTorus

/-!
# A pole gives a parabolic subalgebra, in residue characteristic zero

This file attaches a parabolic subalgebra to a projection that is not integral, by the theorem of
Borel and Tits over the residue field. `L` is a semisimple Lie algebra on `ℤⁿ`, and `K` an
algebraically closed field with a nonarchimedean absolute value `v` of residue characteristic zero.
Norms are sup norms of coordinates; *integral* means of norm at most `1`. `φ` is a Chevalley basis
(`Frame`) of a subalgebra `V` of `L ⊗ K`. A *coweight* is an element of its Cartan subalgebra with
integer eigenvalues on `V`, the *degrees*; it is *regular* if no root vanishes on it. `W ≤ V` is a
semisimple subalgebra that contains a regular coweight `η`. Projections are Killing-orthogonal.

Main result (`Frame.exists_coweight_of_one_lt_matrixNorm_proj`, used in `Envelope.BorelTits`): let
`η` and the projection onto `V` be integral, but not the projection onto `W` (it has a *pole*). Then
some coweight `ν` lies outside `W`, and its conjugates under the integral automorphisms that
preserve `V` and `W` lie, modulo the maximal ideal, in the parabolic subalgebra of each coweight
that no wall separates from `ν` (`OrbitNearParabolic`). Make the basis integral and reduce `W`. The
Killing form is degenerate on the reduction, so this is not semisimple, and a form of the theorem
for Lie algebras (`IsRegular.borel_tits`) gives `ν`.
-/

open Matrix Submodule AbsoluteValue Set LieLattice IsLocalRing

variable {n m : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K]
  {v : AbsoluteValue K ℝ} [Fact (IsNonarchimedean v)]

-- The valuation ring of `v`, its residue field, the reduction modulo the maximal ideal `𝔪` and the
-- inclusion in `K`.
local notation "O" => v.valuationSubring Fact.out
local notation "k" => ResidueField O
local notation "ρ" => residue O
local notation "ι" => ValuationSubring.subtype O

/-! ### Reduction of subspaces -/

section

omit [CharZero K]

/-- The maximal ideal consists of the numbers of absolute value below one. -/
theorem AbsoluteValue.residue_eq_zero_iff_lt_one {a : O} : ρ a = 0 ↔ v a < 1 := by
  rw [residue_eq_zero_iff, (O).valuation_lt_one_iff, valuation_lt_one_iff]

variable (v) in
/-- The *reduction* of a subspace `W` of `K ^ n` consists of the reductions of its integral vectors.
-/
noncomputable def Submodule.reduction (W : Submodule K (Fin n → K)) : Submodule k (Fin n → k) where
  carrier := {y | ∃ a : Fin n → O, ι ∘ a ∈ W ∧ ρ ∘ a = y}
  zero_mem' := ⟨0, W.zero_mem, rfl⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, W.add_mem ha hb, rfl⟩
  smul_mem' := by
    rintro ⟨c⟩ _ ⟨a, ha, rfl⟩
    exact ⟨c • a, W.smul_mem c ha, rfl⟩

variable {U : Submodule K (Fin m → K)} {W : Submodule K (Fin n → K)}

variable (v) in
/-- Dividing a vector `y ≠ 0` of `W` by its largest entry gives an integral vector, which reduces to
a nonzero vector of the reduction of `W`. -/
theorem Submodule.exists_mem_reduction {y} (mem : y ∈ W) (ne : y ≠ 0) : ∃ (c : K) (a : Fin n → O),
    v c = (v.supNorm y)⁻¹ ∧ ι ∘ a = c • y ∧ ρ ∘ a ∈ W.reduction v ∧ ρ ∘ a ≠ 0 := by
  -- Let `y i` be the largest entry. The vector `a = y / y i` is integral, and `a i` is a unit.
  have pos := v.supNorm_pos ne
  obtain ⟨i, largest⟩ : ∃ i, v (y i) = v.supNorm y :=
    (exists_le_of_le_supNorm pos le_rfl).imp fun i ↦ (le_supNorm i).antisymm
  have integral (j) : (y i)⁻¹ * y j ∈ O := by
    simpa [largest, inv_mul_le_one₀ pos] using le_supNorm j
  let a (j) : O := ⟨(y i)⁻¹ * y j, integral j⟩
  have unit : ρ (a i) ≠ 0 := residue_eq_zero_iff_lt_one.not.2 (by simp [a, largest, pos.ne'])
  exact ⟨(y i)⁻¹, a, by simp [largest], rfl, ⟨a, W.smul_mem _ mem, rfl⟩, mt (congrFun · i) unit⟩

/-- If an integral matrix maps `U` into `W`, the same holds for the reductions. -/
theorem Submodule.mulVec_mem_reduction {B : Matrix (Fin n) (Fin m) O}
    (maps : ∀ a ∈ U, B.map ι *ᵥ a ∈ W) : ∀ a ∈ U.reduction v, B.map ρ *ᵥ a ∈ W.reduction v := by
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨B *ᵥ a, by simpa only [RingHom.comp_mulVec] using maps _ ha, RingHom.comp_mulVec ..⟩

/-- The reduction of a subalgebra is a subalgebra. -/
theorem Submodule.IsSubalgebra.reduction (hW : W.IsSubalgebra) :
    (W.reduction v).IsSubalgebra := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact ⟨⁅a, b⁆, by simpa only [comp_lie] using hW _ ha _ hb, comp_lie ..⟩

/-- If the Killing form is nondegenerate on the reduction of `W`, then the Killing projection onto
`W` is integral. -/
theorem LieLattice.matrixNorm_proj_le_one (hW : (L.killing K).NondegenerateOn W)
    (good : (L.killing k).NondegenerateOn (W.reduction v)) : v.matrixNorm (L.proj W) ≤ 1 := by
  -- Otherwise the projection `y` of some vector `e` is longer than `e`. Let `x = c y` have norm
  -- one.
  refine matrixNorm_le_of_forall_supNorm_mulVec_le zero_le_one fun e ↦ le_of_not_gt fun large ↦ ?_
  rw [one_mul] at large
  have pos := supNorm_nonneg.trans_lt large
  obtain ⟨c, x, c_eq, x_eq : ι ∘ x = c • L.proj W *ᵥ e, mem : ρ ∘ x ∈ W.reduction v, ne⟩ :=
    exists_mem_reduction v (orthogonalProj_mem e) (supNorm_eq_zero.not.1 pos.ne')
  -- Its pairings with the integral vectors of `W` are at most `|c| ‖e‖ < 1`, so reduce to zero.
  refine ne (good.le_bot ⟨mem, mem_killingPerp.2 ?_⟩)
  rintro _ ⟨a, ha, rfl⟩
  have a_le : v.supNorm (ι ∘ a) ≤ 1 := (supNorm_le_iff zero_le_one).2 fun i ↦ (a i).2
  have pairing : v (ι ∘ a ⬝ᵥ L.killing K *ᵥ e) ≤ v.supNorm e :=
    abs_killing_le_supNorm.trans (mul_le_of_le_one_left supNorm_nonneg a_le)
  rw [← map_dotProduct_killing_mulVec, residue_eq_zero_iff_lt_one]
  calc v (ι (a ⬝ᵥ L.killing O *ᵥ x)) = v c * v (ι ∘ a ⬝ᵥ L.killing K *ᵥ e) := by
        rw [map_dotProduct_killing_mulVec, x_eq, mulVec_smul, dotProduct_smul,
          hW.dotProduct_orthogonalProj ha, smul_eq_mul, map_mul]
    _ < 1 := by
      grw [pairing, c_eq]
      exact (inv_mul_lt_one₀ pos).2 large

end

/-! ### Borel and Tits modulo the maximal ideal -/

variable (L v) in
/-- The conjugates `u g`, for the integral automorphisms `u` of `L ⊗ K` that preserve `V` and `W`,
lie in the parabolic subalgebra of `z` up to an error below `r`: their projections (`degreeProj`) to
the eigenspaces of `ad z` for negative integers have norm below `r`. For `g = z` it is an
approximate and weaker form of "the common stabiliser of `V` and `W` lies in the parabolic subgroup
of `z`"; in `𝔰𝔩₂` it holds if all these `u` are nearly triangular, but a `u` with `u z = -z` passes
too. -/
def LieLattice.OrbitNearParabolic (V W : Submodule K (Fin n → K))
    (g z : Fin n → K) (r : ℝ) : Prop :=
  ∀ u ∈ L.autGroup K, v.matrixNorm u.1 ≤ 1 → (∀ x ∈ V, u.1 *ᵥ x ∈ V) → (∀ x ∈ W, u.1 *ᵥ x ∈ W) →
    ∀ j < 0, v.supNorm (L.degreeProj z j *ᵥ u.1 *ᵥ g) < r

namespace LieLattice.Frame

variable {V W : Submodule K (Fin n → K)} (G : L.Frame K V m) {η ν μ : Fin G.H.rank → ℤ}

-- The subalgebra `W`, written in the basis `φ`.
local notation "W'" => W.comap (mulVecLin G.φ)

omit [CharZero K] in
/-- If the basis `φ` is an isometry for the sup norms, an integral automorphism that preserves `V`
acts on `V` by an automorphism `g` over the valuation ring in this basis. -/
theorem exists_mem_autGroup_mul_eq [CharZero k]
    (isometry : ∀ a, v.supNorm (G.φ *ᵥ a) = v.supNorm a) {u} (hu : u ∈ L.autGroup K)
    (u_le : v.matrixNorm u.1 ≤ 1) (keeps : ∀ x ∈ V, u.1 *ᵥ x ∈ V) :
    ∃ g ∈ G.H.autGroup O, u.1 * G.φ = G.φ * g.1.map ι := by
  obtain ⟨u', hu', eq : u.1 * G.φ = G.φ * u'.1⟩ := G.exists_mem_autGroup_restrict hu keeps
  have integral : v.matrixNorm u'.1 ≤ 1 :=
    matrixNorm_le_of_forall_supNorm_mulVec_le zero_le_one fun x ↦
      calc v.supNorm (u'.1 *ᵥ x) = v.supNorm (u.1 *ᵥ G.φ *ᵥ x) := by
            rw [← isometry, mulVec_mulVec, ← eq, mulVec_mulVec]
        _ ≤ 1 * v.supNorm x := by grw [supNorm_mulVec_le_of_le u_le, isometry]
  obtain ⟨g, hg, rfl⟩ := ChevalleyLattice.IsLargeCharacteristic.exists_mem_autGroup_map_eq
    ((residue_ne_zero_iff_isUnit _).1 (by simp [Nat.factorial_ne_zero])) (O).subtype_injective hu'
    fun i j ↦ ⟨⟨_, (le_matrixNorm i j).trans integral⟩, rfl⟩
  exact ⟨g, hg, eq⟩

/-- Let the basis `φ` be an isometry. Over the residue field, let the automorphisms that preserve
the reduction of `W`, written in the basis, move the coweight `ν` into the parabolic subalgebra of
`μ`. Then the integral automorphisms that preserve `V` and `W` do so modulo the maximal ideal. -/
theorem orbitNearParabolic_of_reduction [CharZero k]
    (isometry : ∀ a, v.supNorm (G.φ *ᵥ a) = v.supNorm a)
    (orbit : ∀ u ∈ G.H.autGroup k, (∀ a ∈ (W').reduction v, u.1 *ᵥ a ∈ (W').reduction v) →
      u.1 *ᵥ G.H.coweight k ν ∈ G.H.degreeGE (G.H.coweight k μ) 0) :
    L.OrbitNearParabolic v V W (G.coweight ν) (G.coweight μ) 1 := by
  -- The automorphism `u` has a matrix `g` over `O`, which preserves `W'`. Reduce the coordinates
  -- `x = g ν` of `u ν`.
  intro u hu u_le keeps_V keeps_W j neg
  obtain ⟨g, hg, restrict⟩ := G.exists_mem_autGroup_mul_eq isometry hu u_le keeps_V
  have maps (a) (ha : a ∈ W') : g.1.map ι *ᵥ a ∈ W' := by
    simpa [restrict] using keeps_W _ ha
  let x := g.1 *ᵥ G.H.coweight O ν
  have image {F : Type} [Field F] (f : O →+* F) : g.1.map f *ᵥ G.H.coweight F ν = f ∘ x :=
    (G.H.comp_mulVec_coweight f g ν).symm
  have coordinates : u.1 *ᵥ G.coweight ν = G.φ *ᵥ ι ∘ x := by
    simp only [← image, coweight_apply, mulVec_mulVec, restrict]
  have parabolic : ρ ∘ x ∈ G.H.degreeGE (G.H.coweight k μ) 0 :=
    image ρ ▸ orbit (g.map ρ) (hg.map ρ) (mulVec_mem_reduction maps)
  -- So the coordinates of the negative degree `j` lie in the maximal ideal.
  have part_lt (i) : v (if G.H.degree μ i = j then x i else 0) < 1 := by
    split_ifs with degree
    · exact residue_eq_zero_iff_lt_one.1
        (ChevalleyLattice.mem_degrees_coweight.1 parabolic i (degree.trans_lt neg).not_ge)
    · simp
  rw [coordinates, G.degreeProj_mulVec, isometry]
  exact lt_of_not_ge fun le ↦ (exists_le_of_le_supNorm one_pos le).elim fun i ↦ (part_lt i).not_ge

variable (hW : L.IsSemisimpleSubalgebra W) (le : W ≤ V)
include hW le

/-- If the reduction of the semisimple subalgebra `W`, written in the basis, has degrees `≥ 0` for
the coweight `ν ≠ 0`, then `ν` is not in `W`. -/
theorem coweight_notMem [CharZero k] (ne : ν ≠ 0)
    (nonneg : (W').reduction v ≤ G.H.degreeGE (G.H.coweight k ν) 0) : G.coweight ν ∉ W := by
  -- Else `ν` is not central in `W`, so has a negative degree `j` on some `φ a ∈ W`.
  intro mem
  have ν_ne : G.coweight ν ≠ 0 := (map_ne_zero_iff _ G.coweight_injective).2 ne
  obtain ⟨j, neg, y, ⟨y_mem, degree⟩, y_ne⟩ :
      ∃ j < 0, ∃ y ∈ W ⊓ L.degreePart (G.coweight ν) j, y ≠ 0 :=
    hW.exists_neg_mem_degreePart (le.trans (G.le_degrees_coweight ν)) (hW.ad_mem _ mem)
      (mt (hW.eq_zero_of_mem_centralizer mem) ν_ne)
  obtain ⟨a, rfl : G.φ *ᵥ a = y⟩ := G.range_eq.ge (le y_mem)
  -- Scale `a` to an integral `x` with nonzero reduction. Its coordinates of other degrees vanish.
  obtain ⟨c, x, -, eq : ι ∘ x = c • a, x_mem : ρ ∘ x ∈ (W').reduction v, x_ne : ρ ∘ x ≠ 0⟩ :=
    (W').exists_mem_reduction v y_mem fun zero ↦ y_ne (by simp [zero])
  have vanish (i) (other : G.H.degree ν i ∉ ({j} : Set ℤ)) : x i = 0 := by
    simpa [G.mulVec_mem_degrees_iff.1 degree i other] using congrFun eq i
  -- So the reduction has the degree `j < 0`, and also degrees `≥ 0`.
  have reduced : ρ ∘ x ∈ G.H.degreePart (G.H.coweight k ν) j :=
    ChevalleyLattice.mem_degrees_coweight.2 fun i other ↦ by simp [vanish i other]
  exact x_ne (eq_zero_of_mem_degrees (nonneg x_mem) reduced)

omit [CharZero K] in
/-- Let the basis `φ` be an isometry, and let the projection onto `W` have a pole. Then the
reduction of `W`, written in the basis, is not semisimple. -/
theorem not_isSemisimpleSubalgebra_reduction [CharZero k]
    (isometry : ∀ a, v.supNorm (G.φ *ᵥ a) = v.supNorm a) (pole : 1 < v.matrixNorm (L.proj W)) :
    ¬ G.H.IsSemisimpleSubalgebra ((W').reduction v) := by
  -- The basis has a matrix `φ` over `O`. It reduces to a homomorphism, which maps the reduction of
  -- `W'` onto that of `W`.
  have integral : v.matrixNorm G.φ ≤ 1 :=
    matrixNorm_le_of_forall_supNorm_mulVec_le zero_le_one (by simp [isometry])
  let φ : Matrix _ _ O := fun i j ↦ ⟨_, (le_matrixNorm i j).trans integral⟩
  have hom : G.H.IsHom L (φ.map ρ) := (IsHom.of_map (φ := φ) G.isHom (O).subtype_injective).map ρ
  have image : ((W').reduction v).map (φ.map ρ).mulVecLin = W.reduction v := by
    refine le_antisymm (map_le_iff_le_comap.2 (mulVec_mem_reduction fun _ ↦ id)) ?_
    -- An integral vector `x` of `W` has coordinates `a` of the same norm, so integral ones.
    rintro _ ⟨x, hx : ι ∘ x ∈ W, rfl⟩
    obtain ⟨a, eq : G.φ *ᵥ a = ι ∘ x⟩ := G.range_eq.ge (le hx)
    have a_le : v.supNorm a ≤ 1 := by
      rw [← isometry, eq]
      exact (supNorm_le_iff zero_le_one).2 fun i ↦ (x i).2
    obtain ⟨b, rfl⟩ : ∃ b : Fin m → O, ι ∘ b = a :=
      ⟨fun i ↦ ⟨a i, (le_supNorm i).trans a_le⟩, rfl⟩
    -- The equation `φ b = x` holds over `O`, so modulo the maximal ideal.
    have over_O : φ *ᵥ b = x := (O).subtype_injective.comp_left (((ι).comp_mulVec φ b).trans eq)
    have reduced : φ.map ρ *ᵥ ρ ∘ b = ρ ∘ x := by rw [← over_O, (ρ).comp_mulVec]
    have b_mem : ι ∘ b ∈ W' := by rwa [mem_comap, mulVecLin_apply, eq]
    exact ⟨ρ ∘ b, ⟨b, b_mem, rfl⟩, reduced⟩
  -- An image of a semisimple algebra is semisimple, so the Killing form is nondegenerate on it.
  intro semisimple
  refine pole.not_ge (matrixNorm_proj_le_one hW.nondegenerate ?_)
  simpa only [image] using (semisimple.map hom).nondegenerate

/-- **A pole gives a parabolic subalgebra, modulo the maximal ideal.** Let the residue
characteristic be zero (`unit`), and let the regular coweight `η` lie in `W`. Let it and the
projection onto `V` be integral, but not the projection onto `W`. Then some coweight `ν`, on which
the roots are at most `8 ^ n` in absolute value, lies outside `W`. If no root is positive on `ν` and
negative on the coweight `μ` (`SameSide`), then the conjugates of `ν` under the integral
automorphisms that preserve `V` and `W` have components of norm below `1` in the negative degrees
for `μ`. -/
theorem exists_coweight_of_one_lt_matrixNorm_proj [IsAlgClosed K] (unit : ∀ j : ℕ, j ≠ 0 → v j = 1)
    (pole : 1 < v.matrixNorm (L.proj W)) (hL : L.IsKilling) (regular : G.H.IsRegular η)
    (mem : G.coweight η ∈ W) (η_le : v.supNorm (G.coweight η) ≤ 1)
    (proj_le : v.matrixNorm (L.proj V) ≤ 1) :
    ∃ ν, (∀ i, |G.H.degree ν i| ≤ 8 ^ n) ∧ G.coweight ν ∉ W ∧ ∀ μ, G.H.SameSide ν μ →
      L.OrbitNearParabolic v V W (G.coweight ν) (G.coweight μ) 1 := by
  -- The coweights are integral. So a conjugate basis with the same coweights is an isometry, and we
  -- may replace `G` by it.
  wlog isometry : ∀ a, v.supNorm (G.φ *ᵥ a) = v.supNorm a generalizing G
  · have integral : ∀ μ, v.supNorm (G.coweight μ) ≤ 1 :=
      G.supNorm_coweight_le unit hL regular η_le proj_le
    obtain ⟨g, hg, same : (G.conj hg).coweight = G.coweight, isometry⟩ :=
      G.exists_supNorm_mulVec_eq unit integral hL proj_le
    rw [← same] at mem η_le ⊢
    exact this (G.conj hg) regular mem η_le isometry
  -- Let `U` be `W` written in this basis. Its reduction is a subalgebra that holds `η` and is not
  -- semisimple, so the theorem of Borel and Tits gives `ν`.
  have : CharZero k := charZero_of_inj_zero fun j zero ↦ by_contra fun ne ↦
    (unit j ne).not_lt (residue_eq_zero_iff_lt_one.1 ((map_natCast ρ j).trans zero))
  let := G.H
  let U := W.comap G.φ.mulVecLin
  have η_mem : G.H.coweight k η ∈ U.reduction v :=
    ⟨G.H.coweight O η, by rwa [G.H.comp_coweight], G.H.comp_coweight ..⟩
  have hU : U.IsSubalgebra := fun a ha b hb ↦ by
    simpa [U, G.isHom.mulVec_lie] using hW.ad_mem _ ha _ hb
  obtain ⟨ν, ne, ν_le : ∀ i, |G.H.degree ν i| ≤ 8 ^ m, nonneg, orbit⟩ :=
    regular.borel_tits η_mem hU.reduction
      (G.not_isSemisimpleSubalgebra_reduction hW le isometry pole)
  exact ⟨ν, fun i ↦ (ν_le i).trans (pow_le_pow_right₀ (by norm_num) G.dim_le),
    G.coweight_notMem hW le ne nonneg,
    fun μ side ↦ G.orbitNearParabolic_of_reduction isometry (orbit μ side)⟩

end LieLattice.Frame
