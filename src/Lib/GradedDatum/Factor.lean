import Lib.GradedDatum.Polarization
import Lib.Hermitian.Datum.FaithfulPart

/-!
# The pure factor of a mixed Shimura datum

This file splits off the part of a mixed Shimura datum that acts trivially on the unipotent radical,
as a Shimura datum of hermitian type. Here `D` is a graded Shimura datum with Lie algebra
`P = P₀ ⊕ P₁ ⊕ P₂` and grading element `w`, and the pure part of a point of its domain is the image
in the hermitian symmetric domain of `P₀`.

An ideal of `P` is *pure* if it lies in `P₀`. Positivity of the Hodge form makes it semisimple. So
it is a direct factor of `P`, which has no centre (`ad_injective`), and with the projections of the
pure parts it is a hermitian datum (`IsPureIdeal.exists_hermitianFactor`). The *pure factor* `𝔰` is
the faithful part of the largest pure ideal, the sum of its noncompact rational factors
(`SizeLE.exists_isPure`). Its size, a bound for dimension and heights, exceeds that of `D` by at
most a fixed number of steps of a growth scale `σ`, a fast increasing sequence of bounds.
`Lib.GradedDatum.Embedding` uses this factor to map `D` to a datum of Siegel type times a pure
datum, injectively on the domain.

Reference: Pink, Arithmetical compactification of mixed Shimura varieties, 1990, 2.26; Gao, Towards
the André-Oort conjecture for mixed Shimura varieties, 2017 (arXiv 1310.1302), Lemma 2.12.
-/

open Matrix Set Submodule LieLattice

noncomputable section

namespace GradedShimuraDatum

variable {n : ℕ} (D : GradedShimuraDatum n) {σ : GrowthScale} {s : ℕ} {K : Type} [Field K]

/-- A pure ideal: an ideal of `P` that lies in `P₀`. -/
structure IsPureIdeal (U : Submodule K (Fin n → K)) : Prop where
  isIdeal : U.IsIdeal
  le : U ≤ D.gradedPiece K 0

/-- A *hermitian factor* of `D`: a direct factor of `P` inside `P₀`, in some basis, with a hermitian
symmetric domain to which the domain of `D` projects. -/
structure HermitianFactor where
  /-- The dimension of the factor. -/
  {m : ℕ}
  /-- The factor with its domain. -/
  datum : HermitianDatum m
  /-- The matrix of the projection from `P`. -/
  π : Matrix (Fin m) (Fin n) ℚ
  /-- The matrix of the inclusion in `P`. -/
  φ : Matrix (Fin n) (Fin m) ℚ
  isDirectFactor : D.IsDirectFactor datum.toLieLattice π φ
  /-- The projection vanishes on the grading element. -/
  mulVec_w : π *ᵥ D.w = 0
  /-- The projection maps the pure parts of the points of the domain into the domain of the
  factor. -/
  mapsTo : ∀ μ ∈ D.domain, π.map ((↑) : ℚ → ℝ) *ᵥ D.purePart μ ∈ datum.domain

variable {D} [CharZero K]

namespace HermitianFactor

variable (S : D.HermitianFactor)

/-- A *pure factor* of `D` is a hermitian factor (a direct factor of `P` in degree zero, with its
domain) that has no compact rational factor and contains all noncompact ones: each ideal of `P` in
degree zero that projects to zero fixes all points of the domain. For the product of a faithful
hermitian datum and a Heisenberg extension of the universal abelian variety it is the first
factor. -/
structure IsPure : Prop where
  /-- No nonzero rational element of the factor fixes all points of its domain. -/
  isFaithful : S.datum.IsFaithful
  /-- An ideal inside `P₀` on which `π` vanishes commutes with the pure parts of all points. -/
  mem_centralizer {U} : D.IsPureIdeal U → U ≤ S.π.mulVecLin.ker → ∀ μ ∈ D.domain,
    D.purePart μ ∈ U.realSpan.centralizer

/-- A hermitian factor has size at most `b` if `b` bounds its dimension, its structure constants and
the heights of the entries of the projection and the inclusion. -/
structure SizeLE (b : ℕ) : Prop extends S.datum.toLieLattice.SizeLE b where
  π : S.π.RatSizeLE b
  φ : S.φ.RatSizeLE b

variable {S} in
theorem SizeLE.mono {b b' : ℕ} (size : S.SizeLE b) (le : b ≤ b') : S.SizeLE b' :=
  ⟨size.toSizeLE.mono le, size.π.mono le, size.φ.mono le⟩

/-- Over `K`, the projection onto a hermitian factor is a homomorphism of Lie algebras. -/
theorem isHom_map : D.IsHom S.datum.toLieLattice (S.π.map ((↑) : ℚ → K)) :=
  S.isDirectFactor.isHom.map (Rat.castHom K)

/-- Over `K`, the projection onto a hermitian factor maps `w` to zero. -/
theorem map_mulVec_w : S.π.map ((↑) : ℚ → K) *ᵥ D.gradingElement K = 0 :=
  (ratCast_comp_mulVec ..).symm.trans (by simp [S.mulVec_w])

/-- The projection of a vector to a hermitian factor depends only on its component in `P₀`. -/
theorem mulVec_proj_zero (x : Fin n → K) : S.π.map (↑) *ᵥ D.proj K 0 *ᵥ x = S.π.map (↑) *ᵥ x := by
  rw [mulVec_mulVec, mul_proj_zero_of_isHom S.isHom_map S.map_mulVec_w]

end HermitianFactor

/-! ### Pure ideals -/

variable {x : Fin n → K} {U : Submodule ℚ (Fin n → ℚ)}

omit [CharZero K] in
/-- What commutes with an ideal is orthogonal to it for the Killing form. -/
theorem _root_.Submodule.IsIdeal.centralizer_le_killingPerp [L : LieLattice n]
    {W : Submodule K (Fin n → K)} (ideal : W.IsIdeal) : W.centralizer ≤ L.killingPerp W :=
  fun y hy => mem_perp.2 fun x hx => by
    -- The map `ad x` has its values in the ideal, on which `ad y` vanishes.
    have zero : L.ad K y * L.ad K x = 0 := ext_iff_mulVec.2 fun z => by
      simpa [← mulVec_mulVec] using hy _ (lie_mem_comm.1 (ideal.mem_normalizer z x hx))
    rw [L.killing_comm, L.dotProduct_killing_mulVec_eq_trace, zero, trace_zero]

variable (D) in
/-- There is a largest pure ideal, the sum of all. -/
theorem exists_isGreatest_isPureIdeal :
    ∃ U : Submodule ℚ _, IsGreatest {U | D.IsPureIdeal U} U := by
  let U : Submodule ℚ _ := sSup {U | D.IsPureIdeal U}
  have ideal (a) : U ≤ U.comap (D.ad ℚ a).mulVecLin :=
    sSup_le fun V hV x hx => le_sSup hV ((IsPureIdeal.isIdeal hV).mem_normalizer a x hx)
  exact ⟨U, ⟨⟨le_top, fun a _ => ideal a⟩, sSup_le fun _ => IsPureIdeal.le⟩, fun _ => le_sSup⟩

namespace IsPureIdeal

omit [CharZero K] in
/-- The grading element commutes with each pure ideal. -/
theorem w_mem_centralizer {W} (hW : D.IsPureIdeal W) : D.gradingElement K ∈ W.centralizer :=
  fun _ hy => mem_degreePart_zero.1 (hW.le hy)

omit [CharZero K] in
/-- A pure ideal is orthogonal to `w` for the Killing form. -/
theorem killing_w {W} (hW : D.IsPureIdeal W) (hx : x ∈ W) :
    x ⬝ᵥ D.killing K *ᵥ D.gradingElement K = 0 :=
  mem_perp.1 (hW.isIdeal.centralizer_le_killingPerp hW.w_mem_centralizer) x hx

variable (hU : D.IsPureIdeal U)
include hU

theorem piBaseChange : D.IsPureIdeal (U.piBaseChange K) where
  isIdeal := hU.isIdeal.piBaseChange
  le := piBaseChange_le_gradedPiece hU.le

/-- A pure ideal is semisimple. -/
theorem isSemisimpleSubalgebra : D.IsSemisimpleSubalgebra U := by
  -- The Killing form of `P` is nondegenerate on it.
  have regular : (D.killing ℚ).NondegenerateOn U := by
    rw [← nondegenerateOn_piBaseChange_iff ℝ, D.map_killing]
    have real := hU.piBaseChange (K := ℝ)
    exact Submodule.disjoint_def.2 fun x hx perp =>
      eq_zero_of_mem_killingPerp real.le (real.isIdeal.mem_normalizer _) hx perp (real.killing_w hx)
  -- What commutes with an ideal is orthogonal to it. So a pure ideal has no centre.
  exact hU.isIdeal.isSemisimpleSubalgebra
    (centerless := regular.mono_right hU.isIdeal.centralizer_le_killingPerp)
    (regular := regular.mono_right (killingPerp_antitone le_top))

/-- The orthogonal projection onto a pure ideal vanishes on what commutes with the ideal. -/
theorem map_proj_mulVec_eq_zero (central : x ∈ (U.piBaseChange K).centralizer) :
    (D.toLieLattice.proj U).map (↑) *ᵥ x = 0 :=
  LieLattice.map_proj U K ▸ hU.isSemisimpleSubalgebra.piBaseChange.proj_eq_zero central

end IsPureIdeal

/-! ### Existence -/

/-- **A pure ideal is a hermitian factor.** If `σ s` bounds the dimension and heights of `D`, then
`σ (s + 211)` bounds those of the factor. Here `σ` is a rapidly increasing sequence of bounds
(`GrowthScale`, with the growth condition `hσ`). -/
theorem IsPureIdeal.exists_hermitianFactor (hU : D.IsPureIdeal U) (hσ : σ.Absorbs id)
    (size : D.SizeLE (σ s)) : ∃ S : D.HermitianFactor,
      D.IsRetract U S.datum.toLieLattice S.π S.φ ∧ S.SizeLE (σ (s + 211)) := by
  -- It is a direct factor, so has a small basis.
  have semisimple := hU.isSemisimpleSubalgebra
  have small : U.SpanSizeLE (σ (s + 26)) :=
    size.toSizeLE.spanSizeLE_of_isIdeal hσ D.ad_injective hU.isIdeal semisimple.nondegenerate
  obtain ⟨m, L, π, φ, h, L_small, π_small, φ_small⟩ :=
    (size.toSizeLE.mono (by small)).exists_isRetract hσ semisimple small
  have w_eq : π *ᵥ D.w = 0 := h.mulVec_eq_zero hU.w_mem_centralizer
  -- The projections of the pure parts are period points, since the conditions on a pure point hold
  -- on every pure ideal. They form a connected set.
  have real : D.IsPureIdeal (U.piBaseChange ℝ) := hU.piBaseChange
  have period : MapsTo (π.map (↑) *ᵥ D.purePart ·) D.domain L.periodPoints := fun μ hμ =>
    have pure := isPurePoint_purePart hμ
    (h.map ℝ).mulVec_mem_periodPoints (real.isIdeal.mem_normalizer _)
      (cube := fun x hx => pure.cube_eq x (real.le hx))
      (pos := fun x hx ne => pure.hodgeForm_pos x (real.le hx) ne (real.killing_w hx))
  have connected : IsPreconnected ((π.map (↑) *ᵥ D.purePart ·) '' D.domain) :=
    isPreconnected_connectedComponentIn.image _ (by fun_prop)
  -- So they lie in the domain of the datum `S` that is based at the projection of the base point.
  let S : HermitianDatum m := ⟨L, _, period basePoint_mem⟩
  have subset : _ ⊆ S.domain :=
    connected.subset_connectedComponentIn (mem_image_of_mem _ basePoint_mem) period.image_subset
  exact ⟨⟨S, π, φ, h.isDirectFactor hU.isIdeal, w_eq, image_subset_iff.1 subset⟩, h,
    L_small, π_small, φ_small⟩

/-- **A pure factor of bounded height.** There is a pure factor `S` whose base point is special,
that is, lies on a rational torus. If `σ s` bounds the dimension and heights of `D`, then
`σ (s + 1500)` bounds those of `S` and of the torus. Here `σ` is a rapidly increasing sequence of
bounds (`GrowthScale`, with the growth condition `hσ`); the `1500` is crude. -/
theorem SizeLE.exists_isPure (hσ : σ.Absorbs id) (size : D.SizeLE (σ s)) :
    ∃ S : D.HermitianFactor, S.IsPure ∧ S.SizeLE (σ (s + 1500)) ∧
      S.datum.IsSmallWithSpecialBasePoint (σ (s + 1500)) := by
  -- The largest pure ideal is a small hermitian factor `S₀`. Its faithful part `T` is one too.
  obtain ⟨U, pure : D.IsPureIdeal U, largest⟩ := D.exists_isGreatest_isPureIdeal
  obtain ⟨S₀, retract, small⟩ := pure.exists_hermitianFactor hσ size
  obtain ⟨m, T, π, φ, part, pointed, π_small, φ_small⟩ :=
    S₀.datum.exists_isFaithfulPart small.toSizeLE hσ
  let S : D.HermitianFactor :=
    { datum := T, π := π * S₀.π, φ := S₀.φ * φ
      isDirectFactor :=
        S₀.isDirectFactor.trans (part.isDirectFactor S₀.datum.isIdeal_domainDirection)
      mulVec_w := by rw [← mulVec_mulVec, S₀.mulVec_w, mulVec_zero]
      mapsTo μ hμ := by
        simpa only [map_mul_ratCast, mulVec_mulVec] using part.isMorphism.mapsTo (S₀.mapsTo μ hμ) }
  -- A pure ideal `V` lies in `U`. If it projects to zero, each rational vector `x` of it is some
  -- `y` of `S₀` with `π y = 0`, and so commutes with the domain of `S₀`.
  have central {V} (hV : D.IsPureIdeal V) (le : V ≤ S.π.mulVecLin.ker) (μ) (hμ : μ ∈ D.domain) :
      V.realSpan ≤ (D.ad ℝ (D.purePart μ)).mulVecLin.ker := by
    refine span_le.2 (forall_mem_image.2 fun x hx => show ⁅D.purePart μ, (↑) ∘ x⁆ = 0 from ?_)
    obtain ⟨y, rfl : S₀.φ *ᵥ y = x⟩ := retract.range_eq.ge (largest hV hx)
    have zero : π *ᵥ y = 0 := by
      simpa only [← mulVec_mulVec, retract.mulVec_mulVec_eq] using
        show (π * S₀.π) *ᵥ S₀.φ *ᵥ y = 0 from le hx
    simpa [ratCast_comp_mulVec, part.lie_eq_zero (S₀.mapsTo μ hμ) zero] using
      (S₀.isDirectFactor.map (Rat.castHom ℝ)).lie_mulVec (D.purePart μ) ((↑) ∘ y)
  have projection : (π * S₀.π).RatSizeLE (σ (s + 1500)) := by small [small.π, small.dim_le]
  have inclusion : (S₀.φ * φ).RatSizeLE (σ (s + 1500)) := by small [small.φ, small.dim_le]
  replace pointed : T.IsSmallWithSpecialBasePoint (σ (s + 1500)) := pointed.of_le (by omega)
  exact ⟨S, ⟨part.isFaithful, central⟩, ⟨pointed.sizeLE.toSizeLE, projection, inclusion⟩, pointed⟩

end GradedShimuraDatum
