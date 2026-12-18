import Lib.Complex.Multivalued.Basic
import Lib.Projective.Cone.Uniformization
import Lib.Theta.NullCone.ModularFamily
import Lib.Theta.NullCone.Injective

/-!
# Siegel space uniformises the cone of theta nulls

This file lifts holomorphic maps from the cone of theta nulls to Siegel space. The cone consists of
the vectors `κ θ(τ)`, where `κ ≠ 0` and `θ(τ)` lists the theta nulls, the theta constants of level
`M`; here `M` is a multiple of `largeThetaLevel g` and `g = |ι|` is the genus. The map `τ ↦ θ(τ)` to
projective space is an immersion, so it has a local left inverse. Modulo the group
`thetaNullStabilizer` it is injective, and proper near each point of its image, so Siegel space
covers the image (`isUniformization_thetaNull`). Hence a holomorphic map to the cone from a
universal covering of a hypersurface complement is proportional to `θ(τ)` with `τ` holomorphic
(`UniversalCover.exists_proportional_thetaNull`). The lifts are used for Arakelov's inequality and
the key formula.

Reference: Freitag, Salvati Manni, On the variety associated to the ring of theta constants in genus
3, 2019 (abstract, introduction), crediting Igusa, Theta Functions, 1972, and Mumford, Equations
I-II, 1966-67.
-/

open Filter SiegelSpace Topology

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]
  (large : largeThetaLevel (Fintype.card ι) ∣ M)
include large

/-- Near `τ₀` the entries of a period matrix are a function `ψ` of any nonzero multiple of its
nulls, and `ψ` is holomorphic at the nonzero multiples of the nulls of `τ₀`. -/
theorem SiegelSpace.exists_analyticAt_local_leftInverse (τ₀ : SiegelSpace ι) :
    ∃ ψ : (ThetaChar ι M → ℂ) → Sym2 ι → ℂ,
      (∀ w, Proportional (τ₀.thetaNull M) w → AnalyticAt ℂ ψ w) ∧
        ∀ᶠ τ in 𝓝 τ₀, ∀ v, Proportional (τ.thetaNull M) v → ψ v = τ.coord := by
  -- Take the left inverse of the immersion, read in the coordinates of Siegel space.
  obtain ⟨ψ, -, analytic, inverse⟩ :=
    (τ₀.isProjectiveImmersionAt_thetaNull
      (four_dvd_of_largeThetaLevel_dvd large)).exists_analyticAt_local_leftInverse
  refine ⟨ψ, by simpa only [invFun_coord] using analytic, ?_⟩
  simpa only [invFun_coord] using isOpenEmbedding_coord.continuous.continuousAt.eventually inverse

/-- **The theta nulls uniformize their image.** If `largeThetaLevel g ∣ M`, then Siegel space covers
its quotient by `thetaNullStabilizer`, and the theta nulls of level `M` map this quotient
homeomorphically onto a subset of projective space. -/
theorem isUniformization_thetaNull :
    IsUniformization (thetaNullStabilizer ι M) fun τ : SiegelSpace ι => τ.thetaNull M := by
  have dvd := four_dvd_of_largeThetaLevel_dvd large
  have : ContinuousConstSMul (thetaNullStabilizer ι M) (SiegelSpace ι) :=
    ⟨(continuous_const_smul ·.1)⟩
  refine .of_isSemiproperAt (isModularImmersion_thetaNull dvd).continuous (fun τ => ?proper)
    (fun τ => ?injective) (fun τ τ' => ?fibres) fun τ γ fixes => ?free
  case proper =>
    have boundary := isBoundary_thetaNull (ι := ι) dvd
    exact boundary.isSemiproperAt _ (boundary.isOffZeroLocus τ trivial)
  case injective =>
    obtain ⟨ψ, -, inverse⟩ := τ.exists_analyticAt_local_leftInverse large
    filter_upwards [inverse.prod_mk inverse] with p ⟨first, second⟩ same
    exact isOpenEmbedding_coord.injective ((first _ same).symm.trans (second _ .rfl))
  case fibres => simpa [eq_comm (a := τ')] using proportional_thetaNull_iff large
  case free =>
    -- An element that fixes `τ` is an isometry of its polarisation form, of level at least three.
    have isometry := τ.polarizationForm_smul γ.1
    rw [show γ.1 • τ = τ from fixes] at isometry
    exact Subtype.ext <| Subtype.ext <| τ.posDef_polarizationForm.eq_one_of_isometry_of_map_eq_one
      (three_le_two_mul_of_largeThetaLevel_dvd large) γ.2.1 isometry

/-- **Lifting.** A holomorphic map `y` from a universal covering to the cone of theta nulls is
proportional to `θ(τ)` for a holomorphic map `τ` to Siegel space. -/
theorem UniversalCover.exists_proportional_thetaNull {σ : Type} [Fintype σ]
    {p : UniversalCover σ} {y : p.Y → ThetaChar ι M → ℂ} (hy : p.Holomorphic y)
    (cone : ∀ x, y x ∈ thetaNullCone ι M) :
    ∃ τ : p.Y → SiegelSpace ι, p.Holomorphic (fun x => (τ x).coord) ∧
      ∀ x, Proportional (y x) ((τ x).thetaNull M) := by
  -- As `Y` is simply connected, there is a continuous lift `τ`. No group acts here.
  obtain ⟨τ₀, -, start⟩ := cone (Classical.arbitrary p.Y)
  obtain ⟨τ, -, -, -, above : ∀ x, Proportional ((τ x).thetaNull M) (y x)⟩ :=
    (isUniformization_thetaNull large).exists_equivariant_lift (H := (⊥ : Subgroup (deck p)))
      hy.continuous (invariant := by simp [Subsingleton.eq_one]) cone start
  refine ⟨τ, fun x => ?_, fun x => (above x).symm⟩
  -- Near `x` its entries are `ψ ∘ y`, for a local inverse `ψ` of the nulls.
  obtain ⟨ψ, hψ, inverse⟩ := (τ x).exists_analyticAt_local_leftInverse large
  have near : ψ ∘ y =ᶠ[𝓝 x] fun x => (τ x).coord :=
    ((τ.continuousAt x).eventually inverse).mono fun x recovers => recovers _ (above x)
  exact ((hψ _ (above x)).comp_of_eq (hy x) (by simp)).congr (p.comp_sheet_congr near)
