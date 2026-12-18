import Lib.Complex.Uniformization.Theorem
import Lib.Modular.Expansions.Holomorphic
import Lib.Topology.UniversalCover

/-!
# Holomorphic coverings of punctured surfaces

This file treats holomorphic coverings of a subset `Y` of a Riemann surface
(`IsHolomorphicCovering`), and defines punctured discs that tend to an end of `Y`
(`IsPuncturedDiscIn`), read as maps of period one on the half plane. By the uniformisation theorem a
domain is covered by the half plane or the plane if some function that is holomorphic on the whole
surface is not constant on it.

Lifts of punctures are governed by one fact. A holomorphic self-map `φ` of the half plane with
`φ (w + 1) = φ w + m` has `im (φ w) ≥ |m| im w` by the Schwarz–Pick lemma
(`ContMDiff.abs_mul_im_le`), and `m ≠ 0` if `φ` lifts a puncture.

Holomorphic maps from simply connected surfaces lift. So two coverings of `Y` by the upper half
plane differ by an element of `SL(2, ℝ)` (`IsHolomorphicCovering.exists_smul_eq`). Conversely, a
nonconstant holomorphic map from the half plane whose fibres are orbits of Möbius maps that are not
elliptic covers its image (`IsHolomorphicCovering.of_orbits`). The files `Plane`, `Cusp` and
`Kernel` use these notions.
-/

open Complex Filter Function Metric Set Topology
open UpperHalfPlane hiding I im re
open scoped ContDiff Manifold MatrixGroups

noncomputable section

/-- If the holomorphic map `φ` has `φ (w + 1) = φ w + m`, then `im (φ w) ≥ |m| im w`. -/
theorem ContMDiff.abs_mul_im_le {φ : ℍ → ℍ} (hφ : CMDiff ω φ) {m : ℝ}
    (turn : ∀ w, φ ((1 : ℝ) +ᵥ w) = m +ᵥ φ w) (w : ℍ) : |m| * w.im ≤ (φ w).im := by
  -- Apply the Schwarz–Pick lemma to `w + 1` and `w`.
  have shift (t : ℝ) (z : ℍ) : (dist (t +ᵥ z) z / 2).sinh = |t| / (2 * z.im) := by
    simp [sinh_half_dist, Real.sqrt_mul_self z.im_pos.le]
  have le : |m| / (2 * (φ w).im) ≤ |1| / (2 * w.im) := by
    grw [← shift, ← shift, ← turn, Real.sinh_le_sinh, hφ.schwarz_pick]
  simpa [field] using le

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] {Y : Set T}

/-! ### Punctures -/

/-- `d` is a puncture of `Y`: a holomorphic map from the punctured unit disc to `Y`, read on the
half plane through `s = exp (2 π i w)`, that tends to an end of `Y` at the centre. An example is a
coordinate disc about a removed point or a point at infinity. -/
structure IsPuncturedDiscIn (Y : Set T) (d : ℍ → T) : Prop where
  contMDiff : CMDiff ω d
  /-- The map has the period one, so it is a function of `s`. -/
  periodic (w) : d ((1 : ℝ) +ᵥ w) = d w
  mem (w) : d w ∈ Y
  /-- Near the centre `d` leaves each compact subset of `Y`. -/
  eventually_notMem {K} : IsCompact K → K ⊆ Y → ∀ᶠ w in atImInfty, d w ∉ K

/-- **The lift of a puncture is not periodic.** Let `p` map the half plane continuously to `Y`, and
let `φ` be a holomorphic self-map of the half plane with `φ (w + 1) = φ w + m`. If `p ∘ φ` is a
puncture of `Y`, then `m ≠ 0`. -/
theorem IsPuncturedDiscIn.ne_zero_of_comp {p : ℍ → T} {φ : ℍ → ℍ} (hd : IsPuncturedDiscIn Y (p ∘ φ))
    (hp : Continuous p) (mem : ∀ z, p z ∈ Y) (hφ : CMDiff ω φ) {m : ℝ}
    (turn : ∀ w, φ ((1 : ℝ) +ᵥ w) = m +ᵥ φ w) : m ≠ 0 := by
  -- For `m = 0` the lift, as a map `f` to the disc, is a power series in `exp (2 π i w)`.
  rintro rfl
  let f := cayley .I ∘ φ
  have bounded : IsBoundedAtImInfty f := .of_bound 1 (by simp [f, (norm_cayley_lt_one ..).le])
  obtain ⟨χ, series, regular⟩ := Modular.exists_hasQExpansion (N := 1) (f := f) (A := 0)
    (((contMDiff_cayley .I).comp hφ).mdifferentiable (by simp)) (by simp [f, turn])
    (by simpa using bounded)
  -- By the maximum principle it maps the points with `im w ≥ 1` into a ball `B`. But the puncture
  -- leaves the compact image of `B`.
  obtain ⟨u, -, largest : ∀ w : ℍ, 1 ≤ w.im → ‖f w‖ ≤ ‖f u‖⟩ := series.exists_norm_le regular .I
  let B := closedBall (.I : ℍ) (dist (φ u) .I)
  have leaves : ∀ᶠ w in atImInfty, p (φ w) ∉ p '' B :=
    hd.eventually_notMem ((isCompact_closedBall ..).image hp) (image_subset_iff.2 fun z _ ↦ mem z)
  obtain ⟨w, out, high⟩ := (leaves.and (tendsto_comap.eventually_ge_atTop 1)).exists
  exact out ⟨φ w, norm_cayley_le_iff.1 (largest w high), rfl⟩

/-! ### Coverings -/

/-- **Uniformisation of domains.** The half plane or the plane covers a connected open set `Y` if
some function `f` that is holomorphic on the whole surface `T` is not constant on `Y`. -/
theorem ContMDiff.exists_isHolomorphicCovering [IsManifold 𝓘(ℂ) ω T] [T2Space T] {f : T → ℂ}
    (hf : CMDiff ω f) (isOpen : IsOpen Y) (connected : IsConnected Y)
    (varies : ¬f.IsConstOn Y) :
    (∃ p : ℍ → T, IsHolomorphicCovering p Y) ∨ ∃ p : ℂ → T, IsHolomorphicCovering p Y := by
  -- Give the universal covering `c` of `Y` the charts that come from `T`.
  obtain ⟨X, _, c, _, _, covering, range_eq⟩ :=
    isOpen.exists_simplyConnectedSpace_isCoveringMapOn ℂ connected
  obtain ⟨_, _, holomorphic⟩ :=
    (covering.isLocalHomeomorph fun x ↦ range_eq.le ⟨x, rfl⟩).exists_isManifold
  have hc : IsHolomorphicCovering c Y := ⟨holomorphic, covering, range_eq⟩
  -- A map `F` identifies `X` with the half plane or the plane. Take `c ∘ F⁻¹`.
  have covers {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] :
      (∃ F : X → D, CMDiff ω F ∧ Bijective F) → ∃ p : D → T, IsHolomorphicCovering p Y := by
    rintro ⟨F, hF, injective, onto⟩
    obtain ⟨φ, hφ, inverse : LeftInverse F φ⟩ := hF.exists_comp_eq injective contMDiff_id onto
    let e : D ≃ₜ X := ⟨⟨φ, F, inverse, (injective <| inverse <| F ·)⟩, hφ.continuous, hF.continuous⟩
    exact ⟨_, hc.comp_homeomorph e hφ⟩
  replace varies : ¬(f ∘ c).IsConst := by simpa [← range_eq, IsConstOn, IsConst] using varies
  exact ((hf.comp holomorphic).uniformization varies).imp covers covers

/-! ### Coverings by the half plane -/

variable {p p' : ℍ → T}

/-- If `p` and `p'` are holomorphic coverings of `Y` by the upper half plane and `p z = p' z'`, then
`p' = p ∘ γ` for some `γ ∈ SL(2, ℝ)` that sends `z'` to `z`. -/
theorem IsHolomorphicCovering.exists_smul_eq (hp : IsHolomorphicCovering p Y)
    (hp' : IsHolomorphicCovering p' Y) {z z' : ℍ} (eq : p z = p' z') :
    ∃ γ : SL(2, ℝ), γ • z' = z ∧ ∀ w, p (γ • w) = p' w := by
  obtain ⟨φ, ψ, hφ, hψ, inverse, lifts, rfl⟩ := hp.exists_leftInverse hp' eq
  exact (hφ.exists_eq_smul hψ inverse).imp fun γ hγ ↦ by simpa [← hγ]

/-- A deck transformation of a holomorphic covering by the upper half plane is not elliptic. -/
theorem IsHolomorphicCovering.not_isElliptic (hp : IsHolomorphicCovering p Y) {γ : SL(2, ℝ)}
    (hγ : γ ∈ deckGroup p) : ¬γ.1.IsElliptic :=
  not_isElliptic_iff.2 fun _ w fixed ↦
    hp.eq_of_apply_eq (continuous_const_smul γ) continuous_id hγ fixed w

/-- **A map whose fibres are orbits covers its image.** Let `p` be holomorphic and not constant. If
the deck transformations that are not elliptic are transitive on the fibres, then `p` is a covering
of its image. -/
theorem IsHolomorphicCovering.of_orbits (hp : CMDiff ω p) (varies : ¬p.IsConst)
    (orbits : ∀ z w, p z = p w → ∃ γ ∈ deckGroup p, ¬γ.1.IsElliptic ∧ γ • z = w) :
    IsHolomorphicCovering p (range p) := by
  -- If `γ` keeps a point `v` near `z`, then it moves `z` little, so not at all. As it is not
  -- elliptic, it fixes `v` too.
  have injective (z) : ∃ N ∈ 𝓝 z, InjOn p N := by
    obtain ⟨ε, pos, only : ∀ ⦃w⦄, w ∈ ball z ε ∩ {z}ᶜ → p w ≠ p z⟩ :=
      nhdsWithin_basis_ball.eventually_iff.1 (hp.eventually_ne varies (p z) z)
    refine ⟨_, ball_mem_nhds z (half_pos pos), fun v hv w hw eq ↦ ?_⟩
    obtain ⟨γ, deck, nonelliptic, rfl⟩ := orbits v w eq
    have little : dist (γ • z) z < ε := by
      linarith [dist_triangle_left (γ • z) z (γ • v), dist_smul γ v z, mem_ball.1 hv, mem_ball.1 hw]
    have fixed : γ • z = z := by_contra fun moved ↦ only ⟨little, moved⟩ (deck z)
    exact (not_isElliptic_iff.1 nonelliptic z v fixed).symm
  -- The translates of a small disc `d` are the sheets.
  refine ⟨hp, forall_mem_range.2 fun z ↦ ?_, rfl⟩
  obtain ⟨N, hN, injOn⟩ := injective z
  obtain ⟨d, hd, disc, rfl, small⟩ := exists_disc hN
  have embedding : IsOpenEmbedding (p ∘ d) := (hp.comp hd).isOpenEmbedding
    fun v w eq ↦ disc.injective (injOn (small v) (small w) eq)
  refine .of_lifts hp.continuous (isLocallyInjective_iff_nhds.2 injective) embedding
    (fun x v eq ↦ ?_) .I
  obtain ⟨γ, deck, -, rfl⟩ := orbits (d v) x eq.symm
  exact ⟨⟨(γ • d ·), hd.continuous.const_smul γ⟩, funext fun v ↦ deck _, rfl⟩
