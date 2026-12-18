import Lib.Complex.Uniformization.Parametrization

/-!
# Fuchsian uniformisation of a curve, normalised at a cusp

Let `x` be a place of a function field over `ℂ` with a uniformiser `t`, and let `Y` be a set of
other points of the curve. A *uniformisation* (`IsUniformization`) is a covering of `Y` by the upper
half plane, with the `q`-expansions of the functions at the cusp `∞`, which lies over `x`. Two
coverings of this kind differ by a real translation, so `Y` and the direction of `t` determine the
map (`IsUniformization.unique`). If `Y` has a finite complement, it exists unless `Y` contains
arbitrarily large discs about `x` (`exists_isUniformization_or_containsDisc`), as the loop round a
puncture is parabolic. The horoball of height one is an embedded disc. By the Schwarz–Pick lemma a
point that lies deep in a puncture is high at some cusp (`IsHolomorphicCovering.notMem_image`).
Where the heights are bounded, this bounds the first coordinate of a plane model in terms of its
equation and of a bound for this coordinate outside `Y` (`IsWeierstrassPair.norm_fst_le`). `Kernel`
lets the curve vary.

Reference: Farkas, Kra, Riemann Surfaces, 1992, IV.5 and IV.6.
-/

open Complex Filter Function LaurentSeries Matrix.SpecialLinearGroup Metric Set Topology Weierstrass
open UpperHalfPlane hiding I im re
open Function.Periodic (qParam)
open scoped ContDiff LaurentSeries Manifold MatrixGroups Pointwise Real

noncomputable section

section Surface

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] {Y : Set T} {p d : ℍ → T}
  (hp : IsHolomorphicCovering p Y)
include hp

theorem IsHolomorphicCovering.comp_smul (γ : SL(2, ℝ)) : IsHolomorphicCovering (p <| γ • ·) Y :=
  hp.comp_homeomorph (.smul γ) (contMDiff_specialLinearGroup_smul γ)

/-- **The width of a cusp.** Let the covering `p` have the real period `m ≠ 0`. After a change of
the variable by some `σ` in `SL(2, ℝ)` that multiplies imaginary parts by at most `|m|`, its deck
group has a cusp of width one at `∞` (`Subgroup.HasWidthOneCusp`). -/
theorem IsHolomorphicCovering.exists_hasWidthOneCusp {m : ℝ} (ne : m ≠ 0)
    (period : translation m ∈ deckGroup p) : ∃ σ : SL(2, ℝ),
      (deckGroup (p <| σ • ·)).HasWidthOneCusp ∧ ∀ z : ℍ, (σ • z).im ≤ |m| * z.im := by
  -- The periods form a group `S`. None is small and positive, as `p` is injective near `i`.
  let S := (deckGroup p).toAddSubgroup.comap translation.toAddMonoidHom
  obtain ⟨N, hN, once⟩ := isLocallyInjective_iff_nhds.1 hp.isLocalHomeomorph.isLocallyInjective .I
  obtain ⟨ε, pos, small⟩ := Metric.mem_nhds_iff.1 hN
  have gap : Disjoint (S : Set ℝ) (Ioo 0 ε) := Set.disjoint_left.2 fun s hs mem ↦ by
    have near : dist (s +ᵥ .I : ℍ) .I < ε :=
      (dist_vadd_le ..).trans_lt (by simpa [abs_of_pos mem.1] using mem.2)
    have fixed : s +ᵥ .I = (.I : ℍ) := once (small near) (mem_of_mem_nhds hN) (by simpa using hs .I)
    simpa [mem.1.ne'] using congr(($fixed).re)
  -- So there is a least positive period `a`, and the periods are its multiples.
  obtain ⟨a, ⟨mem, a_pos⟩, least⟩ := S.exists_isLeast_pos (fun bot ↦ ne (bot.le period)) pos gap
  have periods {s : ℝ} : a * s ∈ S ↔ ∃ n : ℤ, s = n := by
    simp [← S.zmultiples_eq_of_isLeast_mem_and_pos ⟨⟨mem, a_pos⟩, least⟩,
      AddSubgroup.mem_zmultiples_iff, mul_comm a, a_pos.ne', eq_comm]
  -- The dilation by `a` divides the periods by `a`.
  let σ := toSL2R ⟨⟨0, a⟩, a_pos⟩
  have dilates (s : ℝ) (z : ℍ) : translation (a * s) • σ • z = σ • translation s • z :=
    UpperHalfPlane.ext (by simp [σ, coe_toSL2R_smul, mul_add])
  have scaled {s : ℝ} : a * s ∈ S ↔ translation s ∈ deckGroup (p <| σ • ·) :=
    (MulAction.surjective σ).forall.trans (by simp [deckGroup, ← dilates, -translation_smul])
  have height (z : ℍ) : (σ • z).im ≤ |m| * z.im := by
    simpa [← coe_im (σ • z), σ, coe_toSL2R_smul, z.im_pos] using
      least ⟨abs_mem_iff.2 period, abs_pos.2 ne⟩
  exact ⟨σ, ⟨scaled.symm.trans periods, (hp.comp_smul σ).not_isElliptic⟩, height⟩

/-- Let the deck groups of two coverings of `Y` have cusps of width one. If the coverings have the
same value at two points above the height one, then they and these points differ by a real
translation. -/
theorem IsHolomorphicCovering.exists_comp_vadd_eq {p'} (hp' : IsHolomorphicCovering p' Y)
    (cusp : (deckGroup p).HasWidthOneCusp) (cusp' : (deckGroup p').HasWidthOneCusp) {z z' : ℍ}
    (eq : p z = p' z') (high : 1 < z.im) (high' : 1 < z'.im) :
    ∃ θ : ℝ, θ +ᵥ z' = z ∧ p ∘ (θ +ᵥ ·) = p' := by
  -- They differ by a Möbius map `γ`. Both `γ` and `1` are scaling matrices for `p'`.
  obtain ⟨γ, rfl, comp_eq : ∀ w, p (γ • w) = p' w⟩ := hp.exists_smul_eq hp' eq
  rw [deckGroup_eq_conj_smul comp_eq] at cusp
  obtain ⟨θ, translates⟩ : ∃ θ : ℝ, ∀ w : ℍ, γ • w = θ +ᵥ w := by
    simpa using Subgroup.exists_smul_eq_vadd_of_one_lt_im (g := 1) (by simpa) cusp
      (by simpa using one_lt_mul_of_lt_of_le high high'.le)
  exact ⟨θ, (translates z').symm, funext (by simp [← comp_eq, translates])⟩

/-- Let the deck group of a covering have a cusp of width one. The points of a fibre above the
height one lie on one horizontal line. -/
theorem IsHolomorphicCovering.im_eq_of_one_lt (cusp : (deckGroup p).HasWidthOneCusp) ⦃z z' : ℍ⦄
    (eq : p z = p z') (high : 1 < z.im) (high' : 1 < z'.im) : z.im = z'.im := by
  obtain ⟨θ, rfl, -⟩ := hp.exists_comp_vadd_eq hp cusp cusp eq high high'
  simp

variable (hd : IsPuncturedDiscIn Y d)
include hd

/-- **Normal form at a puncture.** Let the half plane cover the set `Y`, and let `d` be a puncture
of `Y`. Then `d = F ∘ φ` for a covering `F` of `Y` whose deck group has a cusp of width one and a
map `φ` with `im (φ w) ≥ im w`. -/
theorem IsHolomorphicCovering.exists_comp_eq : ∃ (F : ℍ → T) (φ : ℍ → ℍ),
    (IsHolomorphicCovering F Y ∧ (deckGroup F).HasWidthOneCusp) ∧ F ∘ φ = d ∧
      ∀ w, w.im ≤ (φ w).im := by
  -- Lift the puncture to `ψ`. The deck transformation `δ` that takes `ψ i` to `ψ (i + 1)` does the
  -- same at each point, as lifts are unique.
  obtain ⟨ψ, hψ, lifts⟩ := hp.exists_forall_apply_eq hd.contMDiff hd.mem
  have closed (w) : p (ψ ((1 : ℝ) +ᵥ w)) = p (ψ w) := by rw [lifts, lifts, hd.periodic]
  obtain ⟨δ, base, deck⟩ := hp.exists_smul_eq hp (closed .I)
  have continuous := hψ.continuous
  have turn : ∀ w, ψ ((1 : ℝ) +ᵥ w) = δ • ψ w :=
    hp.eq_of_apply_eq (by fun_prop) (by fun_prop) (by simp [deck, closed]) base.symm
  -- It moves the lift of a high point very little, so it is conjugate to a translation by `m`.
  have slow (ε) (pos : 0 < ε) : ∃ z : ℍ, dist (δ • z) z ≤ ε := by
    use ψ ⟨⟨0, ε⁻¹⟩, inv_pos.2 pos⟩
    grw [← turn, hψ.schwarz_pick, dist_vadd_le]
    simp
  obtain ⟨γ, m, conj : ∀ z : ℍ, δ • γ • z = γ • (m +ᵥ z)⟩ :=
    exists_conj_eq_translation (hp.not_isElliptic deck) slow
  -- After the conjugation the lift `φ` has `φ (w + 1) = φ w + m`, so `m ≠ 0`.
  let F (z : ℍ) := p (γ • z)
  let φ (w) := γ⁻¹ • ψ w
  have hF : IsHolomorphicCovering F Y := hp.comp_smul γ
  have hφ : CMDiff ω φ := (contMDiff_specialLinearGroup_smul γ⁻¹).comp hψ
  replace turn (w) : φ ((1 : ℝ) +ᵥ w) = m +ᵥ φ w := by
    simp [φ, inv_smul_eq_iff, ← conj, turn]
  obtain rfl : F ∘ φ = d := funext (by simp [F, φ, lifts])
  have ne : m ≠ 0 := hd.ne_zero_of_comp hF.contMDiff.continuous hF.mem hφ turn
  -- Scale the cusp to the width one.
  obtain ⟨σ, cusp, le⟩ := hF.exists_hasWidthOneCusp ne fun z ↦ by simp [F, ← conj, deck]
  have above (w : ℍ) : |m| * w.im ≤ |m| * (σ⁻¹ • φ w).im :=
    (hφ.abs_mul_im_le turn w).trans (by simpa using le (σ⁻¹ • φ w))
  exact ⟨_, (σ⁻¹ • φ ·), ⟨hF.comp_smul σ, cusp⟩, funext (by simp),
    fun w ↦ le_of_mul_le_mul_left (above w) (abs_pos.2 ne)⟩

/-- **Thick points are not deep in a puncture.** A point of height at most `η` at all cusps does not
lie over the part `im w > η` of a puncture. -/
theorem IsHolomorphicCovering.notMem_image {η z} (thick : z ∈ (deckGroup p).thickPart η) :
    p z ∉ d '' {w | η < w.im} := by
  -- Let `z` lie over `d w`. In the normal form it is the point `φ w`, which lies above `w`.
  rintro ⟨w, high, eq⟩
  obtain ⟨F, φ, ⟨hF, cusp⟩, rfl, above⟩ := hp.exists_comp_eq hd
  obtain ⟨g, moves : g • z = φ w, comp_eq⟩ := hF.exists_smul_eq hp eq
  refine (thick g ?_).not_gt (high.trans_le (by simp [moves, above]))
  rwa [← deckGroup_eq_conj_smul comp_eq]

omit hd in
/-- **Thick points are far from a removed point.** Let the holomorphic map `e` on the half plane
leave `Y` exactly at `u`. Let a point `z` over `e y` have height at most `η` at all cusps of the
deck group of `p` (`Subgroup.thickPart`). Then the hyperbolic distance from `y` to `u`, which is
`dist` on `ℍ`, is at least `exp (-2 π η)`. -/
theorem IsHolomorphicCovering.exp_le_dist [T2Space T] {e : ℍ → T} (he : CMDiff ω e) {u y : ℍ}
    (mem_iff : ∀ y, e y ∈ Y ↔ y ≠ u) {η z} (thick : z ∈ (deckGroup p).thickPart η)
    (same : e y = p z) : (-2 * π * η).exp ≤ dist y u := by
  -- Take the Cayley transform centred at `u` as the coordinate `exp (2 π i w)`. This defines a map
  -- `ψ` that is periodic, omits `u` and tends to it. So `e ∘ ψ` is a puncture.
  obtain ⟨ψ, hψ, eq : ∀ w, u.cayley (ψ w) = w.nome⟩ :=
    contMDiff_nome.exists_cayley_eq (norm_qParam_lt_one 1) u
  have periodic (w) : ψ ((1 : ℝ) +ᵥ w) = ψ w := u.cayley_injective (by simp [eq])
  have centre : Tendsto ψ atImInfty (𝓝 u) := u.isOpenEmbedding_cayley.tendsto_nhds_iff.2
    (by simpa [comp_def, eq] using tendsto_nome.mono_right nhdsWithin_le_nhds)
  have puncture : IsPuncturedDiscIn Y (e ∘ ψ) :=
    { contMDiff := he.comp hψ
      periodic w := congrArg e (periodic w)
      mem w := by simp [mem_iff, ← cayley_eq_zero_iff (z := ψ w), eq]
      eventually_notMem hK subset := centre <| he.continuous.tendsto u <|
        hK.isClosed.compl_mem_nhds fun mem ↦ (mem_iff u).1 (subset mem) rfl }
  -- The point `y` is `ψ w` for some `w`, which is not above the height `η`.
  have ne : y ≠ u := (mem_iff y).1 (same ▸ hp.mem z)
  obtain ⟨w, hw : w.nome = u.cayley y⟩ :=
    range_nome.ge ⟨u.cayley_mem_ball y, cayley_eq_zero_iff.not.2 ne⟩
  obtain rfl : ψ w = y := u.cayley_injective ((eq w).trans hw)
  have low : w.im ≤ η := not_lt.1 fun high ↦ hp.notMem_image puncture thick ⟨w, high, same⟩
  calc (-2 * π * η).exp ≤ ‖u.cayley (ψ w)‖ := by
        simpa [eq, norm_nome, ← Real.exp_neg, Real.pi_pos] using low
    _ ≤ dist (ψ w) u := (norm_cayley_le ..).trans (half_le_self dist_nonneg)

end Surface

/-! ### Uniformisations -/

namespace Curve.Place

open ComplexPoint

variable {L : Type} [Field L] [Algebra ℂ L] [IsFunctionField ℂ L] {x : Place ℂ L} {t t' : L}
  {κ : L →ₐ[ℂ] ℂ⸨X⸩} {F F' : ℍ → x.AffinePoint} {Y : Set x.AffinePoint}

variable (t F Y) in
/-- `F` is the uniformisation of the set `Y` of points of the curve with the tangent direction `t`
at `x`: a holomorphic covering of `Y` by the half plane along which the functions have expansions in
`q = exp (2 π i z) = r t + ⋯` with `r > 0`. The model is a modular curve with its `q`-expansions. -/
structure IsUniformization : Prop extends IsHolomorphicCovering F Y where
  /-- The parameter `q` is a positive multiple of `t`, to first order. -/
  along : ∃ r > (0 : ℝ), ∃ κ, IsParametrization ((r : ℂ) • t) κ F

namespace IsUniformization

variable (hF : IsUniformization t F Y)
include hF

/-- If `F` and its translate `z ↦ F (z + θ)` by a real number `θ` are uniformisations for the same
uniformiser `t`, then `θ` is an integer. -/
theorem exists_eq_intCast_of_comp_vadd {θ : ℝ} (hF' : IsUniformization t (F ∘ (θ +ᵥ ·)) Y) :
    ∃ n : ℤ, θ = n := by
  -- The translation rotates the disc by a number `ζ`. This is the positive number `r / r'`, so it
  -- is one.
  obtain ⟨r, pos, κ, along⟩ := hF.along
  obtain ⟨r', pos', κ', along'⟩ := hF'.along
  let ζ := qParam 1 θ
  have modulus : ‖ζ‖ = 1 := by simp [ζ, Periodic.norm_qParam]
  have ratio : r = ζ * r' := along.scale_eq (nome_vadd θ) along'
  obtain rfl : r = r' := by simpa [modulus, abs_of_pos, pos, pos'] using congr(‖$ratio‖)
  have integer : ∃ n : ℤ, (θ : ℂ) = n := by
    simpa [pos.ne', ζ, qParam, exp_eq_one_iff, mul_comm _ (θ : ℂ)] using ratio
  exact_mod_cast integer

/-- The deck group of a uniformisation has a cusp of width one at infinity. -/
theorem hasWidthOneCusp : (deckGroup F).HasWidthOneCusp := by
  obtain ⟨_, -, _, along⟩ := hF.along
  refine ⟨fun {θ} ↦ ⟨fun mem ↦ ?_, ?_⟩, hF.not_isElliptic⟩
  · -- The translate by a period `θ` is `F` itself.
    have period : F ∘ (θ +ᵥ ·) = F := by simpa using! funext mem
    exact hF.exists_eq_intCast_of_comp_vadd (by rwa [period])
  · -- The translation by an integer does not change `q`.
    rintro ⟨n, rfl⟩ z
    exact AlgHom.ext (by simp [← along.eval_nome, qParam, mul_comm _ (n : ℂ)])

/-- The horoball `im z > 1` about the cusp `∞` gives an embedded disc in `Y`. If
`exp (2 π i z) = t' + ⋯`, its coordinate is `exp (2 π i (z - i)) = exp (2 π) t' + ⋯`. -/
theorem containsDisc (along : IsParametrization t' κ F) : ContainsDisc Y ((nome .I)⁻¹ • t') := by
  -- The disc is `z ↦ F (i + z)`.
  obtain ⟨κ', restricted⟩ := along.comp_mul (nome_shift .I)
  refine ⟨F ∘ shift .I, κ', ⟨restricted, fun z w eq ↦ ?_⟩, range_subset_iff.2 fun z ↦ hF.mem _⟩
  -- The points `i + z` and `i + w` of one fibre have one height, as both heights exceed one.
  have high (z : ℍ) : 1 < (shift .I z).im := by simp [im_pos]
  exact add_left_cancel (hF.im_eq_of_one_lt hF.hasWidthOneCusp eq (high z) (high w))

/-- Dividing the uniformiser `t` by `exp ζ` turns its direction by the angle `-im ζ`. The
uniformisation for the new direction is the old one after the translation by `im ζ / 2 π`. -/
theorem inv_exp_smul (ζ : ℂ) :
    IsUniformization ((exp ζ)⁻¹ • t) (F <| translation (ζ.im / (2 * π)) • ·) Y := by
  -- The translation `δ` multiplies the nome by `exp (i im ζ) = exp ζ / exp (re ζ)`. So it turns the
  -- tangent `r t` into a positive multiple of `t / exp ζ`.
  obtain ⟨r, pos, κ, along⟩ := hF.along
  set δ := translation (ζ.im / (2 * π))
  have turns (z : ℍ) : (δ • z).nome = exp ζ / exp ζ.re * z.nome := by
    have angle : ζ - ζ.re = ζ.im * I := by simp [Complex.ext_iff]
    simp [δ, qParam, ← exp_sub, angle, mul_right_comm _ I, mul_div_cancel₀]
  obtain ⟨κ', rotated : IsParametrization ((exp ζ / exp ζ.re)⁻¹ • (r : ℂ) • t) κ' (F ∘ (δ • ·))⟩ :=
    along.comp_mul turns
  exact ⟨hF.comp_smul δ, ζ.re.exp * r, by positivity, κ',
    by simpa [smul_smul, div_mul_eq_mul_div, -Complex.coe_smul] using! rotated⟩

/-- **Uniqueness.** The set `Y` and the direction of `t` determine the uniformisation. -/
theorem unique (hF' : IsUniformization t F' Y) : F = F' := by
  obtain ⟨_, -, _, along⟩ := hF.along
  obtain ⟨_, -, _, along'⟩ := hF'.along
  -- Near the centre `F` leaves the compact complement of the disc `im z > 1` of `F'`. So the two
  -- coverings have a common value at high points, and differ by a translation.
  have far := along.tendsto_cocompact.eventually (along'.isCompact_compl .I).compl_mem_cocompact
  obtain ⟨u, ⟨_, high', eq⟩, high⟩ : ∃ u, F u ∈ F' '' {z | 1 < z.im} ∧ 1 < u.im := by
    simpa using (far.and (tendsto_comap.eventually_gt_atTop 1)).exists
  obtain ⟨θ, -, rfl : F' ∘ (θ +ᵥ ·) = F⟩ := hF'.exists_comp_vadd_eq hF.1 hF'.hasWidthOneCusp
    hF.hasWidthOneCusp eq high' high
  -- It is the translation by an integer, which is a period.
  have period : translation θ ∈ deckGroup F' :=
    hF'.hasWidthOneCusp.translation_mem_iff.2 (hF'.exists_eq_intCast_of_comp_vadd hF)
  simpa using! funext period

/-- If `Y` has a finite complement, some deck transformation has a positive lower left entry, so it
moves the cusp `∞`. -/
theorem exists_lowerLeft_pos (finite : Yᶜ.Finite) : ∃ γ ∈ deckGroup F, 0 < γ 1 0 := by
  -- Otherwise the deck transformations are real translations. So `F` is an embedded disc, and
  -- such a disc omits infinitely many points.
  obtain ⟨r, -, κ, along⟩ := hF.along
  by_contra! nonpos
  have disc : IsEmbeddedDisc ((r : ℂ) • t) κ F := by
    refine ⟨along, fun z w eq ↦ ?_⟩
    obtain ⟨γ, rfl, deck⟩ := hF.exists_smul_eq hF.toIsHolomorphicCovering eq
    have zero : γ 1 0 = 0 := (nonpos γ deck).antisymm
      (by simpa [Matrix.adjugate_fin_two] using nonpos _ (inv_mem deck))
    have cusp := hF.hasWidthOneCusp
    obtain ⟨θ, translates : ∀ z, γ • z = θ +ᵥ z⟩ :=
      cusp.exists_smul_eq_vadd (by rwa [Subgroup.conj_smul_eq_self_of_mem deck]) zero
    simp [translates]
  exact disc.infinite_compl_range (by rwa [hF.range_eq])

end IsUniformization

/-- **Bounded equations give bounded functions.** Let `c` have a pole of order `q`, let `ρ ≥ 1` be
at least nine times the sum of the moduli of the coefficients of the equation of `(c, a)`, and let
`‖c‖ ≤ ρ` outside `Y`. If `p` covers `Y`, then `‖c‖ ≤ (ρ exp (2 π η)) ^ q` at the image of each
point whose heights at the cusps are at most `η`. -/
theorem IsWeierstrassPair.norm_fst_le {q k : ℕ} {c a : x.affineRing} {e : Term q k → ℂ}
    (pair : x.IsWeierstrassPair t c a e) {ρ : ℝ} (one_le : 1 ≤ ρ) (small : 9 * ∑ p, ‖e p‖ ≤ ρ)
    (outside : ∀ P ∉ Y, ‖P c‖ ≤ ρ) {p} (hp : IsHolomorphicCovering p Y) {η z} (pos : 0 < η)
    (thick : z ∈ (deckGroup p).thickPart η) : ‖p z c‖ ≤ (ρ * (2 * π * η).exp) ^ q := by
  -- Apply the maximum principle to `nome ^ q * c` off the disc `d` of the equation.
  obtain ⟨ι, d, hd, mem, value : ∀ w, ‖d w c‖ = (ρ / ‖w.nome‖) ^ q⟩ :=
    pair.exists_isParametrization_mapsTo one_le small outside
  have off_disc : p z ∉ d '' {w | η < w.im} := hp.notMem_image (hd.isPuncturedDiscIn mem) thick
  have weighted (w : ℍ) (_ : η < w.im) : ‖w.nome ^ (q : ℤ) * d w c‖ ≤ ρ ^ q := by
    simp [value, _root_.div_pow, mul_div_cancel₀]
  let u : ℍ := ⟨⟨0, η⟩, pos⟩
  have maximum : ‖u.nome ^ (q : ℤ) * p z c‖ ≤ ρ ^ q :=
    hd.norm_zpow_mul_le (u := u) weighted off_disc
  have radius : ‖u.nome‖ = (2 * π * η).exp⁻¹ := norm_nome u
  simpa [radius, mul_pow, inv_mul_le_iff₀', Real.exp_pos] using maximum

/-- **A curve covered by the plane contains large discs.** Let `t` be a uniformiser at `x`, and let
the plane cover the complement `Y` of a finite set. Then for arbitrarily small `μ` the set `Y`
contains the punctured unit disc of a local coordinate `μ t + ⋯` at `x` (`ContainsDisc`). Measured
by `t`, this disc has about the radius `1 / |μ|`. -/
theorem zero_mem_closure_containsDisc_of_plane (ht : x.ord t = 1) (finite : Yᶜ.Finite)
    {p : ℂ → _} (hp : IsHolomorphicCovering p Y) :
    0 ∈ closure {μ : ℂ | ContainsDisc Y (μ • t)} := by
  -- A map with the period one covers `Y' = Y` or `Y` less a point.
  obtain ⟨Y', subset : Y' ⊆ Y, finite : Y'ᶜ.Finite, p, hp, period⟩ := hp.exists_periodic finite
  -- The image of the real line is compact, so a disc `d` in `Y'` misses it. Lift it to the plane.
  have line : IsCompact (range fun s : ℝ ↦ p s) := Periodic.compact_of_continuous
    (fun s ↦ by simp [period _]) one_ne_zero (hp.contMDiff.continuous.comp continuous_ofReal)
  obtain ⟨_, ι, d, hd, off⟩ := exists_isParametrization_mem (Y := Y' \ range fun s : ℝ ↦ p s)
    (by simpa [compl_sdiff] using line.union finite.isCompact)
  have puncture : IsPuncturedDiscIn Y' d := hd.isPuncturedDiscIn (off · |>.1)
  obtain ⟨f, φ, ⟨hf, periodic : Periodic f 1⟩, rfl : (f <| φ ·) = d, above⟩ :=
    hp.exists_lift_of_plane period puncture (off · |>.2)
  -- The maps `F v z = f (z - v)` have horizontal fibres and the period one, and `f ∘ φ` is
  -- `F v (v + φ)`. So they are embedded discs.
  let F (v z : ℍ) := f (z - v)
  have level (v z w) (same : F v z = F v w) : z.im = w.im := by
    simpa [sub_eq_zero] using hf.im_eq_zero_of_periodic periodic puncture (hf.periodic same)
  have along (v) : ∃ (μ : ℂ) (κ' : _), IsParametrization (μ • t) κ' (F v) := by
    rw [show (f <| φ ·) = F v ∘ v.shift ∘ φ from funext (by simp [F])] at hd
    have higher (w) : w.im ≤ (v.shift (φ w)).im := le_add_of_nonneg_of_le v.im_pos.le (above w)
    have holomorphic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (F v) :=
      hf.contMDiff.comp (contMDiff_coe.sub contMDiff_const)
    have turn (z) : F v ((1 : ℝ) +ᵥ z) = F v z := by
      simp [F, add_comm, add_sub_right_comm, periodic _]
    exact hd.of_comp higher holomorphic turn (fun _ _ same _ _ ↦ level v _ _ same) ht
  choose μ κ' along using along
  -- The disc `F (v + i)` extends `F i`, which fixes its scale. It tends to zero as `v → i ∞`.
  have scale (v : ℍ) : μ (v.shift .I) = v.nome * μ .I :=
    (along _).scale_eq v.nome_shift (by simpa [comp_def, F] using along .I)
  have discs (v) : ContainsDisc Y (μ v • t) :=
    ⟨F v, κ' v, ⟨along v, level v⟩, range_subset_iff.2 fun _ ↦ subset (hf.mem _)⟩
  have shrink : Tendsto (fun v : ℍ ↦ μ (v.shift .I)) atImInfty (𝓝 0) := by
    simpa [scale] using (tendsto_nome.mono_right nhdsWithin_le_nhds).mul_const (μ .I)
  exact mem_closure_of_tendsto shrink (.of_forall fun _ ↦ discs _)

/-- **Existence of a uniformisation.** Let `t` be a uniformiser at `x`. Either the complement `Y` of
a finite set has a uniformisation (`IsUniformization`), or it contains arbitrarily large embedded
discs about `x`: the unit discs of local coordinates with the first term `μ t` (`ContainsDisc`), for
arbitrarily small `μ`. -/
theorem exists_isUniformization_or_containsDisc (ht : x.ord t = 1) (finite : Yᶜ.Finite) :
    (∃ F, IsUniformization t F Y) ∨ 0 ∈ closure {μ : ℂ | ContainsDisc Y (μ • t)} := by
  obtain ⟨p : ℍ → _, hp⟩ | ⟨p : ℂ → _, hp⟩ := Place.exists_isHolomorphicCovering finite
  · -- The half plane covers `Y`. Bring the covering into the normal form `F` at a disc `d` in `Y`.
    left
    obtain ⟨_, ι, d, hd, mem⟩ := exists_isParametrization_mem finite.isCompact
    obtain ⟨F, φ, ⟨hF, cusp⟩, rfl : F ∘ φ = d, above : ∀ w, w.im ≤ (φ w).im⟩ :=
      hp.exists_comp_eq (hd.isPuncturedDiscIn mem)
    -- High points of one fibre have one height, so `F` is a parametrisation, with `q = μ t + ⋯`.
    have period (z) : F ((1 : ℝ) +ᵥ z) = F z := by simpa using cusp.translation_mem z
    obtain ⟨μ, κ, hκ : IsParametrization (μ • t) κ F⟩ :=
      hd.of_comp above hF.contMDiff period (hF.im_eq_of_one_lt cusp) ht
    have turned : IsUniformization (μ • t) F Y := ⟨hF, 1, one_pos, κ, by simpa⟩
    -- Write `μ = exp ζ`. A translation turns the direction `μ t` back to `t`.
    have ne : μ ≠ 0 := fun zero ↦ by simpa [zero] using hκ.ord_eq
    obtain ⟨ζ, rfl⟩ : ∃ ζ, exp ζ = μ := ⟨log μ, exp_log ne⟩
    exact ⟨_, by simpa only [inv_smul_smul₀ ne] using turned.inv_exp_smul ζ⟩
  · exact .inr (zero_mem_closure_containsDisc_of_plane ht finite hp)

end Curve.Place
