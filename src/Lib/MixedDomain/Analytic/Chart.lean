import Lib.Lie.ShortGrading.Basic
import Lib.MixedDomain.Hom
import Lib.MixedDomain.Slice.Basic

/-!
# The Harish-Chandra chart of a mixed domain

This file identifies the space `X × V_ℝ × W_ℂ` that uniformises a mixed Shimura variety with a
convex open set in a complex vector space. Here `X` is a hermitian symmetric domain (the *pure*
domain), `V` is the homology of the abelian varieties over it, and `W` that of a torus over these.
The Lie algebra of the group is `P = ℚ w ⊕ 𝔢 ⊕ V ⊕ W`, where `w` defines the weights and `𝔢` acts on
`X`. The Hodge cocharacter `μ p` of a point `p = (y, v, s)` splits `P_ℂ` into the tangent space
`P^{-1}` and the step `F⁰` of the Hodge filtration, and likewise `V_ℂ = V^{-1} ⊕ F⁰ V`.

Fix a point `o`, the centre. The coordinate `o.coord p` of `p` is the unique tangent vector `Z` at
`o` such that `exp (ad Z)` maps `F⁰` at `o` to `F⁰` at `p`. Its component in `𝔢` is the coordinate
of `y` in the pure domain, and its components along the fibres are explicit in `v` and `s`
(`Point.μ_add_coord`). These formulas can be solved for `v` and `s`. So the chart is injective and
has as image a bounded convex domain times a vector space (`Point.image_coord`). It makes weakly
special subdomains linear: for a rational subalgebra `U` normalised by `μ o`, the *slice*
`{p | μ p - μ o ∈ U_ℂ}` contains the points with coordinate in `U_ℂ`
(`IsNormalizedBy.mem_slice_of_coord_mem`), and no others. The chart is used in
`Lib.MixedDomain.Theta.Basic` and gives the complex structure in
`Lib.MixedDomain.Analytic.Holomorphic`.

Reference: Gao, *Towards the André-Oort conjecture for mixed Shimura varieties*, 2017 (arXiv
1310.1302), §4 (Prop. 4.1, Remark 4.2, (4.1)), Lemma 6.2.
-/

open Matrix Complex Module Cocharacter
open HermitianDatum (hodgeCocharacter hodgeCocharacter_apply)

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {U : LieSubalgebra ℚ (M.LieAlg ℚ)} {o p q : M.Point}

variable (M) in
/-- For `o` and `y` in the pure domain, the *abelian fibre projection* is the projection of `V_ℂ`
onto `V^{-1}` at `o` along `F⁰ V` at `y`. It is `-ad ν`, where `ν` is the sum of the cocharacter of
`(o, 0, 0)` and the Harish-Chandra coordinate of `y` at `o`. As this coordinate is bounded, so is
the projection when `y` varies. -/
def abelianFibreProj (o y : Fin n → ℝ) : Matrix (α ⊕ α) (α ⊕ α) ℂ :=
  (1 / 2 : ℂ) • 1 - M.rep ℂ (hodgeCocharacter o + M.pure.harishChandraCoord o y)

/-- The matrix `abelianFibreProj b y` is the projection onto `V^{-1}` at `b` along `F⁰ V` at `y`: it
maps `l` to the only vector of `V^{-1}` that is congruent to `l` modulo `F⁰ V`. -/
theorem abelianFibreProj_mulVec_eq_iff {b y l ζ} (hb : b ∈ M.pure.domain) (hy : y ∈ M.pure.domain) :
    M.abelianFibreProj b y *ᵥ l = ζ ↔ ζ ∈ M.fibreTangent b ∧ l - ζ ∈ M.fibreTangent (-y) := by
  -- The matrix is `1/2 - ρ(ν)`, where `ν ≡ -i b` modulo `𝔭⁻` at `b` and `-ν ≡ i y` modulo `𝔭⁺` at
  -- `y`.
  let ν := hodgeCocharacter b + M.pure.harishChandraCoord b y
  have π_eq : M.abelianFibreProj b y *ᵥ l = (1 / 2 : ℂ) • l - M.rep ℂ ν *ᵥ l := by
    rw [abelianFibreProj, sub_mulVec, smul_mulVec, one_mulVec]
  have mem : M.abelianFibreProj b y *ᵥ l ∈ M.fibreTangent b := π_eq ▸ half_sub_mem_fibreTangent
    (rep_mul_self_of_mem_domain hb) (HermitianDatum.harishChandraCoord_mem_pMinus hy hb) l
  have congruent : l - M.abelianFibreProj b y *ᵥ l ∈ M.fibreTangent (-y) := by
    have plus : hodgeCocharacter y - ν ∈ M.pure.pMinus (-y) :=
      congr(tangent $(map_neg hodgeCocharacter y)).ge
        (HermitianDatum.hodgeCocharacter_sub_mem_pPlus hy hb)
    convert half_sub_mem_fibreTangent (by simpa using rep_mul_self_of_mem_domain hy) plus l using 1
    rw [π_eq, map_neg, neg_add_eq_sub, sub_sub_cancel_left, map_neg, neg_mulVec]
    module
  constructor
  · rintro rfl
    exact ⟨mem, congruent⟩
  · rintro ⟨mem', congruent'⟩
    exact sub_eq_zero.1 <| (disjoint_fibreTangent_neg hb hy).le_bot
      ⟨sub_mem mem mem', by simpa using sub_mem congruent' congruent⟩

namespace Point

/-- The *abelian fibre coordinate* of `p = (y, v, s)`, its holomorphic coordinate along the abelian
fibre in the chart centred at the pure point `o`: the vector `ζ` of `V^{-1}` at `o` that is
congruent to `v` modulo `F⁰ V` at `y`. -/
def abelianFibreCoord (o : Fin n → ℝ) (p : M.Point) : α ⊕ α → ℂ :=
  M.abelianFibreProj o p.y *ᵥ ofReal ∘ p.v

/-- The holomorphic coordinate `σ = s + ψ (v, ζ) / 2` of `p = (y, v, s)` along the torus fibre,
where `ζ` is `abelianFibreCoord`. The exponential of `(ζ, σ)` takes the cocharacter of `(y, 0, 0)`
to that of `p`. -/
def centralCoord (o : Fin n → ℝ) (p : M.Point) : β → ℂ :=
  p.s + (1 / 2 : ℂ) • M.pairing ℂ (ofReal ∘ p.v) (p.abelianFibreCoord o)

/-- The Harish-Chandra coordinate of `p` in the chart centred at `o`: the `Z ∈ P^{-1}` at `o` for
which `exp (ad Z) (μ o) = μ o + Z` lies in `F⁰` at `p`. -/
abbrev coord (o p : M.Point) : M.LieAlg ℂ := harishChandraCoord o.μ p.μ

variable (ho : o ∈ M.domain)
include ho

/-! ### Transversality -/

/-- For `o` and `p` in the domain, the tangent space at `o` meets `F⁰` at `p` only in zero. -/
theorem disjoint_tangent_filtrationZero (hp : p ∈ M.domain) :
    Disjoint (tangent o.μ) (filtrationZero p.μ) := by
  -- A common vector is the translate of some `a`, whose components vanish one after the other.
  refine Submodule.disjoint_def.2 fun Z hZ mem => ?_
  obtain ⟨a, rfl⟩ := (M.expAd (ofReal ∘ p.v) p.s).surjective Z
  obtain ⟨x_mem, v_mem, s_eq⟩ := (expAd_mem_filtrationZero_iff hp).1 mem
  obtain ⟨t_eq, x_tangent, v_tangent⟩ := (mem_tangent_μ_iff ho).1 hZ
  replace t_eq : a.t = 0 := by simpa using t_eq
  have x_eq : a.x = 0 :=
    (M.pure.isTransversal_hodgeCocharacter hp ho).disjoint.le_bot ⟨by simpa using x_tangent, x_mem⟩
  have v_eq : a.v = 0 :=
    (disjoint_fibreTangent_neg ho hp).le_bot ⟨by simpa [t_eq, x_eq] using v_tangent, v_mem⟩
  simp [t_eq, x_eq, v_eq, s_eq]

/-- The cocharacters of any two points of the domain are transversal: both grade `P_ℂ` in degrees
`-1`, `0` and `1`, and the tangent space of each meets `F⁰` of the other only in zero. -/
theorem isTransversal (hp : p ∈ M.domain) : IsTransversal o.μ p.μ where
  left := isShort ho
  right := isShort hp
  disjoint := disjoint_tangent_filtrationZero ho hp
  disjoint' := disjoint_tangent_filtrationZero hp ho

/-- The charts are equivariant: the coordinate of `a • p` at `a • o` is the image of that of `p` at
`o` under the adjoint action of `a`. -/
theorem coord_smul (hp : p ∈ M.domain) (a : M.Aut) :
    (a • o).coord (a • p) = M.adjointRep ℂ a *ᵥ o.coord p := by
  apply (isTransversal ho hp).harishChandraCoord_map (M.adjointRep ℂ a).mulVecLin
    (isTransversal ((a.smul_mem_domain_iff o).2 ho) ((a.smul_mem_domain_iff p).2 hp)) <;>
    simp [a.μ_smul, mulVec_sub, adjointRep_mulVec_lie]

/-! ### The chart in components -/

/-- **The chart in components.** Add the cocharacter of the centre `o` to the coordinate of `p`. The
sum has the coefficient `-1/2` at `w`, and its component in `𝔢` is the cocharacter of `o.y` plus the
coordinate of `p.y`. Its components in `V` and `W` are the holomorphic coordinates
`abelianFibreCoord` and `centralCoord` of `p` along the abelian variety and the torus. -/
theorem μ_add_coord (hp : p ∈ M.domain) :
    o.μ + o.coord p = .mk (-1 / 2) (hodgeCocharacter o.y + M.pure.harishChandraCoord o.y p.y)
      (p.abelianFibreCoord o.y) (p.centralCoord o.y) := by
  -- The right side `a` is the translate of `-w / 2 + ν` by `(v, s)`, so it lies in `F⁰` at `p`. It
  -- differs from `μ o` by a tangent vector at `o`.
  have pure := M.pure.isTransversal_hodgeCocharacter hp ho
  set ν := hodgeCocharacter o.y + M.pure.harishChandraCoord o.y p.y with hν
  set a : M.LieAlg ℂ := .mk (-1 / 2) ν (p.abelianFibreCoord o.y) (p.centralCoord o.y) with ha
  have translate : a = M.expAd (ofReal ∘ p.v) p.s (.mk (-1 / 2) ν 0 0) := by
    ext1 <;> simp [ha, abelianFibreCoord, centralCoord, abelianFibreProj, ← hν, sub_mulVec,
      smul_mulVec, neg_div]
  have tangent : a - o.μ ∈ tangent o.μ := (mem_tangent_μ_iff ho).2 ⟨by simp [ha],
    by simpa [ha, hν, x_μ] using! pure.harishChandraCoord_mem_tangent,
    sub_mem ((abelianFibreProj_mulVec_eq_iff ho hp).1 rfl).1 (v_μ_mem_fibreTangent ho)⟩
  have filtration : a ∈ filtrationZero p.μ := by
    rw [translate, expAd_mem_filtrationZero_iff hp]
    exact ⟨pure.add_harishChandraCoord_mem_filtrationZero, zero_mem _, rfl⟩
  rw [← eq_sub_iff_add_eq', (isTransversal ho hp).harishChandraCoord_eq_iff, add_sub_cancel]
  exact ⟨tangent, filtration⟩

/-- The component in `𝔢` of the coordinate of `p` at `o` is the Harish-Chandra coordinate of `p.y`
at `o.y` in the pure domain. -/
theorem x_harishChandraCoord (hp : p ∈ M.domain) :
    (o.coord p).x = M.pure.harishChandraCoord o.y p.y :=
  add_left_cancel congr($(μ_add_coord ho hp).x)

section Components

omit ho
variable {b : Fin n → ℝ} (hb : b ∈ M.pure.domain) (hp : p ∈ M.domain)
include hb hp

/-- **The chart centred at `(b, 0, 0)`.** The components in `𝔢`, `V` and `W` of the coordinate of
`p` are the Harish-Chandra coordinate of `p.y` at `b`, `p.abelianFibreCoord b` and
`p.centralCoord b`. -/
theorem coord_mk_zero : (mk b 0 0).coord p =
    .mk 0 (M.pure.harishChandraCoord b p.y) (p.abelianFibreCoord b) (p.centralCoord b) := by
  rw [eq_sub_of_add_eq' (μ_add_coord (o := mk b 0 0) hb hp)]
  ext1 <;> simp [μ, hodgeCocharacter_apply]

/-- The coordinate `ζ = p.abelianFibreCoord b` of `p = (y, v, s)` along the abelian fibre is
congruent to `v` modulo `F⁰ V` at `y`, so it determines `v = Re ζ - 2 ρ(y) Im ζ`. -/
theorem v_eq_re_sub_im :
    p.v = re ∘ p.abelianFibreCoord b - (2 : ℝ) • M.rep ℝ p.y *ᵥ im ∘ p.abelianFibreCoord b :=
  (ofReal_sub_mem_fibreTangent_neg_iff hp).1 ((abelianFibreProj_mulVec_eq_iff hb hp).1 rfl).2

/-- **Change of centre.** The projection onto `V^{-1}` at `c` along `F⁰ V` maps the coordinate of
`p` along the abelian fibre in the chart centred at `b` to that in the chart centred at `c`. -/
theorem abelianFibreProj_mulVec_abelianFibreCoord {c} (hc : c ∈ M.pure.domain) :
    M.abelianFibreProj c p.y *ᵥ p.abelianFibreCoord b = p.abelianFibreCoord c := by
  -- Both coordinates are congruent to `v`.
  obtain ⟨-, at_b⟩ := (abelianFibreProj_mulVec_eq_iff (ζ := p.abelianFibreCoord b) hb hp).1 rfl
  obtain ⟨mem, at_c⟩ := (abelianFibreProj_mulVec_eq_iff (ζ := p.abelianFibreCoord c) hc hp).1 rfl
  exact (abelianFibreProj_mulVec_eq_iff hc hp).2 ⟨mem, by simpa using sub_mem at_c at_b⟩

/-- The imaginary part of `p.abelianFibreCoord b` is the image of its real part under `2 rep b`, as
this vector lies in `V^{-1}` at `b`. -/
theorem im_abelianFibreCoord :
    im ∘ p.abelianFibreCoord b = (2 : ℝ) • M.rep ℝ b *ᵥ re ∘ p.abelianFibreCoord b :=
  (mem_fibreTangent_iff_re (rep_mul_self_of_mem_domain hb)).1
    ((abelianFibreProj_mulVec_eq_iff hb hp).1 rfl).1

/-- For `p = (y, v, s)`, the real part `t` of `p.abelianFibreCoord b` satisfies
`H_y (v - t) = H_b t`, where `H_y` is the matrix of the Hodge form of `V_ℝ` at `y`. -/
theorem fibreHodgeForm_mulVec_sub_re : M.fibreHodgeForm p.y *ᵥ (p.v - re ∘ p.abelianFibreCoord b) =
    M.fibreHodgeForm b *ᵥ re ∘ p.abelianFibreCoord b := by
  -- We have `v - t = -4 ρ(y) ρ(b) t`, and `ρ(y)² = -1/4`.
  have rep_eq : M.rep ℝ p.y *ᵥ (p.v - re ∘ p.abelianFibreCoord b) =
      M.rep ℝ b *ᵥ re ∘ p.abelianFibreCoord b := by
    rw [v_eq_re_sub_im hb hp, im_abelianFibreCoord hb hp, sub_sub_cancel_left,
      mulVec_neg, mulVec_smul,
      mulVec_mulVec, rep_mul_self_of_mem_domain hp, smul_mulVec, one_mulVec]
    module
  simp only [fibreHodgeForm, ← mulVec_mulVec, rep_eq]

end Components

/-! ### The inverse of the chart -/

omit ho in
/-- The inverse of the chart along a fibre: the point `(y, v, s)` whose coordinates
`abelianFibreCoord` and `centralCoord` are the components `ζ = a.v` and `σ = a.s`, if `ζ` lies in
`V^{-1}` at the centre of the chart. It has
`v = Re ζ - 2 ρ(y) Im ζ`, the real vector congruent to `ζ` modulo `F⁰ V` at `y`, and
`s = σ - ψ (v, ζ) / 2`. -/
def ofFibreCoords (y : Fin n → ℝ) (a : M.LieAlg ℂ) : M.Point :=
  let v := re ∘ a.v - (2 : ℝ) • M.rep ℝ y *ᵥ im ∘ a.v
  mk y v (a.s - (1 / 2 : ℂ) • M.pairing ℂ (ofReal ∘ v) a.v)

/-- **The image of the chart** centred at `o` consists of the tangent vectors at `o` whose component
in `𝔢` has spectral norm less than one. -/
theorem image_coord :
    o.coord '' M.domain = {Z ∈ tangent o.μ | M.pure.spectralNorm o.y Z.x < 1} := by
  ext Z
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Set.mem_ofPred, x_harishChandraCoord ho hp]
    exact ⟨(isTransversal ho hp).harishChandraCoord_mem_tangent,
      HermitianDatum.spectralNorm_harishChandraCoord_lt_one hp ho⟩
  · rintro ⟨hZ, lt⟩
    obtain ⟨t_eq, x_mem, v_mem⟩ := (mem_tangent_μ_iff ho).1 hZ
    obtain ⟨y, hy, pure⟩ := (HermitianDatum.image_harishChandraCoord ho).ge ⟨x_mem, lt⟩
    -- Over the pure point `y` with the coordinate `Z.x`, take the point `p` whose coordinates along
    -- the fibres are those of `μ o + Z`. Then `μ o + o.coord p = μ o + Z` in each component.
    let p := ofFibreCoords y (o.μ + Z)
    have fibre : p.abelianFibreCoord o.y = (o.μ + Z).v := (abelianFibreProj_mulVec_eq_iff ho hy).2
      ⟨add_mem (v_μ_mem_fibreTangent ho) v_mem, (ofReal_sub_mem_fibreTangent_neg_iff hy).2 rfl⟩
    refine ⟨p, hy, add_left_cancel (a := o.μ) ?_⟩
    rw [μ_add_coord (p := p) ho hy, centralCoord, fibre]
    ext1 <;> simp [p, ofFibreCoords, t_eq, x_μ, pure]

/-- **The inverse of the chart** centred at `o` is real analytic on the image of the chart. -/
theorem exists_leftInvOn_coord : ∃ g : M.LieAlg ℂ → M.Point,
    AnalyticOnNhd ℝ g (o.coord '' M.domain) ∧ Set.LeftInvOn g o.coord M.domain := by
  -- The pure point is the Cayley transform of the component in `𝔢`. The components `ζ` and `σ` of
  -- `μ o + Z` then give `v` and `s` by polynomial formulas.
  refine ⟨fun Z => ofFibreCoords (M.pure.cayley o.y Z.x) (o.μ + Z),
    Set.forall_mem_image.2 fun p hp => ?analytic, fun p hp => ?inverse⟩
  case inverse =>
    simp only [ofFibreCoords, x_harishChandraCoord ho hp, μ_add_coord ho hp, LieAlg.v_mk,
      HermitianDatum.cayley_harishChandraCoord hp ho, ← v_eq_re_sub_im ho hp]
    ext1 <;> simp [centralCoord]
  have pure : AnalyticAt ℝ (fun Z : M.LieAlg ℂ => M.pure.cayley o.y Z.x) (o.coord p) :=
    (HermitianDatum.analyticAt_cayley hp ho).comp_of_eq
      ((LieAlg.x.restrictScalars ℝ).toContinuousLinearMap.analyticAt (o.coord p))
      (x_harishChandraCoord ho hp)
  have polynomial : ContDiff ℝ ⊤ fun w : _ × M.LieAlg ℂ =>
      (w.1, ((ofFibreCoords w.1 w.2).v ·), ((ofFibreCoords w.1 w.2).s ·)) := by
    simp only [ofFibreCoords, v_mk, s_mk, Pi.sub_apply, Pi.smul_apply,
      Function.comp_apply, pairing_apply, rep_apply, mulVec, dotProduct, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, LieAlg.v, LieAlg.s, LinearMap.funLeft_apply, ← reCLM_apply,
      ← imCLM_apply, ← ofRealCLM_apply]
    fun_prop
  exact polynomial.contDiffAt.analyticAt.comp (pure.prod (analyticAt_const.add analyticAt_id))

/-- The chart is injective on the domain. -/
theorem injOn_coord : Set.InjOn o.coord M.domain :=
  let ⟨_, _, inverse⟩ := exists_leftInvOn_coord ho
  inverse.injOn

end Point

/-! ### Slices are linear -/

/-- **Slices are linear.** If `p` normalises `U`, a point of the domain whose coordinate in the
chart centred at `p` lies in `U_ℂ` lies on `slice U p`. The converse holds for all transversal
gradings (`IsTransversal.harishChandraCoord_mem_of_sub_mem`). -/
theorem IsNormalizedBy.mem_slice_of_coord_mem (hU : IsNormalizedBy U p) (hq : q ∈ M.domain)
    (mem : p.coord q ∈ U.complexSpan) : q ∈ slice U p := by
  have chart : IsTransversal p.μ q.μ := Point.isTransversal hU.mem hq
  -- The pure chart puts `q.y` on the pure slice, so below a point `x` of the slice.
  have y_mem : q.y ∈ M.pure.slice (PolarizedMixedDatum.purePart U) p.y := by
    refine hU.purePart.mem_slice_of_harishChandraCoord_mem hq ?_
    rw [← Point.x_harishChandraCoord hU.mem hq]
    exact x_mem_complexSpan_purePart mem
      ((Point.mem_tangent_μ_iff hU.mem).1 chart.harishChandraCoord_mem_tangent).1
  obtain ⟨x, hx, y_eq⟩ := hU.surjOn_y_slice y_mem
  -- The grading `ν` has the step `F⁰` of `q`, so its coordinate at `x` is that of `q`, which is
  -- `μ q - μ x` as `x.y = q.y`. This lies in `U_ℂ`, as `ν` is congruent to `μ x` modulo `U_ℂ`.
  let ν := p.μ + p.coord q
  have transversal : IsTransversal x.μ ν :=
    chart.add_harishChandraCoord (Point.isTransversal hx.1 hU.mem) (Point.isTransversal hx.1 hq)
  have coord_eq : harishChandraCoord x.μ ν = q.μ - x.μ := by
    rw [chart.harishChandraCoord_add_harishChandraCoord (Point.isTransversal hx.1 hU.mem)
      (Point.isTransversal hx.1 hq), eq_sub_iff_add_eq', Point.μ_add_coord hx.1 hq, y_eq]
    simpa using (Point.μ_add_coord hq hq).symm
  have congruent : ν - x.μ ∈ U.complexSpan := by
    simpa only [sub_sub_eq_add_sub, add_comm] using sub_mem mem hx.2
  rw [slice, ← slice_eq_of_mem hx, sliceOf, Set.mem_sep_iff, ← coord_eq]
  exact ⟨hq, transversal.harishChandraCoord_mem_of_sub_mem isSubalgebra_complexSpan
    (hU.of_mem_slice hx).lie_mem congruent⟩

end PolarizedMixedDatum
