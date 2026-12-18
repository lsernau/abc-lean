import Lib.MixedDomain.Monodromy.PeriodDomain
import Lib.MixedDomain.Reduction.Near
import Lib.MixedDomain.Theta.Coord
import New.Mixed.ThetaModel.Uniformized

/-!
# Moderate growth in a theta model

The point counting for mixed Shimura varieties needs the Ax–Schanuel theorem. Its usual proof rests
on definability of the uniformising map in an o-minimal structure; here polynomial (*moderate*)
growth takes that place, and this file proves the growth estimates. Let `M` be a mixed datum, with
points `(y, v, s)` in `X × V_ℝ × W_ℂ`, and let the theta tower `𝒯` embed the quotient by `Γ` with
coordinates `θ`, each a theta function times a coordinate of the pure Shimura variety.

The main result, `isModerateEmbedding`, is that `θ` satisfies the hypotheses of
`Lib.AxSchanuel.Main`, so the Ax–Schanuel and Ax–Lindemann theorems of that folder hold for mixed
Shimura varieties. The key is a bound for `fibreSize p = ϱ(p) + ‖Im s‖ + 1`, where `ϱ`, the real
part of `logFactor` and a quadratic form in `v`, is the logarithm of the factor by which theta
functions grow along the abelian fibre. If all ratios of the `θ` at `p` are at most `exp R`, then
`fibreSize p ≤ log |Θ(p)| + O (R + 1)` for a theta function `Θ`. Along a holomorphic family with
ratios of polynomial growth the first term is pluriharmonic and `R` grows like a logarithm. The file
also shows that a point far from the boundary has a translate of small norm
(`IsFarFromBoundary.exists_norm_smul_le`). `New.Mixed.Counting.PolynomialArc` uses the first result,
`DiscGrowth` and `New.Mixed.Heights.PeriodBound` the second.

Reference: replaces definability (Gao, Towards the André-Oort conjecture for mixed Shimura
varieties, 2017, §10.1; Peterzil, Starchenko 2013) in Gao, Mixed Ax-Schanuel for the universal
abelian varieties, 2020, Thm 1.1.
-/

open Matrix Set Complex
open scoped Real

noncomputable section

namespace PolarizedMixedDatum.ThetaTower

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {𝒯 : M.ThetaTower} {σ : GrowthScale} {s : ℕ} {p : M.Point}
      {R r : ℝ}

/-- A bound on the projective coordinates of `p` bounds `fibreSize p`. Let `p` have *distance* at
least `exp (-R)` from the boundary (`IsFarFromBoundary`): in one of the monomials that cut out the
boundary, every factor is at least `exp (-R)` times the largest coordinate of `p`. Let all ratios
`θ_j(p) / θ_i(p)` have modulus at most `exp R`. The coordinate `θ_i` is a theta coordinate `Θ` times
a pure one. Then `fibreSize p ≤ log |Θ| + (8 g + 1) + (4 g + 2) R`, where `g` is the dimension of
the abelian fibre. -/
theorem IsFarFromBoundary.fibreSize_le (far : 𝒯.IsFarFromBoundary p R) {i}
    (chart : InChart (𝒯.θ p) i (Metric.closedBall 0 R.exp)) :
    p.fibreSize ≤ Real.log ‖M.thetaCoord p i.1‖ +
      (8 * Fintype.card α + 1) + (4 * Fintype.card α + 2 : ℕ) * R := by
  -- Both `‖Im s‖` and `Re logFactor - log |Θ|` are at most `R + 2 g (R + 2)`, as `max |θ| ≥ 1`.
  have large := chart.of_segreProduct.1
  have factor_le : (M.logFactor p).re.exp * (M.τ p.y).thetaMax ≤
      (R + 2 * Fintype.card α * (R + 2)).exp * ‖M.thetaCoord p i.1‖ := by
    simpa using exp_mul_thetaMax_le (inChart_and_isOffZeroLocus far).2 large none
  -- Drop `max |θ|` and take logarithms: `Re logFactor ≤ R + 2 g (R + 2) + log |Θ|`.
  grw [← (M.τ p.y).one_le_thetaMax, mul_one, ← Real.exp_log (norm_pos_iff.2 large.1),
    ← Real.exp_add, Real.exp_le_exp] at factor_le
  push_cast [Point.fibreSize]
  linarith [far.norm_im_s_le]

/-! ### Families of polynomial growth

Here `q` is a covering `Y`, with group `G`, of a finite cover of the complement of a hypersurface
`Δ = 0` in `ℂ^ι` (`UniversalCover`), and `q.sheet x` is a local chart at `x`. Growth is measured by
the exhaustion `2 + ‖ξ‖ + 1 / |Δ(ξ)|` at the point `ξ` below. The simplest example is
`exp : ℂ → ℂ ∖ {0}`, with the exhaustion `2 + |ξ| + 1 / |ξ|`. The family `f` is equivariant and
holomorphic (`hf`), some `θ_i` has no zero on it (`ne`), and the ratios of the `θ` are at most a
power of the exhaustion (`growth`).
-/

section

variable {ι : Type} [Fintype ι] {q : UniversalCover ι} {G : Subgroup (deck q)}
  {f : q.Y → M.domain} {φ : G →* 𝒯.Γ}
  (equivariant : ∀ γ x, f (γ • x) = φ γ • f x)
  (hf : ∀ x, M.IsHolomorphicMap ((f ·) ∘ q.sheet x) (q.sheet x).source)
  (ne : ∃ i, ∀ x, 𝒯.θ (f x) i ≠ 0)
  (growth : ∀ j k, IsPolyBounded ⊤ (fun x => 𝒯.θ (f x) j / 𝒯.θ (f x) k) (q.discr.exhaustion <| q ·))
include hf ne growth

/-- Let `f` map the universal cover `q` of the complement of a hypersurface `Δ = 0` holomorphically
to the domain. Let some `θ_i` have no zero on it, and let the ratios of the `θ` grow at most
polynomially in the exhaustion `2 + ‖ξ‖ + 1 / |Δ(ξ)|` at the point `ξ` below. Then
`fibreSize = ϱ + ‖Im s‖ + 1` lies between `1` and `log |Θ|`, for a holomorphic `Θ` without zeros,
plus a multiple of the logarithm of the exhaustion (`HasPluriharmonicMajorant`). -/
theorem hasPluriharmonicMajorant_fibreSize :
    q.HasPluriharmonicMajorant fun x => (f x).1.fibreSize := by
  -- A function `T` of polynomial growth bounds the ratios `ρ`.
  let ρ (x) (j : 𝒯.model.κ × 𝒯.model.κ) := 𝒯.θ (f x) j.1 / 𝒯.θ (f x) j.2
  let T (x) := 1 + ‖ρ x‖
  have pos (x) : 0 < T x := by positivity
  have hT : IsPolyBounded ⊤ T (q.discr.exhaustion <| q ·) :=
    (isPolyBounded_const _).add (.norm (.pi fun _ => growth ..))
  have ratios (x) : HasRatiosIn (Metric.closedBall 0 (T x).log.exp) (𝒯.θ (f x)) := fun j k => by
    rw [mem_closedBall_zero_iff, Real.exp_log (pos x)]
    exact (norm_le_pi_norm (ρ x) (j, k)).trans (lt_one_add _).le
  -- So the size is at most `log |Θ| + C + N log T`, for the theta coordinate `Θ` of the chart.
  obtain ⟨i, ne⟩ := ne
  let Θ (x) := M.thetaCoord (f x) i.1
  obtain ⟨C, N, size⟩ : ∃ (C : ℝ) (N : ℕ), ∀ x,
      (f x).1.fibreSize ≤ Real.log ‖Θ x‖ + C + N * (T x).log :=
    ⟨_, _, fun x => IsFarFromBoundary.fibreSize_le ((ratios x).isOffZeroLocus
      (𝒯.isBoundary.isOffZeroLocus _ (f x).2)) ⟨ne x, (ratios x · i)⟩⟩
  have holomorphic : q.Holomorphic Θ := (M.isHolomorphic_coord i.1).holomorphic_comp hf
  have Θ_ne (x) : Θ x ≠ 0 := left_ne_zero_of_mul (ne x)
  -- The witness is `d = 1 / Θ`, as `exp fibreSize / |Θ| ≤ exp C * T ^ N`.
  have quotient (x) : ‖(f x).1.fibreSize.exp * ‖(Θ x)⁻¹‖‖ ≤ C.exp * T x ^ N := by
    grw [Real.norm_of_nonneg (by positivity), size]
    simp [Real.exp_add, Real.exp_nat_mul, Real.exp_log, pos, Θ_ne, field]
  exact ⟨fun x => Point.one_le_fibreSize (f x).2, Θ⁻¹, holomorphic.inv Θ_ne,
    by simpa using Θ_ne, ((hT.pow N).const_mul C.exp).of_le (.of_forall quotient)⟩

/-- An equivariant holomorphic map to a part `θ_i ≠ 0` of the domain, along which the ratios of
the `θ` are polynomially bounded, as a `MixedPeriodMap`, the analogue of an admissible normal
function. In this form the theorem of the fixed part applies to it. -/
def mixedPeriodMap : q.MixedPeriodMap G M where
  toFun x := f x
  ρ := 𝒯.Γ.subtype.comp φ
  isHolomorphicMap := hf
  map_smul γ x := congrArg Subtype.val (equivariant γ x)
  hasPluriharmonicMajorant := hasPluriharmonicMajorant_fibreSize hf ne growth

end

variable (𝒯) in
/-- **The model of a theta tower satisfies the hypotheses of Ax–Schanuel.** The group `Γ` acts
freely on the domain, compatibly with its adjoint action on the Lie algebra, and `θ` embeds the
quotient. Each family along which the ratios of the `θ` grow polynomially obeys the theorem of the
fixed part (`IsModerateFamily`: the differences of its Hodge cocharacters act through the algebra
generated by the monodromy), and its coordinates in the domain are quotients of holomorphic
functions of polynomial growth. -/
theorem isModerateEmbedding :
    M.periodDomain.IsModerateEmbedding 𝒯.model ((M.adjointRep ℂ).comp 𝒯.Γ.subtype) where
  toIsLocalEmbedding := 𝒯.isLocalEmbedding
  isUniformization := 𝒯.isUniformization
  hodge {_ _ q G _ _ _ i} equivariant holomorphic θ_i_ne moderate :=
    -- Moderate means holomorphic and polynomially bounded. So the family is a mixed period map `F`,
    -- and every such map is a moderate family.
    let F : q.MixedPeriodMap G M :=
      mixedPeriodMap equivariant holomorphic ⟨i, θ_i_ne⟩ fun j k => (moderate j k).2
    F.isModerateFamily

open HermitianDatum in
/-- **Reduction theory off the boundary.** Let `σ` be a scale of bounds (`GrowthScale`) and let the
constants of the tower be at most `σ.dim s`, the bound for exponents (`ConstantsLE`). Let `p`
have distance at least `exp (-σ s)` from the boundary. Then some translate of `p` under `Γ` has norm
at most `σ (s + 45)`. The norm of a point is the largest of the norms of its three components; that
of `y` tends to infinity at the boundary of `X`. -/
theorem IsFarFromBoundary.exists_norm_smul_le (bounded : 𝒯.ConstantsLE (σ.dim s))
    (hp : 𝒯.IsFarFromBoundary p (σ s)) (mem : p ∈ M.domain) :
    ∃ a ∈ 𝒯.Γ, ‖a • p‖ ≤ σ (s + 45) := by
  -- The component `y` is far from the boundary of the base, so it has a small translate `δ y`.
  obtain ⟨δ, act_le : ‖δ • p.y‖ ≤ σ.dim s * (1 + σ s) ^ σ.dim s⟩ :=
    bounded.pure.exists_norm_le p.y mem (σ s) (by positivity) (inChart_and_isOffZeroLocus hp).2
  -- Hence `y` is thick, and Mahler's criterion applies, as `Im s` is small too.
  have size : M.pure.SizeIn σ (s + 15) := bounded.datum.pure.sizeIn.mono le_self_add
  have thick : M.pure.IsThick (σ (s + 25)) p.y :=
    isThick_of_norm_act_le size mem δ (act_le.trans (by small))
  exact exists_norm_smul_le_of_isThick (by small [size.rank_le])
    (bounded.siegelSetCovers.mono (by small) mem) thick
    (hp.norm_im_s_le.trans (by small [bounded.datum.genus_le]))

end PolarizedMixedDatum.ThetaTower
