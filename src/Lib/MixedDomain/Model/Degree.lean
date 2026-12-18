import Lib.Automorphic.Degree.Dimension
import Lib.MixedDomain.Model.Section
import Lib.MixedDomain.Model.Tower

/-!
# The degree of a weakly special subvariety

Let `M` be a polarised mixed Shimura datum, with points `(y, v, s)`, and let a theta tower `𝒯` map
its quotient by `Γ` to projective space. A slice `S` is the weakly special subdomain through a point
`p` in the direction of a subalgebra `U`. Bounds are terms of a fast growing sequence `σ`
(`GrowthScale`): the data of `S` and `𝒯` are at most `σ s` (`IsSmallSlice`), and small means at most
`σ (s + c)` for a numeral `c`. A pure point is `b`-thick if nonzero integral vectors have squared
Hodge norm at least `1 / b` there.

The image of `S` under a linear system of small size (`IsLinearSystem`) has small degree
(`IsSmallSlice.projectsToDegree`), by Siegel's count (`Lib.Complex.SiegelCount`). Bounds for the
norm of a section in the metric `metric` extend to `S` from points with a small translate
(`IsSmallSlice.norm_le_pow_mul`). Two points that one automorphism makes small lie on a disc
(`IsNormalizedBy.exists_disc`), and few translates of `S` have small points
(`IsSmallSlice.exists_net`). So the forms of degree `k` in the linear system span `O(k ^ e)`
dimensions, where `e = dim S`. `Lib.MixedDomain.Model.QuasiProjective` derives that the image is
algebraic.

Reference: Siegel, Meromorphe Funktionen auf kompakten analytischen Mannigfaltigkeiten, 1955;
Andreotti, Grauert, Algebraische Körper von automorphen Funktionen, 1961.
-/

open ChartedSet Complex Filter Matrix Metric MvPolynomial Set Topology
open Cocharacter (slice_eq_of_mem tangent)
open scoped Pointwise

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {U : LieSubalgebra ℚ (M.LieAlg ℚ)} {p q z : M.Point} {a : M.Aut}
  {σ : GrowthScale} {s w : ℕ}

/-- A bound for the points of a complex line in the Harish-Chandra chart `q.coord` centred at `q`,
for the discs of `IsNormalizedBy.exists_disc`. The pure point of `(y, v, s)` is `y`. Let the
size of `M` (`SizeLE`) be at most `σ.dim s`, and let `q` and `z` have norm at most `σ s`. Let
the coordinate of `p` be `t` times that of `z`, with `|t| ≤ 2`, and let the Hodge norms at the pure
points of `q` and `p` agree up to `σ (s + 20)`. Then `‖p‖ ≤ σ (s + 70)`. -/
theorem SizeLE.norm_le_of_coord_eq (size : M.SizeLE (σ.dim s)) (q_le : ‖q‖ ≤ σ s)
    (hz : z ∈ M.domain) (z_le : ‖z‖ ≤ σ s) {t : ℂ}
    (coord_eq : q.coord p = t • q.coord z) (t_le : ‖t‖ ≤ 2)
    (close : M.pure.HodgeNormsComparable (σ (s + 20)) q.y p.y) : ‖p‖ ≤ σ (s + 70) := by
  -- The coordinate `Z` centred at `(q.y, 0, 0)` differs from that at `q` by a constant, so it is
  -- affine on the line. It is small at `q` and `z`, so at `p`. The tactic `small` bounds an
  -- expression in earlier terms of the scale by a later term.
  have hq : q ∈ M.domain := close.mem
  have hp : p ∈ M.domain := close.mem_right
  have centre_le : ‖q.y‖ ≤ σ s := (Point.norm_le_iff.1 q_le).1
  let Z (x : M.Point) := (Point.mk q.y 0 0).coord x
  have Z_eq {x} (hx : x ∈ M.domain) : Z x = q.μ + q.coord x - (Point.mk q.y 0 0).μ :=
    eq_sub_of_add_eq' ((Point.μ_add_coord (o := .mk q.y 0 0) hq hx).trans
      (Point.μ_add_coord hq hx).symm)
  have affine : Z p = Z q + t • (Z z - Z q) := by
    simp only [Z_eq hp, Z_eq hq, Z_eq hz, coord_eq, Cocharacter.harishChandraCoord_self]
    module
  have small_at {x} (hx : x ∈ M.domain) (x_le : ‖x‖ ≤ σ s) : ‖Z x‖ ≤ σ (s + 26) :=
    size.norm_coord_le hx hq centre_le x_le
  have Z_le : ‖Z p‖ ≤ σ (s + 55) := by
    grw [affine, norm_add_le, norm_smul, norm_sub_le, t_le, small_at hq q_le, small_at hz z_le]
    small
  -- The pure point of `p` is small too, since its Hodge norm is comparable to that at `q.y`.
  have y_le : ‖p.y‖ ≤ σ (s + 55) :=
    (close.norm_right_le_mul_one_add_norm_left size.pure.sizeIn).trans (by small)
  exact (size.mono (by small)).norm_le_of_norm_coord_le hp hq y_le Z_le

/-- **Joining two points of a slice by a holomorphic disc.** Let the Hodge cocharacter of `p`
normalise `U ⊗ ℂ`, and let the size of the mixed Shimura datum (`SizeLE`) be at most
`σ.dim s`. Let `q` and `z` lie on the slice of `U` through `p`, with `‖a q‖, ‖a z‖ ≤ σ s` for an
automorphism `a`. There is a holomorphic map `f` from the unit disc to the slice with
`‖a (f w)‖ ≤ σ (s + 70)`, `f 0 = q` and `f r = z`, where `r` is not too near the unit circle:
`|r| ^ σ (s + 110) ≤ 1 / 2`. The numerals only count steps of the fast growing sequence `σ`. -/
theorem IsNormalizedBy.exists_disc (hU : IsNormalizedBy U p) (size : M.SizeLE (σ.dim s))
    (hq : q ∈ slice U p) (q_le : ‖a • q‖ ≤ σ s) (hz : z ∈ slice U p) (z_le : ‖a • z‖ ≤ σ s) :
    ∃ f r, ChartedSet.IsHolomorphicMap (slice U p) Point.coord f (ball (0 : ℂ) 1) ∧ f 0 = q ∧
      f r = z ∧ ‖r‖ ^ σ (s + 110) ≤ 2⁻¹ ∧ ∀ w ∈ ball (0 : ℂ) 1, ‖a • f w‖ ≤ σ (s + 70) := by
  -- Let `f w` have the coordinate `(w / r) Z` at `q`, where `Z` is that of `z`.
  have normalized : IsNormalizedBy U q := hU.of_mem_slice hq
  have q_mem : q ∈ M.domain := hq.1
  have moved : a • z ∈ M.domain := (a.smul_mem_domain_iff z).2 hz.1
  rw [slice, ← slice_eq_of_mem hq] at hz ⊢
  let Z := q.coord z
  set κ := σ (s + 15) with hκ
  have one_le : (1 : ℝ) ≤ κ := σ.one_le_cast _
  -- The points within a factor `c` of `q` in the Hodge norm form a ball in the chart.
  have within {x} {c : ℝ} (hx : x ∈ M.domain) (hc : 1 ≤ c) :
      M.pure.HodgeNormsComparable c q.y x.y ↔
        M.pure.spectralNorm q.y (q.coord x).x ≤ (c - 1) / (c + 1) := by
    rw [M.pure.hodgeNormsComparable_iff_spectralNorm_le hx q_mem hc,
      Point.x_harishChandraCoord q_mem hx]
  -- The pure points of `q` and `z` are within `κ`, as `a` makes both small. For `|w| < 1` the pure
  -- part of `(w / r) Z` lies in the ball of the points within `2 κ`, so `f w` exists.
  obtain ⟨r, half, radii, radius⟩ :=
    exists_ratio_radii_pow_le_half (κ := κ) (b := σ (s + 110)) (σ.one_le _) (by small)
  have near : M.pure.HodgeNormsComparable κ (a • q).y (a • z).y :=
    (M.pure.hodgeNormsComparable_mul_one_add_norm size.pure.sizeIn
      ((a.smul_mem_domain_iff q).2 q_mem) moved).mono
      (by small [(Point.norm_le_iff.1 q_le).1, (Point.norm_le_iff.1 z_le).1])
  have norm_le : M.pure.spectralNorm q.y Z.x ≤ r * ((2 * κ - 1) / (2 * κ + 1)) :=
    ((within hz.1 one_le).1 (a.isRealAut.hodgeNormsComparable_iff.1 near)).trans radii
  obtain ⟨f, holomorphic, centre, through, inside⟩ :=
    normalized.isStable.exists_disc hz (by positivity) (by bound) norm_le
  refine ⟨f, r, holomorphic, centre, through, radius, fun w hw => ?_⟩
  -- The point `f w` lies on the line through `q` and `z`, at most twice as far out as `z`.
  have f_mem : f w ∈ M.domain := (holomorphic.mapsTo hw).1
  have coord_eq : q.coord (f w) = (w / r) • Z := (inside w hw).1
  have close : M.pure.HodgeNormsComparable (2 * κ) q.y (f w).y :=
    (within f_mem (by linarith)).2 (inside w hw).2
  have on_line : (a • q).coord (a • f w) = (w / r) • (a • q).coord (a • z) := by
    rw [Point.coord_smul q_mem f_mem, Point.coord_smul q_mem hz.1, ← mulVec_smul, coord_eq]
  have ratio_le : ‖w / r‖ ≤ 2 := by
    grw [norm_div, mem_ball_zero_iff.1 hw, Complex.norm_of_nonneg (by positivity), ← half]
    norm_num
  exact size.norm_le_of_coord_eq q_le moved z_le on_line ratio_le
    ((close.mulVec a.isRealAut).mono (by small))

namespace ThetaTower

variable (𝒯 : M.ThetaTower)

/-- The slice of `U` through `p` is small at level `s`: the numerical data of the mixed datum, of
the tower and of the slice are at most `σ s`. The degree bound for the image of the slice depends on
`σ` and `s` only. Every slice with `U` normalised by `p` is small at all large levels
(`eventually_isSmallSlice`). -/
structure IsSmallSlice (U : LieSubalgebra ℚ (M.LieAlg ℚ)) (p : M.Point) (σ : GrowthScale) (s : ℕ) :
    Prop where
  /-- The ranks, structure constants and base point of the datum are at most `σ.dim s`. -/
  datum : M.SizeLE (σ.dim s)
  /-- The translates of the Siegel set of size `σ s` cover the hermitian domain below. -/
  siegelSetCovers : M.pure.SiegelSetCovers 𝒯.pureTower.Γ (σ s)
  /-- The point `p` lies in the domain, and its Hodge cocharacter normalises `U ⊗ ℂ`. -/
  isNormalizedBy : IsNormalizedBy U p
  /-- Integral vectors with entries at most `σ s` span `U`. -/
  spanSizeLE : U.SpanSizeLE (σ s)
  /-- The imaginary part of the toric coordinate of `p` has norm at most `σ s`. -/
  norm_im_le : ‖im ∘ p.s‖ ≤ σ s
  /-- The slice of the hermitian domain below is small, so that the maximum principle at its cusps
  holds with constants of this size. -/
  pure : M.pure.IsSmallSlice (purePart U) p.y σ s

/-- The symmetries of a family `z` of functions on `S`: the automorphisms that keep `S` and change
`z` by scalars only. -/
def _root_.PolarizedMixedDatum.symmetries {ι : Type} (S : Set M.Point) (z : M.Point → ι → ℂ) :
    Subgroup M.Aut where
  carrier := {g | g • S = S ∧ ∀ y ∈ S, Proportional (z y) (z (g • y))}
  one_mem' := ⟨one_smul .., fun y _ => by simpa using .rfl⟩
  mul_mem' := fun ⟨keeps, same⟩ ⟨keeps', same'⟩ => ⟨by rw [mul_smul, keeps', keeps], fun y hy => by
    simpa only [mul_smul] using (same' y hy).trans (same _ (keeps'.le (smul_mem_smul_set hy)))⟩
  inv_mem' := fun {g} ⟨keeps, same⟩ => ⟨inv_smul_eq_iff.2 keeps.symm, fun y hy => by
    simpa using (same (g⁻¹ • y) (mem_smul_set_iff_inv_smul_mem.1 (keeps.ge hy))).symm⟩

/-- A linear system on `S` that refines the coordinates `θ` of the model: sections `z` of one
degree (`sections`), some of which give `θ` near each point, whose symmetries have finite index in
the stabiliser of `S` in `Γ`. The number `b`, its size, bounds this index and the degree of the
sections. The coordinates `θ` are an example, with index one. -/
structure IsLinearSystem {ι : Type} (S : Set M.Point) (b : ℕ) (z : M.Point → ι → ℂ) : Prop where
  /-- The members are sections of degree `b`. -/
  mem_sections : ∀ i, (z · i) ∈ M.sections S b
  /-- For each point some members are a multiple of `θ` on `S`, and not zero at this point. -/
  refines : RefinesCoords S z 𝒯.θ
  /-- The symmetries have index at most `b` among the elements of `Γ` that keep `S`. -/
  relIndex_mem : (symmetries S z).relIndex (𝒯.Γ ⊓ MulAction.stabilizer _ S) ∈ Icc 1 b

namespace IsLinearSystem

variable {𝒯} {ι : Type} {z : M.Point → ι → ℂ} {b b' : ℕ} (hz : 𝒯.IsLinearSystem (slice U p) b z)
include hz

theorem mono (le : b ≤ b') : 𝒯.IsLinearSystem (slice U p) b' z :=
  have ⟨mem, ne, few⟩ := hz
  ⟨fun i => sections_mono slice_subset_domain le (mem i), ne, few.1, few.2.trans le⟩

theorem continuousOn (hU : IsNormalizedBy U p) : ContinuousOn z (slice U p) :=
  have ⟨c⟩ := hU.nonempty_sliceChart
  continuousOn_pi.2 fun i => (c.analyticOn (hz.mem_sections i).1).continuousOn

end IsLinearSystem

/-! ### The coordinates as sections -/

variable {𝒯} in
/-- Let the coordinates of the model of the pure Shimura variety be `O((1 + ‖y‖) ^ b)` in the pure
point `y`. On every slice the coordinates `θ` are a linear system (`IsLinearSystem`) of size
`9 + g + b`, where `g` is the dimension of the abelian fibre; `9` and `g` are the exponents of
growth of the theta functions. -/
theorem isLinearSystem_θ {b : ℕ} (pure : ∀ j, (𝒯.pureTower.baseModel.θ · j) ∈ M.pure.growthLE b) :
    𝒯.IsLinearSystem (slice U p) (9 + Fintype.card α + b) 𝒯.θ where
  mem_sections i := by
    -- The coordinate `θ_i` is the product of a theta coordinate and a pure one.
    obtain ⟨A, hA, theta_le⟩ := M.exists_thetaMax_le
    obtain ⟨C, hC, base_le⟩ := HermitianDatum.exists_nonneg_norm_le_of_mem_growthLE (pure i.2)
    refine mem_sections_of_norm_le slice_subset_domain
      ((isHolomorphic_θ i).mono slice_subset_domain) (A * C) (c := 9) (j := Fintype.card α + b)
      (by omega) (by omega) fun x hx => ?_
    calc ‖𝒯.θ x i‖
      _ = ‖M.thetaCoord x i.1‖ * ‖𝒯.pureTower.baseModel.θ x.y i.2‖ := norm_mul ..
      _ ≤ Real.exp (9 * x.fibreSize) * (A * (1 + ‖x.y‖) ^ Fintype.card α) *
          (C * (1 + ‖x.y‖) ^ b) := by
        grw [M.norm_thetaCoord_le hx.1, theta_le _ hx.1, base_le _ hx.1]
      _ = _ := by ring_nf
  refines := .refl fun _ hx => θ_ne_zero hx.1
  relIndex_mem := by
    -- The group `Γ` keeps the line through `θ x`.
    have all : 𝒯.Γ ⊓ MulAction.stabilizer _ (slice U p) ≤ symmetries (slice U p) 𝒯.θ :=
      fun _ ha => ⟨ha.2, fun _ hx => proportional_θ_smul ha.1 hx.1⟩
    rw [Subgroup.relIndex_eq_one.2 all]
    exact ⟨le_rfl, by omega⟩

/-! ### Small slices -/

/-- If `p` normalises `U`, then for all large `s` the term `σ s` of a fast growing sequence bounds
the numerical data of the mixed datum, of the tower and of the slice of `U` through `p`. -/
theorem eventually_isSmallSlice (hU : IsNormalizedBy U p) (σ : GrowthScale) :
    ∀ᶠ s in atTop, 𝒯.IsSmallSlice U p σ s := by
  filter_upwards [M.eventually_sizeLE σ, U.eventually_spanSizeLE σ,
    HermitianDatum.eventually_siegelSetCovers 𝒯.pureTower.Γ σ, σ.eventually_le ‖im ∘ p.s‖,
    hU.purePart.eventually_isSmallSlice σ]
    with s datum spanSizeLE siegelSetCovers norm_im_le pure
  exact { datum, spanSizeLE, siegelSetCovers, norm_im_le, pure, isNormalizedBy := hU }

namespace IsSmallSlice

variable {𝒯} (hS : 𝒯.IsSmallSlice U p σ s)
include hS

/-- A slice that is small at level `s` has dimension at most `σ.dim (s + 2)`. -/
theorem sliceDim_le : sliceDim U ≤ σ.dim (s + 2) :=
  PeriodDomain.sliceDim_le_card.trans hS.datum.card_index_le

/-! ### The maximum principle and Schwarz's lemma -/

section Zeros

variable {f : M.Point → ℂ} {k : ℕ} (hf : f ∈ M.sections (slice U p) k)
include hf

/-- **The maximum principle along the torus.** Let `f` be a section of degree `k` on the weakly
special subdomain `S` through `p`, where `σ s` bounds the imaginary part of the toric coordinate
`p.s`. Let `z ∈ S`, and let the norm of `f` be at most `B` at the points `x ∈ S` with `x.y = z.y`
and `‖Im x.s‖ ≤ σ s`. Then it is at most `exp (2 σ s) ^ k B` at `z`. -/
theorem norm_le_exp_pow_mul (hz : z ∈ slice U p) {B : ℝ} (bound : ∀ x ∈ slice U p, x.y = z.y →
      ‖im ∘ x.s‖ ≤ σ s → ‖f x‖ * M.metric x ^ k ≤ B) :
    ‖f z‖ * M.metric z ^ k ≤ Real.exp (2 * σ s) ^ k * B := by
  -- Take the complex line `γ` in the slice with `γ i = z` whose real points have the `Im s` of `p`.
  obtain ⟨y_mem, v_mem, s_mem⟩ := hS.isNormalizedBy.mem_slice_iff.1 hz
  let c := im ∘ z.s - im ∘ p.s
  let γ (ζ : ℂ) : M.Point := .mk z.y z.v (z.s + (ζ - I) • ofReal ∘ c)
  have c_mem : c ∈ (toricPart U).realSpan := by
    convert (Submodule.mem_piBaseChange_iff_re_im_mem_realSpan.1 s_mem).2 using 1
    simp [c, funext_iff]
  have mem (ζ) : γ ζ ∈ slice U p := hS.isNormalizedBy.mem_slice_iff.2 ⟨y_mem, v_mem, by
    simpa only [sub_add_eq_add_sub] using! add_mem s_mem
      (Submodule.smul_mem _ (ζ - I) (Submodule.ofReal_mem_piBaseChange_iff.2 c_mem))⟩
  have γ_I : γ I = z := by ext1 <;> simp [γ]
  have im_eq (ζ) : im ∘ (γ ζ).s = im ∘ p.s + ζ.im • c := by
    ext
    simp [γ, c]
    ring
  -- Along `γ` the metric depends only on `‖Im s‖`, which is `‖c‖ Im ζ` up to `σ s`. So the norm of
  -- `f` is at least the modulus of a holomorphic function `F`.
  let F (ζ) := f (γ ζ) * (M.metric z * exp ((1 + I * ζ) * ‖c‖ - 2 * σ s)) ^ k
  have norm_eq (ζ) :
      ‖F ζ‖ = ‖f (γ ζ)‖ * (M.metric z * Real.exp ((1 - ζ.im) * ‖c‖ - 2 * σ s)) ^ k := by
    simp [F, norm_exp, sub_eq_add_neg]
  have F_le (ζ : ℂ) (hζ : 0 ≤ ζ.im) : ‖F ζ‖ ≤ ‖f (γ ζ)‖ * M.metric (γ ζ) ^ k := by
    have metric_eq : M.metric (γ ζ) = M.metric z * Real.exp (‖im ∘ z.s‖ - ‖im ∘ (γ ζ).s‖) := by
      simp [metric, Point.fibreSize, show M.logFactor (γ ζ) = M.logFactor z from rfl, Real.exp_add,
        Real.exp_sub, Real.exp_neg, γ, field]
    have exponent : (1 - ζ.im) * ‖c‖ - 2 * σ s ≤ ‖im ∘ z.s‖ - ‖im ∘ (γ ζ).s‖ := by
      grw [im_eq, norm_add_le, norm_smul, Real.norm_of_nonneg hζ]
      linarith [norm_sub_le (im ∘ z.s) (im ∘ p.s), hS.norm_im_le]
    grw [norm_eq, metric_eq, exponent]
  -- It is bounded, so the Phragmén–Lindelöf principle applies.
  obtain ⟨holomorphic, C, le_C⟩ := hf
  have value : Differentiable ℂ fun ζ => f (γ ζ) :=
    differentiable_comp_mk holomorphic hz.1 (by fun_prop) mem
  have bounded (ζ : ℂ) (hζ : 0 ≤ ζ.im) : ‖F ζ‖ ≤ C := (F_le ζ hζ).trans (le_C _ (mem ζ))
  have real (r : ℝ) : ‖F r‖ ≤ B :=
    (F_le r (by simp)).trans (bound _ (mem r) rfl (by simpa [im_eq] using hS.norm_im_le))
  have maximum : ‖F I‖ ≤ B := norm_le_of_norm_ofReal_le (fun ζ _ => (value ζ).mul (by fun_prop))
    ((isPolyBounded_const C).of_le bounded) real (by simp)
  calc _ = Real.exp (2 * σ s) ^ k * ‖F I‖ := by simp [norm_eq, γ_I, Real.exp_neg, mul_pow, field]
    _ ≤ _ := by grw [maximum]

/-- **The maximum principle.** Let `f` be a section of degree `k` on the weakly special subdomain
`S` through `p`, whose data `σ s` bounds. Let its norm be at most `B` at the points of `S` that have
a translate under `Γ` of norm at most `σ (s + 80)`. Then it is at most `2 ^ (b (n + 1) k) B` at the
points with a translate of norm at most `σ (s + t)`, where `b = σ (s + t + 40)`. -/
theorem norm_le_pow_mul {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ x ∈ {x ∈ slice U p | ∃ a ∈ 𝒯.Γ, ‖a • x‖ ≤ σ (s + 80)}, ‖f x‖ * M.metric x ^ k ≤ B)
    (hz : z ∈ slice U p) {t} (z_le : ‖a • z‖ ≤ σ (s + t)) :
    ‖f z‖ * M.metric z ^ k ≤ 2 ^ (σ (s + t + 40) * (n + 1) * k) * B := by
  -- The pure point of `z` is `b`-thick. The torus and the cusps each cost powers of `2 ^ b`.
  set b := σ (s + t + 40) with hb
  have thick : M.pure.IsThick b z.y := .mono (M.pure.isThick_of_norm_act_le
    (hS.datum.mono (by small)).pure.sizeIn hz.1 a.γ (Point.norm_le_iff.1 z_le).1) (by small)
  have torus : Real.exp (2 * σ s) ≤ 2 ^ b := Real.exp_le_two_pow (by small)
  have cusp : (2 * b : ℝ) ≤ 2 ^ b := mod_cast Nat.mul_le_pow (by simp) b
  suffices loss : ‖f z‖ * M.metric z ^ k ≤ Real.exp (2 * σ s) ^ k * ((2 * b) ^ (n * k) * B) by
    grw [loss, torus, cusp]
    exact le_of_eq (by ring)
  -- Move along the torus to a point `x`. Through it there is a copy of the pure slice `S₀`.
  refine hS.norm_le_exp_pow_mul hf hz fun x hx y_eq im_le => ?_
  let S₀ := M.pure.slice (purePart U) p.y
  let leaf (y) : M.Point := .mk y x.v x.s
  obtain ⟨y_mem, fibre⟩ := hS.isNormalizedBy.mem_slice_iff.1 hx
  have mem : MapsTo leaf S₀ (slice U p) := fun y hy => hS.isNormalizedBy.mem_slice_iff.2 ⟨hy, fibre⟩
  -- On it the size along the fibres is `Re logFactor + c`, and `logFactor` is holomorphic. So the
  -- norm of `f` is the Petersson norm of a holomorphic function `F`.
  let c : ℂ := ‖im ∘ x.s‖ + 1
  let F (y) := f (leaf y) * (exp (-M.logFactor (leaf y)) * exp (-c)) ^ k
  have norm_eq (y) : M.pure.peterssonNorm k F y = ‖f (leaf y)‖ * M.metric (leaf y) ^ k := by
    simp [F, c, leaf, HermitianDatum.peterssonNorm, metric, Point.fibreSize, norm_exp, Real.exp_add,
      mul_pow, field]
  have holomorphic : ChartedSet.IsHolomorphic S₀ M.pure.harishChandraCoord F := by
    refine ⟨fun {_ _ _ β Ω} hβ => ?_⟩
    have pure := hβ.mono_right (sep_subset ..)
    have curve : M.IsHolomorphicMap (leaf ∘ β) Ω := isHolomorphicMap_mk pure analyticOnNhd_const _
    have inside : ChartedSet.IsHolomorphicMap (slice U p) Point.coord (leaf ∘ β) Ω :=
      { curve with eventually_mem ζ hζ := (hβ.eventually_mem ζ hζ).mono fun _ => @mem _ }
    exact (hf.1.analyticOnNhd_comp inside).mul
      ((((M.isHolomorphic_exp_neg_logFactor ..).analyticOnNhd_comp pure).mul
        analyticOnNhd_const).pow k)
  have moderate : IsPolyBounded (.principal S₀) F id :=
    HermitianDatum.isPolyBounded_of_mem_bounded (sep_subset ..)
      ⟨holomorphic, hf.2.imp fun _ le y hy => (norm_eq y).trans_le (le _ (mem hy))⟩
  -- The points over its thick part have small translates, by Mahler's criterion.
  have small (y) (hy : y ∈ M.pure.thickPart (purePart U) p.y (σ (s + 40))) :
      ∃ a ∈ 𝒯.Γ, ‖a • leaf y‖ ≤ σ (s + 80) :=
    exists_norm_smul_le_of_isThick (r := s + 60) (by small [hS.datum.pure.dim_le])
      (hS.siegelSetCovers.mono (by small) hy.1.1) (hy.2.mono (by small)) (im_le.trans (by small))
  calc _ = M.pure.peterssonNorm k F x.y := (norm_eq x.y).symm
    _ ≤ _ := hS.pure.peterssonNorm_le_pow_mul holomorphic moderate
        (fun y hy => (norm_eq y).trans_le (bound _ ⟨mem hy.1, small y hy⟩)) ⟨y_mem, by rwa [y_eq]⟩

/-- **Uniqueness from zeros of high order.** Let `f` be a section of degree `k` on a weakly special
subdomain `S` whose data `σ s` bounds. Suppose that each `a ∈ Γ` that takes a point of `S` into the
ball of radius `σ (s + 80)` also takes a zero of `f` of order `σ (s + 195) (k + 1)` there. Then `f`
vanishes on `S`. The numerals only count steps of the fast growing sequence `σ`. -/
theorem eqOn_zero_of_high_order_zeros
    (dense : ∀ a ∈ 𝒯.Γ, ∀ x ∈ slice U p, ‖a • x‖ ≤ σ (s + 80) → ∃ q ∈ slice U p,
      ‖a • q‖ ≤ σ (s + 80) ∧ VanishesToOrder f q (σ (s + 195) * (k + 1)) (𝓝[slice U p] q)) :
    EqOn f 0 (slice U p) := by
  -- By the maximum principle it suffices that the norm `N` is zero on the set `K`, and so that each
  -- bound `B` on `K` can be halved at each point `x` of `K`.
  let N (x) := ‖f x‖ * M.metric x ^ k
  let K := {x ∈ slice U p | ∃ a ∈ 𝒯.Γ, ‖a • x‖ ≤ σ (s + 80)}
  suffices zero : ∀ x ∈ K, N x ≤ 0 by
    intro z hz
    obtain ⟨t, z_le⟩ := (σ.eventually_le ‖(1 : M.Aut) • z‖).exists
    have nonpos : N z ≤ 0 := by
      simpa using hS.norm_le_pow_mul hf le_rfl zero hz (t := t) (z_le.trans (by small))
    have pos : (0 : ℝ) < M.metric z := mul_pos (Real.exp_pos _) (M.pure.kernelMetric_pos hz.1)
    simpa using nonpos_of_mul_nonpos_left nonpos (pow_pos pos k)
  refine Real.le_of_forall_le_half (hf.2.imp fun _ le w hw => le w hw.1)
    fun B hB bound x ⟨hx, a, ha, x_le⟩ => ?_
  -- Join a zero `β 0` to `x = β r` by a disc `β` that `a` makes small.
  obtain ⟨q, hq, q_le, order⟩ := dense a ha x hx x_le
  obtain ⟨β, r, hβ, rfl : β 0 = q, rfl : β r = x, radius,
      β_le : ∀ ζ ∈ ball 0 1, ‖a • β ζ‖ ≤ σ (s + 150)⟩ :=
    hS.isNormalizedBy.exists_disc (hS.datum.mono (by small)) hq q_le hx x_le
  -- On the disc the maximum principle loses a factor `2 ^ e`.
  set b := σ (s + 190) with hb
  let e := b * (n + 1) * k
  have on_disc (ζ) (hζ : ζ ∈ ball 0 1) : N (β ζ) ≤ 2 ^ e * B :=
    hS.norm_le_pow_mul hf hB bound (hβ.mapsTo hζ) (β_le ζ hζ)
  -- The metric at `β ζ` is that at `a β ζ`, which lies between `2 ^ (-b)` and one, times the
  -- modulus of a holomorphic function `u`.
  obtain ⟨u, hu, metric_eq⟩ := exists_metric_smul_eq a
  have frame (ζ) (hζ : ζ ∈ ball 0 1) :
      ‖u (β ζ)‖ ∈ Icc (M.metric (β ζ) : ℝ) (2 ^ b * M.metric (β ζ)) := by
    have mem : β ζ ∈ M.domain := (hβ.mapsTo hζ).1
    have moved := (a.smul_mem_domain_iff _).2 mem
    have lower : (1 : ℝ) ≤ 2 ^ b * M.metric (a • β ζ) :=
      (hS.datum.mono (by small)).one_le_two_pow_mul_metric moved (β_le ζ hζ)
    rw [metric_eq _ mem]
    exact ⟨by grw [metric_le_one moved, one_mul], by grw [← mul_assoc, ← lower, one_mul]⟩
  -- The gain `2 ^ (e + 1)` in Schwarz's lemma outweighs the loss.
  have enough := calc b * (b * k + (e + 1))
    _ ≤ b * (b * (n + 2) + 1) * (k + 1) := by lia
    _ ≤ σ (s + 195) * (k + 1) := Nat.mul_le_mul_right _ (by small [hS.datum.pure.dim_le])
  calc N (β r) ≤ 2 ^ e * B / 2 ^ (e + 1) :=
        hβ.norm_le_of_vanishesToOrder ((hu.mono slice_subset_domain).analyticOnNhd_comp hβ) frame
          radius hf.1 on_disc enough order
    _ = (0 + B) / 2 := by simp [pow_succ, field]

end Zeros

section System

variable {ι : Type} {z : M.Point → ι → ℂ} (hz : 𝒯.IsLinearSystem (slice U p) (σ s) z)
include hz

/-- **Few translates meet a ball.** Let `S` be a slice that is small at level `s`. There is a set
`T` of at most `σ (s + 500)` automorphisms `c` such that `c S` meets the ball of radius
`σ (s + 80)`, with this property. Each `a ∈ Γ` such that `a S` meets this ball is `c g` for some
`c ∈ T`, where `g` is a symmetry of a given linear system `z` of size `σ s`. -/
theorem exists_net : ∃ T : Finset M.Aut, T.card ≤ σ (s + 500) ∧
    (∀ c ∈ T, ∃ q ∈ slice U p, ‖c • q‖ ≤ σ (s + 80)) ∧
      ∀ a ∈ 𝒯.Γ, ∀ x ∈ slice U p, ‖a • x‖ ≤ σ (s + 80) →
      ∃ c ∈ T, ∃ g, a = c * g ∧ g ∈ symmetries (slice U p) z := by
  -- The translate `a S` meets a Siegel set, so it lies in a set `I` with few members.
  let A := {a ∈ 𝒯.Γ | ∃ q ∈ slice U p, ‖a • q‖ ≤ σ (s + 80)}
  obtain ⟨I, few, mem⟩ := hS.isNormalizedBy.exists_finset_smul_slice_mem (s := s + 101)
    (hS.datum.mono (by small)) (hS.spanSizeLE.mono (by small))
  have maps : MapsTo (· • slice U p) A I := by
    rintro a ⟨-, q, hq, q_le⟩
    have meets : a • q ∈ M.reducedSet (σ (s + 101)) :=
      (hS.datum.mono (by small)).mem_reducedSet ((a.smul_mem_domain_iff q).2 hq.1) q_le
    exact mem a q hq meets
  -- If `c S = a S`, then `c⁻¹ a` lies in the stabiliser `H` of the slice. So the inverses `a⁻¹`
  -- with the same translate `a S` lie in one orbit of `H`, which few orbits of the symmetries
  -- cover.
  let H := 𝒯.Γ ⊓ MulAction.stabilizer M.Aut (slice U p)
  have keeps (a) (ha : a ∈ A) (c) (hc : c ∈ A) (eq : c • slice U p = a • slice U p) :
      c⁻¹ * a ∈ H := ⟨𝒯.Γ.mul_mem (𝒯.Γ.inv_mem hc.1) ha.1,
    MulAction.mem_stabilizer_iff.2 (by rw [mul_smul, ← eq, inv_smul_smul])⟩
  obtain ⟨T, subset, card_le : T.card ≤ I.card * σ s, represents⟩ :=
    Subgroup.exists_finset_smul_eq hz.relIndex_mem (·⁻¹ : M.Aut → M.Aut) maps
      fun a ha c hc eq => ⟨⟨_, keeps a ha c hc eq⟩, mul_inv_cancel_right ..⟩
  refine ⟨T, card_le.trans (by small), fun c hc => (subset hc).2, fun a ha x hx le => ?_⟩
  obtain ⟨c, hc, -, g, symmetry, eq : g.1 * a⁻¹ = c⁻¹⟩ := represents a ⟨ha, x, hx, le⟩
  exact ⟨c, hc, g, by simp [eq_mul_of_mul_inv_eq eq], symmetry⟩

/-- **A bound for the Hilbert function.** On a slice of dimension `e` that is small at level `s`,
the forms of degree `k` in a linear system `z` of size `σ s` span a space of functions of
dimension at most `σ (s + 600) (k + 1) ^ e`. -/
theorem rank_map_homogeneousSubmodule_le (k : ℕ) :
    Module.rank ℂ
      ((homogeneousSubmodule ι ℂ k).map (.pi fun x : slice U p => (aeval (z x)).toLinearMap)) ≤
      (σ (s + 600) * (k + 1) ^ sliceDim U : ℕ) := by
  -- One point `q c` that `c` makes small, for each `c ∈ T`, gives a net modulo the set `G` of
  -- symmetries of `z`.
  classical
  obtain ⟨T, card_le, small, net⟩ := hS.exists_net hz
  choose! q q_mem q_le using small
  obtain ⟨chart⟩ := hS.isNormalizedBy.nonempty_sliceChart
  let S := slice U p
  let G : Set M.Aut := symmetries S z
  have isNet : IsNet S Point.coord M.metric G (T.image q) (σ (s + 195)) := by
    refine {
      differentiable g _ x := (g.analyticAt_smul x).differentiableAt
      mapsTo g hg _ hx := hg.1.le (smul_mem_smul_set hx)
      mem := Finset.forall_mem_image.2 q_mem
      eqOn_zero k f hf zeros := hS.eqOn_zero_of_high_order_zeros hf fun a ha x hx x_le => ?_ }
    -- Let `a x` be small, `a = c g` with `c ∈ T`, and `q c = g y`. Then `f` has a zero at `y`, and
    -- `a y` is small.
    obtain ⟨c, hc, g, rfl, symmetry⟩ := net a ha x hx x_le
    obtain ⟨y, hy, eq : g • y = q c⟩ := symmetry.1.ge (q_mem c hc)
    have y_le : ‖(c * g) • y‖ ≤ σ (s + 80) := by simpa [mul_smul, eq] using q_le c hc
    exact ⟨y, hy, y_le, zeros g symmetry y hy (Finset.mem_image.2 ⟨c, hc, eq.symm⟩)⟩
  have count : T.card * (σ (s + 195) * (σ s + 1)) ^ sliceDim U ≤ σ (s + 600) := by
    small [hS.sliceDim_le]
  grw [isNet.rank_map_homogeneousSubmodule_le chart hz.mem_sections hz.refines.ne_zero
    (fun _ hg => hg.2) k, Finset.card_image_le, count]

/-- **Small slices have small degree.** On a slice of dimension `e` with data of size `σ s`, any
`e + 2` linear forms in a linear system of size `σ s` satisfy a homogeneous equation of
degree `σ (s + 700)`. -/
theorem projectsToDegree :
    (vanishingIdeal ℂ (coneOver z (slice U p))).ProjectsToDegree (sliceDim U + 1)
      (σ (s + 700)) :=
  projectsToDegree_coneOver _ (by small [hS.sliceDim_le]) (hS.rank_map_homogeneousSubmodule_le hz _)
    fun _ _ zero x hx => congrFun zero ⟨x, hx⟩

/-- **Few members suffice.** Let the term `σ s` of a fast-growing sequence bound the data of the
slice. The members of a linear system `z` of size `σ s` are linear combinations of at most
`σ (s + 700)` of them, `z ∘ c`. -/
theorem exists_spanning_subfamily : ∃ r ≤ σ (s + 700), ∃ (c : Fin r → ι) (A : Matrix ι (Fin r) ℂ),
    ∀ x ∈ slice U p, A *ᵥ z x ∘ c = z x := by
  -- The members `v i` span the forms of degree one, a space of small rank. Take a basis among them.
  let v (i) (x : slice U p) := z x i
  have forms : (homogeneousSubmodule _ ℂ 1).map (.pi fun x => (aeval (v · x)).toLinearMap) =
      .span ℂ (range v) := by
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← range_comp]
    congr with i x
    simp
  have few : Module.rank ℂ (Submodule.span ℂ (range v)) ≤ (σ (s + 700) : ℕ) :=
    calc Module.rank ℂ (Submodule.span ℂ (range v))
      _ ≤ (σ (s + 600) * (1 + 1) ^ sliceDim U : ℕ) :=
        forms ▸ hS.rank_map_homogeneousSubmodule_le hz 1
      _ ≤ (σ (s + 700) : ℕ) := Nat.cast_le.2 (by small [hS.sliceDim_le])
  have := Module.rank_lt_aleph0_iff.1 (few.trans_lt Cardinal.natCast_lt_aleph0)
  obtain ⟨b, mem, span_eq, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (range v)
  choose c b_eq using mem
  choose A sum_eq using fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (span_eq.ge (Submodule.subset_span ⟨i, rfl⟩))
  exact ⟨_, Module.finrank_le_of_rank_le few, c, A,
    fun x hx => funext fun i => by simpa [← b_eq] using! congrFun (sum_eq i) ⟨x, hx⟩⟩

end System

end IsSmallSlice

end ThetaTower

end PolarizedMixedDatum
