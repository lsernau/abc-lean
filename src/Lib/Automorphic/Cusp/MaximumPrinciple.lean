import Lib.Hermitian.Thick.Cusp

/-!
# The maximum principle at the cusps

This file bounds an automorphic form near the cusps by its values away from them. Each point of the
hermitian symmetric domain gives a Euclidean norm, its Hodge norm, on a Lie algebra with lattice
`ℤⁿ`. The point is `b`-thick (away from the cusps) if all nonzero lattice vectors have squared norm
at least `1 / b`. The Petersson norm of a form is its absolute value in the invariant metric. The
estimates hold on slices: subdomains cut out by `y + U ⊗ ℝ`, for a rational subalgebra `U`
normalised by the point `y`. Their constants depend only on the bounds listed in `IsSmallSlice`,
such as those for the discriminant of the lattice and the denominator of `U`.

As a point high in the upper half plane is `x + i t`, any point is `exp (i ∑ t_j ad N_j) x` with `x`
thick, `t_j ≥ 0` and commuting nilpotent lattice vectors `N_j`. Real parameters in place of `i t_j`
give thick points. So each point lies on a half plane with thick boundary, and the Phragmén–Lindelöf
principle extends a bound from the thick part, for a holomorphic function of polynomial growth, at
a cost that is polynomial in the thickness (`IsSmallSlice.peterssonNorm_le_pow_mul`). So a
holomorphic function of bounded norm vanishes if its norm is much smaller on the thick part than on
a larger set
(`IsSmallSlice.eqOn_zero_of_forall_le_div`). A cusp form decays exponentially in `max t_j`
(`CuspPosition.peterssonNorm_le_exp`). The growth of forms and the bound for the dimensions of their
spaces rest on this.

Reference: Andreotti, Grauert, Algebraische Körper von automorphen Funktionen, 1961; Borel,
Pseudo-concavité et groupes arithmétiques; Borel, Automorphic forms on reductive groups, 2007, Thm
7.9; cf. Siegel 1955.
-/

open ChartedSet Matrix Complex Filter Topology

namespace HermitianDatum

variable {n k b : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut} {x y : Fin n → ℝ}
  {f : (Fin n → ℝ) → ℂ} {M : ℝ} {U : Submodule ℚ (Fin n → ℚ)} {τ : GrowthScale} {s : ℕ}

/-- **Exponential decay.** Let `f` be a cusp form of weight `k > 0` for a group of finite index
`L`, with Petersson norm at most `M`. Then its Petersson norm at `y` is at most
`2 ^ (n k) M exp (-t / L)`, where `c` writes `y = exp (i ∑ t_j ad N_j) x` with `x` thick and `t` is
the largest of the depths `t_j`. -/
theorem CuspPosition.peterssonNorm_le_exp (c : D.CuspPosition y b) (hk : 0 < k)
    (hf : f ∈ D.boundedForms Γ k) [Γ.FiniteIndex]
    (bound : ∀ x ∈ D.domain, D.peterssonNorm k f x ≤ M) :
    D.peterssonNorm k f y ≤ 2 ^ (n * k) * M * Real.exp (-(‖c.depth‖ / Γ.index)) := by
  -- At depth zero the bound `M` suffices.
  obtain zero | ne := eq_or_ne c.depth 0
  · grw [zero, ← bound y c.isTranslate.1, ← one_le_pow₀ one_le_two] <;> simp [peterssonNorm_nonneg]
  -- Let `t = t_j` be the largest depth. The point `y` lies on the ray of `N_j` from the point `p`
  -- that has the same depths in the other directions.
  have : Nonempty (Fin c.m) := (Function.ne_iff.1 ne).nonempty
  obtain ⟨j, largest : |c.depth j| = _⟩ := (IsGreatest.pi_norm c.depth).1
  rw [abs_of_nonneg (c.depth_nonneg j)] at largest
  have hx := c.isThick.mem
  let e : Fin c.m → ℕ := Pi.single j 1
  obtain ⟨p, hp⟩ := c.exists_isTranslate (fun l => I * c.depth l - I * ‖c.depth‖ * e l)
    (fun l => by obtain rfl | ne := eq_or_ne l j <;> simp [e, *, c.depth_nonneg]) c.x hx
  calc _ = D.peterssonNorm k f (D.translate (c.translation (I * ‖c.depth‖ * e ·)) p) := by
        simp [← hp.translate_mul, ← AddChar.map_add_eq_mul, Pi.add_def,
          c.isTranslate.translate_eq]
    _ ≤ _ := c.toCusp.peterssonNorm_le_exp hk hf bound hp.1 (by simp [e]) (norm_pos_iff.2 ne)

/-- A cusp form of positive weight for a group of index `L` is `O(exp (-t / L))` in the largest
depth `t`. -/
theorem exists_peterssonNorm_le_exp (hk : 0 < k) (hf : f ∈ D.boundedForms Γ k) [Γ.FiniteIndex] :
    ∃ C ≥ 0, ∀ {y b} (c : D.CuspPosition y b),
      D.peterssonNorm k f y ≤ C * Real.exp (-(‖c.depth‖ / Γ.index)) :=
  have ⟨M, le_M⟩ := hf.2.2
  ⟨2 ^ (n * k) * M, by positivity [peterssonNorm_nonneg.trans (le_M _ base_mem_domain)],
    (·.peterssonNorm_le_exp hk hf le_M)⟩

/-- On the closed upper half plane the parameters `ζ t_j` have nonnegative imaginary parts. -/
theorem CuspPosition.im_mul_depth_nonneg (c : D.CuspPosition y b) {ζ : ℂ} (hζ : 0 ≤ ζ.im) (j) :
    0 ≤ (ζ * c.depth j).im := by
  simpa using mul_nonneg hζ (c.depth_nonneg j)

/-- **A half plane through a point near a cusp.** Let `c` write `y = exp (i ad N) x`, where
`N = ∑ t_j N_j` is a nonnegative combination of commuting nilpotent integral vectors
(`CuspPosition`), and let `N ∈ U ⊗ ℝ`. Near each point of the closed upper half plane, the curve
`ζ ↦ exp (ζ ad N) x` is a holomorphic map to the subdomain `X ∩ (y + U ⊗ ℝ)`. -/
theorem CuspPosition.isHolomorphicMap_ray (c : D.CuspPosition y b)
    (hU : D.IsNormalisedSubalgebra U y) (mem : c.combination c.depth ∈ U.realSpan) :
    ChartedSet.IsHolomorphicMap (D.slice U y) D.harishChandraCoord
      (fun ζ : ℂ => D.translate (c.translation (ζ * c.depth ·)) c.x) {ζ | 0 ≤ ζ.im} := by
  -- Near a point `ζ` the curve `β` is a holomorphic map to `X`, as its parameters are analytic.
  have hx := c.isThick.mem
  let z (ζ : ℂ) (j) := ζ * c.depth j
  let β (ζ) := D.translate (c.translation (z ζ)) c.x
  refine .of_locally fun ζ hζ => ⟨β, ?_, .rfl⟩
  have upper := c.im_mul_depth_nonneg hζ
  have holomorphic : D.IsHolomorphicMap β {ζ} :=
    Cusp.isHolomorphicMap_translate (isHolomorphicMap_const hx) (.pi fun _ => by fun_prop)
      (Cusp.isTranslate_translate hx upper)
  suffices inside : ∀ᶠ ω in 𝓝 ζ, β ω ∈ D.slice U y from
    { holomorphic with eventually_mem := forall_eq.2 inside }
  -- For `ω` near `ζ` all `t_j Im ω ≥ -1`. So a translate `w` exists, as `∑ N_j` is short at `x`.
  have near : ∀ᶠ ω in 𝓝 ζ, ∀ j, -1 ≤ (z ω j).im := eventually_all.2 fun j =>
    (Continuous.tendsto (by fun_prop) ζ).eventually_const_le (neg_one_lt_zero.trans_le (upper j))
  filter_upwards [near] with ω hω
  obtain ⟨w, hw⟩ := c.exists_isTranslate_of_neg_le_im hx (fun _ => zero_le_one)
    (by grw [c.hodgeNormSq_sum_le, pi_norm_const_le, norm_one, one_pow]) hω
  -- It lies in the subdomain, as `ω N` lies in `U ⊗ ℂ`.
  rw [show β ω = w from hw.translate_eq, ← slice_eq_of_mem (c.mem_slice hU mem)]
  refine (hU.of_mem_slice (c.mem_slice hU mem)).mem_slice_of_isTranslate ?_ hw
  convert Submodule.smul_mem _ ω (Submodule.ofReal_mem_piBaseChange_iff.2 mem)
  ext
  simp [z, c.combination_apply, Finset.mul_sum, mul_assoc]

namespace IsSmallSlice

variable (slice : D.IsSmallSlice U y τ s)
include slice

/-- **The maximum principle.** Let `S = X ∩ (y + U ⊗ ℝ)`, where the term `τ s` of a fast growing
sequence bounds the discriminant and the marks of `S` (`IsSmallSlice`). Call a point `κ`-thick
if nonzero integral vectors have squared Hodge norm at least `1 / κ` there. Let `f` be holomorphic
on `S` and of polynomial growth there. If its Petersson norm in weight `k` is at most `M` at
the `τ (s + 40)`-thick points of `S`, then it is at most `(2 κ) ^ (n k) M` at the `κ`-thick ones. So
the values away from the cusps bound those near them; the offset `40` in the sequence
(`GrowthScale`) leaves room for the thickness of the foot of a cusp position. -/
theorem peterssonNorm_le_pow_mul
    (hf : ChartedSet.IsHolomorphic (D.slice U y) D.harishChandraCoord f)
    (moderate : IsPolyBounded (𝓟 (D.slice U y)) f id)
    (bound : ∀ z ∈ D.thickPart U y (τ (s + 40)), D.peterssonNorm k f z ≤ M)
    {κ : ℝ} (hx : x ∈ D.thickPart U y κ) : D.peterssonNorm k f x ≤ (2 * κ) ^ (n * k) * M := by
  -- Take the ray `β` from a thick point `o` through `x`, and let `F` be the value of `f` along it.
  replace slice := slice.of_mem_slice hx.1
  simp only [thickPart, ← slice_eq_of_mem hx.1] at hf moderate bound
  obtain ⟨c, mem, near, -⟩ := slice.exists_cuspPosition_of_isThick hx.2
  have hβ := c.isHolomorphicMap_ray slice.isNormalisedSubalgebra mem
  have ho := c.isThick.mem
  let z (ζ : ℂ) (j) := ζ * c.depth j
  let β (ζ) := D.translate (c.translation (z ζ)) c.x
  let F (ζ) := c.slashValue k f c.x (z ζ)
  have translate (ζ : ℂ) (hζ : 0 ≤ ζ.im) := c.isTranslate_translate ho (c.im_mul_depth_nonneg hζ)
  -- It is holomorphic, as `f ∘ β` is. It grows polynomially, as `|F| ≤ |f ∘ β|` and both `β` and
  -- `f` do.
  have holomorphic (ζ : ℂ) (hζ : 0 ≤ ζ.im) : DifferentiableAt ℂ F ζ :=
    have parameters : AnalyticAt ℂ z ζ := .pi fun _ => by fun_prop
    (Cusp.analyticAt_slashValue ho parameters (c.im_mul_depth_nonneg hζ)
      (hf.analyticOnNhd_comp hβ ζ hζ)).differentiableAt
  have F_le {ζ : ℂ} (hζ : 0 ≤ ζ.im) : ‖F ζ‖ ≤ D.peterssonNorm k f (β ζ) :=
    Cusp.norm_slashValue_le_peterssonNorm (c.im_mul_depth_nonneg hζ) (translate ζ hζ)
  have ray : IsPolyBounded (𝓟 {ζ | 0 ≤ ζ.im}) β id :=
    (Cusp.isPolyBounded_translate ho).comp_tendsto
      (tendsto_principal_principal.2 fun _ => c.im_mul_depth_nonneg)
      (.pi fun j => isPolyBounded_self.mul (isPolyBounded_const _))
  have growth : IsPolyBounded (𝓟 {ζ | 0 ≤ ζ.im}) F id :=
    (moderate.comp_tendsto hβ.mapsTo.tendsto ray).norm.of_le <| eventually_principal.2 fun ζ hζ =>
      (F_le hζ).trans (peterssonNorm_le_norm (translate ζ hζ).1)
  -- The real points of the ray are thick like `o`. Apply the Phragmén–Lindelöf principle.
  have real (t : ℝ) : ‖F t‖ ≤ M :=
    have ht : 0 ≤ (t : ℂ).im := (ofReal_im t).ge
    have thick : D.IsThick (τ (s + 40)) (β t) :=
      c.isThick_of_isTranslate (r := t • c.depth) (by small) (by simpa using translate t ht)
    (F_le ht).trans (bound _ ⟨hβ.mapsTo ht, thick⟩)
  have maximum : ‖F I‖ ≤ M := norm_le_of_norm_ofReal_le holomorphic growth real (by simp)
  -- From `o` to `x` the metric grows little, as `o` is within `2 κ` of `x`.
  exact (c.peterssonNorm_le_norm_slashValue near k f).trans
    (mul_le_mul_of_nonneg_left maximum (pow_pos near.pos _).le)

/-- **A vanishing principle.** Let `S = X ∩ (y + U ⊗ ℝ)` be a slice of the domain `X` whose
discriminant and marks are bounded by the term `τ s` of a fast growing sequence
(`IsSmallSlice`). Let `f` be holomorphic on `S`, with Petersson norm in weight `k` bounded on `S`.
Call a point `κ`-thick if nonzero integral vectors have squared Hodge norm at least `1 / κ` there.
Suppose that each bound `B` for the norm at the `κ`-thick points of `S` gives the bound `B / 2 ^ l`
at the `τ (s + 40)`-thick ones, where `l > κ n k`. Then `f` vanishes on `S`. The thickness
`τ (s + 40)` is that of `peterssonNorm_le_pow_mul`, whose loss `(2 κ) ^ (n k)` is below `2 ^ l`. -/
theorem eqOn_zero_of_forall_le_div
    (hf : f ∈ bounded (D.slice U y) D.harishChandraCoord D.kernelMetric k) {κ l : ℕ}
    (gain : κ * (n * k) < l)
    (improves : ∀ B, (∀ w ∈ D.thickPart U y κ, D.peterssonNorm k f w ≤ B) →
      ∀ z ∈ D.thickPart U y (τ (s + 40)), D.peterssonNorm k f z ≤ B / 2 ^ l) :
    Set.EqOn f 0 (D.slice U y) := by
  have moderate : IsPolyBounded (𝓟 (D.slice U y)) f id :=
    isPolyBounded_of_mem_bounded (Set.sep_subset ..) hf
  -- The gain outweighs the loss in the maximum principle, so each bound on the thick part halves.
  have zero : ∀ z ∈ D.thickPart U y (τ (s + 40)), D.peterssonNorm k f z ≤ 0 :=
    Real.le_of_forall_le_half (hf.2.imp fun _ le w hw => le w hw.1) fun M hM bound z hz => calc
      _ ≤ (2 * κ) ^ (n * k) * M / 2 ^ l :=
        improves _ (fun _ => slice.peterssonNorm_le_pow_mul hf.1 moderate bound) z hz
      _ ≤ (2 ^ κ) ^ (n * k) * M / 2 ^ (κ * (n * k) + 1) := by
        have base : (2 * κ : ℝ) ≤ 2 ^ κ := mod_cast Nat.mul_le_pow (by simp) κ
        grw [base, pow_le_pow_right₀ one_le_two (Nat.add_one_le_iff.2 gain)]
      _ = (0 + M) / 2 := by simp [pow_succ, pow_mul, field]
  -- By the maximum principle the bound zero extends to the slice.
  intro x hx
  obtain ⟨κ, thick⟩ := exists_isThick hx.1
  have nonpos : D.peterssonNorm k f x ≤ 0 := by
    simpa using slice.peterssonNorm_le_pow_mul hf.1 moderate zero ⟨hx, thick⟩
  exact not_not.1 ((peterssonNorm_pos_iff hx.1).not.1 nonpos.not_gt)

end IsSmallSlice

end HermitianDatum
