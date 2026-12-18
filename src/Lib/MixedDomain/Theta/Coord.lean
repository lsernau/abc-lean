import Lib.MixedDomain.Theta.Coset
import Lib.Theta.Estimates.Size
import Lib.Theta.Torus.Power
import Lib.Theta.LineBundle.Point

/-!
# Theta coordinates embed the fibres

This file shows that the theta coordinates `M.thetaCoord` embed each fibre of a mixed domain over
its pure base, taken modulo the integral translations (those by `4 V_ℤ` and `W_ℤ`), in projective
space, in the sense of an injective immersion.
For a point `p = (y, v, s)` the coordinates are indexed by a characteristic `c` of level four
and a kind `o`, which is a coordinate `some k` of `W` or the base kind `none`. Up to a common
factor, the entry `(o, c)` is `exp (2 π i χ_o s)` times a theta function at the image `x_o = ε_o v`
of `v` under an endomorphism; here `χ_o s = -s k` for `some k`, while `χ_o = 0` and `x_o = v` for
the base kind.

These are the coordinates of a tuple of points of the theta line bundle (`bundlePoint`), on which
translations act through a Heisenberg group. Integral translations multiply the coordinates by a
scalar (`unitaryCoord_intTranslation_smul`). The resulting map on the quotient of a fibre is
injective (`exists_eq_intTranslation_smul`) and an immersion
(`eq_zero_of_fderiv_coord_mem_span`): the coordinates of the base kind determine `v`, by
Lefschetz's theorem for points and for tangent vectors, and then those of kind `some k` determine
`s k`. The file also estimates the unitary coordinates. The projective models in
`Lib.MixedDomain.Model` are built on these results.

Reference: Mumford, *Abelian Varieties*, 1970, §§2–3 (the Lefschetz embedding theorem).
-/

open Matrix Complex SiegelSpace
open scoped Real

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (M : PolarizedMixedDatum n α β) {p q : M.Point}

/-! ### The unitary normalisation -/

/-- The coordinates of kind `o` define the same projective point as the unitary theta functions at
`x_o`. -/
theorem proportional_coord (p : M.Point) (o : Option β) :
    Proportional ((M.τ p.y).unitaryThetaVector 4 (M.torusPoint o p)) fun c =>
      M.thetaCoord p (o, c) :=
  ⟨exp (M.logFactor p + 2 * π * I * character ℂ o p.s), exp_ne_zero _,
    funext (by simp [thetaCoord, unitaryCoord, exp_add, mul_assoc])⟩

variable {M} in
/-- An automorphism `σ` of `ℂ` carries the theta coordinates of `p` to a multiple of those of `q` if
and only if it does so for the unitary coordinates. -/
theorem proportional_comp_coord_iff {σ : ℂ ≃+* ℂ} :
    Proportional (σ ∘ M.thetaCoord p) (M.thetaCoord q) ↔
      Proportional (σ ∘ M.unitaryCoord p) (M.unitaryCoord q) := by
  have left := (M.proportional_unitaryCoord p).map σ
  have right := M.proportional_unitaryCoord q
  exact ⟨fun h => left.trans (h.trans right.symm), fun h => left.symm.trans (h.trans right)⟩

/-! ### Estimates for the coordinates -/

/-- The coordinates of one kind have no common zero. -/
theorem exists_coord_ne_zero (p : M.Point) (o : Option β) :
    ∃ c, M.thetaCoord p (o, c) ≠ 0 :=
  Function.ne_iff.1 <|
    (M.proportional_coord p o).ne_zero ((M.τ p.y).unitaryThetaVector_ne_zero (by decide) _)

/-- A unitary coordinate of kind `o` has modulus at most `exp (-2 π Im χ_o s) max |θ|`. -/
theorem norm_unitaryCoord_le_exp_mul (p : M.Point) (c) : ‖M.unitaryCoord p c‖ ≤
    Real.exp (2 * π * -(character ℂ c.1 p.s).im) * (M.τ p.y).thetaMax :=
  norm_mul_le_of_le (by simp [norm_exp])
    ((norm_unitaryThetaVector_apply _).trans_le ((M.τ p.y).norm_theta_le_thetaMax _))

/-- A theta coordinate of kind `o` has modulus at most
`exp (Re logFactor p - 2 π Im χ_o s) max |θ|`. -/
theorem norm_thetaCoord_le_exp_mul (p : M.Point) (c) : ‖M.thetaCoord p c‖ ≤
    Real.exp ((M.logFactor p).re + 2 * π * -(character ℂ c.1 p.s).im) * (M.τ p.y).thetaMax := by
  grw [Real.exp_add, mul_assoc, ← norm_unitaryCoord_le_exp_mul]
  simp [thetaCoord, norm_exp]

/-! ### Invariance -/

/-- If `p` and `q` differ only in their components in `W_ℂ`, the coordinates of kind `o` at `q` are
those at `p` times `exp (2 π i χ_o (q.s - p.s))`. -/
theorem coord_eq_exp_mul (y_eq : q.y = p.y) (v_eq : q.v = p.v) (c : Option β × ThetaChar α 4) :
    M.thetaCoord q c = exp (2 * π * I * character ℂ c.1 (q.s - p.s)) * M.thetaCoord p c := by
  simp only [thetaCoord, unitaryCoord, logFactor, Point.abelianFibreCoord,
    torusPoint_apply, y_eq, v_eq,
    map_sub, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← exp_add]
  ring_nf

/-- A point `p = (y, v, s)` seen on the theta line bundle of the abelian variety of `τ y`, so that
the laws of that bundle apply to its coordinates. It gives one point for each block `o` of
coordinates (a kind): the point `ε_o v / 4`, for the endomorphism `ε_o` of `V`, with the
scale `exp (2 π i χ_o s)` for the linear form `χ_o = character o`. -/
def bundlePoint (p : M.Point) (o : Option β) : BundlePoint α :=
  ⟨(4 : ℝ)⁻¹ • M.torusPoint o p, 2 * π * I * character ℂ o p.s⟩

/-- The unitary coordinates of `p` are the coordinates of its points of the theta line bundle. -/
theorem bundleCoord_bundlePoint (p : M.Point) :
    (M.τ p.y).bundleCoord (M.bundlePoint p) = M.unitaryCoord p := by
  ext
  simp [bundleCoord, bundlePoint, unitaryCoord, thetaBasis, ← Nat.cast_smul_eq_nsmul ℝ]

theorem bundlePoint_dilate (t : ℝ) (p : M.Point) :
    M.bundlePoint (p.dilate t) = multiple t (M.bundlePoint p) := by
  ext <;> simp [bundlePoint, multiple, torusPoint_apply, mulVec_smul, mul_left_comm]

/-- The translation by `(l, m)` acts on the tuple of `p` as the tuple of the point `(y, l, m)`,
times the common scalar `exp (-π i E (l, v))`, where `E` is the polarisation. -/
theorem bundlePoint_translate (l : α ⊕ α → ℝ) (m : β → ℂ) (p : M.Point) :
    M.bundlePoint (p.translate l m) =
      commonScalar (-π * I * (bilinForm (-J _ ℤ) l p.v : ℝ)) *
        M.bundlePoint (.mk p.y l m) * M.bundlePoint p := by
  -- The symplectic form in the group law of the bundle pulls back to `E + χ_o ψ`.
  refine funext fun o => HeisenbergGroup.ext ?_ ?_
  · simp [bundlePoint, torusPoint, Point.translate, mulVec_add]
  · have cast : character ℂ o (ofReal ∘ M.pairing ℝ l p.v) = character ℝ o (M.pairing ℝ l p.v) :=
      (map_character ofRealHom o _).symm
    simp [bundlePoint, torusPoint, Point.translate, bilinForm_neg_J_ε, cast, -map_neg]
    ring

/-- The periods of the theta line bundle by which the translation by `(4 l, m) ∈ 4 V_ℤ × W_ℤ` moves
the points of `bundlePoint p`. -/
abbrev bundlePeriod (l : α ⊕ α → ℤ) (m : β → ℤ) (o : Option β) : BundlePeriod α :=
  ⟨M.ε o *ᵥ l, character ℤ o m⟩

/-- The integral translation by `(4 l, m)` acts on the tuple of `p` by periods and a common
scalar. -/
theorem bundlePoint_intTranslation_smul (l : α ⊕ α → ℤ) (m : β → ℤ) (p : M.Point) :
    M.bundlePoint (M.intTranslation l m • p) =
      commonScalar (-π * I * (bilinForm (-J _ ℤ) ((4 : ℝ) • (↑) ∘ l) p.v : ℝ)) *
        period (M.bundlePeriod l m) * M.bundlePoint p := by
  have periods :
      M.bundlePoint (.mk p.y ((4 : ℝ) • (↑) ∘ l) ((↑) ∘ m)) = period (M.bundlePeriod l m) := by
    ext (_ | _) <;>
      simp [bundlePoint, period, torusPoint_apply, mulVec_smul, ← intCast_comp_mulVec, mul_comm]
  rw [intTranslation_smul, bundlePoint_translate, periods]

/-- **Quasi-periodicity.** The integral translation by `(4 l, m)` multiplies all unitary theta
coordinates of `p = (y, v, s)` by the same factor `exp (-π i E (4 l, v))`, where `E` is the
polarisation. -/
theorem unitaryCoord_intTranslation_smul (l : α ⊕ α → ℤ) (m : β → ℤ)
    (p : M.Point) : M.unitaryCoord (M.intTranslation l m • p) =
      exp (-π * I * (bilinForm (-J _ ℤ) ((4 : ℝ) • (↑) ∘ l) p.v : ℝ)) • M.unitaryCoord p := by
  -- On the theta line bundle `p` moves by this scalar and by periods, which change no coordinate.
  have y_eq : (M.intTranslation l m • p).y = p.y := by simp [intTranslation_smul, Point.translate]
  simp [← bundleCoord_bundlePoint, y_eq, bundlePoint_intTranslation_smul, mul_assoc]

/-! ### Separation of points and of tangent vectors -/

/-- **Injectivity on a fibre.** Let `p = (y, v, s)` and `q` have the same component `y` in the
hermitian domain, and proportional unitary coordinates. Then `q` is the translate of `p` by some
`(4 l, m)` with integer vectors `l ∈ V` and `m ∈ W`. -/
theorem exists_eq_intTranslation_smul (y_eq : q.y = p.y)
    (unitary : Proportional (M.unitaryCoord p) (M.unitaryCoord q)) :
    ∃ l m, q = M.intTranslation l m • p := by
  -- Write `q` as a translate of `p`. By Lefschetz's theorem the points of the theta line bundle
  -- move by periods `c` and a common scale.
  obtain ⟨l, m, rfl⟩ : ∃ l m, q = p.translate l m :=
    ⟨q.v - p.v, q.s - (1 / 2 : ℂ) • ofReal ∘ M.pairing ℝ q.v p.v - p.s, by
      ext1 <;> simp [Point.translate, y_eq]⟩
  obtain ⟨b, a, c, eq⟩ : ∃ b a c,
      commonScalar b * M.bundlePoint (.mk p.y l m) = commonScalar a * period c := by
    simp only [← bundleCoord_bundlePoint, y_eq, bundlePoint_translate,
      proportional_bundleCoord_iff, mul_left_inj] at unitary
    exact ⟨_, unitary⟩
  -- The vector of the base kind is `l / 4`, and the central components of the kinds `none` and
  -- `some k` differ by `2 π i m k`.
  have l_eq : l = (4 : ℝ) • (↑) ∘ (c none).vector := funext fun i => by
    simpa [bundlePoint, period, torusPoint_apply, ε_none, inv_mul_eq_iff_eq_mul₀] using
      congr(($eq none).vector i)
  have m_eq : m = (↑) ∘ fun k => (c none).central - (c (some k)).central := funext fun k => by
    simpa [bundlePoint, period, ← sub_mul, mul_comm (2 * π * I)] using
      congr(($eq none).central - ($eq (some k)).central)
  exact ⟨_, _, by rw [l_eq, m_eq, intTranslation_smul]⟩

/-- **Immersion on a fibre.** Let `L` be the derivative of the theta coordinates at a point `p` of
the domain, and `d` a direction along the fibre (`d.y = 0`). If `L d` is a multiple of the
coordinates of `p`, then `d = 0`. -/
theorem eq_zero_of_fderiv_coord_mem_span {L : M.Point →L[ℝ] _} (hp : p ∈ M.domain)
    (hL : HasFDerivWithinAt M.thetaCoord L M.domain p) {d : M.Point} (vertical : d.y = 0)
    (mem : L d ∈ ℂ ∙ M.thetaCoord p) : d = 0 := by
  obtain ⟨μ, eq⟩ := Submodule.mem_span_singleton.1 mem
  -- The line `p + t d` stays in the fibre, where the period matrix is constant.
  have line_mem (t : ℝ) : (p + t • d).y ∈ M.pure.domain := by simpa [vertical] using hp
  have stationary (c) : HasDerivAt (fun t : ℝ ↦ M.thetaCoord (p + t • d) c)
      (μ * M.thetaCoord p c) 0 := by
    simpa [← eq] using
      hasDerivAt_pi.1 ((hL.hasLineDerivWithinAt d).hasLineDerivAt' (.of_forall line_mem)) c
  -- Along the line the coordinates of the base kind are multiples of the theta functions at
  -- `v + t d.v`, and these separate tangent vectors.
  have base (t : ℝ) : Proportional ((M.τ p.y).unitaryThetaVector 4 (p.v + t • d.v))
      fun c ↦ M.thetaCoord (p + t • d) (none, c) := by
    simpa [vertical, torusPoint_apply, ε_none] using M.proportional_coord (p + t • d) none
  choose a a_ne along using base
  have v_eq : d.v = 0 :=
    (M.τ p.y).eq_zero_of_hasDerivAt_smul (M := 4) (by decide) along (a_ne 0)
      (hasDerivAt_pi.2 fun c ↦ stationary (none, c))
      (Submodule.mem_span_singleton.2 ⟨μ, funext (by simp)⟩)
  -- So only `s` moves, and a coordinate of kind `o` is multiplied by `exp (2 π i t χ_o d.s)`.
  have rate (o) : 2 * π * I * character ℂ o d.s = μ := by
    obtain ⟨c, ne⟩ := M.exists_coord_ne_zero p o
    set χ := 2 * π * I * character ℂ o d.s
    have coord_eq (t : ℝ) :
        M.thetaCoord (p + t • d) (o, c) = exp (t * χ) * M.thetaCoord p (o, c) := by
      rw [M.coord_eq_exp_mul (p := p) (by simp [vertical]) (by simp [v_eq])]
      simp [χ, mul_left_comm (t : ℂ)]
    refine mul_right_cancel₀ ne (HasDerivAt.unique ?_ (stationary (o, c)))
    simpa [coord_eq] using ((hasDerivAt_mul_const χ).comp_ofReal.cexp (x := 0)).mul_const _
  -- The character of the base kind is zero, and that of the kind `some k` is `-s k`.
  have s_eq : d.s = 0 := funext fun k ↦ by simpa using (rate (some k)).trans (rate none).symm
  exact Point.ext vertical v_eq s_eq

/-! ### Reduction modulo integral translations -/

variable {M} in
/-- Every point has an integral translate, over the same pure point, with `‖v‖ ≤ 2` and
`|Re (s k)| ≤ 1` for all `k`. -/
theorem exists_intTranslation_smul_mem_box (p : M.Point) :
    ∃ l m, (M.intTranslation l m • p).y = p.y ∧ ‖(M.intTranslation l m • p).v‖ ≤ 2 ∧
      ∀ k, |((M.intTranslation l m • p).s k).re| ≤ 1 := by
  let l (j) := -round (p.v j / 4)
  have hl (j) : |4 * l j + p.v j| ≤ 2 := by grind [abs_sub_round (p.v j / 4)]
  let r (k) := ((M.intTranslation l 0 • p).s k).re
  have hm (k) : |-round (r k) + r k| ≤ 1 := by grind [abs_sub_round (r k)]
  use l, (-round <| r ·)
  simpa [r, intTranslation_smul, Point.translate, pi_norm_le_iff_of_nonneg, add_assoc] using
    And.intro hl hm

variable {M} in
/-- A bound `b` for the real parts of the coordinates of `s` gives `‖s‖ ≤ b + ‖Im s‖`. -/
theorem Point.norm_s_le {b : ℝ} (nonneg : 0 ≤ b) (re_le : ∀ k, |(p.s k).re| ≤ b) :
    ‖p.s‖ ≤ b + ‖im ∘ p.s‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
    (norm_le_abs_re_add_abs_im _).trans (add_le_add (re_le k) (norm_le_pi_norm (im ∘ p.s) k))

end PolarizedMixedDatum
