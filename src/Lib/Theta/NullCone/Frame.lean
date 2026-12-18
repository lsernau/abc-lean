import Lib.Complex.RiemannDomain.Plurisubharmonic
import Lib.Elimination.Tactic
import Lib.Theta.SiegelSpace.BergmanCurvature
import Lib.Theta.NullCone.Immersion

/-!
# The Bergman density of tangent frames of Siegel space

This file measures tangent vectors of Siegel space by a density whose logarithm is plurisubharmonic
and which has an algebraic upper bound, for use in `Lib.Theta.Height.ArakelovInequality`. A frame is
a point `τ` of Siegel space of genus `g = |ι|` with `m` tangent vectors, indexed by the type `σ`.
Its density is `G ^ g (det Im τ)²`, where `G` is the Gram determinant of the vectors for the Bergman
metric (`bergmanDensity`).

Let `θ` list the theta constants of level `M`, and let `J` be the vector of the `m × m` minors of
the forms `θ_a dθ_b - θ_b dθ_a` on the frame (`frameMinor`). If `M` is divisible by a high power of
six (`largeThetaLevel`; the proof uses its power of two), the density is at most a constant times
`‖J‖ ^ (2 g) / ‖θ‖ ^ (4 g m + 8)`, divided by a small power of a normalised cusp form
(`exists_bergmanDensity_pow_mul_prod_le`). For the partial derivatives of a holomorphic map to
Siegel space its logarithm is plurisubharmonic, by the curvature of the Bergman metric. This gives a
plurisubharmonic weight that compares `‖θ‖` with `‖J‖` (`exists_plurisubharmonic_mul_norm_le`).

Reference: Cadorel, Subvarieties of quotients of bounded symmetric domains, 2022, Prop. 2.4, Thm 2;
Brunebarbe, A strong hyperbolicity property of locally symmetric varieties, 2020, §8 (arXiv
numbering).
-/

open Matrix Real
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace SiegelSpace

variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {M : ℕ} [NeZero M]

local notation "g" => Fintype.card ι
local notation "m" => Fintype.card σ
local notation "∞" => NormedField.toAbsoluteValue ℂ

/-! ### Growth

Both `det (Im τ)` and the Bergman metric are bounded by powers of the factor `Λ` by which the norm
of the vector of unitary theta functions of an even level `N` can vary on the torus. It is the
exponential of `localHeightError`. If `N` is a high power of two, `Λ` grows slowly at the
boundary. -/

/-- **The density is bounded by the minors.** Let `N` be even, with `2 N ∣ M`. Let `J` list the
minors of the forms `θ_a dθ_b - θ_b dθ_a` on `m` tangent vectors at `τ`. Their Bergman density has
`density · ‖θ‖ ^ (4 g m + 8) ≤ C Λ ^ (8 (g m + 1)) ‖J‖ ^ (2 g)`, with `C` independent of `τ` and of
the vectors. Here `Λ`, the exponential of `localHeightError`, bounds how much the norm of the theta
functions of level `N` varies on the torus of `τ`. -/
theorem exists_bergmanDensity_le {N : ℕ} [NeZero N] (even : Even N) (dvd : 2 * N ∣ M) :
    ∃ C ≥ 0, ∀ (τ : SiegelSpace ι) (B : σ → Sym2 ι → ℂ),
      τ.bergmanDensity B * ‖τ.thetaNull M‖ ^ (4 * g * m + 8) ≤
        C * exp (τ.localHeightError ∞ N) ^ (8 * (g * m + 1)) *
          ‖frameMinor (τ.thetaNull M) (τ.thetaNullDeriv M <| B ·)‖ ^ (2 * g) := by
  -- Bound `‖θ‖` by `S = max |θ|`, and the two factors of the density by negative powers of `S`.
  let n : ℝ := Fintype.card (ThetaChar ι N)
  obtain ⟨C, C_nonneg, metric_le⟩ := exists_norm_bergmanCoord_le (ι := ι) even dvd
  refine ⟨C ^ (2 * g * m) * n ^ 4, by positivity, fun τ B ↦ ?_⟩
  set S := τ.thetaMax
  set Λ := exp (τ.localHeightError ∞ N)
  set J := ‖frameMinor (τ.thetaNull M) (τ.thetaNullDeriv M <| B ·)‖
  have S_pos : 0 < S := τ.thetaMax_pos
  have det_le : τ.imPart.det ≤ (n * Λ ^ 2) ^ 2 / S ^ 4 :=
    (le_div_iff₀' (by positivity)).2 (τ.thetaMax_pow_four_mul_det_imPart_le even)
  -- The forms `θ_a dθ_b - θ_b dθ_a` bound the Bergman length with a factor `K`, so their minors
  -- bound the volume.
  let K := C * Λ ^ 4 / S ^ 2
  have length_le (c : σ → ℂ) :
      ‖∑ s, c s • τ.bergmanCoord (B s)‖ ≤ K * ‖∑ s, c s • τ.thetaNullWedge M (B s)‖ := by
    simpa using metric_le τ (∑ s, c s • B s)
  have volume_le : (gramDet fun s ↦ τ.bergmanCoord (B s)) ≤ (K ^ m * J) ^ 2 :=
    gramDet_le_mul_norm_maximalMinor (by positivity) length_le
  -- The powers of `S` cancel.
  calc τ.bergmanDensity B * ‖τ.thetaNull M‖ ^ (4 * g * m + 8)
      ≤ ((K ^ m * J) ^ 2) ^ g * ((n * Λ ^ 2) ^ 2 / S ^ 4) ^ 2 * S ^ (4 * g * m + 8) := by
        rw [bergmanDensity]
        gcongr
        · exact gramDet_nonneg _
        · exact τ.posDef_im.det_pos.le
        · exact τ.norm_thetaNull_le_thetaMax ..
    _ = _ := by
        simp only [K, div_pow, mul_pow]
        field

/-- **The minors bound the density, up to a small power of a cusp form.** Let `ρ` be the density
(`bergmanDensity`) of `m ≤ g²` tangent vectors at a point of Siegel space, and let `J` list the
minors of the forms `θ_a dθ_b - θ_b dθ_a` on them, for the theta nulls `θ` of a level `M` divisible
by `largeThetaLevel (g + n)`. Let `χ` be a product of `4 ^ g` theta nulls of level four, one from
each class of characteristics modulo two (chosen by `d`); so `r = |χ| / ‖θ‖ ^ 4 ^ g` tends to zero
at the boundary. Then `r (ρ ‖θ‖ ^ (4 g m + 8)) ^ q ≤ C ‖J‖ ^ (2 g q)` for `q = 4 ^ g (n + 1)`. In
the statement the powers of `‖θ‖` are collected: `4 ^ g b = (4 g m + 8) q - 4 ^ g`. -/
theorem exists_bergmanDensity_pow_mul_prod_le {n : ℕ} (large : largeThetaLevel (g + n) ∣ M)
    (m_le : m ≤ g ^ 2) {d : _ → ThetaChar ι 4} (parity : ∀ s, (d s).parity = s) :
    letI q := 4 ^ g * (n + 1)
    letI b := 2 * g * (n + 1) * (2 * m) + (8 * n + 7)
    ∃ C : ℝ, ∀ (τ : SiegelSpace ι) (B : σ → Sym2 ι → ℂ),
      ‖τ.bergmanDensity B ^ q • ∏ s, τ.thetaNull 4 (d s)‖ * ‖τ.thetaNull M‖ ^ (4 ^ g * b) ≤
        C * ‖frameMinor (τ.thetaNull M) (τ.thetaNullDeriv M <| B ·)‖ ^ (2 * g * q) := by
  -- Raise the last bound, at the level `2 ^ (k + 1)`, to the power `q`. Then `Λ` has the exponent
  -- `e`, and `r Λ ^ e` is bounded as soon as `2 e ≤ 4 ^ k`.
  set q := 4 ^ g * (n + 1)
  let k := 2 * g + m + n + 2
  let e := 8 * (g * m + 1) * q
  have succ_le (x : ℕ) : x + 1 ≤ 4 ^ x := Nat.lt_pow_self (by norm_num)
  have e_le : 2 * e ≤ 4 ^ k := calc
    _ ≤ 16 * ((g + 1) * (m + 1)) * (4 ^ g * (n + 1)) := by lia
    _ ≤ 16 * (4 ^ g * 4 ^ m) * (4 ^ g * 4 ^ n) := by grw [succ_le, succ_le, succ_le]
    _ = 4 ^ k := by ring
  have dvd : 2 * 2 ^ (k + 1) ∣ M :=
    pow_succ' 2 _ ▸ two_pow_dvd_of_largeThetaLevel_dvd large (by lia)
  obtain ⟨C, C_nonneg, growth⟩ :=
    exists_bergmanDensity_le (ι := ι) (σ := σ) (by simp [parity_simps]) dvd
  refine ⟨C ^ q * exp ((e + 2) * g), fun τ B ↦ ?_⟩
  have nonneg : 0 ≤ τ.bergmanDensity B := by
    unfold bergmanDensity gramDet
    positivity
  set J := frameMinor (τ.thetaNull M) (τ.thetaNullDeriv M <| B ·)
  let r := ‖∏ s, τ.thetaNull 4 (d s)‖ / ‖τ.thetaNull M‖ ^ 4 ^ g
  set Λ := exp (τ.localHeightError ∞ (2 ^ (k + 1)))
  have paid : r * Λ ^ e ≤ exp ((e + 2) * g) :=
    norm_prod_thetaNull_mul_pow_le (four_dvd_of_largeThetaLevel_dvd large) parity e_le
  calc _ = r * (τ.bergmanDensity B * ‖τ.thetaNull M‖ ^ (4 * g * m + 8)) ^ q := by
        have null_ne := τ.thetaNull_ne_zero large
        rw [norm_smul_of_nonneg (by positivity)]
        unfold r q
        field [norm_ne_zero_iff.2 null_ne]
    _ ≤ r * (C * Λ ^ (8 * (g * m + 1)) * ‖J‖ ^ (2 * g)) ^ q := by
        grw [growth τ B]
    _ = C ^ q * (r * Λ ^ e) * ‖J‖ ^ (2 * g * q) := by ring
    _ ≤ _ := by grw [paid]

/-! ### Holomorphic maps to Siegel space

On a Riemann domain over `ℂ ^ m`, `∂ f x` lists the partial derivatives of `f` at `x`. -/

variable {X : Type} [TopologicalSpace X] {p : RiemannDomain X (σ → ℂ)}

local notation "∂" f:max x:max => fun s ↦ RiemannDomain.fderiv p ℂ f x (Pi.single s 1)

/-- For holomorphic `c` and `y`, the minors of the forms `y_a dy_b - y_b dy_a` on the coordinate
vectors are multiplied by `c ^ (2 m)` when `y` is multiplied by `c`. -/
theorem _root_.RiemannDomain.frameMinor_smul {κ : Type} [Fintype κ] {c : X → ℂ} {y : X → κ → ℂ}
    (hc : p.Holomorphic c) (hy : p.Holomorphic y) (x : X) :
    frameMinor (c x • y x) (∂ (fun x ↦ c x • y x) x) =
      (c x ^ 2) ^ m • frameMinor (y x) (∂ y x) := by
  have product_rule (v) : p.fderiv ℂ (fun x ↦ c x • y x) x v =
      c x • p.fderiv ℂ y x v + p.fderiv ℂ c x v • y x := by
    simpa using! congr($(fderiv_fun_smul (hc x).differentiableAt
      (hy x).differentiableAt) v)
  -- The wedge is bilinear and alternating, so the derivative of `c` drops out.
  have rows (v) : wedge (c x • y x) (p.fderiv ℂ (fun x ↦ c x • y x) x v) =
      c x ^ 2 • wedge (y x) (p.fderiv ℂ y x v) := by
    simp [product_rule, smul_smul, sq]
  simp only [frameMinor, rows]
  exact maximalMinor_smul ..

/-- **A plurisubharmonic weight that compares the nulls with the minors.** Let `τ` be a holomorphic
map to Siegel space, and let `M` be divisible by `largeThetaLevel (g + n)`. Let `θ` list the nulls
of `τ`, and let `J` list the minors of the forms `θ_a dθ_b - θ_b dθ_a` on the coordinate vectors.
Put `q = 4 ^ g (n + 1)` and `b = (4 g m + 8) (n + 1) - 1`. For each point at which `J` is not zero
there is a complex function `F`, not zero at that point, such that `log |F|` is plurisubharmonic and
`|F| ‖θ‖ ^ (4 ^ g b) ≤ C ‖J‖ ^ (2 g q)` everywhere. -/
theorem exists_plurisubharmonic_mul_norm_le {τ : X → SiegelSpace ι}
    (hτ : p.Holomorphic (fun x ↦ (τ x).coord)) {n : ℕ}
    (large : largeThetaLevel (g + n) ∣ M) :
    letI θ x := (τ x).thetaNull M
    letI J x := frameMinor (θ x) (∂ θ x)
    letI q := 4 ^ g * (n + 1)
    letI b := 2 * g * (n + 1) * (2 * m) + (8 * n + 7)
    ∀ x₀, J x₀ ≠ 0 → ∃ (F : X → ℂ) (C : ℝ),
      p.Plurisubharmonic (fun x ↦ ENNReal.log ‖F x‖ₑ) ∧ F x₀ ≠ 0 ∧
        ∀ x, ‖F x‖ * ‖θ x‖ ^ (4 ^ g * b) ≤ C * ‖J x‖ ^ (2 * g * q) := by
  -- By the chain rule `J` lists the minors of the frame of the partial derivatives of `τ`.
  have chain (x v) : p.fderiv ℂ (fun x ↦ (τ x).thetaNull M) x v =
      (τ x).thetaNullDeriv M (p.fderiv ℂ (fun x ↦ (τ x).coord) x v) := by
    simpa [Function.comp_def] using! congr($(fderiv_comp (p x)
      (analyticAt_thetaNull (M := M) _).differentiableAt (hτ x).differentiableAt) v)
  simp only [chain]
  intro x₀ ne
  -- At `x₀` a minor is not zero, so this frame `B` is linearly independent. Hence `m ≤ g²`,
  -- and its density `ρ` is not zero.
  let B (x) := ∂ (fun x ↦ (τ x).coord) x
  let ρ (x) := (τ x).bergmanDensity (B x)
  have independent : LinearIndependent ℂ fun s ↦ (τ x₀).bergmanCoord (B x₀ s) :=
    .map' (.of_comp ((τ x₀).thetaNullWedge M) (maximalMinor_ne_zero_iff.1 ne)) _
      (LinearMap.ker_eq_bot.2 (τ x₀).bergmanCoord_injective)
  have m_le : m ≤ g ^ 2 := by
    simpa [sq, Module.finrank_matrix] using independent.fintype_card_le_finrank
  have ρ_pos : 0 < ρ x₀ :=
    mul_pos (pow_pos (gramDet_pos_iff.2 independent) _) (pow_pos (τ x₀).posDef_im.det_pos 2)
  -- Take the power `q` of `ρ` times a product of nulls, one from each class modulo `2`, that is not
  -- zero at `x₀`. This cusp form offsets the growth of `ρ` at the boundary.
  choose d parity d_ne using (τ x₀).exists_parity_eq_thetaNull_ne_zero
  obtain ⟨C, growth⟩ := exists_bergmanDensity_pow_mul_prod_le large m_le parity
  let F (x) := ρ x ^ (4 ^ g * (n + 1)) • ∏ s, (τ x).thetaNull 4 (d s)
  refine ⟨F, C, ?_, by simp [F, ρ_pos.ne', Finset.prod_eq_zero_iff, d_ne], fun x ↦ growth ..⟩
  -- The logarithm of `ρ` is plurisubharmonic by the curvature of the metric, and the nulls are
  -- holomorphic.
  simp only [F, eNorm_smul, eNorm_pow, ENNReal.log_mul_add, ENNReal.log_pow]
  have power := (plurisubharmonic_log_bergmanDensity hτ).const_mul (4 ^ g * (n + 1)).cast_nonneg
  exact fun x ↦ (power x).add_log_enorm
    (Finset.analyticAt_fun_prod _ fun s _ ↦ analyticAt_pi_iff.1 (hτ.thetaNull 4 x) (d s))

end SiegelSpace

end
