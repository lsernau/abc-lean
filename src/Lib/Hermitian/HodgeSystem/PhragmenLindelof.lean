import Lib.Complex.Multivalued.Liouville
import Lib.Hermitian.HodgeSystem.FixedPart

/-!
# A Phragmén–Lindelöf principle and normal functions

This file proves that equivariant normal functions of slow growth are constant, the analytic core of
the theorem of the fixed part for mixed variations. The space `Y` is the universal covering of the
set `Δ ≠ 0` in `ℂ^σ`, for a polynomial `Δ`, and `G` is a subgroup of finite index of its deck group.
A normal function is, classically, a holomorphic section of a family of complex tori. Here it is
given on `Y` by its real coordinates `u` in the period lattice, which determine the real parts of
its holomorphic coordinates `ζ` (`IsNormalFunction`).

Growth is compared with a function `n ≥ 1` such that `exp n |d|` is polynomially bounded for a
holomorphic `d` without zeros (`HasPluriharmonicMajorant`). Let `f` be holomorphic, `Re f = O(n)`,
and `f = O(√n)` above a ball. Then a bound for `Re f` above the ball holds on `Y`
(`phragmen_lindelof`), by the Bernstein–Walsh inequality. The squared length of an equivariant
normal function with `ζ = O(√n)` is touched from below at each point by such a `Re f`. So it is
constant, and by the maximum principle `u` is constant (`IsNormalFunction.flat`).
In differential form: let `V` and `T` be real analytic, `V` equivariant modulo a subspace `N` with
`V + l` normal for all `l ∈ N`, and `T = O(n)` invariant with invariant values, like the real part
of a logarithm. If `dV(w) + dT(i w)` has an equivariant primitive, then `dV = dT = 0`
(`fderiv_eq_zero_of_isNormalFunction`). This gives the rigid forms that
`Lib.Hermitian.HodgeSystem.GaugeSystem` needs. The function `T` is treated first, by pairing with an
invariant vector (`eq_of_conjugate`).

Reference: Steenbrink, Zucker, 1985; cf. André, Mumford-Tate groups of mixed Hodge structures and
the theorem of the fixed part, 1992.
-/

open Set Filter Topology Complex MvPolynomial Asymptotics
open scoped NNReal

/-- If `Re w ≤ 0` and `m` is a natural number, then `|1 + m (exp w - 1)| ≤ m² |w|² + 1`. -/
theorem Complex.norm_mul_exp_sub_le {w : ℂ} (hw : w.re ≤ 0) (m : ℕ) :
    ‖m * exp w - (m - 1 : ℝ)‖ ≤ m ^ 2 * ‖w‖ ^ 2 + 1 := by
  -- The number `exp w - 1` has absolute value at most `|w|` and a nonpositive real part.
  have norm_le {z : ℂ} (hz : z.re ≤ 0) : ‖exp z‖ ≤ 1 := by simpa [norm_exp]
  have close : ‖exp w - 1‖ ≤ ‖w‖ := by
    simpa using (convex_halfSpace_re_le 0).norm_image_sub_le_of_norm_deriv_le (f := exp) (x := 0)
      (C := 1) (by simp) (fun z hz => by simpa using norm_le hz) (by simp) hw
  have left : (exp w).re ≤ 1 := (re_le_norm _).trans (norm_le hw)
  -- So even the square of the left side is at most the right side, which is at least one.
  have sq_le : ‖m * exp w - (m - 1 : ℝ)‖ ^ 2 ≤ m ^ 2 * ‖w‖ ^ 2 + 1 := by
    grw [← close]
    simp [Complex.sq_norm, normSq_apply]
    nlinarith [mul_nonneg m.cast_nonneg (sub_nonneg.2 left)]
  nlinarith [sq_nonneg (m * ‖w‖)]

/-- **A barrier for the left half-plane.** There are entire functions that are arbitrarily large at
a given point of the right half-plane, although they are `O(exp |Re w|)`, and at most `exp |w|²`
where `Re w ≤ 0`. -/
theorem Complex.exists_differentiable_lt_norm_of_re_pos {a : ℂ} (pos : 0 < a.re) (K : ℝ) :
    ∃ B : ℂ → ℂ, Differentiable ℂ B ∧ (B =O[⊤] fun w => |w.re|.exp) ∧
      (∀ w, w.re ≤ 0 → ‖B w‖ ≤ (‖w‖ ^ 2).exp) ∧ K < ‖B a‖ := by
  -- Take `B = g ^ m²` with `g w = 1 + m (exp (w / m²) - 1)`, which imitates `exp (m w)`.
  obtain ⟨m, large, one_lt⟩ : ∃ m : ℕ, K < m * a.re ∧ (1 : ℝ) < m := by
    simpa [div_lt_iff₀ pos] using exists_nat_gt (max (K / a.re) 1)
  let g (w : ℂ) := m * exp (w / m ^ 2) - (m - 1 : ℝ)
  have re_eq (w : ℂ) : (w / m ^ 2).re = w.re / m ^ 2 := mod_cast div_natCast_re w (m ^ 2)
  have norm_eq (w : ℂ) : ‖m * exp (w / m ^ 2)‖ = m * (w.re / m ^ 2).exp := by simp [norm_exp, re_eq]
  have root (t : ℝ) : (t / m ^ 2).exp ^ m ^ 2 = t.exp := by simp [← Real.exp_nat_mul, field]
  refine ⟨fun w => g w ^ m ^ 2, by fun_prop,
    .of_bound ((2 * m) ^ m ^ 2) (.of_forall fun w => ?growth), fun w hw => ?left, ?large⟩
  case growth =>
    have le : ‖g w‖ ≤ 2 * m * (|w.re| / m ^ 2).exp := by
      grw [norm_sub_le, norm_eq, Complex.norm_of_nonneg (by linarith), le_abs_self w.re]
      nlinarith [Real.one_le_exp (x := |w.re| / m ^ 2) (by positivity)]
    grw [norm_pow, le, mul_pow _ (Real.exp _), root, ← Real.le_norm_self]
  case left =>
    have le : ‖g w‖ ≤ ‖w‖ ^ 2 / m ^ 2 + 1 := (norm_mul_exp_sub_le
      ((re_eq w).trans_le (div_nonpos_of_nonpos_of_nonneg hw (sq_nonneg _))) m).trans_eq
      (by simp [field])
    grw [norm_pow, le, Real.add_one_le_exp, root]
  case large =>
    have le : 1 + a.re / m ≤ ‖g a‖ := by
      grw [← norm_sub_norm_le, norm_eq, ← Real.add_one_le_exp, Complex.norm_of_nonneg (by linarith)]
      exact le_of_eq (by field)
    calc K < 1 + m * a.re := by linarith
      _ = 1 + (m ^ 2 : ℕ) * (a.re / m) := by simp [field]
      _ ≤ (1 + a.re / m) ^ m ^ 2 :=
        one_add_mul_le_pow (by linarith [div_nonneg pos.le m.cast_nonneg]) _
      _ ≤ ‖g a ^ m ^ 2‖ := by grw [le, norm_pow]

namespace UniversalCover

variable {σ : Type} [Fintype σ] {p : UniversalCover σ} {G : Subgroup (deck p)}

/-! ### Functions with a majorant -/

variable (p) in
/-- The function `n ≥ 1` is at most the pluriharmonic function `-log |d|`, for a holomorphic `d`
without zeros, plus a multiple of the logarithm of the exhaustion, which is `2 + ‖ξ‖ + 1 / |Δ(ξ)|`
above a point `ξ` of the base `Δ ≠ 0`. Such an `n` measures the growth that the Phragmén–Lindelöf
principle allows. The simplest example is `n = 1`, with `d = 1`. -/
structure HasPluriharmonicMajorant (n : p.Y → ℝ) : Prop where
  /-- The function is at least `1`. -/
  one_le : ∀ x, 1 ≤ n x
  /-- For some holomorphic `d` without zeros, `exp n |d|` grows at most polynomially in the
  exhaustion. -/
  exists_isPolyBounded : ∃ d : p.Y → ℂ, p.Holomorphic d ∧ (∀ x, d x ≠ 0) ∧
    IsPolyBounded ⊤ (fun x => (n x).exp * ‖d x‖) (p.discr.exhaustion <| p ·)

variable {n n' : p.Y → ℝ} {f : p.Y → ℂ}

/-- The sum of two functions with pluriharmonic majorants has one. -/
theorem HasPluriharmonicMajorant.add (hn : p.HasPluriharmonicMajorant n)
    (hn' : p.HasPluriharmonicMajorant n') : p.HasPluriharmonicMajorant (n + n') := by
  obtain ⟨le, d, hd, ne, growth⟩ := hn
  obtain ⟨le', d', hd', ne', growth'⟩ := hn'
  exact ⟨fun x => by linarith [le x, le' x, Pi.add_apply n n' x], d * d', hd.mul hd',
    by simp [ne, ne'], by simpa [Real.exp_add, mul_mul_mul_comm] using growth.mul growth'⟩

/-- Finitely many functions with pluriharmonic majorants are `O(r)` for one such function `r`. -/
theorem HasPluriharmonicMajorant.exists_forall_isBigO {J : Type} [Fintype J] [Nonempty J]
    {n : J → p.Y → ℝ} (hn : ∀ j, p.HasPluriharmonicMajorant (n j)) :
    ∃ r, p.HasPluriharmonicMajorant r ∧ ∀ j, n j =O[⊤] r := by
  have nonneg (j x) : 0 ≤ n j x := zero_le_one.trans ((hn j).one_le x)
  refine ⟨∑ j, n j, Finset.sum_induction_nonempty _ _ (fun _ _ => add) Finset.univ_nonempty
    fun j _ => hn j, fun j => .of_norm_le fun x => ?_⟩
  simpa [abs_of_nonneg, nonneg] using Finset.single_le_sum (fun j _ => nonneg j x) (by simp)

/-- As `n ≥ 1`, constants are `O(√n)`. -/
theorem HasPluriharmonicMajorant.const_isBigO (hn : p.HasPluriharmonicMajorant n) {F : Type}
    [Norm F] (c : F) : (fun _ => c) =O[⊤] fun x => √(n x) :=
  (isBigO_const_one ℝ c ⊤).trans (.of_norm_le fun x => by simpa using hn.one_le x)

/-- **Bernstein–Walsh inequality with a weight.** Let `n` have a pluriharmonic majorant, and let `U`
contain the part of the cover above a neighbourhood of a point of `ℂ^σ`. The holomorphic functions
that are `O(exp (A n))`, and at most `exp (A n)` on `U`, are uniformly bounded at each point. -/
theorem HasPluriharmonicMajorant.exists_forall_norm_apply_le (hn : p.HasPluriharmonicMajorant n)
    (A : ℕ) {ξ : σ → ℂ} {U : Set p.Y} (hU : U ∈ comap p (𝓝 ξ)) (y : p.Y) :
    ∃ K, ∀ h : p.Y → ℂ, p.Holomorphic h → (h =O[⊤] fun x => (A * n x).exp) →
      (∀ x ∈ U, ‖h x‖ ≤ (A * n x).exp) → ‖h y‖ ≤ K := by
  -- Multiply by `Ψ = d ^ A Δ ^ N`, where `Δ ^ N` clears the poles of `(exp n |d|) ^ A`.
  obtain ⟨d, hd, ne, moderate⟩ := hn.exists_isPolyBounded
  obtain ⟨N, l, cleared⟩ := p.discr.exists_isPolyBounded_mul_pow (moderate.pow A)
  let Ψ (x : p.Y) := d x ^ A * eval (p x) p.discr ^ N
  have hΨ : p.Holomorphic Ψ := fun x =>
    ((hd x).pow A).mul ((p.holomorphic_aeval _ x).pow N)
  have damps : (fun x => (A * n x).exp * ‖Ψ x‖) =O[⊤] fun x => (1 + ‖p x‖) ^ l := by
    simpa [Ψ, mul_pow, Real.exp_nat_mul, mul_assoc] using cleared
  obtain ⟨C, _, le⟩ := damps.exists_nonneg
  obtain ⟨r, hr, subset⟩ := (Metric.nhds_basis_ball.comap p).mem_iff.1 hU
  let B := C * (1 + (‖ξ‖ + r)) ^ l
  refine ⟨B * max 1 (‖p y - ξ‖ / r) ^ l / ‖Ψ y‖, fun h hh growth near => ?_⟩
  -- Then `h Ψ` has polynomial growth of degree `l`, and it is at most `B` above a ball.
  have global : (h * Ψ) =O[⊤] fun x => (1 + ‖p x‖) ^ l :=
    (growth.mul (isBigO_refl Ψ ⊤).norm_right).trans damps
  have ball (x) (hx : p x ∈ Metric.ball ξ r) : ‖h x * Ψ x‖ ≤ B := by
    grw [norm_mul, near x (subset hx), Real.le_norm_self (_ * _), isBigOWith_top.1 le,
      Real.norm_of_nonneg (by positivity), norm_lt_of_mem_ball hx]
  rw [le_div_iff₀ (norm_pos_iff.2 (by simp [Ψ, ne, p.eval_discr_ne_zero])), ← norm_mul]
  exact_mod_cast p.bernstein_walsh (hh.mul hΨ) l.cast_nonneg (mod_cast global) hr
    (by positivity) ball y

/-- **Cauchy–Riemann equations.** Let `φ` and `ψ` be real analytic functions on the cover that are
conjugate: `dψ (w) = dφ (i w)` at every point. Then `φ - i ψ` is holomorphic. -/
theorem holomorphic_sub_I_mul {φ ψ : p.Y → ℝ} (hφ : p.Analytic ℝ φ) (hψ : p.Analytic ℝ ψ)
    (conjugate : ∀ y w, p.fderiv ℝ ψ y w = p.fderiv ℝ φ y (I • w)) :
    p.Holomorphic fun y => φ y - I * ψ y := by
  -- Near `p x` the derivatives along the sheet through `x` are those on the cover.
  refine fun x => SeveralVariables.analyticAt_iff_eventually_differentiableAt.2 ?_
  filter_upwards [(hφ x).eventually_analyticAt, (hψ x).eventually_analyticAt,
    p.eventually_fderiv_eq ℝ φ x, p.eventually_fderiv_eq ℝ ψ x] with ξ analytic analytic' eq eq'
  exact analytic.differentiableAt.hasFDerivAt.differentiableAt_sub_I_mul
    analytic'.differentiableAt.hasFDerivAt fun w => by rw [← eq, ← eq', conjugate]

/-! ### Real parts of holomorphic functions -/

/-- **Maximum principle.** If the real part of a holomorphic function attains a maximum, it is
constant. -/
theorem re_eq_of_isMaxOn (hf : p.Holomorphic f) {o} (le : ∀ x, (f x).re ≤ (f o).re) (x : p.Y) :
    (f x).re = (f o).re := by
  -- The absolute value of `exp f` is constant near `o`. Apply the identity theorem.
  have near : ∀ᶠ ξ in 𝓝 (p o), ‖exp (f (p.sheet o ξ))‖ = ‖exp (f (p.sheet o (p o)))‖ :=
    norm_eventually_eq_of_isLocalMax
      (SeveralVariables.analyticAt_iff_eventually_differentiableAt.1 (hf o).cexp')
      (.of_forall fun ξ => by simpa [norm_exp] using le (p.sheet o ξ))
  exact RiemannDomain.Analytic.eq_of_eventually_eq (f := re ∘ f) (x := o)
    (fun y => (reCLM.analyticAt _).comp (hf y).restrictScalars)
    (p.eventually_nhds_iff_eventually_sheet.2 (by simpa [norm_exp] using near)) x

namespace HasPluriharmonicMajorant

variable (hn : p.HasPluriharmonicMajorant n)
include hn

theorem sqrt_isBigO : (fun x => √(n x)) =O[⊤] n := .of_norm_le fun x => by
  simpa [abs_of_nonneg] using Real.sqrt_le_self_iff.2 (.inr (hn.one_le x))

/-- **Phragmén–Lindelöf principle.** Let `n` have a pluriharmonic majorant, and let `f` be
holomorphic with `Re f = O(n)`. Above a neighbourhood of a point `ξ` of `ℂ^σ` let `f = O(√n)` and
`Re f ≤ M`. Then `Re f ≤ M` on the whole cover. -/
theorem phragmen_lindelof (hf : p.Holomorphic f) (growth : (fun x => (f x).re) =O[⊤] n) {ξ}
    (slow : f =O[comap p (𝓝 ξ)] fun x => √(n x)) (M : ℝ)
    (near : ∀ᶠ x in comap p (𝓝 ξ), (f x).re ≤ M) (y : p.Y) : (f y).re ≤ M := by
  -- Subtract `M` from `f`.
  wlog zero : M = 0 generalizing f M with reduced
  · simpa using reduced (hf.sub (p.holomorphic_const (M : ℂ)))
      (growth.sub ((hn.const_isBigO M).trans hn.sqrt_isBigO))
      (slow.sub ((hn.const_isBigO _).mono le_top)) 0 (by simpa using near) rfl
  subst zero
  have nonneg (x : p.Y) : 0 ≤ n x := zero_le_one.trans (hn.one_le x)
  obtain ⟨A, re_le, sq_le⟩ : ∃ A : ℕ, (∀ x, |(f x).re| ≤ A * n x) ∧
      ∀ᶠ x in comap p (𝓝 ξ), ‖f x‖ ^ 2 ≤ A * n x := by
    simpa [abs_of_nonneg, nonneg] using
      ((isBigO_iff_eventually.1 growth).and
        (isBigO_iff_eventually.1 (slow.pow 2))).natCast_atTop.exists
  -- By Bernstein–Walsh some `K` bounds at `y` the functions that are `O(exp (A n))`, and at most
  -- `exp (A n)` above the ball. If `Re f > 0` at `y`, then `B ∘ f` exceeds it, for a barrier `B`.
  obtain ⟨K, bound⟩ := hn.exists_forall_norm_apply_le A (sq_le.and near) y
  by_contra! pos
  obtain ⟨B, entire, B_le, left, large⟩ := exists_differentiable_lt_norm_of_re_pos pos K
  have global : (B ∘ f) =O[⊤] fun x => (A * n x).exp :=
    (B_le.comp_tendsto tendsto_top).trans (.of_norm_le fun x => by simpa using re_le x)
  exact large.not_ge <| bound (B ∘ f) (hf.comp_left fun _ => entire.analyticAt _) global
    fun x ⟨le, nonpos⟩ => (left _ nonpos).trans (Real.exp_le_exp.2 le)

/-- Above a neighbourhood of a point of the base, a `G`-invariant continuous function is bounded,
and hence `O(√n)`. -/
theorem isBigO_of_invariant [G.FiniteIndex] (hf : Continuous f)
    (invariant : ∀ (γ : G) x, f (γ • x) = f x) (o : p.Y) :
    f =O[comap p (𝓝 (p o))] fun x => √(n x) := by
  obtain ⟨c, near⟩ := p.exists_eventually_lt_of_invariant hf.norm (congrArg _ <| invariant · ·) o
  have bounded := (near _ (lt_add_one _)).mono fun _ => le_of_lt
  exact .trans (.of_norm_eventuallyLE bounded) ((hn.const_isBigO _).mono le_top)

end HasPluriharmonicMajorant

/-! ### Normal functions -/

namespace HodgeLocalSystem

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : p.HodgeLocalSystem G ι}
  {u V T : p.Y → ι → ℝ}

variable (R n u) in
/-- A *normal function* with values in the Hodge local system `R`, of slow growth compared with `n`.
Classically this is a holomorphic section of a family of complex tori; `u x` is its real coordinate
in the period lattice. For each point `o`, let `ζ x` be its holomorphic coordinate in the tangent
space of the torus at `o`. The Hodge metrics determine the real part: `Re ζ x` minimises
`t ↦ |u x - t|² + |t|²`, with the first length taken at `x` and the second at `o`; so
`Re ζ o = u o / 2`. Slow growth means `ζ = O(√n)`. The simplest example is `u = 0`. -/
def IsNormalFunction : Prop :=
  ∀ o, ∃ ζ : p.Y → ι → ℂ, p.Holomorphic ζ ∧ (ζ =O[⊤] fun x => √(n x)) ∧
    ∀ x, R.H x *ᵥ (u x - re ∘ ζ x) = R.H o *ᵥ re ∘ ζ x

namespace IsNormalFunction

variable [G.FiniteIndex]

/-- Let the linear map `L` from a finite product of Hodge local systems `S j` to `R` commute with
the monodromy. It takes a tuple of normal functions to a normal function. -/
theorem map {J κ : Type} [Fintype J] [Fintype κ] [DecidableEq κ]
    {S : J → p.HodgeLocalSystem G κ} {u : p.Y → J → κ → ℝ}
    (hu : ∀ j, (S j).IsNormalFunction n (u · j)) {L : (J → κ → ℝ) →ₗ[ℝ] ι → ℝ}
    (hL : ∀ γ b, R.ρ γ *ᵥ L b = L fun j => (S j).ρ γ *ᵥ b j) :
    R.IsNormalFunction n (L <| u ·) := fun o => by
  -- Let `M j` be the matrix of `L` on the factor `j`.
  classical
  choose ζ holomorphic slow eq using (hu · o)
  let M (j) := (L ∘ₗ .single ℝ _ j).toMatrix'
  have L_eq (b) : L b = ∑ j, M j *ᵥ b j := by simp [M, ← map_sum, Finset.univ_sum_single]
  have hM (j γ) : R.ρ γ * M j = M j * (S j).ρ γ := ext_iff_mulVec.2 fun b => by
    simp [M, ← mulVec_mulVec, hL, Pi.apply_single fun j => ((S j).ρ γ).mulVec]
  -- Apply it to the holomorphic coordinate `ζ j`, and add. Each `M j` respects the equation.
  let Mℂ (j) := ((M j).map ofReal).mulVecLin.toContinuousLinearMap
  have re_eq (x) : re ∘ (∑ j, Mℂ j (ζ j x) :) = L fun j => re ∘ ζ j x := by
    ext
    simp [Mℂ, L_eq, mulVec, dotProduct]
  refine ⟨fun x => ∑ j, Mℂ j (ζ j x),
    .sum fun j _ => (holomorphic j).comp_left fun _ => (Mℂ j).analyticAt _,
    .fun_sum fun j _ => ((Mℂ j).isBigO_comp ..).trans (slow j), fun x => ?_⟩
  rw [re_eq, ← map_sub]
  simp only [L_eq, mulVec_sum]
  exact Finset.sum_congr rfl fun j _ => H_mulVec_eq_of_intertwines (hM j) (eq j x)

variable (hu : R.IsNormalFunction n u)
include hu

/-- The pairing of a normal function with an invariant vector is `O(√n)`. -/
theorem dotProduct_isBigO {m : ι → ℝ} (hm : ∀ γ, R.ρ γ *ᵥ m = m) (o : p.Y) :
    (u · ⬝ᵥ R.H o *ᵥ m) =O[⊤] fun x => √(n x) := by
  -- The pairing `ℓ` with `m` is the same in all metrics, so `ℓ (u - Re ζ) = ℓ (Re ζ)`.
  obtain ⟨ζ, -, slow, eq⟩ := hu o
  let ℓ := (dotProductBilin ℝ ℝ).flip (R.H o *ᵥ m)
  have pairing (y a) : m ⬝ᵥ R.H y *ᵥ a = ℓ a := by
    rw [(R.posDef y).isHermitian.isSymm.dotProduct_mulVec_comm, R.H_mulVec_eq_of_invariant hm y o]
    rfl
  have twice (x) : 2 * ℓ (re ∘ ζ x) = ℓ (u x) := by
    simpa [pairing, eq_sub_iff_add_eq, two_mul] using congr(m ⬝ᵥ $(eq x)).symm
  have half : (fun x => ℓ (re ∘ ζ x)) =O[⊤] ζ :=
    (ℓ ∘ₗ reLm.compLeft ι).toContinuousLinearMap.isBigO_comp ..
  exact ((half.trans slow).const_mul_left 2).congr_left twice

/-- **Equivariant normal functions of slow growth are flat.** Let `u` be a normal function of slow
growth compared with `n`, where `n` has a pluriharmonic majorant. If `u` is real analytic and
equivariant for the monodromy, it is constant. -/
theorem flat (hn : p.HasPluriharmonicMajorant n) (analytic : p.Analytic ℝ u)
    (equivariant : ∀ (γ : G) x, u (γ • x) = R.ρ γ *ᵥ u x) (x o : p.Y) : u x = u o := by
  -- Let `φ` be the squared length of `u`, and `W = 2 Re ζ`. For each `y` there is a holomorphic
  -- function `f y = O(√n)` with the real part `F y = 2 ⟨W, u y⟩ - φ y`.
  choose ζ holomorphic slow critical using hu
  let W (y x : p.Y) := re ∘ ζ y x + re ∘ ζ y x
  let φ (x : p.Y) := R.normSq x (u x)
  let ℓ (y) := (4 : ℂ) • (dotProductBilin ℂ ℂ).flip (ofReal ∘ (R.H y *ᵥ u y))
  let f (y x : p.Y) := ℓ y (ζ y x) - φ y
  let F (y x : p.Y) := (f y x).re
  have F_eq (y x) : F y x = 4 * re ∘ ζ y x ⬝ᵥ R.H y *ᵥ u y - φ y := by simp [F, f, ℓ, dotProduct]
  have hf (y) : p.Holomorphic (f y) := .sub ((holomorphic y).map _) (p.holomorphic_const _)
  have f_le (y) : f y =O[⊤] fun x => √(n x) :=
    (((ℓ y).toContinuousLinearMap.isBigO_comp ..).trans (slow y)).sub (hn.const_isBigO _)
  -- It touches `φ` from below at `y`: the difference is a sum of two squared lengths.
  have gap (y x : p.Y) : φ x - F y x = R.normSq x (u x - W y x) + R.normSq y (u y - W y x) := by
    have length : R.normSq y (W y x) = 2 * W y x ⬝ᵥ R.H x *ᵥ u x - R.normSq x (W y x) := by
      simp only [normSq, W, mulVec_add, ← critical y x, mulVec_sub, dotProduct_sub, dotProduct_add]
      ring
    rw [F_eq, normSq_sub, normSq_sub, length, add_dotProduct _ _ (R.H y *ᵥ u y)]
    ring
  have below (y x : p.Y) : F y x ≤ φ x := by
    linarith [gap y x, R.normSq_nonneg x (u x - W y x), R.normSq_nonneg y (u y - W y x)]
  have contact (y : p.Y) : φ y = F y y := by
    have centre : W y y = u y := eq_add_of_sub_eq
      (mulVec_injective_of_isUnit (R.posDef y).isUnit (critical y y)) |>.symm
    simpa [centre, sub_eq_zero] using gap y y
  -- A bound for `φ` above a ball bounds `F y` there, hence at `y`. So the invariant `φ` is
  -- constant.
  have extend (q M) (near : ∀ᶠ x in comap p (𝓝 (p q)), φ x ≤ M) (y) : φ y ≤ M :=
    (contact y).trans_le <| hn.phragmen_lindelof (hf y)
      ((reCLM.isBigO_comp ..).trans ((f_le y).trans hn.sqrt_isBigO)) ((f_le y).mono le_top) M
      (near.mono (below y · |>.trans)) y
  have hφ : p.Analytic ℝ φ := fun y => (dotProductBilin ℝ ℝ).analyticAt_comp₂ (analytic y)
    ((R.analytic_H y).mulVec (analytic y))
  have constant (y) : φ y = φ o := eq_of_bounds_extend (G := G) hφ
    (fun γ x => by simp only [φ, equivariant, dotProduct_H_smul]) extend y o
  -- The function `F o` has its maximum at `o`, so it is constant. Both squared lengths vanish.
  have F_const : F o x = F o o :=
    re_eq_of_isMaxOn (hf o) (fun y => (below o y).trans_eq ((constant y).trans (contact o))) x
  have zero : R.normSq x (u x - W o x) + R.normSq o (u o - W o x) = 0 := by
    linarith [gap o x, contact o, constant x]
  obtain ⟨at_x, at_o⟩ : u x = W o x ∧ u o = W o x := by
    simpa only [add_eq_zero_iff_of_nonneg, normSq_nonneg, normSq_eq_zero, sub_eq_zero] using zero
  rw [at_x, at_o]

end IsNormalFunction

/-! ### Exact forms -/

variable [G.FiniteIndex] (hn : p.HasPluriharmonicMajorant n)
  (hT : p.Analytic ℝ T) (fixed : ∀ γ x, R.ρ γ *ᵥ T x = T x)
  (invariant : ∀ (γ : G) x, T (γ • x) = T x) (T_le : T =O[⊤] n)
include hn hT fixed invariant T_le

/-- The imaginary part `T` of a holomorphic map `u - V + i T` is constant, if `u` is equivariant,
`V` is a normal function and `T` an invariant function with invariant vectors as values. The growth
of `V` and of `T = O(n)` is measured by a function `n` with a pluriharmonic majorant. In the
application `u - V + i T` is, up to a constant factor, a logarithm of coordinates on a torus. -/
theorem eq_of_conjugate (hu : Continuous u) (equivariant : ∀ (γ : G) x, u (γ • x) = R.ρ γ *ᵥ u x)
    (hV : R.IsNormalFunction n V) (ha : p.Analytic ℝ (u - V))
    (conjugate : ∀ x w, p.fderiv ℝ (u - V) x w = p.fderiv ℝ T x (I • w)) (x o : p.Y) :
    T x = T o := by
  -- The pairing `ℓ` with the invariant vector `m = T x - T o` is an invariant form.
  let m := T x - T o
  have hm (γ : G) : R.ρ γ *ᵥ m = m := by simp [m, mulVec_sub, fixed]
  let ℓ := (dotProductBilin ℝ ℝ).flip (R.H o *ᵥ m)
  have hℓ (γ : G) (b) : ℓ (R.ρ γ *ᵥ b) = ℓ b := by
    simpa [ℓ, hm, R.H_mulVec_eq_of_invariant hm _ o] using R.dotProduct_H_smul γ o b m
  -- Put `a = u - V` and `s b = ℓ T - i ℓ b`. As `ℓ a` is conjugate to `ℓ T`, `s a` is holomorphic.
  set a := u - V
  let s (b : p.Y → ι → ℝ) (y) := ℓ (T y) - I * ℓ (b y)
  have holomorphic : p.Holomorphic (s a) := holomorphic_sub_I_mul (hT.map ℓ) (ha.map ℓ)
    fun y w => by rw [ha.fderiv_map, conjugate, hT.fderiv_map]
  -- It is the sum of the invariant function `s u` and `i ℓ V`, so `O(√n)` above small balls.
  have split : s a = s u + fun y => I * ℓ (V y) := funext fun y => by simp [s, a, mul_sub, sub_add]
  have slow (y) : s a =O[comap p (𝓝 (p y))] fun y => √(n y) := by
    have continuous : Continuous T := hT.continuous
    have bounded := hn.isBigO_of_invariant (G := G) (f := s u) (by fun_prop)
      (fun γ y => by simp only [s, invariant, equivariant, hℓ]) y
    have V_le := isBigO_ofReal_left.2 (hV.dotProduct_isBigO hm o)
    exact split ▸ bounded.add ((V_le.const_mul_left I).mono le_top)
  -- So local bounds for its real part `ℓ T = O(n)` hold everywhere. It is invariant, hence
  -- constant, and `ℓ m = 0`.
  have growth : (ℓ <| T ·) =O[⊤] n := (ℓ.toContinuousLinearMap.isBigO_comp ..).trans T_le
  have constant : ℓ (T x) = ℓ (T o) := eq_of_bounds_extend (hT.map ℓ) (congrArg ℓ <| invariant · ·)
    (fun y => by simpa [s] using hn.phragmen_lindelof holomorphic (by simpa [s]) (slow y)) x o
  have zero : ℓ m = 0 := by rw [map_sub, constant, sub_self]
  exact sub_eq_zero.1 (R.normSq_eq_zero.1 zero)

/-- **An exact form `dV(w) + dT(i w)` is zero.** Let `V` and `T` be real analytic functions on the
cover with values in the Hodge local system `R`. Growth is compared with a function `n` that has a
pluriharmonic majorant. Let `V` be equivariant modulo a subspace `N`, and let `V + l` be a normal
function of slow growth for every constant `l ∈ N`. Let `T = O(n)` be invariant, with invariant
vectors as values. If the one-form `w ↦ dV(w) + dT(i w)` has an equivariant primitive `u`, then
`dV = 0` and `dT = 0`. For a family of semiabelian varieties, `V` is the real coordinate of a
section along the abelian part, and `T` the logarithm of its absolute value along the torus. -/
theorem fderiv_eq_zero_of_isNormalFunction (hV : p.Analytic ℝ V) {N : Submodule ℝ (ι → ℝ)}
    (affine : ∀ γ x, V (γ • x) - R.ρ γ *ᵥ V x ∈ N)
    (normal : ∀ l ∈ N, R.IsNormalFunction n (V · + l)) (hu : p.Analytic ℝ u)
    (equivariant : ∀ (γ : G) x, u (γ • x) = R.ρ γ *ᵥ u x)
    (deriv : ∀ x w, p.fderiv ℝ u x w = p.fderiv ℝ V x w + p.fderiv ℝ T x (I • w)) (o w) :
    p.fderiv ℝ V o w = 0 ∧ p.fderiv ℝ T o w = 0 := by
  -- The function `u - V` is conjugate to `T`. So both are constant.
  have ha : p.Analytic ℝ (u - V) := fun x => (hu x).sub (hV x)
  have conjugate (x w) : p.fderiv ℝ (u - V) x w = p.fderiv ℝ T x (I • w) :=
    calc _ = p.fderiv ℝ u x w - p.fderiv ℝ V x w :=
          congr($(fderiv_sub (hu x).differentiableAt (hV x).differentiableAt) w)
      _ = _ := by rw [deriv, add_sub_cancel_left]
  have T_zero : ∀ x w, p.fderiv ℝ T x w = 0 := (forall_eq_iff_fderiv_eq_zero hT).1 <|
    eq_of_conjugate hn hT fixed invariant T_le hu.continuous equivariant
      (by simpa using normal 0 N.zero_mem) ha conjugate
  obtain ⟨a, shift⟩ : ∃ a, ∀ x, u x = V x + a := ⟨_, fun x => eq_add_of_sub_eq' <|
    (forall_eq_iff_fderiv_eq_zero ha).2 (by simp [conjugate, T_zero]) x o⟩
  -- The constant `a` is invariant modulo `N`, so it is congruent to an invariant vector `m`.
  have moves (γ : G) : R.ρ γ *ᵥ a - a ∈ N := by
    convert affine γ o using 1
    simpa [shift, mulVec_add, sub_eq_sub_iff_add_eq_add, add_comm] using (equivariant γ o).symm
  obtain ⟨m, hm, mem⟩ := R.exists_invariant_sub_mem moves
  -- Hence `V + (a - m) = u - m` is an equivariant normal function. So it is constant.
  have flat : ∀ x y, V x + (a - m) = V y + (a - m) := (normal _ mem).flat hn
    (fun x => (hV x).add analyticAt_const)
    (by simp [← add_sub_assoc, ← shift, equivariant, mulVec_sub, hm])
  exact ⟨(forall_eq_iff_fderiv_eq_zero hV).1 (by simpa using flat) o w, T_zero o w⟩

end HodgeLocalSystem

end UniversalCover
