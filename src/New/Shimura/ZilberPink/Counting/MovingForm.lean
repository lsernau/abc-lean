import Lib.Automorphic.Cusp.Growth
import Lib.Automorphic.Series.Vector
import Lib.Complex.Holomorphic.Periodic
import Lib.Hermitian.Cusp.TranslateSize

/-!
# Approximation by automorphic forms, uniformly towards a cusp

This file begins the proof that the uniformising map is tame (`TameOnSiegelSet`). It approximates a
bounded holomorphic function `h` on a hermitian symmetric domain `X` by automorphic forms evaluated
arbitrarily far towards a cusp; `MovingChart` makes coordinates out of them. In the upper half plane
a fixed form `f (x + i t)` tends to a constant as the *depth* `t` grows, so it cannot follow `h x`;
we need *moving forms*, combinations of forms with coefficients depending on `t`. Take a form `g`
near `h`, such that `g (x + i ω)` has the period `2 π i M` in `ω`. Split its expansion in
`exp (-ω / M)` by the residues `r` of the exponents modulo `M`; the parts are combinations of the
translates by `2 π i b`, `0 ≤ b < M` (`discreteFourierCoeff`). Multiply the part `r` by
`exp (r ω / M)` and add up (`extrapolation`). The sum is nearly constant, as `g` is bounded from a
depth `-H` on.

In general `exp (∑ z_j ad N_j)`, for the commuting nilpotents `N_j` of a cusp `a`, replaces the
translation by `z`. Points `y` of `X` are vectors in `𝔤_ℝ`, and `𝔭⁺_y` is the `i`-eigenspace of
`ad y`. Functions take values `(F, T)`, a matrix acting on `𝔤_ℂ` and `1 + dim X` numbers. The
congruence `F(y) ν ≡ -i T₀(y) y` modulo `𝔭⁺_y`, for a fixed `ν ∈ 𝔤_ℂ` (`IsVectorValuedForm`), lets
`F / T₀` determine `y`, as a period matrix does; the `T_i / T₀` will be coordinates. Main result
(`Cusp.exists_movingForm_approx`): some moving form (`movingForm`), translated back from depth `t`,
is near `h` for all `t ≥ 0`. The growth scale `σ` is explained in `ControlledArea`.
-/

/-! ### Extrapolation of periodic functions

In one variable let `f` be holomorphic, of period `2 π i M` and at most `C` for `Re ω > -H`, where
`H ≥ 0`; think of `ω` as a complex *depth*.
Let `f_r ω`, `0 ≤ r < M`, be the Fourier coefficients of the values at the
nodes `ω + 2 π i b`, `0 ≤ b < M`. They add up to `f ω`, and `exp (r ω / M) f_r ω` has the period
`2 π i`. The sum of these products, the *extrapolation*, grows slowly. So it is a power series in
`exp (-(H + ω))`, at most `M C` on the unit disc, and for real `ω = t ≥ 0` it is within
`O(M C exp (-H))` of its value at `t = 0`, which is `f 0`. -/

namespace SeveralVariables

open Complex Metric Set ZMod
open scoped Real

variable {ι V W : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {C H : ℝ} {f : (ι → ℂ) × W → V} {M : ℕ} [NeZero M]

section Fourier

variable {E : Type*} [AddCommMonoid E] [Module ℂ E] (y : (ι → ZMod M) → E) (r : ι → ZMod M)

/-- The Fourier coefficient of a family `y` indexed by `(ℤ / M) ^ ι`: the mean over `b` of the
vectors `exp (2 π i ∑ r_j b_j / M) y b`. -/
noncomputable def discreteFourierCoeff : E := ∑ b, (∏ j, (M : ℂ)⁻¹ * stdAddChar (r j * b j)) • y b

/-- Fourier inversion at the origin: the coefficients add up to `y 0`. -/
theorem sum_discreteFourierCoeff : ∑ r, discreteFourierCoeff y r = y 0 := by
  -- The values of a character other than `1` add up to zero.
  have mean (c : ZMod M) : ∑ x, (M : ℂ)⁻¹ * stdAddChar (x * c) = if c = 0 then 1 else 0 := by
    simp [← Finset.mul_sum, AddChar.sum_mulShift _ (isPrimitive_stdAddChar M), NeZero.ne]
  calc _ = ∑ b, (∏ j, ∑ x, (M : ℂ)⁻¹ * stdAddChar (x * b j)) • y b := by
        simp only [discreteFourierCoeff, Fintype.prod_sum, Finset.sum_smul]
        exact Finset.sum_comm
    _ = y 0 := by simp [mean, Finset.prod_ite_zero, ← funext_iff, ← Pi.zero_def]

/-- A shift of the index by an integer vector `c` divides the coefficient by
`exp (2 π i ∑ r_j c_j / M)`. -/
theorem exp_smul_discreteFourierCoeff_add (c : ι → ℤ) :
    exp (∑ j, (r j).val / M * (c j * (2 * π * I))) •
      discreteFourierCoeff (fun b ↦ y (b + Int.cast ∘ c)) r = discreteFourierCoeff y r := by
  have character (j) :
      exp ((r j).val / M * (c j * (2 * π * I))) = stdAddChar (N := M) (r j * c j) := by
    rw [show r j * c j = ((r j).val * c j : ℤ) by simp, stdAddChar_coe]
    exact congrArg exp (by push_cast; ring)
  rw [discreteFourierCoeff, Finset.smul_sum, exp_sum, funext character]
  refine Fintype.sum_equiv (.addRight (Int.cast ∘ c)) _ _ fun b ↦ ?_
  simp [smul_smul, mul_add, AddChar.map_add_eq_mul, Finset.prod_mul_distrib, mul_comm, mul_assoc]

end Fourier

omit [DecidableEq ι] [NeZero M] in
/-- The linear form `t ↦ ∑ r_j t_j / M` on complex depths, for integers `0 ≤ r_j < M`. Its
exponential is the monomial in the `exp (t_j / M)` with the exponents `r_j`. -/
noncomputable def logMonomial (r : ι → ZMod M) : (ι → ℂ) →L[ℂ] ℂ :=
  ∑ j, ((r j).val / M : ℂ) • .proj j

omit [DecidableEq ι] in
/-- The polynomial in the `exp (t_j / M)`, of degree below `M` in each, with the coefficients `c r`.
If these are automorphic forms, it is a *moving form* at the depths `t`. -/
noncomputable def movingForm {E : Type*} [AddCommMonoid E] [Module ℂ E] (c : (ι → ZMod M) → E)
    (t : ι → ℂ) : E :=
  ∑ r, exp (logMonomial r t) • c r

variable (M) in
/-- The *extrapolation* of `f (ω, v)` to `ω = 0`: the sum of the `exp (∑ r_j ω_j / M) f_r (ω, v)`,
`0 ≤ r_j < M` (`movingForm`), where `f_r` is the Fourier coefficient of the values of `f` at the
*nodes* `ω + 2 π i b`, `0 ≤ b_j < M` (`periodShift`). In one variable it takes
`exp (-(r + M n) ω / M)` to `exp (-n ω)`. Let `f` be holomorphic, bounded and of period
`2 π i M` for `Re ω_j > -H`. If `H` is large, the extrapolation stays near `f (0, v)` however large
`ω ≥ 0` is. -/
noncomputable def extrapolation (f : (ι → ℂ) × W → V) (e : (ι → ℂ) × W) : V :=
  movingForm (M := M) (discreteFourierCoeff fun b ↦ f (periodShift e (ZMod.cast ∘ b))) e.1

omit [NormedAddCommGroup W] [NormedSpace ℂ W] in
/-- From depth zero the extrapolation is exact, by Fourier inversion. -/
theorem extrapolation_zero (v : W) : extrapolation M f (0, v) = f (0, v) := by
  simp [extrapolation, movingForm, sum_discreteFourierCoeff, periodShift, ← Pi.zero_def]

/-- The extrapolation of a holomorphic function of period `2 π i M` has the period `2 π i`. -/
theorem IsPeriodicOnTube.extrapolation (hf : IsPeriodicOnTube H M f) :
    IsPeriodicOnTube H 1 (extrapolation M f) := by
  refine ⟨fun e he ↦ .fun_sum fun r _ ↦ ?holomorphic,
    fun e he c ↦ Finset.sum_congr rfl fun r _ ↦ ?periodic⟩
  case holomorphic =>
    exact .fun_smul (by fun_prop) <| .fun_sum fun b _ ↦ .fun_const_smul
      ((hf.differentiableAt _ (periodShift_mem_rightTube he _)).comp e
        (by unfold periodShift; fun_prop)) _
  case periodic =>
    -- The shift by `2 π i c` takes the node `b` to the node `b + c`, up to a period `2 π i M d` of
    -- `f`. The exponential makes up for the change of the Fourier coefficient.
    let y (b : ι → ZMod M) := f (periodShift e (ZMod.cast ∘ b))
    have shift (b) : f (periodShift (periodShift e c) (ZMod.cast ∘ b)) = y (b + Int.cast ∘ c) := by
      have carry (j) : ∃ d : ℤ, c j + (b j).cast = (b j + c j).cast + M * d := by
        simpa using (intCast_eq_iff M (c j + (b j).cast) (b j + c j)).1 (by simp [add_comm])
      choose d hd using carry
      have sum : c + ZMod.cast ∘ b = ZMod.cast ∘ (b + Int.cast ∘ c) + M • d := funext hd
      rw [periodShift_periodShift, sum, ← periodShift_periodShift]
      exact hf.apply_periodShift _ (periodShift_mem_rightTube he _) d
    rw [one_smul, ← exp_smul_discreteFourierCoeff_add y r c]
    simp [shift, logMonomial, mul_add, Finset.sum_add_distrib, exp_add, mul_smul]

omit [NormedSpace ℂ W] in
/-- The extrapolation of a function that is bounded for `Re ω_j > -H`, where `H ≥ 0`, grows more
slowly than `exp (∑ Re ω_j)`, as `r_j < M`. -/
theorem exists_norm_extrapolation_le (nonneg : 0 ≤ H) (bound : ∀ e ∈ rightTube ι W H, ‖f e‖ ≤ C) :
    ∃ A < 1, ∀ e ∈ rightTube ι W H,
      ‖extrapolation M f e‖ ≤ M ^ Fintype.card ι * C * Real.exp (A * ∑ j, (H + (e.1 j).re)) := by
  let A : ℝ := (M - 1) / M
  have lt : A < 1 := (div_lt_one (Nat.cast_pos.2 (NeZero.pos M))).2 (sub_one_lt _)
  refine ⟨A, lt, fun e he ↦ ?_⟩
  have depth (j) : 0 ≤ H + (e.1 j).re := by linarith [he.1 j]
  have val_le (x : ZMod M) : (x.val : ℝ) ≤ M - 1 := le_sub_iff_add_le.2 (mod_cast val_lt _)
  have C_nonneg : 0 ≤ C := (norm_nonneg _).trans (bound e he)
  -- The Fourier coefficients are means of vectors of norm at most `C`.
  have mean (r : ι → ZMod M) :
      ‖discreteFourierCoeff (fun b ↦ f (periodShift e (ZMod.cast ∘ b))) r‖ ≤ C := by
    grw [discreteFourierCoeff, norm_sum_le, norm_smul_le, bound _ (periodShift_mem_rightTube he _)]
    simp [NeZero.ne]
  calc _ ≤ ∑ r : ι → ZMod M, Real.exp (∑ j, (r j).val / M * (H + (e.1 j).re)) * C := by
        grw [extrapolation, movingForm, norm_sum_le, norm_smul_le, mean, ← nonneg]
        simp [logMonomial, norm_exp, -natCast_val]
    _ ≤ ∑ _r : ι → ZMod M, Real.exp (∑ j, A * (H + (e.1 j).re)) * C := by
        gcongr with r _ j
        · exact depth j
        · grw [val_le]
    _ = _ := by simp [Finset.mul_sum, mul_assoc, mul_comm C]

/-! ### Periodic functions of slow growth -/

omit [DecidableEq ι]

/-- The pair `(q, w)` with `q = exp (-t) / 8`, the analogue of `exp (2 π i τ)`, for `e = (t, w)`. -/
noncomputable def cuspArg {W : Type*} (e : (ι → ℂ) × W) : (ι → ℂ) × W :=
  (fun j ↦ exp (-e.1 j) / 8, e.2)

/-- For `Re t ≥ 0` the parameter `q = exp (-t) / 8` has norm at most `1 / 8`. -/
theorem norm_cuspArg_fst_le {W : Type*} {e : (ι → ℂ) × W} (ht : ∀ j, 0 ≤ (e.1 j).re) :
    ‖(cuspArg e).1‖ ≤ 8⁻¹ :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).2 (by simpa [cuspArg, div_le_iff₀, norm_exp])

omit [NormedSpace ℂ W] in
/-- Where `(q, w)` lies in the unit ball, `exp (-Re t_j) < 8`, so `Re t_j > -H` for `H ≥ 8`. -/
theorem mem_rightTube_of_cuspArg_mem_ball {e} (large : 8 ≤ H) (mem : cuspArg e ∈ ball 0 1) :
    e ∈ rightTube ι W H := by
  obtain ⟨hq, hw⟩ := max_lt_iff.1 (mem_ball_zero_iff.1 mem)
  refine ⟨fun j ↦ ?_, hw⟩
  have lt : Real.exp (-(e.1 j).re) / 8 < 1 := by
    simpa [cuspArg, norm_exp] using (norm_le_pi_norm _ j).trans_lt hq
  linarith [Real.add_one_le_exp (-(e.1 j).re)]

/-- **A periodic function of slow growth is nearly constant.** Let `f (ω, v)` be holomorphic of
period `2 π i` for `Re ω_j > -H`, where `H ≥ 8`, and of norm at most `C exp (A ∑ (H + Re ω_j))`,
where `A < 1`. It is the value of one map `F` at
`cuspArg (ω, v) = (exp (-ω) / 8, v)`, and on the unit ball `F` is holomorphic and within
`32 C exp (-H)` of `f (0, v)`. The factor `1 / 8` keeps all `ω ≥ 0` well inside the ball. -/
theorem IsPeriodicOnTube.exists_near_comp_cuspArg_eq [CompleteSpace V] [FiniteDimensional ℂ W]
    (hf : IsPeriodicOnTube H 1 f) (large : 8 ≤ H) {A : ℝ} (lt : A < 1)
    (growth : ∀ e ∈ rightTube ι W H, ‖f e‖ ≤ C * Real.exp (A * ∑ j, (H + (e.1 j).re))) :
    ∃ F : (ι → ℂ) × W → V, DifferentiableOn ℂ F (ball 0 1) ∧
      (∀ e ∈ ball 0 1, ‖F e - f (0, e.2)‖ ≤ 32 * C * Real.exp (-H)) ∧
      ∀ e ∈ rightTube ι W H, F (cuspArg e) = f e := by
  -- It is a function `G` of `exp (-H - ω) = ε q`, bounded by `C` on the unit ball. As `ε` is
  -- small, by Schwarz's lemma `G (ε q, v)` hardly depends on `q`.
  obtain ⟨G, hG, eq⟩ := hf.exists_comp_exp_eq lt growth
  let ε := 8 * Real.exp (-H)
  have ε_lt : ε < 1 := by
    simp only [ε, Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos H)]
    linarith [Real.add_one_le_exp H]
  have short {z : ι → ℂ} (hz : ‖z‖ ≤ 1) : ‖ε • z‖ ≤ ε := by
    grw [norm_smul, hz, mul_one, Real.norm_of_nonneg (by positivity)]
  have value (e) (he : e ∈ rightTube ι W H) : G (ε • (cuspArg e).1, e.2) = f e := by
    have scale : ε • (cuspArg e).1 = fun j ↦ exp (-H - e.1 j) :=
      funext fun j ↦ by simp [ε, cuspArg, sub_eq_add_neg, exp_add, field]
    exact scale ▸ eq e he
  refine ⟨fun e ↦ G (ε • e.1, e.2), hG.1.comp (by fun_prop) fun (z, v) mem ↦ ?maps,
    fun (z, v) mem ↦ ?near, value⟩
  all_goals obtain ⟨hz, hv⟩ : ‖z‖ < 1 ∧ ‖v‖ < 1 := max_lt_iff.1 (mem_ball_zero_iff.1 mem)
  case maps => exact mem_ball_zero_iff.2 (max_lt ((short hz.le).trans_lt ε_lt) hv)
  case near =>
    let q := (cuspArg ((0 : ι → ℂ), v)).1
    have centre : G (ε • q, v) = f (0, v) := value (0, v) ⟨fun _ ↦ by simpa using by linarith, hv⟩
    have nonneg : 0 ≤ C := (norm_nonneg _).trans (hG.2 _ mem)
    have schwarz {z} (hz : ‖z‖ ≤ 1) : ‖G (ε • z, v) - G (0, v)‖ ≤ 2 * C * ε := by
      grw [hG.norm_sub_apply_zero_le ((short hz).trans_lt ε_lt) hv, short hz]
    have start : ‖q‖ ≤ 1 := (norm_cuspArg_fst_le fun _ ↦ le_rfl).trans (by norm_num)
    calc ‖G (ε • z, v) - f (0, v)‖
        = ‖(G (ε • z, v) - G (0, v)) - (G (ε • q, v) - G (0, v))‖ := by simp [centre]
      _ ≤ 2 * C * ε + 2 * C * ε := by grw [norm_sub_le, schwarz hz.le, schwarz start]
      _ = 32 * C * Real.exp (-H) := by ring

end SeveralVariables

open Complex Matrix SeveralVariables Set
open scoped Matrix.Norms.Operator Real

noncomputable section

namespace HermitianDatum

variable {n m k s L : ℕ} [NeZero L] {D : HermitianDatum n} {σ : GrowthScale}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {g : (Fin n → ℝ) → D.MatrixVectorPair} {ν : Fin n → ℂ} {Γ : Subgroup D.aut}

/-! ### Depths

For `𝔤 = 𝔰𝔩₂` the point `τ` of the upper half plane is the real matrix `y` with the eigenvectors
`(τ, 1)` and `(conj τ, 1)` for `i / 2` and `-i / 2`, and `𝔭⁺_y` consists of the nilpotent matrices
that kill `(τ, 1)`. Take `ν = !![-1 / 2, 0; 0, 1 / 2]`, `T₀ = 1`, and for `F` the conjugation by
`!![1, τ; 0, 1]`. Then `F ν = !![-1 / 2, τ; 0, 1 / 2]` has the eigenvector `(τ, 1)` for `1 / 2`;
so `F ν ≡ -i y` modulo `𝔭⁺_y`, and `F ν` determines `τ`.

A complex matrix `u` may carry a point `x` to a point `y` of `X` without preserving `X`, as
`τ ↦ τ + i` or `τ - i` does; `IsTranslate u x y` says so, by `u 𝔭⁺_x = 𝔭⁺_y`. The slash
`vectorSlash k u` takes `(F, T)` to `x ↦ j(u, x) ^ (-k) (u⁻¹ F(y), T(y))`. -/

/-- The homomorphism `t ↦ exp (i δ ∑ t_j ad N_j)`, the translation towards the cusp by the *depths*
`t`, measured in the unit `δ`. In the upper half plane it is `x ↦ x + i δ t`. -/
def Cusp.depthTranslation (a : D.Cusp) (δ : ℝ) :
    AddChar (Fin a.m → ℂ) (Matrix (Fin n) (Fin n) ℂ) where
  toFun t := a.translation ((I * δ) • t)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [AddChar.map_add_eq_mul]

omit [NeZero L] in
/-- In the unit `1 / (π L)` the imaginary depths `2 π i c` give the translation by `-2 c / L`. -/
theorem Cusp.depthTranslation_periodShift {V} (a : D.Cusp) (e : (Fin a.m → ℂ) × V)
    (c : Fin a.m → ℤ) :
    a.depthTranslation (π * L)⁻¹ (periodShift e c).1 =
      (a.translation fun j ↦ 2 * (-c j : ℤ) / L) * a.depthTranslation (π * L)⁻¹ e.1 := by
  refine .trans (congrArg a.translation (funext fun j ↦ ?_)) (a.translation.map_add_eq_mul ..)
  simp [field]
  grind [I_sq]

/-- The domain of the charts near a cusp: the pairs `(t, w)` of complex depths and further
coordinates with `‖(q, w)‖ < 5 / 8`, where `q = exp (-t) / 8`. It is open and allows `Re t` a
little below zero. On the ball of radius `5 / 8` a small perturbation of the identity of the unit
ball has an inverse (`exists_ratio_coords_of_near`). -/
def cuspDomain {V : Type*} [NormedAddCommGroup V] : Set ((Fin m → ℂ) × V) :=
  cuspArg ⁻¹' Metric.ball 0 (5 / 8)

/-! ### Rational translates -/

/-- Let `g` be a vector-valued form for the principal congruence subgroup of level `L`. For integers
`b_j` its translate by `exp (∑ (2 b_j / L) ad N_j)` is a form for any subgroup `Γ` of the principal
congruence subgroup of level `L⁵`. -/
theorem Cusp.vectorSlash_mem_vectorValuedForms (a : D.Cusp)
    (hg : g ∈ D.vectorValuedForms ν (D.congruenceSubgroup L) k)
    (le : Γ ≤ D.congruenceSubgroup (L ^ 5)) (b : Fin a.m → ℤ) :
    D.vectorSlash k (a.translation fun j ↦ 2 * b j / L) g ∈ D.vectorValuedForms ν Γ k := by
  -- The translation `u b` is `1 + A / L + B / L²` for integer matrices `A` and `B`, so `L² u b` is
  -- an integer matrix `U b`. The inverse of `u b` is `u (-b)`.
  let u (b : Fin a.m → ℤ) := D.innerAut ℝ (a.combination fun j ↦ 2 * (L : ℝ)⁻¹ * b j)
  have integral (b) : ∃ U : Matrix _ _ ℤ, U.map (↑) = (L : ℝ) ^ 2 • u b := by
    obtain ⟨A, B, series⟩ := a.exists_innerAut_eq_quadratic b
    refine ⟨L ^ 2 • 1 + L • A + B, ext fun i j ↦ ?_⟩
    simp [u, series, Matrix.one_apply, -nsmul_eq_mul, -nsmul_one, mul_add, field, NeZero.ne]
  choose U U_eq using integral
  have aut (b) : D.IsRealAut (u b) := D.isRealAut_innerAut _
  have cancel : u b * u (-b) = 1 := by simp [u, a.combination_apply, D.innerAut_mul_neg]
  -- So the conjugate of `δ = 1 + L⁵ E` is `1 + L U b E U (-b)`, of level `L`.
  have conjugate (δ) (hδ : δ ∈ Γ) :
      ∃ γ ∈ D.congruenceSubgroup L, u b * D.realMatrix δ * u (-b) = D.realMatrix γ := by
    obtain ⟨E, δ_eq⟩ : ∃ E, δ.1.1 = 1 + L ^ 5 • E := map_zmod_eq_one_iff.1 (le hδ)
    have level : u b * D.realMatrix δ * u (-b) = 1 + (L : ℝ) • (U b * E * U (-b)).map (↑) := by
      simp [realMatrix, δ_eq, map_one_add_nsmul, map_mul_intCast, U_eq, mul_add, add_mul, cancel,
        smul_smul, pow_succ, mul_assoc, -nsmul_eq_mul]
    exact (((aut b).mul (isRealAut_coe δ)).mul (aut (-b))).exists_mem_congruenceSubgroup level
  have complex : (a.translation fun j ↦ 2 * b j / L) = (u b).map ofReal := by
    simpa [u, div_eq_mul_inv, mul_right_comm] using a.translation_ofReal (2 * (L : ℝ)⁻¹ * b ·)
  rw [complex]
  refine (aut b).vectorSlash_mem_vectorValuedForms hg fun δ hδ ↦ ?_
  obtain ⟨γ, hγ, eq⟩ := conjugate δ hδ
  exact ⟨γ, hγ, by rw [← eq, mul_assoc, mul_eq_one_comm.1 cancel, mul_one]⟩

/-! ### Periodicity and growth

Let `g` be a form of congruence level `L`. Its slash by the translation `exp (∑ ζ_j ad N_j)` has the
period `2 L` in each `ζ_j`, and it is bounded for `Im ζ_j ≥ -η`, where `η = 1 / σ (s + 20)` keeps
the translates of the points `x v` by `ζ_j = -i η` in a compact set (`domainNormLE`).
We measure depths in the unit
`1 / (π L)`, so that `ζ = i ω / (π L)` (`depthTranslation`). Then the period in `ω` is `2 π i L²`,
and the bound holds for `Re ω_j ≥ -H` with `H = L η`, which is large with `L`. -/

namespace Cusp

variable {a : D.Cusp} {x : W → Fin n → ℝ}

/-- Let `g` be a vector-valued form. Near `e`, let `x` be a holomorphic map to the domain and `ζ` an
analytic family of parameters. The slash of `g` by `exp (∑ ζ_j(e) ad N_j)` at `x e` is holomorphic
in `e` where the translate lies in the domain. -/
theorem differentiableAt_vectorSlash {y e ζ} (hg : g ∈ D.vectorValuedForms ν Γ k)
    (hx : D.IsHolomorphicMap x {e}) (hζ : AnalyticAt ℂ ζ e)
    (hy : D.IsTranslate (a.translation (ζ e)) (x e) y) :
    DifferentiableAt ℂ (fun e ↦ D.vectorSlash k (a.translation (ζ e)) g (x e)) e := by
  -- The automorphy factor, the inverse translation and `g` at the translate are analytic in `e`.
  -- For `g` this is seen on its coordinates in a basis `b`.
  have factor : AnalyticAt ℂ (fun e ↦ (D.automorphyFactor (a.translation (ζ e)) (x e) ^ k)⁻¹) e :=
    ((a.analyticAt_automorphyFactor hx hζ).pow k).inv
      (pow_ne_zero k hy.automorphyFactor_ne_zero)
  have inverse : AnalyticAt ℂ (fun e ↦ a.translation (-ζ e)) e :=
    (a.analyticAt_translation _).comp hζ.neg
  let b := Module.finBasis ℂ D.MatrixVectorPair
  have value : AnalyticAt ℂ (fun e ↦ g (D.translate (a.translation (ζ e)) (x e))) e := by
    have orbit := isHolomorphicMap_translate hx hζ hy
    simpa using Finset.univ.analyticAt_fun_sum fun o _ ↦
      ((hg.moderateGrowth (b.coord o)).1.analyticOnNhd_comp orbit e rfl).smul
        (analyticAt_const (v := b o))
  simp only [vectorSlash, LinearMap.coe_mk, AddHom.coe_mk, a.inv_translation]
  exact (factor.smul ((inverse.prod analyticAt_const).mul value)).differentiableAt

/-- **Phragmén–Lindelöf along a cusp.** Let `g` be a vector-valued form. If its slashes
by `exp (∑ z_j ad N_j)` have norm at most `B` at `p` for all real `z`, then also for all `z` with
`Im z_j ≥ 0`. -/
theorem norm_vectorSlash_le_of_forall_real (hg : g ∈ D.vectorValuedForms ν Γ k) {p : Fin n → ℝ}
    (hp : p ∈ D.domain) {B : ℝ}
    (real : ∀ r : Fin a.m → ℝ, ‖D.vectorSlash k (a.translation (ofReal ∘ r)) g p‖ ≤ B)
    {z : Fin a.m → ℂ} (hz : ∀ j, 0 ≤ (z j).im) : ‖D.vectorSlash k (a.translation z) g p‖ ≤ B := by
  -- The translates `y z` of `p` lie in the domain, so the slash `F` is holomorphic.
  let y (z) := D.translate (a.translation z) p
  let F (z) := D.vectorSlash k (a.translation z) g p
  have up (z) (hz : ∀ j, 0 ≤ (z j).im) : D.IsTranslate (a.translation z) p (y z) :=
    isTranslate_translate hp hz
  have holomorphic (z) (hz : ∀ j, 0 ≤ (z j).im) : DifferentiableAt ℂ F z :=
    differentiableAt_vectorSlash hg (isHolomorphicMap_const hp) analyticAt_id (up z hz)
  -- The inverse translation and all coordinates of `g (y z)` grow polynomially. So does `F`, as the
  -- automorphy factor is bounded below.
  let l := Filter.principal {z : Fin a.m → ℂ | ∀ j, 0 ≤ (z j).im}
  have inverse : IsPolyBounded l (fun z ↦ a.translation (-z)) id :=
    a.isPolyBounded_translation.comp (isPolyBounded_self.norm.of_le (by simp))
  let b := Module.finBasis ℂ D.MatrixVectorPair
  have value : IsPolyBounded l (fun z ↦ g (y z)) id := by
    simpa using (b.equivFun.symm.toLinearMap.restrictScalars ℝ).isPolyBounded.comp <| .pi fun o ↦
      (hg.moderateGrowth (b.coord o)).2.comp_tendsto
        (Filter.tendsto_principal_principal.2 fun z hz ↦ (up z hz).1) (isPolyBounded_translate hp)
  have majorant : IsPolyBounded l
      (fun z ↦ (D.kernelMetric p : ℝ)⁻¹ ^ k * ((‖a.translation (-z)‖ + 1) * ‖g (y z)‖)) id :=
    ((inverse.norm.add (isPolyBounded_const 1)).mul value.norm).const_mul _
  have growth : IsPolyBounded l F id := majorant.of_le fun z hz ↦ by
    refine (up z hz).norm_vectorSlash_le (by simp) (by simp [a.inv_translation]) ?_
    grw [one_le_inv_mul₀ (mod_cast kernelMetric_pos hp),
      a.kernelMetric_le_mul_norm_automorphyFactor hz (up z hz), kernelMetric_le_one (up z hz).1,
      one_mul]
  exact norm_le_of_isPolyBounded holomorphic growth real hz

omit [NeZero L] in
/-- Forms are periodic along the cusp. Let `g` be a form of level `L` and `x v` a holomorphic family
of points, whose translates by `u = exp (i ∑ ω_j ad N_j / (π L))` lie in the domain for
`Re ω_j > -H`. Then the slash of `g` by `u` at `x v` is holomorphic there and has the period
`2 π i L²` in each `ω_j`. -/
theorem isPeriodicOnTube {H : ℝ} (hg : g ∈ D.vectorValuedForms ν (D.congruenceSubgroup L) k)
    (hx : D.IsHolomorphicMap x (Metric.ball 0 1))
    (translate : ∀ e ∈ rightTube (Fin a.m) W H,
      ∃ y, D.IsTranslate (a.depthTranslation (π * L)⁻¹ e.1) (x e.2) y) :
    IsPeriodicOnTube H (L * L) fun e : (Fin a.m → ℂ) × W ↦
      D.vectorSlash k (a.depthTranslation (π * L)⁻¹ e.1) g (x e.2) := by
  refine ⟨fun e he ↦ ?holomorphic, fun e he b ↦ ?periodic⟩
  all_goals obtain ⟨y, hy⟩ := translate e he
  case holomorphic =>
    simp only [depthTranslation, AddChar.coe_mk] at hy ⊢
    exact differentiableAt_vectorSlash hg
      (hx.comp analyticOnNhd_snd (mapsTo_singleton.2 (mem_ball_zero_iff.2 he.2)))
      analyticAt_fst.fun_const_smul hy
  case periodic =>
    -- The period is the translation by `-2 L b`, an element `γ` of level `L`.
    obtain ⟨γ, hγ, eq⟩ := a.exists_mem_congruenceSubgroup_eq_translation L (-b)
    have period : (a.translation fun j ↦ 2 * (-((L * L) • b) j : ℤ) / L) = γ.1.1.map (↑) :=
      eq ▸ congrArg _ (funext fun j ↦ by simp [field])
    rw [depthTranslation_periodShift, period, periodShift_snd, hy.vectorSlash_mul_of_mem hg hγ]

variable (size : D.toLieLattice.SizeIn σ s) (base : ‖D.base‖ ≤ σ s) (small : ‖a.N‖ ≤ σ s)
include size base small

/-- A form with bounded real translates is bounded along the cusp, even a little below the real
axis. Let the slashes of `g` by all real automorphisms be bounded on a compact part of the domain (a
ball in `𝔤_ℝ`). Then for `Im ζ_j ≥ -1 / σ (s + 20)` the slash of `g` by `exp (∑ ζ_j ad N_j)`
is bounded at each point `p` of a smaller ball. Here the weight is `k = 4 n² + 2`. The radii and
bounds are terms of a sequence `σ` that at least squares at each step, where `σ s` bounds the
structure constants, the base point and the cusp, and `n ≤ σ.dim s`; the offsets are merely large
enough. -/
theorem norm_vectorSlash_le_of_neg_le_im (hk : k = 4 * n ^ 2 + 2)
    (hg : g ∈ D.vectorValuedForms ν Γ k)
    (real : ∀ y ∈ D.domainNormLE (σ (s + 20)), ∀ u, D.IsRealAut u →
      ‖D.vectorSlash k (u.map ofReal) g y‖ ≤ σ (s + 50))
    {p} (hp : p ∈ D.domainNormLE (σ s)) {ζ : Fin a.m → ℂ}
    (hζ : ∀ j, -(σ (s + 20) : ℝ)⁻¹ ≤ (ζ j).im) :
    ‖D.vectorSlash k (a.translation ζ) g p‖ ≤ σ (s + 100) := by
  -- The translation by `w = -i / σ (s + 20)` takes `p` down to a point `y` of norm at most
  -- `σ (s + 20)`. There the translate `f` of `g` by `ζ - w` is bounded like the real ones.
  let w : Fin a.m → ℂ := fun _ ↦ -(I * ((σ (s + 20))⁻¹ : ℝ))
  obtain ⟨y, down : D.IsTranslate (a.translation w) p y, y_le : ‖y‖ ≤ σ (s + 20), factor⟩ :=
    exists_isTranslate_one_le_mul_automorphyFactor size small hp base
  let f := D.vectorSlash k (a.translation (ζ - w)) g
  have bounded : ‖f y‖ ≤ σ (s + 50) := by
    refine norm_vectorSlash_le_of_forall_real hg down.1 (fun r ↦ ?_) fun j ↦ ?_
    · rw [Function.comp_def, a.translation_ofReal]
      exact real y ⟨down.1, y_le⟩ _ (isRealAut_innerAut _)
    · simpa [w, neg_le_iff_add_nonneg] using hζ j
  -- The way down is short, so it changes the norm by a small factor.
  have short : ‖w‖ ≤ 1 := (pi_norm_const_le _).trans (by simpa using σ.inv_le_one _)
  have inverse : ‖(a.translation w)⁻¹‖ ≤ σ (s + 10) := by
    grw [a.inv_translation, a.norm_translation_le, norm_ad_combination_le size small, norm_neg,
      short]
    small
  calc _ = ‖D.vectorSlash k (a.translation w) f p‖ := by
        rw [← down.vectorSlash_mul, ← AddChar.map_add_eq_mul, sub_add_cancel]
    _ ≤ σ (s + 80) ^ k * (σ (s + 10) * σ (s + 50)) := by
        grw [down.norm_vectorSlash_le (σ.one_le_cast _) inverse factor, bounded]
    _ ≤ σ (s + 100) := by
        simp only [hk, sq n, pow_add, pow_mul]
        small [size.rank_le]

/-! ### Moving forms -/

omit [NeZero L] size base small in
/-- The exponential beats the polynomial in the error `32 M ^ m C exp (-H)` of the extrapolation.
Here the period is `M = L²`, with `L = σ (s + 20) H`, and the bound is `C = σ (s + 100)`, in the
fast growing sequence `σ`. If `m ≤ σ.dim s` and `H` is at least the later term `σ (s + 109)`, the
error is at most `1 / σ (s + 20)`. -/
private theorem mul_exp_neg_le (hm : m ≤ σ.dim s) {H : ℝ} (le : σ (s + 109) ≤ H)
    (hL : L = σ (s + 20) * H) :
    32 * ((L * L) ^ m * σ (s + 100)) * Real.exp (-H) ≤ (σ (s + 20) : ℝ)⁻¹ :=
  have pos := σ.cast_pos (s + 109)
  have H_pos : 0 < H := pos.trans_le le
  calc _ ≤ 32 * ((L * L) ^ m * σ (s + 100)) * (H ^ (m + m + 1) / (m + m + 1).factorial)⁻¹ := by
        grw [Real.exp_neg, Real.pow_div_factorial_le_exp H H_pos.le]
    _ = 32 * (σ (s + 20) ^ (m + m) * σ (s + 100)) * (m + m + 1).factorial * H⁻¹ := by
        rw [hL, mul_pow, ← pow_add, mul_pow]
        field
    _ ≤ 32 * (σ (s + 20) ^ (m + m) * σ (s + 100)) * (m + m + 1).factorial *
      (σ (s + 109) : ℝ)⁻¹ := by gcongr
    _ ≤ _ := σ.mul_inv_le_inv (by small)

/-- **Moving forms.** A bounded holomorphic function `h` is approximated, at all distances `t`
towards the cusp at once, by a *moving form*: a combination of automorphic forms with coefficients
polynomial in the `exp (t_j / L²)`. Precisely, let `h` be a vector-valued form for the trivial
group. Let the term `σ s` of a fast growing sequence bound `h`, the structure constants of `𝔤`, the
base point of `X`, the `N_j` and a holomorphic family of points `x v`, `‖v‖ < 1`, and let
`n = dim 𝔤` be at most `σ.dim s`. Let `Γ` lie in the
principal congruence subgroup of level `L⁵`, where `L ≥ σ (s + 110)` (a crude offset). Then there
are a moving form for `Γ` of weight `k = 4 n² + 2` and a holomorphic map `F` on the unit ball, with
`‖F (q, v) - h (x v)‖ ≤ 1 / σ s`, such that for `q = exp (-t) / 8` and `(q, v) = cuspArg (t, v)` in
the ball the translation `u = exp (i ∑ t_j ad N_j / (π L))` towards the cusp `a` carries `x v` to a
point of the domain, and the slash of the moving form by `u` has the value `F (q, v)` at `x v`. At
the weight `k` Poincaré series approximate bounded functions; the level `L⁵` comes from conjugating
the level `L` by translations of denominator `L²`; the factor `1 / 8` keeps `t ≥ 0` well inside the
ball. -/
theorem exists_movingForm_approx [FiniteDimensional ℂ W]
    (hx : D.IsHolomorphicMap x (Metric.ball 0 1)) (x_le : ∀ v, ‖v‖ < 1 → ‖x v‖ ≤ σ s)
    (hk : k = 4 * n ^ 2 + 2) (hL : σ (s + 110) ≤ L) (le : Γ ≤ D.congruenceSubgroup (L ^ 5))
    {h : (Fin n → ℝ) → D.MatrixVectorPair} (hh : h ∈ D.vectorValuedForms ν ⊥ k)
    (bounded : ∀ y ∈ D.domain, ‖h y‖ ≤ σ s) :
    ∃ (f : (Fin a.m → ZMod (L * L)) → D.vectorValuedForms ν Γ k)
      (F : (Fin a.m → ℂ) × W → D.MatrixVectorPair),
      DifferentiableOn ℂ F (Metric.ball 0 1) ∧
      (∀ e ∈ Metric.ball 0 1, ‖F e - h (x e.2)‖ ≤ (σ s : ℝ)⁻¹) ∧
      ∀ t v, cuspArg (t, v) ∈ Metric.ball 0 1 →
        let u := a.depthTranslation (π * L)⁻¹ t
        (∃ y, D.IsTranslate u (x v) y) ∧
          D.vectorSlash k u (movingForm f t).1 (x v) = F (cuspArg (t, v)) := by
  -- Take a form `g` near `h`, and extrapolate it from the depth `H`, where `L = σ (s + 20) H`.
  have pos := σ.cast_pos (s + 20)
  obtain ⟨H, hH⟩ : ∃ H : ℝ, L = σ (s + 20) * H := ⟨_, (mul_div_cancel₀ _ pos.ne').symm⟩
  have le_H : σ (s + 109) ≤ H := le_of_mul_le_mul_left (hH ▸ mod_cast le_trans (by small) hL) pos
  have large : 8 ≤ H := le_trans (by small) le_H
  -- On a ball `g` approximates `h`, and its real translates are bounded.
  obtain ⟨g, hg, approximates⟩ :=
    exists_vectorValuedForms_norm_sub_le (s := s + 20) (size.mono le_self_add) (by small)
    (fun y hy ↦ (bounded y hy).trans (by small)) hk hh (le_trans (by small) hL)
  -- So along the cusp `g` is periodic and bounded from the depth `-H` on.
  let δ := (π * L)⁻¹
  let φ (e : (Fin a.m → ℂ) × W) := D.vectorSlash k (a.depthTranslation δ e.1) g (x e.2)
  have foot {v} (hv : ‖v‖ < 1) : x v ∈ D.domainNormLE (σ s) :=
    ⟨hx.mapsTo (mem_ball_zero_iff.2 hv), x_le v hv⟩
  have height {e} (he : e ∈ rightTube (Fin a.m) W H) (j) :
      -(σ (s + 20) : ℝ)⁻¹ ≤ (I * δ * e.1 j).im := by
    have le : H * δ ≤ (σ (s + 20) : ℝ)⁻¹ := by
      simpa [δ, hH, field] using one_le_two.trans Real.two_le_pi
    grw [← le, ← neg_mul, he.1 j]
    simp [mul_comm]
  have translate (e) (he : e ∈ rightTube (Fin a.m) W H) :
      ∃ y, D.IsTranslate (a.depthTranslation δ e.1) (x e.2) y :=
    a.exists_isTranslate_of_neg_le_im (foot he.2).1 (fun _ ↦ by positivity)
      (hodgeNormSq_combination_le_one size small (foot he.2)) (height he)
  have periodic : IsPeriodicOnTube H (L * L) φ := isPeriodicOnTube hg hx translate
  have bound (e) (he : e ∈ rightTube (Fin a.m) W H) : ‖φ e‖ ≤ σ (s + 100) :=
    norm_vectorSlash_le_of_neg_le_im size base small hk hg (fun y hy ↦ (approximates y hy).2)
      (foot he.2) (height he)
  -- Its extrapolation to depth zero has period `2 π i` and grows slowly, so it is nearly constant.
  obtain ⟨A, lt, growth⟩ := exists_norm_extrapolation_le (M := L * L) (by linarith) bound
  obtain ⟨F, holomorphic, near, eq⟩ :=
    periodic.extrapolation.exists_near_comp_cuspArg_eq large lt growth
  -- The moving form is made of the Fourier coefficients of the translates of `g` by the `d b`.
  let d (b : Fin a.m → ZMod (L * L)) (j) : ℂ := 2 * (-(b j).cast : ℤ) / L
  let f := discreteFourierCoeff (E := D.vectorValuedForms ν Γ k) fun b ↦
    ⟨D.vectorSlash k (a.translation (d b)) g, a.vectorSlash_mem_vectorValuedForms hg le _⟩
  refine ⟨f, F, holomorphic, fun (z, v) mem_ball ↦ ?near, fun t v mem_ball ↦ ?value⟩
  case near =>
    have hv : ‖v‖ < 1 := (norm_snd_le (z, v)).trans_lt (mem_ball_zero_iff.1 mem_ball)
    have error : ‖F (z, v) - g (x v)‖ ≤ (σ (s + 20) : ℝ)⁻¹ := by
      grw [← mul_exp_neg_le (a.card_le.trans size.rank_le) le_H hH]
      simpa [extrapolation_zero, φ, vectorSlash_one (foot hv).1] using near _ mem_ball
    have close : ‖g (x v) - h (x v)‖ ≤ (σ (s + 20) : ℝ)⁻¹ :=
      (approximates _ ⟨(foot hv).1, by small [x_le v hv]⟩).1
    calc ‖F (z, v) - h (x v)‖ ≤ 2 * (σ (s + 20) : ℝ)⁻¹ := by
          grw [norm_sub_le_norm_sub_add_norm_sub _ (g (x v)), error, close, two_mul]
      _ ≤ (σ s : ℝ)⁻¹ := σ.mul_inv_le_inv (by small)
  case value =>
    -- The depths lie in the tube. Translating by `d b` and then by them gives the node `b`.
    have tube := mem_rightTube_of_cuspArg_mem_ball large mem_ball
    intro u
    obtain ⟨y, up⟩ : ∃ y, D.IsTranslate u (x v) y := translate (t, v) tube
    have shift (b) : a.depthTranslation δ (periodShift (t, v) (ZMod.cast ∘ b)).1 =
        a.translation (d b) * u := a.depthTranslation_periodShift ..
    -- So, as the slash is linear, it takes the `f r` to the Fourier coefficients of `φ`.
    have coeff (r) : D.vectorSlash k u (f r).1 (x v) =
        discreteFourierCoeff (fun b ↦ φ (periodShift (t, v) (ZMod.cast ∘ b))) r := by
      simp [f, discreteFourierCoeff, φ, shift, up.vectorSlash_mul]
    refine ⟨⟨y, up⟩, ?_⟩
    calc D.vectorSlash k u (movingForm f t).1 (x v)
      _ = extrapolation (L * L) φ (t, v) := by simp [extrapolation, movingForm, coeff]
      _ = F (cuspArg (t, v)) := (eq (t, v) tube).symm

end Cusp

end HermitianDatum
