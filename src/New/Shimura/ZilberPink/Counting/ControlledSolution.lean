import Lib.Complex.Holomorphic.Bounded
import New.Shimura.ZilberPink.Counting.LinearSystem

/-!
# A solution of a linear system is controlled near a cusp

This file gives the condition under which `LinearSystem` adjoins a period matrix, near a cusp, to
a *Khovanskii chain* `𝒢`, a family of functions with a Bézout bound. The matrix, or *frame*, has
the *normal form* `G = e(t) C`. Here `e(t) = exp (∑ t_j N_j)`, with `N_j` commuting and *depths*
`t_j ≥ 0` (real, among the complex parameters of `e`), is unipotent, such as `!![1, t; 0, 1]`: the
series stops after the square, and `‖∑ t_j N_j‖ ≤ ‖t‖` (`IsUnipotentExp`). The factor `C = C(q)` is
near `1` and holomorphic in `q`, a small polynomial map with `∂q/∂t_j = -exp (-t_j) w_j` for fixed
`w_j` of norm at most `1` (in use, `q` lists the `exp (-t_j) / 8` and the ratios of `MovingChart`).
Main result (`exists_isControlled_mul`): if `Ω = G⁻¹ dG`, `t` and the `exp t_j` are polynomial in
`𝒢`, then in a larger chain `G P`, for a variable matrix `P`, is *controlled* near `1`: it factors
as `g ∘ ψ` with `ψ` polynomial, and `ψ` and `dg` are bounded wherever `G P` is near `1`. The growth
scale `σ` for degrees is explained in `ControlledArea`.

1. At each point let `J Y = (Y, (exp (t_j) (N_j Y - Y Ω_j))_j)`, a linear function of a matrix `Y`,
   with `Ω_j = Ω(∂/∂t_j)`. As `dG = G Ω`, `J C = h(q)` consists of `C` and its derivatives, so is
   bounded.
2. If `J Y` is bounded, then so is `e(t) Y G⁻¹`: it is a conjugate of the bounded matrix `Y C⁻¹`,
   which nearly commutes with the `N_j`.
3. Let `Λ` be the left inverse of `J` given by least squares, and `L = e(t) Λ`. Then
   `G P = L(h(q)) P` is a function of `q` and `v ↦ L(v) P`, polynomials that are bounded where `G P`
   is near `1`.
-/

open Function Metric Module Set SeveralVariables

namespace Khovanskii

variable {E V 𝔸 : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] [NormedRing 𝔸]
    [NormedAlgebra ℂ 𝔸]
  {𝒢 : FunctionFamily E} {c d m : ℕ} {e : AddChar (Fin m → ℂ) 𝔸} {N : (Fin m → ℂ) →L[ℂ] 𝔸}

/-! ### Least squares (step 3) -/

section LeastSquares

variable {B W : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

variable (B) in
/-- A real normed space of dimension `n` has a linear isomorphism `β` onto euclidean `n`-space such
that both `β` and its inverse have norm at most `n`. -/
theorem exists_euclidean_norm_le : ∃ β : B ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ B)),
    ∀ v, ‖β v‖ ≤ finrank ℝ B * ‖v‖ ∧ ‖v‖ ≤ finrank ℝ B * ‖β v‖ := by
  -- In suitable coordinates `v` both norms lie between `max |v i|` and `n max |v i|`.
  obtain ⟨e, he : ∀ v, ‖v‖ ≤ ‖e v‖ ∧ ‖e v‖ ≤ finrank ℝ B * ‖v‖⟩ :=
    (normSeminorm ℝ B).exists_linearEquiv_mem_Icc (by simp) rfl
  obtain ⟨e', he' : ∀ v, ‖v‖ ≤ ‖e' v‖ ∧ ‖e' v‖ ≤ finrank ℝ B * ‖v‖⟩ :=
    (normSeminorm ℝ (EuclideanSpace ℝ (Fin (finrank ℝ B)))).exists_linearEquiv_mem_Icc (by simp)
      finrank_euclideanSpace_fin
  refine ⟨(e.symm ≪≫ₗ e').toContinuousLinearEquiv, e.surjective.forall.2 fun v ↦ ⟨?_, ?_⟩⟩
  · simpa using show ‖e' v‖ ≤ finrank ℝ B * ‖e v‖ by grw [(he' v).2, (he v).1]
  · simpa using show ‖e v‖ ≤ finrank ℝ B * ‖e' v‖ by grw [(he v).2, (he' v).1]

open ContinuousLinearMap in
/-- **Least squares.** Let the injective linear maps `J x : B → W` be polynomial in a Khovanskii
chain. In a larger chain they have polynomial left inverses `Λ x` such that the projections
`J x ∘ Λ x` have norm at most `n²`, `n = dim W`. -/
theorem IsKhovanskiiChain.exists_isPoly_leftInverse
    (chain : IsKhovanskiiChain 𝒢 d c) {J : E → B →L[ℝ] W} {a} (hJ : IsPoly 𝒢 a J)
    (injective : ∀ x, Injective (J x)) :
    ∃ ℋ ⊇ 𝒢, IsKhovanskiiChain ℋ (2 + (a + a + d)) (c + finrank ℝ B * finrank ℝ B + 30) ∧
      ∃ Λ : E → W →L[ℝ] B, (∀ w, IsPoly ℋ (1 + a) (Λ · w)) ∧
        (∀ x v, Λ x (J x v) = v) ∧
        ∀ x w, ‖J x (Λ x w)‖ ≤ finrank ℝ W ^ 2 * ‖w‖ := by
  -- Let `M` be `J` in euclidean coordinates, and `r = M* M`. Take `r⁻¹ M*`.
  obtain ⟨β, β_le⟩ := exists_euclidean_norm_le W
  let γ := toEuclidean (E := B)
  let M (x) := γ.arrowCongr β (J x)
  let r (x) := adjoint (M x) ∘L M x
  have hM : IsPoly 𝒢 a M := hJ.map (γ.arrowCongr β).toLinearMap
  have hM' : IsPoly 𝒢 a fun x ↦ adjoint (M x) := hM.map adjoint.toLinearMap
  have hr : IsPoly 𝒢 (a + a) r := hM'.clm_comp hM
  have unit (x) : IsUnit (r x) := isUnit_iff_bijective.2 <|
    IsArtinian.bijective_of_injective_endomorphism (r x).toLinearMap <|
      (M x).adjoint_comp_self_injective_iff.2 <|
        show Injective (β ∘ J x ∘ γ.symm) by simpa using injective x
  let φ (x) := Ring.inverse (r x)
  have inverse (x) : r x * φ x = 1 := Ring.mul_inverse_cancel _ (unit x)
  have larger := chain.adjoin_inverse hr inverse
  refine ⟨_, subset_adjoin φ,
    by simpa [← LinearMap.toContinuousLinearMap.finrank_eq, finrank_linearMap] using larger,
    fun x ↦ β.symm.arrowCongr γ.symm (φ x ∘L adjoint (M x)), fun w ↦ ?_, fun x v ↦ ?_, fun x w ↦ ?_⟩
  · exact ((isPoly_adjoin φ).clm_apply
      (isPolyIn_clm_iff.1 (hM'.of_subset (subset_adjoin φ)) _)).map γ.symm.toLinearMap
  · simpa [r, M, φ, γ.symm_apply_eq] using congr($(Ring.inverse_mul_cancel _ (unit x)) (γ v))
  -- The vector `M u` is the orthogonal projection of `β w`, by the normal equation.
  let u := φ x (adjoint (M x) (β w))
  have solves : adjoint (M x) (M x u) = adjoint (M x) (β w) := congr($(inverse x) _)
  have projection : (M x).range.starProjection (β w) = M x u :=
    Submodule.eq_starProjection_of_mem_orthogonal ⟨u, rfl⟩ (by simp [orthogonal_range, solves])
  calc _ ≤ finrank ℝ W * ‖M x u‖ := (β_le _).2
    _ ≤ finrank ℝ W * (finrank ℝ W * ‖w‖) := by
        grw [← projection, Submodule.norm_starProjection_apply_le, (β_le w).1]
    _ = _ := by ring

end LeastSquares

omit [NormedAlgebra ℂ 𝔸] in
/-- A right factor within `1 / 2` of `1` at most halves the norm. -/
theorem norm_le_two_mul_norm_mul {C : 𝔸} (near : ‖C - 1‖ ≤ 2⁻¹) (P : 𝔸) : ‖P‖ ≤ 2 * ‖P * C‖ := by
  have le : ‖P‖ ≤ ‖P * C‖ + ‖P‖ * 2⁻¹ := by
    grw [← near, ← norm_mul_le, ← norm_sub_le, mul_sub_one, sub_sub_cancel]
  linarith

variable [FiniteDimensional ℂ 𝔸] {σ : GrowthScale} {s : ℕ} (one_le : ‖(1 : 𝔸)‖ ≤ 1)
include one_le

/-! ### A criterion for control (step 3) -/

omit [FiniteDimensional ℝ E] in
/-- **A criterion for control.** A bounded holomorphic function of a small polynomial, followed by a
polynomial linear map that is not much larger than the result, is controlled. Precisely, let
`Φ x = L x (h (q x))`, where `h` is holomorphic and at most `2` on the ball of radius `1 / 2`, `q`
has norm at most `1 / 8`, and `q` and `L` are polynomials of degree `d` in `x` and `𝒢`. Let
`‖L x‖ ≤ d ‖Φ x‖`, and let `d` bound the dimension of the pairs `(q, L)`. Then `Φ` is controlled
near `1` with bound `16 d + 2`. -/
theorem isControlled_of_norm_le {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [FiniteDimensional ℂ Q] {L : E → V →L[ℝ] 𝔸} {h : Q → V} {q : E → Q}
    (dim : finrank ℝ Q + finrank ℝ V * finrank ℝ 𝔸 ≤ d)
    (hh : BoundedHolomorphicOnBall h 2⁻¹ 2) (q_le : ∀ x, ‖q x‖ ≤ 8⁻¹) (hq : IsPoly 𝒢 d q)
    (hL : IsPoly 𝒢 d L) (L_le : ∀ x, ‖L x‖ ≤ d * ‖L x (h (q x))‖) :
    IsControlled 𝒢 (16 * d + 2) 1 fun x ↦ L x (h (q x)) := by
  -- The map is the value of `f (q, Λ) = Λ (h q)` at the polynomial pair `ψ = (q, L)`.
  have := FiniteDimensional.completeSpace ℂ V
  let f (w : Q × (V →L[ℝ] 𝔸)) := w.2 (h w.1)
  let ψ (x) := (q x, L x)
  replace dim : finrank ℝ (Q × (V →L[ℝ] 𝔸)) ≤ d := by
    simpa [← LinearMap.toContinuousLinearMap.finrank_eq, finrank_linearMap]
  refine .comp ψ f (by omega) ((hq.prodMk hL).mono (by omega)) rfl fun x hx ↦ ?_
  -- Where the value is near `1`, the map `L` is bounded.
  have near : ‖L x (h (q x))‖ ≤ 2 := by linarith [norm_lt_of_mem_ball hx]
  replace L_le : ‖L x‖ ≤ d * 2 := by grw [L_le, near]
  have ψ_le : ‖ψ x‖ ≤ 16 * d + 2 := max_le (by linarith [q_le x]) (by linarith)
  -- Cauchy's estimate bounds the derivative of `h`, and so that of `f`.
  have mem : q x ∈ ball 0 4⁻¹ := mem_ball_zero_iff.2 ((q_le _).trans_lt (by norm_num))
  have cauchy : ‖fderiv ℂ h (q x)‖ ≤ 8 := (hh.fderiv (by norm_num) (by norm_num)).2 _ mem
  replace hh : BoundedHolomorphicOnBall h 4⁻¹ 2 := hh.mono (by norm_num)
  have dh : HasFDerivAt h ((fderiv ℂ h (q x)).restrictScalars ℝ) (q x) :=
    (hh.1.hasFDerivAt (isOpen_ball.mem_nhds mem)).restrictScalars ℝ
  obtain ⟨M, df, M_eq⟩ : ∃ M : Q × (V →L[ℝ] 𝔸) →L[ℝ] 𝔸, HasFDerivAt f M (ψ x) ∧
      ∀ w, M w = L x (fderiv ℂ h (q x) w.1) + w.2 (h (q x)) :=
    ⟨_, hasFDerivAt_snd.clm_apply (dh.comp (ψ x) hasFDerivAt_fst), fun _ ↦ rfl⟩
  refine ⟨mod_cast ψ_le, M, M.opNorm_le_bound (by positivity) fun w ↦ ?_, df⟩
  calc ‖M w‖ ≤ ‖L x‖ * (‖fderiv ℂ h (q x)‖ * ‖w.1‖) + ‖w.2‖ * ‖h (q x)‖ := by
        grw [M_eq, norm_add_le, (L x).le_opNorm, w.2.le_opNorm, (fderiv ..).le_opNorm]
    _ ≤ d * 2 * (8 * ‖w‖) + ‖w‖ * 2 := by
        grw [L_le, cauchy, hh.2 _ mem, norm_fst_le, norm_snd_le]
    _ = _ := by
        push_cast
        ring

omit [FiniteDimensional ℂ 𝔸] in
/-- Let `C` be holomorphic and within `1 / 64` of `1` on the ball of radius `5 / 8`. By Cauchy's
estimate `C` and its derivatives in directions of norm at most `1` are at most `2` on the ball of
radius `1 / 2`. -/
theorem boundedHolomorphicOnBall_prod_fderiv [CompleteSpace 𝔸] {C : V → 𝔸}
    (hC : BoundedHolomorphicOnBall (C · - 1) (5 / 8) 64⁻¹) {w : Fin m → V} (w_le : ∀ j, ‖w j‖ ≤ 1) :
    BoundedHolomorphicOnBall (fun z ↦ (C z, fun j ↦ fderiv ℂ C z (w j))) 2⁻¹ 2 := by
  have cauchy : BoundedHolomorphicOnBall (fderiv ℂ (C · - 1)) 2⁻¹ 1 :=
    hC.fderiv (by norm_num) (by norm_num)
  replace hC : BoundedHolomorphicOnBall (C · - 1) 2⁻¹ 64⁻¹ := hC.mono (by norm_num)
  simp only [← fderiv_sub_const (f := C) 1]
  refine ⟨DifferentiableOn.prodMk (by simpa using hC.1.add_const 1)
    (differentiableOn_pi.2 fun j ↦ cauchy.1.clm_apply (differentiableOn_const _)),
    fun z hz ↦ max_le ?_ ?_⟩
  · linarith [norm_le_norm_add_norm_sub' (C z) 1, hC.2 z hz]
  · refine (pi_norm_le_iff_of_nonneg zero_le_two).2 fun j ↦ ?_
    grw [ContinuousLinearMap.le_opNorm, cauchy.2 z hz, w_le]
    norm_num

/-! ### Conjugation by unipotent elements (step 2)

For `N = !![0, 1; 0, 0]` and `Y = !![a, b; c, d]` one has `⁅N, Y⁆ = !![c, d - a; 0, -c]`, and
`e(t) Y e(-t) = !![a + t c, b + t (d - a) - t² c; c, d - t c]`. So the conjugate stays bounded for
all `t ≥ 0` if `Y` is bounded and `⁅N, Y⁆ = O(exp (-t))`. -/

variable (e N) in
/-- The homomorphism `e` from `ℂ ^ m` to the units of `𝔸` is the exponential of a linear map `N` of
norm at most one, and the exponential series stops after the square. The generator `N_j` is
`N (Pi.single j 1)`. The example is a translation towards a cusp, `!![1, t; 0, 1]` for `m = 1`. -/
structure IsUnipotentExp : Prop where
  eq (τ) : e τ = 1 + N τ + (2⁻¹ : ℂ) • N τ ^ 2
  norm_le (τ) : ‖N τ‖ ≤ ‖τ‖

variable (he : IsUnipotentExp e N)
include he

omit one_le [FiniteDimensional ℂ 𝔸] in
/-- The derivative of the homomorphism `e` at `τ` is `e τ` times `N`, its derivative at zero. -/
theorem IsUnipotentExp.hasFDerivAt (τ) : HasFDerivAt e (e τ • N) τ := by
  -- The square `N ^ 2` has derivative zero at zero; then translate by `e s = e τ * e (s - τ)`.
  have square : HasFDerivAt (fun s ↦ N s ^ 2) (0 : _ →L[ℂ] 𝔸) 0 := by
    simpa [sq] using N.hasFDerivAt.fun_mul' (N.hasFDerivAt (x := 0))
  have zero : HasFDerivAt e N 0 := by
    simpa [funext he.eq] using
      (N.hasFDerivAt.const_add 1).fun_add (square.fun_const_smul (2⁻¹ : ℂ))
  have shift : HasFDerivAt (fun s ↦ e (s - τ)) N τ := by
    simpa [hasFDerivAt_comp_sub]
  simpa [← e.map_add_eq_mul] using shift.const_mul (e τ)

omit one_le [FiniteDimensional ℂ 𝔸] in
/-- An element that nearly commutes with `N τ` nearly commutes with its exponential `e τ`. -/
theorem IsUnipotentExp.norm_lie_le (τ) (Y : 𝔸) : ‖⁅e τ, Y⁆‖ ≤ (1 + ‖τ‖) * ‖⁅N τ, Y⁆‖ := by
  have leibniz : ⁅e τ, Y⁆ = ⁅N τ, Y⁆ + (2⁻¹ : ℂ) • (N τ * ⁅N τ, Y⁆ + ⁅N τ, Y⁆ * N τ) := by
    simp only [he.eq, Ring.lie_def, sq, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, mul_assoc, one_mul, mul_one]
    module
  grw [leibniz, norm_add_le, norm_smul, norm_add_le, norm_mul_le, norm_mul_le, he.norm_le, norm_inv,
    Complex.norm_two]
  linarith

omit [FiniteDimensional ℂ 𝔸] in
/-- **Conjugation by a unipotent element.** In an algebra with `‖1‖ ≤ 1` let the series of
`e t = exp (∑ t_j N_j)` stop after the square, with `N` of norm at most one (`IsUnipotentExp`). Fix
complex numbers `t_j`, `m` in all, and let the commutator of `Y` with each generator `N_j` have norm
at most `δ exp (-|t_j|)`. Then conjugation by `e t` adds at most `7 ^ 6 m δ` to the norm of `Y`.
The numeral `7 ^ 6` bounds `(1 + T) ^ 6 exp (-T)` for real `T ≥ 0`. -/
theorem norm_conj_le {Y : 𝔸} {t : Fin m → ℂ} {δ : ℝ}
    (near : ∀ j, ‖⁅N (Pi.single j 1), Y⁆‖ ≤ Real.exp (-‖t j‖) * δ) :
    ‖e t * Y * e (-t)‖ ≤ ‖Y‖ + m * (7 ^ 6 * δ) := by
  -- Let `τ S` be the part of `t` with indices in `S`. Add the indices by increasing `|t_j|`.
  let τ (S : Finset (Fin m)) (i) := if i ∈ S then t i else 0
  suffices ∀ S, ‖e (τ S) * Y * e (-τ S)‖ ≤ ‖Y‖ + S.card * (7 ^ 6 * δ) by simpa [τ] using this .univ
  intro S
  induction S using Finset.induction_on_max_value (‖t ·‖) with
  | empty => simp [τ, ← Pi.zero_def]
  | insert j S notMem largest ih => ?_
  -- The new factor `e u` changes the conjugate by a multiple of its commutator with `Y`.
  let u : Fin m → ℂ := t j • Pi.single j 1
  have split : τ (insert j S) = τ S + u := funext fun i ↦ by
    by_cases i = j <;> simp [τ, u, *]
  have step : e (τ (insert j S)) * Y * e (-τ (insert j S)) =
      e (τ S) * Y * e (-τ S) + e (τ S) * ⁅e u, Y⁆ * e (-τ (insert j S)) := by
    simp [split, e.map_add_eq_mul (τ S), Ring.lie_def, mul_sub, sub_mul, mul_assoc,
      ← e.map_add_eq_mul u]
  -- The commutator decays like `exp (-T)`, `T = |t_j|`. As `t_j` is the largest depth so far, the
  -- other two factors grow like powers of `1 + T`.
  set T := ‖t j‖
  have T_nonneg : 0 ≤ T := norm_nonneg _
  have δ_nonneg : 0 ≤ δ :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans (near j)) (Real.exp_pos _)
  have decay : ‖⁅e u, Y⁆‖ ≤ (1 + T) * ((1 + T) * (Real.exp (-T) * δ)) :=
    calc _ ≤ (1 + ‖u‖) * ‖⁅N u, Y⁆‖ := he.norm_lie_le u Y
      _ = (1 + T) * (T * ‖⁅N (Pi.single j 1), Y⁆‖) := by
          simp [u, Ring.lie_def, ← smul_sub, norm_smul, Pi.norm_single, T]
      _ ≤ _ := by
          gcongr
          · linarith
          · exact near j
  have τ_le {S'} (subset : S' ⊆ insert j S) : ‖τ S'‖ ≤ T :=
    (pi_norm_le_iff_of_nonneg T_nonneg).2 fun i ↦ by grind [norm_zero]
  have growth {v} (le : ‖v‖ ≤ T) : ‖e v‖ ≤ (1 + T) ^ 2 := by
    grw [he.eq, norm_add₃_le, norm_smul, one_le, norm_pow_le' _ two_pos, he.norm_le, le, norm_inv,
      Complex.norm_two]
    linarith [sq_nonneg T]
  calc _ ≤ ‖Y‖ + S.card * (7 ^ 6 * δ) + Real.exp (-(1 * T)) * (1 + T) ^ 6 * δ := by
        grw [step, norm_add_le, ih, norm_mul₃_le, growth (τ_le (S.subset_insert j)), decay,
          growth (by simpa using τ_le subset_rfl)]
        exact le_of_eq (by ring_nf)
    _ ≤ _ := by
        grw [Real.exp_neg_mul_mul_pow_le one_pos T_nonneg, Finset.card_insert_of_notMem notMem]
        norm_num [add_mul, add_assoc]

/-- **Near intertwiners are comparable.** Let `e` and `N` be as in `IsUnipotentExp`. Let `C` be near
`1` and let `Y` have norm at most `ρ`. Suppose that both intertwine `X_j` with the generator `N_j`,
up to errors `2 exp (-|t_j|)` and `ρ exp (-|t_j|)`. Then `e t * Y` is bounded relative to `e t * C`,
by `O(m ρ)`. -/
theorem norm_mul_le_of_nearly_intertwines {C Y : 𝔸} {X : Fin m → 𝔸} {t : Fin m → ℂ} {ρ : ℝ}
    (near : ‖C - 1‖ ≤ 2⁻¹) (Y_le : ‖Y‖ ≤ ρ)
    (hC : ∀ j, ‖N (Pi.single j 1) * C - C * X j‖ ≤ Real.exp (-‖t j‖) * 2)
    (hY : ∀ j, ‖N (Pi.single j 1) * Y - Y * X j‖ ≤ Real.exp (-‖t j‖) * ρ) (P : 𝔸) :
    ‖e t * Y * P‖ ≤ (2 + m * (7 ^ 6 * 10)) * ρ * ‖e t * C * P‖ := by
  -- The quotient `Z = Y C⁻¹` is bounded and nearly commutes with the generators.
  obtain ⟨Z, rfl⟩ : ∃ Z, Z * C = Y :=
    ⟨_, Ring.inverse_mul_cancel_right _ _ (isUnit_of_norm_sub_one_le near)⟩
  have ρ_nonneg : 0 ≤ ρ := (norm_nonneg _).trans Y_le
  have Z_le : ‖Z‖ ≤ 2 * ρ := by grw [norm_le_two_mul_norm_mul near Z, Y_le]
  have commutes (j) : ‖⁅N (Pi.single j 1), Z⁆‖ ≤ Real.exp (-‖t j‖) * (10 * ρ) := by
    have leibniz (A : 𝔸) : ⁅A, Z⁆ * C = A * (Z * C) - Z * C * X j - Z * (A * C - C * X j) := by
      rw [Ring.lie_def]
      noncomm_ring
    grw [norm_le_two_mul_norm_mul near ⁅_, Z⁆, leibniz, norm_sub_le, norm_mul_le Z, hY, hC, Z_le]
    exact le_of_eq (by ring)
  -- So its conjugate by `e t` is bounded.
  calc ‖e t * (Z * C) * P‖ = ‖e t * Z * e (-t) * (e t * C * P)‖ := by
        simp [← mul_assoc, mul_assoc (e t * Z) (e (-t)), ← e.map_add_eq_mul]
    _ ≤ _ := by
        grw [norm_mul_le, norm_conj_le one_le he commutes, Z_le]
        exact le_of_eq (by ring)

/-! ### The normal form (step 1 and the conclusion) -/

open Complex ComplexOrder in
/-- **Solutions near a unipotent orbit are controlled.** Let `G x = e (t x) * C (q x)`, for `x` in
the parameter space `E`, be an element of the algebra `𝔸` like a period matrix near a cusp.
* The standing `e` and `N` give the unipotent factor `e(t) = exp (∑ t_j N_j)`, with
  `N_j = N (Pi.single j 1)` (standing hypothesis `he`). The depths `t_j` are real and `≥ 0`.
* The factor `C` is holomorphic and within `1 / 64` of `1` on the ball of radius `5 / 8`, and its
  argument `q` has norm at most `1 / 8`.
* The functions `q`, `t`, `exp t_j` and `X_j` are polynomials of degree `σ s` in the Khovanskii
  chain `𝒢` of functions on `E`, which has degree `σ s` and format `σ.dim s`.
* The equation `N_j C = C X_j + exp (-t_j) dC(w_j)` holds (`system`). It is `dG = G Ω` in the
  direction `t_j`, which moves `q` with the velocity `-exp (-t_j) w_j`, for `X_j = Ω(∂ / ∂t_j)`.
  The fixed vectors `w_j` have norm at most `1`.

Then the function `(x, P) ↦ G x * P` on `E × 𝔸` is controlled near `1` in a larger chain `ℋ`, of
degree `σ (s + 15)`, a later term of the scale. Here `m + dim V + dim 𝔸 ≤ σ.dim s`, and by `hσ`
products of dimensions cost few steps of the growth scale `σ`. -/
theorem exists_isControlled_mul {C : V → 𝔸} {q : E → V} {t : E → Fin m → ℂ}
    {X : E → Fin m → 𝔸} {w : Fin m → V}
    (hσ : σ.DimAbsorbs (2 ^ ·)) (chain : IsKhovanskiiChain 𝒢 (σ s) (σ.dim s))
    (dim : m + finrank ℂ V + finrank ℂ 𝔸 ≤ σ.dim s)
    (near_one : BoundedHolomorphicOnBall (C · - 1) (5 / 8) 64⁻¹)
    (q_le : ∀ x, ‖q x‖ ≤ 8⁻¹) (nonneg : ∀ x j, 0 ≤ t x j) (w_le : ∀ j, ‖w j‖ ≤ 1)
    (poly_q : IsPoly 𝒢 (σ s) q) (poly_t : IsPoly 𝒢 (σ s) t)
    (poly_exp : ∀ j, IsPoly 𝒢 (σ s) fun x ↦ exp (t x j))
    (poly_X : ∀ j, IsPoly 𝒢 (σ s) (X · j))
    (system : ∀ x j, N (Pi.single j 1) * C (q x) =
      C (q x) * X x j + fderiv ℂ C (q x) (exp (-t x j) • w j)) :
    ∃ ℋ ⊇ 𝒢, IsKhovanskiiChain ℋ (σ (s + 15)) (σ.dim (s + 15)) ∧
      IsControlled (comap (.fst ..) ℋ) (σ (s + 15)) 1 fun z : E × 𝔸 ↦
        e (t z.1) * C (q z.1) * z.2 := by
  -- The system says that a polynomial linear map `J` takes `C` to `h q`, with `h` bounded.
  have := FiniteDimensional.completeSpace ℂ 𝔸
  let h (z) := (C z, fun j ↦ fderiv ℂ C z (w j))
  -- `J Y = (Y, (exp t_j (N_j Y - Y X_j))_j)`.
  let J (x) : 𝔸 →L[ℝ] 𝔸 × (Fin m → 𝔸) := .prod (.id ..) <| .pi fun j ↦ exp (t x j) •
    (.mul ℝ 𝔸 (N (Pi.single j 1)) - (ContinuousLinearMap.mul ℝ 𝔸).flip (X x j))
  have hh : BoundedHolomorphicOnBall h 2⁻¹ 2 :=
    boundedHolomorphicOnBall_prod_fderiv one_le near_one w_le
  have J_eq (x) : J x (C (q x)) = h (q x) :=
    Prod.ext rfl (by simp [J, h, system, smul_smul, ← exp_add])
  have hJ : IsPoly 𝒢 (σ s + σ s) J := isPolyIn_clm_iff.2 fun Y ↦
    have defect (j) : IsPoly 𝒢 (σ s) fun x ↦ N (Pi.single j 1) * Y - Y * X x j :=
      (IsPolyIn.const _).sub ((poly_X j).map (.mulLeft ℝ Y))
    (IsPolyIn.const Y).prodMk <| isPolyIn_pi_iff.2 fun j ↦ (poly_exp j).smul (defect j)
  -- The norm of `J Y` measures how far `Y` is from intertwining, so it bounds `e(t) Y` relative
  -- to `G`. Here `|exp t_j| = exp |t_j|`, as `t_j ≥ 0`.
  have J_le (x Y j) : ‖N (Pi.single j 1) * Y - Y * X x j‖ ≤ Real.exp (-‖t x j‖) * ‖J x Y‖ := by
    grw [← norm_snd_le (J x Y), ← norm_le_pi_norm (J x Y).2 j]
    simp [J, norm_smul, norm_exp, re_eq_norm.2 (nonneg x j), ← mul_assoc, ← Real.exp_add]
  have relative (x Y P) :
      ‖e (t x) * Y * P‖ ≤ (2 + m * (7 ^ 6 * 10)) * ‖J x Y‖ * ‖e (t x) * C (q x) * P‖ := by
    have mem {r : ℝ} (lt : 8⁻¹ < r) : q x ∈ ball 0 r := mem_ball_zero_iff.2 ((q_le x).trans_lt lt)
    have near : ‖C (q x) - 1‖ ≤ 2⁻¹ := (near_one.2 _ (mem (by norm_num))).trans (by norm_num)
    have bounded : ‖J x (C (q x))‖ ≤ 2 := J_eq x ▸ hh.2 _ (mem (by norm_num))
    have intertwines (j) :
        ‖N (Pi.single j 1) * C (q x) - C (q x) * X x j‖ ≤ Real.exp (-‖t x j‖) * 2 := by
      grw [J_le, bounded]
    have Y_le : ‖Y‖ ≤ ‖J x Y‖ := norm_fst_le (J x Y)
    exact norm_mul_le_of_nearly_intertwines one_le he near Y_le intertwines (J_le x Y) P
  -- Let `Λ` be the left inverse of `J` given by least squares. Then `L = e(t) Λ P` is polynomial,
  -- takes `h q` to `G P`, and is bounded relative to `G P`.
  set n := finrank ℝ (𝔸 × (Fin m → 𝔸))
  have dim_le : finrank ℝ V + n + finrank ℝ 𝔸 ≤ σ.dim (s + 7) := by
    have n_eq : n = 2 * finrank ℂ 𝔸 + m * (2 * finrank ℂ 𝔸) := by
      simp [n, finrank_real_of_complex, finrank_pi_fintype]
    rw [n_eq, finrank_real_of_complex, finrank_real_of_complex]
    small
  have injective (x) : Function.Injective (J x) := fun _ _ eq ↦ congr($eq.1)
  obtain ⟨ℋ, subset, larger, Λ, hΛ : ∀ v, IsPoly ℋ (1 + (σ s + σ s)) (Λ · v),
      left : ∀ x Y, Λ x (J x Y) = Y, projection_le : ∀ x v, ‖J x (Λ x v)‖ ≤ n ^ 2 * ‖v‖⟩ :=
    chain.exists_isPoly_leftInverse hJ injective
  let L (z : E × 𝔸) := MulOpposite.op z.2 • e (t z.1) • Λ z.1
  have unipotent : IsPoly 𝒢 (2 * σ s) fun x ↦ e (t x) := by
    have log : IsPoly 𝒢 (σ s) fun x ↦ N (t x) := poly_t.map (N.toLinearMap.restrictScalars ℝ)
    -- The series `e τ = 1 + N τ + (N τ) ^ 2 / 2` is finite.
    have square : IsPoly 𝒢 (2 * σ s) fun x ↦ (2⁻¹ : ℂ) • N (t x) ^ 2 :=
      ((IsPolyIn.const (d := 0) _).smul (log.pow 2)).mono (by omega)
    simpa only [he.eq] using! ((IsPolyIn.const 1).add (log.mono (by omega))).add square
  have hL : IsPoly (comap (.fst ..) ℋ) (σ (s + 10)) L := isPolyIn_clm_iff.2 fun v ↦
    have left : IsPoly ℋ (2 * σ s + (1 + (σ s + σ s))) fun x ↦ e (t x) * Λ x v :=
      (unipotent.of_subset subset).mul (hΛ v)
    ((left.comap (.fst ℝ E 𝔸)).mul (isPoly_linear .id).snd).mono (by small)
  have L_eq (z) : L z (h (q z.1)) = e (t z.1) * C (q z.1) * z.2 := by simp [L, ← J_eq, left]
  have L_le (z) : ‖L z‖ ≤ σ (s + 10) * ‖L z (h (q z.1))‖ := by
    have const : (2 + m * (7 ^ 6 * 10)) * n ^ 2 ≤ (σ (s + 10) : ℝ) := by small
    refine (L z).opNorm_le_bound (by positivity) fun v ↦ ?_
    calc ‖e (t z.1) * Λ z.1 v * z.2‖
      _ ≤ (2 + m * (7 ^ 6 * 10)) * (n ^ 2 * ‖v‖) * ‖e (t z.1) * C (q z.1) * z.2‖ := by
        grw [relative, projection_le]
      _ ≤ σ (s + 10) * ‖L z (h (q z.1))‖ * ‖v‖ := by
        grw [← mul_assoc _ _ ‖v‖, const, L_eq, mul_right_comm]
  -- So the criterion applies. Here and above, `small` raises a degree or a format, a polynomial in
  -- earlier terms of the scale, to a later term.
  refine ⟨ℋ, subset, larger.mono (by small) (by small), ?_⟩
  replace poly_q : IsPoly (comap (.fst ..) ℋ) (σ (s + 10)) fun z : E × 𝔸 ↦ q z.1 :=
    ((poly_q.of_subset subset).comap _).mono (by small)
  have controlled : IsControlled (comap (.fst ..) ℋ) (16 * σ (s + 10) + 2) 1 fun z ↦
      L z (h (q z.1)) :=
    isControlled_of_norm_le one_le (by small) hh (fun _ ↦ q_le _) poly_q hL L_le
  simpa only [L_eq] using controlled.mono (by small)

end Khovanskii
