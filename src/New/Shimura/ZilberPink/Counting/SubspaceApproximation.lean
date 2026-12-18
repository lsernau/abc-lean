import New.Shimura.ZilberPink.Counting.LinearSystem
import New.Shimura.ZilberPink.Counting.FirstCrossing
import Lib.Khovanskii.Curve
import Lib.Khovanskii.BoxPrinciple

/-!
# Approximation by subspaces without reparametrisation

This file is the analytic step of the point count for Zilber–Pink, in place of the smooth
parametrisations of Pila and Wilkie; `Hypersurface` applies it to vectors of monomials. Let `H` and
`F` be vector-valued polynomials in a *Khovanskii chain* `𝒢`, a family of functions with a Bézout
bound like a Pfaffian chain. Take finitely many points of `H = 0` at which `‖F‖ ≤ U`. A *share* of a
finite set is a subset of proportion at least `1 / K` (`IsShare`). Bounds are terms of a growth
scale `σ` (`GrowthScale`): `σ s` bounds degrees, `σ.dim s` dimensions, and `σ (s + c)` may be read
as `(σ s) ^ O(1)`.

Main result (`IsKhovanskiiChain.exists_nearSubspace`): if `H = 0` is a manifold near the points,
with the same `m` linear coordinates at all of them (the points are regular solutions), then on
a share of them the values of `F` lie within `O(1) ^ m 2 ^ (-κ) U`, in the maximum norm, of a linear
subspace of dimension at most `(κ + 1) ^ m` (`NearSubspace`). To lower `m`, free one coordinate,
flow along the resulting curves until a rescaled derivative of `F` or of that coordinate reaches a
level between `U` and `2 U` (`FirstCrossing`), and expand `F` there to order `κ`. A share of the
crossings lie on one hypersurface `h = η`; induct on it.
-/

open Set Function Module Filter MeasureTheory

namespace Khovanskii.IsKhovanskiiChain

variable {E W A μ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [Fintype μ] {σ : GrowthScale}
  {s m κ : ℕ} {U : ℝ} {𝒢 : FunctionFamily E} {P : Finset A} {pt : A → E} {H : E → W} {F : E → μ → ℝ}
  (chain : IsKhovanskiiChain 𝒢 (σ s) s) (dim : finrank ℝ E ≤ σ.dim s) (card : Fintype.card μ ≤ σ s)
  (hH : IsPoly 𝒢 (σ s) H) (hF : IsPoly 𝒢 (σ s) F) (nonempty : P.Nonempty) (hU : 0 < U)
include chain dim card hH hF nonempty hU

section Curves

variable {j : μ} (regular : ∀ a ∈ P, Bijective (fderiv ℝ (fun x => (H x, F x j)) (pt a)))
include regular

/-- **A vector field that moves `F` at about a given speed**, in place of arc length. Let `H` and at
most `σ s` functions `F` be polynomials of degree at most `σ s` in a Khovanskii chain. At the points
`pt a` let the fibres of `H` be curves on which the component `j` of `F` is a coordinate. They have
a bounded tangent field `w`, which may vanish (`IsTangentField`), with `U / 2 ≤ ‖dF w‖ < U` at a
proportion `1 / σ s` of the points. It is a polynomial of degree `σ (s + 40)` in a larger chain. -/
theorem exists_isTangentField_norm_fderiv_mem :
    ∃ 𝒢' ⊇ 𝒢, IsKhovanskiiChain 𝒢' (σ (s + 40)) (s + 40) ∧ ∃ w, IsPoly 𝒢' (σ (s + 40)) w ∧
      IsTangentField H w ∧ (∃ M, ∀ x, ‖w x‖ ≤ M) ∧
      ∃ P', IsShare (σ s) P' P ∧ ∀ a ∈ P', ‖fderiv ℝ F (pt a) (w (pt a))‖ ∈ Ico (U / 2) U := by
  -- The curves have a polynomial tangent field `v`. The velocity `u` of `F` is not zero at the
  -- points, since `F · j` moves. On a share `P'` the same coordinate `u · l` is the largest.
  have dim_eq : finrank ℝ E = finrank ℝ W + 1 := by
    simpa using finrank_eq_of_bijective (regular _ nonempty.choose_spec)
  obtain ⟨v, hv : IsPoly 𝒢 (finrank ℝ E * (σ s + σ s)) v, tangent, transverse⟩ :=
    ((hH.hasPolyDeriv chain.1).hasPolyFibers chain.1).exists_isTangentField dim_eq
  let u (x) := fderiv ℝ F x (v x)
  have moves (a) (ha : a ∈ P) : u (pt a) ≠ 0 := by
    have dF := chain.1.differentiable hF (pt a)
    have completes := regular a ha
    rw [(chain.1.differentiable hH _).fderiv_prodMk (differentiableAt_pi.1 dF j), fderiv_apply dF]
      at completes
    exact mt (congrFun · j) (transverse _ _ completes)
  have : Nonempty μ := ⟨j⟩
  obtain ⟨l, -, P', share, largest⟩ :
      ∃ l ∈ univ, ∃ P', IsShare (σ s) P' P ∧ ∀ a ∈ P', ‖u (pt a) l‖ = ‖u (pt a)‖ :=
    exists_share_common_label_of_cover
      (fun a _ => by simpa using (IsGreatest.pi_norm (u (pt a))).1) nonempty (by simpa)
  -- Let the polynomial `b` exceed `‖v‖ ^ 2`, and let `b ≤ T (u l) ^ 2` on `P'`. Multiply `v` by
  -- `c = U T u l / r`, where `r = b + T (u l) ^ 2`.
  obtain ⟨q, hq, ⟨-, le_q : ∀ x, ‖x‖ ^ 2 ≤ q x⟩, -⟩ :=
    exists_isPoly_two_isCompact_sublevel (E := E) ∅
  let b (x) := 1 + q (v x)
  have b_pos (x) : 0 < b x := add_pos_of_pos_of_nonneg one_pos ((sq_nonneg _).trans (le_q _))
  obtain ⟨T, hT, large⟩ : ∃ T ≥ 1, ∀ a ∈ P', b (pt a) / u (pt a) l ^ 2 ≤ T :=
    ((eventually_ge_atTop 1).and (P'.eventually_all.2 fun a _ => eventually_ge_atTop _)).exists
  let r (x) := b x + T * u x l ^ 2
  have r_pos (x) : 0 < r x := add_pos_of_pos_of_nonneg (b_pos x) (by positivity)
  let c (x) := U * T * (u x l * r⁻¹ x)
  have norm_c (x) : ‖c x‖ = U * T * |u x l| / r x := by
    simp [c, abs_of_pos (r_pos x), abs_of_pos hU, abs_of_pos (one_pos.trans_le hT), field]
  -- The new field is polynomial once `1 / r` is adjoined to the chain.
  have hu : IsPoly 𝒢 (σ (s + 4)) (u · l) :=
    isPolyIn_pi_iff.1 (((hF.fderiv chain.1).clm_apply hv).mono (by small)) l
  have hr : IsPoly 𝒢 (σ (s + 5)) r := ((IsPolyIn.const 1).add
    ((hq.comp_of_empty hv).mono (by small))).add (((hu.pow 2).const_smul T).mono (by small))
  have chain' := chain.adjoin_inverse (φ := r⁻¹) hr
    fun x => mul_inv_cancel₀ (r_pos x).ne'
  have subset : 𝒢 ⊆ _ := subset_adjoin r⁻¹
  have hc : IsPoly _ (σ (s + 4) + 1) c := ((hu.of_subset subset).mul (isPoly_adjoin _)).const_smul _
  refine ⟨_, subset, chain'.mono (by small) (by simp), fun x => c x • v x,
    (hc.smul (hv.of_subset subset)).mono (by small), tangent.smul c, ⟨U * T, fun x => ?_⟩,
    P', share, fun a ha => ?_⟩
  · -- It is bounded, as `|u l| ‖v‖ ≤ ‖v‖ ^ 2 + (u l) ^ 2 ≤ r`.
    have le : |u x l| * ‖v x‖ ≤ r x := by
      unfold r b
      nlinarith [le_q (v x), sq_abs (u x l), sq_nonneg (|u x l| - ‖v x‖)]
    grw [norm_smul, norm_c, div_mul_eq_mul_div, div_le_iff₀ (r_pos x), mul_assoc, le]
  · -- The speed is `U ξ / (b + ξ)` for `ξ = T (u l) ^ 2`, and `0 < b ≤ ξ`.
    have speed : ‖fderiv ℝ F (pt a) (c (pt a) • v (pt a))‖ =
        U * (T * u (pt a) l ^ 2) / r (pt a) := by
      rw [map_smul, norm_smul, norm_c, ← largest a ha, ← sq_abs]
      simp [field]
    have ne : u (pt a) l ≠ 0 := by
      simpa [← norm_eq_zero (a := u _), ← largest a ha] using moves a (share.subset ha)
    have le : b (pt a) ≤ T * u (pt a) l ^ 2 := (div_le_iff₀ (by positivity)).1 (large a ha)
    rw [speed, mem_Ico, le_div_iff₀ (r_pos _), div_lt_iff₀ (r_pos _)]
    unfold r
    constructor <;> nlinarith [b_pos (pt a)]

/-- **Moving points along curves to one hypersurface**; this lowers by one the dimension of the
manifold that holds them. Let `H` and at most `σ s` functions `F` be polynomials of degree at most
`σ s` in a Khovanskii chain, and let `κ ≤ σ s`. At the points `pt a` let the fibres of `H` be
curves on which the component `j` of `F` is a coordinate, and let `‖F‖ ≤ U`. There are polynomials
`h` and `F' · i`, `i ≤ κ`, of degree `σ (s + 49)` in a larger chain (in the proof,
multiples of the derivatives of `F` along the curves). For a proportion `1 / σ (s + 10)` of the
points the fibre crosses a hypersurface `h = η` transversally at a point `z` at which the
`F' z i` have norm at most `2 U`, and `F (pt a)` is a combination of them up to the error
`4 ^ 16 · 2 U / 2 ^ κ` of Taylor's formula (`IsApproxCombination`). -/
theorem exists_hypersurface_isApproxCombination (hκ : κ ≤ σ s)
    (bounded : ∀ a ∈ P, ‖F (pt a)‖ ≤ U) :
    ∃ 𝒢' ⊇ 𝒢, IsKhovanskiiChain 𝒢' (σ (s + 49)) (s + 49) ∧
      ∃ (h : E → ℝ) (η : ℝ) (F' : E → Fin (κ + 1) → μ → ℝ), IsPoly 𝒢' (σ (s + 49)) h ∧
      IsPoly 𝒢' (σ (s + 49)) F' ∧ ∃ P', IsShare (σ (s + 10)) P' P ∧ ∀ a ∈ P',
        ∃ z ∈ regularFiber (fun x => (H x, h x)) (H (pt a), η),
          IsApproxCombination κ (2 * U) (F (pt a)) (F' z) := by
  -- Take the field `v` of the last lemma, with speed in `[U / 2, U)` on the share `P₀`. It is
  -- bounded, so it has integral curves `γ a` for all times, which start at `pt a`.
  obtain ⟨𝒢', subset, chain', v, hv, tangent, ⟨M, bound⟩, P₀, share₀, speed⟩ :=
    chain.exists_isTangentField_norm_fderiv_mem dim card hH hF nonempty hU regular
  choose γ start curve using fun a => (chain'.1.contDiff hv).exists_isIntegralCurve bound (pt a)
  -- The derivatives `D i` of `F` along `v` are polynomials, of small degree for `i ≤ κ + 1`.
  let D (i : ℕ) : E → μ → ℝ := i.rec F fun _ g x => fderiv ℝ g x (v x)
  have hD (i) : IsPoly 𝒢' ((2 * i + 1) * σ (s + 40)) (D i) := by
    induction i with
    | zero => exact (hF.of_subset subset).mono (by small)
    | succ i ih => exact ((ih.fderiv chain'.1).clm_apply hv).mono (by linarith)
  -- Let `F' r i` be `D i` in the time scale `r`. The candidates for the hypersurface are the
  -- coordinates `l` of the `F' r i`, `i ≤ κ + 1`, with a sign `e`.
  let F' (r) (i : ℕ) (x) := timeScale κ r ^ i • D i x
  have hF' (r) {i} (hi : i ≤ κ + 1) : IsPoly 𝒢' (σ (s + 49)) (F' r i) :=
    ((hD i).const_smul _).mono (by grw [hi]; small)
  let h : SignType × _ × Fin (κ + 2) × μ → E → ℝ := fun (e, r, i, l) x => e * F' r i x l
  have hh (k) : IsPoly 𝒢' (σ (s + 49)) (h k) :=
    (isPolyIn_pi_iff.1 (hF' _ (Fin.is_le _)) _).const_smul _
  -- Almost every level of the finitely many `h k` cuts the curves in regular solutions. Take such a
  -- level `η` between `U` and `2 U`.
  have sard : ∀ᵐ η, ∀ a ∈ P₀, ∀ k t, h k (γ a t) = η →
      γ a t ∈ regularFiber (fun x => (H x, h k x)) (H (γ a 0), η) :=
    P₀.eventually_all.2 fun a _ => eventually_all.2 fun k => tangent.ae_forall_mem_regularFiber
      (curve a) (chain.1.differentiable hH) (chain'.1.differentiable (hh k))
  obtain ⟨η, transversal, low : U < η, high : η < 2 * U⟩ :=
    (Measure.dense_of_ae sard).exists_between (lt_two_mul_self hU)
  -- Each curve has a time `t` with a crossing `h k = η` and a Taylor expansion in some scale `r`.
  let Crosses (a k r) :=
    ∃ t, h k (γ a t) = η ∧ IsApproxCombination κ η (F (pt a)) fun i => F' r i (γ a t)
  have crosses (a) (ha : a ∈ P₀) : ∃ k r, Crosses a k r := by
    have value : ‖F (pt a)‖ < η := (bounded a (share₀.subset ha)).trans_lt low
    have moves : ‖D 1 (pt a)‖ ∈ Ioo (η / 4) η :=
      ⟨(speed a ha).1.trans_lt' (by linarith), (speed a ha).2.trans low⟩
    have deriv (i t) : HasDerivAt (fun t => D i (γ a t)) (D (i + 1) (γ a t)) t :=
      (curve a).hasDerivAt_comp (chain'.1.differentiable (hD i)) t
    -- Apply the lemma in one variable to the `D i ∘ γ a`, and write `|ξ|` as `sign ξ * ξ`.
    rw [← start a] at value moves
    obtain ⟨t, ⟨r₀, i, l, level : |F' r₀ i (γ a t) l| = η⟩, r, expansion⟩ :=
      exists_crossing_isApproxCombination (κ := κ) deriv value moves
    exact ⟨(_, r₀, i, l), r, t, (sign_mul_self _).trans level, start a ▸ expansion⟩
  -- There are at most `σ (s + 9)` pairs `(k, r)`, so one serves all points of a share `P'`.
  obtain ⟨⟨k, r⟩, -, P', share, same : ∀ a ∈ P', Crosses a k r⟩ :=
    exists_share_common_label_of_cover (Q := univ) (r := fun a => uncurry (Crosses a))
      (K := σ (s + 9)) (by simpa using crosses) (share₀.nonempty nonempty)
      (by simpa using mod_cast (by small [show Fintype.card SignType ≤ 3 by decide]))
  -- Take the polynomials `h k` and `F' r i`, `i ≤ κ`, and `z = γ a t`.
  refine ⟨𝒢', subset, chain'.mono (by small) (by omega), h k, η, fun x i => F' r i x, hh k,
    isPolyIn_pi_iff.2 fun i => hF' r (by omega), P', (share.trans share₀).mono (by small),
    fun a ha => ?_⟩
  obtain ⟨t, level, expansion⟩ := same a ha
  exact ⟨γ a t, start a ▸ transversal a (share.subset ha) k t level, expansion.mono high.le⟩

end Curves

omit card in
/-- **Approximation by a subspace.** On a manifold of dimension `m`, many values of a bounded map
lie near one small subspace, as if the map were a Taylor polynomial of order `κ`. Let `H` and fewer
than `σ s` functions `F` be polynomials of degree at most `σ s` in a Khovanskii chain of degree
`σ s` and format `s` on a space of dimension at most `σ.dim s`, and let
`κ ≤ σ s`. Let the points `pt a` be regular solutions of `(H, π) = (y, v a)`, so that near them
`H = y` is a manifold with the `m` linear coordinates `π`, and let `‖F (pt a)‖ ≤ U`. On a proportion
`1 / σ (2 s + 100 m)` of the points the values of `F` lie within `(4 ^ 17) ^ m U / 2 ^ κ` of one
linear subspace of dimension at most `(κ + 1) ^ m`. Each dimension costs four times the constant of
Taylor's formula (`IsApproxCombination`). -/
theorem exists_nearSubspace (card : Fintype.card μ + 1 ≤ σ s) (hκ : κ ≤ σ s)
    (π : E →ₗ[ℝ] Fin m → ℝ) {y} {v : A → Fin m → ℝ}
    (regular : ∀ a ∈ P, pt a ∈ regularFiber (fun x => (H x, π x)) (y, v a))
    (bounded : ∀ a ∈ P, ‖F (pt a)‖ ≤ U) : ∃ P', IsShare (σ (2 * s + 100 * m)) P' P ∧
      NearSubspace ((κ + 1) ^ m) ((4 ^ 17) ^ m * (U / 2 ^ κ)) (F ∘ pt) P' := by
  -- Induct on the dimension, for all chains, levels, equations, functions and points.
  induction m generalizing 𝒢 W μ s P pt U with
  | zero =>
    -- The manifold has few points, so a share of the given points is one `x`. Take the line
    -- through `F x`.
    have few : (regularFiber (fun x => (H x, π x)) (y, 0)).encard ≤ σ (s + s) :=
      chain.encard_regularFiber_le le_rfl dim (hH.prodMk ((isPoly_linear π).mono (σ.one_le _))) _
    obtain ⟨x, -, P', share, eq⟩ := exists_share_common_label_of_cover (r := fun a x => pt a = x)
      (fun a ha => ⟨pt a, Subsingleton.elim (v a) 0 ▸ regular a ha, rfl⟩) nonempty few
    refine ⟨P', by simpa [two_mul], ℝ ∙ F x, ?_, fun a ha => ?_⟩
    · simpa using finrank_span_le_card (R := ℝ) {F x}
    · exact ⟨F x, Submodule.mem_span_singleton_self _, by simp [eq a ha, hU.le, div_nonneg]⟩
  | succ m ih =>
    -- Fix `H` and the coordinates `π'`, all but the first; this gives curves. Let `G` consist of
    -- `F` and a small multiple of the first coordinate, so that `G` moves along the curves.
    let π' := LinearMap.funLeft ℝ ℝ Fin.succ ∘ₗ π
    have hπ : IsPoly 𝒢 (σ s) π := (isPoly_linear π).mono (σ.one_le _)
    have hπ' : IsPoly 𝒢 (σ s) π' := hπ.map (.funLeft ℝ ℝ _)
    obtain ⟨t, ht, shrunk⟩ : ∃ t > (0 : ℝ), ∀ a ∈ P, ‖t • π (pt a) 0‖ < U :=
      (P.eventually_all.2 fun a _ =>
        ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)).exists_gt
    let G (x) : Option μ → ℝ := (·.elim (t • π x 0) (F x))
    have hG : IsPoly 𝒢 (σ s) G := isPolyIn_pi_iff.2 <|
      Option.rec ((isPolyIn_pi_iff.1 hπ 0).const_smul t) (isPolyIn_pi_iff.1 hF)
    have G_le (a) (ha : a ∈ P) : ‖G (pt a)‖ ≤ U := (pi_norm_le_iff_of_nonneg hU.le).2 <|
      Option.rec (shrunk a ha).le ((pi_norm_le_iff_of_nonneg hU.le).1 (bounded a ha))
    have curves (a) (ha : a ∈ P) : Bijective (fderiv ℝ (fun x => ((H x, π' x), G x none)) (pt a)) :=
      (bijective_fderiv_comp_iff (.prodCongr (.refl ..) (.smulOfNeZero ℝ _ t ht.ne'))).2
        (regularFiber_tail_head.ge (regular a ha)).2
    -- By the last lemma, a share `P₁` of the curves crosses `h = η` at points `z a` from which
    -- `G (pt a)` is expanded in the `F'`.
    obtain ⟨𝒢', subset, chain', h, η, F', hh, hF', P₁, share₁, step⟩ :=
      chain.exists_hypersurface_isApproxCombination dim (by simpa) (hH.prodMk hπ') hG nonempty hU
        curves hκ G_le
    choose! z crossing expansion using step
    -- The `z a` lie on the manifold `(H, h) = (y, η)`, with the coordinates `π'`.
    have equations : IsPoly 𝒢' (σ (s + 49)) fun x => (H x, h x) :=
      ((hH.of_subset subset).mono (by small)).prodMk hh
    replace crossing (a) (ha : a ∈ P₁) :
        z a ∈ regularFiber (fun x => ((H x, h x), π' x)) ((y, η), π' (pt a)) := by
      have solution : H (pt a) = y := congrArg Prod.fst (regular a (share₁.subset ha)).1
      exact solution ▸ regularFiber_swap.ge (crossing a ha)
    -- By induction, at level `s + 49` and with the bound `2 U`, the lists of all entries of the
    -- `F' (z a)` of a share are within `ε` of a subspace.
    let ε := (4 ^ 17) ^ m * (2 * U / 2 ^ κ)
    have entries_le (a) (ha : a ∈ P₁) : ‖uncurry (F' (z a))‖ ≤ 2 * U :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun (i, l) =>
        (norm_le_pi_norm _ l).trans ((expansion a ha).norm_le i)
    obtain ⟨P', share, near : NearSubspace ((κ + 1) ^ m) ε (fun a => uncurry (F' (z a))) P'⟩ :=
      ih chain' (by small) equations (hF'.map (LinearEquiv.curry ℝ ℝ _ _).symm.toLinearMap)
        (share₁.nonempty nonempty) (by positivity) (card := by small) (hκ := by small)
        π' crossing entries_le
    refine ⟨P', (share.trans share₁).mono ?_, ?_⟩
    · -- The two shares cost `σ (s + 10) σ (2 (s + 49) + 100 m) ≤ σ (2 s + 100 m + 100)`.
      rw [mul_add_one, ← add_assoc]
      small
    -- The `G (pt a)` are near the sum of its `κ + 1` projections. The errors of the coefficients
    -- and of the expansion are both at most `4 ^ 16 ε`.
    have error_le : 4 ^ 16 * (2 * U / 2 ^ κ) ≤ 4 ^ 16 * ε := by
      unfold ε
      grw [← one_le_pow₀ (a := (4 ^ 17 : ℝ)) (by norm_num), one_mul]
    have combined : NearSubspace (Fintype.card (Fin (κ + 1)) * (κ + 1) ^ m)
        (4 ^ 16 * ε + 4 ^ 16 * ε) (G ∘ pt) P' :=
      near.of_norm_sub_sum_le Prod.mk fun a ha =>
        (expansion a (share.subset ha)).exists_coeff.imp fun _ => .imp_right (·.trans error_le)
    -- Keep the components `F`. The dimension is `(κ + 1) ^ (m + 1)`, and the error `2 · 4 ^ 16 ε`.
    refine .comp (y := G ∘ pt) ?_ some
    convert combined using 1
    · simp [pow_succ']
    · ring

end Khovanskii.IsKhovanskiiChain
