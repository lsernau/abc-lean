import Lib.Complex.Holomorphic.Bounded
import Lib.Complex.Holomorphic.QParam
import Lib.Complex.RiemannDomain.Holomorphic

/-!
# Periodic functions on a product of half planes

This file writes holomorphic functions of period `2 π i` in the variables `ω_j` as holomorphic
functions of the `exp (-ω_j)`. The function `f (ω, v)` has values in a Banach space and is defined
on a tube, where all `Re ω_j > -H` and `v` lies in the unit ball of a finite-dimensional space. The
map `q_j = exp (-(H + ω_j))` takes each half plane onto the punctured unit disc.

If `f` is `O(exp (A ∑ Re ω_j))` with `A < 1`, then as a function of each `q_j` it has a pole of
order less than one, so it is bounded (`norm_le_of_norm_le_mul_prod_rpow`). By Riemann's extension
theorem it is a holomorphic function of `(q, v)`, also where some `q_j = 0`
(`IsPeriodicOnTube.exists_comp_exp_eq`).
-/

open Complex Filter Metric Set Topology
open scoped Real

noncomputable section

namespace SeveralVariables

variable {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {A C H : ℝ} {f : (ι → ℂ) × W → V}

/-! ### Poles of order less than one -/

section

variable [CompleteSpace V] (lt : A < 1)
include lt

/-- A holomorphic map `g` on the punctured unit disc with `‖g z‖ ≤ C |z| ^ (-A)`, where `A < 1`, has
norm at most `C`. -/
theorem norm_le_of_norm_le_mul_rpow {g : ℂ → V} (hg : DifferentiableOn ℂ g puncturedDisc)
    (growth : ∀ z ∈ puncturedDisc, ‖g z‖ ≤ C * ‖z‖ ^ (-A)) :
    ∀ z ∈ puncturedDisc, ‖g z‖ ≤ C := by
  -- The product `G = z g` tends to zero with `z`, so it is holomorphic on the whole disc.
  intro z ⟨hz, (ne : z ≠ 0)⟩
  let G (w : ℂ) := w • g w
  have pos : 0 < 1 - A := sub_pos.2 lt
  have G_le (w) (hw : w ∈ ball 0 1) : ‖G w - G 0‖ ≤ C * ‖w‖ ^ (1 - A) := by
    obtain rfl | ne := eq_or_ne w 0
    · simp [pos.ne']
    · simpa [G, norm_smul, sub_eq_add_neg, Real.rpow_add, mul_left_comm C, ne]
        using growth w ⟨hw, ne⟩
  have disc : ball (0 : ℂ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
  have continuous : ContinuousAt G 0 := tendsto_sub_nhds_zero_iff.1 <|
    squeeze_zero_norm' (eventually_of_mem disc G_le)
      (Continuous.tendsto' (by fun_prop (disch := simp [lt.le])) _ _ (by simp [pos.ne']))
  have holomorphic : DifferentiableOn ℂ G (ball 0 1) :=
    (differentiableOn_compl_singleton_and_continuousAt_iff disc).1 ⟨by fun_prop, continuous⟩
  -- It is at most `C`, hence at most `C |z|` by Schwarz's lemma.
  have nonneg : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (G_le z hz)) (by positivity)
  have maps : MapsTo G (ball 0 1) (closedBall (G 0) C) := fun w hw ↦ by
    grw [mem_closedBall_iff_norm, G_le w hw, mem_ball_zero_iff.1 hw, Real.one_rpow, mul_one]
  simpa [G, norm_smul, mul_comm C, ne] using dist_le_div_mul_dist_of_mapsTo_ball holomorphic maps hz

/-- A holomorphic map `g` on a product of punctured unit discs with
`‖g q‖ ≤ C ∏ j ∈ S, |q_j| ^ (-A)`, where `A < 1`, has norm at most `C`. -/
theorem norm_le_of_norm_le_mul_prod_rpow {g : (ι → ℂ) → V} {S : Finset ι}
    (hg : DifferentiableOn ℂ g {q | ∀ j, q j ∈ puncturedDisc})
    (growth : ∀ q, (∀ j, q j ∈ puncturedDisc) → ‖g q‖ ≤ C * ∏ j ∈ S, ‖q j‖ ^ (-A)) :
    ∀ q, (∀ j, q j ∈ puncturedDisc) → ‖g q‖ ≤ C := by
  -- Remove the growth in one variable after the other.
  classical
  induction S using Finset.induction with
  | empty => simpa using growth
  | insert j S hj ih => ?_
  refine ih fun q hq ↦ ?_
  -- Let the coordinate `j` run through its disc.
  let line := Function.update q j
  have mem (z) (hz : z ∈ puncturedDisc) (i) : line z i ∈ puncturedDisc := by grind
  have on_line (z) (hz : z ∈ puncturedDisc) :
      ‖g (line z)‖ ≤ (C * ∏ i ∈ S, ‖q i‖ ^ (-A)) * ‖z‖ ^ (-A) := by
    -- The other factors do not depend on `z`.
    simpa [line, Function.apply_update fun _ w ↦ ‖w‖ ^ (-A), hj, Finset.prod_update_of_notMem,
      mul_left_comm, mul_comm] using growth _ (mem z hz)
  have smooth : Differentiable ℂ line := fun z ↦ (hasDerivAt_update q j z).differentiableAt
  simpa [line] using
    norm_le_of_norm_le_mul_rpow lt (hg.comp smooth.differentiableOn mem) on_line _ (hq j)

end

/-! ### Periodic functions -/

variable (ι W H) in
/-- The product of the right half planes `Re ω_j > -H`, indexed by `ι`, and the open unit ball of
the parameter space `W`. -/
def rightTube : Set ((ι → ℂ) × W) := {e | (∀ j, -H < (e.1 j).re) ∧ ‖e.2‖ < 1}

/-- The translate `(ω + 2 π i c, v)` of `e = (ω, v)`, for an integer vector `c`. -/
@[simps]
noncomputable def periodShift (e : (ι → ℂ) × W) (c : ι → ℤ) : (ι → ℂ) × W :=
  (fun j ↦ e.1 j + c j * (2 * π * I), e.2)

omit [Fintype ι] [NormedSpace ℂ W] in
/-- The translates have the same real parts, so they lie in the same tube. -/
theorem periodShift_mem_rightTube {e} (he : e ∈ rightTube ι W H) (c : ι → ℤ) :
    periodShift e c ∈ rightTube ι W H := by simpa [rightTube]

omit [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℂ W] in
/-- Translating by `b` and then by `c` is translating by `b + c`. -/
theorem periodShift_periodShift (e : (ι → ℂ) × W) (b c : ι → ℤ) :
    periodShift (periodShift e b) c = periodShift e (b + c) := by
  simp [periodShift, add_mul, add_assoc]

/-- The function `f (ω, v)` is holomorphic on the tube `Re ω_j > -H`, `‖v‖ < 1`, and has the period
`2 π i p` in each variable `ω_j` there. -/
structure IsPeriodicOnTube (H : ℝ) (p : ℕ) (f : (ι → ℂ) × W → V) : Prop where
  /-- The function is holomorphic at each point of the tube. -/
  differentiableAt : ∀ e ∈ rightTube ι W H, DifferentiableAt ℂ f e
  /-- A translation of `ω` by `2 π i p` times an integer vector does not change the value. -/
  apply_periodShift : ∀ e ∈ rightTube ι W H, ∀ b, f (periodShift e (p • b)) = f e

namespace IsPeriodicOnTube

variable (hf : IsPeriodicOnTube H 1 f)
include hf

omit [Fintype ι] in
/-- The value of a function of period `2 π i` on the tube depends only on the parameter and on the
numbers `exp ω_j`. -/
theorem apply_eq {e} (he : e ∈ rightTube ι W H) {ω : ι → ℂ} (eq : ∀ j, exp (ω j) = exp (e.1 j)) :
    f (ω, e.2) = f e := by
  choose b hb using fun j ↦ exp_eq_exp_iff_exists_int.1 (eq j)
  simpa [periodShift, ← hb] using hf.apply_periodShift e he b

/-- Let `f (ω, v)` be holomorphic of period `2 π i` for `Re ω_j > -H`, `‖v‖ < 1`, with norm at most
`C exp (A ∑ (H + Re ω_j))`, where `A < 1`. Then there is a holomorphic map `F` of norm at most `C`
on the product of the open unit polydisc and the open unit ball of `W`, such that
`f (ω, v) = F (q, v)` with `q_j = exp (-(H + ω_j))` on the tube. -/
theorem exists_comp_exp_eq [CompleteSpace V] [FiniteDimensional ℂ W] (lt : A < 1)
    (growth : ∀ e ∈ rightTube ι W H, ‖f e‖ ≤ C * Real.exp (A * ∑ j, (H + (e.1 j).re))) :
    ∃ F : (ι → ℂ) × W → V, BoundedHolomorphicOnBall F 1 C ∧
      ∀ e ∈ rightTube ι W H, F (fun j ↦ exp (-H - e.1 j), e.2) = f e := by
  -- Off the hypersurface `∏ q_j = 0` put `g = f (-H - log q, v)`.
  let g (x : (ι → ℂ) × W) := f (fun j ↦ -H - log (x.1 j), x.2)
  let U := {x ∈ ball (0 : (ι → ℂ) × W) 1 | ∏ j, x.1 j ≠ 0}
  have isOpen : IsOpen U := isOpen_ball.inter (isOpen_ne_fun (by fun_prop) continuous_const)
  have mem_iff {x} : x ∈ U ↔ (∀ j, x.1 j ∈ puncturedDisc) ∧ ‖x.2‖ < 1 := by
    simp [U, Prod.norm_def, pi_norm_lt_iff, Finset.prod_eq_zero_iff, forall_and, and_right_comm]
  have tube {x} (hx : x ∈ U) : (fun j ↦ -H - log (x.1 j), x.2) ∈ rightTube ι W H :=
    (mem_iff.1 hx).imp_left fun q j ↦ by
      simpa [log_re] using Real.log_neg (norm_pos_iff.2 (q j).2) (by simpa using (q j).1)
  -- It is holomorphic at `c`, since one may use the branches `log c_j + log (q_j / c_j)` instead.
  have holomorphic : DifferentiableOn ℂ g U := fun c hc ↦ by
    have ne {x} (hx : x ∈ U) (j) : x.1 j ≠ 0 := ((mem_iff.1 hx).1 j).2
    let S (x : (ι → ℂ) × W) := (fun j ↦ -H - log (c.1 j) - log (x.1 j / c.1 j), x.2)
    have same (x) (hx : x ∈ U) : g x = f (S x) := .symm <| hf.apply_eq (tube hx) fun j ↦ by
      simp [exp_sub, exp_log, ne hc, ne hx, div_div_div_cancel_right₀]
    have hS : DifferentiableAt ℂ S c := by fun_prop (disch := simp [ne hc])
    have mem : S c ∈ rightTube ι W H := by simpa [S, ne hc] using tube hc
    exact ((hf.differentiableAt _ mem).comp c hS).differentiableWithinAt.congr same (same c hc)
  -- Its poles have orders below one, so it is bounded.
  have bounded (x) (hx : x ∈ U) : ‖g x‖ ≤ C := by
    obtain ⟨hq, hv⟩ := mem_iff.1 hx
    have mem (q) (hq : ∀ j, q j ∈ puncturedDisc) : (q, x.2) ∈ U := mem_iff.2 ⟨hq, hv⟩
    refine norm_le_of_norm_le_mul_prod_rpow lt (holomorphic.comp (f := (·, x.2)) (by fun_prop) mem)
      (S := .univ) (fun q hq ↦ (growth _ (tube (mem q hq))).trans_eq ?_) _ hq
    -- Here `exp (A (H + Re ω_j))` is `|q_j| ^ (-A)`.
    simp [log_re, Real.rpow_def_of_pos (norm_pos_iff.2 (hq _).2), ← Real.exp_sum, Finset.mul_sum,
      sub_eq_add_neg, mul_comm]
  -- By Riemann's theorem it extends to a map `G` on the ball `B`, a Riemann domain `p`.
  let B := ball (0 : (ι → ℂ) × W) 1
  let p : RiemannDomain B _ := isOpen_ball.riemannDomain
  have : PreconnectedSpace B := Subtype.preconnectedSpace isPreconnected_ball
  have product : AnalyticOnNhd ℂ (fun x : (ι → ℂ) × W ↦ ∏ j, x.1 j) B :=
    fun c _ ↦ Differentiable.analyticAt_of_finiteDimensional (by fun_prop) c
  obtain ⟨x, hx, x_ne⟩ : U.Nonempty := ⟨(fun _ ↦ 2⁻¹, 0), mem_iff.2 (by norm_num)⟩
  have off (y : B) (ne : ∏ j, y.1.1 j ≠ 0) : AnalyticAt ℂ ((g ∘ p) ∘ p.sheet y) (p y) :=
    (holomorphic.analyticOnNhd_of_finiteDimensional isOpen y ⟨y.2, ne⟩).congr
      (p.comp_comp_sheet g y).symm
  obtain ⟨G, hG, G_eq : ∀ y : B, ∏ j, y.1.1 j ≠ 0 → G y = g y, G_le : ∀ y, ‖G y‖ ≤ C⟩ :=
    p.exists_holomorphic_extension (isOpen_ball.holomorphic_iff.2 product)
      (Function.ne_iff.2 ⟨⟨x, hx⟩, x_ne⟩) off continuous_const fun y ne ↦ bounded y ⟨y.2, ne⟩
  obtain ⟨F, rfl : F ∘ (↑) = G⟩ := Subtype.val_injective.surjective_comp_right G
  refine ⟨F, ⟨(isOpen_ball.holomorphic_iff.1 hG).differentiableOn, (G_le ⟨·, ·⟩)⟩, fun e he ↦ ?_⟩
  let q (j) := exp (-H - e.1 j)
  have mem : (q, e.2) ∈ U := mem_iff.2 ⟨by simpa [q, norm_exp] using he.1, he.2⟩
  calc F (q, e.2) = g (q, e.2) := G_eq ⟨_, mem.1⟩ mem.2
    _ = f e := hf.apply_eq he (by simp [q, exp_sub, exp_log])

end IsPeriodicOnTube

end SeveralVariables
