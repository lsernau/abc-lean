import Lib.Analysis.TensorPowerTrick
import Lib.Complex.Holomorphic.Montel

/-!
# Cartan's inequality, families of self-maps of a bounded domain, and maps near a quarter turn

A holomorphic map near the identity nearly preserves increments (`ApproximatesLinearOn`). So the
iterates of a map move a point by nearly equal steps while they stay near the identity, and `n` such
iterates force a step of order `1 / n` (`mul_norm_sub_le_of_approximatesLinearOn`). Hence a
holomorphic family `ψ s` of self-maps of a bounded open set that starts at the identity fixes each
point for all `s` near `0` (`eventually_eq_of_mapsTo_isBounded`): by Schwarz's lemma in `s` all
iterates of its members stay near the identity.

The *quarter turn* is the multiplication by `i`. A real differentiable map that intertwines two
holomorphic maps near the quarter turn is complex differentiable at a fixed point of the first
(`DifferentiableAt.complex_of_comp_eq`): the antilinear part `N` of its derivative satisfies
`2 ‖N‖ ≤ ‖N‖`. `Lib.Optimal.FormModel.Rigidity` and `Lib.Hermitian.ArithmeticGroup.NearAction` read
this file.

Reference: H. Cartan, Les fonctions de deux variables complexes et le problème de la représentation
analytique, 1931.
-/

open Filter Metric Set Topology SeveralVariables Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : E} {s : Set E}

/-- **Cartan's inequality**, a name used here for the estimate in H. Cartan's iteration argument.
Let the maps `f j` act at `z` like the iterates of a map that takes `z`
to `z'`. If the first `n` of them preserve increments up to half their size on a set `s` that
contains `z` and `z'`, then `n ‖z' - z‖ ≤ 2 ‖f n z - f 0 z‖`. -/
theorem mul_norm_sub_le_of_approximatesLinearOn {f : ℕ → E → E} {n : ℕ} (hz : z ∈ s) (hz' : z' ∈ s)
    (succ : ∀ j, f (j + 1) z = f j z')
    (near : ∀ j < n, ApproximatesLinearOn (f j) (1 : E →L[ℂ] E) s 2⁻¹) :
    n * ‖z' - z‖ ≤ 2 * ‖f n z - f 0 z‖ := by
  -- Each of the `n` steps from `f 0 z` to `f n z` is near `d`. Add them.
  set d := z' - z
  have step (j) (hj : j ∈ Finset.range n) : ‖f (j + 1) z - f j z - d‖ ≤ 2⁻¹ * ‖d‖ := by
    simpa [succ j] using near j (Finset.mem_range.1 hj) _ hz' _ hz
  have sum : ‖f n z - f 0 z - n • d‖ ≤ n * (2⁻¹ * ‖d‖) := by
    simpa [← Finset.sum_range_sub (f · z)] using norm_sum_le_of_le _ step
  have length : ‖n • d‖ = n * ‖d‖ := by simp [RCLike.norm_nsmul ℂ]
  linarith [norm_le_insert (f n z - f 0 z) (n • d)]

/-- **Rigidity of families**, by H. Cartan's iteration argument. A holomorphic family of self-maps
of a bounded open set that is the identity for `s = 0` fixes each point `v` for all `s` near `0`. -/
theorem eventually_eq_of_mapsTo_isBounded {Ω : Set E} (isOpen : IsOpen Ω)
    (bounded : Bornology.IsBounded Ω) {ψ : ℂ → E → E} {r : ℝ} (pos : 0 < r)
    (hψ : DifferentiableOn ℂ ψ.uncurry (ball 0 r ×ˢ Ω))
    (maps : ∀ s ∈ ball 0 r, MapsTo (ψ s) Ω Ω) (start : ∀ w ∈ Ω, ψ 0 w = w) {v : E} (hv : v ∈ Ω) :
    ∀ᶠ s in 𝓝 0, ψ s v = v := by
  -- The iterates are such families too. By equicontinuity in `s` they are all near the identity.
  have holomorphic (j) : DifferentiableOn ℂ (fun q : ℂ × E ↦ (ψ q.1)^[j] q.2) (ball 0 r ×ˢ Ω) :=
    j.rec differentiableOn_snd fun j ih ↦
      ih.comp (differentiableOn_fst.prodMk hψ) fun q hq ↦ ⟨hq.1, maps _ hq.1 hq.2⟩
  obtain ⟨M, le_M⟩ := bounded.exists_norm_le
  obtain ⟨ρ, hρ, inside⟩ : ∃ ρ > 0, ball v ρ ⊆ Ω := Metric.isOpen_iff.1 isOpen v hv
  filter_upwards [eventually_norm_sub_lt E (ball_mem_nhds 0 pos) M (div_pos hρ four_pos),
    ball_mem_nhds 0 pos] with s close hs
  have moves (j w) (hw : w ∈ ball v ρ) : ‖(ψ s)^[j] w - w‖ < ρ / 4 := by
    have orbit : DifferentiableOn ℂ (fun t ↦ (ψ t)^[j] w) (ball 0 r) :=
      (holomorphic j).comp (f := (·, w)) (by fun_prop) fun _ ht ↦ ⟨ht, inside hw⟩
    have orbit_le (t) (ht : t ∈ ball 0 r) : ‖(ψ t)^[j] w‖ ≤ M :=
      le_M _ (MapsTo.iterate (maps t ht) j (inside hw))
    have orbit_zero : (ψ 0)^[j] w = w := iterate_fixed (start w (inside hw)) j
    simpa [orbit_zero] using close _ orbit orbit_le
  have near (j) : ApproximatesLinearOn (ψ s)^[j] (1 : E →L[ℂ] E) (ball v (ρ / 2)) 2⁻¹ :=
    approximatesLinearOn_ball
      ((holomorphic j).comp (f := (s, ·)) (by fun_prop) fun w hw ↦ ⟨hs, inside hw⟩)
      (fun w hw ↦ (moves j w hw).le) (half_lt_self hρ) (by norm_num [field])
  -- So by Cartan's inequality all multiples of the step from `v` to `ψ s v` are bounded.
  have centre (j) := moves j v (mem_ball_self hρ)
  have cartan (n : ℕ) : n * ‖ψ s v - v‖ ≤ 2 * ‖(ψ s)^[n] v - v‖ :=
    mul_norm_sub_le_of_approximatesLinearOn (f := ((ψ s)^[·])) (mem_ball_self (half_pos hρ))
      (mem_ball_iff_norm.2 ((centre 1).trans (by linarith))) (fun _ ↦ rfl) fun j _ ↦ near j
  have step : ‖ψ s v - v‖ ≤ 0 :=
    le_of_forall_nat_mul_le_add (c := ρ) fun n ↦ by linarith [cartan n, centre n]
  simpa [sub_eq_zero] using step

/-! ### Maps near a quarter turn -/

open Complex

variable {f g φ : E → E}

/-- Let `f` multiply increments on a set `s` by `i`, up to half their size, and fix `z ∈ s`. It
moves each point of `s` by at least half its distance from `z`. -/
theorem ApproximatesLinearOn.le_norm_sub (near : ApproximatesLinearOn f (I • 1 : E →L[ℂ] E) s 2⁻¹)
    (hz : z ∈ s) (hz' : z' ∈ s) (fixes : f z = z) : 2⁻¹ * ‖z' - z‖ ≤ ‖f z' - z'‖ := by
  have turn : ‖f z' - f z - I • (z' - z)‖ ≤ 2⁻¹ * ‖z' - z‖ := near z' hz' z hz
  have long : ‖z' - z‖ ≤ ‖(I - 1) • (z' - z)‖ := by
    grw [norm_smul, ← abs_re_le_norm]
    simp
  have triangle : ‖(I - 1) • (z' - z)‖ ≤ ‖f z' - z'‖ + ‖f z' - f z - I • (z' - z)‖ := by
    convert norm_sub_le _ _ using 2
    rw [fixes]
    module
  linarith

open ContinuousLinearMap in
/-- Let `g` fix `z`, and let the complex derivatives of `g` at `z` and of `φ` at `f z` be within
`1 / 2` of the multiplication by `i`. If `f` is real differentiable at `z` and `f ∘ g = φ ∘ f` near
`z`, then `f` is complex differentiable at `z`. -/
theorem DifferentiableAt.complex_of_comp_eq (real : DifferentiableAt ℝ f z) {A B : E →L[ℂ] E}
    (hg : HasFDerivAt g A z) (hφ : HasFDerivAt φ B (f z)) (hA : ‖A - I • 1‖ ≤ 2⁻¹)
    (hB : ‖B - I • 1‖ ≤ 2⁻¹) (fixes : g z = z) (eq : f ∘ g =ᶠ[𝓝 z] φ ∘ f) :
    DifferentiableAt ℂ f z := by
  -- The derivatives satisfy `L A = B L`, and so does `N = L i - i L`, which is antilinear.
  obtain ⟨L, hL⟩ := real
  have left := (fixes.symm ▸ hL :).comp z (hg.restrictScalars ℝ)
  have right := ((hφ.restrictScalars ℝ).comp z hL).congr_of_eventuallyEq eq
  have chain (v) : L (A v) = B (L v) := congr($(left.unique right) v)
  let N := L ∘L (I • 1) - I • L
  have twice : (2 * I) • N =
      N * (A - I • 1).restrictScalars ℝ - (B - I • 1).restrictScalars ℝ * N := by
    ext
    simp [N, ← chain, smul_smul, smul_sub, mul_assoc]
    module
  -- Both terms on the right are at most `‖N‖ / 2`. So `N = 0`.
  have le : ‖(2 * I) • N‖ ≤ ‖N‖ := by
    grw [twice, norm_sub_le, norm_mul_le, norm_mul_le, norm_restrictScalars, norm_restrictScalars,
      hA, hB]
    linarith
  have linear (v) : L (I • v) = I • L v :=
    sub_eq_zero.1 congr($(show N = 0 by simpa [norm_smul, two_mul ‖N‖] using le) v)
  refine ⟨⟨⟨L.toAddHom, fun a v ↦ ?_⟩, L.continuous⟩, hasFDerivAt_of_restrictScalars ℝ hL rfl⟩
  rw [← re_add_im a]
  simp [add_smul, mul_smul, linear, -re_add_im]
