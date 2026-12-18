import Lib.Analysis.TensorPowerTrick
import Lib.Complex.ChartedSet
import Lib.Complex.Holomorphic.ExponentialType
import Lib.Complex.Holomorphic.VanishingConditions
import Lib.Projective.Cone.Proportional
import Lib.WittJet.Weight

/-!
# Siegel's bound for the dimension of spaces of sections

This file carries out Siegel's argument that automorphic forms of weight `k` span `O((k + 1) ^ d)`
dimensions, in an abstract setting. Let `S` be a complex manifold with one global chart of
dimension `d` (`Chart`) and the coordinate `c x` centred at each point `x`, and let `μ > 0` be a
metric on its trivial line bundle:
the *norm in degree* `k` of a function `f` is `|f| μ ^ k`. The bound holds for a space of
holomorphic functions of bounded norm whose zeros are invariant under a set of symmetries of `S`
such as an arithmetic group (`IsNet.rank_map_le`). It needs a *net*, a finite set such that zeros
of order `b (k + 1)` at its translates force `f = 0` (`IsNet`).

Nets are found as follows. By a maximum principle, a bound for the norm of `f` on a compact part of
the quotient holds on a larger part, up to a factor exponential in `k`. A disc in the larger part
joins each point of the first to a translate of the net. By Schwarz's lemma, zeros of an order
linear in `k` there outweigh the factor (`IsHolomorphicMap.norm_le_of_vanishesToOrder`). So every
bound can be halved, and `f = 0` (`Real.le_of_forall_le_half`). This is applied to weakly special
subdomains of hermitian and mixed domains (`Lib.Automorphic.Degree.Dimension`,
`Lib.MixedDomain.Model.Degree`).
-/

open Asymptotics Complex Metric MvPolynomial NNReal Set SeveralVariables Topology

noncomputable section

/-- **Two hyperbolic balls.** In the unit disc the ball of hyperbolic radius `log κ` about `0` has
the Euclidean radius `(κ - 1) / (κ + 1)`. The ball for `2 κ`, shrunk by some factor `r ≥ 1 / 2`,
still contains the one for `κ`, and `r ^ b ≤ 1 / 2` for a given `b ≥ 2 κ`. This is the gain in
Schwarz's lemma. -/
theorem Complex.exists_ratio_radii_pow_le_half {κ b : ℕ} (pos : 0 < κ) (le : 2 * κ ≤ b) :
    ∃ r : ℝ, 2⁻¹ ≤ r ∧ (κ - 1 : ℝ) / (κ + 1) ≤ r * ((2 * κ - 1) / (2 * κ + 1)) ∧
      ‖(r : ℂ)‖ ^ b ≤ 2⁻¹ := by
  have one_le : (1 : ℝ) ≤ κ := mod_cast pos
  replace le : (2 * κ : ℝ) ≤ b := mod_cast le
  have b_pos : (0 : ℝ) < b := by linarith
  refine ⟨(1 + 1 / b)⁻¹, ?_, ?_, ?_⟩
  · simp [field]
    linarith
  · -- With denominators cleared this is `2 κ ^ 2 - κ - 1 ≤ 2 κ b`, which follows from `2 κ ≤ b`.
    simp [field]
    nlinarith
  -- Bernoulli's inequality gives `2 ≤ (1 + 1 / b) ^ b`.
  rw [Complex.norm_of_nonneg (by positivity), inv_pow]
  gcongr
  calc (2 : ℝ) = 1 + b * (1 / b) := by field
    _ ≤ _ := one_add_mul_le_pow (by linarith [one_div_pos.2 b_pos]) b

section Graded

variable {A κ M : Type*} [AddCommMonoid M] {𝒜 : M → Submodule ℂ (A → ℂ)} [SetLike.GradedMonoid 𝒜]
  {θ : A → κ → ℂ} {j : ℕ} {k : M} {P : MvPolynomial κ ℂ}

/-- In a graded algebra of functions let `θ_i` have degree `d_i k`. If `P` is homogeneous of degree
`j` for the weights `d_i`, then `P(θ)` has degree `j k`. -/
theorem MvPolynomial.IsWeightedHomogeneous.eval_mem_graded {d : κ → ℕ}
    (hP : P.IsWeightedHomogeneous d j) (hθ : ∀ i, (θ · i) ∈ 𝒜 (d i • k)) :
    (fun y => eval (θ y) P) ∈ 𝒜 (j • k) := by
  have weighted : P.IsWeightedHomogeneous (d · • k) (j • k) := fun m hm => by
    simp [← hP hm, Finsupp.weight_apply, Finsupp.sum, Finset.sum_smul, mul_smul]
  have eq : MvPolynomial.aeval (fun i => (θ · i)) P = fun y => eval (θ y) P :=
    _root_.funext fun y => comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ => ℂ) y) P
  exact eq ▸ weighted.aeval_mem 𝒜 hθ

/-- A homogeneous polynomial of degree `j` in elements of degree `k` has degree `j k`. -/
theorem MvPolynomial.IsHomogeneous.eval_mem_graded (hP : P.IsHomogeneous j)
    (hθ : ∀ i, (θ · i) ∈ 𝒜 k) : (fun y => eval (θ y) P) ∈ 𝒜 (j • k) :=
  IsWeightedHomogeneous.eval_mem_graded hP (by simpa)

end Graded

namespace ChartedSet

variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℂ V] (S : Set P) (c : P → P → V) (μ : P → ℝ≥0)

/-- The space of holomorphic functions `f` on `S` whose norm in degree `k`, the function
`|f| μ ^ k`, is bounded on `S`. They are the bounded sections of the `k`-th power of the trivial
line bundle with the metric `μ`. -/
def bounded (k : ℕ) : Submodule ℂ (P → ℂ) where
  carrier := {f | IsHolomorphic S c f ∧ ∃ C : ℝ, ∀ x ∈ S, ‖f x‖ * μ x ^ k ≤ C}
  add_mem' := by
    rintro f g ⟨hf, C, f_le⟩ ⟨hg, C', g_le⟩
    refine ⟨hf.add hg, C + C', fun x hx => ?_⟩
    grw [Pi.add_apply, norm_add_le, add_mul, f_le x hx, g_le x hx]
  zero_mem' := ⟨isHolomorphic_const 0, 0, by simp⟩
  smul_mem' := by
    rintro t f ⟨hf, C, f_le⟩
    refine ⟨(isHolomorphic_const t).mul hf, ‖t‖ * C, fun x hx => ?_⟩
    grw [Pi.smul_apply, norm_smul, mul_assoc, f_le x hx]

instance : SetLike.GradedMonoid (bounded S c μ) where
  one_mem := ⟨isHolomorphic_const 1, 1, by simp⟩
  mul_mem := by
    rintro a b f g ⟨hf, C, f_le⟩ ⟨hg, C', g_le⟩
    refine ⟨hf.mul hg, |C| * C', fun x hx => ?_⟩
    grw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm, f_le x hx, le_abs_self C, g_le x hx]

/-- The finite set `T` is a *net* of `S` modulo a set `G` of symmetries, with the exponent `b`: a
function of bounded norm in degree `k` vanishes if it has zeros of order `b (k + 1)` at the points
that members of `G` move into `T`. The model is an `ε`-net of the compact part of an arithmetic
quotient, with `G` the arithmetic group. -/
structure IsNet {Γ : Type} [SMul Γ P] (G : Set Γ) (T : Finset P) (b : ℕ) : Prop where
  /-- The members of `G` are real differentiable on the ambient space. -/
  differentiable : ∀ g ∈ G, Differentiable ℝ (g • · : P → P)
  /-- The members of `G` map `S` to itself. -/
  mapsTo : ∀ g ∈ G, MapsTo (g • ·) S S
  /-- The net lies in `S`. -/
  mem : ∀ q ∈ T, q ∈ S
  /-- Zeros of high order at the translates of `T` force a function to vanish. -/
  eqOn_zero : ∀ ⦃k f⦄, f ∈ bounded S c μ k →
    (∀ g ∈ G, ∀ y ∈ S, g • y ∈ T → VanishesToOrder f y (b * (k + 1)) (𝓝[S] y)) → EqOn f 0 S

variable {S c μ} {f : P → ℂ} {b k q : ℕ}

/-- **Schwarz's lemma.** Let `β` be a holomorphic unit disc in `S` along which the metric is the
modulus of a holomorphic function `u` up to the factor `2 ^ e`, and let `|a| ^ b ≤ 1 / 2`. Let the
norm in degree `k` of the holomorphic function `f` be at most `B` along `β`. If `f` vanishes at
`β 0` to order `t ≥ b (e k + l)`, then its norm at `β a` is at most `B / 2 ^ l`. -/
theorem IsHolomorphicMap.norm_le_of_vanishesToOrder {β u : ℂ → _} {B : ℝ} {a : ℂ} {e l t : ℕ}
    (hβ : IsHolomorphicMap S c β (ball 0 1)) (hu : AnalyticOnNhd ℂ u (ball 0 1))
    (frame : ∀ ζ ∈ ball (0 : ℂ) 1, ‖(u ζ : ℂ)‖ ∈ Icc (μ (β ζ) : ℝ) (2 ^ e * μ (β ζ)))
    (radius : ‖a‖ ^ b ≤ 2⁻¹) (hf : IsHolomorphic S c f)
    (bound : ∀ ζ ∈ ball (0 : ℂ) 1, ‖f (β ζ)‖ * μ (β ζ) ^ k ≤ B)
    (le : b * (e * k + l) ≤ t) (order : VanishesToOrder f (β 0) t (𝓝[S] β 0)) :
    ‖f (β a)‖ * μ (β a) ^ k ≤ B / 2 ^ l := by
  -- Apply the lemma on the disc to `F = (f ∘ β) u ^ k`, which is at most `M`.
  let M := 2 ^ (e * k) * B
  let F (ζ) := f (β ζ) * u ζ ^ k
  have centre : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have vanishes : VanishesToOrder F 0 t := by
    simpa only [mul_one] using! (hβ.vanishesToOrder_comp centre order).mul
      (((hu 0 centre).pow k).continuousAt.isBigO_one ℝ)
  have F_le (ζ) (hζ : ζ ∈ ball 0 1) : ‖F ζ‖ ≤ M := by
    grw [norm_mul, norm_pow, (frame ζ hζ).2, mul_pow, mul_left_comm, bound ζ hζ, ← pow_mul]
  have nonneg : 0 ≤ M := (norm_nonneg _).trans (F_le 0 centre)
  have lt : ‖a‖ < 1 := lt_of_pow_lt_pow_left₀ b zero_le_one (radius.trans_lt (by norm_num))
  calc _ ≤ ‖F a‖ := by grw [norm_mul, norm_pow, ← (frame a (by simpa)).1]
    _ ≤ M * (‖a - 0‖ / 1) ^ t := vanishes.norm_le
        ((hf.analyticOnNhd_comp hβ).mul (hu.pow k)).differentiableOn F_le (by simpa)
    _ ≤ M * 2⁻¹ ^ (e * k + l) := by
        grw [sub_zero, div_one, pow_le_pow_of_le_one (norm_nonneg a) lt.le le, pow_mul, radius]
    _ = B / 2 ^ l := by simp [M, pow_add, field]

namespace IsNet

variable {Γ : Type} [SMul Γ P] {G : Set Γ} {T : Finset P} {d : ℕ} (hT : IsNet S c μ G T b)
  (χ : Chart S c d)
include hT χ

/-- **Siegel's count.** Let `S` have a chart of dimension `d` and a net `T` modulo `G` with the
exponent `b`. Let the functions of a space `N` be holomorphic of bounded norm in degree `k`, and
let their zeros be invariant under `G`, in the sense that `f = O(f ∘ g)` near each point of `S` for
`g ∈ G`. Then they span at most `|T| (b (k + 1)) ^ d` dimensions on `S`. -/
theorem rank_map_le {N : Submodule ℂ (P → ℂ)} (growth : N ≤ bounded S c μ k)
    (keeps : ∀ f ∈ N, ∀ g ∈ G, ∀ x ∈ S, f =O[𝓝[S] x] (f ∘ (g • ·))) :
    Module.rank ℂ (N.map (.funLeft ℂ ℂ ((↑) : S → P))) ≤ (T.card * (b * (k + 1)) ^ d : ℕ) := by
  -- The Taylor coefficients of order less than `t` at the points of `T` determine the function.
  let t := b * (k + 1)
  have determines (f) (hf : f ∈ N)
      (zeros : ∀ p : T, VanishesToOrder (f ∘ χ.point) (χ.coord p) t) : EqOn f 0 S := by
    refine hT.eqOn_zero (growth hf) fun g hg y hy mem => ?_
    -- The zero at `g y ∈ T` gives a zero of the same order at `y`.
    have at_net : VanishesToOrder f (g • y) t (𝓝[S] (g • y)) :=
      χ.vanishesToOrder_of_comp_point (hT.mem _ mem) (zeros ⟨_, mem⟩)
    have smooth : DifferentiableWithinAt ℝ (g • ·) S y :=
      (hT.differentiable g hg).differentiableOn y hy
    exact (keeps f hf g hg y hy).trans <| at_net.comp
      (smooth.continuousWithinAt.tendsto_nhdsWithin (hT.mapsTo g hg)) smooth.isBigO_sub
  refine (rank_map_le_of_vanishesToOrder (fun _ : T => .funLeft ℂ ℂ χ.point)
    (fun p f hf => χ.isHolomorphic_iff.1 (growth hf).1 _ (χ.coord_mem (hT.mem _ p.2)))
    fun f hf zeros => funext fun x => determines f hf zeros x.2).trans_eq ?_
  simp [t]

/-- **A bound for the Hilbert function.** Let `S` have a chart of dimension `d` and a net `T` modulo
`G` with the exponent `b` (`IsNet`: a function of degree `k` is determined by its jets of order
`b (k + 1)` at the translates of `T`). Let the `z i` be holomorphic without common zero on `S`, with
`|z i| μ ^ q` bounded, and let the map to projective space that they define be invariant under `G`.
Then the forms of degree `k` in `z` span at most `|T| (b (q + 1)) ^ d (k + 1) ^ d` dimensions on
`S`. -/
theorem rank_map_homogeneousSubmodule_le {ι : Type} {z : P → ι → ℂ}
    (growth : ∀ i, (z · i) ∈ bounded S c μ q) (ne : ∀ x ∈ S, z x ≠ 0)
    (same : ∀ g ∈ G, ∀ x ∈ S, Proportional (z x) (z (g • x))) (k : ℕ) :
    Module.rank ℂ ((homogeneousSubmodule ι ℂ k).map (.pi fun x : S => (aeval (z x)).toLinearMap)) ≤
      (T.card * (b * (q + 1)) ^ d * (k + 1) ^ d : ℕ) := by
  -- As `z ∘ g` is a continuous nonzero multiple of `z`, the maps `g` keep the zeros of each `Q(z)`.
  have continuous (i) : ContinuousOn (z · i) S := (χ.analyticOn (growth i).1).continuousOn
  let L : MvPolynomial ι ℂ →ₗ[ℂ] P → ℂ := .pi fun x => (aeval (z x)).toLinearMap
  have keeps (Q) (hQ : IsHomogeneous Q k) (g) (hg : g ∈ G) (x) (hx : x ∈ S) :
      L Q =O[𝓝[S] x] (L Q ∘ (g • ·)) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne _ (hT.mapsTo g hg hx))
    have moved : ContinuousOn (fun y => z (g • y) i) S :=
      (continuous i).comp (hT.differentiable g hg).continuous.continuousOn (hT.mapsTo g hg)
    refine hQ.isBigO_eval (continuous i x hx) (moved x hx) hi
      (eventually_nhdsWithin_of_forall fun y hy => ?_)
    obtain ⟨t, -, eq⟩ := same g hg y hy
    simp [eq, smul_smul, mul_comm]
  have count := hT.rank_map_le χ (N := (homogeneousSubmodule ι ℂ k).map L)
    (Submodule.map_le_iff_le_comap.2 fun Q (hQ : IsHomogeneous Q k) => hQ.eval_mem_graded growth)
    (forall_mem_image.2 keeps)
  -- The degree is `k q`, and `k q + 1 ≤ (q + 1) (k + 1)`.
  rw [← Submodule.map_comp] at count
  refine count.trans (Nat.cast_le.2 ?_)
  rw [mul_assoc, ← mul_pow, mul_assoc, smul_eq_mul]
  gcongr
  lia

end IsNet

end ChartedSet
