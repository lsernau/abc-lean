import Lib.Complex.Holomorphic.VanishingOrder
import Lib.Complex.RiemannDomain.Holomorphic
import Lib.Derivation.Taylor
import Lib.PowerSeries.Jets

/-!
# The number of linear conditions for vanishing to a given order

This file counts the linear conditions that make an analytic function of `d` complex variables
vanish to order `t` at a point `p`, which means that it is `O(‖z - p‖ ^ t)` (`VanishesToOrder`).

Such a function differs from its Taylor polynomial of degree less than `t` by one that vanishes to
order `t`, and there are `m = (t + d - 1).choose d ≤ t ^ d` monomials of degree less than `t`. Hence
a space of analytic functions in which only `0` vanishes to order `t` at `n` given points has
dimension at most `n * m` (`rank_map_le_mul_choose_of_vanishesToOrder`). This is used to bound the
dimensions of spaces of automorphic forms.

If tuples of functions `z` and `z'` are proportional, `z_i` converges and `z'_i` has a nonzero
limit, then `Q (z) = O(Q (z'))` for each form `Q` (`IsHomogeneous.isBigO_eval`).
-/

open Asymptotics MvPolynomial

variable {ι : Type} [Fintype ι] {t : ℕ}

/-- A bound for a form on proportional tuples of functions. Along a filter let `z` and `z'` be
proportional, in the sense that `z'_i z = z_i z'`, and let `z_i` and `z'_i` converge, the latter to
a nonzero limit. Then `Q (z) = O(Q (z'))` for each homogeneous polynomial `Q`. -/
theorem MvPolynomial.IsHomogeneous.isBigO_eval {α κ : Type*} {l : Filter α} {z z' : α → κ → ℂ}
    {Q k i a b} (hQ : IsHomogeneous Q k) (hz : l.Tendsto (z · i) (nhds a))
    (hz' : l.Tendsto (z' · i) (nhds b)) (ne : b ≠ 0)
    (same : ∀ᶠ x in l, z' x i • z x = z x i • z' x) :
    (fun x ↦ eval (z x) Q) =O[l] fun x ↦ eval (z' x) Q := by
  have factor : (fun x ↦ eval (z x) Q) =ᶠ[l] fun x ↦ (z x i / z' x i) ^ k * eval (z' x) Q := by
    filter_upwards [hz'.eventually_ne ne, same] with x ne same
    rw [← hQ.eval_smul, div_eq_inv_mul, mul_smul, ← same, inv_smul_smul₀ ne]
  simpa using factor.trans_isBigO ((((hz.div hz' ne).pow k).isBigO_one ℂ).mul (isBigO_refl ..))

variable {V W σ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Fintype σ]
  {N : Submodule ℂ V} {π : V →ₗ[ℂ] W} (g : ι → V →ₗ[ℂ] (σ → ℂ) → ℂ) {p : ι → σ → ℂ}
  (analytic : ∀ i, ∀ v ∈ N, AnalyticAt ℂ (g i v) (p i))
  (eq_zero : ∀ v ∈ N, (∀ i, VanishesToOrder (g i v) (p i) t) → π v = 0)
include analytic eq_zero

/-- Let `g i v` be finitely many functions on `ℂ^σ` that depend linearly on `v`. For `v` in the
subspace `N` let `g i v` be analytic at the point `p i`. Suppose that the linear map `π` vanishes at
every `v ∈ N` for which each `g i v` has order at least `t` at `p i`. Then the dimension of `π N` is
at most `#ι` times the number of monomials of degree less than `t`. -/
theorem rank_map_le_mul_choose_of_vanishesToOrder :
    Module.rank ℂ (N.map π) ≤
      (Fintype.card ι * (t + Fintype.card σ - 1).choose (Fintype.card σ) : ℕ) := by
  obtain _ | t := t
  · have zero : N.map π = ⊥ := LinearMap.le_ker_iff_map.1 fun v hv ↦
      eq_zero v hv fun i ↦ (analytic i v hv).vanishesToOrder_zero
    simp [Submodule.rank_eq_zero.2 zero]
  -- Let `J v` be the jet of the `g i v`: their class modulo the space `O` of tuples of functions of
  -- order more than `t`. It determines `π v`, and is the jet of polynomials of degree at most `t`.
  let O : Submodule ℂ (ι → (σ → ℂ) → ℂ) :=
    { carrier := {f | ∀ i, VanishesToOrder (f i) (p i) (t + 1)}
      add_mem' hf hg i := (hf i).add (hg i)
      zero_mem' _ := isBigO_zero ..
      smul_mem' c _ h i := (h i).const_smul_left c }
  let J := O.mkQ ∘ₗ LinearMap.pi g
  let P := O.mkQ ∘ₗ ((evalₗ ℂ σ).domRestrict (restrictTotalDegree σ ℂ t)).compLeft ι
  have taylor : N.map J ≤ P.range := by
    rintro _ ⟨v, hv, rfl⟩
    choose Q degree order using fun i ↦ (analytic i v hv).exists_vanishesToOrder_sub_eval t
    exact ⟨fun i ↦ ⟨Q i, (mem_restrictTotalDegree ..).2 (degree i)⟩,
      ((Submodule.Quotient.eq O).2 order).symm⟩
  calc Module.rank ℂ (N.map π) ≤ Module.rank ℂ (N.map J) := Submodule.rank_map_le_of_ker
        fun v hv zero ↦ eq_zero v hv ((Submodule.Quotient.mk_eq_zero O).1 zero)
    _ ≤ Module.rank ℂ (ι → restrictTotalDegree σ ℂ t) :=
        (Submodule.rank_mono taylor).trans (rank_range_le P)
    _ = _ := by
        simp [← Module.finrank_eq_rank, Module.finrank_pi_fintype, finrank_restrictTotalDegree]

/-- Under the same hypotheses the dimension of `π N` is at most `#ι * t ^ #σ`. -/
theorem rank_map_le_of_vanishesToOrder :
    Module.rank ℂ (N.map π) ≤ (Fintype.card ι * t ^ Fintype.card σ : ℕ) := by
  grw [rank_map_le_mul_choose_of_vanishesToOrder g analytic eq_zero,
    Nat.choose_eq_asc_factorial_div_factorial',
    Nat.div_le_of_le_mul (Nat.ascFactorial_le_factorial_mul_pow ..)]
