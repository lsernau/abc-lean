import Lib.Curve.Residue.Cauchy

/-!
# Bounds for the Kodaira–Spencer pairing at a nonarchimedean place

The canonical class inequality bounds `ω²` by a sum over places, and the term at a place contains
the logarithm of the norm of a Kodaira–Spencer class (`CanonicalClass.LogTangent`). This file bounds
that norm. Let `Ω` be algebraically closed with a nonarchimedean absolute value `v`, `F / Ω` a
function field, `x ∈ F` a cover of the line with `|(deg x)!| = 1`, and `b i` distinct constants that
include its finite branch values. A *log tangent vector* `u` gives each `b i` a velocity `u i`, like
`db/dt`. Its *slopes* are the `(u i - u j) / (b i - b j)`, and its class sends `η (dx)²` to
`⟨u, η⟩ = ∑ u i · Res η dx`, with residues above `b i` (`branchPairing`). Forms have a size
`|η| |dx|²` at each *Gauss point*, an extension of `v` to `F` with transcendental residue field; the
supremum is the *canonical norm*.

If `η (dx)²` is regular of norm at most one, then `|⟨u, η⟩|` is at most the largest slope
(`abs_branchPairing_le_of_slope_le`). If its reductions at the Gauss points have no double pole
and the slopes are integral and depend, modulo the maximal ideal, only on the distance, then
`|⟨u, η⟩| < 1` (`abs_branchPairing_lt`); this gains a uniformiser at a prime
(`NumberField.LocalBound`). Both use *Cauchy's estimate* for the residues above the `b i`
(`Lib.Curve.Residue.Cauchy`).
-/

open IntermediateField Module

namespace Curve

variable {Ω F σ : Type*} [Field Ω] {b : σ → Ω}

variable (b) in
/-- The slopes of a vector `u`: the difference quotients `(u i - u j) / (b i - b j)` at the pairs
`q = (i, j)`. When the numbers `b i` move with the velocities `u i`, they are the logarithmic
derivatives of the `b i - b j`. -/
def slope : (σ → Ω) →ₗ[Ω] σ × σ → Ω where
  toFun u q := (u q.1 - u q.2) / (b q.1 - b q.2)
  map_add' _ _ := funext fun _ ↦ by simp [add_sub_add_comm, add_div]
  map_smul' _ _ := funext fun _ ↦ by simp [← mul_sub, mul_div_assoc]

theorem slope_mul (injective : b.Injective) (u : σ → Ω) (i j : σ) :
    slope b u (i, j) * (b i - b j) = u i - u j :=
  div_mul_cancel_of_imp (by simp +contextual [sub_eq_zero, injective.eq_iff])

namespace IsBranchSet

variable [Field F] [Algebra Ω F] [IsAlgClosed Ω] [IsFunctionField Ω F] {v : AbsoluteValue Ω ℝ}
  {x η : F} [Fintype σ] [Nontrivial σ]
  (hb : IsBranchSet x b) (hv : IsNonarchimedean v) (tame : v (finrank Ω⟮x⟯ F).factorial = 1)
include hb hv tame

local notation "O" => v.valuationSubring hv

/-- **Slopes bound the pairing** `∑ u i * r i`, where `r i` is the residue of `η dx` above the
branch value `b i`. If `η (dx)²` has norm at most one, the pairing is at most each bound for the
slopes `(u i - u j) / (b i - b j)`. -/
theorem abs_branchPairing_le_of_slope_le (hη : η ∈ canonicalBall O x 2) {u : σ → Ω} {C : ℝ}
    (slope_le : ∀ q, v (slope b u q) ≤ C) : v (branchPairing x b u η) ≤ C := by
  -- It suffices to bound the pairing by the largest slope.
  obtain ⟨q, largest⟩ := Finite.exists_max fun q ↦ (O).valuation (slope b u q)
  suffices le : (O).valuation (branchPairing x b u η) ≤ (O).valuation (slope b u q) from
    (v.valuation_le_valuation_iff.1 le).trans (slope_le q)
  -- By Cauchy's estimate it suffices that this slope bounds the jumps `u i - u j` by the distances.
  rw [← residuePairing_repartitionAbove_comp]
  refine hb.valuation_residuePairing_le (by simp) (v.valuation_eq_one_iff.2 tame) hη
    fun i j V ρ near _ ↦ ?_
  show V.norm (algebraMap Ω F (u i) - algebraMap Ω F (u j)) ≤ (O).valuation (slope b u q) * ρ ^ 1
  grw [← map_sub, V.norm_algebraMap, ← slope_mul hb.injective, map_mul, largest, near, pow_one]

/-! ### The strict bound -/

/-- **A strict bound for the pairing** `∑ u i * r i`, where `r i` is the residue of `η dx` above the
branch value `b i`. Let the reductions of the integral form `η (dx)²` have no double pole. Let the
slopes `(u i - u j) / (b i - b j)` be integral, and let those of any two pairs with the same
distance `|b i - b j|` differ by less than one. Then the pairing is less than one in absolute value.
The last hypothesis makes `u` nearly affine on each cluster of the `b i`. It holds for
`u = t db/dt` if `|t| < 1` and the `b i` are power series in `t` over a field on which `v` is
trivial: for `b = (0, t, 2 t + t²)` and `2 ≠ 0` all three slopes are `1` plus a multiple of `t`. -/
theorem abs_branchPairing_lt (hη : η ∈ canonicalBall O x 2) (simple : HasNoPoleOfOrder O x 2 η)
    {u : σ → Ω} (slope_le : ∀ q, v (slope b u q) ≤ 1) (slope_sub_lt : ∀ q q' : σ × σ,
    v (b q.1 - b q.2) = v (b q'.1 - b q'.2) → v (slope b u q - slope b u q') < 1) :
    v (branchPairing x b u η) < 1 := by
  -- For a radius `ρ` let `s ρ` be the slope of a pair at this distance, if there is one. It differs
  -- from each slope by an integer, and is congruent to the slopes of the pairs at the distance `ρ`.
  let dist (q : σ × σ) := (O).valuation (b q.1 - b q.2)
  let s (ρ) := slope b u (dist.invFun ρ)
  have integral (q ρ) : (O).valuation (slope b u q - s ρ) ≤ 1 :=
    ((O).valuation_le_one_iff _).2 (hv.abs_sub_le (slope_le _) (slope_le _))
  have congruent (q) : (O).valuation (slope b u q - s (dist q)) < 1 := by
    have same : dist q = dist (dist.invFun (dist q)) := (Function.invFun_eq ⟨q, rfl⟩).symm
    exact v.valuation_lt_one_iff.2 (slope_sub_lt _ _ (v.valuation_eq_valuation_iff.1 same))
  -- Apply Cauchy's estimate to the affine functions `u i + s ρ (x - b i)` on discs of radius `ρ`.
  rw [← residuePairing_repartitionAbove_comp, ← v.valuation_lt_one_iff (hv := hv)]
  refine hb.valuation_residuePairing_lt_one (by simp) (v.valuation_eq_one_iff.2 tame) hη s
    (fun ρ a θ one pole ↦ ?_) fun i j V ρ pos near _ ↦ ?_
  · -- An integral multiple of `η (dx)²` has no double pole.
    have mem : algebraMap Ω F (s ρ) ∈ a.ring := a.liesOver.algebraMap_mem ⟨_, slope_le _⟩
    rw [Algebra.smul_def, mul_assoc]
    exact a.ring.valuation_mul_lt_one mem (simple a θ one pole)
  -- Two of the affine functions differ by a constant. It is less than the radius: the distance is,
  -- or else the two slopes are congruent.
  calc V.norm (algebraMap Ω F (u i) + s ρ • (x - algebraMap Ω F (b i)) ^ 1 -
        (algebraMap Ω F (u j) + s ρ • (x - algebraMap Ω F (b j)) ^ 1))
      = V.norm (algebraMap Ω F ((slope b u (i, j) - s ρ) * (b i - b j))) := by
        simp only [sub_mul, slope_mul hb.injective, Algebra.smul_def, map_sub, map_mul]
        ring_nf
    _ = (O).valuation (slope b u (i, j) - s ρ) * dist (i, j) := by
        rw [V.norm_algebraMap, map_mul]
    _ < ρ ^ 1 := by
        rw [pow_one]
        obtain near | rfl := near.lt_or_eq
        · grw [integral, one_mul]
          exact near
        · exact mul_lt_of_lt_one_left pos (congruent (i, j))

end Curve.IsBranchSet
