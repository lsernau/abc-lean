import Lib.Automorphic.Cusp.Bound
import Lib.Automorphic.Holomorphic.Ring
import Lib.Combinatorics.MonomialsOfDegree

/-!
# The dimension of spaces of automorphic forms

This file applies Siegel's count (`Lib.Complex.SiegelCount`) to a hermitian symmetric domain `D`,
with the Petersson (invariant) norm. It first gives two criteria for a holomorphic function to
vanish on a small slice (weakly special subdomain); by the second, such a slice has a small net
(`IsSmallSlice.exists_isNet`). On the whole domain the count then shows that the automorphic forms
of weight `k` for an arithmetic group span at most `C (k + 1) ^ D.dim` dimensions
(`finrank_formSpace_le`). So any `D.dim + 2` forms of one weight satisfy a homogeneous relation.

A point is `b`-thick if all nonzero lattice vectors have squared Hodge norm at least `1 / b` there.
For a holomorphic function of polynomial growth, the norm on the thick part of the slice bounds it
at each point, up to a power of the thickness of that point. So by Schwarz's lemma such a function
vanishes if each thick point is close to a zero, or at bounded distance from a zero of high order.
The thick part is compact modulo the stabiliser of the slice, so few such zeros suffice.

Constants are terms of a fast growing sequence `τ` (`GrowthScale`), each at least the square of the
one before. A slice is small (`IsSmallSlice`) if `τ s` bounds the discriminant of the lattice and
the data that define the slice; later terms such as `τ (s + 40)` are far larger.

Reference: Borel, Automorphic forms on reductive groups, 2007, Thm 8.4; cf. Siegel 1955; Andreotti,
Grauert 1961; Borel, Pseudo-concavité et groupes arithmétiques.
-/

open ChartedSet Matrix Set SeveralVariables Topology

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {U : Submodule ℚ (Fin n → ℚ)} {p x y : Fin n → ℝ}
  {Γ : Subgroup D.aut} {τ : GrowthScale} {s k q t : ℕ} {f : (Fin n → ℝ) → ℂ} {M : ℝ}

namespace IsSmallSlice

variable (hU : D.IsSmallSlice U y τ s)
include hU

/-! ### Uniqueness sets -/

/-- **Uniqueness from dense zeros.** A holomorphic function of polynomial growth vanishes on a
weakly special subdomain if its zeros there are closely spaced away from the cusps. Here `τ` is a
fast growing sequence whose term `τ s` bounds the data of the subdomain (`hU`) and the exponent of
growth of `f`. Closely spaced means: for each point of the subdomain where all nonzero lattice
vectors have squared Hodge norm at least `1 / τ (s + 50)`, there is a zero in the subdomain whose
Hodge norms agree with those of the point up to the factor `1 + 1 / τ (s + 70)`. -/
theorem eqOn_zero_of_dense (dense : ∀ x ∈ D.thickPart U y (τ (s + 50)),
      ∃ p ∈ D.slice U y, f p = 0 ∧ D.HodgeNormsComparable (1 + (τ (s + 70) : ℝ)⁻¹) p x)
    (hf : f ∈ D.growthLE (τ s)) : EqOn f 0 (D.slice U y) := by
  -- Let the norm `N` be at most `B` at the `τ (s + 50)`-thick points.
  set L := τ (s + 65) with hL
  let N := D.peterssonNorm (τ s) f
  let ρ : ℝ := 1 + (L : ℝ)⁻¹
  have n_le := hU.discrLE.dim_le
  refine hU.eqOn_zero_of_forall_le_div (growthLE_le_bounded (sep_subset ..) hf) (κ := τ (s + 50))
    (l := L) (Nat.lt_of_add_one_le (by small)) fun B bound x ⟨hx, thick⟩ => ?_
  -- A step of length `ρ` costs the factor `ρ ^ 2` in the thickness. As zeros are near, the bound
  -- halves each time the thickness improves by this factor.
  have halves (i) : ∀ z ∈ D.thickPart U y (τ (s + 50) / (ρ ^ i) ^ 2), N z ≤ B / 2 ^ i := by
    induction i with
    | zero => simpa using bound
    | succ i ih =>
      intro z ⟨hz, thick⟩
      obtain ⟨p, hp, zero, close⟩ :=
        dense z ⟨hz, thick.mono (div_le_self (by positivity) (by bound))⟩
      simp only [thickPart, ← slice_eq_of_mem hz] at hp ih
      have schwarz : N z ≤ 3 * N p + B / 2 ^ i / (2 * 1) :=
        (hU.isNormalisedSubalgebra.of_mem_slice hz).peterssonNorm_le_add hf.1
          (Nat.lt_of_add_one_le (by small)) le_rfl (by small)
          (fun w hw (step : D.HodgeNormsComparable ρ z w) =>
            ih w ⟨hw, thick.of_hodgeNormsComparable step (le_of_eq (by field))⟩) hp close.symm
      simpa [N, peterssonNorm.eq_1 D _ f p, zero, pow_succ, div_div] using schwarz
  -- As `ρ ^ L ≤ 3`, there is room for `L` steps.
  refine halves L x ⟨hx, thick.mono ?_⟩
  grw [le_div_iff₀ (by positivity), Real.one_add_inv_pow_le_exp, Real.exp_one_lt_three]
  small

/-- **Uniqueness from zeros of high order.** A holomorphic function of bounded Petersson norm in
weight `k` vanishes on a weakly special subdomain if it has enough such zeros. The term `τ s` of a
fast growing sequence bounds the data of the subdomain. At each `τ (s + 40)`-thick point of the
subdomain the Hodge norms must agree up to the factor `τ (s + 50)` with those at a zero of order `t`
along the subdomain, where `t ≥ τ (s + 70) (k + 1)`. -/
theorem eqOn_zero_of_high_order_zeros
    (hf : f ∈ bounded (D.slice U y) D.harishChandraCoord D.kernelMetric k)
    (ht : τ (s + 70) * (k + 1) ≤ t)
    (dense : ∀ x ∈ D.thickPart U y (τ (s + 40)), ∃ p ∈ D.slice U y,
      D.HodgeNormsComparable (τ (s + 50)) x p ∧ VanishesToOrder f p t (𝓝[D.slice U y] p)) :
    EqOn f 0 (D.slice U y) := by
  -- Let the norm be at most `B` at the `r`-thick points. A thick point `z` is within `κ` of a zero
  -- `p`, and the points within `2 κ` of `p` are `r`-thick.
  set κ := τ (s + 50) with hκ
  set r := τ (s + 57) with hr
  refine hU.eqOn_zero_of_forall_le_div hf (κ := r) (lt_add_one _) fun B bound z ⟨hz, thick⟩ => ?_
  obtain ⟨p, hp, near, order⟩ := dense z ⟨hz, thick⟩
  have around (w) (hw : w ∈ D.slice U y) (close : D.HodgeNormsComparable (2 * κ) p w) :
      D.peterssonNorm k f w ≤ B :=
    bound w ⟨hw, thick.of_hodgeNormsComparable (near.trans close) (by small)⟩
  -- As `2 κ ≤ 2 ^ κ`, the order `t` is enough for Schwarz's lemma to gain `2 ^ (r n k + 1)`.
  have enough := calc 2 * κ * (κ * n * k + (r * (n * k) + 1))
    _ ≤ 2 * κ * (κ * n + r * n + 1) * (k + 1) := by lia
    _ ≤ t := ht.trans' (Nat.mul_le_mul_right _ (by small [hU.discrLE.dim_le]))
  rw [← slice_eq_of_mem hp] at hf hz around order
  exact near.symm.peterssonNorm_le_of_vanishesToOrder (hU.isNormalisedSubalgebra.of_mem_slice hp)
    hz hf.1 (Nat.mul_le_pow (by simp) κ) around enough order

/-- **A small slice has a small net** (`ChartedSet.IsNet`) modulo its stabiliser in `Γ`. Let the
term `τ s` of a fast growing sequence bound the data of the slice. There is a set `T` of at most
`τ (s + 60) Γ.index` points of the slice as follows. A holomorphic function of bounded Petersson
norm in weight `k` vanishes if it has zeros of order `τ (s + 70) (k + 1)` on the orbit of `T` under
the stabiliser. -/
theorem exists_isNet (Γ : Subgroup D.aut) [Γ.FiniteIndex] :
    ∃ T, T.card ≤ τ (s + 60) * Γ.index ∧ IsNet (D.slice U y) D.harishChandraCoord D.kernelMetric
      (SetLike.coe (Γ ⊓ MulAction.stabilizer D.aut (D.slice U y))) T (τ (s + 70)) := by
  obtain ⟨T, subset, card_le, net⟩ := (hU.mono (s.le_add_right 40)).exists_net Γ
  refine ⟨T, card_le, {
    differentiable γ _ := (γ.1.1.map ((↑) : ℤ → ℝ)).mulVecLin.toContinuousLinearMap.differentiable
    mapsTo γ hγ _ hx := hγ.2.le (smul_mem_smul_set hx)
    mem q hq := (subset hq).1
    eqOn_zero k f hf zeros := hU.eqOn_zero_of_high_order_zeros hf le_rfl fun x hx => ?_ }⟩
  -- The thick part is compact modulo the stabiliser: some `γ` that keeps the slice moves the thick
  -- point `x` close to a point `γ p` of `T`. So `x` is close to the zero `p`.
  obtain ⟨γ, hγ, q, hq, close⟩ := net x hx
  obtain ⟨p, hp, rfl⟩ : q ∈ γ • D.slice U y := hγ.2.ge (subset hq).1
  exact ⟨p, hp, (isRealAut_coe γ).hodgeNormsComparable_iff.1 close, zeros γ hγ p hp hq⟩

end IsSmallSlice

/-! ### Forms on the whole domain -/

/-- The forms of weight `k` for an arithmetic group `Γ` make a space of dimension at most
`C (k + 1) ^ D.dim` times the index of `Γ`, as a cardinal. Here `C = τ (s + 80)` is a later term of
a fast growing sequence whose term `τ s` bounds the discriminant of `D`; the rank is small too
(`DiscrLE`). -/
theorem rank_formSpace_le (Γ : Subgroup D.aut) [Γ.FiniteIndex] (disc : D.DiscrLE τ s) (k : ℕ) :
    Module.rank ℂ (D.formSpace Γ k) ≤ (τ (s + 80) * Γ.index * (k + 1) ^ D.dim : ℕ) := by
  -- Siegel's argument: a form is determined by its Taylor coefficients, up to an order that is
  -- linear in `k`, at the points of a finite net `T`. The order of vanishing must pass
  -- from `γ x` to `x`. It does, as `f = (1 | γ) (f ∘ γ)` with a bounded factor `1 | γ`.
  have keeps (f) (hf : f ∈ D.automorphicForms Γ k) (γ) (hγ : γ ∈ Γ) (x) :
      f =O[𝓝[D.domain] x] (f ∘ (γ • ·)) := by
    obtain ⟨C, -, le⟩ := exists_nonneg_norm_le_of_mem_growthLE
      ((isRealAut_coe γ).slash_mem_growthLE (k := k) (SetLike.one_mem_graded _))
    refine .of_bound C (eventually_nhdsWithin_of_forall fun z hz => ?_)
    calc ‖f z‖ = ‖D.slash k (D.realMatrix γ) 1 z * f (γ • z)‖ :=
          congrArg _ ((one_div_mul_eq_div ..).trans (hf.2 γ hγ hz)).symm
      _ ≤ C * ‖f (γ • z)‖ := by grw [norm_mul, le z hz, pow_zero, mul_one]
  -- The whole domain is a small slice, so it has a small net. A form grows like `‖y‖ ^ (3 n k)`,
  -- so its norm in degree `3 n k` is bounded.
  have n_le := disc.dim_le
  have whole : D.IsSmallSlice ⊤ D.base τ s := isSmallSlice_top disc base_mem_domain
  obtain ⟨T, card_le : T.card ≤ τ (s + 60) * Γ.index, net⟩ := whole.exists_isNet Γ
  rw [slice_top] at net
  -- Siegel's count bounds the space `V` of the values on the domain, in which the forms embed.
  let V := (D.automorphicForms Γ k).map D.restrict.toLinearMap
  have embeds : Module.rank ℂ (D.formSpace Γ k) ≤ Module.rank ℂ V :=
    (D.holomorphic.val.toLinearMap.submoduleComap V).rank_le_of_injective fun _ _ eq =>
      Subtype.ext (Subtype.ext congr($eq))
  have rank_le : Module.rank ℂ V ≤ (T.card * (τ (s + 70) * (3 * n * k + 1)) ^ D.dim : ℕ) :=
    net.rank_map_le D.fixedChart.toChart
      ((automorphicForms_le_growthLE k).trans (growthLE_le_bounded subset_rfl))
      fun f hf γ hγ x _ => keeps f hf γ hγ.1 x
  have factor : τ (s + 60) * (τ (s + 70) * (3 * n + 1)) ^ D.dim ≤ τ (s + 80) := by
    small [D.dim_le_rank.trans n_le]
  have degree : 3 * n * k + 1 ≤ (3 * n + 1) * (k + 1) := by lia
  grw [embeds, rank_le, card_le, degree, ← factor, ← mul_assoc, mul_pow, ← mul_assoc,
    mul_right_comm (τ (s + 60))]

/-- **Dimension bound.** If the rank and the discriminant of `D` are bounded at the level `s` of
`τ`, the forms of weight `k` for an arithmetic group `Γ` make a space of dimension at most
`τ (s + 80) (k + 1) ^ D.dim` times the index of `Γ`. -/
theorem finrank_formSpace_le (disc : D.DiscrLE τ s) [Γ.FiniteIndex] (k : ℕ) :
    Module.finrank ℂ (D.formSpace Γ k) ≤ τ (s + 80) * Γ.index * (k + 1) ^ D.dim :=
  Module.finrank_le_of_rank_le (rank_formSpace_le Γ disc k)

variable (Γ) [Γ.FiniteIndex]

/-- For an arithmetic group the space of forms of a given weight has finite dimension. -/
instance finite_formSpace (k : ℕ) : Module.Finite ℂ (D.formSpace Γ k) :=
  have ⟨_, _, disc⟩ := D.exists_discrLE
  have := Module.Free.of_divisionRing ℂ (D.formSpace Γ k)
  Module.rank_lt_aleph0_iff.1 <|
    (rank_formSpace_le Γ disc k).trans_lt Cardinal.natCast_lt_aleph0

/-! ### Relations between forms -/

variable {Γ}

open MvPolynomial in
/-- Let `τ s` bound the rank and the discriminant of `D` (`DiscrLE`), and let `N = D.dim`. Any
`N + 2` or more forms of weight `w` satisfy a nonzero homogeneous relation on the domain, of degree
`(N + 1)! Δ (w + 1) ^ N`. Here `Δ = τ (s + 80) Γ.index` is the constant of the dimension bound. -/
theorem exists_isHomogeneous_eval_eq_zero (disc : D.DiscrLE τ s) {w : ℕ} {ι : Type} [Fintype ι]
    (many : D.dim + 1 < Fintype.card ι) {θ : (Fin n → ℝ) → ι → ℂ}
    (hθ : ∀ i, (θ · i) ∈ D.automorphicForms Γ w) : ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧
      P.IsHomogeneous ((D.dim + 1).factorial * (τ (s + 80) * Γ.index * (w + 1) ^ D.dim)) ∧
        ∀ y ∈ D.domain, eval (θ y) P = 0 := by
  -- The polynomials of degree `j` in them are forms of weight `w j`, a space whose dimension grows
  -- like `j ^ N`; there are more monomials of degree `j`, so some `P(θ)` is the zero function.
  obtain ⟨P, ne, homogeneous, zero : P.aeval (D.holomorphicComponent θ) = 0⟩ :=
    exists_isHomogeneous_map_eq_zero_of_forall_rank_le (V := fun j => D.formSpace Γ (w * j))
      (aeval (D.holomorphicComponent θ)).toLinearMap (fun j => rank_formSpace_le Γ disc (w * j))
      many fun _ _ => aeval_holomorphicComponent_mem_formSpace hθ
  refine ⟨P, ne, homogeneous, fun y hy => ?_⟩
  calc eval (θ y) P = (P.aeval (D.holomorphicComponent θ)).1 ⟨y, hy⟩ :=
        (aeval_holomorphicComponent_apply (isHolomorphic_of_mem_automorphicForms <| hθ ·) P
          ⟨y, hy⟩).symm
    _ = 0 := by simp [zero]

end HermitianDatum
