import Lib.CurveFamily.Node.Basic

/-!
# The local ring at a closed point of a nodal model

This file sets up the calculus in the local ring of a nodal curve over a valuation ring. Here `M` is
a model of a function field `L / K` in one variable over a valuation ring `W` of `K`, and `K` is
algebraically closed. A branch `b` is a point of the normalisation of a component of the special
fibre. A closed point is a local ring `p` with some branch through it (`M.branchesAt p`), and a
place `Q` of `L` lies above the closed point `M.sp Q`. We study uniformisers (functions with a
simple zero on each branch through the point), their values at a place above the point (`evalAt`),
the zeros of a function there (`divAt`), and the derivation `d / θ`, where `θ` generates the
dualising sheaf.

Let a uniformiser lie in `p`. A power of it divides every function in `p` that vanishes as much at
the places above the point
(`IsBranchUniformizer.pow_dvd`). At a node it has two zeros above the point
(`IsBranchUniformizer.exists_divAt_eq`), and its derivative is again a uniformiser. At a smooth
point its derivative is a unit. The equation of a node (`Lib.CurveFamily.Node.Equation`) and
interpolation by pluricanonical forms (`Lib.CurveFamily.Node.Interpolation`) rest on this.
-/

open IsLocalRing Module FunctionField WithZero

noncomputable section

namespace Curve.Model

variable {K L : Type*} [Field K] {W : ValuationSubring K} [Field L] [Algebra K L] {M : Model W L}
  {b : Branch W L} {Q : Place K L} {p : Subalgebra W L} {e : W}

/-! ### Uniformisers -/

namespace IsBranchUniformizer

variable {g x : L} (hx : M.IsBranchUniformizer p x)
include hx

/-- A uniformiser is a unit at the Gauss point of each component through the point. -/
theorem isUnitIn (hb : b ∈ M.branchesAt p) : IsUnitIn b.1.ring x :=
  b.isUnitIn_of_ord_ne_zero (ne_zero_of_eq_one (hx b hb))

/-- A uniformiser minus a constant in the maximal ideal of `W` is a uniformiser. -/
theorem sub_algebraMap (he : e ∈ maximalIdeal W) :
    M.IsBranchUniformizer p (x - algebraMap W L e) := by
  intro b hb
  have same := b.1.red_sub_algebraMap (hx.isUnitIn hb).mem e
  simpa [← hx b hb, (residue_eq_zero_iff e).2 he] using! congrArg b.2.ord same

/-- Two uniformisers have the same valuation at each branch through the point. -/
theorem valuation_eq (hg : M.IsBranchUniformizer p g) (hb : b ∈ M.branchesAt p) :
    b.ring.valuation x = b.ring.valuation g := by
  -- The reduction of `x / g` has order zero on the branch.
  have quotient : b.redValuation (x / g) = 1 := by
    simpa using b.redValuation_div (b.2.valuation_eq_exp_neg_one_of_ord_eq_one (hx b hb))
      (b.2.valuation_eq_exp_neg_one_of_ord_eq_one (hg b hb))
  simpa [div_eq_one_iff_eq, (hg.isUnitIn hb).ne_zero] using b.valuation_eq_one_iff.2 quotient

/-- A uniformiser has norm one at the Gauss point of each component through the point. -/
theorem norm_eq_one [IsAlgClosed K] [IsFunctionField K L] (hb : b ∈ M.branchesAt p) :
    b.1.norm x = 1 :=
  b.1.norm_eq_one_iff.2 (hx.isUnitIn hb)

theorem transcendental (hp : (M.branchesAt p).Nonempty) : Transcendental K x :=
  have ⟨b, hb⟩ := hp
  (b.isGauss_of_ord_ne_zero (ne_zero_of_eq_one (hx b hb))).transcendental

theorem ne_zero (hp : (M.branchesAt p).Nonempty) : x ≠ 0 :=
  have ⟨_, hb⟩ := hp
  (hx.isUnitIn hb).ne_zero

end IsBranchUniformizer

variable [IsAlgClosed K] [IsFunctionField K L] {g x : p}

/-! ### Evaluation -/

/-- The value of a uniformiser at a place above the point is not a unit. -/
theorem IsBranchUniformizer.evalAt_mem_maximalIdeal (hx : M.IsBranchUniformizer p x)
    (hQ : M.sp Q = p) : evalAt hQ x ∈ maximalIdeal W :=
  have ⟨c, hc⟩ : (M.branchesAt p).Nonempty := hQ ▸ M.exists_point_eq_sp Q
  (evalAt_mem_maximalIdeal_iff hQ hc.2).2 (c.valuation_lt_one_of_ord_pos (by simp [hx c hc]))

/-! ### Zeros above a closed point -/

/-- The zeros minus the poles of a uniformiser above a node have degree two, as there are two
branches. -/
theorem IsBranchUniformizer.deg_divAt_eq_two {x : L} (hx : M.IsBranchUniformizer p x)
    (hM : M.IsNodal) (node : p ∈ M.nodes) : (M.divAt p x).deg = 2 := by
  obtain ⟨c, hc, c', ⟨hc', rfl⟩, ne⟩ := node
  rw [deg_divAt fun _ ↦ hx.isUnitIn, hM.branchesAt_eq hc' hc ne, finsum_mem_pair ne.symm, hx c hc,
    hx c' ⟨hc', rfl⟩, one_add_one_eq_two]

/-- A uniformiser in the local ring of a node has exactly two zeros above the node, counted with
multiplicity. -/
theorem IsBranchUniformizer.exists_divAt_eq (hx : M.IsBranchUniformizer p x) (hM : M.IsNodal)
    (node : p ∈ M.nodes) : ∃ Q₁ Q₂, M.divAt p x = .single Q₁ 1 + .single Q₂ 1 := by
  -- Take away one zero `Q₁`. The rest is effective of degree one.
  have two := hx.deg_divAt_eq_two hM node
  have pos : 0 < M.divAt p x :=
    (divAt_nonneg x.2).lt_of_ne fun zero ↦ by simp [← zero] at two
  obtain ⟨Q₁, le⟩ := Divisor.exists_add_single_le pos
  obtain ⟨Q₂, -, rest⟩ := Divisor.exists_eq_single_of_deg_eq_one (le_sub_iff_add_le.2 le)
    (by simp [two, Q₁.deg_eq_one])
  exact ⟨Q₁, Q₂, eq_add_of_sub_eq' rest⟩

/-- A power `x ^ n` of a uniformiser divides `g` in the local ring if `g` vanishes `n` times at the
zeros of `x` above the point. This is Hartogs' lemma for `g / x ^ n`. -/
theorem IsBranchUniformizer.pow_dvd (hx : M.IsBranchUniformizer p x)
    (hp : (M.branchesAt p).Nonempty) {n : ℕ}
    (le : ∀ Q, M.sp Q = p → Q.1 g ≤ exp (-(n • M.divAt p x) Q)) : x ^ n ∣ g := by
  have ne : (x : L) ≠ 0 := hx.ne_zero hp
  have regular : (g / x ^ n : L) ∈ p := by
    obtain ⟨b, -, rfl⟩ := hp
    refine mem_point_iff.2 ⟨fun c hc ↦ ?_, fun Q hQ ↦ ?_⟩
    · simpa [← c.1.norm_le_one_iff, hx.norm_eq_one hc] using mem_ring_of_mem_point hc g.2
    · simpa [Q.mem_ring_iff, divAt_apply hQ, Q.valuation_eq_exp_neg_ord ne, ← exp_nsmul,
        div_le_one₀] using le Q hQ
  exact ⟨⟨_, regular⟩, Subtype.ext (mul_div_cancel₀ _ (pow_ne_zero n ne)).symm⟩

/-! ### The derivation -/

/-- The derivation `g ↦ dg / θ` of the local ring `p` of a closed point, where
`θ` generates the dualising sheaf. At a node `u v = c` with `θ = du / u` it is `u ∂ᵤ - v ∂ᵥ`. -/
def IsNodal.localDerivation (hM : M.IsNodal) (hp : (M.branchesAt p).Nonempty) : Derivation W p p :=
  ((M.localDeriv p).restrictScalars W).restrictSubalgebra _ fun _ ↦ hM.localDeriv_mem hp

variable {hp : (M.branchesAt p).Nonempty}

@[simp]
theorem IsNodal.coe_localDerivation (hM : M.IsNodal) (a : p) :
    (hM.localDerivation hp a : L) = M.localDeriv p a := rfl

/-- The values of `d / θ` lie in the Jacobian ideal. -/
theorem IsNodal.localDerivation_mem (hM : M.IsNodal) (a : p) :
    hM.localDerivation hp a ∈ M.jacobianIdeal p :=
  Ideal.subset_span ⟨a, a.2, rfl⟩

/-- At a node the derivative of a uniformiser is a uniformiser. -/
theorem IsBranchUniformizer.localDeriv {x : L} (hx : M.IsBranchUniformizer p x) (hM : M.IsNodal)
    (node : p ∈ M.nodes) : M.IsBranchUniformizer p (M.localDeriv p x) := by
  intro b hb
  simpa [hb.2, node] using!
    b.2.ord_eq_neg_of_valuation_eq_exp (hM.redValuation_localDeriv hb.1 (hx b hb))

/-- At a smooth point the derivative of a uniformiser in the local ring is a unit. -/
theorem IsBranchUniformizer.isUnit_localDerivation (hx : M.IsBranchUniformizer p x)
    (hM : M.IsNodal) (hp : (M.branchesAt p).Nonempty) (smooth : p ∉ M.nodes) :
    IsUnit (hM.localDerivation hp x) := by
  obtain ⟨b, hb, rfl⟩ := id hp
  exact isUnitIn_iff_isUnit.1 <| isUnitIn_of_redValuation_eq_one (SetLike.coe_mem _) <| by
    simp [hM.redValuation_localDeriv hb (hx b ⟨hb, rfl⟩), smooth]

end Curve.Model
