import Lib.CurveFamily.Node.Local

/-!
# The local equation of a node

This file finds the local equation at a node of a curve over a valuation ring, a form of `x y = c`.
Let `M` be a nodal model of a function field `L / K` in one variable over a valuation ring `W` of
the algebraically closed field `K` of characteristic zero. Let `θ` generate the dualising sheaf at a
node, let `s` be regular there with a simple zero on both branches, and put `t = ds / θ`. Then `t²`
divides `(s - c₁) (s - c₂)` in the local ring for some `c₁ ≠ c₂` in `W`
(`IsBranchUniformizer.exists_node_equation`): `t` has two simple zeros among the places of `L` above
the node, `c₁` and `c₂` are the values of `s` there, and Hartogs' lemma applies. So `(s - c₁)²` lies
in the Jacobian ideal, spanned by all `dg / θ`, and the discriminant `(c₁ - c₂)²` lies in its square
(`IsBranchUniformizer.sq_mem_jacobianIdeal`). As `s - c₁` has only one zero, a double one, each `g`
in the local ring has a constant `a` with `(g - a)⁴` in the Jacobian ideal
(`IsNodal.exists_sub_pow_four_mem_jacobianIdeal`). These results are used for the depths of places
(`Lib.CurveFamily.Node.Depth`) and for Mumford's formula (`Lib.CurveFamily.Mumford.Local`).

Reference: Deligne–Mumford, The irreducibility of the space of curves of given genus, 1969, §1;
Bosch–Lütkebohmert, Stable reduction and uniformization of abelian varieties I, 1985, Prop. 2.3.
-/

open IsLocalRing Module FunctionField WithZero

noncomputable section

namespace Curve.Model

variable {K L : Type*} [Field K] [IsAlgClosed K] [CharZero K] {W : ValuationSubring K}
  [Field L] [Algebra K L] [IsFunctionField K L]
  {M : Model W L} {p : Subalgebra W L} {s : p} {Q : Place K L}

namespace IsBranchUniformizer

variable (hs : M.IsBranchUniformizer p s) (hM : M.IsNodal) (node : p ∈ M.nodes)
include hs node

local notation "δ" => hM.localDerivation node.nonempty
local notation "ι" => algebraMap W p
local notation "div₀" => M.divAt p

/-- **Critical points.** Let `s` be regular at a node, with a simple zero on each branch.
Each zero `Q` of
`ds / θ` above the node is simple, and for the value `c` of `s` at `Q` the zeros of `s - c` above
the node (the divisor `div₀`) are `2 Q`. -/
theorem exists_critical_value (zero : 0 < div₀ (δ s).1 Q) :
    div₀ (δ s).1 Q = 1 ∧ ∃ c ∈ maximalIdeal W, div₀ (s - ι c).1 = .single Q 2 := by
  -- The order of `y = s - c` at `Q` exceeds that of `ds / θ` by one, and `y` has only two zeros.
  have hQ : M.sp Q = p := sp_eq_of_divAt_ne_zero zero.ne'
  have transcendental := hs.transcendental node.nonempty
  let y := s - ι (evalAt hQ s)
  have order : div₀ (δ s).1 Q = div₀ y Q - 1 := calc
    _ = Q.ordForm (diff K s.1) := by
      simpa [divAt_apply, hQ] using Q.ord_eq_neg_of_valuation_eq_exp
        (hM.valuation_localDeriv transcendental.diff_ne_zero Q)
    _ = div₀ y Q - 1 := divAt_apply hQ ▸ Q.ordForm_diff_eq_ord_sub_value transcendental
  have small : evalAt hQ s ∈ maximalIdeal W := hs.evalAt_mem_maximalIdeal hQ
  have two : (div₀ y).deg = 2 := (hs.sub_algebraMap small).deg_divAt_eq_two hM node
  have zeros : .single Q 2 = div₀ y := Divisor.eq_of_le_of_deg_le
    (Divisor.single_le (divAt_nonneg y.2) (by omega)) (by simp [two, Q.deg_eq_one])
  exact ⟨order.trans (by simp [← zeros]), _, small, zeros.symm⟩

/-- **The equation of a node.** Let `s` be regular at a node, with a simple zero on each branch.
Then `(ds / θ)²` divides `(s - c₁) (s - c₂)` in the local ring for some `c₁ ≠ c₂` in `W`. These are
the two critical values of `s` above the node; `c₁` lies in the maximal ideal and is taken twice at
one place. -/
theorem exists_node_equation : ∃ c₁ ∈ maximalIdeal W, (∃ Q, div₀ (s - ι c₁).1 = .single Q 2) ∧
    ∃ c₂ ≠ c₁, δ s ^ 2 ∣ (s - ι c₁) * (s - ι c₂) := by
  -- The critical values `c₁` and `c₂` are taken twice, at the zeros `Q₁` and `Q₂` of `t = ds / θ`,
  -- and nowhere else.
  classical
  have ht : M.IsBranchUniformizer p (δ s) := hs.localDeriv hM node
  obtain ⟨Q₁, Q₂, zeros⟩ := ht.exists_divAt_eq hM node
  have critical {Q} (mem : Q = Q₁ ∨ Q = Q₂) : 0 < div₀ (δ s).1 Q := by
    rw [zeros, Finsupp.add_apply]
    grind
  obtain ⟨simple, c₁, hc₁, first : div₀ (s - ι c₁).1 = .single Q₁ 2⟩ :=
    hs.exists_critical_value hM node (critical (.inl rfl))
  obtain ⟨-, c₂, hc₂, second : div₀ (s - ι c₂).1 = .single Q₂ 2⟩ :=
    hs.exists_critical_value hM node (critical (.inr rfl))
  -- Equal values would make `Q₁ = Q₂` a double zero of `t`.
  have ne : c₂ ≠ c₁ := by
    rintro rfl
    obtain rfl : Q₁ = Q₂ := Finsupp.single_left_injective two_ne_zero (first.symm.trans second)
    rw [zeros] at simple
    simp at simple
  -- Both `(s - c₁) (s - c₂)` and `t²` have the zeros `2 Q₁ + 2 Q₂`.
  have same : div₀ (s - ι c₁).1 + div₀ (s - ι c₂).1 = 2 • div₀ (δ s).1 := by
    rw [first, second, zeros]
    simp [-nsmul_eq_mul]
  refine ⟨c₁, hc₁, ⟨Q₁, first⟩, c₂, ne, ht.pow_dvd node.nonempty fun Q hQ ↦ ?_⟩
  rw [← same]
  simp [divAt_apply hQ, Q.valuation_eq_exp_neg_ord, Q.1.ord_mul,
    (hs.sub_algebraMap hc₁).ne_zero node.nonempty,
    (hs.sub_algebraMap hc₂).ne_zero node.nonempty]

omit [CharZero K] in
/-- If `(ds / θ)²` divides `(s - c₁) (s - c₂)`, then `(s - c₁)²` lies in the Jacobian ideal, and the
discriminant `(c₁ - c₂)²` in its square. -/
theorem sq_mem_jacobianIdeal {c₁ c₂ : W} (equation : δ s ^ 2 ∣ (s - ι c₁) * (s - ι c₂)) :
    (s - ι c₁) ^ 2 ∈ M.jacobianIdeal p ∧
      ι ((c₁ - c₂) ^ 2) ∈ M.jacobianIdeal p ^ 2 := by
  -- The product of the two factors `x` and `y` lies in `J²`.
  set J := M.jacobianIdeal p
  set x := s - ι c₁
  set y := s - ι c₂
  have product : x * y ∈ J ^ 2 :=
    Ideal.mem_of_dvd _ equation (Ideal.pow_mem_pow (hM.localDerivation_mem s) 2)
  -- Their sum lies in `J`: differentiate the equation and cancel `ds / θ`.
  have sum : x + y ∈ J := by
    obtain ⟨k, equation⟩ := equation
    have deriv : x * δ s + y * δ s = δ s ^ 2 * δ k + k * (2 * (δ s * δ (δ s))) := by
      simpa [x, y] using congr(δ $equation)
    have sum_eq : x + y = δ k * δ s + 2 * k * δ (δ s) :=
      mul_left_cancel₀ (a := δ s)
        (Subtype.coe_ne_coe.1 ((hs.localDeriv hM node).ne_zero node.nonempty))
        (by linear_combination deriv)
    exact sum_eq ▸ add_mem (J.mul_mem_left _ (hM.localDerivation_mem _))
      (J.mul_mem_left _ (hM.localDerivation_mem _))
  have square : x ^ 2 = x * (x + y) - x * y := by ring
  have discriminant : ι ((c₁ - c₂) ^ 2) = (x + y) ^ 2 - 4 * (x * y) := by
    rw [map_pow, map_sub]
    ring
  rw [square, discriminant]
  exact ⟨sub_mem (J.mul_mem_left _ sum) (Ideal.pow_le_self two_ne_zero product),
    sub_mem (Ideal.pow_mem_pow sum 2) (Ideal.mul_mem_left _ _ product)⟩

end IsBranchUniformizer

/-- **Functions at a node are nearly constant modulo the Jacobian ideal.** For each `g` in the local
ring of a node there is a constant `a` such that `(g - a)⁴` lies in the Jacobian ideal. -/
theorem IsNodal.exists_sub_pow_four_mem_jacobianIdeal (hM : M.IsNodal) (node : p ∈ M.nodes)
    (g : p) : ∃ a, (g - algebraMap W _ a) ^ 4 ∈ M.jacobianIdeal p := by
  -- Let `c` be a critical value of a uniformiser `s`, taken twice at the place `Q`, and let `a` be
  -- the value of `g` there. Then `(s - c)²` lies in the ideal, and it divides `y⁴` for `y = g - a`.
  obtain ⟨s, hs⟩ := hM.exists_isBranchUniformizer p
  obtain ⟨c, hc, ⟨Q, double⟩, c', -, equation⟩ := hs.exists_node_equation hM node
  have hQ : M.sp Q = p := sp_eq_of_divAt_ne_zero (by rw [double]; simp)
  let y := g - algebraMap W _ (evalAt hQ g)
  refine ⟨evalAt hQ g, Ideal.mem_of_dvd _
    ((hs.sub_algebraMap hc).pow_dvd node.nonempty fun P hP ↦ ?_)
    (hs.sq_mem_jacobianIdeal hM node equation).1⟩
  rw [double]
  obtain rfl | ne := eq_or_ne P Q
  · -- The function `y⁴` vanishes four times at `Q`.
    have zero : P.1 y ≤ exp (-1) := P.valuation_le_exp_neg_one (valuation_sub_evalAt_lt_one hQ g)
    simpa [y, ← exp_nsmul] using pow_le_pow_left' zero 4
  · -- It has no pole at the other places.
    have regular : P.1 y ≤ 1 := sp_subset_ring P (hP.ge y.2)
    simpa [y, ne] using pow_le_one' regular 4

end Curve.Model
