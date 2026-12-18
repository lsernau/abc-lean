import Lib.Curve.CanonicalNorm.Model
import Lib.Curve.Residue.Cauchy
import Lib.CurveFamily.Mumford.Trace
import Lib.CurveFamily.Node.Equation
import Lib.CurveFamily.Node.Interpolation
import Lib.StableReduction.Charts.Coordinates

/-!
# Mumford's relation at a place of the base

This file computes what the nodes of one fibre contribute to Mumford's formula for the degree of the
direct image of `ωⁿ` in a family of curves. Let `L / K` be the function field of a curve of genus at
least two, with `K` algebraically closed. Let `M` be a stable model over a valuation ring `W` of `K`
of residue characteristic zero, and `d` a derivation of `K` that behaves like `t d/dt`
(`IsLogDerivation`).

Extending `d` to `L` near each point of the curve gives a Lie derivative on the `n`-canonical
forms. Let `τ` be its corrected trace (`IsCorrectedLieTrace`) on a suitable basis of the integral
forms. The main result is that
`τ + (6 n² - 6 n + 1) σ ≡ (n choose 2) ∑ dc / c` modulo the maximal ideal of `W`, where `σ` does not
depend on `n`, and the sum has for each node a constant `c ≠ 0` in the square of its Jacobian ideal
(`IsStable.mumford_relation_at_place`). Classically `c` is that of the equation `x y = c`, and for
`d = t d/dt` the sum reduces to the total thickness of the nodes; the statement implies only that it
is at least this. `Lib.CurveFamily.Mumford.Formula` adds this up over the base.

The idea is to pass, at the cost of `σ`, to extensions that are chosen near each point of the
special fibre and have no pole above it. They reduce to zero near the smooth points, and to
multiples of Euler's vector field `x d/dx` on the branches of a node. Then all of the
trace reduces to zero except for a residue at each node, which Tate's residue formula evaluates.

Reference: a step of Mumford's formula (Mumford, Stability of projective varieties, Enseign. Math.
1977, Thm 5.10), after Beilinson–Schechtman, Determinant bundles and Virasoro algebras, CMP 1988.
-/

open IsLocalRing Module WithZero LinearMap nonZeroDivisors
open ValuationSubring (valuation_mul_lt_one)

noncomputable section

/-- The derivation `d` is logarithmic for the valuation ring `W`: it preserves all fractional ideals
of `W` and induces zero on the residue field. An example is `t d/dt` on Laurent series in `t`. -/
structure ValuationSubring.IsLogDerivation {K : Type*} [Field K] (W : ValuationSubring K)
    (d : Derivation ℤ K K) : Prop where
  /-- All logarithmic derivatives are integral. -/
  div_mem : ∀ c, d c / c ∈ W
  /-- The derivation maps `W` into its maximal ideal. -/
  valuation_lt_one : ∀ c ∈ W, W.valuation (d c) < 1

namespace Curve

open Repartition

variable {K L : Type*} [Field K] [IsAlgClosed K] [CharZero K] {W : ValuationSubring K}
  [CharZero (ResidueField W)] [Field L] [Algebra K L] [IsFunctionField K L]
  {d : Derivation ℤ K K} {f h φ : L} {n : ℕ}

omit [CharZero (ResidueField W)] in
/-- Let `f` reduce to a separating element at the Gauss point `V`. The lift of a logarithmic
derivation that vanishes on `f` takes integral functions to functions of norm less than one. -/
theorem IsSeparating.norm_coordinateLift_lt_one {V : ConstantReduction W L}
    (hf : IsSeparating (ResidueField W) (V.red f)) (hd : W.IsLogDerivation d)
    {transcendental : Transcendental K f} (hφ : φ ∈ V.ring) :
    V.norm (coordinateLift d transcendental φ) < 1 :=
  hf.norm_apply_lt_of_extends (coordinateLift_algebraMap _) hd.valuation_lt_one (by simp) hφ

/-- Let `f` reduce to a separating element at the Gauss point `V`. If `h` has norm less than one,
then the operator `liePrimitive`, whose commutator with `f` is the Lie derivative along `h d/df`,
takes integral functions to functions of norm less than one. -/
theorem IsSeparating.norm_liePrimitive_lt_one {V : ConstantReduction W L}
    (hf : IsSeparating (ResidueField W) (V.red f)) (small : V.norm h < 1) (hφ : φ ∈ V.ring) :
    V.norm (liePrimitive K f n h φ) < 1 := by
  -- Each term is an integral multiple of `h`, `h'` or `h''`.
  have first := (hf.norm_derivation_le h).trans_lt small
  have second := (hf.norm_derivation_le _).trans_lt first
  have half : 2⁻¹ ∈ V.ring := by
    simpa [map_ofNat] using (V.algebraMap_mem_iff _).2 (W.ratCast_mem 2⁻¹)
  refine V.norm.map_add_lt (V.norm.map_add_lt (V.norm_mul_lt_one ?_ small)
    (V.norm_mul_lt_one ?_ first)) (V.norm_mul_lt_one ?_ second) <;>
    apply_rules [mul_mem, sub_mem, natCast_mem, hf.derivation_mem]

omit [IsAlgClosed K] in
/-- **Euler's vector field.** Let `P` be the second-order operator `liePrimitive` whose commutator
with `f` is the Lie derivative along `f d/df`, and write `'` for `d/df`. Then
`P φ = (φ fⁿ)'' f / (2 fⁿ) - (n choose 2) φ / f`. -/
theorem liePrimitive_self (hf : Transcendental K f) : liePrimitive K f n f φ =
    derivation K f (derivation K f (φ * f ^ n)) * f / (2 * f ^ n) - n.choose 2 * (φ / f) := by
  -- Expand `(φ fⁿ)''` by Leibniz's rule; then compare the coefficients of `φ''`, `φ'` and `φ`.
  have := Algebra.charZero_of_charZero K L
  have f_ne := hf.ne_zero
  unfold liePrimitive
  set D := derivation K f
  have self : D f = 1 := derivation_self hf.diff_ne_zero
  have power : D (f ^ n) = n * f ^ n / f := by
    cases n <;> simp [self]
    field
  have second : D (D (φ * f ^ n)) =
      (D (D φ) + 2 * n * D φ / f + n * (n - 1) * φ / f ^ 2) * f ^ n := by
    simp [self, ↓power, Derivation.leibniz_div]
    field
  simp [↓second, self, Nat.cast_choose_two]
  field

omit [CharZero K] [CharZero (ResidueField W)] in
/-- The derivative by a uniformiser of a branch preserves the functions that are regular on it. -/
theorem Branch.derivation_mem {b : Branch W L} (hf : b.ord f = 1) (hφ : φ ∈ b.ring) :
    derivation K f φ ∈ b.ring := by
  have parameter := b.isSeparating_red hf
  rw [b.mem_ring_iff] at hφ ⊢
  rw [redValuation, parameter.red_derivation hφ.1]
  exact ⟨parameter.derivation_mem hφ.1, b.2.valuation_derivation_le_one hf hφ.2⟩

/-- **The order of a pole drops.** A branch `b` is a Gauss point `b.1` with a place of its residue
field. Let `f` reduce to a uniformiser at this place, let `h - ζ f` have norm less than one for a
constant `ζ ∈ W`, and let the integral function `φ` reduce to a function with a pole of order at
most `n` there. Let `P` be the operator `liePrimitive`, whose commutator with `f` is the Lie
derivative along `h d/df`. Then `P φ + (n choose 2) ζ φ / f` reduces to a function with a pole of
order less than `n`. -/
theorem Branch.valuation_liePrimitive_add_mul_pow_lt_one {b : Branch W L} (hf : b.ord f = 1)
    {ζ : K} (hζ : ζ ∈ W) (small : b.1.norm (h - ζ • f) < 1) (hφ : φ ∈ b.1.ring)
    (pole : φ * f ^ n ∈ b.ring) :
    b.ring.valuation ((liePrimitive K f n h φ + (n.choose 2 * ζ) • (φ / f)) * f ^ n) < 1 := by
  -- Split the field into `(h - ζ f) d/df`, with the primitive `r`, and `ζ` times Euler's field.
  have transcendental := (b.isGauss_of_ord_ne_zero (x := f) (by omega)).transcendental
  let r := liePrimitive K f n (h - ζ • f) φ
  let ψ := derivation K f (derivation K f (φ * f ^ n))
  have linear : liePrimitive K f n h φ = r + ζ • liePrimitive K f n f φ := by
    simp [r, liePrimitive, Algebra.smul_def]
    ring
  have split : (liePrimitive K f n h φ + (n.choose 2 * ζ) • (φ / f)) * f ^ n =
      f ^ n * r + algebraMap K L (ζ * 2⁻¹) * ψ * f := by
    rw [linear, liePrimitive_self transcendental]
    simp only [Algebra.smul_def, map_mul, map_inv₀, map_natCast, map_ofNat, ψ]
    field [transcendental.ne_zero]
  -- The first term reduces to zero, and the second is a regular multiple of `f`.
  have parameter := b.isSeparating_red hf
  have first : b.1.norm (f ^ n * r) < 1 :=
    b.1.norm_mul_lt_one (pow_mem parameter.mem_ring n) (parameter.norm_liePrimitive_lt_one small hφ)
  have half : ζ * 2⁻¹ ∈ W := by simpa using mul_mem hζ (W.ratCast_mem 2⁻¹)
  have regular : ψ ∈ b.ring := b.derivation_mem hf (b.derivation_mem hf pole)
  rw [split]
  exact b.ring.valuation.map_add_lt (b.valuation_lt_one_of_component_lt_one first) <|
    valuation_mul_lt_one (mul_mem (b.liesOver.algebraMap_mem ⟨_, half⟩) regular)
      (b.valuation_lt_one_of_ord_pos hf.ge)

namespace Model

variable {M : Model W L}

omit [CharZero (ResidueField W)] [CharZero K] in
/-- On a stable model, let `f` have a separating reduction on every component. For `n ≥ 1`, some
divisor `D ≥ n div(df)` is non-special (`div df - D` has no nonzero section on the special fibre),
has no more sections than `n div(df)`, and agrees with it above the nodes. For `n ≥ 2` the proof
takes `n div(df)` itself; for `n = 1` it adds one place above a smooth point. -/
theorem IsStable.exists_nonspecial_sections_le (hM : M.IsStable ∅)
    (hf : M.IsSeparatingOnComponents f) (hn : 1 ≤ n) :
    ∃ D ≥ n • divForm (diff K f), M.HasNoFibreSection (divForm (diff K f) - D) ∧
      D.sections ≤ (n • divForm (diff K f)).sections ∧
      ∀ Q, M.sp Q ∈ M.nodes → D Q = (n • divForm (diff K f)) Q := by
  obtain two_le | rfl := hn.lt_or_eq
  · have nonspecial := hM.isNodal.hasNoFibreSection_sub_of_lt_deg hf
      (D := (n : ℤ) • hM.isNodal.dualisingDivisor hf) fun V hV ↦ by
        simpa [hM.isNodal.deg_dualisingDivisor_special hf hV, hM.logDegree_pos V hV] using two_le
    exact ⟨_, le_rfl, by simpa using nonspecial, le_rfl, fun _ _ ↦ rfl⟩
  obtain ⟨V, hV⟩ := M.components_nonempty
  obtain ⟨P, off⟩ := (eventually_point_notMem hV M.finite_nodes).exists
  obtain ⟨Q, hQ⟩ := M.exists_sp_eq_point ⟨V, P⟩
  let D := divForm (diff K f) + .single Q 1
  have le : divForm (diff K f) ≤ D := by simp [D]
  have nonspecial : M.HasNoFibreSection (divForm (diff K f) - D) := by
    simpa [D] using M.hasNoFibreSection_neg_single Q
  -- By Riemann–Roch both spaces have dimension `g`.
  have deg : D.deg = 2 * genus K L - 1 := by
    simp [D, deg_divForm hf.diff_ne_zero, Q.deg_eq_one, sub_add]
  have ell_eq : (D.ell : ℤ) = (divForm (diff K f)).ell := by
    rw [Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg deg.ge, deg,
      ell_divForm_eq_genus hf.diff_ne_zero]
    ring
  rw [one_smul]
  refine ⟨D, le, nonspecial, (Divisor.sections_eq_of_ell_le le (mod_cast ell_eq.le)).ge,
    fun Q' node ↦ ?_⟩
  have ne : Q ≠ Q' := fun eq ↦ off (by rwa [← hQ, eq])
  simp [D, ne]

/-! ### Lifts near a closed point -/

variable (hM : M.IsNodal) (hf : M.IsSeparatingOnComponents f)
  (simple : ∀ p ∈ M.nodes, f ∈ p ∧ M.IsBranchUniformizer p f) {p : Subalgebra W L}
include hM hf simple

omit [CharZero (ResidueField W)] in
/-- **A lift adapted to a point.** On a nodal model let `f` have `df̄ ≠ 0` on the components and be
regular at each node, with a simple zero on both branches. Let `d` be logarithmic
(`IsLogDerivation`). For each point `p` there are a function `h` and a constant `γ` in `W⁰`, the
nonzero elements of `W`, such that the lift of `d` with `f ↦ h` has no pole above `p` (there
`h d/df` is the velocity of `f` up to a regular field), and `h` reduces to `(dγ / γ) f` on the
components through `p`. At a node `γ²` lies in the square of the Jacobian ideal, and at a smooth
point `γ = 1`. At the node `x y = γ²`, with `f = x + y`, an example is the lift that multiplies `x`
and `y` by `dγ / γ`. -/
theorem IsNodal.exists_lift_near_euler (hd : W.IsLogDerivation d) (p) :
    ∃ (γ : W⁰) (h : L),
      (p ∈ M.nodes → algebraMap W p (γ ^ 2) ∈ M.jacobianIdeal p ^ 2) ∧ (p ∉ M.nodes → γ = 1) ∧
      (∀ Q, M.sp Q = p → Q.1 (h - (velocity d f).1 Q) ≤ exp (-Q.ordForm (diff K f))) ∧
      ∀ c ∈ M.branchesAt p, c.1.norm (h - (d γ / γ) • f) < 1 := by
  -- At a place above a point, a multiple in the local ring vanishes at least as much.
  have le_of_dvd {Q} {a b : M.sp Q} (dvd : a ∣ b) : Q.1 b ≤ Q.1 a := by
    obtain ⟨c, rfl⟩ := dvd
    simpa using mul_le_of_le_one_right' (sp_subset_ring Q c.2)
  by_cases! node : p ∉ M.nodes
  · -- At a smooth point take the lift that vanishes on a uniformiser `u`. The unit `du / θ`
    -- divides `u`.
    obtain empty | hp := (M.branchesAt p).eq_empty_or_nonempty
    · refine ⟨1, 0, by simp [node], by simp, ?_, by simp [empty]⟩
      rintro Q rfl
      exact absurd empty (Set.Nonempty.ne_empty (M.exists_point_eq_sp Q))
    obtain ⟨u, hu⟩ := hM.exists_isBranchUniformizer p
    have transcendental := hu.transcendental hp
    refine ⟨1, coordinateLift d transcendental f, by simp [node], by simp, ?_, fun c hc ↦ ?_⟩
    · rintro Q rfl
      refine valuation_coordinateLift_sub_velocity_le hf.transcendental _ ?_
      rw [← hM.valuation_localDeriv transcendental.diff_ne_zero]
      exact le_of_dvd (hu.isUnit_localDerivation hM hp node).dvd
    · have parameter := c.isSeparating_red (hu c hc)
      simpa using parameter.norm_coordinateLift_lt_one hd (hf _ hc.1).mem_ring
  -- At a node let `m` and `m'` be the critical values of `f`. Take the affine function `ζ f + e`
  -- with the values `dm` and `dm'` at them. Its slope is `ζ = dγ / γ` for `γ = m - m'`.
  obtain ⟨mem, hs⟩ := simple _ node
  obtain ⟨m, m_mem, -, m', ne, equation⟩ :=
    IsBranchUniformizer.exists_node_equation (s := ⟨f, mem⟩) hs hM node
  let γ : W⁰ := ⟨m - m', by simpa [sub_eq_zero] using ne.symm⟩
  let ζ : K := d γ / γ
  let e := d m - ζ * m
  have at_m' : e = d m' - ζ * m' := by
    have slope : ζ * (m - m') = d m - d m' := by simp [ζ, γ, sub_eq_zero, ne.symm]
    linear_combination -slope
  refine ⟨γ, ζ • f + algebraMap K L e, fun _ ↦ (hs.sq_mem_jacobianIdeal hM node equation).2,
    by simp [node], ?_, fun c _ ↦ ?_⟩
  · -- The difference `v` is `ζ y` minus the velocity of `y`, for `y = f - m` and for `y = f - m'`.
    rintro Q rfl
    set v := ζ • f + algebraMap K L e - (velocity d f).1 Q
    have bound (a : K) (value : e = d a - ζ * a) : Q.1 v ≤ Q.1 (f - algebraMap K L a) := by
      set y := f - algebraMap K L a
      have difference : v = ζ • y - (velocity d y).1 Q := by
        simp [v, y, value, Algebra.smul_def]
        ring
      exact difference ▸ Q.1.map_sub_le (Q.valuation_smul_le ζ y) (Q.valuation_coordinateLift_le y)
    -- As `t²` divides `(f - m) (f - m')`, for `t = df / θ`, we get `|v|² ≤ |t|²`.
    rw [← hM.valuation_localDeriv hf.diff_ne_zero, ← sq_le_sq₀ zero_le zero_le]
    calc Q.1 v ^ 2 ≤ Q.1 (f - algebraMap K L m) * Q.1 (f - algebraMap K L m') :=
          (sq _).trans_le (mul_le_mul' (bound m rfl) (bound m' at_m'))
      _ ≤ Q.1 (M.localDeriv (M.sp Q) f) ^ 2 := by simpa using! le_of_dvd equation
  · -- The constant `e` is small.
    rw [add_sub_cancel_left, c.1.norm_algebraMap]
    exact W.valuation.map_sub_lt (hd.valuation_lt_one m m.2)
      (valuation_mul_lt_one (hd.div_mem _) ((W.valuation_lt_one_iff m).1 m_mem))

/-! ### The primitive near a node -/

/-- **The primitive near a node.** On a nodal model let `f` have `df̄ ≠ 0` on the components and be
regular at each node, with a simple zero on both branches. Let the vector field `h d/df` reduce to
`ζ f d/df` on the components through the node `p`, and let `φ (df)ⁿ` be a section of `ωⁿ` near `p`.
Then the primitive of the Lie derivative plus `(n choose 2) ζ φ / f` has the same reductions as the
coefficient `s` of another such section. -/
theorem IsNodal.exists_isLocalSection_norm_liePrimitive_add_sub_lt_one (node : p ∈ M.nodes)
    (hφ : M.IsLocalSection (n • divForm (diff K f)) p φ) {ζ : K} (hζ : ζ ∈ W)
    (small : ∀ c ∈ M.branchesAt p, c.1.norm (h - ζ • f) < 1) :
    ∃ s, M.IsLocalSection (n • divForm (diff K f)) p s ∧ ∀ c ∈ M.branchesAt p,
      c.1.norm (liePrimitive K f n h φ + (n.choose 2 * ζ) • (φ / f) - s) < 1 := by
  -- The sections of `ωⁿ` are the regular multiples of `1 / tⁿ`, where `t = df / θ` is a uniformiser
  -- like `f`.
  obtain ⟨b, -, rfl⟩ := node.nonempty
  obtain ⟨-, hs⟩ := simple _ node
  have ht := hs.localDeriv hM node
  set t := M.localDeriv (M.point b) f
  have generates {ψ : L} :
      ψ * t ^ n ∈ M.point b ↔ M.IsLocalSection (n • divForm (diff K f)) (M.point b) ψ := by
    rw [show ψ * t ^ n = _ from hM.mul_formRatio_pow_eq_div_gen hf,
      CartierDivisor.div_gen_mem_point_iff]
    simp [formRatio_self hf.diff_ne_zero]
  -- On each branch `φ` has a pole of order at most `n`, so the sum `y` has one of smaller order.
  set y := liePrimitive K f n h φ + (n.choose 2 * ζ) • (φ / f)
  have vanishes (c) (hc : c ∈ M.branchesAt (M.point b)) : c.ring.valuation (y * t ^ n) < 1 := by
    have same_size (ψ : L) : c.ring.valuation (ψ * t ^ n) = c.ring.valuation (ψ * f ^ n) := by
      simp [ht.valuation_eq hs hc]
    have pole : φ * f ^ n ∈ c.ring := by
      rw [← c.ring.valuation_le_one_iff, ← same_size, c.ring.valuation_le_one_iff]
      exact point_subset_ring c (hc.2.ge (generates.2 hφ))
    rw [same_size]
    exact c.valuation_liePrimitive_add_mul_pow_lt_one (hs c hc) hζ (small c hc)
      (hφ.integral c hc) pole
  -- So `y tⁿ` is congruent to a function `s` that is regular at the node.
  obtain ⟨s, hs, near⟩ :=
    (hM.sectionsHaveSimplePoles b).exists_norm_sub_lt_one (z := fun _ ↦ y * t ^ n) vanishes
  have regular : s ∈ M.point b := hs.mem_point (by simp)
  have ne := pow_ne_zero n (ht.ne_zero node.nonempty)
  refine ⟨s / t ^ n, generates.1 (by simpa [ne]), fun c hc ↦ ?_⟩
  simpa [sub_div' ne, ht.norm_eq_one hc] using near c hc

/-! ### The trace -/

omit [CharZero (ResidueField W)] hf simple in
/-- Let `s` have a simple zero on both branches of a node. The residues of `ds / s` at the places
above the node add up to two, the number of zeros minus poles of `s` there. -/
theorem IsBranchUniformizer.residueSum_inv_smul_oneOn {s : L} (hs : M.IsBranchUniformizer p s)
    (node : p ∈ M.nodes) : residueSum (diff K s) (s⁻¹ • oneOn {Q | M.sp Q = p}) = 2 := by
  classical
  rw [residueSum_smul_oneOn, finsum_res_inv_smul_diff]
  exact_mod_cast hs.deg_divAt_eq_two hM node

section

variable {ι : Type*} [Fintype ι] {e : Basis ι K (n • divForm (diff K f)).sections}
  {Q : ι → Place K L} (he : M.IsLagrangeBasis e Q) {a : ι → L}
  (ha : ∀ i, ∀ V ∈ M.components, V.norm (a i) < 1) {τ : K}
include he ha

omit hM [CharZero (ResidueField W)] [CharZero K] in
/-- **A bound for corrected traces.** On a stable model let `f` have `df̄ ≠ 0` on the components and
be regular at each node, with a simple zero on both branches. Let `e` be a Lagrange basis of the
regular forms `φ (df)ⁿ`, `n ≥ 1` (an integral basis whose coordinates are values at places). Let the
operator `T` act as `t p` above each closed point `p`, where `t p` reduces to zero if `p` is smooth,
and preserves the sections of `ωⁿ` after reduction if `p` is a node. If the functions `a i` reduce
to zero, the trace of `e i ↦ a i + ⁅T, f⁆ (e i)`, corrected by Tate's residue term
(`Divisor.IsCorrectedTrace`), lies in the maximal ideal of `W`. -/
theorem IsStable.valuation_lt_one_of_isCorrectedTrace (hM : M.IsStable ∅) (hn : 1 ≤ n)
    {T : L →ₗ[K] repartitions K L} {t : Subalgebra W L → L → L}
    (hT : ∀ φ Q, (T φ).1 Q = t (M.sp Q) φ)
    (smooth : ∀ p ∉ M.nodes, ∀ c ∈ M.branchesAt p, ∀ φ ∈ c.1.ring, c.1.norm (t p φ) < 1)
    (keeps : ∀ p ∈ M.nodes, ∀ φ, M.IsLocalSection (n • divForm (diff K f)) p φ →
      ∃ s, M.IsLocalSection (n • divForm (diff K f)) p s ∧
        ∀ c ∈ M.branchesAt p, c.1.norm (t p φ - s) < 1)
    (hτ : (n • divForm (diff K f)).IsCorrectedTrace f (e ·) a T τ) : W.valuation τ < 1 := by
  -- Below the non-special `D` lies a divisor `N` without cohomology on either fibre. Compute the
  -- trace with an operator `π` for `N`.
  obtain ⟨D, le, nonspecial, space_le, D_eq⟩ := hM.exists_nonspecial_sections_le hf hn
  obtain ⟨N, N_le : N ≤ D, top : N.approximable = ⊤, hN : M.HasNoFibreSection N, N_eq⟩ :=
    hM.isNodal.exists_le_without_cohomology hf nonspecial
  obtain ⟨π, hπ, -⟩ := N.exists_isMittagLefflerOperator
  obtain ⟨m, hm, rfl : τ = m.trace + finiteRankTrace (π.commutator f ∘ₗ T)⟩ := hτ π <|
    hπ.of_sections_le top ((Divisor.sections_mono (sup_le N_le le)).trans space_le)
  have finite (Q) (node : M.sp Q ∈ M.nodes) : Q.1 f ≤ 1 := sp_subset_ring Q (simple _ node).1
  -- By the maximum principle `π (fʲ T φ)` is small if `φ` is an integral member of `L((f)_∞ + D)`.
  have estimate {φ} (hφ : φ ∈ M.sections (poles K f + D)) (j : ℕ) :
      ∀ V ∈ M.components, V.norm (π (f ^ j • T φ)) < 1 := by
    rw [← sub_zero (π _)]
    refine hN.norm_sub_lt_one (hπ _ (top.ge trivial)) 0 fun p _ ↦ ?_
    -- Near `p` the function `t p φ` is close to some `s` with few poles.
    obtain ⟨s, poles, close⟩ : ∃ s, (∀ Q, M.sp Q = p → Q.1 (f ^ j * s) ≤ exp (N Q)) ∧
        ∀ c ∈ M.branchesAt p, c.1.norm (t p φ - s) < 1 := by
      replace hφ := isLocalSection_of_mem_sections hφ p
      by_cases! node : p ∉ M.nodes
      · exact ⟨0, by simp, fun c hc ↦ by simpa using smooth p node c hc φ (hφ.integral c hc)⟩
      -- Above a node `f` has no pole, and the divisors `D` and `N` agree with `n div(df)`.
      obtain ⟨s, hs, close⟩ := keeps p node φ <| hφ.mono <| by
        rintro Q rfl
        simp [poles_apply, ← Q.valuation_le_one_iff, finite Q node, D_eq Q node]
      refine ⟨s, ?_, close⟩
      rintro Q rfl
      grw [map_mul, map_pow, finite Q node, one_pow, one_mul, hs.le Q rfl, N_eq Q node,
        D_eq Q node]
    -- So `fʲ (t p φ - s)` has the polar parts of `fʲ T φ` above `p`, and it is small.
    refine ⟨f ^ j * (t p φ - s), fun Q hQ ↦ ?_, fun c hc ↦ ?_⟩
    · simpa [hT, hQ, mul_sub, -map_mul] using poles Q hQ
    · simpa [-map_mul] using c.1.norm_mul_lt_one (pow_mem (hf _ hc.1).mem_ring j) (close c hc)
  -- So both traces are small: `f e i`, `e i` and the values of `⁅π, f⁆` lie in `L((f)_∞ + D)`.
  have matrix : W.valuation m.trace < 1 := he.valuation_trace_lt_one fun i V hV ↦ by
    obtain ⟨bounded, mem⟩ := mem_sections.1 (he.mem_sections i)
    have product : f * e i ∈ M.sections (poles K f + D) := mem_sections.2
      ⟨Divisor.mul_mem_sections (mem_sections_poles f) (Divisor.sections_mono le bounded),
        fun V hV ↦ mul_mem (hf V hV).mem_ring (mem V hV)⟩
    have self : (e i).1 ∈ M.sections (poles K f + D) := mem_sections.2
      ⟨Divisor.sections_mono (le_add_of_nonneg_of_le (poles_nonneg f) le) bounded, mem⟩
    have first : V.norm (π (T (f * e i))) < 1 := by simpa using estimate product 0 V hV
    have second : V.norm (π (f • T (e i))) < 1 := by simpa using estimate self 1 V hV
    rw [← hm, commutator_apply, map_sub]
    exact V.norm.map_add_lt (ha i V hV) (V.norm.map_sub_lt first second)
  have correction : W.valuation (finiteRankTrace (π.commutator f ∘ₗ T)) < 1 := by
    refine M.valuation_finiteRankTrace_lt_one (fun _ ↦ Divisor.sections_mono
      (add_le_add_right N_le _) (hπ.commutator_mem (top.ge trivial) (top.ge trivial)))
      fun φ hφ V hV ↦ ?_
    have first : V.norm (π (f • T φ)) < 1 := by simpa using estimate hφ 1 V hV
    have second : V.norm (π (T φ)) < 1 := by simpa using estimate hφ 0 V hV
    exact V.norm.map_sub_lt first (V.norm_mul_lt_one (hf V hV).mem_ring second)
  exact W.valuation.map_add_lt matrix correction

omit hM in
/-- **Only the nodes contribute to the trace.** In the same setting let the repartition `α` be `h p`
above each closed point `p`, and let the vector field `h p d/df` reduce to `ζ p f d/df` near `p`,
with `ζ p = 0` at smooth points. Take `e i (df)ⁿ` to `a i (df)ⁿ` plus its Lie derivative along these
fields. The trace of this map, corrected by Tate's residue term (`IsVectorFieldTrace`), is
congruent to `(n choose 2) ∑ 2 ζ p` modulo the maximal ideal of `W`. The sum is over the nodes, and
the factor `2` counts the zeros of `f` above a node. -/
theorem IsStable.valuation_trace_sub_sum_nodes_lt_one (hM : M.IsStable ∅) (hn : 1 ≤ n)
    {h : Subalgebra W L → L} {ζ : Subalgebra W L → K} (hζ : ∀ p, ζ p ∈ W)
    (small : ∀ p, ∀ c ∈ M.branchesAt p, c.1.norm (h p - ζ p • f) < 1)
    (smooth : ∀ p ∉ M.nodes, ζ p = 0) {α : repartitions K L} (hα : ∀ Q, α.1 Q = h (M.sp Q))
    (hτ : IsVectorFieldTrace f n (e ·) a α τ) :
    W.valuation (τ - n.choose 2 * ∑ p ∈ M.finite_nodes.toFinset, ζ p * 2) < 1 := by
  -- Add `β = (n choose 2) ζ p / f` to the primitive above each node `p`. By Tate's formula this
  -- subtracts the sum from the trace.
  classical
  have nodal := hM.isNodal
  let β := ∑ p ∈ M.finite_nodes.toFinset, (n.choose 2 * ζ p) • f⁻¹ • oneOn {Q | M.sp Q = p}
  have residues :
      residueSum (diff K f) β = n.choose 2 * ∑ p ∈ M.finite_nodes.toFinset, ζ p * 2 := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have node : p ∈ M.nodes := by simpa using hp
    rw [map_smul, (simple p node).2.residueSum_inv_smul_oneOn nodal node, smul_eq_mul, mul_assoc]
  let T := liePrimitiveMap K f n α + smulRight .id β
  -- At the places above `p` the repartition `T φ` is the function `t p φ`.
  let t (p φ) := liePrimitive K f n (h p) φ + (n.choose 2 * ζ p) • (φ / f)
  have hT (φ Q) : (T φ).1 Q = t (M.sp Q) φ := by
    by_cases node : M.sp Q ∈ M.nodes <;> simp [T, t, β, hα, node, smooth, div_eq_mul_inv]
  -- It reduces to zero at the smooth points, and preserves the sections of `ωⁿ` at the nodes.
  have zero (p) (hp : p ∉ M.nodes) (c) (hc : c ∈ M.branchesAt p) (φ) (hφ : φ ∈ c.1.ring) :
      c.1.norm (t p φ) < 1 := by
    simpa [t, smooth p hp] using (hf _ hc.1).norm_liePrimitive_lt_one (small p c hc) hφ
  rw [← residues]
  exact hM.valuation_lt_one_of_isCorrectedTrace hf simple he ha hn hT zero
    (fun p node φ hφ ↦ nodal.exists_isLocalSection_norm_liePrimitive_add_sub_lt_one hf simple node
      hφ (hζ p) (small p)) (hτ.add_smulRight β)

end

omit [CharZero (ResidueField W)] [CharZero K] simple in
/-- On a nodal model let `f` have `df̄ ≠ 0` on the components. If the forms `e i (df)ⁿ` span the
sections of `ωⁿ`, then their coefficients against `(dx)ⁿ` span the integral forms in the coordinate
`x`. -/
theorem IsNodal.canonicalBall_eq_span {x : L} (hx : diff K x ≠ 0) {ι : Type*} [Fintype ι]
    {e : ι → L} (spans : M.sections (n • divForm (diff K f)) = .span W (.range e)) :
    canonicalBall W x n = .span W (.range (e · * derivation K x f ^ n)) := by
  -- The equations `∑ c i e i = φ (dx/df)ⁿ` and `∑ c i e i (df/dx)ⁿ = φ` are equivalent.
  have ne : derivation K f x ≠ 0 := derivation_ne_zero hf.diff_ne_zero hx
  have inverse : derivation K x f = (derivation K f x)⁻¹ := (inv_formRatio hx hf.diff_ne_zero).symm
  ext φ
  simp [← hM.mul_mem_sections_iff hx hf, spans, Submodule.mem_span_range_iff_exists_fun, inverse,
    ← smul_mul_assoc, ← Finset.sum_mul, mul_inv_eq_iff_eq_mul₀, ne, -Algebra.smul_mul_assoc]

omit hM hf simple in
/-- **Mumford's relation at a place.** Let `d` be logarithmic, `x` nonconstant and the genus at
least two. On a stable model there are a constant `σ`, and for each node a constant `c ≠ 0` in the
square of its Jacobian ideal, with the following property. For `n ≥ 1` the integral forms `φ (dx)ⁿ`
(`canonicalBall`) have a basis `q` over `W` whose corrected trace `τ` (`IsCorrectedLieTrace`) makes
`τ + (6 n² - 6 n + 1) σ` congruent to `(n choose 2) ∑ dc / c` modulo the maximal ideal of `W`.
For `d = t d/dt` this sum reduces to `∑ ord c`, which is at least the total thickness of the nodes,
the boundary term of Mumford's formula; equality is not stated. -/
theorem IsStable.mumford_relation_at_place (hM : M.IsStable ∅) (hg : 2 ≤ genus K L)
    (hd : W.IsLogDerivation d) {x : L} (hx : Transcendental K x) :
    ∃ (σ : K) (c : Subalgebra W L → W⁰),
      (∀ p ∈ M.nodes, algebraMap W p (c p) ∈ M.jacobianIdeal p ^ 2) ∧
      ∀ n ≥ 1, ∃ (r : ℕ) (q : Fin r → L), IsPluricanonicalBasis K x n q ∧
        canonicalBall W x n = .span W (.range q) ∧ ∀ τ, IsCorrectedLieTrace n d q τ hx →
        W.valuation (τ + mumfordNumber n * σ -
          n.choose 2 * ∑ p ∈ M.finite_nodes.toFinset, d (c p) / c p) < 1 := by
  -- Take a function `f` that is a uniformiser at the nodes, and near each point `p` an adapted
  -- lift of `d`. It takes `f` to `h p`.
  have nodal := hM.isNodal
  obtain ⟨f, cut : M.IsNormalizationAlong f, uniformizer⟩ :=
    nodal.exists_isNormalizationAlong_uniformizer_at M.finite_nodes 0
  have simple (p) (node : p ∈ M.nodes) : f ∈ p ∧ M.IsBranchUniformizer p f := by
    have order : M.IsBranchUniformizer p f := by simpa using (uniformizer p node).1
    obtain ⟨b, hb, rfl⟩ := node.nonempty
    have vanishes : b.ring.valuation f < 1 := b.valuation_lt_one_of_ord_pos (order b ⟨hb, rfl⟩).ge
    exact ⟨cut.mem_localRing (b.ring.nonunits_subset vanishes), order⟩
  have hf : M.IsSeparatingOnComponents f := cut.isSeparatingOnComponents
  choose γ h jacobian one no_pole small using nodal.exists_lift_near_euler hf simple hd
  -- The field `h p d/df` reduces to `ζ p f d/df` near `p`, and `ζ p = 0` at the smooth points.
  let ζ (p) : K := d (γ p) / γ p
  replace small : ∀ p, ∀ c ∈ M.branchesAt p, c.1.norm (h p - ζ p • f) < 1 := small
  have smooth (p) (hp : p ∉ M.nodes) : ζ p = 0 := by simp [ζ, one p hp]
  -- The field `α` that is `h p d/df` above `p` is the velocity plus regular fields `r d/df`.
  have regular (Q : Place K L) :
      Q.1 (h (M.sp Q) - (velocity d f).1 Q) ≤ exp ((-divForm (diff K f)) Q) := by
    simpa using no_pole _ Q rfl
  let r : repartitions K L := ⟨_, (-divForm (diff K f)).mem_repartitions regular⟩
  let α := velocity d f + r
  have hα (Q) : α.1 Q = h (M.sp Q) := by simp [α, r]
  -- Passing from `x` to `f` and adding `r` both add multiples of Mumford's number to the trace.
  obtain ⟨σ, change⟩ := exists_isCorrectedLieTrace_change_coordinate d hf.transcendental hx
  obtain ⟨σ', anomaly⟩ := exists_isCorrectedTrace_of_regular hf.transcendental hg (r := r) regular
  refine ⟨σ + σ', (γ · ^ 2), jacobian, fun n hn ↦ ?_⟩
  -- Take a Lagrange basis `e` of the integral forms `φ (df)ⁿ`, and write it in the coordinate `x`.
  let D := n • divForm (diff K f)
  obtain ⟨e, Q, he : M.IsLagrangeBasis e Q, -⟩ :=
    M.exists_isLagrangeBasis D (p := ⊤) (by simp [exists_sp_eq_point])
  have basis : IsPluricanonicalBasis K f n (e ·) := e.isPluricanonicalBasis
  refine ⟨_, (e · * derivation K x f ^ n), basis.of_coordinate hf.diff_ne_zero hx.diff_ne_zero,
    nodal.canonicalBall_eq_span hf hx.diff_ne_zero he.sections_eq_span, fun τ hτ ↦ ?_⟩
  let a (i) := coordinateLift d hf.transcendental (e i)
  have trace_velocity : IsVectorFieldTrace f n (e ·) a (velocity d f)
      (τ + mumfordNumber n * σ) := change n _ _ τ basis hτ
  have trace_r : IsVectorFieldTrace f n (e ·) 0 r (mumfordNumber n * σ') :=
    anomaly n hn _ _ basis
  have trace : IsVectorFieldTrace f n (e ·) a α (τ + mumfordNumber n * (σ + σ')) := by
    simpa [α, mul_add, add_assoc, ← map_add] using trace_velocity.add trace_r
  -- The lift of `d` that vanishes on `f` is small, so only the nodes contribute, each `2 dγ / γ`.
  have lift_small (i V) (hV : V ∈ M.components) : V.norm (a i) < 1 :=
    (hf V hV).norm_coordinateLift_lt_one hd ((mem_sections.1 (he.mem_sections i)).2 V hV)
  have log_sq (c : K) : d (c ^ 2) / c ^ 2 = d c / c * 2 := by simp [field]
  simp only [SubmonoidClass.coe_pow, log_sq]
  exact hM.valuation_trace_sub_sum_nodes_lt_one hf simple he lift_small hn
    (fun _ ↦ hd.div_mem _) small smooth hα trace

end Model

end Curve
