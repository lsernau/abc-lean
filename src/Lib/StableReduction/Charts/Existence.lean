import Lib.NodalModel.MonicPlane
import Lib.StableReduction.Charts.Adjoint
import Lib.StableReduction.Charts.Coordinates

/-!
# A nodal model is locally a plane curve

This file projects a nodal model `M` of a curve to a plane curve `G(x, y) = 0` that is smooth or has
an ordinary double point at the image of a given closed point `p`. Here `L / K` is a function field,
`K` is algebraically closed, and `W` is a valuation ring of `K` of residue characteristic zero. A
*branch* is a point of the normalised special fibre. The function `x` is a finite morphism
`M → ℙ¹_W`, and `x - a` has simple zeros on the branches through `p` and vanishes at no other node.

Choose `y` with distinct values at the zeros of `x - a` on the special fibre, and with two different
slopes at `p` if this is a node. Each value is a root of the reduction of `G(a, Y)`, at least as
often as `x - a` vanishes there. These orders add up to `deg x ≥ deg G`, so `x` and `y` generate
`L`, and the root at `p` is simple or, at a node, double (`IsNodal.exists_isMonicPlaneModel`).
`Families.Polarization` uses this to cover a stable model by plane charts.
-/

open IsLocalRing FunctionField IntermediateField Polynomial WithZero
open scoped Polynomial.Bivariate
open Polynomial.Bivariate (derivX)

/-- Let `n p` be lower bounds for the multiplicities of distinct roots `w p` of a polynomial. If
they add up to at least its degree, then they add up to the degree and are the multiplicities. -/
theorem Polynomial.eq_rootMultiplicity_of_le {F ι : Type*} [Field F] {g : F[X]} {B : Finset ι}
    {w : ι → F} {n : ι → ℤ} (distinct : Set.InjOn w B)
    (le : ∀ p ∈ B, n p ≤ g.rootMultiplicity (w p)) (degree : g.natDegree ≤ ∑ p ∈ B, n p) :
    g.natDegree = ∑ p ∈ B, n p ∧ ∀ p ∈ B, n p = g.rootMultiplicity (w p) := by
  classical
  have roots : ∑ p ∈ B, (g.rootMultiplicity (w p) : ℤ) ≤ g.natDegree := calc
    _ = ↑(∑ t ∈ B.image w, g.roots.count t) := by simp [Finset.sum_image distinct]
    _ ≤ _ := by
      grw [Finset.sum_le_sum_of_ne_zero (t := g.roots.toFinset) (by simp [-count_roots]),
        Multiset.toFinset_sum_count_eq, card_roots']
  have sum_le := Finset.sum_le_sum le
  exact ⟨by omega, (Finset.sum_eq_sum_iff_of_le le).1 (by omega)⟩

namespace Curve

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-! ### Places above a point `(a, e)` of a plane curve

Write `E H` for the function `H(a + u, e + v)`, `ev H` for its value `H(a, e)`, and `μ` for the
multiplicity of `e` as a root of `G(a, Y)`. -/

section Plane

variable {P : Place K L} {G : K[X][Y]} {a e : K} {u v : L}

local notation "E" => aevalAeval (algebraMap K L a + u) (algebraMap K L e + v)
local notation "ev" => evalEval a e
local notation "μ" => rootMultiplicity e (Polynomial.map (evalRingHom a) G)

variable (a e) in
/-- A monic polynomial has the form `G = (Y - e) ^ μ q(Y) + (X - a) A(X, Y)` with `q(e) ≠ 0`. -/
theorem exists_eq_pow_mul_add_mul (monic : G.Monic) : ∃ (q : K[X]) (A : K[X][Y]),
    q.eval e ≠ 0 ∧ G = (Y - C (C e)) ^ μ * q.map C + C (X - C a) * A := by
  let g := G.map (evalRingHom a)
  obtain ⟨q, g_eq, not_dvd⟩ : ∃ q, g = (X - C e) ^ μ * q ∧ ¬X - C e ∣ q :=
    g.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (monic.map _).ne_zero e
  obtain ⟨A, G_eq⟩ : C (X - C a) ∣ G - g.map C :=
    (C_dvd_iff_dvd_coeff ..).2 (by simp [g, dvd_iff_isRoot])
  exact ⟨q, A, mt dvd_iff_isRoot.2 not_dvd, by simpa [g_eq] using eq_add_of_sub_eq' G_eq⟩

variable (P G a e u v) in
/-- The place `P` lies above the point `(a, e)` of the plane curve `G(X, Y) = 0`, whose coordinate
functions are `a + u` and `e + v`. So `P` is a branch of the plane curve through this point. -/
structure Place.IsAbove : Prop where
  /-- The first coordinate has the value `a`: the function `u` vanishes at `P`. -/
  vanishes_fst : P.1 u < 1
  /-- The second coordinate has the value `e`: the function `v` vanishes at `P`. -/
  vanishes_snd : P.1 v < 1
  /-- The coordinates satisfy the equation `G(a + u, e + v) = 0`. -/
  root : E G = 0

namespace Place.IsAbove

variable (h : P.IsAbove G a e u v)
include h

/-- The function `H(a + u, e + v)` has the value `H(a, e)`. -/
theorem mem_fibre (H : K[X][Y]) : P ∈ fibre K (E H) (ev H) := by
  apply aevalAeval_mem_fibre <;> simp [Curve.mem_fibre, h.vanishes_fst, h.vanishes_snd]

theorem valuation_lt_one_iff (H : K[X][Y]) : P.1 (E H) < 1 ↔ ev H = 0 :=
  P.valuation_lt_one_iff_of_mem_fibre (h.mem_fibre H)

theorem valuation_eq_one {H : K[X][Y]} (ne : ev H ≠ 0) : P.1 (E H) = 1 :=
  fibre.valuation_eq_one (h.mem_fibre H) ne

/-- Let `G = (Y - e) ^ m q(Y) + (X - a) A` with `q(e) ≠ 0`, and let `v` have the order `n ≠ 0`. Then
the cofactor `A` has the order `m n - ord u` at `P`. This compares the orders of the coordinates
with `m`. -/
theorem valuation_cofactor_eq {m : ℕ} {q : K[X]} {A : K[X][Y]} (unit : q.eval e ≠ 0)
    (eq : G = (Y - C (C e)) ^ m * q.map C + C (X - C a) * A) {n : ℤ} (hv : P.ord v = n)
    (hn : n ≠ 0) : P.1 (E A) = exp (P.ord u - m * n) := by
  have on_curve : u * E A = -(v ^ m * E (q.map C)) :=
    eq_neg_of_add_eq_zero_right (by simpa [eq] using h.root)
  have size : P.1 u * P.1 (E A) = exp (-(m * n)) := by
    rw [← map_mul, on_curve, P.1.map_neg, map_mul,
      h.valuation_eq_one (H := q.map C) (by simpa [evalEval_map_C])]
    simp [P.valuation_eq_exp_neg_ord (P.transcendental_of_ord_ne_zero (hv.trans_ne hn)).ne_zero,
      hv, ← exp_nsmul]
  have u_ne : u ≠ 0 := P.1.ne_zero_iff.1 (left_ne_zero_of_mul (size.trans_ne exp_ne_zero))
  rwa [P.valuation_eq_exp_neg_ord u_ne, exp_neg, inv_mul_eq_iff_eq_mul₀ exp_ne_zero, ← exp_add]
    at size

/-- **Taylor's formula to first order.** If `H` vanishes at `(a, e)`, then `H - H_X u - H_Y v` has a
multiple zero at `P`, where the derivatives are taken at `(a, e)`. -/
theorem valuation_sub_linear_lt {H : K[X][Y]} (zero : ev H = 0) :
    P.1 (E H - ev (derivX H) • u - ev H.derivative • v) < exp (-1) := by
  -- Write `H = A (X - a) + B (Y - e)`. The difference is `(A - A(a, e)) u + (B - B(a, e)) v`.
  obtain ⟨A, B, rfl⟩ : ∃ A B, A * C (X - C a) + B * (Y - C (C e)) = H :=
    Ideal.mem_span_pair.1 (mem_span_C_X_sub_C_X_sub_C_iff_eval_eval_eq_zero.2 zero)
  have term (H) {w} (hw : P.1 w < 1) : P.1 ((E H - algebraMap K L (ev H)) * w) < exp (-1) := by
    grw [map_mul, P.valuation_le_exp_neg_one hw]
    exact mul_lt_of_lt_one_left exp_pos (h.mem_fibre H)
  simpa [evalEval_C, Algebra.smul_def, sub_mul, sub_sub, add_sub_add_comm] using
    P.1.map_add_lt (term A h.vanishes_fst) (term B h.vanishes_snd)

variable (monic : G.Monic)
include monic

/-- Let `G` be monic in `Y`. If `v` has a simple zero at `P`, the order of `u` is at most the
multiplicity of `e` as a root of `G(a, Y)`. If they are equal, then `G_X(a, e) ≠ 0`. -/
theorem ord_le_rootMultiplicity (simple : P.ord v = 1) :
    P.ord u ≤ μ ∧ (P.ord u = μ → ev (derivX G) ≠ 0) := by
  -- In `G = (Y - e) ^ μ q + (X - a) A` the function `A` has the order `μ - ord u` and the value
  -- `G_X`.
  obtain ⟨q, A, unit, eq⟩ := exists_eq_pow_mul_add_mul a e monic
  have size : P.1 (E A) = exp (P.ord u - μ) := by
    rw [h.valuation_cofactor_eq unit eq simple one_ne_zero, mul_one]
  have value : ev (derivX G) = ev A := by simpa [evalEval_C] using congr(ev (derivX $eq))
  have regular : P.1 (E A) ≤ 1 := fibre.valuation_le_one (h.mem_fibre A)
  rw [value, Ne, ← h.valuation_lt_one_iff]
  rw [size, ← exp_zero] at regular ⊢
  exact ⟨sub_nonpos.1 (exp_le_exp.1 regular), fun eq ↦ by simp [eq]⟩

/-- Let `G` be monic in `Y`. The number `e` is a root of `G(a, Y)`. If it is a simple root, then
`G_Y` is a unit at `P`. -/
theorem one_le_rootMultiplicity : 1 ≤ μ ∧ (μ = 1 → P.1 (E G.derivative) = 1) := by
  have ne : G.map (evalRingHom a) ≠ 0 := (monic.map _).ne_zero
  have root : (G.map (evalRingHom a)).IsRoot e := by
    simp [map_evalRingHom_eval, ← h.valuation_lt_one_iff, h.root]
  refine ⟨(rootMultiplicity_pos ne).2 root, fun simple ↦ h.valuation_eq_one fun zero ↦ ?_⟩
  exact simple.not_gt ((one_lt_rootMultiplicity_iff_isRoot ne).2
    ⟨root, by simpa [map_evalRingHom_eval]⟩)

/-- **Two tangents make a node.** Let `G` be monic in `Y`, and let `Q` be a second place above
`(a, e)`, possibly of another component of the plane curve. Let `u` have simple zeros at both, and
`v` a double zero at `P` and a simple one at `Q`. Then `e` is a multiple root of `G(a, Y)`. If it is
a double root, then `G_Y` has a simple zero at `P` and the Hessian is a unit. -/
theorem two_le_rootMultiplicity {F : Type} [Field F] [Algebra K F] {Q : Place K F} {u' v' : F}
    (h' : Q.IsAbove G a e u' v')
    (hu : P.ord u = 1) (hv : P.ord v = 2) (hu' : Q.ord u' = 1) (hv' : Q.ord v' = 1) :
    2 ≤ μ ∧ (μ = 2 →
      P.1 (E G.derivative) = exp (-1) ∧ P.1 (E (Algebra.hessian K ![C X, Y] G)) = 1) := by
  -- In `G = (Y - e) ^ μ q + (X - a) A` the function `A` has the order `2 μ - 1` at `P`, so it
  -- vanishes at `(a, e)`. Its order `μ - 1` at `Q` is then positive.
  obtain ⟨q, A, unit, eq⟩ := exists_eq_pow_mul_add_mul a e monic
  have size : P.1 (E A) = exp (1 - μ * 2 : ℤ) := by
    rw [h.valuation_cofactor_eq unit eq hv two_ne_zero, hu]
  have size' := h'.valuation_cofactor_eq unit eq hv' one_ne_zero
  rw [hu'] at size'
  have root : 1 ≤ μ := (h.one_le_rootMultiplicity monic).1
  have zero : ev A = 0 := by
    rw [← h.valuation_lt_one_iff, size, ← exp_zero, exp_lt_exp]
    omega
  have multiple : 2 ≤ μ := by
    rw [← h'.valuation_lt_one_iff, size', ← exp_zero, exp_lt_exp] at zero
    omega
  refine ⟨multiple, fun double ↦ ?_⟩
  rw [double] at eq size size'
  -- At `P` the tangent is horizontal: a zero of `H` is simple if `H_X(a, e) ≠ 0`.
  have simple {H} (zero : ev H = 0) (ne : ev (derivX H) ≠ 0) : P.1 (E H) = exp (-1) := by
    have first : P.1 (ev (derivX H) • u) = exp (-1) :=
      P.valuation_eq_exp_neg_one_of_ord_eq_one (by rwa [P.ord_smul ne])
    have second : P.1 (ev H.derivative • v) < exp (-1) := by
      grw [P.valuation_smul_le, P.valuation_eq_exp_neg_ord (by grind [P.1.ord_zero]), hv]
      decide
    have rest : P.1 (E H - ev (derivX H) • u) < exp (-1) := by
      simpa only [sub_add_cancel] using P.1.map_add_lt (h.valuation_sub_linear_lt zero) second
    rw [P.1.map_eq_of_sub_lt (rest.trans_eq first.symm), first]
  -- For `μ = 2` the zero of `A` is triple at `P` and simple at `Q`, so `A_X = 0` and `A_Y ≠ 0`.
  have A_X : ev (derivX A) = 0 := by_contra fun ne ↦ size.trans_ne (by simp) (simple zero ne)
  have A_Y : ev A.derivative ≠ 0 := fun A_Y ↦
    size'.not_lt (by simpa [A_X, A_Y] using h'.valuation_sub_linear_lt zero)
  -- So `G_XY = A_Y` is not zero at `(a, e)`, while `G_Y` and `G_XX = 2 A_X` are.
  have G_Y : ev G.derivative = 0 := by simp [eq, derivative_pow, evalEval_C]
  have G_XX : ev (derivX (derivX G)) = 0 := by simp [eq, A_X, evalEval_C]
  have G_XY : ev (derivX G.derivative) = ev A.derivative := by simp [eq, derivative_pow, evalEval_C]
  have hessian_ne : ev (Algebra.hessian K ![C X, Y] G) ≠ 0 := by
    simp [hessian_bivariate, G_XX, G_XY, A_Y]
  exact ⟨simple G_Y (G_XY.trans_ne A_Y), h.valuation_eq_one hessian_ne⟩

end Place.IsAbove

end Plane

/-! ### Counting zeros and roots -/

variable [IsAlgClosed K] [IsFunctionField K L] {W : ValuationSubring K} {M : Model W L}
  {b : Branch W L} {x y : L} {a e : W} {G : W[X][Y]}

local notation "κ" => ResidueField W
local notation "ι" => algebraMap W L
local notation "π" => mapRingHom (algebraMap W κ)

section Reduction

variable (hx : b.ring.valuation (x - algebraMap W L a) < 1)
  (hy : b.ring.valuation (y - algebraMap W L e) < 1)
include hx hy
omit [IsAlgClosed K] [IsFunctionField K L]

/-- If `u = x - a` and `v = y - e` vanish on a branch, the reduction of `H(x, y)` on its component
is `H̄(ā + ū, ē + v̄)`. Here a bar denotes reduction. -/
theorem Branch.red_aevalAeval (H : W[X][Y]) : b.1.red (aevalAeval x y H) =
    aevalAeval (algebraMap κ _ (residue W a) + b.1.red (x - ι a))
      (algebraMap κ _ (residue W e) + b.1.red (y - ι e)) (H.map π) := by
  replace hx : x ∈ b.1.ring := b.ring_le_component_ring (b.liesOver.mem_of_valuation_sub_lt_one hx)
  replace hy : y ∈ b.1.ring := b.ring_le_component_ring (b.liesOver.mem_of_valuation_sub_lt_one hy)
  -- Reduction commutes with evaluation, and `x̄ = ā + ū`, `ȳ = ē + v̄`.
  have commutes : b.1.red (aevalAeval x y H) = aevalAeval (b.1.red x) (b.1.red y) H := by
    have values : ![b.1.red x, b.1.red y] = fun i ↦ b.1.red (![x, y] i) := by simp [funext_iff]
    simp only [← Bivariate.aeval_equivMvPolynomial, values]
    exact b.1.isAlgHomOn_red.map_aeval (Fin.forall_fin_two.2 ⟨hx, hy⟩) _
  rw [commutes, Bivariate.aevalAeval_map_algebraMap]
  simp only [b.1.red_sub_algebraMap hx, b.1.red_sub_algebraMap hy, add_sub_cancel]

/-- If `G(x, y) = 0`, a branch on which `x - a` and `y - e` vanish is a place above the point
`(ā, ē)` of the reduced plane curve. -/
theorem Branch.isAbove (root : aevalAeval x y G = 0) :
    b.2.IsAbove (G.map π) (residue W a) (residue W e) (b.1.red (x - ι a)) (b.1.red (y - ι e)) where
  vanishes_fst := (b.valuation_lt_one_iff.1 hx).2
  vanishes_snd := (b.valuation_lt_one_iff.1 hy).2
  root := by rw [← b.red_aevalAeval hx hy, root, b.1.isAlgHomOn_red.map_zero]

end Reduction

namespace Model

/-- Let `M` be the normalisation of `ℙ¹_W` along `x`. Then the degree of `x` is the number of zeros
of `x - a` on the branches of the special fibre (the places of its components), counted with
multiplicity. They are grouped by their closed points, the specialisations `B` of the places where
`x = a`. -/
theorem IsNormalizationAlong.finrank_eq_sum_ord (cut : M.IsNormalizationAlong x)
    {B : Finset (Subalgebra W L)} (hB : B = M.sp '' fibre K x a) :
    Module.finrank K⟮x⟯ L = ∑ p ∈ B, ∑ᶠ d ∈ M.branchesAt p, d.ord (x - ι a) := by
  -- Each zero of `u = x - a` specialises to a point of `B`, and no pole does.
  classical
  let u := x - algebraMap K L a
  replace cut : M.IsNormalizationAlong u := cut.sub_algebraMap a
  have zeros : (div K u)⁺ = ∑ p ∈ B, M.divAt p u := by
    ext Q
    have above (pos : 0 < Q.ord u) : M.sp Q ∈ B := hB.ge ⟨Q, Q.valuation_lt_one_of_ord_pos pos, rfl⟩
    have no_pole (mem : M.sp Q ∈ B) : 0 ≤ Q.ord u :=
      (hB.le mem).elim fun _ ⟨zero, eq⟩ ↦ ord_nonneg_of_mem_sp (eq.le (cut.mem_sp zero))
    have coefficient : max (Q.ord u) 0 = if M.sp Q ∈ B then Q.ord u else 0 := by grind
    simpa [posPart_def, divAt, Finsupp.filter_apply] using coefficient
  -- Above each point the zeros are counted on the branches.
  rw [← deg_posPart_div_sub_algebraMap, zeros, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦
    deg_divAt fun d hd ↦ (cut.mem_components_iff.1 hd.1).isUnitIn

variable (hM : M.IsNodal) (hb : b.1 ∈ M.components)
  (simple : M.IsBranchUniformizer (M.point b) (x - algebraMap W L a))
include hM hb simple

open Classical in
/-- **The plane curve at one point.** Let `G` be monic in `Y`, with `G(x, y) = 0`. On the branches
through a closed point let `x - a` have simple zeros, and `y - e` a double zero on the branch `b`
and a simple zero on any other. Then the number `n` of these zeros of `x - a` is at most the
multiplicity `μ` of `e` as a root of the reduction of `G(a, Y)`.

If `n = μ`, the plane curve has the same singularity as the model: at a smooth point `G_Y` is a unit
on `b`, and at a node `G_Y` has a simple zero on `b` and the Hessian of `G` is a unit. -/
theorem IsNodal.finsum_ord_le_rootMultiplicity (root : aevalAeval x y G = 0) (monic : G.Monic)
    (order : ∀ d ∈ M.branchesAt (M.point b), d.ord (y - ι e) = if d = b then 2 else 1) :
    let n := ∑ᶠ d ∈ M.branchesAt (M.point b), d.ord (x - ι a)
    let μ := ((G.map π).map (evalRingHom (residue W a))).rootMultiplicity (residue W e)
    n ≤ μ ∧ (μ = n →
      b.redValuation (aevalAeval x y G.derivative) = exp (if M.point b ∈ M.nodes then -1 else 0) ∧
      (M.point b ∈ M.nodes →
        b.redValuation (aevalAeval x y (Algebra.hessian W ![C X, Y] G)) = 1)) := by
  -- The branches through the point are places above the point `(a, e)` of the reduced plane curve.
  have hx (d) (hd : d ∈ M.branchesAt (M.point b)) : d.ring.valuation (x - ι a) < 1 :=
    d.valuation_lt_one_of_ord_pos (simple d hd).ge
  have hy (d) (hd : d ∈ M.branchesAt (M.point b)) : d.ring.valuation (y - ι e) < 1 :=
    d.valuation_lt_one_of_ord_pos (by grind)
  have above (d) (hd) := Branch.isAbove (hx d hd) (hy d hd) root
  have mem : b ∈ M.branchesAt (M.point b) := ⟨hb, rfl⟩
  simp only [Branch.redValuation, b.red_aevalAeval (hx b mem) (hy b mem),
    ← derivative_map, ← hessian_map, finsum_mem_congr rfl simple]
  by_cases node : M.point b ∈ M.nodes
  · -- At a node there is one other branch `d`, so `n = 2`.
    obtain ⟨d, hd, ne⟩ := node.exists_ne b
    have double : b.ord (y - ι e) = 2 := (order b mem).trans (ite_eq_left rfl)
    have single : d.ord (y - ι e) = 1 := (order d hd).trans (ite_eq_right ne)
    simp only [hM.branchesAt_eq hb hd ne, finsum_mem_pair ne.symm, node, ite_true, true_imp_iff]
    exact mod_cast (above b mem).two_le_rootMultiplicity (monic.map _) (above d hd) (simple b mem)
      double (simple d hd) single
  · -- At a smooth point `b` is the only branch, so `n = 1`.
    simp only [branchesAt_eq_singleton hb node, finsum_mem_singleton, node, ite_false, exp_zero,
      false_imp_iff, and_true]
    exact mod_cast (above b mem).one_le_rootMultiplicity (monic.map _)

open Classical in
/-- **A nodal model is locally a plane curve.** Let `x` be a finite morphism `M → ℙ¹_W` such that
`x - a` has simple zeros on the branches through the point of the branch `b`, and no place where
`x = a` specialises to another node. There is a plane model `G(x, y) = 0` over `W`, monic in `y`,
such that either `G_Y` is a unit on `b`, or `b` is a branch of a node, `G_Y` has a simple zero on
`b` and the Hessian of `G` is a unit. -/
theorem IsNodal.exists_isMonicPlaneModel [CharZero κ] (cut : M.IsNormalizationAlong x)
    (nodes : M.sp '' fibre K x a ∩ M.nodes ⊆ {M.point b}) :
    ∃ (y : L) (G : K[X][Y]) (hG : IsMonicPlaneModel G x y),
      G ∈ lifts (mapRingHom (algebraMap W K)) ∧
      b.redValuation hG.derivY = exp (if M.point b ∈ M.nodes then -1 else 0) ∧
      (M.point b ∈ M.nodes → b.redValuation hG.hessian = 1) := by
  -- Give `y` distinct values `w p` at the points `p ∈ B` where `x - a` vanishes, with a double zero
  -- of `y - w p` on `b` and a simple zero on every other branch.
  obtain ⟨B, hB⟩ : ∃ B : Finset (Subalgebra W L), B = M.sp '' fibre K x a :=
    ((finite_fibre cut.transcendental _).image M.sp).exists_finset_coe
  have zero_iff {d : Branch W L} : d.ring.valuation (x - ι a) < 1 ↔ M.point d ∈ B := by
    simp [cut.valuation_sub_lt_one_iff, ← hB]
  have b_mem : M.point b ∈ B := zero_iff.1 (b.valuation_lt_one_of_ord_pos (simple b ⟨hb, rfl⟩).ge)
  obtain ⟨w, distinct⟩ : ∃ w : Subalgebra W L → ℕ, Set.InjOn w B :=
    Set.countable_iff_exists_injOn.1 B.countable_toSet
  obtain ⟨y, same_poles : ∀ U : ValuationSubring L, U.IsOver W → (y ∈ U ↔ x ∈ U), order⟩ :=
    hM.exists_same_poles_ord_sub_eq cut B.finite_toSet (w ·)
      (r := fun d ↦ if d = b then 2 else 1) (by grind)
  replace order {p} (hp : p ∈ B) (d) (hd : d ∈ M.branchesAt p) :
      d.ord (y - ι (w p)) = if d = b then 2 else 1 := by
    obtain ⟨hd, rfl⟩ := hd
    have regular : x ∈ M.point d :=
      cut.mem_localRing (d.liesOver.mem_of_valuation_sub_lt_one (zero_iff.2 hp))
    exact (order _ hp regular d ⟨hd, rfl⟩).1
  -- As `y` has no other poles than `x`, its monic equation `G` has coefficients in `W`.
  obtain ⟨G, monic, hG⟩ := exists_monic_isIrreducibleEquation cut.transcendental
    fun Q ↦ (same_poles Q.ring fun a ↦ Q.algebraMap_mem_ring a).2
  have G_mem : G ∈ lifts (mapRingHom (algebraMap W K)) :=
    hG.mem_lifts monic fun V hV ↦ (same_poles V.ring V.liesOver.algebraMap_mem).2 hV.mem_ring
  obtain ⟨G, rfl, -, monic'⟩ := lifts_and_natDegree_eq_and_monic G_mem monic
  have root : aevalAeval x y G = 0 :=
    (Bivariate.aevalAeval_map_algebraMap ..).symm.trans hG.aevalAeval_eq_zero
  -- Let `n p` be the number of zeros at `p`, and `m p` the multiplicity of `w p` as a root of the
  -- reduction `g` of `G(a, Y)`. At our point `n ≤ m`, and equality gives the claims on `G`.
  let g := (G.map π).map (evalRingHom (residue W a))
  let n (p) := ∑ᶠ d ∈ M.branchesAt p, d.ord (x - ι a)
  let m (p) : ℤ := g.rootMultiplicity (residue W (w p))
  obtain ⟨n_le, singularity⟩ : n (M.point b) ≤ m (M.point b) ∧ (m (M.point b) = n (M.point b) →
      b.redValuation (aevalAeval x y G.derivative) = exp (if M.point b ∈ M.nodes then -1 else 0) ∧
      (M.point b ∈ M.nodes →
        b.redValuation (aevalAeval x y (Algebra.hessian W ![C X, Y] G)) = 1)) :=
    hM.finsum_ord_le_rootMultiplicity hb simple root monic' (order b_mem)
  -- Every other point lies on one branch `d` only, where `y - w p` has a simple zero.
  have le (p) (hp : p ∈ B) : n p ≤ m p := by
    obtain ⟨d, hd, rfl⟩ : (M.branchesAt p).Nonempty :=
      (hB.le hp).elim fun Q hQ ↦ hQ.2 ▸ M.exists_point_eq_sp Q
    by_cases same : M.point d = M.point b
    · rwa [same]
    have smooth : M.point d ∉ M.nodes := fun node ↦ same (nodes ⟨hB.le hp, node⟩)
    have one : d.ord (y - ι (w (M.point d))) = 1 := by grind [order hp d ⟨hd, rfl⟩]
    have above := d.isAbove (zero_iff.2 hp) (d.valuation_lt_one_of_ord_pos one.ge) root
    simp only [n, branchesAt_eq_singleton hd smooth, finsum_mem_singleton]
    exact (above.ord_le_rootMultiplicity (monic'.map _) one).1
  -- The `n p` add up to `deg x`, which is at least the degree of the minimal polynomial `G(x, Y)`.
  -- So they are the multiplicities, and `G` is a plane model.
  have := finiteDimensional_adjoin cut.transcendental
  have degree : g.natDegree = (minpoly K⟮x⟯ y).natDegree := by
    simp [g, ← hG.map_eq_minpoly monic, Monic.natDegree_map, monic', monic'.map]
  have degree_le : g.natDegree ≤ Module.finrank K⟮x⟯ L := degree.trans_le (minpoly.natDegree_le y)
  have sum_n : Module.finrank K⟮x⟯ L = ∑ p ∈ B, n p := cut.finrank_eq_sum_ord hB
  obtain ⟨degree_eq, eq⟩ : g.natDegree = ∑ p ∈ B, n p ∧ ∀ p ∈ B, n p = m p :=
    eq_rootMultiplicity_of_le (by simpa [Set.InjOn] using distinct) le (by omega)
  have generate : K⟮x, y⟯ = ⊤ := adjoin_pair_eq_top_iff.2
    ((Field.primitive_element_iff_minpoly_natDegree_eq _ y).2 (by omega))
  refine ⟨y, _, ⟨⟨hG, generate⟩, monic⟩, G_mem, ?_⟩
  simpa only [IsMonicPlaneModel.derivY, IsMonicPlaneModel.hessian, derivative_map, hessian_map,
    Bivariate.aevalAeval_map_algebraMap] using singularity (eq _ b_mem).symm

end Model

end Curve
