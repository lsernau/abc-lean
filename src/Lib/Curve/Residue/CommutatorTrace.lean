import Lib.Curve.Differential.Basis
import Lib.Curve.Residue.Repartition
import Lib.LinearAlgebra.Rank.Basic

/-!
# Corrected traces of differential operators

This file shows how the exponent `6 n² - 6 n + 1` of Mumford's isomorphism arises: it measures how a
trace on the `n`-differentials of a curve depends on the choice of a coordinate.

Let `K/k` be a function field and `π` a Mittag-Leffler operator: a linear map that takes a
repartition (adele) to a function with the same polar parts modulo a divisor `D`, whenever one
exists. Take a map `a + ⁅T, x⁆` from `L(D)` to repartitions, where the values of `⁅T, x⁆` have class
zero in `H¹(D)`. If `a + π ⁅T, x⁆` maps `L(D)` to itself, it has a trace. Adding the trace of the
finite-rank operator `⁅π, x⁆ T` makes it independent of `π` (`Divisor.IsCorrectedTrace`). For a
multiplication `T` this is Tate's formula for residues.

In characteristic zero a repartition `g` gives a vector field `g d/dx` at each place. The Lie
derivative of `φ (dx)ⁿ` along these fields is `⁅P_x, x⁆` for a second-order operator `P_x`
(`liePrimitiveMap`), which gives it a corrected trace (`IsVectorFieldTrace`). A change of the
coordinate `x` adds `(6 n² - 6 n + 1) σ` to the corrected
trace, with `σ` independent of `n` (`exists_isCorrectedTrace_change_coordinate`): `P_x` and `P_y`
are commutators of one third-order operator, up to a Schwarzian derivative. So, for `k`
algebraically closed, genus at least two and `n ≥ 1`, regular vector fields contribute such a
multiple too (`exists_isCorrectedTrace_of_regular`). Rational ones contribute nothing. This is used
in `Lib.CurveFamily.Mumford.Trace` and `Lib.CurveFamily.Mumford.Local`.

Reference: Beilinson–Schechtman, Determinant bundles and Virasoro algebras, CMP 1988; the number
6n²−6n+1: Mumford, Stability of projective varieties, Enseign. Math. 1977, Thm 5.10.
-/

open Module WithZero LinearMap FiniteRangeSetoid

noncomputable section

namespace Curve

open Repartition

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K] {D D' : Divisor k K}
  {π π' : repartitions k K →ₗ[k] K} {α h : repartitions k K} {x y φ : K} {n : ℕ}

/-! ### Corrected traces -/

namespace Divisor

/-- If `H¹(D') = 0` and `L(D' ⊔ D) ⊆ L(D)`, then a Mittag-Leffler operator for `D'` is one for
`D`. -/
theorem IsMittagLefflerOperator.of_sections_le (hπ : D'.IsMittagLefflerOperator π)
    (top : D'.approximable = ⊤) (le : (D' ⊔ D).sections ≤ D.sections) :
    D.IsMittagLefflerOperator π := fun α hα ↦ by
  -- The function `π α` differs from a solution `f` for `D` by a function in `L(D)`.
  obtain ⟨f, hf⟩ : ∃ f, principal f - α ∈ D.boundedRepartitions := mem_approximable.1 hα
  have mem : π α - f ∈ D.sections := le (sub_mem_sections (hπ α (top.ge trivial)) hf)
  simpa using add_mem (principal_mem_boundedRepartitions.2 mem) hf

variable {κ : Type*} [Fintype κ] {q a a' : κ → K} {T T' : K →ₗ[k] repartitions k K} {τ τ' : k}

variable (D x q a T τ) in
/-- The constant `τ` is the corrected trace of the map `q i ↦ a i + ⁅T, x⁆ (q i)` from a family of
functions `q i` to repartitions. For each Mittag-Leffler operator `π` for `D`, the map
`q i ↦ a i + π ⁅T, x⁆ (q i)` has a matrix `m` on the `q i`, and `τ = tr m + tr (⁅π, x⁆ T)`. The
second term, of the kind in Tate's definition of residues, cancels the dependence on `π`. -/
def IsCorrectedTrace : Prop := ∀ π, D.IsMittagLefflerOperator π → ∃ m : Matrix κ κ k,
  (∀ i, a i + π (T.commutator x (q i)) = ∑ j, m i j • q j) ∧
    τ = m.trace + finiteRankTrace (π.commutator x ∘ₗ T)

section Basis

variable (independent : LinearIndependent k q) (span : Submodule.span k (Set.range q) = D.sections)
  (no_class : ∀ φ, T.commutator x φ ∈ D.approximable)
include independent span no_class

/-- The corrected trace (`IsCorrectedTrace`) can be computed with any one Mittag-Leffler operator
`π`. Let the `q i` be a basis of `L(D)`, and let the values of `⁅T, x⁆` have class zero in `H¹(D)`.
If the map `q i ↦ a i + π ⁅T, x⁆ (q i)` has the matrix `m` and `τ = tr m + tr (⁅π, x⁆ T)`, then the
same formula gives `τ` for every other Mittag-Leffler operator for `D`. -/
theorem IsMittagLefflerOperator.isCorrectedTrace (hπ : D.IsMittagLefflerOperator π)
    (m : Matrix κ κ k) (hm : ∀ i, a i + π (T.commutator x (q i)) = ∑ j, m i j • q j)
    (hτ : τ = m.trace + finiteRankTrace (π.commutator x ∘ₗ T)) : D.IsCorrectedTrace x q a T τ := by
  intro π' hπ'
  -- The map `S = (π' - π) ⁅T, x⁆` has its values in `L(D)`. Its matrix `c` is added to `m`, and by
  -- integration by parts its trace is subtracted from the correction.
  let S := (π' - π) ∘ₗ T.commutator x
  have mem (φ) : S φ ∈ Submodule.span k (Set.range q) := by
    simpa only [span, sup_idem] using! sub_mem_sections (hπ' _ (no_class φ)) (hπ _ (no_class φ))
  obtain ⟨c, hc, trace_eq⟩ := exists_matrix_finiteRankTrace_eq (.span independent) mem
  simp only [Basis.coe_span_apply] at hc
  have parts : finiteRankTrace ((π' - π).commutator x ∘ₗ T) = -c.trace := by
    rw [finiteRankTrace_commutator_comp x (hπ'.sub_equiv_zero hπ), trace_eq]
  refine ⟨m + c, fun i ↦ ?_, ?_⟩
  · simp [add_smul, Finset.sum_add_distrib, ← hm, ← hc, S]
  · simp only [map_sub, LinearMap.sub_apply, sub_comp] at parts
    rw [Matrix.trace_add]
    linear_combination hτ - parts

/-- Under the same hypotheses, a map that takes the basis into `A(D)` has a corrected trace. -/
theorem exists_isCorrectedTrace
    (regular : ∀ i, principal (a i) + T.commutator x (q i) ∈ D.boundedRepartitions) :
    ∃ τ, D.IsCorrectedTrace x q a T τ := by
  -- The function `a i + π β` differs from the repartition `a i + β ∈ A(D)` by `π β - β ∈ A(D)`.
  obtain ⟨π, hπ, -⟩ := D.exists_isMittagLefflerOperator
  have mem (i) : a i + π (T.commutator x (q i)) ∈ Submodule.span k (Set.range q) := by
    have close : principal (π (T.commutator x (q i))) - T.commutator x (q i) ∈
        D.boundedRepartitions := hπ _ (no_class (q i))
    rw [span, ← principal_mem_boundedRepartitions]
    simpa using add_mem (regular i) close
  -- So it is a combination of the `q j`, and the coefficients form the matrix `m`.
  choose m hm using fun i ↦ (Submodule.mem_span_range_iff_exists_fun k).1 (mem i)
  exact ⟨Matrix.trace m + finiteRankTrace (π.commutator x ∘ₗ T),
    hπ.isCorrectedTrace independent span no_class m (hm · |>.symm) rfl⟩

end Basis

namespace IsCorrectedTrace

theorem add (hτ : D.IsCorrectedTrace x q a T τ) (hτ' : D.IsCorrectedTrace x q a' T' τ') :
    D.IsCorrectedTrace x q (a + a') (T + T') (τ + τ') := fun π hπ ↦ by
  obtain ⟨m, hm, rfl⟩ := hτ π hπ
  obtain ⟨m', hm', rfl⟩ := hτ' π hπ
  refine ⟨m + m', fun i ↦ ?_, by simp [comp_add, add_add_add_comm]⟩
  simp [add_smul, Finset.sum_add_distrib, ← hm, ← hm', add_add_add_comm]

theorem smul (hτ : D.IsCorrectedTrace x q a T τ) (c : k) :
    D.IsCorrectedTrace x q (c • a) (c • T) (c * τ) := fun π hπ ↦ by
  obtain ⟨m, hm, rfl⟩ := hτ π hπ
  refine ⟨c • m, fun i ↦ ?_, by simp [comp_smul, mul_add]⟩
  simpa [Finset.smul_sum, mul_smul] using congr(c • $(hm i))

variable (α) in
/-- **Tate's formula.** Adding the multiplication by a repartition `α` to the operator `T` subtracts
the sum of the residues of `α dx` from the corrected trace. -/
theorem add_smulRight (hτ : D.IsCorrectedTrace x q a T τ) :
    D.IsCorrectedTrace x q a (T + smulRight .id α) (τ - residueSum (diff k x) α) := fun π hπ ↦ by
  -- The multiplication commutes with `x`, so the matrix stays the same.
  obtain ⟨m, hm, rfl⟩ := hτ π hπ
  exact ⟨m, by simpa [mul_smul] using hm, by simp [comp_add, hπ.residueSum_diff, add_assoc]⟩

/-- **The Jacobi identity.** For an operator `T` the maps `⁅⁅T, x⁆, y⁆` and `⁅⁅T, y⁆, x⁆` are equal.
The corrected trace of `a` plus this map is the same whether it is read as the commutator of
`⁅T, x⁆` with `y` or as that of `⁅T, y⁆` with `x`. -/
theorem commutator_comm (hτ : D.IsCorrectedTrace y q a (T.commutator x) τ) :
    D.IsCorrectedTrace x q a (T.commutator y) τ := fun π hπ ↦ by
  -- By integration by parts both corrections are minus the trace of `⁅⁅π, x⁆, y⁆ T`.
  have parts (x y : K) : finiteRankTrace (π.commutator x ∘ₗ T.commutator y) =
      -finiteRankTrace ((π.commutator x).commutator y ∘ₗ T) := by
    rw [finiteRankTrace_commutator_comp y (hπ.commutator_equiv_zero x), neg_neg]
  rw [parts, π.commutator_commutator_comm, ← parts, T.commutator_commutator_comm]
  exact hτ π hπ

/-- **Conjugation.** Let `u ≠ 0` be a function and `T' = u⁻¹ T u`. The corrected trace
(`IsCorrectedTrace`) does not change if all functions are divided by `u`: that of the map
`q i u ↦ a i u + ⁅T, x⁆ (q i u)` for the divisor `D` is that of `q i ↦ a i + ⁅T', x⁆ (q i)` for the
divisor `D + div u`. -/
theorem conjugate {u : K} (ne : u ≠ 0) (hτ : D.IsCorrectedTrace x (q · * u) (a · * u) T τ) :
    (D + div k u).IsCorrectedTrace x q a (u⁻¹ • T ∘ₗ mulLeft k u) τ := fun π hπ ↦ by
  -- The conjugate `π' = u π u⁻¹` is a Mittag-Leffler operator for `D`.
  let π' := u • π ∘ₗ Algebra.lsmul k k _ u⁻¹
  have hπ' : D.IsMittagLefflerOperator π' := fun α hα ↦ by
    have inverse : u⁻¹ ∈ (div k u).sections := fun P ↦ by simp [P.valuation_eq_exp_neg_ord ne]
    have self : u ∈ (-div k u).sections := by simp [mem_sections_iff_div_add_nonneg ne]
    have approximable : u⁻¹ • α ∈ (D + div k u).approximable := by
      simpa only [add_comm D] using smul_mem_approximable inverse hα
    have bounded := smul_mem_boundedRepartitions self (hπ _ approximable)
    rw [smul_sub, smul_inv_smul₀ ne, ← map_smul] at bounded
    simpa [π'] using bounded
  -- The matrix is the same, and the factors of the correction are rotated.
  obtain ⟨m, hm, rfl⟩ := hτ π' hπ'
  refine ⟨m, fun i ↦ mul_left_cancel₀ ne ?_, congrArg _ ?_⟩
  · -- As `⁅T', x⁆ φ = u⁻¹ ⁅T, x⁆ (u φ)`, the equation times `u` is that of `π'` on the `q i u`.
    simpa [π', smul_comm x u⁻¹, smul_sub, mul_add, mul_sub, Finset.mul_sum, mul_comm _ u,
      mul_left_comm x] using hm i
  calc finiteRankTrace (π'.commutator x ∘ₗ T)
    _ = finiteRankTrace (mulLeft k u ∘ₗ π.commutator x ∘ₗ (u⁻¹ • T)) := by
      congr 1
      ext
      simp [π', smul_comm x u⁻¹, mul_sub, mul_left_comm x]
    _ = _ := finiteRankTrace_cycle (hπ.commutator_equiv_zero x) _ _

end IsCorrectedTrace

end Divisor

/-! ### A primitive of the Lie derivative -/

/-- Mumford's number `6 n² - 6 n + 1`, the exponent in Mumford's isomorphism between the `n`-th
Hodge line bundle and a power of the first. -/
def mumfordNumber (n : ℕ) : ℕ := 1 + 12 * n.choose 2

variable (k x n) in
/-- The Lie derivative of the form `φ (dx)ⁿ` along the vector field `g d/dx` is `(g φ' + n g' φ)
(dx)ⁿ`, where `'` is `d/dx`. This is its coefficient. -/
def lieDerivative (g φ : K) : K := g * derivation k x φ + n * derivation k x g * φ

variable (k x n) in
/-- The primitive of the Lie derivative: the operator `φ ↦ g φ'' / 2 + n g' φ' + n (n - 1/2) g'' φ`,
where `'` is `d/dx`. Its commutator with multiplication by `x` is `φ ↦ g φ' + n g' φ`, the
Lie derivative of `φ (dx)ⁿ` along the vector field `g d/dx`. -/
def liePrimitive (g φ : K) : K :=
  2⁻¹ * derivation k x (derivation k x φ) * g + n * derivation k x φ * derivation k x g +
    n * (n - 2⁻¹) * φ * derivation k x (derivation k x g)

omit [IsFunctionField k K] in
/-- At a place where `d/dx` is regular, `liePrimitive k x n g φ` is regular if `g` and `φ` are. -/
theorem Place.liePrimitive_mem {P : Place k K} (keeps : Set.MapsTo (derivation k x) P.ring P.ring)
    {g : K} (hg : g ∈ P.ring) (hφ : φ ∈ P.ring) : liePrimitive k x n g φ ∈ P.ring := by
  have half : 2⁻¹ ∈ P.ring := by simpa [map_ofNat] using P.algebraMap_mem_ring 2⁻¹
  apply_rules (maxDepth := 30) [add_mem, mul_mem, sub_mem, natCast_mem, keeps]

/-- The derivative of a repartition along a vector field `δ`, taken at each place. -/
def Repartition.deriv (δ : Derivation k K K) : End k (repartitions k K) where
  toFun α := ⟨fun P ↦ δ (α.1 P),
    ((eventually_mapsTo_ring δ).and α.2).mono fun _ ⟨keeps, regular⟩ ↦ keeps regular⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add ..)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ Derivation.map_smul ..)

@[simp] theorem Repartition.deriv_apply (δ : Derivation k K K) (P : Place k K) :
    (deriv δ α).1 P = δ (α.1 P) := rfl

variable (k x n) in
/-- The operator `liePrimitive` taken place by place, as a bilinear map. It sends a repartition `h`
and a function `φ` to the repartition whose component at `P` is `liePrimitive k x n (h P) φ`. -/
def liePrimitiveMap : repartitions k K →ₗ[k] K →ₗ[k] repartitions k K := by
  refine .mk₂ k (fun h φ ↦ ⟨fun P ↦ liePrimitive k x n (h.1 P) φ, ?_⟩) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_mapsTo_ring (derivation k x), h.2, eventually_valuation_le_one k φ]
      with P keeps hh hφ using P.liePrimitive_mem keeps hh hφ
  -- The formula is bilinear.
  all_goals
    intros
    ext
    simp [liePrimitive, Algebra.smul_def]
    ring

@[simp] theorem liePrimitiveMap_apply (P : Place k K) :
    (liePrimitiveMap k x n h φ).1 P = liePrimitive k x n (h.1 P) φ := rfl

variable {κ : Type*} [Fintype κ] {q : κ → K}

variable (x n) in
/-- The trace of a family of local vector fields on `n`-differentials. The repartition `h` gives a
vector field `h d/dx` at each place. Take the form `q i (dx)ⁿ` to `a i (dx)ⁿ` plus its Lie
derivatives along these fields, glued to one global form by their polar parts. The statement is that
this map has the given trace, once a residue term is added that cancels the dependence on the gluing
(`Divisor.IsCorrectedTrace`, for the operator `liePrimitiveMap` whose commutator with `x` is the Lie
derivative). Mumford's formula compares these traces for different `n`. -/
abbrev IsVectorFieldTrace (q a : κ → K) (h : repartitions k K) : k → Prop :=
  (n • divForm (diff k x)).IsCorrectedTrace x q a (liePrimitiveMap k x n h)

variable [CharZero k] (hx : Transcendental k x) (hy : Transcendental k y)
include hx

/-- The commutator of the primitive with `x` is the Lie derivative along the fields `h d/dx`. -/
theorem commutator_liePrimitiveMap (P : Place k K) :
    ((liePrimitiveMap k x n h).commutator x φ).1 P = lieDerivative k x n (h.1 P) φ := by
  have := Algebra.charZero_of_charZero k K
  simp [liePrimitive, lieDerivative, derivation_self hx.diff_ne_zero]
  ring

/-- Let `g d/dx` be a rational vector field and `q i (dx)ⁿ` a basis of the regular forms. Let `T` be
the second-order operator whose commutator with `x` is the Lie derivative along the field
(`liePrimitiveMap`), and let `-a` be this Lie derivative, so that `a + ⁅T, x⁆ = 0`. Then the trace
of `a + ⁅T, x⁆` corrected by Tate's residue term (`IsVectorFieldTrace`) is zero. -/
theorem IsPluricanonicalBasis.isCorrectedTrace_principal
    (hq : IsPluricanonicalBasis k x n q) (g : K) :
    IsVectorFieldTrace x n q (-lieDerivative k x n g ∘ q) (principal g) (0 : k) := by
  -- Compute with an operator `π` that fixes the functions. The matrix and the correction vanish.
  obtain ⟨π, hπ, fixes⟩ := (n • divForm (diff k x)).exists_isMittagLefflerOperator_apply_principal
  let T := liePrimitiveMap k x n (principal g)
  have rational (φ) : T φ = principal (liePrimitive k x n g φ) := by ext; simp [T]
  have lie (φ) : T.commutator x φ = principal (lieDerivative k x n g φ) :=
    Subtype.ext (funext (commutator_liePrimitiveMap hx))
  have zero : π.commutator x ∘ₗ T = 0 := by
    ext
    simp [rational, ← map_smul principal, fixes]
  exact hπ.isCorrectedTrace (T := T) hq.linearIndependent hq.span_eq
    (fun φ ↦ Submodule.mem_sup_right ⟨_, (lie φ).symm⟩) 0
    (by simp [lie, fixes, -commutator_apply]) (by simp [zero])

/-! ### Change of coordinate -/

variable (h) in
include hy in
/-- Let `x` and `y` be nonconstant functions and `h` a repartition, which gives a vector field at
each place. The second-order operators `P_x` and `P_y` (`liePrimitiveMap`), whose commutators with
`x` and `y` are the Lie derivative along these fields, are themselves the commutators of one
operator `R` with `y` and `x`, up to a multiple of Mumford's number. So the Jacobi identity compares
their traces.

Put `w = dx/dy`, and take `P_y` and `P_x` for the vector field `h d/dy = w h d/dx`. There is a
function `s` such that for each `n` some linear map `R` from functions to repartitions satisfies
`⁅R, y⁆ = P_x` and
`⁅R, x⁆ = w⁻ⁿ P_y wⁿ + (6 n² - 6 n + 1) s h`. Conjugation by `wⁿ` reads `P_y` on the coefficients
of forms with respect to `(dx)ⁿ`. In the proof `R` is a differential operator of order three, and
`s` is a sixth of the Schwarzian derivative of `x` by `y`. -/
theorem exists_commutator_eq_liePrimitiveMap : ∃ s : K, ∀ n : ℕ, ∃ R : K →ₗ[k] repartitions k K,
    R.commutator y = liePrimitiveMap k x n (derivation k y x • h) ∧
    R.commutator x =
      (derivation k y x ^ n)⁻¹ • liePrimitiveMap k y n h ∘ₗ mulLeft k (derivation k y x ^ n) +
        smulRight .id ((mumfordNumber n : k) • s • h) := by
  -- Let `δ = d/dy`, `r = δ w / w` and `g = δ h + r h = d(w h)/dx`. By the chain rule
  -- `w P_x = h δ² / 2 + (n g - r h / 2) δ + n (n - 1/2) δ g = 3 p₃ δ² + 2 p₂ δ + p₁`.
  -- As `⁅δᵐ, y⁆ = m δᵐ⁻¹`, this is `w ⁅R, y⁆` for `R = (p₃ δ³ + p₂ δ² + p₁ δ) / w`.
  have := Algebra.charZero_of_charZero k K
  have dx_ne := hx.diff_ne_zero
  have dy_ne := hy.diff_ne_zero
  obtain ⟨δ, hδ⟩ : ∃ δ, derivation k y = δ := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, δ x = w := ⟨_, rfl⟩
  have self : δ y = 1 := by rw [← hδ, derivation_self dy_ne]
  have ne : w ≠ 0 := by simpa only [hδ, hw] using derivation_ne_zero dy_ne dx_ne
  have chain (φ) : derivation k x φ = δ φ / w := by
    rw [apply_eq_derivation_mul_apply dx_ne δ φ, hw, mul_div_cancel_right₀ _ ne]
  obtain ⟨r, hr⟩ : ∃ r, δ w = r * w := ⟨_, (div_mul_cancel₀ _ ne).symm⟩
  let s := (δ r - r ^ 2 / 2) / 6
  refine ⟨s, fun n ↦ ?_⟩
  let g := deriv δ h + r • h
  let p₃ := (6⁻¹ : K) • h
  let p₂ := (n / 2 : K) • g - (r / 4) • h
  let p₁ := (n * (n - 2⁻¹) : K) • deriv δ g
  let R : K →ₗ[k] repartitions k K :=
    w⁻¹ • ((δ.toLinearMap ^ 3).smulRight p₃ + (δ.toLinearMap ^ 2).smulRight p₂ +
      δ.toLinearMap.smulRight p₁)
  -- Expand the commutator with a function `f` by Leibniz' rule.
  have leibniz (f φ P) : (R.commutator f φ).1 P = (3 * p₃.1 P * δ f * δ (δ φ) +
      (3 * p₃.1 P * δ (δ f) + 2 * p₂.1 P * δ f) * δ φ +
        (p₃.1 P * δ (δ (δ f)) + p₂.1 P * δ (δ f) + p₁.1 P * δ f) * φ) / w := by
    simp [R, pow_succ]
    field
  refine ⟨R, ?_, ?_⟩
  · -- Write `P_x` in `δ` by `d/dx = δ / w`, and put `δ y = 1`.
    ext φ P
    have primitive : liePrimitive k x n (w * h.1 P) φ =
        (3 * p₃.1 P * δ (δ φ) + 2 * p₂.1 P * δ φ + p₁.1 P * φ) / w := by
      simp [hr, p₁, p₂, p₃, g, liePrimitive, chain, Derivation.leibniz_div]
      field
    rw [leibniz]
    simp [self, hδ, hw, primitive]
  · -- Put `δ x = w`. Conjugation by `wⁿ` turns `δ` into `δ + n r`. Both sides have the same terms
    -- `top` of orders two and one. In order zero there remains `(n² - n + 1/6) (δ r - r² / 2) h`.
    have power : δ (w ^ n) = n * r * w ^ n := by
      cases n <;> simp [hr]
      ring
    ext φ P
    let top := h.1 P / 2 * δ (δ φ) + n * g.1 P * δ φ
    have left : (R.commutator x φ).1 P =
        top + (p₃.1 P * (δ r + r ^ 2) + p₂.1 P * r + p₁.1 P) * φ := by
      rw [leibniz]
      simp [hw, hr, p₂, p₃, top]
      field
    have right : (w ^ n)⁻¹ * liePrimitive k y n (h.1 P) (w ^ n * φ) = top + (n / 2 *
        (δ r + n * r ^ 2) * h.1 P + n ^ 2 * r * δ (h.1 P) + n * (n - 2⁻¹) * δ (δ (h.1 P))) * φ := by
      simp [hδ, power, g, top, liePrimitive, -Derivation.leibniz_pow]
      field
    rw [left]
    simp [hδ, hw, right, p₁, p₂, p₃, g, s, mumfordNumber, Nat.cast_choose_two, Algebra.smul_def,
      map_ofNat]
    field

variable (h) in
include hy in
/-- **Change of coordinate.** Take the Lie derivative of `n`-differentials along the local vector
fields `h d/dy`. Its trace, corrected by Tate's residue term (`IsVectorFieldTrace`), depends on the
coordinate in which forms and fields are written. There is a constant `σ`, the same for all `n`,
such that a corrected trace `τ` for `y` gives the corrected trace `τ + (6 n² - 6 n + 1) σ` for `x`,
on the same forms. -/
theorem exists_isCorrectedTrace_change_coordinate : ∃ σ : k, ∀ (n r : ℕ) (q a : Fin r → K) (τ : k),
    IsVectorFieldTrace y n (q · * derivation k y x ^ n) (a · * derivation k y x ^ n) h τ →
    IsVectorFieldTrace x n q a (derivation k y x • h) (τ + mumfordNumber n * σ) := by
  obtain ⟨s, hs⟩ := exists_commutator_eq_liePrimitiveMap h hx hy
  let σ := -residueSum (diff k y) (s • h)
  refine ⟨σ, fun n r q a τ hτ ↦ ?_⟩
  obtain ⟨R, with_y, with_x⟩ := hs n
  set u := derivation k y x ^ n
  -- Divide by `u = (dx/dy)ⁿ`, to read the forms against `(dx)ⁿ`.
  have divisor : n • divForm (diff k y) + div k u = n • divForm (diff k x) := by
    ext P
    simp [u, P.ord_derivation hy.diff_ne_zero hx.diff_ne_zero, mul_sub]
  have framed := hτ.conjugate (pow_ne_zero n (derivation_ne_zero hy.diff_ne_zero hx.diff_ne_zero))
  rw [divisor] at framed
  -- By Tate's formula the Schwarzian term adds a multiple of `σ`. This gives `⁅R, x⁆`.
  have tate : (n • divForm (diff k x)).IsCorrectedTrace y q a (R.commutator x)
      (τ + mumfordNumber n * σ) := by
    simpa [with_x, σ, sub_eq_add_neg] using framed.add_smulRight ((mumfordNumber n : k) • s • h)
  -- By the Jacobi identity pass to `⁅R, y⁆ = P_x`.
  simpa only [with_y] using tate.commutator_comm

/-! ### Classes in `H¹`

From here on `k` is algebraically closed, of characteristic zero. -/

variable [IsAlgClosed k]

/-- The derivative `dα/dx` of a repartition is approximable for `div dx`, that is, has class zero in
`H¹(div dx)`, because an exact differential has no residues. -/
theorem Repartition.deriv_mem_approximable (α : repartitions k K) :
    deriv (derivation k x) α ∈ (divForm (diff k x)).approximable :=
  have exact (P : Place k K) (f) : P.res (diff k f) = 0 := by simpa using P.res_pow_smul_diff f 0
  (mem_approximable_iff hx.diff_ne_zero).2 <| by
    simp [residueSum_apply, derivation_smul_diff hx.diff_ne_zero, exact]

/-- In genus at least two and for `n ≥ 1`, the repartition `liePrimitiveMap k x n h φ` and its
product with `x` are approximable for `n div dx`, that is, have class zero in `H¹(n div dx)`. -/
theorem liePrimitive_mem_approximable (hg : 2 ≤ genus k K) (hn : 1 ≤ n) :
    liePrimitiveMap k x n h φ ∈ (n • divForm (diff k x)).approximable ∧
      x • liePrimitiveMap k x n h φ ∈ (n • divForm (diff k x)).approximable := by
  -- For `n > 1` this group vanishes. For `n = 1` the primitive is `(h φ / 2)''`.
  have dx_ne := hx.diff_ne_zero
  obtain one_lt | rfl := hn.lt_or_eq
  · have large : 2 * genus k K - 1 ≤ (n • divForm (diff k x)).deg := by
      rw [deg_nsmul_divForm dx_ne]
      nlinarith only [hg, one_lt]
    simp [Divisor.approximable_eq_top_of_le_deg large, -nsmul_eq_mul]
  let d := deriv (derivation k x)
  have second : liePrimitiveMap k x 1 h φ = d (d ((2⁻¹ : k) • φ • h)) := by
    have := Algebra.charZero_of_charZero k K
    ext P
    simp [d, liePrimitive, Algebra.smul_def, map_ofNat]
    ring
  have parts (α) : x • d (d α) = d (x • d α - α) := by
    ext P
    simp [d, derivation_self dx_ne]
  rw [one_smul, second, parts]
  exact ⟨deriv_mem_approximable hx _, deriv_mem_approximable hx _⟩


/-! ### Regular vector fields -/

variable (hg : 2 ≤ genus k K) {r : repartitions k K}
include hg

/-- Let the genus be at least two and `n ≥ 1`. Let the vector field `r d/dx` at each place have no
pole, and let it be zero wherever `dx` has a zero or a pole. Then the Lie derivative along these
fields, on a basis `q i (dx)ⁿ` of the regular `n`-differentials, has corrected trace zero
(`IsVectorFieldTrace`). -/
theorem IsPluricanonicalBasis.isCorrectedTrace_zero_of_unramified
    (hq : IsPluricanonicalBasis k x n q) (hn : 1 ≤ n)
    (hr : r ∈ (-divForm (diff k x)).boundedRepartitions)
    (zero : ∀ P : Place k K, P.ordForm (diff k x) ≠ 0 → r.1 P = 0) :
    IsVectorFieldTrace x n q 0 r 0 := by
  -- At each place the primitive `T` is zero or creates no pole. Compute with an operator `σ` that
  -- vanishes on the repartitions without poles.
  let D := n • divForm (diff k x)
  let T := liePrimitiveMap k x n r
  obtain ⟨σ, hσ, kills⟩ := D.exists_isMittagLefflerOperator
  have no_class (φ) : T φ ∈ D.approximable ∧ x • T φ ∈ D.approximable :=
    liePrimitive_mem_approximable hx hg hn
  -- Where `dx` has order zero, `φ`, `x` and `T φ` are regular and `D` is zero.
  have bounded (φ) (hφ : φ ∈ (poles k x + D).sections) :
      T φ ∈ D.boundedRepartitions ∧ x • T φ ∈ D.boundedRepartitions := forall_and.1 fun P ↦ by
    obtain ramified | unramified := ne_or_eq (P.ordForm (diff k x)) 0
    · simp [T, liePrimitive, zero P ramified]
    -- A pole of `x` is a pole of `dx`.
    have finite : P.1 x ≤ 1 := P.valuation_le_one_iff.2 <| not_lt.1 fun pole ↦ by
      linarith [P.ordForm_diff_of_ord_ne_zero pole.ne]
    have keeps : Set.MapsTo (derivation k x) P.ring P.ring := by
      simp [P.mapsTo_ring_iff hx.diff_ne_zero, derivation_self hx.diff_ne_zero, unramified]
    have no_pole : liePrimitive k x n (r.1 P) φ ∈ P.ring := P.liePrimitive_mem keeps
      (by simpa [unramified] using! hr P) (by simpa [D, exp_poles, finite, unramified] using! hφ P)
    simpa [T, D, unramified, -map_mul] using! And.intro no_pole (mul_mem finite no_pole)
  -- Both `x q i` and `q i` lie in `L((x)_∞ + D)`.
  have lie (i) : T.commutator x (q i) ∈ D.boundedRepartitions := sub_mem
    (bounded _ (Divisor.mul_mem_sections (mem_sections_poles x) (hq.mem i))).1
    (bounded _ (Divisor.sections_mono (le_add_of_nonneg_left (poles_nonneg x)) (hq.mem i))).2
  -- So the matrix and the correction vanish.
  have correction : finiteRankTrace (σ.commutator x ∘ₗ T) = 0 :=
    hσ.finiteRankTrace_commutator_eq_zero kills no_class bounded
  exact hσ.isCorrectedTrace (T := T) hq.linearIndependent hq.span_eq
    (fun φ ↦ sub_mem (no_class (x * φ)).1 (no_class φ).2) 0
    (by simp [kills _ (lie _), -commutator_apply]) (by simp [correction])

/-- **The anomaly.** Let `k` be algebraically closed of characteristic zero, let the genus be at
least two, and let the vector fields `r d/dx` be regular. Their Lie derivative on the regular
`n`-differentials has the corrected trace (`IsVectorFieldTrace`) `(6 n² - 6 n + 1) σ`, with
one constant `σ` for all `n ≥ 1`. -/
theorem exists_isCorrectedTrace_of_regular
    (hr : r ∈ (-divForm (diff k x)).boundedRepartitions) :
    ∃ σ : k, ∀ n ≥ 1, ∀ (l : ℕ) (q : Fin l → K), IsPluricanonicalBasis k x n q →
      IsVectorFieldTrace x n q 0 r (mumfordNumber n * σ) := by
  -- Let `z` be a uniformiser at some place `Q` and at the zeros and poles of `dx`. Let `s` be
  -- the part of `r` at these places, and write `s d/dx = h d/dz`.
  classical
  obtain ⟨Q⟩ : Nonempty (Place k K) := inferInstance
  let S := insert Q (divForm (diff k x)).support
  obtain ⟨z, order⟩ := exists_ord_eq S.finite_toSet 1
  have hz : Transcendental k z := Q.transcendental_of_ord_ne_zero (by simp [order Q (by simp [S])])
  let w := derivation k z x
  have ne : w ≠ 0 := derivation_ne_zero hz.diff_ne_zero hx.diff_ne_zero
  let s := ∑ P ∈ S, r.1 P • oneOn {P}
  have hs : s ∈ (-divForm (diff k x)).boundedRepartitions :=
    sum_mem fun P _ ↦ Divisor.smul_oneOn_mem_boundedRepartitions.2 (by simpa using hr P)
  let h := w⁻¹ • s
  have inverse : w⁻¹ ∈ (divForm (diff k x) - divForm (diff k z)).sections := fun P ↦ by
    simp [w, derivation_apply, P.valuation_formRatio hx.diff_ne_zero hz.diff_ne_zero]
  have hh : h ∈ (-divForm (diff k z)).boundedRepartitions := by
    simpa [h, sub_add_eq_add_sub] using Divisor.smul_mem_boundedRepartitions inverse hs
  -- The zeros and poles of `dz` lie outside `S`, and those of `dx` lie in `S`.
  have off_S (P : Place k K) (ramified : P.ordForm (diff k z) ≠ 0) : h.1 P = 0 := by
    have outside : P ∉ S := fun hP ↦ ramified (P.ordForm_diff_of_ord_eq_one (order P hP))
    simp [h, s, outside]
  have on_S (P : Place k K) (ramified : P.ordForm (diff k x) ≠ 0) : (r - s).1 P = 0 := by
    simp [s, S, ramified]
  -- They contribute nothing in the coordinate `z`, so a multiple of Mumford's number in `x`. The
  -- other fields `r - s` contribute nothing.
  obtain ⟨σ, change⟩ := exists_isCorrectedTrace_change_coordinate h hx hz
  refine ⟨σ, fun n hn l q hq ↦ ?_⟩
  have basis := hq.of_coordinate hx.diff_ne_zero hz.diff_ne_zero
  have in_z := basis.isCorrectedTrace_zero_of_unramified hz hg hn hh off_S
  have in_x := change n l q 0 0 (by simpa using! in_z)
  rw [smul_inv_smul₀ ne] at in_x
  simpa using in_x.add (hq.isCorrectedTrace_zero_of_unramified hx hg hn (sub_mem hr hs) on_S)

end Curve
