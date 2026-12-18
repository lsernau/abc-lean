import Lib.Curve.Residue.CommutatorTrace

/-!
# The trace of a derivation on pluricanonical forms

This file attaches a trace to a derivation of the constants acting on the `n`-canonical forms of a
curve. Let `K / k` be the function field of a curve over a field of characteristic zero, `x` a
nonconstant function, `d` a derivation of `k`, and `a` its lift (extension) to `K` with `a x = 0`
(`coordinateLift`). At a place `P` the lift `b` that vanishes on a uniformiser creates no pole. It
is `a + h d/dx`, where `h = b x` is the *velocity* of `x` at `P`. So the Lie derivative along these
lifts takes regular forms `φ (dx)ⁿ` to forms that are regular at each place. Its corrected trace
`τₙ` on a basis (`IsCorrectedLieTrace`) exists if `k` is algebraically closed, the genus is at least
two and `n ≥ 1` (`IsPluricanonicalBasis.exists_isCorrectedLieTrace`).

The main result is that a change of `x` adds `(6 n² - 6 n + 1) σ` to `τₙ`, with one constant `σ ∈ k`
for all `n` (`exists_isCorrectedLieTrace_change_coordinate`). `Lib.CurveFamily.Mumford.Local` and
`Lib.CurveFamily.Mumford.Formula` deduce Mumford's formula.

Reference: a step of Mumford's formula, after Beilinson–Schechtman, Determinant bundles and Virasoro
algebras, CMP 1988.
-/

open Module WithZero LinearMap

noncomputable section

namespace Curve

open Repartition
open scoped Matrix.Module

variable {k K κ : Type*} [Field k] [Field K] [Algebra k K] {x y φ : K} {n : ℕ}
  {d : Derivation ℤ k k} {a : Derivation ℤ K K} {q : κ → K} {τ : k} {P : Place k K}

/-! ### Lifts and velocities -/

variable [CharZero k] (hx : Transcendental k x) (hy : Transcendental k y)

variable (d) in
/-- The lift of the derivation `d` of the constants to the function field that vanishes on `x`. It
differentiates the coefficients of a rational function of `x`. -/
def coordinateLift : Derivation ℤ K K := (d.exists_extends_apply_eq hx 0).choose

@[simp] theorem coordinateLift_algebraMap (c : k) :
    coordinateLift d hx (algebraMap k K c) = algebraMap k K (d c) :=
  (d.exists_extends_apply_eq hx 0).choose_spec.1 c

@[simp] theorem coordinateLift_self : coordinateLift d hx x = 0 :=
  (d.exists_extends_apply_eq hx 0).choose_spec.2

variable [IsFunctionField k K]

/-- Each lift `a` of `d` differs from `coordinateLift d hx` by the vector field `(a x) d/dx`. -/
theorem _root_.Derivation.Extends.apply_eq_coordinateLift_add (ha : a.Extends d) (f : K) :
    a f = coordinateLift d hx f + derivation k x f * a x := by
  let v := (a - coordinateLift d hx).extendScalars k fun c ↦ by simp [ha c]
  simpa [v, sub_eq_iff_eq_add'] using apply_eq_derivation_mul_apply hx.diff_ne_zero v f

@[simp] theorem coordinateLift_smul (c : k) :
    coordinateLift (c • d) hx = c • coordinateLift d hx :=
  have scaled : (c • coordinateLift d hx).Extends (c • d) := fun z ↦ by simp [Algebra.smul_def]
  Derivation.ext fun φ ↦ by simpa using (scaled.apply_eq_coordinateLift_add hx φ).symm

/-- The extension of the derivation `d` of the constants that vanishes on the uniformiser at `P`
(`coordinateLift`) lowers the order of no function at `P`. -/
theorem Place.valuation_coordinateLift_le (φ : K) :
    P.1 (coordinateLift d P.transcendental_uniformizer φ) ≤ P.1 φ := by
  -- As the lift `b` kills the uniformiser, the logarithmic derivative `b φ / φ` has no pole.
  set b := coordinateLift d P.transcendental_uniformizer
  have regular : Set.MapsTo b P.ring P.ring := fun _ ↦ P.valuation_apply_le_one b
    (by simp [b, P.algebraMap_mem_ring]) P.ord_uniformizer (by simp [b])
  have log : P.1 (b φ / φ) ≤ 1 := by
    simpa [b] using P.valuation_apply_div_sub_le_one regular P.ord_uniformizer φ
  grw [← b.mul_apply_div φ, map_mul, log, mul_one]

/-- The velocity of `x`: the repartition whose component at the place `P` is `b x`, where `b` is
the lift of `d` that vanishes on the uniformiser at `P`. If `x` is regular at a rational place
`P`, this function has the value `d (x(P))` there. -/
def velocity (d : Derivation ℤ k k) (x : K) : repartitions k K :=
  ⟨fun P ↦ coordinateLift d P.transcendental_uniformizer x,
    (eventually_valuation_le_one k x).mono fun _ ↦ (Place.valuation_coordinateLift_le x).trans⟩

@[simp] theorem velocity_apply :
    (velocity d x).1 P = coordinateLift d P.transcendental_uniformizer x := rfl

/-- **Velocities in two coordinates.** Let `a` be the lift that vanishes on `y`. The velocity of
`x` is `a x` plus `dx/dy` times the velocity of `y`. -/
theorem velocity_eq_coordinateLift_add :
    velocity d x = principal (coordinateLift d hy x) + derivation k y x • velocity d y :=
  Subtype.ext <| funext fun _ ↦
    Derivation.Extends.apply_eq_coordinateLift_add hy (coordinateLift_algebraMap _) x

include hx in
/-- **A lift without poles.** Extend the derivation `d` of the constants to `K` in two ways: let
`a y = 0`, and let `b` kill the uniformiser at `P`, so that `b x` is the velocity of `x` at `P`
(`velocity`). If the order of `y` at `P` is at least that of `dy`, then the vector field
`a - b = (a x - b x) d/dx` is regular at `P`. -/
theorem valuation_coordinateLift_sub_velocity_le (le : P.1 y ≤ exp (-P.ordForm (diff k y))) :
    P.1 (coordinateLift d hy x - (velocity d x).1 P) ≤ exp (-P.ordForm (diff k x)) := by
  -- Test regularity on `y`, where the field has the value `-b y`; then read it on `x`.
  let v := (coordinateLift d hy -
    coordinateLift d P.transcendental_uniformizer).extendScalars k fun c ↦ by simp
  have regular : Set.MapsTo v P.ring P.ring := (P.mapsTo_ring_iff hy.diff_ne_zero v).2 <| by
    simpa [v] using (P.valuation_coordinateLift_le y).trans le
  exact (P.mapsTo_ring_iff hx.diff_ne_zero v).1 regular

/-- **Two lifts on forms.** Extend the derivation `d` of the constants to `K` in two ways: let `a`
vanish on `y`, and `a₀` on `x` (`coordinateLift`). The form
`φ (dx)ⁿ` has the coefficient `φ (dx/dy)ⁿ` against `(dy)ⁿ`. Applying `a` to this coefficient gives
the form `ψ (dx)ⁿ`, where `ψ` is `a₀ φ` plus the Lie derivative of `φ` along the vector field
`a - a₀ = (a x) d/dx`. -/
theorem coordinateLift_mul_derivation_pow : letI a := coordinateLift d hy
    a (φ * derivation k y x ^ n) =
      (coordinateLift d hx φ + lieDerivative k x n (a x) φ) * derivation k y x ^ n := by
  -- The commutator `c` of `a` with `d/dy` vanishes on the constants and on `y`, so it is zero.
  set a := coordinateLift d hy
  let c := ⁅a, (derivation k y).restrictScalars ℤ⁆.extendScalars k
    fun z ↦ by simp [a, Derivation.commutator_apply]
  have on_y : c y = 0 := by
    simp [c, a, Derivation.commutator_apply, derivation_self hy.diff_ne_zero]
  have on_x : c x = 0 := by rw [apply_eq_derivation_mul_apply hy.diff_ne_zero c, on_y, mul_zero]
  have commute : a (derivation k y x) = derivation k x (a x) * derivation k y x :=
    (sub_eq_zero.1 on_x).trans
      (apply_eq_derivation_mul_apply hx.diff_ne_zero (derivation k y) (a x))
  have difference : a φ = coordinateLift d hx φ + derivation k x φ * a x :=
    Derivation.Extends.apply_eq_coordinateLift_add hx (coordinateLift_algebraMap hy) φ
  -- The rest is Leibniz' rule.
  cases n <;> simp [commute, difference, lieDerivative] <;> ring

/-! ### The trace of the Lie derivative -/

variable [Fintype κ]

variable (n d q τ) in
/-- Let `a` be the lift of `d` that vanishes on `x`, and take the lift `a + h d/dx` at each place,
where `h` is the velocity of `x`. The constant `τ` is the trace of the Lie derivative along these
lifts on the forms `q i (dx)ⁿ`, corrected by a residue term that makes it independent of how the
local derivatives are glued (`IsVectorFieldTrace`). -/
def IsCorrectedLieTrace : Prop :=
  IsVectorFieldTrace x n q (coordinateLift d hx ∘ q) (velocity d x) τ

namespace IsCorrectedLieTrace

variable {hx}

/-- Multiplying the derivation by a constant `c` multiplies the corrected trace by `c`. -/
theorem smul (hτ : IsCorrectedLieTrace n d q τ hx) (c : k) :
    IsCorrectedLieTrace n (c • d) q (c * τ) hx := by
  -- Each lift is multiplied by `c` (`coordinateLift_smul`), and so is the velocity.
  have velocity_eq : velocity (c • d) x = c • velocity d x := by
    ext
    simp
  simpa [IsCorrectedLieTrace, IsVectorFieldTrace, velocity_eq] using!
    Divisor.IsCorrectedTrace.smul hτ c

/-- A change of basis by an invertible matrix `g` adds `d (det g) / det g` to the corrected
trace. -/
theorem change_basis (hτ : IsCorrectedLieTrace n d q τ hx) [DecidableEq κ] {g : Matrix κ κ k}
    (hg : g.det ≠ 0) : IsCorrectedLieTrace n d (g • q) (τ + d g.det / g.det) hx := by
  -- By Leibniz' rule the matrix `m` becomes `(d g + g m) g⁻¹`. Its trace is given by Jacobi's
  -- formula.
  intro π hπ
  obtain ⟨m, hm, rfl⟩ := hτ π hπ
  refine ⟨(g.map d + g * m) * g⁻¹, fun i ↦ ?_, ?_⟩
  · have leibniz : coordinateLift d hx (∑ j, g i j • q j) =
        ∑ j, (d (g i j) • q j + g i j • coordinateLift d hx (q j)) := by
      simp [Algebra.smul_def, mul_comm]
    calc _ = (g.map d • q + g • m • q) i := by
          simp [leibniz, Finset.sum_add_distrib, ← hm, add_assoc, -commutator_apply]
      _ = (((g.map d + g * m) * g⁻¹) • g • q) i := by
          rw [smul_smul _ g, Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit, add_smul, mul_smul]
  · have jacobi : (g.map d * g⁻¹).trace = d g.det / g.det := by
      simp [Matrix.trace_mul_comm (g.map d), Matrix.inv_def, d.apply_det g, div_eq_inv_mul]
    rw [add_mul, Matrix.trace_add, jacobi, Matrix.trace_conj (g.isUnit_iff_isUnit_det.2 hg.isUnit)]
    ring

end IsCorrectedLieTrace

variable (d) in
/-- Over an algebraically closed field, in genus at least two and for `n ≥ 1`, take at each place
the lift of the derivation `d` of the constants that vanishes on the uniformiser. The Lie derivative
along these lifts has a trace, corrected by Tate's residue term (`IsCorrectedLieTrace`), on each
basis of the regular `n`-canonical forms. -/
theorem IsPluricanonicalBasis.exists_isCorrectedLieTrace [IsAlgClosed k] (hg : 2 ≤ genus k K)
    (hq : IsPluricanonicalBasis k x n q) (hn : 1 ≤ n) : ∃ τ, IsCorrectedLieTrace n d q τ hx := by
  -- The operator `T` is the primitive whose commutator with `x` is the Lie derivative.
  let T := liePrimitiveMap k x n (velocity d x)
  -- Both `T (x φ)` and `x T φ` have the polar parts of functions, so their difference does too.
  have no_class (φ) : T.commutator x φ ∈ (n • divForm (diff k x)).approximable :=
    sub_mem (liePrimitive_mem_approximable hx hg hn).1 (liePrimitive_mem_approximable hx hg hn).2
  refine Divisor.exists_isCorrectedTrace hq.linearIndependent hq.span_eq no_class fun i P ↦ ?_
  -- It remains to see that the Lie derivative `ψ (dx)ⁿ` of `q i (dx)ⁿ` has no pole at `P`.
  have hu := P.transcendental_uniformizer
  let ψ := coordinateLift d hx (q i) + lieDerivative k x n (coordinateLift d hu x) (q i)
  suffices P.1 ψ ≤ P.1 (q i) by
    simpa [ψ, T, commutator_liePrimitiveMap hx, -commutator_apply] using this.trans (hq.mem i P)
  -- On the coefficient `q i wⁿ` with respect to `(du)ⁿ`, where `u` is the uniformiser and
  -- `w = dx/du`, it acts as the lift that vanishes on `u`. This lift lowers no order.
  let w := derivation k P.uniformizer x
  have pos : 0 < P.1 (w ^ n) := by
    simp [zero_lt_iff, w, derivation_ne_zero hu.diff_ne_zero hx.diff_ne_zero]
  have coefficient : coordinateLift d hu (q i * w ^ n) = ψ * w ^ n :=
    coordinateLift_mul_derivation_pow hx hu
  have le : P.1 (ψ * w ^ n) ≤ P.1 (q i * w ^ n) := coefficient ▸ P.valuation_coordinateLift_le _
  rwa [map_mul, map_mul, mul_le_mul_iff_left₀ pos] at le

variable (d) in
/-- **Change of coordinate.** There is a constant `σ` such that, for each `n` and each basis of the
regular `n`-canonical forms, a corrected trace `τ` for the coordinate `y` gives the corrected trace
`τ + (6 n² - 6 n + 1) σ` for the coordinate `x`. -/
theorem exists_isCorrectedLieTrace_change_coordinate :
    ∃ σ : k, ∀ (n l : ℕ) (q : Fin l → K) (τ : k), IsPluricanonicalBasis k x n q →
      IsCorrectedLieTrace n d (q · * derivation k y x ^ n) τ hy →
      IsCorrectedLieTrace n d q (τ + mumfordNumber n * σ) hx := by
  -- Let the lifts `a` and `a₀` vanish on `y` and `x`, and put `w = dx/dy`. The velocity of `x` is
  -- the sum of `w` times the velocity of `y` and `g`, where `g d/dx = a - a₀` is a rational field.
  let a₀ := coordinateLift d hx
  set w := derivation k y x
  let g := coordinateLift d hy x
  obtain ⟨σ, change⟩ := exists_isCorrectedTrace_change_coordinate (velocity d y) hx hy
  refine ⟨σ, fun n l q τ hq hτ ↦ ?_⟩
  -- On the coefficients `q i * wⁿ` the lift `a` acts as `a₀` plus the Lie derivative `L` along
  -- `g d/dx`. Pass to the coordinate `x`.
  let L := lieDerivative k x n g ∘ q
  have in_y : IsVectorFieldTrace y n (q · * w ^ n) (fun i ↦ (a₀ (q i) + L i) * w ^ n)
      (velocity d y) τ := by
    simpa [IsCorrectedLieTrace, Function.comp_def, coordinateLift_mul_derivation_pow hx hy, w]
      using! hτ
  have in_x : IsVectorFieldTrace x n q (a₀ ∘ q + L) (w • velocity d y)
      (τ + mumfordNumber n * σ) := change n l q _ τ in_y
  -- Add the rational field, which cancels `L` and has trace zero.
  have rational : IsVectorFieldTrace x n q (-L) (principal g) (0 : k) :=
    hq.isCorrectedTrace_principal hx g
  rw [IsCorrectedLieTrace, velocity_eq_coordinateLift_add hy, add_comm (principal _)]
  simpa only [← map_add, add_neg_cancel_right, add_zero] using in_x.add rational

end Curve
