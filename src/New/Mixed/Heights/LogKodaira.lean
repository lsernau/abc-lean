import Lib.Complex.AdditionFormula
import Lib.Derivation.AnalyticEmbedding
import New.GeneralType.BigPairs.SmallTensors

/-!
# Ratios of forms on subvarieties of a product of cones

This folder bounds the height, and then the complexity, of an optimal point of a subvariety of a
mixed Shimura variety, if the point does not descend (main theorem in `NoDescent`). An inequality
of Szpiro type bounds the height by the conductor and the root discriminant (`Szpiro`), and the
dichotomy makes both a small share of the height. For the pure point below, that inequality is part
of the bounds on the tower (`HasSzpiroBound`); in the fibre over it, it rests on this file.
Read this file, then `FibreArcs`, `Szpiro`,
`PeriodBound` (degree and height bound complexity), `NoDescent`.

This file plays the part of the theorem of Ueno and Kawamata that a subvariety of logarithmic
Kodaira dimension zero in a semi-abelian variety is a coset. Let `f = (f_e)` be the theta functions
of an abelian variety, on its universal cover `E`. The vectors `exp u * f ζ` fill the cone over it,
less the vertex. A point of a product of such cones has one *block* of coordinates
`exp (u_o) f (ζ_o)` for each factor `o`, and it is taken up to a common scalar. It meets the
boundary where a block vanishes. If `E = 0`, each block is one nonzero number and we have a torus.

Let `X` be a subvariety of positive dimension over a subfield `k` of `ℂ` that holds the coefficients
of Riemann's addition formula, and let `X` have a generic point with coordinates in `ℂ` (it has one
if `k` is countable). Main result (`exists_mem_pluriforms_div_notMem_algebraicClosure`):
two tricanonical forms on `X` with logarithmic poles along the boundary have a nonconstant ratio,
unless a nonzero vector field moves the points of `X` along *parabolas*, arcs with all `ζ_o` linear
and all `u_o - u_o'` quadratic in the time. No bounds on degrees or heights occur.
-/

open Set Module Matrix Filter Topology Complex

/-! ### Notation and plan

The function field of `X` is `K`, and its coordinates `x (o, e)` have as indices a block `o : O` and
a member `e : χ`. A *chart* `b` picks a member `b o` of each block with `x (o, b o) ≠ 0`
(`IsChart`). Of `f` only the addition formula is used (`IsAdditionFormula`): there are bilinear
forms `Γ e a` over `k` with `Γ e a (f (ζ + ε), f (ζ - ε)) = 2 f_e(ζ)² F_a(ε)`, where the `F a`, for
`a : A`, are an immersion at `0` and one of them is `1` there.
The *values* of a function `c ∈ K` along the integral curve of a
vector field through a generic point form the germ `Φ c` of a function of the real time `t`, at
`t = 0`; they determine `c` (`Derivation.exists_algHom_germ`). The boundary `Δ` is the set of
valuation rings of `K` at which some block vanishes (`blockBoundary`).

1. Differentiate the formula along a vector field `D` on `X`. In each chart this gives rational
   functions `velocity` and `acceleration` that compute `ζ_o'` and, if this is constant,
   `(u_o - u_o')''` up to a constant (`map_velocity`, `exists_map_acceleration_eq`).
   On an elliptic curve they come
   from the invariant form and from `℘`. Their values do not depend on the chart, so neither do
   they; and the chart of the largest coordinates at a valuation ring bounds their poles there.
2. If the velocities and accelerations are constant along `D`, its integral curves are parabolas. So
   `D = 0` if `D` annihilates all functions with at most triple poles
   (`eq_zero_of_forall_hasAtMostTriplePoles`).
3. Choose invariant forms and forms `dx / x` one after another. Their wedge `Ω` is a canonical form,
   with at most logarithmic poles along `Δ`, that clears the poles of the field `D ≠ 0` on which all
   but the last vanish (`exists_alternatingMap_isTangentAt`).
4. By step 2 some function `c` with at most triple poles is not constant. It is the ratio of the
   forms `c Ω³` and `Ω³` (`exists_mem_pluriforms_div_notMem_algebraicClosure`). -/

namespace FunctionField

variable {k K O χ A : Type} [Field k] [Field K] [Algebra k K] [Fintype χ] {B : Matrix χ χ k}

/-! ### Velocity and acceleration in a function field -/

variable (Γ : χ → A → Matrix χ χ k) (x : O × χ → K) (b : O → χ) (D : Derivation k K K)

section

variable (o o' : O) (a : A)

/-- The coordinates `x (o, e)` with a fixed first index `o` form a *block*, a point of a projective
space. A *chart* `b` picks in each block a coordinate `x (o, b o)` that is not zero, and so a
standard affine chart of the product of these spaces. -/
def IsChart : Prop := ∀ o, x (o, b o) ≠ 0

/-- The block `o` of coordinates, divided by its member `x (o, b o)`: affine coordinates on the
projective space of this block. -/
def block (e : χ) : K := x (o, e) / x (o, b o)

/-- The *boundary*: the valuation rings at which some block contains no largest coordinate, so that
the projective point `x` reduces to a point outside the product of cones. For the torus `𝔾ₘ`, with
`x = (1, t)`, these are the zero and the pole of `t`. -/
def blockBoundary : Set (ValuationSubring K) :=
  {V | ¬∀ o, ∃ e, InChart x (o, e) V}

/-- An invariant one-form of the abelian variety, read on the block `o`. Its value on a vector
field `D` is a coordinate of the velocity with which `D` moves the point of the abelian variety
(`map_velocity`). The form is `B (dξ, ξ)`, where `ξ = block x b o` and `B = Γ (b o) a` is a bilinear
form of the addition formula `B (f (ζ + ε), f (ζ - ε)) = 2 f_(b o)(ζ)² F_a(ε)`. On an elliptic
curve it is a multiple of `dζ`. -/
def velocity : Dual K (Derivation k K K) where
  toFun D := D ∘ block x b o ⬝ᵥ (Γ (b o) a).map (algebraMap k K) *ᵥ block x b o
  map_add' D D' := by simp [Pi.add_comp]
  map_smul' c D := by simp [Pi.smul_comp]

variable (k) in
/-- The logarithmic differential `dr / r` of the ratio `r = x (o, b o) / x (o', b o')`. On a torus
it is an invariant form. In general it computes the velocity along the torus of the fields that do
not move the points of the abelian variety (`map_logRatio_of_velocity_eq_zero`). -/
def logRatio : Dual K (Derivation k K K) := Derivation.logForm k (x (o, b o) / x (o', b o'))

/-- A `℘`-function of the abelian variety along the vector field `D`, read on the block `o`. It is
`B (D² ξ, ξ)`, with `ξ` and `B` as in `velocity`. If `D` moves the point `ζ` of the abelian
variety at constant speed and `F_a(0) = 1`, it is `-D² log f_(b o)(ζ)` up to a constant, as
Weierstrass's `℘` is `-(log σ)''` (`exists_map_weierstrassP_eq`). -/
def weierstrassP : K := D ∘ D ∘ block x b o ⬝ᵥ (Γ (b o) a).map (algebraMap k K) *ᵥ block x b o

/-- The acceleration with which the vector field `D` moves a point along the torus, as a rational
function. Let `r = x (o, b o) / x (o', b o')` be `exp w * f_(b o)(ζ) / f_(b o')(ζ')`, so that `w` is
a coordinate on the universal cover of the torus. If `D` moves `ζ` and `ζ'` at constant speed and
`F_a(0) = 1`, the
`℘`-functions cancel the theta functions in `D² log r`, and `D² w` is left, up to a constant
(`exists_map_acceleration_eq`). -/
def acceleration : K :=
  D (logRatio k x b o o' D) + weierstrassP Γ x b D o a - weierstrassP Γ x b D o' a

/-- The poles of the function `c` are at most three times those of the vector field `D`, counted
logarithmically along the boundary: if `w ∈ V` clears the pole of `D` at a valuation ring `V`, so
that `w • D` is tangent there (`IsTangentAt`), then `w ^ 3` clears that of `c`. Second derivatives
along `D` are the model. If the logarithmic canonical form `Ω` clears the poles of `D`, then `c Ω³`
is a logarithmic tricanonical form. -/
def HasAtMostTriplePoles (c : K) : Prop := ∀ V : ValuationSubring K, V.IsOver k →
  ∀ w ∈ V, IsTangentAt (blockBoundary x) V (w • D) → w ^ 3 * c ∈ V

end

variable {Γ x b D} {a : A} {V : ValuationSubring K}

/-- A bilinear form over `k` has values in a subalgebra on vectors with entries in it. -/
theorem dotProduct_mulVec_mem {R : Subalgebra k K} {y y' : χ → K} (hy : ∀ e, y e ∈ R)
    (hy' : ∀ e, y' e ∈ R) : y ⬝ᵥ B.map (algebraMap k K) *ᵥ y' ∈ R :=
  sum_mem fun e _ ↦ mul_mem (hy e) (sum_mem fun e' _ ↦ mul_mem (R.algebraMap_mem _) (hy' e'))

/-! ### Poles in the chart of the largest coordinates

Let each `x (o, b o)` have the largest valuation at `V` in its block (`chart`). Poles are tested on
the vector fields that have no pole at `V` and are tangent to the boundary (`IsTangentAt`). -/

section

variable (chart : ∀ o, InChart (x ⟨o, ·⟩) (b o) V)
include chart

omit [Fintype χ] in
/-- The logarithmic differential of the ratio of the largest coordinates of two blocks has a value
in `V` on a field that is tangent to the boundary: off the boundary the ratio is a unit. -/
theorem logRatio_apply_mem_of_inChart (tangent : IsTangentAt (blockBoundary x) V D) (o o') :
    logRatio k x b o o' D ∈ V := by
  -- We must show that the ratio has valuation one if `V` is off the boundary. Then each block has a
  -- largest coordinate of all, so the `x (o, b o)` are such, and have one valuation.
  refine tangent _ trivial fun off ↦ ?_
  have largest (o l) : V.valuation (x l) ≤ V.valuation (x (o, b o)) :=
    have ⟨e, he⟩ : ∃ e, InChart x (o, e) V := not_not.1 off o
    (he.valuation_le l).trans ((chart o).valuation_le e)
  rw [map_div₀, (largest o' _).antisymm (largest o _)]
  exact div_self (V.valuation.ne_zero_iff.2 (chart o').1)

/-- **The poles of an acceleration are at most three times those of the vector field.** Let each
`x (o, b o)` have the largest valuation at `V` in its block. If `w ∈ V` and `w • D` is tangent at
`V` (`IsTangentAt`) to the locus where a block vanishes (`blockBoundary`), then `w ^ 3` clears the
pole of the function `acceleration`. -/
theorem pow_mul_acceleration_mem (hV : V.IsOver k) {w} (hw : w ∈ V)
    (tangent : IsTangentAt (blockBoundary x) V (w • D)) (o o') :
    w ^ 3 * acceleration Γ x b D o o' a ∈ V := by
  -- If `w` clears the pole of `g`, then `w ^ 3` clears that of `D g`. This applies to `g = D ξ`, as
  -- the blocks `ξ` are integral, and to the logarithmic derivative.
  have cube {g} (clears : w * g ∈ V) : w ^ 3 * D g ∈ V := by
    have double : w ^ 2 * (w • D) g ∈ V := tangent.sq_mul_apply_mem (subset_univ _) hw clears
    simpa [pow_succ, mul_assoc] using double
  have base (o) : w ^ 3 * weierstrassP Γ x b D o a ∈ V := by
    rw [weierstrassP, ← smul_eq_mul, ← smul_dotProduct]
    exact dotProduct_mulVec_mem (R := hV.toSubalgebra)
      (cube <| tangent.apply_mem <| (chart o).2 ·) (chart o).2
  have fibre : w ^ 3 * D (logRatio k x b o o' D) ∈ V :=
    cube (by simpa only [map_smul] using! logRatio_apply_mem_of_inChart chart tangent o o')
  rw [acceleration, mul_sub, mul_add]
  exact sub_mem (add_mem fibre (base o)) (base o')

end

/-! ### Values along an integral curve -/

variable [Algebra k ℂ] {Φ : K →ₐ[k] Germ (𝓝 (0 : ℝ)) ℂ}

/-- Taking values along a curve commutes with a bilinear form over `k`. -/
theorem map_dotProduct_mulVec {y y' : χ → K} {g g' : χ → ℝ → ℂ}
    (hy : ∀ e, Φ (y e) = .ofFun (g e)) (hy' : ∀ e, Φ (y' e) = .ofFun (g' e)) :
    Φ (y ⬝ᵥ B.map (algebraMap k K) *ᵥ y') =
      .ofFun fun t ↦ (g · t) ⬝ᵥ B.map (algebraMap k ℂ) *ᵥ (g' · t) := by
  -- Both sides are the germ of one sum of products.
  calc _ = Germ.coeRingHom (𝓝 0) (∑ e, g e * ∑ e', algebraMap k _ (B e e') * g' e') := by
        simp only [dotProduct, mulVec, map_sum, map_mul, Matrix.map_apply, AlgHom.commutes, hy, hy']
        rfl
    _ = _ := congrArg Germ.ofFun (funext fun t ↦ by simp [dotProduct, mulVec])

/-- A function is zero if and only if its values are. -/
theorem eq_zero_iff_of_map_eq {c g} (hc : Φ c = .ofFun g) : c = 0 ↔ g =ᶠ[𝓝 0] 0 := by
  rw [← map_eq_zero Φ, hc, ← Germ.coe_zero, Germ.coe_eq]

/-- **Functions with the same values in all charts agree.** So a function `c b` may be read in the
chart `e` of the largest coordinates at a given valuation ring `V`. -/
theorem IsChart.exists_inChart_and_eq (hb : IsChart x b) {c : (O → χ) → K} {γ}
    (values : ∀ {e}, IsChart x e → Φ (c e) = γ) (V : ValuationSubring K) :
    ∃ e, (∀ o, InChart (x ⟨o, ·⟩) (e o) V) ∧ c b = c e := by
  choose e chart using fun o ↦ exists_inChart (Function.ne_iff.2 ⟨_, hb o⟩ : (x ⟨o, ·⟩) ≠ 0) V
  exact ⟨e, chart, Φ.injective ((values hb).trans (values fun o ↦ (chart o).1).symm)⟩

variable {E : Type} [Finite O] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → χ → ℂ}
  {F : A → E → ℂ} {ζ ζ' : O → ℝ → E} {u : O → ℝ → ℂ}
  (formula : IsAdditionFormula f (fun e a ↦ (Γ e a).map (algebraMap k ℂ)) F)

variable (x D Φ f ζ u) in
/-- The embedding `Φ` takes each function of `K` to the germ, at the real time `t = 0`, of its
values along an integral curve of the vector field `D` through a generic point; and the arc `(ζ, u)`
is a lift of this curve to the universal cover of the product of cones. -/
structure IsLiftedCurve : Prop where
  /-- The differential equation: the values of `D c` are the derivatives of those of `c`. -/
  derivation : ∀ {c g}, Φ c = .ofFun g → Φ (D c) = .ofFun (deriv g)
  /-- The points `ζ_o` above the abelian variety are analytic in the time. -/
  analyticAt_point (o) : AnalyticAt ℝ (ζ o) 0
  /-- So are the logarithms `u_o` of the scalars. -/
  analyticAt_exponent (o) : AnalyticAt ℝ (u o) 0
  /-- The values of the coordinates `x (o, e)` are proportional to the `exp (u_o) f_e (ζ_o)`. -/
  ratio (i j : O × χ) : Φ (x i / x j) =
    .ofFun fun t ↦ exp (u i.1 t - u j.1 t) * f (ζ i.1 t) i.2 / f (ζ j.1 t) j.2

namespace IsLiftedCurve

section

variable (curve : IsLiftedCurve x D Φ f ζ u)
include curve
omit [Fintype χ]

/-- Only the germ of `ζ` counts: an arc that starts as a line may be replaced by the line. -/
theorem congr (eq : ∀ o, ζ o =ᶠ[𝓝 0] ζ' o) : IsLiftedCurve x D Φ f ζ' u :=
  { curve with
    analyticAt_point o := (curve.analyticAt_point o).congr (eq o)
    ratio i j := by
      rw [curve.ratio, Germ.coe_eq]
      filter_upwards [eventually_all.2 eq] with t eq
      rw [eq, eq] }

omit [Finite O] in
/-- The affine coordinates of a block have the values `f / f_(b o)` at `ζ_o`. -/
theorem map_block (o e) : Φ (block x b o e) = .ofFun fun t ↦ f (ζ o t) e / f (ζ o t) (b o) := by
  simpa using! curve.ratio (o, e) (o, b o)

/-- The curve stays in each chart `b`: the ratio of `x (o, b o)` to itself has the value one. -/
theorem eventually_ne_zero (hb : IsChart x b) : ∀ᶠ t in 𝓝 0, ∀ o, f (ζ o t) (b o) ≠ 0 := by
  refine eventually_all.2 fun o ↦ ?_
  have one := curve.ratio (o, b o) (o, b o)
  rw [div_self (hb o), map_one] at one
  exact (Germ.coe_eq.1 one).mono fun t eq zero ↦ by simp [zero] at eq

end

include formula

section

variable [CompleteSpace E] (curve : IsLiftedCurve x D Φ f ζ u) (hb : IsChart x b)
include curve hb

/-- The logarithmic derivative of `x (o, b o) / x (o', b o')` along `D` has the values
`(u_o - u_o')' + (log β_o)' - (log β_o')'`, where `β_o = f_(b o) (ζ_o)`. -/
theorem map_logRatio (o o') : Φ (logRatio k x b o o' D) = .ofFun (deriv (u o - u o') +
    logDeriv (fun t ↦ f (ζ o t) (b o)) - logDeriv fun t ↦ f (ζ o' t) (b o')) := by
  have ratio := curve.ratio (o, b o) (o', b o')
  refine (Germ.map_div_eq_ofFun (curve.derivation ratio) ratio).trans (Germ.coe_eq.2 ?_)
  filter_upwards [curve.eventually_ne_zero hb,
    eventually_all.2 fun o ↦ (curve.analyticAt_point o).eventually_analyticAt,
    eventually_all.2 fun o ↦ (curve.analyticAt_exponent o).eventually_analyticAt] with t ne hζ hu
  -- The values are `g' / g` for `g = exp (u_o - u_o') β_o / β_o'`. All factors are differentiable,
  -- so `simp` expands `g'` by the product and quotient rules; then clear the denominators.
  have hf (z) := (formula.analyticAt_left z).differentiableAt
  replace hζ (o) := (hζ o).differentiableAt
  replace hu (o) := (hu o).differentiableAt
  simp (disch := first | exact ne _ | fun_prop) [logDeriv]
  field [ne o, ne o']

/-- The differentials of the `F a` at zero are linear coordinates on `E`. On a lifted curve the
values of `velocity Γ x b o a D` are the derivatives in the time of these coordinates of the point
`ζ_o`. -/
theorem map_velocity (o a) :
    Φ (velocity Γ x b o a D) = .ofFun (deriv (fderiv ℝ (F a) 0 ∘ ζ o)) := by
  -- The values are `B (ξ', ξ)` with `ξ = f / f_(b o)`; the addition formula computes this.
  refine (map_dotProduct_mulVec (fun e ↦ curve.derivation (curve.map_block o e))
    (curve.map_block o)).trans (Germ.coe_eq.2 ?_)
  filter_upwards [curve.eventually_ne_zero hb, (curve.analyticAt_point o).eventually_analyticAt]
    with t ne hζ
  have speed := hζ.differentiableAt.hasDerivAt
  rw [formula.bilinear_deriv_affineCoords_eq_fderiv a speed (ne o)]
  exact ((fderiv ℝ (F a) 0).hasFDerivAt.comp_hasDerivAt t speed).deriv.symm

/-- If the velocities of `D` are zero, the points `ζ_o` rest. -/
theorem eventuallyEq_const (rests : ∀ o a, velocity Γ x b o a D = 0) (o) :
    ζ o =ᶠ[𝓝 0] fun _ ↦ ζ o 0 := by
  -- The coordinates `d F_a(0) ζ_o` have the derivative zero.
  have still (a) : iteratedDeriv 1 (fderiv ℝ (F a) 0 ∘ ζ o) =ᶠ[𝓝 0] 0 := by
    rw [iteratedDeriv_one, ← eq_zero_iff_of_map_eq (curve.map_velocity formula hb o a), rests]
  -- They determine `ζ_o` (`formula.eq_zero`), so it is its Taylor polynomial of degree zero.
  filter_upwards [(curve.analyticAt_point o).eventually_eq_taylor _ formula.eq_zero still]
  simp

/-- If the velocities of `D` are constant along `D`, the points `ζ_o` run on lines. -/
theorem eventuallyEq_add_smul (steady : ∀ o a, D (velocity Γ x b o a D) = 0) (o) :
    ζ o =ᶠ[𝓝 0] (ζ o 0 + · • deriv (ζ o) 0) := by
  -- The coordinates `d F_a(0) ζ_o` have the second derivative zero.
  have straight (a) : iteratedDeriv 2 (fderiv ℝ (F a) 0 ∘ ζ o) =ᶠ[𝓝 0] 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      ← eq_zero_iff_of_map_eq (curve.derivation (curve.map_velocity formula hb o a)), steady]
  -- They determine `ζ_o` (`formula.eq_zero`), so it is its Taylor polynomial of degree one.
  filter_upwards [(curve.analyticAt_point o).eventually_eq_taylor _ formula.eq_zero straight]
  simp [Finset.sum_range_succ]

/-- If the velocities of `D` are zero, the theta functions are constant on the curve. So in each
chart `e` the logarithmic derivative has the values `(u_o - u_o')'`. -/
theorem map_logRatio_of_velocity_eq_zero (rests : ∀ o a, velocity Γ x b o a D = 0) (o o') {e}
    (he : IsChart x e) : Φ (logRatio k x e o o' D) = .ofFun (deriv (u o - u o')) := by
  simpa using (curve.congr (curve.eventuallyEq_const formula hb rests)).map_logRatio formula he o o'

end

variable {z ν : O → E} (curve : IsLiftedCurve x D Φ f (fun o t ↦ z o + t • ν o) u)
  (ha : F a 0 = 1)
include curve ha

/-- **The `℘`-function is the second logarithmic derivative of a theta function.** Let the points
`ζ_o` run on lines `z_o + t ν_o`, and let `F a 0 = 1`. For each block `o` there is a constant `c`
such that in each chart `b` the values of `weierstrassP` are `c - (log β)''`, where
`β = f_(b o) (ζ_o)`. -/
theorem exists_map_weierstrassP_eq (o) : ∃ c, ∀ {b}, IsChart x b →
    Φ (weierstrassP Γ x b D o a) =
      .ofFun (c - deriv (logDeriv fun t : ℝ ↦ f (z o + t • ν o) (b o)) ·) := by
  -- The block has the values `ξ = f / β`, so the `℘`-function has the values `B (ξ'', ξ)`.
  refine ⟨deriv (deriv fun s : ℝ ↦ F a (s • ν o)) 0 / 2, fun {b} hb ↦ ?_⟩
  let ξ (e) (t : ℝ) := f (z o + t • ν o) e / f (z o + t • ν o) (b o)
  have blocks (e) : Φ (block x b o e) = .ofFun (ξ e) := curve.map_block o e
  have values : Φ (weierstrassP Γ x b D o a) = .ofFun fun t ↦
      (fun e ↦ deriv (deriv (ξ e)) t) ⬝ᵥ (Γ (b o) a).map (algebraMap k ℂ) *ᵥ (ξ · t) :=
    map_dotProduct_mulVec (fun e ↦ curve.derivation (curve.derivation (blocks e))) blocks
  -- The addition formula reads `B (ξ'', ξ) = φ''(0) / 2 - φ(0) (log β)''` for `φ s = F a (s ν)`.
  rw [values, Germ.coe_eq]
  filter_upwards [curve.eventually_ne_zero hb] with t ne
  simpa [ha] using (formula.bilinear_deriv_affineCoords_along_line a _ _ (ne o)).2

/-- **The function `acceleration` computes the second derivative of the coordinate on the torus.**
Let the points `ζ_o` run on lines, and let the factor `F a` of the addition formula be one at zero.
For blocks `o` and `o'` there is a constant `c` such that in each chart `b` the acceleration has the
values `(u_o - u_o')'' + c`. -/
theorem exists_map_acceleration_eq [CompleteSpace E] (o o') : ∃ c, ∀ {b}, IsChart x b →
    Φ (acceleration Γ x b D o o' a) = .ofFun (deriv (deriv (u o - u o')) · + c) := by
  -- The logarithmic derivative has the values `w + L o - L o'`, for `w = (u_o - u_o')'` and the
  -- logarithmic derivatives `L o` of the theta functions `β o`. All three terms are analytic.
  choose c weierstrass using curve.exists_map_weierstrassP_eq formula ha
  refine ⟨c o - c o', fun {b} hb ↦ ?_⟩
  let w := deriv (u o - u o')
  let β (o) (t : ℝ) := f (z o + t • ν o) (b o)
  let L (o) := logDeriv (β o)
  have hw : AnalyticAt ℝ w 0 :=
    ((curve.analyticAt_exponent o).sub (curve.analyticAt_exponent o')).deriv
  have hβ (o) : AnalyticAt ℝ (β o) 0 :=
    (analyticAt_pi_iff.1 (formula.analyticAt_left _) _).comp (curve.analyticAt_point o)
  have hL (o) : AnalyticAt ℝ (L o) 0 :=
    (hβ o).deriv.div (hβ o) ((curve.eventually_ne_zero hb).self_of_nhds o)
  -- The `℘`-functions have the values `c o - (L o)'`, so the terms `(L o)'` cancel.
  have values : Φ (acceleration Γ x b D o o' a) = .ofFun fun t ↦
      deriv (w + L o - L o') t + (c o - deriv (L o) t) - (c o' - deriv (L o') t) := by
    rw [acceleration, map_sub, map_add, curve.derivation (curve.map_logRatio formula hb o o'),
      weierstrass o hb, weierstrass o' hb]
    rfl
  rw [values, Germ.coe_eq]
  filter_upwards [hw.eventually_analyticAt, (hL o).eventually_analyticAt,
    (hL o').eventually_analyticAt] with t hw hL hL'
  simp [hw.differentiableAt, hL.differentiableAt, hL'.differentiableAt]
  ring

end IsLiftedCurve

/-! ### A ratio of forms -/

variable (ζ u) in
/-- The arc `(ζ, u)` in the universal cover of the product of cones is a *parabola* for small times,
up to the common scalar. Points and the orbits of one-parameter subgroups of a torus are
examples. -/
structure IsParabola : Prop where
  /-- The points `ζ_o` are linear in the time. -/
  linear (o) : ∃ ν, ζ o =ᶠ[𝓝 0] (ζ o 0 + · • ν)
  /-- The coordinates `u_o - u_o'` above the torus are quadratic in the time. -/
  quadratic (o o') : iteratedDeriv 3 (u o - u o') =ᶠ[𝓝 0] 0

variable (k x f) in
/-- The standing hypothesis. The variety with the coordinates `x` lies in a product of cones over
the image of `f`, has a generic point over `k` with coordinates in `ℂ` (the case `D = 0` below), and
no vector field `D ≠ 0` moves all its points along parabolas. On a torus the
cosets of subtori of positive dimension fail this, and the curve `x + y = 1` in `𝔾ₘ²` over `ℚ`
satisfies it. -/
structure IsNotRuledByParabolas : Prop where
  /-- No block vanishes. -/
  exists_isChart : ∃ b, IsChart x b
  /-- Each field `D` has a lifted integral curve that is no parabola unless `D = 0`. -/
  exists_isLiftedCurve (D : Derivation k K K) :
    ∃ Φ ζ u, IsLiftedCurve x D Φ f ζ u ∧ (IsParabola ζ u → D = 0)

namespace IsNotRuledByParabolas

variable [CompleteSpace E] (h : IsNotRuledByParabolas k x f)
include h formula

/-- The velocities, read in any chart `b`, have no pole on a tangent field. -/
theorem velocity_apply_mem (hb : IsChart x b) (hV : V.IsOver k)
    (tangent : IsTangentAt (blockBoundary x) V D) (o a) : velocity Γ x b o a D ∈ V := by
  -- In the chart `e` of the largest coordinates the block `ξ` is integral, hence so are `D ξ` and
  -- `B (D ξ, ξ)`.
  obtain ⟨Φ, ζ, u, curve, -⟩ := h.exists_isLiftedCurve D
  obtain ⟨e, chart, same : velocity Γ x b o a D = velocity Γ x e o a D⟩ :=
    hb.exists_inChart_and_eq (curve.map_velocity formula · o a) V
  have integral : ∀ l, block x e o l ∈ V := (chart o).2
  rw [same]
  exact dotProduct_mulVec_mem (R := hV.toSubalgebra) (tangent.apply_mem <| integral ·) integral

/-! Let the velocities of `D` be zero (`rests`), so that `D` moves points along the torus only. -/

section

variable (hb : IsChart x b) (rests : ∀ o a, velocity Γ x b o a D = 0)
include hb rests

/-- The forms `d log (x (o, b o) / x (o', b o'))`, read in any chart `b`, have no pole on a tangent
field whose velocities are zero. -/
theorem logRatio_apply_mem (tangent : IsTangentAt (blockBoundary x) V D) (o o') :
    logRatio k x b o o' D ∈ V := by
  -- On a lifted curve the values are `(u_o - u_o')'` in all charts. So we may pass to the chart `e`
  -- of the largest coordinates.
  obtain ⟨Φ, ζ, u, curve, -⟩ := h.exists_isLiftedCurve D
  obtain ⟨e, chart, same : logRatio k x b o o' D = logRatio k x e o o' D⟩ :=
    hb.exists_inChart_and_eq (curve.map_logRatio_of_velocity_eq_zero formula hb rests o o') V
  rw [same]
  exact logRatio_apply_mem_of_inChart chart tangent o o'

/-- Let `f` have an addition formula, and let no nonzero vector field move the points of the variety
along parabolas (`IsNotRuledByParabolas`). Let `b` be a chart, a choice of a nonzero coordinate in
each block. If the invariant forms `velocity` of this chart vanish on a vector field `D` (`rests`),
and so do the forms `d log (x (o, b o) / x (o', b o'))` (`logRatio`), then `D = 0`. -/
theorem eq_zero_of_velocity_of_logRatio_eq_zero (zero : ∀ o o', logRatio k x b o o' D = 0) :
    D = 0 := by
  -- On the lifted curve the `ζ_o` and the `u_o - u_o'` are constant, so it is a parabola.
  obtain ⟨Φ, ζ, u, curve, rigid : IsParabola ζ u → D = 0⟩ := h.exists_isLiftedCurve D
  have constant (o o') : deriv (u o - u o') =ᶠ[𝓝 0] 0 := by
    rw [← eq_zero_iff_of_map_eq (curve.map_logRatio_of_velocity_eq_zero formula hb rests o o' hb),
      zero]
  exact rigid {
    linear o := ⟨0, by simpa using curve.eventuallyEq_const formula hb rests o⟩
    quadratic o o' := by simpa [iteratedDeriv_succ] using (constant o o').deriv.deriv }

end

/-- **A field that annihilates all functions with at most triple poles is zero.** These are the
functions whose poles are at most three times those of the field (`HasAtMostTriplePoles`), as
velocities are, and accelerations once the velocities are constant along the field. -/
theorem eq_zero_of_forall_hasAtMostTriplePoles
    (kills : ∀ c, HasAtMostTriplePoles x D c → D c = 0) : D = 0 := by
  -- We show that the lifted curve is a parabola. The velocities are such functions, so `ζ` is
  -- linear.
  obtain ⟨Φ, ζ, u, curve, rigid : IsParabola ζ u → D = 0⟩ := h.exists_isLiftedCurve D
  obtain ⟨b, hb⟩ := h.exists_isChart
  have steady (o a) : D (velocity Γ x b o a D) = 0 := kills _ fun V hV w hw tangent ↦ by
    have pole : w * velocity Γ x b o a D ∈ V := by
      simpa using h.velocity_apply_mem formula hb hV tangent o a
    simpa only [pow_succ, mul_assoc] using mul_mem (pow_mem hw 2) pole
  have line : ∀ o, ζ o =ᶠ[𝓝 0] (ζ o 0 + · • deriv (ζ o) 0) :=
    curve.eventuallyEq_add_smul formula hb steady
  refine rigid ⟨fun o ↦ ⟨_, line o⟩, fun o o' ↦ ?_⟩
  -- Then the acceleration has the same values in all charts, so it is such a function too.
  obtain ⟨a, ha⟩ := formula.exists_eq_one
  let w := deriv (deriv (u o - u o'))
  obtain ⟨c, values : ∀ {e}, IsChart x e → Φ (acceleration Γ x e D o o' a) = .ofFun (w · + c)⟩ :=
    (curve.congr line).exists_map_acceleration_eq formula ha o o'
  have uniform : D (acceleration Γ x b D o o' a) = 0 := kills _ fun V hV _ hw tangent ↦ by
    obtain ⟨e, chart, same : _ = acceleration Γ x e D o o' a⟩ := hb.exists_inChart_and_eq values V
    exact same ▸ pow_mul_acceleration_mem chart hV hw tangent o o'
  -- So the derivative `(u_o - u_o')'''` of its values is zero.
  have third : deriv (w · + c) =ᶠ[𝓝 0] 0 :=
    (eq_zero_iff_of_map_eq (curve.derivation (values hb))).1 uniform
  simpa [iteratedDeriv_succ] using third

/-- **A one-form without poles on a family of vector fields.** Let the fields `Θ θ` not all be zero.
There is a one-form `φ` with some `φ (Θ θ) ≠ 0` such that `φ (Θ θ)` lies in a valuation ring `V`
whenever `Θ θ` is tangent at `V` to the locus where a block vanishes (`blockBoundary`). -/
theorem exists_form_apply_mem {ι : Type} {Θ : ι → Derivation k K K} (ne : ∃ θ, Θ θ ≠ 0) :
    ∃ φ : Dual K (Derivation k K K), (∃ θ, φ (Θ θ) ≠ 0) ∧ ∀ {V : ValuationSubring K}, V.IsOver k →
      ∀ {θ}, IsTangentAt (blockBoundary x) V (Θ θ) → φ (Θ θ) ∈ V := by
  -- Take a velocity, if one is not zero on the family.
  obtain ⟨b, hb⟩ := h.exists_isChart
  by_cases! rests : ∃ θ o a, velocity Γ x b o a (Θ θ) ≠ 0
  · obtain ⟨θ, o, a, moves⟩ := rests
    exact ⟨_, ⟨θ, moves⟩, fun hV _ tangent ↦ h.velocity_apply_mem formula hb hV tangent o a⟩
  -- Otherwise take a logarithmic form that is not zero on the family.
  obtain ⟨θ, ne⟩ := ne
  obtain ⟨o, o', moves⟩ : ∃ o o', logRatio k x b o o' (Θ θ) ≠ 0 := by
    by_contra! zero
    exact ne (h.eq_zero_of_velocity_of_logRatio_eq_zero formula hb (rests θ) zero)
  exact ⟨_, ⟨θ, moves⟩, fun _ θ tangent ↦ h.logRatio_apply_mem formula hb (rests θ) tangent o o'⟩

variable [CharZero k] {n} {τ : Fin n → K} (basis : IsTranscendenceBasis k τ)
include basis

/-- **Vector-valued differential forms without poles.** For `1 ≤ m ≤ dim X` there is a nonzero
alternating map `Θ` from `m`-tuples of vector fields to vector fields that has no poles: if the
arguments are tangent to the boundary at a valuation ring `V` (`IsTangentAt`), so is the value. For
`m = dim X` it is `Ω ⊗ D`, for a canonical form `Ω` that clears the poles of the vector field
`D`. -/
theorem exists_alternatingMap_isTangentAt {m} (pos : 1 ≤ m) (le : m ≤ n) :
    ∃ Θ : Derivation k K K [⋀^Fin m]→ₗ[K] Derivation k K K, (∃ θ, Θ θ ≠ 0) ∧
      ∀ {V : ValuationSubring K}, V.IsOver k → ∀ {θ},
        (∀ l, IsTangentAt (blockBoundary x) V (θ l)) → IsTangentAt (blockBoundary x) V (Θ θ) := by
  obtain ⟨B, -⟩ := basis.exists_basis_eq_partials
  induction m, pos using Nat.le_induction with
  | base =>
    -- Start from the identity.
    exact ⟨.ofSubsingleton K _ _ 0 .id, ⟨fun _ ↦ B ⟨0, le⟩, B.ne_zero _⟩, fun _ _ hθ ↦ hθ 0⟩
  | succ m _ ih =>
    -- The next form is `Θ' θ = ∑ ± φ (Θ (θ without θ j)) • θ j`. Its coefficients `c j` lie in `V`,
    -- so `d log u` is integral on it if it is on all `θ j`.
    obtain ⟨Θ, ne, tangent⟩ := ih (by omega)
    obtain ⟨φ, φ_ne, integral⟩ := h.exists_form_apply_mem formula ne
    obtain ⟨Θ', ne', expand⟩ := (φ.compAlternatingMap Θ).exists_eq_sum_smul (DFunLike.ne_iff.2 φ_ne)
      (by simpa [finrank_eq_card_basis B] using le)
    refine ⟨Θ', DFunLike.ne_iff.1 ne', fun {V} hV θ hθ u _ hu ↦ ?_⟩
    let c (j : Fin (m + 1)) := (-1) ^ (j : ℕ) • φ (Θ (j.removeNth θ))
    have coeff (j) : c j ∈ V := zsmul_mem (integral hV (tangent hV fun _ ↦ hθ _)) _
    have value : Θ' θ u / u = ∑ j, c j * (θ j u / u) := by
      simp [expand, c, Finset.sum_div, mul_div_assoc, mul_assoc]
    exact value ▸ sum_mem fun j _ ↦ mul_mem (coeff j) (hθ j u trivial hu)

/-- **Two tricanonical forms have a nonconstant ratio** (after Ueno). Let the dimension be positive
and `τ` the transcendence basis. Then there are forms `g (dτ)³` and `g' (dτ)³` with logarithmic
poles along the boundary whose ratio is not constant, that is, not algebraic over `k`. The exponent
is three as second derivatives along a field have at most three times its poles. -/
theorem exists_mem_pluriforms_div_notMem_algebraicClosure (pos : 0 < n) :
    ∃ g ∈ pluriforms k τ 3 (blockBoundary x),
      ∃ g' ∈ pluriforms k τ 3 (blockBoundary x), g' / g ∉ algebraicClosure k K := by
  -- Take `Θ` of top degree. It is `Ω ⊗ D` for the canonical form `Ω = φ ∘ Θ = g dτ` and a field `D`
  -- with `φ D = 1`.
  obtain ⟨Θ, ne, tangent⟩ := h.exists_alternatingMap_isTangentAt formula basis pos le_rfl
  obtain ⟨φ, ⟨θ₀, φ_ne⟩, integral⟩ := h.exists_form_apply_mem formula ne
  have top (θ) : Θ θ = jacobian θ τ • Θ (partials k τ) := by
    obtain ⟨B, hB⟩ := basis.exists_basis_eq_partials
    rw [Θ.apply_eq_det_smul B, B.jacobian_eq_jacobian_mul_det, hB, basis.jacobian_self, one_mul]
  let g := φ (Θ (partials k τ))
  have g_ne : g ≠ 0 := right_ne_zero_of_mul (by rwa [top, map_smul] at φ_ne)
  let D := g⁻¹ • Θ (partials k τ)
  have one : φ D = 1 := by simp [D, g, g_ne]
  -- If `c` has poles at most three times those of `D`, then `c Ω³` is one of the forms.
  have form (c) (poles : HasAtMostTriplePoles x D c) :
      c * g ^ 3 ∈ pluriforms k τ 3 (blockBoundary x) := fun V hV θ hθ ↦ by
    have tangent := tangent hV.isOver hθ
    have value : jacobian θ τ * g ∈ V := by simpa [top θ] using integral hV.isOver tangent
    have clears : (jacobian θ τ * g) ^ 3 * c ∈ V :=
      poles V hV.isOver _ value (by simpa [top θ, D, smul_smul, g_ne] using tangent)
    exact mem_of_eq_of_mem (by ring) clears
  -- This holds for `c = 1`, and as `D ≠ 0` it holds for some `c` with `D c ≠ 0`.
  obtain ⟨c, poles, moves⟩ : ∃ c, HasAtMostTriplePoles x D c ∧ D c ≠ 0 := by
    by_contra! kills
    simp [h.eq_zero_of_forall_hasAtMostTriplePoles formula kills] at one
  refine ⟨_, form 1 fun V _ w hw _ ↦ by simpa using pow_mem hw 3, _, form c poles, ?_⟩
  rw [one_mul, mul_div_cancel_right₀ c (pow_ne_zero 3 g_ne)]
  exact mt D.apply_eq_zero_of_mem_algebraicClosure moves

end IsNotRuledByParabolas

end FunctionField
