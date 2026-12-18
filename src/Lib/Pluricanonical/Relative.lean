import Lib.Pluricanonical.Values
import Lib.Valuation.ZariskiRiemann.UniformBounds

/-!
# Pluricanonical forms on a fibration

This file compares pluricanonical forms on the generic fibre of a fibration with those on its total
space. Let `k ⊆ Ω ⊆ R` be function fields of characteristic zero, with transcendence bases `t` of
the base `Ω / k` and `y` of the fibre `R / Ω`. A function `f ∈ R` stands for the form `f (dy)^l` on
the fibre and for `f (dt ∧ dy)^l` on the total space. Write `K` for the divisor of `dt ∧ dy` and `H`
for the divisor of poles of `t`.

Forms on the total space restrict to the fibre (`IsDivisorial.formsAt_total_le_fibre`), by inserting
lifts of the fields `∂/∂t`. So sections of `l K + c H` are regular forms on the fibre.
Conversely, the poles of a regular form on the fibre are bounded by those of finitely many functions
on the base. A polynomial in `t` moves these poles to `H` (`pow_mul_mem_twistedPluriforms`), so a
multiple of the form is such a section for some `c` (`exists_smul_mem_twistedPluriforms`).
Automorphisms preserve bounds on poles (`map_mem_twistedPluriforms`). These facts are used for easy
addition, the Künneth formula, weak positivity and the fibre power theorem.

Reference: Kawamata, Characterization of abelian varieties, Compositio 43, 1981, Thm 5; Temkin,
Metrization of differential pluriforms on Berkovich analytic spaces, 2016, §5.1; Viehweg, Weak
positivity and the additivity of the Kodaira dimension for certain fibre spaces, 1983, §3.
-/

namespace FunctionField

open IsScalarTower Set Submodule

variable {k Ω R I J τ κ : Type} [Field k] [Field Ω] [Field R] [Algebra k Ω]
  [Algebra Ω R] [Algebra k R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  {t : τ → Ω} {y : κ → R} {O : ValuationSubring R} {Δ : Set (ValuationSubring R)} {c l : ℕ}
  {f : R}

/-- A form with at most `c` times the poles of `x`, multiplied by a function with at most `d` times
these poles, has at most `d + c` times the poles of `x`. -/
theorem mul_mem_twistedPluriforms {x : I → R} {d : ℕ} {a : R} (ha : a ∈ polesLE k x d)
    (hf : f ∈ twistedPluriforms k y l c x) : a * f ∈ twistedPluriforms k y l (d + c) x := by
  intro O hO γ hγ cancels
  rw [pow_add, mul_mul_mul_comm]
  exact smul_mem _ ⟨_, ha O hO.isOver γ hγ cancels⟩ (hf O hO γ hγ cancels)

/-- Let `a` and the `a * u i` have at most `d` times the poles of `x`. If a form has at most `c`
times the poles of `u`, its product with `a ^ c` has at most `d c` times the poles of `x`. -/
theorem pow_mul_mem_twistedPluriforms {u : I → R} {x : J → R} {d : ℕ} {a : R}
    (ha : a ∈ polesLE k x d) (multiples : ∀ i, a * u i ∈ polesLE k x d)
    (hf : f ∈ twistedPluriforms k y l c u) : a ^ c * f ∈ twistedPluriforms k y l (d * c) x := by
  -- If `γ` cancels the poles of `x`, then `γ ^ d * a` cancels those of `u`.
  intro O hO γ hγ cancels
  rw [← mul_assoc, pow_mul, ← mul_pow]
  exact hf O hO _ (ha O hO.isOver γ hγ cancels) fun i ↦
    mul_assoc _ a _ ▸ multiples i O hO.isOver γ hγ cancels

variable [CharZero k]

/-- **Automorphisms preserve bounds on poles.** Let `j` be an automorphism of `R / k`. If `f (dy)^l`
has at most `c` times the poles of the functions `x`, then `j f (d(j y))^l` has at most `c` times
the poles of `j ∘ x`. -/
theorem map_mem_twistedPluriforms (fg : Algebra.EssFiniteType k R) (hy : IsTranscendenceBasis k y)
    (j : R ≃ₐ[k] R) {x : I → R} (hf : f ∈ twistedPluriforms k y l c x) :
    j f ∈ twistedPluriforms k (j ∘ y) l c (j ∘ x) := by
  -- If `j γ` cancels the poles of `j ∘ x` at `U`, then `γ` cancels those of `x` at `O = j⁻¹ U`.
  intro U hU γ hγ cancels
  obtain ⟨γ, rfl⟩ := j.surjective γ
  let O := U.comap j.toAlgHom.toRingHom
  have below (hO : IsDivisorial k O) : γ ^ c * f ∈ formsAt k ∅ O y l :=
    hf O hO γ hγ fun i ↦ by simpa [O] using cancels i
  have above : j (γ ^ c * f) ∈ formsAt k ∅ U (j ∘ y) l := hU.map_mem_formsAt hy below id
  simpa using above

variable [IsScalarTower k Ω R]

/-- A prime divisor of the total space `R / k` that contains the base `Ω` is a prime divisor of the
fibre `R / Ω`. -/
theorem IsDivisorial.of_isOver (fg : Algebra.EssFiniteType k R) (hO : IsDivisorial k O)
    (base : O.IsOver Ω) : IsDivisorial Ω O := by
  have : CharZero Ω := Algebra.charZero_of_charZero k Ω
  obtain ⟨_, ζ, hζ, mem, preserves⟩ := hO.exists_forall_partials_mem Ω
  exact hζ.isDivisorial base hO.ne_top mem preserves

/-- **Vector fields of the base lift.** At a prime divisor `O` of the fibre `R / Ω`, each vector
field of the base has a lift to the total space that is tangent to the boundary `Δ`. -/
theorem IsDivisorial.exists_extends_isTangentAt (hO : IsDivisorial Ω O)
    (fg : Algebra.EssFiniteType Ω R) (v : Derivation k Ω Ω) :
    ∃ θ : Derivation k R R, θ.Extends v ∧ IsTangentAt Δ O θ := by
  -- Take the lift that kills local coordinates `u` of the fibre, among them a uniformizer `u i`.
  have : CharZero Ω := Algebra.charZero_of_charZero k Ω
  have := hO.isDiscreteValuationRing
  obtain ⟨_, _, basis⟩ := exists_isTranscendenceBasis_fin fg
  obtain ⟨u, i, hu, uniformizer, -⟩ := hO.exists_isLocalCoordinates basis.trdeg_eq_fintypeCard
  obtain ⟨θ, lifts, kills⟩ := v.exists_extends hu.basis.1 0
  have vanishes : O.valuation (u i) < 1 := valuation_lt_one_of_ord_eq_one uniformizer
  have on_base (c) : θ (algebraMap Ω R c) ∈ O := by simpa [lifts c] using hO.isOver (v c)
  exact ⟨θ, lifts, hu.isTangentAt (fun units _ ↦ vanishes.ne (units i)) on_base (by simp [kills])⟩

/-- **Restriction to the fibre.** Let `O` be a prime divisor of the fibre `R / Ω`, and let the
functions `t` on the base be algebraically independent. If `f (dt ∧ dy)^l` has regular values on the
vector fields of the total space that are tangent to the boundary `Δ` at `O`, then so has `f (dy)^l`
on those of the fibre. -/
theorem IsDivisorial.formsAt_total_le_fibre (hO : IsDivisorial Ω O)
    (fg : Algebra.EssFiniteType Ω R) (ht : AlgebraicIndependent k t) :
    formsAt k Δ O (Sum.elim (algebraMap Ω R ∘ t) y) l ≤ formsAt Ω Δ O y l := by
  -- Insert tangent lifts `θ` of the fields `∂/∂t`, on which `dt` has the value one.
  intro f hf δ tangent
  choose θ lifts hθ using fun j ↦ hO.exists_extends_isTangentAt (Δ := Δ) fg (partials k t j)
  let V := Sum.elim θ (δ · |>.restrictScalars k)
  have value : jacobian V (Sum.elim (algebraMap Ω R ∘ t) y) = jacobian δ y := by
    simp [V, jacobian_sumElim_of_extends lifts, jacobian_eq_one ht.partials_apply]
  exact value ▸ hf V (Sum.rec hθ tangent)

variable (fg : Algebra.EssFiniteType k R) (ht : IsTranscendenceBasis k t)
include fg ht

/-- A form on the total space whose poles are bounded by those of functions `x` on the base is
regular on the fibre. -/
theorem mem_pluriforms_of_mem_twistedPluriforms {x : I → Ω}
    (hf : f ∈ twistedPluriforms k (Sum.elim (algebraMap Ω R ∘ t) y) l c (algebraMap Ω R ∘ x)) :
    f ∈ pluriforms Ω y l := fun O hO ↦ hO.formsAt_total_le_fibre fg.tower_top ht.1 <| by
  simpa using hf O hO.restrictScalars 1 O.one_mem fun i ↦ mul_mem O.one_mem (hO.isOver (x i))

variable (hy : IsTranscendenceBasis Ω y)
include hy

/-- **A form on the fibre has its poles above the base.** On the total space, the poles of a regular
form on the fibre are bounded by those of finitely many functions on the base. -/
theorem exists_finset_mem_twistedPluriforms (hf : f ∈ pluriforms Ω y l) : ∃ (C : Finset Ω) (c : ℕ),
    f ∈ twistedPluriforms k (Sum.elim (algebraMap Ω R ∘ t) y) l c fun b : C ↦ algebraMap Ω R b := by
  -- In coordinates `u` of the total space write the form as `g (du)^l`. On the generic fibre `g`
  -- and `u` are locally regular, so elsewhere they are up to one of finitely many denominators from
  -- the base.
  classical
  have : CharZero Ω := Algebra.charZero_of_charZero k Ω
  set v := Sum.elim (algebraMap Ω R ∘ t) y
  let g (u : τ ⊕ κ → R) : R := f * jacobian (partials k u) v ^ l
  let w (u : {u // IsTranscendenceBasis k u}) (q : Option (τ ⊕ κ)) : R := q.elim (g u) u.1
  have cover (O : ValuationSubring R) (hO : O.IsOver Ω) : ∃ u, ∀ q, w u q ∈ O := by
    -- Take `u = (t, z)` for coordinates `z` on a smooth model of the fibre.
    obtain ⟨z, hz, coordinates : ∀ j, z j ∈ O, forms⟩ :=
      exists_forall_mul_jacobian_pow_mem fg.tower_top hy hO
    let u := Sum.elim (algebraMap Ω R ∘ t) z
    have hu : IsTranscendenceBasis k u := ht.sumElim_algebraMap hz
    -- The fields `∂/∂u` are the `∂/∂z` and the lifts `θ` of the `∂/∂t` that kill `z`.
    choose θ lifts kills using fun j ↦ (partials k t j).exists_extends hz.1 0
    have fields : Sum.elim θ (partials Ω z · |>.restrictScalars k) = partials k u :=
      hu.eq_partials (by simp [u, lifts _ _, kills, ht.1.partials_apply, hz.1.partials_apply])
    -- So `g` is the coefficient of the form on the fibre with respect to `(dz)^l`.
    have coefficient : g u ∈ O := by
      simpa [g, v, ← fields, jacobian_sumElim_of_extends lifts, ht.jacobian_self] using forms l f hf
    exact ⟨⟨u, hu⟩, Option.rec coefficient (Sum.rec (hO <| t ·) coordinates)⟩
  obtain ⟨C, spread⟩ := ValuationSubring.exists_finset_mul_mem_of_cover Ω w cover
  -- The poles of the denominators occur once in `g` and `s` times in `du`.
  let s := 2 * Fintype.card (τ ⊕ κ)
  refine ⟨C, s * l + 1, fun O hO γ hγ (clears : ∀ b : C, γ * algebraMap Ω R b ∈ O) δ tangent ↦ ?_⟩
  -- On some chart the function `γ` cancels the poles of `g` and `u` at the prime divisor `O`.
  obtain ⟨⟨u, hu⟩, chart⟩ := spread O
  have coefficient : γ * g u ∈ O := chart γ clears none
  have volume : γ ^ s * jacobian δ u ^ 1 ∈ O :=
    pow_mem_formsAt hγ (fun j ↦ chart γ clears (some j)) δ tangent
  -- The chain rule passes from `du` to `dv`.
  have value :
      γ ^ (s * l + 1) * f * jacobian δ v ^ l = γ * g u * (γ ^ s * jacobian δ u ^ 1) ^ l := by
    rw [hu.jacobian_chain_rule δ v]
    ring
  exact value ▸ mul_mem coefficient (pow_mem volume l)

/-- **Forms on the fibre extend to the total space.** Up to a factor from the base, a regular
`l`-canonical form on the fibre is a section of some `l K + c H`. Here `K` is the divisor of
`dt ∧ dy` and `H` the divisor of poles of `t`. -/
theorem exists_smul_mem_twistedPluriforms (hf : f ∈ pluriforms Ω y l) : ∃ d ≠ (0 : Ω), ∃ c,
    d • f ∈ twistedPluriforms k (Sum.elim (algebraMap Ω R ∘ t) y) l c (algebraMap Ω R ∘ t) := by
  -- The functions that bound the poles are algebraic over `k(t)`, so a polynomial `P` in `t` moves
  -- their poles to `H`.
  obtain ⟨C, c, bounded⟩ := exists_finset_mem_twistedPluriforms fg ht hy hf
  set x := algebraMap Ω R ∘ t
  have algebraic (b : C) : IsAlgebraic (Algebra.adjoin k (range x)) (algebraMap Ω R b) :=
    ht.isAlgebraic_apply (toAlgHom k Ω R) _ (Algebra.subset_adjoin <| mem_range_self (f := x) ·) _
  obtain ⟨P, ne, e, poles : P.aeval x ∈ polesLE k x e,
      clears : ∀ b : C, P.aeval x * algebraMap Ω R b ∈ polesLE k x e⟩ :=
    exists_mul_mem_polesLE algebraic
  have value : algebraMap Ω R (P.aeval t) = P.aeval x := (P.aeval_algebraMap_apply ..).symm
  refine ⟨P.aeval t ^ c, pow_ne_zero c (ne_zero_of_map (value.trans_ne ne)), e * c, ?_⟩
  simpa only [Algebra.smul_def, map_pow, value] using
    pow_mul_mem_twistedPluriforms poles clears bounded

end FunctionField
