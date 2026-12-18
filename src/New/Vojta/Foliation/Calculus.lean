import Lib.Elimination.Derivation.Tangent
import Lib.LinearAlgebra.Subspace.EchelonBasis
import New.Vojta.Foliation.GenericPoint
import New.Vojta.TangentVectors.Defs

/-!
# Differential calculus for algebraic numbers at a generic point

The induction on foliations (`Foliation.Main`, for step 10 of the overview) takes place at a single
point `t ∈ k ^ U` over a number field, yet needs vector fields, brackets and closed forms. This file
provides them, by differentiating elements of `k` as algebraic functions of the coordinates of `t`.
A *small algebraic* number is a root of a polynomial of bounded degree and height over `t`, its
*complexity* measures these bounds, and a *generic* `t` has no relation within far larger bounds
(`Foliation.GenericPoint`, also for levels and the room `A`). Tangent vectors here are ordinary
velocities `w`, not `w / x`.

Implicit differentiation gives each vector `u ∈ k ^ U` a map `∂ᵤ : k → k` (`deriv`), which imitates
the derivation with `∂ᵤ t = u`: the relation `x ^ 2 = t₁` forces `∂ᵤ x = u₁ / (2 x)`. The two main
facts are that each `∂ᵤ ∘ y` is tangent to the small relations of a small algebraic tuple `y`
(`deriv_mem_tangent`, by an effective Sard lemma), and that conversely the tangent vectors are of
the form `∂ᵤ ∘ y` at the nonzero entries of `y` (`range_dlog_eq`). The chain rule (`deriv_aeval`),
`∂_[u, u'] = ∂_u ∂_u' - ∂_u' ∂_u` (`deriv_bracket`), Cartan's formula `θ [u, u'] = -dθ (u, u')` on
`ker θ` (`dotProduct_bracket`, for `Darboux`) and Jacobi's identity follow. Of the bounds only this
matters: complexities up to `A + 1` keep equations below twice the level, where `∂ᵤ` is defined, and
`t` has no relation up to `A` times the level. Most rules are stated up to the complexity `A`, as
their proofs differentiate numbers of complexity `A + 1`; the counts `A`, `2 A`, `3 A` leave room
for putting tuples together.
-/

open NumberField Size Set Matrix MvPolynomial LogTangent
open GrowthScale (slowest)

namespace Foliation.DegreeHeightScale

variable {k : Type} [Field k] [NumberField k] {Λ : DegreeHeightScale k}
    {U ι κ : Type} [Fintype U]

variable (Λ) in
/-- The tangent space at level `i` of a tuple `t`, not necessarily generic: the vectors along which
all polynomials that vanish at `t` and have the size and the constants of level `i` have derivative
zero. At a generic point it is the whole space up to `A` times the level of the point; at
`(t₁, t₁ ^ 2)` with `t₁` generic it is, below that level, the line through `(1, 2 t₁)`. -/
noncomputable abbrev tangent (i : ℕ) (t : U → k) : Submodule k (U → k) :=
  relationTangentSpace (slowest i) t (Λ.constants i)

namespace GenericPoint

variable (P : Λ.GenericPoint U)

/-- The derivative `∂ᵤ x = P.deriv u x` of a number `x` along a vector `u` at the generic point `t`;
that of a tuple `y` is `P.deriv u ∘ y`. It is implicit differentiation: if `Q(x, t) = 0` is a small
equation with `∂Q/∂x ≠ 0`, then `∂ᵤ x = -(∂Q/∂x)⁻¹ ∑ ∂Q/∂t_s u_s`; for `x ^ 2 = t₁` it is
`u₁ / (2 x)`. As `t` is generic, this does not depend on the equation. Formally, a linear form in
`u` is chosen so that a vector tangent to the relations of `(x, t)` of twice the level of the point,
which is above all equations in use, has the shape `(∂ᵤ x, u)`. It is arbitrary if there is no such
form; for small algebraic `x` there is one (`exists_dotProduct_eq`), and `deriv_eq_of_mem_tangent`
is the defining property. -/
noncomputable def deriv : (U → k) →ₗ[k] k → k := .pi fun x ↦ Classical.epsilon fun φ ↦
  ∀ w ∈ Λ.tangent (2 * P.level) (Option.elim · x P.t), φ (w ∘ some) = w none

/-- The logarithmic differential of a tuple `y`: the linear map that sends `u` to the vector of the
`∂ᵤ (y l) / y l`, with zero where `y l = 0`. -/
noncomputable def dlog (y : ι → k) : (U → k) →ₗ[k] ι → k :=
  .mulLeft k y⁻¹ ∘ₗ .funLeft k k y ∘ₗ P.deriv

/-- The seminorm `‖u‖_f` at the place `w` of a tangent vector `u` at the point: `logTangentNorm f`
of `ξ = dlog f (u) = df(u) / f`. At infinity it is the maximum norm of `ξ`. At a prime with
uniformiser `π` it is at most `ρ` exactly if `|ξ l - c ord (f l)| ≤ ρ` for all `l`, for some `c`
with `|π c| ≤ ρ`: simple poles with residues proportional to the valuations of `f` are allowed. If
`dlog f` is injective, it is a norm (`GenericPoint.norm`). -/
noncomputable abbrev dlogNorm [Fintype ι] (f : ι → k) (w : Place k) (u : U → k) : ℝ :=
  logTangentNorm f w (P.dlog f u)

/-- The two-form `∑ dγ_a ∧ L_a`, for numbers `γ a` and the components `L_a` of a linear map `L`. It
is the exterior derivative of `∑ γ_a L_a` when the one-forms `L_a` are closed. -/
noncomputable def dWedge [Fintype ι] (γ : ι → k) (L : (U → k) →ₗ[k] ι → k) :
    LinearMap.BilinForm k (U → k) :=
  let B := (dotProductBilin k k).compl₁₂ (.funLeft k k γ ∘ₗ P.deriv) L
  B - B.flip

/-- The second fundamental form `II(u, y) = y_I ∂ᵤ E` of the space `M` with the echelon basis `E`
and the pivots `I`. For small algebraic `E` and `y ∈ M` it is `∂ᵤ y` modulo `M`
(`deriv_sub_secondFundamentalForm_mem`). For the line through `(1, a)` it sends `(1, a)` to
`(0, ∂ᵤ a)`. -/
noncomputable def secondFundamentalForm {M : Submodule k (ι → k)} (E : M.EchelonBasis) :
    (U → k) →ₗ[k] Module.End k (ι → k) :=
  (vecMulBilin k k).flip.compl₁₂ (.pi fun a ↦ .funLeft k k (E.row a) ∘ₗ P.deriv)
    (.funLeft k k E.pivot)

/-- The Lie bracket `[u, v] = ∂_u v - ∂_v u` of two vectors, whose entries are regarded as algebraic
functions of `t`, so that `u` and `v` are vector fields. -/
noncomputable def bracket (u v : U → k) : U → k := P.deriv u ∘ v - P.deriv v ∘ u

variable {P} {a : ℕ} {u u' : U → k} {x : k} {y y' : ι → k}
  {M : Submodule k (ι → k)}

/-- The logarithmic differential is `∂ᵤ y / y`, entry by entry, with `a / 0 = 0`. -/
theorem dlog_eq_div : P.dlog y u = P.deriv u ∘ y / y := (div_eq_inv_mul ..).symm

/-- Fewer numbers give a smaller seminorm. -/
theorem dlogNorm_comp_le [Fintype ι] [Fintype κ] {w : Place k} (j : κ → ι) :
    P.dlogNorm (y ∘ j) w u ≤ P.dlogNorm y w u :=
  logTangentNorm_comp_le (ξ := P.dlog y u) j

/-- The value of `∑ dy_a ∧ L_a` on `(u, u')` is `∑ ∂_u y_a L_a(u') - ∑ ∂_u' y_a L_a(u)`. -/
theorem dWedge_apply [Fintype ι] (L : (U → k) →ₗ[k] ι → k) :
    P.dWedge y L u u' = P.deriv u ∘ y ⬝ᵥ L u' - P.deriv u' ∘ y ⬝ᵥ L u := rfl

theorem secondFundamentalForm_apply (E : M.EchelonBasis) :
    P.secondFundamentalForm E u y = ∑ a, y (E.pivot a) • P.deriv u ∘ E.row a :=
  vecMul_eq_sum (y ∘ E.pivot) (of fun a ↦ P.deriv u ∘ E.row a)

/-! ### Derivatives are the vectors tangent to the small relations -/

/-- **Implicit differentiation.** Let `x` be small algebraic of complexity `a ≤ A + 1`. There is a
linear form, with coefficients `c` of a size `14` levels above that of `x`, that gives the part at
`x` of a vector tangent to the relations of `(x, t)` from its part at `t`. -/
theorem exists_dotProduct_eq (hx : x ∈ P.smallAlgebraic a) (ha : a ≤ P.room + 1) : ∃ c : U → k,
    (∀ s, c s ∈ smallPolyRoots (slowest (P.level + 100 * a + 14))
      (Λ.constants P.level ∪ range P.t)) ∧
    ∀ w ∈ Λ.tangent (2 * P.level) (Option.elim · x P.t), c ⬝ᵥ w ∘ some = w none := by
  -- Differentiate an equation of level `n` of `x` over `t` and the constants `S`.
  let n := P.level + 100 * a
  let S := Λ.constants P.level
  let z (o : Option U) := o.elim x P.t
  obtain ⟨c, quotient : ∀ s, c s ∈ smallFractions (slowest (n + 3)) (S ∪ range z), formula⟩ :=
    exists_forall_eq_dotProduct (x := z) hx
  refine ⟨c, fun s ↦ ?_, fun w hw ↦ ?_⟩
  · -- The fraction `c s` is a root of level `n + 4` over `x`; eliminating `x` costs `10` levels.
    rw [Option.range_elim, union_insert] at quotient
    exact mem_smallPolyRoots_insert_trans (mem_smallPolyRoots_of_mem_smallFractions (quotient s))
      (mem_smallPolyRoots_of_le hx le_self_add)
  · -- The formula for `w none` needs tangency only to the relations of level `n + 2`.
    have tangent : w ∈ relationTangentSpace (slowest (n + 2)) z S := relationTangentSpace_anti
      (slowest.mono (by grind [P.le_level, P.le_room])) (constants_mono (by omega)) hw
    exact (formula (.id k) w (by simpa)).symm

/-- The defining property of `deriv`: a tangent vector moves a small algebraic number as its
derivative says. Let the tuple `y` contain `t`, as `y ∘ e`, and let `w` be tangent to the relations
of `y` of twice the level of the point. If `y l` is small algebraic, then `w l` is its derivative
along `w ∘ e`. -/
theorem deriv_eq_of_mem_tangent [Fintype ι] {w : ι → k} (hw : w ∈ Λ.tangent (2 * P.level) y)
    (e : U → ι) (he : y ∘ e = P.t) (l : ι) (hl : y l ∈ P.smallAlgebraic (P.room + 1)) :
    P.deriv (w ∘ e) (y l) = w l := by
  -- By definition `u ↦ ∂ᵤ (y l)` is a linear form `φ` that recovers the first entry of the tangent
  -- vectors at `z = (y l, t)`, if there is such a form. Implicit differentiation gives one.
  let z (o : Option U) := o.elim (y l) P.t
  let Recovers (φ : Module.Dual k (U → k)) :=
    ∀ v ∈ Λ.tangent (2 * P.level) z, φ (v ∘ some) = v none
  have chosen (u) : P.deriv u (y l) = Classical.epsilon Recovers u := rfl
  obtain ⟨c, -, formula : Recovers (dotProductBilin k k c)⟩ := exists_dotProduct_eq hl le_rfl
  have spec : Recovers (Classical.epsilon Recovers) := Classical.epsilon_spec ⟨_, formula⟩
  -- The tuple `z` is a part of `y`, so the same part `(w l, w ∘ e)` of `w` is tangent at `z`.
  let pick (o : Option U) : ι := o.elim l e
  have part : y ∘ pick = z := funext (Option.rec rfl (congrFun he))
  have tangent : w ∘ pick ∈ Λ.tangent (2 * P.level) z := by
    rw [← part]
    exact comp_mem_relationTangentSpace hw pick
  rw [chosen]
  exact spec (w ∘ pick) tangent

attribute [irreducible] deriv

/-- The tuple `(x, t)` is small algebraic of the same complexity as `x`. -/
theorem isSmallAlgebraic_optionElim (hx : x ∈ P.smallAlgebraic a) :
    P.IsSmallAlgebraic a (Option.elim · x P.t) :=
  Option.rec hx fun s ↦ show P.t s ∈ _ by small

section Tuple

variable [Fintype ι] (hy : P.IsSmallAlgebraic (P.room + 1) y) (card : Fintype.card ι ≤ 3 * P.room)
include hy card

/-- **Derivatives are tangent to the small relations.** For at most `3 A` small algebraic numbers
`y` of complexity `A + 1`, the vector `∂ᵤ y` is tangent to the relations of `y` of each level `i`
with `2 n ≤ i ≤ A n - 13`, `n` the level of the point. The margin `13` comes from the effective Sard
lemma (`mem_smallPolyRoots_of_forall_tangent_eq_zero`): if a coordinate vanishes on all vectors
tangent to the relations of a level, it is a small root `13` levels higher. So coordinates without
such relations, like those of `t`, move freely. -/
theorem deriv_mem_tangent {i : ℕ} (low : 2 * P.level ≤ i) (high : i + 13 ≤ P.room * P.level) :
    P.deriv u ∘ y ∈ Λ.tangent i y := by
  -- As `t` has no relation, `u` extends to a vector `w` tangent at `(y, t)`.
  have onto : (Λ.tangent i (Sum.elim y P.t)).map (.funLeft k k .inr) = ⊤ :=
    map_relationTangentSpace_eq_top (by small [P.le_level, P.le_room])
      (mt (·.mono le_rfl (constants_mono le_self_add)) (P.not_hasSmallRelation high))
  obtain ⟨w, hw, rfl : w ∘ .inr = u⟩ := onto.ge (Submodule.mem_top (x := u))
  -- Its part at `y`, which is tangent at `y`, is `∂ᵤ y`.
  have value : P.deriv (w ∘ .inr) ∘ y = w ∘ .inl := funext fun l ↦ deriv_eq_of_mem_tangent
    (relationTangentSpace_anti (slowest.mono low) (constants_mono low) hw) .inr rfl (.inl l) (hy l)
  rw [value]
  exact comp_mem_relationTangentSpace hw .inl

/-- For at most `3 A` small algebraic numbers `y` of complexity `A + 1`, the vector `∂ᵤ y` is
tangent to the relations of `y` of any size, and over any constants, up to those of three times the
level of the point. -/
theorem deriv_mem_relationTangentSpace {n : ℕ} (hn : n ≤ slowest (3 * P.level)) {S : Set k}
    (hS : S ⊆ Λ.constants (3 * P.level) := by simp) : P.deriv u ∘ y ∈ relationTangentSpace n y S :=
  relationTangentSpace_anti hn hS <|
    deriv_mem_tangent hy card (by omega) (by linarith [P.mul_level_le, P.le_level, P.le_room])

/-- **Tangent vectors are derivatives, and conversely.** Let `y` be at most `3 A` small algebraic
numbers, `A` the room of the point, and let `T` be the tangent space of `y` (`tangent`) at a level
`i` with `3 n ≤ i ≤ A n - 13`, `n` the level of the point. Then the image of `dlog y` is `T / y`
(`logTangentSpace`): the vectors `∂ᵤ y / y` are exactly the `v / y` with `v ∈ T`. -/
theorem range_dlog_eq {i : ℕ} (low : 3 * P.level ≤ i) (high : i + 13 ≤ P.room * P.level) :
    (P.dlog y).range = logTangentSpace (slowest i) y (Λ.constants i) := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    exact Submodule.mem_map_of_mem (deriv_mem_tangent hy card (by omega) high)
  -- Extend a tangent vector `v` to `w` at `(y, t)`; it is the derivative along the part at `t`.
  rintro _ ⟨v, hv, rfl⟩
  have le_level := P.le_level
  have le_room := P.le_room
  obtain ⟨w, hw, rfl : w ∘ .inl = v⟩ := relationTangentSpace_comp_le_map_funLeft
    (s := 2 * P.level) (y := Sum.elim y P.t) (e := .inl) (by small) (slowest.mono (by omega)) hv
  replace hw : w ∈ Λ.tangent (2 * P.level) (Sum.elim y P.t) :=
    relationTangentSpace_anti le_rfl (constants_mono (by omega)) hw
  have value : P.deriv (w ∘ .inr) ∘ y = w ∘ .inl :=
    funext fun l ↦ deriv_eq_of_mem_tangent hw .inr rfl (.inl l) (hy l)
  exact ⟨w ∘ .inr, congrArg (y⁻¹ * ·) value⟩

end Tuple

/-! ### The rules of calculus -/

/-- The derivative of the coordinate `t s` along `u` is `u s`. -/
@[simp] theorem deriv_coord (s : U) : P.deriv u (P.t s) = u s := by
  have free : u ∈ Λ.tangent (2 * P.level) P.t :=
    (relationTangentSpace_eq_top (P.not_hasSmallRelation (by linarith [P.mul_level_le]))).ge trivial
  exact deriv_eq_of_mem_tangent free id rfl s (by small)

/-- The graph of the derivative is tangent: for small algebraic `x`, the vector `(∂ᵤ x, u)` is
tangent to the relations of `(x, t)` of each level up to three times that of the point. This is the
converse of `deriv_eq_of_mem_tangent`. -/
theorem optionElim_mem_tangent (hx : x ∈ P.smallAlgebraic (P.room + 1)) {i : ℕ}
    (hi : i ≤ 3 * P.level) :
    (Option.elim · (P.deriv u x) u) ∈ Λ.tangent i (Option.elim · x P.t) := by
  have graph : (Option.elim · (P.deriv u x) u) = P.deriv u ∘ (Option.elim · x P.t) :=
    funext (Option.rec rfl fun s ↦ (deriv_coord s).symm)
  exact graph ▸ deriv_mem_relationTangentSpace (isSmallAlgebraic_optionElim hx)
    (by small [P.le_room]) (slowest.mono hi) (constants_mono hi)

/-- **The chain rule.** For at most `2 A` small algebraic numbers `y` and an integer polynomial `Q`
of a size ten levels above the point, `∂ᵤ Q(y)` is the derivative of `Q` at `y` along `∂ᵤ y`. -/
theorem deriv_aeval [Fintype ι] (card : Fintype.card ι ≤ 2 * P.room)
    (hy : P.IsSmallAlgebraic P.room y) {Q : MvPolynomial ι ℤ}
    (hQ : PolySizeLE (slowest (P.level + 10)) Q) :
    P.deriv u (aeval y Q) = derivAlong y (P.deriv u ∘ y) Q := by
  -- The derivative of `z = (Q(y), y)` is tangent to the relation `x = Q(y)`.
  let z (o : Option ι) := o.elim (aeval y Q) y
  have small : P.IsSmallAlgebraic (P.room + 1) z
    | none => hy.mem_of_mem_smallPolyValues card
        ((hQ.mono (by small [P.le_room])).aeval_mem y)
    | some l => hy.mono le_self_add l
  have keeps : P.deriv u ∘ z ∈ relationTangentSpace (slowest (P.level + 11)) z :=
    deriv_mem_relationTangentSpace small (by small [P.le_room]) (by small [P.le_room, P.le_level])
  exact apply_eq_derivAlong_of_lt (e := some) keeps hQ
    (slowest.strictMono (by omega)) (show z none = aeval (z ∘ some) Q from rfl)

/-- **The product rule** for `∑ y l * y' l`, a sum of at most `A` products of small algebraic
numbers. -/
theorem deriv_dotProduct [Fintype ι] (card : Fintype.card ι ≤ P.room)
    (hy : P.IsSmallAlgebraic P.room y) (hy' : P.IsSmallAlgebraic P.room y') :
    P.deriv u (y ⬝ᵥ y') = P.deriv u ∘ y ⬝ᵥ y' + y ⬝ᵥ P.deriv u ∘ y' := by
  let Q : MvPolynomial (ι ⊕ ι) ℤ := ∑ l, X (.inl l) * X (.inr l)
  simpa [Q, dotProduct, derivAlong_mul, Finset.sum_add_distrib] using
    deriv_aeval (y := Sum.elim y y') (Q := Q) (by grind [Fintype.card_sum]) (Sum.rec hy hy')
      (by unfold Q; small [P.le_level])

/-- The derivative is linear over the integers, for a combination of at most `A` small algebraic
numbers with coefficients of absolute value at most `A`. -/
theorem deriv_dotProduct_intCast [Fintype ι] (card : Fintype.card ι ≤ P.room)
    (hy : P.IsSmallAlgebraic P.room y) {e : ι → ℤ} (he : ∀ l, (e l).natAbs ≤ P.room) :
    P.deriv u (y ⬝ᵥ (e ·)) = P.deriv u ∘ y ⬝ᵥ (e ·) := by
  -- This is the chain rule for the linear form `Q`, whose partial derivatives are the `e l`.
  classical
  let Q : MvPolynomial ι ℤ := ∑ l, X l * (e l : MvPolynomial ι ℤ)
  have e_le (l) : (e l).natAbs ≤ slowest.dim P.level := by small [P.le_level, he l]
  simpa [Q, dotProduct, derivAlong_apply, Pi.single_apply, apply_ite] using
    deriv_aeval (u := u) (Q := Q) (by omega) hy (by unfold Q; small [P.le_level])

/-- The derivative is compatible with differences of small algebraic tuples. -/
theorem deriv_sub (hy : P.IsSmallAlgebraic P.room y) (hy' : P.IsSmallAlgebraic P.room y') :
    P.deriv u ∘ (y - y') = P.deriv u ∘ y - P.deriv u ∘ y' := funext fun l ↦ by
  let Q : MvPolynomial (Fin 2) ℤ := X 0 - X 1
  simpa [Q] using deriv_aeval (y := ![y l, y' l]) (Q := Q) (by small [P.le_room])
    (Fin.forall_fin_two.2 ⟨hy l, hy' l⟩) (by unfold Q; small)

@[simp] theorem deriv_zero : P.deriv u 0 = 0 := by
  simpa [derivAlong_apply] using
    P.deriv_aeval (u := u) (y := ![]) (Q := 0) (by simp) nofun (by small)

@[simp] theorem deriv_one : P.deriv u 1 = 0 := by
  simpa [derivAlong_apply] using
    P.deriv_aeval (u := u) (y := ![]) (Q := 1) (by simp) nofun (by small)

/-- The identity `y · dlog y (u) = ∂ᵤ y` is true also for `y = 0`, as `∂ᵤ 0 = 0`. -/
theorem mul_dlog (l : ι) : y l * P.dlog y u l = P.deriv u (y l) := by
  by_cases zero : y l = 0 <;> simp [dlog, zero]

/-- The map `dlog y` kills the vectors that move no member of `y`. -/
theorem dlog_eq_zero (zero : P.deriv u ∘ y = 0) : P.dlog y u = 0 := by
  simp [dlog_eq_div, zero, div_eq_mul_inv]

/-- **Derivatives modulo a subspace.** Let `E` be an echelon basis of `M` with pivots `I` and at
most `A` rows, all entries small algebraic. For a small algebraic vector `y = y_I E` of `M`, the
derivative `∂ᵤ y` is `II(u, y) = y_I ∂ᵤ E` modulo `M`, which is linear in `y`. -/
theorem deriv_sub_secondFundamentalForm_mem (E : M.EchelonBasis)
    (card : Module.finrank k M ≤ P.room) (hE : ∀ a, P.IsSmallAlgebraic P.room (E.row a))
    (mem : y ∈ M) (hy : P.IsSmallAlgebraic P.room y) :
    P.deriv u ∘ y - P.secondFundamentalForm E u y ∈ M := by
  -- By the product rule the difference is `(∂ᵤ y_I) E`.
  have expand : y ∘ E.pivot ᵥ* of E.row = y := (vecMul_eq_sum ..).trans (E.eq_sum y mem).symm
  have product : P.deriv u ∘ (y ∘ E.pivot ᵥ* of E.row) =
      P.deriv u ∘ y ∘ E.pivot ᵥ* of E.row + P.secondFundamentalForm E u y :=
    funext fun l ↦ deriv_dotProduct (by simpa) (hy <| E.pivot ·) (hE · l)
  rw [expand, ← sub_eq_iff_eq_add] at product
  rw [product, vecMul_eq_sum]
  exact E.sum_smul_mem _

/-- **A stable subspace is constant.** If the second fundamental form `II(u, ·)` maps a subspace
into itself, then its echelon basis `E` has `∂ᵤ E = 0`. -/
theorem deriv_echelonBasis_eq_zero (E : M.EchelonBasis)
    (stable : M ≤ M.comap (P.secondFundamentalForm E u)) (a) : P.deriv u ∘ E.row a = 0 := by
  -- The rows of `∂ᵤ E` lie in `M`, and their entries at the pivots are derivatives of `0` and `1`.
  have row : P.deriv u ∘ E.row a = P.secondFundamentalForm E u (E.row a) := by
    simp [secondFundamentalForm_apply, E.row_pivot]
  have mem : P.deriv u ∘ E.row a ∈ M := row ▸ stable (E.mem a)
  exact E.eq_zero_of_pivot mem fun b ↦ by simp [E.row_pivot, apply_ite (P.deriv u)]

/-! ### The size of derivatives -/

/-- If `y` and `u` are small algebraic of complexity `a ≤ A`, then `∂ᵤ y` has complexity `a + 1`. -/
theorem isSmallAlgebraic_deriv (hy : P.IsSmallAlgebraic a y) (hu : P.IsSmallAlgebraic a u)
    (ha : a ≤ P.room := by order_le) :
    P.IsSmallAlgebraic (a + 1) (P.deriv u ∘ y) := fun l ↦ by
  -- The graph of the derivative is tangent, so `∂ᵤ (y l)` is a small linear form `c` in `u`.
  obtain ⟨c, c_small, formula⟩ := exists_dotProduct_eq (hy l) (by omega)
  have value : ∑ s, c s * u s = (P.deriv u ∘ y) l :=
    formula _ (optionElim_mem_tangent (hy.mono (by omega) l) (by omega))
  rw [← value]
  exact mem_smallAlgebraic_succ (by small [P.le_level, P.le_room])

/-- If `y` and `u` are small algebraic of complexity `a ≤ A`, then `dlog y (u)` has complexity
`a + 2`. -/
theorem isSmallAlgebraic_dlog (hy : P.IsSmallAlgebraic a y) (hu : P.IsSmallAlgebraic a u)
    (ha : a ≤ P.room := by order_le) :
    P.IsSmallAlgebraic (a + 2) (P.dlog y u) := fun l ↦ by
  rw [dlog_eq_div, Pi.div_apply]
  exact mem_smallAlgebraic_succ (by small [isSmallAlgebraic_deriv hy hu])

/-- If `u` and `u'` are small algebraic of complexity `a ≤ A`, their bracket has complexity
`a + 2`. -/
theorem isSmallAlgebraic_bracket (hu : P.IsSmallAlgebraic a u) (hu' : P.IsSmallAlgebraic a u')
    (ha : a ≤ P.room := by order_le) :
    P.IsSmallAlgebraic (a + 2) (P.bracket u u') := fun s ↦ by
  rw [bracket, Pi.sub_apply]
  exact mem_smallAlgebraic_succ
    (by small [isSmallAlgebraic_deriv hu hu', isSmallAlgebraic_deriv hu' hu])

/-! ### Brackets -/

/-- **The bracket acts as the commutator.** For small algebraic `y`, `u`, `u'`, the derivative of
`y` along `[u, u']` is `∂_u ∂_u' y - ∂_u' ∂_u y`. -/
theorem deriv_bracket (hy : P.IsSmallAlgebraic P.room y) (hu : P.IsSmallAlgebraic P.room u)
    (hu' : P.IsSmallAlgebraic P.room u') : P.deriv (P.bracket u u') ∘ y =
      P.deriv u ∘ P.deriv u' ∘ y - P.deriv u' ∘ P.deriv u ∘ y := funext fun l ↦ by
  -- Let `z = (y l, t)`. For a relation `Q` of `z`, the derivative `∑ ∂ᵢQ(z) ∂ᵥ zᵢ = 0` is a
  -- relation of the longer tuple `(z, ∂ᵥ z)`, which the derivative of this tuple keeps. Do this
  -- for `v = u'` along `u` and for `v = u` along `u'`, and subtract: the second derivatives of `Q`
  -- cancel.
  have le_level := P.le_level
  have le_room := P.le_room
  let z (o : Option U) := o.elim (y l) P.t
  have small : P.IsSmallAlgebraic P.room z := isSmallAlgebraic_optionElim (hy l)
  have second {v} (hv : P.IsSmallAlgebraic P.room v) (w) :
      Sum.elim (P.deriv w ∘ z) (P.deriv w ∘ P.deriv v ∘ z) ∈ relationTangentSpace
        (slowest (2 * P.level + 3)) (Sum.elim z (P.deriv v ∘ z)) (Λ.constants (2 * P.level)) :=
    Sum.comp_elim .. ▸ deriv_mem_relationTangentSpace
      (Sum.rec small.mono (isSmallAlgebraic_deriv small hv)) (by small) (by small)
      (constants_mono (by omega))
  -- So the commutator `c` is tangent at `z`. Its part at `t` is the bracket.
  let c := P.deriv u ∘ P.deriv u' ∘ z - P.deriv u' ∘ P.deriv u ∘ z
  have keeps : c ∈ Λ.tangent (2 * P.level) z :=
    commutator_mem_relationTangentSpace (by small) (second hu' u) (second hu u')
  have part : P.bracket u u' = c ∘ some := funext fun s ↦ by simp [c, z, bracket]
  rw [part]
  exact deriv_eq_of_mem_tangent keeps some rfl none (hy.mono (by omega) l)

/-- The forms `ω = dlog (y l)` are closed: `ω([u, u']) = ∂_u ω(u') - ∂_u' ω(u)` for small algebraic
`y`, `u`, `u'`, if the complexity `a + 2` of `ω(u)` is at most `A`. -/
theorem dlog_bracket (hy : P.IsSmallAlgebraic a y) (hu : P.IsSmallAlgebraic a u)
    (hu' : P.IsSmallAlgebraic a u') (ha : a + 2 ≤ P.room) :
    P.dlog y (P.bracket u u') = P.deriv u ∘ P.dlog y u' - P.deriv u' ∘ P.dlog y u := by
  -- Differentiate `∂ y = y · dlog y`; the products of two logarithmic differentials cancel.
  ext l
  obtain zero | ne := eq_or_ne (y l) 0
  · simp [dlog, zero]
  have product {v w : U → k} (hw : P.IsSmallAlgebraic a w) : P.deriv v (P.deriv w (y l)) =
      y l * P.dlog y v l * P.dlog y w l + y l * P.deriv v (P.dlog y w l) := by
    simpa [mul_dlog] using! deriv_dotProduct (u := v) (y := ![y l]) (y' := ![P.dlog y w l])
      (by small) (by simpa using hy.mono (le_of_add_le_left ha) l)
      (by simpa using (isSmallAlgebraic_dlog hy hw).mono ha l)
  refine mul_left_cancel₀ ne ?_
  calc y l * P.dlog y (P.bracket u u') l
      = P.deriv (P.bracket u u') (y l) := mul_dlog l
    _ = P.deriv u (P.deriv u' (y l)) - P.deriv u' (P.deriv u (y l)) :=
      congrFun (deriv_bracket hy.mono hu.mono hu'.mono) l
    _ = y l * (P.deriv u (P.dlog y u' l) - P.deriv u' (P.dlog y u l)) := by
        rw [product hu, product hu']
        ring

/-- **Cartan's formula** `θ [u, u'] = -dθ (u, u')` on the kernel of `θ`. Let `θ = ∑ y_a L_a` be a
combination of at most `A` one-forms with `L_a [u, u'] = ∂_u L_a(u') - ∂_u' L_a(u)` (`closed`; in
use `L_a` is `dt_a` or `dlog f_a`), with `y a`, `L_a(u)` and `L_a(u')` small algebraic, and let `θ`
vanish at `u` and `u'`. Then `θ [u, u']` is the value of `dθ = ∑ dy_a ∧ L_a` on `(u', u)`; the
exchange of the arguments is the sign. -/
theorem dotProduct_bracket [Fintype ι] (card : Fintype.card ι ≤ P.room) {L : (U → k) →ₗ[k] ι → k}
    (closed : L (P.bracket u u') = P.deriv u ∘ L u' - P.deriv u' ∘ L u)
    (hy : P.IsSmallAlgebraic P.room y) (hu : P.IsSmallAlgebraic P.room (L u))
    (hu' : P.IsSmallAlgebraic P.room (L u')) (zero : y ⬝ᵥ L u = 0) (zero' : y ⬝ᵥ L u' = 0) :
    y ⬝ᵥ L (P.bracket u u') = P.dWedge y L u' u := by
  -- Differentiate `θ u' = 0` along `u` and `θ u = 0` along `u'`.
  have along := deriv_dotProduct (u := u) card hy hu'
  have along' := deriv_dotProduct (u := u') card hy hu
  rw [zero', deriv_zero] at along
  rw [zero, deriv_zero] at along'
  rw [closed, dotProduct_sub, dWedge_apply]
  linear_combination along' - along

/-- **The Jacobi identity** `[[u, u'], u''] = [u, [u', u'']] - [u', [u, u'']]` for small algebraic
vectors of a complexity `a < A`, so that their derivatives can be differentiated. -/
theorem bracket_jacobi {u'' : U → k} (hu : P.IsSmallAlgebraic a u) (hu' : P.IsSmallAlgebraic a u')
    (hu'' : P.IsSmallAlgebraic a u'') (lt : a < P.room) :
    P.bracket (P.bracket u u') u'' =
      P.bracket u (P.bracket u' u'') - P.bracket u' (P.bracket u u'') := by
  -- Each double bracket is a sum of four second derivatives, and these cancel.
  have expand {x y z : U → k} (hx : P.IsSmallAlgebraic a x) (hy : P.IsSmallAlgebraic a y)
      (hz : P.IsSmallAlgebraic a z) : P.bracket z (P.bracket x y) =
        P.deriv z ∘ P.deriv x ∘ y - P.deriv z ∘ P.deriv y ∘ x -
          (P.deriv x ∘ P.deriv y ∘ z - P.deriv y ∘ P.deriv x ∘ z) := by
    rw [← deriv_bracket hz.mono hx.mono hy.mono,
      ← deriv_sub (isSmallAlgebraic_deriv hy hx).mono (isSmallAlgebraic_deriv hx hy).mono]
    rfl
  have swap : P.bracket (P.bracket u u') u'' = -P.bracket u'' (P.bracket u u') := (neg_sub ..).symm
  rw [swap, expand hu hu' hu'', expand hu' hu'' hu, expand hu hu'' hu']
  abel

end GenericPoint

end Foliation.DegreeHeightScale
