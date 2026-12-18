import Lib.Elimination.Arithmetic.HeightBound
import Lib.Valuation.Polynomial.TaylorRelation
import New.Vojta.TangentLifting.MovingSpaces

/-!
# Extending a tangent vector to one more variable

This file proves the tangent lifting theorem at one place `w` of a number field `F` and for one new
variable. A dual number `s + ε s′` with `s ≠ 0` has *error* `r` if `|s′ / s - c ord(s)| ≤ r`, where
`c ∈ F` stands for `dπ / π`; for `|π c| ≤ r` this says that it is slow (`isSlow_singleton_iff`). Let
finitely many polynomials `G i` over `F[ε]`, of degree at most `d`, include `X`, and let `y ∈ F`.
Main result (`exists_forall_isSlow`): for some `y′ ∈ F` all `G i (y + ε y′)` are slow with the bound
`ρ`, if the hypothesis below holds with a bound smaller than `ρ` by a factor that depends on `d` and
`w`.

The choice of `y′`. Changing `y′` by `η` changes the logarithmic derivative of `G i` by `η` over the
Newton step `G i (y) / ∂(G i)(y)`, where `∂ = d / dX` and the prime is kept for velocities. So the
polynomial `Q` with the shortest step is the most sensitive: choose `y′` such that `Q` has error
zero. For each `A`, also `Q` itself, Taylor's formula gives an identity `∑ τ I ∏_{l ∈ I} ℓ l = 0` of
polynomials at rest, with bounded `τ I`. The `ℓ l` are multiples of `A`, `Q` and their derivatives
with values at most one at `y`, and the gradient there is `(d!, *, 0, …, 0)`, the first two entries
for `A` and `Q` (`exists_taylor_relation`). When the coefficients move, the left side becomes `ε`
times a polynomial, and its value at `y` is to be small. The hypothesis gives this
(`HasSlowEvaluation`, explained in `MovingSpaces`). Then `d!` times the velocity of the scaled `A`
is small, as `Q` has error zero.

Example: the new variable `X` has the position `y = x`, where `x ^ 2 = s ≠ 0` and `s` moves as
`s + ε s′` with error `r`. The `G i` are `A = X` and `Q = X ^ 2 - s - ε s′`. The Newton steps are
`x` and `0`. Error zero for the value `0` means velocity `0`, so `2 x x′ = s′`. Taylor's relation is
`(A / x - 1) (1 + ∂Q / (2 x)) - Q / s = 0`, with the gradient `(2, 0, -1)` in the three quotients.
Let the factors `1 / x` and `1 / s` move with error zero. Then the left side is the constant
`ε (s′ / s - c ord(s))`, so the relation holds up to `ε r`. At `X = x + ε x′` it is also
`2 ε (x′ / x - c ord(x))`, so `x + ε x′` has the error `r / |2|`. For `x ^ 2 = s₁ + s₂` this needs
the error of `s = s₁ + s₂`, which is why values are added to the given point. `Main` applies the
result to `X` and to the polynomials that control lifts, read in the variable to be eliminated.
`RootVelocity.Main` compares `X` and `X - 1` with a minimal polynomial at a root
(`isSlow_of_newtonStep_le`).
-/

open Polynomial NumberField TrivSqZeroExt DualNumber Size Set Real
open scoped Nat

namespace Vojta.TangentLift

variable {F : Type} [Field F] [NumberField F] {w : Place F} {c : F} {r : ℝ} {d g : ℕ}

/-- **The shorter Newton step bounds the error.** Let `A 0` and `A 1` be polynomials over `F[ε]` of
degree at most `d`, and let their derivatives of orders below `d` have a slow evaluation at the
position of `z`, with the bound `r` (`HasSlowEvaluation`). Let `A 1` have a nonzero derivative and
the shorter Newton step at `z` modulo `ε`, and a value `q + ε c ord(q) q` of error zero.
Then the value of `A 0` is slow
(`IsSlow`) with the bound `r / |d!|`, as Taylor's relation has the factor `d!`. At infinity the
bound is `exp (2 ^ g)` times as large, for `g ≥ 4 (d + 1) ^ 2`, as the relation has at most
`2 ^ (d + 1)` coefficients, each at most `2 ^ (3 (d + 1) ^ 2)`. -/
theorem isSlow_of_newtonStep_le {A : Fin 2 → F[ε][X]} {z : F[ε]} {q : F}
    (degree : ∀ i, (A i).natDegree ≤ d) (large : 4 * (d + 1) ^ 2 ≤ g)
    (slow : HasSlowEvaluation w c r z.fst fun l : Fin 2 × Fin d ↦ derivative^[l.2] (A l.1))
    (exact : (A 1).eval z = withLogDeriv w c q) (slope : ((A 1).derivative.eval z).fst ≠ 0)
    (shorter : w.abs ((A 0).derivative.eval z * (A 1).eval z).fst ≤
      w.abs ((A 0).eval z * (A 1).derivative.eval z).fst) :
    IsSlow w c (exp (2 ^ g * w.arch) / w.abs d ! * r) {(A 0).eval z} := by
  -- Scale the first polynomial to a value `|x| ≤ 1`; the `ε`-part `η` is to be bounded. Take
  -- Taylor's relation `∑ τ I ∏_{l ∈ I} ℓ l = 0` modulo `ε`. Here `ℓ l` is `b l` times the
  -- derivative with the index `k l`, first `a • A 0` and `b 1 • A 1`, and the gradient is
  -- `(d!, *, 0, …, 0)`.
  rintro a a_le _ rfl
  replace a_le : w.abs (a * ((A 0).eval z).fst) ≤ 1 := a_le _ rfl
  set η := (withLogDeriv w c a * (A 0).eval z).snd
  let ψ : F[ε] →+* F := fstHom F F F
  have position (P : F[ε][X]) (t) : (P.map ψ).eval t.fst = (P.eval t).fst := eval_map_apply ψ ..
  obtain ⟨n, n_lt, k, b, τ, taylor⟩ :
      ∃ n < d, ∃ k b τ, IsTaylorRelation (n := n) d z.fst w.abs (map ψ ∘ A) a k b τ :=
    exists_taylor_relation (mod_cast d.factorial_ne_zero)
      (fun i ↦ natDegree_map_le.trans (degree i))
      (by simpa [position] using a_le) (by simpa [position]) (by simpa [position] using shorter)
  -- It selects derivatives `P l`. Let the scalars `b l` move with error zero, and call the
  -- multiples `ℓ l`.
  let P (l) := derivative^[(k l).2] (A (k l).1)
  let ℓ (l) := withLogDeriv w c (b l) • P l
  have integral (l) : w.abs (b l * ((P l).eval (inl z.fst)).fst) ≤ 1 := by
    simpa [← position] using! taylor.integral l
  obtain ⟨u, agree : ∀ Q, (u Q).fst = (Q.eval (inl z.fst)).fst,
      small : ∀ I, w.abs (u (∏ l ∈ I, ℓ l)).snd ≤ r⟩ := slow.comp k b integral
  -- The left side `E` of the relation, formed over `F[ε]`, is a multiple of `ε`, so `u` acts on it
  -- as evaluation.
  let E := ∑ I, τ I • ∏ l ∈ I, ℓ l
  have rests : E.map ψ = 0 := by
    simpa [E, ℓ, P, ψ, Polynomial.map_sum, Polynomial.map_prod, Algebra.smul_def,
      algebraMap_eq_inl] using taylor.relation
  obtain ⟨G, hG⟩ : C ε ∣ E := (C_dvd_iff_dvd_coeff ..).2
    fun l ↦ fst_eq_zero_iff_eps_dvd.1 (by simpa using! congr(($rests).coeff l))
  have acts : (E.eval z).snd = (u E).snd := by simp [hG, C_mul', agree, ← position]
  -- Each of its `T = 2 ^ (n + 2)` terms has a small velocity under `u`. Since `n < d`, the number
  -- of terms times the bound `B` for the coefficients is at most `2 ^ g`.
  let B := 2 ^ (3 * (d + 1) ^ 2)
  have bounded (I) : w.abs (τ I) ≤ B ^ w.arch := by
    simpa [B] using abs_le_of_mem_smallPolyValues w.abs le_rfl (fun _ ↦ id) (taylor.small I)
  have hr : 0 ≤ r := (w.abs.nonneg _).trans (small ∅)
  let T := Fintype.card (Finset (Fin (n + 2)))
  have velocity := calc w.abs (E.eval z).snd
    _ = w.abs (∑ I, τ I * (u (∏ l ∈ I, ℓ l)).snd) := by simp [acts, E, snd_sum]
    _ ≤ T ^ w.arch * (B ^ w.arch * r) :=
        w.abs.sum_le_card_pow_arch_mul (by positivity) fun I _ ↦ by grw [map_mul, bounded, small]
  have count : T * B ≤ 2 ^ g := by
    simpa [T, B, ← pow_add] using Nat.pow_le_pow_right two_pos (by lia)
  -- The multiple `ℓ 1` of the second polynomial has the value `0` or `1`, without `ε`-part. So by
  -- the chain rule the velocity of `E` is `d!` times that of `ℓ 0`.
  let Z (l) := (ℓ l).eval z
  have first : (Z 0).snd = η := by simp [Z, ℓ, P, η, taylor.first]
  have resting : (Z 1).snd = 0 := by
    have value : Z 1 = withLogDeriv w c (b 1 * q) := by simp [Z, ℓ, P, taylor.second, exact]
    obtain eq | eq : b 1 * q = 0 ∨ b 1 * q = 1 := by
      simpa [position, exact] using taylor.scaled
    all_goals simp [value, eq, -map_mul]
  have chain := calc (E.eval z).snd
    _ = (∑ I, τ I • ∏ l ∈ I, Z l).snd := by simp [E, Z, eval_finsetSum, eval_prod]
    _ = d ! * (Z 0).snd := taylor.gradient Z (by simp [Z, ℓ, P, position]) resting
  calc w.abs η = w.abs (E.eval z).snd / w.abs d ! := by simp [chain, first, d.factorial_ne_zero]
    _ ≤ (T * B : ℕ) ^ w.arch / w.abs d ! * r := by
        grw [velocity, div_mul_eq_mul_div, Nat.cast_mul, mul_pow, mul_assoc]
    _ ≤ _ := by grw [w.natCast_pow_arch_le, count, Nat.cast_pow, Nat.cast_two]

/-- **Extension to one more variable at a place `w` of `F`.** Let finitely many polynomials `G i`
over `F[ε]`, of degree at most `d`, include `X`. List their derivatives of orders below `d` twice,
so that each `G i` may also be compared with itself. Let this list have a slow evaluation at `y`,
with the bound `r` (`HasSlowEvaluation`). Then for some `y′` the value of each `G i` at `y + ε y′`
is slow (`IsSlow`) with the bound `r / |d!|`, times `exp (2 ^ g)` at infinity, for
`g ≥ 4 (d + 1) ^ 2`. -/
theorem exists_forall_isSlow {ι : Type} [Finite ι] {G : ι → F[ε][X]} (X_mem : X ∈ range G)
    (degree : ∀ i, (G i).natDegree ≤ d) (large : 4 * (d + 1) ^ 2 ≤ g) {y : F}
    (slow : HasSlowEvaluation w c r y
      fun l : (Fin 2 × ι) × Fin d ↦ derivative^[l.2] (G l.1.2)) :
    ∃ y', ∀ i,
      IsSlow w c (exp (2 ^ g * w.arch) / w.abs d ! * r) {(G i).eval (inl y + inr y')} := by
  -- Let `G j` have the shortest Newton step, and let its value at `y + ε y′` have error zero.
  let x (i) := ((G i).eval (inl y)).fst
  let x' (i) := ((G i).derivative.eval (inl y)).fst
  obtain ⟨j, -, slope, shorter⟩ := finite_univ.exists_shortest_step (v := w.abs) x (x' := x')
    (X_mem.imp fun i eq ↦ by simp [x', eq])
  obtain ⟨y', exact⟩ : ∃ y', (G j).eval (inl y + inr y') = withLogDeriv w c (x j) :=
    exists_eval_inl_add_inr_eq fst_withLogDeriv.symm slope
  -- Compare each `G i`, from the first list, with `G j`, from the second.
  refine ⟨y', fun i ↦ ?_⟩
  let pair : Fin 2 ↪ Fin 2 × ι := ⟨fun s ↦ (s, ![i, j] s), fun _ _ ↦ congrArg Prod.fst⟩
  have position (P : F[ε][X]) : (P.eval (inl y)).fst = (P.eval (inl y + inr y')).fst := by
    simp [eval_add_inr, -inr_eq_smul_eps]
  simp only [x, x', position, ← fst_mul] at slope shorter
  exact isSlow_of_newtonStep_le (A := G ∘ ![i, j]) (fun _ ↦ degree _) large
    (by simpa using! slow.comp (pair.prodMap (.refl _))) exact slope (shorter i trivial)

end Vojta.TangentLift
