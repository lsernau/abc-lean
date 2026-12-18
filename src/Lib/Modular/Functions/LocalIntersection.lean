import Lib.Modular.Functions.Legendre

/-!
# Zeros of an integral modular function in a residue disc

This file shows that the leading coefficient of a modular function at a point is divisible by the
distances from that point to nearby zeros. Let `O ⊆ ℂ` be a valuation ring and `N` an even level
with `6 N` a unit of `O`. A function on `Y(N)` is *integral* if its `q`-expansions have coefficients
in `O` (`modularFunctions`). The *residue disc* of a point `P` with `j P ∈ O` consists of the points
with the same reduction (`IsCongruent`).

Let an integral `f` vanish to order `μ` at `P` and to order `m` at other points `Q` of its residue
disc, all without complex multiplication. Then its Taylor coefficient `∂ ^ μ f / μ!` at `P`
(`taylorCoeff`) is divisible by `∏ (λ P - λ Q) ^ m` (`valuation_taylorCoeff_le`). The reason is that
Legendre's function `λ` is a parameter on the disc: up to a unit at `P`, the function `f` is
divisible by `(λ - λ Q) ^ m` (`exists_modularLambdaSub_pow_dvd_mul`). The unit supplies the
zeros at the other points of the fibre `λ = λ Q`, and the quotient is integral because `λ - λ Q`
divides `j - j Q`. The bound is used in `New.Corollaries.Serre.Intersection`.
-/

open UpperHalfPlane Finset
open scoped MatrixGroups CongruenceSubgroup Manifold Classical

namespace Modular

open modularFunctions (holo)

variable {O : ValuationSubring ℂ} {N : ℕ} [NeZero N] {P Q R : ℍ} {m μ : ℕ}

/-! ### Residue discs -/

/-- If `Q` is congruent to `P` and `j P ∈ O`, then `j Q ∈ O`. -/
theorem IsCongruent.jInvariant_mem (hQ : IsCongruent O N (1, Q) (1, P)) (hP : jInvariant P ∈ O) :
    jInvariant Q ∈ O := by
  simpa using add_mem
    (O.mem_of_valuation_le_one _ (hQ _ jFunction_mem_arithmeticForms).le) hP

/-- If `j P` and `j Q` lie in `O`, some modular function over `O` is a unit at `P` and vanishes at
all translates `γ Q`, for `γ` in `SL(2, ℤ)`, that are not congruent to `P` on `Y(N)`. -/
theorem exists_eq_zero_of_not_isCongruent (hP : jInvariant P ∈ O) (hQ : jInvariant Q ∈ O) :
    ∃ G : modularFunctions N O, O.valuation (G.1 P) = 1 ∧
      ∀ γ : SL(2, ℤ), ¬IsCongruent O N (1, γ • Q) (1, P) → G.1 (γ • Q) = 0 := by
  -- For each point `(Y, Q)` over `Q` outside the residue disc of `P` choose a function `f Y` that
  -- separates it from `P`, and shift it to vanish there. Take the product. The point `γ • Q` is
  -- `(Y, Q)` for the class `Y` of `γ⁻¹` modulo `N`.
  have separate (Y : {Y // ¬IsCongruent O N (Y, Q) (1, P)}) :
      ∃ f ∈ arithmeticForms N 0, 1 ≤ O.valuation (f Y Q - f 1 P) := by
    simpa [IsCongruent] using Y.2
  choose f hf separates using separate
  let G (Y) : modularFunctions N O :=
    algebraMap O _ ⟨f Y Y Q, (hf Y).apply_mem Y hQ⟩ - ⟨f Y 1, (hf Y).mem_modularFunctions⟩
  have unit (Y) : O.valuation ((G Y).1 P) = 1 := (separates Y).antisymm'
    ((O.valuation_le_one_iff _).2 (apply_mem_of_mem_modularFunctions (G Y).2 hP))
  refine ⟨∏ Y, G Y, by simp [unit], fun γ outside => ?_⟩
  obtain ⟨Y, hY : 1 = reduce N γ * Y⟩ := (isUnit_reduce N γ).dvd
  have far : ¬IsCongruent O N (Y, Q) (1, P) := fun near =>
    outside (by simpa only [← hY] using near.smul γ)
  have zero : (G ⟨Y, far⟩).1 (γ • Q) = 0 :=
    sub_eq_zero.2 (by simpa only [← hY] using! ((hf _).apply_smul Y γ Q).symm)
  simpa [Finset.prod_eq_zero_iff] using ⟨Y, far, zero⟩

variable (even : 2 ∣ N) (hN : O.valuation (6 * N) = 1)
include even hN

/-- **The function `λ` is injective on a residue disc.** Let `R` and `Q`, with the standard level
structure `1`, have the same reduction on `Y(N)` (`IsCongruent`), and let `j Q ∈ O`. If `λ R = λ Q`,
then they are the same point of `Y(N)`: `Q = γ R` for some `γ` in `Γ(N)`. -/
theorem IsCongruent.exists_smul_eq_of_modularLambda_eq (congruent : IsCongruent O N (1, R) (1, Q))
    (j_mem : jInvariant Q ∈ O) (eq : modularLambda R = modularLambda Q) :
    ∃ γ ∈ Γ(N), γ • R = Q := by
  -- Write `Q = γ • R` with `γ` in `Γ(2)`. Then `γ` is an automorphism of the reduced point that
  -- fixes the points of order two, so by rigidity it is `± 1` modulo `N`.
  obtain ⟨γ, level_two, rfl⟩ := modularLambda_eq_iff.1 eq
  have near : IsCongruent O N (reduce N γ * reduce N 1, γ • R) (reduce N 1, γ • R) := by
    simpa using congruent.smul γ
  have fixed (a) : (reduce 2 γ).mulVec a = a := by
    rw [mem_Gamma_iff_reduce.1 level_two, Matrix.one_mulVec]
  obtain one | neg_one : reduce N γ = 1 ∨ reduce N γ = -1 := by
    simpa using levelStructure_rigidity hN j_mem even near (by simp)
      (by decide) (by decide) (by decide) (fixed ![1, 0]) (fixed ![0, 1])
  · exact ⟨γ, mem_Gamma_iff_reduce.2 one, rfl⟩
  · exact ⟨-γ, mem_Gamma_iff_reduce.2 (by simp [neg_one]), by simp⟩

/-! ### The parameter `λ` -/

/-- For `j Q ∈ O`, the function `λ - λ Q` as a modular function over `O`. It is a parameter on the
residue disc of `Q`. -/
noncomputable def modularLambdaSub (hQ : jInvariant Q ∈ O) : modularFunctions N O :=
  have mem := modularLambda_mem_modularFunctions even hN
  ⟨modularLambda, mem⟩ - algebraMap O _ ⟨modularLambda Q, apply_mem_of_mem_modularFunctions mem hQ⟩

variable {f : modularFunctions N O} (hQ : jInvariant Q ∈ O)

open Polynomial in
/-- If `j Q ∈ O`, then `λ - λ Q` divides `j - j Q` in the ring of the modular functions over `O`. -/
theorem exists_modularLambdaSub_mul_eq :
    ∃ k, (modularLambdaSub even hN hQ * k).1 = fun τ => jInvariant τ - jInvariant Q := by
  -- The function `l = λ` is a root of a polynomial `Φ` over the integral functions, and for
  -- `c = λ Q` its value `Φ c` is `j Q - j`: divide by `u ^ 2`, where `u = c (c - 1)` is a unit of
  -- `O`. So `l - c` divides `Φ l - Φ c = j - j Q`.
  let u := modularLambda Q * (modularLambda Q - 1)
  have twelve : O.valuation 12 = 1 := mod_cast valuation_six_mul_of_dvd hN even
  let w : O :=
    ⟨u⁻¹ ^ 2, O.mem_of_valuation_le_one _ (by simp [u, valuation_modularLambda twelve hQ])⟩
  let j : modularFunctions N O :=
    ⟨jInvariant, by simpa using (jFunction_mem_arithmeticForms (N := N)).mem_modularFunctions⟩
  let l : modularFunctions N O := ⟨modularLambda, modularLambda_mem_modularFunctions even hN⟩
  let c := algebraMap O (modularFunctions N O) ⟨_, apply_mem_of_mem_modularFunctions l.2 hQ⟩
  let Φ := w • (256 * (X ^ 2 - X + 1) ^ 3 - C j * (X * (X - 1)) ^ 2)
  have difference (τ : ℍ) : (Φ.eval l - Φ.eval c).1 τ = jInvariant τ - jInvariant Q := by
    have cast : (256 : modularFunctions N O).1 τ = 256 := rfl
    simp [Φ, w, j, l, c, u, cast, Algebra.smul_def, ← legendreJ_modularLambda, legendreJ]
    field [modularLambda_ne_zero]
  obtain ⟨k, factor⟩ : l - c ∣ Φ.eval l - Φ.eval c := Φ.sub_dvd_eval_sub l c
  exact ⟨k, funext fun τ => congr(($factor).1 τ).symm.trans (difference τ)⟩

/-- **Division along a fibre of `λ`.** Let `Q` have no complex multiplication and `j Q ∈ O`. If a
modular function `f` over `O` vanishes to order at least `m` at every point where `λ = λ Q`, then it
is divisible by `(λ - λ Q) ^ m` in the ring of these functions. -/
theorem modularLambdaSub_pow_dvd (nonCM : NonCM Q)
    (vanishes : ∀ R, modularLambda R = modularLambda Q → m ≤ orderAt f.1 R) :
    modularLambdaSub even hN hQ ^ m ∣ f := by
  -- Write `j - j Q = t k` for `t = λ - λ Q`. The zeros of `t` are simple, as those of `j - j Q`
  -- are, so `K = f / t ^ m` is holomorphic. It is integral, because `K (j - j Q) ^ m = f k ^ m` is.
  obtain ⟨k, factor⟩ := exists_modularLambdaSub_mul_eq even hN hQ
  set t := modularLambdaSub even hN hQ
  have order_le (R : ℍ) : orderAt (t.1 ^ m) R ≤ orderAt f.1 R := by
    rw [orderAt_pow (holo t)]
    by_cases! eq : modularLambda R ≠ modularLambda Q
    · simp [orderAt_of_ne_zero (f := t.1) (sub_ne_zero.2 eq)]
    have simple : orderAt t.1 R + orderAt k.1 R ≤ 1 := by
      rw [← orderAt_mul (holo t) (holo k), ← MulMemClass.coe_mul, factor,
        nonCM.orderAt_jInvariant_sub]
      split_ifs <;> simp
    grw [le_self_add.trans simple, mul_one, vanishes R eq]
  obtain ⟨K, hK, eq⟩ := exists_eq_mul_of_orderAt_le (holo f) (holo (t ^ m)) order_le
  have cleared : K * (fun τ => jInvariant τ - jInvariant Q) ^ m ∈ modularFunctions N O := by
    simpa [← factor, eq, mul_pow, mul_left_comm, mul_assoc] using (f * k ^ m).2
  exact ⟨⟨K, mem_modularFunctions_of_mul_pow_mem hQ hK cleared⟩, Subtype.ext eq⟩

/-! ### Zeros in a residue disc -/

variable (hP : jInvariant P ∈ O)
include hP

/-- **Division in a residue disc.** Let a modular function `f` over `O` vanish to order at least `m`
at a point `Q` without complex multiplication that has the same reduction as `P` on `Y(N)`
(`IsCongruent`), where `j P` and `j Q` lie in `O`. Then `(λ - λ Q) ^ m` divides `G f` for some
modular function `G` over `O` such that `G P` is a unit. -/
theorem exists_modularLambdaSub_pow_dvd_mul (nonCM : NonCM Q)
    (congruent : IsCongruent O N (1, Q) (1, P)) (le_order : m ≤ orderAt f.1 Q) :
    ∃ G : modularFunctions N O, O.valuation (G.1 P) = 1 ∧
      modularLambdaSub even hN hQ ^ m ∣ G * f := by
  -- It suffices to make `G f` vanish to order `m` at every point `R` with `λ R = λ Q`.
  obtain ⟨G, unit, vanishes⟩ := exists_eq_zero_of_not_isCongruent (N := N) hP hQ
  refine ⟨G ^ m, by simp [unit], modularLambdaSub_pow_dvd even hN hQ nonCM fun R eq => ?_⟩
  push_cast
  rw [orderAt_mul ((holo G).pow m) (holo f), orderAt_pow (holo G)]
  by_cases inside : IsCongruent O N (1, R) (1, P)
  · -- In the disc, `R` is the point `Q` of `Y(N)`, where `f` vanishes.
    have near : IsCongruent O N (1, R) (1, Q) := inside.trans congruent.symm
    obtain ⟨δ, hδ, rfl⟩ := near.exists_smul_eq_of_modularLambda_eq even hN hQ eq
    simp only [← orderAt_comp_smul f.1, apply_smul_of_mem_modularFunctions f.2 hδ] at le_order
    exact le_add_left le_order
  · -- Outside the disc, `G` vanishes.
    obtain ⟨γ, -, rfl⟩ := modularLambda_eq_iff.1 eq.symm
    have one_le : 1 ≤ orderAt G.1 (γ • Q) := Order.one_le_iff_ne_zero.2 <|
      (orderAt_eq_zero_iff (holo G) _).not_left.2 (vanishes γ inside)
    grw [← le_self_add, ← one_le, mul_one]

/-- **The leading coefficient is integral.** Let a modular function `f` over `O` vanish to order at
least `μ` at a point `P` without complex multiplication, with `j P ∈ O`. Then `∂ ^ μ f / μ!` takes a
value in `O` at `P`, in spite of the factorial. -/
theorem valuation_taylorCoeff_le_one (nonCM : NonCM P) (hμ : μ ≤ orderAt f.1 P) :
    O.valuation (taylorCoeff μ f P) ≤ 1 := by
  -- Write `G f = t ^ μ K` for `t = λ - λ P`, with `G P` a unit. Then the coefficient is a value of
  -- the modular function `(∂ t) ^ μ K` over `O`, up to this unit.
  let t := modularLambdaSub even hN hP
  obtain ⟨G, unit, K, eq : G * f = t ^ μ * K⟩ :=
    exists_modularLambdaSub_pow_dvd_mul even hN hP hP nonCM (by simp [IsCongruent]) hμ
  have level : O.valuation N = 1 :=
    O.valuation.map_natCast_eq_one_of_dvd (dvd_mul_left N 6) (mod_cast hN)
  have deriv_mem : invariantDeriv t ∈ modularFunctions N O :=
    invariantDeriv_mem_modularFunctions t.2 (O.mem_of_valuation_le_one _ (by simp [level]))
  calc _ = O.valuation (taylorCoeff μ (G * f).1 P) := by
        simp [taylorCoeff_mul (holo G) (holo f) hμ, unit]
    _ = O.valuation (invariantDeriv t P ^ μ * K.1 P) := by
        simp [eq, taylorCoeff_pow_mul (holo t) (holo K) (sub_self _)]
    _ ≤ 1 := (O.valuation_le_one_iff _).2 <|
        apply_mem_of_mem_modularFunctions (mul_mem (pow_mem deriv_mem μ) K.2) hP

/-- **Zeros in a residue disc divide the leading coefficient.** Let `f` be a modular function over
`O`, and let `j P ∈ O`. Let `f` vanish to order at least `μ` at `P`, and to order at least `m` at
some points `Q` with the same reduction on `Y(N)` (`IsCongruent`) but `λ Q ≠ λ P`. None of these
points has complex multiplication. Let `s` be a finite set of such differences `λ P - λ Q`. Then
`∏ y ^ m` over `y ∈ s` divides the value of `∂ ^ μ f / μ!` at `P`, for the invariant derivation
`∂`. -/
theorem valuation_taylorCoeff_le {f} (hf : f ∈ modularFunctions N O) (nonCM : NonCM P)
    (hμ : μ ≤ orderAt f P) {s : Finset ℂ}
    (zeros : ↑s ⊆ (modularLambda P - modularLambda ·) '' {Q | NonCM Q ∧
      IsCongruent O N (1, Q) (1, P) ∧ modularLambda Q ≠ modularLambda P ∧ m ≤ orderAt f Q}) :
    O.valuation (taylorCoeff μ f P) ≤ (∏ y ∈ s, O.valuation y) ^ m := by
  -- Divide by the `(λ - λ Q) ^ m` in turn: `G f = (λ - λ Q) ^ m K`, with `G P` a unit.
  lift f to modularFunctions N O using hf
  induction s using cons_induction generalizing f with
  | empty => simpa using valuation_taylorCoeff_le_one even hN hP nonCM hμ
  | cons y s hy ih =>
    obtain ⟨⟨Q, ⟨nonCM_Q, congruent, ne, le_order⟩, rfl⟩, others⟩ := (forall_mem_cons ..).1 zeros
    let t := modularLambdaSub even hN (congruent.jInvariant_mem hP) ^ m
    obtain ⟨G, unit, K, eq⟩ :=
      exists_modularLambdaSub_pow_dvd_mul even hN _ hP nonCM_Q congruent le_order
    replace eq : G.1 * f = t * K := congr(($eq).1)
    -- The quotient `K` keeps the zeros of `f` at `P` and at the points with another `λ`.
    have keeps {R} (ne : modularLambda R ≠ modularLambda Q) : orderAt f.1 R ≤ orderAt K.1 R := by
      rw [← orderAt_mul_of_ne_zero (holo t) (holo K) (pow_ne_zero m (sub_ne_zero.2 ne)), ← eq,
        orderAt_mul (holo G) (holo f)]
      exact le_add_self
    have hμK : μ ≤ orderAt K.1 P := hμ.trans (keeps ne.symm)
    calc _ = O.valuation (taylorCoeff μ (G * f) P) := by
          simp [taylorCoeff_mul (holo G) (holo f) hμ, unit]
      _ = O.valuation ((modularLambda P - modularLambda Q) ^ m * taylorCoeff μ K P) := by
          rw [eq, taylorCoeff_mul (holo t) (holo K) hμK]
          rfl
      _ ≤ _ := by
          grw [map_mul, map_pow, ih K hμK fun y mem => by grind [others y mem], prod_cons, mul_pow]

end Modular
