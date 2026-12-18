import Lib.Padic.Period.Cris

/-!
# The period of the cyclotomic character

This file studies Fontaine's element `π = [ε] - 1`, the period of the Tate twist `ℤ_p(1)` up to a
unit, and solves Frobenius equations with it. Let `O` be an absolutely integrally closed perfectoid
ring without `p`-torsion in which `a ^ n ∣ b ^ n` with `n > 0` implies `a ∣ b`
(`IsClosedPerfectoid`), and `ε = (1, ζ_p, …)` a system of primitive `p`-power roots of unity in `O`.
In `A_inf = W(O♭)` we have `π = ξ τ`, where `τ = [ε ^ (1 / p)] - 1` and `ξ` generates the kernel of
Fontaine's map `θ`. Let `p > 15`, and let `φ` be the Frobenius map of the period ring
`Cris = A_inf⟦T⟧ / (p T - ξ ^ 4)`, a subring of `B_dR⁺`.

We have `φ(π) = φ(ξ) π`, and `φ(ξ)` is `p` times a unit. So for each matrix `G ≡ 1` modulo `π`, a
geometric series gives an invertible `w` with `G φ(w) = w` (`Cris.exists_mul_map_frobenius_eq`). The
main result (`Cris.exists_ofPadic_eq`) is that, if `O` is a valuation ring, a fraction `x / π ^ 2`
with `x ∈ Cris` that lies in `B_dR⁺` and is fixed by `φ` lies in `ℤ_p`. As `p ^ 3` divides `φ(T)`,
the numerator lies in `A_inf`, where `φ` fixes only `ℤ_p`. The results are used in `PeriodFrame`,
`Wach` and `Invariant` of this folder.

Reference: Fontaine, Le corps des périodes p-adiques, 1994, §5.3; Colmez, Théorie d'Iwasawa des
représentations de de Rham d'un corps local, 1998, §III.3; Bhatt, Morrow, Scholze, Integral p-adic
Hodge theory, 2018, Example 3.16.
-/

open WittVector AInf

noncomputable section

variable {p : ℕ} [Fact p.Prime] {O O' : Type} [CommRing O] [IsClosedPerfectoid p O] [CommRing O']
  [IsClosedPerfectoid p O']

open Polynomial in
/-- The binomial expansion `((x + 1) ^ p - 1) / x = x ^ (p - 1) + p r`, where `r ≡ 1` modulo `x`. -/
theorem exists_geom_sum_add_one_eq {R : Type} [CommRing R] (x : R) :
    ∃ r, ∑ i ∈ .range p, (x + 1) ^ i = x ^ (p - 1) + p * r ∧ x ∣ r - 1 := by
  -- The sum is `∑ (p choose i + 1) x ^ i`. Its inner terms are multiples of `p x`.
  have prime : p.Prime := Fact.out
  have binomial : ∑ i ∈ .range p, (x + 1) ^ i = ∑ i ∈ .range p, p.choose (i + 1) * x ^ i := by
    simpa [eval_finsetSum] using congr(eval x $(geom_sum_X_comp_X_add_one_eq_sum p))
  obtain ⟨q, eq⟩ := Nat.exists_eq_add_of_le' prime.two_le
  obtain ⟨c, middle⟩ : p * x ∣ ∑ i ∈ .range q, p.choose (i + 2) * x ^ (i + 1) :=
    Finset.dvd_sum fun i mem ↦ mul_dvd_mul
      (prime.dvd_choose_self (by simp) (by simpa [eq] using mem)).natCast (by simp)
  refine ⟨x * c + 1, ?_, by simp⟩
  subst eq
  rw [binomial, Finset.sum_range_succ, Finset.sum_range_succ', middle]
  simp
  ring

local notation "ι" => algebraMap (AInf p O) (Cris p O)
local notation "τ" => fontaineTau p O
local notation "ξ" => fontaineXi p O
local notation "θ" => fontaineTheta O p

namespace AInf

variable (p O) in
/-- The binomial formula for `ξ = ((τ + 1) ^ p - 1) / τ`: we have `ξ = τ ^ (p - 1) + p ρ` with a
unit `ρ ≡ 1` modulo `τ`. -/
theorem exists_xi_eq : ∃ ρ : (AInf p O)ˣ, ξ = τ ^ (p - 1) + p * ρ ∧ τ ∣ ρ - 1 := by
  obtain ⟨ρ, eq, near⟩ := exists_geom_sum_add_one_eq (p := p) τ
  -- The map `θ φ` sends `τ` to `0`, so it sends `ρ` to `1`.
  have one : θ (frobenius ρ) = 1 := by
    simpa [sub_eq_zero] using map_dvd θ (map_dvd WittVector.frobenius near)
  exact ⟨(isUnit_of_fontaineTheta_frobenius_eq_one one).unit,
    .trans (by simp [fontaineXi, fontaineTau]) eq, near⟩

/-- The `(p - 1)`-th power of `θ(τ) = ζ_p - 1` divides `p`. -/
theorem fontaineTheta_tau_pow_dvd : θ τ ^ (p - 1) ∣ p := by
  obtain ⟨ρ, eq, -⟩ := exists_xi_eq p O
  have power : θ τ ^ (p - 1) = -(p * θ ρ) := by
    simpa [add_eq_zero_iff_eq_neg] using congr(θ $eq).symm
  rw [power, neg_dvd, (ρ.isUnit.map θ).mul_right_dvd]

/-- The element `τ` is a unit of `B_dR⁺`, as `θ(τ)` divides `p`. -/
theorem isUnit_ofAInf_tau : IsUnit (DeRhamPlus.ofAInf p O τ) :=
  have dvd : θ τ ∣ p := (dvd_pow_self _ (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)).trans
    fontaineTheta_tau_pow_dvd
  isUnit_of_map_unit (DeRhamPlus.theta p O (Rationalization O)) _ <|
    isUnit_of_dvd_unit (by simpa using map_dvd (algebraMap O _) dvd) (.natCast p)

/-- Let `O'` be a domain, and let `j : A_inf(O) → A_inf(O')` send `ξ` to a unit times the element
`ξ` for `O'`. Then `j(τ)` is nonzero modulo `p`, because `ξ = τ ^ (p - 1)` modulo `p`. -/
theorem constantCoeff_tau_ne_zero [IsDomain O'] {j : AInf p O →+* AInf p O'}
    (keeps : Associated (fontaineXi p O') (j ξ)) : constantCoeff (j τ) ≠ 0 := fun zero ↦
  isRegular_constantCoeff_xi.ne_zero <| (keeps.map constantCoeff).eq_zero_iff.2 <| by
    obtain ⟨ρ, eq, -⟩ := exists_xi_eq p O
    simp [eq, zero, Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt, -constantCoeff_apply]

/-- Let `f` map `O'` to a valuation ring `O`, and let `τ'` and `τ` be the elements
`[ε ^ (1 / p)] - 1` for the chosen roots of unity in `O'` and `O`. Then the image of `τ'` under the
induced map `A_inf(O') → A_inf(O)` divides `τ`. -/
theorem map_tau_dvd [IsDomain O] [ValuationRing O] (f : O' →+* O) :
    map p f (fontaineTau p O') ∣ τ := by
  -- Frobenius multiplies the image of `τ` by the image `ξ'` of `ξ`, and `τ` by `ξ = ξ' w`.
  obtain ⟨w, ξ_eq⟩ := (associated_map_xi (p := p) f).symm.dvd
  obtain ⟨c, eq, -⟩ := exists_eq_mul_of_frobenius_eq (a := τ) (w := w)
    (constantCoeff_tau_ne_zero (associated_map_xi f))
    (by rw [frobenius_map, frobenius_tau, map_mul]) (by rw [frobenius_tau, ξ_eq, mul_comm w])
  exact ⟨c, eq⟩

end AInf

namespace Cris

variable (p O) in
/-- Fontaine's element `π = [ε] - 1 = ξ τ` of `Cris`. Up to a unit it plays the role of the period
`t = log [ε]` of the Tate twist `ℤ_p(1)`. -/
def fontainePi : Cris p O := ι (ξ * τ)

local notation "π" => fontainePi p O
local notation "𝔠" => DeRhamPlus.ofCris p O

@[simp] theorem theta_pi : theta p O π = 0 := by simp [fontainePi]

/-- In `B_dR⁺` the element `π` is `ξ` times a unit. -/
theorem associated_pi : Associated (DeRhamPlus.fontaineXi p O) (𝔠 π) := by
  simp [fontainePi, associated_mul_isUnit_right_iff, isUnit_ofAInf_tau]

/-- The element `π` is not a zero divisor in `B_dR⁺`. -/
theorem isRegular_pi : IsRegular (𝔠 π) :=
  DeRhamPlus.isRegular_xi.of_dvd associated_pi.symm.dvd

/-- The element `π` is a unit of `B_dR`. -/
theorem isUnit_pi : IsUnit (DeRham.ofCris p O π) :=
  (associated_pi.map (algebraMap _ (DeRham p O))).isUnit (DeRham.xiUnit p O).isUnit

/-- In `Cris` the element `p π ^ 3` divides `π ^ 7`, because `p` divides `ξ ^ 4`. -/
theorem mul_pow_three_dvd : p * π ^ 3 ∣ π ^ 7 := by
  rw [pow_add _ 4 3]
  exact mul_dvd_mul_right
    ((Dvd.intro _ natCast_mul_root).trans (pow_dvd_pow_of_dvd (by simp [fontainePi]) 4)) _

local notation "T" => root p O
local notation "φ" => frobenius p O

@[simp] theorem frobenius_pi : φ π = φ (ι ξ) * π := by simp [fontainePi]

theorem pi_mem_dividedPowerIdeal : π ∈ dividedPowerIdeal p O := mem_dividedPowerIdeal (by simp)

variable [large : Fact (15 < p)] {x : Cris p O}

/-- For `p > 15` the ideal `(π)` has convergent divided powers, as it lies in
`dividedPowerIdeal`. -/
theorem convergentDividedPowers_pi : ConvergentDividedPowers p (Ideal.span {π}) where
  pow_le := (Ideal.pow_right_mono (by simpa using pi_mem_dividedPowerIdeal) _).trans
    ConvergentDividedPowers.pow_le

/-- For `p > 15` the ring `Cris` is `π`-adically complete, as it is complete for the larger ideal
`dividedPowerIdeal` and `π` is not a zero divisor. -/
theorem isAdicComplete_pi : IsAdicComplete (.span {π}) (Cris p O) :=
  have regular : π ∈ nonZeroDivisors _ :=
    mem_nonZeroDivisors_of_injective DeRhamPlus.ofCris_injective isRegular_pi.mem_nonZeroDivisors
  .span_singleton_of_mem (isRegular_iff_mem_nonZeroDivisors.2 regular) pi_mem_dividedPowerIdeal

variable (p O) in
/-- In `Cris` we have `φ(ξ) = p ν` for a unit `ν ≡ 1` modulo `π`. Modulo `π ^ 3` it is congruent to
a unit `r` of `A_inf`, which is used in `Lib.Padic.Period.Wach`. -/
theorem exists_frobenius_xi_eq : ∃ ν : (Cris p O)ˣ,
    φ (ι ξ) = p * ν ∧ π ∣ ν - 1 ∧ ∃ r : (AInf p O)ˣ, π ^ 3 ∣ ν - ι r := by
  -- Apply `φ` to `ξ = τ ^ (p - 1) + p ρ`. This gives `ν = π ^ (p - 1) / p + φ(ρ)`.
  obtain ⟨ρ, ξ_eq : ξ = τ ^ (p - 1) + p * ρ, near : τ ∣ ρ - 1⟩ := exists_xi_eq p O
  obtain ⟨c, power⟩ : p * π ^ 3 ∣ π ^ (p - 1) :=
    mul_pow_three_dvd.trans (pow_dvd_pow _ (by grind [large.out]))
  let r := ρ.map (WittVector.frobenius (p := p)).toMonoidHom
  obtain ⟨ν, ν_eq⟩ : IsUnit (π ^ 3 * c + ι r) := isUnit_of_map_unit (theta p O) _ (by simp)
  have image : φ (ι ξ) = π ^ (p - 1) + p * ι r := by simpa [r, fontainePi] using congr(φ (ι $ξ_eq))
  replace near : π ∣ ι r - 1 := by simpa [r, fontainePi] using map_dvd φ (map_dvd ι near)
  have close : π ^ 3 ∣ ν - ι r := by simp [ν_eq]
  exact ⟨ν, by rw [image, power, ν_eq]; ring,
    by simpa using ((dvd_pow_self π three_ne_zero).trans close).add near, r, close⟩

/-- The element `φ(π)` is a unit of `B_dR`. -/
theorem isUnit_frobenius_pi : IsUnit (DeRham.ofCris p O (φ π)) := by
  obtain ⟨ν, eq, -⟩ := exists_frobenius_xi_eq p O
  simpa [eq, isUnit_pi, ν.isUnit.map, -frobenius_algebraMap] using IsUnit.natCast p

/-- For each matrix `G = 1 + π E` over `Cris` there is an invertible matrix `w` with `G φ(w) = w`
and `θ(w) = 1`. So the `φ`-module with the matrix `G` is trivial. -/
theorem exists_mul_map_frobenius_eq {n : Type} [Fintype n] [DecidableEq n]
    (E : Matrix n n (Cris p O)) :
    ∃ w : GL n (Cris p O), (1 + π • E) * w.1.map φ = w ∧ w.map (theta p O) = 1 := by
  -- As `φ(π) = p ν π`, a geometric series solves the equation for `w = 1 + π W`.
  obtain ⟨ν, eq, -⟩ := exists_frobenius_xi_eq p O
  let L : Matrix n n _ →+ _ :=
    .mk' (fun W ↦ ν.1 • ((1 + π • E) * W.map φ)) (by simp [Matrix.map_add, mul_add])
  obtain ⟨W, W_eq⟩ : ∃ W, W = E + (p : Cris p O) • L W :=
    L.exists_eq_add_mul p (A := _ → _ → Cris p O) _
  have one : (1 + π • W).map (theta p O) = 1 := by simp [Matrix.map_add, Matrix.map_smul']
  obtain ⟨w, w_eq⟩ := Matrix.isUnit_of_map _ (one.symm.subst isUnit_one)
  refine ⟨w, ?_, Units.ext (by rwa [← w_eq] at one)⟩
  calc _ = 1 + π • E + π • (p : Cris p O) • L W := by
        simp [w_eq, L, eq, Matrix.map_add, Matrix.map_smul', mul_add, smul_smul, mul_comm π,
          -frobenius_algebraMap]
    _ = w := by rw [add_assoc, ← smul_add, ← W_eq, w_eq]

variable (p O) in
/-- Some unit multiple `t` of `π` in `Cris` satisfies `φ(t) = p t`, like Fontaine's
`t = log [ε]`. -/
theorem exists_associated_frobenius_eq : ∃ t, Associated π t ∧ φ t = p * t := by
  -- We have `φ(π) = p ν π` with `ν = 1 + π c`. Solve `ν φ(u) = u` in `1 × 1` matrices, and put
  -- `t = π u`.
  obtain ⟨ν, ξ_eq, ⟨c, ν_eq⟩, -⟩ := exists_frobenius_xi_eq p O
  obtain ⟨w, fixed, -⟩ := exists_mul_map_frobenius_eq (.of fun _ _ : Unit ↦ c)
  let u := Matrix.GeneralLinearGroup.det w
  replace fixed : ν * φ u = u := by
    simpa [u, eq_add_of_sub_eq' ν_eq, Matrix.mul_apply] using congr($fixed () ())
  exact ⟨_, ⟨u, rfl⟩, by rw [map_mul, frobenius_pi, ξ_eq]; linear_combination p * π * fixed⟩

/-! ### Fontaine's lemma -/

open DeRhamPlus (xi_pow_dvd_ofAInf_iff)

omit large in
/-- The image of `A_inf` is `p`-adically closed in `Cris`: an element that lies in `A_inf` modulo
each power of `p` lies in `A_inf`. -/
theorem exists_algebraMap_eq (close : ∀ N : ℕ, ∃ a b, x = ι a + p ^ N * b) : ∃ a, ι a = x := by
  -- As `p T = ξ ^ 4`, each factor `p` of the error can be traded for a factor `ξ`.
  have trade (k : ℕ) (b) : ∃ a c, p ^ k * b = ι a + ι ξ ^ k * c := by
    induction k with
    | zero => exact ⟨0, b, by simp⟩
    | succ k ih =>
      obtain ⟨a, c, eq⟩ := ih
      obtain ⟨a', c, rfl⟩ := exists_add_eq c
      refine ⟨p * (a + ξ ^ k * a'), ι ξ ^ 3 * c, ?_⟩
      simp only [map_add, map_mul, map_pow, map_natCast]
      linear_combination p * eq + ι ξ ^ k * c * natCast_mul_root (p := p) (O := O)
  -- But `A_inf` is `ξ`-adically closed in `B_dR⁺`.
  obtain ⟨a, eq⟩ :=
    RingHom.mem_range_of_forall_pow_dvd_sub xi_pow_dvd_ofAInf_iff (b := 𝔠 x) fun k ↦ by
    obtain ⟨a, b, rfl⟩ := close k
    obtain ⟨a', c, eq⟩ := trade k b
    exact ⟨a + a', by simp [eq]⟩
  exact ⟨a, DeRhamPlus.ofCris_injective (by simpa)⟩

variable (eigen : frobenius p O x = frobenius p O (algebraMap _ _ (fontaineXi p O)) ^ 2 * x)
include eigen

/-- **Descent to `A_inf`.** Let `x ∈ Cris` satisfy `φ(x) = φ(ξ) ^ 2 x`, as `π ^ 2` does. If `ξ ^ 2`
divides `x` in `B_dR⁺`, then `x` lies in `A_inf`. The hypothesis `p > 15` makes `φ(ξ)` a unit
multiple of `p` (`exists_frobenius_xi_eq`). -/
theorem exists_algebraMap_eq_of_frobenius_eq (dvd : DeRhamPlus.fontaineXi p O ^ 2 ∣ 𝔠 x) :
    ∃ a, ι a = x := by
  -- Let `φ(ξ) = p ν`. Then `φ(T) = φ(ξ) ^ 2 p ν ^ 2`.
  obtain ⟨ν, ξ_eq, -⟩ := exists_frobenius_xi_eq p O
  have root : p * φ T = φ (ι ξ) ^ 4 := by simpa using congr(φ $natCast_mul_root)
  replace root : φ T = φ (ι ξ) ^ 2 * p * ν ^ 2 :=
    (IsRegular.natCast p).left (root.trans (by rw [ξ_eq]; ring))
  have regular : IsRegular (φ (ι ξ)) := ξ_eq.symm.subst ((IsRegular.natCast p).mul ν.isRegular)
  have order : DeRhamPlus.fontaineXi p O ^ 2 ∣ 𝔠 T :=
    (pow_dvd_pow _ (by omega)).trans DeRhamPlus.associated_root.dvd
  -- It suffices that `x` lies in `A_inf` modulo each power of `p`.
  refine exists_algebraMap_eq fun N ↦ ?_
  induction N with
  | zero => exact ⟨0, x, by simp⟩
  | succ N ih =>
    -- Write `x = a + p ^ N (a' + T c)`. Then `a + p ^ N a' = ξ ^ 2 d`. Apply `φ`, and cancel
    -- `φ(ξ) ^ 2`.
    obtain ⟨a, b, eq⟩ := ih
    obtain ⟨a', c, rfl⟩ := exists_add_eq b
    replace eq : x = ι (a + p ^ N * a') + T * (p ^ N * c) := by simp [eq]; ring
    obtain ⟨d, d_eq⟩ : ξ ^ 2 ∣ a + p ^ N * a' := by
      rwa [eq, map_add, map_mul, dvd_add_left (order.mul_right _), DeRhamPlus.ofCris_algebraMap,
        xi_pow_dvd_ofAInf_iff] at dvd
    refine ⟨.frobenius d, ν ^ 2 * φ c, (regular.pow 2).left ?_⟩
    simp only [← eigen, congr(φ $eq), d_eq, map_add, map_mul, map_pow, map_natCast, root,
      ← frobenius_algebraMap]
    ring

/-- **A form of Fontaine's lemma** (Le corps des périodes p-adiques, §5.3). Let `p > 15`, let `O` be
a valuation ring, and let `x ∈ Cris` and `g ∈ B_dR⁺` satisfy `x = π ^ 2 g`. If `φ(x) = φ(ξ) ^ 2 x`,
which says that Frobenius fixes the fraction `x / π ^ 2`, then `g` lies in `ℤ_p`. -/
theorem exists_ofPadic_eq [IsDomain O] [ValuationRing O] {g} (eq : 𝔠 x = 𝔠 π ^ 2 * g) :
    ∃ z : ℤ_[p], DeRhamPlus.ofPadic p O z = g := by
  -- The element `x` is some `a` in `A_inf`, and the equation holds there.
  obtain ⟨a, rfl⟩ :=
    exists_algebraMap_eq_of_frobenius_eq eigen (associated_pi.pow_pow.dvd.trans ⟨g, eq⟩)
  have equation : .frobenius a = 1 * .frobenius ξ ^ 2 * a :=
    DeRhamPlus.ofAInf_injective (by simpa using congr(𝔠 $eigen))
  -- Frobenius multiplies `π ^ 2` by `φ(ξ) ^ 2` too. So `a = π ^ 2 c`, and Frobenius fixes `c`.
  have ne : constantCoeff ξ * constantCoeff τ ≠ 0 :=
    mul_ne_zero isRegular_constantCoeff_xi.ne_zero (constantCoeff_tau_ne_zero (j := .id _) .rfl)
  obtain ⟨c, rfl, fixed : _ = 1 * c⟩ := exists_eq_mul_of_frobenius_eq (ω := (ξ * τ) ^ 2)
    (by simpa [-constantCoeff_apply] using ne) (by simp [mul_pow]) equation
  obtain ⟨z, rfl⟩ := frobenius_eq_self_iff.1 (fixed.trans (one_mul c))
  exact ⟨z, (isRegular_pi.pow 2).left (by simpa [fontainePi] using eq)⟩

end Cris
