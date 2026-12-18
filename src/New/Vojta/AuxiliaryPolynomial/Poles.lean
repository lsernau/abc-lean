import Lib.Polynomial.Homogeneous.Basic
import Lib.WittJet.Expansion
import Lib.WittJet.IntegerPower
import New.Vojta.AuxiliaryPolynomial.SiegelLemma

/-!
# Poles of jet polynomials along `x = u ^ e w`

This file counts the linear conditions that bound the pole of a polynomial under a monomial
substitution, for `AuxiliaryPolynomial.Main`; it plays the order of `dx` in Mason's proof. Let `K`
be a field of characteristic `p` and `F` a jet polynomial in the coordinates `0, …, m` of Witt
vectors `x l`. The coordinate `j` has the weight `p ^ j`, and degree means weight divided by `p ^ m`
(but `multidegree` lists weights). Substitute `x l = u ^ e l * w l`, with integers `e l` and Witt
vectors `u`, `w l`, and put `ū = u₀ ^ p ^ m`. Then `F` has a pole of order at most `a`
(`HasPoleOrderLE`) if `ū ^ a F(u ^ e w)` is a polynomial. For `m = 1` and `x = u ^ k w`, `k > 0`, we
have `ū ^ (1 - k) x₁ = k u₁ w₀ ^ p + u₀ ^ p w₁`, like `u ^ (1 - k) dx = k w du + u dw`. The orders
for powers of `dx` are `poleOrder`, which `Abc.Chart` also reads.

Main result, at the end (`costLE_hasPoleOrderLE`): for `F` of weights `d l` in the
`x l`, with `m ≠ 0`, `|e l| < p` and `e ≠ 0`, this takes conditions of expected size at most
`m exp (-β c)` (`JetCount.CostLE`). Here `c = a p ^ m + d · e` (`d.weight e` is `d · e`) is the
weight of `ū ^ a F(u ^ e w)` in `u`, which is `(1 - k) p + p k = p` in the example. (1) A `p ^ m`-th
power is a Teichmüller vector in these coordinates and only scales `F`, so replace `e` by
`n = p ^ m + e ≥ 0` and ask that a power of `u₀` divide `F(u ^ n w)`. (2) If `e i ≠ 0`, then `n i`
is invertible modulo `p ^ m`, so rescaling `u` makes `w i = 1`; on this slice the number of vectors
is that of `F`. (3) There a low exponent of `u₀` means a weight above `c` in `u₁, …, u_m`: an upper
tail.
-/

open MvPolynomial WittVector JetCount Valuation Function

noncomputable section

namespace WittJet

variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {m r M : ℕ} {a : ℤ}
  {e : ι → ℤ} {n : ι → ℕ} {d : ι →₀ ℕ} {i : ι} {F : JetRing K ι (m + 1)}

variable (p n) in
/-- The substitution `x l = u ^ n l * w l`, with natural exponents. It takes a jet polynomial `F(x)`
to the jet polynomial `F(u ^ n w)` in the Witt coordinates of `u` and `w`. The index `none` stands
for `u`, and `some l` for `w l`. -/
def scalePullback : JetRing K ι (m + 1) →ₐ[K] JetRing K (Option ι) (m + 1) :=
  pullback (p := p) _ fun l ↦ X none ^ n l * X (some l)

variable (p F e a) in
/-- The jet polynomial `R(u, w)` is the *cleared pullback* `ū ^ a F(u ^ e w)` of `F`, where
`ū = u₀ ^ p ^ m` (`ghostComponent m`) and `a`, `e l` are integers: the factor `ū ^ a` removes the
denominators. The identity holds for all units `u` and vectors `w` over `K`-algebras of
characteristic `p`. It is an identity of polynomials, unlike `ChartFamily.ClearsPoles`, a bound at
one valuation; `eval K _ z F` is the value of `F` at the coordinates of the Witt vectors `z`. -/
def IsClearedPullback (R : JetRing K (Option ι) (m + 1)) : Prop :=
  ∀ ⦃S : Type⦄ [CommRing S] [Algebra K S] [CharP S p] (u : (WittVector p S)ˣ)
    (w : ι → WittVector p S),
    ghostComponent m (u ^ a).val * eval K _ (fun l ↦ (u ^ e l).val * w l) F =
      eval K _ (Option.elim · u.val w) R

variable (p F e a) in
/-- `F` has a pole of order at most `a` along `x = u ^ e w`: the product `ū ^ a F(u ^ e w)`, with
`ū = u₀ ^ p ^ m`, is a jet polynomial in `u` and `w` (`IsClearedPullback`). A negative `a` means a
zero. It imitates the pole order of a differential form along the divisor `u = 0`. Example: for `m =
1` and `x = u ^ k w` with `k > 0`, `x₁ = k u₀ ^ (p (k - 1)) u₁ w₀ ^ p + u₀ ^ (p k) w₁` is divisible
by `ū ^ (k - 1)`, so `x₁` has a pole of order at most `1 - k`, as
`dx = u ^ (k - 1) (k w du + u dw)`. -/
def HasPoleOrderLE : Prop := ∃ R, IsClearedPullback p a e F R

section Order

variable [Fintype ι] {D θ : ℕ}

/-- The pole order in `u` allowed along `x j = u ^ e j * w j` (`HasPoleOrderLE`). If `θ ≤ M` it is
`D - θ ∑ e⁺ + M ∑ e⁻`, with `e⁺` and `e⁻` the positive and negative parts of the exponents. Here `θ`
and `M` stand for the least and the greatest degree of the terms of a polynomial in each `x j`, and
`D` for the number of differentials, each with a simple pole in `u`. The model, with `θ = D`, is
`f(x) dx ^ D` in one variable, for a polynomial `f` of degree at most `M - D`: as
`u ^ (1 - e) dx = e w du + u dw`, it has a pole of order at most `D - D e` for `e > 0` and
`D + M |e|` for `e < 0`. Several vectors need `θ < D`. Let `U` be the weight of a random monomial in
the coordinates `1, …, m` of one vector (`gibbsMean`). The terms of degree at most `θ` in one vector
are free in the others, so they are few only if `θ p ^ m` lies well below the typical size of `U`,
while poles take few conditions only if `D p ^ m` lies above it. -/
def poleOrder (D θ M : ℕ) (e : ι → ℤ) : ℤ := D - ∑ j, min (θ * e j) (M * e j)

/-- **The pole at a place.** Let `u` have the order `y ≥ 0` at some place, and let the order `o j`
of `x j` be `e j * y` up to a remainder between `0` and `η`. If `θ ≤ M`, the order of
`u ^ poleOrder` is at most the formula with the `o j` in place of the `e j * y`, plus `M η` for each
coordinate. -/
theorem poleOrder_mul_le_add_sum (le : θ ≤ M) {o : ι → ℝ} {y η : ℝ} (nonneg : 0 ≤ y)
    (rest : ∀ j, o j - e j * y ∈ Set.Icc 0 η) :
    poleOrder D θ M e * y ≤ D * y + ∑ j, (M * η - min (θ * o j) (M * o j)) := by
  have rounding (j) {d : ℕ} (hd : d ≤ M) : d * o j ≤ d * e j * y + M * η := by
    linarith [mul_le_mul (Nat.cast_le.2 hd) (rest j).2 (rest j).1 M.cast_nonneg]
  have each (j) : min (θ * o j) (M * o j) ≤ min (θ * e j : ℝ) (M * e j) * y + M * η := by
    grw [rounding j le, rounding j le_rfl, min_add_add_right, min_mul_of_nonneg _ _ nonneg]
  grw [each]
  simp [poleOrder, sub_mul, Finset.sum_mul]

/-- If `θ ≤ M` and the `N` exponents have absolute value at most `r`, then the pole order has
absolute value at most `D + r N M`. -/
theorem natAbs_poleOrder_le (le : θ ≤ M) (he : ∀ j, (e j).natAbs ≤ r) :
    (poleOrder D θ M e).natAbs ≤ D + r * (Fintype.card ι * M) := by
  have each (j) : (min (θ * e j) (M * e j)).natAbs ≤ M * r := by
    grw [← he j]
    obtain eq | eq := min_choice (θ * e j) (M * e j) <;>
      simp [eq, Int.natAbs_mul, Nat.mul_le_mul_right, le]
  grw [poleOrder, Int.natAbs_sub_le, Int.natAbs_sum_le, each, mul_comm r]
  simp [mul_assoc]

end Order

section Unit

variable {S : Type} [CommRing S] [Algebra K S] [CharP S p]
    {v : Valuation S NNReal} [v.IsTrivialOn K]
  {s : ℝ} {R : JetRing K (Option ι) (m + 1)} (clears : IsClearedPullback p a e F R)
  {z : Option ι → WittVector p S}
include clears

/-- Let `R(u, w) = ū ^ a F(u ^ e w)` (`IsClearedPullback`), and let `z = (u, w)` with a unit `u`. A
bound for `R(z)` is a bound for `F(u ^ e w)`, up to the factor `ū ^ a` of log size `a p ^ m log
v(u₀)`. -/
theorem IsClearedPullback.eval_mem_ball_iff {u : (WittVector p S)ˣ} (eq : u = z none) :
    eval K _ z R ∈ v.ball K s ↔ eval K _ (fun l ↦ (u ^ e l).val * z (some l)) F ∈
      v.ball K (s - a * Real.log (v (u.val.coeff 0)) * p ^ m) := by
  rw [← ghostComponent_zpow_mul_mem_ball_iff, clears u, eq]
  congr! with (_ | l)

/-- **The degree of a cleared pullback.** Let `R(u, w) = ū ^ a F(u ^ e w)` (`IsClearedPullback`),
where `F` has degree at most `M` and `|e l| ≤ r`. Then `R` has degree at most `|a| + (r + 1) M`. -/
theorem IsClearedPullback.mem_totalWeightLE [CharP K p] (he : ∀ l, (e l).natAbs ≤ r)
    (hF : F ∈ totalWeightLE p K _ (M * p ^ m)) {b : ℕ} (hb : a.natAbs + (r + 1) * M ≤ b) :
    R ∈ totalWeightLE p K _ (b * p ^ m) := by
  -- The weight is a valuation `V` of the jet polynomials `A`. Extend it to `v` on the fraction
  -- field `T`. The map to `T` is the evaluation at the point `Z` whose coordinates are the
  -- variables.
  let A := JetRing K (Option ι) (m + 1)
  let V : Valuation A NNReal := weightValuation p K _ _
  let T := FractionRing (A ⧸ V.supp)
  obtain ⟨v, _, _, extends_eq⟩ := V.exists_extends_fractionRing p K
  obtain ⟨Z, eval_eq⟩ := exists_eval_eq (p := p) (IsScalarTower.toAlgHom K A T)
  have weight_eq (f) : v (eval K _ Z f) = V f := eval_eq ▸ extends_eq f
  suffices at_generic : eval K _ Z R ∈ v.ball K (b * p ^ m : ℕ) by
    rwa [← mem_ball_weightValuation_natCast, mem_ball, ← weight_eq]
  -- The coordinates `j` have the weight `p ^ j`, so `Z = (u, w)` has the size one, and `u` is a
  -- unit.
  have coord_eq (o j) (hj : j < m + 1) : v ((Z o).coeff j) = Real.exp (p ^ j) := by
    rw [← eval_X (K := K) Z ⟨o, j, hj⟩, weight_eq]
    simp [V, A, wittDiscNorm, coordWeight]
  have size (o) : v.WittSizeLE K (m + 1) 1 (Z o) := fun j hj ↦ by simp [mem_ball, coord_eq o j hj]
  have log_eq : Real.log (v ((Z none).coeff 0)) = 1 := by simp [coord_eq]
  obtain ⟨u, u_eq⟩ : IsUnit (Z none) :=
    isUnit_of_coeff_zero_ne_zero _ fun zero ↦ by simp [zero] at log_eq
  rw [← u_eq] at log_eq
  let w (l) := Z (some l)
  -- Each `u ^ e l * w l` has the size `r + 1`, which bounds the value of `F`.
  have point (l) : v.WittSizeLE K (m + 1) (r + 1) ((u ^ e l).val * w l) := by
    have hu : v.WittSizeLE K (m + 1) 1 u.val := u_eq ▸ size none
    have le : (e l : ℝ) ≤ r := mod_cast Int.le_natAbs.trans (mod_cast he l)
    exact .mono ((hu.zpow (e l)).mul (size _)) (by simpa [log_eq])
  have value : eval K _ (fun l ↦ (u ^ e l).val * w l) F ∈ v.ball K ((r + 1) * M * p ^ m) :=
    ball_mono (le_of_eq (by push_cast [nsmul_eq_mul]; ring))
      (eval_mem_nsmul_of_mem_totalWeightLE ball_mono (by positivity) point hF)
  -- The factor `ū ^ a` adds the weight `a p ^ m`.
  refine (clears.eval_mem_ball_iff u_eq).2 (ball_mono ?_ value)
  calc ((r + 1) * M * p ^ m : ℝ) ≤ (b - a) * p ^ m := by
        gcongr
        exact mod_cast by lia
    _ = _ := by simp [log_eq, sub_mul]

end Unit

/-- The case `e = 0`: the polynomial `F(w)` has no pole. -/
theorem hasPoleOrderLE_zero : HasPoleOrderLE p 0 0 F :=
  ⟨pullback (p := p) _ (X <| some ·) F, fun _ _ _ _ _ _ ↦ by simp [eval_pullback]⟩

/-- A pole of order at most `a` has order at most `a'`, for `a ≤ a'`. -/
theorem HasPoleOrderLE.mono {a' : ℤ} (pole : HasPoleOrderLE p a e F) (le : a ≤ a') :
    HasPoleOrderLE p a' e F := by
  -- Multiply the polynomial `R` by `ū ^ j`, for `a' = a + j`.
  obtain ⟨R, clears⟩ := pole
  obtain ⟨j, rfl⟩ := Int.le.dest le
  refine ⟨X ⟨none, 0⟩ ^ (p ^ m * j) * R, fun S _ _ _ u w ↦ ?_⟩
  simp [← clears u, add_comm a, zpow_add, pow_mul, ← ghostComponent_eq_pow, mul_assoc]

/-- A sum of jet polynomials with poles of order at most `a` has such a pole. -/
theorem HasPoleOrderLE.sum {Γ : Type*} (s : Finset Γ) (G : Γ → JetRing K ι (m + 1))
    (pole : ∀ d ∈ s, HasPoleOrderLE p a e (G d)) : HasPoleOrderLE p a e (∑ d ∈ s, G d) := by
  choose! R clears using pole
  refine ⟨∑ d ∈ s, R d, fun S _ _ _ u w ↦ ?_⟩
  rw [map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d hd ↦ clears d hd u w

variable (n i) in
/-- The exponent vector of the monomial `u ^ n l * w l` on the hyperplane `w i = 1`, where `u` takes
the place of the variable `i`. For two vectors and `i = 0` the monomials are `u ^ n 0` and
`u ^ n 1 * w 1`, with the exponent vectors `(n 0, 0)` and `(n 1, 1)`. -/
def sliceExponent (l : ι) : ι →₀ ℕ := .single i (n l) + .erase i (.single l 1)

variable (p n i) in
/-- The substitution `x = u ^ n w` restricted to the hyperplane `w i = 1`, the slice. As `u` takes
the place of the variable `i`, the number of variables stays the same. -/
def slicePullback : JetRing K ι (m + 1) →ₐ[K] JetRing K ι (m + 1) :=
  pullback (p := p) _ fun l ↦ monomial (sliceExponent n i l) 1

/-! ### The pole of a multihomogeneous polynomial -/

section Form

/-! The hypothesis `hF` says that all monomials of `F` have the multidegree `d`. -/

variable (hF : F.IsWeightedHomogeneous (coordWeight p _ (Finsupp.single · 1)) d)
include hF

/-- If `F` has the multidegree `d`, then its slice, `F(u ^ n w)` at `w i = 1`, also has one
multidegree: the sum of the exponent vectors of the monomials `u ^ n l * w l`, each `d l` times. -/
theorem multidegree_of_mem_support_slicePullback {α} (hα : α ∈ (slicePullback p n i F).support) :
    multidegree p α = d.weight (sliceExponent n i) := by
  -- Pull-back respects upper and lower bounds on weights, and here the two bounds are equal.
  have weight_eq (γ) (hγ : γ ∈ F.support) :
      γ.weight (coordWeight p _ (sliceExponent n i)) = d.weight (sliceExponent n i) :=
    isWeightedHomogeneous_coordWeight hF _ (mem_support_iff.1 hγ)
  apply le_antisymm
  · refine pullback_mem_weightLE (fun l ↦ ?_) (mem_weightLE.2 fun γ hγ ↦ (weight_eq γ hγ).le) hα
    simp [weightLE, Finsupp.weight_apply]
  · refine pullback_mem_weightGE (fun l ↦ ?_) (mem_weightGE.2 fun γ hγ ↦ (weight_eq γ hγ).ge) hα
    simp [weightGE, Finsupp.weight_apply]

/-- **Exponents count modulo `p ^ m`** (step 1). Let `F` have the multidegree `d`. In characteristic
`p`, multiplying each `z l` by `t ^ (p ^ m * s l)` multiplies `F(z)` by
`t₀ ^ (p ^ m * ∑ s l * d l)`. -/
theorem eval_pow_mul_of_isWeightedHomogeneous {S : Type} [CommRing S] [Algebra K S] [CharP S p]
    (t : WittVector p S)
    (s : ι → ℕ) (z : ι → WittVector p S) : eval K _ (fun l ↦ t ^ (p ^ m * s l) * z l) F =
      ghostComponent m t ^ d.weight s * eval K _ z F := by
  -- In the coordinates `0, …, m` the power `t ^ p ^ m` is the Teichmüller representative of `c`.
  let c := ghostComponent m t
  calc _ = eval K _ (fun l ↦ teichmuller p (c ^ s l) * z l) F := by
        refine congr($(eval_eq_of_truncate_eq fun l ↦ ?_) F)
        simp only [pow_mul, map_mul, map_pow _ _ (s l), truncate_pow_prime_pow_eq_teichmuller]
        rfl
    _ = aeval (fun v ↦ c ^ coordWeight p _ s v * (z v.1).coeff v.2) F := by
        -- The coordinate `(l, j)` is scaled by `c` to the power of its weight `p ^ j * s l`.
        simp [-map_pow, eval, coeff_teichmuller_mul, coordWeight, ← pow_mul, mul_comm (s _)]
    _ = c ^ d.weight s * eval K _ z F :=
        (isWeightedHomogeneous_coordWeight hF s).aeval_weightedSMul ..

/-- Let `F` have the multidegree `d`, of sum `|d|`, and let `n = p ^ m + e`. The pole of `F` along
`x = u ^ e w` is read off the jet polynomial `F(u ^ n w) = ū ^ |d| F(u ^ e w)`, `ū = u₀ ^ p ^ m`. It
has order at most `|d| - k` if `ū ^ k` divides this polynomial. -/
theorem hasPoleOrderLE_of_dvd (hn : ∀ l, (n l : ℤ) = p ^ m + e l) {k : ℕ}
    (dvd : X ⟨none, 0⟩ ^ (p ^ m * k) ∣ scalePullback p n F) :
    HasPoleOrderLE p (d.degree - k) e F := by
  -- Take `R` with `F(u ^ n w) = ū ^ k R`. Multiply the claim by the unit `ū ^ k`, and evaluate.
  obtain ⟨R, hR⟩ := dvd
  refine ⟨R, fun S _ _ _ u w ↦ ((u ^ (k : ℤ)).isUnit.map (ghostComponent m)).mul_left_cancel ?_⟩
  let ū (j : ℤ) := ghostComponent m (u ^ j).val
  let z : Option ι → WittVector p S := (Option.elim · u.val w)
  let y := eval K _ (fun l ↦ (u ^ e l).val * w l) F
  have power_eq (l) : u.val ^ n l = u.val ^ (p ^ m * 1) * (u ^ e l).val := by
    rw [mul_one, ← Units.val_pow_eq_pow_val, ← zpow_natCast, hn, zpow_add]
    norm_cast
  calc ū k * (ū (d.degree - k) * y)
    _ = ū d.degree * y := by
        rw [← mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add, add_sub_cancel]
    _ = eval K _ (fun l ↦ u.val ^ (p ^ m * 1) * ((u ^ e l).val * w l)) F := by
        rw [eval_pow_mul_of_isWeightedHomogeneous hF]
        simp [ū, y, Finsupp.degree_eq_weight_one]
    _ = eval K _ z (scalePullback p n F) := by
        simp [-mul_one, scalePullback, eval_pullback, z, power_eq, mul_assoc]
    _ = ū k * eval K _ z R := by simp [hR, ū, z, pow_mul, ← ghostComponent_eq_pow]

variable [Fintype ι] [CharP K p] [DecidableEq ι]

/-- Step 2: recovering `F(u ^ n w)` (`scalePullback`) from its slice, its restriction to `w i = 1`
(`slicePullback`). Let all monomials of `F` have the multidegree `d`, and let `p ∤ n i`. There are
Witt vectors `z l`, with jet polynomials in `u` and `w` as coordinates, and a number `g` such that
`u₀` divides `(z i)₀` and the value of the slice at `z` is `(w i)₀ ^ g * F(u ^ n w)`. -/
theorem exists_eval_slicePullback_eq (not_dvd : ¬ p ∣ n i) :
    ∃ (z : ι → WittVector p _) (g : ℕ), X ⟨none, 0⟩ ∣ (z i).coeff 0 ∧
      eval K _ z (slicePullback p n i F) = X ⟨some i, 0⟩ ^ g * scalePullback p n F := by
  -- Let `f` invert `n i` modulo `p ^ m`, and let `q = p ^ m - 1` stand for `-1`.
  have hp : p.Prime := Fact.out
  obtain ⟨f, t, inverse⟩ : ∃ f t, f * n i = t * p ^ m + 1 := by
    obtain ⟨f, -, hf⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (hp.coprime_pow_of_not_dvd (m := m + 1) not_dvd) (Nat.one_lt_pow m.succ_ne_zero hp.one_lt)
    exact ⟨f, p * (n i * f / p ^ (m + 1)), by grind [Nat.div_add_mod]⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, p ^ m = q + 1 := Nat.exists_eq_add_one.2 (NeZero.pos _)
  let ξ : Option ι → _ := genericWittPoint p K (m + 1)
  let u := ξ none
  let w := ξ ∘ some
  -- Replace `u` by `u * w i ^ f` and `w l` by `w l / w i ^ (f * n l)`. The slice takes this point
  -- `z` to `u ^ n w`, up to the `p ^ m`-th powers of the `w i ^ s l`.
  let z := update (fun l ↦ w l * w i ^ (f * n l * q)) i (u * w i ^ f)
  let s := update (fun l ↦ f * n l) i t
  have point_eq (l) : (sliceExponent n i l).prod (z · ^ ·) =
      w i ^ (p ^ m * s l) * (u ^ n l * w l) := by
    obtain rfl | ne := eq_or_ne l i
    · -- The left side is `(u * w i ^ f) ^ n i`, and `f * n i = t * p ^ m + 1`.
      simp [sliceExponent, z, s, mul_pow, ← pow_mul, inverse]
      ring
    · -- The left side is `z i ^ n l * z l`, in which `w i` has the exponent `f * n l * (q + 1)`.
      simp [sliceExponent, Finsupp.prod_add_index', pow_add, z, s, ne, ne.symm, hq]
      ring
  refine ⟨z, p ^ m * d.weight s, by simp [z, mul_coeff_zero, u, ξ, genericWittPoint], ?_⟩
  -- As `F` is multihomogeneous, these powers come out as a power of `(w i)₀`.
  calc _ = eval K _ (fun l ↦ w i ^ (p ^ m * s l) * (u ^ n l * w l)) F := by
        simp [slicePullback, eval_pullback, ← point_eq]
    _ = ghostComponent m (w i) ^ d.weight s * scalePullback p n F := by
        simp [eval_pow_mul_of_isWeightedHomogeneous hF, u, w, ξ, scalePullback, pullback]
    _ = _ := by simp [w, ξ, ghostComponent_eq_pow, genericWittPoint, pow_mul]

/-- Let `F` have one multidegree and `p ∤ n i`. If each monomial of `F(u ^ n w)` at `w i = 1` has
order at least `N` in `u₀`, then `u₀ ^ N` divides `F(u ^ n w)`. -/
theorem X_pow_dvd_scalePullback (not_dvd : ¬ p ∣ n i) {N : ℕ}
    (high : ∀ α ∈ (slicePullback p n i F).support, N ≤ α ⟨i, 0⟩) :
    X ⟨none, 0⟩ ^ N ∣ scalePullback p n F := by
  have dvd : X ⟨i, 0⟩ ^ N ∣ slicePullback p n i F := by
    rw [(slicePullback p n i F).as_sum]
    exact Finset.dvd_sum fun α hα ↦ by simp [X_pow_eq_monomial, monomial_dvd_monomial, high α hα]
  obtain ⟨z, g, head_dvd, value_eq⟩ := exists_eval_slicePullback_eq hF not_dvd
  have dvd_mul : (z i).coeff 0 ^ N ∣ X ⟨some i, 0⟩ ^ g * scalePullback p n F := by
    simpa [value_eq] using map_dvd (eval K _ z) dvd
  -- The powers of `(w i)₀` are prime to `u₀`.
  refine prime_X.pow_dvd_of_dvd_mul_left N (fun dvd_pow ↦ ?_)
    ((pow_dvd_pow_of_dvd head_dvd N).trans dvd_mul)
  simpa using prime_X.dvd_of_dvd_pow dvd_pow

/-- **A pole can be tested on a slice.** Let `F` have the weights `d l` in the vectors
(`multidegree`). Let `m ≠ 0`, `|e l| < p`, `e i ≠ 0` and `n = p ^ m + e`. In the slice, which is
`F(u ^ n w)` at `w i = 1`, let each monomial have weight at most `a p ^ m + d · e` in `u₁, …, u_m`;
this is its weight in `u` less its exponent of `u₀`. Then `F` has a pole of order at most `a` along
`x = u ^ e w`. -/
theorem hasPoleOrderLE_of_slicePullback (hm : m ≠ 0) (he : ∀ l, (e l).natAbs < p) (ne : e i ≠ 0)
    (hn : ∀ l, (n l : ℤ) = p ^ m + e l)
    (low : ∀ α ∈ (slicePullback p n i F).support,
      multidegree p α i ≤ α ⟨i, 0⟩ + (a * p ^ m + d.weight e)) :
    HasPoleOrderLE p a e F := by
  -- The polynomial `F(u ^ n w)` is divisible by `ū ^ (|d| - a)`, as its slice is: the weight of the
  -- slice in `u` is `p ^ m |d| + d · e`.
  have high (α) (hα : α ∈ (slicePullback p n i F).support) : p ^ m * (d.degree - a) ≤ α ⟨i, 0⟩ := by
    have weight_eq : multidegree p α i = p ^ m * d.degree + d.weight e := by
      simp [multidegree_of_mem_support_slicePullback hF hα, Finsupp.weight_eq_sum, hn, add_mul,
        Finsupp.degree_eq_sum, sliceExponent, Finset.sum_add_distrib, Finset.mul_sum,
        mul_comm (d _ : ℤ)]
    linarith [low α hα]
  have not_dvd : ¬ p ∣ n i := by
    rw [← Int.natCast_dvd_natCast, hn, dvd_add_right (dvd_pow_self _ hm)]
    exact fun dvd ↦ ne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (he i))
  refine (hasPoleOrderLE_of_dvd hF hn (k := (d.degree - a).toNat)
    (X_pow_dvd_scalePullback hF not_dvd fun α hα ↦ ?_)).mono (by omega)
  zify
  simpa [mul_max_of_nonneg] using high α hα

end Form

/-! ### The cost of a pole -/

variable [Fintype ι] [DecidableEq ι]

/-- **Few linear conditions bound the weight in the higher coordinates** (step 3). Let `m ≠ 0`, and
require that the monomials of multidegree `d` of a jet polynomial have weight at most `c` in the
coordinates `1, …, m` of the vector `i`. For Siegel's lemma a monomial counts in proportion to
`exp (-β * level)` (`CostLE`); the expected size of the forbidden ones is at most `m exp (-β c)`. -/
theorem costLE_higherWeight_le (hm : m ≠ 0) {β : ℝ} (hβ : 0 < β) (c : ℤ) :
    CostLE (levelWeight p _) β (fun F : JetRing K ι (m + 1) ↦
      ∀ α ∈ F.support, multidegree p α = d → multidegree p α i ≤ α ⟨i, 0⟩ + c)
      (tailBound m β c) := by
  -- Forbid the monomials that break the rule. This is a condition on each vector `l` separately,
  -- on its exponent `h` of the coordinate `0` and its total weight.
  let Bad (l : ι) (h total : ℕ) := total = d l ∧ (l = i → h + c < total)
  let forbidden :=
    {α : WittIndex ι (m + 1) →₀ ℕ | ∀ l, Bad l (α ⟨l, 0⟩) (multidegree p α l)}
  have mem_iff (α) : α ∈ forbidden ↔ multidegree p α = d ∧ α ⟨i, 0⟩ + c < multidegree p α i := by
    simp [forbidden, Bad, forall_and, Finsupp.ext_iff]
  refine (costLE_notMem forbidden).mono (by simp [mem_iff]) ?_
  -- Fix the weight `g` of the higher coordinates. Then `h + g = d l` has at most one solution `h`,
  -- and for `l = i` it is bad only if `c < g`.
  have count (l) (g : ℕ) :
      ({h | Bad l h (h + g)}.encard : ENNReal) ≤ if l = i → c ≤ g then 1 else 0 := by
    split_ifs
    · exact mod_cast Set.encard_le_one_iff.2 (by grind)
    · simp [show ∀ h, ¬ Bad l h (h + g) by grind]
  calc expectedCard (levelWeight p _) β forbidden
    _ ≤ ∏ l, gibbsMean p m β fun g ↦ if l = i → c ≤ g then 1 else 0 := by
        grw [expectedCard_forall Bad, count]
    _ = gibbsMean p m β fun g ↦ if c ≤ g then 1 else 0 :=
        -- The factors of the other vectors are one.
        (Fintype.prod_eq_single i (by simp +contextual [gibbsMean_const hβ])).trans (by simp)
    _ ≤ _ := gibbsMean_tail_le_tailBound hβ (by omega) c

/-- **Few linear conditions bound a pole.** Let `m ≠ 0`, `|e l| < p`, `e ≠ 0` and
`ū = u₀ ^ p ^ m`. There are linear conditions under which `ū ^ a F(u ^ e w)` is a jet polynomial
for each `F` of multidegree `d`. Their expected size for Siegel's lemma (`CostLE`) is at most
`m exp (-β c)`, where `c = a p ^ m + d · e` is the weight of this product in the coordinates of
`u`. -/
theorem costLE_hasPoleOrderLE [CharP K p] (hm : m ≠ 0) (he : ∀ l, (e l).natAbs < p) (ne : e ≠ 0)
    {β : ℝ} (hβ : 0 < β) :
    CostLE (levelWeight p _) β (fun F : JetRing K ι (m + 1) ↦
      F.IsWeightedHomogeneous (coordWeight p _ (Finsupp.single · 1)) d → HasPoleOrderLE p a e F)
      (tailBound m β (a * p ^ m + d.weight e : ℤ)) := by
  -- Take `i` with `e i ≠ 0`, and put `n = p ^ m + e`. The slice of `F(u ^ n w)` has one
  -- multidegree. Forbid its terms of weight above `c` in `u₁, …, u_m`
  -- (`hasPoleOrderLE_of_slicePullback`).
  obtain ⟨i, ne⟩ : ∃ i, e i ≠ 0 := ne_iff.1 ne
  let n (l) := (p ^ m + e l).toNat
  -- The slice does not raise the level, so these conditions on it cost no more than on `F`.
  have level (s) {F : JetRing K ι (m + 1)} (hF : F ∈ weightLE K (levelWeight p _) s) :
      slicePullback p n i F ∈ weightLE K (levelWeight p _) s :=
    pullback_mem_weightLE_levelWeight _ hF
  -- The conditions `low`: each monomial of the slice with the multidegree that `form` gives it
  -- has weight at most `c` in `u₁, …, u_m`.
  refine ((costLE_higherWeight_le (i := i) (d := d.weight (sliceExponent n i)) hm hβ _).comp
    (Φ := (slicePullback p n i).toLinearMap) level).mono
    (fun F low form ↦ ?_) le_rfl
  exact hasPoleOrderLE_of_slicePullback form hm he ne (n := n) (by grind [Nat.le_self_pow hm p])
    fun α hα ↦ low α hα (multidegree_of_mem_support_slicePullback form hα)

end WittJet
