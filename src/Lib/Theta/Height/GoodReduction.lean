import Lib.CommAlg.TorsionReduction
import Lib.Height.House
import Lib.NumberField.Place.FewPlaces
import Lib.Theta.LineBundle.Lefschetz
import Lib.Theta.Marking.FieldOfModuli
import Lib.Valuation.Congruence
import Lib.Valuation.Inertia.FrobeniusLift
import Lib.Valuation.ZariskiRiemann.Chart

/-!
# Good reduction in terms of theta functions

This file defines good reduction of a principally polarised complex torus by its theta constants and
proves that reduction is then injective on torsion of order prime to the residue characteristic. The
torus has the period matrix `τ`, `v` is a valuation on `ℂ`, and `θ(x)`, for `x ∈ ℝ^{2g}`, is the
vector of unitary theta functions of level four; it gives the projective coordinates of the point
`x / 4`. We write `‖x‖ᵥ` for the largest value of a coordinate of `θ(x)`. The reduction is good
(`HasGoodThetaReduction`) if `v 2 = 1` and each class of characteristics modulo two contains a
largest coordinate of `θ(0)`.

Riemann's relation is then an addition formula with integral coefficients, and the logarithm of
`‖x‖ᵥ / ‖0‖ᵥ` satisfies the parallelogram law exactly. So subtraction is defined over the valuation
ring, and the injectivity follows (`HasGoodThetaReduction.sub_mem_intVectors_of_sameReduction`).
At a place of `ℂ` over an odd
prime, good reduction makes the naive local height of level four the canonical one plus a constant
(`HasGoodThetaReduction.coe_maxValue_thetaBasis`), and bad reduction makes the local height
difference of level two positive at a `4`-torsion point (`exists_localHeightDiff_pos`). If the theta
nulls have their ratios in a number field, then almost all primes are good
(`outsideFewPlaces_hasGoodThetaReduction_of_hasRatiosIn`). At a good place, an inertia element that
acts on the torsion of `τ` by a matrix `u ≡ 1` modulo `32` fixes the torsion of order prime to the
residue characteristic (`IsMarking.isConjugatePoint_self_of_inertia`). These results are used in
`Lib.Theta.Height.Division`, `Lib.Abelian.Reduction.Good` and `New.Abelian.LangSilverman`.

Reference: Mumford, Degeneration of algebraic theta functions, manuscript, 1967, §1; for the
addition formula, Mumford, On the equations defining abelian varieties I, 1966, §3; Serre, Tate,
Good reduction of abelian varieties, 1968.
-/

open Matrix Real ProfiniteInt NumberField Module

namespace SiegelSpace

variable {ι Γ : Type} [Fintype ι] [DecidableEq ι] [LinearOrderedCommGroupWithZero Γ]
  {τ τ' : SiegelSpace ι} {v : Valuation ℂ Γ}

local notation "O" => Valuation.valuationSubring v
local notation "θ" => unitaryThetaVector τ 4
local notation "‖" y "‖ᵥ" => maxValue v (unitaryThetaVector τ 4 y)

variable (τ v) in
/-- The torus has good reduction at the valuation `v`, as shown by its theta nulls of level four:
the residue characteristic is not two, and in no class of characteristics modulo two do all the
nulls reduce to zero in projective space. For an elliptic curve this says that the point of the
modular curve does not reduce to a cusp. -/
structure HasGoodThetaReduction : Prop where
  /-- The residue characteristic is not two. -/
  apply_two : v 2 = 1
  /-- Every class modulo two of characteristics of level four contains one whose theta null is of
  largest value among all the nulls. -/
  exists_parity_eq : ∀ s, ∃ c, c.parity = s ∧ v (τ.thetaNull 4 c) = maxValue v (τ.thetaNull 4)

variable (v) in
/-- The root of unity `exp (π i / 16)` is a unit at every valuation. -/
theorem valuation_thetaRootOfUnity : v (thetaRootOfUnity 4) = 1 :=
  map_eq_one_of_pow_eq_one v (NeZero.ne _) isPrimitiveRoot_thetaRootOfUnity.pow_eq_one

variable (τ) in
/-- **Riemann's relation** as an inequality, at a valuation where `2` is a unit. If the classes
modulo two of four characteristics have sum zero, the product of their theta functions at `s ± w`
and `z ± u` has value at most `‖s + z‖ᵥ ‖s - z‖ᵥ ‖w + u‖ᵥ ‖w - u‖ᵥ`. -/
theorem prod_valuation_le_prod_maxValue (two : v 2 = 1) (c : Fin 4 → ThetaChar ι 4)
    (hc : ∑ j, (c j).parity = 0) (s w z u : ι ⊕ ι → ℝ) :
    ∏ j, v (θ (![s + w, s - w, z + u, z - u] j) (c j)) ≤
      ∏ j, ‖![s + z, s - z, w + u, w - u] j‖ᵥ := by
  obtain ⟨k, e, relation⟩ := exists_prod_unitaryThetaVector_eq_sum (by decide) hc
  have term (η) : v (thetaRootOfUnity 4 ^ k η *
      ∏ j, θ (![s + z, s - z, w + u, w - u] j) (e η j)) ≤
        ∏ j, ‖![s + z, s - z, w + u, w - u] j‖ᵥ := by
    simpa [valuation_thetaRootOfUnity] using Finset.prod_le_prod fun j _ => le_maxValue v (θ _) _
  simpa [← relation, two] using v.map_sum_le (s := .univ) fun η _ => term η

namespace HasGoodThetaReduction

variable (good : τ.HasGoodThetaReduction v)
include good

/-- If `τ` has good reduction at `v`, and the theta nulls of level four of `τ` and `τ'` reduce to
the same point of projective space, then `τ'` has good reduction at `v`. -/
theorem of_sameReduction (same : v.SameReduction (τ.thetaNull 4) (τ'.thetaNull 4)) :
    τ'.HasGoodThetaReduction v :=
  ⟨good.apply_two, fun s => (good.exists_parity_eq s).imp fun _ => .imp_right same.eq_maxValue⟩

/-- **The parallelogram law** at a place of good reduction. For the largest value `‖x‖ᵥ` of a
coordinate of `θ(x)`, the logarithm of `‖x‖ᵥ / ‖0‖ᵥ` satisfies the parallelogram law exactly. -/
theorem maxValue_parallelogram (x y : ι ⊕ ι → ℝ) :
    ‖x + y‖ᵥ * ‖x - y‖ᵥ * ‖0‖ᵥ ^ 2 = ‖x‖ᵥ ^ 2 * ‖y‖ᵥ ^ 2 := by
  -- Riemann's relation exchanges the points `(x + y, x - y, 0, 0)` and `(x, x, y, y)`. On either
  -- side one can take a largest coordinate at each point, with classes of sum zero.
  choose c largest using fun p => exists_eq_maxValue v (θ p)
  choose n parity null using good.exists_parity_eq
  apply le_antisymm
  · -- Take the largest coordinates at `x ± y`, and the largest nulls in their classes.
    simpa [Fin.prod_univ_four, largest, null, sq, mul_assoc] using
      τ.prod_valuation_le_prod_maxValue good.apply_two
        ![c (x + y), c (x - y), n (c (x + y)).parity, n (c (x - y)).parity]
        (by simp [Fin.sum_univ_four, parity, add_assoc, add_left_comm, ZModModule.add_self]) x y 0 0
  · -- Take the largest coordinates at `x` and `y`, each twice.
    simpa [Fin.prod_univ_four, largest, sq, mul_assoc] using
      τ.prod_valuation_le_prod_maxValue good.apply_two ![c x, c x, c y, c y]
        (by simp [Fin.sum_univ_four, ZModModule.add_self]) x 0 y 0

/-- **The addition formula**, at a place of good reduction. For every theta null `θ_r(0)` the
product `θ_r(0)² θ_c(x + y) θ_d(x - y)` is a form of bidegree `(2, 2)` in `θ(x)` and `θ(y)` with
coefficients in the valuation ring. -/
theorem exists_integral_addition (r c d : ThetaChar ι 4) :
    ∃ (ε : ThetaChar ι 2 → O) (e : ThetaChar ι 2 → Fin 4 → ThetaChar ι 4), ∀ x y,
      τ.thetaNull 4 r ^ 2 * θ (x + y) c * θ (x - y) d =
        ∑ η, ε η * ∏ j, θ (![x, x, y, y] j) (e η j) := by
  -- Complete `c`, `d` and `r` by a largest null `a`, so that the classes modulo two have sum zero.
  -- Riemann's relation for these four has roots of unity for coefficients.
  obtain ⟨a, parity, largest⟩ := good.exists_parity_eq (-(c.parity + d.parity + r.parity))
  obtain ⟨k, e, relation⟩ := exists_prod_unitaryThetaVector_eq_sum (by decide)
    (c := ![c, d, r, a]) (by simp [Fin.sum_univ_four, parity, -neg_add_rev])
  let D := 2 ^ Fintype.card ι * τ.thetaNull 4 a
  have riemann (x y) : D * τ.thetaNull 4 r * θ (x + y) c * θ (x - y) d =
      ∑ η, thetaRootOfUnity 4 ^ k η * ∏ j, θ (![x, x, y, y] j) (e η j) := by
    simpa [D, Fin.prod_univ_four, mul_comm, mul_left_comm, mul_assoc] using relation τ x y 0 0
  -- No null is larger than `θ_a(0)`, so `θ_r(0)` is an integral multiple `ρ D`.
  have size : v (τ.thetaNull 4 r) ≤ v D := by simp [D, good.apply_two, largest, le_maxValue]
  obtain ⟨ρ, factor⟩ : ∃ ρ : O, ρ * D = τ.thetaNull 4 r :=
    (ValuationSubring.valuation_le_iff ..).1 ((v.isEquiv_valuation_valuationSubring ..).1 size)
  let ζ : O := ⟨_, (valuation_thetaRootOfUnity v).le⟩
  refine ⟨(ρ * ζ ^ k ·), e, fun x y => ?_⟩
  calc τ.thetaNull 4 r ^ 2 * θ (x + y) c * θ (x - y) d
    _ = ρ * (D * τ.thetaNull 4 r * θ (x + y) c * θ (x - y) d) := by
      simp only [sq, ← mul_assoc, factor]
    _ = _ := by simp [riemann, Finset.mul_sum, ζ, mul_assoc (ρ : ℂ)]

/-- At a place of good reduction subtraction is defined over the valuation ring `O`. Let `A` be a
local `O`-algebra of functions of `T`. If each of the vectors `θ(x T)` and `θ(y T)` can be scaled so
that its coordinates lie in `A` and one of them is a unit (`IsDefinedOver`), then so can
`θ(x T - y T)`. -/
theorem isDefinedOver_sub {I : Type} [Nonempty I] {A : Subalgebra O (I → O)} [IsLocalRing A]
    {x y : I → ι ⊕ ι → ℝ} (hx : v.IsDefinedOver A fun T ↦ ⟦θ (x T)⟧)
    (hy : v.IsDefinedOver A fun T ↦ ⟦θ (y T)⟧) :
    v.IsDefinedOver A fun T ↦ ⟦θ (x T - y T)⟧ := by
  -- Put the scaled vectors `s = a θ(x)` and `t = b θ(y)` into the addition formula, for a
  -- coordinate `c` of the sum that is largest at some index `o`.
  obtain ⟨o⟩ := ‹Nonempty I›
  rw [Valuation.isDefinedOver_iff o] at *
  obtain ⟨s, a, hs, size_x : v (a o) * ‖x o‖ᵥ = 1⟩ := hx
  obtain ⟨t, b, ht, size_y : v (b o) * ‖y o‖ᵥ = 1⟩ := hy
  obtain ⟨c, largest⟩ := exists_eq_maxValue v (θ (x o + y o))
  obtain ⟨r, null⟩ := exists_eq_maxValue v (τ.thetaNull 4)
  choose ε e formula using good.exists_integral_addition r c
  set ν := τ.thetaNull 4 r ^ 2
  let u (d) : A := ∑ η, ε d η • ∏ j, ![s, s, t, t] j (e d η j)
  refine ⟨u, fun T => (a T * b T) ^ 2 * (ν * θ (x T + y T) c), fun T d => ?_, ?_⟩
  · -- These forms of bidegree `(2, 2)` are multiples of the coordinates of `x - y`.
    calc ((u d).1 T : ℂ)
      _ = (a T * b T) ^ 2 * ∑ η, ε d η * ∏ j, θ (![x T, x T, y T, y T] j) (e d η j) := by
        simp [u, hs, ht, Finset.mul_sum, Fin.prod_univ_four, sq, mul_comm, mul_left_comm,
          mul_assoc]
      _ = (a T * b T) ^ 2 * (ν * θ (x T + y T) c * θ (x T - y T) d) := by rw [formula]
      _ = _ := (mul_assoc ..).symm
  -- The largest of them has value one at `o`, by the parallelogram law.
  calc _ = v (a o * b o) ^ 2 * (‖x o + y o‖ᵥ * ‖x o - y o‖ᵥ * ‖0‖ᵥ ^ 2) := by
        simp [ν, null, largest, mul_comm, mul_left_comm, mul_assoc]
    _ = (v (a o) * ‖x o‖ᵥ) ^ 2 * (v (b o) * ‖y o‖ᵥ) ^ 2 := by
        simp only [good.maxValue_parallelogram, map_mul, mul_pow, mul_mul_mul_comm]
    _ = 1 := by simp [size_x, size_y]

/-- **Reduction is injective on torsion prime to the residue characteristic.** At a place of good
reduction, two points `x` and `x'` of the torus that have the same reduction, and whose
difference is killed modulo the lattice by an `n` with `v n = 1`, are equal modulo the lattice. -/
theorem sub_mem_intVectors_of_sameReduction {n : ℕ} (unit : v n = 1) {x x' : ι ⊕ ι → ℝ}
    (same : v.SameReduction (τ.thetaBasis 4 x) (τ.thetaBasis 4 x'))
    (torsion : n • (x' - x) ∈ intVectors _) : x' - x ∈ intVectors _ := by
  -- Two points have proportional coordinates if and only if they differ by a period (Lefschetz).
  let U (y) : MulAction.orbitRel.Quotient ℂˣ _ := ⟦τ.thetaBasis 4 y⟧
  have lefschetz {y y'} : U y' = U y ↔ y' - y ∈ intVectors _ :=
    Units.mk_eq_mk_iff.trans (proportional_thetaBasis_iff dvd_rfl)
  refine lefschetz.1 <| same.eq_of_torsion rfl rfl (fun hx hy ↦ ?_) unit <|
    lefschetz.2 (by rwa [add_sub_cancel_left])
  -- The coordinates of `y` are `θ(4 y)`, so subtraction is defined over the valuation ring.
  simpa only [← smul_sub] using! good.isDefinedOver_sub hx hy

end HasGoodThetaReduction

/-! ### Places of `ℂ` over a prime -/

/-- Let the theta nulls of level four have their ratios in a number field `k`, and let `h` be their
height. Then `τ` has good reduction (`HasGoodThetaReduction`) outside a set of places of
mass at most `4 + (16 ^ card ι)² [k : ℚ] h`. Here `(16 ^ card ι)²` is the number of ratios of
theta nulls, and the term `4` accounts for the prime `2`. -/
theorem outsideFewPlaces_hasGoodThetaReduction_of_hasRatiosIn {k : IntermediateField ℚ ℂ}
    [NumberField k] (mem : HasRatiosIn k (τ.thetaNull 4)) :
    OutsideFewPlaces
      (2 * 2 + (16 ^ Fintype.card ι) ^ 2 * (finrank ℚ k * absLogHeight (τ.thetaNull 4)))
      fun w => τ.HasGoodThetaReduction w.v.valuation := by
  -- Outside the mass `2 * 2` the prime is odd; outside the other term the ratios are integral.
  have odd : OutsideFewPlaces (2 * 2) (2 < ·.l) := mod_cast OutsideFewPlaces.natCast_lt 2
  have integral := mem.outsideFewPlaces_apply_le_one
  have card : Fintype.card (ThetaChar ι 4) = 16 ^ Fintype.card ι := by simp [pow_add, ← mul_pow]
  rw [card, Nat.cast_pow, Nat.cast_ofNat] at integral
  refine (odd.and integral).mono fun w ⟨odd, integral⟩ => ⟨?two, fun s => ?nulls⟩
  case two => exact NNReal.eq (w.v.isPadic_abs.apply_two_eq_one_of_ne_two odd.ne')
  case nulls =>
    -- All nonzero nulls have the same absolute value, and each class modulo `2` contains one.
    obtain ⟨c, parity, ne_zero⟩ := τ.exists_parity_eq_thetaNull_ne_zero s
    exact ⟨c, parity, (Valuation.eq_maxValue_iff ne_zero).2 fun a => integral (a, c)⟩

variable {p : ℕ} [Fact p.Prime] {w : PadicPlace p}

variable (τ w) in
/-- The largest value of the coordinates of `θ(x)` is the exponential of the naive local height. -/
theorem coe_maxValue_eq_exp_logMaxTheta (x : ι ⊕ ι → ℝ) :
    maxValue w.valuation (θ x) = exp (τ.logMaxTheta w.abs 4 x) := by
  simp [τ.exp_logMaxTheta w.abs (by decide : Even 4), maxValue, Finset.sup_univ_eq_ciSup]

/-- At an odd prime of bad reduction the local height difference of level two is positive at some
`4`-torsion point `l / 4`. -/
theorem exists_localHeightDiff_pos (odd : p ≠ 2) (bad : ¬ τ.HasGoodThetaReduction w.valuation) :
    ∃ l : ι ⊕ ι → ℤ, 0 < τ.localHeightDiff w.abs 2 (l · / (4 : ℕ)) := by
  -- Otherwise every class modulo two would contain a largest null.
  contrapose! bad with nonpos
  refine ⟨NNReal.eq (w.isPadic_abs.apply_two_eq_one_of_ne_two odd), fun s => ?_⟩
  obtain ⟨c, parity, large⟩ := τ.exists_parity_eq_and_le w.abs even_two dvd_rfl nonpos s
  -- The null `c` is at least the exponential of the naive height of the origin, the largest null.
  refine ⟨c, parity, (le_maxValue ..).antisymm (NNReal.coe_le_coe.1 ?_)⟩
  exact large.trans_eq' (by simpa using (τ.coe_maxValue_eq_exp_logMaxTheta w 0).symm)

/-- **At a place of good reduction the naive local height is the canonical one plus a constant.**
The projective coordinates of `x` are `θ(4 x)`. Their largest absolute value is that for `θ(0)`
times the exponential of `16` times the canonical local height of `x`. -/
theorem HasGoodThetaReduction.coe_maxValue_thetaBasis
    (good : τ.HasGoodThetaReduction w.valuation) (x) : maxValue w.valuation (τ.thetaBasis 4 x) =
      exp (τ.logMaxTheta w.abs 4 0 + (4 ^ 2 : ℕ) * τ.canonicalLocalHeight w.abs x) := by
  -- For the naive local height `L`, the difference `q = L - L 0` satisfies the parallelogram law.
  -- So it is a quadratic form at bounded distance from `L`, the canonical local height.
  let L := τ.logMaxTheta w.abs 4
  have law (a b) : L (a + b) + L (a - b) + 2 * L 0 = 2 * L a + 2 * L b := by
    simpa [coe_maxValue_eq_exp_logMaxTheta, sq, two_mul, ← exp_add, -unitaryThetaVector_zero] using
      congrArg NNReal.toReal (good.maxValue_parallelogram a b)
  let q := QuadraticMap.ofParallelogram (L · - L 0) fun a b => by linear_combination law a b
  have value (y) : L y = L 0 + q y := (add_sub_cancel ..).symm
  have canonical : τ.canonicalLocalHeight w.abs = q :=
    τ.canonicalLocalHeight_eq_of_abs_sub_le _ (by decide) fun y =>
      (congrArg abs (sub_eq_of_eq_add (value y))).le
  rw [thetaBasis, coe_maxValue_eq_exp_logMaxTheta, canonical, Nat.cast_pow, ← q.map_nsmul_eq,
    ← value]

/-! ### Inertia

An automorphism `g` of `ℂ` that carries `τ` to `τ'` acts on torsion points by a matrix `u` over `Ẑ`,
called a *marking* (`IsMarking`). -/

variable {x x' : ι ⊕ ι → ℝ} {n : ℕ} {g : ℂ ≃+* ℂ} {u : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt}
  (inertial : g ∈ w.inertia) (congr : u.map (reduce 32) = 1)
include inertial congr

/-- Inertia does not change the reduction of a point. Let the inertia element `g` at `w` carry the
point `x` of `τ` to the point `x'` of `τ'`, and let it act on torsion by a matrix `u ≡ 1` modulo
`32`. Then the projective coordinates of `x` and `x'` reduce to the same point over the residue
field. The congruence ensures that `g` does not permute the coordinates. -/
theorem IsConjugatePoint.sameReduction (conj : IsConjugatePoint g τ τ' u x x')
    (hu : IsMarking g τ τ' u) :
    w.valuation.SameReduction (τ.thetaBasis 4 x) (τ'.thetaBasis 4 x') := by
  -- Inertia takes the coordinates of `x` to a multiple of those of `x'`.
  exact w.valuation.sameReduction_of_inertial g.toRingHom (by simpa using! inertial.abs_sub_lt)
    (τ.thetaBasis_four_ne_zero x) ((hu.isConjugatePoint_iff_proportional dvd_rfl congr).1 conj)

variable (good : τ'.HasGoodThetaReduction w.valuation) [NeZero n] (not_dvd : ¬ p ∣ n)
include good not_dvd

/-- The reduction determines how inertia acts on torsion prime to `p`. Let the inertia element `g`
at a `p`-adic place of good reduction of `τ'` carry the torsion points of `τ` to those of `τ'` by
the matrix `u` (`IsMarking`), with `u ≡ 1` modulo `32` as in `IsConjugatePoint.sameReduction`. If
`n` is prime to `p` and the points `a / n` of `τ` and `b / n` of `τ'` have the same reduction, then
`u a ≡ b` modulo `n`. -/
theorem IsMarking.mulVecModEq_of_sameReduction (hu : IsMarking g τ τ' u) {a b : ι ⊕ ι → ℤ}
    (same : w.valuation.SameReduction (τ.thetaBasis 4 (a · / n)) (τ'.thetaBasis 4 (b · / n))) :
    MulVecModEq n u a b := by
  -- Both `b / n` and the conjugate `a' / n` have the same reduction as `a / n`.
  obtain ⟨a', ha'⟩ := exists_mulVecModEq n u a
  have alike : w.valuation.SameReduction
      (τ'.thetaBasis 4 (b · / n)) (τ'.thetaBasis 4 (a' · / n)) :=
    same.trans_left ((hu.isConjugatePoint_div ha').sameReduction inertial congr hu)
  -- They differ by `n`-torsion, on which reduction is injective.
  have torsion : n • ((a' · / n : _ → ℝ) - (b · / n : _ → ℝ)) ∈ intVectors _ :=
    ⟨a' - b, funext (by simp [mul_sub, mul_div_cancel₀, NeZero.ne n])⟩
  rw [MulVecModEq, ha', eq_comm, ← div_sub_div_mem_intVectors_iff]
  exact good.sub_mem_intVectors_of_sameReduction
    (NNReal.eq (w.isPadic_abs.apply_natCast_eq_one_iff.2 not_dvd)) alike torsion

/-- **Néron–Ogg–Shafarevich**, the easy direction. Let `τ'` have good reduction at a place above
`p`, and let an inertia element there act on its torsion by a marking `u ≡ 1` modulo `32`. Then it
fixes every torsion point `a / n` with `n` prime to `p`. -/
theorem IsMarking.isConjugatePoint_self_of_inertia (hu : IsMarking g τ' τ' u) (a : ι ⊕ ι → ℤ) :
    IsConjugatePoint g τ' τ' u (a · / n) (a · / n) :=
  hu.isConjugatePoint_div <| hu.mulVecModEq_of_sameReduction inertial congr good not_dvd
    (Valuation.sameReduction_refl (τ'.thetaBasis_four_ne_zero _))

end SiegelSpace
