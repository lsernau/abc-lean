import Lib.Theta.Height.Canonical
import Lib.Theta.Torus.Graph
import New.Abelian.LangSilverman.Basic

/-!
# At a good place without peaks, inertia fixes the torus

This file has the second of the two local steps of `Inertia`. Let `g` be an inertia element at a
place over `p` that carries the principally polarised torus `τ` to `τ'`, both of good reduction, and
acts on torsion by a matrix `u ≡ 1` modulo `32`. Each point `a` is *congruent* to its conjugate
`g a`: they have the same reduction (`SameReduction`, written `≡ᵥ`). The pairs `(a, g a)` form a
group on `τ × τ'` (`conjugatePairs`). At a point `(x, x')` of `τ × τ'` with `x`, `x'` not congruent,
hence not conjugate, a minor of the coordinates has a peak of size `log p / n` over each group of
conjugate pairs defined over a field of ramification index at most `n`
(`hasPeakOverCoset_of_not_sameReduction`; see `Basic` for peaks).

Let `U` be an abelian subvariety of `τ × τ'` that projects onto `τ`, given by `q ξ = 0` in real
coordinates for a projection `q / N` with `N` prime to `p`, and on which there is no peak. Then its
points are congruent pairs. As reduction is injective on torsion prime to `p`, it contains the graph
of an isomorphism `τ ≃ τ'` that agrees with `g` on this torsion. So `g` fixes `τ` with its torsion
prime to `p` (`mem_levelStabilizer_of_sameReduction`).
-/

open Matrix ProfiniteInt NumberField Module AbsoluteValue

noncomputable section

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ τ' : SiegelSpace ι} {p : ℕ}
  {g : ℂ ≃+* ℂ} {u : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt}

variable [Fact p.Prime] {v : PadicPlace p}

/-- Two integer matrices that are congruent modulo every `n` prime to `p` are equal. -/
theorem _root_.Matrix.eq_of_forall_not_dvd_map_intCast_eq {κ : Type*} {A B : Matrix κ κ ℤ}
    (congruent : ∀ (n) [NeZero n], ¬ p ∣ n → A.map ((↑) : ℤ → ZMod n) = B.map (↑)) : A = B := by
  -- The numbers `p d + 1` are prime to `p`, so they all divide `B - A`.
  refine (sub_eq_zero.1 (eq_zero_of_forall_exists_eq_nsmul fun d => ?_)).symm
  have prime : p.Prime := Fact.out
  have coprime : ¬ p ∣ p * d + 1 := by simp [Nat.dvd_add_right, prime.ne_one]
  have lt : d < p * d + 1 := Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ prime.pos)
  exact ⟨p * d + 1, lt, map_zmod_eq_iff.1 (congruent _ coprime)⟩

/-- Inertia elements at a place over `p` have cyclotomic character `1` modulo every `n` prime to
`p`, since they fix the roots of unity of order `n`. -/
theorem _root_.PadicPlace.reduce_cyclotomic_eq_one (inertial : g ∈ v.inertia) {n} [NeZero n]
    (not_dvd : ¬ p ∣ n) : reduce n (cyclotomic g) = 1 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ n
  have fixes : g ζ = ζ := by simpa using inertial.apply_rootOfUnity not_dvd hζ.pow_eq_one
  exact (reduce_cyclotomic_eq_one_iff hζ).2 fixes

/-- **The conjugate pairs depend only on the coset.** Let `g` carry `τ` to `τ'` by a marking `≡ 1`
modulo `32`, and let the group `E` fix `τ` with its level-`32` structure. Then each `g ρ` with
`ρ ∈ E` has such a marking too, and the pairs `(a, g a)` over the points `a` that `E` fixes are
conjugate under `g ρ`. -/
theorem IsMarking.exists_isMarking_mul (hu : IsMarking g τ τ' u) (congr : u.map (reduce 32) = 1)
    {E : Subgroup (ℂ ≃+* ℂ)} (le : E ≤ τ.levelStabilizer 32) {ρ} (hρ : ρ ∈ E) :
    ∃ u', ∃ hu' : IsMarking (g * ρ) τ τ' u', u'.map (reduce 32) = 1 ∧
      hu.conjugatePairs (τ.fixedBy E) ≤ hu'.conjugatePairs ⊤ := by
  obtain ⟨u₀, hu₀ : IsMarking ρ τ τ u₀, congr₀ : u₀.map (reduce 32) = 1⟩ := le hρ
  refine ⟨u * u₀, hu₀.trans hu, by rw [Matrix.map_mul, congr, congr₀, mul_one], ?_⟩
  rintro _ ⟨a, fixed, a', conj, rfl⟩
  have fixes : IsConjugatePoint ρ τ τ u₀ a a := fixed ρ hρ u₀ hu₀ congr₀
  exact ⟨a, trivial, a', fixes.trans hu₀ hu conj, rfl⟩

local notation x " ≡ᵥ " x' =>
  Valuation.SameReduction (PadicPlace.valuation v) (thetaBasis τ 4 x) (thetaBasis τ' 4 x')

/-! ### An inertia element at a good place

The aim is to show that inertia fixes `τ` if a large subvariety of `τ × τ'` has no peak. From here
on, `g` lies in the inertia group of the place `v` over `p` and carries `τ` to `τ'`. It acts on
torsion by a matrix `u ≡ 1` modulo `32`, its *marking*, and `τ` has good reduction at `v`. -/

variable (hu : IsMarking g τ τ' u) (congr : u.map (reduce 32) = 1) (inertial : g ∈ v.inertia)
  (good : τ.HasGoodThetaReduction v.valuation)
include hu congr inertial good

/-- The conjugate of `τ` under an inertia element has good reduction too, since the origins of the
two tori are conjugate, hence congruent. -/
theorem IsMarking.hasGoodThetaReduction : τ'.HasGoodThetaReduction v.valuation :=
  good.of_sameReduction <| by
    simpa [thetaBasis] using isConjugatePoint_zero.sameReduction inertial congr hu

/-- **A pair of points that are not congruent is far from the conjugate pairs**; two points are
congruent if their theta coordinates have the same reduction. Let `g` be an inertia element at a
place `v` of good reduction, and `Γ ≤ τ × τ'` a group of pairs `(a, g a)` defined over a field `L`
of ramification index at most `n`. If `x` and `x'` are not congruent, there is a *peak* at
`(x, x')`: a theta function for `16` times the polarisation that, in the canonical norm at `v`, is
nonzero at `c + (x, x')` and at least `p ^ (1 / n)` times larger there than on `c + Γ`, for some
point `c`. It is one of the minors `Xᵢ X'ⱼ - Xⱼ X'ᵢ` that cut out the diagonal, and `c = 0`. -/
theorem IsMarking.hasPeakOverCoset_of_not_sameReduction {Γ : AddSubgroup _}
    (conj : Γ ≤ hu.conjugatePairs ⊤) {L : IntermediateField ℚ ℂ} {n} (ram : v.RamificationLE L n)
    (coord : ∀ z ∈ Γ, HasRatiosIn L ((τ.prod τ').thetaBasis 4 z)) {x x'} (far : ¬(x ≡ᵥ x')) :
    (τ.prod τ').HasPeakOverCoset v.abs (4 ^ 2) Γ (pair x x') (Real.log p / n) := by
  -- Let `λ` be the canonical local height and `m` the logarithm of the largest theta constant of
  -- the product. By good reduction the largest coordinate of `z` has size `B z = exp (m + 16 λ z)`.
  have good' : τ'.HasGoodThetaReduction v.valuation := hu.hasGoodThetaReduction congr inertial good
  set ε := Real.log p / n
  let P := τ.prod τ'
  let m := τ.logMaxTheta v.abs 4 0 + τ'.logMaxTheta v.abs 4 0
  let B (z) := Real.exp (m + (4 ^ 2 : ℕ) * P.canonicalLocalHeight v.abs z)
  have pos (z) : 0 < B z := Real.exp_pos _
  have size (y y') : B (pair y y') = maxValue v.valuation (τ.thetaBasis 4 y) *
      maxValue v.valuation (τ'.thetaBasis 4 y') := by
    rw [good.coe_maxValue_thetaBasis, good'.coe_maxValue_thetaBasis, ← Real.exp_add,
      add_add_add_comm, ← mul_add, ← canonicalLocalHeight_pair]
  -- Let `ρ c d` be the size of the minor `f c d` of the two coordinate vectors relative to `B`. A
  -- pair is congruent if and only if all `ρ c d` are below one. So some `ρ c d` is at least one at
  -- `(x, x')`.
  let f (c d) := (P.thetaBasis 4 · (pair c d)) - (P.thetaBasis 4 · (pair d c))
  let ρ (c d z) := v.abs (f c d z) / B z
  have same_iff {y y'} : (y ≡ᵥ y') ↔ ∀ c d, ρ c d (pair y y') < 1 := by
    simp_rw [Valuation.sameReduction_iff_minor_lt, ρ, div_lt_one (pos _), size, ← thetaBasis_pair]
    rfl
  obtain ⟨c, d, large⟩ : ∃ c d, 1 ≤ ρ c d (pair x x') := by simpa [same_iff] using far
  -- On `Γ` it is the size of the quotient `a` of `f c d` by a largest coordinate, a number of `L`.
  -- It is below one, as conjugates under inertia are congruent; so it is at most `p ^ (-1 / n)`.
  have small (z) (hz : z ∈ Γ) : ρ c d z ≤ Real.exp (-ε) := by
    have ratios : HasRatiosIn L (P.thetaBasis 4 z) := coord z hz
    obtain ⟨y, -, y', conjugate, rfl⟩ := conj hz
    have congruent : y ≡ᵥ y' := conjugate.sameReduction inertial congr hu
    obtain ⟨e, he⟩ := exists_eq_maxValue v.valuation (τ.thetaBasis 4 y)
    obtain ⟨e', he'⟩ := exists_eq_maxValue v.valuation (τ'.thetaBasis 4 y')
    let a := f c d (pair y y') / P.thetaBasis 4 (pair y y') (pair e e')
    have abs_eq : v.abs a = ρ c d (pair y y') := by
      rw [map_div₀, thetaBasis_pair, map_mul]
      simp only [ρ, size, ← he, ← he']
      rfl
    have mem : a ∈ L := by simpa [a, f, sub_div] using sub_mem (ratios ..) (ratios ..)
    have lt : v.abs a < 1 := abs_eq.trans_lt (same_iff.1 congruent c d)
    exact abs_eq.ge.trans (ram.abs_le_exp mem lt)
  -- The canonical norm of `f c d` is `exp m` times `ρ c d`. So it is at least `exp m` at `(x, x')`
  -- and at most `exp (m - ε)` on `Γ`.
  have norm (z) : P.canonicalNorm v.abs (4 ^ 2) (f c d) z = Real.exp m * ρ c d z := by
    simp [canonicalNorm, ρ, B, Real.exp_add, field]
  have basis := thetaBasis_mem_thetaFunctions (τ := P) (M := 4) (by decide)
  have peak : P.IsPeakSection v.abs (4 ^ 2) (f c d) (pair x x') Γ ε :=
    { mem := sub_mem (basis _) (basis _)
      ne_zero zero := by norm_num [ρ, zero] at large
      le z hz := by grw [norm, norm, small z hz, ← large, mul_one, mul_comm] }
  exact ⟨f c d, 0, by simpa using peak⟩

/-- **If a large subvariety of `τ × τ'` consists of congruent pairs, inertia fixes `τ` with its
torsion prime to `p`.** Let `g` be an inertia element at a place `v` of good reduction over `p`. Let
`q / N` be an orthogonal projection of `τ × τ'`, with `N` prime to `p`. Suppose that `x` and `x'`
have the same reduction whenever `q (x, x') = 0` in real coordinates (`same`). Suppose also that no
nonzero projection of `τ` with denominator at most `N²` kills all the points `x` over which `q`
kills a pair `(x, x')` modulo periods (`dense`); with `same`, this makes the kernel project onto
`τ`. Then `g` fixes `τ` with its level-`n` structure for every `n` prime to `p`. -/
theorem IsMarking.mem_levelStabilizer_of_sameReduction {N : ℕ} {q}
    (hq : (τ.prod τ').IsProjection q N) (not_dvd : ¬ p ∣ N)
    (dense : τ.IsDenseUpToLevel {x | ∃ x', pair x x' ∈ q.torusKer} (N * N))
    (same : ∀ x x', q.map (↑) *ᵥ pair x x' = 0 → x ≡ᵥ x') {n} [NeZero n] (coprime : ¬ p ∣ n) :
    g ∈ τ.levelStabilizer n := by
  have good' : τ'.HasGoodThetaReduction v.valuation := hu.hasGoodThetaReduction congr inertial good
  let InKernel {κ : Type} [Fintype κ] (X X' : Matrix (ι ⊕ ι) κ ℤ) : Prop :=
    ∀ y : κ → ℝ, q.map (↑) *ᵥ pair (X.map (↑) *ᵥ y) (X'.map (↑) *ᵥ y) = 0
  -- Let `n` be prime to `p`, and let the kernel contain all pairs `(X y, X' y)`. For `y = a / n`
  -- the two points are congruent, and reduction is injective on `n`-torsion. So `X' ≡ u X` modulo
  -- `n`.
  have product {n} [NeZero n] (not_dvd : ¬ p ∣ n) {κ} [Fintype κ] {X X' : Matrix _ κ ℤ}
      (kernel : InKernel X X') : u.map (reduce n) * X.map ((↑) : ℤ → ZMod n) = X'.map (↑) := by
    -- Compare the `l`-th columns, the images of the `l`-th basis vector `a`; take `y = a / n`.
    classical
    ext k l
    let a : κ → ℤ := Pi.single l 1
    have column : MulVecModEq n u (X *ᵥ a) (X' *ᵥ a) :=
      hu.mulVecModEq_of_sameReduction inertial congr good' not_dvd <| by
        simpa only [map_intCast_mulVec_div] using same _ _ (kernel (a · / n))
    simpa [a] using! congrFun column k
  -- Modulo `n` the matrix `u` is symplectic, as `g` fixes the roots of unity of order `n`.
  have symplectic {n} [NeZero n] (not_dvd : ¬ p ∣ n) :
      (u.map (reduce n))ᵀ * J ι _ * u.map (reduce n) = J ι _ := by
    rw [similitude_map (reduce n) hu.similitude, v.reduce_cyclotomic_eq_one inertial not_dvd,
      one_smul]
  -- Let the kernel contain the pairs `(A y, A' y)`. Then `A` and `A' ≡ u A` pull the symplectic
  -- form back to forms that are congruent modulo all `n` prime to `p`, and hence equal.
  have forms {κ} [Fintype κ] (A A' : Matrix _ κ ℤ) (kernel : InKernel A A') :
      A'ᵀ * J ι ℤ * A' = Aᵀ * J ι ℤ * A := by
    refine Matrix.eq_of_forall_not_dvd_map_intCast_eq (p := p) fun n _ coprime => ?_
    simp only [map_mul_intCast, transpose_map, map_intCast_J]
    rw [← product coprime kernel, pullback_mul, symplectic coprime]
  -- If the kernel contains the pairs `(N y, C y)`, then `C ≡ u N ≡ 0` modulo `N`.
  have := NeZero.mk hq.pos.ne'
  have divisible (C : Matrix _ (ι ⊕ ι) ℤ) (kernel : InKernel N C) : ∃ ψ, C = N • ψ := by
    have zero : (0 : Matrix _ _ ℤ).map ((↑) : ℤ → ZMod N) = C.map (↑) := by
      simpa [Matrix.map_natCast] using product not_dvd kernel
    simpa using map_zmod_eq_iff.1 zero
  -- So the kernel contains the graph of an isomorphism `γ`, and the pairs `(y, γ y)` give `γ ≡ u`.
  obtain ⟨γ, rfl, graph⟩ : ∃ γ : symplecticGroup ι ℤ, τ' = γ • τ ∧ InKernel 1 γ.1 := by
    simpa [InKernel] using hq.exists_graph dense (fun A A' _ _ => forms A A')
      (by simpa [InKernel, Matrix.map_natCast] using! divisible)
  have agree : u.map (reduce n) = (γ.1.map (↑)).map (reduce n) := by
    simpa [Function.comp_def] using product coprime graph
  -- The matrix `γ` is a marking of the identity, congruent to the marking `u` of `g`.
  simpa using hu.inv_mul_mem_levelStabilizer (τ.isMarking_one_smul γ) agree

end SiegelSpace
