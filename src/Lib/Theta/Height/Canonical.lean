import Lib.Theta.Marking.FieldOfModuli
import Lib.Theta.Height.GoodReduction

/-!
# The Néron–Tate height of a principally polarised torus

This file defines bounds for the canonical height of a point of a complex torus, with no field of
definition chosen. Let `τ` be a point of Siegel space of genus `g` and `x` a point of its torus, in
real coordinates. A place is an absolute value of `ℂ` that extends the real or a `p`-adic one of
`ℚ`. A function of the place has degree at most `t` (`arithmeticPlaces.DegreeLE`) if, for each
`b > t`, it is bounded by some `log |c|` at the finite places and by `log |c| + b` at the infinite
ones. The canonical height of `x` is at most `t` (`CanonicalHeightLE`) if its canonical local
height, at each place a quadratic form in `x`, has degree at most `t`.

The canonical local height is additive on products, changes by `log |a|` under an automorphism of
`ℂ` that multiplies the theta values by `a`, and satisfies Pythagoras' inequality for homomorphisms
`φ` such that `φ† φ` is a projection of some level. Each law is read off the theta functions and
passes to the canonical local height by Tate's limit, and from there to heights
(`CanonicalHeightLE.pair` and, for algebraic moduli, `CanonicalHeightLE.mulVec`). If `τ` has
algebraic moduli and the theta functions of an even level have algebraic ratios at `x`, the
canonical height differs from the naive height, the Weil height of these ratios, by at most
`heightDiffBound`, which is linear in the height of the theta nulls
(`degree_bounds_canonicalLocalHeight`). The file is used in `Lib.Theta.SmallHeight`, `Lib.Abelian`
and `New.Abelian.LangSilverman`.

Reference: David and Philippon, *Minorations des hauteurs normalisées des sous-variétés de variétés
abéliennes II*, 2002, Prop. 3.9; Zarhin and Manin, *Height on families of abelian varieties*, 1972;
Néron, 1965; Tate; Bombieri, Gubler, *Heights in Diophantine Geometry*, 2006.
-/

open Matrix ProfiniteInt NumberField Real AbsoluteValue Heisenberg Filter Topology

namespace SiegelSpace

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {τ : SiegelSpace ι} {τ₁ : SiegelSpace ι'} {x y : ι ⊕ ι → ℝ} {x₁ : ι' ⊕ ι' → ℝ}
  {w : AbsoluteValue ℂ ℝ} {s t : ℝ}

/-! ### Local heights on products -/

/-- On a product of two tori the naive local height of an even level of a pair of points is the sum
of those of the two points. -/
theorem logMaxTheta_pair {M : ℕ} [NeZero M] (even : Even M) :
    (τ.prod τ₁).logMaxTheta w M (pair x x₁) = τ.logMaxTheta w M x + τ₁.logMaxTheta w M x₁ := by
  -- The largest of the products is the product of the largest factors.
  have onto : Function.Surjective fun c : ThetaChar ι M × ThetaChar ι' M => pair c.1 c.2 :=
    fun z => by simpa [eq_comm] using exists_eq_pair z
  apply exp_injective
  simp only [exp_add, exp_logMaxTheta _ w even, ← onto.iSup_comp, unitaryThetaVector_pair]
  exact iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg ..

/-- On a product of two tori the canonical local height of a pair of points is the sum of those of
the two points. -/
theorem canonicalLocalHeight_pair : (τ.prod τ₁).canonicalLocalHeight w (pair x x₁) =
    τ.canonicalLocalHeight w x + τ₁.canonicalLocalHeight w x₁ :=
  tendsto_nhds_unique (tendsto_logMaxTheta_div_sq _ w _ even_two) <| by
    simpa only [smul_pair, logMaxTheta_pair even_two, add_div] using
      (τ.tendsto_logMaxTheta_div_sq w x even_two).add (τ₁.tendsto_logMaxTheta_div_sq w x₁ even_two)

/-! ### Local heights of conjugate points -/

section Marking

variable {τ' : SiegelSpace ι} {g : ℂ ≃+* ℂ} {u : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt}
  (hu : IsMarking g τ τ' u) {x' : ι ⊕ ι → ℝ} {M : ℕ} [NeZero M]
include hu

/-- **Naive local heights of conjugate points.** The naive local height of an even level `M` is the
logarithm of the largest unitary theta value with characteristic `c / M` (`logMaxTheta`). Let `u` be
a marking of the automorphism `g` of `ℂ`, the matrix by which `g` acts on torsion points. Suppose
that `g` carries the values at `x` of the theta functions of type `M² E` to `a ≠ 0` times the values
of their conjugates at `x'`. Then the height of `M x` at the absolute value `w ∘ g` is
`log w(a) + log w(κ)` plus that of `M x'` at `w`. The number `κ`, by which `g` scales the theta
basis, does not depend on the points. -/
theorem IsMarking.exists_logMaxTheta_eq (even : Even M) : ∃ κ, ∀ ⦃a x x'⦄, a ≠ 0 →
    (∀ f ∈ τ.thetaSpace (M ^ 2), ∀ f' ∈ τ'.thetaSpace (M ^ 2),
      IsConjugateFunction g u f f' → g (f x) = a * f' x') → ∀ w : AbsoluteValue ℂ ℝ,
      τ.logMaxTheta (w.comp g.toRingHom.injective) M (M • x) =
        log (w a) + log (w κ) + τ'.logMaxTheta w M (M • x') := by
  -- The marking permutes the theta basis, up to `κ` and roots of unity.
  have basis {τ : SiegelSpace ι} := τ.thetaBasis_mem_thetaFunctions even
  obtain ⟨κ, κ_ne, n, p, onto, conj⟩ := hu.exists_isConjugateFunction_thetaBasis even
  refine ⟨κ, fun a x x' ne values w => ?_⟩
  have size (c) : w (g (τ.thetaBasis M x c)) = w a * w κ * w (τ'.thetaBasis M x' (p c)) := by
    rw [values _ (basis c) _ (Submodule.smul_mem _ _ (basis _)) (conj c)]
    simp [apply_thetaRootOfUnity, mul_assoc]
  rw [← log_mul (w.ne_zero ne) (w.ne_zero κ_ne)]
  exact τ.logMaxTheta_eq_log_add _ even (mul_pos (w.pos ne) (w.pos κ_ne)) onto size

variable (w) in
/-- **Canonical local heights of conjugate points.** Let `u` be a marking of the automorphism `g` of
`ℂ` from `τ` to `τ'` (`IsMarking`), and let `M` be even. Suppose that `g` carries the values at each
multiple `t x` of the theta functions of type `M² E` to `a ^ t²` times the values of their
conjugates at `t x'`, where `a ≠ 0`. If `4 ∣ M`, conjugate points have such a factor
(`IsConjugatePoint.exists_map_nsmul_eq`). Then the canonical local height of `M x` at `w ∘ g` is
`log w(a)` plus that of `M x'` at `w`. -/
theorem IsMarking.canonicalLocalHeight_eq (even : Even M) {a : ℂ} (a_ne : a ≠ 0)
    (values : ∀ t : ℕ, ∀ f ∈ τ.thetaSpace (M ^ 2), ∀ f' ∈ τ'.thetaSpace (M ^ 2),
      IsConjugateFunction g u f f' → g (f (t • x)) = a ^ t ^ 2 * f' (t • x')) :
    τ.canonicalLocalHeight (w.comp g.toRingHom.injective) (M • x) =
      log (w a) + τ'.canonicalLocalHeight w (M • x') := by
  obtain ⟨κ, naive⟩ := hu.exists_logMaxTheta_eq even
  have largest (t : ℕ) : τ.logMaxTheta (w.comp g.toRingHom.injective) M (t • M • x) =
      t ^ 2 * log (w a) + log (w κ) + τ'.logMaxTheta w M (t • M • x') := by
    simpa [smul_comm t, -nsmul_eq_mul] using naive (pow_ne_zero _ a_ne) (values t) w
  -- The constant `κ` drops out in Tate's limit.
  refine tendsto_nhds_unique (τ.tendsto_logMaxTheta_div_sq _ _ even) ?_
  simpa only [largest, ← add_div] using
    (Height.tendsto_sq_mul_add_div_sq ..).add (τ'.tendsto_logMaxTheta_div_sq w _ even)

end Marking

/-! ### Bounds for the canonical height -/

variable (τ) in
/-- The bound `4 ^ (g + 1) (h + 1)` for the difference between the naive and the Néron–Tate height,
where `h` is the height of the theta nulls of level `4`. -/
noncomputable def heightDiffBound : ℝ :=
  4 ^ (Fintype.card ι + 1) * (absLogHeight (τ.thetaNull 4) + 1)

variable (τ x t) in
/-- The point `x` has canonical (Néron–Tate) height at most `t`: its canonical local height, as a
function of the place, has degree at most `t`. For example, torsion points have height at most `0`.
If `τ` has algebraic moduli, the condition forces `x` to be algebraic. -/
def CanonicalHeightLE : Prop := arithmeticPlaces.DegreeLE (τ.canonicalLocalHeight · x) t

/-- If `x` has canonical height at most `t` and `n` is an integer, then `n x` has canonical height
at most `n² t`. -/
theorem CanonicalHeightLE.zsmul (hx : τ.CanonicalHeightLE x t) (n : ℤ) :
    τ.CanonicalHeightLE (n • x) (n ^ 2 * t) :=
  (hx.const_mul (n ^ 2)).mono (fun _ => (QuadraticMap.map_zsmul_eq ..).le) le_rfl

/-- If `x` has canonical height at most `t`, then `n x` has canonical height at most `n² t`. -/
theorem CanonicalHeightLE.nsmul (hx : τ.CanonicalHeightLE x t) (n : ℕ) :
    τ.CanonicalHeightLE (n • x) (n ^ 2 * t) := mod_cast hx.zsmul n

/-- If `n > 0` and `n x` has canonical height at most `n² t`, then `x` has canonical height at most
`t`. -/
theorem CanonicalHeightLE.of_nsmul {n : ℕ} (ne : n ≠ 0)
    (hx : τ.CanonicalHeightLE (n • x) (n ^ 2 * t)) : τ.CanonicalHeightLE x t :=
  (hx.const_mul (n ^ 2)⁻¹).mono (by simp [QuadraticMap.map_nsmul_eq, ne, -nsmul_eq_mul])
    (by simp [ne])

/-- A torsion point has canonical height at most zero. -/
theorem IsTorsionPoint.canonicalHeightLE (torsion : IsTorsionPoint x) :
    τ.CanonicalHeightLE x 0 := by
  simpa [CanonicalHeightLE, torsion.canonicalLocalHeight_eq_zero] using degreeLE_log (1 : ℂ)

/-- Translation by a torsion point does not change the canonical height: the local heights change
by the logarithm of the absolute value of one number, the phase. -/
theorem CanonicalHeightLE.add_torsion (hx : τ.CanonicalHeightLE x t) (torsion : IsTorsionPoint y) :
    τ.CanonicalHeightLE (x + y) t :=
  ((degreeLE_log (symplecticPhase x y)).add hx).mono
    (fun w => (torsion.canonicalLocalHeight_add τ w x).le) (zero_add t).le

/-- On a product of two tori, the canonical height of a pair of points is at most the sum of bounds
for their heights. -/
theorem CanonicalHeightLE.pair (hx : τ.CanonicalHeightLE x s)
    (hx₁ : τ₁.CanonicalHeightLE x₁ t) : (τ.prod τ₁).CanonicalHeightLE (pair x x₁) (s + t) :=
  (hx.add hx₁).mono (fun _ => canonicalLocalHeight_pair.le) le_rfl

/-- If `x'` is the conjugate of `x` under an automorphism `g` of `ℂ`, along a marking `u` from `τ`
to `τ'`, then a bound for the canonical height of `x` is one for that of `x'`. -/
theorem IsConjugatePoint.canonicalHeightLE {g τ' u x'} (hx : IsConjugatePoint g τ τ' u x x')
    (hu : IsMarking g τ τ' u) (low : τ.CanonicalHeightLE x t) : τ'.CanonicalHeightLE x' t := by
  -- The local heights of `4 x` and `4 x'` differ by the logarithm of the size of one number `a`.
  obtain ⟨a, ne, values⟩ := hx.exists_map_nsmul_eq hu dvd_rfl
  exact .of_nsmul four_ne_zero <| (((low.nsmul 4).comp g).sub_log a).mono
    (fun w => le_sub_iff_add_le'.2 (hu.canonicalLocalHeight_eq w (by decide) ne values).ge) le_rfl

variable (τ x) in
/-- For the theta bound `B` and the canonical local height `q`, the function `-(B + q(x))` has
degree at most zero, since `exp (B + q(x))` bounds a theta value at `x` that is not zero. -/
theorem degreeLE_neg_logThetaBound_add :
    arithmeticPlaces.DegreeLE (fun w => -(τ.logThetaBound w + τ.canonicalLocalHeight w x)) 0 := by
  obtain ⟨c, ne⟩ := Function.ne_iff.1 (τ.unitaryThetaVector_ne_zero even_two x)
  refine (degreeLE_log (τ.unitaryThetaVector 2 x c)⁻¹).mono (fun w => ?_) le_rfl
  simpa [log_le_iff_le_exp (w.pos ne), -neg_add_rev] using τ.apply_unitaryThetaVector_le w x c

/-! ### Tori with algebraic nulls -/

section Algebraic

variable (hτ : τ.HasAlgebraicModuli)
include hτ

/-- If `τ` has algebraic moduli, the degree of the naive local height of level `M` at the origin is
the height of the theta nulls of level `M`. -/
theorem hasDegree_logMaxTheta_zero (M : ℕ) [NeZero M] :
    arithmeticPlaces.HasDegree (τ.logMaxTheta · M 0) (absLogHeight (τ.thetaNull M)) := by
  simpa [logMaxTheta] using hasDegree_log_iSup (hτ.hasRatiosIn M)

/-- **The naive and the canonical local height are close on average over the places.** At an even
level their difference lies between `B - E` and `B`, where the theta bound `B` and the error `E`
of level two (`localHeightError`) depend on the place but not on the point. If `τ` has algebraic
moduli, then `B` and `E` each have average at most `heightDiffBound = 4 ^ (g + 1) (h + 1)`, where
`h` is the height of the theta constants of level `4`. The average is meant as for the degree of an
Arakelov divisor (`arithmeticPlaces.DegreeLE`). -/
theorem degreeLE_heightDiffBound :
    arithmeticPlaces.DegreeLE τ.logThetaBound τ.heightDiffBound ∧
    arithmeticPlaces.DegreeLE (τ.localHeightError · 2) τ.heightDiffBound := by
  -- Both are bounded by the local height `L` of the nulls and the error `r` of Riemann's relation.
  set h := absLogHeight (τ.thetaNull 4)
  have h_nonneg : 0 ≤ h := absLogHeight_nonneg _
  let n : ℝ := 4 ^ Fintype.card ι
  have bound_eq : τ.heightDiffBound = 4 * n * (h + 1) := by rw [heightDiffBound, pow_succ']
  have one_le : 1 ≤ n := one_le_pow₀ (by norm_num)
  have nulls : arithmeticPlaces.DegreeLE (τ.logMaxTheta · 4 0) h :=
    (hasDegree_logMaxTheta_zero hτ 4).upper
  have riemann : arithmeticPlaces.DegreeLE (riemannRelationError ι) n :=
    degreeLE_riemannRelationError.trans_le (by grw [← log_pow, log_le_self (by positivity)])
  constructor
  · -- We have `B ≤ L + r / 2`.
    exact (nulls.add (riemann.div_const 2)).mono (τ.logThetaBound_le · (by decide)) (by nlinarith)
  · -- Take a product `P ≠ 0` of nulls, one from each of the `n` classes modulo two.
    choose d parity ne using τ.exists_parity_eq_thetaNull_ne_zero
    let P := ∏ s, τ.thetaNull 4 (d s)
    have P_ne : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => ne s
    have le (w) : τ.localHeightError w 2 ≤
        4 / 3 * (n * τ.logMaxTheta w 4 0 - log (w P) + 2 * riemannRelationError ι w) := by
      linarith [(log_le_iff_le_exp (w.pos P_ne)).2 (τ.apply_prod_thetaNull_le w dvd_rfl parity)]
    exact (((nulls.const_mul n).sub_log P).add (riemann.const_mul 2) |>.const_mul _).mono le
      (by nlinarith)

variable (x) in
/-- **Heights are not negative.** If `τ` has algebraic moduli, the canonical local height of any
point, algebraic or not, has degree at least zero. -/
theorem degreeGE_canonicalLocalHeight_zero :
    arithmeticPlaces.DegreeGE (τ.canonicalLocalHeight · x) 0 := by
  -- For the canonical local height `q`, the degree of `-n² q(x) = -q(n x)` is bounded uniformly in
  -- `n`.
  have multiple (n : ℕ) :
      arithmeticPlaces.DegreeLE (n ^ 2 * -τ.canonicalLocalHeight · x) τ.heightDiffBound := by
    simpa [QuadraticMap.map_nsmul_eq, -nsmul_eq_mul] using
      (τ.degreeLE_neg_logThetaBound_add (n • x)).add (degreeLE_heightDiffBound hτ).1
  rw [PlaceSystem.DegreeGE, neg_zero]
  refine .of_tendsto ((Filter.eventually_ne_atTop 0).mono fun n ne => ?_)
    (tendsto_const_div_pow τ.heightDiffBound 2 two_ne_zero)
  exact ((multiple n).div_const (n ^ 2)).mono (by simp [ne, -mul_neg]) le_rfl

/-- If `τ` has algebraic moduli, every bound for a canonical height is nonnegative. -/
theorem CanonicalHeightLE.nonneg (hx : τ.CanonicalHeightLE x t) : 0 ≤ t :=
  (degreeGE_canonicalLocalHeight_zero x hτ).le hx

/-- **The triangle inequality** for the square root of the canonical height: if `τ` has algebraic
moduli, a sum of `n` points of height at most `t` has height at most `n² t`. -/
theorem CanonicalHeightLE.sum {κ : Type} [Fintype κ] {z : κ → ι ⊕ ι → ℝ}
    (low : ∀ a, τ.CanonicalHeightLE (z a) t) :
    τ.CanonicalHeightLE (∑ a, z a) (Fintype.card κ ^ 2 * t) := by
  -- The polar form of two of the points has degree at most `2 t`, as their difference has a
  -- nonnegative height.
  let q := τ.canonicalLocalHeight
  have polar (w y y') : (q w).polarBilin y y' = q w y + q w y' - q w (y - y') := by
    simp [sub_eq_add_neg y, QuadraticMap.map_add (q w)]
  have pairing (a b) : arithmeticPlaces.DegreeLE (fun w => (q w).polarBilin (z a) (z b)) (2 * t) :=
    (((low a).add (low b)).add (degreeGE_canonicalLocalHeight_zero (z a - z b) hτ)).mono
      (fun w => (polar ..).le) (by linarith)
  -- The sum over all pairs is twice the value at the sum.
  have total :
      arithmeticPlaces.DegreeLE (fun w => 2 * q w (∑ a, z a)) (2 * (Fintype.card κ ^ 2 * t)) := by
    simpa [← QuadraticMap.sum_sum_polarBilin, sq, mul_assoc, mul_left_comm] using
      PlaceSystem.DegreeLE.sum (fun a => .sum (pairing a) .univ) .univ
  simpa using! total.const_mul 2⁻¹

variable {N : ℕ} [NeZero N] (even : Even N)
include even

/-- Let `τ` have algebraic moduli, and let the theta functions of an even level at `x` have
algebraic ratios, of Weil height `h`. Then the canonical local height of `x` has Arakelov degree at
least `h - D` and at most `h + D`, where `D = heightDiffBound` is linear in the height of the theta
nulls. So the Néron–Tate height and the naive height differ by at most `D`. -/
theorem degree_bounds_canonicalLocalHeight
    (ratios : HasRatiosIn (algebraicClosure ℚ ℂ) (τ.unitaryThetaVector N x)) :
    letI h := absLogHeight (τ.unitaryThetaVector N x)
    arithmeticPlaces.DegreeGE (τ.canonicalLocalHeight · x) (h - τ.heightDiffBound) ∧
      τ.CanonicalHeightLE x (h + τ.heightDiffBound) := by
  -- For the naive local height `L`, the difference `B + q - L` lies between zero and `E`.
  obtain ⟨bound, error⟩ := degreeLE_heightDiffBound hτ
  have naive : arithmeticPlaces.HasDegree (τ.logMaxTheta · N x) _ :=
    hasDegree_log_iSup ratios
  constructor
  · -- Below: `-q ≤ -L + B`.
    refine (naive.lower.add bound).mono (fun w => ?_) (by linarith)
    grind [localHeightDiff, τ.localHeightDiff_nonneg w x even]
  · -- Above: `q ≤ L + E - B`, and `-B` has degree at most zero.
    refine ((naive.upper.add error).add (τ.degreeLE_neg_logThetaBound_add 0)).mono
      (fun w => ?_) (by simp)
    grind [localHeightDiff, τ.localHeightDiff_le_localHeightError_two w x even]

/-- If `τ` has algebraic moduli and `x` has canonical height at most `t`, then the theta functions
of an even level at `x` have Weil height at most `heightDiffBound + t`. -/
theorem CanonicalHeightLE.absLogHeight_le (hx : τ.CanonicalHeightLE x t) :
    absLogHeight (τ.unitaryThetaVector N x) ≤ τ.heightDiffBound + t :=
  ((degreeLE_heightDiffBound hτ).1.add hx).absLogHeight_le
    (fun w _ => τ.apply_unitaryThetaVector_le w x)
    (τ.unitaryThetaVector_ne_zero even x)

end Algebraic

/-! ### Homomorphisms

A homomorphism `φ` is an integer matrix on the period lattices, and `φ†` is its adjoint for the
polarisations. If `φ† φ / n` is an orthogonal projection, `ψ = n - φ† φ` has
`n φ† φ + ψ† ψ = n²`. -/

section Homomorphism

/-- A theta function of type `M² E`, for even `M` and the polarisation `E`, is at most a constant
times `exp q(M y)` at `y`, where `q` is the canonical local height. -/
theorem exists_apply_le_exp_canonicalLocalHeight (w : AbsoluteValue ℂ ℝ) {M : ℕ} [NeZero M]
    (even : Even M) {f} (hf : f ∈ τ.thetaSpace (M ^ 2)) :
    ∃ A, ∀ y, w (f y) ≤ exp (A + τ.canonicalLocalHeight w (M • y)) := by
  obtain ⟨α, expand⟩ := exists_eq_sum_thetaBasis even hf
  refine ⟨log (∑ c, w (α c)) + τ.logThetaBound w, fun y ↦ ?_⟩
  grw [expand, dotProduct, w.sum_le, add_assoc, exp_add, ← le_exp_log, Finset.sum_mul]
  gcongr with c
  grw [map_mul, thetaBasis, apply_unitaryThetaVector_le]

variable {φ : Matrix (ι' ⊕ ι') (ι ⊕ ι) ℤ} {n : ℕ}
  (hφ : IsComplexTorusHom τ.complexStructure τ₁.complexStructure φ)
  (projection : τ.IsProjection (φ† * φ) n)
include hφ projection

/-- **Pythagoras' inequality at one place.** Let `φ† φ` be a projection of level `n`, with the
complement `ψ = n - φ† φ`. Then `n q(φ x) + q(ψ x) ≤ n² q(x)` for the canonical local heights `q` at
every absolute value. -/
theorem mul_canonicalLocalHeight_add_le (w : AbsoluteValue ℂ ℝ) :
    n * τ₁.canonicalLocalHeight w (φ.map (↑) *ᵥ x) +
      τ.canonicalLocalHeight w ((n • 1 - φ† * φ).map (↑) *ᵥ x) ≤
        n ^ 2 * τ.canonicalLocalHeight w x := by
  -- Products `f` of `n` theta functions at `φ y` and one at `ψ y` have the type `(2 n)² E`, so
  -- their size is at most a constant times `exp q(2 n y)`.
  have := NeZero.of_pos projection.pos
  set ψ := n • 1 - φ† * φ
  let f (c : _ × _) (y) :=
    τ₁.thetaBasis 2 (φ.map (↑) *ᵥ y) c.1 ^ n * τ.thetaBasis 2 (ψ.map (↑) *ᵥ y) c.2
  have pythagoras : n • (φ† * φ) + ψ† * ψ = (n ^ 2) • 1 := by
    rw [projection.compl.adjoint, projection.compl.mul_self, ← smul_add, add_sub_cancel, sq,
      mul_smul]
  have type : n • 2 ^ 2 • (φᵀ * -J ι' ℤ * φ) + 2 ^ 2 • (ψᵀ * -J ι ℤ * ψ) =
      (2 * n) ^ 2 • -J ι ℤ := by
    rw [transpose_mul_neg_J_mul, transpose_mul_neg_J_mul, smul_comm, ← smul_add, ← mul_smul_comm,
      ← mul_add, pythagoras, mul_smul_one, mul_pow, mul_smul]
  have mem (c) : f c ∈ τ.thetaSpace ((2 * n) ^ 2) := by
    rw [thetaSpace, ← type]
    let V := thetaFunctions τ.complexStructure
    exact SetLike.mul_mem_graded (A := V) (SetLike.pow_mem_graded (A := V) n
      (comp_mem_thetaFunctions_nsmul hφ (thetaBasis_mem_thetaFunctions even_two c.1)))
      (comp_mem_thetaFunctions_nsmul projection.compl.hom
        (thetaBasis_mem_thetaFunctions even_two c.2))
  choose A upper using fun c ↦ exists_apply_le_exp_canonicalLocalHeight w (even_two_mul n) (mem c)
  obtain ⟨A₀, A_le⟩ := Finite.exists_le A
  -- The largest product at `y` gives the inequality for the naive local heights at `z = 2 y`, up to
  -- a constant.
  have naive (z) : n * τ₁.logMaxTheta w 2 (φ.map (↑) *ᵥ z) + τ.logMaxTheta w 2 (ψ.map (↑) *ᵥ z) ≤
      n ^ 2 * τ.canonicalLocalHeight w z + A₀ := by
    obtain ⟨y, rfl⟩ : ∃ y, 2 • y = z := nsmul_surjective 2 z
    choose c₁ largest₁ using τ₁.exists_apply_unitaryThetaVector_eq_exp_logMaxTheta w even_two
    choose c largest using τ.exists_apply_unitaryThetaVector_eq_exp_logMaxTheta w even_two
    rw [← exp_le_exp]
    calc _ = w (f (c₁ _, c _) y) := by
          rw [exp_add, exp_nat_mul, ← largest₁, ← largest, ← map_pow, ← map_mul, mulVec_smul,
            mulVec_smul]
          rfl
      _ ≤ exp (A₀ + τ.canonicalLocalHeight w (n • 2 • y)) := by grw [upper, A_le, mul_nsmul]
      _ = _ := by rw [QuadraticMap.map_nsmul_eq, add_comm]
  -- Put `z = m x` and divide by `m²`. The constant drops out in Tate's limit.
  refine le_of_tendsto_of_tendsto' (((τ₁.tendsto_logMaxTheta_div_sq w _ even_two).const_mul _).add
    (τ.tendsto_logMaxTheta_div_sq w _ even_two)) (Height.tendsto_sq_mul_add_div_sq _ A₀) fun m ↦ ?_
  rw [← mul_div_assoc, ← add_div, ← mulVec_smul, ← mulVec_smul]
  grw [naive (m • x), QuadraticMap.map_nsmul_eq, mul_left_comm]

/-- **A homomorphism `φ` multiplies heights by at most `n`**, if `φ† φ` is a projection of level
`n`: if `τ` has algebraic moduli and `x` has canonical height at most `t`, then `φ x` has canonical
height at most `n t`. Examples are the maps to and from a factor, and a projection of level `m`,
with `n = m²`. -/
theorem CanonicalHeightLE.mulVec (hτ : τ.HasAlgebraicModuli) (hx : τ.CanonicalHeightLE x t) :
    τ₁.CanonicalHeightLE (φ.map (↑) *ᵥ x) (n * t) := by
  -- Divide by `n`. The height of the complementary point `y` is nonnegative.
  let y := (n • 1 - φ† * φ).map (↑) *ᵥ x
  have pos : (0 : ℝ) < n := mod_cast projection.pos
  have le (w) : τ₁.canonicalLocalHeight w (φ.map (↑) *ᵥ x) ≤
      (n ^ 2 * τ.canonicalLocalHeight w x + -τ.canonicalLocalHeight w y) / n :=
    (le_div_iff₀' pos).2 (by linarith [mul_canonicalLocalHeight_add_le (x := x) hφ projection w])
  have numerator := (hx.const_mul (n ^ 2)).add (degreeGE_canonicalLocalHeight_zero y hτ)
  exact (numerator.div_const n).mono le (by simp [field])

end Homomorphism

end SiegelSpace
