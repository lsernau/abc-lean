import Lib.NumberField.Place.Degree
import Lib.Padic.Place.Basic
import Lib.Theta.Identities.Riemann
import Lib.Height.Canonical

/-!
# Canonical local heights from theta functions

This file constructs a canonical local height of a principally polarised complex torus from its
theta functions: Néron's local height without its pole along the theta divisor, read on the line
bundle trivialised over the universal cover. The torus has dimension `g` and period matrix `τ`,
points have real coordinates `x ∈ ℝ^{2g}` in which the periods are `ℤ^{2g}`, and `w` is any absolute
value on `ℂ`. For `c ∈ (ℤ/M)^{2g}` let `U_c(x)` be the theta function of characteristic `c / M`
(level `M`) times the Gaussian factor that makes its modulus periodic; the values `U_c(0)` are the
theta nulls. The naive local height is `L_M(x) = log max_c |U_c(x)|_w` (`logMaxTheta`).

The main result is that `L_2` is at bounded distance from a quadratic form
(`exists_quadraticMap_sub_logMaxTheta_mem`), the canonical local height `q`. Riemann's quartic
relation gives one half of the parallelogram law for `L_2`, and it bounds `L_2(2 x)` by `4 L_4(x)`.
As `L_4(x)` is, up to a phase, a value of `L_2` at a translate by a `4`-torsion point, `L_2` nearly
quadruples on doubling, and Tate's limit removes the errors. The difference of `q` and `L_M`
(`localHeightDiff`) and its supremum (`localHeightError`) are studied in
`Lib.Theta.Height.LocalDifference`.

Reference: Néron, Quasi-fonctions et hauteurs sur les variétés abéliennes, 1965; Lang, Fundamentals
of Diophantine Geometry, 1983; for duplication, David, Philippon, Minorations des hauteurs
normalisées … II, 2002.
-/

open Matrix Real

noncomputable section

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] (τ : SiegelSpace ι) (w : AbsoluteValue ℂ ℝ)
  {M : ℕ}

variable (M) in
/-- The naive local height `L_M(x)` at `w`: the logarithm of the largest absolute value of the
unitary theta functions `U_c` of level `M` at `x`. -/
def logMaxTheta (x : ι ⊕ ι → ℝ) : ℝ := Real.log (⨆ c, w (τ.unitaryThetaVector M x c))

variable (ι) in
/-- The error `r` of Riemann's relation: the logarithm of the factor lost at `w` when the relation,
which has `4 ^ g` terms and the denominator `2 ^ g`, is bounded by its largest term. It vanishes at
odd primes. -/
def riemannRelationError : ℝ := Fintype.card ι * (log 4 * w.arch - log (w 2))

/-- The theta bound `B`: the logarithm of the largest theta null of level two at `w`, plus half the
error of Riemann's relation. At even levels it bounds the naive minus the canonical local height
(`localHeightDiff_nonneg`). -/
def logThetaBound : ℝ := τ.logMaxTheta w 2 0 + riemannRelationError ι w / 2

/-- The phase `exp (π i E(x, y))` is multiplicative in multiples of `x` and of `y`. -/
theorem _root_.symplecticPhase_nsmul (m n : ℕ) (x y : ι ⊕ ι → ℝ) :
    symplecticPhase (m • x) (n • y) = symplecticPhase x y ^ (m * n) := by
  simp [symplecticPhase, ← Nat.cast_smul_eq_nsmul ℝ, ← Complex.exp_nat_mul, mul_assoc,
    mul_left_comm, -nsmul_eq_mul]

/-! ### The error of Riemann's relation -/

omit [DecidableEq ι] in
/-- The error of Riemann's relation is nonnegative at every absolute value. -/
theorem riemannRelationError_nonneg : 0 ≤ riemannRelationError ι w := by
  have two_le : w 2 ≤ 2 ^ w.arch := w.natCast_le_pow_arch 2
  refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 ?_)
  grw [log_le_log (w.pos two_ne_zero) two_le, log_pow, mul_comm, show (2 : ℝ) ≤ 4 by norm_num]

omit [DecidableEq ι] in
/-- The error of Riemann's relation vanishes at a place over an odd prime. -/
theorem riemannRelationError_eq_zero {p : ℕ} [Fact p.Prime] {w : PadicPlace p} (odd : p ≠ 2) :
    riemannRelationError ι w.abs = 0 := by
  simp [riemannRelationError, AbsoluteValue.arch, w.isPadic_abs.isNonarchimedean,
    w.isPadic_abs.apply_two_eq_one_of_ne_two odd]

open AbsoluteValue in
omit [DecidableEq ι] in
/-- The average over all places of the error of Riemann's relation is at most `g log 4`. -/
theorem degreeLE_riemannRelationError :
    arithmeticPlaces.DegreeLE (riemannRelationError ι) (Fintype.card ι * log 4) :=
  ((degreeLE_mul_arch _).sub_log 2).const_mul _

/-! ### The naive local height -/

variable [NeZero M]

/-- The root of unity `exp (2 π i / 2 M²)` has absolute value one at every `w`. -/
theorem apply_thetaRootOfUnity : w (thetaRootOfUnity M) = 1 :=
  map_eq_one_of_pow_eq_one w (NeZero.ne _) isPrimitiveRoot_thetaRootOfUnity.pow_eq_one

/-- Every theta function of level `M` satisfies `|U_c(x)|_w ≤ exp L_M(x)`. -/
theorem apply_unitaryThetaVector_le_exp_logMaxTheta (x : ι ⊕ ι → ℝ) (c : ThetaChar ι M) :
    w (τ.unitaryThetaVector M x c) ≤ exp (τ.logMaxTheta w M x) :=
  (Finite.le_ciSup_of_le c le_rfl).trans (le_exp_log _)

/-- **Translations move characteristics.** Let `t = l / M` be a torsion point. The theta function of
characteristic `c / M` at `x + t` and that of characteristic `c / M + t` at `x` have the same
absolute value, up to that of the phase `exp (π i E(x, t))`. -/
theorem apply_unitaryThetaVector_add (x : ι ⊕ ι → ℝ) (l : ι ⊕ ι → ℤ) (c : ThetaChar ι M) :
    w (τ.unitaryThetaVector M (x + (l · / M : _ → ℝ)) c) =
      w (symplecticPhase x (l · / M)) * w (τ.unitaryThetaVector M x (c + (↑) ∘ l)) := by
  obtain ⟨k, translate⟩ := exists_twistedTranslation_unitaryThetaVector_eq l c
  rw [apply_add_eq_symplecticPhase_mul (τ.unitaryThetaVector M · c), translate]
  simp [apply_thetaRootOfUnity]

section Even

variable (even : Even M)
include even

/-- The theta functions of an even level have no common zero, so the largest of their absolute
values is `exp L_M(x)`. -/
theorem exp_logMaxTheta (x : ι ⊕ ι → ℝ) :
    exp (τ.logMaxTheta w M x) = ⨆ c, w (τ.unitaryThetaVector M x c) :=
  exp_log (w.iSup_apply_pos (τ.unitaryThetaVector_ne_zero even x))

/-- At an even level `M` some theta function satisfies `|U_c(x)|_w = exp L_M(x)`. -/
theorem exists_apply_unitaryThetaVector_eq_exp_logMaxTheta (x : ι ⊕ ι → ℝ) :
    ∃ c, w (τ.unitaryThetaVector M x c) = exp (τ.logMaxTheta w M x) :=
  τ.exp_logMaxTheta w even x ▸ exists_eq_ciSup_of_finite

/-- The theta functions of level two are among those of an even level `M`, so `L_2 ≤ L_M`. -/
theorem logMaxTheta_two_le (x : ι ⊕ ι → ℝ) : τ.logMaxTheta w 2 x ≤ τ.logMaxTheta w M x := by
  obtain ⟨c, largest⟩ := τ.exists_apply_unitaryThetaVector_eq_exp_logMaxTheta w even_two x
  rw [← exp_le_exp, ← largest, ← τ.unitaryThetaVector_raiseLevel even.two_dvd]
  exact τ.apply_unitaryThetaVector_le_exp_logMaxTheta ..

/-- The theta bound `B` exceeds the logarithm of the largest null of an even level by at most half
the error of Riemann's relation. -/
theorem logThetaBound_le :
    τ.logThetaBound w ≤ τ.logMaxTheta w M 0 + riemannRelationError ι w / 2 := by
  grw [logThetaBound, τ.logMaxTheta_two_le w even]

/-- If the theta functions of an even level at `x` have `a` times the sizes of those of `τ'` at
`x'`, taken in another order `p`, the naive local heights differ by `log a`. -/
theorem logMaxTheta_eq_log_add {τ' : SiegelSpace ι} {w' x x' a} {p : ThetaChar ι M → ThetaChar ι M}
    (pos : 0 < a) (onto : p.Surjective) (size : ∀ c,
      w (τ.unitaryThetaVector M x c) = a * w' (τ'.unitaryThetaVector M x' (p c))) :
    τ.logMaxTheta w M x = log a + τ'.logMaxTheta w' M x' := by
  rw [← exp_eq_exp, exp_add, exp_log pos, exp_logMaxTheta _ _ even, exp_logMaxTheta _ _ even,
    mul_iSup_of_nonneg pos.le, iSup_congr size,
    onto.iSup_comp fun c => a * w' (τ'.unitaryThetaVector M x' c)]

/-- At an even level `M`, translation by a torsion point `t = l / M` adds
`log |exp (π i E(x, t))|_w` to the naive local height at `x`. -/
theorem logMaxTheta_add (x : ι ⊕ ι → ℝ) (l : ι ⊕ ι → ℤ) :
    τ.logMaxTheta w M (x + (l · / M : _ → ℝ)) =
      log (w (symplecticPhase x (l · / M))) + τ.logMaxTheta w M x :=
  -- The translation permutes the theta functions and multiplies them all by the phase.
  τ.logMaxTheta_eq_log_add w even (w.pos (by simp)) (add_right_surjective _)
    (τ.apply_unitaryThetaVector_add w x l)

/-- **An even level `M` reduces to level two.** Every point `x` has a translate `x + c / M` by an
`M`-torsion point at which `L_M ≤ L_2`. -/
theorem exists_logMaxTheta_add_le_two (x : ι ⊕ ι → ℝ) : ∃ c : ThetaChar ι M,
    τ.logMaxTheta w M (x + c.toReal) ≤ τ.logMaxTheta w 2 (x + c.toReal) := by
  -- The largest function `c` at `x` becomes the function of characteristic zero at `x + c / M`.
  obtain ⟨c, largest⟩ := τ.exists_apply_unitaryThetaVector_eq_exp_logMaxTheta w even x
  obtain ⟨l, lift, point⟩ := c.exists_toReal_eq_div
  refine ⟨c, exp_le_exp.1 ?_⟩
  calc exp (τ.logMaxTheta w M (x + c.toReal))
      = w (τ.unitaryThetaVector M (x + c.toReal) 0) := by
        simp [point, τ.logMaxTheta_add w even, apply_unitaryThetaVector_add, lift, largest, exp_add,
          exp_log]
    _ = w (τ.unitaryThetaVector 2 (x + c.toReal) 0) := by
        simp only [unitaryThetaVector, ThetaChar.toReal_zero]
    _ ≤ _ := τ.apply_unitaryThetaVector_le_exp_logMaxTheta ..

/-- **Riemann's relation** as an inequality, at an even level `M`. If the classes modulo two of four
characteristics have sum zero, the product of their theta functions at `x ± y` and `z ± u` has
logarithmic size at most `L_M(x + z) + L_M(x - z) + L_M(y + u) + L_M(y - u) + r`, where `r` is the
error of the relation. -/
theorem prod_apply_unitaryThetaVector_le (c : Fin 4 → ThetaChar ι M)
    (parity : ∑ j, (c j).parity = 0) (x y z u : ι ⊕ ι → ℝ) :
    ∏ j, w (τ.unitaryThetaVector M (![x + y, x - y, z + u, z - u] j) (c j)) ≤
      exp (riemannRelationError ι w + ∑ j, τ.logMaxTheta w M
        (![x + z, x - z, y + u, y - u] j)) := by
  -- The product times `2 ^ g` is a sum of `4 ^ g` terms; bound each by the largest functions.
  obtain ⟨k, e, relation⟩ := exists_prod_unitaryThetaVector_eq_sum even parity
  set q := ![x + z, x - z, y + u, y - u]
  let term (η) := thetaRootOfUnity M ^ k η * ∏ j, τ.unitaryThetaVector M (q j) (e η j)
  have term_le (η) : w (term η) ≤ exp (∑ j, τ.logMaxTheta w M (q j)) := by
    grw [map_mul, map_pow, apply_thetaRootOfUnity, one_pow, one_mul, map_prod, exp_sum,
      apply_unitaryThetaVector_le_exp_logMaxTheta]
  -- The number of terms counts at the archimedean places only.
  set g := Fintype.card ι
  have terms : (Finset.univ (α := ThetaChar ι 2)).card ^ w.arch =
      w (2 ^ g) * exp (riemannRelationError ι w) := by
    simp [riemannRelationError, ← two_mul, pow_mul, mul_sub, g, exp_sub, exp_nat_mul,
      exp_mul (log _), exp_log, pow_right_comm, field]
  refine le_of_mul_le_mul_left ?_ (w.pos (pow_ne_zero g two_ne_zero))
  calc _ = w (∑ η, term η) := by rw [← map_prod, ← map_mul, relation]
    _ ≤ _ := by
      grw [w.sum_le_card_pow_arch_mul (exp_nonneg _) fun η _ ↦ term_le η, terms, exp_add, mul_assoc]

/-- **Duplication.** For even `M` the naive local heights `L_M` and `L_{2M}` of the levels `M` and
`2 M` satisfy `L_M(2 x) + 3 B ≤ 4 L_{2M}(x) + 3 r`, where `B` is the theta bound and `r` the error
of Riemann's relation. -/
theorem logMaxTheta_add_self_le_two_mul_level (x : ι ⊕ ι → ℝ) :
    τ.logMaxTheta w M (x + x) + 3 * τ.logThetaBound w ≤
      4 * τ.logMaxTheta w (2 * M) x + 3 * riemannRelationError ι w := by
  -- Take the largest functions of level `M` at `2 x, 0, 0, 0`. At level `2 M` their characteristics
  -- are zero modulo two, and the relation exchanges these points for `x, x, x, x`.
  choose c largest using τ.exists_apply_unitaryThetaVector_eq_exp_logMaxTheta w even
  set L := τ.logMaxTheta w M
  set L' := τ.logMaxTheta w (2 * M) x
  let p := ![x + x, 0, 0, 0]
  let d (j) := (c (p j)).raiseLevel (2 * M)
  have riemann : L (x + x) + L 0 + L 0 + L 0 ≤ riemannRelationError ι w + (L' + L' + L' + L') :=
    exp_le_exp.1 <| calc
      _ = ∏ j, w (τ.unitaryThetaVector (2 * M) (p j) (d j)) := by
        simp [d, p, unitaryThetaVector_raiseLevel, largest, Fin.prod_univ_four, exp_add,
          -unitaryThetaVector_zero]
      _ ≤ _ := by
        simpa [Fin.sum_univ_four] using τ.prod_apply_unitaryThetaVector_le w (even_two_mul M) d
          (by simp [d, ThetaChar.parity_raiseLevel]) x x 0 0
  -- We have `B ≤ L_M(0) + r / 2`.
  linarith [τ.logThetaBound_le w even, riemannRelationError_nonneg (ι := ι) w]

end Even

/-- One half of the parallelogram law for the naive local height `L_2` of level two:
`2 L_2(x) + 2 L_2(y)` is at most `L_2(x + y) + L_2(x - y) + 2 B`. The constant `B` is `L_2(0)` plus
half the error of Riemann's relation (`logThetaBound`). -/
theorem two_mul_logMaxTheta_add_le (x y : ι ⊕ ι → ℝ) :
    2 * τ.logMaxTheta w 2 x + 2 * τ.logMaxTheta w 2 y ≤
      τ.logMaxTheta w 2 (x + y) + τ.logMaxTheta w 2 (x - y) + 2 * τ.logThetaBound w := by
  choose c largest using τ.exists_apply_unitaryThetaVector_eq_exp_logMaxTheta w even_two
  -- Take the largest functions at `x` and `y`, each twice.
  set L := τ.logMaxTheta w 2
  have riemann : L x + L x + L y + L y ≤
      riemannRelationError ι w + (L (x + y) + L (x - y) + L 0 + L 0) := by
    simpa [Fin.prod_univ_four, Fin.sum_univ_four, largest, ← exp_add] using
      τ.prod_apply_unitaryThetaVector_le w even_two ![c x, c x, c y, c y]
        (by simp [Fin.sum_univ_four, ZModModule.add_self]) x 0 y 0
  rw [logThetaBound]
  linarith

/-! ### The canonical local height -/

/-- **The canonical local height exists.** Some quadratic form `q` on the group `ℝ^{2g}` is close to
the naive local height `L_2` of level two: `0 ≤ B + q - L_2 ≤ r + 4 P / 3`. Here `B` is the theta
bound, `r` the error of Riemann's relation, and `P = B - L_2(c / 4)` at some `4`-torsion point. -/
theorem exists_quadraticMap_sub_logMaxTheta_mem :
    ∃ (q : QuadraticMap ℤ (ι ⊕ ι → ℝ) ℝ) (c : ThetaChar ι 4), ∀ x,
      τ.logThetaBound w + q x - τ.logMaxTheta w 2 x ∈ Set.Icc 0
        (riemannRelationError ι w + 4 / 3 * (τ.logThetaBound w - τ.logMaxTheta w 2 c.toReal)) := by
  -- Apply Tate's lemma to `h 2`, where `h M = L_M - B`. Riemann's relation gives two inequalities.
  let h (M x) := τ.logMaxTheta w M x - τ.logThetaBound w
  set r := riemannRelationError ι w
  have lower (x y) : 2 * h 2 x + 2 * h 2 y ≤ h 2 (x + y) + h 2 (x - y) := by
    linear_combination τ.two_mul_logMaxTheta_add_le w x y
  have halving (x) : h 2 (x + x) ≤ 4 * h 4 x + 3 * r := by
    linear_combination τ.logMaxTheta_add_self_le_two_mul_level w even_two x
  -- Up to phases `h 4 x ≤ h 2 (x + η)` for some `4`-torsion `η`, and `h 2 (x + 2 η) = h 2 x`.
  -- Apply the first inequality to `x + η` and `η`.
  have four (x) : ∃ c : ThetaChar ι 4, h 4 x + h 2 c.toReal ≤ h 2 x := by
    have even : Even 4 := by decide
    obtain ⟨c, le⟩ := τ.exists_logMaxTheta_add_le_two w even x
    obtain ⟨l, -, point⟩ := c.exists_toReal_eq_div
    use c
    set η := c.toReal
    set β := log (w (symplecticPhase x η))
    have once : β + h 4 x ≤ h 2 (x + η) := by
      rw [point, τ.logMaxTheta_add w even, ← point] at le
      linear_combination le
    have twice : h 2 (x + η + η) = 2 * β + h 2 x := by
      have half : 2 • η = (l · / (2 : ℕ) : _ → ℝ) := funext (by norm_num [point, field])
      have phase : symplecticPhase x (2 • η) = symplecticPhase x η ^ 2 := by
        simpa using symplecticPhase_nsmul 1 2 x η
      have translate := τ.logMaxTheta_add w even_two x l
      rw [← half, phase, map_pow, log_pow, two_nsmul, ← add_assoc] at translate
      linear_combination translate
    linarith [add_sub_cancel_right x η ▸ lower (x + η) η]
  -- So `h 2` nearly quadruples on doubling; the loss comes from its least value at such an `η`.
  obtain ⟨c₀, least⟩ := Finite.exists_min fun c : ThetaChar ι 4 => h 2 c.toReal
  have upper (x) : h 2 (x + x) ≤ 4 * h 2 x + 3 * (r - 4 / 3 * h 2 c₀.toReal) := by
    obtain ⟨c, le⟩ := four x
    linear_combination halving x + 4 * le + 4 * least c
  obtain ⟨q, ge, le⟩ := Height.exists_quadraticMap_mem_Icc lower upper
  exact ⟨q, c₀, fun x => ⟨by linear_combination ge x, by linear_combination le x⟩⟩

/-- The canonical local height `q` at `w`: the quadratic form on `ℝ^{2g}` at bounded distance from
the naive local height `L_2`, that is Tate's limit of `L_2(n x) / n²`. It is quadratic over `ℤ` and
need not be continuous. -/
def canonicalLocalHeight : QuadraticMap ℤ (ι ⊕ ι → ℝ) ℝ :=
  (τ.exists_quadraticMap_sub_logMaxTheta_mem w).choose

variable (M) in
/-- The local height difference `ψ_M = B + q - L_M`: the canonical local height `q` minus the naive
one `L_M` of level `M`, plus the constant `B` (`logThetaBound`). This constant makes it nonnegative
at even levels (`localHeightDiff_nonneg`). It measures, in logarithm, how far the largest theta
function at `x` stays below `exp (B + q(x))`. -/
def localHeightDiff (x : ι ⊕ ι → ℝ) : ℝ :=
  τ.logThetaBound w + τ.canonicalLocalHeight w x - τ.logMaxTheta w M x

variable (M) in
/-- The error `E_M` of the naive local height of an even level `M`: the supremum over the torus of
the local height difference `ψ_M`. It says how far, in logarithm, the largest theta function of
level `M` can fall below its upper bound `exp (B + q(x))`. Over an odd prime `E_2` vanishes if and
only if the reduction is good (`HasGoodThetaReduction`). A large `E_2` forces the theta nulls of
some class modulo two to be small (`exists_forall_apply_thetaNull_le`). -/
def localHeightError : ℝ := ⨆ x, τ.localHeightDiff w M x

/-- The local height difference of level two lies between zero and the error `E_2`. -/
theorem localHeightDiff_mem_Icc (x : ι ⊕ ι → ℝ) :
    τ.localHeightDiff w 2 x ∈ Set.Icc 0 (τ.localHeightError w 2) := by
  obtain ⟨c, mem⟩ := (τ.exists_quadraticMap_sub_logMaxTheta_mem w).choose_spec
  exact ⟨(mem x).1, le_ciSup ⟨_, Set.forall_mem_range.2 fun y => (mem y).2⟩ x⟩

end SiegelSpace

end
