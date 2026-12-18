import Lib.Height.Combination
import Lib.Polynomial.Derivative.Directional

/-!
# An ultrapower of `ℚ` with rescaled heights

This file builds a field that imitates a field of rational functions out of families of rational
numbers. Let `U` be an ultrafilter on the indices `ι`; "almost all" refers to it. A scale `L` is a
family of reals that tends to infinity. The field `Hyperrat L` consists of the families
whose logarithmic heights are `O(L)`, modulo agreement at almost all indices; it is a subfield
of the ultrapower of `ℚ`. The terms of a number are the members of a family that
represents it, and its integers (`Hyperrat.integers`) are the classes of families of integers.

An error `ε L` for every small `ε > 0` can be replaced by one error `o(L)`
(`Ultrafilter.Scale.exists_isLittleO`). Denominators and Bézout's identity are taken term by term.
So a subring that contains the integers contains a number if and only if its denominator is a unit,
and it is the intersection of the valuation rings above it
(`Hyperrat.mem_of_forall_valuationSubring`). A number that is algebraic over `ℚ` is rational
(`Hyperrat.exists_eq_ratCast_of_isAlgebraic`).
`Lib.Valuation.AbsoluteValue.Hyperrat` measures absolute values in this field.

Reference: ultraproducts with rescaled heights: Ben Yaacov, Destic, Hrushovski, Szachniewicz,
Globally valued fields: foundations, 2024.
-/

open MvPolynomial Filter Asymptotics NumberField Topology Real
open scoped Polynomial

variable {ι κ : Type} {U : Ultrafilter ι} {x y : ι → ℚ} {δ : ι → ℝ}

/-! ### Heights of rational numbers -/

/-- The logarithmic height of a rational number is at most `c` if and only if its numerator and
denominator are at most `exp c` in absolute value. -/
theorem Rat.absLogHeight₁_le_iff {q : ℚ} {c : ℝ} :
    absLogHeight₁ q ≤ c ↔ |(q.num : ℝ)| ≤ exp c ∧ q.den ≤ exp c := by
  rw [← q.cast_id, absLogHeight₁_ratCast, log_le_iff_le_exp (by positivity)]
  simp

theorem Rat.abs_le_exp_absLogHeight₁ (q : ℚ) : |(q : ℝ)| ≤ exp (absLogHeight₁ q) := by
  grw [← (absLogHeight₁_le_iff.1 le_rfl).1, q.cast_def, abs_div]
  exact div_le_self (abs_nonneg _) (mod_cast q.den_pos)

/-- **Bézout's identity** for the numerator and the denominator `d` of `q`: modulo integers, `1 / d`
is a multiple `u q` with `0 ≤ u < d`. -/
theorem Rat.exists_isIntegral_inv_den_sub_mul (q : ℚ) :
    ∃ u : ℕ, u < q.den ∧ IsIntegral ℤ ((q.den : ℚ)⁻¹ - u * q) := by
  -- Take the inverse of the numerator modulo `d`.
  have := NeZero.of_pos q.den_pos
  let u := (q.num : ZMod q.den)⁻¹.val
  obtain ⟨v, eq⟩ : (q.den : ℤ) ∣ 1 - u * q.num := by
    simp [u, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_inv_mul_eq_one q.isCoprime_num_den]
  have integer : (q.den : ℚ)⁻¹ - u * q = v := by
    qify [← q.den_mul_eq_num] at eq
    linear_combination (norm := field) (q.den : ℚ)⁻¹ * eq
  exact ⟨u, ZMod.val_lt _, integer ▸ isIntegral_intCast v⟩

theorem NumberField.absLogHeight₁_isBigO (le : ∀ᶠ i in U, absLogHeight₁ (x i) ≤ δ i) :
    (absLogHeight₁ <| x ·) =O[U] δ :=
  .of_norm_eventuallyLE (le.mono fun _ ↦ (abs_of_nonneg (absLogHeight₁_nonneg _)).trans_le)

/-! ### Scales -/

variable (U) in
/-- A scale: a family of real numbers that tends to infinity along `U`. Logarithmic heights and
logarithms of absolute values are measured in units of it. -/
abbrev Ultrafilter.Scale := {L : ι → ℝ // Tendsto L U atTop}

namespace Ultrafilter.Scale

variable (L : U.Scale)

theorem eventually_pos : ∀ᶠ i in U, 0 < L.1 i := L.2.eventually_gt_atTop 0

theorem const_isLittleO (c : ℝ) : (fun _ ↦ c) =o[U] L.1 :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp L.2))

/-- **Diagonal choice.** If for each `0 < ε ≤ 1` a property holds for almost all indices, then it
holds for almost all indices with an `ε` that depends on the index and makes `ε L` an error
`o(L)`. -/
theorem exists_isLittleO {P : ι → ℝ → Prop} (holds : ∀ ε > 0, ε ≤ 1 → ∀ᶠ i in U, P i ε) :
    ∃ ε : ι → ℝ, (fun i ↦ ε i * L.1 i) =o[U] L.1 ∧ ∀ᶠ i in U, P i (ε i) := by
  -- At the index `i` take `ε = 1 / (n + 1)` for the largest `n ≤ L i` that serves.
  classical
  let ε (n : ℕ) : ℝ := 1 / (n + 1)
  replace holds (N) : ∀ᶠ i in U, P i (ε N) :=
    holds _ N.one_div_pos_of_nat (div_le_one_of_le₀ (by simp) (by positivity))
  let n (i) := Nat.findGreatest (P i ∘ ε) ⌊L.1 i⌋₊
  have large : Tendsto n U atTop := tendsto_atTop.2 fun N ↦ by
    filter_upwards [holds N, L.2.eventually_ge_atTop N] with i holds le
    exact Nat.le_findGreatest (Nat.le_floor le) holds
  have small : (ε ∘ n) =o[U] fun _ ↦ (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (tendsto_one_div_add_atTop_nhds_zero_nat.comp large)
  exact ⟨ε ∘ n, by simpa using small.mul_isBigO (isBigO_refl L.1 U),
    (holds 0).mono fun i ↦ Nat.findGreatest_spec (P := P i ∘ ε) zero_le⟩

end Ultrafilter.Scale

/-- The field of the families of rational numbers of logarithmic height `O(L)`, modulo
agreement on a set of the ultrafilter `U`. It is a subfield of the ultrapower of `ℚ`, by the bounds
for heights of sums and products. A family `x` represents the number `a` if `x = a.1`. -/
noncomputable def Hyperrat (L : U.Scale) : Subfield ((U : Filter ι).Germ ℚ) where
  -- The image of the ring of the families of height `O(L)`.
  __ := Subring.map (Germ.coeRingHom U.1)
    { carrier := {x : ι → ℚ | (absLogHeight₁ <| x ·) =O[U] L.1}
      mul_mem' {x y} hx hy := (absLogHeight₁_isBigO (x := x * y)
        (.of_forall fun _ ↦ absLogHeight₁_mul_le ..)).trans (hx.add hy)
      add_mem' {x y} hx hy := (absLogHeight₁_isBigO (x := x + y)
        (.of_forall fun _ ↦ absLogHeight₁_add_le ..)).trans
        ((hx.add hy).add (L.const_isLittleO _).isBigO)
      one_mem' := by simp [isBigO_zero]
      zero_mem' := by simp [isBigO_zero]
      neg_mem' := by simp }
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x⁻¹, by simpa using hx, rfl⟩

namespace Hyperrat

variable {L : U.Scale} {a b e : Hyperrat L} {R : Subring (Hyperrat L)}

/-! ### Terms -/

variable (a) in
/-- A family of rational numbers that represents `a`. -/
noncomputable def term : ι → ℚ := a.2.choose

/-- The `i`-th term of a tuple `z` indexed by `κ`: the point of `ℚ ^ κ` whose coordinate `l` is the
`i`-th term of `z l` (`term`). -/
noncomputable abbrev point (z : κ → Hyperrat L) (i : ι) (l : κ) : ℚ := term (z l) i

@[simp] theorem coe_term : term a = a.1 := a.2.choose_spec.2

theorem term_isBigO (a : Hyperrat L) : (absLogHeight₁ <| term a ·) =O[U] L.1 := a.2.choose_spec.1

/-- Two numbers are equal if and only if almost all their terms are. -/
theorem eq_iff (hx : x = a.1) (hy : y = b.1) : a = b ↔ ∀ᶠ i in U, x i = y i := by
  rw [Subtype.ext_iff, ← hx, ← hy]
  exact Germ.coe_eq

/-- Two families that represent `a` agree at almost all indices. -/
theorem term_eq (hx : x = a.1) : x =ᶠ[U] term a := (eq_iff hx coe_term).1 rfl

/-- A family that represents a number has height `O(L)`. -/
theorem isBigO_of_coe_eq (hx : x = a.1) : (absLogHeight₁ <| x ·) =O[U] L.1 :=
  (term_isBigO a).congr' ((term_eq hx).symm.fun_comp absLogHeight₁) .rfl

theorem coe_mul (hx : x = a.1) (hy : y = b.1) : (fun i ↦ x i * y i) = (a * b).1 :=
  congr($hx * $hy)

theorem coe_div (hx : x = a.1) (hy : y = b.1) : (fun i ↦ x i / y i) = (a / b).1 :=
  congr($hx / $hy)

theorem eq_zero_iff (hx : x = a.1) : a = 0 ↔ ∀ᶠ i in U, x i = 0 := eq_iff hx (y := 0) rfl

theorem ne_zero_iff (hx : x = a.1) : a ≠ 0 ↔ ∀ᶠ i in U, x i ≠ 0 :=
  (eq_zero_iff hx).not.trans U.eventually_not.symm

/-- The terms of finitely many numbers have heights at most `n L`, for some natural number `n`. -/
theorem exists_absLogHeight₁_le [Finite κ] (z : κ → Hyperrat L) :
    ∃ n : ℕ, ∀ᶠ i in U, ∀ l, absLogHeight₁ (point z i l) ≤ n * L.1 i := by
  have bound (l) :=
    tendsto_natCast_atTop_atTop.eventually (isBigO_iff_eventually.1 (term_isBigO (z l)))
  refine (eventually_all.2 bound).exists.imp fun n le ↦ ?_
  filter_upwards [eventually_all.2 le, L.eventually_pos] with i le pos l
  simpa [abs_of_pos pos] using le_of_abs_le (le l)

/-! ### The integers -/

variable (L) in
/-- The integers of the field: the classes of families of integers. -/
noncomputable def integers : Subring (Hyperrat L) :=
  ((Germ.coeRingHom U.1).comp ((Int.castRingHom ℚ).compLeft ι)).range.comap (Hyperrat L).subtype

theorem mem_integers_iff (hx : x = a.1) : a ∈ integers L ↔ ∀ᶠ i in U, IsIntegral ℤ (x i) := by
  simp only [IsIntegrallyClosed.isIntegral_iff]
  exact ⟨fun ⟨n, eq⟩ ↦ (Germ.coe_eq.1 (eq.trans hx.symm)).mono fun i eq ↦ ⟨n i, eq⟩,
    fun terms ↦ terms.choice.imp fun _ eq ↦ (Germ.coe_eq.2 eq).trans hx⟩

/-- Let `x` be a family of integers with `|x i| ≤ exp (δ i) |y i|`, where `δ = O(L)` and the family
`y` represents an element of `Hyperrat L`. Then `x` represents an integer of `Hyperrat L`. -/
theorem exists_mem_integers_coe_eq (integral : ∀ᶠ i in U, IsIntegral ℤ (x i)) (hy : y = b.1)
    (bounded : δ =O[U] L.1) (le : ∀ᶠ i in U, |(x i : ℝ)| ≤ exp (δ i) * |(y i : ℝ)|) :
    ∃ n ∈ integers L, x = n.1 := by
  -- The height of a nonzero integer is the logarithm of its absolute value, so it is `O(L)`.
  suffices height : (absLogHeight₁ <| x ·) =O[U] L.1 from
    ⟨⟨x, x, height, rfl⟩, (mem_integers_iff rfl).2 integral, rfl⟩
  refine (absLogHeight₁_isBigO ?_).trans (bounded.abs_left.add (isBigO_of_coe_eq hy))
  filter_upwards [integral, le] with i integral le
  have abs_le : |(x i : ℝ)| ≤ exp (|δ i| + absLogHeight₁ (y i)) := by
    grw [le, exp_add, (y i).abs_le_exp_absLogHeight₁, ← le_abs_self]
  -- The integer `x i` is its own numerator, and its denominator is one.
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = x i := IsIntegrallyClosed.isIntegral_iff.1 integral
  rw [← hn] at abs_le ⊢
  exact Rat.absLogHeight₁_le_iff.2
    ⟨abs_le, mod_cast one_le_exp (add_nonneg (abs_nonneg _) (absLogHeight₁_nonneg _))⟩

/-! ### Denominators -/

variable (e) in
/-- The denominator of `e`, a positive integer: the class of the denominators of the terms of `e`,
written in lowest terms. -/
noncomputable def den : Hyperrat L :=
  have le (q : ℚ) : absLogHeight₁ (q.den : ℚ) ≤ absLogHeight₁ q := by
    simpa [log_le_iff_le_exp, q.den_pos] using (Rat.absLogHeight₁_le_iff.1 le_rfl).2
  ⟨_, _, (absLogHeight₁_isBigO (.of_forall (le <| term e ·))).trans (term_isBigO e), rfl⟩

/-- The denominators of the terms of `e` represent `den e`. -/
theorem coe_den (hx : x = e.1) : (fun i ↦ ((x i).den : ℚ)) = (den e).1 :=
  Germ.coe_eq.2 ((term_eq hx).fun_comp fun q ↦ (q.den : ℚ))

theorem den_mem_integers : den e ∈ integers L := ⟨fun i ↦ (term e i).den, coe_den coe_term⟩

theorem den_ne_zero : den e ≠ 0 := (ne_zero_iff (coe_den coe_term)).2 (by simp)

/-- The numerators of the terms of `e` represent `den e * e`. -/
theorem coe_num (hx : x = e.1) : (fun i ↦ ((x i).num : ℚ)) = (den e * e).1 := by
  simpa only [Rat.den_mul_eq_num] using coe_mul (coe_den hx) hx

theorem den_mul_mem : den e * e ∈ integers L := ⟨_, coe_num coe_term⟩

variable (e) in
/-- **Bézout's identity**, divided by the denominator `den e` of `e`: modulo the integers of the
field, `1 / den e` is an integer multiple of `e`. -/
theorem exists_inv_den_sub_mul_mem : ∃ m ∈ integers L, (den e)⁻¹ - m * e ∈ integers L := by
  -- For each term, `1 / den (e i) - u i * e i` is an integer for some `0 ≤ u i < den (e i)`.
  -- By this bound the `u i` have height `O(L)`, so they represent an integer `m` of the field.
  choose u small integral using fun i ↦ (term e i).exists_isIntegral_inv_den_sub_mul
  obtain ⟨m, m_mem, hm⟩ : ∃ m ∈ integers L, (fun i ↦ (u i : ℚ)) = m.1 :=
    exists_mem_integers_coe_eq (by simp [isIntegral_natCast]) (coe_den (e := e) coe_term)
      (isBigO_zero ..) (by simp [(small _).le])
  have terms : (fun i ↦ ((term e i).den : ℚ)⁻¹ - u i * term e i) = ((den e)⁻¹ - m * e).1 := by
    rw [Subfield.coe_sub, Subfield.coe_inv, Subfield.coe_mul, ← coe_den coe_term, ← hm, ← coe_term]
    rfl
  exact ⟨m, m_mem, (mem_integers_iff terms).2 (.of_forall integral)⟩

/-- A subring that contains the integers contains `(den e)⁻¹` if and only if it contains `e`. -/
theorem inv_den_mem_iff (le : integers L ≤ R) : (den e)⁻¹ ∈ R ↔ e ∈ R := by
  refine ⟨fun mem ↦ ?_, fun mem ↦ ?_⟩
  · have numerator : den e * e ∈ R := le den_mul_mem
    simpa [den_ne_zero] using mul_mem mem numerator
  · -- By Bézout's identity, `(den e)⁻¹` is `m * e` plus an integer.
    obtain ⟨m, hm, integer : (den e)⁻¹ - m * e ∈ integers L⟩ := exists_inv_den_sub_mul_mem e
    simpa using add_mem (le integer) (mul_mem (le hm) mem)

/-- The number `b` is as divisible as a derivative of `e`: if `n ^ 2` divides `e` in a subring that
contains the integers, then `n` divides `b` there. By Leibniz's rule `δ e` has this property if the
derivation `δ` keeps these subrings. -/
def IsDivisibleLikeDeriv (e b : Hyperrat L) : Prop :=
  ∀ R ≥ integers L, ∀ n ∈ R, ∀ c ∈ R, e = n ^ 2 * c → b / n ∈ R

/-- The quotient rule is enough: `b` is as divisible as a derivative of `e` if `d ^ 2 * b` is an
integer multiple of `n` whenever `e = n ^ 2 * c / d` with integers `d`, `n`, `c`. -/
theorem IsDivisibleLikeDeriv.of_quotient_rule (h : ∀ d ∈ integers L, ∀ n ∈ integers L,
    ∀ c ∈ integers L, e = n ^ 2 * c / d → d ^ 2 * b / n ∈ integers L) :
    IsDivisibleLikeDeriv e b := fun R le n hn c hc eq ↦ by
  -- Clear the denominators of `n` and `c`. The common denominator `d` is a unit of `R`.
  let d := den c * den n ^ 2
  have unit : d⁻¹ ∈ R := by
    rw [← inv_den_mem_iff le] at hn hc
    simpa [d] using mul_mem (pow_mem hn 2) hc
  have fraction : e = (den n * n) ^ 2 * (den c * c) / d := by
    simp only [eq, d]
    field [den_ne_zero]
  have integer : d ^ 2 * b / (den n * n) ∈ integers L :=
    h d (mul_mem den_mem_integers (pow_mem den_mem_integers 2)) _ den_mul_mem _ den_mul_mem fraction
  -- Multiply this integer by `den n / d ^ 2`.
  convert mul_mem (pow_mem unit 2) (le (mul_mem (den_mem_integers (e := n)) integer)) using 1
  unfold d
  field [den_ne_zero]

/-- What is as divisible as a derivative of `e` has no poles but those of `e`: a subring with the
integers and `e` contains it. -/
theorem IsDivisibleLikeDeriv.mem (h : IsDivisibleLikeDeriv e b) (le : integers L ≤ R) (he : e ∈ R) :
    b ∈ R := by
  simpa using h R le 1 (one_mem R) e he

/-- A subring `R` that contains the integers is the intersection of the valuation rings that contain
it: an element of all these lies in `R`. -/
theorem mem_of_forall_valuationSubring (le : integers L ≤ R)
    (mem : ∀ O : ValuationSubring (Hyperrat L), R ≤ O.toSubring → e ∈ O) : e ∈ R := by
  -- Otherwise the denominator `d` of `e` is no unit of `R`, and so no unit of some `O`.
  by_contra notMem
  let d : R := ⟨den e, le den_mem_integers⟩
  have proper : Ideal.span {d} ≠ ⊤ := Ideal.span_singleton_ne_top fun unit ↦
    notMem ((inv_den_mem_iff le).1 (Submonoid.inv_mem_of_isUnit unit))
  obtain ⟨O, above, nonunit⟩ := Ideal.image_subset_nonunits_valuationSubring _ proper
  have pole : (den e)⁻¹ ∉ O :=
    (O.mem_nonunits_iff_or.1 (nonunit ⟨d, by simp, rfl⟩)).resolve_left den_ne_zero
  exact pole ((inv_den_mem_iff (le.trans above)).2 (mem O above))

/-! ### Rational polynomials and algebraic numbers -/

/-- A constant family represents the constant. -/
theorem coe_const (c : ℚ) : (fun _ ↦ c : ι → ℚ) = (c : Hyperrat L).1 :=
  (eq_ratCast ((Germ.coeRingHom U.1).comp (Pi.constRingHom ι ℚ)) c).trans
    (SubfieldClass.coe_ratCast ..).symm

section

variable {R : Type} [CommRing R] [Algebra R ℚ] [Algebra R (Hyperrat L)]
  [IsScalarTower R ℚ (Hyperrat L)] {z v : κ → Hyperrat L} {y u : κ → ι → ℚ}
  (hy : ∀ l, y l = (z l).1)
include hy

/-- A finite sum is taken term by term. -/
theorem coe_sum {S : Finset κ} : (fun i ↦ ∑ l ∈ S, y l i) = (∑ l ∈ S, z l).1 := by
  simp only [AddSubmonoidClass.coe_finsetSum, ← hy, ← Finset.sum_fn]
  exact map_sum (Germ.coeRingHom U.1) ..

/-- A polynomial is evaluated term by term. -/
theorem coe_aeval (G : MvPolynomial κ R) : (fun i ↦ G.aeval (y · i)) = (G.aeval z).1 := by
  induction G using MvPolynomial.induction_on with
  | C c => simpa [IsScalarTower.algebraMap_apply R ℚ (Hyperrat L)] using coe_const (L := L) _
  | add p q hp hq => simpa only [map_add] using! congr($hp + $hq)
  | mul_X p l hp => simpa only [map_mul, aeval_X] using coe_mul hp (hy l)

/-- The derivative of a polynomial at a point and in a direction is computed term by term. -/
theorem coe_derivAlong [Fintype κ] (hu : ∀ l, u l = (v l).1) (G : MvPolynomial κ R) :
    (fun i ↦ derivAlong (y · i) (u · i) G) = (derivAlong z v G).1 := by
  simpa only [derivAlong_apply] using coe_sum fun l ↦ coe_mul (hu l) (coe_aeval hy _)

end

/-- Determinants are taken term by term, being polynomials in the entries. -/
theorem coe_det [Fintype κ] [DecidableEq κ] {A : Matrix κ κ (Hyperrat L)} {X : ι → Matrix κ κ ℚ}
    (hX : ∀ j l, (X · j l) = (A j l).1) : (fun i ↦ (X i).det) = A.det.1 := by
  simpa only [AlgHom.map_det, Matrix.mvPolynomialX_mapMatrix_aeval] using
    coe_aeval (fun p : κ × κ ↦ hX p.1 p.2) (Matrix.mvPolynomialX κ κ ℚ).det

/-- A number that is algebraic over `ℚ` is rational, since almost all its terms lie in the finite
set of roots of a polynomial. -/
theorem exists_eq_ratCast_of_isAlgebraic (ha : IsAlgebraic ℚ a) : ∃ c : ℚ, a = c := by
  obtain ⟨p, hp, root⟩ := ha
  -- A polynomial in one variable is evaluated term by term.
  have value : (fun i ↦ p.aeval (term a i)) = (p.aeval a).1 := by
    simpa using coe_aeval (fun _ ↦ coe_term (a := a)) (p.toMvPolynomial ())
  have roots : ∀ᶠ i in U, p.IsRoot (term a i) := (eq_zero_iff value).1 root
  obtain ⟨c, -, constant⟩ : ∃ c ∈ {c | p.IsRoot c}, ∀ᶠ i in U, term a i = c :=
    (U.eventually_exists_mem_iff (p.finite_setOfPred_isRoot hp)).1 (by simpa using roots)
  exact ⟨c, (eq_iff coe_term (coe_const c)).2 constant⟩

/-- A number whose terms leave every finite set is transcendental over `ℚ`. -/
theorem transcendental_of_tendsto (hx : x = a.1) (infinite : Tendsto x U cofinite) :
    Transcendental ℚ a := fun algebraic ↦ by
  obtain ⟨c, rfl⟩ := exists_eq_ratCast_of_isAlgebraic algebraic
  have constant : ∀ᶠ i in U, x i = c := (eq_iff hx (coe_const c)).1 rfl
  exact U.eventually_not.1 (infinite.eventually (eventually_cofinite_ne c)) constant

end Hyperrat
