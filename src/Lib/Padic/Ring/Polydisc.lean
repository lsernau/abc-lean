import Lib.Derivation.Taylor
import Lib.Padic.Ring.Dense
import Lib.Polynomial.Multivariate.Descent

/-!
# The ring of a polydisc and values of Taylor series

This file evaluates Taylor series, whose denominators are factorials, at points of `p`-adic rings.
Let `R` be a commutative ring, `K = R ⊗ ℚ`, and let the variables `X i` be finite in number. A term
`a X ^ α / p ^ v` with `a ∈ R` has the *weight* `|α| - (p - 2) v`; for `p = 2`, replace `p - 2` by
`1` throughout. The series over `K` whose weights are nonnegative and tend to infinity form the ring
of the polydisc `|X| ^ (p - 2) ≤ |p|` (`polydiscRing`). Let `A` be a torsion-free ring, complete for
an ideal `J` with `J ^ (p - 2) ⊆ (p)`; we say that `J` has *convergent divided powers*.

For `x : R → A` and `ε i ∈ J`, exactly one homomorphism from this ring to `A` extends `x` and sends
`X i` to `ε i` (`exists_eval`, `ringHom_ext`), because a term of weight at least `m` has its value
in `J ^ m`. For odd `p` and a torsion-free `ℤ_(p)`-algebra `R`, Legendre's formula shows that the
ring contains the fundamental solution `G`, with `G(0) = 1`, of each linear differential system over
`R⟦X⟧` that has one (`exists_fundamentalSolution`). `Lib.Padic.Display.Connection` defines parallel
transport as the value of such a solution.

Reference: Berthelot, Ogus, Notes on Crystalline Cohomology, 1978, §3; Katz, Travaux de Dwork, 1973,
Prop. 3.1.
-/

open MvPowerSeries

open scoped Nat nonZeroDivisors

noncomputable section

-- `ℚ`-algebras are torsion free.
variable {p m : ℕ} {σ R A F : Type} [CommRing R] [CommRing A] [CommRing F] [Algebra ℚ F]
  {J : Ideal A}

local notation "𝕂" => Rationalization R

attribute [local instance] HasUniqueDiv.of_module_rat

/-! ### The coefficients -/

variable (p R) in
/-- The `R`-submodule of `R ⊗ ℚ` spanned by the fractions `1 / p ^ v` with `(p - 2) v ≤ n`; it is
zero for negative `n`. For `R = ℤ_p` and `n = |α|` its members are the `c` such that `c X ^ α` is
bounded by one on the polydisc `|X| ^ (p - 2) ≤ |p|`. The term `c X ^ α` has *weight* at least `m`
if `c` lies in the module for `n = |α| - m`. The factor `p - 3 + 1` is `p - 2` for `p ≥ 3` and
`1` for `p = 2`. -/
def polydiscCoeff (n : ℤ) : Submodule R 𝕂 :=
  .span R {u | ∃ v : ℕ, ((p - 3 + 1) * v : ℕ) ≤ n ∧ p ^ v • u = 1}

local notation "𝓛" => polydiscCoeff p R

namespace polydiscCoeff

variable {a b n : ℤ} {c c' : Rationalization R}

theorem mono (hc : c ∈ 𝓛 a) (le : a ≤ n) : c ∈ 𝓛 n :=
  Submodule.span_mono (by grind) hc

/-- The modules `𝓛 n = polydiscCoeff p R n` satisfy `𝓛 a * 𝓛 b ⊆ 𝓛 n` if `a + b ≤ n`, so weights
add. -/
theorem mul_mem (hc : c ∈ 𝓛 a) (hc' : c' ∈ 𝓛 b) (le : a + b ≤ n) : c * c' ∈ 𝓛 n := by
  -- It is enough to multiply generators.
  refine Submodule.span_mono ?_ ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul hc hc'))
  rintro _ ⟨u, ⟨v, small, eq⟩, u', ⟨v', small', eq'⟩, rfl⟩
  exact ⟨v + v', by grind, by rw [pow_add, ← smul_mul_smul_comm, eq, eq', one_mul]⟩

theorem eq_zero (hc : c ∈ 𝓛 n) (neg : n < 0) : c = 0 :=
  (Submodule.eq_bot_iff _).1 (Submodule.span_eq_bot.2 (by grind)) c hc

theorem algebraMap_mem (r : R) (nonneg : 0 ≤ n) : algebraMap R 𝕂 r ∈ 𝓛 n := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, by simpa⟩)

/-- A consequence of Legendre's bound `(p - 1) v_p(n!) < n` for `0 < n`. Let `p` be an odd prime,
`R` a `ℤ_(p)`-algebra and `(p - 2) (r - 2) + r ≤ n`; for `r ≤ 2` read this as `r ≤ n`. Then a term
`X ^ α / n!` of degree `n` has weight at least `r`. So the weights in a Taylor series tend to
infinity. -/
theorem mem_of_factorial_mul_eq_one [Fact p.Prime] (odd : p ≠ 2)
    (units : ∀ d : ℕ, ¬p ∣ d → IsUnit (d : R)) {n r : ℕ} (eq : n ! * c = 1)
    (le : (p - 3 + 1) * (r - 2) + r ≤ n) : c ∈ 𝓛 (n - r) := by
  obtain rfl | pos := eq_or_ne n 0
  · exact Submodule.subset_span ⟨0, by simp_all⟩
  -- Write `n! = p ^ v d` with `d` prime to `p`, and let `e = p - 2`.
  let e := p - 3 + 1
  obtain ⟨v, d, prime, split : n ! = p ^ v * d⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd n.factorial_ne_zero p (Fact.out : p.Prime).ne_one
  have legendre : (e + 1) * v < n :=
    calc (e + 1) * v ≤ (p - 1) * multiplicity p n ! :=
          Nat.mul_le_mul (by grind [(Fact.out : p.Prime).two_le])
            ((multiplicity_dvd_iff_le n.factorial_ne_zero).1 ⟨d, split⟩)
      _ < n := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p pos
  have left_over : e * v + r ≤ n := by
    -- For small `r` use Legendre's bound, for large `r` the hypothesis on `n`.
    obtain small | large : r ≤ v + 1 ∨ v ≤ r - 2 := by omega
    · linarith
    · grw [large, le]
  -- So `d c = 1 / p ^ v` is a generator, and `d` is a unit.
  have generator : (d : R) • c ∈ 𝓛 (n - r) :=
    Submodule.subset_span ⟨v, by grind, by simpa [split, Algebra.smul_def, mul_assoc] using eq⟩
  exact (Submodule.smul_mem_iff_of_isUnit _ (units d prime)).1 generator

/-- Let `3 < p`. Up to an element of `R`, multiplication by `p` raises the weight by at least
two. -/
theorem exists_mul_sub_mem (large : 3 < p) (hc : c ∈ 𝓛 n) :
    ∃ r : R, p * (c - algebraMap R 𝕂 r) ∈ 𝓛 (n - 2) := by
  suffices le : 𝓛 n ≤ 1 ⊔ (𝓛 (n - 2)).comap (.mulLeft R (p : 𝕂)) by
    obtain ⟨_, ⟨r, rfl⟩, c, mem, rfl⟩ := Submodule.mem_sup.1 (le hc)
    exact ⟨r, by simpa [Algebra.algebraMap_eq_smul_one] using mem⟩
  refine Submodule.span_le.2 ?_
  rintro u ⟨_ | v, le, eq⟩
  · -- The generator `1` lies in `R`.
    exact Submodule.mem_sup_left ⟨1, by simpa using eq.symm⟩
  · -- The generator `1 / p ^ (v + 1)` becomes `1 / p ^ v`, and `2 ≤ p - 2`.
    exact Submodule.mem_sup_right (Submodule.subset_span
      ⟨v, by grind, by simpa [pow_succ, mul_assoc] using eq⟩)

end polydiscCoeff

/-! ### The ring -/

open polydiscCoeff

theorem MvPowerSeries.coeff_mul_mem {M : Submodule R 𝕂} {f g : MvPowerSeries σ 𝕂} {α}
    (mem : ∀ β γ, β + γ = α → coeff β f * coeff γ g ∈ M) : coeff α (f * g) ∈ M := by
  classical
  rw [coeff_mul]
  exact sum_mem fun q eq ↦ mem q.1 q.2 (by simpa using eq)

variable [Fintype σ]

variable (p σ R) in
open Pointwise in
/-- The ring of the polydisc `|X| ^ (p - 2) ≤ |p|`, an algebra over `R⟦X⟧`: the power series over
`R ⊗ ℚ` whose terms `a X ^ α / p ^ v`, with `a ∈ R`, have weights `|α| - (p - 2) v` that are
nonnegative and tend to infinity, that is, only finitely many are below each `m`. For `R = ℤ_p`
these are the series that converge on the polydisc and are bounded by one there; for a `ℚ`-algebra
`R` these are all series. -/
def polydiscRing : Subalgebra (MvPowerSeries σ R) (MvPowerSeries σ 𝕂) where
  carrier := {f | (∀ α, coeff α f ∈ 𝓛 α.degree) ∧
    ∀ m : ℕ, {α | coeff α f ∉ 𝓛 (α.degree - m)}.Finite}
  algebraMap_mem' _ := ⟨fun _ ↦ algebraMap_mem _ (by simp), fun m ↦
    (Finsupp.finite_of_degree_lt m).subset fun _ light ↦ by simpa using mt (algebraMap_mem _) light⟩
  add_mem' := fun ⟨hf, few⟩ ⟨hg, few'⟩ ↦ ⟨fun α ↦ add_mem (hf α) (hg α), fun m ↦
    ((few m).union (few' m)).subset fun α ↦ by grind [add_mem]⟩
  mul_mem' := by
    -- Weights add. So an exponent of weight below `m` in `f g` is a sum of such exponents of `f`,
    -- `g`.
    rintro f g ⟨hf, few⟩ ⟨hg, few'⟩
    refine ⟨fun α ↦ coeff_mul_mem fun β γ _ ↦ mul_mem (hf β) (hg γ) (by grind), fun m ↦ ?_⟩
    refine ((few m).add (few' m)).subset fun α light ↦ ?_
    obtain ⟨β, γ, rfl, product⟩ : ∃ β γ, β + γ = α ∧ coeff β f * coeff γ g ∉ 𝓛 (α.degree - m) := by
      simpa using mt coeff_mul_mem light
    exact Set.add_mem_add (fun heavy ↦ product (mul_mem heavy (hg γ) (by grind)))
      fun heavy ↦ product (mul_mem (hf β) heavy (by grind))

namespace polydiscRing

local notation "𝓤" => polydiscRing p σ R

instance : IsScalarTower R (MvPowerSeries σ R) (MvPowerSeries σ 𝕂) :=
  .of_algebraMap_eq fun _ ↦ by simp [algebraMap_apply'', MvPowerSeries.algebraMap_apply]

@[simp high] theorem coe_algebraMap_series (g : MvPowerSeries σ R) :
    (algebraMap _ 𝓤 g).1 = map (algebraMap R 𝕂) g := rfl

@[simp high] theorem coe_algebraMap (a : R) : (algebraMap R 𝓤 a).1 = C (algebraMap R 𝕂 a) :=
  MvPowerSeries.algebraMap_apply

@[simp] theorem algebraMap_C (a : R) :
    algebraMap (MvPowerSeries σ R) 𝓤 (C a) = algebraMap R 𝓤 a := rfl

variable (p R) in
/-- The coordinate `X i` on the polydisc. -/
def var (i : σ) : 𝓤 := algebraMap (MvPowerSeries σ R) 𝓤 (X i)

@[simp] theorem coe_var (i : σ) : (var p R i).1 = X i := map_X ..

variable (p σ R) in
/-- The ideal `(X)` generated by the coordinates. -/
abbrev vars : Ideal 𝓤 := .span (.range (var p R))

local notation "𝔪" => vars p σ R

theorem vars_le_comap_iff {u : 𝓤 →+* A} : 𝔪 ≤ J.comap u ↔ ∀ i, u (var p R i) ∈ J :=
  Ideal.span_le.trans Set.range_subset_iff

/-- A criterion for a series `g` to lie in the ring of the polydisc. Let all terms of `f` have
weight at least `m`, and let `s` be an injective map of exponents. It suffices that
the term of `g` at `α` have weight at least `n` whenever the term of `f` at `s α` has weight at
least `m + n`. -/
theorem mem_of_weight_le (f : 𝓤) (weight : ∀ α, coeff α f.1 ∈ 𝓛 (α.degree - m))
    {g : MvPowerSeries σ 𝕂} {s : (σ →₀ ℕ) → σ →₀ ℕ} (injective : s.Injective)
    (loss : ∀ α (n : ℕ), coeff (s α) f.1 ∈ 𝓛 ((s α).degree - (m + n : ℕ)) →
      coeff α g ∈ 𝓛 (α.degree - n)) : g ∈ 𝓤 := by
  refine ⟨fun α ↦ ?_, fun n ↦ ?_⟩
  · -- The weights of `g` are nonnegative, as those of `f` are at least `m`.
    simpa using loss α 0 (weight (s α))
  · -- Only finitely many are below `n`, as only finitely many of `f` are below `m + n`.
    exact ((f.2.2 (m + n)).preimage injective.injOn).subset fun α ↦ mt (loss α n)

/-- A function on the polydisc lies in `(X) ^ m` if and only if all its terms have weight at least
`m`: each is `a X ^ α / p ^ v` with `m ≤ |α| - (p - 2) v`. -/
theorem mem_pow_iff {f : 𝓤} : f ∈ 𝔪 ^ m ↔ ∀ α, coeff α f.1 ∈ 𝓛 (α.degree - m) := by
  induction m generalizing f with
  | zero => simpa using f.2.1
  | succ m ih =>
    constructor
    · -- The coordinates have weight one.
      intro mem α
      obtain ⟨g, hg, rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum ..).1 mem
      have one (i γ) : coeff γ (X i : MvPowerSeries σ 𝕂) ∈ 𝓛 (γ.degree - 1) := by
        classical
        simpa +contextual [coeff_X, ite_mem] using fun _ ↦ algebraMap_mem (1 : R) le_rfl
      have product (i) : coeff α ((g i).1 * X i) ∈ 𝓛 (α.degree - (m + 1)) :=
        coeff_mul_mem fun β γ _ ↦ mul_mem (ih.1 (hg i) β) (one i γ) (by grind)
      simpa [Finsupp.sum] using sum_mem fun i _ ↦ product i
    · -- Division by a coordinate lowers the weight by one.
      intro weight
      have zero : constantCoeff f.1 = 0 := eq_zero (weight 0) (by grind)
      obtain ⟨g, sum, cases⟩ := f.1.exists_eq_C_add_sum_mul_X
      have shift {i α n} (mem : coeff (α + .single i 1) f.1 ∈ 𝓛 n) : coeff α (g i) ∈ 𝓛 n := by
        obtain eq | eq := cases i α <;> simp [eq, mem]
      have g_mem (i) : g i ∈ 𝓤 :=
        mem_of_weight_le f weight (add_left_injective _) fun α n mem ↦ shift (mono mem (by simp))
      have small (i) : ⟨g i, g_mem i⟩ ∈ 𝔪 ^ m := ih.2 fun α ↦ shift (mono (weight _) (by simp))
      obtain rfl : ∑ i, ⟨g i, g_mem i⟩ * var p R i = f :=
        Subtype.ext (by simpa [zero] using sum.symm)
      exact sum_mem fun i _ ↦ Ideal.mul_mem_mul (small i) Ideal.mem_span_range_self

/-- A function that is a linear form in the coordinates modulo `(X) ^ 2` lies in `(X)`. -/
theorem mem_vars_of_sub_sum_mem {f : 𝓤} {c : σ → 𝓤} (mem : f - ∑ s, var p R s * c s ∈ 𝔪 ^ 2) :
    f ∈ 𝔪 :=
  (Submodule.sub_mem_iff_left _ (sum_mem fun _ _ ↦ Ideal.mul_mem_right _ _
    Ideal.mem_span_range_self)).1 (Ideal.pow_le_self two_ne_zero mem)

/-- A series over `R` is congruent to its constant term modulo `(X)`. -/
theorem algebraMap_sub_mem (g : MvPowerSeries σ R) :
    algebraMap _ 𝓤 g - algebraMap R 𝓤 g.constantCoeff ∈ 𝔪 :=
  eqModIdeal_comp_constantCoeff rfl ((vars_le_comap_iff (u := .id 𝓤)).1 le_rfl) g

/-- Let `3 < p`. For each function `f` on the polydisc there is a series `g` over `R` with
`p (f - g) ∈ (X) ^ 2`. -/
theorem exists_mul_sub_mem_sq (large : 3 < p) (f : 𝓤) :
    ∃ g : MvPowerSeries σ R, p * (f - algebraMap _ 𝓤 g) ∈ 𝔪 ^ 2 := by
  choose g weight using fun α ↦ exists_mul_sub_mem large (f.2.1 α)
  exact ⟨g, mem_pow_iff.2 fun α ↦ by simpa [← nsmul_eq_mul] using! weight α⟩

/-- The polynomials over `K` that lie in the ring of the polydisc are `(X)`-adically dense in it. -/
theorem exists_sub_mem_pow (f : 𝓤) (m : ℕ) :
    ∃ (Q : MvPolynomial σ 𝕂) (mem : ↑Q ∈ 𝓤), f - ⟨Q, mem⟩ ∈ 𝔪 ^ m := by
  -- Let `Q` be the sum of the finitely many terms of `f` of weight below `m`.
  classical
  let Q := truncFinset 𝕂 (f.2.2 m).toFinset f.1
  have coeff_Q (α) : Q.coeff α = if coeff α f.1 ∈ 𝓛 (α.degree - m) then 0 else coeff α f.1 := by
    simp [Q, coeff_truncFinset]
  -- Each term of `Q` is a term of `f` or zero, and `f - Q` consists of the other terms.
  have mem : ↑Q ∈ 𝓤 := mem_of_weight_le (m := 0) f (by simpa using f.2.1)
    Function.injective_id (by simp +contextual [coeff_Q, ite_mem])
  refine ⟨Q, mem, mem_pow_iff.2 fun α ↦ ?_⟩
  by_cases heavy : coeff α f.1 ∈ 𝓛 (α.degree - m) <;> simp [coeff_Q, heavy]

/-- The ring is `(X)`-adically complete: in a Cauchy sequence each coefficient becomes constant. -/
instance : IsAdicComplete 𝔪 𝓤 where
  haus' f small := Subtype.ext <| ext fun α ↦
    eq_zero (mem_pow_iff.1 (by simpa [SModEq.zero] using small (α.degree + 1)) α) (by simp)
  prec' f cauchy := by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_pow_iff] at cauchy ⊢
    let c : MvPowerSeries σ 𝕂 := fun α ↦ coeff α (f (α.degree + 1)).1
    have near (m : ℕ) (α) : coeff α ((f m).1 - c) ∈ 𝓛 (α.degree - m) := by
      obtain le | le := le_total m (α.degree + 1)
      · exact cauchy le α
      · have same : coeff α (c - (f m).1) = 0 := eq_zero (cauchy le α) (by simp)
        exact sub_mem_comm_iff.1 (Set.mem_of_eq_of_mem same (zero_mem _))
    have mem : c ∈ 𝓤 := ⟨fun α ↦ (f _).2.1 α, fun m ↦ ((f m).2.2 m).subset fun α ↦
      mt fun heavy ↦ by simpa using sub_mem heavy (near m α)⟩
    exact ⟨⟨c, mem⟩, near⟩

instance : IsAddTorsionFree 𝓤 := Subtype.val_injective.isAddTorsionFree (𝓤).val.toAddMonoidHom

/-- The ideal `(X)` has convergent divided powers, as division by `p` lowers weights by `p - 2`. -/
instance [NeZero p] : ConvergentDividedPowers p 𝔪 where
  pow_le f mem := by
    obtain ⟨u, hu⟩ : ∃ u : 𝕂, p • u = 1 := by simpa using (IsUnit.natCast p).exists_right_inv
    have inverse : u ∈ 𝓛 (p - 3 + 1 : ℕ) := Submodule.subset_span ⟨1, by simp, by rwa [pow_one]⟩
    have quotient : C u * f.1 ∈ 𝓤 := mem_of_weight_le f (mem_pow_iff.1 mem) Function.injective_id
      fun α n mem ↦ by simpa using mul_mem inverse mem (by grind)
    have multiple : f.1 = (p : MvPowerSeries σ 𝕂) * (C u * f.1) := by
      simp [← nsmul_eq_mul, ← smul_mul_assoc, ← map_nsmul, hu]
    exact Ideal.mem_span_singleton.2 ⟨⟨_, quotient⟩, Subtype.ext multiple⟩

/-! ### Values -/

open ConvergentDividedPowers

section

/-- **Values are unique.** Let `A` be torsion free and `J`-adically separated. A homomorphism from
the ring of the polydisc to `A` that sends the coordinates into `J` is determined by its values on
the constants and the coordinates. -/
theorem ringHom_ext [IsAddTorsionFree A] [IsHausdorff J A] {u u' : 𝓤 →+* A} (le : 𝔪 ≤ J.comap u)
    (consts : ∀ a, u' (algebraMap R 𝓤 a) = u (algebraMap R 𝓤 a))
    (vars : ∀ i, u' (var p R i) = u (var p R i)) : u' = u := by
  -- The maps are continuous and agree on the series over `R`.
  have le' : 𝔪 ≤ J.comap u' := by simpa only [vars_le_comap_iff, vars] using le
  let ι := algebraMap (MvPowerSeries σ R) 𝓤
  have integral : u'.comp ι = u.comp ι :=
    ringHom_ext_of_isHausdorff (RingHom.ext consts) vars (vars_le_comap_iff.1 le')
  -- So they agree on a polynomial `g` near `f`, which has a multiple `d g` over `R`.
  refine DFunLike.coe_injective (IsHausdorff.funext' J fun (m : ℕ) f ↦ Ideal.Quotient.eq.2 ?_)
  obtain ⟨Q, mem, close⟩ := exists_sub_mem_pow f m
  set g : 𝓤 := ⟨Q, mem⟩
  obtain ⟨_, ⟨d, hd, rfl⟩, Q₀, clear⟩ := Q.exists_map_eq_smul (Algebra.algebraMapSubmonoid R ℤ⁰)
  have eq : ι Q₀ = d • g := Subtype.ext <| MvPowerSeries.ext fun α ↦ by
    simpa [ι, g, Int.cast_smul_eq_zsmul, -zsmul_eq_mul] using! congr(($clear).coeff α)
  have regular : (d : A) ∈ A⁰ := algebraMapSubmonoid_int_le_nonZeroDivisors ⟨d, hd, rfl⟩
  have same : u' g = u g := (mul_cancel_left_mem_nonZeroDivisors regular).1 <| by
    simpa [eq] using congr($integral Q₀)
  simpa [same] using sub_mem (Ideal.map_mem_pow le' close) (Ideal.map_mem_pow le close)

variable [ConvergentDividedPowers p J] (x : R →+* A) {ε : σ → A} (mem : ∀ i, ε i ∈ J)
include mem

/-- Let `J` have convergent divided powers (`ConvergentDividedPowers`), and let all terms of the
polynomial `Q` over `K` have weight at least `m` (see `polydiscCoeff`). Map the coefficients of `Q`
to `A ⊗ ℚ` by the extension of `x : R → A`, and substitute elements `ε i` of `J` for the `X i`.
The result lies in the image of `J ^ m`. -/
theorem eval₂_mem_map_pow {Q : MvPolynomial σ 𝕂} (weight : ∀ α, Q.coeff α ∈ 𝓛 (α.degree - m)) :
    Q.eval₂ x.rationalize (algebraMap A _ ∘ ε) ∈
      Submodule.map (Algebra.linearMap A (Rationalization A)) (J ^ m) := by
  rw [MvPolynomial.eval₂_eq']
  refine sum_mem fun α _ ↦ ?_
  have coefficient := weight α
  generalize Q.coeff α = c at coefficient
  induction coefficient using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h h' => simpa only [map_add, add_mul] using add_mem h h'
  | smul a _ _ h => simpa [Algebra.smul_def, mul_assoc] using Submodule.smul_mem _ (x a) h
  | mem c generator =>
    -- For a term `X ^ α / p ^ v` write `ε ^ α = p ^ v γ` with `γ ∈ J ^ m`.
    obtain ⟨v, le, eq⟩ := generator
    have power : ∏ i, J ^ α i ≤ .span {(p : A) ^ v} * J ^ m := by
      grw [Finset.prod_pow_eq_pow_sum, ← Ideal.span_singleton_pow, ← pow_le (p := p) (J := J),
        ← pow_mul, ← pow_add]
      exact Ideal.pow_le_pow_right (by grind [Finsupp.degree_eq_sum])
    obtain ⟨γ, hγ, divided : p ^ v * γ = ∏ i, ε i ^ α i⟩ := Ideal.mem_span_singleton_mul.1
      (power (Ideal.prod_mem_prod fun i _ ↦ Ideal.pow_mem_pow (mem i) _))
    refine ⟨γ, hγ, ?_⟩
    calc algebraMap A _ γ = x.rationalize (p ^ v • c) * algebraMap A _ γ := by simp [eq]
      _ = x.rationalize c * algebraMap A _ (p ^ v * γ) := by simp [mul_left_comm, mul_assoc]
      _ = _ := by simp [divided]

variable (p) in
/-- **Values exist.** Let `A` be torsion free and complete for an ideal `J` with convergent divided
powers. For a homomorphism `x : R → A` and elements `ε i` of `J`, there is a homomorphism from the
ring of the polydisc to `A` that extends `x`, sends `X i` to `ε i`, and so maps `(X)` into `J`. -/
theorem exists_eval [IsAddTorsionFree A] [IsAdicComplete J A] :
    ∃ u : 𝓤 →+* A, 𝔪 ≤ J.comap u ∧ u.comp (algebraMap R 𝓤) = x ∧ ∀ i, u (var p R i) = ε i := by
  -- The polynomials in the ring form a dense subring `P`.
  let P := (𝓤).toSubring.comap MvPolynomial.coeToMvPowerSeries.ringHom
  let incl : P →+* 𝓤 := RingHom.restrict _ _ _ fun _ ↦ id
  have dense (m : ℕ) (f : 𝓤) : ∃ Q, f - incl Q ∈ 𝔪 ^ m := Subtype.exists.2 (exists_sub_mem_pow f m)
  -- Their values at `ε`, taken in `F = A ⊗ ℚ`, lie in `A`. This gives a map `v : P → A`.
  let F := Rationalization A
  have injective : Function.Injective (algebraMap A F) := IsRationalization.injective A
  let eval := MvPolynomial.eval₂Hom (x.rationalize : 𝕂 →+* F) (algebraMap A F ∘ ε)
  have values {m : ℕ} {Q : P} (order : incl Q ∈ 𝔪 ^ m) : ∃ c ∈ J ^ m, algebraMap A F c = eval Q :=
    eval₂_mem_map_pow x mem (mem_pow_iff.1 order)
  obtain ⟨v, value : ∀ Q : P, algebraMap A F (v Q) = eval Q⟩ :=
    RingHom.exists_comp_eq_of_forall_mem_range injective (eval.comp P.subtype) fun Q ↦
      (values (m := 0) (by simp)).imp fun _ ↦ (·.2)
  -- The map `v` is continuous, so it extends.
  have small (m : ℕ) (Q : P) (order : incl Q ∈ 𝔪 ^ m) : v Q ∈ J ^ m := by
    obtain ⟨c, c_mem, eq⟩ := values order
    rwa [injective ((value Q).trans eq.symm)]
  obtain ⟨u, rfl : u.comp incl = v⟩ := incl.exists_extension_of_dense v dense small
  -- The constants and the variables are polynomials.
  have polynomial (f : 𝓤) (Q : MvPolynomial σ 𝕂) (eq : f.1 = Q) :
      algebraMap A F (u f) = eval Q := by
    have mem : Q ∈ P := eq.subst f.2
    rw [show f = incl ⟨Q, mem⟩ from Subtype.ext eq]
    exact value _
  have constants (a) : u (algebraMap R 𝓤 a) = x a :=
    injective (by simpa [eval] using polynomial _ (.C (algebraMap R 𝕂 a)) (by simp))
  have vars (s) : u (var p R s) = ε s :=
    injective (by simpa [eval] using polynomial _ (.X s) (by simp))
  exact ⟨u, vars_le_comap_iff.2 (by simpa only [vars]), RingHom.ext constants, vars⟩

end

/-! ### Solutions of differential equations -/

variable {j : R →+* F} {G : MvPowerSeries σ F}

omit [Algebra ℚ F] in
/-- Let the matrix `G` of series over `F` satisfy `G(0) = 1` and `∂ G / ∂ X i = Ω i * G`, and let
the `Ω i` and `A` be matrices of series over `R`. Then the entries of `A G` have the form
`∑ a_α X ^ α / α!` with `a_α ∈ j(R)`. -/
theorem factorial_smul_coeff_mul_mem {n : ℕ} {G : Matrix (Fin n) (Fin n) (MvPowerSeries σ F)}
    {Ω : σ → Matrix (Fin n) (Fin n) (MvPowerSeries σ R)} (start : G.map constantCoeff = 1)
    (system : ∀ i, G.map (pderiv i) = (Ω i).map (map j) * G)
    (A : Matrix (Fin n) (Fin n) (MvPowerSeries σ R)) (k l : Fin n) (α : σ →₀ ℕ) :
    (∏ i, (α i)!) • coeff α ((A.map (map j) * G) k l) ∈ j.range := by
  -- Induct on `α`, for all `A` at once.
  induction α using Finsupp.induction_add_single_one generalizing A with
  | zero =>
    have value (s) : constantCoeff (G s l) = if s = l then 1 else 0 := congr($start s l)
    simp [Matrix.mul_apply, value]
  | add_single α i ih =>
    -- The derivative `∂ / ∂ X i` shifts the `a_α` by one in the direction `i`, and it takes
    -- `A G` to a matrix of the same form.
    have leibniz : (A.map (map j) * G).map (pderiv i) =
        (A.map (pderiv i) + A * Ω i).map (map j) * G := by
      simp [Derivation.matrix_map_mul, system, Matrix.map_add, add_mul, mul_assoc, pderiv_map,
        Function.comp_def]
    rw [← factorial_smul_coeff_pderiv, ← Matrix.map_apply (f := pderiv i), leibniz]
    exact ih _

variable [Fact p.Prime] (odd : p ≠ 2) (units : ∀ d : ℕ, ¬p ∣ d → IsUnit (d : R))
  (injective : Function.Injective j)
include odd units injective

/-- **Taylor series converge on the polydisc.** Let `p` be an odd prime, and regard the
`ℤ_(p)`-algebra `R` as a subring of the `ℚ`-algebra `F` through `j`. A series `G = ∑ a_α X ^ α / α!`
with `a_α ∈ R` comes from a function `f` on the polydisc. If `G` agrees with a series `g` over `R`
in the degrees below two, then `f ≡ g` modulo `(X) ^ 2` in the ring of the polydisc. -/
theorem exists_map_eq (integral : ∀ α, (∏ i, (α i)!) • coeff α G ∈ j.range) :
    ∃ f : 𝓤, map j.rationalize f.1 = G ∧
      ∀ g, G - map j g ∈ idealOfVars σ F ^ 2 → f - algebraMap _ 𝓤 g ∈ 𝔪 ^ 2 := by
  -- As `α!` divides `|α|!`, the coefficients are fractions `a α / |α|!`.
  have cleared (α : σ →₀ ℕ) : α.degree ! • coeff α G ∈ j.range := by
    obtain ⟨c, eq⟩ := Nat.prod_factorial_dvd_factorial_sum .univ α
    rw [α.degree_eq_sum, eq, mul_nsmul]
    exact nsmul_mem (integral α) c
  choose a eq using cleared
  -- Read `G` as a series `f` over `K`, with `u n = 1 / n!`.
  choose u inverse using fun n : ℕ ↦ show ∃ u : 𝕂, n ! * u = 1 from
    (IsUnit.natCast_factorial_of_algebra ℚ n).exists_right_inv
  let f : MvPowerSeries σ 𝕂 := fun α ↦ a α • u α.degree
  have series (α) : j.rationalize (coeff α f) = coeff α G :=
    calc j.rationalize (a α • u α.degree)
      _ = j.rationalize (α.degree ! * u α.degree) * coeff α G := by
          simp [Algebra.smul_def, eq, mul_right_comm]
      _ = coeff α G := by rw [inverse, map_one, one_mul]
  -- By Legendre's bound the terms of large degree have weight at least `r`.
  have weight (r) (α : σ →₀ ℕ) (le : (p - 3 + 1) * (r - 2) + r ≤ α.degree) :
      coeff α f ∈ 𝓛 (α.degree - r) :=
    Submodule.smul_mem _ _ (mem_of_factorial_mul_eq_one odd units (inverse _) le)
  -- So the weights are nonnegative, and the terms of weight below `m` have bounded degree.
  have f_mem : f ∈ 𝓤 := ⟨fun α ↦ by simpa using weight 0 α (by simp), fun m ↦
    (Finsupp.finite_of_degree_lt _).subset fun α light ↦ not_le.1 (mt (weight m α) light)⟩
  refine ⟨⟨f, f_mem⟩, ext series, fun g order ↦ mem_pow_iff.2 fun α ↦ ?_⟩
  change coeff α f - algebraMap R 𝕂 (coeff α g) ∈ 𝓛 (α.degree - 2)
  obtain lt | ge := lt_or_ge α.degree 2
  · -- Below the degree two the difference has no terms.
    have same : coeff α f = algebraMap R 𝕂 (coeff α g) := j.rationalize_injective injective <| by
      simpa [series, sub_eq_zero] using mem_idealOfVars_pow_iff.1 order α lt
    simp [same]
  · -- From there on both series have weight at least two.
    exact sub_mem (weight 2 α ge) (algebraMap_mem _ (by omega))

open Matrix in
/-- **The fundamental solution.** Let `p` be an odd prime, and regard the `ℤ_(p)`-algebra `R` as a
subring of the `ℚ`-algebra `F` through `j`. Let the matrix `G` of series over `F` satisfy `G(0) = 1`
and `∂ G / ∂ X i = Ω i * G`, where the `Ω i` are matrices of series over `R`. Then `G` is the series
of an invertible matrix `Z` of functions on the polydisc, and `Z ≡ 1 + ∑ X s • Ω s (0)` modulo
`(X) ^ 2`. -/
theorem exists_fundamentalSolution {n : ℕ} {G : Matrix (Fin n) (Fin n) (MvPowerSeries σ F)}
    {Ω : σ → Matrix (Fin n) (Fin n) (MvPowerSeries σ R)} (start : G.map constantCoeff = 1)
    (system : ∀ i, G.map (pderiv i) = (Ω i).map (MvPowerSeries.map j) * G) :
    ∃ Z : GL (Fin n) 𝓤, (∀ k l, .map j.rationalize (Z.1 k l).1 = G k l) ∧
      ∀ k l, (Z.1 - 1) k l - ∑ s, var p R s * algebraMap R 𝓤 (Ω s k l).constantCoeff ∈ 𝔪 ^ 2 := by
  -- The entries of `G` are Taylor series, so they come from functions `M k l`.
  classical
  choose M series near using fun k l ↦ exists_map_eq odd units injective (G := G k l) fun α ↦ by
    simpa using factorial_smul_coeff_mul_mem start system 1 k l α
  replace start (k l) : constantCoeff (G k l) = if k = l then 1 else 0 := congr($start k l)
  replace system (i k l) : pderiv i (G k l) = ∑ s, .map j (Ω i k s) * G s l :=
    congr($(system i) k l)
  -- The equation gives the linear part.
  have linear (k l) : (of M - 1) k l - ∑ s, var p R s * algebraMap R 𝓤 (Ω s k l).constantCoeff ∈
      𝔪 ^ 2 := by
    have order : G k l - .map j (C (if k = l then 1 else 0) +
        ∑ s, X s * C (Ω s k l).constantCoeff) ∈ idealOfVars σ F ^ 2 := by
      simp [mem_idealOfVars_pow_succ_iff_pderiv_mem, start, system, pderiv_X,
        Pi.single_apply, apply_ite j, -MonoidWithZeroHom.map_ite_one_zero]
    simpa [Matrix.one_apply, sub_sub, var] using near k l _ order
  -- The matrix is `1` modulo `(X)`, so it is invertible.
  have unit : IsUnit (of M) := isUnit_of_sub_mem (IsAdicComplete.le_jacobson 𝔪) (κ := 1)
    fun k l ↦ mem_vars_of_sub_sum_mem (linear k l)
  exact ⟨unit.unit, series, linear⟩

end polydiscRing
