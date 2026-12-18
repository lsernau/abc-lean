import Lib.Polynomial.Homogeneous.Basic
import Lib.Valuation.Divisorial.Krull
import Lib.Valuation.Inertia.Field
import Lib.Elimination.Root.Bound
import Lib.Elimination.Root.PrimitiveElement
import Lib.Padic.Place.Basic
import Lib.Valuation.AbsoluteValue.NormedAlgClosed
import Lib.Polynomial.Homogeneous.Direction
import Lib.Polynomial.Homogeneous.Homogenize
import Lib.Complex.Variety.Domination
import Lib.Complex.Variety.Generic
import Lib.Elimination.Integral.Growth
import Lib.NumberField.Place.Degree
import Lib.Valuation.AbsoluteValue.ValuativeCriteria

/-!
# Domination: a test at the complex points of the ring, and common denominators

Let `R` be a commutative ring and `b` a family in `R`, and put `‖b‖ = max |b i|`. The family `b`
*dominates* `a` in degree `k` at *cost* `e` (`IntegrallyDominates`) if `|a| ≤ ‖b‖ ^ k` at all
valuations and `|a| ≤ 2 ^ e ‖b‖ ^ k` at all complex points. Determinants of dominated elements are
dominated (`IntegrallyDominates.det`). Let `b` be finite and let the first bound hold. If `R` is
a domain of finite type over `ℂ`, it suffices to test the second bound at the points of `R`, because
every complex point of the cone is a limit of embeddings (`IntegrallyDominates.of_forall_norm_le`).
Here a complex point of `R` is any ring homomorphism `R → ℂ`, whether `ℂ`-linear or not.

A family `a` in a `ℂ`-algebra is *dominated up to a small denominator*
(`IntegrallyDominatesUpToDenominator`) if it is dominated after multiplication by one nonzero
algebraic integer with conjugates at most `2 ^ e`. Costs and degrees add in products, and an `m`-th
root divides them by `m`, since one can take a root of the denominator. In the same way bounds for
the elementary symmetric functions of a multiset, raised to about the same degree, give bounds for
its members (`of_esymm_pow`). These bounds are applied to automorphic forms and their derivatives in
`New.Period.Translates.AuxiliaryForms`.
-/

namespace Size

variable {κ ι R : Type} [CommRing R] {e e' k l : ℕ} {b : κ → R}

/-! ### Determinants and monomials -/

/-- If `b` dominates the entries in the `j`-th column of an `n × n` matrix in degree `k j` at cost
`e`, and `n ≤ 2 ^ e'`, then it dominates the determinant in degree `∑ k j` at cost `n (e + e')`. -/
theorem IntegrallyDominates.det [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R} {k : ι → ℕ}
    (h : ∀ i j, IntegrallyDominates e (k j) b (M i j)) (card_le : Fintype.card ι ≤ 2 ^ e') :
    IntegrallyDominates (Fintype.card ι * (e + e')) (∑ j, k j) b M.det := by
  rw [Matrix.det_apply', mul_add]
  refine .sum ?_ fun σ _ => ?_
  · grw [Finset.card_univ, Fintype.card_perm, Nat.factorial_le_pow, pow_mul', ← card_le]
  · have sign : IntegrallyDominates 0 0 b (Equiv.Perm.sign σ : ℤ) := .intCast (by simp)
    simpa using sign.mul (.prod (I := .univ) fun i _ => h (σ i) i)

open Pointwise in
/-- A family dominates the products of `k` of its members in degree `k`. -/
theorem IntegrallyDominates.of_mem_pow {x : R} (mem : x ∈ Set.range b ^ k) :
    IntegrallyDominates 0 k b x := by
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.1 mem
  simpa using prod (I := .univ) fun j _ => Set.forall_mem_range.2 (self b) _ (hf j)

/-! ### Bounds at the complex points -/

section Points

open Set Polynomial

variable [Fintype κ] {a : R} {C : ℝ}

/-- The bound `|a| ≤ C ‖b‖ ^ k` at all complex points is homogeneous: it passes from `a` and the
`b i` in `R` to `a X ^ k` and the `b i X` in `R[X]`. -/
theorem norm_monomial_le (bound : ∀ ψ : R →+* ℂ, ‖ψ a‖ ≤ C * ‖ψ ∘ b‖ ^ k) (ψ : R[X] →+* ℂ) :
    ‖ψ (monomial k a)‖ ≤ C * ‖ψ ∘ monomial 1 ∘ b‖ ^ k := by
  have value (n u) : ψ (monomial n u) = ψ X ^ n * ψ.comp Polynomial.C u := by
    rw [← C_mul_X_pow_eq_monomial, mul_comm, map_mul, map_pow, ψ.comp_apply]
  have scaled : ψ ∘ monomial 1 ∘ b = ψ X • (ψ.comp Polynomial.C ∘ b) :=
    funext fun i ↦ by simpa using! value 1 (b i)
  grw [value, norm_mul, norm_pow, bound, scaled, norm_smul, mul_pow, mul_left_comm]

variable [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]

open Cardinal in
/-- Let `x = (x₀, x')` be a tuple in a domain of finite type over `ℂ`. A bound `|x₀| ≤ C ‖x'‖ ^ k`
under all ring homomorphisms to `ℂ`, whether `ℂ`-linear or not, holds at each complex tuple that
satisfies the integer equations of `x`. -/
theorem _root_.SpecializesOver.norm_le {x : Option κ → R} {v : Option κ → ℂ}
    (specialises : SpecializesOver ℤ x v)
    (bound : ∀ ψ : R →+* ℂ, ‖ψ (x none)‖ ≤ C * ‖ψ ∘ x ∘ some‖ ^ k) :
    ‖v none‖ ≤ C * ‖v ∘ some‖ ^ k := by
  -- The ring `R` has at most continuum many elements, so it has an embedding `j` in `ℂ`.
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  have card_le : #R ≤ 𝔠 := by
    obtain ⟨n, π, onto⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℂ)).1 ‹_›
    grw [mk_le_of_surjective onto, MvPolynomial.cardinalMk_le_max]
    simp [aleph0_le_continuum, (nat_lt_continuum n).le]
  obtain ⟨j, injective⟩ : ∃ j : R →+* ℂ, Function.Injective j :=
    Complex.exists_ringHom_injective_of_mk_le_continuum card_le
  -- The bound defines a closed set `Z`. It contains the conjugates of `j ∘ x`, so their limit `v`.
  let Z := {v : Option κ → ℂ | ‖v none‖ ≤ C * ‖v ∘ some‖ ^ k}
  have generic : SpecializesOver ℤ (j ∘ x) v :=
    .trans (.of_injective x j.toIntAlgHom injective) specialises
  have conjugate_mem (σ : Gal(ℂ/ℚ)) : σ ∘ j ∘ x ∈ Z := bound (σ.toRingHom.comp j)
  have isClosed : IsClosed Z := isClosed_le (by fun_prop) (by fun_prop)
  exact closure_minimal (range_subset_iff.2 conjugate_mem) isClosed
    generic.of_int.mem_closure_conjugates

/-- Let `R` be a domain of finite type over `ℂ`. If `a X ^ k` is integral over `ℤ[b X]` and
`|a| ≤ 2 ^ e ‖b‖ ^ k` under all ring homomorphisms `R → ℂ`, whether `ℂ`-linear or not, then `b`
dominates `a` in degree `k` at cost `e`: the bound holds at all complex points of the integral
closure of `ℤ[b X]`. -/
theorem IntegrallyDominates.of_forall_norm_le (mem : monomial k a ∈ reesClosure b)
    (bound : ∀ ψ : R →+* ℂ, ‖ψ a‖ ≤ 2 ^ e * ‖ψ ∘ b‖ ^ k) : IntegrallyDominates e k b a := by
  refine ⟨⟨_, mem⟩, rfl, fun χ small ↦ ?_⟩
  let p (o : Option κ) : reesClosure b := o.elim ⟨_, mem⟩ (reesClosure.gen b)
  have specialises : SpecializesOver ℤ ((reesClosure b).val ∘ p) (χ ∘ p) :=
    .comp_of_injective p _ Subtype.val_injective χ.toIntAlgHom
  have le_one : ‖(χ ∘ p) ∘ some‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 small
  -- The tuple `p` is `(a X ^ k, b X)`, which inherits the bound.
  calc ‖χ (p none)‖ ≤ 2 ^ e * ‖(χ ∘ p) ∘ some‖ ^ k := specialises.norm_le (norm_monomial_le bound :)
    _ ≤ 2 ^ e := by grw [le_one, one_pow, mul_one]

/-- **Bounded elements are integral.** Let `R` be a domain of finite type over `ℂ`. If
`|a| ≤ C ‖b‖ ^ k` under all ring homomorphisms `R → ℂ`, whether `ℂ`-linear or not, then `a` is
integral over `ℂ[b]`. -/
theorem isIntegral_of_forall_norm_le [Nonempty κ]
    (bound : ∀ ψ : R →+* ℂ, ‖ψ a‖ ≤ C * ‖ψ ∘ b‖ ^ k) :
    IsIntegral (Algebra.adjoin ℂ (range b)) a := by
  -- Some form `Q` vanishes at `y = (a, b ^ k)` but not at `v = (1, 0)`.
  let v : Option κ → ℂ := (·.elim 1 0)
  let y : Option κ → R := (·.elim a (b · ^ k))
  obtain ⟨n, Q, form, root, ne⟩ : ∃ n, ∃ Q : MvPolynomial (Option κ) ℤ,
      Q.IsHomogeneous n ∧ Q.aeval y = 0 ∧ Q.aeval v ≠ 0 := by
    -- Otherwise `v` lies on the cone over `y`, although it violates the bound.
    by_contra! vanish
    have on_cone : SpecializesOver ℤ (monomial 1 <| y ·) v := fun P root ↦ by
      have part (n) : (P.homogeneousComponent n).aeval y = 0 := by
        simpa [root] using! (P.coeff_aeval_monomial 1 y n).symm
      rw [← P.sum_homogeneousComponent, map_sum]
      exact Finset.sum_eq_zero fun n _ ↦
        vanish n _ (P.homogeneousComponent_isHomogeneous n) (part n)
    have linear (ψ : R →+* ℂ) : ‖ψ a‖ ≤ C * ‖ψ ∘ (b · ^ k)‖ ^ 1 := by
      simpa [Function.comp_def, pi_norm_pow] using bound ψ
    have le : ‖v none‖ ≤ C * ‖v ∘ some‖ ^ 1 := on_cone.norm_le (norm_monomial_le linear :)
    norm_num [v, Function.comp_def] at le
  -- Over `ℂ`, such a form is monic in `a` up to a scalar, with coefficients in `ℂ[b]`.
  have complex : (Q.map (algebraMap ℤ ℂ)).aeval y = 0 := by rwa [MvPolynomial.aeval_map_algebraMap]
  exact (form.map _).isIntegral_of_eval_ne_zero (by rwa [MvPolynomial.eval_map]) complex
    fun i ↦ pow_mem (Algebra.subset_adjoin (mem_range_self i)) k

end Points

/-! ### Common denominators -/

/-- For `m > 0`, an algebraic integer of size `m * e` (all conjugates are at most `2 ^ (m e)`) has
an `m`-th root that is an algebraic integer of size `e`. -/
theorem IsSmallInteger.exists_pow_eq {d : ℂ} {m : ℕ} (pos : 0 < m)
    (small : IsSmallInteger (m * e) d) : ∃ δ : ℂ, δ ^ m = d ∧ IsSmallInteger e δ := by
  obtain ⟨δ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq d pos
  exact ⟨δ, rfl, .of_pow pos small⟩

/-- The family `a` is *dominated up to a small denominator* by the family `b`: for one nonzero
algebraic integer `d` whose conjugates are at most `2 ^ e`, all `d a i` satisfy
`|d a i| ≤ 2 ^ e ‖b‖ ^ k` at all places, in the sense of `IntegrallyDominates`. For example, the
`a i = b i / 2` qualify with `d = 2` and `e = k = 1`. -/
def IntegrallyDominatesUpToDenominator [Algebra ℂ R] (e k : ℕ) (b : κ → R) (a : ι → R) : Prop :=
  ∃ d : ℂ, d ≠ 0 ∧ IsSmallInteger e d ∧ ∀ i, IntegrallyDominates e k b (d • a i)

namespace IntegrallyDominatesUpToDenominator

variable [Algebra ℂ R] {a a' : ι → R}

/-- A family that is dominated member by member is dominated with the denominator `1`. -/
theorem of_integrallyDominates (h : ∀ i, IntegrallyDominates e k b (a i)) :
    IntegrallyDominatesUpToDenominator e k b a :=
  ⟨1, one_ne_zero, .one, by simpa using h⟩

variable (h : IntegrallyDominatesUpToDenominator e k b a)
include h

theorem mono (le : e ≤ e') : IntegrallyDominatesUpToDenominator e' k b a :=
  h.imp fun _ ⟨ne, small, dominates⟩ => ⟨ne, small.mono le, fun i => (dominates i).mono le⟩

theorem mono_degree (one_mem : 1 ∈ Set.range b) (le : k ≤ l) :
    IntegrallyDominatesUpToDenominator e l b a :=
  h.imp fun _ ⟨ne, small, dominates⟩ => ⟨ne, small, (dominates · |>.mono_degree one_mem le)⟩

/-- In the termwise product of two families that are dominated up to a small denominator, the
degrees add and the costs add. -/
theorem mul (h' : IntegrallyDominatesUpToDenominator e' l b a') :
    IntegrallyDominatesUpToDenominator (e + e') (k + l) b (a * a') :=
  have ⟨d, ne, small, dominates⟩ := h
  have ⟨d', ne', small', dominates'⟩ := h'
  ⟨d * d', mul_ne_zero ne ne', small.mul small',
    fun i => smul_mul_smul_comm d (a i) d' (a' i) ▸ (dominates i).mul (dominates' i)⟩

theorem comp {ι' : Type} (f : ι' → ι) : IntegrallyDominatesUpToDenominator e k b fun i => a (f i) :=
  h.imp fun _ ⟨ne, small, dominates⟩ => ⟨ne, small, fun i => dominates (f i)⟩

/-- If a family is dominated up to a small denominator, raising it to the power `j` multiplies
degree and cost by `j`. -/
theorem pow (j : ℕ) : IntegrallyDominatesUpToDenominator (j * e) (j * k) b fun i => a i ^ j :=
  have ⟨d, ne, small, dominates⟩ := h
  ⟨d ^ j, pow_ne_zero j ne, by simpa using small.pow j,
    fun i => smul_pow d (a i) j ▸ (dominates i).pow j⟩

omit h in
/-- Roots divide degree and cost: the converse of `pow`. -/
theorem of_pow {m : ℕ} (pos : 0 < m)
    (h : IntegrallyDominatesUpToDenominator (m * e) (m * k) b fun i => a i ^ m) :
    IntegrallyDominatesUpToDenominator e k b a := by
  -- Take an `m`-th root `δ` of the common factor.
  obtain ⟨_, ne, power, dominates⟩ := h
  obtain ⟨δ, rfl, small⟩ := power.exists_pow_eq pos
  exact ⟨δ, ne_zero_pow pos.ne' ne, small,
    fun i => .of_pow pos (by simpa only [smul_pow] using dominates i)⟩

omit h in
/-- **Bounds for symmetric functions give bounds for the roots.** Let `1` be a member of `b`, and
let the `u x` be multisets of `n > 0` elements, with elementary symmetric functions `s_j`. The
powers `s_j ^ ⌊n / j⌋`, `0 < j ≤ n`, all have a degree between `n / 2` and `n` in the elements.
Suppose that, up to one denominator, they are at most `(2 ^ e ‖b‖ ^ k) ^ n` at all places, in the
sense of `IntegrallyDominatesUpToDenominator`. Then members `φ x` of the `u x` are at most
`2 ^ (2 e + 1) ‖b‖ ^ (2 k)` in the same sense. -/
theorem of_esymm_pow {n : ℕ} {u : ι → Multiset R} {φ : ι → R} (one_mem : 1 ∈ Set.range b)
    (pos : 0 < n) (card : ∀ x, (u x).card = n) (mem : ∀ x, φ x ∈ u x)
    (h : IntegrallyDominatesUpToDenominator (n * e) (n * k) b fun (x, j) =>
      (u x).esymm j ^ (n / j)) :
    IntegrallyDominatesUpToDenominator (2 * e + 1) (2 * k) b φ := by
  -- Write the given denominator as `δ ^ n`. Each higher power of `δ` serves too.
  obtain ⟨_, ne, power, dominates⟩ := h
  obtain ⟨δ, rfl, small⟩ := power.exists_pow_eq pos
  have raised (x j) {N} (le : n ≤ N) :
      IntegrallyDominates (N * e) (N * k) b (δ ^ N • (u x).esymm j ^ (n / j)) := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' le
    rw [pow_add, mul_smul, Algebra.smul_def, add_mul]
    exact (((small.pow l).map_of_empty _).mul (dominates (x, j))).mono_degree one_mem (by lia)
  -- Take the denominator `δ ^ 2`. The multiples by it have the symmetric functions `δ ^ (2 j) s_j`.
  refine ⟨δ ^ 2, by simp_all [pos.ne'], .mono (small.pow 2) (by omega), fun x => ?_⟩
  refine .of_esymm (fun j ⟨j_pos, le⟩ => ?_) (Multiset.mem_map_of_mem (δ ^ 2 • ·) (mem x))
  -- Their `⌊n / j⌋`-th powers are the case `N = 2 j ⌊n / j⌋`.
  have q_pos : 0 < n / j := Nat.div_pos (by simpa [card] using le) j_pos
  have large : n ≤ n / j * (j * 2) := by nlinarith [n.div_add_mod j, n.mod_lt j_pos]
  have power_eq : ((u x).map (δ ^ 2 • ·)).esymm j ^ (n / j) =
      δ ^ (n / j * (j * 2)) • (u x).esymm j ^ (n / j) := by
    simp only [← Multiset.pow_smul_esymm, smul_pow, pow_mul']
  exact .of_pow q_pos (by simpa only [power_eq, mul_assoc] using raised x j large)

end IntegrallyDominatesUpToDenominator

end Size
