import Lib.CommAlg.Etale.Away
import Lib.Derivation.Generators
import Lib.Curve.Extension.Integral
import Lib.Valuation.Derivation.Coordinates

/-!
# Divisors, repartitions and Riemann–Roch spaces

This file proves the finiteness results on which the Riemann–Roch theorem rests. Let `K/k` be a
separably generated function field of one variable (`IsFunctionField`). A place `P` is given by the
valuation `P.1 f = exp (-ord_P f)` for `f ≠ 0`, so `P.1 f ≤ exp (D P)` means that `f = 0` or
`ord_P f ≥ -D(P)`. The functions with this property at all places form the Riemann–Roch space `L(D)`
(`D.sections`), of dimension `ℓ(D)` (`D.ell`). The repartitions (adeles) `α` with `α_P = 0` or
`ord_P α_P ≥ -D(P)` for each `P` form the space `A(D)` (`D.boundedRepartitions`).

Every place has finite degree, and a nonzero function has finitely many zeros and poles
(`finite_support_ord`). For `D ≤ E` the quotient `A(E) / A(D)` has dimension `deg (E - D)`
(`Divisor.rank_polarParts`), as one sees by adding one place at a time. Since `L(E) / L(D)` embeds
in it and `L(-P) = 0`, every `L(D)` has finite dimension. Riemann–Roch without duality is deduced
from this in `Lib.Curve.Divisor.Riemann`.

Reference: Stichtenoth, Algebraic Function Fields and Codes, 1993, ch. 1; Dedekind, Weber, Theorie
der algebraischen Functionen einer Veränderlichen, 1882.
-/

open IntermediateField Module Polynomial WithZero

noncomputable section

/-- If `n` has finite support, then the formal sum `∑ b, n b • b` has the coefficients `n a`. -/
theorem Finsupp.finsum_single_apply {α M : Type*} [AddCommMonoid M] {n : α → M}
    (hn : n.support.Finite) (a : α) : (∑ᶠ b, single b (n b)) a = n a := by
  have finite : (fun b ↦ single b (n b)).support.Finite := by simpa [Function.support] using hn
  rw [← applyAddHom_apply, AddMonoidHom.map_finsum _ finite, finsum_eq_single _ a] <;> simp_all

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-! ### Spaces and degrees -/

namespace Divisor

variable {D E : Divisor k K} {f g : K}

/-- The space `L(D)` consists of the functions with a pole of order at most `D(P)` at each place
`P`. -/
theorem mem_sections : f ∈ D.sections ↔ ∀ P : Place k K, P.1 f ≤ exp (D P) := Iff.rfl

/-- The constant `1` lies in `L(D)` if and only if `D` is effective. -/
@[simp] theorem one_mem_sections_iff : 1 ∈ D.sections ↔ 0 ≤ D :=
  forall_congr' fun P ↦ by simp [← exp_zero]

/-- If `D ≤ E`, then `L(D) ⊆ L(E)`. -/
theorem sections_mono (hDE : D ≤ E) : D.sections ≤ E.sections :=
  fun _ hf P ↦ (hf P).trans (exp_le_exp.mpr (hDE P))

/-- If `f ∈ L(D)`, then `f ^ n ∈ L(n D)`. -/
theorem pow_mem_sections (hf : f ∈ D.sections) (n : ℕ) : f ^ n ∈ (n • D).sections := fun P ↦ by
  rw [map_pow, Finsupp.smul_apply, exp_nsmul]
  exact pow_le_pow_left' (hf P) n

/-- The product of a function in `L(D)` and a function in `L(E)` lies in `L(D + E)`. -/
theorem mul_mem_sections (hf : f ∈ D.sections) (hg : g ∈ E.sections) :
    f * g ∈ (D + E).sections := by
  intro P
  rw [map_mul, Finsupp.add_apply, exp_add]
  exact mul_le_mul' (hf P) (hg P)

/-- A function in `L(D)` that does not have order exactly `-D(P)` at `P` lies in `L(D - P)`. -/
theorem mem_sections_sub_single {P : Place k K} (hf : f ∈ D.sections) (ne : P.1 f ≠ exp (D P)) :
    f ∈ (D - Finsupp.single P 1).sections := by
  intro Q
  rcases eq_or_ne Q P with rfl | hQ
  · simpa using lt_exp_iff_le_exp_sub_one.1 ((hf Q).lt_of_ne ne)
  · simpa [hQ] using hf Q

/-- An effective divisor that contains `P` at least `n` times is at least `n P`. -/
theorem single_le (hD : 0 ≤ D) {P : Place k K} {n : ℤ} (le : n ≤ D P) : .single P n ≤ D :=
  fun Q ↦ by
    obtain rfl | ne := eq_or_ne P Q
    · simpa
    · simpa [ne] using hD Q

/-- If `D < E`, then some place can be added to `D` without exceeding `E`. -/
theorem exists_add_single_le (lt : D < E) : ∃ P, D + .single P 1 ≤ E :=
  have ⟨P, (hP : D P < E P)⟩ := (Finsupp.lt_def.1 lt).2
  ⟨P, le_sub_iff_add_le'.1 (single_le (sub_nonneg.2 lt.le) (sub_pos.2 hP))⟩

@[simp] theorem deg_single (P : Place k K) (n : ℤ) : deg (Finsupp.single P n) = n * P.deg :=
  Finsupp.weight_single ..

/-- The degree of a divisor is the sum of its multiplicities, weighted by the degrees of the
places. -/
theorem deg_eq_sum (D : Divisor k K) : D.deg = ∑ P ∈ D.support, D P * P.deg := rfl

/-- An effective divisor has nonnegative degree. -/
theorem deg_nonneg (hD : 0 ≤ D) : 0 ≤ D.deg := by
  rw [deg_eq_sum]
  exact Finset.sum_nonneg fun P _ ↦ mul_nonneg (hD P) (Int.natCast_nonneg P.deg)

theorem deg_mono (hDE : D ≤ E) : D.deg ≤ E.deg :=
  (monotone_iff_map_nonneg deg).2 (fun _ ↦ deg_nonneg) hDE

end Divisor

theorem poles_nonneg (f : K) : 0 ≤ poles k f :=
  negPart_nonneg _

/-! ### Places have finite degree -/

variable [IsFunctionField k K]

/-- The residue field of a place is a finite extension of `k`. -/
instance (P : Place k K) : FiniteDimensional k P.ResidueField := by
  -- It is a finitely generated field, like `K` (`Place.essFiniteType`). So it suffices to show that
  -- each residue `y` is algebraic.
  have : Algebra.EssFiniteType k P.ResidueField := .comp k P.ring _
  suffices Algebra.IsAlgebraic k P.ResidueField from Algebra.finite_of_essFiniteType_of_isAlgebraic
  refine ⟨fun y ↦ by_contra fun hy ↦ IsDiscreteValuationRing.not_a_field P.ring ?_⟩
  -- Otherwise the residue map keeps the transcendence degree one, so it is injective.
  have dim : Algebra.trdeg k P.ring ≤ 1 :=
    (trdeg_le_of_injective (IsScalarTower.toAlgHom ..) Subtype.val_injective).trans_eq
      (IsFunctionField.trdeg_eq k K)
  rw [← IsLocalRing.ker_residue, ← RingHom.injective_iff_ker_eq_bot]
  exact (IsScalarTower.toAlgHom k P.ring P.ResidueField).injective_of_algebraicIndependent
    (y := ![y]) (by simpa) (fun _ ↦ IsLocalRing.residue_surjective _) (mod_cast dim)

open KaehlerDifferential in
/-- Over a perfect field, the differential of a uniformiser generates the module of differentials of
the valuation ring of a place. -/
theorem Place.span_D_eq_top [PerfectField k] (P : Place k K) {u : P.ring} (hu : P.ord u = 1) :
    Submodule.span P.ring (Set.range fun _ : Unit ↦ D k P.ring u) = ⊤ := by
  -- By Nakayama's lemma it suffices that a tangent vector `δ` with `δ u = 0` is zero.
  have : IsLocalHom (algebraMap P.ring P.ResidueField) :=
    inferInstanceAs (IsLocalHom (IsLocalRing.residue P.ring))
  refine span_range_D_eq_top_of_separates_tangents (F := P.ResidueField) fun δ kills ↦ ?_
  -- The quotient by `u` is the residue field, which is separable and so unramified over `k`.
  have : Algebra.FormallyUnramified k (P.ring ⧸ Ideal.span {u}) := by
    rw [← P.maximalIdeal_eq_span hu]
    exact .of_isSeparable k P.ResidueField
  -- So `δ` is zero, as both the residue class of `u` and `δ u` vanish.
  exact δ.eq_zero_of_formallyUnramified_span (s := {u}) (by simp [P.maximalIdeal_eq_span hu])
    (by simpa using kills ())

/-- **A uniformiser is an étale coordinate** on the valuation ring of a place, over a perfect
field. -/
theorem Place.isLocalCoordinates [PerfectField k] (P : Place k K) {u : K} (hu : P.ord u = 1) :
    FunctionField.IsLocalCoordinates
      (ValuationSubring.IsOver.toSubalgebra P.algebraMap_mem_ring) fun _ : Unit ↦ u where
  essFiniteType := P.essFiniteType
  isFractionRing := inferInstanceAs (IsFractionRing P.ring K)
  independent := algebraicIndependent_unique_type_iff.2 (P.transcendental_of_ord_ne_zero (by omega))
  mem _ := P.mem_ring_of_ord_eq_one hu
  span_eq_top := P.span_D_eq_top hu

theorem Place.deg_pos (P : Place k K) : 0 < P.deg :=
  Module.finrank_pos

/-- Adding a large multiple of a place makes the degree arbitrarily large. -/
theorem Divisor.exists_lt_deg_add_single (D : Divisor k K) (P : Place k K) (N : ℤ) :
    ∃ m : ℕ, N < (D + Finsupp.single P (m : ℤ)).deg := by
  obtain ⟨m, large⟩ : ∃ m : ℕ, N - D.deg < m • (P.deg : ℤ) :=
    exists_lt_nsmul (mod_cast P.deg_pos) _
  exact ⟨m, by simpa [sub_lt_iff_lt_add'] using large⟩

variable (k K) in
/-- There are divisors of arbitrarily large degree. -/
theorem Divisor.exists_lt_deg (N : ℤ) : ∃ D : Divisor k K, N < D.deg :=
  let ⟨_, large⟩ := exists_lt_deg_add_single 0 (Classical.arbitrary _) N
  ⟨_, large⟩

/-- Over an algebraically closed field every place has degree one. -/
theorem Place.deg_eq_one [IsAlgClosed k] (P : Place k K) : P.deg = 1 :=
  Module.finrank_of_bijective_algebraMap IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- Over an algebraically closed field the degree of a divisor is the sum of its multiplicities. -/
theorem Divisor.deg_eq_degree [IsAlgClosed k] (D : Divisor k K) : D.deg = D.degree := by
  simp [Divisor.deg_eq_sum, Place.deg_eq_one, Finsupp.degree_apply]

/-- Over an algebraically closed field, the part of `D` supported on the places that satisfy `p` has
as its degree the sum of the multiplicities of `D` at these places. -/
theorem Divisor.deg_filter [IsAlgClosed k] (D : Divisor k K) (p : Place k K → Prop)
    [DecidablePred p] : Divisor.deg (D.filter p) = ∑ᶠ (P : Place k K) (_ : p P), D P := by
  rw [Divisor.deg_eq_degree, Finsupp.degree_apply,
    ← finsum_eq_sum_of_support_subset _ (Finsupp.fun_support_eq _).subset]
  simp only [Finsupp.filter_apply, finsum_eq_if]

/-- Each multiplicity of an effective divisor is at most its degree. -/
theorem Divisor.apply_le_deg {D : Divisor k K} (hD : 0 ≤ D) (P : Place k K) : D P ≤ D.deg := by
  grw [← deg_mono (single_le hD le_rfl), deg_single]
  exact le_mul_of_one_le_right (hD P) (mod_cast P.deg_pos)

/-- The support of an effective divisor `D` has at most `deg D` places. -/
theorem Divisor.card_support_le_deg {D : Divisor k K} (hD : 0 ≤ D) : D.support.card ≤ D.deg := by
  have pos (P) (hP : P ∈ D.support) : 1 ≤ D P * P.deg :=
    mul_pos ((hD P).lt_of_ne' (Finsupp.mem_support_iff.1 hP)) (mod_cast P.deg_pos)
  simpa [deg_eq_sum] using D.support.card_nsmul_le_sum _ 1 pos

/-- If `D ≤ D'` and `deg D' ≤ deg D`, then `D = D'`. -/
theorem Divisor.eq_of_le_of_deg_le {D D' : Divisor k K} (le : D ≤ D') (deg_le : D'.deg ≤ D.deg) :
    D = D' :=
  -- The multiplicities of the effective divisor `D' - D` are at most its degree, which is `≤ 0`.
  le.antisymm <| sub_nonpos.1 fun P ↦
    (apply_le_deg (sub_nonneg.2 le) P).trans (by simpa using deg_le)

/-- An effective divisor of degree one is a single place of degree one. -/
theorem Divisor.exists_eq_single_of_deg_eq_one {D : Divisor k K} (effective : 0 ≤ D)
    (hD : D.deg = 1) : ∃ Q : Place k K, Q.deg = 1 ∧ D = Finsupp.single Q 1 := by
  obtain ⟨Q, le⟩ := exists_add_single_le (effective.lt_of_ne fun eq ↦ by simp [← eq] at hD)
  rw [zero_add] at le
  obtain rfl : Finsupp.single Q 1 = D := eq_of_le_of_deg_le le (by simpa [hD] using! Q.deg_pos)
  exact ⟨Q, by simpa using hD, rfl⟩

/-! ### Reduced divisors -/

namespace Divisor

variable {S : Set (Place k K)}

omit [IsFunctionField k K]

variable (S) in
/-- The reduced divisor of a finite set of places: their sum, each with multiplicity one. -/
def ofSet : Divisor k K := ∑ᶠ P ∈ S, .single P 1

open Classical in
theorem ofSet_apply (hS : S.Finite) (P) : ofSet S P = if P ∈ S then 1 else 0 := by
  simp [ofSet, finsum_mem_eq_finite_toFinset_sum _ hS, Finsupp.single_apply]

open Classical in
@[simp]
theorem ofSet_coe_apply (T : Finset (Place k K)) (P) :
    ofSet (T : Set (Place k K)) P = if P ∈ T then 1 else 0 := by
  simp [ofSet_apply]

@[simp]
theorem ofSet_empty : ofSet (∅ : Set (Place k K)) = 0 := finsum_mem_empty

@[simp]
theorem ofSet_nonneg : 0 ≤ ofSet S :=
  finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ by simp

/-- Over an algebraically closed field the degree of a reduced divisor is its number of places. -/
theorem deg_ofSet [IsFunctionField k K] [IsAlgClosed k] (hS : S.Finite) :
    (ofSet S).deg = S.ncard := by
  simp [ofSet, finsum_mem_eq_finite_toFinset_sum _ hS, Place.deg_eq_one,
    Set.ncard_eq_toFinset_card _ hS]

end Divisor

/-! ### Divisors of functions -/

variable (k) in
/-- A function has nonzero order at only finitely many places. (By convention `ord_P 0 = 0`.) -/
theorem finite_support_ord (f : K) : (Function.support fun P : Place k K ↦ P.ord f).Finite := by
  refine ((finite_setOf_one_lt_valuation f).union (finite_setOf_one_lt_valuation f⁻¹)).subset
    fun P (hP : P.ord f ≠ 0) ↦ ?_
  show 1 < P.1 f ∨ 1 < P.1 f⁻¹
  simpa only [P.one_lt_valuation_iff, P.1.ord_inv, neg_lt_zero] using hP.lt_or_gt

variable {f g : K}

@[simp] theorem div_apply (f : K) (P : Place k K) : div k f P = P.ord f :=
  Finsupp.finsum_single_apply (finite_support_ord k f) P

/-- The multiplicity of `P` in the divisor of poles of `f` is `max (-ord_P f) 0`. -/
theorem poles_apply (f : K) (P : Place k K) : poles k f P = max (-P.ord f) 0 := by
  simp [poles, negPart_def]

/-- The valuation of `f` at `P`, if it exceeds one, is `exp` of the multiplicity of `P` in the
divisor of poles of `f`; otherwise that multiplicity is zero. This includes the case `f = 0`. -/
theorem exp_poles (f : K) (P : Place k K) : exp (poles k f P) = max (P.1 f) 1 := by
  obtain rfl | hf := eq_or_ne f 0
  · simp [poles_apply]
  · rw [poles_apply, P.valuation_eq_exp_neg_ord hf]
    exact Monotone.map_max fun _ _ ↦ exp_le_exp.2

/-- The divisor of a product of two nonzero functions is the sum of their divisors. -/
theorem div_mul (hf : f ≠ 0) (hg : g ≠ 0) : div k (f * g) = div k f + div k g := by
  ext P
  simp [P.1.ord_mul hf hg]

@[simp] theorem div_inv (f : K) : div k f⁻¹ = -div k f := by
  ext P
  simp

/-- A nonzero function `f` has order exactly `-D(P)` at all but finitely many places `P`: as a
rational section of `D` it has finitely many zeros and poles. -/
theorem Divisor.finite_setOf_valuation_ne (D : Divisor k K) (hf : f ≠ 0) :
    {P : Place k K | P.1 f ≠ exp (D P)}.Finite :=
  (div k f + D).support.finite_toSet.subset fun P hP ↦ by
    simpa [P.valuation_eq_exp_neg_ord hf, neg_eq_iff_add_eq_zero] using hP

variable (k) in
/-- Over an algebraically closed field, a nonzero function has a nonzero value at all but finitely
many places. -/
theorem eventually_value_ne_zero [IsAlgClosed k] (hf : f ≠ 0) :
    ∀ᶠ P : Place k K in .cofinite, P.value f ≠ 0 :=
  have unit : ∀ᶠ P : Place k K in .cofinite, P.1 f = 1 := Divisor.finite_setOf_valuation_ne 0 hf
  unit.mono fun P ↦ P.value_ne_zero P.deg_eq_one

/-- A function `f` lies in the Riemann–Roch space of its divisor of poles `(f)_∞`. -/
theorem mem_sections_poles (f : K) : f ∈ (poles k f).sections :=
  fun P ↦ (le_max_left _ _).trans (exp_poles f P).ge

/-- A given function lies in `L(D)` for all sufficiently large divisors `D`. -/
theorem eventually_mem_sections (f : K) : ∀ᶠ D : Divisor k K in Filter.atTop, f ∈ D.sections :=
  (Filter.eventually_ge_atTop _).mono fun _ le ↦ Divisor.sections_mono le (mem_sections_poles f)

/-- The divisor of poles of `f` is the least effective divisor whose space contains `f`. -/
theorem poles_le_of_mem_sections {D : Divisor k K} (hD : 0 ≤ D) (hf : f ∈ D.sections) :
    poles k f ≤ D :=
  fun P ↦ exp_le_exp.1 ((exp_poles f P).trans_le (max_le (hf P) (exp_le_exp.2 (hD P))))

/-- If `f` is regular wherever `t` is, then `f ∈ L(n (t)_∞)` for all large `n`. Here `(t)_∞` is the
divisor of poles of `t`. -/
theorem eventually_mem_sections_smul_poles {t : K}
    (hf : ∀ P : Place k K, P.1 t ≤ 1 → P.1 f ≤ 1) :
    ∀ᶠ n : ℕ in Filter.atTop, f ∈ (n • poles k t).sections := by
  -- Each pole of `f` is a pole of `t`, so it is enough that `n` is at least the degree of `(f)_∞`.
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (poles k f).deg] with n large P
  obtain finite | pole := le_or_gt (P.1 t) 1
  · exact (hf P finite).trans (exp_le_exp.2 (nsmul_nonneg (poles_nonneg t) n P))
  · grw [mem_sections_poles f P, exp_le_exp, Divisor.apply_le_deg (poles_nonneg f), large]
    exact le_mul_of_one_le_right n.cast_nonneg (by grind [poles_apply, P.one_lt_valuation_iff])

namespace Divisor

variable {D E : Divisor k K}

/-- For `f ≠ 0`, the product `f g` lies in `L(D)` if and only if `g ∈ L(div f + D)`. -/
theorem mul_mem_sections_iff (hf : f ≠ 0) : f * g ∈ D.sections ↔ g ∈ (div k f + D).sections :=
  forall_congr' fun P ↦ by
    rw [mul_comm, P.valuation_mul_le_exp_iff hf, Finsupp.add_apply, div_apply]

/-- A nonzero function `f` lies in `L(D)` if and only if `div f + D ≥ 0`. -/
theorem mem_sections_iff_div_add_nonneg (hf : f ≠ 0) : f ∈ D.sections ↔ 0 ≤ div k f + D := by
  rw [← one_mem_sections_iff, ← mul_mem_sections_iff hf, mul_one]

/-- A function without poles has no zero unless it is zero: `L(-P) = 0`. -/
theorem sections_neg_single (P : Place k K) : sections (-.single P 1) = ⊥ := by
  -- A function without poles is algebraic, so it has order zero.
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ by_contra fun f_ne ↦ ?_
  have algebraic : IsAlgebraic k f :=
    isAlgebraic_iff_valuation_le_one.2 (sections_mono (E := 0) (by simp) hf)
  simpa [P.ord_eq_zero_of_isAlgebraic algebraic] using (P.valuation_le_exp_iff f_ne).1 (hf P)

end Divisor

/-! ### Repartitions -/

variable (k K) in
/-- The space `A` of repartitions (adeles without completion): the families of functions `α P ∈ K`,
indexed by the places, such that `α P` is regular at `P` for all but finitely many `P`. -/
def repartitions : Submodule K (Place k K → K) where
  carrier := {α | ∀ᶠ P : Place k K in .cofinite, P.1 (α P) ≤ 1}
  add_mem' hα hβ := by
    rw [Set.mem_ofPred_eq] at *
    filter_upwards [hα, hβ] with P using P.1.map_add_le
  zero_mem' := by simp
  smul_mem' f α hα := by
    rw [Set.mem_ofPred_eq] at *
    filter_upwards [eventually_valuation_le_one k f, hα] with P using P.ring.mul_mem f (α P)

/-- A family of functions whose poles are bounded by a divisor is a repartition. -/
theorem Divisor.mem_repartitions (D : Divisor k K) {α : Place k K → K}
    (bounded : ∀ P, P.1 (α P) ≤ exp (D P)) : α ∈ repartitions k K :=
  D.support.eventually_cofinite_notMem.mono fun P zero ↦ by
    simpa [Finsupp.notMem_support_iff.1 zero] using bounded P

namespace Repartition

/-- The repartition with all components equal to `f`. -/
def principal : K →ₗ[K] repartitions k K :=
  LinearMap.codRestrict _ (LinearMap.pi fun _ ↦ .id) (eventually_valuation_le_one k (K := K))

@[simp] theorem principal_apply (f : K) (P : Place k K) : (principal f).1 P = f := rfl

/-- The indicator of `S`: the repartition that is one at the places of `S` and zero elsewhere. -/
def oneOn (S : Set (Place k K)) : repartitions k K :=
  ⟨S.indicator 1, Filter.Eventually.of_forall (f := .cofinite) fun P ↦ by
    by_cases hP : P ∈ S <;> simp [hP]⟩

open Classical in
@[simp] theorem oneOn_apply (S : Set (Place k K)) (P : Place k K) :
    (oneOn S).1 P = if P ∈ S then 1 else 0 := rfl

end Repartition

namespace Divisor

open Repartition LinearMap

variable {D E : Divisor k K}

/-- The space `A(D)` of repartitions with poles bounded by `D`: those `α` whose component at each
place `P` is zero or has order at least `-D(P)`. -/
def boundedRepartitions (D : Divisor k K) : Submodule k (repartitions k K) where
  carrier := {α | ∀ P : Place k K, P.1 (α.1 P) ≤ exp (D P)}
  add_mem' hα hβ P := P.1.map_add_le (hα P) (hβ P)
  zero_mem' P := by simp
  smul_mem' a α hα P := (P.valuation_smul_le a _).trans (hα P)

theorem boundedRepartitions_mono (hDE : D ≤ E) : D.boundedRepartitions ≤ E.boundedRepartitions :=
  fun _ hα P ↦ (hα P).trans (exp_le_exp.mpr (hDE P))

/-- The constant family `f` lies in `A(D)` if and only if `f ∈ L(D)`. -/
@[simp] theorem principal_mem_boundedRepartitions :
    principal f ∈ D.boundedRepartitions ↔ f ∈ D.sections := .rfl

/-- Multiplication by a function in `L(D)` maps `A(E)` into `A(D + E)`. -/
theorem smul_mem_boundedRepartitions (hf : f ∈ D.sections) {α : repartitions k K}
    (hα : α ∈ E.boundedRepartitions) :
    f • α ∈ (D + E).boundedRepartitions := fun P ↦ by
  simpa [exp_add] using mul_le_mul' (hf P) (hα P)

/-- The repartition that is `f` on `S` and zero elsewhere lies in `A(D)` if and only if the poles of
`f` at the places of `S` are bounded by `D`. -/
theorem smul_oneOn_mem_boundedRepartitions {S : Set (Place k K)} :
    f • oneOn S ∈ D.boundedRepartitions ↔ ∀ P ∈ S, P.1 f ≤ exp (D P) :=
  forall_congr' fun P ↦ by by_cases hP : P ∈ S <;> simp [hP]

/-- A given repartition lies in `A(D)` for all sufficiently large divisors `D`. -/
theorem eventually_mem_boundedRepartitions (α : repartitions k K) :
    ∀ᶠ D : Divisor k K in Filter.atTop, α ∈ D.boundedRepartitions := by
  have zero : ∀ᶠ P in .cofinite, poles k (α.1 P) P = 0 := by
    filter_upwards [α.2] with P regular
    simpa [poles_apply] using P.valuation_le_one_iff.1 regular
  filter_upwards [Filter.eventually_ge_atTop (Finsupp.ofSupportFinite _ zero)] with D le
  exact boundedRepartitions_mono le fun P ↦ mem_sections_poles (α.1 P) P

/-- The image of `A(E)` in `A / A(D)`: the polar parts bounded by `E`, modulo those bounded by `D`.
For `D ≤ E` this is the quotient `A(E) / A(D)`. -/
abbrev polarParts (D E : Divisor k K) : Submodule k (repartitions k K ⧸ D.boundedRepartitions) :=
  E.boundedRepartitions.map D.boundedRepartitions.mkQ

/-- The quotient `A(D + P) / A(D)` has dimension `deg P` over `k`. -/
theorem rank_polarParts_single (D : Divisor k K) (P : Place k K) :
    Module.rank k (polarParts D (D + .single P 1)) = P.deg := by
  -- Multiplication by a function `u` of order `-D(P) - 1` at `P` maps `O_P` onto the quotient, and
  -- the kernel is the maximal ideal.
  obtain ⟨u, hu : P.1 u = exp (D P + 1)⟩ := P.2.1 _
  let ι := (IsScalarTower.toAlgHom k P.ring K).toLinearMap
  let scale := D.boundedRepartitions.mkQ ∘ₗ (mulLeft k u ∘ₗ ι).smulRight (oneOn {P})
  have range_eq : range scale = polarParts D (D + .single P 1) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact Submodule.mem_map_of_mem
        (smul_oneOn_mem_boundedRepartitions.2 (by simpa [ι, hu] using P.mem_ring_iff.1 x.2))
    · -- Write `α_P = u x`. Then `x` is regular at `P`, and its image is the class of `α`.
      rintro _ ⟨α, hα, rfl⟩
      obtain ⟨x, hx⟩ : u ∣ α.1 P := (P.ne_zero_of_valuation_eq hu).isUnit.dvd
      have regular : P.1 x ≤ 1 := by simpa [hx, hu] using hα P
      refine ⟨⟨x, regular⟩, (Submodule.Quotient.eq _).2 fun Q ↦ ?_⟩
      obtain rfl | ne := eq_or_ne Q P
      · simp [ι, hx]
      · simpa [ne] using hα Q
  have ker_eq : ker scale = (IsLocalRing.maximalIdeal P.ring).restrictScalars k := by
    ext x
    calc scale x = 0 ↔ P.1 (u * x) ≤ exp (D P) := by
          simp [scale, ι, smul_oneOn_mem_boundedRepartitions]
      _ ↔ P.1 x < 1 := by simp [hu, ← lt_mul_exp_iff_le]
      _ ↔ x ∈ IsLocalRing.maximalIdeal P.ring := P.1.mem_maximalIdeal_iff.symm
  -- So the quotient is isomorphic to the residue field.
  rw [← range_eq, ← scale.quotKerEquivRange.rank_eq, ker_eq]
  exact (finrank_eq_rank k P.ResidueField).symm

open Submodule in
/-- For `D ≤ E ≤ F`, the dimension of `A(F) / A(D)` is the sum of the dimensions of `A(F) / A(E)`
and `A(E) / A(D)`. -/
theorem rank_polarParts_add {F : Divisor k K} (hDE : D ≤ E) (hEF : E ≤ F) :
    Module.rank k (polarParts D F) = Module.rank k (polarParts E F) +
      Module.rank k (polarParts D E) := by
  -- The projection `A / A(D) → A / A(E)` maps the first space onto the second; its kernel is the
  -- third.
  let q := factor (boundedRepartitions_mono hDE)
  have map_eq : (polarParts D F).map q = polarParts E F := by
    rw [← Submodule.map_comp, factor_comp_mk]
  have ker_eq : ker q = polarParts D E := ker_mapQ ..
  rw [← q.rank_map_add_rank_inf_ker, map_eq, ker_eq,
    inf_eq_right.2 (map_mono (boundedRepartitions_mono hEF))]

/-- **The dimension of the polar parts**: for `D ≤ E`, the quotient `A(E) / A(D)` has dimension
`deg (E - D)` over `k`. -/
theorem rank_polarParts (hDE : D ≤ E) : Module.rank k (polarParts D E) = (E - D).deg.toNat := by
  -- Add one place at a time.
  induction deg_eq : (E - D).deg.toNat using Nat.strong_induction_on generalizing D with | _ n ih
  obtain rfl | lt := hDE.eq_or_lt
  · simp [polarParts, ← deg_eq]
  obtain ⟨P, le⟩ := exists_add_single_le lt
  obtain rfl : n = (E - (D + .single P 1)).deg.toNat + P.deg := by
    grind [deg_mono le, deg_single]
  rw [rank_polarParts_add (le_add_of_nonneg_right (by simp)) le, rank_polarParts_single,
    ih _ (lt_add_of_pos_right _ P.deg_pos) le rfl, Nat.cast_add]

instance (D E : Divisor k K) : FiniteDimensional k (polarParts D E) :=
  have := finite_of_rank_eq_nat (rank_polarParts (le_sup_left : D ≤ D ⊔ E))
  Submodule.finiteDimensional_of_le
    (Submodule.map_mono (boundedRepartitions_mono (le_sup_right : E ≤ D ⊔ E)))

/-- For `D ≤ E`, the dimension of `A(E) / A(D)` equals `deg (E - D)`, as an identity of integers. -/
theorem finrank_polarParts (hDE : D ≤ E) : finrank k (polarParts D E) = (E - D).deg := by
  rw [finrank_eq_of_rank_eq (rank_polarParts hDE),
    Int.toNat_of_nonneg (deg_nonneg (sub_nonneg.mpr hDE))]

/-! ### Dimensions of Riemann–Roch spaces -/

/-- The map `K → A / A(D)` that sends a function to the family of its polar parts at all places,
taken modulo poles bounded by `D`. -/
def polarPart (D : Divisor k K) : K →ₗ[k] repartitions k K ⧸ D.boundedRepartitions :=
  D.boundedRepartitions.mkQ ∘ₗ principal.restrictScalars k

/-- The kernel of `K → A / A(D)` is `L(D)`. -/
theorem ker_polarPart (D : Divisor k K) : ker D.polarPart = D.sections :=
  Submodule.ext fun _ ↦ Submodule.Quotient.mk_eq_zero _

/-- Riemann–Roch spaces are finite-dimensional. -/
instance (D : Divisor k K) : FiniteDimensional k D.sections := by
  -- Take polar parts modulo `N = -P`. The kernel `L(-P)` is zero, and `L(D)` maps to `A(D) / A(N)`.
  let N : Divisor k K := -Finsupp.single (Classical.arbitrary _) 1
  have : FiniteDimensional k (ker N.polarPart) := by
    rw [ker_polarPart, sections_neg_single]
    infer_instance
  exact Submodule.finiteDimensional_of_le (S₂ := (polarParts N D).comap N.polarPart)
    fun f hf ↦ ⟨principal f, hf, rfl⟩

theorem ell_eq_zero_iff : D.ell = 0 ↔ D.sections = ⊥ :=
  Submodule.finrank_eq_zero

/-- A linearly independent family in `L(D)` has at most `ℓ(D)` members. -/
theorem card_le_ell_of_linearIndependent {σ : Type*} [Fintype σ] {b : σ → K}
    (independent : LinearIndependent k b) (mem : ∀ j, b j ∈ D.sections) : Fintype.card σ ≤ D.ell :=
  (independent.codRestrict _ mem).fintype_card_le_finrank (M := D.sections)

theorem ell_mono (hDE : D ≤ E) : D.ell ≤ E.ell :=
  Submodule.finrank_mono (sections_mono hDE)

/-- If `D ≤ E` and `ℓ(E) ≤ ℓ(D)`, then `L(D) = L(E)`. -/
theorem sections_eq_of_ell_le (hDE : D ≤ E) (hell : E.ell ≤ D.ell) : D.sections = E.sections :=
  Submodule.eq_of_le_of_finrank_le (sections_mono hDE) hell

/-- One has `ℓ(D - P) < ℓ(D)` if and only if some nonzero function in `L(D)` has order exactly
`-D(P)` at `P`. -/
theorem ell_sub_single_lt_iff {P : Place k K} :
    (D - Finsupp.single P 1).ell < D.ell ↔ ∃ f ∈ D.sections, P.1 f = exp (D P) := by
  contrapose!
  refine ⟨fun le f hf eq ↦ ?_,
    fun ne ↦ Submodule.finrank_mono fun f hf ↦ mem_sections_sub_single hf (ne f hf)⟩
  simpa [eq, -exp_sub] using (sections_eq_of_ell_le (by simp) le).ge hf P

/-- If `k` is algebraically closed in `K`, then `ℓ(0) = 1`: a function without poles is constant. -/
@[simp] theorem ell_zero [IsIntegrallyClosedIn k K] : (0 : Divisor k K).ell = 1 := by
  have constants : (0 : Divisor k K).sections = 1 := le_antisymm
    (fun f hf ↦ Submodule.mem_one.2 (exists_algebraMap_eq_of_valuation_le_one hf)) (by simp)
  rw [ell, constants, Submodule.one_eq_span, finrank_span_singleton one_ne_zero]

end Divisor

end Curve
