import Lib.Curve.Divisor.LinearSystem
import Lib.Curve.Extension.Fibre

/-!
# A curve with one place removed

This file shows that a curve with one place removed is a normal affine curve, and compares it with
the spectrum of its ring of functions. Let `x` be a place of a function field `K` of one variable
over `k`, and let `A` be the ring of the functions that are regular at all other places
(`x.affineRing`).

If `k` is perfect, some separating function `t` has `x` as its only pole, so `A` is the integral
closure of `k[t]`. Hence `A` is finitely generated with fraction field `K`, and the rings of the
other places are localisations of it (`finiteType_affineRing`, `isFractionRing_affineRing`,
`coe_localAt_affineRing`). No nonzero function of `A` has a zero at `x`. For algebraically closed
`k`, evaluation is a bijection from the places other than `x` to the homomorphisms `A → k`
(`character_injective`, `character_surjective`). The gap theorem in `Lib.Curve.Pointed.Monic` rests
on this file.
-/

open FunctionField Module

noncomputable section

namespace Curve.Place

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K] (x : Place k K)

section Normal

variable [PerfectField k]

/-- Some separating function `t` (so `K` is finite and separable over `k(t)`) has `x` as its only
pole. -/
theorem exists_isSeparating_mem_affineRing : ∃ t ∈ x.affineRing, IsSeparating k t ∧ 1 < x.1 t := by
  -- A function regular off `x` with a simple zero is separating. So it has a pole, which is `x`.
  obtain ⟨P, hP⟩ := exists_ne x
  obtain ⟨t, regular, zero⟩ := exists_mem_affineRing_ord_eq_one hP
  have ht := isSeparating_iff_diff_ne_zero.2 (P.diff_ne_zero_of_ord_eq_one zero)
  obtain ⟨Q, pole⟩ := exists_one_lt_valuation_of_transcendental ht.transcendental
  obtain rfl : Q = x := by_contra fun ne ↦ pole.not_ge (regular Q ne)
  exact ⟨t, regular, ht, pole⟩

/-- The ring of the functions regular off `x` is the integral closure of `k[t]` for some separating
function `t`. -/
theorem exists_affineRing_eq_integralOver :
    ∃ t, IsSeparating k t ∧ x.affineRing = integralOver k {t} := by
  obtain ⟨t, regular, ht, pole⟩ := x.exists_isSeparating_mem_affineRing
  refine ⟨t, ht, le_antisymm (fun f hf ↦ mem_integralOver fun P finite ↦ hf P ?_)
    fun _ hf P ne ↦ P.integralOver_subset (regular P ne) hf⟩
  rintro rfl
  exact pole.not_ge finite

/-- The ring of the functions regular off `x` has fraction field `K`. -/
instance isFractionRing_affineRing : IsFractionRing x.affineRing K :=
  have ⟨_, ⟨_, _, _⟩, eq⟩ := x.exists_affineRing_eq_integralOver
  eq ▸ inferInstance

/-- The ring of the functions regular off `x` is finitely generated over `k`. -/
instance finiteType_affineRing : Algebra.FiniteType k x.affineRing :=
  have ⟨_, ⟨_, _, _⟩, eq⟩ := x.exists_affineRing_eq_integralOver
  eq ▸ inferInstance

/-- The ring of a place `P ≠ x` is a localisation of the ring of the functions regular off `x`. -/
theorem coe_localAt_affineRing {P : Place k K} (ne : P ≠ x) :
    (localAt x.affineRing P.ring : Set K) = P.ring :=
  have ⟨_, ⟨_, _, _⟩, eq⟩ := x.exists_affineRing_eq_integralOver
  coe_localAt_eq eq.ge fun f (hf : f ∈ x.affineRing) ↦ hf P ne

end Normal

/-! ### Poles and zeros at the removed place -/

omit [IsFunctionField k K] in
/-- The Riemann–Roch space `L(n x)` consists of the functions regular off `x` with a pole of order
at most `n` at `x`. -/
theorem mem_sections_single_iff {n : ℤ} {f : K} :
    f ∈ Divisor.sections (Finsupp.single x n) ↔ f ∈ x.affineRing ∧ x.1 f ≤ WithZero.exp n := by
  -- The bound is `exp n` at `x` and one elsewhere.
  refine ⟨fun hf ↦ ⟨fun P ne ↦ by simpa [ne] using hf P, by simpa using hf x⟩, fun hf P ↦ ?_⟩
  obtain rfl | ne := eq_or_ne P x
  · simpa using hf.2
  · simpa [ne] using hf.1 P ne

variable {x}

/-- A function that is regular off `x` and vanishes at `x` is zero. -/
theorem eq_zero_of_mem_affineRing {f : K} (regular : f ∈ x.affineRing) (zero : x.1 f < 1) :
    f = 0 := by
  rw [← Submodule.mem_bot k, ← Divisor.sections_neg_single x, ← Finsupp.single_neg]
  exact x.mem_sections_single_iff.2 ⟨regular, x.valuation_le_exp_neg_one zero⟩

/-- A function that is regular off `x` and has the value `a` at `x` is the constant `a`. -/
theorem eq_algebraMap_of_mem_fibre {f : K} {a : k} (regular : f ∈ x.affineRing)
    (value : x ∈ fibre k f a) : f = algebraMap k K a :=
  sub_eq_zero.1 (eq_zero_of_mem_affineRing (sub_mem regular (algebraMap_mem ..)) value)

/-! ### Points -/

/-- Evaluation at a place `P ≠ x` of degree one, as a `k`-algebra homomorphism on the functions
regular off `x`. It is the `k`-point of the affine curve that corresponds to `P`. Over an
algebraically closed field the degree is one by default. -/
def character (P : ({x}ᶜ : Set (Place k K)))
    (deg : P.1.deg = 1 := by exact Curve.Place.deg_eq_one _) : x.affineRing →ₐ[k] k :=
  (P.1.isAlgHomOn_value deg).toAlgHom fun _ hf ↦ hf P P.2

/-- Over an algebraically closed field, distinct places other than `x` give distinct evaluations on
the functions regular off `x`. -/
theorem character_injective [IsAlgClosed k] : Function.Injective (character (x := x) ·) := by
  -- Both places lie over the same point, and the local ring of this point is the ring of `P`.
  rintro ⟨P, P_ne⟩ ⟨Q, Q_ne⟩ eq
  have at_P (f : x.affineRing) : P ∈ fibre k f.1 (Q.value f) :=
    P.mem_fibre_iff.2 ⟨f.2 P P_ne, congr($eq f)⟩
  have at_Q (f : x.affineRing) : Q ∈ fibre k f.1 (Q.value f) := Q.mem_fibre_iff.2 ⟨f.2 Q Q_ne, rfl⟩
  exact Subtype.ext <| eq_of_common_values at_P at_Q <| by
    simpa [Algebra.adjoin_eq] using x.coe_localAt_affineRing P_ne

/-- Over an algebraically closed field, each `k`-point of the affine curve is the evaluation at a
place other than `x`. -/
theorem character_surjective [IsAlgClosed k] : Function.Surjective (character (x := x) ·) := by
  -- The place given by Chevalley's theorem is not `x`, where some function has a pole.
  intro χ
  obtain ⟨P, hP⟩ := chevalley_exists_mem_fibre (k := k) x.affineRing.val χ
    fun a zero ↦ (Subtype.ext zero : a = 0) ▸ zero_mem _
  obtain ⟨s, regular, -, pole⟩ := x.exists_isSeparating_mem_affineRing
  have ne : P ≠ x := fun eq ↦ pole.not_ge (eq ▸ fibre.valuation_le_one (hP ⟨s, regular⟩))
  exact ⟨⟨P, ne⟩, AlgHom.ext fun a ↦ fibre.value_eq (hP a)⟩

end Curve.Place
