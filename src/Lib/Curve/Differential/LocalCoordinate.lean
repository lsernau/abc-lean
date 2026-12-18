import Lib.Curve.Extension.Fibre
import Lib.Curve.VectorField.Basic
import Lib.Derivation.Wronskian

/-!
# Local coordinates from Wronskians

This file finds local coordinates among the quotients of Wronskians of given functions. Here `K / k`
is a function field of one variable over an algebraically closed field of characteristic zero. A
function `u` is a local coordinate at a place `P` if `du ≠ 0` has neither a zero nor a pole there.

Let `J + 1` independent functions lie in `L(E)`, where `deg E < 2 J`. The orders at `P` of their
combinations take `J + 1` values that differ by less than `2 J`, so two of them are consecutive, and
this gives a local coordinate at `P` (`Place.exists_wronskian_div_localCoordinate`). To find it,
divide by the function of least order, differentiate, and repeat: each step that fails costs two
zeros (`Place.exists_two_mul_le_ord`). The file is used in
`Lib.Curve.PlaneModel.LocalCoordinate`.

Reference: for the derived systems (associated curves), Griffiths, Harris, Principles of Algebraic
Geometry, 1978, ch. 2 §4.
-/

open Set Submodule WithZero

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {D : Derivation k K K} {J : ℕ}

variable (D J) in
/-- The quotients of two Wronskians for the derivation `D`, of the same order `j ≤ J`, of members of
the family `φ`. For `j = 1` these are the quotients of two members. -/
def wronskianQuotients {ι : Type*} (φ : ι → K) : Set K := {u | ∃ j ≤ J, ∃ a a' : Fin j → ι,
  u = D.iterateWronskian (φ ∘ a) / D.iterateWronskian (φ ∘ a')}

/-- Divide the `φ i` by `φ b ≠ 0` and differentiate. Each quotient of Wronskians of order at most
`J` of the new functions is a quotient of Wronskians of order at most `J + 1` of the `φ i`. For the
new Wronskians are those of the `φ i` with `φ b` in front, up to a power of `φ b`. -/
theorem wronskianQuotients_subset {φ : Fin (J + 2) → K} {b : Fin (J + 2)} (ne : φ b ≠ 0) :
    wronskianQuotients D J (fun i ↦ D (φ (b.succAbove i) / φ b)) ⊆
      wronskianQuotients D (J + 1) φ := by
  rintro _ ⟨j, j_le, a, a', rfl⟩
  refine ⟨j + 1, by omega, Fin.cons b (b.succAbove ∘ a), Fin.cons b (b.succAbove ∘ a'), ?_⟩
  simp [D.iterateWronskian_succ, mul_div_mul_left _ _ (pow_ne_zero _ ne), Function.comp_def, ne]

variable [CharZero k] [IsAlgClosed k] [IsFunctionField k K]

namespace Place

variable (P : Place k K) (hD : D ≠ 0) {φ : Fin (J + 1) → K} (independent : LinearIndependent k φ)
include hD independent

/-- **Ramified Wronskians force many zeros.** Let `D ≠ 0`, and let `φ₀, …, φ_J` be linearly
independent. If no quotient of their Wronskians of order at most `J` is a local coordinate at `P`,
then the quotient `w ≠ 0` of some combination by some `φ b` has at least `2 J` zeros at `P`. -/
theorem exists_two_mul_le_ord (ramified : ∀ u ∈ wronskianQuotients D J φ,
      diff k u ≠ 0 → P.ordForm (diff k u) ≠ 0) :
    ∃ b, ∃ w ≠ 0, φ b * w ∈ span k (range φ) ∧ 2 * J ≤ P.ord w := by
  induction J with
  | zero => exact ⟨0, 1, one_ne_zero, subset_span (by simp), by simp⟩
  | succ J ih =>
  -- Let `φ b` have the least order, so that the quotients `ψ i` of the others by it are regular.
  obtain ⟨b, least⟩ := Finite.exists_max fun i ↦ P.1 (φ i)
  have ne := independent.ne_zero b
  let ψ (i) := φ (b.succAbove i) / φ b
  have regular (i) : P.1 (ψ i) ≤ 1 := by simpa [ψ] using div_le_one_of_le₀ (least _) zero_le
  -- By induction `g = D v / D (ψ a)` has `2 J` zeros, for some combination `v` of the `ψ i`.
  have derived : LinearIndependent k fun i ↦ D (ψ i) :=
    D.linearIndependent_apply_div (fun _ ↦ mem_range_of_derivation_eq_zero hD) independent b
  obtain ⟨a, g, g_ne, mem, many⟩ :=
    ih derived fun u hu ↦ ramified u (wronskianQuotients_subset ne hu)
  obtain ⟨c, Dv⟩ := (mem_span_range_iff_exists_fun k).1 mem
  let v := ∑ i, c i • ψ i
  -- The form `dψ a` vanishes at `P`, as `ψ a` is a quotient of Wronskians of order one.
  have Dψ : D (ψ a) ≠ 0 := derived.ne_zero a
  have dψ : diff k (ψ a) ≠ 0 := diff_ne_zero_of_apply_ne_zero D Dψ
  have quotient : ψ a ∈ wronskianQuotients D (J + 1) φ :=
    ⟨1, by omega, ![b.succAbove a], ![b], by simp [ψ, Derivation.iterateWronskian]⟩
  have pos : 0 < P.ordForm (diff k (ψ a)) :=
    (P.ordForm_diff_nonneg (regular a)).lt_of_ne' (ramified _ quotient dψ)
  -- We have `g = dv / dψ a`, and `dv` has one zero less than `w = v - v(P)`. So `w` has two zeros
  -- more than `g`.
  have g_eq : g = derivation k (ψ a) v := mul_left_cancel₀ Dψ <| by
    rw [← Dv, mul_comm, ← apply_eq_derivation_mul_apply dψ D v]
    simp [v]
  have dv : diff k v ≠ 0 := diff_ne_zero_of_apply_ne_zero _ (g_eq.symm.trans_ne g_ne)
  have hv : Transcendental k v := transcendental_of_diff_ne_zero dv
  rw [g_eq, P.ord_derivation dψ dv, P.ordForm_diff_eq_ord_sub_value hv] at many
  set e := P.value v
  set w := v - algebraMap k K e
  have combination : φ b * w = ∑ i, c i • φ (b.succAbove i) - e • φ b := by
    simp [w, v, ψ, mul_comm (φ b), sub_mul, Finset.sum_mul, ne, ← Algebra.smul_def]
  exact ⟨b, w, sub_algebraMap_ne_zero_of_transcendental hv e, combination ▸ sub_mem
    (sum_smul_mem _ c fun _ _ ↦ subset_span ⟨_, rfl⟩) (smul_mem _ e (subset_span ⟨b, rfl⟩)),
    by omega⟩

open IntermediateField Module in
/-- **A local coordinate from Wronskians.** Let `D ≠ 0`, and let `φ₀, …, φ_J` be linearly
independent sections of a divisor `E` of degree less than `2 J`. Then some quotient `u` of two of
their Wronskians of order at most `J` is a local coordinate at `P`. -/
theorem exists_wronskian_div_localCoordinate {E : Divisor k K} (mem : range φ ⊆ E.sections)
    (deg_lt : E.deg < 2 * J) : ∃ u ∈ wronskianQuotients D J φ,
      diff k u ≠ 0 ∧ P.ordForm (diff k u) = 0 := by
  -- Otherwise a quotient of two sections of `E` has more than `deg E` zeros.
  by_contra! ramified
  obtain ⟨b, w, -, combination, many⟩ := P.exists_two_mul_le_ord hD independent ramified
  refine deg_lt.not_ge ?_
  calc 2 * J ≤ |P.ord w| := many.trans (le_abs_self _)
    _ ≤ finrank k⟮w⟯ K := P.abs_ord_le_finrank w
    _ ≤ E.deg := Divisor.finrank_le_deg_of_mul_mem (independent.ne_zero b) (mem ⟨b, rfl⟩)
      (span_le.2 mem combination)

end Place

end Curve
