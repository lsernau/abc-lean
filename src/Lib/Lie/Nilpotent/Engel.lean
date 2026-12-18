import Lib.Lie.Lattice.Basic
import Lib.LinearAlgebra.Subspace.EchelonBasis
import Lib.LinearAlgebra.Subspace.Chain

/-!
# Engel's theorem and traces along Engel's flag

This file proves that a subalgebra of nilpotent elements is orthogonal to its normaliser for the
Killing form `B`. Here `𝔤 = Kⁿ` is the Lie algebra of a Lie lattice `L` (a Lie ring on `ℤⁿ`) over a
field `K`, and `N` is a *nil subalgebra*: all its elements are `ad`-nilpotent. *Engel's flag* is the
chain of the subspaces `F k` annihilated by all products of `k` elements of `ad N`
(`Submodule.engelFlag`, defined in any Lie algebra).

By Engel's theorem (`IsNilSubalgebra.le_of_transporter_inf_le`) we have `F n = 𝔤`
(`IsNilSubalgebra.engelFlag_eq_top`). The flag filters the matrices by the number of steps by which
they lower it (`engelLowering`), and so filters `𝔤` through `ad` (`engelFiltration`). What lowers
the flag has the trace zero, which gives the orthogonality
(`IsNilSubalgebra.le_killingPerp_normalizer`). There is a matrix `δ` (in the proof, minus a sum of
projections along the steps) such that the commutator with `δ` acts by `j` on the `j`-th graded
piece of the matrices (`IsNilSubalgebra.exists_commutator_sub_smul_mem`). These results are used in
`Lib.Lie.Nilpotent.Morozov`.

Reference: Engel's theorem: Humphreys, Introduction to Lie Algebras and Representation Theory, 1972;
Bourbaki, Groupes et algèbres de Lie.
-/

open Matrix Submodule

namespace Submodule

variable {R 𝔤 : Type*} [CommRing R] [LieRing 𝔤] [LieAlgebra R 𝔤]

/-- Engel's flag of a submodule `N` of a Lie algebra: its step `F k` consists of the vectors
annihilated by all products of `k` elements of `ad N`. So `F 1` is the centraliser of `N`, and
`F k = 0` for `k ≤ 0`. -/
def engelFlag (N : Submodule R 𝔤) (k : ℤ) : Submodule R 𝔤 := N.transporter^[k.toNat] ⊥

variable {N : Submodule R 𝔤} {x : 𝔤}

/-- `x` lies in the step `k + 1` of Engel's flag if and only if `[N, x]` lies in the step `k`. -/
theorem mem_engelFlag_succ {k : ℕ} : x ∈ N.engelFlag (k + 1) ↔ ∀ a ∈ N, ⁅a, x⁆ ∈ N.engelFlag k := by
  simp [engelFlag, Function.iterate_succ_apply', mem_transporter]

theorem engelFlag_of_nonpos {k : ℤ} (nonpos : k ≤ 0 := by omega) : N.engelFlag k = ⊥ := by
  simp [engelFlag, Int.toNat_of_nonpos nonpos]

/-- Engel's flag is increasing. -/
theorem monotone_engelFlag : Monotone N.engelFlag := fun _ _ le ↦
  Monotone.monotone_iterate_of_le_map (fun _ _ ↦ transporter_mono le_rfl) bot_le
    (Int.toNat_le_toNat le)

end Submodule

namespace LieLattice

variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]

/-- The matrices that lower Engel's flag `F` of `N` by `j` steps, that is, map `F (k + j)` into
`F k` for all `k`. In a basis adapted to the flag, those with `j = 0` are block triangular. -/
def engelLowering (N : Submodule K (Fin n → K)) (j : ℤ) :
    Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {M | ∀ k, ∀ v ∈ N.engelFlag (k + j), M *ᵥ v ∈ N.engelFlag k}
  add_mem' hM hM' k v hv := by simpa [add_mulVec] using add_mem (hM k v hv) (hM' k v hv)
  zero_mem' := by simp
  smul_mem' c _ hM k v hv := by simpa [smul_mulVec] using smul_mem _ c (hM k v hv)

/-- The filtration `A j`, `j ∈ ℤ`, of the Lie algebra by Engel's flag of `N`: `a` lies in `A j` if
`ad a` lowers the flag by `j` steps. If `N` is the nilradical of a parabolic subalgebra `P` of a
semisimple algebra in characteristic zero, then `A 0 = P` and `A 1 = N`. -/
abbrev engelFiltration (N : Submodule K (Fin n → K)) (j : ℤ) : Submodule K (Fin n → K) :=
  (L.engelLowering N j).comap (L.ad K)

section Filtration

variable {L} {N : Submodule K (Fin n → K)} {i j : ℤ}

/-- In a product of matrices the numbers of steps add up. -/
theorem mul_mem_engelLowering {M M'} (hM : M ∈ L.engelLowering N i)
    (hM' : M' ∈ L.engelLowering N j) : M * M' ∈ L.engelLowering N (i + j) := fun k v hv ↦ by
  simpa using hM k _ (hM' (k + i) v (by rwa [add_assoc]))

/-- The elements of `N` lower its flag by one step. -/
theorem le_engelFiltration_one : N ≤ L.engelFiltration N 1 := by
  rintro a ha (k | k) v hv
  · exact mem_engelFlag_succ.1 hv a ha
  · simp_all [engelFlag_of_nonpos (k := .negSucc k + 1)]

/-- We have `[N, A j] ⊆ A (j + 1)`, as `ad [a, x]` is the commutator of `ad a` and `ad x`. -/
theorem lie_mem_engelFiltration {a x} (ha : a ∈ N) (hx : x ∈ L.engelFiltration N j) :
    ⁅a, x⁆ ∈ L.engelFiltration N (j + 1) := by
  replace ha : a ∈ L.engelFiltration N 1 := le_engelFiltration_one ha
  rw [mem_comap, ad_lie]
  exact sub_mem
    (by simpa [add_comm] using mul_mem_engelLowering ha hx) (mul_mem_engelLowering hx ha)

/-- For `j ≤ 0`, an element `x` with `[N, x] ⊆ A (j + 1)` lies in `A j`. -/
theorem transporter_engelFiltration_le (nonpos : j ≤ 0) :
    N.transporter (L.engelFiltration N (j + 1)) ≤ L.engelFiltration N j := by
  intro x hx k v hv
  induction k generalizing v with
  | zero | pred =>
    rw [engelFlag_of_nonpos] at hv
    simp_all
  | succ k ih =>
    -- Apply the Leibniz rule to `[a, [x, v]]`, for `a ∈ N`.
    rw [add_right_comm] at hv
    refine mem_engelFlag_succ.2 fun a ha ↦ ?_
    rw [ad_mulVec, leibniz_lie]
    exact add_mem (mem_transporter.1 hx a ha k v (by rwa [← add_assoc]))
      (ih _ (le_engelFiltration_one ha _ v hv))

/-- The normaliser of `N` preserves the flag of `N`. -/
theorem normalizer_le_engelFiltration_zero : N.normalizer ≤ L.engelFiltration N 0 :=
  (transporter_engelFiltration_le le_rfl).trans' (transporter_mono le_rfl le_engelFiltration_one)

end Filtration

/-- A nil subalgebra: a Lie subalgebra `N` such that `ad a` is nilpotent on the whole Lie algebra
for every `a ∈ N`. An example is the nilradical of a parabolic subalgebra. -/
structure IsNilSubalgebra (N : Submodule K (Fin n → K)) : Prop where
  /-- `N` is closed under the bracket. -/
  isSubalgebra : N.IsSubalgebra
  /-- Every element of `N` is `ad`-nilpotent. -/
  isNilpotent : ∀ a ∈ N, IsNilpotent (L.ad K a)

namespace IsNilSubalgebra

variable {L} {N : Submodule K (Fin n → K)} {k : ℤ} (hN : L.IsNilSubalgebra N)
include hN

/-- **Engel's theorem.** Let the nil subalgebra `N` preserve the subspace `W`. If every `x ∈ W`
with `[N, x] ⊆ U` lies in `U`, then `W ⊆ U`. -/
theorem le_of_transporter_inf_le {U W : Submodule K (Fin n → K)} (stable : N ≤ W.normalizer)
    (stops : N.transporter U ⊓ W ≤ U) : W ≤ U := by
  -- Go up the upper central series of `𝔤` under `N`, which ends in `𝔤`.
  let 𝔫 := hN.isSubalgebra.toLieSubalgebra
  have engel : LieModule.IsNilpotent 𝔫 (Fin n → K) := by
    rw [LieModule.isNilpotent_iff_forall' (R := K)]
    exact fun a ↦ (hN.isNilpotent a.1 a.2).map toLinAlgEquiv'
  obtain ⟨m, top⟩ := (LieModule.isNilpotent_iff_exists_ucs_eq_top K).1 engel
  have ascent (k : ℕ) : ∀ x ∈ W, x ∈ (⊥ : LieSubmodule K 𝔫 (Fin n → K)).ucs k → x ∈ U := by
    induction k with
    | zero => simp +contextual
    | succ k ih =>
      rw [LieSubmodule.ucs_succ]
      exact fun x hx mem ↦
        stops ⟨mem_transporter.2 fun a ha ↦ ih _ (stable ha x hx) (mem ⟨a, ha⟩), hx⟩
  exact fun x hx ↦ ascent m x hx (top.ge trivial)

/-- For a nil subalgebra `N` and `k ≥ n`, every product of `k` elements of `ad N` is zero: the
`k`-th step of Engel's flag is the whole space. -/
theorem engelFlag_eq_top (le : n ≤ k := by omega) : N.engelFlag k = ⊤ := by
  -- The flag has `F (j + 1) = F j` for some `j ≤ n`, so `F j` is everything.
  let F := N.engelFlag
  obtain ⟨j, j_le, pause⟩ : ∃ j ≤ n, F (j + 1) ≤ F j := by
    simpa using exists_succ_le_of_monotone (F := (F ·)) (monotone_engelFlag.comp Nat.mono_cast)
  have top : ⊤ ≤ F j := hN.le_of_transporter_inf_le (fun _ _ _ _ ↦ trivial) fun x hx ↦
    pause (mem_engelFlag_succ.2 (mem_transporter.1 hx.1))
  exact top_unique (top.trans (monotone_engelFlag (by omega)))

/-- A matrix that lowers Engel's flag by one step is nilpotent, so has the trace zero. -/
theorem trace_eq_zero {M} (lowers : M ∈ L.engelLowering N 1) : M.trace = 0 :=
  (isNilpotent_trace_of_isNilpotent (isNilpotent_of_mulVec_mem (F := (N.engelFlag ·)) rfl
    (hN.engelFlag_eq_top le_rfl) (lowers ·))).eq_zero

/-- A nil subalgebra is orthogonal to its normaliser for the Killing form: the subalgebra lowers
Engel's flag and the normaliser keeps it. -/
theorem le_killingPerp_normalizer : N ≤ L.killingPerp N.normalizer :=
  fun _ ha ↦ mem_killingPerp.2 fun _ hb ↦ (dotProduct_killing_mulVec_eq_trace ..).trans <|
    hN.trace_eq_zero <| mul_mem_engelLowering
      (normalizer_le_engelFiltration_zero hb) (le_engelFiltration_one ha)

/-- **Splitting of Engel's flag.** Let `O` be a valuation ring of `K`. There is a matrix `δ` with
entries in `O` such that, if `M` lowers Engel's flag of the nil subalgebra `N` by `j` steps, then
`[δ, M] - j M` lowers it by `j + 1` steps. If `N` contains the orthogonal complement of its
normaliser, the projection of `δ` to `𝔤` is the grading in Morozov's lemma. -/
theorem exists_commutator_sub_smul_mem (O : ValuationSubring K) :
    ∃ δ ∈ O.toSubring.matrix, ∀ j, ∀ M ∈ L.engelLowering N j,
      δ * M - M * δ - (j : K) • M ∈ L.engelLowering N (j + 1) := by
  -- Take `-δ`, where `δ` is a sum of projections over `O` along the steps `F k`.
  let F := N.engelFlag
  choose Q integral mem kills using fun k : ℕ ↦ O.exists_integral_projection_along (F k)
  let δ := ∑ k ∈ .range n, Q k
  -- On `F (k + 1) / F k` the first `k + 1` projections are the identity and the others vanish.
  have acts (k) (v) (hv : v ∈ F (k + 1)) : (k + 1) • v - δ *ᵥ v ∈ F k := by
    -- The cases `k < 0` and `k ≥ n` are trivial.
    obtain k | k := k
    case negSucc => simp_all [F, engelFlag_of_nonpos (k := .negSucc k + 1)]
    obtain le | lt := le_or_gt n k
    · exact (hN.engelFlag_eq_top (by grind)).ge trivial
    have early (i) (small : i ∈ Finset.range (k + 1)) : v - Q i *ᵥ v ∈ F k :=
      monotone_engelFlag (by grind) (mem i v)
    have late (i) (large : i ∉ Finset.range (k + 1)) : Q i *ᵥ v = 0 :=
      kills i v (monotone_engelFlag (by grind) hv)
    rw [sum_mulVec, ← Finset.sum_subset (Finset.range_mono lt) fun i _ ↦ late i]
    simpa [-zsmul_eq_mul, -nsmul_eq_mul, add_smul] using sum_mem early
  refine ⟨-δ, neg_mem (sum_mem fun k _ ↦ integral k), fun j M hM k v hv ↦ ?_⟩
  -- Compare `δ` on `v ∈ F (k + j + 1)` and on `M v ∈ F (k + 1)`.
  have expand : (-δ * M - M * -δ - (j : K) • M) *ᵥ v =
      (k + 1) • M *ᵥ v - δ *ᵥ M *ᵥ v - M *ᵥ ((k + j + 1) • v - δ *ᵥ v) := by
    simp [sub_mulVec, add_mulVec, smul_mulVec, neg_mulVec, mulVec_sub, mulVec_smul, -zsmul_eq_mul]
    module
  rw [← add_assoc] at hv
  rw [expand]
  exact sub_mem (acts k _ (hM _ v (by rwa [add_right_comm]))) (hM k _ (acts _ v hv))

end IsNilSubalgebra

end LieLattice
