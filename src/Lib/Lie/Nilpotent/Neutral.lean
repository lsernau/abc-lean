import Lib.Lie.Grading.Filtration
import Lib.Lie.Representation.Sl2Spectrum
import Lib.LinearAlgebra.Small.RationalMatrix

/-!
# Neutral elements of a nilpotent element

This file studies the grading attached to a nilpotent element `e` of a Lie algebra by the middle
element of an `𝔰𝔩₂`-triple `(e, h, f)`. Here `𝔤 = Kⁿ` is the Lie algebra of a Lie lattice `L` (a Lie
ring on `ℤⁿ`) over a field `K`, of characteristic zero after the first lemmas. An element `h`
is *neutral* for `e` if it lies in the image of `ad e` and `[h, e] = 2 e`, as in the
Jacobson–Morozov theorem.

Then `ad h` is diagonalisable with integer eigenvalues, the *degrees*, in `[-n, n]`
(`IsNeutral.isBoundedGrading`); two of the three relations of `𝔰𝔩₂` suffice for this. The kernel of
`(ad e) ^ m` has degrees `≥ 1 - m`. If the degrees lie in `[-2, 2]`, then `ad e` maps the degrees
`≥ -1` onto the degrees `≥ 1` (`IsNeutral.exists_lie_eq_of_mem_degreeGE`). This is used for coroots
and for cusps (`Lib.Hermitian.Cusp`).

Reference: Etingof, MIT 18.757, 2023, Lecture 17, exercises (vi)–(ix); Bourbaki, Groupes et algèbres
de Lie, VIII §11 (Jacobson–Morozov).
-/

open Matrix Module Polynomial

namespace LieLattice

variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]

/-- `h` is a neutral element for `e`: it lies in the image of `ad e`, and `[h, e] = 2 e`. For
`e ≠ 0` in characteristic zero these are the middle elements of the `𝔰𝔩₂`-triples `(e, h, f)`,
by Morozov's lemma on such triples, which is not the one of `Lib.Lie.Nilpotent.Morozov` and is not
proved here; the definition allows `e = h = 0` and does not choose `f`. -/
structure IsNeutral (e h : Fin n → K) : Prop where
  /-- `h` lies in the image of `ad e`. -/
  exists_ad_mulVec_eq : ∃ a, ⁅e, a⁆ = h
  /-- `e` has degree two for `h`. -/
  ad_h_e : ⁅h, e⁆ = (2 : K) • e

variable {L} {e h a v : Fin n → K} {k : ℤ}

/-- `e` has degree two for a neutral element `h` of `e`. -/
theorem IsNeutral.mem_degreePart_two (N : L.IsNeutral e h) : e ∈ L.degreePart h 2 :=
  mem_degreePart.2 (mod_cast N.ad_h_e)

/-- An `ad`-nilpotent element is orthogonal to its centraliser for the Killing form. -/
theorem killing_eq_zero_of_isNilpotent (nilpotent : IsNilpotent (L.ad K e))
    (commute : ⁅a, e⁆ = 0) : a ⬝ᵥ L.killing K *ᵥ e = 0 := by
  rw [dotProduct_killing_mulVec_eq_trace]
  exact (isNilpotent_trace_of_isNilpotent
    ((commute_ad_of_lie_eq_zero commute).isNilpotent_mul_left nilpotent)).eq_zero

variable [CharZero K]

/-- For a nondegenerate Killing form, a vector that is orthogonal to the centraliser of `e` lies in
the image of `ad e`. -/
theorem exists_lie_eq_of_killing_eq_zero (hL : L.IsKilling)
    (perp : ∀ a, ⁅e, a⁆ = 0 → a ⬝ᵥ L.killing K *ᵥ v = 0) : ∃ w, ⁅e, w⁆ = v := by
  -- The adjoint of `ad e` is `-ad e`, so the orthogonal of its image is its kernel.
  have nondegenerate := hL.isUnit_killing K
  refine (killingPerp_killingPerp nondegenerate (L.ad K e).mulVecLin.range).le
    (mem_killingPerp.2 fun a ha ↦ perp a ?_)
  rw [mem_perp_range, transpose_ad_mul_killing, neg_mulVec, neg_eq_zero, ← mulVec_mulVec] at ha
  exact mulVec_injective_of_isUnit nondegenerate (by simpa using ha)

/-- **Jacobson's lemma.** If `x ∈ [U, V]` commutes with `U`, then `ad x` is nilpotent. -/
theorem isNilpotent_ad_of_mem_bracket {U V : Submodule K (Fin n → K)} {x} (mem : x ∈ ⁅U, V⁆)
    (central : x ∈ U.centralizer) : IsNilpotent (L.ad K x) := by
  -- It suffices that `tr (ad x ∘ g) = 0` for each polynomial `g` in `ad x`. This trace vanishes on
  -- `[U, V]` if `g` commutes with `ad U`, which it does because `ad x` does.
  refine isNilpotent_of_trace_mul_eq_zero fun g hg ↦
    trace_ad_mul_eq_zero_of_commute mem fun a ha ↦ ?_
  have commute : Commute (L.ad K a) (L.ad K x) := (commute_ad_of_lie_eq_zero (central a ha)).symm
  exact Algebra.commute_of_mem_adjoin_singleton_of_commute hg commute

/-- In characteristic zero, if `[h, e] = c e` with `c ≠ 0`, then `ad e` is nilpotent. -/
theorem isNilpotent_ad_of_lie_eq_smul {c : K} (ne : c ≠ 0) (eigen : ⁅h, e⁆ = c • e) :
    IsNilpotent (L.ad K e) := by
  have mem : ⁅h, e⁆ ∈ ⁅K ∙ e, (⊤ : Submodule K _)⁆ := Submodule.lie_mem_comm.1
    (Submodule.lie_mem_lie (Submodule.mem_span_singleton_self e) trivial)
  rw [eigen, Submodule.smul_mem_iff _ ne] at mem
  exact isNilpotent_ad_of_mem_bracket mem
    (Submodule.mem_centralizer_span_singleton_iff.2 (lie_self e))

/-- If `[h, e] = e`, the multiples of `e` are nilpotent. -/
theorem isNilpotent_ad_smul (lie_eq : ⁅h, e⁆ = e) (a : K) : IsNilpotent (L.ad K (a • e)) :=
  isNilpotent_ad_of_lie_eq_smul (h := h) one_ne_zero (by simp [lie_eq])

/-! ### The grading of a neutral element -/

namespace IsNeutral

variable (N : L.IsNeutral e h)
include N

/-- If `e` has a neutral element, then `(ad e) ^ n = 0`, where `n` is the dimension. -/
theorem ad_pow_eq_zero : L.ad K e ^ n = 0 :=
  pow_eq_zero_of_isNilpotent_of_card_le (isNilpotent_ad_of_lie_eq_smul two_ne_zero N.ad_h_e)
    (by simp)

/-- If `h` is neutral for `e`, then the kernel of `(ad e) ^ m` has degrees in `[1 - m, n]`. -/
theorem mem_degrees_Icc {m : ℕ} (kills : L.ad K e ^ m *ᵥ v = 0) :
    v ∈ L.degrees h (.Icc (1 - m) n) := by
  -- With `h = [e, a]` the maps `ad e`, `ad a` and `ad h` satisfy two of the relations of `𝔰𝔩₂`.
  obtain ⟨a, ha⟩ := N.exists_ad_mulVec_eq
  let ad (x) := (L.ad K x).toLin'
  have lie_e_a : ⁅ad e, ad a⁆ = ad h := LinearMap.ext (by simp [ad, ← ha, Ring.lie_def])
  have lie_h_e : ⁅ad h, ad e⁆ = (2 : K) • ad e :=
    LinearMap.ext (by simp [ad, Ring.lie_def, leibniz_lie h, N.ad_h_e])
  have nilpotent : ad e ^ (n + 1) = 0 := by simp [ad, ← toLin'_pow, pow_succ, N.ad_pow_eq_zero]
  exact End.mem_iSup_eigenspace_of_pow_apply_eq_zero lie_e_a lie_h_e nilpotent
    (by simpa [ad, ← toLin'_pow])

/-- For a neutral element `h`, the map `ad h` is diagonalisable with integer eigenvalues in
`[-n, n]`, where `n` is the dimension. -/
theorem isBoundedGrading : L.IsBoundedGrading n h :=
  Submodule.eq_top_iff'.2 fun v ↦ by
    simpa using N.mem_degrees_Icc (m := n + 1) (v := v) (by simp [pow_succ, N.ad_pow_eq_zero])

/-- A vector of negative degree for `h` that commutes with `e` is zero. -/
theorem eq_zero_of_neg (kills : ⁅e, v⁆ = 0) (mem : v ∈ L.degreePart h k) (neg : k < 0) :
    v = 0 :=
  eq_zero_of_mem_degrees mem (N.mem_degrees_Icc (m := 1) (by simpa))

/-- Let `h` be neutral for `e`, with all degrees in `[-2, 2]`. Then `ad e` maps the part of degree
`≥ -1` onto the part of degree `≥ 1`. -/
theorem exists_lie_eq_of_mem_degreeGE (grading : L.IsBoundedGrading 2 h)
    (hv : v ∈ L.degreeGE h 1) : ∃ u ∈ L.degreeGE h (-1), ⁅e, u⁆ = v := by
  -- Let `h = [e, a]` and `v = [h, w]` with `w` of degrees `≥ 1`. Then `w` commutes with `e`, so
  -- `v = [e, [a, w]]`. As `a` has degrees `≥ -2`, the vector `[a, w]` has degrees `≥ -1`.
  obtain ⟨a, ha⟩ := N.exists_ad_mulVec_eq
  obtain ⟨w, hw, rfl : ⁅h, w⁆ = v⟩ := degrees_le_map_ad (S := .Ici 1) (by simp) hv
  have commute : ⁅e, w⁆ = 0 := grading.lie_eq_zero N.mem_degreePart_two hw
  exact ⟨⁅a, w⁆, lie_mem_degrees (grading.ge trivial) hw,
    by rw [leibniz_lie, ha, commute, lie_zero, add_zero]⟩

end IsNeutral

end LieLattice
