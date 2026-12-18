import Lib.Chevalley.Torus.Regular
import Lib.Lie.Automorphism.InnerGroup
import Lib.Lie.Padic.Exponential
import Lib.Lie.Root.Frame
import Lib.LinearAlgebra.Aeval
import Lib.LinearAlgebra.Rank.Basic

/-!
# Regular elements of Cartan subalgebras

This file shows that a single regular element controls a whole Cartan subalgebra. Let
`𝔤 = Kⁿ` be a Lie algebra with integer structure constants over an algebraically closed field `K` of
characteristic zero, and `𝔥 ≤ 𝔤` a semisimple subalgebra. A *frame* of `𝔥` is a Chevalley basis,
which chooses a Cartan subalgebra. A *grading* is an element `ν` with `ad ν` diagonalisable on `𝔤`
and integer eigenvalues (the degrees).

Integer combinations of commuting gradings are gradings, by `isBoundedGrading_sum` of
`Lib.Lie.Grading.Commuting`. So a fixed multiple of each coweight of `𝔥`, being a combination of
coroots, is a grading (`Frame.isBoundedGrading_factorial_smul`). An inner automorphism of `𝔥` that
fixes a regular semisimple element lies in the maximal torus, so it fixes the Cartan subalgebra of
that element pointwise (`IsSemisimpleSubalgebra.mulVec_eq_self`). These results are used in several
files of `New.Period.Denominator`.
-/

open Matrix Submodule

namespace LieLattice

variable {n m c e : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K]
  {𝔥 : Submodule K (Fin n → K)} {g : GL (Fin n) K}

/-- Let the roots of a Chevalley basis `G` of a subalgebra `𝔥` have values in `[-e, e]` on a
coweight. Its multiple by `(9 n)!` is a grading of the whole of `𝔤`, with degrees at most
`2 n² (9 n)! e` in absolute value. -/
theorem Frame.isBoundedGrading_factorial_smul (G : L.Frame K 𝔥 m) {ν}
    (le : ∀ k, |G.H.degree ν k| ≤ e) :
    L.IsBoundedGrading (2 * n ^ 2 * (9 * n).factorial * e) ((9 * n).factorial • G.coweight ν) := by
  -- The multiple is a sum of `m ≤ n` bounded multiples of coroots. The coroots commute, and they
  -- are gradings with degrees at most `n`.
  set N := (9 * n).factorial
  obtain ⟨r, r_le, eq⟩ : ∃ r : Fin m → ℤ, (∀ k, |r k| ≤ 2 * N) ∧
      ∀ ν, N • ν = ∑ k, (G.H.degree ν k * r k) • G.H.coroot k :=
    G.H.exists_nsmul_eq_sum_coroot (Nat.mul_le_mul_left 9 G.dim_le)
  let coroot (k : Fin m) := G.coweight (G.H.coroot k)
  have expansion : N • G.coweight ν = ∑ k, (G.H.degree ν k * r k) • coroot k := by
    simp only [← map_nsmul, eq, map_sum, map_zsmul, coroot]
  have commute (k l) : ⁅coroot k, coroot l⁆ = 0 :=
    G.isCartanIn.lie_eq_zero (G.coweight_mem_cartan _) (G.coweight_mem_cartan _)
  rw [expansion]
  refine isBoundedGrading_sum commute G.isBoundedGrading_coroot ?_
  simp_rw [abs_mul]
  grw [le, r_le, Fin.sum_const, G.dim_le]
  exact le_of_eq (by simp; ring)

/-- The multiple by `(9 n)!` of a coweight for a Chevalley basis is a grading of `𝔤`. -/
theorem Frame.isGradingElement_factorial_smul (G : L.Frame K 𝔥 m) (ν) :
    L.IsGradingElement ((9 * n).factorial • G.coweight ν) := by
  obtain ⟨e, le⟩ := Finite.exists_le fun k ↦ (G.H.degree ν k).natAbs
  exact (G.isBoundedGrading_factorial_smul (e := e) (by grind)).univ

/-- **An inner automorphism that fixes a regular element fixes its centraliser.** Let `𝔥` be a
semisimple subalgebra, and `a` a vector with `[a, 𝔥] ⊆ 𝔥` whose centraliser in `𝔥` is a Cartan
subalgebra. If a product `g` of exponentials of nilpotent elements of `𝔥` fixes `a`, then `g` fixes
every `z` with `[z, 𝔥] ⊆ 𝔥` and `[a, z] = 0`. -/
theorem IsSemisimpleSubalgebra.mulVec_eq_self [IsAlgClosed K] (h𝔥 : L.IsSemisimpleSubalgebra 𝔥)
    (hg : g ∈ L.elementaryGroup 𝔥) {a} (normal : a ∈ 𝔥.normalizer)
    (cartan : L.IsCartanIn 𝔥 (𝔥 ⊓ L.kerAd a)) (fixes : g.1 *ᵥ a = a) :
    ∀ z ∈ 𝔥.normalizer ⊓ L.kerAd a, g.1 *ᵥ z = z := by
  -- Take a frame `φ` of this Cartan subalgebra; `g` acts on `𝔥` as an elementary automorphism `s`
  -- of `F.H`.
  obtain ⟨F, eq : F.cartan = 𝔥 ⊓ L.kerAd a⟩ := cartan.exists_cartan_eq h𝔥
  obtain ⟨s, hs, frame : g.1 * F.φ = F.φ * s.1⟩ :=
    F.exists_restrict_mem_elementaryGroup (elementaryGroup_mono h𝔥.ad_mem hg)
  -- Let `π z` be the coordinates of the projection of `z` to `𝔥`. If `z` normalises `𝔥`, then
  -- `z - φ π z` centralises it, so `g` fixes this difference.
  obtain ⟨π, retract⟩ := F.exists_isRetract
  have fixes_iff {z} (hz : z ∈ 𝔥.normalizer) : g.1 *ᵥ z = z ↔ s.1 *ᵥ π *ᵥ z = π *ᵥ z := by
    have difference : g.1 *ᵥ z - z = F.φ *ᵥ s.1 *ᵥ π *ᵥ z - F.φ *ᵥ π *ᵥ z := by
      simpa [mulVec_sub, ← retract.mul_eq_proj, ← Matrix.mul_assoc, frame,
        sub_eq_sub_iff_sub_eq_sub]
        using mulVec_eq_self_of_mem_centralizer hg (h𝔥.sub_proj_mem_centralizer hz)
    rw [← sub_eq_zero, difference, sub_eq_zero, F.injective.eq_iff]
  -- The vector `π a` acts as `a`, so it is regular. As `s` fixes it, `s` lies in the torus.
  have regular : F.H.kerAd (π *ᵥ a) ≤ F.H.weightSpace K {0} := fun y hy ↦ by
    have commute : ⁅a, F.φ *ᵥ y⁆ = 0 := by
      rw [retract.lie_mulVec normal, F.H.mem_kerAd.1 hy, mulVec_zero]
    exact F.injective.mem_set_image.1 (eq.ge ⟨F.mulVec_mem y, commute⟩)
  have torus : s ∈ F.H.torus K := F.H.mem_torus_of_mulVec_eq
    (F.H.elementaryGroup_le_identityComponent hs) regular ((fixes_iff normal).1 fixes)
  -- So `s` fixes `π z`, which commutes with `π a` and hence has weight zero.
  refine fun z hz ↦ (fixes_iff hz.1).2 <|
    F.H.isLargeCharacteristic_of_charZero.mulVec_eq_self_of_mem_torus torus (regular ?_)
  rw [F.H.mem_kerAd, ← retract.mulVec_lie normal, mem_kerAd.1 hz.2, mulVec_zero]

end LieLattice
