import Lib.Lie.Subalgebra.Reductive

/-!
# The parabolic subalgebra of Borel and Tits

Borel and Tits attach a canonical parabolic subgroup to each subgroup that is not reductive. This
file has a form for Lie algebras. Here `H` is a semisimple Lie algebra on `ℤⁿ` with a Chevalley
basis, over a field `K` of characteristic zero, and `𝔥` its Cartan subalgebra. A coweight gives each
basis vector an integer *degree*. The degrees `≥ 0` form a parabolic subalgebra, and the degrees
`≥ 1` its nilradical.

Let `K` be algebraically closed, and let the subalgebra `W` hold a regular coweight and not be
semisimple. Then `W` has degrees `≥ 0` for some coweight `ν ≠ 0`, and for each automorphism `u` that
preserves `W` the vector `u ν` has degrees `≥ 0` for every coweight `μ` such that no root is
positive on `ν` and negative on `μ` (`IsRegular.borel_tits`, used in
`New.Period.Denominator.Envelope.ResidueCharZero`). If `W` has a nonzero centraliser, take `ν` with
the kernel of `ad` of a vector in it. Otherwise move the grading of Morozov's lemma into `𝔥`.

Reference: Borel–Tits, Éléments unipotents et sous-groupes paraboliques de groupes réductifs
I, 1971.
-/

open Matrix Submodule LieLattice

namespace ChevalleyLattice

variable {n : ℕ} {H : ChevalleyLattice n} {K : Type} [Field K] [CharZero K] {η : Fin H.rank → ℤ}

/-- A vector has its degrees for a coweight in `S` if and only if its other entries vanish. -/
theorem mem_degrees_coweight {S x} :
    x ∈ H.degrees (H.coweight K η) S ↔ ∀ i, H.degree η i ∉ S → x i = 0 := by
  -- The standard basis is a frame, with the identity matrix.
  let F := IsHom.frame (one_mem (H.autGroup K))
  have iff : 1 *ᵥ x ∈ H.degrees (1 *ᵥ H.coweight K η) S ↔ ∀ i, H.degree η i ∉ S → x i = 0 :=
    F.mulVec_mem_degrees_iff
  rwa [one_mulVec, one_mulVec] at iff

namespace IsRegular

variable (regular : H.IsRegular η) {W : Submodule K (Fin n → K)} (mem : H.coweight K η ∈ W)
  [IsAlgClosed K] (hW : W.IsSubalgebra) (not_semisimple : ¬ H.IsSemisimpleSubalgebra W)
include regular mem hW not_semisimple

/-- Let `K` be algebraically closed, and let the subalgebra `W` contain a regular coweight and not
be semisimple. Then `W` lies in the parabolic subalgebra of some coweight `ν ≠ 0` with degrees at
most `8 ^ n`, and the automorphisms that preserve `W` map `[ν, W]` into the nilradical. -/
theorem exists_le_degreeGE : ∃ ν ≠ 0, H.IsBoundedGrading (8 ^ n) (H.coweight K ν) ∧
    W ≤ H.degreeGE (H.coweight K ν) 0 ∧ ∀ u ∈ H.autGroup K, (∀ a ∈ W, u.1 *ᵥ a ∈ W) →
      ∀ a ∈ W, u.1 *ᵥ ⁅H.coweight K ν, a⁆ ∈ H.degreeGE (H.coweight K ν) 1 := by
  obtain nontrivial | free := ne_or_eq W.centralizer ⊥
  · -- A vector `z ≠ 0` that commutes with `W` lies in `𝔥`, so some coweight has its centraliser. It
    -- is not zero, as `z` is not central.
    obtain ⟨z, central, z_ne⟩ := (Submodule.ne_bot_iff _).1 nontrivial
    have toral : z ∈ H.weightSpace K {0} :=
      mem_weightSpace_zero_of_lie_eq_zero (by simpa) (mem_centralizer_iff.1 central _ mem)
    obtain ⟨ν, bounded, -, kernel : H.kerAd (H.coweight K ν) = H.kerAd z⟩ :=
      exists_coweight_kerAd_eq toral
    have le : W ≤ H.kerAd (H.coweight K ν) := fun x hx ↦ kernel.ge (central x hx)
    have ne : ν ≠ 0 := fun zero ↦ z_ne <| H.isKilling.eq_zero_of_forall_lie_eq_zero fun x ↦
      kernel.le (by simp [zero])
    exact ⟨ν, ne, bounded, fun a ha ↦ mem_degrees_of_subset (mem_degreePart_zero.2 (le ha)),
      fun u _ _ a ha ↦ by simp [mem_kerAd.1 (le ha)]⟩
  -- Otherwise take a coweight `g + m` with the filtration of Morozov's grading `g`.
  obtain ⟨g, bounded : H.IsBoundedGrading n g, nonneg : W ≤ H.degreeGE g 0,
      meets : ¬Disjoint W (H.degreeGE g 1), keeps : ∀ u ∈ H.autGroup K, (∀ x ∈ W, u.1 *ᵥ x ∈ W) →
        ∀ x ∈ H.degreeGE g 1, u.1 *ᵥ x ∈ H.degreeGE g 1⟩ :=
    H.isKilling.exists_not_disjoint_degreeGE_one hW free not_semisimple
  obtain ⟨m, hm, ν, eq : g + m = H.coweight K ν⟩ :=
    regular.exists_add_eq_coweight bounded (nonneg mem)
  have graded : H.IsBoundedGrading n (H.coweight K ν) := eq ▸ bounded.add hm
  have same (j) : H.degreeGE g j = H.degreeGE (H.coweight K ν) j := by
    rw [← eq, bounded.degreeGE_add hm]
  simp only [same] at nonneg meets keeps
  -- It is not zero, as some nonzero vector has positive degrees.
  have ne : ν ≠ 0 := fun zero ↦ meets <| disjoint_def.2 fun x _ positive ↦
    eq_zero_of_mem_degrees positive (mem_degreePart_zero.2 (by simp [zero]))
  exact ⟨ν, ne, graded.mono (Nat.lt_pow_self (by norm_num)).le, nonneg,
    fun u hu maps a ha ↦ keeps u hu maps _ (lie_mem_degreeGE_one (nonneg ha))⟩

/-- **A form of the theorem of Borel and Tits for Lie algebras.** Let `K` be algebraically closed,
and let the subalgebra `W` hold a regular coweight and not be semisimple. Then `W` lies in the
parabolic subalgebra of some coweight `ν ≠ 0` on which the roots are bounded. If no wall separates
`ν` from the coweight `μ`, the conjugates of `ν` under the automorphisms that preserve `W` lie in
the parabolic subalgebra of `μ`. -/
theorem borel_tits : ∃ ν ≠ 0, (∀ i, |H.degree ν i| ≤ 8 ^ n) ∧ W ≤ H.degreeGE (H.coweight K ν) 0 ∧
    ∀ μ, H.SameSide ν μ → ∀ u ∈ H.autGroup K, (∀ a ∈ W, u.1 *ᵥ a ∈ W) →
      u.1 *ᵥ H.coweight K ν ∈ H.degreeGE (H.coweight K μ) 0 := by
  obtain ⟨ν, ne, bounded, nonneg, raises⟩ := regular.exists_le_degreeGE mem hW not_semisimple
  -- The values of the roots are the degrees of the root vectors.
  have ν_le (i) : |H.degree ν i| ≤ 8 ^ n := by
    simpa [abs_le] using
      bounded.mem_of_mem_degreePart (by simp) (mem_degreePart.2 (coweight_lie_single ν i))
  refine ⟨ν, ne, ν_le, nonneg, fun μ side u hu maps ↦ mem_degrees_coweight.2 fun i neg ↦ ?_⟩
  -- Write `η = u a` with `a ∈ W`. Then `[u ν, η] = u [ν, a]` has positive degrees for `ν`.
  obtain ⟨a, ha, image : u.1 *ᵥ a = H.coweight K η⟩ :=
    (map_mulVecLin_eq_self_of_mapsTo maps).ge mem
  have bracket : ⁅H.coweight K η, u.1 *ᵥ H.coweight K ν⁆ ∈ H.degreeGE (H.coweight K ν) 1 := by
    rw [lie_mem_comm, ← image, ← IsHom.mulVec_lie hu]
    exact raises u hu maps a ha
  -- A root `i` that is negative on `μ` is not positive on `ν`, and not zero on `η`.
  have entry : H.degree η i * (u.1 *ᵥ H.coweight K ν) i = 0 := by
    simpa only [coweight_lie_apply] using
      mem_degrees_coweight.1 bracket i fun pos ↦ neg (side i trivial pos)
  have root : H.wt i ≠ 0 := wt_ne_zero_of_degree_ne_zero fun zero ↦ neg zero.ge
  exact (mul_eq_zero.1 entry).resolve_left (mod_cast regular i root)

end IsRegular

end ChevalleyLattice
