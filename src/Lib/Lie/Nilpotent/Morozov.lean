import Lib.Lie.Nilpotent.Engel
import Lib.Lie.Representation.Sl2Spectrum
import Lib.Lie.Semisimple.Jordan

/-!
# Morozov's lemma

This file places a nil subalgebra (its elements are `ad`-nilpotent) of a semisimple Lie algebra in
the nilradical of a parabolic subalgebra. Let `𝔤 = Kⁿ` be the Lie algebra of a Lie lattice with
nondegenerate Killing form `B` over a field `K` of characteristic zero. A *grading* is an element
`h` with `ad h` diagonalisable and integer eigenvalues, the degrees. For some grading the nil
subalgebra has degrees `≥ 1`, and its normaliser has degrees `≥ 0` (`IsKilling.morozov`). The
radical of `B` on a normaliser is nil. So a subalgebra with zero centraliser that is not semisimple
has degrees `≥ 0` and a nonzero vector of degrees `≥ 1` for some grading
(`IsKilling.exists_not_disjoint_degreeGE_one`).

Passing to the radical on the normaliser enlarges the nil subalgebra `N`, so by induction it
contains the orthogonal complement of its normaliser. Then the filtration `A j` by the flag of `N`
(`engelFiltration`) is self-dual. So the projection to `𝔤` of a matrix that splits the flag
(`IsNilSubalgebra.exists_commutator_sub_smul_mem`) acts by `j` on `A j / A (j + 1)` and is the
grading; it comes with bounded denominators. The lemma is used in
`Lib.Lie.Nilpotent.BorelTits`, `Lib.Lie.Padic.Borel` and `New.Period.GaloisImage.Tate`.

Reference: Bourbaki, Groupes et algèbres de Lie, VIII §10, Cor. 2, as quoted in Jeannin, Analogues
of Morozov's theorem in characteristic p>0, 2023, §1.
-/

open Matrix Module.End Submodule

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {N V : Submodule K (Fin n → K)}
  {g : GL (Fin n) K}

/-- The radical `V ∩ V^⊥` of the Killing form on a subalgebra `V` is an ideal of `V`. -/
theorem isIdeal_inf_killingPerp (hV : V.IsSubalgebra) : (V ⊓ L.killingPerp V).IsIdeal V :=
  hV.isIdeal_inf fun a ha _ ↦ lie_mem_killingPerp (hV a ha)

/-- An automorphism that preserves `V` preserves the radical `P ∩ P^⊥` of the Killing form on the
normaliser `P` of `V`. -/
theorem mulVec_mem_normalizer_inf_killingPerp (hg : g ∈ L.autGroup K)
    (hV : ∀ x ∈ V, g.1 *ᵥ x ∈ V) : ∀ x ∈ V.normalizer ⊓ L.killingPerp V.normalizer,
      g.1 *ᵥ x ∈ V.normalizer ⊓ L.killingPerp V.normalizer := by
  have kept := mulVec_mem_transporter hg hV hV
  refine fun x hx ↦ ⟨kept x hx.1, mem_killingPerp.2 fun a ha ↦ ?_⟩
  obtain ⟨b, hb, rfl⟩ := (map_mulVecLin_eq_self_of_mapsTo kept).ge ha
  exact (IsHom.mulVec_dotProduct_killing _ _ hg g.isUnit).trans (mem_killingPerp.1 hx.2 b hb)

/-- Let `P` be the normaliser of the nil subalgebra `N`. If `N` contains the radical `P ∩ P^⊥`, then
it contains `P^⊥`, by Engel's theorem. -/
theorem IsNilSubalgebra.killingPerp_normalizer_le (hN : L.IsNilSubalgebra N)
    (radical_le : N.normalizer ⊓ L.killingPerp N.normalizer ≤ N) :
    L.killingPerp N.normalizer ≤ N :=
  -- `N` preserves `P^⊥`, and a vector `v ⟂ P` with `[N, v] ⊆ N` lies in the radical.
  hN.le_of_transporter_inf_le (fun a ha _ ↦ lie_mem_killingPerp
    (isSubalgebra_normalizer a (hN.isSubalgebra.le_normalizer ha))) radical_le

variable [CharZero K] (hL : L.IsKilling)
include hL

/-- Let `P` be the normaliser of a subspace of a semisimple Lie algebra in characteristic zero. The
radical `P ∩ P^⊥` of the Killing form on `P` is a subalgebra of `ad`-nilpotent elements. The
argument is that of Cartan's criterion. -/
theorem IsKilling.isNilSubalgebra_normalizer_inf_killingPerp (V : Submodule K (Fin n → K)) :
    L.IsNilSubalgebra (V.normalizer ⊓ L.killingPerp V.normalizer) := by
  refine ⟨(isIdeal_inf_killingPerp isSubalgebra_normalizer).isSubalgebra, fun a ha ↦ ?_⟩
  -- Normalisers and complements commute with extension of scalars. So let `K` be algebraically
  -- closed.
  wlog closed : IsAlgClosed K generalizing K
  · let Ω := AlgebraicClosure K
    let ι := algebraMap K Ω
    rw [← IsNilpotent.map_iff (f := ι.mapMatrix) (map_injective ι.injective), ι.mapMatrix_apply,
      map_ad]
    refine this (V.piBaseChange Ω) _ ?_ inferInstance
    simpa only [transporter_piBaseChange, killingPerp_piBaseChange, mem_inf,
      algebraMap_comp_mem_piBaseChange_iff, ι] using ha
  -- The semisimple part `s` of `a = s + x` is zero if it is orthogonal to all `h` with
  -- `ad h = φ(ad s)`.
  obtain ⟨s, x, rfl, semisimple, nilpotent, polynomial, commute⟩ :=
    hL.exists_eq_isSemisimple_add_isNilpotent a
  suffices L.ad K s = 0 by simpa [this] using nilpotent
  refine semisimple.isDiagonalizable.eq_zero_of_forall_trace_mul_applyFun fun φ ↦ ?_
  obtain ⟨h, ad_h⟩ : ∃ h, L.ad K h = (L.ad K s).applyFun (φ ·) :=
    hL.exists_ad_eq_applyFun semisimple.isDiagonalizable (by simp)
  -- As `ad h` is a polynomial in `ad a`, it preserves `V` and commutes with `x`. So `h` is
  -- orthogonal to `a` and to `x`.
  have h_polynomial : L.ad K h ∈ Algebra.adjoin K {L.ad K (s + x)} :=
    Algebra.adjoin_singleton_le
      (by simpa using sub_mem (Algebra.self_mem_adjoin_singleton K _) polynomial)
      (ad_h ▸ applyFun_mem_adjoin _ _)
  have a_perp : h ⬝ᵥ L.killing K *ᵥ (s + x) = 0 :=
    mem_killingPerp.1 ha.2 h (mulVec_mem_of_mem_adjoin_singleton h_polynomial ha.1)
  have x_perp : h ⬝ᵥ L.killing K *ᵥ x = 0 := killing_eq_zero_of_isNilpotent nilpotent
    (kerAd_le_of_mem_adjoin h_polynomial (lie_eq_zero_comm.1 commute))
  rw [← ad_h, ← dotProduct_killing_mulVec_eq_trace, killing_comm]
  simpa [mulVec_add, x_perp] using a_perp

/-- If `N` contains the orthogonal complement of its normaliser, then the filtration `A` by the flag
of `N` has `(A j)^⊥ ⊆ A (1 - j)` for all `j`. -/
theorem IsKilling.killingPerp_engelFiltration_le (complement : L.killingPerp N.normalizer ≤ N)
    (j : ℤ) : L.killingPerp (L.engelFiltration N j) ≤ L.engelFiltration N (1 - j) := by
  have natural (k : ℕ) : L.killingPerp (L.engelFiltration N k) ≤ L.engelFiltration N (1 - k) := by
    induction k with
    | zero =>
      exact (killingPerp_antitone normalizer_le_engelFiltration_zero).trans
        (complement.trans le_engelFiltration_one)
    | succ k ih =>
      -- If `x ⟂ A (k + 1)`, then `[N, x] ⟂ A k`.
      refine fun x hx ↦ transporter_engelFiltration_le (by omega) (mem_transporter.2 fun a ha ↦ ?_)
      simpa [neg_add_eq_sub] using ih (lie_mem_killingPerp (fun _ ↦ lie_mem_engelFiltration ha) hx)
  -- For negative `j` take complements.
  obtain ⟨k, rfl | rfl⟩ := j.eq_nat_or_neg
  · exact natural k
  · simpa [killingPerp_killingPerp (hL.isUnit_killing K), add_comm] using
      L.killingPerp_antitone (natural (k + 1))

variable (O : ValuationSubring K)

/-- Let the nil subalgebra `N` contain the orthogonal complement of its normaliser. Then the
filtration by Engel's flag of `N` (`engelFiltration`) is that of a grading `h` with degrees in
`[-n, n]`, where `n` is the dimension. The Killing pairings of `h` with the basis vectors lie in any
given valuation ring `O` of `K`. -/
theorem IsNilSubalgebra.exists_degreeGE_eq_engelFiltration (hN : L.IsNilSubalgebra N)
    (complement : L.killingPerp N.normalizer ≤ N) :
    ∃ h, (∀ j, (L.killing K *ᵥ h) j ∈ O) ∧ L.IsBoundedGrading n h ∧
      ∀ j, L.degreeGE h j = L.engelFiltration N j := by
  -- Project the matrix `δ` that splits the flag to `h ∈ 𝔤`. It acts by `j` on `A j / A (j + 1)`.
  let A := L.engelFiltration N
  have dual := hL.killingPerp_engelFiltration_le complement
  obtain ⟨δ, mem, splits⟩ := hN.exists_commutator_sub_smul_mem O
  have perfect := hL.isUnit_killing K
  let h := L.killingProj K δ
  have integral (j) : (L.killing K *ᵥ h) j ∈ O := by
    rw [← single_one_dotProduct j (_ *ᵥ h), dotProduct_killing_killingProj perfect, ad_single]
    exact sum_mem fun i _ ↦ O.toSubring.matrix.mul_mem (fun _ _ ↦ intCast_mem O.toSubring _) mem i i
  have acts {j x} (hx : x ∈ A j) : ⁅h, x⁆ - (j : K) • x ∈ A (j + 1) := by
    -- This vector is the projection of a matrix that lowers the flag by `j + 1` steps. So it is
    -- orthogonal to `A (-j)`.
    have projection :
        ⁅h, x⁆ - (j : K) • x = L.killingProj K (⁅δ, L.ad K x⁆ - (j : K) • L.ad K x) := by
      simp [h, killingProj_lie_ad perfect, killingProj_ad perfect]
    rw [projection, show j + 1 = 1 - -j by ring]
    refine dual (-j) <| mem_killingPerp.2 fun y hy ↦ ?_
    rw [dotProduct_killing_killingProj perfect]
    exact hN.trace_eq_zero (by simpa using! mul_mem_engelLowering hy (splits j _ hx))
  -- By Engel's theorem `A j = 0` for `j > n`, and by duality `A (-n) = 𝔤`.
  have bot {j x} (lt : (n : ℤ) < j) (hx : x ∈ A j) : x = 0 :=
    hL.eq_zero_of_forall_lie_eq_zero fun v ↦ hx 0 v (hN.engelFlag_eq_top.ge trivial)
  have top (x) : x ∈ A (-n) := by
    simpa [A] using dual (n + 1) (mem_killingPerp.2 fun y hy ↦ by simp [bot (lt_add_one _) hy])
  -- So `A j` has degrees from `j` to `n`.
  have le (j) : A j ≤ L.degrees h (.Icc j n) :=
    le_iSup_eigenspace_of_filtration (fun _ _ hx ↦ by simpa using acts hx) (fun _ lt _ ↦ bot lt) j
  have bounded : L.IsBoundedGrading n h := top_unique fun x _ ↦ le (-n) (top x)
  -- By duality the inclusions are equalities.
  replace le (j) : A j ≤ L.degreeGE h j := (le j).trans (degrees_mono Set.Icc_subset_Ici_self)
  refine ⟨h, integral, bounded, fun j ↦ le_antisymm ?_ (le j)⟩
  calc L.degreeGE h j = L.killingPerp (L.degreeGE h (1 - j)) :=
        (bounded.killingPerp_degrees hL).symm
    _ ≤ L.killingPerp (A (1 - j)) := killingPerp_antitone (le _)
    _ ≤ A j := by simpa using dual (1 - j)

/-- **Morozov's lemma.** Let `N` be a nil subalgebra of a semisimple Lie algebra of dimension `n`.
There is a grading `h` with degrees in `[-n, n]` for which `N` has degrees `≥ 1` and its normaliser
has degrees `≥ 0`. The Killing pairings of `h` with the basis vectors lie in a given valuation ring
`O` of `K`. The automorphisms that preserve `N` preserve each step of the filtration of `h`, the sum
of the degrees `≥ j`. -/
theorem IsKilling.morozov (hN : L.IsNilSubalgebra N) :
    ∃ h, (∀ j, (L.killing K *ᵥ h) j ∈ O) ∧ L.IsBoundedGrading n h ∧
      N.normalizer ≤ L.degreeGE h 0 ∧ N ≤ L.degreeGE h 1 ∧ ∀ g ∈ L.autGroup K,
        (∀ x ∈ N, g.1 *ᵥ x ∈ N) → ∀ j, ∀ x ∈ L.degreeGE h j, g.1 *ᵥ x ∈ L.degreeGE h j := by
  -- Assume the lemma for all larger nil subalgebras. The radical `R` of the Killing form on the
  -- normaliser of `N` is nil and contains `N`.
  induction N using WellFoundedGT.induction with | _ N ih => ?_
  let R := N.normalizer ⊓ L.killingPerp N.normalizer
  have le : N ≤ R := le_inf hN.isSubalgebra.le_normalizer hN.le_killingPerp_normalizer
  obtain equal | lt := le.eq_or_lt
  · -- If `R = N`, take the grading of the previous theorem. What preserves `N` preserves its flag,
    -- and so its filtration.
    obtain ⟨h, integral, bounded, eq⟩ :=
      hN.exists_degreeGE_eq_engelFiltration hL O (hN.killingPerp_normalizer_le equal.ge)
    refine ⟨h, integral, bounded, normalizer_le_engelFiltration_zero.trans (eq 0).ge,
      le_engelFiltration_one.trans (eq 1).ge, fun g hg maps j ↦ ?_⟩
    let Kept (U : Submodule K (Fin n → K)) := ∀ x ∈ U, g.1 *ᵥ x ∈ U
    have flag (k) : Kept (N.engelFlag k) :=
      Function.Iterate.rec Kept (by simp [Kept]) (fun _ ↦ mulVec_mem_transporter hg maps) _
    rw [eq]
    exact fun x hx k ↦ mulVec_mem_transporter hg (flag (k + j)) (flag k) x (hx k)
  · -- Else the grading for `R` serves: what normalises or preserves `N` does the same to `R`.
    obtain ⟨h, integral, bounded, nonneg, positive, keeps⟩ :=
      ih R lt (hL.isNilSubalgebra_normalizer_inf_killingPerp N)
    exact ⟨h, integral, bounded,
      (isIdeal_inf_killingPerp isSubalgebra_normalizer).normalizes.trans nonneg, le.trans positive,
      fun g hg maps ↦ keeps g hg (mulVec_mem_normalizer_inf_killingPerp hg maps)⟩

/-- Let the subalgebra `V` of a semisimple Lie algebra of dimension `n` have zero centraliser and
not be semisimple. There is a grading `h` with degrees in `[-n, n]` for which `V` has degrees `≥ 0`
and contains a nonzero vector of degrees `≥ 1`. The automorphisms that preserve `V` preserve the sum
of the degrees `≥ 1`. -/
theorem IsKilling.exists_not_disjoint_degreeGE_one (hV : V.IsSubalgebra)
    (free : V.centralizer = ⊥) (not_semisimple : ¬L.IsSemisimpleSubalgebra V) :
    ∃ h, L.IsBoundedGrading n h ∧ V ≤ L.degreeGE h 0 ∧ ¬Disjoint V (L.degreeGE h 1) ∧
      ∀ g ∈ L.autGroup K, (∀ x ∈ V, g.1 *ᵥ x ∈ V) →
        ∀ x ∈ L.degreeGE h 1, g.1 *ᵥ x ∈ L.degreeGE h 1 := by
  -- Take Morozov's grading for the radical of the Killing form on the normaliser of `V`.
  obtain ⟨h, -, bounded, nonneg, radical, keeps⟩ :=
    hL.morozov ⊤ (hL.isNilSubalgebra_normalizer_inf_killingPerp V)
  replace nonneg : V.normalizer ≤ L.degreeGE h 0 :=
    (isIdeal_inf_killingPerp isSubalgebra_normalizer).normalizes.trans nonneg
  refine ⟨h, bounded, hV.le_normalizer.trans nonneg, fun disjoint ↦ not_semisimple ?_,
    fun g hg maps ↦ keeps g hg (mulVec_mem_normalizer_inf_killingPerp hg maps) 1⟩
  -- If it were positive on no vector of `V`, then none would be orthogonal to the normaliser, of
  -- which `V` is an ideal.
  have regular : Disjoint V (L.killingPerp V.normalizer) :=
    disjoint_def.2 fun x hx perp ↦ disjoint.le_bot ⟨hx, radical ⟨hV x hx, perp⟩⟩
  exact IsIdeal.isSemisimpleSubalgebra ⟨hV, le_rfl⟩ (by simp [free]) regular

end LieLattice
