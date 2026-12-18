import Lib.Hermitian.SpecialPoint.Basic
import Lib.Hermitian.Adele.Image
import Lib.Hermitian.Model.Marking
import Lib.Hermitian.Slice.Denominator
import Lib.Hermitian.PeriodMap.HodgeMetric

/-!
# Markings acting on rational subspaces

This file studies how the Galois action on level structures moves rational subalgebras. `D` is a
hermitian datum: a Lie algebra `𝔤` on `ℤⁿ` with a point of a Hermitian symmetric domain, in the role
of an adjoint Shimura datum. `T` is a model of an arithmetic quotient of the domain with a Galois
action on its congruence covers (`CongruenceTower`). A *marking* `u` is an automorphism of `𝔤 ⊗
𝔸_f`, congruent to `1` modulo a fixed multiple of `4`; it records how a field automorphism of `ℂ`
moves level structures. It *carries* a rational subspace `U` onto `U'` if `u (U ⊗ 𝔸_f) = U' ⊗ 𝔸_f`
(`IsAdelicImage`). A subalgebra is *normalised* by a point `y` of the domain if it is a sub-Hodge
structure at `y`.

Markings respect subalgebras and normalisers. As isometries of the Killing form, they
conjugate the orthogonal projections onto normalised subalgebras that they carry onto each other
(`isAdelicImage_iff_semiconjBy`). By Minkowski's lemma a marking whose powers move a subalgebra
among those normalised by one point preserves it (`isAdelicImage_self_of_pow`). This is
used in `Lib.Hermitian.Slice.Transport` and `Lib.Hermitian.SliceConjugation.Stable`.
-/

open Matrix Set Submodule FiniteAdele

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {u : T.K}
    {U U' : Submodule ℚ (Fin n → ℚ)}
  {y y' : Fin n → ℝ}

namespace Submodule.IsAdelicImage

variable (h : U.IsAdelicImage u.1 U')
include h

/-- A marking that carries `U` onto `U'` and `W` onto `W'` carries `{z | [U, z] ⊆ W}` onto
`{z | [U', z] ⊆ W'}`. -/
theorem transporter {W W'} (h' : W.IsAdelicImage u.1 W') :
    (U.transporter W).IsAdelicImage u.1 (U'.transporter W') := by
  simp only [IsAdelicImage, ← D.transporter_piBaseChange]
  exact (smul_transporter (g := u.1) u.2.1.mulVec_lie).trans (congrArg₂ _ h h')

/-- A marking carries subalgebras, the subspaces that lie in their normaliser, onto subalgebras. -/
theorem isSubalgebra (hU : U.IsSubalgebra) : U'.IsSubalgebra :=
  h.mono (h.transporter h) hU.le_normalizer

/-- A marking that carries `U` onto `U'` conjugates the orthogonal projection onto `U` to that onto
`U'`, being an isometry of the Killing form. -/
theorem semiconjBy_proj : SemiconjBy u.1.1 ((D.proj U).map ofRat) ((D.proj U').map ofRat) :=
  h.semiconjBy_orthogonalProj isUnit_one <| by
    rw [one_smul, D.map_killing, u.2.1.transpose_mul_killing_mul u.1.isUnit]

/-- Subspaces that a marking carries onto each other have the same denominator, that is, their
Killing-orthogonal projections have. -/
theorem den_eq : D.den U' = D.den U := h.semiconjBy_proj.den_eq u.2.2

end Submodule.IsAdelicImage

namespace HermitianDatum.CongruenceTower

/-- An element `γ` of `Γ`, read as a marking, carries `U` onto `γ U`. -/
theorem isAdelicImage_markingOfΓ (γ : T.Γ) : U.IsAdelicImage (T.markingOfΓ γ).1 (γ.1 • U) := by
  simpa [Function.comp_def] using! (U.piBaseChange_map FiniteAdele (γ.1.1.1.map (↑))).symm

variable (hU : D.IsNormalisedSubalgebra U y) (hU' : D.IsNormalisedSubalgebra U' y')
include hU hU'

/-- Let `U` and `U'` be subalgebras normalised by points of the domain. A marking `u`, an
automorphism of `𝔤 ⊗ 𝔸_f`, has `u (U ⊗ 𝔸_f) = U' ⊗ 𝔸_f` if and only if it conjugates the orthogonal
projection onto `U` to that onto `U'`. -/
theorem isAdelicImage_iff_semiconjBy : U.IsAdelicImage u.1 U' ↔
    SemiconjBy u.1.1 ((D.proj U).map ofRat) ((D.proj U').map ofRat) := by
  refine ⟨(·.semiconjBy_proj), fun conj ↦ ?_⟩
  -- A subspace is the kernel of `1 - π` for the projection `π` onto it.
  have ker {V} (hV : (D.killing ℚ).NondegenerateOn V) : (1 - D.proj V).mulVecLin.ker = V := by
    ext x
    simp [sub_eq_zero, eq_comm, ← hV.orthogonalProj_eq_self_iff, LieLattice.proj]
  have conj_sub : SemiconjBy u.1.1 ((1 - D.proj U).map ofRat) ((1 - D.proj U').map ofRat) := by
    simpa [Matrix.map_sub] using .sub_right (.one_right _) conj
  simpa only [ker hU.nondegenerateOn_killing, ker hU'.nondegenerateOn_killing] using
    isAdelicImage_ker conj_sub

omit hU hU' in
/-- **Rigidity.** Let `U` be a rational subspace of the Lie algebra `𝔤`, let `y` be a point of the
domain, and let `u` be a marking, so an automorphism of `𝔤 ⊗ 𝔸_f` that is `1` modulo `4`. If each
`u ^ k` maps `U ⊗ 𝔸_f` onto `V ⊗ 𝔸_f` for some rational subalgebra `V` normalised by `y`, then `u`
maps `U ⊗ 𝔸_f` onto itself. -/
theorem isAdelicImage_self_of_pow
    (moves : ∀ k : ℕ, ∃ V, D.IsNormalisedSubalgebra V y ∧ U.IsAdelicImage (u ^ k).1 V) :
    U.IsAdelicImage u.1 U := by
  -- The images `V k` have the denominator of `U`, so there are finitely many. The first is `U`.
  choose V hV image using moves
  have den (k) : (D.proj (V k)).den = D.den U := (image k).den_eq
  have finite : (range V).Finite := (finite_setOf_isNormalisedSubalgebra_den_eq (hV 0).mem _).subset
    (range_subset_iff.2 fun k ↦ ⟨hV k, den k⟩)
  suffices (V 0).IsAdelicImage u.1 (V 0) by
    simpa using ((image 0).trans this).trans (image 0).symm
  -- Let `v` be `u` as a matrix over `ℤ̂`. It conjugates the numerators `X k` of the projections.
  obtain ⟨v, eq : v.map ofProfinite = u.1, level : v.1.map (ProfiniteInt.reduce 4) = 1⟩ :=
    mem_congruenceSubgroup_iff_exists_profinite.1
      (FiniteAdele.congruenceSubgroup_anti T.four_dvd u.2.2)
  have := HasUniqueDiv.of_module_rat (Matrix (Fin n) (Fin n) FiniteAdele)
  let X (k) := (D.proj (V k)).num
  have integral (i j) :
      (V i).IsAdelicImage u.1 (V j) ↔ v.1 * (X i).map (↑) = (X j).map (↑) * v.1 := by
    rw [isAdelicImage_iff_semiconjBy (hV i) (hV j)]
    simp [X, ← (map_injective ofProfinite_injective).eq_iff, ← eq, SemiconjBy, Function.comp_def,
      map_num_eq_den_smul_map ofRat, den, den_ne_zero, -nsmul_eq_mul]
  -- It takes each to the next, and is `1` modulo `4`. So it fixes them by Minkowski's lemma.
  have orbit (k) : v.1 * (X k).map (↑) = (X (k + 1)).map (↑) * v.1 :=
    (integral ..).1 (by simpa [pow_succ'] using (image k).symm.trans (image (k + 1)))
  have fixed : X 1 = X 0 := eq_of_finite_orbit (by omega) _ level level
    (by simpa only [← range_comp'] using finite.image fun V ↦ (D.proj V).num) orbit 1
  rw [integral, orbit, fixed]

end HermitianDatum.CongruenceTower
