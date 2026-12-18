import Lib.Lie.Nilpotent.Morozov
import Lib.Lie.Padic.Exponential
import Lib.Lie.Padic.Coset
import Lib.Lie.Root.SplitElement

/-!
# Nilpotent elements of an `l`-adic Lie lattice

Let `𝔤` be the Lie algebra of a Lie lattice `L` of rank `n` over `ℚ_l`, with nondegenerate Killing
form. It is *quasi-split* if it has a *regular grading*: an element `h` with `ad h` diagonalisable,
integer eigenvalues and commutative centraliser. The degrees `≥ 0` then form a Borel subalgebra.

Then an endomorphism that nearly fixes the nilpotent elements is near `1`, with bounds that depend
only on `L` and `l` (`IsRegularGrading.norm_sub_one_le`). The idea is that they generate `𝔤`:
Morozov's lemma gives a bounded grading for the Borel subalgebra, and by the Casimir identity every
vector is a sum of brackets of bounded size. This is used in
`New.Shimura.CanonicalTower.LevelDetection`, and `IsQuasiSplitAtAllPrimes` in `New.Period`.

At good reduction Morozov's grading `h` for a nilpotent `e` is integral. So the powers of `l ^ h`
contract `e` and keep the denominators of its stabiliser (`HasGoodReductionUpTo.exists_contraction`,
used in `New.Period.ToralLift.CommonTorus`).
-/

open Matrix IsUltrametricDist

open scoped Matrix.Norms.Elementwise

variable {n l : ℕ} [Fact l.Prime]

namespace LieLattice

variable (L : LieLattice n) {h : Fin n → ℚ_[l]}

/-- The Lie algebra of `L` is quasi-split over `ℚ_l` for every prime `l`: it has a grading with
commutative centraliser, whose part of degree `≥ 0` is a Borel subalgebra. -/
def IsQuasiSplitAtAllPrimes : Prop := ∀ (l : ℕ) [Fact l.Prime], ∃ h :
    Fin n → ℚ_[l], L.IsRegularGrading h

variable {L}

/-- **Morozov's lemma with a bound.** With good reduction up to `b`, a nil subalgebra `N` has
positive degrees for a grading `g` of norm at most `b`. The automorphisms that preserve `N` preserve
the filtration by the degrees. -/
theorem HasGoodReductionUpTo.exists_le_degreeGE_one {c b N}
    (hL : L.HasGoodReductionUpTo (padicAbs l) c b) (nil : L.IsNilSubalgebra N) :
    ∃ g, L.IsBoundedGrading n g ∧ N ≤ L.degreeGE g 1 ∧ (padicAbs l).supNorm g ≤ b ∧
      ∀ u ∈ L.autGroup ℚ_[l], (∀ x ∈ N, u.1 *ᵥ x ∈ N) →
        ∀ j, ∀ x ∈ L.degreeGE g j, u.1 *ᵥ x ∈ L.degreeGE g j := by
  -- The Killing pairings of `g` with the basis vectors lie in `ℤ_l`, so `‖g‖ ≤ b` by duality.
  obtain ⟨g, integral, grading, -, positive, keeps⟩ := hL.isKilling.morozov
    ((padicAbs l).valuationSubring Fact.out) nil
  have pos := hL.bound_pos
  refine ⟨g, grading, positive, ?_, keeps⟩
  grw [hL.supNorm_le_mul_supNorm_killing, (AbsoluteValue.supNorm_le_iff zero_le_one).2 integral,
    mul_one]

/-- If an endomorphism `u` of the Lie algebra moves `e` and `e'` by at most `δ ≤ 1` times their
norms, then it moves their bracket by at most `δ ‖e‖ ‖e'‖`. -/
theorem IsHom.norm_sub_one_mulVec_lie_le {u : Matrix (Fin n) (Fin n) ℚ_[l]}
    (hom : L.IsEndomorphism u) {δ} (le_one : δ ≤ 1) {e e'} (he : ‖(u - 1) *ᵥ e‖ ≤ δ * ‖e‖)
    (he' : ‖(u - 1) *ᵥ e'‖ ≤ δ * ‖e'‖) : ‖(u - 1) *ᵥ ⁅e, e'⁆‖ ≤ δ * (‖e‖ * ‖e'‖) := by
  have image : ‖u *ᵥ e'‖ ≤ ‖e'‖ := by
    grw [← sub_add_cancel u 1, add_mulVec, norm_add_le_max, he', le_one, one_mul, one_mulVec,
      max_self]
  have expand : (u - 1) *ᵥ ⁅e, e'⁆ = ⁅(u - 1) *ᵥ e, u *ᵥ e'⁆ + ⁅e, (u - 1) *ᵥ e'⁆ := by
    simp [sub_mulVec, hom.mulVec_lie]
  grw [expand, norm_add_le_max, norm_lie_le, norm_lie_le, image, he, he', mul_assoc,
    mul_left_comm ‖e‖, max_self]

/-- **An endomorphism that nearly fixes the nilpotent elements is near `1`.** Let the Lie algebra
over `ℚ_l` have a regular grading (one with commutative centraliser), and good reduction up to `b`.
If the endomorphism `u` moves each nilpotent element `e` by at most `δ ‖e‖`, where `0 ≤ δ ≤ 1`, then
`‖u - 1‖ ≤ b ^ (8 n + 1) δ`. -/
theorem IsRegularGrading.norm_sub_one_le (split : L.IsRegularGrading h) {d} {b δ : ℝ}
    (hL : L.HasGoodReductionUpTo (padicAbs l) d b) {u : Matrix (Fin n) (Fin n) ℚ_[l]}
    (hom : L.IsEndomorphism u) (nonneg : 0 ≤ δ) (le_one : δ ≤ 1)
    (moves : ∀ e, IsNilpotent (L.ad ℚ_[l] e) → ‖(u - 1) *ᵥ e‖ ≤ δ * ‖e‖) :
    ‖u - 1‖ ≤ b ^ (8 * n + 1) * δ := by
  -- Morozov's lemma gives a bounded grading `g` that is positive on the nilradical of the Borel
  -- subalgebra of `h`. Its projections are bounded.
  have pos := hL.bound_pos
  have nil : L.IsNilSubalgebra (L.degreeGE h 1) :=
    ⟨fun _ ha _ hb ↦ lie_mem_degrees ha hb, fun _ ↦ split.split.isNilpotent_ad_of_mem_degreeGE_one⟩
  obtain ⟨g, grading, positive, g_le, -⟩ := hL.exists_le_degreeGE_one nil
  have proj (i x) : ‖L.degreeProj g i *ᵥ x‖ ≤ b ^ (4 * n) * ‖x‖ := by
    simpa only [supNorm_eq_norm] using hL.supNorm_degreeProj_le g_le grading hL.dim_lt.le i x
  -- What commutes with `g` is orthogonal to the nilradical, so lies in the Borel subalgebra.
  have borel {a} (ha : a ∈ L.degreePart g 0) : a ∈ L.degreeGE h 0 :=
    (split.split.killingPerp_degrees (S := .Ici 1) hL.isKilling).le <|
      mem_killingPerp.2 fun e he ↦ killing_eq_zero_of_mem_degrees (positive he) ha
  -- Of two homogeneous vectors the bracket is nilpotent, or both are.
  have near {e i} (degree : e ∈ L.degreePart g i) (ne : i ≠ 0) : ‖(u - 1) *ᵥ e‖ ≤ δ * ‖e‖ :=
    moves e (isNilpotent_ad_of_lie_eq_smul (Int.cast_ne_zero.2 ne) (mem_degreePart.1 degree))
  have homogeneous {e e' i j} (he : e ∈ L.degreePart g i) (he' : e' ∈ L.degreePart g j) :
      ‖(u - 1) *ᵥ ⁅e, e'⁆‖ ≤ δ * (‖e‖ * ‖e'‖) := by
    obtain ⟨rfl, rfl⟩ | ne | ⟨ne, ne'⟩ : i = 0 ∧ j = 0 ∨ i + j ≠ 0 ∨ i ≠ 0 ∧ j ≠ 0 := by omega
    · grw [moves _ (nil.2 _ (split.lie_mem_degreeGE (borel he) (borel he'))), norm_lie_le]
    · grw [near (lie_mem_degrees he he') ne, norm_lie_le]
    · exact hom.norm_sub_one_mulVec_lie_le le_one (near he ne) (near he' ne')
  -- So `u` nearly fixes all brackets.
  have bracket (y z) : ‖(u - 1) *ᵥ ⁅y, z⁆‖ ≤ δ * (b ^ (4 * n) * ‖y‖ * (b ^ (4 * n) * ‖z‖)) := by
    conv_lhs => rw [← grading.sum_degreeProj_mulVec y, ← grading.sum_degreeProj_mulVec z]
    simp only [sum_lie, lie_sum, mulVec_sum]
    refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ ↦
      norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ ↦ ?_
    grw [homogeneous (grading.degreeProj_mulVec_mem i y) (grading.degreeProj_mulVec_mem j z), proj,
      proj]
  -- By the Casimir identity `x` is the sum of the `[[x, e], e']` over dual bases, with `‖e'‖ ≤ b`.
  have perfect : IsUnit (L.killing ℚ_[l]) := hL.isKilling.isUnit_killing _
  rw [← matrixNorm_padicAbs]
  refine (padicAbs l).matrixNorm_le_of_forall_supNorm_mulVec_le (by positivity) fun x ↦ ?_
  simp only [supNorm_eq_norm]
  conv_lhs => rw [← L.sum_lie_lie_killing_inv_eq_self perfect x, mulVec_sum]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun a _ ↦ ?_
  have dual : ‖(L.killing ℚ_[l])⁻¹ *ᵥ Pi.single a 1‖ ≤ b := by
    have := perfect.invertible
    grw [← supNorm_eq_norm, hL.supNorm_le_mul_supNorm_killing, mulVec_mulVec,
      mul_inv_of_invertible, one_mulVec, supNorm_eq_norm, Pi.norm_single, norm_one, mul_one]
  grw [bracket, norm_lie_le, dual, Pi.norm_single, norm_one]
  exact le_of_eq (by ring)

/-- **Contraction.** At a prime of good reduction let `e ≠ 0` be nilpotent. There is an automorphism
`τ` such that conjugation by its powers does not raise the norm (the largest absolute value of an
entry) of an automorphism that fixes `e`, while the norms of the `τ ^ N e` decrease strictly. -/
theorem HasGoodReductionUpTo.exists_contraction {d} (hL : L.HasGoodReductionUpTo (padicAbs l) d 1)
    {e} (nilpotent : IsNilpotent (L.ad ℚ_[l] e)) (ne : e ≠ 0) : ∃ τ ∈ L.autGroup ℚ_[l],
      (∀ g ∈ L.autGroup ℚ_[l], g.1 *ᵥ e = e → ∀ N : ℕ, ‖(τ ^ N * g * (τ ^ N)⁻¹).1‖ ≤ ‖g.1‖) ∧
      StrictAnti fun N : ℕ ↦ ‖(τ ^ N).1 *ᵥ e‖ := by
  -- Morozov's grading `h` for the line of `e` is integral.
  have nil : L.IsNilSubalgebra (ℚ_[l] ∙ e) := by
    constructor <;> simp [Submodule.IsSubalgebra, Submodule.mem_span_singleton,
      nilpotent.smul]
  obtain ⟨h, grading, positive, h_le, keeps⟩ := hL.exists_le_degreeGE_one nil
  replace positive : e ∈ L.degreeGE h 1 := positive (Submodule.mem_span_singleton_self e)
  -- Take `l ^ h`.
  let τ := L.gradingCocharacter h
  have scales {t : ℚ_[l]ˣ} (le : ‖t.1‖ ≤ 1) {k x} (hx : x ∈ L.degreeGE h k) :
      ‖(τ t).1 *ᵥ x‖ ≤ ‖t.1‖ ^ k * ‖x‖ := by
    simpa [supNorm_eq_norm] using hL.supNorm_gradingCocharacter_le h_le grading hL.dim_lt.le le hx
  let c : ℚ_[l]ˣ := .mk0 l (NeZero.ne _)
  have small : ‖c.1‖ < 1 := Padic.norm_p_lt_one
  refine ⟨τ c, gradingCocharacter_mem_autGroup grading, fun g hg fixes N ↦ ?bounded,
    strictAnti_nat_of_succ_lt fun N ↦ ?shrinks⟩
  case bounded =>
    -- It suffices to apply the conjugate to a vector `y` of one degree `k`. The map `g` keeps the
    -- filtration.
    rw [← matrixNorm_padicAbs]
    refine (hL.matrixNorm_le_of_homogeneous h_le grading hL.dim_lt.le (norm_nonneg g.1)
      fun k _ y degree ↦ ?_).trans_eq (by simp)
    have line : ∀ z ∈ ℚ_[l] ∙ e, g.1 *ᵥ z ∈ ℚ_[l] ∙ e := by
      simp [Submodule.mem_span_singleton, mulVec_smul, fixes]
    have image : g.1 *ᵥ y ∈ L.degreeGE h k := keeps g hg line k y (mem_degrees_of_subset degree)
    let t := c ^ N
    have t_le : ‖t.1‖ ≤ 1 := by simpa [t] using pow_le_one₀ (norm_nonneg _) small.le
    calc _ = ‖t.1‖ ^ (-k) * ‖(τ t).1 *ᵥ g.1 *ᵥ y‖ := by
          simp [supNorm_eq_norm, ← map_pow, ← map_inv, τ, ← mulVec_mulVec, mulVec_smul, norm_smul,
            gradingCocharacter_mulVec grading degree, t]
      _ ≤ ‖t.1‖ ^ (-k) * (‖t.1‖ ^ k * ‖g.1 *ᵥ y‖) := by grw [scales t_le image]
      _ = ‖g.1 *ᵥ y‖ := by simp [zpow_ne_zero]
      _ ≤ _ := by grw [norm_mulVec_le_mul, supNorm_eq_norm]
  case shrinks =>
    -- The vector `y = τ ^ N e` is not zero and has positive degrees, as `τ` commutes with `ad h`.
    let y := (τ c ^ N).1 *ᵥ e
    have mem : y ∈ L.degreeGE h 1 :=
      mulVec_mem_degrees ((grading.commute_gradingCocharacter (.refl _)).symm.pow_left N) positive
    have pos : 0 < ‖y‖ :=
      norm_pos_iff.2 (by simpa [y] using (mulVec_injective_of_isUnit (τ c ^ N).isUnit).ne ne)
    calc _ = ‖(τ c).1 *ᵥ y‖ := by rw [pow_succ', Units.val_mul, mulVec_mulVec]
      _ ≤ ‖c.1‖ ^ (1 : ℤ) * ‖y‖ := scales small.le mem
      _ < ‖y‖ := mul_lt_of_lt_one_left pos (by simpa)

end LieLattice
