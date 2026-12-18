import New.Period.Translates.FewLattices.Main

/-!
# A common denominator for the matrices made from a torus

This file gives one integer that bounds, at all primes at once, the denominators of the vectors and
matrices built from the torus of a lift. `D` is a Lie algebra `𝔤` on `ℤⁿ` with a hermitian symmetric
domain, `L` a toral lift with torus `𝔷 = L.𝔷` (`ToralLift`), and `v` an `l`-adic absolute value on
`ℂ` (`PadicPlace`). A *grading* is a vector `h` with `ad h` diagonalisable with integer eigenvalues,
its *degrees*; the automorphism `a ^ h` multiplies the degree `k` by `a ^ k`. The letter `κ` is an
integral automorphism of `𝔤 ⊗ 𝔸_f` (in `T.K`), acting on `𝔤_ℂ` through `v`. An integer `N` *clears*
a vector or matrix if its entries have absolute value at most `1 / |N|`.

Let `d > n` and let `N` be a multiple of `((2 d)! · L.size) ^ (20 d)` (`IsCommonDenominator`). Then
`N` clears, for all `v` and `κ`, the inverse Killing discriminant, the inverses of small integers,
the images `κ h` of the gradings `h ∈ 𝔷_ℂ` and, if the degrees of `h` lie in `[-d, d]`, the
projections onto the degrees in `j ℤ` of `κ h` and onto the ideal that the nonzero ones generate
there. For the projections are built from the other data, and `q ^ k` clears a product of `k`
factors cleared by `q`. Likewise `N ^ k B`, `k ≥ 5`, clears `a ^ (κ ν)` and its inverse if
`|N B| ≤ |a| ≤ 1 / |N B|` and `ν ∈ 𝔷_ℂ` has degrees in `{-1, 0, 1}` (`isBoundedWithInverse`). For a
small lift `N` can be taken small (`exists_isCommonDenominator`). The folder `Denominator` uses the
bounds to apply the count of lattices of `FewLattices.Main`.
-/

open Matrix Submodule AbsoluteValue

namespace HermitianDatum

variable {n d l N : ℕ} [Fact l.Prime] {D : HermitianDatum n} {T : D.CongruenceTower} {y : Fin n → ℝ}

/-- For `N > 0` and `i ≤ k` one has `|N|⁻¹ ^ i ≤ |N ^ k|⁻¹`: the number `N ^ k` clears a product of
at most `k` numbers that `N` clears. -/
theorem _root_.PadicPlace.inv_abs_pow_le (v : PadicPlace l) (pos : 0 < N) {i k : ℕ} (le : i ≤ k) :
    (v.abs N)⁻¹ ^ i ≤ (v.abs (N ^ k : ℕ))⁻¹ := by
  simpa using v.inv_abs_le_of_dvd (pow_dvd_pow N le) (pow_pos pos k)

namespace CongruenceTower.ToralLift

variable (L : T.ToralLift y)

/-- The integer `N > 0` is a *common denominator* for the torus `𝔷` of `L` and the gradings of
degrees in `[-d, d]`, where `d > n`: it is a multiple of a power of `(2 d)!` times the size of `L`,
the number that clears the gradings in `𝔷_ℂ`. So `N` clears the vectors and projections below at all
places, and a bound for `N` bounds all their denominators. -/
structure IsCommonDenominator (d N : ℕ) : Prop where
  pos : 0 < N
  dim_lt : n < d
  /-- The exponent `20 d` is the largest number of factors in the bounds below; it occurs in
  `proj_nonzeroDegreeIdeal_le`. -/
  dvd : ((2 * d).factorial * L.size) ^ (20 * d) ∣ N

/-- Each `m > 0` has a multiple, with an explicit bound, that is a common denominator. -/
theorem exists_dvd_isCommonDenominator (dim_lt : n < d) {m} (m_pos : 0 < m) :
    ∃ N ≤ ((2 * d).factorial * L.size) ^ (20 * d) * m, m ∣ N ∧ L.IsCommonDenominator d N :=
  ⟨_, le_rfl, dvd_mul_left .., by positivity [L.size_pos], dim_lt, dvd_mul_right ..⟩

/-- **A small common denominator.** Let `s + 6 ≤ r ≤ t`, where `s` is the level of the constants of
the tower, and let `τ t` bound the size of the lift `L` and the number `m > 0`. Then some multiple
`N ≤ τ (t + 50)` of `m` is a common denominator for the torus of `L` and the degrees up to
`τ.dim r`. At level `s + 6` the rank is small; the offset `50` is a generous count of steps. -/
theorem exists_isCommonDenominator {σ τ s} (hT : T.IsBoundedQuasiSplit σ τ s) (r) {t m}
    (size_le : L.size ≤ τ t) (m_pos : 0 < m) (m_le : m ≤ τ t) (le_r : s + 6 ≤ r := by omega)
    (r_le : r ≤ t := by omega) :
    ∃ N ≤ τ (t + 50), m ∣ N ∧ L.IsCommonDenominator (τ.dim r) N := by
  have large : n + 1 ≤ τ.dim r := (τ.dim_mono le_r).trans' (by small [hT.sizeLE_dim.dim_le])
  obtain ⟨N, N_le, common⟩ := L.exists_dvd_isCommonDenominator large m_pos
  -- The bound is `m` times a power, with a small exponent, of a product of two small numbers.
  refine ⟨N, N_le.trans ?_, common⟩
  small [hT.dimAbsorbs_two_pow, τ.dim_mono r_le]

namespace IsCommonDenominator

variable {L} (common : L.IsCommonDenominator d N) (v : PadicPlace l) (κ : T.K)
include common

/-! At the place `v` all bounds are powers of `𝑏 = 1 / |(2 d)! · L.size|`. -/

local notation "𝑏" => (v.abs (Nat.factorial (2 * d) * size L : ℕ))⁻¹

/-- The number `N` clears the powers of `𝑏` up to the exponent `20 d`. -/
private theorem pow_le {i} (le : i ≤ 20 * d) : 𝑏 ^ i ≤ (v.abs N)⁻¹ :=
  (v.inv_abs_pow_le (by positivity [L.size_pos]) le).trans
    (v.inv_abs_le_of_dvd common.dvd common.pos)

/-- The number `N` clears `𝑏` itself. -/
private theorem le_inv : 𝑏 ≤ (v.abs N)⁻¹ := by
  simpa using common.pow_le v (i := 1) (by grind [common.dim_lt])

/-- The Killing discriminant divides the size, so `𝔤` has good reduction up to `𝑏`. -/
private theorem good_size : D.HasGoodReductionUpTo v.abs d 𝑏 :=
  .of_factorial_mul_det_killing_dvd common.dim_lt (by positivity [L.size_pos])
    (mul_dvd_mul_left _ (dvd_of_mul_right_dvd (dvd_of_mul_left_dvd L.dvd_size)))

omit common in
/-- The size clears the images of the gradings in the torus. -/
private theorem supNorm_le_size {h S} (mem : h ∈ L.𝔷.complexSpan)
    (graded : D.IsGradingElement h S) : v.abs.supNorm ((v.actionAt κ).1 *ᵥ h) ≤ 𝑏 :=
  (L.supNorm_actionAt_le κ (graded.mem_cocharacters mem)).trans
    (v.inv_abs_le_of_dvd (dvd_mul_left ..) (by positivity [L.size_pos]))

/-- At each place `(2 d)!` times the Killing discriminant has absolute value at least `|N|`. -/
theorem good : D.HasGoodReductionUpTo v.abs d (v.abs N)⁻¹ :=
  (common.good_size v).mono (common.le_inv v)

/-- `N` clears the image `κ h` of each grading `h ∈ 𝔷_ℂ`, whatever its degrees. -/
theorem supNorm_le {h S} (mem : h ∈ L.𝔷.complexSpan) (graded : D.IsGradingElement h S) :
    v.abs.supNorm ((v.actionAt κ).1 *ᵥ h) ≤ (v.abs N)⁻¹ :=
  (supNorm_le_size v κ mem graded).trans (common.le_inv v)

/-- For a grading `h ∈ 𝔷_ℂ` with degrees in `[-d, d]`, the number `N` clears the projection onto
the part whose degrees for `κ h` lie in `j ℤ`. -/
theorem proj_multipleDegrees_le {h} (j : ℕ) (mem : h ∈ L.𝔷.complexSpan)
    (graded : D.IsBoundedGrading d h) :
    v.abs.matrixNorm (D.proj <| D.multipleDegrees j <| (v.actionAt κ).1 *ᵥ h) ≤ (v.abs N)⁻¹ := calc
  _ ≤ 𝑏 ^ (4 * d) := (common.good_size v).matrixNorm_proj_multipleDegrees_le
    (supNorm_le_size v κ mem graded) (graded.actionAt ..)
  _ ≤ (v.abs N)⁻¹ := common.pow_le v (by omega)

omit v κ in
/-- Let `h ∈ 𝔷_ℂ` be a grading with degrees in `[-d, d]`, and let the number field `K` contain the
splitting field of the torus. Then the projection onto the degrees in `j ℤ` is a *mark*, a matrix
made from the torus (`ToralMark`), over the maximal totally real subfield of `K`. Its denominator
`q` is `N`: the number `N` times each Galois conjugate keeps the standard lattice `𝔤_ℤ`
(`MarksDegrees`). The rational subspace `M` is arbitrary; `ToralMark` asks that `q` be a multiple
of the denominator of the projection onto it, hence `den_dvd`. -/
theorem exists_marksDegrees {K M h} (split : D.splittingField L.𝔷 ≤ K) [NumberField K] (j : ℕ)
    (mem : h ∈ L.𝔷.complexSpan) (graded : D.IsBoundedGrading d h) (den_dvd : D.den M ∣ N) :
    ∃ m : L.ToralMark ⟨K ⊓ Complex.totallyReal, inf_le_right⟩ M, m.q = N ∧ m.MarksDegrees j h := by
  let m : L.ToralMark ⟨K ⊓ Complex.totallyReal, inf_le_right⟩ M :=
    { q := N, q_pos := common.pos, den_dvd, ς := 1, apply_mem _ := id
      A := D.proj (D.multipleDegrees j h)
      isToral := L.isTorusAt.isToral_proj_multipleDegrees j mem graded split
      exists_eq := ⟨1, one_mem _, _, (one_mul _).symm⟩ }
  refine ⟨m, rfl, graded.univ, rfl, rfl, fun k ↦ ?_⟩
  exact
    { exists_hasBlock := ⟨1, .of_hasDenominator (FiniteAdele.hasDenominator_one one_pos),
        by simp [WeilRestriction.HasBlock.one]⟩
      bounded r := r.v.isBoundedWithInverse_one one_pos
      bounded_prime v := v.isBoundedWithInverse_one common.pos
      commute := by simp
      isBoundedBlock r u _ := by
        -- The conjugate by `u w` is the projection for the grading `u w h`.
        rw [D.conj_proj_degrees (actionAt_mem_autGroup _ _)]
        simpa using common.proj_multipleDegrees_le r.v (u * L.w) j mem graded }

/-- If `j a` is a grading as above, where `j > 0`, then `N` clears the projection onto the ideal
that the nonzero degrees of `κ a` generate in the subalgebra of the integer ones
(`nonzeroDegreeIdeal`). -/
theorem proj_nonzeroDegreeIdeal_le {a} {j : ℕ} (mem : a ∈ L.𝔷.complexSpan)
    (graded : D.IsBoundedGrading d (j • a)) (j_pos : 0 < j) :
    v.abs.matrixNorm (D.proj <| D.nonzeroDegreeIdeal <| (v.actionAt κ).1 *ᵥ a) ≤ (v.abs N)⁻¹ := by
  have le := supNorm_le_size (d := d) v κ (nsmul_mem mem j) graded
  replace graded := graded.actionAt v κ
  rw [mulVec_smul] at le graded
  calc _ ≤ 𝑏 ^ (20 * d) :=
        (common.good_size v).matrixNorm_proj_nonzeroDegreeIdeal_le le graded j_pos
    _ ≤ (v.abs N)⁻¹ := common.pow_le v le_rfl

variable {v κ} in
/-- Let `ν ∈ 𝔷_ℂ` be a grading with degrees in `{-1, 0, 1}`, and let
`|N B| ≤ |a| ≤ 1 / |N B|` (`IsUnitUpTo`). Then for `k ≥ 5` the entries of the automorphism
`a ^ (κ ν)` and of its inverse are at most `1 / |N ^ k B|`. The eigenvalues are among `a`, `1` and
`a⁻¹`, so at most `1 / |N B|`; four more factors `N` clear the projections onto the eigenspaces. -/
theorem isBoundedWithInverse {ν} (mem : ν ∈ L.𝔷.complexSpan) (short : D.IsBoundedGrading 1 ν)
    {B k} {a : ℂˣ} (near : v.IsUnitUpTo (N * B) a) (le : 5 ≤ k) :
    v.abs.IsBoundedWithInverse (v.abs (N ^ k * B : ℕ))⁻¹
      (D.gradingCocharacter ((v.actionAt κ).1 *ᵥ ν) a) := by
  have pos : 0 < v.abs (N * B : ℕ) := inv_pos.1 ((v.abs.pos a.ne_zero).trans_le near.2)
  have value : v.abs.IsBoundedWithInverse ((v.abs N)⁻¹ ^ (4 * 1) * (v.abs (N * B : ℕ))⁻¹ ^ 1)
      (D.gradingCocharacter ((v.actionAt κ).1 *ᵥ ν) a) :=
    (common.good v).isBoundedWithInverse_gradingCocharacter (common.supNorm_le v κ mem short)
      (short.actionAt ..) common.dim_lt.pos near.2
      (inv_anti₀ pos near.1)
  refine value.mono ?_
  grw [Nat.cast_mul (N ^ k), map_mul, mul_inv, ← v.inv_abs_pow_le common.pos le]
  simp [field]

end IsCommonDenominator

end CongruenceTower.ToralLift

end HermitianDatum
