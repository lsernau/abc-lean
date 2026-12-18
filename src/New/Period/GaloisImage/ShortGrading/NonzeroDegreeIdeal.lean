import Lib.Hermitian.SymmetricSpace.KillingAdjoint
import Lib.Hermitian.Slice.DerivedMumfordTate
import Lib.Lie.Norm.TraceForm
import New.Period.GaloisImage.ShortGrading.Part
import Lib.Lie.Subalgebra.Generated

/-!
# The simple factors on which a grading acts nontrivially

In the period bound a Hodge cocharacter `ν` is projected to a semisimple subalgebra `V` that it
normalises. The projection `a` may have fractional eigenvalues outside `V`. This file finds a
semisimple `𝔟`, defined by `a` alone, on which `a` and `ν` act alike. The Lie algebra is `ℂⁿ`, with
integer structure constants `L` and a nondegenerate Killing form; projections are orthogonal for it.
A *grading* `ρ` has `ad ρ` diagonalisable with integer eigenvalues, the *degrees*
(`IsGradingElement ρ S`: they lie in `S`); it is *short* if these are among `-1, 0, 1`. The integer
degrees of `a` span a reductive subalgebra, as a multiple `m a` with `m > 0` is a grading and they
are its degrees divisible by `m` (`multipleDegrees`). The *nonzero degree ideal* `𝔟`
(`nonzeroDegreeIdeal`) is the sum of the simple factors that do not commute with `a`. It need not be
an ideal of the whole algebra: for `a = diag (1, -1, 0) / 2` in `𝔰𝔩₃` it is `𝔰𝔩₂`.

Main results: at a nonarchimedean place the projection onto `𝔟` is bounded by `b ^ (20 e)`, if
`e > n` bounds the degrees of `m a`, and `b` bounds `m a` and the inverse of `(2 e)!` times the
Killing discriminant (`HasGoodReductionUpTo.matrixNorm_proj_nonzeroDegreeIdeal_le`); and for short
`ν` the difference `ν - a` commutes with `𝔟` (`sub_proj_mem_centralizer_nonzeroDegreeIdeal`).
`GaloisImage.Envelope` uses the second. In `Denominator.Parabolic.ModulusBound`, `V` is a simple
ideal, `m = (9 n)!`, and `𝔟 ⊇ V` stands in for `V` because it is made from a rational torus.
-/

open ConjAct Matrix Submodule AbsoluteValue

noncomputable section

namespace LieLattice

variable {n : ℕ} (L : LieLattice n) (m : ℕ) (ρ a : Fin n → ℂ)

/-- The sum of the eigenspaces of `ad ρ` whose eigenvalues are integer multiples of `m`; a
subalgebra. For `m = 0` it is the centraliser of `ρ`. -/
abbrev multipleDegrees : Submodule ℂ (Fin n → ℂ) := L.degrees ρ {k | (m : ℤ) ∣ k}

/-- The *nonzero degree ideal* of `a`: the ideal that the vectors of nonzero integer degree for `a`
generate in the subalgebra of the integer degrees. If a positive multiple of `a` is a grading of a
semisimple algebra, it is the sum of the simple ideals of that reductive subalgebra on which `a`
acts nontrivially.

In `𝔰𝔩₃` take `a = diag (1, -1, 0) / 2`. The matrix `E₁₃` has the eigenvalue `1 / 2`, so `a` is no
grading of `𝔰𝔩₃`. The integer degrees span `𝔤𝔩₂`, and the nonzero degree ideal is its `𝔰𝔩₂`. There
`a` acts as the short grading `diag (2, -1, -1) / 3`, of which it is the projection. -/
def nonzeroDegreeIdeal : Submodule ℂ (Fin n → ℂ) := (L.degrees a .univ).adLieSpan (L.degrees a {0}ᶜ)

variable {L m ρ a} {e : ℕ} {ν x : Fin n → ℂ} {V : Submodule ℂ (Fin n → ℂ)} {S : Set ℤ}
  {g : GL (Fin n) ℂ} {v : AbsoluteValue ℂ ℝ} [Fact (IsNonarchimedean v)] {b : ℝ}

/-! ### Elementary properties -/

/-- If `S` is symmetric about `0`, then `ρ` and `-ρ` have the same sum of eigenspaces for `S`. -/
theorem degrees_neg (symm : ∀ i ∈ S, -i ∈ S) : L.degrees (-ρ) S = L.degrees ρ S :=
  le_antisymm (fun _ hx ↦ neg_neg ρ ▸ mem_degrees_neg hx symm) fun _ hx ↦ mem_degrees_neg hx symm

/-- For `m > 0`, the degrees in `m ℤ` for `m a` are the integer degrees for `a`. -/
theorem multipleDegrees_nsmul (pos : 0 < m) : L.multipleDegrees m (m • a) = L.degrees a .univ := by
  have same (j : ℤ) : L.degreePart (m • a) (m * j) = L.degreePart a j := by
    ext
    simp [mem_degreePart, ← Nat.cast_smul_eq_nsmul ℂ, mul_smul, smul_right_inj, pos.ne',
      -nsmul_eq_mul]
  refine le_antisymm (degrees_le.2 ?_) (degrees_le.2 fun j _ x hx ↦ ?_)
  · rintro _ ⟨j, rfl⟩ x hx
    exact mem_degrees_of_subset ((same j).le hx)
  · exact mem_degrees_of_subset ((same j).ge hx) (by simp)

/-- An automorphism `g` conjugates the projection onto the degrees in `S` for `ρ` to that for
`g ρ`. -/
theorem conj_proj_degrees (hg : g ∈ L.autGroup ℂ) :
    toConjAct g • L.proj (L.degrees ρ S) = L.proj (L.degrees (g.1 *ᵥ ρ) S) := by
  rw [conj_proj hg, map_degrees hg]

/-- An automorphism `g` of the Lie algebra maps the nonzero degree ideal of `a` onto that of
`g a`. -/
theorem map_nonzeroDegreeIdeal (hg : g ∈ L.autGroup ℂ) :
    (L.nonzeroDegreeIdeal a).map g.1.mulVecLin = L.nonzeroDegreeIdeal (g.1 *ᵥ a) := by
  simp only [nonzeroDegreeIdeal, IsHom.map_adLieSpan hg, map_degrees hg]

/-- If `S` is closed under addition, the sum of the eigenspaces for `S` is a subalgebra. -/
theorem isSubalgebra_degrees (add : ∀ i ∈ S, ∀ j ∈ S, i + j ∈ S := by grind) :
    (L.degrees a S).IsSubalgebra :=
  fun _ hx _ hy ↦ lie_mem_degrees hx hy add

/-- What commutes with the vectors of nonzero integer degree commutes with the nonzero degree
ideal. -/
theorem centralizer_le_centralizer_nonzeroDegreeIdeal :
    (L.degrees a {0}ᶜ).centralizer ≤ (L.nonzeroDegreeIdeal a).centralizer := by
  -- A vector of degree `k` normalises the centraliser `Z` of the generators: it normalises them if
  -- `k = 0`, and is one of them otherwise. So the centraliser of `Z` contains the ideal.
  set Z := (L.degrees a {0}ᶜ).centralizer
  have generators : L.degrees a {0}ᶜ ≤ Z.centralizer := le_centralizer_centralizer
  have normal : L.degrees a .univ ≤ Z.normalizer := degrees_le.2 fun k _ x hx ↦ by
    obtain rfl | ne := eq_or_ne k 0
    · exact fun _ ↦ lie_mem_centralizer fun _ ↦ lie_mem_degrees hx
    · exact centralizer_le_normalizer (generators (mem_degrees_of_subset hx))
  exact le_transporter_comm.1 <| adLieSpan_le isSubalgebra_centralizer
    (normal.trans normalizer_le_normalizer_centralizer) generators

/-- The nonzero degree ideal of `a` is an ideal of the subalgebra of the integer degrees. -/
theorem isIdeal_nonzeroDegreeIdeal : (L.nonzeroDegreeIdeal a).IsIdeal (L.degrees a .univ) :=
  ⟨adLieSpan_le isSubalgebra_degrees isSubalgebra_degrees fun _ ↦ mem_degrees_of_subset,
    le_normalizer_adLieSpan⟩

theorem le_multipleDegrees_zero : V ≤ L.multipleDegrees 0 ρ ↔ ρ ∈ V.centralizer := by
  simp [L.mem_centralizer_iff_le_degreePart, multipleDegrees]

/-- If `a` normalises the simple algebra `V`, with integer degrees that are not all zero, then `V`
lies in the nonzero degree ideal of `a`, which contains `[a, V]`. -/
theorem IsSimpleSubalgebra.le_nonzeroDegreeIdeal (simple : L.IsSimpleSubalgebra V)
    (normal : a ∈ V.normalizer) (le : V ≤ L.degrees a .univ) (moves : a ∉ V.centralizer) :
    V ≤ L.nonzeroDegreeIdeal a := by
  -- As `V` is simple and normalises the ideal, it lies in the ideal or meets it in zero.
  refine simple.le_of_not_disjoint (le.trans isIdeal_nonzeroDegreeIdeal.normalizes)
    fun disjoint ↦ moves fun x hx ↦ ?_
  -- In the second case `[a, x] = 0` for `x ∈ V`, as it lies in `V` and is a generator of the ideal.
  have generator : ⁅a, x⁆ ∈ L.degrees a {0}ᶜ := by
    simpa using lie_sub_smul_mem_degrees (le hx) 0
  exact disjoint.le_bot ⟨normal x hx, le_adLieSpan generator⟩

namespace IsGradingElement

variable (grading : L.IsGradingElement ρ S) (hL : L.IsKilling)
include grading hL

/-- If the Killing form is nondegenerate and `ρ` is a grading, the form stays nondegenerate on the
sum of the degrees divisible by `m`. -/
theorem nondegenerateOn_multipleDegrees : (L.killing ℂ).NondegenerateOn (L.multipleDegrees m ρ) :=
  (disjoint_degrees disjoint_compl_right).mono_right (grading.killingPerp_degrees hL (by simp)).le

/-- If the Killing form is nondegenerate and `ρ` is a grading, the orthogonal projection onto
`multipleDegrees m ρ` fixes a vector of degree `k` if `m ∣ k`, and maps it to zero otherwise. -/
theorem proj_multipleDegrees_mulVec {k} (hx : x ∈ L.degreePart ρ k) :
    L.proj (L.multipleDegrees m ρ) *ᵥ x = if (m : ℤ) ∣ k then x else 0 := by
  have regular := grading.nondegenerateOn_multipleDegrees (m := m) hL
  split_ifs with dvd
  · exact regular.orthogonalProj_eq_self_iff.2 (mem_degrees_of_subset hx)
  · exact regular.orthogonalProj_eq_zero_iff.2 ((grading.killingPerp_degrees hL
      (T := {k | ¬ (m : ℤ) ∣ k}) (by simp)).ge (mem_degrees_of_subset hx))

end IsGradingElement

/-- If the Killing form is nondegenerate and a positive multiple of `a` is a grading, then the
nonzero degree ideal of `a` is semisimple. -/
theorem IsGradingElement.isSemisimpleSubalgebra_nonzeroDegreeIdeal
    (grading : L.IsGradingElement (m • a) S) (hL : L.IsKilling) (pos : 0 < m := by positivity) :
    L.IsSemisimpleSubalgebra (L.nonzeroDegreeIdeal a) := by
  -- It is an ideal of the derived algebra of the reductive subalgebra `𝔩` of the integer degrees,
  -- as a vector `x` of degree `k ≠ 0` is `[a, x] / k`.
  let 𝔩 := L.degrees a .univ
  have regular := grading.nondegenerateOn_multipleDegrees (m := m) hL
  rw [multipleDegrees_nsmul pos] at regular
  have derived := (reductive_of_nondegenerateOn isSubalgebra_degrees regular).1
  have ideal : IsIdeal ⁅𝔩, 𝔩⁆ 𝔩 := IsSubalgebra.isIdeal_lie isSubalgebra_degrees
  have generators : L.degrees a {0}ᶜ ≤ ⁅𝔩, 𝔩⁆ := degrees_le.2 fun _ ne _ hx ↦
    (smul_mem_iff _ (Int.cast_ne_zero.2 ne)).1 <|
      mem_degreePart.1 hx ▸ lie_mem_lie self_mem_degrees (mem_degrees_of_subset hx)
  exact derived.of_isIdeal ⟨adLieSpan_le derived.ad_mem ideal.normalizes generators,
    ideal.le.trans isIdeal_nonzeroDegreeIdeal.normalizes⟩

/-! ### Bounds at a nonarchimedean absolute value

The number `b` bounds the coordinates of the grading `ρ` and the inverse of `(2 e)!` times the
Killing discriminant (`HasGoodReductionUpTo`), where the degrees of `ρ` lie in `[-e, e]`. -/

namespace HasGoodReductionUpTo

variable (good : L.HasGoodReductionUpTo v e b) (le : v.supNorm ρ ≤ b)
  (graded : L.IsBoundedGrading e ρ)
include good le graded

/-- The projection onto the degrees divisible by `m` has norm at most `b ^ (4 e)`, as have the
projections onto single degrees. -/
theorem matrixNorm_proj_multipleDegrees_le :
    v.matrixNorm (L.proj (L.multipleDegrees m ρ)) ≤ b ^ (4 * e) := by
  -- It keeps or kills the vectors of each degree `k`.
  refine (good.matrixNorm_le_of_homogeneous le graded le_rfl zero_le_one fun k _ x hx ↦ ?_).trans_eq
    (mul_one _)
  rw [graded.proj_multipleDegrees_mulVec good.isKilling hx, one_mul]
  split_ifs
  · exact le_rfl
  · exact (supNorm_eq_zero.2 rfl).trans_le supNorm_nonneg

omit le graded in
/-- **The projection onto the nonzero degree ideal is bounded.** Let `v` be nonarchimedean, let
`n < e`, and let `b` bound the inverse of `(2 e)!` times the Killing discriminant at `v`
(`HasGoodReductionUpTo`). Let `m > 0`, and let `m a` be a grading with degrees in `[-e, e]` and
coordinates at most `b`. Then the matrix of the orthogonal projection onto `nonzeroDegreeIdeal a`
has entries at most `b ^ (20 e)`, the fifth power of the bound for `multipleDegrees`. -/
theorem matrixNorm_proj_nonzeroDegreeIdeal_le (le : v.supNorm (m • a) ≤ b)
    (graded : L.IsBoundedGrading e (m • a)) (pos : 0 < m) :
    v.matrixNorm (L.proj (L.nonzeroDegreeIdeal a)) ≤ b ^ (20 * e) := by
  -- It is a semisimple ideal of the subalgebra of the degrees of `m a` divisible by `m`, and the
  -- passage to such an ideal raises a bound for the projection to the fifth power.
  have regular := graded.nondegenerateOn_multipleDegrees (m := m) good.isKilling
  have proj_le := good.matrixNorm_proj_multipleDegrees_le (m := m) le graded
  rw [multipleDegrees_nsmul pos] at regular proj_le
  calc _ ≤ (b ^ (4 * e)) ^ 5 :=
        (graded.isSemisimpleSubalgebra_nonzeroDegreeIdeal good.isKilling pos).matrixNorm_proj_le
          (good.mono (le_self_pow₀ good.one_le_bound (by grind [good.dim_lt])))
          isIdeal_nonzeroDegreeIdeal regular proj_le
    _ = b ^ (20 * e) := by ring

end HasGoodReductionUpTo

/-! ### Projections of a short grading -/

/-- **A short grading acts on the nonzero degree ideal as its projection does.** Let `ad ν` be
diagonalisable with eigenvalues among `-1, 0, 1`, let `ν` normalise the semisimple subalgebra `V`,
and let `a` be its projection to `V`. Then `ν - a` commutes with the nonzero degree ideal of `a`. -/
theorem IsSemisimpleSubalgebra.sub_proj_mem_centralizer_nonzeroDegreeIdeal
    (hV : L.IsSemisimpleSubalgebra V) (short : L.IsBoundedGrading 1 ν) (normal : ν ∈ V.normalizer) :
    ν - L.proj V *ᵥ ν ∈ (L.nonzeroDegreeIdeal (L.proj V *ᵥ ν)).centralizer :=
  -- It commutes with the generators, which have an integer degree `j ≠ 0` for `a`.
  centralizer_le_centralizer_nonzeroDegreeIdeal <| (degrees_le (V := L.kerAd _)).2 fun _ ↦
    hV.degreePart_le_kerAd short (orthogonalProj_mem ν) (hV.sub_proj_mem_centralizer normal)

end LieLattice

