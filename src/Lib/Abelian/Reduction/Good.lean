import Lib.Abelian.Reduction.Inertia
import Lib.NumberField.Prime.CoprimeIntegers
import Lib.Theta.Height.Canonical

/-!
# An abelian variety has good reduction at almost all primes

This file bounds the primes of bad reduction of an abelian variety `A` over a number field `K`. Good
reduction at `v` means here that inertia at `v` fixes the torsion of order prime to `v`. The *Zarhin
model* of `A` is a principally polarised complex torus of dimension `8 dim A` from Zarhin's trick,
and its *theta nulls* are its theta constants of level 4. Let `k` be a number field such that `K k`
contains the torsion field `F = K(A[N])` (`torsionField`) for some multiple `N` of `32`.

The main result `exists_hasGoodReductionAt_sum_log_absNorm_le` bounds the sum of `log N(v)` over the
bad primes by the discriminant of `k`, the degree of `F` and the height of the theta nulls. Indeed,
at an odd prime that is unramified in `k` and at which the ratios of the nonzero theta nulls are
units, inertia fixes the torsion of the model of order prime to it, and hence that of `A`. The bound
is used in `New.Abelian.LangSilverman.Main`, and the finiteness of the set of bad primes
(`exists_forall_hasGoodReductionAt`) in `Theorems.finite_setOf_not_hasGoodReductionAt`.

Reference: cf. Pazuki, *Heights, ranks and regulators of abelian varieties*, 2016, Thm 1.1.
-/

open Matrix Module NumberField IsDedekindDomain ProfiniteInt SiegelSpace AlgebraicNumbers

namespace AbelianVariety

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField K] {A : AbelianVariety K}

/-- **Good reduction almost everywhere.** Let `k` be a number field such that `K k` contains
`F = K(A[N])`, where `32 ∣ N`. Then `A` has good reduction outside a finite set of primes `v` with
`∑ log N(v) ≤ [K : ℚ] (log |disc k| + 4 + n² [F : ℚ] h)`. Here `h` is the height of the vector of
level-4 theta nulls of the Zarhin model and `n = 16 ^ (8 dim A)` is their number; the term `4`
accounts for the prime `2`. -/
theorem FiniteMorphismToProj.exists_hasGoodReductionAt_sum_log_absNorm_le
    (f : A.FiniteMorphismToProj) {k : IntermediateField ℚ ℂ} [NumberField k] {N : ℕ} [NeZero N]
    (dvd : 32 ∣ N) (level : A.torsionField N ≤ .adjoin K k) :
    ∃ B : Finset (HeightOneSpectrum (𝓞 K)), (∀ v ∉ B, A.HasGoodReductionAt v) ∧
      ∑ v ∈ B, Real.log (Ideal.absNorm v.asIdeal) ≤
        finrank ℚ K * (Real.log |(discr k : ℝ)| + 2 * 2 +
        (16 ^ Fintype.card (Fin 4 × A.PeriodIndex)) ^ 2 *
        (finrank ℚ (A.torsionField N) *
          absLogHeight (f.zarhinModel.periodMatrix.thetaNull 4))) := by
  -- Outside a small mass the places are unramified in `k` and good for the model, whose nulls
  -- have their ratios in `F`.
  have nulls : HasRatiosIn ((A.torsionField N).restrictScalars ℚ)
      (f.zarhinModel.periodMatrix.thetaNull 4) :=
    fun c c' ↦ torsionField_mono dvd (f.hasRatiosIn_torsionField (N := 4) c c')
  obtain ⟨B, sum_le, -, outside⟩ := ((OutsideFewPlaces.le_inertiaField k).and
    (outsideFewPlaces_hasGoodThetaReduction_of_hasRatiosIn nulls)).exists_finset K
  refine ⟨B, fun v not_mem ↦ ?_, by simpa [add_assoc] using! sum_le⟩
  -- Some place `w` above `v` is unramified and good.
  obtain ⟨w, below, unramified, good⟩ := outside v not_mem
  refine (hasGoodReductionAt_iff below).2 fun g inertial m _ coprime ↦ ?_
  rw [v.natCast_mem_iff] at coprime
  -- An inertia element `g` fixes `k`, hence `A[32]`. So it acts on the torsion of the model by a
  -- matrix `U ≡ 1` modulo `32`, its marking.
  have fixes : g ∈ (A.torsionField 32).fixingSubgroup :=
    IntermediateField.fixingSubgroup_le ((torsionField_mono dvd).trans level) fun x ↦
      (IntermediateField.forall_mem_adjoin_smul_eq_self_iff K g).2
        (fun a ha ↦ unramified ha ⟨_, inertial⟩) x x.2
  obtain ⟨U, marking, restricts, congruent⟩ := f.exists_isMarking g
  -- The place is good for the model, so `g` fixes its `m`-torsion, which contains that of `A`.
  intro P killed
  obtain ⟨a, rfl⟩ := nsmul_eq_zero_iff_exists_eq_torsionPoint.1 killed
  let l := f.zarhinModel.incl *ᵥ a
  have fixed : IsConjugatePoint g _ _ U (l · / m) (l · / m) :=
    marking.isConjugatePoint_self_of_inertia inertial (congruent 32 fixes) good coprime l
  rw [← map_intCast_mulVec_div] at fixed
  exact (restricts ..).1 fixed

/-- An abelian variety over a number field has good reduction outside a finite set of primes. -/
theorem exists_forall_hasGoodReductionAt (A : AbelianVariety K) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ v ∉ S, A.HasGoodReductionAt v := by
  -- For `k` take the field of the points of order `32`.
  obtain ⟨f⟩ := exists_finiteMorphismToProj A
  let k := (torsionField A 32).restrictScalars ℚ
  obtain ⟨B, good, -⟩ :=
    f.exists_hasGoodReductionAt_sum_log_absNorm_le (k := k) dvd_rfl
      (IntermediateField.subset_adjoin ..)
  exact ⟨B, good⟩

end AbelianVariety

