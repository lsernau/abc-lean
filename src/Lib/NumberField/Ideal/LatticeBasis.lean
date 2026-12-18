import Lib.NumberField.Place.ValuationRing
import Lib.LinearAlgebra.Integral.SubringGL
import Lib.NumberField.Adelic.Minkowski
import Lib.Height.Northcott
import Lib.NumberField.Ideal.Conductor

/-!
# Bases of a lattice away from few primes

This file replaces changes of coordinates given at each prime of a number field `K` by a single
matrix of `GL_n(K)`, at the cost of a controlled set of exceptional primes. Here `𝓞_v ⊆ K` is the
local ring at the prime `v`.

Given matrices `g v ∈ GL_n(K)`, finitely many in all, some `γ ∈ GL_n(K)` lies in `g v * GL_n(𝓞_v)`
for all `v` outside a finite set `T`, with `∑_{v ∈ T} log N v` bounded in terms of `n` and the
degree and discriminant of `K` alone (`exists_forall_mul_map_eq`). The reason is that the
`g v` define a lattice over the ring of integers, and a short basis from Minkowski's second theorem
generates it at all but a few primes, as it spans a sublattice of small index. The form
`exists_gluing_cond_le` is used to find integral models of varieties with good reduction, in
`Lib.Projective.IntegralModel` and `New.Faltings.Shafarevich.Hypersurfaces.Main`.
-/

open Module IsDedekindDomain Matrix Real Function

namespace NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-- **A lattice is free away from few primes.** Let an invertible `n × n` matrix `g v` be given at
each prime `v`, finitely many matrices in all. Then there are `γ ∈ GL_n(K)` and a finite set `T` of
primes with `γ ∈ g v * GL_n(𝓞_v)` for all `v ∉ T`, such that the truncated count
`(∑_{v ∈ T} log N v) / d` is at most `2 (n + 1) ^ 2 * logDegreeRootDiscr K`. Here `d = [K : ℚ]` and
`logDegreeRootDiscr K = 8 (1 + log d) + log |D_K| / d`. -/
theorem exists_forall_mul_map_eq {g : HeightOneSpectrum (𝓞 K) → GL (Fin n) K}
    (finite : (Set.range g).Finite) :
    ∃ (γ : GL (Fin n) K) (T : Set (HeightOneSpectrum (𝓞 K))), T.Finite ∧
      truncatedCount T ≤ 2 * ((n + 1) ^ 2 * logDegreeRootDiscr K) ∧
      ∀ v ∉ T, ∃ h : GL (Fin n) v.valuationRing, g v * h.map v.valuationRing.subtype = γ := by
  -- Let `A w` be `(g w)⁻¹` at a prime and `1` at an infinite place. Consider the adelic norm whose
  -- value at `w` is the largest coordinate of `A w * x`. The columns of `γ` are a short basis `y`.
  let A : Place K → GL (Fin n) K := Place.rec 1 g⁻¹
  have hA : (Set.range A).Finite :=
    (finite.inv.insert 1).subset (by rintro _ ⟨w | v, rfl⟩ <;> simp [A])
  let N : AdelicNorm K (Fin n → K) (Fin n) :=
    { AdelicNorm.supNorm K (Fin n) with
      forms w := (A w).val.toLin'
      injective w := mulVec_injective_iff_isUnit.2 (A w).isUnit
      finite_range := by simpa [← Set.range_comp'] using hA.image (·.val.toLin') }
  obtain ⟨y, t, short, minkowski⟩ : ∃ (y : Basis (Fin n) K (Fin n → K)) (t : Fin n → ℝ),
      (∀ j, N.IsShort (t j) (y j)) ∧
        ∑ j, t j ≤ N.height ⊤ + (n + 1) ^ 2 * logDegreeRootDiscr K := by
    simpa using N.exists_basis_isShort_sum_le_height (ι := Fin n) (by simp)
  let e := Pi.basisFun K (Fin n)
  let γ : GL (Fin n) K := ⟨e.toMatrix y, y.toMatrix e, by simp, by simp⟩
  let M (w) := A w * γ
  have entry_le (w : Place K) (i j) : w.abs (M w i j) ≤ exp (0 + w.arch * t j) :=
    N.isShort_iff.1 (short j) w i
  -- The determinant of `M w` falls short of the Leibniz bound by `δ w ≥ 0`. By the product formula
  -- for `det γ` its logarithms `ℓ` average to the height, so `δ` is small on average.
  let ℓ (w : Place K) := log (w.abs (A w).val.det) + log (w.abs γ.val.det)
  have det_eq (w : Place K) : w.abs (M w).val.det = exp (ℓ w) := by
    simp [M, ℓ, exp_add, exp_log, GeneralLinearGroup.det_ne_zero]
  let δ (w : Place K) := w.arch * (∑ j, t j + log n.factorial) - ℓ w
  have nonneg (w) : 0 ≤ δ w := by
    simpa [δ, det_eq, mul_add, Finset.mul_sum] using! w.abs.det_le_exp (entry_le w)
  have support : HasFiniteSupport fun w : Place K ↦ log (w.abs (A w).val.det) :=
    hasFiniteSupport_log_abs_apply (fun a : hA.toFinset ↦ a.1.val.det) (⟨A ·, by simp⟩)
  have average : placeAverage δ = ∑ j, t j + log n.factorial - N.height ⊤ := by
    -- The height is the average of `log |det (A w)|`, and `log |det γ|` has the average zero.
    rw [placeAverage_sub, placeAverage_add, AdelicNorm.height_top_eq]
    simp [N, AdelicNorm.supNorm]
  -- So `δ` is a step of the value group or more at few primes.
  obtain ⟨T, finite_T, count_le : truncatedCount T ≤ ∑ j, t j + log n.factorial - N.height ⊤,
      small : ∀ v ∉ T, δ (.finite v) < (Place.finite v).valueGroupStep⟩ :=
    IsEffectiveOfDegreeLE.exists_truncatedCount_le ⟨by fun_prop, nonneg, average.le⟩
  refine ⟨γ, T, finite_T, ?_, fun v hv ↦ ?_⟩
  · -- Minkowski's bound gives one half, and `log n! ≤ n ^ 2` the other.
    grw [count_le, minkowski, log_factorial_le_sq]
    nlinarith [one_le_logDegreeRootDiscr K, n.cast_nonneg (α := ℝ)]
  -- At the other primes `M v = (g v)⁻¹ * γ` is an integral matrix. Its determinant is a unit, as
  -- `δ v = -log |det (M v)|` is less than one step of the value group.
  have integral (i j) : M (.finite v) i j ∈ v.valuationRing :=
    (Place.abs_finite_le_one_iff v).1 (by simpa using entry_le (.finite v) i j)
  have inv_mem : (M (.finite v)).val.det⁻¹ ∈ v.valuationRing :=
    Place.valuation_le_one_of_abs_lt v (by simpa [δ, det_eq, ← exp_neg] using small v hv)
  have unit (d : v.valuationRing) (eq : d = (M (.finite v)).val.det) : IsUnit d :=
    .of_mul_eq_one ⟨_, inv_mem⟩ (Subtype.ext (by simp [eq, GeneralLinearGroup.det_ne_zero]))
  simp only [← eq_inv_mul_iff_mul_eq]
  exact (M (.finite v)).exists_map_eq_of_isUnit_det (fun i j ↦ ⟨⟨_, integral i j⟩, rfl⟩) unit

/-- **Gluing local changes of coordinates.** Let `P v` be a property of matrices of `GL_n(K)` that
is invariant under right multiplication by `GL_n(𝓞_v)`. Suppose that at each prime outside `S` some
matrix has it, and that a matrix that has it at one prime has it at almost all. Then one matrix `γ`
has it at all primes outside a finite set `S'` whose conductor
`cond S' = 1 + ∑_{v ∈ S'} log N v + log |D_K|` is at most `([K : ℚ] + 2) ^ C` times that of `S`,
with an effective exponent `C` that depends only on `n`. Precisely, `C = σ (n + 9)`: a `GrowthScale`
`σ` is a fast increasing sequence of integers, in which the sums, products and powers in the proof
move the index up by nine. -/
theorem exists_gluing_cond_le {S : Finset (HeightOneSpectrum (𝓞 K))} {σ : GrowthScale}
    {P : HeightOneSpectrum (𝓞 K) → GL (Fin n) K → Prop}
    (good : ∀ v ∉ S, ∃ g, P v g)
    (spreads : ∀ v g, P v g → ∀ᶠ w in Filter.cofinite, P w g)
    (mul : ∀ v g, P v g →
      ∀ h : GL (Fin n) v.valuationRing, P v (g * h.map v.valuationRing.subtype)) :
    ∃ (γ : GL (Fin n) K) (S' : Finset (HeightOneSpectrum (𝓞 K))),
      cond S' ≤ σ.exp (finrank ℚ K + 2) (n + 9) * cond S ∧ ∀ v ∉ S', P v γ := by
  -- Choose local solutions `f v`, and put one of them, `f v₀`, wherever it serves. This leaves
  -- finitely many solutions `g v`.
  -- Outside a small set `T` of primes one matrix `γ` lies in the cosets `g v * GL_n(𝓞_v)`.
  classical
  choose! f hf using good
  obtain ⟨v₀, hv₀⟩ := S.exists_notMem
  let g (v) := if P v (f v₀) then f v₀ else f v
  have spec (v) (hv : v ∉ S) : P v (g v) := by grind
  have finite : (Set.range g).Finite :=
    ((spreads v₀ _ (hf v₀ hv₀)).mono fun _ ↦ (ite_eq_left ·)).finite_range
  obtain ⟨γ, T, finite_T, count, coset⟩ := exists_forall_mul_map_eq finite
  set d := finrank ℚ K
  have one_le : 1 ≤ cond S := one_le_cond
  have field_le : logDegreeRootDiscr K ≤ 8 * (d * cond S) := by
    grw [logDegreeRootDiscr_le_mul, one_add_log_le_cond (S := S)]
  -- Each sum, product and power raises the index by at most one.
  have factor_le : (2 * ((n + 1) ^ 2 * (8 * d)) : ℝ) ≤ σ.exp (d + 2) (n + 7) := by
    have dim_le : n ≤ (σ.exp (d + 2)).dim n := σ.strictMono.le_apply
    small [σ.le_pow 0 d, dim_le]
  replace count : truncatedCount T ≤ σ.exp (d + 2) (n + 7) * cond S := by
    grw [count, field_le, ← factor_le]
    simp [mul_assoc]
  obtain ⟨S', cond_le, outside⟩ := exists_cond_le_of_truncatedCount_le finite_T count
  refine ⟨γ, S', cond_le, fun v hv ↦ ?_⟩
  obtain ⟨h, rfl⟩ := coset v (outside v hv).2
  exact mul v _ (spec v (outside v hv).1) h

end NumberField

