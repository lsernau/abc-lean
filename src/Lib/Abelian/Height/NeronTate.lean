import Lib.Abelian.Theta.Embedding
import Lib.Theta.Height.Machine
import Lib.Theta.Height.Canonical

/-!
# The Néron–Tate height of a projective embedding

This file proves that the canonical height is a nonnegative quadratic form. Let `A` be an abelian
variety over a number field `K`, let `c` be a projective embedding of `A` with Weil height `h`, and
put `ĥ(P) = lim h(n P) / n²` (`c.canonicalHeight`). Then `ĥ` satisfies the parallelogram law
(`Embedding.canonicalHeight_add_add_sub`) and `ĥ ≥ 0` (`Embedding.canonicalHeight_nonneg`). The
embedding need not be symmetric, so `h - ĥ` need not be bounded.

The idea is to write `ĥ` as a sum of local heights (`Embedding.hasDegree_canonicalHeight`). Embed
`A` in the principally polarised torus `W = (A^∨)⁴ × A⁴`
of Zarhin's trick, the *Zarhin model*. At each
complex or `p`-adic absolute value `v` of `ℂ`, Tate's limit of `log max |ϑ|_v` over theta functions
`ϑ` of `W` is a quadratic form `q_v` on the universal cover, the *canonical local height*
(`localHeight`). The weighted sum over the places of a number field is replaced by an *Arakelov
degree* (`HasDegree`) of a function of `v`; for example, `v ↦ log maxᵢ |yᵢ|_v` has degree `h(y)`.
A symmetrised theorem of the square compares `h` with the degree of `q_v`. The files of
`New.Abelian.LangSilverman` use these results.

Reference: Hindry, Silverman, Diophantine Geometry: An Introduction, 2000; Lang, Fundamentals of
Diophantine Geometry, 1983.
-/

open Matrix NumberField Module ProfiniteInt SiegelSpace AlgebraicNumbers

noncomputable section

namespace AbelianVariety

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField K] {A : AbelianVariety K}
  {m : ℕ} {c : Embedding A m}

namespace Embedding

variable (c) {x : A.PeriodIndex → ℝ} {P : RationalPoint A}

omit [NumberField K] in
/-- Let `x` be a logarithm of the rational point `P`, in real coordinates for the period lattice,
and let `incl` be the inclusion of `A` in its Zarhin model `W = (A^∨)⁴ × A⁴`. Then the image of `P`
in `W`, with logarithm `incl x`, is defined over each torsion field `L = K(A[N])` with `32 ∣ N`: the
group `Aut(ℂ/L)` fixes it. The level `32` is that of `fixedBy`. -/
theorem incl_mem_fixedBy {N : ℕ} [NeZero N] (dvd : 32 ∣ N) (lift : expRealCoord x = P.toComplex) :
    c.toMorphism.zarhinModel.incl.map (↑) *ᵥ x ∈ c.toMorphism.zarhinModel.periodMatrix.fixedBy
      (fixingSubgroup _ (A.torsionField N : Set ℂ)) := by
  -- Take the marking `w` that restricts to the action on `A`, which fixes `P`.
  refine mem_fixedBy_of_exists_isMarking fun σ hσ ↦ ?_
  obtain ⟨g, fixes, rfl⟩ := exists_mem_fixingSubgroup_torsionField hσ
  obtain ⟨w, hw, restricts, level⟩ := c.toMorphism.exists_isMarking g
  refine ⟨w, hw, map_reduce_eq_one_of_dvd dvd (level N fixes), ?_⟩
  rw [restricts, lift, RationalPoint.smul_toComplex]

/-! ### Local heights -/

open AbsoluteValue Heisenberg

/-- The canonical local height `q_v` of the embedding at the absolute value `v` of `ℂ`: that of the
Zarhin model, restricted to its factor `A`. It is a quadratic form on the logarithms of points. -/
def localHeight (v : AbsoluteValue ℂ ℝ) : QuadraticMap ℤ (A.PeriodIndex → ℝ) ℝ :=
  (c.toMorphism.zarhinModel.periodMatrix.canonicalLocalHeight v).comp
    ((c.toMorphism.zarhinModel.incl.map (Int.cast : ℤ → ℝ)).mulVecLin.restrictScalars ℤ)

/-- **A symmetrised theorem of the square** for heights, with `R - P` in place of `P - R`. Fix a
rational point `R`. There is a constant `C`
such that, for each rational point `P` with logarithm `x`, the number `h(R + P) + h(R - P)`
bounds the Arakelov degree of `v ↦ 2 q_v(x)` on both sides, up to `C`. -/
theorem theorem_of_the_square (R : RationalPoint A) :
    ∃ C, ∀ ⦃x⦄ ⦃P : RationalPoint A⦄, expRealCoord x = P.toComplex →
      letI h := c.height (R + P) + c.height (R - P)
      arithmeticPlaces.DegreeGE (2 * c.localHeight · x) (h - C) ∧
        arithmeticPlaces.DegreeLE (2 * c.localHeight · x) (h + C) := by
  -- The coordinates `U` on `W` and the eighth powers of the products `p = ϑ(r + x) ϑ(r - x)` are
  -- theta functions of the type `16 E`, where `E` is the Riemann form of the embedding.
  obtain ⟨r, hr⟩ := expRealCoord_surjective R.toComplex
  let f := c.toMorphism
  let W := f.zarhinModel.periodMatrix
  let U (x) := W.thetaBasis 4 (f.zarhinModel.incl.map (↑) *ᵥ x)
  let p (x) := segreProduct (f.theta (r + x)) (f.theta (r - x))
  let j := A.periodMap.complexStructure
  let E := f.riemannForm
  have p_ample : IsAmpleFamily j (2 • E) p := f.ample.add_mul_sub r
  have power_ample : IsAmpleFamily j (16 • E) (p · · ^ 8) :=
    smul_smul 8 2 E ▸ p_ample.pow (by norm_num)
  -- The coordinates have order `4 ^ 2` on `W`, whose principal polarisation restricts to `E`.
  have U_mem (i) : (U · i) ∈ thetaFunctions j (4 ^ 2 • E) := by
    simpa only [f.zarhinModel.form_eq] using comp_mem_thetaFunctions_nsmul
      f.zarhinModel.isComplexTorusHom_incl (thetaBasis_mem_thetaFunctions (M := 4) (by decide) i)
  have U_ample : IsAmpleFamily j (16 • E) U :=
    ⟨power_ample.isRiemannForm, U_mem, fun _ ↦ W.thetaBasis_four_ne_zero _⟩
  -- By Weil's height machine their heights differ by at most `C` where both are algebraic.
  obtain ⟨C, weil⟩ := U_ample.exists_abs_absLogHeight_sub_le power_ample
  -- At rational points both are algebraic, so their heights are close.
  refine ⟨8⁻¹ * (C + W.heightDiffBound), fun x P lift ↦ ?_⟩
  have plus : expRealCoord (r + x) = (R + P).toComplex := by simp [hr, lift]
  have minus : expRealCoord (r - x) = (R - P).toComplex := by simp [hr, lift]
  -- The ratios of `U x` are fixed by `Aut(ℂ/L)`, so they lie in the number field `L = K(A[32])`.
  let L := (A.torsionField 32).restrictScalars ℚ
  have ratios_L : HasRatiosIn L (U x) :=
    (mem_fixedBy_fixingSubgroup_iff (k := L) f.fixingSubgroup_torsionField_le).1
      (c.incl_mem_fixedBy dvd_rfl lift)
  have ratios : HasRatiosIn (algebraicClosure ℚ ℂ) (U x) :=
    fun i j ↦ le_algebraicClosure ℚ ℂ L (ratios_L i j)
  have height : absLogHeight (p x) = c.height (R + P) + c.height (R - P) := by
    rw [absLogHeight_segreProduct (c.hasRatiosIn_theta plus) (c.hasRatiosIn_theta minus)
      (f.ample.ne_zero _) (f.ample.ne_zero _), c.height_eq plus, c.height_eq minus]
  have close : |absLogHeight (U x) - 8 * absLogHeight (p x)| ≤ C := by
    simpa [absLogHeight_pow] using weil x ratios
      (((c.hasRatiosIn_theta plus).segreProduct (c.hasRatiosIn_theta minus)).pow 8)
  -- The height of `U` nearly bounds the degree of `16` times the canonical local height.
  -- Divide by eight.
  obtain ⟨lower, upper⟩ : arithmeticPlaces.DegreeGE (4 ^ 2 * c.localHeight · x)
      (absLogHeight (U x) - W.heightDiffBound) ∧ arithmeticPlaces.DegreeLE
      (4 ^ 2 * c.localHeight · x) (absLogHeight (U x) + W.heightDiffBound) := by
    simpa only [CanonicalHeightLE, QuadraticMap.map_nsmul_eq] using!
      degree_bounds_canonicalLocalHeight f.hasAlgebraicModuli (by decide) ratios
  obtain ⟨below, above⟩ := abs_le.1 (height ▸ close)
  exact ⟨(lower.div_const 8).mono (fun _ ↦ by linarith) (by linarith),
    (upper.div_const 8).mono (fun _ ↦ by linarith) (by linarith)⟩

/-- **Tate's limit.** Let `P` be a rational point, and `x` a logarithm of it in real coordinates for
the period lattice. Then `h(n P) / n²` tends to the Arakelov degree of `v ↦ q_v(x)`. -/
theorem exists_hasDegree_tendsto (lift : expRealCoord x = P.toComplex) :
    ∃ a, arithmeticPlaces.HasDegree (c.localHeight · x) a ∧
      Filter.Tendsto (fun n : ℕ ↦ c.height (n • P) / n ^ 2) .atTop (nhds a) := by
  -- Apply Tate's limit to `h k = h(k P)`. Its hypothesis is the theorem of the square at `R = r P`
  -- and the point `k P` with logarithm `k x`, where `q_v(k x) = k² q_v(x)`.
  choose C square using fun r : ℤ ↦ c.theorem_of_the_square (r • P)
  let h (k : ℤ) := c.height (k • P)
  have bounds (r k : ℤ) : letI s := h (r + k) + h (r - k)
      arithmeticPlaces.DegreeGE (2 * k ^ 2 * c.localHeight · x) (s - C r) ∧
        arithmeticPlaces.DegreeLE (2 * k ^ 2 * c.localHeight · x) (s + C r) := by
    simpa only [h, QuadraticMap.map_zsmul_eq, add_smul, sub_smul, mul_assoc] using
      square r (x := k • x) (by rw [map_zsmul, map_zsmul, lift])
  simpa [h] using! PlaceSystem.exists_hasDegree_tendsto_div_sq bounds

/-- **A form of Néron's decomposition**: the Néron–Tate height is the sum of canonical local
heights, here quadratic forms on the universal cover and not Néron functions of a divisor. Let `P`
be a rational point, and `x` a logarithm of it in real coordinates for the period lattice. Then the
Arakelov degree of `v ↦ q_v(x)`, which replaces the weighted sum over the places, is
exactly `ĥ(P) = lim h(n P) / n²`. -/
theorem hasDegree_canonicalHeight (lift : expRealCoord x = P.toComplex) :
    arithmeticPlaces.HasDegree (c.localHeight · x) (c.canonicalHeight P) := by
  obtain ⟨a, degree, limit⟩ := c.exists_hasDegree_tendsto lift
  rwa [canonicalHeight, limit.limUnder_eq]

/-- The limit that defines the canonical height exists. -/
theorem tendsto_canonicalHeight (P : RationalPoint A) :
    Filter.Tendsto (fun n : ℕ ↦ c.height (n • P) / n ^ 2) .atTop (nhds (c.canonicalHeight P)) := by
  obtain ⟨x, lift⟩ := expRealCoord_surjective P.toComplex
  obtain ⟨a, -, limit⟩ := c.exists_hasDegree_tendsto lift
  exact tendsto_nhds_limUnder ⟨a, limit⟩

/-! ### The canonical height is a nonnegative quadratic form -/

/-- **The parallelogram law** for the Néron–Tate height: `ĥ(P + Q) + ĥ(P - Q) = 2 ĥ(P) + 2 ĥ(Q)`. It
follows from the same law for the canonical local heights. -/
theorem canonicalHeight_add_add_sub (P Q : RationalPoint A) :
    c.canonicalHeight (P + Q) + c.canonicalHeight (P - Q) =
      2 * c.canonicalHeight P + 2 * c.canonicalHeight Q := by
  obtain ⟨x, hx⟩ := expRealCoord_surjective P.toComplex
  obtain ⟨y, hy⟩ := expRealCoord_surjective Q.toComplex
  have plus : expRealCoord (x + y) = (P + Q).toComplex := by simp [hx, hy]
  have minus : expRealCoord (x - y) = (P - Q).toComplex := by simp [hx, hy]
  -- Both sides are degrees of the function `F` of the place.
  let F (w) := 2 * c.localHeight w x + 2 * c.localHeight w y
  have left :
      arithmeticPlaces.HasDegree F (c.canonicalHeight (P + Q) + c.canonicalHeight (P - Q)) := by
    simpa [QuadraticMap.map_add_add_map_sub] using!
      (c.hasDegree_canonicalHeight plus).add (c.hasDegree_canonicalHeight minus)
  have right : arithmeticPlaces.HasDegree F (2 * c.canonicalHeight P + 2 * c.canonicalHeight Q) :=
    ((c.hasDegree_canonicalHeight hx).const_mul 2).add
      ((c.hasDegree_canonicalHeight hy).const_mul 2)
  exact left.degree_eq.symm.trans right.degree_eq

/-- The Néron–Tate height `ĥ` of the embedding `c`, as a quadratic form on the group `A(K)`. -/
def canonicalHeightForm : QuadraticMap ℤ (RationalPoint A) ℝ :=
  .ofParallelogram c.canonicalHeight c.canonicalHeight_add_add_sub

/-- **The Néron–Tate height is nonnegative.** -/
theorem canonicalHeight_nonneg (P : RationalPoint A) : 0 ≤ c.canonicalHeight P := by
  obtain ⟨x, lift⟩ := expRealCoord_surjective P.toComplex
  exact CanonicalHeightLE.nonneg c.toMorphism.hasAlgebraicModuli
    (c.hasDegree_canonicalHeight lift).upper

end Embedding

end AbelianVariety

end
