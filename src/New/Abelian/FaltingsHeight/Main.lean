import Lib.Abelian.Reduction.Good
import Lib.Abelian.Reduction.Inertia
import Lib.Abelian.Analytic.Uniformization
import Lib.Abelian.Galois.Zarhin
import New.Abelian.ThetaBound.Main
import New.Abelian.FaltingsHeight.Stable

/-!
# The height conjecture (generalised Szpiro conjecture), for the stable height

This is the main file of the folder: it deduces `Theorems.height_conjecture` from the theta bound
of `New.Abelian.ThetaBound`. Let `A` be an abelian variety of dimension `g` over a number field `K`
of degree `d`, with good reduction outside a finite set `S` of primes: inertia at `w ∉ S` fixes the
torsion prime to `w`. Put `R = (∑_{w ∈ S} log N w + log |D_K|) / d` and `ε = 1 / (n + 1)`. Then the
Faltings height of `A` over some finite extension of `K`, hence the stable height, is at most
`(g / 2 + ε) R + C`, with `C = ack 7 (g + n + d + 1)`
(`AbelianVariety.exists_faltingsHeightOver_le`).

Zarhin's trick gives a principally polarised `W` isogenous to `A⁸`. Let `h` be the height of its
theta nulls of a large level `M`. By `ZarhinHeight`, eight times the Faltings height of `A` is at
most about `2 h`; `IsogenyDegrees` bounds the loss under the isogeny. The theta bound
(`SiegelSpace.mul_absLogHeight_thetaNull_le`) in dimension `8 g` bounds about `2 h` by `4 g`
times the log root discriminant of `L = K(A[2 M²])`, plus a constant. That log root discriminant
is at most `R` plus a constant, as `L` has bounded degree over `K` and is unramified over `K`
outside `S` and the primes of `M` (`log_rootDiscr_torsionField_le`). The reading order is
`IsogenyDegrees`, `ZarhinHeight`, `Stable`, this file, `SemistableModel` and `SlopeSharp`.

## Glossary

* *Zarhin model* (`ZarhinModel`): for a polarised torus `T`, the principally polarised torus
  `(T^∨)⁴ × T⁴` of Zarhin's trick, with a reduced period matrix.
* `f : A.FiniteMorphismToProj`: a morphism from `A` to projective space with finite fibres. Its
  homogeneous coordinates are theta functions on `A(ℂ) = ℝ^{2g} / ℤ^{2g}` (`f.theta`). They supply
  the polarisation, to which the Zarhin model `f.zarhinModel` of `A(ℂ)` belongs.
  `A.PeriodIndex` indexes the `2 g` periods.
* *theta nulls* (`thetaNull`): the theta constants with characteristics `c / M`. The level `M` is
  *large* in dimension `g` if `largeThetaLevel g = 6 ^ (32 (g + 2)²)` divides it.
* *torsion field* (`torsionField`): the field `K(A[N])`.
* *top form* (`TopFormModel`): a form `φ dx₁ ∧ ⋯ ∧ dx_g` on the function field. It is *regular*
  (`m.Regular`) if its `L²` norms at the complex embeddings are positive and finite; it is then an
  invariant form.
* *smooth place* (`IsSmoothPlace`): a valuation ring of the function field that is essentially
  smooth over the integers of the number field `L` of constants.
* *smooth multipliers* of a top form `ω` (`multiplierModule`): the `c ∈ L` such that `c ω` has no
  pole (`RegularOn`) at any smooth place. For regular `ω` they form a fractional ideal `I ≠ 0`.
* *Faltings height over `L`* (`faltingsHeightOver`, `FaltingsHeightLE`): `-log N I / [L : ℚ]` plus
  the archimedean part `archHeight`, minus the average of `log ‖ω‖` over the complex embeddings.
* *stable height* (`stableFaltingsHeight`): the infimum of these heights over all `L`.
* *log root discriminant* (`log_rootDiscr`): `log |D_K| / [K : ℚ]`.
* *scale* (`GrowthScale`): increasing bounds `σ.dim s` for exponents and `σ s` for sizes, with
  `σ s ^ σ.dim s ≤ σ (s + 1)`. A constant is recorded by its index `s`; an offset as in `σ (s + 80)`
  only counts operations. `σ.Absorbs F` says that `x ≤ σ s` implies `F x ≤ σ.dim (s + 1)`; for
  `σ s = σ.dim s = ack 6 s` this holds with `F = ack 5`. `σ.DimAbsorbs F` asks it only for
  `x ≤ σ.dim s`. It allows `σ s = (d + σ.dim 0) ^ (σ.dim s ^ s)` (`GrowthScale.polySameDim`), where
  `σ (s + 80)` is a polynomial in `d`.
-/

open Module NumberField IsDedekindDomain FunctionField AlgebraicNumbers
open Size (𝒮)

namespace AbelianVariety

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField K] {A : AbelianVariety K}
  {S : Finset (HeightOneSpectrum (𝓞 K))}

/-- **The discriminant of a torsion field.** Let `A` have good reduction outside `S`, and `N > 0`.
The field `L = K(A[N])` is unramified over `K` outside `S` and the primes of `N`, so its log root
discriminant is at most `R + N + 6 [L : ℚ]`, where
`R = (∑_{w ∈ S} log N w + log |D_K|) / [K : ℚ]`. -/
theorem log_rootDiscr_torsionField_le (good : ∀ w ∉ S, A.HasGoodReductionAt w) (N : ℕ) [NeZero N] :
    Real.log (rootDiscr (A.torsionField N)) ≤
      (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K +
        (N + 6 * finrank ℚ (A.torsionField N)) := by
  -- The primes of `N` add at most `log N ≤ N` to the count of `S`.
  let T := ↑S ∪ primesDividing K N
  have finite : T.Finite := S.finite_toSet.union (finite_setOf_p_dvd (NeZero.ne N))
  have count_le : truncatedCount T ≤ (∑ w ∈ S, w.logNorm) / finrank ℚ K + N := by
    grw [truncatedCount_union_le finite, truncatedCount_primesDividing_le (NeZero.ne N),
      Real.log_le_self N.cast_nonneg, truncatedCount_coe]
  grw [(isUnramifiedOutside_torsionField good N).log_rootDiscr_le finite, count_le,
    finrank_top_le_finrank_of_isScalarTower ℚ K, log_rootDiscr]
  exact le_of_eq (by simp only [HeightOneSpectrum.logNorm]; ring)

/-- **The height conjecture**, for the stable height, with an Ackermann constant. Let `A` have
dimension `g` and good reduction outside `S`, `d = [K : ℚ]` and
`R = (∑_{w ∈ S} log N w + log |D_K|) / d`. Over some finite extension of `K` the Faltings height is
at most `(g / 2 + 1 / (n + 1)) R + ack 7 (g + n + d + 1)`. -/
theorem exists_faltingsHeightOver_le (good : ∀ w ∉ S, A.HasGoodReductionAt w) (n : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (a : K →+* L), A.faltingsHeightOver a ≤
      (A.dim / 2 + 1 / (n + 1 : ℝ)) *
        ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) +
          ack 7 (A.dim + n + finrank ℚ K + 1) := by
  obtain ⟨m, hm, -⟩ := A.exists_regular_and_forall_regular_iff
  set R := (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K
  -- Record the constants in a scale `σ` that absorbs `ack 5`, as the constant of the theta bound is
  -- not polynomial in `d`. At the index `s = g + n + d` it bounds each of `g`, `n` and `d`. The
  -- constants `c ≤ C` are later terms of it, below the stated one. A sum, product or power of
  -- bounded terms costs one index; the tactic `small` counts these.
  obtain ⟨σ, hσ, le_ack⟩ := GrowthScale.exists_absorbs_le_ack 5 7
  set s := A.dim + n + finrank ℚ K with hs
  let c := σ (s + 55)
  let C := σ (s + 155)
  have C_le : C ≤ ack 7 (s + 1) := le_ack (by omega)
  have dim_le : A.dim ≤ σ.dim s := σ.le_dim_of_le_add_two (by omega)
  have n_le : n ≤ σ.dim s := σ.le_dim_of_le_add_two (by omega)
  have degree_le : finrank ℚ K ≤ σ.dim s := σ.le_dim_of_le_add_two (by omega)
  -- Let `h` be the height of the theta nulls of level `M` of a Zarhin model `W`, of dimension
  -- `8 g`. Their ratios lie in the torsion field `L = K(A[2 M²])`. Take `M` large for
  -- `n' = 2 g (n + 1)` in place of `n`, so that the errors are multiples of `δ = 1 / (n' + 1)`.
  obtain ⟨f⟩ := A.exists_finiteMorphismToProj
  set n' := 2 * A.dim * (n + 1) with hn'
  let M := A.zarhinLevel n'
  let L := A.torsionField (2 * M ^ 2)
  let W := f.zarhinModel.periodMatrix
  let h := absLogHeight (W.thetaNull M)
  set δ := 1 / (n' + 1 : ℝ) with hδ
  -- The level `M` and the degree of `L` are bounded by terms of the scale.
  have card_eq : Fintype.card (Fin 4 × A.PeriodIndex) = 8 * A.dim := by simp +arith
  have fine : A.dim + n' ≤ σ.dim (s + 5) := hσ.id_of_ack (s + 4) _ (by small)
  have M_le : M ≤ σ.dim (s + 16) :=
    hσ.dimAbsorbs.largeThetaLevel_le (s := s + 10) (by small [card_eq.le])
  have model := f.hasDefinitionFieldOfSmallDegree hσ.dimAbsorbs fine (by small)
  have degree_L : finrank ℚ L ≤ σ (s + 25) :=
    ((L.restrictScalars ℚ).finrank_eq_index_fixingSubgroup _).trans_le model.index_mem.2
  -- By `ZarhinHeight`, the Faltings height over `L` is bounded by `h`. No descent is needed: `L` is
  -- generated over itself by `k = ℚ`, of discriminant `1`.
  have height_le : FaltingsHeightLE m (algebraMap K L) (((2 + 3 * δ) * h + C) / 8) := by
    simpa [discr_rat, δ] using! f.faltingsHeightLE_absLogHeight_thetaNull model (n_le := by small)
      (L := L) rfl (k := ℚ) (generates := Subsingleton.elim ..) hm
  -- The discriminant of `L` is bounded by that of `K`, the bad primes and the primes of `M`.
  have discr_le : Real.log (rootDiscr L) ≤ R + c :=
    (log_rootDiscr_torsionField_le good _).trans (add_le_add_right (by small [M_le, degree_L]) R)
  -- By the theta bound in dimension `8 g`, the discriminant of `L` bounds `h`. Its constant
  -- applies `𝒮 = ack 5` twice, which costs two indices of `σ`.
  have constant_le :
      𝒮 (𝒮 (Fintype.card (Fin 4 × A.PeriodIndex) + n' + finrank ℚ L + 60)) ≤ c :=
    hσ.iterate_le (s := s + 53) (by small [card_eq.le]) 2
  have theta_le := calc (2 - δ) * h
    _ ≤ 4 * A.dim * Real.log (rootDiscr L) + c := by
      grw [W.mul_absLogHeight_thetaNull_le (L := L) f.hasRatiosIn_torsionField, constant_le]
      norm_num [card_eq, mul_div_right_comm, -Fintype.card_prod]
    _ ≤ 4 * A.dim * R + (4 * A.dim + 1) * c := by linear_combination 4 * A.dim * discr_le
    _ ≤ 4 * A.dim * R + C := add_le_add_right (by small) _
  -- Chain the two bounds. The factors of `h` differ by at most `1 + 4 δ`, and `δ` was chosen so
  -- that the slope exceeds `g / 2` by at most `1 / (n + 1)`.
  have δ_le : δ ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  have slope : 2 + 3 * δ ≤ (1 + 4 * δ) * (2 - δ) := by linear_combination 4 * δ * δ_le
  have nonneg : 0 ≤ R := by positivity [log_abs_discr_nonneg K]
  have precision : 2 * A.dim * δ ≤ 1 / (n + 1) := by
    rw [hδ, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    simp [hn']
  refine ⟨L, _, inferInstance, _, (faltingsHeightLE_iff hm).1 (height_le.mono ?_)⟩
  calc ((2 + 3 * δ) * h + C) / 8
      ≤ ((1 + 4 * δ) * (2 - δ) * h + C) / 8 := by
        grw [slope]
        exact absLogHeight_nonneg _
    _ ≤ ((1 + 4 * δ) * (4 * A.dim * R + C) + C) / 8 := by grw [mul_assoc, theta_le]
    _ = (A.dim / 2 + 2 * A.dim * δ) * R + (1 + 2 * δ) / 4 * C := by ring
    _ ≤ (A.dim / 2 + 2 * A.dim * δ) * R + C := by
        grw [mul_le_of_le_one_left C.cast_nonneg (by linarith)]
    _ ≤ _ := by grw [precision, C_le]

end AbelianVariety
