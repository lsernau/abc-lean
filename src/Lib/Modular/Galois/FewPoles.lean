import Lib.Modular.Functions.LocalIntersection
import Lib.Group.Dickson
import Lib.Height.Growth
import Lib.Modular.Hecke.Height
import Lib.NumberField.Galois.Complex
import Lib.NumberField.Prime.CoprimeIntegers

/-!
# Few poles of `j` when the Galois image is small

This file bounds the primes of potentially multiplicative reduction of an elliptic curve with a
small Galois image. Let `K ⊆ ℂ` be a number field that contains `j = j τ`, and `p` a prime such that
the Galois image over `ℚ(j)` on the `p`-torsion, up to sign (`galoisImage`), does not contain
`SL₂(𝔽_p)`. Then `j` is integral away from an integer `m` with
`log m = O([K : ℚ] (h(j) + log p) / p)`, where `h` is the absolute logarithmic height
(`exists_jInvariant_integral_away_log_le`).

By Dickson's classification, a normal subgroup of index prime to `p` stabilises a line in the
`p`-torsion. So the modular unit of that line (`lineUnit`) has its value `y` in an extension of `K`
of degree prime to `p`. At a pole of `j`, either `p` divides the order of the pole or `y` has a zero
of high order. In both cases `y / j ^ 2` vanishes to order at least `p`, while its height is
`O(h(j) + log p)`. The result is used in `New.Corollaries.Serre.Conjugates`.

Reference: Tate-curve lemma: Serre, Propriétés galoisiennes des points d'ordre fini des courbes
elliptiques, Invent. 1972; a case in Lemos, arXiv 1702.01985, Prop. 2.2.
-/

open UpperHalfPlane Matrix Function Modular NumberField IsDedekindDomain Module Real AbsoluteValue
open scoped MatrixGroups

namespace Modular

variable {p : ℕ} {τ : ℍ}

/-! ### The poles of `j` -/

section Multiplicative

variable [Fact p.Prime] {K : Type} [Field K] [NumberField K] [Algebra K ℂ] {j y : K}
  {w : HeightOneSpectrum (𝓞 K)} {v : Fin 2 → ZMod p}

/-- If `j τ` is algebraic, the value at `τ` of the modular unit of a line (`lineUnit`) has height at
most `h(j τ) + 14 log p + 76`. -/
theorem absLogHeight₁_lineUnit_le (hv : v ≠ 0) (algebraic : IsAlgebraic ℚ (jInvariant τ)) :
    absLogHeight₁ (lineUnit v τ) ≤ absLogHeight₁ (jInvariant τ) + (14 * log p + 76) := by
  -- It is at most `max 1 |j|` at every place, up to a power of `p` and a constant at infinity.
  obtain ⟨Z, hZ, unit_eq, -⟩ := exists_lineUnit_eq hv
  suffices absLogHeight₁ (deltaQuotient Z τ) ≤
      (1 : ℕ) * affineAbsLogHeight (fun _ : Fin 1 ↦ jInvariant τ) + (14 * log p + 76) by
    simpa [unit_eq, ← absLogHeight₁_eq_affineAbsLogHeight]
  refine (isAlgebraic_and_absLogHeight₁_le (fun _ => algebraic) (by positivity)
    (fun O s hs clears => ?finite) fun σ l _ le => ?infinite).2
  case finite =>
    -- A valuation ring that contains `s` and `s * j τ` contains `s` times the unit.
    simpa [heckeCoordinate] using mul_heckeCoordinate_mem hZ 0 hs (clears 0)
  case infinite =>
    -- Its image under `σ` is at most `e ^ 76 p ^ 14 max 1 |σ (j τ)|`.
    grw [← le 0]
    simpa [heckeCoordinate, add_assoc] using norm_map_heckeCoordinate_le hZ 0 σ τ

/-- Let the number field `K ⊆ ℂ` contain `j = j τ` and the value `y` at `τ` of the modular unit
`lineUnit v` of the line through `v` in `𝔽_p²`. Let `j` have a pole at the prime `w`, and let `e` be
a divisor of its order that is prime to `p`. Then `y / j ^ 2` vanishes at `w` to order at least
`e p`. In the application `e` is a ramification index. -/
theorem le_ord_lineUnit_div (hj : algebraMap K ℂ j = jInvariant τ) (hv : v ≠ 0)
    (hy : algebraMap K ℂ y = lineUnit v τ) (pole : w.ord j < 0) {e : ℕ} (dvd : ↑e ∣ w.ord j)
    (tame : ¬p ∣ e) : e * p ≤ w.ord (y / j ^ 2) := by
  set ι := algebraMap K ℂ
  obtain ⟨O, hO⟩ := w.valuationRing.exists_liesOver (L := ℂ)
  have y_ne : y ≠ 0 := (map_ne_zero ι).1 (hy.trans_ne (lineUnit_ne_zero hv τ))
  have j_ne : j ≠ 0 := fun zero ↦ by simp [zero] at pole
  suffices e * p ≤ w.ord y - 2 * w.ord j by simpa [Valuation.ord_div, y_ne, j_ne]
  obtain small | large :
      ι (y * j ^ (p - 1)) ∈ O ∨ O.valuation (ι (y ^ p)) = O.valuation (ι (j ^ (p - 1))) := by
    simpa only [map_mul ι, map_pow ι, hy, hj] using lineUnit_dichotomy_of_jInvariant_notMem hv
      (by rwa [← hj, hO.algebraMap_mem_iff_ord_nonneg, not_le])
  · -- `y / j` vanishes at least like `j ^ (-p)`, and the pole has order at least `e`.
    have zero : 0 ≤ w.ord y + (p - 1) * w.ord j := by
      simpa [Valuation.ord_mul, y_ne, j_ne, NeZero.pos] using
        hO.algebraMap_mem_iff_ord_nonneg.1 small
    have le : e ≤ -w.ord j := Int.le_of_dvd (by omega) dvd.neg_right
    nlinarith [zero, le]
  · -- `(j / y) ^ p` has the order of `j`. So this order is divisible by `p`, hence by `e p`.
    have ord_eq : w.ord (y ^ p) = w.ord (j ^ (p - 1)) :=
      Valuation.ord_congr _ (hO.comap_isEquiv.eq_iff.1 large)
    have root : w.ord j = p * (w.ord j - w.ord y) := by
      simp [NeZero.pos] at ord_eq
      linarith
    have coprime : p.Coprime e := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 tame
    have le : e * p ≤ -w.ord j :=
      Int.le_of_dvd (by omega) (coprime.isCoprime.symm.mul_dvd dvd ⟨_, root⟩).neg_right
    have nonpos : w.ord j - w.ord y ≤ 0 := by nlinarith
    omega

variable (hj : algebraMap K ℂ j = jInvariant τ)
  (misses : ¬GeneralLinearGroup.det.ker ≤ galoisImage p τ)
include hj misses

omit [NumberField K] in
/-- Let `K ⊆ ℂ` contain `j τ`, and let the Galois image `galoisImage p τ` over `ℚ(j τ)` not
contain `SL₂`. Then for some line in `𝔽_p²` the value at `τ` of its modular unit (`lineUnit`, a
conjugate of `p ^ 12 Δ(p τ) / Δ(τ)`) lies in a Galois extension of `K` of degree prime to `p`. -/
theorem exists_lineUnit_mem : ∃ v ≠ 0, ∃ L : IntermediateField K ℂ,
    IsGalois K L ∧ ¬p ∣ finrank K L ∧ lineUnit (p := p) v τ ∈ L := by
  -- `Γ` consists of the automorphisms over `K` paired with their matrices on the torsion.
  let Γ := (galoisGraph p τ).comap ((MulSemiringAction.toRingAut Gal(ℂ/K) ℂ).prodMap (.id _))
  let aut : Γ →* Gal(ℂ/K) := (MonoidHom.fst ..).comp Γ.subtype
  let matrix : Γ →* GL (Fin 2) (ZMod p) := (MonoidHom.snd ..).comp Γ.subtype
  have surjective : Surjective aut := fun σ ↦ by
    obtain ⟨M, hM⟩ := exists_isGaloisMatrix (σ := σ.toRingEquiv) (hj ▸ σ.commutes j) p
    exact ⟨⟨(σ, hM.isUnit.unit), hM⟩, rfl⟩
  have range_le : matrix.range ≤ galoisImage p τ := fun _ ⟨x, eq⟩ ↦ ⟨_, x.2, eq⟩
  -- A normal subgroup `N` of index prime to `p` stabilises a line.
  obtain ⟨y, N, normal, index, stable⟩ :=
    Dickson.exists_normal matrix (mt (·.trans range_le) misses)
  -- Take the fixed field of its image `H` in `Aut(ℂ / K)`.
  let H := N.map aut
  have dvd : H.index ∣ N.index := N.index_map_dvd surjective
  have : H.Normal := normal.map aut surjective
  have : H.FiniteIndex := ⟨fun zero ↦ index (by simp_all)⟩
  refine ⟨y.rep, y.rep_ne_zero, .fixedField H, inferInstance,
    mt (·.trans ((IntermediateField.finrank_fixedPoints_dvd_index H).trans dvd)) index, ?_⟩
  rintro ⟨_, ⟨⟨σ, g⟩, hσ⟩, hx, rfl⟩
  obtain ⟨t, ht : t • y.rep = g.1 *ᵥ y.rep⟩ :=
    Projectivization.smul_eq_iff_exists_smul_rep.1 (stable hx)
  have t_ne : t ≠ 0 :=
    left_ne_zero_of_smul (ht.trans_ne ((smul_ne_zero_iff_ne g).2 y.rep_ne_zero))
  -- The unit is an arithmetic function, so `σ` acts on its values through the Galois matrix `g`.
  calc σ (lineUnit y.rep τ) = lineUnit (g.1 *ᵥ y.rep) τ := by
        simpa only [one_mulVec] using! hσ _ (lineUnit_mem_arithmeticForms y.rep)
    _ = lineUnit y.rep τ := by simp [lineUnit_apply, ← ht, mulVec_smul, t_ne, -mulVec_fin_two]

/-- **Few poles.** Let the Galois image `galoisImage p τ` over `ℚ(j τ)` not contain `SL₂`.
Then the truncated count `∑ log N(w) / [K : ℚ]` of the poles `w` of `j` is at most
`(3 h(j) + 14 log p + 76) / p`. The numerator bounds the height of `y / j ^ 2`, where the value `y`
of the modular unit `lineUnit` has height at most `h(j) + 14 log p + 76`. -/
theorem mul_truncatedCount_le : p * truncatedCount {w : HeightOneSpectrum (𝓞 K) | w.ord j < 0} ≤
    3 * absLogHeight₁ (jInvariant τ) + (14 * log p + 76) := by
  -- The unit `y` lies in a Galois extension `L`, whose ramification indices `e` are prime to `p`.
  obtain ⟨v, hv, L, _, degree, mem⟩ := exists_lineUnit_mem hj misses
  have : FiniteDimensional K L := .of_finrank_pos (pos_of_ne_zero fun zero ↦ by simp_all)
  have : NumberField L := .of_module_finite K L
  obtain ⟨y, hy⟩ : ∃ y, algebraMap L ℂ y = lineUnit v τ := ⟨⟨_, mem⟩, rfl⟩
  have algebraic : IsAlgebraic ℚ (jInvariant τ) :=
    hj ▸ (Algebra.IsAlgebraic.isAlgebraic j).algebraMap
  -- Above each pole the number `x` vanishes to order at least `e p`.
  let x := y / algebraMap K L j ^ 2
  have order (Q : HeightOneSpectrum (𝓞 L)) (pole : (Q.under (𝓞 K)).ord j < 0) :
      Q.asIdeal.ramificationIdx (𝓞 K) * p ≤ Q.ord x :=
    le_ord_lineUnit_div (K := L) hj hv hy
      (by simp [Q.ord_algebraMap, mul_neg_iff, pole, Q.asIdeal.ramificationIdx_pos (𝓞 K)])
      ⟨_, Q.ord_algebraMap j⟩ (mt (·.trans Q.ramificationIdx_dvd_finrank) degree)
  calc _ ≤ absLogHeight₁ x := by
        rw [truncatedCount_eq_primeAverage, ← primeAverage_const_mul]
        refine primeAverage_le_absLogHeight₁ (.fun_mul_right _ <|
          (HeightOneSpectrum.finite_setOf_ord_neg j).subset Set.support_indicator_subset)
          fun Q pos ↦ ?_
        have pole := Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul pos.ne')
        simpa [pole.out] using mod_cast order Q pole
    _ ≤ absLogHeight₁ (lineUnit v τ) + 2 * absLogHeight₁ (jInvariant τ) := by
        grw [absLogHeight₁_div_le, ← hy, ← hj]
        simp [absLogHeight₁_pow, absLogHeight₁_map]
    _ ≤ _ := by
        grw [absLogHeight₁_lineUnit_le hv algebraic]
        exact le_of_eq (by ring)

/-- **Potentially good reduction outside a small integer.** Let the Galois image `galoisImage p τ`
over `ℚ(j τ)` not contain `SL₂`. Then there is an integer `m > 0` such that `j τ` lies in every
valuation ring of `ℂ` in which `m` is a unit, and
`log m ≤ [K : ℚ] (3 h(j) + 14 log p + 76) / p`. -/
theorem exists_jInvariant_integral_away_log_le :
    ∃ m : ℕ, m ≠ 0 ∧ (∀ O : ValuationSubring ℂ, O.valuation m = 1 → jInvariant τ ∈ O) ∧
      log m ≤ finrank ℚ K / p * (3 * absLogHeight₁ (jInvariant τ) + (14 * log p + 76)) := by
  -- Take the product of the norms of the primes at which `j` has a pole.
  obtain ⟨m, ne, dvd, log_le⟩ :=
    exists_p_dvd_log_le (HeightOneSpectrum.finite_setOf_ord_neg (R := 𝓞 K) j)
  refine ⟨m, ne, fun O unit ↦ by_contra fun pole ↦ ?_, ?_⟩
  · -- A valuation ring that misses `j` lies above a pole `w`, so `m` is not a unit in it.
    rw [← hj] at pole
    obtain ⟨w, hO : O.LiesOver w.valuationRing⟩ := O.exists_comap_eq_valuationRing pole
    rw [hO.algebraMap_mem_iff_ord_nonneg, not_le] at pole
    exact hO.valuation_natCast_eq_one_iff.1 unit (dvd w pole)
  · grw [log_le, ← mul_truncatedCount_le hj misses, ← mul_assoc, div_mul_cancel₀ _ (NeZero.ne _)]

end Multiplicative

end Modular

