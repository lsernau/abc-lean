import Lib.CommAlg.IntegralExtension.Conjugate
import Lib.Field.Adjoin
import Lib.Modular.Expansions.LaurentSeries
import Lib.Valuation.Inertia.Field
import Lib.PowerSeries.Etale
import Lib.Valuation.Polynomial.Basic

/-!
# Eisenstein's theorem for an unramified cover

This file shows that expansions of functions stay integral in an unramified Galois cover. A finite
group `G` acts on a ring `A` freely, in the sense that the inertia group of every prime ideal acts
trivially. The homomorphism `χ` expands the elements of `A` as Laurent series over a field `F`, and
`W` is a valuation ring of `F`. If the invariants expand with coefficients in `W`, then so do all
elements (`mem_coeffSubring_of_free`). `Lib.Ramification.Arc` applies this to branches through a
point.

One may adjoin invariant variables to `A`, so that every series over `W` is the expansion of an
invariant. As the cover is unramified, the divided derivatives `(d / dX) ^ n / n!` then lift to `A`
(`exists_apply_smul_eq_hasseDeriv`). These turn each coefficient of `χ a` into the constant term of
an element whose conjugates have no pole. That term is a root of a monic polynomial over `W`, so it
lies in `W` (`coeff_zero_mem_of_zero_le_orderTop`).

Reference: a variant of Eisenstein, Über eine allgemeine Eigenschaft der Reihen-Entwicklungen aller
algebraischen Funktionen, 1852; cf. Bilu, Borichev, Remarks on Eisenstein, 2013, Theorems 1.1–1.2;
SGA 1, 1971.
-/

open Finset Modular MulSemiringAction
open scoped LaurentSeries PowerSeries

namespace LaurentSeries

variable {F G A : Type} [Field F] [Group G] [Finite G] [CommRing A] [MulSemiringAction G A]
  {W : ValuationSubring F} {χ : A →+* F⸨X⸩}
  (invariants : ∀ a, (∀ g : G, g • a = a) → χ a ∈ coeffSubring W.toSubring)
include invariants

open Polynomial in
/-- Let `χ` take the invariants to series over `W`. If no conjugate of `a` has a pole, their
constant terms lie in `W`. -/
theorem coeff_zero_mem_of_zero_le_orderTop {a : A} (regular : ∀ g : G, 0 ≤ (χ (g • a)).orderTop)
    (g : G) : (χ (g • a)).coeff 0 ∈ W := by
  -- The `χ (g • a)` are power series `p g`. The polynomial `Q` with these roots has invariants as
  -- coefficients, so their constant terms are the roots of a monic polynomial over `W`.
  have := Fintype.ofFinite G
  choose p hp using fun g ↦ exists_eq_coe (regular g)
  let Q := ∏ g, (X - C (p g))
  have same : (charpoly G a).map χ = Q.map (HahnSeries.ofPowerSeries ℤ F) := by
    simp [Q, hp, MulSemiringAction.charpoly, Polynomial.map_prod]
  have coeffs (i) : PowerSeries.constantCoeff (Q.coeff i) ∈ W := by
    have mem := invariants _ (smul_coeff_charpoly a i) 0
    rw [← coeff_map, same] at mem
    simpa [PowerSeries.coeff_coe] using mem
  refine W.mem_of_root_of_valuation_leadingCoeff_eq_one coeffs (by simp [Q, leadingCoeff_prod]) ?_
  rw [eval₂_finsetProd]
  exact prod_eq_zero (mem_univ g) (by simp [hp, PowerSeries.coeff_coe])

variable (free : ∀ (P : Ideal A) [P.IsPrime], ∀ g ∈ P.inertia G, ∀ a : A, g • a = a)
include free

section Surjective

variable (surjective : ∀ r ∈ coeffSubring W.toSubring, ∃ c, ∀ g : G, χ (g • c) = r)
include surjective

open MvPowerSeries in
/-- **Divided derivatives lift to an unramified cover.** Let the action be free (all inertia groups
act trivially) and let `χ` take the invariants to series over `W`. Suppose that for each series `r`
over `W` there is `c` with `χ (g • c) = r` for all `g`. Then for each `a` and `n` there is `b` such
that `χ (g • b)` is the `n`-th divided derivative of `χ (g • a)` for all `g`. -/
theorem exists_apply_smul_eq_hasseDeriv (a : A) (n : ℕ) :
    ∃ b, ∀ g : G, χ (g • b) = hasseDeriv F n (χ (g • a)) := by
  -- Let `j a` be the family of the conjugates and `T a` its Taylor series, a homomorphism by the
  -- Leibniz rule. The claim is that `T a` has its coefficients in the range of `j`.
  let j : A →+* G → F⸨X⸩ := .pi fun g ↦ χ.comp (toRingHom G A g)
  let T : A →+* PowerSeries (G → F⸨X⸩) :=
    { toFun a := .mk fun k g ↦ hasseDeriv F k (χ (g • a))
      map_one' := by ext (_ | k) g : 2 <;> simp [← HahnSeries.single_zero_one]
      map_mul' := by simp [PowerSeries.ext_iff, funext_iff, PowerSeries.coeff_mul, hasseDeriv_mul]
      map_zero' := by simp [PowerSeries.ext_iff, funext_iff]
      map_add' := by simp [PowerSeries.ext_iff, funext_iff] }
  -- It holds for the constant terms and for the invariants `R`. As the action is free, `A` has no
  -- differentials over `R`: no coordinates are needed to pass from `R` to `A`.
  let R := FixedPoints.subalgebra ℤ A G
  have : Algebra.Etale R A := etale_of_free free
  have base (c : R) : T c ∈ withCoeffsIn j.range Unit := by
    refine mem_withCoeffsIn.2 fun α ↦ ?_
    obtain ⟨b, hb⟩ := surjective (hasseDeriv F (α ()) (χ c)) fun _ ↦
      zsmul_mem (invariants c c.2 _) _
    have same (g : G) : χ c = χ (g • c) := congrArg χ (c.2 g).symm
    exact ⟨b, funext fun g ↦ (hb g).trans (congrArg _ (same g))⟩
  have origin (a) : PowerSeries.constantCoeff (T a) ∈ j.range :=
    ⟨a, funext fun g ↦ by simp [T, j]⟩
  have lifts : T a ∈ withCoeffsIn j.range Unit :=
    mem_withCoeffsIn_of_span_eq_top (A := R) KaehlerDifferential.span_empty_eq_top
      origin base (coords := (·.elim)) a
  simpa [T, funext_iff] using! mem_withCoeffsIn.1 lifts (.single () n)

/-- Let the action be free and let `χ` take the invariants to series over `W`. Suppose that for each
series `r` over `W` there is `c` with `χ (g • c) = r` for all `g`. Then `χ` takes all of `A` to
series over `W`. The last hypothesis is removed in `mem_coeffSubring_of_free`. -/
theorem mem_coeffSubring_of_free_of_surjective (a : A) : χ a ∈ coeffSubring W.toSubring := by
  -- Let `m` bound the poles, take `n ≥ l + m`, and let `b` lift the `n`-th divided derivative of
  -- `X ^ (n - l) χ a`.
  intro l
  obtain ⟨m, pole⟩ := exists_neg_le_orderTop_of_finite fun g : G ↦ χ (g • a)
  obtain ⟨n, le⟩ : ∃ n : ℕ, l + m ≤ n := exists_nat_ge _
  obtain ⟨c, hc⟩ := surjective _ (single_mem_coeffSubring (n - l) W.one_mem)
  obtain ⟨b, hb⟩ := exists_apply_smul_eq_hasseDeriv invariants free surjective (c * a) n
  replace hb (g : G) : χ (g • b) = hasseDeriv F n (.single (n - l) 1 * χ (g • a)) := by
    rw [hb, smul_mul', map_mul, hc]
  -- Its conjugates have no pole, and `χ b` starts with the coefficient of degree `l`.
  have regular (g : G) : 0 ≤ (χ (g • b)).orderTop :=
    hb g ▸ zero_le_orderTop_hasseDeriv (le_orderTop_mul HahnSeries.orderTop_single_le (pole g)) n
  have mem := coeff_zero_mem_of_zero_le_orderTop invariants regular 1
  rw [hb] at mem
  simpa [HahnSeries.coeff_single_mul, Ring.choose_natCast] using mem

end Surjective

/-- A variant of **Eisenstein's theorem on algebraic series**, for an unramified cover. Let a finite
group act on `A` so that the inertia group of every prime ideal acts trivially. If `χ` takes the
invariants to series with coefficients in `W`, it takes all of `A` to such series. -/
theorem mem_coeffSubring_of_free (a : A) : χ a ∈ coeffSubring W.toSubring := by
  -- Adjoin to `A` one invariant variable for each series over `W`, and extend `χ` to `ψ`.
  let R := coeffSubring W.toSubring
  have act (g : G) (p : MvPolynomial R A) : g • p = p.map (toRingHom G A g) := by
    ext
    simp [MvPolynomial.coeff_map]
  let : MulSemiringAction G (MvPolynomial R A) :=
    { smul_one := by simp [act]
      smul_mul := by simp [act] }
  let ψ : MvPolynomial R A →+* F⸨X⸩ := MvPolynomial.eval₂Hom χ (↑)
  -- An invariant polynomial has invariant coefficients, and the action stays free.
  have invariants' (p) (hp : ∀ g : G, g • p = p) : ψ p ∈ R :=
    MvPolynomial.eval₂_mem (fun d _ ↦ invariants _ fun g ↦ congr($(hp g).coeff d)) Subtype.prop
  have free' (P : Ideal (MvPolynomial R A)) [P.IsPrime] (g : G) (close : g ∈ P.inertia G)
      (p : MvPolynomial R A) : g • p = p := MvPolynomial.ext _ _ fun _ ↦
    free (P.comap MvPolynomial.C) g (fun a ↦ by simpa [act] using close (.C a)) _
  simpa [ψ] using mem_coeffSubring_of_free_of_surjective invariants' free'
    (fun r hr ↦ ⟨.X ⟨r, hr⟩, by simp [ψ, act]⟩) (.C a)

end LaurentSeries


