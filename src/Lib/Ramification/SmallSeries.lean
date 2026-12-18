import Lib.Elimination.ComplexPoints.Discriminant
import Lib.Elimination.Root.Derivative
import Lib.Elimination.Tactic
import Lib.Ramification.Branch

/-!
# Coefficients of algebraic Laurent series of bounded height

This file bounds the equations of the coefficients of an algebraic Laurent series. A polynomial has
*size* `g` if its degree is at most `g` and its `ℓ¹`-norm at most `2 ^ g`; a *small root* over a set
is a root of a nonzero polynomial over it of size `σ s`, for a fast growing sequence `σ`
(`GrowthScale`) and a level `s` that each lemma raises by a stated number of steps.

Let the complex Laurent series `u` be a small root over `X` and constants `Y ⊆ ℂ` (`arcParameters`),
without a pole. Its first coefficients are small roots over `Y` by Taylor's formula
(`coeff_mem_smallPolyRoots`). This applies to the series of small functions along a monomial curve,
in `New.Shimura.GaloisOrbit.Families.VanishingFunction`.

Reference: Bilu, Borichev, Remarks on Eisenstein, 2013, Thm 1.1-1.2; Dwork, Robba, 1979.
-/

open IntermediateField LaurentSeries Module Polynomial Ramification Size
open Set (range mem_range_self)
open scoped PowerSeries

variable {σ : GrowthScale} {g n s : ℕ}

/-- Derivatives of an algebraic function satisfy equations of bounded degree and height. Put
`g = σ s`. Let `a` be a root of a nonzero polynomial over `ℤ[S]` of size `g` (degree at most `g`,
`ℓ¹`-norm at most `2 ^ g`), and let the derivation `D` of the field, of characteristic zero, map `S`
to polynomials of size `g` in `S`. Then `D ^ n a`, for `n ≤ g`, is a root of a polynomial of size
`σ (s + 36)`; each step of the level allows a power of the bound. -/
theorem Derivation.iterate_mem_smallPolyRoots {K : Type} [Field K] [CharZero K]
    (D : Derivation ℤ K K) {S : Set K} {a : K} (stable : S.MapsTo D (smallPolyValues (σ s) S))
    (ha : a ∈ smallPolyRoots (σ s) S) (hn : n ≤ σ s) : D^[n] a ∈ smallPolyRoots (σ (s + 36)) S := by
  -- By implicit differentiation `D a = p / q`, for small polynomials `p` and `q` in `S` and `a`.
  obtain ⟨p, hp, q, hq, unit, quotient : q * D a = p⟩ :=
    derivation_mem_smallFractions D ha stable
  -- So `D` maps the set `T` of `S`, `a` and `1 / q` to small polynomials in `T`.
  let T := insert q⁻¹ (insert a S)
  have inv_mem : q⁻¹ ∈ T := .inl rfl
  have on_a : (insert a S).MapsTo D (smallPolyValues (σ (s + 5)) T) := by
    rintro c (rfl | hc)
    · rw [← inv_mul_cancel_left₀ unit.ne_zero (D c), quotient]
      small
    · small [stable hc]
  have on_q : D q ∈ smallPolyValues (σ (s + 7)) T := smallPolyValues_mono (by small) subset_rfl <|
    derivation_mem_smallPolyValues_add D hq (Set.subset_insert ..) on_a
  have maps : T.MapsTo D (smallPolyValues (σ (s + 10)) T) := by
    rintro c (rfl | hc)
    · rw [D.leibniz_inv, smul_eq_mul]
      small
    · small [on_a hc]
  -- By Leibniz's rule `D ^ n a` is a small polynomial in `T`, whose new members are small roots.
  have iterate : D^[n] a ∈ smallPolyValues (σ (s + 15)) T :=
    smallPolyValues_mono (by small) subset_rfl <| iterate_derivation_mem_smallPolyValues maps
      (mem_smallPolyValues_self le_rfl (by simp [T])) Nat.lt_two_pow_self.le
  have inverse : q⁻¹ ∈ smallPolyRoots (σ (s + 16)) (insert a S) := by small
  have over_a : D^[n] a ∈ smallPolyRoots (σ (s + 26)) (insert a S) :=
    mem_smallPolyRoots_insert_trans (mem_smallPolyRoots_of_mem_smallPolyValues iterate) inverse
  exact mem_smallPolyRoots_insert_trans over_a (by small)

/-! ### Puiseux series -/

namespace AffineBranch

variable {Y : Set ℂ} {u : ℂ⸨X⸩}

instance : CharZero ℂ⸨X⸩ := charZero_of_injective_algebraMap (algebraMap ℂ _).injective

variable (Y) in
/-- The series `X` together with the constant series with values in `Y`. Puiseux expansions along a
monomial curve with parameters `Y` are algebraic over this set. -/
noncomputable abbrev arcParameters : Set ℂ⸨X⸩ := insert (.single 1 1) (HahnSeries.C '' Y)

/-- If a power series is a root of a nonzero polynomial over `ℤ[X, Y]` of degree at most `g` and
`ℓ¹`-norm at most `2 ^ g`, then its constant term is a root of such a polynomial over `ℤ[Y]`. -/
theorem constantCoeff_mem_smallPolyRoots {f : ℂ⟦X⟧}
    (root : ↑f ∈ smallPolyRoots g (arcParameters Y)) :
    f.constantCoeff ∈ smallPolyRoots g Y := by
  -- The equation is a relation between `X` and `f`. Divide it by a power of `X` and put `X = 0`.
  let x : Option Unit → ℂ⟦X⟧ := (·.elim .X fun _ ↦ f)
  have relation : HasSmallRelation g (algebraMap ℂ ℂ⟦X⟧ '' Y) x := by
    rw [← hasSmallRelation_map_iff (HahnSeries.ofPowerSeries_injective (Γ := ℤ))]
    refine .of_mem_smallPolyRoots (i := some ()) (smallPolyRoots_mono le_rfl ?_ root)
    exact Set.insert_subset (.inr ⟨none, by simp [x]⟩) (by simp [Set.image_image])
  obtain ⟨W, hW, W_ne, zero⟩ := hasSmallRelation_iff_exists_aeval_eq_zero.1 relation
  obtain ⟨Q, small, ne, n, U, rfl : W = .X none ^ n * (.X none * U + Q.rename some)⟩ :=
    exists_eq_X_pow_mul hW W_ne
  have quotient : .X * U.aeval x + Q.aeval (fun _ ↦ f) = 0 := by
    simpa [x, MvPolynomial.aeval_rename, PowerSeries.X_ne_zero] using! zero
  refine mem_smallPolyRoots_iff_hasSmallRelation.2 ⟨Q, small, ne, ?_⟩
  simpa [MvPolynomial.map_aeval, PowerSeries.algebraMap_eq] using! congr(($quotient).constantCoeff)

/-- **Coefficients of an algebraic series** satisfy equations of bounded degree and height. Put
`g = σ s`, a term of a fast growing sequence. Let the complex Laurent series `u` have no pole and
be a root of a nonzero polynomial over `ℤ[X, Y]`, with `Y ⊆ ℂ`, of size `g` (degree at most `g`,
`ℓ¹`-norm at most `2 ^ g`). Its coefficient at `X ^ m`, for `m ≤ g`, is a root of a polynomial over
`ℤ[Y]` of size `σ (s + 46)`. -/
theorem coeff_mem_smallPolyRoots (root : u ∈ smallPolyRoots (σ s) (arcParameters Y))
    (regular : 0 ≤ u.orderTop) {m : ℕ} (m_le : m ≤ σ s) :
    u.coeff m ∈ smallPolyRoots (σ (s + 46)) Y := by
  obtain ⟨f, rfl⟩ := exists_eq_coe regular
  -- The derivative of order `m` is a small root, so also its constant term, `m!` times the
  -- coefficient.
  let := Ring.toIntAlgebra ℂ⸨X⸩
  let D : Derivation ℤ ℂ⸨X⸩ ℂ⸨X⸩ := derivation.restrictScalars ℤ
  have derivative_root : D^[m] f ∈ smallPolyRoots (σ (s + 36)) (arcParameters Y) := by
    refine D.iterate_mem_smallPolyRoots ?_ root m_le
    rintro _ (rfl | ⟨c, -, rfl⟩) <;>
      simp [D, derivation, one_mem_smallPolyValues, zero_mem_smallPolyValues]
  have commutes : Function.Semiconj (HahnSeries.ofPowerSeries ℤ ℂ) PowerSeries.derivative D :=
    fun g ↦ (derivative_coe g).symm
  rw [← commutes.iterate_right] at derivative_root
  have factorial : (m.factorial : ℂ) ∈ smallPolyValues (σ (s + 35)) Y :=
    natCast_mem_smallPolyValues_of_le_two_pow (by small)
  rw [coeff_coe_powerSeries]
  exact mem_smallPolyRoots_of_mul_eq (constantCoeff_mem_smallPolyRoots derivative_root)
    (mem_smallPolyRoots_of_mem_smallPolyValues factorial) (mod_cast m.factorial_ne_zero)
    (PowerSeries.constantCoeff_iterate_derivative f m).symm

end AffineBranch
