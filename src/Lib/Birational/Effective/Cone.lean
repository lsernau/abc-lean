import Lib.Birational.Effective.BigLevel
import Lib.Valuation.Gauss.RatFuncDerivation

/-!
# Effective bigness for forms from a subfield

This file bounds the multiple `m` for which forms `g (dτ)^m` determine the functions `τ` up to
finitely many choices. Let `E ⊆ K` be function fields over `k` of characteristic zero, `τ` a
transcendence basis of `E` with image `t` in `K`, and `Δ` a boundary of `K`. Suppose that for some
`l` there are logarithmic forms `r (dτ)^l ≠ 0` and `r τᵢ (dτ)^l` on `E`, regular on the vector
fields of `K` tangent to `Δ`. Then `t` is algebraic over the ratios of such regular forms
`g (dt)^m` on `K`, for an `m` bounded in terms of the dimension of `E`
(`exists_isAlgebraic_ratios_pluriforms`).

The total space of the canonical bundle, with the points `dτ / X`, has the function field `E(X)`.
On it a form `r (dτ)^e` is the monomial `r X^e`. Add the poles of the monomials of regular forms,
each once, to the divisor of `dτ ∧ d(1 / X)`, and let `T` be the positive part. The given monomials
are sections of `l T` and make this system big (generically finite), so `|B T|` is big for a bounded
`B`. The sections of `B T` are polynomials in `X`, and Gauss valuations show that their
coefficients are regular forms. The case `E = K` gives `Lib.Birational.Effective.Theorem`.

Reference: cf. Hacon, McKernan, Xu, ACC for log canonical thresholds, 2014, Thm 1.3.
-/

open IntermediateField Set RatFunc
open scoped Polynomial

namespace FunctionField

variable {k E K σ : Type} [Field k] [CharZero k] [Field E] [Field K] [Algebra k E]
  [Algebra k K] [Fintype σ] [DecidableEq σ] {l B : ℕ} {Δ : Set (ValuationSubring K)}
  {τ : σ → E} {g : E}

variable (τ Δ) in
/-- The poles in `E(X)` of the monomials `r X^e` of the *regular* forms `r (dτ)^e`: those with
`r ∈ E` whose image under the embedding `j` has no pole on the vector fields of `K` tangent to the
boundary `Δ`. A monomial is the form read as a function on the total space of the canonical bundle,
and these poles serve as the boundary there. -/
noncomputable def monomialPoles (j : E →ₐ[k] K) : Set (ValuationSubring (RatFunc E)) :=
  {V | ∃ (e : ℕ) (r : E), j r ∈ pluriforms k (j ∘ τ) e Δ ∧ C r * X ^ e ∉ V}

/-- **From forms of several weights to forms of one weight.** Let `τ` be functions in `E` and let
`j` embed `E` in `K`. To a form `r (dτ)^e` with `r ∈ E` that is regular on the vector fields of `K`
tangent to the boundary `Δ`, attach the monomial `r X^e` in `E(X)`. Let no nonzero derivation of
`E(X)` kill all these monomials with `e ≤ B`. Then for some `d ≤ B` the `τᵢ` are algebraic over the
ratios of the regular forms of weight `d B` (`IsAlgebraicOverFormRatios`). -/
theorem exists_isAlgebraicOverFormRatios_of_forall_derivation (j : E →ₐ[k] K)
    (detects : ∀ ε : Derivation k (RatFunc E) (RatFunc E),
      (∀ e ≤ B, ∀ r, j r ∈ pluriforms k (j ∘ τ) e Δ → ε (C r * X ^ e) = 0) → ε = 0) :
    ∃ d ≤ B, IsAlgebraicOverFormRatios k (d * B) Δ (j ∘ τ) := by
  have : CharZero E := Algebra.charZero_of_charZero k E
  -- The derivation `ε = ∂/∂X` moves some monomial `s = r₀ X^d`. So `r₀ ≠ 0` and `d > 0`.
  obtain ⟨ε, rests, value⟩ := (0 : Derivation k E E).exists_extends_apply_eq transcendental_X 1
  obtain ⟨d, d_le, r₀, form₀, moves⟩ :
      ∃ d ≤ B, ∃ r, j r ∈ pluriforms k (j ∘ τ) d Δ ∧ ε (C r * X ^ d) ≠ 0 := by
    by_contra! none
    simp [detects ε none] at value
  have r_ne : r₀ ≠ 0 := fun zero ↦ moves (by simp [zero])
  have d_ne : d ≠ 0 := fun zero ↦ moves (by simpa [zero] using rests r₀)
  -- For each monomial `y = r X^e` the product `y^d s^(B - e)` has the degree `d B`.
  let R := fieldOfRatios k (pluriforms k (j ∘ τ) (d * B) Δ : Set K)
  have product {e : ℕ} {r} (le : e ≤ B) (form : j r ∈ pluriforms k (j ∘ τ) e Δ) :
      j (r ^ d / r₀ ^ e * r₀ ^ B) ∈ pluriforms k (j ∘ τ) (d * B) Δ := fun O hO δ tangent ↦ by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le le
    exact mem_of_eq_of_mem (by simp; field [(map_ne_zero j).2 r_ne])
      (mul_mem (pow_mem (form O hO δ tangent) d) (pow_mem (form₀ O hO δ tangent) i))
  -- It suffices that `τ i` is killed by each derivation `δ` of `E` that kills the ratios in `E`.
  refine ⟨d, d_le, fun i ↦ ?_⟩
  suffices IsAlgebraic (adjoin k (j ⁻¹' R)) (τ i) from
    (isAlgebraic_adjoin_iff.1 this).algHom_of_forall_mem j R.toSubalgebra fun _ ↦ id
  refine Derivation.isAlgebraic_adjoin_iff.2 fun δ kills ↦ ?_
  -- As `s` is transcendental over `E`, there is an extension `δ'` of `δ` to `E(X)` with `δ' s = 0`.
  let s := C r₀ * X ^ d
  obtain ⟨δ', extension, generator : δ' s = 0⟩ :=
    δ.exists_extends_apply_eq
      (transcendental_algebraMap_mul (transcendental_X.pow d_ne.bot_lt) r_ne) 0
  -- Then `δ'` kills each monomial `y`, as `y^d / s^e` is a ratio. So `δ'` is zero.
  have zero : δ' = 0 := detects δ' fun (e : ℕ) le r form ↦ by
    have ratio : j (r ^ d / r₀ ^ e) ∈ R := by
      simpa [r_ne] using div_mem_fieldOfRatios (k := k) (product le form) (product d_le form₀)
    have constant : δ' (C (r ^ d / r₀ ^ e)) = 0 := by
      simpa using (extension _).trans (congrArg _ (kills _ ratio))
    have power : (C r * X ^ e) ^ d = C (r ^ d / r₀ ^ e) * s ^ e := by
      simp [s, div_eq_mul_inv, mul_pow, mul_assoc, r_ne, pow_right_comm]
    rw [← δ'.apply_pow_eq_zero_iff d_ne, power, δ'.leibniz, constant, δ'.leibniz_pow, generator]
    simp
  simpa [zero] using (extension (τ i)).symm

/-- **A function with poles at most `B T` is regular where `T` is zero.** Let `T` be the positive
part of the sum of a boundary `Γ` of `E` and the divisor of `dτ`, and `B` a natural number. Let `φ`
embed `E` in `K`, and let `U` be a prime divisor of `K` that does not lie above `Γ`. Let the vector
fields `θ` on `K` preserve `U`, and let the value of `dτ` on them have no zero at `U`. Then a
function on `E` with poles at most `B T` (`posPartSections`) has no pole at `U`. -/
theorem map_mem_of_mem_posPartSections [Algebra.EssFiniteType k K]
    (hτ : IsTranscendenceBasis k τ) {φ : E →ₐ[k] K} {U : ValuationSubring K} (hU : IsDivisorial k U)
    {Γ : Set (ValuationSubring E)} (off : U.comap φ.toRingHom ∉ Γ) {θ : σ → Derivation k K K}
    (keeps : ∀ i, IsTangentAt ∅ U (θ i)) (large : 1 ≤ U.valuation (jacobian θ (φ ∘ τ)))
    (hg : g ∈ posPartSections k τ Γ B) : φ g ∈ U := by
  -- If `g` had a pole at `U`, then the ring `W` below `U` would be a prime divisor.
  by_contra pole
  let W := U.comap φ.toRingHom
  have divisor : IsDivisorial k W := hU.comap_algHom φ fun top ↦ pole (top.ge trivial)
  -- A form `b dτ` that is regular at `W` has a regular value on `θ`. So `b` is regular, and `T` is
  -- zero at `W`.
  have zero (b) (hb : b ∈ formsAt k Γ W τ 1) : φ (1 * b) ∈ U := by
    have value : φ b * jacobian θ (φ ∘ τ) ^ 1 ∈ U :=
      hU.map_mem_formsAt hτ (fun _ ↦ hb) off θ keeps
    exact U.mem_of_valuation_le (by simpa using le_mul_of_one_le_right' large) value
  exact pole (by simpa using! hg W 1 ⟨divisor, W.one_mem, zero⟩)

/-! ### Sections on the total space are polynomials in `X`

Let `τ` be a transcendence basis of `E`, and let `j` embed `E` in `K`. On `E(X)`, with the
coordinates `z = (τ, 1 / X)`, take as boundary the poles of the monomials `r X^e` of all regular
forms `r (dτ)^e`. Let `T` be the positive part of the sum of this boundary and the divisor of `dz`.
The definitions are made one valuation at a time, so no finiteness of the boundary is needed. -/

section Sections

variable {j : E →ₐ[k] K} (hτ : IsTranscendenceBasis k τ)
include hτ

omit [CharZero k] [Fintype σ] [DecidableEq σ] in
/-- A transcendence basis `τ` of `E` and a function `s` that is transcendental over `E` form a
transcendence basis of `E(X)`. -/
theorem _root_.IsTranscendenceBasis.sumElim_ratFunc {s : RatFunc E} (hs : Transcendental E s) :
    IsTranscendenceBasis k (Sum.elim (C ∘ τ) fun _ : Unit ↦ s) :=
  hτ.sumElim_algebraMap
    (hs.isTranscendenceBasis Unit (by simp [isTranscendenceBasis_X.trdeg_eq_fintypeCard]))

/-- **Sections on the total space are polynomials.** Let `T` be the positive part of the divisor of
`dτ ∧ d(1 / X)` plus the poles of the monomials of regular forms (`monomialPoles`), where `τ` is a
transcendence basis of `E`. A function `f ∈ E(X)` with poles at most `B T`, for a natural number
`B`, is a polynomial over `E` of degree at most `B`. -/
theorem exists_natDegree_le_of_mem_posPartSections {f : RatFunc E}
    (hf : f ∈ posPartSections k (Sum.elim (C ∘ τ) fun _ : Unit ↦ X⁻¹) (monomialPoles Δ τ j) B) :
    ∃ P : E[X], P.natDegree ≤ B ∧ algebraMap E[X] (RatFunc E) P = f := by
  -- Let `γ` and `γ X` be regular at a place `U` over `E`. It suffices that `γ` vanishes on `T`.
  refine exists_natDegree_le_of_pole_le fun U hU γ hγ cancels ↦
    hf U γ ⟨hU.restrictScalars, hγ, fun a ha ↦ show γ * a ∈ U from ?_⟩
  -- The form has the value `1 / X` on the `∂/∂τᵢ` and `-X ∂/∂X`. They are tangent to the boundary,
  -- as the monomials are regular where `X` is a unit.
  obtain ⟨θ, value : jacobian θ (Sum.elim (C ∘ τ) _) = X⁻¹, log⟩ :=
    exists_logarithmic_derivations_at_place (mt IsAlgebraic.inv_iff.1 transcendental_X)
      (by rw [adjoin_simple_inv, RatFunc.adjoin_X]) hτ hU
  have boundary : U ∈ monomialPoles Δ τ j → U.valuation X⁻¹ ≠ 1 := fun ⟨e, r, _, pole⟩ unit ↦
    pole (U.mem_of_valuation_le (by simp_all) (hU.isOver r))
  have tangent (i) : IsTangentAt (monomialPoles Δ τ j) U (θ i) := (log i).mono boundary subset_rfl
  have regular : a * X⁻¹ ^ 1 ∈ U := value ▸ ha θ tangent
  exact mem_of_eq_of_mem (by field [X_ne_zero]) (mul_mem cancels regular)

/-- **The coefficients of a section are regular forms.** Let `j` embed `E` in the function field
`K`, and let `τ` be a transcendence basis of `E`. Call a form `r (dτ)^e` regular if it has no pole
on the vector fields of `K` tangent to the boundary `Δ` (`pluriforms`). On `E(X)` add the poles of
the monomials `r X^d` of the regular forms `r (dτ)^d` to the divisor of `dτ ∧ d(1 / X)`, and let `T`
be the positive part. If the polynomial `P` has poles at most `B T`, for a natural number `B`, then
the coefficient `c` of `X^e` gives a regular form `c (dτ)^e`. -/
theorem coeff_mem_pluriforms (fg : Algebra.EssFiniteType k K) {P : E[X]}
    (hP : algebraMap E[X] (RatFunc E) P ∈
      posPartSections k (Sum.elim (C ∘ τ) fun _ : Unit ↦ X⁻¹) (monomialPoles Δ τ j) B) (e : ℕ) :
    j (P.coeff e) ∈ pluriforms k (j ∘ τ) e Δ := by
  -- Let `a ≠ 0` be the value of `dτ` on fields `δ` tangent at `O`. Let `φ : E(X) → K(X)` extend `j`
  -- and send `X` to `a X`. It sends `r X^d` to the value of `r (dτ)^d` times `X^d`.
  refine mem_pluriforms_of_jacobian_ne_zero fg (hτ.1.map' j.injective) fun O hO δ tangent ne ↦ ?_
  set a := jacobian δ (j ∘ τ)
  let ψ : E[X] →ₐ[k] K[X] :=
    ((Polynomial.aeval (.C a * .X)).restrictScalars k).comp (Polynomial.mapAlgHom j)
  have coeff (P d) : (ψ P).coeff d = j (P.coeff d) * a ^ d := by
    simp [ψ, ← Polynomial.comp_eq_aeval]
  have nonzero := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ψ fun P Q eq ↦ by
    ext d
    exact j.injective (by simpa [coeff, ne] using congr(($eq).coeff d))
  let φ : RatFunc E →ₐ[k] RatFunc K := mapAlgHom ψ nonzero
  have hφ (P : E[X]) : φ (algebraMap _ _ P) = algebraMap _ _ (ψ P) := by
    simpa using! map_apply_div _ nonzero P 1
  have φ_C (r) : φ (C r) = C (j r) := by simpa [ψ] using hφ (.C r)
  have φ_X : φ X = C a * X := by simpa [ψ] using hφ .X
  -- Test at the Gauss extension `U` of `O` to `K(X)`.
  obtain ⟨U, rfl, divisor : IsDivisorial k U, gauss : U.valuation.IsGaussFamily K fun _ ↦ X⟩ :=
    exists_isDivisorial_isGaussFamily transcendental_X trdeg_le_one hO
  have unit : U.valuation X = 1 := gauss.valuation_eq_one ()
  -- The monomials of regular forms are regular there, so `U` does not lie above the boundary.
  have off : U.comap φ.toRingHom ∉ monomialPoles Δ τ j := by
    rintro ⟨d, r, form, pole : φ _ ∉ U⟩
    have value : C (j r * a ^ d) ∈ U := form _ hO δ tangent
    have eq : φ (C r * X ^ d) = C (j r * a ^ d) * X ^ d := by simp [φ_C, φ_X, mul_pow, mul_assoc]
    exact pole (U.mem_of_valuation_le (by simp [eq, unit]) value)
  -- On extensions `θ` of `δ` the form `dτ ∧ d(1 / (a X))` has the value `-1 / X`.
  obtain ⟨θ, value, log⟩ := exists_logarithmic_derivations_at_gauss gauss K (j ∘ τ)
    fun l ↦ (tangent l).mono id (subset_univ _)
  have inverse : jacobian θ (φ ∘ Sum.elim (C ∘ τ) fun _ ↦ X⁻¹) = -X⁻¹ := by
    have monomial : φ ∘ Sum.elim (C ∘ τ) (fun _ : Unit ↦ X⁻¹) =
        Sum.elim (C ∘ j ∘ τ) fun _ ↦ C a⁻¹ * X ^ (-1 : ℤ) := by
      ext (_ | _) <;> simp [φ_C, φ_X, mul_comm]
    simpa [monomial, a, mul_comm _ X⁻¹, ne] using value a⁻¹ (-1)
  have keeps (i) : IsTangentAt ∅ U (θ i) := (log i).mono nofun RatFunc.adjoin_X.ge
  -- So `T` is zero below `U`, and the image of `P` is regular at `U`. Hence so are its
  -- coefficients.
  have : Algebra.EssFiniteType k (RatFunc K) := fg.trans inferInstance
  have mem : φ (algebraMap _ _ P) ∈ U := map_mem_of_mem_posPartSections
    (hτ.sumElim_ratFunc (mt IsAlgebraic.inv_iff.1 transcendental_X)) divisor off keeps
    (by simp [inverse, unit]) hP
  exact coeff P e ▸ gauss.coeff_mem (by rwa [aeval_X_left_eq_algebraMap, ← hφ]) e

omit [Fintype σ] [DecidableEq σ] in
/-- Let `τ` be a transcendence basis of `E`, `g ≠ 0` and `l > 0`. Then no nonzero derivation of
`E(X)` vanishes on a space that contains `g X^l` and the `g τᵢ X^l`. -/
theorem detectsDerivations_of_mul_pow_mem (ne : g ≠ 0) (pos : 0 < l)
    {V : Submodule k (RatFunc E)} (mem : ∀ a ∈ insert 1 (range τ), C (g * a) * X ^ l ∈ V) :
    V.DetectsDerivations := by
  -- The derivation kills `g X^l` and the ratios `τ i`. They form a transcendence basis.
  intro δ kills
  have term : δ (C g * X ^ l) = 0 := kills (by simpa using mem 1 (.inl rfl))
  have coordinate (i) : δ (C (τ i)) = 0 := by
    have multiple : δ (C (τ i) * (C g * X ^ l)) = 0 :=
      kills (by simpa [mul_assoc, mul_left_comm] using mem _ (.inr ⟨i, rfl⟩))
    rw [δ.leibniz, term] at multiple
    simpa [X_ne_zero, ne] using multiple
  exact derivation_ext
    (hτ.sumElim_ratFunc (transcendental_algebraMap_mul (transcendental_X.pow pos) ne))
    (Sum.rec coordinate fun _ ↦ term)

end Sections

/-- **Effective bigness for forms from a subfield.** Let `j` embed `E` in `K`, and let `τ` be a
transcendence basis of `E`, with `n` members. Call a form *regular* if at each prime divisor of `K`
its values on the vector fields tangent to the boundary `Δ` have no pole. Suppose that
`g (dτ)^l ≠ 0` and its multiples by the `τ i` are regular, and have at most logarithmic poles on
`E`. Then for some `m ≤ ack 6 (n + 3)`, the functions `τ` are algebraic over the field generated by
the quotients of two regular forms `g' (dτ)^m` with `g' ∈ K` (`IsAlgebraicOverFormRatios`). Here
`ack` is Ackermann's function. -/
theorem exists_isAlgebraic_ratios_pluriforms (j : E →ₐ[k] K) (fg : Algebra.EssFiniteType k K)
    (hτ : IsTranscendenceBasis k τ) (ne : g ≠ 0)
    (log : ∀ a ∈ insert 1 (range τ), g * a ∈ pluriforms k τ l univ)
    (regular : ∀ a ∈ insert 1 (range τ), j (g * a) ∈ pluriforms k (j ∘ τ) l Δ) :
    ∃ m ≤ ack 6 (Fintype.card σ + 3), IsAlgebraicOverFormRatios k m Δ (j ∘ τ) := by
  obtain rfl | pos := l.eq_zero_or_pos
  · -- For `l = 0` take `m = 0`: the `τ i` are ratios.
    refine ⟨0, zero_le, fun i ↦ .of_mem ?_⟩
    simpa [ne] using! div_mem_fieldOfRatios (regular _ (.inr ⟨i, rfl⟩)) (regular 1 (.inl rfl))
  -- The field `E(X)` has the coordinates `z = (τ, 1 / X)`.
  let z : σ ⊕ Unit → RatFunc E := Sum.elim (C ∘ τ) fun _ ↦ X⁻¹
  have hz : IsTranscendenceBasis k z :=
    hτ.sumElim_ratFunc (mt IsAlgebraic.inv_iff.1 transcendental_X)
  have fg' : Algebra.EssFiniteType k (RatFunc E) := (fg.of_algHom j).trans inferInstance
  -- The boundary `Γ` consists of the poles of the monomials of regular forms. The monomials
  -- `g (1, τ) X^l` are logarithmic forms with poles in `Γ`. So they are sections of `l T`, and
  -- they make this system big. So is `|B T|` for a bounded `B`.
  let Γ := monomialPoles Δ τ j
  have logarithmic (a) (ha : a ∈ insert 1 (range τ)) :
      C (g * a) * X ^ l ∈ pluriforms k z l univ := by
    simpa using! map_div_mem_pluriforms (IsScalarTower.toAlgHom k E (RatFunc E)) fg' hτ
      (log a ha) X⁻¹
  have big : (posPartSections k z Γ l).DetectsDerivations :=
    detectsDerivations_of_mul_pow_mem hτ ne pos fun a ha ↦
      mem_posPartSections fg' hz (logarithmic a ha) fun V pole ↦ ⟨l, _, regular a ha, pole⟩
  let B := ack 6 (Fintype.card σ + 2)
  have bounded : (posPartSections k z Γ B).DetectsDerivations := by
    simpa only [Fintype.card_sum, Fintype.card_unit] using
      detectsDerivations_sections_ack fg' hz big
  -- Its sections are sums of monomials of regular forms of weight at most `B`. So a derivation that
  -- kills these monomials is zero, and they give a weight `d B` with `d ≤ B`.
  obtain ⟨d, le, moduli⟩ : ∃ d ≤ B, IsAlgebraicOverFormRatios k (d * B) Δ (j ∘ τ) := by
    refine exists_isAlgebraicOverFormRatios_of_forall_derivation j fun ε kills ↦
      bounded ε fun f hf ↦ ?_
    obtain ⟨P, degree, rfl⟩ := exists_natDegree_le_of_mem_posPartSections hτ hf
    rw [P.as_sum_support_C_mul_X_pow, map_sum]
    refine sum_mem fun e he ↦ ?_
    simpa using! kills e ((P.le_natDegree_of_mem_supp e he).trans degree) _
      (coeff_mem_pluriforms hτ fg hf e)
  have product : d * B ≤ ack 6 (Fintype.card σ + 3) :=
    (GrowthScale.ackermann 5 (by norm_num)).mul_le le le_rfl
  exact ⟨d * B, product, moduli⟩

end FunctionField
