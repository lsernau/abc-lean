import Lib.Modular.Functions.Basic
import Lib.Modular.Functions.Fricke
import Lib.Valuation.IntegralClosure.Basic

/-!
# Modular forms of level `N` over `ℤ`

This file defines when a modular form of level `N` is defined over `ℤ`, in terms of its
`q`-expansions. A form of weight `k` is here a family of holomorphic functions `f Y` on `ℍ`,
meromorphic at `∞` and indexed by `Y ∈ M₂(ℤ / N)`, with `f (γ Y) (γ τ) = (c τ + d) ^ k f Y τ` for
`γ ∈ SL(2, ℤ)`. It is *arithmetic* (`IsArithmeticForm`) if its coefficients lie in `ℤ[ζ_N]` and
`ζ_N ↦ ζ_N ^ s` takes the expansion of `f Y` to that of `f (diag(s, 1) Y)`. Examples are the
monomials in `E₄`, `E₆`, `Δ` and, after clearing denominators, the values of `℘` at `N`-torsion
points (`torsionForm`).

The arithmetic forms of weight zero, or arithmetic modular functions, make a ring
`arithmeticForms N 0`. The indices include the singular matrices; classically (not proved here) the
factor of this ring on `GL(2, ℤ / N)` is the ring of the modular functions over `ℤ` on the canonical
model of `Y(N)`. The values at `τ` of an arithmetic modular function are integral over `ℤ[j τ]`
(`IsArithmeticForm.apply_mem`), as `ℤ[ζ_N]` lies in every valuation subring of `ℂ`. The files
`Duality`, `Family` and `Hecke` of this folder build on these definitions; then come
`Specialization`, which reads `Family`, and `Igusa`.

Reference: Shimura, Introduction to the Arithmetic Theory of Automorphic Functions, 1971, ch. 6.
-/

open UpperHalfPlane ModularForm Matrix Finset SetLike
open ProfiniteInt (isUnit_cyclotomic)
open ZMod (stdAddChar)
open scoped MatrixGroups LaurentSeries

namespace Modular

variable {N : ℕ} {k : ℤ} {f : MatMod N → QSeriesFunction N}

/-! ### Forms indexed by matrices -/

/-- `SL(2, ℤ / N)` acts on the `2 × 2` matrices modulo `N` by left multiplication. -/
instance : MulAction SL(2, ZMod N) (MatMod N) := .compHom _ SpecialLinearGroup.coeMonoidHom

/-- The transformation law of a form of weight `k` indexed by matrices:
`f (g Y) (g τ) = (c τ + d) ^ k f Y τ`, where `(c, d)` is the bottom row of `g`. -/
theorem apply_smul_of_mem_forms (hf : f ∈ forms N (MatMod N) k) (g : SL(2, ℤ))
    (Y : MatMod N) (τ : ℍ) :
    f (reduce N g * Y) (g • τ) = denom g τ ^ k * f Y τ :=
  hf g Y τ

variable [NeZero N]

/-- The transformation law inside a sum over the indices: pairing the values of `f` at `g τ` with
`K` is, up to the factor of automorphy, pairing its values at `τ` with `Y ↦ K (g Y)`. -/
theorem sum_apply_smul_mul (hf : f ∈ forms N (MatMod N) k) (g : SL(2, ℤ)) (τ : ℍ)
    (K : MatMod N → ℂ) :
    ∑ Y, f Y (g • τ) * K Y = denom g τ ^ k * ∑ Y, f Y τ * K (reduce N g * Y) := by
  have permutes : Function.Bijective fun Y : MatMod N => reduce N g * Y :=
    MulAction.bijective (g : SL(2, ZMod N))
  rw [← permutes.sum_comp, mul_sum]
  simp only [apply_smul_of_mem_forms hf, mul_assoc]

/-- A form of even weight satisfies `f (-Y) = f Y`, because `-1 ∈ SL(2, ℤ)` acts trivially on
`ℍ`. -/
theorem apply_neg_of_mem_forms (hf : f ∈ forms N (MatMod N) k) (hk : Even k) (Y : MatMod N) :
    f (-Y) = f Y := by
  ext τ
  simpa [denom, hk.neg_one_zpow] using apply_smul_of_mem_forms hf (-1) Y τ

/-! ### Arithmetic forms -/

/-- An arithmetic form of weight `k`, that is, a form defined over `ℤ`: its coefficients lie in
`ℤ[ζ_N]`, and the automorphism `ζ_N ↦ ζ_N ^ s` permutes its members through `Y ↦ diag(s, 1) Y`. The
model is the family of the values of `℘` at the `N`-torsion points `Y v` (`torsionForm`). -/
structure IsArithmeticForm (k : ℤ) (f : MatMod N → QSeriesFunction N) : Prop where
  /-- The family transforms under `SL(2, ℤ)` with weight `k`. -/
  mem_forms : f ∈ forms N (MatMod N) k
  /-- The expansion of each member has its coefficients in `ℤ[ζ_N]`. -/
  mem_coeffSubring (Y : MatMod N) :
      (f Y).series ∈ coeffSubring (cyclotomicIntegers N)
  /-- Applying `σ` to the coefficients of `f Y` gives the expansion of `f (diag(s, 1) Y)`, where
  `σ ζ_N = ζ_N ^ s` (`cyclotomicMatrix`). -/
  isConjugate (σ : ℂ ≃+* ℂ) (Y : MatMod N) : (f Y).IsConjugate σ (f (cyclotomicMatrix N σ * Y))

variable (N) in
/-- The additive group of the arithmetic forms (`IsArithmeticForm`) of level `N` and weight `k`. For
`k = 0` it is a ring, of the arithmetic modular functions or modular functions over `ℤ`. Classically
its factor on the invertible indices is the ring of the functions over `ℤ` on the canonical model of
`Y(N)`. -/
def arithmeticForms (k : ℤ) : AddSubgroup (MatMod N → QSeriesFunction N) where
  carrier := {f | IsArithmeticForm k f}
  add_mem' := fun ⟨form, mem, conj⟩ ⟨form', mem', conj'⟩ =>
    ⟨add_mem form form', fun Y => add_mem (mem Y) (mem' Y),
      fun σ Y => (conj σ Y).add (conj' σ Y)⟩
  zero_mem' := ⟨zero_mem _, fun _ => zero_mem _, fun _ _ => map_zero _⟩
  neg_mem' := fun ⟨form, mem, conj⟩ =>
    ⟨neg_mem form, fun Y => neg_mem (mem Y), fun σ Y => (map_neg ..).trans congr(-$(conj σ Y))⟩

/-- A product of arithmetic forms is arithmetic, and the weights add. -/
instance : GradedMonoid (arithmeticForms N) where
  one_mem := ⟨one_mem_graded _, fun _ => one_mem _, fun _ _ => map_one _⟩
  mul_mem := fun _ _ _ _ ⟨form, mem, conj⟩ ⟨form', mem', conj'⟩ =>
    ⟨mul_mem_graded form form', fun Y => mul_mem (mem Y) (mem' Y),
      fun σ Y => (conj σ Y).mul (conj' σ Y)⟩

variable (N) in
/-- The matrix `diag(s, 1)` through which `σ` permutes the members of a form is invertible. -/
theorem isUnit_cyclotomicMatrix (σ : ℂ ≃+* ℂ) : IsUnit (cyclotomicMatrix N σ) := by
  simp [isUnit_iff_isUnit_det, (isUnit_cyclotomic σ).map]

/-- An arithmetic form stays arithmetic if its members are replaced by zero outside a set of
matrices that is stable under left multiplication by `GL(2, ℤ / N)`. -/
theorem IsArithmeticForm.ite_zero (hf : IsArithmeticForm k f) (P : MatMod N → Prop)
    [DecidablePred P] (hP : ∀ g Y, IsUnit g → (P (g * Y) ↔ P Y)) :
    IsArithmeticForm k fun Y => if P Y then f Y else 0 where
  mem_forms g Y τ := by
    have stable : P ((g : SL(2, ZMod N)) • Y) ↔ P Y := hP _ Y (isUnit_reduce N g)
    by_cases h : P Y <;> simp [stable, h, hf.mem_forms g Y τ, -ModularGroup.sl_moeb]
  mem_coeffSubring Y := by
    by_cases h : P Y <;> simp [h, hf.mem_coeffSubring]
  isConjugate σ Y := by
    simp only [hP _ Y (isUnit_cyclotomicMatrix N σ)]
    split_ifs
    · exact hf.isConjugate σ Y
    · exact map_zero _

omit [NeZero N] in
/-- Left multiplication by an invertible matrix does not change the kernel of a matrix. -/
theorem mul_mulVec_eq_zero_iff (v : Fin 2 → ZMod N) (g Y : MatMod N) (hg : IsUnit g) :
    (g * Y) *ᵥ v = 0 ↔ Y *ᵥ v = 0 := by
  rw [← mulVec_mulVec, (mulVec_injective_of_isUnit hg).eq_iff' (mulVec_zero _)]

/-- If `f` is an arithmetic form, so is `Y ↦ f (Y W)` for every matrix `W`, invertible or not. -/
theorem IsArithmeticForm.comp_mul_right (hf : IsArithmeticForm k f) (W : MatMod N) :
    IsArithmeticForm k fun Y => f (Y * W) where
  mem_forms g Y τ := (mul_assoc _ Y W ▸ apply_smul_of_mem_forms hf.mem_forms g (Y * W) τ :)
  mem_coeffSubring _ := hf.mem_coeffSubring _
  isConjugate σ Y := mul_assoc _ Y W ▸ hf.isConjugate σ _

open QSeriesFunction in
/-- **Change of level.** For `N ∣ L` an arithmetic form of level `N` is one of level `L`: reduce the
index modulo `N`. -/
theorem IsArithmeticForm.exists_of_dvd (hf : IsArithmeticForm k f) {L : ℕ} [NeZero L]
    (dvd : N ∣ L) : ∃ F ∈ arithmeticForms L k,
      ∀ Y, ⇑(F Y) = f ((ZMod.castHom dvd (ZMod N)).mapMatrix Y) := by
  -- For `L = N d` we have `q_N = q_L ^ d`, and `ζ_N` is an `L`-th root of unity.
  let π := ZMod.castHom dvd (ZMod N)
  obtain ⟨d, rfl⟩ := id dvd
  have := NeZero.mk (right_ne_zero_of_mul (NeZero.ne (N * d)))
  have expansion (φ : QSeriesFunction N) : HasQExpansion (N * d) φ (.substXPow d φ.series) :=
    (hasQExpansion_substXPow_iff rfl).2 φ.hasQExpansion
  have le : cyclotomicIntegers N ≤ cyclotomicIntegers (N * d) :=
    Algebra.adjoin_mono fun z (root : z ^ N = 1) => by simp [pow_mul, root]
  refine ⟨fun Y => (expansion (f (π.mapMatrix Y))).toQSeriesFunction,
    ⟨fun g Y τ => ?law, fun Y => ?integral, fun σ Y => ?conjugate⟩,
    fun _ => coe_toQSeriesFunction _⟩
  case law =>
    simp only [coe_toQSeriesFunction]
    rw [← apply_smul_of_mem_forms hf.mem_forms, ← mapMatrix_reduce dvd, ← map_mul]
    rfl
  case integral => exact substXPow_mem_coeffSubring d fun n => le (hf.mem_coeffSubring _ n)
  case conjugate =>
    -- Both exponents are reductions of the cyclotomic character of `σ`.
    have diagonal : π.mapMatrix (cyclotomicMatrix _ σ) = cyclotomicMatrix N σ := by
      simp [← Matrix.ext_iff, π, ← ProfiniteInt.castHom_reduce dvd, -ZMod.castHom_apply]
    rw [map_mul, diagonal]
    exact (LaurentSeries.mapRingHom_substXPow ..).trans (congrArg _ (hf.isConjugate σ _))

/-- The expansions of an arithmetic form have their coefficients in every valuation subring `O` of
`ℂ`. -/
theorem IsArithmeticForm.mem_coeffSubring_valuationSubring (hf : IsArithmeticForm k f)
    (O : ValuationSubring ℂ) (Y : MatMod N) : (f Y).series ∈ coeffSubring O.toSubring :=
  fun n => cyclotomicIntegers_le O (hf.mem_coeffSubring Y n)

/-- The restriction of an arithmetic form to the indices in `SL(2, ℤ / N)` is a form. -/
theorem IsArithmeticForm.coe_mem_forms (hf : IsArithmeticForm k f) :
    (fun g => f g.1) ∈ forms N SL(2, ZMod N) k :=
  fun γ g => hf.mem_forms γ g.1

/-- The family all of whose members are `E₄ ^ a E₆ ^ b Δ ^ n` is an arithmetic form of weight
`4 a + 6 b + 12 n`. -/
theorem levelOneMonomial_mem_arithmeticForms (a b : ℕ) (n : ℤ) :
    (fun _ => levelOneMonomial N a b n) ∈ arithmeticForms N (4 * a + 6 * b + 12 * n) where
  mem_forms := levelOneMonomial_mem_forms a b n
  mem_coeffSubring _ := levelOneMonomial_mem_coeffSubring _
  isConjugate _ _ := mapRingHom_levelOneMonomial ..

/-- The family all of whose members are `j` is an arithmetic form of weight zero. -/
theorem jFunction_mem_arithmeticForms : (fun _ => jFunction N) ∈ arithmeticForms N 0 :=
  levelOneMonomial_mem_arithmeticForms 3 0 (-1)

/-- The family whose member at `Y` is the value of `℘ / (2 π) ^ 2` for the lattice `ℤ + ℤ τ` at the
`N`-torsion point with index `Y v`, multiplied by `(6 N) ^ 2` to clear the denominators of the
coefficients. The member is zero if `Y v = 0`. -/
noncomputable def torsionForm (v : Fin 2 → ZMod N) (Y : MatMod N) : QSeriesFunction N :=
  (6 * N : ℂ) ^ 2 • (hasQExpansion_torsionValue (Y *ᵥ v)).toQSeriesFunction

@[simp] theorem torsionForm_apply (v : Fin 2 → ZMod N) (Y : MatMod N) (τ : ℍ) :
    torsionForm v Y τ = (6 * N) ^ 2 * torsionValue N (Y *ᵥ v) τ := (rfl)

/-- The values of `℘` at the torsion points `Y v`, normalised as in `torsionForm`, make an
arithmetic form of weight two. -/
theorem torsionForm_mem_arithmeticForms (v : Fin 2 → ZMod N) :
    torsionForm v ∈ arithmeticForms N 2 := by
  -- The coefficients come from those of two Eisenstein series. They lie in `ℤ[ζ_N]`, and an
  -- automorphism `σ` takes them to those of the torsion point `diag(s, 1) Y v`.
  have coeff_eq (Y) (n : ℤ) : (torsionForm v Y).series.coeff n = if n < 0 then 0 else
      (6 * N) ^ 2 * (eisensteinCoeff (Y *ᵥ v) n.natAbs - eisensteinCoeff (N := N) 0 n.natAbs) := by
    simp [torsionForm, PowerSeries.coeff_coe, -mulVec_fin_two]
  have law (g : SL(2, ℤ)) (Y τ) :
      torsionForm v (reduce N g * Y) (g • τ) = denom g τ ^ (2 : ℤ) * torsionForm v Y τ := by
    simp only [torsionForm_apply, ← mulVec_mulVec, torsionValue_smul, zpow_ofNat, mul_left_comm]
  refine ⟨law, fun Y n => ?_, fun σ Y => ?_⟩
  · simp [coeff_eq, ite_mem, mul_sub, sub_mem, mul_eisensteinCoeff_mem_cyclotomicIntegers]
  · ext n
    simp [coeff_eq, apply_ite σ, map_eisensteinCoeff, map_ofNat, -mulVec_fin_two, -cons_mul,
      -cons_mulVec]

/-- **Arithmetic forms separate level structures up to sign.** If `Z ≠ ± Y`, there is an arithmetic
form `f` of even weight `2 k ≥ 0` with `f Y τ ≠ f Z τ` for all `τ ∈ ℍ`. -/
theorem exists_mem_arithmeticForms_ne {Y Z : MatMod N} (ne : ¬(Z = Y ∨ Z = -Y)) :
    ∃ k : ℕ, ∃ f ∈ arithmeticForms N (2 * k), ∀ τ, f Y τ ≠ f Z τ := by
  -- Otherwise each form `f` has `f Y τ = f Z τ` for some `τ`. We show `Z v = ± Y v` for all `v`.
  by_contra! value_eq
  -- The indicator function of `W v = 0`, of weight zero, shows that the kernels are equal.
  have kernel (v) : Z *ᵥ v = 0 ↔ Y *ᵥ v = 0 := by
    let f (W : MatMod N) : QSeriesFunction N := if W *ᵥ v = 0 then 1 else 0
    have hf : IsArithmeticForm 0 f :=
      .ite_zero (one_mem_graded (arithmeticForms N)) _ (mul_mulVec_eq_zero_iff v)
    obtain ⟨τ, same : f Y τ = f Z τ⟩ := value_eq 0 f hf
    by_cases hY : Y *ᵥ v = 0 <;> by_cases hZ : Z *ᵥ v = 0 <;> simp_all [f, -mulVec_fin_two]
  -- For `Z v, Y v ≠ 0`, the function `℘` determines the point up to sign: `Z v = ± Y v`.
  refine ne (eq_or_eq_neg_of_mulVec kernel fun v hZ hY => ?_)
  obtain ⟨τ, eq⟩ : ∃ τ, torsionValue N (Y *ᵥ v) τ = torsionValue N (Z *ᵥ v) τ := by
    simpa [NeZero.ne N] using value_eq 1 _ (torsionForm_mem_arithmeticForms v)
  exact (torsionValue_eq_iff hZ hY).1 eq.symm

/-! ### Weight zero -/

/-- An arithmetic form times a monomial `E₄ ^ a E₆ ^ b / Δ ^ n` of the opposite weight is an
arithmetic modular function. -/
theorem IsArithmeticForm.exists_apply_eq_mul_div (hf : IsArithmeticForm k f) (a b n : ℕ)
    (weight : 4 * a + 6 * b + k = 12 * n) : ∃ F ∈ arithmeticForms N 0,
      ∀ Y τ, F Y τ = E₄ τ ^ a * E₆ τ ^ b * f Y τ / discriminant τ ^ n := by
  refine ⟨(fun _ => levelOneMonomial N a b (-n)) * f, ?_, by simp [field]⟩
  convert mul_mem_graded (levelOneMonomial_mem_arithmeticForms a b (-n)) hf using 2
  omega

/-- The family of constants `ζ_N ^ det Y` is an arithmetic form of weight zero. -/
theorem stdAddChar_det_mem_arithmeticForms :
    (fun Y => algebraMap ℂ _ (stdAddChar Y.det)) ∈ arithmeticForms N 0 where
  mem_forms := mem_forms_zero.2 fun g Y _ =>
    congrArg stdAddChar (show (reduce N g * Y).det = Y.det by simp [det_reduce])
  mem_coeffSubring Y := by
    simpa using single_mem_coeffSubring 0 (stdAddChar_mem_cyclotomicIntegers _)
  isConjugate σ Y := by simp [QSeriesFunction.IsConjugate, map_stdAddChar, -cons_mul]

/-- An arithmetic form of weight zero satisfies `f (g Y) (g τ) = f Y τ` for `g ∈ SL(2, ℤ)`. -/
theorem IsArithmeticForm.apply_smul (hf : IsArithmeticForm 0 f) (Y : MatMod N) (g : SL(2, ℤ))
    (τ : ℍ) : f (reduce N g * Y) (g • τ) = f Y τ :=
  mem_forms_zero.1 hf.mem_forms g Y τ

/-- **Integrality over `ℤ[j]`.** A valuation subring of `ℂ` that contains `j τ` contains the values
`f Y τ` of every arithmetic form `f` of weight zero. -/
theorem IsArithmeticForm.apply_mem (hf : IsArithmeticForm 0 f) (Y : MatMod N) {τ : ℍ}
    {O : ValuationSubring ℂ} (hj : jInvariant τ ∈ O) : f Y τ ∈ O :=
  apply_mem_of_mem_forms hf.mem_forms (hf.mem_coeffSubring_valuationSubring O) hj Y

end Modular
