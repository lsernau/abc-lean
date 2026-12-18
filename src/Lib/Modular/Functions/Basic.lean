import Lib.Group.Translation
import Lib.Modular.Expansions.JInvariant
import Lib.Modular.Hecke.IntegerMatrix
import Lib.Valuation.Basic
import Lib.Valuation.Polynomial.Basic
import Lib.Valuation.Polynomial.Symmetric

/-!
# Modular forms and functions of level `N`

This file relates the values of a modular function to the coefficients of its `q`-expansions. A form
of level `N` and weight `k` (`forms`) is a family `f i` of holomorphic functions on `ℍ`, each a
Laurent series in `q = exp (2 π i τ / N)`, that `SL(2, ℤ)` permutes, up to the factor
`(c τ + d) ^ k`, through an action of `SL(2, ℤ / N)` on the indices. The basic example is a
function on `Y(N)` with all its translates. An expansion is *over* a valuation ring `O ⊆ ℂ` if all
its coefficients lie in `O`.

Let the index set be finite. A form of weight zero with expansions over `O`, and poles of order at
most that of `j ^ a`, has values of size at most `max 1 |j| ^ a`
(`valuation_apply_le_max_jInvariant_pow`); so they lie in `O` where `j` does
(`apply_mem_of_mem_forms`). In weight zero, an automorphism of `ℂ` that carries `j τ` to `j τ'` acts
on values as on coefficients, up to a change of index and of `τ` to `τ'`
(`exists_sheet_map_apply_eq_of_isConjugate`). Both hold because the symmetric functions of the `f i`
are polynomials in `j`. They are the basis of the theory of forms over `ℤ` in
`Lib.Modular.Forms.Arithmetic`.

Reference: Shimura, Introduction to the Arithmetic Theory of Automorphic Functions, 1971, ch. 6;
Lang, Elliptic Functions, 1973, ch. 5, 6.
-/

open UpperHalfPlane Polynomial Finset LaurentSeries
open Matrix.SpecialLinearGroup (translation)
open scoped MatrixGroups

namespace Modular

variable {N a : ℕ} {ι : Type*} [MulAction SL(2, ZMod N) ι] {k : ℤ} {f : ι → QSeriesFunction N}
  {τ τ' : ℍ} {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ}

variable (N ι) in
/-- The vector-valued weakly holomorphic modular forms of level `N` and weight `k`: the families of
functions with a `q`-expansion such that `f (γ • i) (γ • τ) = (c τ + d) ^ k * f i τ` for all `γ` in
`SL(2, ℤ)`. -/
def forms (k : ℤ) : Submodule ℂ (ι → QSeriesFunction N) where
  carrier := {f
    | ∀ (γ : SL(2, ℤ)) i τ, f ((γ : SL(2, ZMod N)) • i) (γ • τ) = denom γ τ ^ k * f i τ}
  add_mem' hf hf' γ i τ := congr($(hf γ i τ) + $(hf' γ i τ)).trans (mul_add ..).symm
  zero_mem' _ _ _ := (mul_zero _).symm
  smul_mem' c _ hf γ i τ := congr(c * $(hf γ i τ)).trans (mul_left_comm ..)

instance : SetLike.GradedMonoid (forms N ι) where
  one_mem _ _ _ := (one_mul _).symm
  mul_mem _ _ _ _ hf hf' γ i τ := congr($(hf γ i τ) * $(hf' γ i τ)).trans <| by
    simp [zpow_add₀, denom_ne_zero, mul_mul_mul_comm]

/-- A form of weight zero is a family that `SL(2, ℤ)` permutes. For `ι = SL(2, ℤ / N)` it is a
function on `Y(N)` listed with all its translates, called its sheets. -/
theorem mem_forms_zero : f ∈ forms N ι 0 ↔
    ∀ (γ : SL(2, ℤ)) i τ, f ((γ : SL(2, ZMod N)) • i) (γ • τ) = f i τ :=
  forall₃_congr fun _ _ _ => by rw [zpow_zero, one_mul]

/-- The elementary symmetric functions of the members of a form of weight zero are invariant under
`SL(2, ℤ)`. -/
theorem sum_prod_apply_smul [Fintype ι] (hf : f ∈ forms N ι 0) (l : ℕ) (γ : SL(2, ℤ)) (τ : ℍ) :
    (∑ t ∈ powersetCard l univ, ∏ i ∈ t, f i) (γ • τ) =
      (∑ t ∈ powersetCard l univ, ∏ i ∈ t, f i) τ := by
  -- Write `f i τ = f (γ • i) (γ • τ)`. The element `γ` permutes the subsets `t` of size `l`.
  simpa [← mem_forms_zero.1 hf γ _ τ] using
    (sum_equiv (MulAction.toPerm (γ : SL(2, ZMod N))).finsetCongr (by simp) (by simp)).symm

/-- The product of the members of a form of weight zero is invariant under `SL(2, ℤ)`. -/
theorem prod_apply_smul [Fintype ι] (hf : f ∈ forms N ι 0) (γ : SL(2, ℤ)) (τ : ℍ) :
    (∏ i, f i) (γ • τ) = (∏ i, f i) τ := by
  simpa only [powersetCard_self, sum_singleton] using sum_prod_apply_smul hf #(univ : Finset ι) γ τ

section

variable [NeZero N]

/-- The constant family `E₄ ^ a E₆ ^ b Δ ^ n` is a form of weight `4 a + 6 b + 12 n`. -/
theorem levelOneMonomial_mem_forms (a b : ℕ) (n : ℤ) :
    (fun _ => levelOneMonomial N a b n) ∈ forms N ι (4 * a + 6 * b + 12 * n) := fun g _ τ => by
  simp only [levelOneMonomial_apply, levelOne_smul, discriminant_smul, mul_zpow, zpow_mul,
    zpow_natCast, zpow_add₀ (denom_ne_zero g τ), zpow_ofNat]
  ring

/-- The transformation law under the translation `g = !![1, b; 0, 1]`, on coefficients: the `m`-th
coefficient of `f i` is `exp (2 π i b m / N)` times that of `f (g • i)`. -/
theorem coeff_series_eq_stdAddChar_mul (hf : f ∈ forms N ι k) (b : ZMod N) (i : ι) (m : ℤ) :
    (f i).series.coeff m =
      ZMod.stdAddChar (b * m : ZMod N) * (f (translation b • i)).series.coeff m := by
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
  have power : translation (b : ZMod N) = (ModularGroup.T ^ b : SL(2, ℤ)) :=
    Subtype.ext (by simp [ModularGroup.coe_T_zpow, ← Matrix.ext_iff, -map_zpow])
  refine (f _).hasQExpansion.coeff_eq_of_T_zpow_smul (f i).hasQExpansion (fun τ => ?_) m
  simpa [power, ModularGroup.coe_T_zpow, ModularGroup.denom_apply, -map_zpow] using
    hf (ModularGroup.T ^ b) i τ

/-! ### Integrality -/

variable [Fintype ι] (hf : f ∈ forms N ι 0) (mem : ∀ i, (f i).series ∈ coeffSubring O.toSubring)
  (pole_le : ∀ i, (-(a * N) : ℤ) ≤ (f i).series.orderTop)
include hf mem pole_le

/-- **Integrality.** Let the expansions of a form `f` of weight zero, with a finite index set, have
coefficients in the valuation ring `O` and poles of order at most `a N`, which is that of `j ^ a`.
Then `|f i τ| ≤ max 1 |j τ| ^ a` in the valuation of `O`. -/
theorem valuation_apply_le_max_jInvariant_pow (i : ι) (τ : ℍ) :
    O.valuation (f i τ) ≤ max 1 (O.valuation (jInvariant τ)) ^ a := by
  -- It suffices to bound the elementary symmetric functions `e` of the members. They are invariant
  -- and have expansions over `O`, so they are polynomials in `j` over `O`.
  refine (O.valuation.forall_le_iff_map_esymm_le (s := univ.val.map (f · τ))).2 (fun l => ?_) _
    (by simp)
  let e := ∑ t ∈ powersetCard l univ, ∏ i ∈ t, f i
  have e_pole : (-(l * a * N : ℕ) : ℤ) ≤ e.series.orderTop := by
    simp only [e, map_sum, map_prod]
    exact (HahnSeries.addVal ℤ ℂ).map_le_sum fun t ht =>
      le_orderTop_prod (fun i _ => pole_le i) (by simp [(mem_powersetCard.1 ht).2, mul_assoc])
  have e_mem : e ∈ (coeffSubring O.toSubring).comap QSeriesFunction.series :=
    sum_mem fun t _ => prod_mem fun i _ => mem i
  obtain ⟨P, degree_le, P_mem, e_eq : e = _⟩ :=
    exists_eq_aeval_jFunction (S := O.toAddSubgroup) (sum_prod_apply_smul hf l) e_pole
      fun n _ => e_mem n
  calc _ = O.valuation (e τ) := by simp [e, esymm_map_val]
    _ = O.valuation (P.eval (jInvariant τ)) := by simp [e_eq]
    _ ≤ max 1 (O.valuation (jInvariant τ)) ^ (l * a) :=
      O.valuation.map_eval_le_pow (fun i => (O.valuation_le_one_iff _).2 (P_mem i))
        (by simpa [NeZero.pos] using degree_le) _
    _ = _ := pow_mul' ..

/-- Let a form `f` of weight zero, with a finite index set, have expansions over `O`, with poles of
order at most that of `j ^ a`. If `s ∈ O` is a denominator of `j τ`, then `s ^ a` is a denominator
of every value `f i τ`. -/
theorem pow_mul_apply_mem_valuationSubring {s : ℂ} (hs : s ∈ O) (hsj : s * jInvariant τ ∈ O)
    (i : ι) : s ^ a * f i τ ∈ O := by
  rw [← O.valuation_le_one_iff] at hs hsj ⊢
  grw [map_mul, map_pow, valuation_apply_le_max_jInvariant_pow hf mem pole_le, ← mul_pow, mul_max,
    mul_one, ← map_mul]
  exact pow_le_one₀ zero_le (max_le hs hsj)

omit pole_le in
/-- A form of weight zero with a finite index set and expansions over `O` takes values in `O` at
every point where `j` does. -/
theorem apply_mem_of_mem_forms (hj : jInvariant τ ∈ O) (i : ι) : f i τ ∈ O := by
  obtain ⟨a, pole_le⟩ := exists_neg_le_orderTop_of_finite fun i => (f i).series
  simpa using pow_mul_apply_mem_valuationSubring (a := a) hf mem
    (fun i => le_orderTop_mono (pole_le i) (by nlinarith [NeZero.pos N])) O.one_mem (by simpa) i

end

/-! ### Conjugation -/

/-- The `q`-expansion of `F'` results from that of `F` by applying the automorphism `σ` of `ℂ` to
each coefficient. -/
def QSeriesFunction.IsConjugate (F : QSeriesFunction N) (σ : ℂ ≃+* ℂ) (F' : QSeriesFunction N) :
    Prop :=
  mapRingHom (σ : ℂ →+* ℂ) F.series = F'.series

section

variable {F F' G G' : QSeriesFunction N} (hF : F.IsConjugate σ F') (hG : G.IsConjugate σ G')
include hF

/-- Conjugacy read at the `n`-th coefficient. -/
theorem QSeriesFunction.IsConjugate.map_coeff (n : ℤ) :
    σ (F.series.coeff n) = F'.series.coeff n := congr(($hF).coeff n)

include hG

theorem QSeriesFunction.IsConjugate.add :
    (F + G).IsConjugate σ (F' + G') := (map_add ..).trans congr($hF + $hG)

theorem QSeriesFunction.IsConjugate.mul :
    (F * G).IsConjugate σ (F' * G') := (map_mul ..).trans congr($hF * $hG)

end

/-- Let `F` be invariant under `SL(2, ℤ)`, and let the `q`-expansion of `F'` result from that of `F`
by applying the automorphism `σ` of `ℂ` to each coefficient. If `σ (j τ) = j τ'`, then
`σ (F τ) = F' τ'`. -/
theorem QSeriesFunction.IsConjugate.map_apply [NeZero N] {F F' : QSeriesFunction N}
    (conj : F.IsConjugate σ F') (invariant : ∀ (γ : SL(2, ℤ)) τ, F (γ • τ) = F τ)
    (hj : σ (jInvariant τ) = jInvariant τ') : σ (F τ) = F' τ' := by
  -- `F` is a polynomial `Q(j)`, and then `F'` is `Q^σ(j)`.
  obtain ⟨A, pole_le⟩ := exists_neg_le_orderTop F.series
  obtain ⟨Q, -, -, rfl⟩ := exists_eq_aeval_jFunction (S := ⊤) invariant pole_le fun _ _ => trivial
  -- `σ` fixes the expansion of `j`, whose coefficients are integers.
  obtain rfl : (Q.map (σ : ℂ →+* ℂ)).aeval (jFunction N) = F' := by
    refine QSeriesFunction.series_injective (.trans ?_ conj)
    simp [aeval_eq_sum_range, smul_eq_algebraMap_mul, mapRingHom_algebraMap, jFunction,
      mapRingHom_levelOneMonomial]
  simp [eval_eq_sum_range, hj]

/-- If two finite families of complex characters of a monoid have the same sum, then every character
of the first occurs in the second. This follows from the linear independence of characters. -/
theorem _root_.MonoidHom.exists_eq_of_sum_eq {A ι : Type*} [Monoid A] {s : Finset ι}
    {χ ψ : ι → A →* ℂ}
    (sum_eq : ∀ a, ∑ i ∈ s, χ i a = ∑ i ∈ s, ψ i a) {i : ι} (hi : i ∈ s) : ∃ j ∈ s, ψ j = χ i := by
  classical
  have count : ∑ k ∈ s, Finsupp.single (χ k) (1 : ℂ) = ∑ k ∈ s, Finsupp.single (ψ k) 1 :=
    linearIndependent_monoidHom A ℂ (funext fun a => by simpa using sum_eq a)
  have occurs : (∑ k ∈ s, Finsupp.single (χ k) (1 : ℂ)) (χ i) ≠ 0 := by
    simpa [Finsupp.single_apply] using ⟨i, hi, rfl⟩
  simpa [count, Finsupp.single_apply] using occurs

/-- **Conjugation of values.** Let the automorphism `σ` of `ℂ` carry `j τ` to `j τ'`, and let `ι` be
a finite set with an action of `SL(2, ℤ / N)`. For every `i ∈ ι` there is one `i' ∈ ι` such that
`σ (f i τ) = f' i' τ'` for all families `f` of functions indexed by `ι` that `SL(2, ℤ)` permutes,
where `f'` is the family obtained by applying `σ` to the coefficients of `f`. The members of such a
family are called its sheets. -/
theorem exists_sheet_map_apply_eq_of_isConjugate [NeZero N] [Fintype ι]
    (hj : σ (jInvariant τ) = jInvariant τ') (i : ι) : ∃ i' : ι, ∀ f ∈ forms N ι 0,
      ∀ f' : ι → QSeriesFunction N, (∀ i, (f i).IsConjugate σ (f' i)) → σ (f i τ) = f' i' τ' := by
  -- The values are characters of the monoid of conjugate pairs, and their sum has level one.
  let pairs : Submonoid ((ι → QSeriesFunction N) × (ι → QSeriesFunction N)) :=
    { carrier :=
        {x | x.1 ∈ SetLike.GradeZero.submonoid (forms N ι) ∧ ∀ i, (x.1 i).IsConjugate σ (x.2 i)}
      mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, fun i => (hx.2 i).mul (hy.2 i)⟩
      one_mem' := ⟨one_mem _, fun _ => map_one _⟩ }
  let χ (i) : pairs →* ℂ := ⟨⟨fun x => σ (x.1.1 i τ), map_one σ⟩, fun _ _ => map_mul σ _ _⟩
  let ψ (i) : pairs →* ℂ := ⟨⟨fun x => x.1.2 i τ', rfl⟩, fun _ _ => rfl⟩
  have trace (x : pairs) : σ ((∑ i, x.1.1 i) τ) = (∑ i, x.1.2 i) τ' := by
    have conj : (∑ i, x.1.1 i).IsConjugate σ (∑ i, x.1.2 i) := by
      simpa only [QSeriesFunction.IsConjugate, map_sum] using sum_congr rfl fun i _ => x.2.2 i
    exact conj.map_apply (by simpa [powersetCard_one] using sum_prod_apply_smul x.2.1 1) hj
  obtain ⟨i', -, eq⟩ : ∃ i' ∈ univ, ψ i' = χ i :=
    MonoidHom.exists_eq_of_sum_eq (by simpa using! trace) (mem_univ i)
  exact ⟨i', fun f hf f' conj => congr($eq.symm ⟨(f, f'), hf, conj⟩)⟩

end Modular
