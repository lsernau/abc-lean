import Lib.CommAlg.Complete.Lifting
import Lib.Curve.Differential.Basic
import Lib.LaurentSeries.Pole
import Lib.CommAlg.Smooth.Normal
import Lib.Field.Transcendence.AlgebraicIndependent
import Lib.Field.Transcendence.Basis

/-!
# Laurent expansions at a place of degree one

This file expands the functions and differentials of a curve in Laurent series. Here `P` is a place
of a field `K` over `k`, and an expansion at `P` along `t` is a `k`-embedding `j : K → k⸨X⸩` with
`t ↦ X + ⋯` that carries the valuation at `P` to the `X`-adic valuation, so that the order of each
series is the order of the function at `P` (`Place.IsExpansionAlong`).

Let `K` be a function field and `k` perfect. If `P` has degree one, then for each uniformiser `u`
there is an expansion with `u ↦ X` (`Place.exists_isExpansionAlong`); on the regular functions it is
the Taylor series in the étale coordinate `u`. At other places the coefficients lie in an extension
of the residue field (`Place.exists_algHom_laurentSeries`). Conversely, an embedding with
`t ↦ X + ⋯` is an expansion at a place (`Place.exists_isExpansionAlong_of_startsWith`), which has
degree one. Differentials are expanded by `df ↦ (j f)'` (`expandForm`), and their coefficients are
linear forms (`formCoeff`). `Lib.Curve.Residue.Coefficient` uses this to express residues as
coefficients, and `Lib.Curve.Pointed.Monic` to treat monic functions at a rational place.

Reference: Stichtenoth, Algebraic Function Fields and Codes, 1993 (2nd ed. 2009), ch. 4.
-/

open WithZero
open scoped LaurentSeries PowerSeries

noncomputable section

namespace Curve.Place

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (P : Place k K)

/-! ### Places and embeddings in `k⸨X⸩` -/

/-- The embedding `j` is a Laurent expansion at `P` in a formal parameter `X` with `t = X + ⋯`, so
that `X` and the uniformiser `t` define the same tangent vector. We say that `j` is an expansion
*along* `t`. -/
structure IsExpansionAlong (t : K) (j : K →ₐ[k] k⸨X⸩) : Prop where
  /-- The `X`-adic valuation of the series `j f` is the valuation of `f` at `P`. -/
  valuation_map (f : K) : Valued.v (j f) = P.1 f
  /-- The expansion of `t` is `X + ⋯`. -/
  startsWith : (j t).StartsWith 1 1

namespace IsExpansionAlong

open LaurentSeries

variable {P} {t f : K} {j : K →ₐ[k] k⸨X⸩} (hj : P.IsExpansionAlong t j)
include hj

/-- The order of the series `j f` is the order of `f` at `P`. -/
theorem order_map (f : K) : (j f).order = P.ord f := by
  obtain rfl | ne := eq_or_ne f 0
  · simp
  · simp [ord, Valuation.ord, ← hj.valuation_map, valuation_eq_exp_neg_order, ne]

/-- The function `t` is a uniformiser. -/
theorem ord_eq : P.ord t = 1 :=
  (hj.order_map t).symm.trans (hj.startsWith.order_eq one_ne_zero)

/-- A function has a pole of order at most `N` at `P` if and only if its expansion has no terms of
degree less than `-N`. -/
theorem valuation_le_exp_iff_le_orderTop {N : ℤ} : P.1 f ≤ exp N ↔ (-N : ℤ) ≤ (j f).orderTop := by
  rw [le_orderTop_iff_valuation_le, neg_neg, hj.valuation_map]

/-- A function has a pole of order less than `N` at `P` if and only if its expansion has order at
least `-N + 1`. -/
theorem valuation_lt_exp_iff {N : ℤ} : P.1 f < exp N ↔ (-N + 1 : ℤ) ≤ (j f).orderTop := by
  rw [neg_add_eq_sub, ← neg_sub, ← hj.valuation_le_exp_iff_le_orderTop, lt_exp_iff_le_exp_sub_one]

/-- A function is regular at `P` if and only if its expansion is a power series. -/
theorem mem_ring_iff : f ∈ P.ring ↔ 0 ≤ (j f).orderTop := hj.valuation_le_exp_iff_le_orderTop

/-- The expansion of a function that is regular at `P` has no terms of negative degree. -/
theorem coeff_eq_zero_of_neg (regular : f ∈ P.ring) {m : ℤ} (hm : m < 0) : (j f).coeff m = 0 :=
  le_orderTop_iff.1 (hj.mem_ring_iff.1 regular) m hm

/-- **Polar parts.** Let the space `V` contain the positive powers of `1 / t`. For each Laurent
series some member of `V` has an expansion with the same terms of negative degree. -/
theorem exists_zero_le_orderTop_sub {V : Submodule k K} (pole : ∀ n > 0, t⁻¹ ^ n ∈ V) (ξ : k⸨X⸩) :
    ∃ e ∈ V, 0 ≤ (ξ - j e).orderTop := by
  obtain ⟨e, mem, zero⟩ := exists_coeff_sub_eq_zero (Γ := .Ioi 0) V ξ
    (fun n hn ↦ ⟨_, pole n hn, by simpa using (hj.startsWith.inv one_ne_zero).pow n⟩)
    (by simp)
  refine ⟨e, mem, le_orderTop_iff.2 fun m hm ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Int.exists_eq_neg_ofNat hm.le
  exact zero i (by simpa using hm)

/-- **Leading terms of functions and of series.** The expansion of `f` along `t` is `c X ^ m + ⋯` if
and only if `f / t ^ m` has the value `c` at `P`. -/
theorem startsWith_iff {m : ℤ} {c : k} : StartsWith (j f) m c ↔ P ∈ fibre k (f / t ^ m) c := by
  -- Both sides say that `f - c t ^ m` has order greater than `m`.
  have monomial : StartsWith (j (t ^ m * algebraMap k K c)) m c := by
    simpa [mul_comm, smul_eq_algebraMap_mul] using (hj.startsWith.zpow m).smul c
  have size : P.1 (t ^ m) = exp (-m) := by
    simp [P.valuation_eq_exp_neg_one_of_ord_eq_one hj.ord_eq, ← exp_zsmul]
  calc _ ↔ P.1 (f - t ^ m * algebraMap k K c) < exp (-m) := by
        rw [hj.valuation_lt_exp_iff, map_sub, neg_neg, monomial.le_orderTop_sub_iff]
    _ ↔ _ := by
        rw [mem_fibre, div_sub' (P.ne_zero_of_valuation_eq size), map_div₀, size,
          div_lt_one₀ exp_pos]

/-- A place with an expansion has degree one. -/
theorem deg_eq_one : P.deg = 1 := by
  -- A regular function has the constant term of its expansion as its value.
  refine P.deg_eq_one_iff.2 fun f hf ↦ ⟨(j f).coeff 0, ?_⟩
  simpa using (hj.startsWith_iff (m := 0)).1 ⟨hj.mem_ring_iff.1 hf, rfl⟩

end IsExpansionAlong

/-- An embedding in `k⸨X⸩` under which some function `t` is `X + ⋯` is an expansion along `t` at
some place. -/
theorem exists_isExpansionAlong_of_startsWith {t : K} {j : K →ₐ[k] k⸨X⸩}
    (start : (j t).StartsWith 1 1) : ∃ P : Place k K, P.IsExpansionAlong t j := by
  -- Restrict the `X`-adic valuation to `K`. The powers of `t` take all nonzero values.
  let v : Valuation K ℤᵐ⁰ := Valued.v.comap j.toRingHom
  have v_t : v t = exp (-1) := by
    simp [v, LaurentSeries.valuation_eq_exp_neg_order, start.ne_zero, start.order_eq]
  have v_surjective (γ : ℤᵐ⁰) : ∃ f, v f = γ :=
    γ.expRecOn ⟨0, map_zero v⟩ fun n ↦ ⟨t ^ (-n), by simp [v_t, ← exp_zsmul]⟩
  have v_const (a : k) (ha : a ≠ 0) : v (algebraMap k K a) = 1 := by
    simp [v, LaurentSeries.valuation_eq_exp_neg_order, ha, LaurentSeries.algebraMap_apply]
  exact ⟨⟨v, v_surjective, v_const⟩, fun _ ↦ rfl, start⟩

/-- If an embedding in `k⸨X⸩` takes `t` to `X + ⋯`, and the functions regular at `P` to power
series, then it is an expansion at `P`. -/
theorem isExpansionAlong_of_zero_le_orderTop {t : K} {j : K →ₐ[k] k⸨X⸩}
    (start : (j t).StartsWith 1 1) (hj : ∀ f ∈ P.ring, 0 ≤ (j f).orderTop) :
    P.IsExpansionAlong t j := by
  obtain ⟨Q, hQ⟩ := exists_isExpansionAlong_of_startsWith start
  rwa [show P = Q from eq_of_ring_le fun f hf ↦ hQ.mem_ring_iff.2 (hj f hf)]

/-! ### The expansion in a uniformiser -/

section Uniformizer

variable [IsFunctionField k K] [PerfectField k]

/-- **Laurent expansion in an extension of the constants.** Let `u` be a uniformiser at `P`, and let
`x` embed the residue field in an extension `k'` of `k`. There is an embedding of `K` in `k'⸨X⸩`
with `u ↦ X` that takes the regular functions to power series. -/
theorem exists_algHom_laurentSeries {k' : Type*} [Field k'] [Algebra k k']
    (x : P.ResidueField →ₐ[k] k') {u : K} (hu : P.ord u = 1) :
    ∃ j : K →ₐ[k] k'⸨X⸩, j u = HahnSeries.single 1 1 ∧ ∀ f ∈ P.ring, 0 ≤ (j f).orderTop := by
  lift u to P.ring using P.mem_ring_of_ord_eq_one hu
  -- Let `τ` be the Taylor series at the point `x` in the étale coordinate `u`, which vanishes
  -- there.
  have vanishes : IsLocalRing.residue _ u = 0 :=
    (P.residue_eq_zero_iff u).2 (P.valuation_lt_one_of_ord_pos hu.ge)
  obtain ⟨τ, τ_u⟩ : ∃ τ : P.ring →ₐ[k] k'⟦X⟧, τ u = PowerSeries.X := by
    have etale : (MvPolynomial.aeval (R := k) fun _ : Unit ↦ u).toRingHom.FormallyEtale :=
      (P.isLocalCoordinates hu).formallyEtale
    obtain ⟨τ, taylor, -⟩ :=
      etale.formallySmooth.exists_taylor_expansion (x.comp (IsScalarTower.toAlgHom k _ _))
    exact ⟨τ, by simpa [vanishes] using! taylor ()⟩
  -- The kernel of `τ` is a prime ideal without `u`, so it is zero and `τ` extends to `K`.
  have τ_injective : Function.Injective τ := (RingHom.injective_iff_ker_eq_bot τ).2 <| by
    by_contra ne
    have maximal := IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime τ).isMaximal ne)
    simp [← maximal, τ_u, PowerSeries.X_ne_zero] at vanishes
  obtain ⟨j, hj⟩ : ∃ j : K →ₐ[k] k'⸨X⸩, ∀ f : P.ring, j f = (τ f : k'⟦X⟧) := by
    let ι : k'⟦X⟧ →ₐ[k] k'⸨X⸩ := ⟨HahnSeries.ofPowerSeries ℤ k', fun _ ↦ rfl⟩
    have injective : Function.Injective (ι.comp τ) :=
      HahnSeries.ofPowerSeries_injective.comp τ_injective
    exact ⟨IsFractionRing.liftAlgHom injective, fun f ↦ IsFractionRing.lift_algebraMap injective f⟩
  exact ⟨j, by rw [hj, τ_u, HahnSeries.ofPowerSeries_X],
    fun f hf ↦ hj ⟨f, hf⟩ ▸ LaurentSeries.zero_le_orderTop_coe _⟩

/-- **Laurent expansion.** For a uniformiser `u` at a place `P` of degree one there is an embedding
of `K` in `k⸨X⸩` with `u ↦ X` under which the order of each series is the order of the function at
`P`. -/
theorem exists_isExpansionAlong (hP : P.deg = 1) {u : K} (hu : P.ord u = 1) :
    ∃ j : K →ₐ[k] k⸨X⸩, j u = HahnSeries.single 1 1 ∧ P.IsExpansionAlong u j := by
  -- The residue field is `k`.
  let x : k ≃ₐ[k] P.ResidueField :=
    .ofBijective (Algebra.ofId ..) (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 hP)
  obtain ⟨j, j_u, regular⟩ := P.exists_algHom_laurentSeries x.symm.toAlgHom hu
  exact ⟨j, j_u,
    P.isExpansionAlong_of_zero_le_orderTop (j_u ▸ LaurentSeries.startsWith_single 1 1) regular⟩

/-- The Laurent expansion at a place of degree one in the uniformiser `u`. -/
def expansion (hP : P.deg = 1) {u : K} (hu : P.ord u = 1) : K →ₐ[k] k⸨X⸩ :=
  (P.exists_isExpansionAlong hP hu).choose

variable {P} {u : K}

/-- The expansion of the uniformiser `u` in `u` is `X`. -/
theorem expansion_self (hP : P.deg = 1) (hu : P.ord u = 1) :
    P.expansion hP hu u = HahnSeries.single 1 1 :=
  (P.exists_isExpansionAlong hP hu).choose_spec.1

/-- The expansion in powers of a uniformiser `u` is an expansion along `u`. -/
theorem isExpansionAlong_expansion (hP : P.deg = 1) (hu : P.ord u = 1) :
    P.IsExpansionAlong u (P.expansion hP hu) :=
  (P.exists_isExpansionAlong hP hu).choose_spec.2

end Uniformizer

/-! ### Derivatives -/

variable {P}

/-- The expansion of a differential `ω` under the embedding `j`: the Laurent series `ω / dX`. It
sends `g df` to `(j g) (j f)'`. -/
def _root_.Curve.expandForm (j : K →ₐ[k] k⸨X⸩) : Ω[K⁄k] →ₛₗ[(j : K →+* k⸨X⸩)] k⸨X⸩ :=
  let := j.toAlgebra
  have : IsScalarTower k K k⸨X⸩ := .of_algebraMap_smul fun a y ↦
    show j (algebraMap k K a) * y = a • y by rw [j.commutes, LaurentSeries.smul_eq_algebraMap_mul]
  let d := (LaurentSeries.derivation (R := k)).compAlgebraMap K
  ⟨_, d.liftKaehlerDifferential.map_smul⟩

/-- The expansion of `df` is the derivative of the expansion of `f`. -/
@[simp]
theorem _root_.Curve.expandForm_diff (j : K →ₐ[k] k⸨X⸩) (f : K) :
    expandForm j (diff k f) = LaurentSeries.derivative k (j f) := by
  simp [expandForm, diff]
  rfl

/-- The coefficient of `X ^ (m - 1) dX` in the expansion of a differential `ω` under `j`, as a
linear form in `ω`. It is the residue of `X ^ (-m) ω`. -/
def _root_.Curve.formCoeff (j : K →ₐ[k] k⸨X⸩) (m : ℕ) : Module.Dual k Ω[K⁄k] :=
  IsLinearMap.mk' (fun ω ↦ (expandForm j ω).coeff (m - 1)) ⟨by simp, fun a ω ↦ by
    simp [← algebraMap_smul K a ω, ← LaurentSeries.smul_eq_algebraMap_mul, -algebraMap_smul]⟩

variable [IsFunctionField k K]

/-- The chain rule for expansions: if `dg ≠ 0`, then `j (df/dg) (j g)' = (j f)'`. -/
theorem _root_.Curve.map_derivation_mul_derivative (j : K →ₐ[k] k⸨X⸩) (f : K) {g : K}
    (hg : diff k g ≠ 0) :
    j (derivation k g f) * LaurentSeries.derivative k (j g) = LaurentSeries.derivative k (j f) := by
  simpa using congrArg (expandForm j) (derivation_smul_diff hg f)

end Curve.Place
