import Lib.Curve.Pointed.Monic
import Lib.LinearAlgebra.Determinant.BestBasis

/-!
# Functions whose polar part has bounded coefficients

This file gives a criterion for the existence of a function with a single pole whose polar part has
bounded coefficients. Let `L/K` be a function field of one variable over a perfect field, with a
Laurent expansion at a place `x`. Constants are measured by a multiplicative size `|·|`, such as a
valuation or the complex norm, and `C ≥ 1` is a bound.

By Serre duality, a polar part at `x` belongs to a function without other poles if its residue is
zero against all regular differentials (`IsExpansionAlong.exists_coeff_eq_of_residue_eq_zero`). So
a linear relation among their coefficients gives a function (`exists_startsWith_of_mul_eq_sum`). Fix
a natural number `k`, and suppose that each regular differential `(∑ c_n X ^ n) dX` has
`|c_(k-1)| ≤ C |c_n|` for some `n < k - 1`. Then some function regular away from `x`
has the expansion `X ^ (-k) + …` (a monic pole), with all coefficients up to the constant term of
size at most `C` (`IsExpansionAlong.exists_startsWith_and_coeff_le`); its polar part comes from a
relation with small coefficients. The criterion is applied to residue discs in
`Lib.StableReduction.Models.Disc`, to complex discs in `Lib.Complex.Uniformization.Radius`, and with
the trivial valuation to Weierstrass gaps in `Lib.Curve.Weierstrass.Denominator`.

Reference: Serre duality; cf. Green, Matignon, Pop, On valued function fields I–III, 1989–92.
-/

open HahnSeries LaurentSeries Module WithZero

variable {K L F Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] [FunLike F K Γ]
  [MonoidWithZeroHomClass F K Γ] (v : F) {C : Γ}

/-- **A dominated linear form is a small combination.** Let `ψ` and finitely many `a s` be linear
forms. Suppose that `ψ ω` has size at most `C c` if all `a s ω` have size at most `c`. Then `ψ` is a
combination of the `a s` with coefficients of size at most `C`. -/
theorem Module.Dual.exists_eq_sum_smul_of_dominated {V σ : Type*} [AddCommGroup V] [Module K V]
    [Fintype σ] {a : σ → Dual K V} {ψ : Dual K V}
    (dominated : ∀ ω c, (∀ s, v (a s ω) ≤ c) → v (ψ ω) ≤ C * c) :
    ∃ r : σ → K, (∀ s, v (r s) ≤ C) ∧ ψ = ∑ s, r s • a s := by
  -- The form `ψ` vanishes where all `a s` do, so it is a linear function `χ` of the vector `φ ω` of
  -- their values.
  classical
  let φ := LinearMap.pi a
  have vanishes : ψ ∈ φ.ker.dualAnnihilator := by simpa [φ, funext_iff] using (dominated · 0)
  obtain ⟨χ, rfl : χ ∘ₗ φ = ψ⟩ := φ.range_dualMap_eq_dualAnnihilator_ker.ge vanishes
  -- Take an echelon basis `b` of these vectors: `b j (p l)` is the unit matrix, and all entries
  -- have size at most one. On their span `χ u = ∑ χ (b j) * u (p j)`.
  obtain ⟨b, p, small, echelon : ∀ j l, (b j).1 (p l) = if j = l then 1 else 0⟩ :=
    (finBasis ..).exists_echelon_le_one v φ.range.injective_subtype
  have expand : (χ - ∑ j, χ (b j) • .proj (p j)) ∘ₗ φ.range.subtype = 0 := b.ext (by simp [echelon])
  refine ⟨∑ j, Pi.single (p j) (χ (b j)), fun s ↦ ?_, LinearMap.ext fun ω ↦ ?_⟩
  · obtain ⟨j, rfl⟩ | other := em (∃ j, s = p j)
    · -- The `p l` are distinct, so the coefficient is `χ (b j)`, a value of `ψ`.
      have distinct (l) : p j = p l ↔ j = l := by grind [echelon j j, echelon j l]
      obtain ⟨ω, eq : φ ω = b j⟩ := (b j).2
      simpa [Pi.single_apply, distinct, eq] using
        dominated ω 1 fun s ↦ congr(v ($eq s)).trans_le (small j s)
    · simp [not_exists.1 other]
  · simpa [Finset.sum_mul, Finset.sum_comm (s := .univ (α := σ)), Pi.single_apply, sub_eq_zero]
      using! congr($expand ⟨φ ω, ω, rfl⟩)

namespace Curve.Place

open Repartition

variable [Field L] [Algebra K L] {x : Place K L} {t : L} {ι : L →ₐ[K] K⸨X⸩}
  [PerfectField K] [IsFunctionField K L]

/-- The expansion of a regular differential has no pole. -/
theorem IsExpansionAlong.zero_le_orderTop_expandForm (hι : x.IsExpansionAlong t ι) {ω : Ω[L⁄K]}
    (hω : ω ∈ regularForms K L) : 0 ≤ (expandForm ι ω).orderTop := by
  -- Write `ω = φ dt`; both `φ` and `t` are regular at `x`.
  obtain ⟨φ, hφ, rfl⟩ := (map_sections_divForm (x.diff_ne_zero_of_ord_eq_one hι.ord_eq)).ge hω
  have regular : 0 ≤ (ι φ).orderTop := (hι.valuation_le_exp_iff_le_orderTop (N := 0)).1
    (by simpa [x.ordForm_diff_of_ord_eq_one hι.ord_eq] using hφ x)
  simpa using! le_orderTop_mul regular hι.startsWith_derivative.le

/-- **Serre duality at one place.** If the series `ξ` has residue zero against every regular
differential, then it has the polar part and the constant term of a function regular away from
`x`. -/
theorem IsExpansionAlong.exists_coeff_eq_of_residue_eq_zero (hι : x.IsExpansionAlong t ι)
    {ξ : K⸨X⸩} (orthogonal : ∀ ω ∈ regularForms K L, (ξ * expandForm ι ω).coeff (-1) = 0) :
    ∃ f ∈ x.affineRing, ∀ m ≤ 0, (ι f).coeff m = ξ.coeff m := by
  -- Let the function `p` have the polar part of `ξ` at `x`. The repartition that is `p` at `x` and
  -- zero elsewhere is orthogonal to the regular differentials, so it has class zero in `H¹(0)`.
  obtain ⟨p, -, close⟩ := hι.exists_zero_le_orderTop_sub (V := ⊤) (by simp) ξ
  have residue (ω) (hω : ω ∈ regularForms K L) : residueSum ω (p • oneOn {x}) = 0 :=
    calc _ = (ι p * expandForm ι ω).coeff (-1) := by
          simpa [res] using res_eq_coeff hι (p • ω)
      _ = (ξ * expandForm ι ω).coeff (-1) := .symm <| by
        simpa [sub_mul, sub_eq_zero] using
          le_orderTop_iff.1 (le_orderTop_mul close (hι.zero_le_orderTop_expandForm hω) le_rfl) (-1)
            (by simp)
      _ = 0 := orthogonal ω hω
  obtain ⟨f, near⟩ := Divisor.mem_approximable.1 (mem_approximable_zero_iff.2 residue)
  have regular : f ∈ x.affineRing := fun P (hP : P ≠ x) ↦ by simpa [hP] using near P
  have at_x : x.1 (f - p) ≤ exp 0 := by simpa using near x
  have pole : 0 ≤ (ι f - ξ).orderTop := by
    simpa using le_orderTop_sub (hι.valuation_le_exp_iff_le_orderTop.1 at_x) close
  -- Subtract the constant term of the difference.
  let c := (ι f - ξ).coeff 0
  refine ⟨f - algebraMap K L c, sub_mem regular (algebraMap_mem ..), fun m hm ↦ ?_⟩
  obtain rfl | neg := hm.eq_or_lt
  · simp [LaurentSeries.algebraMap_apply, c]
  · simpa [LaurentSeries.algebraMap_apply, neg.ne, sub_eq_zero] using le_orderTop_iff.1 pole m neg

/-- **A relation between coefficients gives a function with a single pole.** Let `S` be a finite set
of natural numbers without `j`, whose members above `j` are gaps (no pole orders). Suppose that
`d c_(j-1) = ∑ r s c_(s-1)` for each regular differential `(∑ c_n X ^ n) dX`, where `s` runs
through `S`. Then some function regular away from `x` has the expansion `d X ^ (-j) + higher terms`,
and its coefficients up to the constant term are among `0`, `d` and the `-r s`. -/
theorem IsExpansionAlong.exists_startsWith_of_mul_eq_sum (hι : x.IsExpansionAlong t ι) {S : Set ℕ}
    [Fintype S] {j : ℕ} (hj : j ∉ S) (gap : ∀ s ∈ S, j < s → s ∉ x.poleOrders) {d : K} {r : S → K}
    (relation : ∀ ω ∈ regularForms K L, d * formCoeff ι j ω = ∑ s, r s * formCoeff ι s ω) :
    ∃ f ∈ x.affineRing, StartsWith (ι f) (-j) d ∧
      ∀ m ≤ 0, (ι f).coeff m ∈ {0, d} ∪ Set.range (-r) := by
  -- By duality `ξ = d X ^ (-j) - ∑ r s X ^ (-s)` is the polar part of a function `f`.
  let ξ : K⸨X⸩ := single (-j : ℤ) d - ∑ s : S, single (-s : ℤ) (r s)
  have orthogonal : ∀ ω ∈ regularForms K L, (ξ * expandForm ι ω).coeff (-1) = 0 := by
    simpa [ξ, sub_mul, Finset.sum_mul, coeff_single_mul, formCoeff, neg_add_eq_sub, sub_eq_zero]
      using relation
  obtain ⟨f, regular, coeff_eq⟩ := hι.exists_coeff_eq_of_residue_eq_zero orthogonal
  have on (s : S) : (ι f).coeff (-s) = -r s := by
    simp [coeff_eq, ξ, coeff_single, ne_of_mem_of_not_mem s.2 hj, Subtype.val_inj]
  have off (m) (hm : m ∉ S) : (ι f).coeff (-m) = if m = j then d else 0 := by
    simp [coeff_eq, ξ, coeff_single, (ne_of_mem_of_not_mem (Subtype.prop _) hm).symm]
  refine ⟨f, regular, ⟨le_orderTop_iff.2 fun m hm ↦ ?_, by simp [off j hj]⟩, fun m hm ↦ ?_⟩
  · -- Otherwise the order `i` of the pole exceeds `j`. It is no gap, so `ξ` has no such term.
    by_contra ne
    obtain ⟨i, hi, order : (ι f).order = -i⟩ := hι.exists_order_eq regular
    have lt : j < i := by grind [order_le_of_coeff_ne_zero ne]
    simpa [← order, lt.ne', ne_zero_of_coeff_ne_zero ne] using off i (gap i · lt hi)
  · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hm
    by_cases mem : m ∈ S
    · exact .inr ⟨⟨m, mem⟩, (on _).symm⟩
    · grind [off m mem]

/-- **A function with a single pole, of given order `k ∈ ℕ`, and a bounded polar part.** Let `ι`
send each function to its Laurent series at `x`, with `t = X + ⋯`, let `v` be a
multiplicative size on `K`, and let `C ≥ 1`. Suppose that every regular differential
`ω = (∑ c_n X ^ n) dX` has a coefficient `c_n` with `n < k - 1` and `v c_(k-1) ≤ C * v c_n`.
Then some function regular away from `x` has the expansion `X ^ (-k) + higher terms`, in which the
coefficients of `X ^ m`, `m ≤ 0`, have size at most `C`. This is a quantitative form of the
Weierstrass gap criterion. -/
theorem IsExpansionAlong.exists_startsWith_and_coeff_le (hι : x.IsExpansionAlong t ι)
    (one_le : 1 ≤ C) {k : ℕ}
    (earlier : ∀ ω ∈ regularForms K L, ∃ n < (k - 1 : ℤ),
      v ((expandForm ι ω).coeff (k - 1)) ≤ C * v ((expandForm ι ω).coeff n)) :
    ∃ f ∈ x.affineRing, StartsWith (ι f) (-k) 1 ∧ ∀ m ≤ 0, v ((ι f).coeff m) ≤ C := by
  -- The coefficients `c_(m-1)` are linear forms `a m` on the space of these `ω`. Those with `m < k`
  -- dominate `a k`, so it is a combination of them with small coefficients `r`.
  let a (m : ℕ) := (formCoeff ι m).domRestrict (regularForms K L)
  have dominated (ω c) (small : ∀ m : Set.Iio k, v (a m ω) ≤ c) : v (a k ω) ≤ C * c := by
    obtain ⟨n, lt, le⟩ := earlier ω ω.2
    refine le.trans (mul_le_mul_right ?_ C)
    obtain neg | nonneg := lt_or_ge n 0
    · simp [le_orderTop_iff.1 (hι.zero_le_orderTop_expandForm ω.2) n neg]
    · lift n to ℕ using nonneg
      simpa [a, formCoeff] using small ⟨n + 1, by grind⟩
  obtain ⟨r, bounded, relation⟩ := Dual.exists_eq_sum_smul_of_dominated v dominated
  obtain ⟨f, regular, monic, polar⟩ := hι.exists_startsWith_of_mul_eq_sum (d := 1) (r := r)
    Set.self_notMem_Iio (by grind) fun ω hω ↦ by simpa [a] using congr($relation ⟨ω, hω⟩)
  have neg (c) : v (-c) = v c := (v : K →* Γ).map_neg c
  have small : {0, 1} ∪ Set.range (-r) ⊆ {c | v c ≤ C} := by
    simp [Set.insert_subset_iff, Set.range_subset_iff, *]
  exact ⟨f, regular, monic, fun m hm ↦ small (polar m hm)⟩

end Curve.Place
