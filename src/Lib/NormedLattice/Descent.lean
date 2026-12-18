import Lib.Valuation.AbsoluteValue.Basic
import Lib.Valuation.Extension.Finite
import Lib.CommAlg.Generators

/-!
# Bounding linear forms that are defined over a discretely valued subfield

This file turns an implication between strict inequalities `|·| < 1` for linear forms into a bound.
Let `k` be a field with a nonarchimedean absolute value, and `K` a subfield with a gap: its members
of absolute value below `1` have absolute value at most `t`, as when `K` is discretely valued and
`t` is at least the absolute value of a uniformiser. Let finitely many linear forms `ℓ q` and a
further form `ξ` take a set `S` to the integers of `K`, and let `Λ` be the span of `S` over the
valuation ring of `k`. If `|ξ| < 1` at each vector of `Λ` where all `|ℓ q| < 1`, then on `Λ` the
form `|ξ|` is at most `t` or one of the `|ℓ q|`
(`NormedLattice.abs_le_or_exists_abs_le_of_gap`). For over the residue field of `K` the form
`ξ` is a combination of the `ℓ q`. This is used in `New.Curves.CanonicalClass.NodeValue.Scheme` to
bound a linear form on differentials by their values at points above the nodes of a curve.
-/

open Module Submodule IsLocalRing

/-- **Bounding a linear form on a lattice by other forms.** Let `|a| < 1` imply `|a| ≤ t` in the
subfield `K`, as in a discretely valued field. Let the linear form `ξ` and finitely many `ℓ q` have
integral values in `K` on a set `S`. On the span of `S` over the valuation ring let `|ξ| < 1` hold
wherever all `|ℓ q| < 1`. Then at each vector of the span `|ξ|` is at most `t` or some `|ℓ q|`. -/
theorem NormedLattice.abs_le_or_exists_abs_le_of_gap {k V Q : Type} [Field k]
    [AddCommGroup V] [Module k V]
    [Finite Q] {v : AbsoluteValue k ℝ} (hv : IsNonarchimedean v) {K : Subfield k} {t : ℝ}
    (gap : ∀ a ∈ K, v a < 1 → v a ≤ t) {S : Set V} {ξ : Dual k V} {ℓ : Q → Dual k V}
    (hξ : ∀ s ∈ S, ξ s ∈ K ∧ v (ξ s) ≤ 1) (hℓ : ∀ q, ∀ s ∈ S, ℓ q s ∈ K ∧ v (ℓ q s) ≤ 1)
    (strict : ∀ η ∈ span (v.valuationSubring hv) S, (∀ q, v (ℓ q η) < 1) → v (ξ η) < 1)
    {η : V} (hη : η ∈ span (v.valuationSubring hv) S) :
    v (ξ η) ≤ t ∨ ∃ q, v (ξ η) ≤ v (ℓ q η) := by
  -- Let `A` be the integers of `K`. Reduce the forms, on the space with the basis `S` over the
  -- residue field.
  have := Fintype.ofFinite Q
  let O := v.valuationSubring hv
  let A := O.comap K.subtype
  have zero_iff (a : A) : residue A a = 0 ↔ v a < 1 := by
    rw [A.residue_eq_zero_iff_valuation_lt_one, ← v.valuation_lt_one_iff (hv := hv)]
    exact (ValuationSubring.valuation_algebraMap_lt_one_iff rfl).symm
  -- An integral form `φ` has values in `A` on `S`; their residues define the form `red φ`.
  let Integral (φ : Dual k V) := ∀ s ∈ S, φ s ∈ K ∧ v (φ s) ≤ 1
  let value {φ} (hφ : Integral φ) (s : S) : A :=
    ⟨⟨φ s, (hφ s s.2).1⟩, (hφ s s.2).2⟩
  let red {φ} (hφ : Integral φ) : Dual (ResidueField A) (S →₀ ResidueField A) :=
    Finsupp.linearCombination _ (residue A ∘ value hφ)
  -- The reduction of `ξ` vanishes where those of the `ℓ q` do, so it is a combination of them.
  have kernel : ⨅ q, (red (hℓ q)).ker ≤ (red hξ).ker := by
    -- Lift `f` to coefficients `g` in `A`, which give a vector `θ` of the span.
    intro f hf
    obtain ⟨g, hg⟩ : ∃ g : S →₀ A, g.mapRange (residue A) (map_zero _) = f :=
      Finsupp.mapRange_surjective _ _ residue_surjective f
    let θ : V := g.sum fun s a ↦ (a : k) • (s : V)
    have mem : θ ∈ span O S := sum_mem fun s _ ↦ smul_mem _ (⟨_, (g s).2⟩ : O) (subset_span s.2)
    have red_eq {φ} (hφ : Integral φ) : red hφ f = 0 ↔ v (φ θ) < 1 := by
      let a : A := g.sum fun s c ↦ c * value hφ s
      have value_eq : φ θ = a := by simp [a, θ, Finsupp.sum, value]
      have residue_eq : red hφ f = residue A a := by
        simp [a, red, ← hg, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index,
          map_finsuppSum]
      rw [value_eq, residue_eq, zero_iff]
    exact (red_eq hξ).2 (strict θ mem fun q ↦ (red_eq (hℓ q)).1 ((mem_iInf _).1 hf q))
  obtain ⟨c, eq : ∑ q, c q • red (hℓ q) = red hξ⟩ :=
    (mem_span_range_iff_exists_fun _).1 (mem_span_of_iInf_ker_le_ker kernel)
  obtain ⟨c, rfl⟩ : ∃ b : Q → A, residue A ∘ b = c := residue_surjective.comp_left c
  -- The difference `ζ` is small on `S`, so at most `t` there.
  let ζ := ξ - ∑ q, (c q : k) • ℓ q
  have generators (s) (hs : s ∈ S) : v (ζ s) ≤ t := by
    let a := value hξ ⟨s, hs⟩ - ∑ q, c q * value (hℓ q) ⟨s, hs⟩
    have zero : residue A a = 0 := by
      simpa [a, red, sub_eq_zero] using congr($eq.symm (.single ⟨s, hs⟩ 1))
    simpa [a, ζ, value] using gap a a.1.2 ((zero_iff a).1 zero)
  -- So `ξ η` is an integral combination of the `ζ s` and the `ℓ q η`, and one of these bounds it.
  have mem : ξ η ∈ span O (ζ '' S ∪ .range (ℓ · η)) := by
    rw [span_union, show ξ η = ζ η + ∑ q, c q * ℓ q η by simp [ζ]]
    exact add_mem_sup (apply_mem_span_image_of_mem_span (ζ.restrictScalars O) hη)
      (sum_mem fun q _ ↦ smul_mem _ (⟨_, (c q).2⟩ : O) (subset_span ⟨q, rfl⟩))
  obtain zero | ne := eq_or_ne (ξ η) 0
  · exact .inl (by simpa [zero] using gap 0 K.zero_mem)
  obtain ⟨y, hy, le : v (ξ η) ≤ v y⟩ :=
    (v.toValuation hv).exists_le_of_mem_span mem (by simpa) (·.2)
  obtain ⟨s, hs, rfl⟩ | ⟨q, rfl⟩ := hy
  · exact .inl (le.trans (generators s hs))
  · exact .inr ⟨q, le⟩
