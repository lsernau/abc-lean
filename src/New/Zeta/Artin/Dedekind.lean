import New.Zeta.Artin.Positivity

/-!
# Entire quotients of Dedekind zeta functions

This file applies the criterion for holomorphy of `New.Zeta.Artin.Positivity` to Dedekind zeta
functions, for `Theorems.Artin`. If `K` and `M` are subfields of a number field `E`,
then `ζ_E ζ_{K ∩ M} / (ζ_K ζ_M)` is entire (`exists_differentiable_mul_dedekindZeta_mul_eq`). For
`K = M` this is Dedekind's conjecture (`exists_differentiable_mul_dedekindZeta_eq`), and for
`E = K M` it is the statement that Brauer asked about
(`exists_differentiable_mul_dedekindZeta_eq_sup_mul_inf`).

Embed `E` in a Galois number field `N ∋ √-1` with group `G`. The zeta function of the field fixed by
`H ≤ G` is the Artin L-function of the permutation character `Ind_H^G 1`, which contains an
irreducible representation `π` with multiplicity `dim π^H`. So the quotient is `L(s, W)` for a
virtual character `W` of mean zero. The Riemann hypothesis for Dedekind zeta functions excludes
poles of its completion off the critical line. The criterion excludes those on it, and poles at the
trivial zeros, if the multiplicities of `W`, which are integers, are nonnegative. They are, as the
spaces `π^H` for `K` and `M` lie in the one for `E` and meet in the one for `K ∩ M`. No class field
theory is needed.
-/

open IntermediateField
open scoped BigOperators

namespace NumberField

/-- Let the number fields `K` and `M` be embedded in `E`, and let `F` be their intersection there.
Then `ζ_E ζ_F / (ζ_K ζ_M)` is entire: there is an entire `g` with `g ζ_K ζ_M = ζ_E ζ_F` on
`re s > 1`. -/
theorem exists_differentiable_mul_dedekindZeta_mul_eq {K M E F : Type} [Field K] [NumberField K]
    [Field M] [NumberField M] [Field E] [NumberField E] [Field F] [NumberField F]
    (φ : K →+* E) (ψ : M →+* E) (θ : F →+* E) (inter : Set.range θ = Set.range φ ∩ Set.range ψ) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re →
      g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta E s * dedekindZeta F s := by
  -- Embed `E` in a Galois field `N`. A field `k` embedded by `f` belongs to a subgroup `H f`, and
  -- `ζ_k` is the L-function of its permutation character `χ f`.
  classical
  obtain ⟨N, _, _, _, _, ⟨i⟩⟩ := exists_isGalois_isSquare E
  let H {k : Type} [Field k] (f : k →+* E) := _root_.fixingSubgroup Gal(N/ℚ) (Set.range (i.comp f))
  let χ {k : Type} [Field k] (f : k →+* E) := (H f).inducedClassFun 1
  have le {k : Type} [Field k] (f : k →+* E) : H (.id E) ≤ H f :=
    _root_.fixingSubgroup_antitone _ _ (Set.range_comp_subset_range f i)
  -- By Galois theory the intersection belongs to the subgroup that `H φ` and `H ψ` generate.
  have sup_eq : H φ ⊔ H ψ = H θ := by
    have galois := IsGalois.intermediateFieldEquivSubgroup.map_inf
      (i.comp φ).toRatAlgHom.fieldRange (i.comp ψ).toRatAlgHom.fieldRange
    refine galois.symm.trans (congrArg (_root_.fixingSubgroup Gal(N/ℚ)) ?_)
    simp [Set.range_comp, inter, Set.image_inter i.injective, RingHom.toRatAlgHom]
  -- The mean of `W` is zero, as each `χ f` has mean one.
  let W := χ (.id E) + χ θ - (χ φ + χ ψ)
  have mean : 𝔼 σ, W σ = (0 : ℕ) := by
    simp [W, χ, Finset.expect_sub_distrib, Finset.expect_add_distrib,
      Subgroup.expect_inducedClassFun]
  -- Its multiplicities are differences of dimensions of fixed spaces, and these are nonnegative.
  have natural : HasNatMultiplicities W := ⟨fun _ _ => by simp [W, χ], fun π => by
    obtain ⟨n, eq⟩ := Nat.exists_eq_add_of_le (π.finrank_fixedSpace_add_le (le φ) (le ψ))
    rw [sup_eq] at eq
    simp only [W, χ, map_sub, map_add, π.multiplicity_inducedClassFun_one]
    exact ⟨n, sub_eq_iff_eq_add'.2 (mod_cast eq)⟩⟩
  -- The terms of `W` belong to zeta functions, so the criterion for holomorphy applies.
  have regular : W ∈ meromorphicSubgroup N _ := by
    apply_rules [sub_mem, add_mem, inducedClassFun_one_mem_meromorphicSubgroup]
  obtain ⟨g, entire, -, eq⟩ := exists_differentiable_eq_of_hasNatMultiplicities mean regular natural
  refine ⟨g, entire, fun s hs => ?_⟩
  have product : g s * artinLSeries N (χ φ + χ ψ) s = artinLSeries N (χ (.id E) + χ θ) s := by
    simp [eq s hs, ← artinLSeries_add N _ _ hs, W]
  simpa only [artinLSeries_add N _ _ hs, χ, H, artinLSeries_inducedClassFun_fixingSubgroup _ hs]
    using product

/-- A Dedekind zeta function has no zero with `re s > 1`, where it is an exponential. -/
theorem dedekindZeta_ne_zero (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s ≠ 0 :=
  dedekindZeta_eq_ofLogDeriv_vonMangoldt K hs ▸ LSeries.ofLogDeriv_ne_zero

/-- **Dedekind's conjecture.** For an extension `K / k` of number fields, Galois or not, the
quotient `ζ_K / ζ_k` is entire: there is an entire `g` with `g ζ_k = ζ_K` on `re s > 1`. -/
theorem exists_differentiable_mul_dedekindZeta_eq (k K : Type) [Field k] [NumberField k] [Field K]
    [NumberField K] [Algebra k K] :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s * dedekindZeta k s = dedekindZeta K s := by
  -- Take `k` for both subfields, and cancel one factor `ζ_k`.
  let φ := algebraMap k K
  obtain ⟨g, entire, eq⟩ := exists_differentiable_mul_dedekindZeta_mul_eq φ φ φ (by simp)
  exact ⟨g, entire, fun s hs =>
    mul_right_cancel₀ (dedekindZeta_ne_zero k hs) ((mul_assoc ..).trans (eq s hs))⟩

/-- **Brauer's question.** For number fields `K` and `M` in a field of characteristic zero, with
compositum `K M`, the quotient `ζ_{K M} ζ_{K ∩ M} / (ζ_K ζ_M)` is entire: there is an entire `g`
with `g ζ_K ζ_M = ζ_{K M} ζ_{K ∩ M}` on `re s > 1`. For `K` and `M` normal over `K ∩ M` this is due
to Brauer, A note on zeta-functions of algebraic number fields, 1973. -/
theorem exists_differentiable_mul_dedekindZeta_eq_sup_mul_inf {Ω : Type} [Field Ω] [CharZero Ω]
    (K M : IntermediateField ℚ Ω) [NumberField K] [NumberField M]
    [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)] :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re →
      g s * (dedekindZeta K s * dedekindZeta M s) =
        dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s := by
  -- Take `E = K M`. The elements of `E` that come from `K ∩ M` are those that come from both
  -- fields.
  refine exists_differentiable_mul_dedekindZeta_mul_eq (inclusion le_sup_left).toRingHom
    (inclusion le_sup_right).toRingHom (inclusion inf_le_sup).toRingHom ?_
  ext x
  simp [Subtype.ext_iff]

end NumberField
