import Lib.Curve.Residue.Coefficient
import Lib.LinearAlgebra.Subspace.Coordinates

/-!
# Serre duality and the Riemann–Roch theorem

This file proves the Riemann–Roch theorem and its usual corollaries, which most later files on
curves use. Let `K/k` be a function field of one variable over a perfect field, `g` the dimension of
its space of regular differentials, and `ω` a nonzero differential. Write `A(D)` for the
repartitions (adeles) with poles bounded by `D`, and `H¹(D)` for the quotient of all repartitions by
`A(D) + K`.

The sum of residues `α ↦ ∑ res_P (α_P ω)` (`residueSum ω`) vanishes on `A(D) + K` if and only if
`div ω ≥ D`. By Weil's dimension count, any two linear forms that vanish on `A(D) + K` are dependent
over `K`. So the dual of `H¹(D)` is `L(div ω - D)` (`Repartition.serre_duality`). As
`ℓ(D) - dim H¹(D) - deg D` is constant, this gives `ℓ(D) - ℓ(div ω - D) = deg D + 1 - g` if `k` is
algebraically closed in `K` (`riemann_roch`); the corollaries assume this too. The last section
shows that a rational function field has genus zero.

Reference: Serre, Groupes algébriques et corps de classes, 1959, ch. II; Stichtenoth, Algebraic
Function Fields and Codes, 1993, §1.5, §4.3.
-/

open IntermediateField Module Polynomial WithZero

noncomputable section

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
  {D : Divisor k K}

/-- A function field of one variable has a nonzero differential. -/
instance : Nontrivial Ω[K⁄k] := nontrivial_of_finrank_eq_succ (finrank_kaehlerDifferential k K)

/-! ### Serre duality -/

namespace Repartition

/-- The linear forms that vanish on `A(D) + K` form a space of dimension `i(D) = dim H¹(D)`. -/
theorem finrank_dualAnnihilator (D : Divisor k K) :
    finrank k D.approximable.dualAnnihilator = D.speciality :=
  D.approximable.dualQuotEquivDualAnnihilator.finrank_eq.symm.trans Subspace.dual_finrank_eq

/-- **Weil's theorem that the Weil differentials have dimension at most one**: two `k`-linear forms
on repartitions that vanish on `A(D) + K` (`D.approximable`) are linearly dependent over `K`. -/
theorem not_linearIndependent {φ : Fin 2 → Dual k (repartitions k K)}
    (hφ : ∀ i, φ i ∈ D.approximable.dualAnnihilator) : ¬LinearIndependent K φ :=
      fun independent ↦ by
  -- Otherwise, for `E` of large degree `n`, their multiples by `L(E)` span about `2 n` dimensions
  -- of forms on `H¹(D - E)`, which has dimension about `n`.
  obtain ⟨E, large⟩ := Divisor.exists_lt_deg k K (max D.deg (2 * D.deg + 3 * D.speciality))
  simp only [Submodule.mem_dualAnnihilator] at hφ
  have mem (f) (hf : f ∈ E.sections) (i) : f • φ i ∈ (D - E).approximable.dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).2 fun α hα ↦
      hφ i _ (by simpa using! Divisor.smul_mem_approximable hf hα)
  have := (D - E).approximable.dualQuotEquivDualAnnihilator.finiteDimensional
  have count : 2 * E.ell ≤ (D - E).speciality :=
    (independent.card_mul_finrank_le mem).trans_eq (finrank_dualAnnihilator _)
  have sections := D.ell_sub_speciality_sub_deg_eq E
  have forms : -((D - E).speciality : ℤ) = D.ell - D.speciality - E.deg := by
    grind [D.ell_sub_speciality_sub_deg_eq (D - E), (D - E).ell_eq_zero_of_deg_neg]
  omega

variable [PerfectField k] {ω : Ω[K⁄k]}

/-- For `ω ≠ 0`, the linear form `α ↦ ∑ res_P (α_P ω)` vanishes on `A(D) + K` if and only if
`div ω ≥ D`. -/
theorem residueSum_mem_dualAnnihilator_iff (hω : ω ≠ 0) :
    residueSum ω ∈ D.approximable.dualAnnihilator ↔ D ≤ divForm ω := by
  -- Residues detect poles, so the right side says that `res_P (g ω) = 0` if `ord_P g ≥ -D(P)`.
  simp only [Submodule.mem_dualAnnihilator, Finsupp.le_def, divForm_apply,
    ← Place.forall_res_smul_eq_zero_iff_le_ordForm _ hω]
  refine ⟨fun vanish P g hg ↦ ?_, fun vanish α hα ↦ ?_⟩
  · -- Test on the repartition that is `g` at `P` and zero elsewhere.
    simpa [Place.res] using vanish (g • Repartition.oneOn {P})
      (Submodule.mem_sup_left (Divisor.smul_oneOn_mem_boundedRepartitions.2 (by simpa using hg)))
  · -- Write `α = β + g` with `β` bounded by `D`; the residue theorem disposes of the function `g`.
    obtain ⟨β, hβ, _, ⟨g, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hα
    rw [map_add, residueSum_apply, residueSum_apply]
    simp [vanish _ _ (hβ _), finsum_res_eq_zero]

/-- The sum of residues against a nonzero differential is a nonzero linear form on repartitions. -/
theorem residueSum_ne_zero (hω : ω ≠ 0) : residueSum ω ≠ 0 := fun zero ↦ by
  -- Otherwise it vanishes on `A(div ω + P) + K`.
  let P : Place k K := Classical.arbitrary _
  have le : divForm ω + .single P 1 ≤ divForm ω :=
    (residueSum_mem_dualAnnihilator_iff hω).1 (by simp [zero])
  simpa using le P

/-- **Serre duality**: for `ω ≠ 0`, the linear forms on repartitions that vanish on `A(D) + K` are
exactly the forms `α ↦ ∑ res_P (α_P f ω)` with `f ∈ L(div ω - D)`. -/
theorem serre_duality (hω : ω ≠ 0) (D : Divisor k K) :
    D.approximable.dualAnnihilator = (divForm ω - D).sections.map
    (.smulRight .id (residueSum ω)) := by
  -- The residue sum of `f ω` vanishes on `A(D) + K` if and only if `f = 0` or `div (f ω) ≥ D`.
  have mem_iff (f : K) :
      f • residueSum ω ∈ D.approximable.dualAnnihilator ↔ f ∈ (divForm ω - D).sections := by
    obtain rfl | hf := eq_or_ne f 0
    · simp
    rw [← map_smul, residueSum_mem_dualAnnihilator_iff (smul_ne_zero hf hω),
      Divisor.mem_sections_iff_div_add_nonneg hf]
    simp [Finsupp.le_def, Place.ordForm_smul _ hf hω, ← add_sub_assoc]
  refine le_antisymm (fun φ hφ ↦ ?_) (Submodule.map_le_iff_le_comap.mpr fun f ↦ (mem_iff f).2)
  -- Such a form `φ` and the residue sum of `ω` vanish on `A(C) + K`, so they are proportional.
  let C := divForm ω ⊓ D
  have left : residueSum ω ∈ C.approximable.dualAnnihilator :=
    (residueSum_mem_dualAnnihilator_iff hω).2 inf_le_left
  have right : φ ∈ C.approximable.dualAnnihilator :=
    Submodule.dualAnnihilator_anti (Divisor.approximable_mono inf_le_right) hφ
  obtain ⟨f, rfl⟩ : ∃ f : K, f • residueSum ω = φ := by
    simpa [LinearIndependent.pair_iff' (residueSum_ne_zero hω)] using
      not_linearIndependent (φ := ![residueSum ω, φ]) (Fin.forall_fin_two.2 ⟨left, right⟩)
  exact ⟨f, (mem_iff f).1 hφ, rfl⟩

/-- For `ω ≠ 0`, the class of a repartition `α` in `H¹(div ω - D)` is zero if and only if
`∑ res_P (f α_P ω) = 0` for all `f ∈ L(D)`. -/
theorem mem_approximable_sub_iff (hω : ω ≠ 0) {α : repartitions k K} :
    α ∈ (divForm ω - D).approximable ↔ ∀ f ∈ D.sections, residueSum ω (f • α) = 0 := by
  simp [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ α,
    serre_duality hω]

/-- The class of a repartition `α` in `H¹(0)` is zero if and only if `∑ res_P (α_P η) = 0` for all
regular differentials `η`. -/
theorem mem_approximable_zero_iff {α : repartitions k K} :
    α ∈ (0 : Divisor k K).approximable ↔ ∀ η ∈ regularForms k K, residueSum η α = 0 := by
  obtain ⟨ω, hω⟩ := exists_ne (0 : Ω[K⁄k])
  simpa [← map_sections_divForm hω] using mem_approximable_sub_iff hω (D := divForm ω)

end Repartition

/-! ### The dimension of `H¹` -/

variable [PerfectField k] {ω : Ω[K⁄k]}

/-- Serre duality in dimensions: for `ω ≠ 0`, the index of speciality `i(D) = dim H¹(D)` equals
`ℓ(div ω - D)`. -/
theorem Divisor.speciality_eq_ell (hω : ω ≠ 0) (D : Divisor k K) :
    D.speciality = (divForm ω - D).ell := by
  rw [← Repartition.finrank_dualAnnihilator, Repartition.serre_duality hω]
  exact (Submodule.equivMapOfInjective _
    (smul_left_injective K (Repartition.residueSum_ne_zero hω)) _).finrank_eq.symm

/-- For `ω ≠ 0`, the space `H¹(D)` is zero if and only if `L(div ω - D)` is. -/
theorem Divisor.approximable_eq_top_iff (hω : ω ≠ 0) :
    D.approximable = ⊤ ↔ (divForm ω - D).ell = 0 := by
  rw [← speciality_eq_zero_iff, speciality_eq_ell hω]

/-- The genus is the dimension of `H¹(0)`. -/
theorem Divisor.speciality_zero : (0 : Divisor k K).speciality = genus k K := by
  obtain ⟨ω, hω⟩ := exists_ne (0 : Ω[K⁄k])
  rw [speciality_eq_ell hω, sub_zero, ell_divForm_eq_genus hω]

/-! ### Riemann–Roch -/

variable [IsIntegrallyClosedIn k K]

/-- If `k` is perfect and algebraically closed in `K`, then `ℓ(D) - i(D) = deg D + 1 - g`: the
constant is read off at `D = 0`, where `ℓ(0) = 1` and `i(0) = g` by duality. -/
theorem Divisor.ell_sub_speciality (D : Divisor k K) :
    (D.ell : ℤ) - D.speciality = D.deg + 1 - genus k K := by
  grind [ell_sub_speciality_sub_deg_eq 0 D, ell_zero, speciality_zero]

/-- **The Riemann–Roch theorem**: if `k` is perfect and algebraically closed in `K`, and `ω` is a
nonzero differential, then `ℓ(D) - ℓ(div ω - D) = deg D + 1 - g`. -/
theorem riemann_roch (hω : ω ≠ 0) (D : Divisor k K) :
    (D.ell : ℤ) - (divForm ω - D).ell = D.deg + 1 - genus k K :=
  D.speciality_eq_ell hω ▸ D.ell_sub_speciality

/-! ### Corollaries -/

/-- A canonical divisor has degree `2g - 2`. -/
theorem deg_divForm (hω : ω ≠ 0) : (divForm ω).deg = 2 * genus k K - 2 := by
  have canonical := riemann_roch hω (divForm ω)
  rw [sub_self, Divisor.ell_zero, ell_divForm_eq_genus hω] at canonical
  omega

/-- The `n`-fold multiple of a canonical divisor has degree `n (2g - 2)`. -/
theorem deg_nsmul_divForm (hω : ω ≠ 0) (n : ℕ) : (n • divForm ω).deg = n * (2 * genus k K - 2) := by
  simp [deg_divForm hω]

namespace Divisor

/-- **Riemann's inequality**: if `k` is perfect and algebraically closed in `K`, then
`ℓ(D) ≥ deg D + 1 - g`. -/
theorem deg_add_one_sub_genus_le_ell (D : Divisor k K) : D.deg + 1 - genus k K ≤ D.ell := by
  linarith [D.ell_sub_speciality, D.speciality.cast_nonneg (α := ℤ)]

/-- A divisor whose degree is at least the genus has a nonzero section, by Riemann's inequality. -/
theorem exists_mem_sections_ne_zero (hD : genus k K ≤ D.deg) : ∃ f ∈ D.sections, f ≠ 0 :=
  D.sections.ne_bot_iff.1 (mt ell_eq_zero_iff.2 (by grind [D.deg_add_one_sub_genus_le_ell]))

/-- **Riemann's theorem**: if `k` is perfect and algebraically closed in `K`, and `deg D ≥ 2 g - 1`,
then `H¹(D) = 0`: every repartition differs from a function by one with poles bounded by `D`. -/
theorem approximable_eq_top_of_le_deg (hD : 2 * genus k K - 1 ≤ D.deg) : D.approximable = ⊤ := by
  obtain ⟨ω, hω⟩ := exists_ne (0 : Ω[K⁄k])
  -- By duality its dimension is `ℓ(div ω - D)`, and this divisor has negative degree.
  have negative : (divForm ω - D).deg < 0 := by grind [deg_divForm hω]
  exact (approximable_eq_top_iff hω).2 (ell_eq_zero_of_deg_neg negative)

/-- If `deg D ≥ 2 g - 1`, then `ℓ(D) = deg D + 1 - g`. -/
theorem ell_eq_deg_add_one_sub_genus_of_le_deg (hD : 2 * genus k K - 1 ≤ D.deg) :
    (D.ell : ℤ) = D.deg + 1 - genus k K := by
  simpa [speciality_eq_zero_iff.2 (approximable_eq_top_of_le_deg hD)] using D.ell_sub_speciality

/-- If `deg D ≥ 2 g`, then no place `P` of degree one is a base point of `L(D)`: some function in
`L(D)` has order exactly `-D(P)` at `P`. -/
theorem exists_mem_sections_valuation_eq (hD : 2 * genus k K ≤ D.deg) {P : Place k K}
    (hP : P.deg = 1) :
    ∃ f ∈ D.sections, P.1 f = exp (D P) := by
  -- Neither `D` nor `D - P` is special, so `ℓ(D - P) = deg D - g` is less than
  -- `ℓ(D) = deg D + 1 - g`.
  have degree : (D - Finsupp.single P 1).deg = D.deg - 1 := by simp [hP]
  exact ell_sub_single_lt_iff.1 (by grind [ell_eq_deg_add_one_sub_genus_of_le_deg])

end Divisor

/-- For `g ≥ 2`, `n ≥ 2` and `dx ≠ 0`, the space `L(n div dx)` of regular `n`-canonical forms has
dimension `(2 n - 1) (g - 1)`. -/
theorem finrank_pluricanonical {x : K} (hx : diff k x ≠ 0) (hg : 2 ≤ genus k K) {n : ℕ}
    (hn : 2 ≤ n) : (finrank k (pluricanonical k x n) : ℤ) = (2 * n - 1) * (genus k K - 1) := by
  have deg_eq := deg_nsmul_divForm hx n
  have le_deg : 2 * genus k K - 1 ≤ (n • divForm (diff k x)).deg := by nlinarith
  rw [← Divisor.ell, Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg le_deg, deg_eq]
  ring

/-! ### Genus zero -/

omit [IsFunctionField k K] [IsIntegrallyClosedIn k K] in
/-- A rational function field has genus zero. -/
theorem genus_eq_zero_of_adjoin_eq_top {t : K} (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    genus k K = 0 := by
  -- The function `1 ∈ L(0)` spans `K` over `k(t)`, so `H¹(0) = 0`.
  have separating : IsSeparating k t := .of_adjoin_eq_top ht htop
  have : IsFunctionField k K := ⟨t, separating⟩
  have one_mem : 1 ∈ (0 : Divisor k K).sections := by simp
  have spans (f : K) : f ∈ Submodule.span k⟮t⟯ ((0 : Divisor k K).sections : Set K) := by
    simpa [smul_def] using
      Submodule.smul_mem _ (⟨f, htop.ge trivial⟩ : k⟮t⟯) (Submodule.subset_span one_mem)
  rw [← Divisor.speciality_zero, Divisor.speciality_eq_zero_iff]
  exact Divisor.approximable_eq_top_of_span_eq_top separating (Submodule.eq_top_iff'.2 spans)

end Curve
