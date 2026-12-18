import Lib.StableReduction.Models.Cartier
import Lib.StableReduction.Models.LagrangeBasis

/-!
# Degrees of Cartier divisors on a model

This file compares degrees and genera on the generic and the special fibre of a model of a curve.
`L / K` is a function field in one variable, `K` is algebraically closed, and `M` is a normal model
of `L / K` over a valuation ring `W` of `K`.

The degree of a Cartier divisor on the generic fibre is the sum of its degrees on the components of
the special fibre (`CartierDivisor.deg_generic`). Riemann–Roch and a count of sections give an
inequality of Euler characteristics, which is applied to all multiples of the divisor. For the zero
divisor it is the genus inequality `∑ (g_V - 1) ≤ g - 1` (`sum_genus_sub_one_le`), used for the
Fermat septic surface. For `Models.ResidueDisc`, `deg_divAt` counts the zeros and poles of a
function in a formal fibre, the set of places that specialise to a closed point.

Reference: Green, Recent results in the theory of constant reductions, JTNB 1991, §2 (Mathieu,
Lamprecht, Matignon), 5.4; Green, Roquette, An introduction to Deuring's theory of constant
reductions, 2021, Thm 13.
-/

open IsLocalRing Module FunctionField

noncomputable section

namespace Curve.Model

variable {K L : Type*} [Field K] [IsAlgClosed K] {W : ValuationSubring K} [Field L] [Algebra K L]
  [IsFunctionField K L] {M : Model W L}

/-- A Cartier divisor has at most as many independent sections on the generic fibre as its
restrictions to the normalised components have together. -/
theorem CartierDivisor.ell_generic_le_sum_special (D : M.CartierDivisor) :
    D.generic.ell ≤ ∑ V ∈ M.components, (D.special V).ell := by
  -- Sections with independent reductions give independent members of the product of the `L(D_V)`.
  obtain ⟨e, mem, independent⟩ := M.exists_linearIndependent_red D.generic
  let v (j) (V : M.components) : (D.special V).sections := ⟨V.1.red (e j), fun P ↦
    D.redValuation_le (b := ⟨V, P⟩) V.2 (isLocalSection_of_mem_sections (mem j) _)⟩
  replace independent : LinearIndependent (ResidueField W) v :=
    .of_comp (.piMap fun V : M.components ↦ (D.special V).sections.subtype) independent
  simpa [finrank_pi_fintype, ← M.components.sum_coe_sort] using! independent.fintype_card_le_finrank

/-- The Euler characteristic `deg D + 1 - g` of a Cartier divisor on the generic fibre is at most
the sum of the Euler characteristics of the divisors it induces on the normalised components. -/
theorem CartierDivisor.deg_generic_sub_genus_le_sum_special (D : M.CartierDivisor) :
    D.generic.deg - (genus K L - 1) ≤ ∑ V ∈ M.components, ((D.special V).deg - (V.genus - 1)) := by
  -- Add a large multiple `H` of the poles of a function, which has at least the degree of its
  -- restrictions.
  obtain ⟨f, hf⟩ := M.exists_isNormalizationAlong
  obtain ⟨n, large⟩ :=
    (D.eventually_lt_deg_special hf.deg_special_poles_pos fun V ↦ 2 * V.genus).exists
  set H := (n : ℤ) • poles hf
  have deg_le : ∑ V ∈ M.components, (H.special V).deg ≤ H.generic.deg := by
    simpa [H, poles, ← Finset.mul_sum] using mul_le_mul_of_nonneg_left
      (sum_deg_poles_red_le hf.transcendental fun _ ↦ hf.mem_components_iff.1) n.cast_nonneg
  -- The claim holds for the sum, which has at most as many sections as its restrictions together.
  let E := H + D
  have le := calc
    E.generic.deg - (genus K L - 1) ≤ E.generic.ell := by
      grind [E.generic.deg_add_one_sub_genus_le_ell]
    _ ≤ ∑ V ∈ M.components, ((E.special V).ell : ℤ) := mod_cast E.ell_generic_le_sum_special
    _ = ∑ V ∈ M.components, ((E.special V).deg - (V.genus - 1)) :=
      Finset.sum_congr rfl fun V hV ↦ by -- by Riemann–Roch, as the degrees are large
        grind [Divisor.ell_eq_deg_add_one_sub_genus_of_le_deg (D := E.special V), large V hV]
  simp only [E, add_generic, add_special, map_add, add_sub_assoc, Finset.sum_add_distrib] at le
  omega

variable (M) in
/-- **The genus inequality** (Mathieu): `∑ (g_V - 1) ≤ g - 1`, where `g` is the genus of `L` and
`g_V` that of the residue field of the component `V`. There is no term for the points where
components meet. -/
theorem sum_genus_sub_one_le : ∑ V ∈ M.components, (V.genus - 1 : ℤ) ≤ genus K L - 1 := by
  -- This is the case of the zero divisor.
  simpa [-neg_sub, -Finset.sum_sub_distrib]
    using (0 : M.CartierDivisor).deg_generic_sub_genus_le_sum_special

/-- **Constancy of the degree.** The degree of a Cartier divisor on the generic fibre is the sum of
its degrees on the components of the special fibre. -/
theorem CartierDivisor.deg_generic (D : M.CartierDivisor) :
    D.generic.deg = ∑ V ∈ M.components, (D.special V).deg := by
  -- All multiples of the difference `a` are bounded.
  let a := D.generic.deg - ∑ V ∈ M.components, (D.special V).deg
  let c : ℤ := genus K L - 1 - ∑ V ∈ M.components, (V.genus - 1 : ℤ)
  have bounded (n : ℤ) : n * a ≤ c := by
    have le := (n • D).deg_generic_sub_genus_le_sum_special
    rw [Finset.sum_sub_distrib] at le
    simp only [smul_generic, smul_special, map_zsmul, smul_eq_mul, ← Finset.mul_sum] at le
    linear_combination le
  -- But if `a ≠ 0`, one of the multiples `± (c + 1) a` exceeds the bound `c ≥ 0`.
  have zero : a = 0 := by nlinarith [bounded 0, bounded (c + 1), bounded (-(c + 1))]
  exact sub_eq_zero.1 zero

/-- A sum over the branches through a closed point `p` is the sum, over the components, of the sums
over the places of their residue fields that lie above `p`. -/
theorem finsum_branchesAt {A : Type*} [AddCommMonoid A] {p : Subalgebra W L} (F : Branch W L → A) :
    ∑ᶠ b ∈ M.branchesAt p, F b = ∑ V ∈ M.components, ∑ᶠ (P) (_ : M.point ⟨V, P⟩ = p), F ⟨V, P⟩ := by
  let S (V : ConstantReduction W L) :=
    ((M.finite_branchesAt p).preimage (f := Sigma.mk V) sigma_mk_injective.injOn).toFinset
  have branchesAt_eq : M.branchesAt p = M.components.sigma S := by
    ext b
    simp [S, branchesAt]
  rw [branchesAt_eq, finsum_mem_coe_finset, Finset.sum_sigma]
  exact Finset.sum_congr rfl fun V hV ↦ by simp [← finsum_mem_finset_eq_sum, S, branchesAt, hV]

variable {p : Subalgebra W L} {x : L} {Q : Place K L}

theorem divAt_apply (hQ : M.sp Q = p) : M.divAt p x Q = Q.ord x := by simp [divAt, hQ]

theorem sp_eq_of_divAt_ne_zero (ne : M.divAt p x Q ≠ 0) : M.sp Q = p :=
  by_contra fun off ↦ ne (by simp [divAt, off])

theorem divAt_nonneg (hx : x ∈ p) : 0 ≤ M.divAt p x := fun Q ↦ by
  simpa [divAt, Finsupp.filter_apply, apply_ite] using fun hQ ↦ ord_nonneg_of_mem_sp (hQ.ge hx)

/-- If `x` is a unit along the components through the closed point `p`, then its number of zeros
minus poles in the formal fibre of `p` is the sum of the orders of its reductions at the branches
through `p`. -/
theorem deg_divAt (hx : ∀ b ∈ M.branchesAt p, IsUnitIn b.1.ring x) :
    (M.divAt p x).deg = ∑ᶠ b ∈ M.branchesAt p, b.ord x := by
  -- The part of `-div x` through `p` is Cartier, so its generic and special degrees agree.
  classical
  let I := CartierDivisor.ofLocalGenerators (M := M) (B := {p}) (s := fun _ ↦ x) (by simpa)
  have generic : I.generic = -M.divAt p x := by simp [I]
  have special (V) : (I.special V).deg = -∑ᶠ (P) (_ : M.point ⟨V, P⟩ = p), P.ord (V.red x) := by
    simp [I, Divisor.deg_filter]
  simpa [generic, special, finsum_branchesAt, Branch.ord] using I.deg_generic

end Curve.Model
