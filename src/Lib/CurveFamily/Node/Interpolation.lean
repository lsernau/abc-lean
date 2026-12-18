import Lib.CurveFamily.Node.Local
import Lib.Curve.CanonicalNorm.Model

/-!
# Interpolation by sections of `ωⁿ` on a stable model

This file constructs pluricanonical forms on a stable model with prescribed values and first
derivatives. Let `M` be a stable model, without marks, of a function field `L / K` in one variable
over a valuation ring `O` of the algebraically closed field `K`, and let `θ` be a local generator of
its dualising sheaf `ω`. A section of `ωⁿ` is written `φ (dx)ⁿ` with `φ ∈ canonicalBall O x n`; its
local coefficient is `φ (dx)ⁿ / θⁿ`, and derivatives are taken with `d / θ`.

For `n ≥ 6` these sections separate closed points and have at a place the value and derivative of
any function that is regular at the point below it (`IsStable.exists_valueAt_eq`). The reason is
that they interpolate any local functions modulo the ideal sheaf `J` of a horizontal Cartier
divisor, if `J` has degree at least `-4` on all components
(`IsStable.exists_localCoeff_eq_add_mul_gen`; classically, `H¹(ωⁿ ⊗ J) = 0`), and that each place
is a zero of such a sheaf of degree at least `-2`, so that a product of two of these serves. The
result is used in `New.Curves.CanonicalClass.NodeValue.StableModel` and
`New.Curves.CanonicalClass.ChangeOfField`.

Reference: Deligne–Mumford, The irreducibility of the space of curves of given genus, 1969, §1, Thm
1.2 and Corollary.
-/

open IsLocalRing Module WithZero

noncomputable section

namespace Curve.Model

variable {K L : Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
  [IsFunctionField K L] {x : L} {n : ℕ}

variable {O : ValuationSubring K} {M : Model O L}

/-- On a nodal model each place is a zero of an ideal sheaf, given as a Cartier divisor with regular
local generators, that has degree at least `-2` on every component. -/
theorem IsNodal.exists_ideal_value_eq_zero (hM : M.IsNodal) (Q : Place K L) :
    ∃ J : M.CartierDivisor, (∀ p, J.gen p ∈ p) ∧ Q.value (J.gen (M.sp Q)) = 0 ∧
      ∀ V ∈ M.components, -2 ≤ (J.special V).deg := by
  -- Take a uniformiser `s` that vanishes at `Q` as the generator at the point below `Q`, and `1` at
  -- the other points.
  classical
  let p := M.sp Q
  obtain ⟨s₀, hs₀⟩ := hM.exists_isBranchUniformizer p
  let s := s₀ - algebraMap O _ (evalAt rfl s₀)
  have hs : M.IsBranchUniformizer p s := hs₀.sub_algebraMap (hs₀.evalAt_mem_maximalIdeal rfl)
  have zero : Q.value (s : L) = 0 := Q.value_eq_zero (valuation_sub_evalAt_lt_one rfl s₀)
  let J := CartierDivisor.ofLocalGenerators (B := {p}) (s := fun _ ↦ s) <| by
    simpa using fun _ ↦ hs.isUnitIn
  refine ⟨J, by simp +contextual [J, apply_ite], by simpa [J, p] using zero, fun V hV ↦ ?_⟩
  -- On a component this is the ideal of the set `B` of the branches through the point. There are at
  -- most two.
  let B := {P | M.point ⟨V, P⟩ = p}
  have finite : B.Finite := finite_setOf_point_mem (Set.finite_singleton _) hV
  have special : J.special V = -.ofSet B := by
    ext P
    have simple (eq : M.point ⟨V, P⟩ = p) : P.ord (V.red s) = 1 := hs ⟨V, P⟩ ⟨hV, eq⟩
    simp +contextual [J, B, Finsupp.filter_apply, simple, neg_ite, Divisor.ofSet_apply finite]
  have few : B.ncard ≤ (M.branchesAt p).ncard := Set.ncard_le_ncard_of_injOn (⟨V, ·⟩)
    (fun _ on ↦ ⟨hV, on⟩) (by simp [Set.InjOn]) (M.finite_branchesAt p)
  grw [special, map_neg, Divisor.deg_ofSet finite, few, hM.ncard_branchesAt_le_two, Nat.cast_two]

variable (hM : M.IsStable ∅) (hx : diff K x ≠ 0) (hn : 6 ≤ n)
include hM hx hn

/-- **Interpolation modulo an ideal sheaf.** Let `n ≥ 6`, and let the ideal sheaf `J` of a
horizontal Cartier divisor have degree at least `-4` on each component of a stable model. Then some
section of `ωⁿ` has at each closed point `p` a local coefficient that is congruent modulo `J` to a
given function `t p` in the local ring. -/
theorem IsStable.exists_localCoeff_eq_add_mul_gen {J : M.CartierDivisor} (ideal : ∀ p, J.gen p ∈ p)
    (degree : ∀ V ∈ M.components, -4 ≤ (J.special V).deg) {t : Subalgebra O L → L}
    (regular : ∀ p, t p ∈ p) : ∃ φ ∈ canonicalBall O x n, ∀ Q, ∃ r ∈ M.sp Q,
      M.localCoeff (M.sp Q) x n φ = t (M.sp Q) + r * J.gen (M.sp Q) := by
  -- As `ω` has positive degree, `n ω + J` has a larger degree than `ω`. Apply Mittag-Leffler.
  have nodal := hM.isNodal
  obtain ⟨f, hf⟩ := M.exists_isSeparatingOnComponents
  have large (V) (hV : V ∈ M.components) :
      M.logDegree ∅ V < (((n : ℤ) • nodal.dualisingDivisor hf + J).special V).deg := by
    simp only [CartierDivisor.add_special, CartierDivisor.smul_special, map_add, map_zsmul,
      nodal.deg_dualisingDivisor_special hf hV, smul_eq_mul]
    nlinarith [hM.logDegree_pos V hV, degree V hV]
  obtain ⟨ψ, hψ, congruent⟩ := nodal.exists_mem_sections_prescribed_mod large ideal regular
  obtain ⟨φ, rfl : φ * derivation K f x ^ n = ψ⟩ :=
    mul_right_surjective₀ (pow_ne_zero n (derivation_ne_zero hf.diff_ne_zero hx)) ψ
  refine ⟨φ, (nodal.mul_mem_sections_iff hx hf).1 (by simpa using hψ), fun Q ↦ ?_⟩
  obtain ⟨b, hb, eq⟩ := M.exists_point_eq_sp Q
  obtain ⟨r, hr, coefficient⟩ := congruent _ ⟨b, hb, rfl⟩
  exact eq ▸ ⟨r, hr, (nodal.mul_formRatio_pow_eq_div_gen hf).trans coefficient⟩

/-- **Sections of `ωⁿ` separate points and take prescribed first derivatives.** Let `n ≥ 6`, let `Q`
and `Q'` be places, and let `g` be regular at the point of a stable model below `Q`. Then the local
coefficient of some section of `ωⁿ` has the same value as `g` at `Q`, vanishes at `Q'` if this place
lies above another point, and has the same derivative `d / θ` as `g` at `Q` if `Q' = Q`. -/
theorem IsStable.exists_valueAt_eq (Q Q' : Place K L) {g : L} (hg : g ∈ M.sp Q) :
    ∃ φ ∈ canonicalBall O x n, M.valueAt Q x n φ = Q.value g ∧
      (M.sp Q' ≠ M.sp Q → M.valueAt Q' x n φ = 0) ∧
      (Q' = Q → Q.value (M.localDeriv (M.sp Q) (M.localCoeff (M.sp Q) x n φ)) =
        Q.value (M.localDeriv (M.sp Q) g)) := by
  -- Let the ideal sheaf `J P` vanish at the place `P`. Interpolate `g` below `Q`, and zero
  -- elsewhere, modulo the product of `J Q` and `J Q'`.
  classical
  choose J ideal zero degree using hM.isNodal.exists_ideal_value_eq_zero
  let t := Pi.single (M := fun _ ↦ L) (M.sp Q) g
  have regular (p) : t p ∈ p := by simp +contextual [t, Pi.single_apply, apply_ite, hg]
  obtain ⟨φ, hφ, congruent⟩ := hM.exists_localCoeff_eq_add_mul_gen hx hn (J := J Q + J Q')
    (fun p ↦ mul_mem (ideal Q p) (ideal Q' p))
    (fun V hV ↦ by simpa using add_le_add (degree Q V hV) (degree Q' V hV)) regular
  -- Below `P` the coefficient is `t + r y y'`, where the generator `y` has the value zero at `Q`,
  -- and `y'` at `Q'`. Values of regular functions multiply.
  choose r hr eq using congruent
  have value_mul {P a a'} (ha : a ∈ M.sp P) (ha' : a' ∈ M.sp P) :
      P.value (a * a') = P.value a * P.value a' :=
    P.value_mul P.deg_eq_one (sp_subset_ring P ha) (sp_subset_ring P ha')
  refine ⟨φ, hφ, ?value, fun ne ↦ ?separate, fun same ↦ ?derivative⟩
  case value => simp [valueAt_apply, eq, t, value_mul, mul_mem, hr, ideal, zero]
  case separate => simp [valueAt_apply, eq, t, ne, value_mul, mul_mem, hr, ideal, zero]
  case derivative =>
    -- By Leibniz' rule each term of the derivative of `r y²` has a factor `y`, the generator.
    have keeps {a} (ha : a ∈ M.sp Q) : M.localDeriv (M.sp Q) a ∈ M.sp Q :=
      hM.isNodal.localDeriv_mem (M.exists_point_eq_sp Q) ha
    simp [eq, same, t, mul_add, value_mul, mul_mem, hr, ideal, zero, keeps (hr Q),
      keeps (ideal Q _)]

end Curve.Model
