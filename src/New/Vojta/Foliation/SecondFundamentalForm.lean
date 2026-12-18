import New.Vojta.TangentLifting.SlowFamilies
import New.Vojta.TangentLifting.MovingSpaces
import Lib.NumberField.Adelic.Quotient
import Lib.LinearAlgebra.Determinant.MaximalMinors
import New.Vojta.Foliation.Calculus

/-!
# Derivatives modulo a small algebraic space

The algebraicity criterion for foliations (`Foliation.Algebraicity`, for step 10 of the overview)
differentiates osculating spaces many times, and each derivative may lose only a small fraction of
the unit of height `J`. This file gives that bound. The point `t ∈ k ^ U` is generic, so *small
algebraic* numbers (roots of polynomials of bounded degree and height over `t`) behave like
algebraic functions of `t`; write `∂ᵤ` for `P.deriv u`. The terms `𝓈 s` of a fast-growing sequence,
below the room `A`, bound the data (`Foliation.GenericPoint`). Let `M ⊆ k ^ ι` have an echelon
basis `E` whose entries are small algebraic numbers of height `O(J)`. This holds if small algebraic
vectors span `M` and its Plücker height is `O(J)` (`isSmallAlgebraicFamily_echelonBasis`, which
`Foliation.ExteriorDerivative` also reads).
The *second fundamental form* `II(u, x)` of `M` is `∂ᵤ x` modulo `M`,
which is linear in `x ∈ M` as `∂ᵤ (c x) ≡ c ∂ᵤ x` (`secondFundamentalForm`).

Main result (`exists_supNorm_secondFundamentalForm_add_le`): there are a few numbers `g` such that
at each place `II(u, x)` is within `‖dlog g (u)‖ ‖x‖` of `M`, up to the factor `exp (J / 𝓈 s)` at
infinity. The data grow to `𝓈 (s + 14)`. The `g` are few sums of the maximal minors of `E`, which
bound the derivatives of the ratios of all minors (`TangentLifting.SlowFamilies`); Cramer's rule at
the largest minor does the rest.
-/

open NumberField Set Module Submodule Matrix Size LogTangent Real
open AdelicNorm (supNorm supNorm_apply_le_iff)

namespace Foliation

variable {k : Type} [Field k] [NumberField k] {U ι : Type} [Fintype U]
    [Fintype ι]

namespace DegreeHeightScale.GenericPoint

variable {Λ : DegreeHeightScale k} {P : Λ.GenericPoint U} {𝓈 : GrowthScale} {s : ℕ}
  {M : Submodule k (ι → k)}

/-- An echelon basis (the identity matrix in its pivot columns) is about as simple as the space.
Let `M`, in at most `a = 𝓈 s ≤ A` coordinates, have height at most `a J`, where `J` is the unit of
height. Let it be spanned by vectors whose entries are small algebraic (`IsSmallAlgebraic`: roots of
polynomials over the generic point) with the bound `a`. Then an echelon basis `E` of `M` has at most
`b = 𝓈 (s + 2)` entries, small algebraic with the bound `b` and of height at most `b J`. -/
theorem isSmallAlgebraicFamily_echelonBasis (count : Fintype.card ι ≤ 𝓈 s)
    (hA : 𝓈 s ≤ P.room) (hM : M.IsSpannedBy (P.IsSmallAlgebraic (𝓈 s)))
    (height : (supNorm k ι).height M ≤ 𝓈 s * Λ.J) (E : M.EchelonBasis) :
    P.IsSmallAlgebraicFamily (𝓈 (s + 2)) (Function.uncurry E.row) := by
  have rank_le : finrank k M ≤ 𝓈 s := M.finrank_le_card.trans count
  have row (b) : P.IsSmallAlgebraic (𝓈 s + 1) (E.row b) :=
    isSmallAlgebraic_echelonBasis hM (count.trans hA) le_rfl Empty.elim nofun (by simp) E b
  refine ⟨by small, fun ⟨b, l⟩ ↦ (row b).mono (by small) l, fun ⟨b, l⟩ ↦ ?_⟩
  calc absLogHeight₁ (E.row b l) ≤ 𝓈 s * Λ.J := (E.absLogHeight₁_le b l).trans height
    _ ≤ _ := mul_le_mul_of_nonneg_right (by small) Λ.J_pos.le

open TrivSqZeroExt DualNumber Vojta.TangentLift

variable (P) in
/-- The number `x` moving along the vector `u`: the dual number `x + ε ∂ᵤ x`, the value of the
algebraic function `x` at the point `t + ε u`. -/
noncomputable abbrev withDeriv (u : U → k) (x : k) : k[ε] := inl x + inr (P.deriv u x)

variable (P) in
/-- Numbers `g` that move along `u` are slow for one simple pole `c`, with the bound
`‖dg(u) / g‖`. -/
theorem exists_forall_isSlow_withDeriv (g : ι → k) (w u) :
    ∃ c, w.abs c ≤ exp w.valueGroupStep * P.dlogNorm g w u ∧
      ∀ l, IsSlow w c (P.dlogNorm g w u) {P.withDeriv u (g l)} :=
  have ⟨c, pole, near⟩ := logTangentNorm_le_iff.1 (le_refl (P.dlogNorm g w u))
  ⟨c, pole, fun l ↦ (isSlow_singleton_iff pole).2
    ⟨by simp +contextual, by simpa [dlog_eq_div] using near l⟩⟩

/-- **Values of polynomials move by the chain rule.** Let `y` be a family with the bound `a ≤ A` and
`Q` an integer polynomial of size `a`. Then the value of `Q` at the moving point `y + ε dy(u)` is
the number `Q(y)` moving along `u`. -/
theorem IsSmallAlgebraicFamily.aeval_withDeriv {a : ℕ} {y : ι → k}
    (hy : P.IsSmallAlgebraicFamily a y) (ha : a ≤ P.room) {Q : MvPolynomial ι ℤ}
    (size : PolySizeLE a Q) (u) : Q.aeval (P.withDeriv u ∘ y) = P.withDeriv u (Q.aeval y) := by
  rw [withDeriv, deriv_aeval (by linarith [hy.card_le]) hy.isSmallAlgebraic.mono
    (size.mono (by small [P.le_level]))]
  exact MvPolynomial.aeval_inl_add_inr ..

/-- **Small derivatives of the Plücker point give a small second fundamental form.** Let `E` be an
echelon basis of `M` with `m` rows, and move it along `v` to the matrix `E + ε dE(v)` over the dual
numbers. Let its maximal minors be slow at the place `w` (`IsSlow w c ρ`): their ratios to the
largest have derivatives at most `ρ`, up to the simple pole `c`. Then for `x ∈ M` the vector
`II(v, x)` is within `ρ ‖x‖` of `M` at a prime, and within `m ρ ‖x‖` at an infinite place. -/
theorem exists_supNorm_add_le_of_isSlow (E : M.EchelonBasis) {v w c ρ}
    (slow : IsSlow w c ρ (range ((of E.row).map (P.withDeriv v)).maximalMinor))
    {x : ι → k} (hx : x ∈ M) : ∃ z ∈ M, supNorm k ι w (P.secondFundamentalForm E v x + z) ≤
      finrank k M ^ w.arch * ρ * supNorm k ι w x := by
  -- Modulo `ε` the minor at the pivots is `1`.
  set C := (of E.row).map (P.withDeriv v)
  have unit : (C.submatrix id E.pivot).map (fstHom k k k) = 1 :=
    Matrix.ext fun a b ↦ by simpa [C] using! E.row_pivot a b
  have pivot : (C.maximalMinor E.pivot).fst ≠ 0 :=
    ((fstHom k k k).map_det (C.submatrix id E.pivot)).trans_ne (by simp [unit])
  -- Let `b` be the largest coordinate of `x ≠ 0`.
  obtain rfl | ne := eq_or_ne x 0
  · exact ⟨0, zero_mem _, by simp⟩
  obtain ⟨l₁, ne, largest⟩ := exists_ne_zero_forall_map_le w.abs ne
  set b := x l₁
  -- The integral vector `x / b` is the position of a slow vector `u C`.
  obtain ⟨u, rests, moves⟩ := slow.exists_isSlow_vecMul pivot fun a ↦ x (E.pivot a) / b
  have position (l) : ((u ᵥ* C) l).fst = x l / b := by
    simpa [vecMul, dotProduct, fst_sum, C, rests, Finset.sum_div, div_mul_eq_mul_div] using
      congr($(E.eq_sum x hx) l / b).symm
  have rate (l) : w.abs ((u ᵥ* C) l).snd ≤ finrank k M ^ w.arch * ρ := by
    simpa using moves.abs_snd_le (by simpa [position, div_le_one, ne]) ⟨l, rfl⟩
  -- By the product rule its velocity is `II(v, x) / b` modulo `M`.
  let z := ∑ a, ((u a).snd * b) • E.row a
  have velocity (l) : (P.secondFundamentalForm E v x + z) l = ((u ᵥ* C) l).snd * b := by
    simp [secondFundamentalForm_apply E, z, vecMul, dotProduct, snd_sum, C, rests, Finset.sum_mul,
      add_mul, mul_right_comm _ _ b, ne, Finset.sum_add_distrib]
  have nonneg : 0 ≤ finrank k M ^ w.arch * ρ := (w.abs.nonneg _).trans (rate l₁)
  have b_le : w.abs b ≤ supNorm k ι w x := (supNorm_apply_le_iff w).1 le_rfl _
  grw [← b_le]
  exact ⟨z, E.sum_smul_mem _, (supNorm_apply_le_iff w).2 fun l ↦ by grw [velocity, map_mul, rate]⟩

variable (count : Fintype.card ι ≤ 𝓈 s)
include count

open MvPolynomial in
/-- **A bound for the second fundamental form.** Let the entries of an echelon basis `E` of `M` be
algebraic over the generic point, with bounded equations and height `O(J)`
(`IsSmallAlgebraicFamily`). Then there are a few such numbers `g` for which, at each place and for
all `x ∈ M`, the distance of `II(u, x)` from `M` is at most `‖dg(u) / g‖ ‖x‖`, times `exp (J / 𝓈 s)`
at infinity. So the form is small along vectors that are short for `g`. Here `𝓈 s` bounds the
dimension and `E`, and `𝓈 (s + 14)` bounds `g`; by `room` all these numbers can be differentiated
like functions. -/
theorem exists_supNorm_secondFundamentalForm_add_le (room : 𝓈 (s + 20) ≤ P.room)
    (E : M.EchelonBasis)
    (entries : P.IsSmallAlgebraicFamily (𝓈 s) (Function.uncurry E.row)) :
    ∃ (κ : Type) (_ : Fintype κ) (g : κ → k), P.IsSmallAlgebraicFamily (𝓈 (s + 14)) g ∧
      ∀ u w, ∀ x ∈ M, ∃ z ∈ M, supNorm k ι w (P.secondFundamentalForm E u x + z) ≤
        exp (Λ.J / 𝓈 s * w.arch) * P.dlogNorm g w u * supNorm k ι w x := by
  -- Let `Δ` be the minors as polynomials in the entries `y`. Take for `g` the values of few
  -- sums `S` of minors that control all minors.
  classical
  set m := finrank k M
  have m_le : m ≤ 𝓈 s := M.finrank_le_card.trans count
  set y := Function.uncurry E.row
  let Δ := (mvPolynomialX (Fin m) ι ℤ).maximalMinor
  let b := 𝓈 (s + 10)
  have small (p) : Δ p ∈ smallPolyValues b (range X) :=
    det_mem_smallPolyValues (by small) fun _ _ ↦ mem_smallPolyValues_of_mem ⟨_, rfl⟩
  have few : 200 * (Fintype.card (Fin m × ι) + 1) ^ 2 ≤ b := by small
  have choices : Fintype.card (Fin m → ι) ≤ 2 ^ b := by simpa using by small
  obtain ⟨S, card_S : S.card ≤ b, sized : ∀ Q ∈ S, PolySizeLE (2 * b) Q,
      slow : ∀ ⦃F : Type⦄ [Field F] [NumberField F] w c ρ (ψ : _ →+* F[ε]),
        (∀ Q ∈ S, IsSlow w c ρ {ψ Q}) →
          IsSlow w c (exp (2 ^ (3 * b) * w.arch) * ρ) (range (ψ ∘ Δ))⟩ :=
    exists_isSlow small few choices
  let g (Q : S) := aeval y Q.1
  -- The sums have size `2 b ≤ 𝓈 (s + 11)`, and taking values costs three more terms.
  have level : 2 * b ≤ 𝓈 (s + 11) := by small
  have family : P.IsSmallAlgebraicFamily (𝓈 (s + 14)) g :=
    (entries.mono (b := 𝓈 (s + 11))).of_mem_smallPolyValues
      (by simpa using card_S.trans (by small)) fun Q ↦ ((sized _ Q.2).mono level).aeval_mem _
  refine ⟨_, _, g, family, fun u w x hx ↦ ?_⟩
  -- At the place `w` the moving `g` are slow, with the norm `ρ` of `dg / g` as the bound. By the
  -- chain rule they are the sums at the moving point `ψ`.
  let ρ := P.dlogNorm g w u
  obtain ⟨c, -, near : ∀ Q, IsSlow w c ρ {P.withDeriv u (g Q)}⟩ :=
    P.exists_forall_isSlow_withDeriv g w u
  let ψ := (aeval (R := ℤ) (P.withDeriv u ∘ y)).toRingHom
  have rate (Q) (hQ : Q ∈ S) : IsSlow w c ρ {ψ Q} := by
    have chain : ψ Q = P.withDeriv u (g ⟨Q, hQ⟩) :=
      (entries.mono (b := 2 * b)).aeval_withDeriv
        (level.trans ((𝓈.mono (by omega)).trans room)) (sized Q hQ) u
    exact chain ▸ near _
  -- So the values of all minors are slow, and they are the minors of `E + ε dE(u)`.
  have moving : (mvPolynomialX (Fin m) ι ℤ).map ψ = (of E.row).map (P.withDeriv u) :=
    Matrix.ext fun _ _ ↦ aeval_X ..
  have minors : IsSlow w c (exp (2 ^ (3 * b) * w.arch) * ρ)
      (range ((of E.row).map (P.withDeriv u)).maximalMinor) := by
    rw [← moving, maximalMinor_map]
    exact slow w c ρ ψ rate
  -- This bounds the form, with the loss `m` for the rows. The losses are counts, so they are small.
  obtain ⟨z, hz, le⟩ := exists_supNorm_add_le_of_isSlow E minors hx
  have loss : m + 2 ^ (3 * b) ≤ Λ.J / 𝓈 s :=
    mod_cast le_J_div room (by small : (m + 2 ^ (3 * b)) * 𝓈 s ≤ 2 ^ 𝓈 (s + 20))
  have total : m ^ w.arch * (exp (2 ^ (3 * b) * w.arch) * ρ) ≤ exp (Λ.J / 𝓈 s * w.arch) * ρ := by
    grw [w.natCast_pow_arch_le, ← mul_assoc, ← exp_add, ← add_mul, loss]
  exact ⟨z, hz, by grw [le, total]⟩
