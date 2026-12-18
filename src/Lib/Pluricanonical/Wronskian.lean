import Lib.Derivation.Determinant
import Lib.Pluricanonical.GeneralType

/-!
# General type from Wronskians

This file gives a criterion for general type, used for the Szpiro bound (`CanonicalTower.Szpiro`)
and for Fermat surfaces (`FourTerm.Main`). Let `x` be finitely many elements of a function
field over a field `K` of characteristic `0`, among them `1` and a transcendence basis `t₁, …, tₙ`.
The *Wronskian* of `n + 1` of them, `x_J`, is `det (x_J, ∂x_J/∂t₁, …, ∂x_J/∂tₙ)`; on a curve,
`x₀ x₁' - x₁ x₀'`. It is a section of the canonical class plus `n + 1` hyperplane classes.

**Main result** (`IsTranscendenceBasis.hasBigPluricanonicalSystem_of_wronskian`). Let
`|a| max |x_l| ^ ((n + 1) m + 1) ≤ max |w| ^ m` at all valuations, for some function `a ≠ 0`, where
`w` runs over the Wronskians. Then the `m`-canonical map of the field is generically finite. Indeed
the `a x_l (dt) ^ m` are pluricanonical forms without poles, and their ratios include `t`.
-/

open Set Derivation

namespace FunctionField

variable {K F L ν : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [Field L] [Algebra K L]
  [Finite ν] {m n : ℕ}

/-- The chain rule for Wronskians of functions. Let `t` be a transcendence basis of `F`, `φ` an
embedding of `F` in `L` and `δ` derivations of `L`. The Wronskian of `φ ∘ u` along `δ` is that of
`u` along `∂/∂t` times the Jacobian `det (δ j (φ (t i)))`. -/
theorem _root_.IsTranscendenceBasis.wronskian_map {t : Fin n → F} (ht : IsTranscendenceBasis K t)
    (φ : F →ₐ[K] L) (δ : _ → Derivation K L L) (u) :
    wronskian δ (φ ∘ u) = φ (wronskian (partials K t) u) * jacobian δ (φ ∘ t) :=
  wronskian_comp φ.toRingHom _ fun j i ↦ by simp [ht.apply_algHom_eq_sum φ _ (u i)]

/-- **Fields bounded by their Wronskians are of general type.** Let the finitely many elements `x`
of a function field `F` of dimension `n` and characteristic `0` include `1` and a transcendence
basis `t = x ∘ e`, and let `w J` be the Wronskian of the `n + 1` members `x (J i)` with respect to
`t`. Let `a ≠ 0`, and let `|a * x p ^ ((n + 1) m + 1)| ≤ max_J |w J| ^ m` at all valuations, for the
largest element `x p` there (`InChart`): if all `c * w J` are integral, so is `c ^ m` times the left
side. Then the `m`-canonical map of `F` is generically finite. Example: for a smooth plane curve
`G(t, u) = 0` of degree at least `4`, with `G` over `ℤ`, and `x = (1, t, u)`, the nonzero `w J` are,
up to sign, the partial derivatives of the homogeneous `G` over `∂G/∂u`, and for `m ≥ 1` one can
take for `a` a constant over `(∂G/∂u) ^ m`. -/
theorem _root_.IsTranscendenceBasis.hasBigPluricanonicalSystem_of_wronskian
    (fg : Algebra.EssFiniteType K F)
    {x : ν → F} {e : Fin n → ν} (basis : IsTranscendenceBasis K (x ∘ e))
    {o} (one : x o = 1) {a : F} (ne : a ≠ 0)
    (bounded : ∀ (O : ValuationSubring F) (c : F),
      (∀ J, c * wronskian (partials K (x ∘ e)) (x ∘ J) ∈ O) →
      ∀ p, InChart x p O → c ^ m * (a * x p ^ ((n + 1) * m + 1)) ∈ O) :
    HasBigPluricanonicalSystem K F m := by
  -- It is enough that the forms `a x_l (dt) ^ m` have no poles, as their ratios include the `t_i`.
  suffices forms : ∀ l, a * x l ∈ pluriforms K (x ∘ e) m by
    refine .of_mul_mem fg basis ne basis ?_
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact one ▸ forms o
    · exact forms (e i)
  -- Let the vector fields `θ` be regular at a prime divisor `O`, and let `x p` be largest there.
  -- The quotients `x l / x p` are integral, so their Wronskians along `θ` are.
  intro l O _ θ tangent
  obtain ⟨p, p_ne, largest : ∀ l, x l / x p ∈ O⟩ :=
    exists_inChart (Function.ne_iff.2 ⟨o, one.trans_ne one_ne_zero⟩) O
  let ρ := jacobian θ (x ∘ e) / x p ^ (n + 1)
  have integral (J) : ρ * wronskian (partials K (x ∘ e)) (x ∘ J) ∈ O := by
    have regular : wronskian θ (fun i ↦ (x p)⁻¹ * x (J i)) ∈ O := by
      simp only [inv_mul_eq_div]
      exact wronskian_mem (fun _ ↦ largest _) fun j _ ↦ (tangent j).apply_mem (largest _)
    have chain : wronskian θ (fun i ↦ x (J i)) =
        wronskian (partials K (x ∘ e)) (x ∘ J) * jacobian θ (x ∘ e) :=
      basis.wronskian_map (.id K F) θ (x ∘ J)
    rw [wronskian_mul, chain] at regular
    convert regular using 1
    ring
  -- Apply the bound with `c = ρ`. The powers of `x p` cancel but for one.
  have cancel : a * x l * jacobian θ (x ∘ e) ^ m =
      x l / x p * (ρ ^ m * (a * x p ^ ((n + 1) * m + 1))) := by
    simp only [ρ, div_pow, ← pow_mul]
    field
  exact cancel ▸ mul_mem (largest l) (bounded O ρ integral p ⟨p_ne, largest⟩)

end FunctionField
