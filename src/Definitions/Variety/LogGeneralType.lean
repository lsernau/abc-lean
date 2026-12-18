import Definitions.Variety.GeneralType

/-!
# Logarithmic general type

A pair of a variety and a boundary is described birationally: by the function field `K / k` and the
set `Δ` of the valuation rings of `K` that are centred on the boundary (`commonZeroValuations` in
`Definitions.Variety.GenericPoint`). Let `X` be a smooth projective model on which the reduced
preimage `D` of the boundary is a normal crossings divisor. In characteristic zero, the
`m`-canonical forms that are logarithmic at every prime divisor on every model are the sections of
`m (K_X + D)`. The pair is of logarithmic general type if `K_X + D` is big, that is, if the
logarithmic Kodaira dimension of `X ∖ D` equals its dimension.

Reference: Iitaka, Algebraic Geometry, 1982, ch. 11.
-/

namespace FunctionField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n m : ℕ}

/-- The form `ω` has at most logarithmic poles along the boundary `Δ` at the valuation ring `O`: it
is a finite sum of terms `c · dlog z₁ ⊗ ⋯ ⊗ dlog zₘ`, where `c ∈ O` and each `dlog zₑ` is the wedge
of the logarithmic differentials `du / u` of `n` nonzero functions, which are units of `O` if
`O ∉ Δ`. At a prime divisor in characteristic zero this allows an `m`-canonical form a pole of order
at most `m` if `O ∈ Δ`, and no pole if `O ∉ Δ`. -/
def IsLogarithmicAt (Δ : Set (ValuationSubring K)) (O : ValuationSubring K)
    (ω : PluriForm k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ O) ∧
    (∀ a e i, z a e i ≠ 0 ∧ (O ∉ Δ → O.valuation (z a e i) = 1)) ∧
      ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) •
        (PiTensorProduct.tprod K fun e ↦ topWedge k (z a e) : PluriForm k K n m)

variable (k K) in
/-- The function field `K / k` with the boundary `Δ` is **of logarithmic general type**: `K` is
finitely generated, and there are a transcendence basis `z₁, …, zₙ` and a nonzero `m`-canonical form
`ω` such that `ω, z₁ ω, …, zₙ ω` are logarithmic along `Δ` at every prime divisor. So the map given
by `|m (K_X + D)|` is generically finite. For `ℙ¹` minus `0`, `1`, `∞` take `m = 1`, `z = t` and
`ω = dt / (t (t - 1))`. For the empty boundary this is general type. If `Δ` contains every prime
divisor, so that `X ∖ D` is empty, the condition holds for every finitely generated `K` in
characteristic zero; the boundary is meant to be a proper closed subset. -/
def IsLogGeneralType (Δ : Set (ValuationSubring K)) : Prop :=
  Algebra.EssFiniteType k K ∧ ∃ (n m : ℕ) (z : Fin n → K) (ω : PluriForm k K n m),
    IsTranscendenceBasis k z ∧ ω ≠ 0 ∧ ∀ O : ValuationSubring K, IsDivisorial k O →
      IsLogarithmicAt Δ O ω ∧ ∀ i, IsLogarithmicAt Δ O (z i • ω)

end FunctionField
