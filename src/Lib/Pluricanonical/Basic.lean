import Definitions.Variety.GenericPoint
import Lib.Polynomial.Homogeneous.Basic
import Lib.Valuation.ZariskiRiemann.Chart
import Lib.Derivation.Jacobian
import Lib.Valuation.Divisorial.Krull

/-!
# Boundaries, coordinates and logarithmic forms on a function field

This file defines logarithmic pluricanonical forms on a function field `K / k` by valuation rings,
so that no model of the field has to be chosen. For a transcendence basis `z`, a function `f` stands
for the form `f · (dz₁ ∧ ⋯ ∧ dzₙ)^m`. A boundary is a set `Δ` of valuation rings of `K`, for
instance those centred on a closed subset of a projective model (`commonZeroValuations`). A form is
logarithmic at a valuation ring (`IsLogFormAt`) if it is a regular multiple of some
`(dlog u₁ ∧ ⋯ ∧ dlog uₙ)^m`, with units `uᵢ` if the ring is not in `Δ`. This is the test closest to
the definition by tensors; the height bounds use `pluriforms` of `Lib.Birational.Canonical`, and
`isLogFormAt_tfae` in `Lib.Pluricanonical.Logarithmic` shows that both agree at prime divisors, in
characteristic zero. The file also defines affine models (`AffineModel`): finite sets of generators
with a transcendence basis among them. Smooth projective models are defined in
`Lib.Projective.Variety`.

Reference: Iitaka, Algebraic Geometry, 1982, §11.1; Zariski, Samuel, Commutative Algebra II, 1960,
ch. VI.
-/

namespace FunctionField

open MvPolynomial

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {ι ρ : Type*}

/-! ### Charts and boundaries of a projective model -/

section

variable {R : Type*} [CommRing R] [Algebra R K] {x : ι → K} {b : ι} {O : ValuationSubring K}
  {B : ρ → MvPolynomial ι R} {e : ρ → ℕ}

/-- The ring of a valuation `v` is on the boundary if and only if the defining inequalities hold for
`v`. -/
theorem valuationSubring_mem_commonZeroValuations {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} :
    v.valuationSubring ∈ commonZeroValuations x B e ↔
      ∀ j, ∃ b, v (aeval x (B j)) < v (x b) ^ e j := by
  simp only [commonZeroValuations, Set.mem_ofPred, ← map_pow,
    v.isEquiv_valuation_valuationSubring.lt_iff_lt]

/-- The boundary depends only on the projective point `x`. -/
theorem commonZeroValuations_div (hB : ∀ j, (B j).IsHomogeneous (e j)) {c : K} (hc : c ≠ 0) :
    commonZeroValuations (x · / c) B e = commonZeroValuations x B e := by
  have pos (O : ValuationSubring K) (j) : 0 < O.valuation c ^ e j :=
    pow_pos (O.valuation.pos_iff.2 hc) _
  simp [commonZeroValuations, (hB _).aeval_div, div_pow, div_lt_div_iff_of_pos_right (pos _ _)]

/-- For `x ≠ 0`, a valuation ring `O` is off the boundary if and only if, for some `j`, the value
`B j (x)` is nonzero and all the `x b ^ e j / B j (x)` lie in `O`. -/
theorem notMem_commonZeroValuations_iff (hx : x ≠ 0) : O ∉ commonZeroValuations x B e ↔
    ∃ j, aeval x (B j) ≠ 0 ∧ ∀ b, x b ^ e j / aeval x (B j) ∈ O := by
  obtain ⟨b, hb : x b ≠ 0⟩ := Function.ne_iff.1 hx
  simp only [commonZeroValuations, Set.mem_ofPred, not_forall, not_exists, not_lt, ← map_pow]
  refine exists_congr fun j ↦ ?_
  obtain zero | ne := eq_or_ne (aeval x (B j)) 0
  · simpa [zero] using ⟨b, by simp [hb]⟩
  · simp only [O.valuation_le_iff_div_mem ne, ne, ne_eq, not_false_eq_true, true_and]

end

/-- The functions `T` have poles along the boundary `Δ`: at each ring of `Δ` some member of `T` has
a pole. So the affine variety with the coordinates `T` misses the boundary. On `ℙ¹` with
`Δ = {0, ∞}` this holds for `T = {t, 1 / t}` and fails for `T = {t}`. Read backwards, it says that
wherever `T` is regular one is off `Δ`. The uses differ in `T`. For a set `G` of test functions,
`T = G` says that `G` detects the boundary, and `T = G ∩ O` that the ring `O` is far from `Δ`. For
`T` the members of `G` whose values at a point are integral at a prime, the point does not reduce
into `Δ` there. If `Δ` are the rings at which a point over `K` reduces into a closed set
(`commonZeroValuations`), the point is `T`-integral. -/
def HasPolesAlong (T : Set K) (Δ : Set (ValuationSubring K)) : Prop :=
  ∀ V : ValuationSubring K, T ⊆ V → V ∉ Δ

theorem HasPolesAlong.mono {T T' : Set K} {Δ : Set (ValuationSubring K)} (poles : HasPolesAlong T Δ)
    (le : T ⊆ T') : HasPolesAlong T' Δ :=
  fun V hV ↦ poles V (le.trans hV)

/-! ### Coordinates and transcendence bases -/

variable (k K) in
/-- An *affine model* of a function field `K / k`, given by finitely many generators `x`, its
*coordinates*, and a transcendence basis chosen among them. The finitely
many *constants* `𝔠`, such as the coefficients of the equations, count as known when sizes are
measured (`Lib.Elimination.Coordinates.Small`); by default there are none. -/
structure AffineModel (ν : Type) [Finite ν] (𝔠 : Finset k := ∅) where
  /-- The dimension, that is, the transcendence degree of `K / k`. -/
  n : ℕ
  /-- The coordinates. -/
  x : ν → K
  /-- The indices of the coordinates that form the transcendence basis. -/
  basisIndex : Fin n → ν
  /-- The coordinates generate the field. -/
  adjoin_x : IntermediateField.adjoin k (Set.range x) = ⊤
  /-- The chosen coordinates are a transcendence basis. -/
  basis : IsTranscendenceBasis k (x ∘ basisIndex)

namespace AffineModel

variable {ν : Type} [Finite ν] {𝔠 : Finset k}

/-- A field with an affine model is finitely generated. -/
theorem fg (X : AffineModel k K ν 𝔠) : Algebra.EssFiniteType k K :=
  .of_adjoin_eq_top (Set.finite_range _) X.adjoin_x

/-- The dimension is at most the number of coordinates. -/
theorem n_le_card (X : AffineModel k K ν 𝔠) : X.n ≤ Nat.card ν := by
  simpa using Nat.card_le_card_of_injective X.basisIndex X.basis.1.injective.of_comp

/-- The parameters: the coordinates that form the transcendence basis. -/
abbrev parameters (X : AffineModel k K ν 𝔠) : Fin X.n → K :=
  X.x ∘ X.basisIndex

/-- The partial derivatives: `X.D i` differentiates with respect to `X.parameters i`, if the
parameters are a separating basis, as they are in characteristic zero. -/
noncomputable abbrev D (X : AffineModel k K ν 𝔠) : Fin X.n → Derivation k K K :=
  partials k X.parameters

/-- Every finite family of generators of `K / k` is the family `x` of some affine model. -/
theorem exists_x_eq {x : ν → K}
    (adjoin_x : IntermediateField.adjoin k (Set.range x) = ⊤) (𝔠 : Finset k := ∅) :
    ∃ X : AffineModel k K ν 𝔠, X.x = x := by
  have := Algebra.isAlgebraic_adjoin_of_adjoin_eq_top adjoin_x
  obtain ⟨T, basis⟩ := exists_isTranscendenceBasis_restrict k x
  let e := (Finite.equivFin T).symm
  exact ⟨⟨_, x, fun i ↦ e i, adjoin_x, basis.comp_equiv e⟩, rfl⟩

end AffineModel

/-- A field with at most `s` generators has transcendence degree at most `s`. -/
theorem trdeg_le_of_adjoin_eq_top {ν : Type} [Finite ν] {x : ν → K}
    (top : IntermediateField.adjoin k (Set.range x) = ⊤) {s : ℕ} (card : Nat.card ν ≤ s) :
    Algebra.trdeg k K ≤ s :=
  have ⟨X, _⟩ := AffineModel.exists_x_eq top
  X.basis.trdeg_eq_fintypeCard.trans_le (by simpa using X.n_le_card.trans card)

/-! ### Logarithmic forms -/

/-- The `m`-canonical form with the value `f` on the basis `D` of the derivations is logarithmic at
`O`: it is an element of `O` times the `m`-th power of a nonzero form `dlog u₁ ∧ ⋯ ∧ dlog uₙ`, where
the `uᵢ` are units of `O` if `O ∉ Δ`. For the partial derivatives `D` with respect to `z` the form
is `f · (dz)^m`. At a prime divisor in characteristic zero this allows a pole of order at most `m`
on the boundary `Δ`, and no pole off it. -/
def IsLogFormAt [Fintype ι] [DecidableEq ι] (D : ι → Derivation k K K)
    (Δ : Set (ValuationSubring K)) (O : ValuationSubring K) (m : ℕ) (f : K) : Prop :=
  ∃ u : ι → K, logJacobian D u ≠ 0 ∧ f / logJacobian D u ^ m ∈ O ∧
    (O ∉ Δ → ∀ l, O.valuation (u l) = 1)

end FunctionField
