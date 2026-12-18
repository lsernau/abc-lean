import Lib.Resolution.TestFrames
import New.Corollaries.IntegerValues.Frames

/-!
# Logarithmic forms at an integral point

This file proves an analogue of the Lang–Vojta conjecture on integral points, for `NoBijection`,
the main file of the folder:
no `f ∈ ℚ[x, y]` is a bijection `ℚ² → ℚ`. Fix an ultrafilter `U` on `ι` and a
family `L` of real numbers that tends to infinity along it. The families of rationals of height
`O(L)` form a field `K`, and those of height `o(L)` a subfield `k`; the pair imitates a function
field and its constants. Let `M` be the function field of a variety `X` over a field `F ⊆ k`, with a
transcendence basis `τ`, and let `Δ` be the reduced divisor of poles of `g ∈ M`, with normal
crossings on a smooth complete model on which `g` is a morphism to `ℙ¹`; the sections of `K_X + Δ`
are the top forms with at most logarithmic poles along it.
An embedding `j : M → K` is a point of `X` over `K`; it is integral off
`Δ` if the denominator of `j g` has height `o(L)`.

Main result (`rank_pluriforms_le_one`): if `X` has an integral point that is generic over `k`, the
sections of `K_X + Δ` make up a space of dimension at most one. The model is the proof that a map
from an elliptic curve to a curve of higher genus is constant: regular forms have constant values on
a regular vector field, so they are proportional. Here a section is, at each place, a regular
multiple of `dlog v` for coordinates `v` from a finite set; so its value on the derivations of a
frame (`IntegerValues.Frames`) has no pole, and lies in `k`.

## Glossary

One may think of `K` as a field of rational functions over `k`, in which `log (growthRate a)` is the
degree of `a` and the numbers with a small denominator are the polynomials.

* `K = Hyperrat L`: families of rationals of logarithmic height `O(L)`, modulo agreement on a set of
  the ultrafilter. Its integers (`integers L`) are the classes of families of integers.
* Growth rate (`growthRate`) of `a`: the limit of `|a| ^ (1 / L)` along the ultrafilter, a valuation
  on `K`.
* Small denominator (`smallDenominatorRing L`): a denominator of height `o(L)`.
* Low number (`k = smallHeightField L`): one of height `o(L)`. For `i → ∞` and `L = log i`, the
  family `i` is not low, while `⌊log i⌋` is low and, being unbounded, transcendental over `ℚ`.
* Place (`IsPlace`): a valuation ring of `K` of one of two kinds; each contains `k` (`IsOver`). The
  place at infinity consists of the numbers of growth rate at most one. A finite place contains the
  numbers with a small denominator; an example is the ring of the families that are integral at
  `pᵢ`, for primes with `log pᵢ` about `L`. A number that lies in every place is low.
* Typical number (`IsTypical`): one with a small denominator, outside every set with
  `O(N / √(log N))` elements up to `N`.
* Frame (`IsFrame`) at finitely many numbers `a`: derivations `δ` of `K` over `k` such that each
  `δ a` lies in every subring that contains `a` and the integers, so in every finite place that
  contains `a`, and the determinants of the `δ a / a`
  (logarithmic Jacobians, `logJacobian`) have growth rate at most one and are not all zero. It
  imitates a basis of logarithmic vector fields.
* Pluricanonical forms (`pluriforms F τ n Δ`): the coefficients `a` of the sections `a (dτ) ^ n` of
  `n (K_X + Δ)`, where `dτ = dτ₁ ∧ ⋯ ∧ dτᵣ`.
-/

open Set Hyperrat BinaryValues FunctionField

variable {ι κ F M σ : Type} {U : Ultrafilter ι} {L : U.Scale} [Field F] [CharZero F] [Field M]
  [Algebra F M] [Algebra.EssFiniteType F M] [Fintype σ] [DecidableEq σ] {τ : σ → M}

/-- A frame is finite on the logarithmic forms of units. Let the valuation ring `O` contain the
integers, and let the coordinates `y (I i)`, as many as there are derivations in the frame, be units
of `O`. Then `det (δ b (y (I i)) / y (I i))` lies in `O`, since the `δ b` make no new poles. -/
theorem BinaryValues.IsFrame.logJacobian_mem {y : κ → Hyperrat L} {δ : σ → Derivation _ _ _}
    (frame : IsFrame y δ) {O : ValuationSubring (Hyperrat L)} (le : integers L ≤ O.toSubring)
    {I : σ → κ} (units : ∀ i, O.valuation (y (I i)) = 1) : logJacobian δ (y ∘ I) ∈ O := by
  have moves (b i) : δ b (y (I i)) ∈ O :=
    frame.apply_mem b (I i) _ le (O.mem_of_valuation_le_one _ (units i).le)
  exact FunctionField.logJacobian_mem fun b i ↦
    O.div_mem_of_valuation_le (by simpa [units] using moves b i)

namespace RationalValues

variable [Algebra F (Hyperrat L)] [Algebra F (smallHeightField L)]
  [IsScalarTower F (smallHeightField L) (Hyperrat L)] {g : M} (basis : IsTranscendenceBasis F τ)
  (j : M →ₐ[F] Hyperrat L) (free : AlgebraicIndependent (smallHeightField L) (j ∘ τ))
  (near : j g ∈ smallDenominatorRing L)
include basis free near

/-- **Logarithmic forms have low values.** Let `j` embed `M / F` in the field of the families of
rationals of height `O(L)`, where `L → ∞`, and let `k` be the subfield of those of height `o(L)`.
Let the images under `j` of the transcendence basis `τ` be algebraically independent over `k`, and
let the denominator of `j g` have height `o(L)`. There is a number `J ≠ 0` such that `j a * J ∈ k`
for each form `a dτ` with at most logarithmic poles, all at poles of `g`. -/
theorem exists_forall_pluriforms_value_mem_smallHeightField :
    ∃ J ≠ 0, ∀ a ∈ pluriforms F τ 1 {O | g ∉ O}, j a * J ∈ smallHeightField L := by
  -- Take a frame `δ` at the images of `τ` and of the coordinates `T` of a finite atlas. Let `J` be
  -- the value of `dτ` on `δ`, so that `j a * J` is the value of the form.
  obtain ⟨T, atlas⟩ := basis.exists_finite_forall_div_logJacobian_pow_mem (Δ := {O | g ∉ O})
    (finite_singleton g) (by simp [HasPolesAlong])
  let y : σ ⊕ T → M := Sum.elim τ (↑)
  obtain ⟨δ, frame⟩ : ∃ δ, IsFrame (j ∘ y) δ := exists_isFrame .inl free
  let J := jacobian δ (j ∘ τ)
  have chain_rule (v : σ → M) : logJacobian δ (j ∘ v) = J * j (logJacobian (partials F τ) v) :=
    basis.logJacobian_map j (δ · |>.restrictScalars F) v
  have ne : J ≠ 0 := fun zero ↦ by
    simpa [Function.comp_assoc, chain_rule, zero] using frame.exists_ne_zero
  -- A number without poles is low. At a place `O` take coordinates `v` for the ring `O'` below
  -- it, with `dlog v = D dτ`. The form is the regular multiple `a / D` of `dlog v`.
  refine ⟨J, ne, fun a ha ↦ mem_smallHeightField_of_forall_isPlace fun O hO ↦ ?_⟩
  let O' := O.comap j.toRingHom
  have constants : O'.IsOver F := (ValuationSubring.isOver_comap_iff j).2 (hO.isOver.of_tower F)
  obtain ⟨v, mem, D_ne, units, multiple⟩ := atlas O' constants
  set D := logJacobian (partials F τ) v
  have coefficient : j (a / D) ∈ O := by simpa [O'] using multiple 1 a fun V hV _ ↦ ha V hV _
  -- The value of `dlog v` on the frame has no pole at `O`.
  have value : logJacobian δ (j ∘ v) ∈ O := by
    let I (i) : σ ⊕ T := .inr ⟨v i, mem i⟩
    obtain rfl | finite := hO
    · -- At infinity the determinants of a frame have no pole.
      exact frame.growthRate_le I
    · -- At a finite place `j g` has no pole, so the `j (v i)` are units.
      have far : HasPolesAlong ({g} ∩ O') {V | g ∉ V} :=
        fun _ le pole ↦ pole (le ⟨rfl, finite near⟩)
      exact frame.logJacobian_mem (I := I) (integers_le_smallDenominatorRing.trans finite) fun i ↦
        (O.valuation_comap_eq_one_iff _).1 (units far i)
  -- The value of the form is the product of the two.
  have product : j a * J = j (a / D) * logJacobian δ (j ∘ v) := by
    simp [chain_rule, mul_comm J, ← mul_assoc, D, D_ne]
  exact product ▸ mul_mem coefficient value

/-- **An analogue of Lang–Vojta for a generic integral point.**
Let `Lᵢ → ∞` along an ultrafilter, and let `j`
embed the function field `M / F` in the field `Hyperrat L` of the sequences of rationals of height
`O(Lᵢ)`. Let this point be generic over the subfield `k` of the numbers of height `o(L)`: the images
of the transcendence basis `τ` are algebraically independent over `k`, and only constants have their
images in `k`. Let it be integral off the poles of `g`: the denominator of `j g` has height `o(L)`.
Then the forms `a dτ` with at most logarithmic poles, all at poles of `g`, make up a space of
dimension at most one. -/
theorem rank_pluriforms_le_one
    (constants : ∀ a, j a ∈ smallHeightField L → a ∈ range (algebraMap F M)) :
    Module.rank F (pluriforms F τ 1 {O | g ∉ O}) ≤ 1 := by
  -- Otherwise there is a form `b ≠ 0`. Each form `a` is a multiple of it: the ratio `a / b` is that
  -- of their low values `j a * J` and `j b * J`, hence a constant.
  by_contra! large
  obtain ⟨b, hb, b_ne⟩ := exists_mem_ne_zero_of_rank_pos large.pos
  refine large.not_ge ((rank_submodule_le_one_iff _).2 ⟨b, hb, fun a ha ↦ ?_⟩)
  obtain ⟨J, J_ne, low⟩ := exists_forall_pluriforms_value_mem_smallHeightField basis j free near
  have ratio : j (a / b) ∈ smallHeightField L := by
    simpa [mul_div_mul_right, J_ne] using div_mem (low a ha) (low b hb)
  obtain ⟨c, hc⟩ := constants _ ratio
  exact Submodule.mem_span_singleton.2 ⟨c, by simp [Algebra.smul_def, hc, b_ne]⟩

end RationalValues
