import Lib.Cartier.Generation
import Lib.Pluricanonical.GeneralType
import Lib.Pluricanonical.Relative

/-!
# From a generically finite pluricanonical map to a birational one

This file makes a birational pluricanonical map from a generically finite one. Let `K / k` be a
function field of dimension `n` in characteristic zero. Its regular `l`-canonical forms
(`pluriforms`) are called big if `K` is algebraic over their ratios (`HasBigPluricanonicalSystem`),
and birational if their ratios generate `K`. If the `l`-canonical forms are big, then those of
weight `(n + 2) l + 1` are birational
(`HasBigPluricanonicalSystem.exists_ne_zero_and_isBirationalSystem`): top forms with bounded poles
span `K` over the ratios, and `l`-canonical forms cancel the poles. Bigness is invariant under base
change (`IsFieldBaseChange.hasBigPluricanonicalSystem_iff`).

Reference: Kollár, as in Popa, Schnell, On direct images of pluricanonical bundles, 2014, Prop. 1.2;
cf. Hacon, McKernan, Xu, On the birational automorphisms of varieties of general type, 2013, Lemma
2.3.4(2) (arXiv).
-/

namespace FunctionField

open IntermediateField Set Submodule

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {l : ℕ}

/-- Let `K / k` have dimension `n`, and let the ratios of its regular `l`-canonical forms contain a
transcendence basis. Then for `m = (n + 2) l + 1` there is a nonzero regular `m`-canonical form, and
the ratios of these forms generate `K`. -/
theorem HasBigPluricanonicalSystem.exists_ne_zero_and_isBirationalSystem
    (big : HasBigPluricanonicalSystem k K l) {n : ℕ} {z : Fin n → K}
    (hz : IsTranscendenceBasis k z) : (∃ e ∈ pluriforms k z ((n + 2) * l + 1), e ≠ 0) ∧
      IsBirationalSystem k (pluriforms k z ((n + 2) * l + 1) : Set K) := by
  -- Let `g` and the `g * y i` be regular `l`-canonical forms, for a transcendence basis `y` with
  -- polar divisor `H`. The sections of `K + (n + 2) H` are a birational system, and
  -- `g ^ (n + 2)` cancels their poles.
  obtain ⟨y, g, hy, ne, hg⟩ := big.exists_mul_mem hz
  obtain ⟨⟨e, he, e_ne⟩, birational⟩ := isBirationalSystem_twistedPluriforms hy big.fg hz
  rw [Fintype.card_fin] at he birational
  set m := (n + 2) * l + 1
  have mem (f) (hf : f ∈ twistedPluriforms k z 1 (n + 2) y) :
      f * g ^ (n + 2) ∈ pluriforms k z m := by
    -- The value `γ` of `g (dz)^l` on fields `δ` that preserve a divisor cancels the poles of `y`.
    intro O hO δ tangent
    let γ := g * jacobian δ z ^ l
    have cancels (a) (ha : a ∈ insert 1 (range y)) : γ * a ∈ O :=
      mem_of_eq_of_mem (mul_right_comm ..) (hg a ha O hO δ tangent)
    have value : f * g ^ (n + 2) * jacobian δ z ^ m = γ ^ (n + 2) * f * jacobian δ z ^ 1 := by
      simp only [m, γ]
      ring
    exact value ▸ hf O hO γ (by simpa using cancels 1) (fun i ↦ cancels _ (by simp)) δ tangent
  have factor_ne : g ^ (n + 2) ≠ 0 := pow_ne_zero _ ne
  exact ⟨⟨_, mem e he, mul_ne_zero e_ne factor_ne⟩,
    eq_top_mono (fieldOfRatios_le_of_mul_mem factor_ne mem) birational⟩

/-- **Bigness is invariant under base change.** Let `K / k` be finitely generated, and let `L / F`
be the function field of a component of its base change to `F`. The `l`-th pluricanonical system
of `L / F` is big if and only if that of `K / k` is. -/
theorem IsFieldBaseChange.hasBigPluricanonicalSystem_iff {F L : Type} [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L] {j : K →ₐ[k] L}
    (hj : IsFieldBaseChange F j) (fg : Algebra.EssFiniteType k K) :
    HasBigPluricanonicalSystem F L l ↔ HasBigPluricanonicalSystem k K l := by
  obtain ⟨n, z, hz⟩ := exists_isTranscendenceBasis_fin fg
  have basis := hj.isTranscendenceBasis hz
  -- A regular form `f (dz)^l` pulls back to the regular form `j f (d(j z))^l`.
  refine ⟨fun big ↦ ?_, fun big ↦ big.of_mapsTo j (hj.fg fg) hz basis
    fun f hf O hO ↦ map_mem_formsAt fg hz j hO.isOver hf⟩
  -- Conversely, the forms of `K` span those of `L`. So `L` is algebraic over the compositum of `F`
  -- and the field `V` of ratios of the forms of `K`.
  let V := fieldOfRatios k (pluriforms k z l : Set K)
  have eq : fieldOfRatios F (pluriforms F (j ∘ z) l : Set L) = adjoin F (j '' V) := by
    rw [pluriforms_baseChange fg hz hj, fieldOfRatios_span, fieldOfRatios_image]
  have algebraic : Algebra.IsAlgebraic (Algebra.adjoin F (range fun a : (V : Set K) ↦ j a)) L := by
    rw [← image_eq_range, ← isAlgebraic_adjoin_iff_top, ← eq]
    exact big.isAlgebraic basis
  -- Hence `V` has members `u` whose images are a transcendence basis of `L / F`. So they are one of
  -- `K / k`.
  obtain ⟨u : Fin n → V, above⟩ := basis.exists_comp_of_isAlgebraic algebraic
  have free : AlgebraicIndependent k (V.val ∘ u) :=
    (above.1.restrictScalars (algebraMap k F).injective).of_comp j
  exact .of_forall_mem fg hz
    (free.isTranscendenceBasis_of_trdeg_le_of_finite hz.cardinalMk_eq_trdeg.ge) fun i ↦ (u i).2

end FunctionField
