import Lib.MixedDomain.Reduction.Basic
import Lib.MixedDomain.Slice.Special
import Lib.Hermitian.Slice.SpecialPoint

/-!
# Weakly special subdomains defined by ideals

This file constructs weakly special subdomains from ideals. Let `M` be a mixed Shimura datum with
Lie algebra `P = ℚ w ⊕ 𝔢 ⊕ V ⊕ W`. A point `p` of its domain normalises a rational subalgebra `U` if
its Hodge cocharacter normalises `U_ℂ`; the slice of `U` through `p` (`slice`) is then a weakly
special subdomain. Bounds are values `σ s` of a growth scale, in which a step in `s` allows raising
a bound to the power `σ.dim s`.

An ideal `U` of a subalgebra normalised by `p` need not be normalised by `p`, but some `K ≤ U` is
(in the proof, the last term of the derived series, which is perfect). The projection of the slice
of `K` to the pure domain contains the slice of the pure part of `U`. If the datum has size at
most `σ.dim s` and integer vectors with entries at most `σ s` span `U`, such vectors with entries at
most `σ (s + 10 dim U)` span `K` (`IsNormalizedBy.exists_small_isNormalizedBy_le_of_ideal`, for
`New.Mixed.Dichotomy.DegenerationDescends`).

Reference: Gao, Towards the André–Oort conjecture for mixed Shimura varieties, 2017, Prop. 5.4,
Prop. 2.6(2).
-/

open Module

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {U E : LieSubalgebra ℚ (M.LieAlg ℚ)} {p : M.Point}
      {σ : GrowthScale}
  {s : ℕ}

/-! ### The derived series -/

/-- An ideal `U` of a Hodge subalgebra `E` at `p` (one normalised by the Hodge cocharacter of `p`)
contains a Hodge subalgebra `K` at `p` that loses no direction in the hermitian domain `X`: the
projection to `X` of the weakly special subdomain of `K` through `p` contains `X ∩ (p.y + H_ℝ)`, for
`H` the image in `𝔢` of `U ∩ (𝔢 ⊕ V ⊕ W)`. Bounds are terms of a fast growing sequence `σ`
(`GrowthScale`). Let `σ.dim s` bound the ranks and structure constants of the datum, and let `φ` be
any endomorphism of it. If integer vectors with entries at most `σ s` span `φ U`, then ones with
entries at most `σ (s + 10 dim U)` span `φ K`: each derived algebra costs ten steps. -/
theorem IsNormalizedBy.exists_small_isNormalizedBy_le_of_ideal (hE : IsNormalizedBy E p)
    (le : U ≤ E) (ideal : E ≤ U.normalizer)
    (size : M.SizeLE (σ.dim s)) {φ : M.Hom M} (small : (U.map φ.lie).SpanSizeLE (σ s)) :
    ∃ K ≤ U, IsNormalizedBy K p ∧ (K.map φ.lie).SpanSizeLE (σ (s + 10 * finrank ℚ U)) ∧
      M.pure.slice (PolarizedMixedDatum.purePart U) p.y ⊆ Point.y '' slice K p := by
  -- Take for `K` the last term of the derived series of `U`, by induction on the dimension.
  induction dim_eq : finrank ℚ U using Nat.strong_induction_on generalizing U s with | _ m ih => ?_
  simp only [IsConcreteLE.le_iff (S := E), LieSubalgebra.mem_normalizer_iff] at ideal ih
  -- Let `U'` be the derived algebra `[U, U]`.
  have closed : ⁅U.toSubmodule, U.toSubmodule⁆ ≤ U.toSubmodule :=
    Submodule.lie_le_iff.2 fun _ ha _ hb => U.lie_mem ha hb
  let U' : LieSubalgebra ℚ (M.LieAlg ℚ) :=
    { toSubmodule := ⁅U.toSubmodule, U.toSubmodule⁆
      lie_mem' ha hb := Submodule.lie_mem_lie (closed ha) (closed hb) }
  obtain perfect | lt := eq_or_lt_of_le (a := U') closed
  · -- A perfect ideal of `E` is preserved by all derivations of `E`.
    have normalizes : E.normalizer ≤ U.normalizer :=
      fun d hd => (U.mem_normalizer_iff d).2 fun z hz =>
      Submodule.lie_mem_of_mem_bracket
        (fun a ha => ideal ((E.mem_normalizer_iff d).1 hd a (le ha))) (perfect.ge hz)
    have stable : IsNormalizedBy U p := by
      rw [isNormalizedBy_iff_mem_specialSubdomain_normalizer] at hE ⊢
      exact specialSubdomain_mono normalizes hE
    exact ⟨U, le_rfl, stable, small.mono (by small), stable.surjOn_y_slice⟩
  -- Otherwise the derived algebra is an ideal of smaller dimension, with the bound `σ (s + 10)`.
  have dim_lt : finrank ℚ U' < m := dim_eq ▸ Submodule.finrank_lt_finrank_of_lt lt
  have ideal' ⦃d⦄ (hd : d ∈ E) (z) : z ∈ U' → ⁅d, z⁆ ∈ U' :=
    Submodule.lie_mem_of_mem_bracket fun a ha b => Submodule.lie_mem_lie (ideal hd a ha)
  have small' : (Submodule.map φ.lie.toLinearMap ⁅U.toSubmodule, U.toSubmodule⁆).SpanSizeLE
      (σ (s + 10)) := by
    rw [Submodule.map_bracket fun a _ b _ => φ.lie.map_lie a b]
    refine small.map₂ _ fun a b ha hb => ⟨_, (LieAlg.map_lie a b (Int.castRingHom ℚ)).symm, ?_⟩
    rw [← adMatrix_mulVec]
    small [size.natAbs_adMatrix_le ha, size.pure.dim_le, size.card_α, size.card_β]
  obtain ⟨K, K_le, stable, K_small, covers⟩ :=
    ih _ dim_lt (lt.le.trans le) ideal' (size.mono (by small)) small' rfl
  -- The pure part `H` of `U` is normalised by `p.y`, so `[H, H]` has the same slice.
  set H := PolarizedMixedDatum.purePart U
  have pure : M.pure.IsNormalisedSubalgebra H p.y := hE.purePart.of_isIdeal
    ⟨Submodule.map_mono (inf_le_inf_right _ le), lie_mem_purePart ideal⟩
  have bracket_le : ⁅H, H⁆ ≤ PolarizedMixedDatum.purePart U' :=
    Submodule.lie_le_iff.2 (lie_mem_purePart fun _ ha _ => Submodule.lie_mem_lie ha)
  refine ⟨K, K_le.trans lt.le, stable, K_small.mono (σ.mono (by omega)), ?_⟩
  calc M.pure.slice H p.y
    _ = M.pure.slice ⁅H, H⁆ p.y := pure.slice_bracket.symm
    _ ⊆ Point.y '' slice K p := (M.pure.slice_mono bracket_le).trans covers

end PolarizedMixedDatum
