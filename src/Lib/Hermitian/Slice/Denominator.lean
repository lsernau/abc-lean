import Lib.Elimination.Tactic
import Lib.Hermitian.Slice.Projector
import Lib.Hermitian.ArithmeticGroup.Reduction
import Lib.LinearAlgebra.Denominator.Local
import Lib.Padic.Place.Basic
import Lib.Valuation.ZariskiRiemann.Chart
import Lib.Valuation.Extension.Basic
import Lib.Valuation.LinearAlgebra.MatrixNorm
import Lib.Field.Transcendence.Derivation
import Lib.Growth.Scale

/-!
# Denominators and small spanning sets of subalgebras

This file compares two measures of the complexity of a rational subalgebra `U` normalised by a point
`y` of the domain of a hermitian datum: the entries of an integral spanning set, and the denominator
`D.den U` of the Killing-orthogonal projection onto `U`. Bounds are stated in a growth scale `σ`:
level `s` has a bound `σ s` for sizes and a bound `σ.dim s` for dimensions, and "small" means
bounded at a level that exceeds `s` by a constant. If the rank and the structure constants are at
most `σ.dim s`, Cramer's rule shows that a small spanning set gives a small denominator
(`LieLattice.den_le_of_spanSizeLE`). The converse holds if `y` is reduced, that is,
lies in a Siegel set of the standard basis
(`IsNormalisedSubalgebra.spanSizeLE_of_mem_siegelSet_one`), because the projection is also
orthogonal for the Hodge form at `y`. The denominator can be bounded one prime at a time
(`den_dvd_of_locally_integral`). These bounds are used for special points, cusps and Galois orbits.
-/

open Matrix

/-! ### Small spanning sets -/

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {U V : Submodule ℚ (Fin n → ℚ)} {σ : GrowthScale} {s : ℕ}

variable (L σ s) in
/-- The rank `n` of the Lie lattice and the determinant of its Killing form are small at level `s`
of the growth scale `σ`: the bound `σ.dim s` for exponents is at least `3 ^ n`, and the determinant
is at most `σ s`. Unlike a bound for the structure constants, this does not depend on the basis. -/
structure DiscrLE : Prop where
  /-- The rank is so small that `3 ^ n` may serve as an exponent, as it does in the search for a
  gap in the lengths of lattice vectors (`Cusp.Descent`). -/
  pow_le : 3 ^ n ≤ σ.dim s
  /-- The determinant of the Killing form is at most `σ s` in absolute value. -/
  natAbs_det_le : (L.killing ℤ).det.natAbs ≤ σ s

theorem DiscrLE.dim_le (disc : L.DiscrLE σ s) : n ≤ σ.dim s :=
  (Nat.lt_pow_self (by norm_num)).le.trans disc.pow_le

theorem DiscrLE.mono {t : ℕ} (disc : L.DiscrLE σ s) (le : s ≤ t) : L.DiscrLE σ t :=
  ⟨σ.le_dim_of_level_le disc.pow_le le, σ.le_size_of_level_le disc.natAbs_det_le le⟩

/-- If the rank is at most `σ.dim s` and the structure constants are at most `σ s`, the discriminant
is at most `σ (s + 5)`. -/
theorem SizeIn.natAbs_det_killing_le (size : L.SizeIn σ s) :
    (L.killing ℤ).det.natAbs ≤ σ (s + 5) :=
  GrowthScale.natAbs_det_le (s := s + 3) (by small [size.rank_le]) size.natAbs_killing_le

/-- If moreover `2 ^ σ.dim t ≤ σ.dim (t + 1)` for all `t`, rank and discriminant are small at level
`s + 5`. -/
theorem SizeIn.discrLE (size : L.SizeIn σ s) (hσ : σ.DimAbsorbs (2 ^ ·)) : L.DiscrLE σ (s + 5) :=
  ⟨by small [size.rank_le], size.natAbs_det_killing_le⟩

theorem SizeLE.discrLE (size : L.SizeLE (σ.dim s)) (hσ : σ.DimAbsorbs (2 ^ ·)) :
    L.DiscrLE σ (s + 5) :=
  size.sizeIn.discrLE hσ

variable (L σ) in
/-- On every scale, rank and discriminant are small at all large levels. -/
theorem eventually_discrLE : ∀ᶠ s in .atTop, L.DiscrLE σ s := by
  filter_upwards [Filter.eventually_ge_atTop (3 ^ n), σ.eventually_le (L.killing ℤ).det.natAbs]
    with s pow_le det_le
  exact ⟨GrowthScale.le_dim_of_le_add_two (by omega), mod_cast det_le⟩

/-- Let the rank be at most `σ.dim s` and the structure constants at most `σ s`. If `U` and `V` are
spanned by integral vectors with entries at most `σ s`, then `{z | [U, z] ⊆ V}` is spanned by
integral vectors with entries at most `σ (s + 10)`. -/
theorem spanSizeLE_transporter (size : L.SizeIn σ s) (hU : U.SpanSizeLE (σ s))
    (hV : V.SpanSizeLE (σ s)) : (U.transporter V).SpanSizeLE (σ (s + 10)) :=
  have card : Fintype.card (Fin n) ≤ σ.dim (s + 2) := by small [size.rank_le]
  (hV.mono (by small)).of_mem_iff_forall_mulVec_mem card card hU (L.ad ℚ)
    (L.map_intCast_ad ℚ) (fun _ ↦ size.natAbs_ad_le) fun _ ↦ Submodule.mem_transporter

/-- If the rank and the structure constants are at most `σ.dim s` and `U` is spanned by integral
vectors with entries at most `σ s`, its centraliser is spanned by integral vectors with entries at
most `σ (s + 10)`. -/
theorem spanSizeLE_centralizer (size : L.SizeLE (σ.dim s)) (hU : U.SpanSizeLE (σ s)) :
    U.centralizer.SpanSizeLE (σ (s + 10)) :=
  spanSizeLE_transporter size.sizeIn hU Submodule.spanSizeLE_bot

/-- If the rank and the structure constants are at most `σ.dim s` and `U` is spanned by integral
vectors with entries at most `σ s`, its normaliser is spanned by integral vectors with entries at
most `σ (s + 10)`. -/
theorem spanSizeLE_normalizer (size : L.SizeLE (σ.dim s)) (hU : U.SpanSizeLE (σ s)) :
    U.normalizer.SpanSizeLE (σ (s + 10)) :=
  spanSizeLE_transporter size.sizeIn hU hU

/-- Let the rank and the structure constants be at most `σ s`. If `U` is spanned by integral vectors
with entries at most `σ s`, then so is `⁅U, U⁆`, with the bound `σ (s + 4)`. -/
theorem SizeLE.spanSizeLE_lie (size : L.SizeLE (σ s)) (hU : U.SpanSizeLE (σ s)) :
    ⁅U, U⁆.SpanSizeLE (σ (s + 4)) := hU.map₂ _ fun a b ha hb ↦
  ⟨⁅a, b⁆, (L.comp_lie a b (Int.castRingHom ℚ)).symm, size.natAbs_lie_le ha hb⟩

/-- Let the rank be at most `σ.dim s` and the structure constants at most `σ s`. If `U` is spanned
by integral vectors with entries at most `σ s`, the projection onto `U` has denominator at most
`σ (s + 9)`, and its numerator has entries at most `σ (s + 13)`. -/
theorem den_le_and_num_proj_le_of_spanSizeLE (size : L.SizeIn σ s)
    (small : U.SpanSizeLE (σ s)) :
    L.den U ≤ σ (s + 9) ∧ ∀ i j, ((L.proj U).num i j).natAbs ≤ σ (s + 13) :=
  den_orthogonalProj_le_of_spanSizeLE (s := s + 3)
    (L.map_intCast_killing ℚ) (by small [size.rank_le]) (small.mono (by small))
    size.natAbs_killing_le

/-- If the rank and the structure constants are at most `σ.dim s` and `U` is spanned by integral
vectors with entries at most `σ s`, the denominator of `U` is at most `σ (s + 10)`. -/
theorem den_le_of_spanSizeLE (size : L.SizeLE (σ.dim s)) (small : U.SpanSizeLE (σ s)) :
    L.den U ≤ σ (s + 10) :=
  (den_le_and_num_proj_le_of_spanSizeLE size.sizeIn small).1.trans (by small)

/-- Let the rank be at most `σ.dim s` and the structure constants at most `σ s`. If `U` is spanned
by integral vectors with entries at most `σ s`, the denominator of its centraliser is at most
`σ (s + 19)`. -/
theorem SizeIn.den_centralizer_le (size : L.SizeIn σ s) (small : U.SpanSizeLE (σ s)) :
    L.den U.centralizer ≤ σ (s + 19) :=
  (den_le_and_num_proj_le_of_spanSizeLE (size.mono le_self_add)
    (spanSizeLE_transporter size small Submodule.spanSizeLE_bot)).1

end LieLattice

namespace HermitianDatum

variable {n : ℕ} {U : Submodule ℚ (Fin n → ℚ)} {y : Fin n → ℝ} {σ : GrowthScale} {s : ℕ}
  {D : HermitianDatum n}

/-- Let the rank be at most `σ.dim s` and let `y` be reduced with constant `σ s`. A subalgebra
normalised by `y` of denominator at most `σ s` is spanned by integral vectors with entries at most
`σ (s + 30)`. -/
theorem IsNormalisedSubalgebra.spanSizeLE_of_mem_siegelSet_one
    (hU : D.IsNormalisedSubalgebra U y) (dim_le : n ≤ σ.dim s)
    (reduced : y ∈ D.siegelSet 1 (σ s)) (den : D.den U ≤ σ s) : U.SpanSizeLE (σ (s + 30)) :=
  (hU.sharesOrthogonalComplement.spanSizeLE_of_den_orthogonalProj_le
    (by simpa) (mem_siegelSet_one_iff.1 reduced).2 den).mono (by small)

/-- Let the rank be at most `σ.dim s`, and let the integral automorphism `γ` move `y` to a point
reduced with constant `σ s`. If `U` is normalised by `y` and has denominator at most `σ s`, then
`γ U` is spanned by integral vectors with entries at most `σ (s + 30)`. -/
theorem IsNormalisedSubalgebra.spanSizeLE_smul
    (hU : D.IsNormalisedSubalgebra U y) (γ : D.aut)
    (dim_le : n ≤ σ.dim s) (reduced : γ • y ∈ D.siegelSet 1 (σ s)) (den : D.den U ≤ σ s) :
    (γ • U).SpanSizeLE (σ (s + 30)) :=
  (hU.smul γ).spanSizeLE_of_mem_siegelSet_one dim_le reduced
    (by rwa [Subgroup.smul_def, (isMorphism_of_mem_aut γ.2).den_smul])

/-- If for every prime `l` there is an `l`-adic place of `ℂ` at which `N` times the projection onto
`U` is integral, then the denominator divides `N`. -/
theorem den_dvd_of_locally_integral {N : ℕ}
    (integral : ∀ (l : ℕ) [Fact l.Prime], ∃ v : PadicPlace l,
      v.abs N * v.abs.matrixNorm (D.proj U.complexSpan) ≤ 1) : D.den U ∣ N := by
  refine den_dvd_iff_forall_padic_norm_le_one.2 fun l _ i j ↦ ?_
  obtain ⟨v, le⟩ := integral l
  grw [← v.abs.le_matrixNorm i j] at le
  simpa [← D.map_proj, ← v.abs_ofPadic] using le

end HermitianDatum
