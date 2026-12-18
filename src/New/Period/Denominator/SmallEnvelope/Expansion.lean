import New.Period.Denominator.CrudeDenominator
import New.Period.GaloisImage.ShortGrading.NonzeroDegreeIdeal
import New.Period.GaloisImage.ShortGrading.CartanCentralizer
import New.Period.Translates.FarFromCommuting.Criterion

/-!
# Automorphisms that fix an ideal and expand a vector

This file supplies the Hecke translates to which `SmallHull` applies the two translates lemma, on
the way to a small hull in the period bound. The notation is that of `Denominator.CrudeDenominator`.
`B` is an ideal of `𝔲 = [mt, mt]_ℂ` and `x` a vector of `𝔤_ℂ`; places are called `w`. An *expansion*
at a place over `q` is a `q`-adic automorphism that fixes `B`, raises the norm of `x` and has a
bounded power of `q` as its denominator (`IsExpansion`). Think of conjugation by `diag(q, q⁻¹)` on a
factor `𝔰𝔩₂` that commutes with `B`.

Main result (`HasCrudeDenominator.atSplitPlaces_isExpansion`): let `y` satisfy the standing
assumptions `HasCrudeDenominator`, and let the entries of `x` be algebraic of small degree and
height. If `x` does not commute with the centraliser of `B`, then expansions exist at the *split*
places, those whose `ℤ_q` contains a certain short list of algebraic numbers of small degree and
height. Indeed some *grading* `h` (`ad h` is diagonalisable with integer eigenvalues, the degrees)
commutes with `B` and has a vector of positive degree that has the Killing pairing `1` with `x`.
These are algebraic conditions with coefficients of small degree and height, so at split places they
have a solution over `ℤ_q`. Take a power of `q ^ j` in degree `j`.
-/

open AbsoluteValue LieLattice Matrix Size Submodule

namespace HermitianDatum

variable {n s : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale}
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ} {B : Submodule ℂ (Fin n → ℂ)}

local notation "𝔲" => complexSpan (derivedMumfordTateAlgebra D y)

/-- **Gradings in a centraliser detect each vector that does not commute with it.** Let `B` be an
ideal of `𝔲` whose centraliser does not commute with `x`. Then for some grading `h` in the
centraliser, with degrees at most `8 ^ n`, a vector `z` of positive degree is not orthogonal to `x`
for the Killing form. -/
theorem exists_killing_ne_zero (hy : y ∈ D.domain) (ideal : B.IsIdeal 𝔲) {x}
    (moves : x ∉ B.centralizer.centralizer) :
    ∃ h ∈ B.centralizer, D.IsBoundedGrading (8 ^ n) h ∧
      ∃ j > 0, ∃ z ∈ D.degreePart h j, z ⬝ᵥ D.killing ℂ *ᵥ x ≠ 0 := by
  -- The centraliser is spanned by semisimple elements `a`. Each has the centraliser of a grading
  -- `h`.
  by_contra! perp
  refine moves <|
    (isNormalisedSubalgebra_derivedMumfordTateAlgebra hy).centralizer_le_of_isSemisimple
    (N := D.kerAd x) ideal fun a ha semisimple ↦ ?_
  obtain ⟨h, graded, -, ker_eq : D.kerAd h = D.kerAd a⟩ :=
    D.isKilling.exists_isBoundedGrading semisimple
  have central : h ∈ B.centralizer := fun b hb ↦ ker_eq.ge (ha b hb)
  -- If `x` is orthogonal to the positive degrees of `h` and `-h`, it has degree zero.
  have orthogonal : D.degrees h {0}ᶜ ≤ ((dotProductBilin ℂ ℂ).flip (D.killing ℂ *ᵥ x)).ker := by
    refine degrees_le.2 fun j ne z hz ↦ ?_
    obtain neg | pos := lt_or_gt_of_ne ne
    · exact perp (-h) (neg_mem central) graded.neg (-j) (by omega) z (mem_degrees_neg hz)
    · exact perp h central graded j pos z hz
  have zero : x ∈ D.degreePart h 0 :=
    (graded.killingPerp_degrees D.isKilling).le (mem_killingPerp.2 orthogonal)
  exact D.mem_kerAd_comm.1 (ker_eq.le (mem_degreePart_zero.1 zero))

variable {q e : ℕ} [Fact q.Prime] {w : PadicPlace q} {x : Fin n → ℂ}

variable (D B e w x) in
/-- The automorphism `g` of `𝔤_ℂ` is defined over `ℚ_q` at the place `w`, fixes `B` and *expands*
the vector `x`, that is, raises its norm; the denominators of `g` and `g⁻¹` divide `q ^ e`. The
model is a map that is `q ^ j` in degree `j`, where `B` has degree zero and the largest coordinate
of `x` has a negative degree. -/
structure IsExpansion (g : GL (Fin n) ℂ) : Prop where
  /-- It is a product of exponentials of nilpotent elements over `ℚ_q`. -/
  exists_map_eq : ∃ g₀ ∈ D.elementaryGroup ⊤, g₀.map w.ofPadic = g
  /-- The matrices `q ^ e g` and `q ^ e g⁻¹` are integral. -/
  isBoundedWithInverse : w.abs.IsBoundedWithInverse (w.abs (q ^ e : ℕ))⁻¹ g
  fixes : ∀ z ∈ B, g.1 *ᵥ z = z
  lt : w.abs.supNorm x < w.abs.supNorm (g.1 *ᵥ x)

/-- **The value of a grading makes a vector non-integral.** Let the vector `x` have the Killing
pairing `1` with an integral vector `z` of positive degree for the grading `h`. If `|c| < 1`, then
the image of `x` under the map `c ^ h` that is `c ^ j` in degree `j` is not integral. -/
theorem one_lt_supNorm_gradingCocharacter_mulVec {h S} (graded : D.IsGradingElement h S) {j z}
    (pos : 0 < j) (degree : z ∈ D.degreePart h j) (z_le : w.abs.supNorm z ≤ 1)
    (pairing : z ⬝ᵥ D.killing ℂ *ᵥ x = 1) {c : ℂˣ} (c_lt : w.abs c < 1) :
    1 < w.abs.supNorm ((D.gradingCocharacter h c).1 *ᵥ x) := by
  -- The map `g` keeps the Killing form and multiplies `z` by `c ^ j`.
  set g := D.gradingCocharacter h c
  refine lt_of_not_ge fun le ↦ lt_irrefl (1 : ℝ) ?_
  calc 1 = w.abs ((g.1 *ᵥ x) ⬝ᵥ D.killing ℂ *ᵥ g.1 *ᵥ z) := by
        rw [(gradingCocharacter_mem_autGroup graded).mulVec_dotProduct_killing _ _ g.isUnit,
          killing_comm, pairing, map_one]
    _ ≤ w.abs.supNorm (g.1 *ᵥ z) :=
        abs_killing_le_supNorm.trans (mul_le_of_le_one_left supNorm_nonneg le)
    _ ≤ w.abs c ^ j := by
        grw [gradingCocharacter_mulVec graded degree, supNorm_smul, z_le, mul_one, map_zpow₀]
    _ < 1 := zpow_lt_one₀ (w.abs.pos c.ne_zero) c_lt pos

/-- **Expansions exist at split places.** Let `τ.dim ≤ τ` be fast growing sequences of bounds. Let
the point `y` over the number field `k` have the Mumford–Tate algebra `mt`, let the projection onto
`[mt, mt]` have the denominator at most `2 ^ τ s` (`HasCrudeDenominator`), and let `B` be
an ideal of `[mt, mt]_ℂ`. Let the vector `x` not commute with the centraliser of `B`, and let its
entries have size `τ (s + 200)` (`smallPolyRoots`). Then, at each place over a prime
`q` at which some short list of algebraic numbers lies in `ℤ_q` (`AtSplitPlaces`), a `q`-adic
automorphism fixes `B`, raises the norm of `x`, and has a denominator dividing `q ^ e`
(`IsExpansion`), for each `e ≥ τ.dim (s + 80)`. The numerals are generous counts of steps in
`τ`. -/
theorem CongruenceTower.HasCrudeDenominator.atSplitPlaces_isExpansion
    (hy : T.HasCrudeDenominator y σ τ s k)
    (ideal : B.IsIdeal 𝔲) (x_crude : ∀ i, x i ∈ smallPolyRoots (τ (s + 200)) ∅)
    (moves : x ∉ B.centralizer.centralizer) (he : τ.dim (s + 80) ≤ e) :
    τ.AtSplitPlaces (s + 420) fun w ↦ ∃ g, D.IsExpansion B e w.v x g := by
  -- Let `A` hold the pairs of a grading `h` that commutes with `B` and a vector `z` of the degree
  -- `j > 0` that has the pairing `1` with `x`.
  have hT := hy.isBoundedQuasiSplit
  have hσ := hT.absorbs.id_of_ack
  have hU := isSemisimpleSubalgebra_complexSpan_derivedMumfordTateAlgebra hy.degreeHeightLE.mem
  obtain ⟨h, central, graded, j, pos, z, degree, ne⟩ :=
    exists_killing_ne_zero hy.degreeHeightLE.mem ideal moves
  let A := {a : Fin 2 × Fin n →
      ℂ | a.curry 0 ∈ B.centralizer ∧ D.IsBoundedGrading (8 ^ n) (a.curry 0) ∧
    a.curry 1 ∈ D.degreePart (a.curry 0) j ∧ a.curry 1 ⬝ᵥ D.killing ℂ *ᵥ x = 1}
  -- It holds `h` with the multiple of `z` that has the pairing `1`.
  let z₁ := (z ⬝ᵥ D.killing ℂ *ᵥ x)⁻¹ • z
  have normalised : z₁ ⬝ᵥ D.killing ℂ *ᵥ x = 1 := (smul_dotProduct ..).trans (inv_mul_cancel₀ ne)
  have nonempty : A.Nonempty :=
    ⟨Function.uncurry ![h, z₁], central, graded, smul_mem _ _ degree, normalised⟩
  -- It is defined over the set `S` of the entries of `x` and of the projection onto `B`. These
  -- numbers are crude.
  have ⟨n_le, c_le⟩ := hT.isSmallWithSpecialBasePoint.sizeLE.toSizeLE
  let S := Set.range x ∪ Set.range (D.proj B).uncurry
  have crude : S ⊆ smallPolyRoots (τ (s + 200)) ∅ := by
    rintro _ (⟨i, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact x_crude i
    · exact hy.proj_mem_smallPolyRoots
        (isNormalisedSubalgebra_derivedMumfordTateAlgebra hy.degreeHeightLE.mem) hU
          hy.den_le ideal i j
  -- The ideal `B` is cut out by its projection, and the degree `j` is bounded.
  have mem_iff (b) : b ∈ B ↔ D.proj B *ᵥ b = b :=
    (hU.of_isIdeal ideal).nondegenerate.orthogonalProj_eq_self_iff.symm
  have z_ne : z ≠ 0 := fun zero ↦ ne (by simp [zero])
  have j_le : j.natAbs ≤ σ (s + 100) :=
    calc j.natAbs ≤ 8 ^ n := by grind [graded.mem_of_mem_degreePart z_ne degree]
      _ ≤ σ (s + 100) := by small
  -- So membership in `A` is a short first-order formula in polynomials over `S`.
  have centralizer_iff (a) : a ∈ B.centralizer ↔ ∀ b, D.proj B *ᵥ b = b → D.ad ℂ a *ᵥ b = 0 := by
    simp only [mem_centralizer_iff', mem_iff, ad_mulVec]
  have definable : IsConstructibleOfSize (σ (s + 200)) S A := .of_agree hσ S.toFinite <| by
    have x_mem (i) : x i ∈ S := .inl ⟨i, rfl⟩
    have proj_mem (i j) : D.proj B i j ∈ S := .inr ⟨(i, j), rfl⟩
    simp +unfoldPartialApp only [A, centralizer_iff, mem_degreePart,
      dotProduct_killing_mulVec_eq_trace, ← ad_mulVec, LieLattice.ad_eq_sum, Function.curry]
    -- Tuples with the same small relations over `S` agree on it, by recursion on the formula.
    corresponds
  -- So some pair is crude, hence lies over `ℤ_q` at split places, as does `x`.
  have card : S.ncard + Fintype.card (Fin 2 × Fin n) ≤ σ (s + 200) := by
    simp only [S]
    small
  have padic : τ.AtSplitPlaces (s + 400) fun w ↦ ∃ a ∈ A, ∀ i, a i ∈ w.v.padicInt :=
    (hσ.atSplitPlaces_exists_mem hT.dim_eq definable S.toFinite card crude nonempty).mono
      (by omega) fun _ ↦ id
  have x_padic : τ.AtSplitPlaces (s + 200) fun w ↦ ∀ i, x i ∈ w.v.padicInt :=
    τ.atSplitPlaces_mem (by small [hT.sizeLE_dim.dim_le]) x_crude
  refine ((padic.and x_padic).and (hT.atSplitPlaces_exists_map_eq_gradingCocharacter he)).mono
    (by omega) ?_
  rintro ⟨q, w⟩ ⟨⟨⟨a, ⟨commutes, bounded, eigen, pairing⟩, integral⟩, x_integral⟩, values⟩
  -- At such a place `w` both `x` and the vector of `a` are integral, so its grading gives an
  -- expansion.
  have x_le : w.abs.supNorm x ≤ 1 := (supNorm_le_iff zero_le_one).2 fun i ↦ (x_integral i).1
  have z_le : w.abs.supNorm (a.curry 1) ≤ 1 :=
    (supNorm_le_iff zero_le_one).2 fun i ↦ (integral (1, i)).1
  obtain ⟨c, c_lt : w.abs c < 1, exists_map_eq, isBoundedWithInverse⟩ :=
    values _ bounded fun i ↦ integral (0, i)
  exact ⟨D.gradingCocharacter (a.curry 0) c, {
    exists_map_eq, isBoundedWithInverse
    fixes b hb := D.gradingCocharacter_mulVec_eq_self bounded (commutes b hb)
    lt := x_le.trans_lt
      (one_lt_supNorm_gradingCocharacter_mulVec bounded pos eigen z_le pairing c_lt) }⟩

end HermitianDatum

