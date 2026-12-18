import New.Period.Translates.FarFromCommuting.FixedSimpleIdeal

/-!
# A hull that is spanned by small integer vectors

This file ends the construction of a small hull for the period bound: it builds the hull from small
subspaces that `SmallHull` supplies. The notation is that of `Denominator.CrudeDenominator`, with
`U = [mt, mt]`; `Z` and `N` denote centralisers and normalisers. The *Hodge ideals* `B` of `U_ℂ` are
the conjugates of the noncompact part of `U_ℝ` (`hodgeIdeal`). A *hull* is a rational semisimple
algebra over `U` that has the centraliser of `U` and normalises each `Z(B)` (`IsHull`); an example
is `𝔰𝔬(2, m + 1) ⊇ 𝔰𝔬(2, m)`. As `B` need not be rational, it is compared with rational subspaces of
`𝔤 ⊗ F`, for the field `F = X.F`, through their *first components*, their images in `𝔤_ℂ`
for the inclusion `F ⊆ ℂ`. `π₁` takes a rational vector to its first component, and `ι` is the
inclusion `𝔤 ⊆ 𝔤_ℂ`.

Main result (`exists_isHull_spanSizeLE`): if for each Hodge ideal `B` the rational points of
`Z(B)` and of `N(Z(B))` are spanned by small integer vectors, then so is some hull. The rational
vectors of `Z(Z(U))` that normalise all `Z(B)` form a reductive algebra. It is small, because
`Z(U) = ⋂ Z(B)` and the `N(Z(B))` are, and its derived algebra is the hull. The hypothesis holds
if `B` has the centraliser of the first component of a small subspace of `𝔤 ⊗ F`
(`WeilRestriction.spanSizeLE_comap_centralizer`).
-/

open LieLattice Matrix Submodule

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {τ : GrowthScale} {t : ℕ} {y : Fin n → ℝ}
  {X : D.WeilRestriction}

local notation "π₁" => WeilRestriction.component X (Rat.castHom ℂ) 1
local notation "ι" => RingHom.compLeftₛₗ (algebraMap ℚ ℂ) (Fin n)

namespace WeilRestriction

variable {I : Submodule ℚ (Fin X.lieDim → ℚ)}

/-- The first component of the centraliser of `I ≤ 𝔤 ⊗ F` is the centraliser of the first
component of `I`. -/
theorem firstComponent_centralizer :
    X.firstComponent I.centralizer = (X.firstComponent I).centralizer := by
  -- The projection keeps brackets. A vector `z` that commutes with the component of `I` is the
  -- component of its inclusion, which commutes with `I_ℂ`.
  rw [firstComponent, complexSpan, ← X.datum.centralizer_piBaseChange ℂ I]
  refine (X.isHom_evalAt _).map_centralizer_le.antisymm fun z hz ↦
    ⟨X.incl *ᵥ z, mem_centralizer_iff.2 fun a ha ↦ ?_, by simp⟩
  have zero : ⁅X.eval *ᵥ a, z⁆ = 0 := mem_centralizer_iff.1 hz _ ⟨a, ha, rfl⟩
  rw [(X.isDirectFactor_evalAt _).lie_mulVec, zero, mulVec_zero]

/-- A rational vector of `𝔤 ⊗ F` normalises the centraliser of `I ≤ 𝔤 ⊗ F` if and only if its first
component, its image in `𝔤_ℂ`, normalises the centraliser of the first component of `I`. -/
theorem normalizer_centralizer_eq_comap :
    I.centralizer.normalizer = (X.firstComponent I).centralizer.normalizer.comap π₁ :=
  calc _ = I.centralizer.transporter ((X.firstComponent I).centralizer.comap π₁) :=
        congrArg _ centralizer_eq_comap
    _ = _ := by rw [transporter_comap, firstComponent_centralizer]

/-- **Descent of small generators from `𝔤 ⊗ F` to `𝔤`.** Let step `t` of the scale bound the ranks
and structure constants of `𝔤` and `𝔤 ⊗ F` (`SizeIn`) and the matrix of the diagonal `x ↦ x ⊗ 1`.
Let `I ≤ 𝔤 ⊗ F` be spanned by integer vectors with entries at most `τ t`, and let `B` be its first
component. Then the rational points of `Z(B)` and of `N(Z(B))` are spanned by integer vectors with
entries at most `τ (t + 18)` and `τ (t + 28)`. -/
theorem spanSizeLE_comap_centralizer (size : D.SizeIn τ t) (size' : X.datum.SizeIn τ t)
    (diagonal_le : ∀ i j, (X.diagonal ℤ i j).natAbs ≤ τ t) (small : I.SpanSizeLE (τ t)) :
    ((X.firstComponent I).centralizer.comap ι).SpanSizeLE (τ (t + 18)) ∧
      ((X.firstComponent I).centralizer.normalizer.comap ι).SpanSizeLE (τ (t + 28)) := by
  -- The first component of `x ⊗ 1` is `x`. So the rational points of `W ≤ 𝔤_ℂ` are the preimage
  -- under the diagonal of the vectors of `𝔤 ⊗ F` with the first component in `W`.
  have descend {u} (le : t ≤ u) {W : Submodule ℂ _} (hW : (W.comap π₁).SpanSizeLE (τ u)) :
      (W.comap ι).SpanSizeLE (τ (u + 8)) := by
    convert hW.comap (A := X.diagonal ℤ) (by small [size.rank_le]) (by small [size'.rank_le])
      (by small) using 1
    ext x
    have first : π₁ (X.diagonal ℚ *ᵥ x) = ι x := X.component_diagonal_mulVec ..
    simp [first]
  -- For `W = Z(B)` and `W = N(Z(B))` these vectors form `Z(I)` and `N(Z(I))`.
  have Z_small : I.centralizer.SpanSizeLE (τ (t + 10)) :=
    X.datum.spanSizeLE_transporter size' small spanSizeLE_bot
  have N_small : I.centralizer.normalizer.SpanSizeLE (τ (t + 20)) :=
    X.datum.spanSizeLE_transporter (size'.mono le_self_add) Z_small Z_small
  rw [X.centralizer_eq_comap] at Z_small
  rw [X.normalizer_centralizer_eq_comap] at N_small
  exact ⟨descend le_self_add Z_small, descend le_self_add N_small⟩

end WeilRestriction

/-- Let `U` be the derived Mumford–Tate algebra and `E` a subalgebra with `U ≤ E ≤ Z(Z(U))`. Let `E`
normalise `Z(B)` for each conjugate `B` of the noncompact part of `U_ℝ` (`hodgeIdeal`). Then
`[E, E]` is a hull: it is semisimple, has the centraliser of `U` and normalises each `Z(B)`. -/
theorem isHull_lie_of_le_normalizer (hy : y ∈ D.domain) {E} (subalgebra : E.IsSubalgebra)
    (U_le : D.derivedMumfordTateAlgebra y ≤ E)
    (central : (D.derivedMumfordTateAlgebra y).centralizer ≤ E.centralizer)
    (normal : ∀ φ, E.complexSpan ≤ (D.hodgeIdeal y φ).centralizer.normalizer) :
    D.IsHull y ⁅E, E⁆ := by
  -- The point `y` normalises `E`, so `E` is reductive. The perfect algebra `U` lies in `[E, E]`.
  have hE := isNormalisedSubalgebra_of_centralizer_le hy subalgebra U_le central
  have le : ⁅E, E⁆ ≤ E := lie_le_iff.2 subalgebra
  replace U_le : D.derivedMumfordTateAlgebra y ≤ ⁅E, E⁆ :=
    (isSemisimpleSubalgebra_derivedMumfordTateAlgebra hy).le_lie U_le
  exact ⟨hy, hE.isSemisimpleSubalgebra_bracket, U_le, central.trans (centralizer_antitone le),
    fun φ ↦ (piBaseChange_mono le).trans (normal φ)⟩

/-- **A hull of bounded height.** Let step `t` of the scale bound the rank and the structure
constants of `𝔤` (`SizeIn`). For each Hodge ideal `B` (`hodgeIdeal`) let the rational points of
`Z(B)` and of `N(Z(B))` be spanned by integer vectors with entries at most `τ t` and `τ (t + 10)`.
Then there is a hull `E`, a semisimple algebra over `[mt, mt]` with the same centraliser
(`IsHull`), that is spanned by integer vectors with entries at most `τ (t + 26)`. The numerals
count steps of the scale. -/
theorem exists_isHull_spanSizeLE (size : D.SizeIn τ t) (hy : y ∈ D.domain)
    (small : ∀ φ, ((D.hodgeIdeal y φ).centralizer.comap ι).SpanSizeLE (τ t) ∧
      ((D.hodgeIdeal y φ).centralizer.normalizer.comap ι).SpanSizeLE (τ (t + 10))) :
    ∃ E, D.IsHull y E ∧ E.SpanSizeLE (τ (t + 26)) := by
  -- The Hodge ideals span `U_ℂ`, so the centraliser `Z` of `U` consists of the rational vectors
  -- that lie in all `Z(B)`. It is small.
  have Z_eq : (D.derivedMumfordTateAlgebra y).centralizer =
      ⨅ φ, (D.hodgeIdeal y φ).centralizer.comap ι := Submodule.ext fun x ↦ by
    rw [← algebraMap_comp_mem_piBaseChange_iff (L := ℂ), ← centralizer_piBaseChange, mem_iInf]
    exact ⟨fun hx φ ↦ centralizer_antitone (hodgeIdeal_le hy) hx,
      le_of_forall_hodgeIdeal_le hy (V := D.kerAd _)⟩
  have Z_small : (D.derivedMumfordTateAlgebra y).centralizer.SpanSizeLE (τ (t + 6)) :=
    Z_eq ▸ spanSizeLE_sInf (Set.forall_mem_range.2 fun φ ↦ (small φ).1) (by small [size.rank_le])
  -- So is the space `N` of the rational vectors that normalise all `Z(B)`.
  let N := ⨅ φ, (D.hodgeIdeal y φ).centralizer.normalizer.comap ι
  have N_small : N.SpanSizeLE (τ (t + 16)) :=
    spanSizeLE_sInf (Set.forall_mem_range.2 fun φ ↦ (small φ).2) (by small [size.rank_le])
  have mem_N {x} : x ∈ N ↔ ∀ φ, algebraMap ℚ ℂ ∘ x ∈ (D.hodgeIdeal y φ).centralizer.normalizer :=
    mem_iInf _
  -- The derived algebra of `E = Z(Z) ∩ N` is a hull.
  let E := (D.derivedMumfordTateAlgebra y).centralizer.centralizer ⊓ N
  have subalgebra : N.IsSubalgebra := fun a ha b hb ↦ by
    simp only [mem_N, comp_lie] at ha hb ⊢
    exact fun φ ↦ isSubalgebra_normalizer _ (ha φ) _ (hb φ)
  have U_le : D.derivedMumfordTateAlgebra y ≤ N := fun x hx ↦ mem_N.2 fun φ ↦
    normalizer_le_normalizer_centralizer
      (le_normalizer_adLieSpan (algebraMap_comp_mem_piBaseChange_iff.2 hx))
  have hull : D.IsHull y ⁅E, E⁆ := isHull_lie_of_le_normalizer hy
    (isSubalgebra_centralizer.inf subalgebra) (le_inf le_centralizer_centralizer U_le)
    (le_transporter_comm.1 inf_le_left) fun φ ↦ piBaseChange_le.2 fun x hx ↦ mem_N.1 hx.2 φ
  -- The brackets of small generators of `E` are small and span `[E, E]`.
  have E_small : E.SpanSizeLE (τ (t + 22)) :=
    (D.spanSizeLE_transporter (size.mono le_self_add) Z_small spanSizeLE_bot).inf N_small
      (by small [size.rank_le])
  exact ⟨⁅E, E⁆, hull, (size.mono le_self_add).spanSizeLE_lie E_small⟩

end HermitianDatum
