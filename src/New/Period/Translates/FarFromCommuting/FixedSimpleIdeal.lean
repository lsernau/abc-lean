import Lib.Lie.Padic.NearIdentity
import Lib.Lie.Norm.Grading
import New.Period.Translates.SliceIsogeny.Colour
import New.Period.GaloisImage.Envelope
import Lib.Hermitian.Slice.Commutant
import New.Period.Translates.FarFromCommuting.CrudeIdeal
import New.Period.Translates.FarFromCommuting.Criterion

/-!
# First components, and maps that fix a simple ideal of the envelope

This file supplies the algebra by which `FewLattices.CrudeSlice` shows that the slice isogeny `β` of
the two translates lemma is the identity on a simple ideal `𝔢`, unless the mark fails to have two
values there. `U = [mt, mt]` is the derived
Mumford–Tate algebra of the point `y`, and `M ⊇ U` a *hull* (`IsHull`), in use an envelope: a
rational semisimple algebra with the same centraliser as `U`. The ideal `𝔢` is one of
`M_ℂ`. The map `β` acts on the Weil restriction `X = 𝔤 ⊗ F` from a totally real field `F ⊆ ℂ`, while
`U`, `M` and `𝔢` lie in `𝔤_ℂ`. They are compared through the *first component* `𝔤 ⊗ F → 𝔤_ℂ`, given
by `F ⊆ ℂ`.

A rational automorphism `β` that is `1` modulo `p²` acts on first components by a map `b` that
commutes with the same matrices as some `ad x` (`exists_hasBlock_of_congr_one`; the proof
takes a logarithm). Main result (`IsHull.mulVec_eq_of_sub_mem`): if such a `b` keeps `M_ℂ` and
displaces `U` by vectors that centralise `𝔢`, it is the identity on `𝔢`. For the part of `x` in `𝔢`
commutes with `U`, so is zero. The first half of the file reduces conditions in `𝔤 ⊗ F` to
conditions on components.
-/

open Matrix Matrix.GeneralLinearGroup Submodule LieLattice Size

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ}

/-- If the matrix `A` is a Hodge class at the point `y` of norm at most that of the identity
(`IsHodgeMatrix`), then `A ⊗ 1` is one at `y ⊗ 1`. -/
theorem IsHodgeMatrix.isHodgeMatrix_tensorOne {A} (hodge : D.IsHodgeMatrix A y)
    (X : D.WeilRestriction) :
    X.datum.IsHodgeMatrix (tensorOne finProdFinEquiv A) (X.diagonalPoint y) := by
  -- It acts on each component as `A`, whose conjugates are `A` again and so commute with `ad y`.
  let ι := Rat.castHom ℂ
  have block : X.HasBlock ι 1 1 (tensorOne finProdFinEquiv A) (A.map ι) := X.hasBlock_tensorOne _
  have commute (φ : ℂ ≃+* ℂ) : Commute (D.ad ℂ ((↑) ∘ y)) ((A.map ι).map φ) := by
    simpa [ι, map_ad, Function.comp_def] using! hodge.commute.map Complex.ofRealHom.mapMatrix
  exact X.isHodgeMatrix block hodge.mem commute hodge.killingNormSq_le
    (D.map_killingNormSq _ ι).symm

variable {X : D.WeilRestriction} {M : Submodule ℚ (Fin n → ℚ)}

/-!
### Components

The algebra `(𝔤 ⊗ F)_ℂ` is a sum of copies of `𝔤_ℂ`, one for each embedding of `F`. For `F = ℚ(√2)`
the vector `a + b √2`, with `a, b ∈ 𝔤`, has the components `a + √2 b` and `a - √2 b`. The maps are
given by these matrices.
* `X.eval ς` takes the component for the embedding `ς|F`, where `ς` is an automorphism of `ℂ`.
* `X.eval` (that is, `ς = 1`) takes the first component, and `X.incl` includes the first copy.
* `X.diagonal ℚ` is `a ↦ a ⊗ 1`, all of whose components are `a`; `X.diagonalPoint y` is `y ⊗ 1`.
* `tensorOne finProdFinEquiv C` is `C ⊗ 1`, which acts on each component as the matrix `C` on `𝔤`.

The map `π₁` takes a rational vector of `𝔤 ⊗ F` to its first component; so the preimage
`M.complexSpan.comap π₁` is `M ⊗ F`. The *transporter* `I.transporter W`
consists of the `a` with `[a, I] ⊆ W`. The letter `𝔲` stands for `U_ℂ`.
-/

local notation "𝔲" => complexSpan (derivedMumfordTateAlgebra D y)

namespace WeilRestriction

variable {I : Submodule ℚ (Fin X.lieDim → ℚ)}

local notation "π₁" => component X (Rat.castHom ℂ) 1

variable (X I) in
/-- The first component of a subspace `I ≤ 𝔤 ⊗ F`: the projection of its complex span to the first
copy of `𝔤_ℂ`. It lets conditions on `I` be tested in `𝔤_ℂ`. -/
noncomputable abbrev firstComponent : Submodule ℂ (Fin n → ℂ) := I.complexSpan.map X.eval.mulVecLin

/-- The first component of `I` lies in `W` if and only if all vectors of `I` have their first
component in `W`. -/
theorem firstComponent_le_iff {W} : X.firstComponent I ≤ W ↔ I ≤ W.comap π₁ := by
  rw [map_le_iff_le_comap, piBaseChange_le]
  rfl

/-- Let `a₁` be the first component of `a ∈ 𝔤 ⊗ F`, and `W ≤ 𝔤_ℂ`. All `[a, b]` with `b ∈ I` have
their first component in `W` if and only if `ad a₁` maps the first component of `I` into `W`. -/
theorem transporter_comap (W : Submodule ℂ _) :
    I.transporter (W.comap π₁) = ((X.firstComponent I).transporter W).comap π₁ := by
  ext a
  refine .trans ?_ (firstComponent_le_iff (W := W.comap (D.ad ℂ _).mulVecLin)).symm
  exact forall₂_congr fun b _ ↦ (congrArg (· ∈ W) (X.component_lie _ 1 a b)).to_iff

/-- A rational vector commutes with `I` if and only if the first components commute. -/
theorem centralizer_eq_comap : I.centralizer = (X.firstComponent I).centralizer.comap π₁ := by
  -- A rational vector with first component zero is zero, as the other components are conjugates.
  have zero : comap π₁ ⊥ = ⊥ := bot_unique fun a (first : π₁ a = 0) ↦
    (X.eq_zero_iff (Rat.castHom ℂ)).2 fun φ ↦ by
      simpa [funext_iff, component_apply, evalAt, mulVec, dotProduct] using congr(φ ∘ $first)
  rw [← transporter_comap, zero]

variable (X y) in
/-- The Mumford–Tate algebra of `y ⊗ 1` is `mt ⊗ 1`. -/
theorem mumfordTateAlgebra_diagonalPoint : X.datum.mumfordTateAlgebra (X.diagonalPoint y) =
    (D.mumfordTateAlgebra y).map (X.diagonal ℚ).mulVecLin := by
  simpa using mumfordTateAlgebra_mulVec (X.isHom_diagonal ℚ) y

variable (X y) in
/-- Its derived algebra is `[mt, mt] ⊗ 1`. -/
theorem derivedMumfordTateAlgebra_diagonalPoint :
    X.datum.derivedMumfordTateAlgebra (X.diagonalPoint y) =
    (D.derivedMumfordTateAlgebra y).map (X.diagonal ℚ).mulVecLin := by
  rw [derivedMumfordTateAlgebra, X.mumfordTateAlgebra_diagonalPoint,
    (X.isHom_diagonal ℚ).bracket_map]

/-- **Two components act alike.** Let `𝔲 = [mt, mt]_ℂ` be the derived Mumford–Tate algebra of `y`,
and `I` a rational subalgebra of `𝔤 ⊗ F` with real span stable under `ad (y ⊗ 1)` and first
component `W`. Let the subspace `N` of `𝔤_ℂ` commute with the centraliser of `W` in `𝔲 + W`. Let `ς`
be an automorphism of `ℂ` whose inverse, applied to coordinates, maps `N` into itself. Then for each
`a ∈ 𝔲` there is `ξ ∈ I_ℂ` whose first component (`X.eval`) and component `ς` (`X.eval ς`) both
differ from `a` by vectors that commute with `N`. -/
theorem exists_sub_mem_centralizer (hI : X.datum.IsNormalisedSubalgebra I (X.diagonalPoint y))
    {N : Submodule ℂ _} {ς : ℂ ≃+* ℂ} (fixes : ∀ z ∈ N, ς.symm ∘ z ∈ N)
    (acts : (𝔲 ⊔ X.firstComponent I) ⊓ (X.firstComponent I).centralizer ≤ N.centralizer) :
    ∀ a ∈ 𝔲, ∃ ξ ∈ I.complexSpan,
      a - X.eval *ᵥ ξ ∈ N.centralizer ∧ a - X.eval ς *ᵥ ξ ∈ N.centralizer := by
  intro a ha
  -- As `a ⊗ 1` normalises `I`, it is `ξ + r` with `ξ ∈ I_ℂ` and `r ∈ Z(I)_ℂ`.
  have split : X.diagonal ℂ *ᵥ a ∈ I.complexSpan ⊔ I.centralizer.complexSpan := by
    rw [← piBaseChange_sup, ← hI.normalizer_eq_sup_centralizer]
    refine piBaseChange_mono hI.mumfordTateAlgebra_le_normalizer ?_
    rw [X.mumfordTateAlgebra_diagonalPoint, piBaseChange_map, X.map_diagonal]
    exact mem_map_of_mem (piBaseChange_mono derivedMumfordTateAlgebra_le ha)
  obtain ⟨ξ, hξ, r, hr, sum⟩ := mem_sup.1 split
  -- The map `φ⁻¹` takes the component `φ` to the first one and keeps rational spaces. So it takes
  -- `a - ξ_φ = r_φ` into `𝔲 + W` and into `Z(W)`, hence into `Z(N)`.
  have alike (φ : ℂ ≃+* ℂ) : φ.symm ∘ (a - X.eval φ *ᵥ ξ) ∈ N.centralizer := by
    have back (s) : φ.symm ∘ (X.eval φ *ᵥ s) = X.eval *ᵥ φ.symm ∘ s := by
      simpa using! (X.eval_mul_mulVec φ⁻¹ φ s).symm
    have part : a - X.eval φ *ᵥ ξ = X.eval φ *ᵥ r := by
      simpa [mulVec_add, sub_eq_iff_eq_add'] using congr(X.eval φ *ᵥ $sum).symm
    refine acts ⟨?_, ?_⟩
    · rw [map_comp_sub, back]
      exact sub_mem_sup (ringEquiv_comp_mem_complexSpan ha _)
        (mem_map_of_mem (ringEquiv_comp_mem_complexSpan hξ _))
    · rw [part, back]
      exact firstComponent_le_iff.2 centralizer_eq_comap.le
        (mem_map_of_mem (ringEquiv_comp_mem_complexSpan hr φ.symm))
  -- Take `φ = 1` and `φ = ς`, whose inverse keeps `N`.
  exact ⟨ξ, hξ, alike 1, mem_centralizer_iff'.2 fun z hz ↦
    (D.comp_lie_comp_eq_zero_iff (f := ς.symm.toRingHom) ς.symm.injective).1
      (mem_centralizer_iff'.1 (alike ς) _ (fixes z hz))⟩

variable (X) in
/-- Let the rational automorphism `β` of `𝔤 ⊗ F` be `1` modulo `p²`. It acts on the
summand `𝔤_ℂ` of `(𝔤 ⊗ F)_ℂ` that belongs to `F ⊆ ℂ` by an automorphism `b` (`HasBlock`), so fixes
the copy in this summand of each space that `b` fixes.
This `b` commutes with the same matrices as some `ad x`, which the proof gets from the `p`-adic
logarithm of `β`. -/
theorem exists_hasBlock_of_congr_one {β} (aut : β ∈ X.datum.rationalGroup) {p : ℕ}
    [Fact p.Prime] (congr : toPadic p β ∈ padicCongruenceSubgroup p (p ^ 2)) :
    ∃ b ∈ D.autGroup ℂ, X.HasBlock (Rat.castHom ℂ) 1 1 β.1 b.1 ∧
      (∀ {N : Submodule ℂ _}, (∀ a ∈ N, b.1 *ᵥ a = a) →
        N.map X.incl.mulVecLin ≤ (β.1 - 1).mulVecLin.ker.complexSpan) ∧
      ∃ x, ∀ A, Commute A b.1 ↔ Commute A (D.ad ℂ x) := by
  -- The complex form `B` of `β` and its logarithm `ad ξ` are polynomials in each other.
  obtain ⟨v⟩ : Nonempty (PadicPlace p) := inferInstance
  replace aut := rationalGroup_le_autGroup aut
  let B := β.map (Rat.castHom ℂ)
  have B_eq : (toPadic p β).1.map v.ofPadic = B.1 := ext fun _ _ ↦ by simp [B]
  obtain ⟨ξ, powers⟩ :=
    X.datum.isKilling.exists_adjoin_pow_eq (aut.map _) (norm_sub_one_lt_one_div congr) v.ofPadic
  have generates : Algebra.adjoin ℂ {B.1} = Algebra.adjoin ℂ {X.datum.ad ℂ ξ} := by
    simpa only [B_eq, pow_one] using powers 1 one_pos
  obtain ⟨P, hP : P.aeval (X.datum.ad ℂ ξ) = B.1⟩ :=
    Algebra.adjoin_mem_exists_aeval ℂ _ (generates.le (Algebra.self_mem_adjoin_singleton ℂ _))
  obtain ⟨Q, hQ : Q.aeval B.1 = X.datum.ad ℂ ξ⟩ :=
    Algebra.adjoin_mem_exists_aeval ℂ _ (generates.ge (Algebra.self_mem_adjoin_singleton ℂ _))
  -- On the first copy `ad ξ` acts as `ad x`, so `B = P (ad ξ)` acts as `b = P (ad x)`.
  have factor := X.isDirectFactor_evalAt (algebraMap X.F ℂ)
  let x := X.eval *ᵥ ξ
  let b := P.aeval (D.ad ℂ x)
  have row : X.eval * B.1 = b * X.eval := hP ▸ (aeval_intertwine (factor.isHom ξ).symm P).symm
  have column : B.1 * X.incl = X.incl * b := hP ▸ aeval_intertwine (factor.ad_mul ξ) P
  have fixes {a} (fixed : b *ᵥ a = a) : B.1 *ᵥ X.incl *ᵥ a = X.incl *ᵥ a := by
    rw [mulVec_mulVec, column, ← mulVec_mulVec, fixed]
  -- It is invertible, and the product of the inclusion, `B` and the projection, which keep
  -- brackets.
  have inverse : b * (X.eval * B⁻¹.1 * X.incl) = 1 := by simp [← Matrix.mul_assoc, ← row]
  have product : X.eval * B.1 * X.incl = b := by simp [row, Matrix.mul_assoc]
  have hom : D.IsEndomorphism b :=
    product ▸ (factor.isHom.mul (X.datum.map_mem_autGroup _ aut)).mul factor.isHom_inclusion
  -- Likewise `ad ξ = Q (B)` acts as `Q (b)`. So `b` and `ad x` are polynomials in each other.
  have log_eq := calc D.ad ℂ x
    _ = X.eval * Q.aeval B.1 * X.incl := by simp [hQ, X.isHom_evalAt _ ξ, Matrix.mul_assoc, x]
    _ = Q.aeval b := by simp [← aeval_intertwine row.symm, Matrix.mul_assoc]
  have same (A) : Commute A b ↔ Commute A (D.ad ℂ x) := by
    constructor <;> apply Algebra.commute_of_mem_adjoin_singleton_of_commute (R := ℂ)
    · exact log_eq ▸ Q.aeval_mem_adjoin_singleton ℂ b
    · exact P.aeval_mem_adjoin_singleton ℂ _
  exact ⟨.mkOfMulEqOne b _ inverse, hom, row, fun fixed ↦ map_le_iff_le_comap.2 fun a ha ↦
    mem_piBaseChange_ker_sub_one_iff.2 (fixes (fixed a ha)), x, same⟩

end WeilRestriction

/-! ### Hulls -/

namespace IsHull

variable (hull : D.IsHull y M) {𝔢 : Submodule ℂ (Fin n → ℂ)}
include hull

/-- **A map that fixes `U` up to the centraliser of `𝔢` fixes `𝔢`.** This is the main result of the
file. Let `M` be a hull of `U = [mt, mt]` (`IsHull`), so a semisimple algebra with the centraliser
of `U`, and `𝔢` a simple ideal of `M_ℂ`. Let the automorphism `b` commute with the projection onto
`M_ℂ`, and with the same matrices as `ad x`; in use `ad x` is a `p`-adic logarithm of `b`. If
`b u - u` commutes with `𝔢` for all `u ∈ U_ℂ`, then `b` is the identity on `𝔢`. -/
theorem mulVec_eq_of_sub_mem (ideal : D.IsSimpleIdeal M.complexSpan 𝔢) {b x}
    (aut : b ∈ D.autGroup ℂ) (log : ∀ A, Commute A b.1 ↔ Commute A (D.ad ℂ x))
    (keeps : Commute b.1 (D.proj M.complexSpan))
    (moved : (𝔲).map (b.1 - 1).mulVecLin ≤ 𝔢.centralizer) : ∀ z ∈ 𝔢, b.1 *ᵥ z = z := by
  -- The map `b` fixes `z` if and only if it commutes with `ad z`, so if and only if `x` does.
  have fixed_iff {z} : b.1 *ᵥ z = z ↔ ⁅z, x⁆ = 0 := by
    rw [← D.isKilling.commute_ad_iff, ← log, commute_iff_eq, aut z, b.mul_left_inj,
      (D.isKilling.ad_injective ℂ).eq_iff, eq_comm]
  -- As `x` normalises `M_ℂ`, it normalises `𝔢`. So `b` commutes with the projection `π` onto `𝔢`.
  have hM := hull.isSemisimpleSubalgebra_complexSpan
  have normal : x ∈ 𝔢.normalizer := hM.normalizer_le_of_isIdeal ideal.toIsIdeal
    fun _ ↦ hM.nondegenerate.mulVec_mem_of_commute ((log _).1 keeps.symm).symm
  let π := D.proj 𝔢
  have commute : Commute π b.1 := (log π).2 (D.commute_ad_proj normal).symm
  -- Hence `b` fixes `π u` for `u ∈ 𝔲`, so `[u, x] = [u - π u, x]` centralises `𝔢`. Only zero in `𝔢`
  -- commutes with `𝔲`, so `x` centralises `𝔢`.
  have stable : 𝔲 ≤ 𝔢.normalizer := hull.complexSpan_le.trans ideal.normalizes
  have free : Disjoint 𝔢 (centralizer 𝔲) :=
    hM.disjoint_centralizer.mono ideal.le hull.centralizer_complexSpan.le
  have central : x ∈ 𝔢.centralizer := by
    refine ideal.mem_centralizer_of_lie_mem normal stable free fun u hu ↦ ?_
    have fixed : b.1 *ᵥ π *ᵥ u = π *ᵥ u := by
      simpa [mulVec_sub, ← commute.eq, sub_eq_zero] using
        ideal.proj_eq_zero (moved (mem_map_of_mem hu))
    have bracket : ⁅u - π *ᵥ u, x⁆ ∈ 𝔢.centralizer :=
      lie_mem_comm.1 (lie_mem_centralizer normal (ideal.sub_proj_mem_centralizer (stable hu)))
    rwa [sub_lie, fixed_iff.1 fixed, sub_zero] at bracket
  exact fun z hz ↦ fixed_iff.2 (mem_centralizer_iff.1 central z hz)

end IsHull

end HermitianDatum

