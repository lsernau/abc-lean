import New.Period.GaloisImage.Tate

/-!
# Reduction to points whose Mumford–Tate algebra has no centraliser

This file reduces questions on the `l`-adic Galois image at an algebraic point of a Shimura variety
to points at which that image has a semisimple Lie algebra. `D` is a *datum*, a semisimple Lie
algebra `𝔤` on `ℤⁿ` with a hermitian symmetric domain; `T` is a *tower*, a model of an arithmetic
quotient with the Galois action on level structures. For a point `y` over a number field, `mt` is
its Mumford–Tate algebra, `g_l ⊆ 𝔤_ℂ` the complex span, under an embedding `ℚ_l → ℂ`, of the Lie
algebra of its Galois image, and `s_l = [g_l, g_l]`. By `Tate`, `g_l` is semisimple if only zero in
`𝔤` commutes with `mt`, `𝔤` is quasi-split at every prime, the Galois action on `T` comes from
modular forms, the level is deep and the data are bounded (`IsSmall`).

Main result (`nonempty_adjointCover`): every algebraic `y` has an *adjoint cover*, an algebraic
point of that kind on another datum, with a homomorphism onto `[mt, mt]_ℂ` that matches the Hodge
cocharacters and maps its Galois Lie algebra onto `s_l`. Project `y` to the datum of `[mt, mt]`, and
embed this diagonally in a quasi-split extension of scalars by a totally real field; the diagonal
has zero centraliser. So `s_l` is semisimple at every `y`, and `g_l` is the sum of `s_l` and its
centre (`galoisLieAlgebraAt_le_sup`). Used in `HodgeTate.Main`, `Denominator`,
`Translates.FewLattices` and `Extras.MumfordTate`; `Frobenius` imports it. The glossary is in
`Functoriality`.
-/

open Matrix
open Size (𝒮 absorbs_id)

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower}
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ}

namespace CongruenceTower

variable (T y) in
/-- An *adjoint cover* of `y`: an algebraic point of a canonical tower over a datum that is
quasi-split at every prime, whose Mumford–Tate algebra has zero centraliser, with a homomorphism
`hom` of complex Lie algebras onto `[mt, mt]_ℂ`, for the Mumford–Tate algebra `mt` of `y`, that
matches Hodge cocharacters and Galois Lie algebras. It carries semisimplicity from the point to
`y`. There is no covering map of varieties, only this homomorphism. It imitates the passage
from a Shimura variety to the adjoint one of the Mumford–Tate group of a point. For a point `y` of
the upper half plane with `j(y)` algebraic and without complex multiplication,
an example is the point `(y, …, y)` of a
Hilbert modular variety, with the projection to the first factor. -/
structure AdjointCover where
  /-- The rank of the Lie lattice of the cover. -/
  {dim : ℕ}
  /-- The datum of the cover. -/
  {datum : HermitianDatum dim}
  /-- The tower over that datum. -/
  congruenceTower : datum.CongruenceTower
  /-- A fast increasing sequence of bounds (a scale) for the data of the tower. -/
  {growthScale : GrowthScale}
  /-- The index in the scale at which these data are bounded; it is no congruence level. -/
  {level : ℕ}
  /-- The point that covers `y`. -/
  {point : Fin dim → ℝ}
  /-- A number field of definition of the point. -/
  {field : IntermediateField ℚ ℂ}
  /-- The homomorphism from the complex Lie algebra of the cover to `𝔤_ℂ`. -/
  hom : Matrix (Fin n) (Fin dim) ℂ
  /-- The tower is canonical with bounded data, and the datum is quasi-split at every prime. -/
  isSmall : congruenceTower.IsSmall growthScale level
  /-- The point lies in the domain, and `field` contains its coordinates in the lowest model. -/
  isDefinedOver : congruenceTower.IsDefinedOver field point
  /-- Only zero commutes with the Mumford–Tate algebra of the point, whose centraliser is
  `stabilizer`. -/
  stabilizer_eq_bot : datum.stabilizer point = ⊥
  /-- The map `hom` respects brackets. -/
  isHom : datum.IsHom D.toLieLattice hom
  /-- The image of `hom` lies in `[mt, mt]_ℂ`. -/
  range_le : hom.mulVecLin.range ≤ (D.derivedMumfordTateAlgebra y).complexSpan
  /-- The image of the derived Mumford–Tate algebra of the point contains `[mt, mt]_ℂ`. -/
  le_map : (D.derivedMumfordTateAlgebra y).complexSpan ≤
    (datum.derivedMumfordTateAlgebra point).complexSpan.map hom.mulVecLin
  /-- Each conjugate under `Aut ℂ` of the Hodge cocharacter of the point goes to the projection to
  `[mt, mt]_ℂ` of the same conjugate for `y`. -/
  mulVec_comp : ∀ φ : ℂ ≃+* ℂ, hom *ᵥ φ ∘ hodgeCocharacter point =
    D.proj (D.derivedMumfordTateAlgebra y).complexSpan *ᵥ φ ∘ hodgeCocharacter y
  /-- At every place `ℂ ≃ ℂ_l`, `hom` maps the Galois Lie algebra of the point onto `s_l`. -/
  map_galoisLieAlgebraAt : ∀ {l : ℕ} [Fact l.Prime] (v : PadicPlace l),
    (congruenceTower.galoisLieAlgebraAt v point).map hom.mulVecLin = T.derivedGaloisLieAlgebra v y

/-- **Every algebraic point has an adjoint cover.** Let `T` be any tower, a model of an arithmetic
quotient with its level structures, and `y` a point defined over a number field. Then there is an
algebraic point of a canonical tower over a quasi-split datum, whose Mumford–Tate algebra has zero
centraliser, with a homomorphism onto `[mt, mt]_ℂ` that matches Hodge cocharacters and Galois Lie
algebras (`AdjointCover`). No bound on its size is claimed. -/
theorem nonempty_adjointCover (hy : T.IsDefinedOver k y) : Nonempty (T.AdjointCover y) := by
  -- Write `𝔲 = [mt, mt]` in a basis. All data are bounded by some term of the fixed scale `𝒮`, a
  -- row of the Ackermann function. This gives a datum `D'` whose domain holds the projection of
  -- `y`.
  set 𝔲 := D.derivedMumfordTateAlgebra y
  have semisimple : D.IsSemisimpleSubalgebra 𝔲 :=
    isSemisimpleSubalgebra_derivedMumfordTateAlgebra hy.mem
  have stable : D.IsNormalisedSubalgebra 𝔲 y :=
    isNormalisedSubalgebra_derivedMumfordTateAlgebra hy.mem
  obtain ⟨s, size, small⟩ : ∃ s, D.toLieLattice.SizeLE (𝒮.dim s) ∧ 𝔲.SpanSizeLE (𝒮 s) :=
    ((D.eventually_sizeLE 𝒮).and (𝔲.eventually_spanSizeLE 𝒮)).exists
  -- The datum `D'` has a special base point; `π` is the projection to it and `φ` the inclusion.
  obtain ⟨m, D', π, φ, retract, mem : π.map Rat.cast *ᵥ y ∈ D'.domain, pointed, -⟩ :=
    stable.exists_subdatum (s := s) semisimple absorbs_id size.sizeIn.toSizeLE small
  -- An element that commutes with the projection of `y` commutes with `y`, so with `𝔲`.
  have faithful : D'.IsFaithful := fun a commute ↦ by
    have fixes : φ *ᵥ a ∈ D.stabilizer y := by
      rw [mem_stabilizer_iff, ratCast_comp_mulVec, (retract.map ℝ).lie_mulVec stable.ad_mem,
        commute _ mem, mulVec_zero]
    rw [← retract.mulVec_mulVec_eq a]
    exact retract.mulVec_eq_zero (Submodule.centralizer_antitone derivedMumfordTateAlgebra_le fixes)
  -- Some extension `E` of scalars is quasi-split and has a canonical tower `T'`.
  obtain ⟨E, T' : E.datum.CongruenceTower, σ, t, -, hT' : T'.IsSmall σ t⟩ :=
    faithful.exists_weilRestriction_isSmall pointed Set.finite_empty (Set.empty_subset _)
  -- The projection `π` is a homomorphism on the normaliser. Follow it by the diagonal map.
  let α := E.diagonal ℚ * π
  let y' : Fin E.lieDim → ℝ := α.map (↑) *ᵥ y
  have map_bracket (a) (ha : a ∈ 𝔲.normalizer) (b) (_ : b ∈ 𝔲.normalizer) :
      α *ᵥ ⁅a, b⁆ = E.datum.ad ℚ (α *ᵥ a) *ᵥ α *ᵥ b := by
    simp only [α, ← mulVec_mulVec, retract.mulVec_lie ha, ad_mulVec]
    exact (E.isHom_diagonal ℚ).mulVec_lie ..
  -- The composite `α` maps `𝔲` onto the diagonal, which has zero centraliser.
  have free : (𝔲.map α.mulVecLin).centralizer = ⊥ :=
    have onto : (E.diagonal ℚ).mulVecLin.range ≤ 𝔲.map α.mulVecLin := Set.forall_mem_range.2 fun a ↦
      ⟨_, retract.mulVec_mem a, by simp [α, -mulVec_mulVec, retract.mulVec_mulVec_eq]⟩
    eq_bot_mono (Submodule.centralizer_antitone onto) E.centralizer_range_diagonal_eq_bot
  have image_mem : y' ∈ E.datum.domain := by
    simp only [y', α, map_mul_ratCast, ← mulVec_mulVec, E.map_ratCast_diagonal]
    exact E.mapsTo_diagonal mem
  have maps : 𝔲.map α.mulVecLin ≤ E.datum.mumfordTateAlgebra y' :=
    Submodule.map_le_iff_le_comap.2 <| derivedMumfordTateAlgebra_le.trans <|
      mumfordTateAlgebra_le_comap_of_mem
      Submodule.isSubalgebra_normalizer stable.mem_realSpan_normalizer map_bracket
  have centreless := eq_bot_mono (Submodule.centralizer_antitone maps) free
  have derived := (mumfordTateAlgebra_le_sup image_mem).trans_eq (by rw [centreless, sup_bot_eq])
  -- The image of `y` is algebraic, and its Galois Lie algebra is the image of that of `y`.
  obtain ⟨k', -, hy' : T'.IsDefinedOver k' y', galois⟩ :=
    hy.exists_galoisLieAlgebra_eq_map T' stable map_bracket image_mem free
  -- Return by the projection to the first component of the extension and the inclusion `φ`.
  have complex := retract.map ℂ
  let ϖ : Matrix (Fin n) (Fin E.lieDim) ℂ := φ.map ((↑) : ℚ → ℂ) * E.eval
  have projection : ϖ * α.map ((↑) : ℚ → ℂ) = D.proj 𝔲.complexSpan := by
    have first : E.eval * α.map ((↑) : ℚ → ℂ) = π.map (↑) := by
      simp [α, map_mul_ratCast, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc, first, complex.mul_eq_proj]
  have back : E.datum.IsHom D.toLieLattice ϖ := complex.isHom.mul (E.isHom_evalAt _)
  exact ⟨{
    congruenceTower := T'
    hom := ϖ
    isSmall := hT'
    isDefinedOver := hy'
    stabilizer_eq_bot := centreless
    isHom := back
    range_le := by grw [mulVecLin_mul, LinearMap.range_comp_le_range, complex.range_eq]
    le_map x hx := by
      refine ⟨α.map (↑) *ᵥ x, Submodule.map_mulVec_mem_piBaseChange
        (fun a ha ↦ derived (maps ⟨a, ha, rfl⟩)) hx, ?_⟩
      simpa [projection] using complex.nondegenerate.orthogonalProj_eq_self_iff.2 hx
    mulVec_comp χ := by rw [comp_hodgeCocharacter_mulVec, mulVec_mulVec, projection]
    map_galoisLieAlgebraAt v := by
      have image : (T'.galoisLieAlgebraAt v y').map ϖ.mulVecLin =
          (T.galoisLieAlgebraAt v y).map (D.proj 𝔲.complexSpan).mulVecLin := by
        rw [galoisLieAlgebraAt_eq_map (galois _), ← Submodule.map_comp, ← mulVecLin_mul, projection]
      -- This image of a semisimple algebra is spanned by its brackets, so it is `s_l`.
      have cover : E.datum.IsSemisimpleSubalgebra (T'.galoisLieAlgebraAt v y') :=
        isSemisimpleSubalgebra_galoisLieAlgebraAt hT' hy' centreless
      rw [← (cover.map back).perfect, image, lie_map_proj_galoisLieAlgebraAt hy.mem] }⟩

variable {l : ℕ} [Fact l.Prime] {v : PadicPlace l} (hy : T.IsDefinedOver k y)
include hy

/-- **Semisimplicity.** At every algebraic point of any tower, and for every embedding `ℚ_l → ℂ`
given by a place, the derived Galois Lie algebra `s_l = [g_l, g_l]` is semisimple. -/
theorem isSemisimpleSubalgebra_derivedGaloisLieAlgebra :
    D.IsSemisimpleSubalgebra (T.derivedGaloisLieAlgebra v y) := by
  obtain ⟨C⟩ := nonempty_adjointCover hy
  rw [← C.map_galoisLieAlgebraAt]
  exact (isSemisimpleSubalgebra_galoisLieAlgebraAt C.isSmall C.isDefinedOver
    C.stabilizer_eq_bot).map
    C.isHom

/-- Let `y` be defined over a number field (`hy`), and `g_l` its complex Galois Lie algebra at a
place `v : ℂ ≃ ℂ_l`. Each element of `g_l` is the sum of an element of `s_l = [g_l, g_l]` and one
that commutes with `g_l`. As `s_l` is semisimple
(`isSemisimpleSubalgebra_derivedGaloisLieAlgebra`), it follows that `g_l` is reductive. -/
theorem galoisLieAlgebraAt_le_sup :
    T.galoisLieAlgebraAt v y ≤ T.derivedGaloisLieAlgebra v y ⊔
      (T.galoisLieAlgebraAt v y).centralizer := by
  let 𝔤 := T.galoisLieAlgebraAt v y
  let 𝔰 := T.derivedGaloisLieAlgebra v y
  have semisimple := isSemisimpleSubalgebra_derivedGaloisLieAlgebra (v := v) hy
  have ideal : 𝔰.IsIdeal 𝔤 := isIdeal_derivedGaloisLieAlgebra
  -- A bracket of an element of the complementary ideal lies in `s_l` and commutes with it, so is
  -- zero.
  have central : 𝔤 ⊓ 𝔰.centralizer ≤ 𝔤.centralizer := fun z ⟨hz, rest⟩ ↦
    Submodule.mem_centralizer_iff.2 fun x hx ↦ semisimple.eq_zero_of_mem_centralizer
      (Submodule.lie_mem_lie hx hz) (Submodule.lie_mem_centralizer (ideal.normalizes hx) rest)
  exact (semisimple.le_sup_inf_centralizer ideal).trans (sup_le_sup_left central 𝔰)

end CongruenceTower

end HermitianDatum
