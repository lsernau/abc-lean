import New.Period.Translates.SliceIsogeny.Main
import New.Period.Translates.FewLattices.Adapted

/-!
# A slice isogeny fixes a simple ideal, or the mark does not have two values

This file shows that a rational automorphism joining two of many lattices in which the Galois
conjugates of one matrix are nearly integral, as given
by the two translates lemma (`SliceIsogeny.Main`), is trivial on a given simple ideal, unless a
condition on eigenvalues fails; this is the step that makes the two lattices agree on the ideal.
`D` is a Lie algebra `𝔤` on `ℤⁿ` with a hermitian symmetric domain, `y` a point of it over a number
field `k`, with Mumford–Tate algebra `mt`, and `U = [mt, mt]`. The field `F ⊆ ℂ` is totally real,
and `(𝔤 ⊗ F)_ℂ` is a product of copies of `𝔤_ℂ`, one for each embedding of `F`; the inclusion
gives the *first* copy. The *mark* (`ToralMark`) is a rational matrix on `𝔤 ⊗ F` that maps the copy
`ς` to the first by a matrix `A` made from a torus. A *slice isogeny* (`IsSliceIsogeny`) is a
rational automorphism `β` of `𝔤 ⊗ F` whose *displacement algebra* `G`, the least subalgebra that
contains `(β - 1) U` and is normalised by `mt`, nearly commutes with the Galois conjugates of the
mark modulo most small primes (see `IsFarFromCommutingMod`). A matrix has *two values* `1 ≠ c` on a
`U`-module `N ≤ 𝔤_ℂ` if it fixes a nonzero vector in each nonzero submodule and its Killing adjoint
has an eigenvector for `c` in `N` (`HasTwoValues`); this is an obstruction to commuting with `U`.
Bounds are terms `τ s` of an increasing sequence (`GrowthScale`), in use polynomials in the degree
and height of `y`; *small* means at most such a term, and *crude* of small degree and
logarithmic height.

Main result (`map_le_ker_or_not_hasTwoValues`): let the data be small (`IsSmall`) and the value `c`
crude. Let `M ⊇ U` be an *envelope*, a semisimple algebra that stands in for `U` (`IsEnvelope`), and
`𝔢` a simple ideal of `M_ℂ` stable under `ς⁻¹`. Then `β` fixes `𝔢` pointwise, or the transport of
`A` to `y` does not have two values on `𝔢` at the places over small primes `l` at which `ℤ_l`
contains a few given crude numbers (`AtSplitPlaces`). Idea: `G` is semisimple and, by Siegel's bound
for `β`, crude (`proj_mem_smallPolyRoots`). If `U` acts on `𝔢` through `G`, then
`FarFromCommuting.Criterion` shows that `G` cannot nearly commute with matrices with two values
(`atSplitPlaces_not_hasTwoValues`); otherwise `G` commutes with `𝔢`, and `β` fixes it. The results
are used in `FewLattices.Main` and `Denominator.SmallEnvelope.FixedIdeal`.
-/

open ConjAct Matrix Matrix.GeneralLinearGroup Submodule LieLattice FiniteAdele Size

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale} {s : ℕ}
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ} {X : D.WeilRestriction} {β : GL (Fin X.lieDim) ℚ}

local notation "𝔲" => complexSpan (derivedMumfordTateAlgebra D y)

/-- For a point `y` of the domain and any `β ∈ GL_n(ℚ)`, the displacement algebra is a rational
subalgebra that `y` normalises, that is, a sub-Hodge structure at `y`. -/
theorem isNormalisedSubalgebra_displacementAlgebra (hy : y ∈ D.domain) (β) :
    D.IsNormalisedSubalgebra (D.displacementAlgebra y β) y :=
  .of_mumfordTateAlgebra_le hy isSubalgebra_adLieSpan le_normalizer_adLieSpan

/-- **The displacement algebra is semisimple.** Let `y` be a point of the domain and `β` a rational
automorphism of `𝔤` that preserves the domain. Then the least subalgebra that `mt` normalises and
that contains all `β u - u` with `u ∈ [mt, mt]` is semisimple. -/
theorem isSemisimpleSubalgebra_displacementAlgebra (hy : y ∈ D.domain) {β}
    (aut : β ∈ D.rationalGroup) : D.IsSemisimpleSubalgebra (D.displacementAlgebra y β) := by
  -- The normaliser `N` of this algebra `G` is reductive, as `y` normalises it. It suffices that `G`
  -- lies in the semisimple algebra `[N, N]`, for then it is an ideal.
  let G := D.displacementAlgebra y β
  let N := G.normalizer
  have hN : D.IsNormalisedSubalgebra N y :=
    (isNormalisedSubalgebra_displacementAlgebra hy β).normalizer
  suffices G ≤ ⁅N, N⁆ from
    hN.isSemisimpleSubalgebra_bracket.of_isIdeal ⟨this, lie_le_iff.2 hN.isSubalgebra⟩
  -- Both `U` and `β U ⊆ G + U` lie in `N`.
  let U := D.derivedMumfordTateAlgebra y
  have U_le : U ≤ N := derivedMumfordTateAlgebra_le.trans le_normalizer_adLieSpan
  have image_le : U.map β.1.mulVecLin ≤ N := by
    rintro _ ⟨a, ha, rfl⟩
    have moved : (β.1 - 1).mulVecLin a ∈ G := le_adLieSpan (mem_map_of_mem ha)
    simpa using add_mem (isSubalgebra_adLieSpan _ moved : _ ∈ N) (U_le ha)
  -- Being semisimple, they are their own derived algebras, so lie in `[N, N]`.
  have hU : D.IsSemisimpleSubalgebra U := isSemisimpleSubalgebra_derivedMumfordTateAlgebra hy
  replace U_le : U ≤ ⁅N, N⁆ := hU.le_lie U_le
  replace image_le : U.map β.1.mulVecLin ≤ ⁅N, N⁆ :=
    (hU.map (rationalGroup_le_autGroup aut)).le_lie image_le
  -- So do the displacements `β a - a`, and `G`, as `mt` normalises `[N, N]`.
  refine adLieSpan_le hN.bracket.isSubalgebra hN.bracket.mumfordTateAlgebra_le_normalizer ?_
  rintro _ ⟨a, ha, rfl⟩
  simpa using sub_mem (image_le (mem_map_of_mem ha)) (U_le ha)

/-! Below `𝔊` is the displacement algebra of an automorphism `β` of `𝔤 ⊗ F` at the point `y ⊗ 1`. -/

local notation "𝔊" =>
  displacementAlgebra (WeilRestriction.datum X) (WeilRestriction.diagonalPoint X y) β

variable (y) in
/-- Let the first component of `β a` be `b` applied to the first component of `a`, for all
`a ∈ 𝔤 ⊗ F`. Then the projection of the displacement algebra of `β` at `y ⊗ 1` to the first copy of
`𝔤_ℂ` is the least subalgebra that `mt_ℂ` normalises and that contains `(b - 1) [mt, mt]_ℂ`. -/
theorem WeilRestriction.firstComponent_displacementAlgebra {b : Matrix (Fin n) (Fin n) ℂ}
    (first : X.eval * β.1.map ((↑) : ℚ → ℂ) = b * X.eval) : X.firstComponent 𝔊 =
      (D.mumfordTateAlgebra y).complexSpan.adLieSpan ((𝔲).map (b - 1).mulVecLin) := by
  -- The first component respects brackets, so maps generated algebras to generated algebras.
  have span (U V) :
      X.firstComponent (U.adLieSpan V) = (X.firstComponent U).adLieSpan (X.firstComponent V) := by
    simp only [firstComponent, piBaseChange_adLieSpan, (X.isHom_evalAt _).map_adLieSpan]
  -- It takes `U ⊗ 1` to `U_ℂ`, and `β - 1` to `b - 1`.
  have diagonal (U : Submodule ℚ _) :
      X.firstComponent (U.map (X.diagonal ℚ).mulVecLin) = U.complexSpan := by
    simp only [firstComponent, piBaseChange_map, ← Submodule.map_comp, ← mulVecLin_mul,
      X.map_diagonal, X.evalAt_mul_diagonal, mulVecLin_one, Submodule.map_id]
  have moved (U : Submodule ℚ _) : X.firstComponent (U.map (β.1 - 1).mulVecLin) =
      (X.firstComponent U).map (b - 1).mulVecLin := by
    simp only [firstComponent, piBaseChange_map, ← Submodule.map_comp, ← mulVecLin_mul]
    congr 2
    simpa [Matrix.map_sub, Matrix.mul_sub, Matrix.sub_mul] using! first
  rw [span, moved, X.derivedMumfordTateAlgebra_diagonalPoint,
    X.mumfordTateAlgebra_diagonalPoint, diagonal,
    diagonal]

namespace CongruenceTower.ToralLift.ToralMark.IsSliceIsogeny

variable {L : T.ToralLift y} {M : Submodule ℚ (Fin n → ℚ)} {S : L.ToralMark X M} {B : ℕ}
  {g g' : GL (Fin X.lieDim) FiniteAdele} (link : S.IsSliceIsogeny τ s k B g g' β)
  (h : S.IsSmall σ τ s k)
include link h

/-- The complexified displacement algebra of a slice isogeny is semisimple. -/
theorem isSemisimpleSubalgebra : X.datum.IsSemisimpleSubalgebra (𝔊).complexSpan :=
  (isSemisimpleSubalgebra_displacementAlgebra
    (X.mapsTo_diagonal h.degreeHeightLE.mem) link.aut).piBaseChange

/-- **The displacement algebra of a slice isogeny has small degree and logarithmic height.** Assume
the standing bounds `τ s` on `y`, `F`, the torus and the mark (`IsSmall`); in particular the
projections onto `[mt, mt]` and onto the centraliser `Z(mt)` have denominators at most `2 ^ τ s`.
Then each entry of the Killing-orthogonal projection onto the displacement algebra of `β` is a root
of a nonzero integer polynomial of degree at most `τ t` and `ℓ¹`-norm at most `2 ^ τ t`
(`smallPolyRoots`), `t = s + 495`. The offset counts steps of the scale and is not sharp. -/
theorem proj_mem_smallPolyRoots :
    ∀ i j, X.datum.proj (𝔊).complexSpan i j ∈ smallPolyRoots (τ (s + 495)) ∅ := by
  -- The algebra is generated from `U = [mt, mt] ⊗ 1`, its displacements `V` and a grading `η` tied
  -- to `Z = Z(mt) ⊗ 1`. It is crude as soon as `U`, `V` and `Z` have crude spanning vectors.
  -- First write `mt ⊗ 1 = U + C`, where `C` is the centre.
  have hy := h.degreeHeightLE.mem
  let ι := (X.diagonal ℚ).mulVecLin
  let U := (D.derivedMumfordTateAlgebra y).map ι
  let V := U.map (β.1 - 1).mulVecLin
  let Z := (D.stabilizer y).map ι
  let C := (D.stabilizer y ⊓ D.mumfordTateAlgebra y).map ι
  have sum : X.datum.mumfordTateAlgebra (X.diagonalPoint y) = U ⊔ C := by
    rw [← Submodule.map_sup, ← sup_inf_assoc_of_le _ derivedMumfordTateAlgebra_le,
      inf_of_le_right (mumfordTateAlgebra_le_sup hy), X.mumfordTateAlgebra_diagonalPoint]
  have C_le : C ≤ Z := map_mono inf_le_left
  have fixes : Z ≤ X.datum.stabilizer (X.diagonalPoint y) := by
    rw [stabilizer, X.mumfordTateAlgebra_diagonalPoint]
    exact (X.isHom_diagonal ℚ).map_centralizer_le
  have Z_le : Z ≤ C.centralizer := fixes.trans (centralizer_antitone (le_sup_right.trans sum.ge))
  -- The centre is a torus at `y ⊗ 1`, so a grading `η` in its double centraliser stands for it.
  have torus : X.datum.IsTorusAt C (X.diagonalPoint y) :=
    ⟨X.mapsTo_diagonal hy, C_le.trans fixes, C_le.trans Z_le⟩
  obtain ⟨η, mem, graded, -, stands : ∀ W, C.complexSpan ≤ normalizer W ↔ η ∈ normalizer W⟩ :=
    torus.exists_forall_ad_mem_adjoin
  -- As `C ≤ Z ≤ Z(C)`, this double centraliser lies in the centre of `Z(Z)`.
  have central : η ∈ Z.complexSpan.centralizer ⊓ Z.complexSpan.centralizer.centralizer := by
    simp only [centralizer_piBaseChange, ← piBaseChange_inf]
    exact piBaseChange_mono
      (le_inf (centralizer_antitone Z_le) (centralizer_antitone (centralizer_antitone C_le))) mem
  -- So `U + ℂ η` can replace `mt ⊗ 1 = U + C` in the definition of the algebra.
  have generated : (U.complexSpan ⊔ ℂ ∙ η).adLieSpan V.complexSpan = (𝔊).complexSpan := by
    -- The generated algebra depends only on which subspaces the first space normalises.
    calc _ = (U.complexSpan ⊔ C.complexSpan).adLieSpan V.complexSpan := by
          simp only [adLieSpan, sup_le_iff, span_singleton_le_iff_mem, stands]
      _ = _ := by rw [← piBaseChange_sup, ← sum, ← piBaseChange_adLieSpan, displacementAlgebra,
          X.derivedMumfordTateAlgebra_diagonalPoint]
  -- Put `ρ = 2 ^ τ`. Crude denominators give crude spanning vectors, at the cost of 31 steps. The
  -- integer matrix of `ι` is small, so they stay crude in `𝔤 ⊗ F`, at the cost of two more steps.
  -- We aim at the index `s + 220` of Siegel's bound for `β`.
  let ρ := τ.expSameDim
  have image {W : Submodule ℚ _} (small : W.SpanSizeLE (ρ (s + 31))) :
      (W.map ι).SpanSizeLE (ρ (s + 220)) := by
    have entry_le (i j) : (X.diagonal ℤ i j).natAbs ≤ ρ (s + 218) :=
      τ.le_two_pow_of_le (by small [X.natAbs_diagonal_le h.isSmallNumberField i j])
    have dim_le : Fintype.card (Fin n) ≤ ρ.dim (s + 218) := by
      simpa using! h.isBoundedQuasiSplit.sizeLE_dim.dim_le.trans (τ.dim_mono (by omega))
    simpa using (small.mono (by small)).map dim_le entry_le
  have U_small : U.SpanSizeLE (ρ (s + 220)) := image <| h.spanSizeLE_of_den_le
    (isNormalisedSubalgebra_derivedMumfordTateAlgebra hy) h.den_le
  have Z_small : Z.SpanSizeLE (ρ (s + 220)) := image <| h.spanSizeLE_of_den_le
    (isNormalisedSubalgebra_mumfordTateAlgebra hy).centralizer h.den_stabilizer_le
  -- The numerator of `β - 1`, which also maps `U` onto `V`, is crude by Siegel's bound.
  have size : X.datum.SizeIn τ (s + 220) := h.hasSmallSpecialBasePoint.sizeIn.mono (by omega)
  have V_small : V.SpanSizeLE (ρ (s + 222)) := by
    simpa [mulVecLin_map_num, Submodule.map_smul, den_ne_zero, V] using
      U_small.map (by simpa using! size.rank_le) link.natAbs_num_le_expSameDim
  -- The algebra is nondegenerate, being semisimple, and generated from crude `U`, `V`, `Z`.
  -- Generating from data of index `s + 222` costs 273 steps, and `222 + 273 = 495`.
  exact h.isBoundedQuasiSplit.absorbs.id_of_ack.proj_adLieSpan_mem_smallPolyRoots (s := s + 222)
    h.isBoundedQuasiSplit.dim_eq (size.mono (by omega)) X.datum.isKilling
    (hU := U_small.mono (by small)) V_small (hZ := Z_small.mono (by small))
    graded central generated (link.isSemisimpleSubalgebra h).nondegenerate

variable {c : ℂ} (c_mem : c ∈ smallPolyRoots (τ s) ∅)
include c_mem

/-- **No two values on a module on which `U` acts through the displacement algebra.** Let `τ s`
bound the point, the field, the lift and the mark (`IsSmall`), and let `β` be a slice isogeny for
the primes up to `B`. The mark maps the copy `ς = S.ς` of `𝔤_ℂ` to the first one by `A = S.A`. Call
a number *of size* `g` if it is a root of a nonzero integer polynomial of degree at most `g` and
`ℓ¹`-norm at most `2 ^ g` (`smallPolyRoots`). Let `c` be of size `τ s`, and suppose that
* the subspaces `U` and `N` of `𝔤_ℂ` are the ranges of matrices `R` and `P` with at most
  `σ (s + 1500)` columns and entries of size `τ (s + 1500)`;
* the Killing form is nondegenerate on `N`, `U` normalises `N`, and each `U`-submodule of `N` has
  a complement in `𝔤_ℂ` that `U` normalises;
* each `a ∈ U` acts on `N` as both the first component and the component `ς` of one vector of the
  complexified displacement algebra (`alike`).
Then there are at most `τ.dim t` numbers of size `τ t`, `t = s + 3 * 10 ^ 9`, as follows. At each
place over a prime `l ≤ B` at which `ℤ_l` contains them, some conjugate `(u w) A (u w)⁻¹`, with `u`
in the Galois image at `y` over `k` and `w = L.w`, does not have the two values `1` and `c` on `N`
(`HasTwoValues`). The offsets count steps of the scale and are not sharp. -/
theorem atSplitPlaces_not_hasTwoValues {U N m} {R P : Matrix (Fin n) (Fin m) ℂ}
    (m_le : m ≤ σ (s + 1500)) (R_mem : ∀ i j, R i j ∈ smallPolyRoots (τ (s + 1500)) ∅)
    (P_mem : ∀ i j, P i j ∈ smallPolyRoots (τ (s + 1500)) ∅) (spans : R.mulVecLin.range = U)
    (range : P.mulVecLin.range = N) (regular : (D.killing ℂ).NondegenerateOn N)
    (normal : U ≤ N.normalizer)
    (compl : ∀ I ≤ N, U ≤ I.normalizer → ∃ I', IsCompl I I' ∧ U ≤ I'.normalizer)
    (alike : ∀ a ∈ U, ∃ ξ ∈ (𝔊).complexSpan,
      a - X.eval *ᵥ ξ ∈ N.centralizer ∧ a - X.eval S.ς *ᵥ ξ ∈ N.centralizer) :
    τ.AtSplitPlaces (s + 3 * 10 ^ 9) fun w ↦ w.l ≤ B →
      ¬ ∀ u ∈ T.galoisImage k y,
        D.HasTwoValues U N c (toConjAct (w.v.actionAt (u * L.w)) • S.A) := by
  -- The displacement algebra is semisimple and crude. So at split places it is far from commuting
  -- (`IsFarFromCommuting`) with the set `𝒪 w` of `l`-adic matrices whose block from the copy `ς` to
  -- the first has two values. The offsets come from the cited lemmas.
  let 𝒪 (w : PadicPlace.WithPrime) : Set (Matrix _ _ ℚ_[w.l]) :=
    {m | m.map w.v.ofPadic ∈ X.twoValued S.ς U N c}
  let Moves (w) : Prop := X.datum.IsFarFromCommuting 𝔊 (𝒪 w) (τ.dim (s + 1500 + 1000))
  have moves : τ.AtSplitPlaces (s + 1500 + 1000) Moves :=
    (h.isBoundedQuasiSplit.mono le_self_add).atSplitPlaces_isFarFromCommuting regular
      normal compl alike
      (h.isSmallNumberField.mono le_self_add) (link.isSemisimpleSubalgebra h)
      (G_mem := by small [link.proj_mem_smallPolyRoots h]) m_le R_mem P_mem spans range
      (c_mem := by small)
  -- The primes `≤ B` at which it moves the conjugates of the mark divide a crude `N₀`.
  obtain ⟨N₀, ⟨pos, N₀_le : N₀ ≤ 2 ^ τ (s + 2 * 10 ^ 9 + 10)⟩, dvd : ∀ r ≤ B, ∀ [Fact r.Prime],
      X.datum.IsFarFromCommuting 𝔊 (S.galoisOrbit k r) (τ.dim (s + 10 ^ 6)) → r ∣ N₀⟩ :=
    link.dvd_of_isFarFromCommutingMod
  -- Split places avoid `N₀`. Let `w` be one over `l ≤ B` at which all conjugates have two values.
  have moves_off : τ.AtSplitPlaces (s + 2 * 10 ^ 9 + 10 + 20) fun w ↦ Moves w ∧ ¬ w.l ∣ N₀ :=
    (moves.mono (by omega) fun _ ↦ id).and_not_dvd pos N₀_le
  refine moves_off.mono (by omega) fun w ⟨moves, off⟩ le values ↦ ?_
  -- Then the conjugates of the mark lie in `𝒪 w`.
  have subset : S.galoisOrbit k w.l ⊆ 𝒪 w := by
    rintro _ ⟨u, hu, rfl⟩
    -- The conjugate `m'` by `g = u * L.w` has one block `A χ` in each row `χ`, and `A 1 = g A g⁻¹`.
    let g := u * L.w
    let m' := toConjAct (localPart w.l (X.extendHom _ g.1)) • S.matrix.map ((↑) : ℚ → ℚ_[w.l])
    let A (χ : ℂ ≃+* ℂ) := toConjAct (w.v.actionAt g) • S.A.map χ
    have blocks (χ) : X.HasBlock w.v.ofPadic χ (S.ς.trans χ) m' (A χ) := S.hasBlock.ratCast.conj g
    have row : X.eval * m'.map w.v.ofPadic = A 1 * X.eval S.ς := blocks 1
    -- So `A 1` is also the one block in the column `ς`.
    have column : m'.map w.v.ofPadic * X.incl S.ς = X.incl * A 1 :=
      X.mul_incl_of_blocks S.apply_mem blocks
    exact ⟨A 1, row, column, values u hu⟩
  -- So they are moved, and `l` divides `N₀`, which is absurd.
  exact off (dvd w.l le (moves.anti le_rfl subset (τ.dim_mono (by omega))))

/-- **A slice isogeny fixes a simple ideal, or two values fail.** Let `τ s` bound the point, the
field, the lift and the mark (`IsSmall`). The mark maps the copy `ς = S.ς` of `𝔤_ℂ` to the first one
by `A = S.A`. Let `M ⊇ [mt, mt]` be an envelope (`IsEnvelope`: a semisimple algebra in whose adjoint
group `[mt, mt]` has a trivial centraliser, among other things), `𝔢` a simple ideal of `M_ℂ` that
`ς⁻¹`, acting on coordinates, maps into itself, and `β` a slice isogeny for the primes up to `B`.
Let `c` be of size `τ s` in degree and logarithmic height (`smallPolyRoots`). Then at least one of
the following is true.
* The map `β` fixes each vector of `𝔢`, placed in the first copy of `𝔤_ℂ`.
* There are at most `τ.dim t` numbers of size `τ t`, `t = s + 3 * 10 ^ 9`, such that at each place
  over a prime `l ≤ B` at which `ℤ_l` contains them (`AtSplitPlaces`), the conjugate of `A` by
  `L.w`, which compares level structures at the lift and at `y`, does not have the two values `1`
  and `c` on the `[mt, mt]_ℂ`-module `𝔢` (`HasTwoValues`: `c ≠ 1`, a nonzero fixed vector in each
  nonzero submodule, and an eigenvector for `c` of the Killing adjoint). -/
theorem map_le_ker_or_not_hasTwoValues {𝔢 : Submodule ℂ _} (tight : D.IsEnvelope y M)
    (ideal : D.IsSimpleIdeal M.complexSpan 𝔢) (fixes : ∀ z ∈ 𝔢, S.ς.symm ∘ z ∈ 𝔢) :
    𝔢.map X.incl.mulVecLin ≤ (β.1 - 1).mulVecLin.ker.complexSpan ∨
      τ.AtSplitPlaces (s + 3 * 10 ^ 9) fun w ↦ w.l ≤ B →
        ¬ D.HasTwoValues 𝔲 𝔢 c (toConjAct (w.v.actionAt L.w) • S.A) := by
  -- The block `b` of `β` commutes with that of the projection onto `M ⊗ F`, so preserves `M_ℂ`.
  have 𝔲_le : 𝔲 ≤ M.complexSpan := tight.complexSpan_le
  have hM := tight.isSemisimpleSubalgebra_complexSpan
  obtain ⟨b, aut, first : X.HasBlock (Rat.castHom ℂ) 1 1 β.1 b.1, on_first, x,
      log : ∀ A, Commute A b.1 ↔ Commute A (D.ad ℂ x)⟩ :=
    X.exists_hasBlock_of_congr_one link.aut link.congr
  have proj : X.HasBlock (Rat.castHom ℂ) 1 1 (tensorOne finProdFinEquiv (D.proj M))
      (D.proj M.complexSpan) :=
    X.hasBlock_extend_proj M
  have keeps : Commute b.1 (D.proj M.complexSpan) := by
    rw [commute_iff_eq, ← (first.mul proj).eq, link.commute.eq, (proj.mul first).eq]
  have moved_le : (𝔲).map (b.1 - 1).mulVecLin ≤ M.complexSpan := map_le_iff_le_comap.2 fun a ha ↦ by
    simpa using sub_mem (hM.nondegenerate.mulVec_mem_of_commute keeps (𝔲_le ha)) (𝔲_le ha)
  -- So `M_ℂ` contains the first component `W ⊇ (b - 1) 𝔲` of `𝔊`, which is semisimple.
  let W := X.firstComponent 𝔊
  have W_eq : W = (D.mumfordTateAlgebra y).complexSpan.adLieSpan ((𝔲).map (b.1 - 1).mulVecLin) :=
    X.firstComponent_displacementAlgebra y first
  have W_le : W ≤ M.complexSpan :=
    W_eq.trans_le (adLieSpan_le hM.ad_mem
      tight.isNormalisedSubalgebra.mumfordTateAlgebra_normalizes_complexSpan moved_le)
  have hW : D.IsSemisimpleSubalgebra W := (link.isSemisimpleSubalgebra h).map (X.isHom_evalAt _)
  -- The ideal `𝔢` commutes with `W` (then `b` fixes it) or with the centraliser of `W` in `M_ℂ`.
  have moved : (𝔲).map (b.1 - 1).mulVecLin ≤ W := le_adLieSpan.trans W_eq.ge
  obtain central | acts : W ≤ 𝔢.centralizer ∨ M.complexSpan ⊓ W.centralizer ≤ 𝔢.centralizer :=
    tight.le_centralizer_or ideal hW W_le (by simp only [W_eq, le_normalizer_adLieSpan])
  · have fixed : ∀ z ∈ 𝔢, b.1 *ᵥ z = z :=
      tight.mulVec_eq_of_sub_mem ideal aut log keeps (moved.trans central)
    exact .inl (on_first fixed)
  -- In the second case `𝔲` acts on `𝔢` through the displacement algebra.
  have alike : ∀ a ∈ 𝔲, ∃ ξ ∈ (𝔊).complexSpan,
      a - X.eval *ᵥ ξ ∈ 𝔢.centralizer ∧ a - X.eval S.ς *ᵥ ξ ∈ 𝔢.centralizer :=
    X.exists_sub_mem_centralizer
      (isNormalisedSubalgebra_displacementAlgebra (X.mapsTo_diagonal tight.mem) β)
      fixes ((inf_le_inf_right _ (sup_le 𝔲_le W_le)).trans acts)
  -- Modules have complements, by the unitary trick.
  have compl (I) (_ : I ≤ 𝔢) (stable : 𝔲 ≤ I.normalizer) : ∃ I', IsCompl I I' ∧ 𝔲 ≤ I'.normalizer :=
    (isNormalisedSubalgebra_derivedMumfordTateAlgebra tight.mem).exists_isCompl stable
  -- The projections onto `𝔲` and `𝔢` are crude.
  have hU : D.IsSemisimpleSubalgebra 𝔲 :=
    isSemisimpleSubalgebra_complexSpan_derivedMumfordTateAlgebra tight.mem
  have R_mem (i j) : D.proj 𝔲 i j ∈ smallPolyRoots (τ (s + 200)) ∅ :=
    h.proj_mem_smallPolyRoots
      (isNormalisedSubalgebra_derivedMumfordTateAlgebra tight.mem) hU h.den_le
      ⟨le_rfl, hU.ad_mem⟩ i j
  have M_le : D.den M ≤ 2 ^ τ s :=
    τ.le_two_pow_of_le ((Nat.le_of_dvd S.q_pos S.den_dvd).trans h.q_le)
  have P_mem (i j) : D.proj 𝔢 i j ∈ smallPolyRoots (τ (s + 200)) ∅ :=
    h.proj_mem_smallPolyRoots tight.isNormalisedSubalgebra hM M_le ideal.toIsIdeal i j
  -- So at split places two values fail for some Galois conjugate of `A' = (L.w) A (L.w)⁻¹`.
  have rare : τ.AtSplitPlaces (s + 3 * 10 ^ 9) fun w ↦ w.l ≤ B → ¬ ∀ u ∈ T.galoisImage k y,
      D.HasTwoValues 𝔲 𝔢 c (toConjAct (w.v.actionAt (u * L.w)) • S.A) :=
    link.atSplitPlaces_not_hasTwoValues h c_mem (R := D.proj 𝔲) (P := D.proj 𝔢)
      (m_le := by small [h.isBoundedQuasiSplit.isSmallWithSpecialBasePoint.sizeLE.dim_le])
      (R_mem := by small) (P_mem := by small) hU.nondegenerate.range_orthogonalProj
      ideal.nondegenerate.range_orthogonalProj ideal.nondegenerate (𝔲_le.trans ideal.normalizes)
      compl alike
  -- But two values for `A'` pass to its conjugates.
  refine .inr (rare.mono le_rfl fun w fails le values ↦ fails le fun u hu ↦ ?_)
  simpa only [map_mul, mul_smul] using tight.hasTwoValues_conj ideal values hu

end CongruenceTower.ToralLift.ToralMark.IsSliceIsogeny

end HermitianDatum

