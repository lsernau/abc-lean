import Lib.Hermitian.Model.GaloisLie
import New.Shimura.GaloisOrbit.Descent

/-!
# Functoriality of algebraic points and of the Galois Lie algebra

This file transports algebraic points of Shimura varieties, and the Lie algebra of their `l`-adic
Galois image, along homomorphisms of Lie algebras; the result is known. Let `D`, `D'` be data with
Lie algebras `𝔤`, `𝔤'` and towers `T`, `T'`, and let `y` be a point of the domain of `D` that is
defined over a number field, with the Galois Lie algebra `g_l(y)` (see the glossary).

Main result (`IsDefinedOver.exists_galoisLieAlgebra_eq_map`): let `V` be a rational subalgebra
normalised by `y`, and `α : 𝔤 → 𝔤'` a rational linear map that is a homomorphism on the normaliser
of `V`. If `α y` lies in the domain of `D'` and `α V` has zero centraliser, then `α y` is algebraic
and `g_l(α y) = α g_l(y)` for all `l`. Both parts come from the graph of `α` over the normaliser of
`V`: it has a single point over `y`, and it is a normaliser, so contains the Galois Lie algebra of
`(y, α y)`. The case `α = 1` compares two towers over one datum
(`IsDefinedOver.exists_of_congruenceTower`). Read by `Tate`, `AdjointCover`, `Frobenius` and
`AlgebraicPoint.Continuity`.

## Glossary

* *datum* (`HermitianDatum`): a semisimple Lie algebra `𝔤` on `ℤⁿ` with a hermitian symmetric
  domain in `𝔤_ℝ`; it plays the part of an adjoint Shimura datum with a lattice.
* *tower* (`CongruenceTower`): a model of an arithmetic quotient of the domain, with the action of
  `Aut(ℂ/ℚ(ζ))` on its points and their level structures.
* *marking*: the automorphism of `𝔤 ⊗ ℤ̂` by which an automorphism of `ℂ` moves level structures.
* *place* over `l` (`PadicPlace`): a field isomorphism `ℂ ≃ ℂ_l`; it embeds `ℚ_l` in `ℂ`.
* *Galois Lie algebra* `g_l` (`galoisLieAlgebra`): the span in `𝔤 ⊗ ℚ_l` of the logarithms of the
  markings from `y` to `y`. Its complex span at a place is `galoisLieAlgebraAt`.
* `s_l` (`derivedGaloisLieAlgebra`): the derived algebra `[g_l, g_l]` in `𝔤_ℂ`.
* *Mumford–Tate algebra* `mt` (`mumfordTateAlgebra`): the least rational subalgebra whose real span
  contains `y`. Put `U = [mt, mt]` (`derivedMumfordTateAlgebra`).
* *adjoint cover* (`AdjointCover`): an algebraic point on a quasi-split datum whose Mumford–Tate
  algebra has zero centraliser, with a homomorphism onto `U_ℂ` that maps its `g_l` onto `s_l`.
* *regular element* (`IsRegularIn`): a semisimple element of `g_l` whose minimal polynomial has the
  largest degree.
* *regular Frobenius* (`IsRegularFrobenius`): a Frobenius element at a prime `p` of reduction whose
  logarithm is regular at all `l ≠ p` and lies in the image of one rational torus.
* *Hodge ideal* (`hodgeIdeal`): a conjugate under `Aut ℂ` of the noncompact part of `U_ℝ` in `U_ℂ`.
* *hull* (`IsHull`): a rational semisimple `E ⊇ U` that has the centraliser of `U` and normalises
  the centraliser of each Hodge ideal.
* *envelope* (`IsEnvelope`): a hull `E` such that no inner automorphism of `E_ℂ` but `1` fixes `U`.
* *grading*: an element `h` with `ad h` diagonalisable with integer eigenvalues, its *degrees*. It
  is *short* if these are among `-1, 0, 1`, as for a Hodge cocharacter.
* *short generator* (`IsShortGenerator`): an element that generates a subalgebra as an ideal and
  acts on it as a short grading of `𝔤`.
* *short action* (`IsShortAction`): an action of a Weyl group by automorphisms in which the pairs of
  roots of degree one satisfy two conditions that hold on the coweights.
* *nonzero degree ideal* (`nonzeroDegreeIdeal`) of `a`: the ideal that the integer degrees `≠ 0` of
  `a` generate in the subalgebra of all its integer degrees.

Reference: Ullmo, Yafaev, Mumford-Tate and generalised Shafarevich conjectures, 2013, Cor 2.9.
-/

open Matrix Submodule

namespace HermitianDatum.CongruenceTower

variable {n n' : ℕ} {D : HermitianDatum n} {D' : HermitianDatum n'} {T : D.CongruenceTower}
    {T' : D'.CongruenceTower}
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ} {y' : Fin n' → ℝ} {V : Submodule ℚ (Fin n → ℚ)}
  {α : Matrix (Fin n') (Fin n) ℚ}

variable (T') in
/-- **Functoriality.** Let the point `y`, defined over the number field `k`, normalise the rational
subalgebra `V`, and let `α` be a homomorphism on the normaliser of `V` such that `α V` has zero
centraliser in `𝔤'`. If `α y` lies in the domain of `D'`, then it is defined over a finite extension
of `k`, and at every prime `α` maps the Galois Lie algebra of `y` onto that of `α y`. For a
homomorphism `𝔤 → 𝔤'` whose image has zero centraliser take `V = 𝔤`. -/
theorem IsDefinedOver.exists_galoisLieAlgebra_eq_map (hy : T.IsDefinedOver k y)
    (stable : D.IsNormalisedSubalgebra V y)
    (hom : ∀ a ∈ V.normalizer, ∀ b ∈ V.normalizer, α *ᵥ ⁅a, b⁆ = ⁅α *ᵥ a, α *ᵥ b⁆)
    (mem : α.map (↑) *ᵥ y ∈ D'.domain) (free : (V.map α.mulVecLin).centralizer = ⊥) :
    ∃ k' ≥ k, T'.IsDefinedOver k' (α.map (↑) *ᵥ y) ∧ ∀ (l : ℕ) [Fact l.Prime],
      T'.galoisLieAlgebra l (α.map (↑) *ᵥ y) =
        (T.galoisLieAlgebra l y).map (α.map (↑)).mulVecLin := by
  set y' := α.map (↑) *ᵥ y
  -- The graph of `α` over `N(V)` is the normaliser of the graph over `V`, and passes through
  -- `(y, y')`.
  have normalizer : (graphOn V α).normalizer = graphOn V.normalizer α :=
    normalizer_graphOn (fun a ha b hb ↦ hom a ha b (stable.le_normalizer hb)) free
  have pair : Fin.append y y' ∈ (graphOn V α).normalizer.realSpan :=
    normalizer ▸ append_mem_realSpan_graphOn.2 ⟨stable.mem_realSpan_normalizer, rfl⟩
  have graph : (D.prod D').IsNormalisedSubalgebra (graphOn V α) (Fin.append y y') :=
    ⟨append_mem_domain_prod.2 ⟨hy.mem, mem⟩, (map_mono stable.le_normalizer).trans normalizer.ge,
      (D.prod D').transporter_piBaseChange.ge pair⟩
  -- It has a single point over `y`, so that point is algebraic as `y` is.
  obtain ⟨k', le, hy' : T'.IsDefinedOver k' y'⟩ := hy.exists_of_isIsolatedInFiber T'
    (graph.isIsolatedInFiber (by simp [normalizer, append_mem_graphOn]))
  refine ⟨k', le, hy', fun l _ ↦ ?_⟩
  -- Its span contains the Galois Lie algebra of `(y, y')`.
  have galois : (T.prod T').galoisLieAlgebra l (Fin.append y y') ≤
      (graphOn V.normalizer α).piBaseChange ℚ_[l] :=
        normalizer ▸ galoisLieAlgebra_le_normalizer graph
  -- If `u`, `u'` are the markings of one automorphism, this algebra contains `(log u, log u')`, the
  -- logarithm of the block sum of `u` and `u'`.
  have same {φ u u'} (marking : T.Marking φ y y u) (marking' : T'.Marking φ y' y' u') :
      α.map (↑) *ᵥ T.log l u = T'.log l u' := by
    have blocks : HasPadicLog l ((T.padic l u).1, (T'.padic l u').1)
        (D.ad ℚ_[l] (T.log l u), D'.ad ℚ_[l] (T'.log l u')) :=
      (hasPadicLog u).prodMk_nhds (hasPadicLog u')
    have log : HasPadicLog l ((T.prod T').padic l (T.prodMarking T' (u, u'))).1
        ((D.prod D').ad ℚ_[l] (Fin.append (T.log l u) (T'.log l u'))) := by
      rw [LieLattice.ad_prod]
      convert blocks.map (f := (directSum finSumFinEquiv).toRingHom)
        (directSum (R := ℚ_[l]) _).toLinearMap.continuous_of_finiteDimensional using 1
      exact map_directSum (map_zero _)
    exact (append_mem_graphOn.1 <| piBaseChange_graphOn.le <| galois <| Submodule.subset_span
      ⟨_, ⟨_, (marking_prod marking marking').mem_galoisImage, rfl⟩, log⟩).2.symm
  -- Both algebras are spanned by the logarithms of the markings of the automorphisms over `k'`.
  have := hy'.finiteDimensional
  replace hy : T.IsDefinedOver k' y := hy.mono le
  rw [hy.galoisLieAlgebra_eq_span, hy'.galoisLieAlgebra_eq_span,
    Submodule.map_span, ← Set.range_comp]
  congr 2 with φ : 1
  exact (same (hy.marking_markingHom φ) (hy'.marking_markingHom φ)).symm

/-- A point that is defined over a number field `k` in one tower over `D` is defined over a finite
extension of `k` in each other one, and has the same Galois Lie algebras there. -/
theorem IsDefinedOver.exists_of_congruenceTower (hy : T.IsDefinedOver k y)
    (T' : D.CongruenceTower) :
    ∃ k' ≥ k, T'.IsDefinedOver k' y ∧
      ∀ (l : ℕ) [Fact l.Prime], T'.galoisLieAlgebra l y = T.galoisLieAlgebra l y := by
  have centerless := (D.isKilling.isSemisimpleSubalgebra_top (K := ℚ)).disjoint_centralizer
  simpa using hy.exists_galoisLieAlgebra_eq_map T' (α := 1)
    (isNormalisedSubalgebra_top hy.mem) (by simp)
    (by simpa using hy.mem) (by simpa using centerless)

/-- If `α` maps the Galois Lie algebra of `y` onto that of `y'` over `ℚ_l`, it does so for their
complex spans at each place `ℂ ≃ ℂ_l`. -/
theorem galoisLieAlgebraAt_eq_map {l : ℕ} [Fact l.Prime]
    (eq : T'.galoisLieAlgebra l y' = (T.galoisLieAlgebra l y).map (α.map (↑)).mulVecLin)
    (v : PadicPlace l) :
    T'.galoisLieAlgebraAt v y' = (T.galoisLieAlgebraAt v y).map (α.map (↑)).mulVecLin := by
  let := v.ofPadic.toAlgebra
  simpa [Submodule.piBaseChange_map, Function.comp_def] using! congrArg
    (Submodule.piBaseChange ℂ) eq

end HermitianDatum.CongruenceTower
