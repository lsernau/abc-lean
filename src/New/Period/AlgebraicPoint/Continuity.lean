import New.Period.TransfersVanishing
import New.Period.IntegralModel.Norm
import New.Period.AlgebraicPoint.SplittingExtension
import New.Period.GaloisImage.Functoriality

/-!
# Continuity of the Galois representation and fields of Hecke translates

This file proves two known facts that the study of the Galois image (`GaloisImage`) and the period
bound use: the Galois representation at a point is continuous, and a Hecke translate is defined over
the field of the point if the Galois image allows it. Here `T` is a canonical tower of models of the
congruence quotients of a hermitian domain, of level `T.M`; *canonical* (`IsCanonical`) means that
its Galois action comes from the ring of modular forms of all levels, and asks for no reciprocity
law at CM points. Continuity assumes `T.IsSmall σ s`: the Lie algebra `𝔤` is
quasi-split at every prime, and the constants of `T` are bounded in a growth scale. Let `y` be
defined over the number field `k`. An element of `Aut(ℂ / k)` acts on the level structures at `y` by
its *marking* (`markingHom`), an integral automorphism of `𝔤 ⊗ 𝔸_f` that is `1` modulo `T.M`. Such
automorphisms form `T.K`, and the markings form the *Galois image*.

Main results: over a finite extension the marking is `1` modulo any `N`, because `y` is algebraic in
the towers of deeper level (`exists_galoisImage_le`), so it is continuous (`continuous_markingHom`);
and `g⁻¹ y` is defined over `k` if `g⁻¹` conjugates the Galois image into the level `T.M`
(`IsDefinedOver.ratAct`), as Galois acts on values of forms through the Galois group of the tower
(`deckGroup`).
-/

open Matrix Module IntermediateField
open scoped Matrix.Norms.Elementwise

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ}

namespace CongruenceTower

variable {T : D.CongruenceTower} {σ : GrowthScale} {s : ℕ} {k : IntermediateField ℚ ℂ}

/-- The `l`-component of an element of `T.K` and its inverse have entries in `ℤ_l`. -/
theorem isBoundedWithInverse_padic (l : ℕ) [Fact l.Prime] (u : T.K) :
    (padicAbs l).IsBoundedWithInverse 1 (T.padic l u) :=
  (FiniteAdele.mem_congruenceSubgroup_iff_localPart.1 u.2.2 l).1

/-- The same for the complex matrix that a place `v` over `l` makes of this component. -/
theorem isBoundedWithInverse_actionAt {l : ℕ} [Fact l.Prime] (v : PadicPlace l) (u : T.K) :
    v.abs.IsBoundedWithInverse 1 (v.actionAt u) :=
  v.isBoundedWithInverse_map_ofPadic.2 (isBoundedWithInverse_padic l u)

/-! ### Continuity -/

namespace IsSmall

variable (hT : T.IsSmall σ s) (hy : T.IsDefinedOver k y)
include hT hy

/-- Over some number field `k' ⊇ k` the Galois image at `y` is `1` modulo `N` (`T.K.level N`). -/
theorem exists_galoisImage_le {N : ℕ} (pos : 0 < N) :
    ∃ k' ≥ k, FiniteDimensional ℚ k' ∧ T.galoisImage k' y ≤ T.K.level N := by
  -- Take a field of definition of `y` in a tower `T'` whose level is a multiple of `N`.
  obtain ⟨-, T', -, -, dvd : N ∣ T'.M, -⟩ := hT.exists_dvd_level pos
  obtain ⟨k', le, hy' : T'.IsDefinedOver k' y, -⟩ := hy.exists_of_congruenceTower T'
  refine ⟨k', le, hy'.finiteDimensional, fun u hu ↦ ?_⟩
  obtain ⟨φ, fixes, marking : T.Marking φ y y u⟩ := hu hy.mem
  obtain ⟨u', marking' : T'.Marking φ y y u'⟩ := hy'.exists_marking fixes
  -- The markings in the two towers are equal, as the identity morphism intertwines them.
  have same : u.1 = u'.1 := Units.ext <| by
    simpa using marking'.mul_map_eq (one_mem D.rationalGroup).toIsMorphism (by simp) marking
  exact FiniteAdele.congruenceSubgroup_anti dvd (Set.mem_of_eq_of_mem same u'.2.2)

/-- **Continuity.** For a small tower (`IsSmall`), the adelic Galois representation at `y` is
continuous for the Krull topology. -/
theorem continuous_markingHom : Continuous fun φ ↦ (hy.markingHom φ).1 := by
  refine continuous_of_tendsto_nhds_one ((Subgroup.subtype _).comp hy.markingHom) <|
    (FiniteAdele.hasBasis_nhds_one_congruenceSubgroup _).tendsto_right_iff.2 fun N pos ↦ ?_
  -- The markings over a finite extension `k'` are `1` modulo `N`, and `Aut(ℂ / k')` is open.
  obtain ⟨k', le, _ : FiniteDimensional ℚ (extendScalars le), deep⟩ :=
    hT.exists_galoisImage_le hy pos
  have : FiniteDimensional k (extendScalars le) := .right ℚ k _
  filter_upwards [(extendScalars le).fixingSubgroup_isOpen.mem_nhds (one_mem _)] with φ fixes
  exact deep fun _ ↦ ⟨φ, fixes, hy.marking_markingHom φ⟩

end IsSmall

/-! ### Hecke translates -/

/-- **Fields of Hecke translates.** Let the tower `T` be canonical. Let `g` be a rational
automorphism of the domain. If `g⁻¹ u g` lies in the congruence subgroup of level `T.M` for all `u`
in the Galois image at `y` over `k`, then `g⁻¹ y` is defined over `k`. This is the analogue of the
fact that the quotient of an abelian variety by a Galois-stable finite subgroup is defined over the
same field. It is used in `GaloisImage.Tate`. -/
theorem IsDefinedOver.ratAct [T.IsCanonical] (hy : T.IsDefinedOver k y) {g : D.rationalGroup}
    (level : ∀ u ∈ T.galoisImage k y,
      g.1.toAdelic⁻¹ * u.1 * g.1.toAdelic ∈ FiniteAdele.congruenceSubgroup _ T.M) :
    T.IsDefinedOver k (g.1⁻¹ • y) := by
  -- It is enough that all `φ ∈ Aut(ℂ/k)` fix the image of `g⁻¹ y`. Each has a marking `v` at `y`.
  refine { hy with
    mem := g⁻¹.2.mapsTo hy.mem
    hasRatiosIn := .of_forall_ringEquiv fun φ fixes ↦ ?_ }
  obtain ⟨v, fixing⟩ := hy.exists_marking fixes
  -- If `κ` marks `φ` at `y`, then `ψ⁻¹ κ ψ` marks it at the translate and is a deck transformation.
  -- The adelic matrix of `ψ` is `g` by definition.
  let ψ := Symmetry.hecke T g
  obtain ⟨κ, -, -, adele_eq, marks : (Point.ofCone (⟨y, hy.mem⟩, 1)).IsMarking φ κ⟩ :=
    fixing.exists_isMultiple
  have deck : (ψ⁻¹ * κ * ψ).adelicMatrix ∈ FiniteAdele.congruenceSubgroup _ T.M := by
    simpa only [map_mul, map_inv, adele_eq] using! level v fun _ ↦ ⟨φ, fixes, fixing⟩
  have moved :
      (Point.ofCone (coneAct T.weight g⁻¹ (⟨y, hy.mem⟩, 1))).IsMarking φ (ψ⁻¹ * κ * ψ) := by
    simpa only [ψ, Point.translate_hecke] using marks.translate ψ
  obtain ⟨u, marking : T.Marking φ (g.1⁻¹ • y) (g.1⁻¹ • y) u, -⟩ := moved.exists_marking deck
  exact (T.proportional_of_marking marking).symm

end CongruenceTower

end HermitianDatum

