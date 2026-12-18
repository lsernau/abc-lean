import Lib.CommAlg.IntegralExtension.Conjugate
import Lib.LinearAlgebra.Subspace.EchelonBasis
import Lib.LinearAlgebra.Congruence.Minkowski
import Lib.Field.Adjoin
import Lib.Elimination.Root.Sign
import Lib.Valuation.Inertia.Lift
import Lib.Automorphic.Tower.Symmetry

/-!
# Galois theory of a canonical tower

This file shows that the deck group of a canonical tower is a profinite Galois group.

Let `T` be a canonical tower (`CongruenceTower.IsCanonical`) of level `M` over a hermitian symmetric
domain with group `G`. Its ring of forms `R` holds `ℚ̄` and the cusp forms over `ℚ̄` of all levels,
among them the coordinates `θ_i` of the lowest model, which is defined over `ℚ(ζ)`. A *symmetry*
(`Symmetry`) is an automorphism of `R` together with an adelic matrix that records its effect on
level structures. Those with matrix `≡ 1 mod M` form the *deck group*; they fix `ζ` and the `θ_i`.

Two points of a chart, in an integral domain, that agree on `ζ` and the `θ_i` differ by a deck
transformation (`exists_mem_deckGroup_eq_comp`): correct them first on `ℚ̄`, then by an element of
the closure in `G(𝔸_f)` of the rational automorphisms that preserve the domain. Orbits on `R` are
finite, so the deck group is compact (`isCompact_deckGroup`). Hence homomorphisms to a domain that
agree on the invariants of a closed subgroup `H` differ by an element of `H`
(`RingHom.exists_mem_eq_comp_smul`). `Lib.Automorphic.Tower.Point` and the integral models of
`New.Period.IntegralModel` use these results.

Reference: Milne, Canonical models of (mixed) Shimura varieties and automorphic vector bundles,
1990, II §6 (extension of the Galois group by the completion of G^ad(Q)+), II 10.2; profinite Galois
theory.
-/

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [h : T.IsCanonical] {N : ℕ}

/-! ### The deck group as a Galois group -/

/-- If `σ ∈ Aut ℚ̄` fixes `ζ`, some deck transformation acts on the constants `ℚ̄` as `σ`. -/
theorem exists_mem_deckGroup_smul_const_eq {σ : algebraicClosure ℚ ℂ ≃+* algebraicClosure ℚ ℂ}
    (fixes : σ T.zeta = T.zeta) : ∃ κ ∈ T.deckGroup, ∀ a, κ • a = σ a := by
  -- Extend `σ` to an automorphism `τ` of `ℂ`, and take a marking of `τ` at the base point.
  obtain ⟨τ, hτ⟩ : ∃ τ : ℂ ≃+* ℂ, ∀ a : algebraicClosure ℚ ℂ, τ a = σ a :=
    Complex.exists_ringEquiv_apply_eq (algebraMap _ ℂ) ((algebraMap _ ℂ).comp σ.toRingHom)
  obtain ⟨_, _, marking⟩ := T.exists_marking τ (by rw [hτ T.zeta, fixes]) D.base D.base_mem_domain
  obtain ⟨_, _, p, hp, -⟩ := h.marking_iff.1 marking
  exact ⟨p, hp.level, fun a ↦ Subtype.ext ((hp.isScalarMultiple.smul_const_eq a).trans (hτ a))⟩

section Domain

variable {R : Type} [CommRing R] [IsDomain R] {f g : T.formRing →+* R}
  (zeta : g T.zetaForm = f T.zetaForm)
include zeta

/-- Let two homomorphisms `f` and `g` from the ring of forms to an integral domain agree on the
generator `ζ` of the field of definition. Then `f ∘ κ` and `g` agree on all constants `ℚ̄`, for some
`κ` in the deck group. -/
theorem exists_mem_deckGroup_algebraMap_eq : ∃ κ ∈ T.deckGroup,
    ∀ a : algebraicClosure ℚ ℂ, f (κ • algebraMap _ _ a) = g (algebraMap _ _ a) := by
  -- On the constants `f` and `g` differ by an automorphism `σ` of `ℚ̄`. This fixes `ζ`, so it is
  -- induced by a deck transformation.
  obtain ⟨σ, hσ⟩ := exists_apply_algebraMap_eq f g
  have fixed : σ T.zeta = T.zeta := (f.comp (algebraMap _ _)).injective ((hσ _).trans zeta)
  obtain ⟨κ, hκ, acts : ∀ a, κ • a = σ a⟩ := exists_mem_deckGroup_smul_const_eq (σ := σ) fixed
  exact ⟨κ, hκ, fun a ↦ by rw [κ.smul_algebraMap, acts, hσ]⟩

/-- **The deck group is transitive on extensions.** If `f` and `g` are homomorphisms to an integral
domain that lie in a chart and agree on `ζ` and the coordinates, then `g = f ∘ κ` for some
deck transformation `κ`. -/
theorem exists_mem_deckGroup_eq_comp (interior : ∃ J : T.WronskianChart, f (T.coord (J 0)) ≠ 0)
    (coords : ∀ i, g (T.coord i) = f (T.coord i)) : ∃ κ ∈ T.deckGroup, ∀ F, g F = f (κ • F) := by
  -- Some `f ∘ κ` agrees with `g` on the constants too, so they differ by an adelic Hecke map.
  obtain ⟨κ, hκ, constants⟩ := exists_mem_deckGroup_algebraMap_eq zeta
  obtain ⟨x, hx, eq⟩ : ∃ x ∈ D.adelicClosure.level T.M, ∀ F, g F = f (κ • x • F) :=
    exists_mem_congruenceSubgroup_eq_apply_smul T.baseModel (χ := f.compSMul κ)
      (by simpa [smul_coord_of_mem_deckGroup hκ] using interior) (constants · |>.symm)
      (by simp [smul_coord_of_mem_deckGroup hκ, coords])
  exact ⟨κ * .adelicHecke x, mul_mem hκ hx, eq⟩

end Domain

/-- Every form has a finite orbit under the deck group. -/
theorem finite_orbit_deckGroup (F : T.formRing) : (MulAction.orbit T.deckGroup F).Finite := by
  -- It is algebraic over `ℤ[θ]`, so over the ring `K` of invariants.
  let K := FixedPoints.subalgebra ℤ T.formRing T.deckGroup
  have le : Algebra.adjoin ℤ (Set.range T.coord) ≤ K :=
    Algebra.adjoin_le (Set.range_subset_iff.2 fun i κ ↦ smul_coord_of_mem_deckGroup κ.2 i)
  have algebraic : IsAlgebraic K F :=
    (Algebra.IsAlgebraic.isAlgebraic F).tower_top_of_subalgebra_le le
  exact algebraic.finite_orbit _

/-! ### The deck group is compact -/

/-- The topology generated by the sets `{ψ | ψ F = G}` for forms `F` and `G`: the coarsest one in
which each `ψ ↦ ψ F` is locally constant. On the deck group it is the Krull topology. -/
instance : TopologicalSpace T.Symmetry :=
  .generateFrom {s | ∃ F G : T.formRing, s = {ψ | ψ • F = G}}

/-- The translate `ψ F` of a form is a locally constant function of the symmetry `ψ`. -/
theorem isLocallyConstant_smul (F : T.formRing) : IsLocallyConstant fun ψ : T.Symmetry ↦ ψ • F :=
  IsLocallyConstant.iff_isOpen_fiber.2 fun G ↦ .basic _ ⟨F, G, rfl⟩

open FiniteAdele in
/-- What the symmetries of level `L` fix has finitely many translates of a given denominator, since
they depend only on cosets. -/
theorem finite_range_smul {X : Type} [MulAction T.Symmetry X] {x : X} {L} (pos : 0 < N) (hL : 0 < L)
    (fixed : ∀ κ ∈ T.congruenceGroup L, κ • x = x) :
    (Set.range fun ψ : {ψ : T.Symmetry // HasDenominator N ψ.adelicMatrix} ↦ ψ.1 • x).Finite :=
  have := Nonempty.intro x
  Set.finite_of_encard_le_coe <| encard_range_le_of_hasDenominator pos hL (·.2) fun ψ ψ' level ↦
    eq_inv_smul_iff.1 ((fixed (ψ.1⁻¹ * ψ'.1) level).symm.trans (mul_smul ..))

open FiniteAdele in
/-- The matrix of a symmetry depends continuously on it: modulo `L` it is determined by the action
on finitely many translates of the coordinates. -/
theorem continuous_adelicMatrix : Continuous fun ψ : T.Symmetry ↦ ψ.adelicMatrix := by
  -- The congruence subgroups are a basis of neighbourhoods of `1`.
  suffices ∀ (ψ : T.Symmetry) L, 0 < L → ∀ᶠ κ in nhds ψ, ψ⁻¹ * κ ∈ T.congruenceGroup L from
    continuous_iff_continuousAt.2 fun ψ ↦
      ((hasBasis_nhds_one_congruenceSubgroup _).nhds_of_one' _).tendsto_right_iff.2 <| by
        simpa [Set.mem_smul_set_iff_inv_smul_mem] using! this ψ
  intro ψ L pos
  -- Let `N` detect `L`. The coordinates have finitely many translates of denominator `N`, so all
  -- `κ` near `ψ` agree with `ψ` on them.
  obtain ⟨N, detects⟩ := h.exists_detectsLevel L pos
  have near (θ : _ → T.formRing) : ∀ᶠ κ in nhds ψ, ∀ i : T.baseModel.κ, κ • θ i = ψ • θ i :=
    Filter.eventually_all.2 fun i ↦ (isLocallyConstant_smul (θ i)).eventually_eq ψ
  have finite : (Set.range fun a : {a : T.Symmetry // HasDenominator N a.adelicMatrix} ↦
      a.1 • T.coord).Finite :=
    finite_range_smul detects.1 T.M.pos fun _ ↦ funext ∘ smul_coord_of_mem_deckGroup
  filter_upwards [finite.eventually_all.2 fun θ _ ↦ near θ] with κ agree
  -- Then `ψ⁻¹ κ` fixes these translates, so it has level `L`.
  have fixes (a : D.adelicClosure) (den : HasDenominator N a.1) (i) :
      (ψ⁻¹ * κ) • a • T.coord i = a • T.coord i :=
    inv_smul_eq_iff.2 (agree _ ⟨⟨.adelicHecke a, den⟩, rfl⟩ i)
  exact (ψ⁻¹ * κ).mem_congruenceSubgroup_of_detectsLevel detects fixes

/-- The `l`-adic component of the matrix of a symmetry depends continuously on the symmetry. -/
theorem continuous_component (l : ℕ) [Fact l.Prime] :
    Continuous fun ψ : T.Symmetry ↦ (ψ.component l).1 :=
  FiniteAdele.continuous_localPart.comp continuous_adelicMatrix

/-- **The deck group is compact.** -/
theorem isCompact_deckGroup : IsCompact (T.deckGroup : Set T.Symmetry) := by
  -- Along an ultrafilter `U` on the deck group each `κ F` has a limit `f F`, as the orbit is
  -- finite.
  refine isCompact_iff_ultrafilter_le_nhds'.2 fun U (deck : ∀ᶠ κ in U, κ ∈ T.deckGroup) ↦ ?_
  obtain ⟨f, limit⟩ := exists_ringHom_eventually_smul_eq (l := (U : Filter T.Symmetry))
    fun F : T.formRing ↦ ((U.eventually_exists_mem_iff (finite_orbit_deckGroup F)).1
      (deck.mono fun κ hκ ↦ ⟨_, ⟨⟨κ, hκ⟩, rfl⟩, rfl⟩)).imp fun _ ↦ And.right
  -- The limit fixes `ζ` and the coordinates, so it is a deck transformation.
  have fixes {F} (fixed : ∀ κ ∈ T.deckGroup, κ • F = F) : f F = F :=
    have ⟨κ, hκ, value⟩ := (deck.and (limit F)).exists
    value.symm.trans (fixed κ hκ)
  obtain ⟨κ, hκ, eq : ∀ F, f F = κ • F⟩ := exists_mem_deckGroup_eq_comp (f := .id _)
    (fixes fun κ _ ↦ smul_zetaForm κ) (exists_chart_of_injective Function.injective_id)
    fun i ↦ fixes fun _ hκ ↦ smul_coord_of_mem_deckGroup hκ i
  -- A generating open set around `κ` is `{κ' | κ' F = κ F}`. It belongs to `U`, as `κ F = f F`.
  refine ⟨κ, hκ, TopologicalSpace.tendsto_nhds_generateFrom_iff (m := id).2 ?_⟩
  rintro _ ⟨F, _, rfl⟩ rfl
  exact eq F ▸ limit F

end HermitianDatum.CongruenceTower
