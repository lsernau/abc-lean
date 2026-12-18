import Lib.CommAlg.Affine.IsolatedPoint
import Lib.Valuation.Place.ResIndependent

/-!
# A form of Zariski's main theorem, by valuations

Let `K / k` be a field extension and `U` a valuation ring of `K` that dominates a subring `B`: it
contains `B`, and the members of `B` that are units of `U` are units of `B`. Let `B` contain
`U ∩ k`, and let `s ⊆ U` be finite. A *Gauss family* at a valuation ring is a family of its elements
whose residues are algebraically independent over the residues of `k`.

Some valuation ring that dominates `B` has a Gauss family `T ⊆ s` such that, near its centre, `s` is
integral over `B[T]` (`exists_subset_localAt_integralOver`); the proof centres it on a component of
the closed fibre of `B[s]`. So if `B` is integrally closed in `K`, then `s ⊆ B`, unless some `y ∈ s`
has a transcendental residue at a valuation ring that dominates `B` and contains `s`
(`subset_or_exists_isGaussFamily`). This is used for models of curves and surfaces. For `B = U ∩ k`
it follows that the special fibre has at least the dimension of the generic fibre
(`exists_isGaussFamily_subset`). This is used for poles of functions and for abelian varieties.

Reference: Zariski, Foundations of a general theory of birational correspondences, 1943, Main
Theorem, p. 522; Grothendieck, EGA IV, 1966, Lemme 14.3.10.
-/

namespace FunctionField

open _root_.Algebra IsLocalRing Set

variable {A k K : Type*} [CommRing A] [Field k] [Field K] [Algebra A K] [Algebra k K]
  {U : ValuationSubring K} {B : Subalgebra A K} {s : Set K}

/-- Let `U` dominate `B` and contain the `B`-algebra `C`. Some valuation ring `V` dominates `B`,
contains the local ring of `C` at the centre of `U`, and has its centre on `C` minimal among the
primes over `𝔪 C` for some ideal `𝔪` of `B`. As this centre lies over the maximal ideal of `B`, it
is the generic point of a component of the closed fibre of `C`, one through the centre of `U`. -/
theorem Dominates.exists_centre_mem_minimalPrimes (hU : Dominates U B) {C : Subalgebra B K}
    (hCU : (C : Set K) ⊆ U) :
    ∃ (V : ValuationSubring K) (hCV : (C : Set K) ⊆ V) (𝔪 : Ideal B), Dominates V B ∧
      (localAt C U : Set K) ⊆ V ∧ centre C V hCV ∈ (𝔪.map (algebraMap B C)).minimalPrimes := by
  let 𝔪 := (centre C U hCU).under B
  obtain ⟨q, minimal, le⟩ : ∃ q ∈ (𝔪.map (algebraMap B C)).minimalPrimes, q ≤ centre C U hCU :=
    Ideal.exists_minimalPrimes_le Ideal.map_comap_le
  have : q.IsPrime := minimal.isPrime
  have fibre : 𝔪 ≤ q.under B := Ideal.map_le_iff_le_comap.1 minimal.le
  obtain ⟨V, hCV, rfl : q = centre C V hCV⟩ := exists_eq_centre q
  have small (b) (hb : b ∈ B) (lt : U.valuation b < 1) : V.valuation b < 1 :=
    (mem_centre hCV).1 (fibre (x := ⟨b, hb⟩) ((mem_centre hCU).2 lt))
  have hV : Dominates V B :=
    hU.of_valuation_lt_one (fun b hb ↦ hCV (C.algebraMap_mem ⟨b, hb⟩)) small
  exact ⟨V, hCV, 𝔪, hV, localAt_subset_of_centre_le hCU hCV le, minimal⟩

section Dominates

variable (constants : ∀ c : k, algebraMap k K c ∈ U → algebraMap k K c ∈ B) (hU : Dominates U B)
  (finite : s.Finite) (subset : s ⊆ U)
include constants hU finite subset

/-- **A form of Zariski's main theorem.** Let the valuation ring `U` of `K / k` dominate an
`A`-algebra `B` that contains `U ∩ k`, and let `s ⊆ U` be finite. Then there are a set `T ⊆ s` and a
valuation ring `V` as follows. The ring `V` dominates `B` and contains the local ring of `A[s]` at
the centre of `U`. The residues of `T` at `V` are algebraically independent over those of `k`, and
`s` lies in the local ring at `V` of the integral closure of `B[T]`. -/
theorem exists_subset_localAt_integralOver :
    ∃ V, Dominates V B ∧ (localAt (adjoin A s) U : Set K) ⊆ V ∧
      ∃ T : Set s, V.valuation.IsGaussFamily k (fun t : T ↦ t) ∧
        s ⊆ localAt (integralOver B (range fun t : T ↦ (t : K))) V := by
  -- Let `V` be centred at a component of the closed fibre of `C = B[s]` through the centre of `U`.
  let C := adjoin B s
  have hCU : (C : Set K) ⊆ U := (adjoin_subset_iff fun b : B ↦ hU.subset b.2).2 subset
  obtain ⟨V, hCV, 𝔪, hV, near_C, minimal⟩ := hU.exists_centre_mem_minimalPrimes hCU
  have near : (localAt (adjoin A s) U : Set K) ⊆ V :=
    .trans (localAt_mono (B := C.restrictScalars A) (adjoin_le subset_adjoin) U) near_C
  -- Let `χ` be the residue at `V`, and `T` a transcendence basis of the residues of `s` over the
  -- field `κ` of the residues of `k`.
  let v := V.valuation
  let j : C →+* v.valuationSubring :=
    C.val.toRingHom.codRestrict _ fun a ↦ V.valuation_le_one ⟨a, hCV a.2⟩
  let χ : C →+* ResidueField v.valuationSubring := (residue _).comp j
  have kernel : centre C V hCV = RingHom.ker χ :=
    Ideal.ext fun a ↦ (mem_centre hCV).trans (v.residue_eq_zero_iff_lt_one (j a)).symm
  let κ := v.constantResidueField k
  let y (a : s) : C := ⟨a, subset_adjoin a.2⟩
  obtain ⟨T, free, algebraic⟩ : ∃ T : Set s, AlgebraicIndependent κ (fun t : T ↦ χ (y t)) ∧
      ∀ a, IsAlgebraic (adjoin κ (range fun t : T ↦ χ (y t))) (χ (y a)) :=
    exists_algebraicIndependent_restrict κ (χ ∘ y)
  have gauss : v.IsGaussFamily k fun t : T ↦ t :=
    (v.isGaussFamily_iff_algIndependent_residue rfl rfl fun t : T ↦ j (y t)).2 free
  refine ⟨V, hV, near, T, gauss, fun a ha ↦ ?_⟩
  -- Let `E = B[T]`, as a subalgebra of `C`. The ring `S` of its residues includes `κ` and the
  -- residues of `T`, so the residues of `s` are algebraic over `S`.
  let E : Subalgebra B C := (adjoin B (range fun t : T ↦ (t : K))).comap C.val
  have integers (c : k) (hc : v (algebraMap k K c) ≤ 1) : algebraMap k K c ∈ B :=
    constants c ((hU.comap_eq hV constants).le (V.mem_of_valuation_le_one _ hc))
  have κ_mem (c : κ) : algebraMap κ _ c ∈ E.toSubring.map χ := by
    obtain ⟨c, rfl⟩ := residue_surjective c
    exact ⟨_, E.algebraMap_mem ⟨_, integers c c.2⟩, rfl⟩
  let S : Subalgebra κ _ := { E.toSubring.map χ with algebraMap_mem' := κ_mem }
  have values : adjoin κ (range fun t : T ↦ χ (y t)) ≤ S :=
    adjoin_le (forall_mem_range.2 fun t ↦ ⟨_, subset_adjoin ⟨t, rfl⟩, rfl⟩)
  have over_S (a : C) (ha : a.1 ∈ s) : IsAlgebraic S (χ a) :=
    (algebraic ⟨a, ha⟩).tower_top_of_subalgebra_le values
  -- The centre of `V` is minimal over `𝔪 ⊆ E`. So it is isolated in its fibre over `E`, which
  -- gives a denominator `r`.
  have subset_E : algebraMap B C '' 𝔪 ⊆ E := image_subset_iff.2 fun b _ ↦ E.algebraMap_mem b
  obtain ⟨r, notMem, integral, cleared⟩ :
      ∃ r ∉ centre C V hCV, IsIntegral E r ∧ IsIntegral E (r * y ⟨a, ha⟩) :=
    Ideal.exists_isIntegral_mul_of_mem_minimalPrimes (finite.preimage Subtype.val_injective.injOn)
      adjoin_adjoin_coe_preimage E minimal subset_E kernel over_S _
  have unit : V.valuation r = 1 := (notMem_centre hCV).1 notMem
  exact mem_localAt.2 ⟨r, integral.map_of_comap, unit, cleared.map_of_comap⟩

/-- **A form of Zariski's main theorem**, for the whole closed fibre. Let the valuation ring `U` of
`K / k` dominate an `A`-algebra `B` that is integrally closed in `K` and contains `U ∩ k`, and let
`s ⊆ U` be finite. Then `s ⊆ B`, or some valuation ring dominates `B`, contains `s` and gives some
`y ∈ s` a residue that is transcendental over the residues of `k` (a Gauss family of one member). -/
theorem subset_or_exists_isGaussFamily [IsIntegrallyClosedIn B K] : s ⊆ B ∨
    ∃ V, Dominates V B ∧ s ⊆ V ∧ ∃ y ∈ s, V.valuation.IsGaussFamily k fun _ : Unit ↦ y := by
  -- The Gauss family `T` on a component of the closed fibre is empty or has a member.
  obtain ⟨V, hV, near, T, free, main⟩ :=
    exists_subset_localAt_integralOver constants hU finite subset
  obtain empty | ⟨⟨t⟩⟩ := isEmpty_or_nonempty T
  · have normal {r} (hr : r ∈ integralOver B (range fun t : T ↦ (t : K))) : r ∈ B :=
      Subring.isIntegrallyClosedIn_iff.1 ‹_›
        (isIntegral_of_mem_integralOver (·.2) (range_subset_iff.2 empty.elim) hr)
    exact .inl (main.trans (localAt_subset @normal fun r hr ↦ hV.inv_mem r (normal hr)))
  · exact .inr ⟨V, hV, subset_localAt_adjoin.trans near, t, t.1.2,
      free.comp (f := fun _ ↦ t) (Function.injective_of_subsingleton _)⟩

end Dominates

/-- **The special fibre has at least the dimension of the generic fibre.** Let the valuation ring
`U` contain a ring of constants `A` and a finite set `s` of transcendence degree at least `#ι` over
`k`. Some valuation ring above `U ∩ k` contains the local ring of `A[s]` at the centre of `U` and
gives `#ι` members of `s` algebraically independent residues. -/
theorem exists_isGaussFamily_subset [Algebra A k] [IsScalarTower A k K] (hU : U.IsOver A)
    (finite : s.Finite) (subset : s ⊆ U) {ι : Type*} [Fintype ι]
    (dim : Fintype.card ι ≤ pointDim k ((↑) : s → K)) :
    ∃ V : ValuationSubring K, V.comap (algebraMap k K) = U.comap (algebraMap k K) ∧
      (localAt (adjoin A s) U : Set K) ⊆ V ∧
        ∃ t : ι → K, range t ⊆ s ∧ V.valuation.IsGaussFamily k t := by
  -- Take a component of the closed fibre over `B = U ∩ k`, with the Gauss family `T`.
  let B := hU.toSubalgebra ⊓ (⊥ : IntermediateField k K).toSubalgebra.restrictScalars A
  have constants (c : k) (hc : algebraMap k K c ∈ U) : algebraMap k K c ∈ B :=
    ⟨hc, IntermediateField.algebraMap_mem _ c⟩
  have dominates : Dominates U B := ⟨inter_subset_left, fun a ha unit ↦
    ⟨U.mem_of_valuation_le_one _ (by simp [unit]), IntermediateField.inv_mem _ ha.2⟩⟩
  obtain ⟨V, hV, near, T, free, main⟩ :=
    exists_subset_localAt_integralOver constants dominates finite subset
  -- The members of `s` are quotients of elements that are algebraic over `E = k(T)`.
  let E := IntermediateField.adjoin k (range fun t : T ↦ (t : K))
  have integral {r} (hr : r ∈ integralOver B (range fun t : T ↦ (t : K))) : IsIntegral E r :=
    isIntegral_of_mem_integralOver (fun ⟨_, _, constant⟩ ↦ bot_le (a := E) constant)
      (IntermediateField.subset_adjoin ..) hr
  have algebraic (a : s) : IsAlgebraic E a.1 := by
    obtain ⟨r, hr, unit, cleared⟩ := main a.2
    exact .of_mul (mem_nonZeroDivisors_of_ne_zero (V.ne_zero_of_valuation_eq_one unit))
      (integral hr).isAlgebraic (integral cleared).isAlgebraic
  -- So `T` has at least `#ι` members.
  have := finite.to_subtype
  have := Fintype.ofFinite T
  obtain ⟨e⟩ : Nonempty (ι ↪ T) := Function.Embedding.nonempty_of_card_le <| by
    grw [dim, pointDim_le_of_isAlgebraic algebraic, pointDim_le_fintypeCard]
  exact ⟨V, dominates.comap_eq hV constants, near, _, range_subset_iff.2 fun i ↦ (e i).1.2,
    free.comp e.injective⟩

end FunctionField
