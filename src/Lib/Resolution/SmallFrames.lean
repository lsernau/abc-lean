import Lib.Elimination.Root.PrimitiveElement
import Lib.Resolution.TestFrames
import Lib.Valuation.Extension.Finite
import Lib.Elimination.Coordinates.Frame

/-!
# Testing regularity at prime divisors, with bounded degree and height

This file shows that a function lies in a given valuation ring `O ⊇ k` if it is regular at certain
prime divisors, which are described by a transcendence basis of bounded degree and height. The field
`K / k` is a function field of characteristic zero and dimension `n`, with an affine model `X`.
For a fast-growing sequence `σ`, a function has *level* `s`, or is *small*, if it satisfies an
equation of degree and logarithmic height at most `σ s` over the transcendence basis of `X` and
fixed constants. We assume that `X` is a *small model* (`IsSmallModel`): its coordinates have level
`s`, and they and the constants number at most `σ.dim s`. A set `Δ` of valuation rings, at each of
which some function of level `s` has a pole, stands for a boundary divisor. A derivation `δ` is
*tangent* to `Δ` at `V` if `δ a / a ∈ V` for all units `a` of `V`, and for all `a` if `V ∈ Δ`.

If `σ` absorbs `ack 4`, the main theorem (`exists_isSmallLogFrame_mem_of_isDivisorial`) gives a
transcendence basis `u` of level `s + 1100`, a *frame*, with this property. Let `y` be regular at
each prime divisor at which the derivations `uᵢ ∂/∂uᵢ` are tangent to `Δ`. Then `y` lies in `O`.
The `uᵢ` come from local coordinates at the centre of `O`, given by effective local uniformisation.
The `1100` is a generous allowance, of which this step takes `500`. The theorem is used to span the
regular pluricanonical forms by forms of bounded degree and height
(`Lib.Pluricanonical.SmallForms`), and likewise for tensors with logarithmic poles
(`New.GeneralType.BigPairs.SmallTensors`).
-/

namespace FunctionField

open Set Size IntermediateField

variable {k K ν : Type} [Field k] [Field K] [Algebra k K] [Finite ν] {𝔠 : Finset k}
  {X : AffineModel k K ν 𝔠} {G : Set K} {O : ValuationSubring K}

namespace AffineModel.IsSmallModel

variable {σ : GrowthScale} {s : ℕ} (hX : X.IsSmallModel σ s)
include hX

variable [CharZero k] (hσ : σ.Absorbs (ack 4)) (hO : O.IsOver k) {Δ : Set (ValuationSubring K)}
include hσ hO

/-- **A small chart of a subfield.** Let the set `G` of functions of level `s` contain the
transcendence basis of `X`. Then local uniformisation at the valuation ring `O ∩ k(G)` of the
field `k(G)` gives a local ring `R` on which no member of `G` is indeterminate
(`IsLogResolutionChart`), with coordinates `z` of level `s + 500` as functions in `K`. -/
theorem exists_isLogResolutionChart_adjoin (small : G ⊆ X.smallFunctions σ s)
    (parameters : range X.parameters ⊆ G) :
    ∃ (N : ℕ) (R : Subalgebra k (adjoin k G)) (z : Fin X.n → adjoin k G),
      (∀ l, ↑(z l) ∈ X.smallFunctions σ (s + 500)) ∧
      IsLogResolutionChart (Subtype.val ⁻¹' G) N (O.comap (algebraMap _ K)) R z := by
  -- The parameters `τ` lie in `Y = k(G)`, so a function of `Y` has the same level in `Y` as in `K`.
  set Y := adjoin k G
  let τ (i : Fin X.n) : Y := ⟨X.x (X.basisIndex i), subset_adjoin k G (parameters ⟨i, rfl⟩)⟩
  let B := algebraMap k Y '' 𝔠 ∪ range τ
  have small_iff {t} {a : Y} : ↑a ∈ X.smallFunctions σ t ↔ a ∈ smallPolyRoots (σ t) B := by
    rw [← map_mem_smallPolyRoots_iff Y.val.injective]
    simp [B, AffineModel.smallFunctions, image_union, image_image,
      ← range_comp', τ, Function.comp_def]
  have hτ : IsTranscendenceBasis k τ := .of_comp_algebraMap (A' := K) X.basis
  have generators : Subtype.val ⁻¹' G ⊆ smallPolyRoots (σ s) B := fun a ha ↦ small_iff.1 (small ha)
  obtain ⟨S, S_small : S ⊆ smallPolyRoots (σ (s + 500)) B, z, z_mem : range z ⊆ S, chart⟩ :=
    exists_isLogResolutionChart_smallPolyRoots hσ hτ
      (by simpa using by small [X.n_le_card, hX.dim_le])
      (adjoin_preimage_val_eq_top k G) generators (hO.comap Y)
  exact ⟨_, _, z, fun l ↦ small_iff.2 (S_small (z_mem ⟨l, rfl⟩)), chart⟩

/-- **Testing membership in `O` with coordinates from a subfield.** Let the valuation ring `O`
contain `k`. Let `X` be a small model at level `s` (`IsSmallModel`), and let `σ` absorb `ack 4`. Let
`Fₛ` be the set of functions of level `s`, that is, with equations of degree and logarithmic height
at most `σ s`. Let `G ⊆ Fₛ` contain the transcendence basis of `X`, and let some member of `G` have
a pole at each ring of the set `Δ`. Then the subfield `k(G)` contains a transcendence basis
`u ⊆ Fₛ₊₁₁₀₀` that tests membership in `O`; the `1100` levels pay for local uniformisation. The
`u l` are units of `O` if no ring of `Δ` contains `G ∩ O` (third clause). A function `y` lies in `O`
if it lies in each prime divisor `V` that contains `G ∩ O` and has the derivations `δ = u ∂/∂u`
tangent to `Δ` on `k(G)`: that is, `δ v / v ∈ V` for the units `v` of `V` in `k(G)`, and for all `v`
in `k(G)` if `V ∈ Δ` (last clause). -/
theorem exists_subfieldBasis_mem_of_isDivisorial (small : G ⊆ X.smallFunctions σ s)
    (parameters : range X.parameters ⊆ G) (poles : HasPolesAlong G Δ) :
    ∃ u : Fin X.n → K, IsTranscendenceBasis k u ∧
      (∀ l, u l ∈ X.smallFunctions σ (s + 1100) ∩ adjoin k G) ∧
      (HasPolesAlong (G ∩ O) Δ → ∀ l, O.valuation (u l) = 1) ∧
      ∀ y,
        (∀ V, IsDivisorial k V → G ∩ O ⊆ V →
          (∀ l, IsTangentAt Δ V (logPartials k u l) (adjoin k G)) → y ∈ V) →
        y ∈ O := by
  -- The field `K` is algebraic over `Y = k(G)`, so a chart of `Y` tests the poles in `K` as well.
  -- Take a small chart `R` of `Y` at the ring `O'` below `O`, with coordinates `z`.
  set Y := adjoin k G
  have algebraic : Algebra.IsAlgebraic Y K :=
    have := X.basis.isAlgebraic_field
    isAlgebraic_of_le (adjoin.mono k _ _ parameters)
  let O' := O.comap (algebraMap Y K)
  obtain ⟨N, R, z, z_small, chart : IsLogResolutionChart (Subtype.val ⁻¹' G) N O' R z⟩ :=
    hX.exists_isLogResolutionChart_adjoin hσ hO small parameters
  -- If a part `T` of `G` has poles along `Δ`, then its copy has poles along the rings `Δ'` below
  -- `Δ`.
  let Δ' := (·.comap (algebraMap Y K)) '' Δ
  have inside : G ⊆ range ((↑) : Y → K) := (subset_adjoin k G).trans Subtype.range_coe.ge
  have copy {T : Set K} (part : T ⊆ G) (poles : HasPolesAlong T Δ) :
      HasPolesAlong (Subtype.val ⁻¹' T) Δ' := by
    rintro _ below ⟨V, mem, rfl⟩
    exact poles V ((preimage_subset_preimage_iff (part.trans inside)).1 below) mem
  -- Translate the coordinates to small functions `u`, which are units if `O` is far from `Δ`. They
  -- test membership in `O'` at the prime divisors `W` of the chart.
  obtain ⟨u, shift : ∀ l, u l = z l ∨ u l = 1 + z l, u_basis,
      units : HasPolesAlong (Subtype.val ⁻¹' (G ∩ O)) Δ' → ∀ l, O'.valuation (u l) = 1,
      tests : ∀ g, (∀ W, IsDivisorial k W → (localAt R W : Set Y) = W →
        (∀ l, IsTangentAt Δ' W (logPartials k u l)) → g ∈ W) → g ∈ O'⟩ :=
    chart.exists_translate (copy subset_rfl poles)
  have u_mem (l) : ↑(u l) ∈ X.smallFunctions σ (s + 1100) := by
    obtain eq | eq := shift l <;> rw [eq] <;> push_cast <;> small [hσ.id_of_ack, z_small l]
  have u_unit (far : HasPolesAlong (G ∩ O) Δ) (l) : O.valuation (u l) = 1 :=
    (O.valuation_comap_eq_one_iff _).1 (units (copy inter_subset_left far) l)
  refine ⟨_, u_basis.algebraMap_comp, fun l ↦ ⟨u_mem l, (u l).2⟩, u_unit,
    fun y regular ↦ ?_⟩
  -- The function `y` lies in all rings above a ring `W` of `Y` exactly when the coefficients of its
  -- minimal polynomial lie in `W`. Test these coefficients on the chart.
  have integral : IsIntegral Y y := Algebra.IsIntegral.isIntegral y
  suffices ∀ i, (minpoly Y y).coeff i ∈ O' from
    (ValuationSubring.forall_coeff_minpoly_mem_iff _ integral).1 this O rfl
  refine fun i ↦ tests _ fun W divisor local_eq tangent ↦ ?_
  suffices ∀ V : ValuationSubring K, V.LiesOver W → y ∈ V from
    (W.forall_coeff_minpoly_mem_iff integral).2 this i
  -- So let `V` lie above a prime divisor `W` of the chart that has the fields `u ∂/∂u` of `Y`
  -- tangent. The fields of `K` extend them, so `V` meets the two conditions of the statement.
  rintro V rfl
  set W := V.comap (algebraMap Y K)
  have contains : G ∩ O ⊆ V := (preimage_subset_preimage_iff (inter_subset_left.trans inside)).1
    (chart.inter_subset.trans (subset_trans (le_localAt ..) local_eq.le))
  have logarithmic (l) (v : Y) (unit : V ∉ Δ → V.valuation v = 1) :
      logPartials k (Y.val ∘ u) l (Y.val v) / v ∈ V := by
    have unit_below (off : W ∉ Δ') : W.valuation v = 1 :=
      (V.valuation_comap_eq_one_iff _).2 (unit fun mem ↦ off (mem_image_of_mem _ mem))
    have below : logPartials k u l v / v ∈ W := tangent l v trivial unit_below
    rwa [u_basis.logPartials_algHom]
  exact regular V (divisor.of_liesOver rfl) contains fun l v v_mem ↦ logarithmic l ⟨v, v_mem⟩

/-- **Regularity at `O` can be tested at prime divisors.** Let the valuation ring `O` contain `k`.
Let `X` be a small model at level `s` (`IsSmallModel`), and let `σ` absorb `ack 4`. Let no ring of
the boundary `Δ` contain all functions of level `s`. There is a small frame `u` such that `y` lies
in `O` if it is regular at each prime divisor where the derivations `u ∂/∂u` are tangent to `Δ`. -/
theorem exists_isSmallLogFrame_mem_of_isDivisorial
    (poles : HasPolesAlong (X.smallFunctions σ s) Δ) :
    ∃ u, X.IsSmallLogFrame σ s Δ O u ∧ ∀ y,
      (∀ V, IsDivisorial k V → (∀ l, IsTangentAt Δ V (logPartials k u l)) → y ∈ V) → y ∈ O := by
  -- Take for `G` all functions of level `s`. They contain the transcendence basis.
  set G := X.smallFunctions σ s
  have parameters : range X.parameters ⊆ G := fun _ ↦ mem_smallPolyRoots_of_mem ∘ .inr
  obtain ⟨u, basis, mem, units, tests⟩ :=
    hX.exists_subfieldBasis_mem_of_isDivisorial hσ hO subset_rfl parameters poles
  refine ⟨u, ⟨basis, fun l ↦ (mem l).1, units⟩, fun y regular ↦ tests y fun V hV _ tangent ↦ ?_⟩
  -- The derivations are tangent on the field `k(G)`, which is all of `K`.
  have field : adjoin k G = ⊤ :=
    eq_top_mono (adjoin.mono k _ _ (range_subset_iff.2 hX.x_mem)) X.adjoin_x
  rw [field] at tangent
  exact regular V hV tangent

end AffineModel.IsSmallModel

end FunctionField
