import Lib.Elimination.Arithmetic.Height

/-!
# Splitting fields of the polynomials of bounded size

This file constructs a field of bounded degree that contains all algebraic elements of bounded
degree and height over a given finite set. Let `B` be a subset of a domain `L`. A root of size `g`
over `B` (`smallPolyRoots`) is a root of a nonzero polynomial in `X` that is an integer polynomial
in `X` and members of `B`, of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. Sizes come from a
scale `σ`, a rapidly increasing sequence of bounds.

`ContainsSmallPolyRoots g B` says that the polynomials of size `g` over `B` split in `L`; then roots
lift along every map from `L` to a field (`ContainsSmallPolyRoots.smallPolyRoots_image_subset`). If
`B` has boundedly many elements and `L` is a field of bounded degree over `F`, some normal extension
of `F` of bounded degree contains these roots (`exists_normal_smallPolyRoots_subset`), so it has
this property: adjoin them and their conjugates.
It is the field of definition of a normalised moduli point in
`New.Curves.SharpMordell.PointedCurve.HeightBound.Main`.
-/

open Set IntermediateField

namespace Size

variable {L L' : Type*} [CommRing L] [Field L'] {σ : GrowthScale} {s g : ℕ} {B : Set L}

variable (g B) in
/-- The polynomials of size `g` over `B` split in `L`, so `L` contains every root of size `g` over
`B` that exists in any extension field. For these polynomials `L` can stand in for an algebraically
closed field. -/
def ContainsSmallPolyRoots : Prop :=
  ∀ P ∈ smallUnivariatePolys g B, P.Splits

namespace ContainsSmallPolyRoots

theorem of_isAlgClosed [IsAlgClosed L'] {B : Set L'} : ContainsSmallPolyRoots g B :=
  fun P _ ↦ IsAlgClosed.splits P

/-- If the roots of size `g` over `B` in one algebraically closed extension lie in `L`, then the
polynomials of that size split in `L`. -/
theorem of_subset_range [IsAlgClosed L'] (φ : L →+* L')
    (subset : smallPolyRoots g (φ '' B) ⊆ range φ)
    (injective : Function.Injective φ := by exact RingHom.injective _) :
    ContainsSmallPolyRoots g B := fun P small ↦
  .of_splits_map_of_injective injective (IsAlgClosed.splits _) fun _ root ↦
    subset ⟨_, (image_polynomialMap_smallPolyValues φ).le ⟨P, small, rfl⟩,
      Polynomial.mem_roots'.1 root⟩

/-- **Roots lift.** Let the domain `L` contain the roots of size `g` over `B`, and let `ρ` map it to
a field. Then each root of size `g` over the image of `B` is the image of one over `B`. -/
theorem smallPolyRoots_image_subset [IsDomain L] (h : ContainsSmallPolyRoots g B) (ρ : L →+* L') :
    smallPolyRoots g (ρ '' B) ⊆ ρ '' smallPolyRoots g B := by
  -- The equation of the root lifts to a small equation `P`, which splits.
  rintro x ⟨_, image, ne, root⟩
  obtain ⟨P, small, rfl⟩ := (image_polynomialMap_smallPolyValues ρ).ge image
  have mem : x ∈ P.roots.map ρ := by
    rwa [← (h P small).roots_map_of_ne_zero ne, Polynomial.mem_roots ne]
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 mem
  exact ⟨a, ⟨P, small, Polynomial.mem_roots'.1 ha⟩, rfl⟩

end ContainsSmallPolyRoots

open Module in
/-- **The field of the small roots.** Let `F ⊆ L ⊆ Ω` with `[L : F] ≤ σ s` and `Ω` an algebraic
closure. If `B ⊆ L` has at most `σ.dim s` elements and the scale absorbs exponentials, then some
normal extension of `F` of degree at most `σ (s + 13)` contains `L` and the roots of size `σ s` over
`B`. -/
theorem exists_normal_smallPolyRoots_subset {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    [IsAlgClosed Ω] [Normal F Ω] {L : IntermediateField F Ω} [FiniteDimensional F L] {B : Set Ω}
    (hσ : σ.Absorbs id) (subset : B ⊆ L) (finite : B.Finite) (card : B.ncard ≤ σ.dim s)
    (degree : finrank F L ≤ σ s) :
    ∃ E : IntermediateField F Ω, L ≤ E ∧ smallPolyRoots (σ s) B ⊆ E ∧
      Normal F E ∧ FiniteDimensional F E ∧ finrank F E ≤ σ (s + 13) := by
  -- Adjoin the roots to `L`, and take the normal closure of this field `M` over `F`.
  let M := adjoin L (smallPolyRoots (σ s) B)
  obtain ⟨-, _, finrank_le : finrank L M ≤ σ (s + 10)⟩ :=
    normal_and_finrank_le_adjoin_smallPolyRoots hσ finite card fun a ha ↦
      ⟨(⟨a, subset ha⟩ : L), rfl⟩
  have : FiniteDimensional F M := .trans F L M
  have M_le : finrank F M ≤ σ (s + 11) := by
    rw [← finrank_mul_finrank F L M]
    small
  let E := normalClosure F M Ω
  have E_le : finrank F E ≤ σ (s + 13) := (finrank_normalClosure_le Ω).trans
    (σ.pow_le_size_succ_of_le_dim (by small) (hσ.le_dim_succ_of_le_size M_le))
  have mem (a : M) : a.1 ∈ E := (algebraMap M E a).2
  exact ⟨E, fun a ha ↦ mem (algebraMap L M ⟨a, ha⟩), fun a ha ↦ mem ⟨a, subset_adjoin _ _ ha⟩,
    inferInstance, inferInstance, E_le⟩

end Size
