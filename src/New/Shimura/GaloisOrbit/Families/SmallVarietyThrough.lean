import Lib.Elimination.ComplexPoints.Discriminant
import Lib.Field.Automorphism.GenericPoint
import Lib.Elimination.Specialization.GenericUpTo
import Lib.Field.PointSpecialization
import Lib.Elimination.Root.Sign
import Lib.Elimination.Variety.Component

/-!
# Small varieties through a point

In the step "Dichotomy" a point of a Shimura variety and a conjugate are deformed together. This
file defines the base of the deformation: a variety through a given point `S` of `ℂ^κ`,
of a size `X` bounded independently of `S`, on which `S` satisfies no further equation up to a far
larger size `Z`. For `S = (a, a²)`, with `a` rational of huge height, it is the parabola. An integer
polynomial has *size* `g` if its degree is at most `g` and its `ℓ¹`-norm at most `2 ^ g`.

A *small variety through* `S` (`SmallVarietyThrough S d X Z`) is given by a generic point `ξ` in
`ℂ^κ`, of degree at most `X` over `ℚ(t)` for `d` independent *free coordinates* `t`, a discriminant
`disc` in `t` of size `X`, and a place that sends `ξ` to `S`, does not annihilate `disc` and creates
no relation of size `Z`. Off `disc = 0` it is finite étale over affine space, with at most `X`
sheets (`finiteEtaleAway`, `ncard_fiber_le`). `Families.MonomialCurves` constructs these varieties.
-/

open Set MvPolynomial IntermediateField Ramification

noncomputable section

namespace Size

/-- A variety of dimension `d` and bounded complexity through the point `S`: a generic
point `(t, ξ)`, where `ξ` is algebraic over the `d` independent coordinates `t`, and a place that
specialises `ξ` to `S`. The number `X` bounds the degree and the discriminant of the projection to
`t`-space, which is unramified at the place. An integer polynomial of degree at most `Z` and `ℓ¹`
norm at most `2 ^ Z` (size `Z`) vanishes at the place only if it vanishes on the variety. It serves
as the base of a family that deforms `S`. -/
structure SmallVarietyThrough {κ : Type} (S : κ → ℂ) (d X Z : ℕ) where
  /-- The free coordinates, those of the affine space below the variety. -/
  t : Fin d → ℂ
  /-- The coordinates that deform `S`. -/
  ξ : κ → ℂ
  /-- The polynomial in `t` off whose zeros the variety is finite étale over affine space. -/
  disc : MvPolynomial (Fin d) ℤ
  /-- The place of `ℂ` over the algebraic numbers, with complex values, that sends `ξ` to `S`. -/
  place : FunctionField.PlaceOver AlgebraicNumber ℂ ℂ
  algebraicIndependent : AlgebraicIndependent ℚ t
  /-- The field `ℚ(t, ξ)` has degree at most `X` over `ℚ(t)`. -/
  finrank_le : Module.finrank (adjoin ℚ (range t)) (adjoin (adjoin ℚ (range t)) (range ξ)) ≤ X
  /-- Conversely the free coordinates satisfy equations of size `X` over the `ξ i`. -/
  t_mem_smallPolyRoots : ∀ j, t j ∈ smallPolyRoots X (range ξ)
  /-- The discriminant has size `X` and clears the denominators of the `ξ i`, the `(ξ i)⁻¹` and the
  `(τ (ξ i) - ξ j)⁻¹`, for automorphisms `τ` over `ℚ(t)` and with `0⁻¹ = 0`. Their products with
  `disc(t)` are integral over `ℤ[t]` and at most `2 ^ X max(1, |t|) ^ X` at complex points
  (`IsIntegralOfGrowth X X`). -/
  isDiscriminant : IsDiscriminant t ξ disc X
  /-- The place is finite at all roots of polynomials of size `Z + 1` over `t` and `ξ`. So functions
  of this size on covers of the variety have values above `S`, and a polynomial of size `Z` vanishes
  at the values of `t` and `ξ` only if it vanishes at `t` and `ξ`. -/
  isGenericUpTo : place.toSpecialization.IsGenericUpTo (Z + 1) (range t ∪ range ξ)
  /-- The place sends `ξ` to `S`. -/
  toSpecialization_ξ : ∀ i, place.toSpecialization (ξ i) = S i
  /-- The discriminant does not vanish at the place. -/
  toSpecialization_disc_ne_zero : place.toSpecialization (aeval t disc) ≠ 0

namespace SmallVarietyThrough

variable {κ : Type} {d X Z : ℕ} {S : κ → ℂ} (𝓜 : SmallVarietyThrough S d X Z)

/-- The point of affine space below `S`: the values of the free coordinates at the place. -/
def image (j : Fin d) : ℂ := 𝓜.place.toSpecialization (𝓜.t j)

/-- The place keeps the equations of `t` over `ξ`, if it is generic up to a larger size. So the
point of affine space below `S` has small degree and height over `S`. -/
theorem image_mem_smallPolyRoots {σ : GrowthScale} {r s : ℕ} (𝓜 : SmallVarietyThrough S d X (σ s))
    (hX : X ≤ σ r) (lt : r < s) (j : Fin d) : 𝓜.image j ∈ smallPolyRoots (σ r) (range S) := by
  simpa only [image, ← range_comp, Function.comp_def, 𝓜.toSpecialization_ξ] using
    (𝓜.isGenericUpTo.mono le_self_add subset_union_right).val_mem_smallPolyRoots
      (smallPolyRoots_mono hX subset_rfl (𝓜.t_mem_smallPolyRoots j))

theorem disc_ne_zero : 𝓜.disc ≠ 0 := ne_zero_of_map 𝓜.isDiscriminant.ne

/-- The `ξ i` are regular off the discriminant: they are integral over `ℤ[t, 1 / disc(t)]`. -/
theorem ξ_mem_integralOver (i : κ) : 𝓜.ξ i ∈ integralOver ℤ (coordinatesOff 𝓜.t 𝓜.disc) :=
  𝓜.isDiscriminant.mem_integralOver subset_rfl (𝓜.isDiscriminant.mul i)

/-- The place is finite on the functions that are regular off the discriminant. -/
theorem integralOver_subset_ring :
    (integralOver ℤ (coordinatesOff 𝓜.t 𝓜.disc) : Set ℂ) ⊆ 𝓜.place.ring :=
  integralOver_subset <| insert_subset (𝓜.place.inv_mem 𝓜.toSpecialization_disc_ne_zero)
    fun _ mem ↦ 𝓜.isGenericUpTo (mem_smallPolyRoots_self Z.succ_pos (.inl mem))

/-- The function field `ℚ(t)` of the affine space below the variety. -/
abbrev baseField : IntermediateField ℚ ℂ := adjoin ℚ (range 𝓜.t)

/-- Finitely many functions that are regular off the discriminant generate a finite extension of
`ℚ(t)`. -/
theorem finiteDimensional_adjoin_range {ι : Type} [Finite ι] {p : ι → ℂ}
    (regular : ∀ i, p i ∈ integralOver ℤ (coordinatesOff 𝓜.t 𝓜.disc)) :
    FiniteDimensional 𝓜.baseField (adjoin 𝓜.baseField (range p)) :=
  finiteDimensional_adjoin <| forall_mem_range.2 fun i ↦ isIntegral_of_mem_integralOver
    (intCast_mem _) (coordinatesOff_subset (subset_adjoin ℚ _)) (regular i)

/-- The coordinates of the generic point generate a finite extension of `ℚ(t)`. -/
instance [Finite κ] : FiniteDimensional 𝓜.baseField (adjoin 𝓜.baseField (range 𝓜.ξ)) :=
  𝓜.finiteDimensional_adjoin_range 𝓜.ξ_mem_integralOver

/-! ### The complex points of the variety -/

/-- The coordinate ring, over the algebraic numbers, of the variety with the zeros of the
discriminant removed: it is generated by `t`, `ξ` and `1 / disc(t)`. -/
abbrev ring : Subalgebra AlgebraicNumber ℂ := regularOff AlgebraicNumber 𝓜.t 𝓜.disc 𝓜.ξ

/-- The coordinates `t` as members of the coordinate ring. -/
abbrev base : Fin d → 𝓜.ring := regularOff.base

/-- The coordinates `ξ` as members of the coordinate ring. -/
abbrev coord : κ → 𝓜.ring := regularOff.coord

/-- The complex points of the variety `𝓜` off the zeros of its discriminant: the homomorphisms from
its coordinate ring to `ℂ`. -/
abbrev Point : Type := ComplexPoint AlgebraicNumber 𝓜.ring

/-- Let the functions `p` be regular off the discriminant. Then `𝓜.place` is finite on the ring that
they generate with `t` and `1 / disc(t)`; this is its restriction, a complex point of that ring. -/
def pointOn {ι : Type} {p : ι → ℂ}
    (regular : ∀ i, p i ∈ integralOver ℤ (coordinatesOff 𝓜.t 𝓜.disc)) :
    ComplexPoint AlgebraicNumber (regularOff AlgebraicNumber 𝓜.t 𝓜.disc p) :=
  have le : regularOff AlgebraicNumber 𝓜.t 𝓜.disc p ≤ 𝓜.place.isAlgHomOn.subalgebra :=
    Algebra.adjoin_le <| (union_subset subset_integralOver (range_subset_iff.2 regular)).trans
      𝓜.integralOver_subset_ring
  𝓜.place.isAlgHomOn.toAlgHom le

/-- The complex point of the variety that has the coordinates `S`. -/
def point : 𝓜.Point := 𝓜.pointOn 𝓜.ξ_mem_integralOver

theorem point_comp_coord : 𝓜.point ∘ 𝓜.coord = S := funext 𝓜.toSpecialization_ξ

variable [Fintype κ]

/-- The coordinate ring is finite étale over the polynomial ring in `t` with the discriminant
inverted. -/
theorem finiteEtaleAway :
    Algebra.FiniteEtaleAway 𝓜.base (𝓜.disc.map (Int.castRingHom AlgebraicNumber)) :=
  (𝓜.isDiscriminant.isUnramified Algebra.subset_adjoin).finiteEtaleAway 𝓜.isDiscriminant.ne
    𝓜.algebraicIndependent.algebraicClosure

/-- A coordinate that is nonzero at one point is a unit, as the discriminant clears the poles of its
inverse. -/
theorem isUnit_coord {i : κ} {z : 𝓜.Point} (ne : z (𝓜.coord i) ≠ 0) : IsUnit (𝓜.coord i) :=
  have inv_mem : (𝓜.ξ i)⁻¹ ∈ 𝓜.ring :=
    regularOff.mem_of_mem_adjoin_of_mem_integralOver 𝓜.finiteEtaleAway.etale
      (inv_mem (subset_adjoin _ _ (.inr ⟨i, rfl⟩)))
      (𝓜.isDiscriminant.mem_integralOver subset_rfl (𝓜.isDiscriminant.mul_inv i))
  Submonoid.isUnit_iff_and.2 ⟨mod_cast ne_zero_of_map ne, inv_mem⟩

/-- The generic fibre has at most `X` points: at most `X` complex points of `𝓜` lie over `𝓜.t`, the
point of affine space given by the algebraically independent free coordinates themselves. -/
theorem ncard_fiber_le : {z : 𝓜.Point | z ∘ 𝓜.base = 𝓜.t}.ncard ≤ X := by
  -- Their coordinates are conjugates of `ξ` over `ℚ(t)`, and `[ℚ(t, ξ) : ℚ(t)] ≤ X`.
  have count := finrank_adjoin_eq_ncard_orbit 𝓜.baseField Gal(ℂ/𝓜.baseField) 𝓜.ξ
  have conjugate (z : 𝓜.Point) (above : z ∘ 𝓜.base = 𝓜.t) :
      z ∘ 𝓜.coord ∈ MulAction.orbit Gal(ℂ/𝓜.baseField) 𝓜.ξ :=
    regularOff.exists_conjugate_eq_comp_coord 𝓜.finiteEtaleAway.etale above
  calc _ ≤ (MulAction.orbit Gal(ℂ/𝓜.baseField) 𝓜.ξ).ncard := ncard_le_ncard_of_injOn _ conjugate
        (fun _ hz _ hz' ↦ regularOff.point_ext 𝓜.isDiscriminant.ne (Eq.trans hz (Eq.symm hz')))
        (finite_of_ncard_pos (Module.finrank_pos.trans_eq count))
    _ ≤ X := count ▸ 𝓜.finrank_le

end SmallVarietyThrough

end Size
