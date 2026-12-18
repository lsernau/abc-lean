import New.Shimura.GaloisOrbit.Families.SpreadingOut

/-!
# A family of pairs lies on an algebraic cover

A family of pairs of points is built analytically, by uniformisation. This file shows that, with
level structures added, its members are complex points of one algebraic variety, so that the height
bound of `Families.Main` can compare monodromy with Galois action. Let `Γ\Pt` be a quotient in
projective space (`UniformizedModel`), and `Λ` a finite cover of it, given by functions `f_a` on
`Pt` (`Cover`), like `Y(N)` with the coordinates of the `N`-torsion points. The points of a fibre
have the coordinates `f_{u a}` for finitely many self-maps `u` of the indices, the *twists* (there,
the elements of `GL₂(ℤ / N)`); each `γ ∈ Γ` acts by one, `Λ.twist γ`. Let `R` be a family of pairs
over a variety `𝓜`, with simply connected total space `Y` (`FamilyThroughPair`). The *coordinates*
of `q ∈ Y` are those on `𝓜` and the `f_a` at its two points (`coverCoordinates`).

Main result, `exists_branch_comp_coord_eq`: let `V` be the variety over `ℚ̄` whose generic point has
the coordinates of a generic member of `Y` (`coverRing`). Then `R.branch : Y → 𝓜` factors as
`Y → V → 𝓜`, and the first map keeps the coordinates. As `V` is finite étale over the base
`ℂ^d ∖ {Δ = 0}` (`finiteEtaleAway`), there is a map `c : Y → V` over the base that
takes the generic member to the generic point. Where `c q` is generic, which is a dense set, its
coordinates are those of `q` up to twists, and there is no twist at the generic member. By the
uniqueness of lifts to `Λ` there is none anywhere. `CoverField`, `FewBranches` and
`DegeneratePlaces` use this.
-/

open MvPolynomial Size Set Filter Topology Ramification

namespace UniformizedModel.PairChart

variable {Pt : Type} [TopologicalSpace Pt] {M : UniformizedModel Pt}
  {x : Bool → Pt} {d X Z : ℕ} {C : M.PairChart x}

namespace FamilyThroughPair

variable {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z} (R : C.FamilyThroughPair 𝓜) (Λ : M.Cover)

/-! ### The coordinates of a member and their twists -/

/-- A deck map `γ` of the family changes the coordinates on the cover by the twists of its two
monodromy elements. -/
theorem coverCoordinates_smul (γ : R.G) (q) : R.coverCoordinates Λ (γ • q) =
    R.coverCoordinates Λ q ∘ reindex fun j ↦ Λ.twist ((R.point j).monodromy γ) := by
  ext (i | ⟨j, a⟩)
  · exact congrFun (R.coord_smul γ q) i
  · simp [coverCoordinates, reindex, Lift.map_smul, Λ.value_smul]

/-- If an automorphism of `ℂ` takes the affine coordinates of one member to those of another, it
does the same for the coordinates on the cover, up to a twist for each point. -/
theorem exists_comp_coverCoordinates_eq {τ : ℂ ≃+* ℂ} {q q'}
    (carries : ∀ i, τ (R.coord q i) = R.coord q' i) :
    ∃ u : Bool → Λ.twists,
      τ ∘ R.coverCoordinates Λ q = R.coverCoordinates Λ q' ∘ reindex fun j ↦ (u j).1 := by
  -- The `j`-th points of the two members are conjugate, so `τ` matches their values up to a twist.
  choose π mem twist using fun j ↦ Λ.exists_map_value (R.isConjugate_point carries j)
  use fun j ↦ ⟨π j, mem j⟩
  ext (i | ⟨j, a⟩)
  · exact carries i
  · show τ (Λ.value C.i₀ (R.point j q) a) = Λ.value C.i₀ (R.point j q') (π j a)
    exact twist j _ a

/-! ### The cover is étale over the family

Above a point that reduces off the boundary, distinct points of a fibre of `Λ` stay distinct modulo
places prime to an integer `Λ.N`, as for `Y(m n) → Y(m)` over `ℤ[1 / m n]`. So inertia at such
places cannot move the values of `Λ`, and level structures ramify only along the discriminant `Δ` of
`𝓜` and at the primes of `Λ.N`. From here on `𝔮` is a generic member of the family. -/

namespace GenericMember

variable {R} (𝔮 : R.GenericMember)

/-- The generic point `ξ` of `𝓜` is among the coordinates of a generic member. -/
theorem range_ξ_subset : range 𝓜.ξ ⊆ range (R.coverCoordinates Λ 𝔮) :=
  range_subset_iff.2 fun i ↦ ⟨.inl i, congrFun 𝔮.coord_eq i⟩

/-- **The cover is unramified off `Λ.N`.** Call numbers *unramified* over a set `A ⊆ ℂ`
(`IsUnramified`) if they are integral over `ℤ[A]` and inertia does not move them: at each valuation
ring that contains `A`, an automorphism of `ℂ` over `A` that fixes their residues fixes them. Let
the affine coordinates `ξ` of the generic member be unramified over `A`, let their inverses be
integral over `ℤ[A]`, and let `A` contain `1 / Λ.N`. Then `ξ` and the values of `Λ` at the two
points are unramified over `A`. -/
theorem isUnramified_coverCoordinates {A : Set ℂ} (model : IsUnramified A (range 𝓜.ξ))
    (inv_mem : ∀ i, (𝓜.ξ i)⁻¹ ∈ integralOver ℤ A) (N_mem : ((Λ.N : ℕ) : ℂ)⁻¹ ∈ A) :
    IsUnramified A (range (R.coverCoordinates Λ 𝔮)) := by
  -- The values are integral over the affine coordinates. Let `τ` fix `A` and all residues at
  -- `O ⊇ A`.
  rw [← 𝔮.coord_eq] at model inv_mem
  set q := 𝔮.1
  have integral (i) : R.coverCoordinates Λ q i ∈ integralOver ℤ A :=
    integralOver_le model.subset (R.isIntegralOfGrowth_coverCoordinates Λ q i).isIntegral
  refine ⟨range_subset_iff.2 integral, fun τ fixes O hO close ↦ ?_⟩
  replace close : ∀ i,
      O.valuation (τ (R.coverCoordinates Λ q i) - R.coverCoordinates Λ q i) < 1 :=
    forall_mem_range.1 close
  -- The coordinates and their inverses are integral, so the points reduce off the boundary.
  have ratios (j) : HasRatiosIn O (M.θ (R.point j q)) := fun c c' ↦ by
    rw [← div_div_div_cancel_right₀ (R.θ_ne_zero j q), div_eq_mul_inv]
    exact integralOver_subset hO (mul_mem (model.subset ⟨(j, some c), rfl⟩) (inv_mem (j, some c')))
  have off (j) : IsOffZeroLocus M.boundary (M.θ (R.point j q)) O :=
    (ratios j).isOffZeroLocus (M.isOffZeroLocus _)
  have N_unit : O.valuation (Λ.N : ℕ) = 1 :=
    O.valuation_eq_one_iff_isUnitIn.2 ⟨NeZero.ne _, natCast_mem .., hO N_mem⟩
  -- So `τ` fixes the two points, and the cover separates the points above them.
  have fixed : ∀ i, τ (R.coord q i) = R.coord q i := forall_mem_range.1 <|
    model.apply_eq τ fixes O hO (forall_mem_range.2 (close <| .inl ·))
  have conjugate (j) : Λ.IsConjugate τ (R.point j q) (R.point j q) :=
    Λ.isConjugate_of_valuation_sub_lt_one (R.isConjugate_point fixed j) (R.θ_ne_zero j q)
      (off j) N_unit (close <| .inr ⟨j, ·⟩)
  rintro _ ⟨i | ⟨j, a⟩, rfl⟩
  · exact fixed i
  · exact (conjugate j).map_value _ a

/-- The coordinate ring over `k`, off the discriminant, of the variety `V` whose generic point is
given by the coordinates of the generic member. This variety is a component of the pull-back of
`Λ × Λ` to `𝓜`. -/
noncomputable abbrev coverRing (k : Type) [Field k] [Algebra k ℂ] : Subalgebra k ℂ :=
  regularOff k 𝓜.t 𝓜.disc (R.coverCoordinates Λ 𝔮)

/-- **The cover is étale.** Let `k ⊆ ℂ` be algebraic over `ℚ`, such as `ℚ` or `ℚ̄`; so `Λ.N` is
invertible in `k`, and the base coordinates `t` are algebraically independent over `k`. The
coordinate ring of `V` off the discriminant `Δ` is finite and étale over `k[t, 1 / Δ]`. -/
theorem finiteEtaleAway (k : Type) [Field k] [Algebra k ℂ] [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] :
    Algebra.FiniteEtaleAway (regularOff.base : _ → 𝔮.coverRing Λ k)
      (𝓜.disc.map (Int.castRingHom k)) := by
  -- The ring `A = k[t, 1 / Δ]` contains `1 / N`, and the discriminant serves for the rest.
  let A := Algebra.adjoin k (coordinatesOff 𝓜.t 𝓜.disc)
  have N_mem : ((Λ.N : ℕ) : ℂ)⁻¹ ∈ A := by simpa using A.algebraMap_mem (Λ.N : ℕ)⁻¹
  have subset : coordinatesOff 𝓜.t 𝓜.disc ⊆ A := Algebra.subset_adjoin
  have model : IsUnramified A (range 𝓜.ξ) := 𝓜.isDiscriminant.isUnramified subset
  have inv_mem (i) : (𝓜.ξ i)⁻¹ ∈ integralOver ℤ (A : Set ℂ) :=
    𝓜.isDiscriminant.mem_integralOver subset (𝓜.isDiscriminant.mul_inv i)
  exact (𝔮.isUnramified_coverCoordinates Λ model inv_mem N_mem).finiteEtaleAway
    𝓜.isDiscriminant.ne (𝓜.algebraicIndependent.extendScalars k)

/-! ### The family and the points of the cover -/

/-- The regular functions on `𝓜` are regular on `V`. So restriction of complex points
(`ComplexPoint.restrict`) is the projection `V → 𝓜`. -/
theorem ring_le_coverRing : 𝓜.ring ≤ 𝔮.coverRing Λ AlgebraicNumber :=
  Algebra.adjoin_mono (union_subset_union_right _ (𝔮.range_ξ_subset Λ))

/-- **The family maps to the algebraic cover.** Let `V` be the variety over `ℚ̄` whose generic point
has the coordinates of the generic member of the family on the cover `Λ` (`coverRing`). There is a
continuous map `c` from the family to the complex points of `V`, over the base and onto, that lifts
the map to `𝓜`. The values of the coordinate functions of `V` (`regularOff.coord`) at `c q` are the
coordinates of `q` on `Λ`. -/
theorem exists_branch_comp_coord_eq :
    ∃ c : R.p.Branch (𝔮.finiteEtaleAway Λ AlgebraicNumber).etale.domain, Function.Surjective c ∧
      ComplexPoint.restrict (𝔮.ring_le_coverRing Λ) ∘ c = R.branch ∧
        ∀ q, c q ∘ regularOff.coord = R.coverCoordinates Λ q := by
  -- Let `c` be the map over the base that takes the generic member to the generic point.
  have etale := 𝔮.finiteEtaleAway Λ AlgebraicNumber
  obtain ⟨c, -, start : c 𝔮 = Subalgebra.val _⟩ :=
    (ComplexPoint.bijOn_branch etale R.discr_eq 𝔮).surjOn (a := Subalgebra.val _)
      𝔮.p_eq.symm
  have generic (i) : c 𝔮 (regularOff.coord i) = R.coverCoordinates Λ 𝔮 i := by
    rw [start]
    rfl
  -- The projection `c'` of `c` to `𝓜` agrees with `R.branch` at the generic member, so everywhere.
  let projection := ComplexPoint.restrict (𝔮.ring_le_coverRing Λ)
  let c' : R.p.Branch R.finiteEtale.etale.domain := ⟨projection.comp c.1, c.2⟩
  have same : projection (c 𝔮) = R.branch 𝔮 := by
    rw [start, 𝔮.2]
    rfl
  have above : c' = R.branch := UniversalCover.Branch.eq_of_apply_eq same
  have affine (q i) : c q (regularOff.coord (.inl i)) = R.coord q i := calc
    _ = c' q (𝓜.coord i) := congrArg (c q) (Subtype.ext (congrFun 𝔮.coord_eq i))
    _ = R.coord q i := by rw [above, R.branch_coord]
  -- Where `c q` is generic, it is an automorphism `τ` of `ℂ`. So its other coordinates `f j q` are
  -- the values at the two points, up to twists.
  let f (j q a) := c q (regularOff.coord (.inr (j, a)))
  have twisted (j q) (injective : Function.Injective (c q)) :
      ∃ π : Λ.twists, f j q = Λ.value C.i₀ (R.point j q) ∘ π.1 := by
    obtain ⟨τ, eq : ∀ a, τ a.1 = c q a⟩ := ComplexPoint.exists_algEquiv injective
    replace eq (i) : τ (R.coverCoordinates Λ 𝔮 i) = c q (regularOff.coord i) :=
      eq (regularOff.coord i)
    obtain ⟨u, moves : τ ∘ _ = R.coverCoordinates Λ q ∘ reindex fun j ↦ (u j).1⟩ :=
      R.exists_comp_coverCoordinates_eq Λ (τ := τ) fun i ↦ (eq (.inl i)).trans (affine q i)
    exact ⟨u j, funext fun a ↦ (eq _).symm.trans (congrFun moves (.inr (j, a)))⟩
  -- Such `q` are dense, and there is no twist at the generic member. So there is none anywhere.
  have dense : Dense (c ⁻¹' {z | Function.Injective z}) :=
    ComplexPoint.dense_injective.preimage c.isLocalHomeomorph.isOpenMap
  have continuous (j) : Continuous (f j) :=
    continuous_pi fun _ ↦ (ComplexPoint.continuous_apply _).comp c.1.continuous
  have untwisted (j) : f j 𝔮 = Λ.value C.i₀ (R.point j 𝔮) :=
    funext fun a ↦ generic (.inr (j, a))
  have values (j) : ∀ q, f j q = Λ.value C.i₀ (R.point j q) :=
    Λ.eq_value_of_dense (R.point j).continuous (continuous j) (R.θ_ne_zero j)
      (dense.mono fun q hq ↦ mem_iUnion.2 (twisted j q hq)) (untwisted j)
  refine ⟨c, ComplexPoint.surjective_branch etale R.discr_eq c, congr(⇑$above), fun q ↦ ?_⟩
  ext (i | ⟨j, a⟩)
  · exact affine q i
  · exact congrFun (values j q) a

/-- The coordinates of the generic member on the variety `𝓜` and on the cover `Λ` are regular off
the discriminant. -/
theorem coverCoordinates_mem_integralOver (i) :
    R.coverCoordinates Λ 𝔮 i ∈ integralOver ℤ (coordinatesOff 𝓜.t 𝓜.disc) :=
  integralOver_le (𝔮.coord_eq ▸ range_subset_iff.2 𝓜.ξ_mem_integralOver)
    (R.isIntegralOfGrowth_coverCoordinates Λ _ i).isIntegral

end GenericMember

/-- **The given pair is a specialisation of a generic member.** The variety `𝓜` comes with a place
of `ℂ` over `ℚ̄` with complex values (`𝓜.place`), which takes the coordinates `𝓜.ξ` of its generic
point to those of the pair `x`; `toSpecialization` is the value at this place. There is a member `𝔮`
of the family over the generic point (`GenericMember`) whose coordinates on the cover `Λ`
(`coverCoordinates`) have as values those of the member `R.basePoint`, which is the pair `x`. -/
theorem exists_toSpecialization_eq : ∃ 𝔮 : R.GenericMember, ∀ i,
    𝓜.place.toSpecialization (R.coverCoordinates Λ 𝔮 i) = R.coverCoordinates Λ R.basePoint i := by
  -- Take any generic member `𝔮`. The place is a point of its cover, so a member `q`. Some `γ q` is
  -- the given pair.
  obtain ⟨𝔮⟩ := R.nonempty_genericMember
  obtain ⟨c, onto, above, c_eq⟩ := 𝔮.exists_branch_comp_coord_eq Λ
  obtain ⟨q, place⟩ := onto (𝓜.pointOn (𝔮.coverCoordinates_mem_integralOver Λ))
  have below : R.branch q = 𝓜.point :=
    calc R.branch q = ComplexPoint.restrict (𝔮.ring_le_coverRing Λ) (c q) := (congrFun above q).symm
      _ = 𝓜.point := place ▸ rfl
  obtain ⟨γ, translate : γ • q = R.basePoint⟩ :=
    R.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 (R.branch_base.trans below.symm)
  -- The member `γ 𝔮` is generic. The coordinates of `q` are the values of the place at those of
  -- `𝔮`, and `γ` twists both sides alike.
  have generic : R.branch (γ • 𝔮.1) = 𝓜.ring.val :=
    (R.isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨γ, rfl⟩).trans 𝔮.2
  refine ⟨⟨_, generic⟩, fun i ↦ ?_⟩
  rw [← translate, R.coverCoordinates_smul, R.coverCoordinates_smul, ← c_eq q, place]
  rfl

end FamilyThroughPair

end UniformizedModel.PairChart
