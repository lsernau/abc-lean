import New.Shimura.GaloisOrbit.UniformizedModel.Value
import Lib.Complex.LocalEmbedding
import Lib.Complex.Multivalued.Galois
import New.Shimura.GaloisOrbit.Families.SmallVarietyThrough

/-!
# Families of pairs of points through a given pair

This file defines the algebraic families in which the height bound of `Families.Main` moves a point
and a Galois conjugate of it together. Let `M` be a space `Pt` with a free action of `Γ` and
coordinates `θ` that embed `Γ\Pt` in projective space over `ℚ(ζ)` (`UniformizedModel`), and let
`x false`, `x true` be the first and second of two points of `Pt`. A chart `C` (`PairChart`) makes
the pair a point of affine space, and says whether the points are to meet off the boundary or on it.
Let `𝓜` be a variety of dimension `d` through this point, with degree and discriminant `Δ = 𝓜.disc`
of size `X`, on which the pair is generic up to size `Z` (`SmallVarietyThrough`). A family `R`
(`FamilyThroughPair`) is a diagram `Pt × Pt ← Y → 𝓜 → ℂ^d ∖ {Δ = 0}`, with the arrows `R.point`,
`R.branch` and `(· ∘ 𝓜.base)`. The last is a finite covering, and the composite `R.p` is the
universal covering of the base; `G` is the deck group of `Y` over `𝓜`. Example: a curve `𝓜` in
`Y(m) × Y(m)`, finite over a line, with the two lifts of its universal covering to `ℍ`. A
`Λ : M.Cover` is another thing: a finite cover of `Γ\Pt`, such as a level structure.

Each of the two points is a `Lift`: an equivariant map `Y → Pt` with its monodromy `G → Γ`. Main
estimate, `Lift.norm_θ_div_le_exhaustion_pow`: the ratios `θ_c / θ_c'` of a lift are bounded by a
power of the *exhaustion* `2 + ‖t‖ + |Δ(t)|⁻¹`, which measures how near the point `t` of the base is
to infinity and to `Δ = 0`. The reason is that `Δ` clears the poles of the coordinates and of their
inverses. `SmallMonodromy` uses it to keep the points of a family away from the boundary of `M`.
`SpreadingOut` constructs a family (`nonempty_familyThroughPair`).
-/

open MvPolynomial Size Set MulAction

noncomputable section

namespace UniformizedModel

variable {Pt : Type} [TopologicalSpace Pt] (M : UniformizedModel Pt) {d X Z : ℕ}

section

variable {κ : Type} {S : κ → ℂ} {𝓜 : SmallVarietyThrough S d X Z}

/-- A lift over a universal cover `π` of the complex points of the variety `𝓜` off its discriminant:
an equivariant map from the covering space to `Pt` whose image in projective space is given by
coordinates of `𝓜`. Each of the two points of a family (`FamilyThroughPair`) is one, and so are
their translates. -/
structure Lift (π : ComplexPoint.Cover 𝓜.base (𝓜.disc.map (Int.castRingHom AlgebraicNumber)))
    extends ContinuousMap π.Y Pt where
  /-- The homomorphism to `Γ` by which deck maps move the point. -/
  monodromy : π.group →* M.Γ
  map_smul : ∀ γ q, toContinuousMap (γ • q) = monodromy γ • toContinuousMap q
  /-- The coordinate of `𝓜` that goes with a coordinate `θ_c`. -/
  index : M.κ → κ
  /-- These coordinates of the point of `𝓜` below are homogeneous coordinates of the value. -/
  proportional : ∀ q, Proportional (M.θ (toContinuousMap q)) (π q ∘ 𝓜.coord ∘ index)

variable {π : ComplexPoint.Cover 𝓜.base (𝓜.disc.map (Int.castRingHom AlgebraicNumber))}

instance : CoeFun (M.Lift π) fun _ ↦ π.Y → Pt := ⟨(·.toContinuousMap)⟩

namespace Lift

variable {M} (f : M.Lift π)

/-- The translate of a lift by `a ∈ Γ`. Its monodromy is the conjugate by `a`, and the image in
projective space does not change. -/
abbrev smul (a : M.Γ) : M.Lift π where
  toContinuousMap := ⟨(a • f ·), f.continuous.const_smul a⟩
  monodromy := (MulAut.conj a).toMonoidHom.comp f.monodromy
  map_smul := by simp [f.map_smul, mul_smul]
  index := f.index
  proportional q :=
    ((M.isUniformization.proportional_iff ..).2 ⟨a, rfl⟩).symm.trans (f.proportional q)

/-- Let `c` be a map to the covering space that is holomorphic at the points of `Ω`. Its composite
with a lift is holomorphic on `Ω`, that is, continuous with locally analytic homogeneous
coordinates (`IsProjectivelyHolomorphicOn`): coordinates of `𝓜` serve. -/
theorem isHolomorphicOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}
    {c : E → π.Y} (hc : ∀ z ∈ Ω, π.p.IsHolomorphicAt c z) :
    IsProjectivelyHolomorphicOn M.θ (f ∘ c) Ω where
  continuousAt z hz := f.continuous.continuousAt.comp (hc z hz).continuousAt
  exists_analyticAt z hz :=
    ⟨_, (π.holomorphic_comp (𝓜.coord ∘ f.index)).analyticAt_comp (hc z hz),
      .of_forall fun z ↦ f.proportional (c z)⟩

variable [Fintype κ]

/-- A coordinate `θ_c` of a lift that is nonzero at one point is nonzero at all points, as it gives
a unit on `𝓜`. -/
theorem θ_ne_zero_of_ne_zero {q c} (ne : M.θ (f q) c ≠ 0) (q' : π.Y) : M.θ (f q') c ≠ 0 :=
  have unit : IsUnit (𝓜.coord (f.index c)) := 𝓜.isUnit_coord ((f.proportional q).apply_ne_zero ne)
  (f.proportional q').symm.apply_ne_zero (unit.map (π q')).ne_zero

/-- Some coordinate of a lift has no zero. -/
theorem exists_forall_θ_ne_zero : ∃ c, ∀ q, M.θ (f q) c ≠ 0 :=
  (Function.ne_iff.1 (M.ne_zero (f (Classical.arbitrary _)))).imp fun _ ↦ f.θ_ne_zero_of_ne_zero

end Lift

end

/-- A pair chart: an affine chart of projective space that contains the images of `x false` and
`x true`. In a *diagonal* chart the points have distinct images, and one asks where they meet off
the boundary. In a *boundary* chart they may have the same image, and one asks where they meet on
the boundary. On a modular curve the first finds the primes modulo which a point is congruent to a
conjugate, the second those at which it reduces to a cusp. -/
structure PairChart (x : Bool → Pt) where
  /-- The chart of projective space is `θ_{i₀} ≠ 0`. -/
  i₀ : M.κ
  /-- It is `true` if the pair is studied near the diagonal, and `false` near the boundary. As an
  index of the pair it also selects the point that is compared with the first: `x C.diagonal` is the
  second point in a diagonal chart and the first itself in a boundary chart. -/
  diagonal : Bool
  θ_ne_zero : ∀ j, M.θ (x j) i₀ ≠ 0
  /-- In a diagonal chart the two points lie in different orbits of `Γ`, so they have distinct
  images in projective space. -/
  smul_ne : diagonal → ∀ γ : M.Γ, γ • x true ≠ x false

namespace PairChart

variable {M} {x : Bool → Pt} (C : M.PairChart x)

/-- A pair `y` as a point of affine space, by its coordinates in the chart `θ_{i₀} ≠ 0`. The index
`(j, some c)` gives `θ_c / θ_{i₀}` at the point `y j`, and `(j, none)` the generator `ζ` of the
field of definition. It is read at the given pair `x` and at the members of a family through it. -/
def affinePoint (y : Bool → Pt) (p : Bool × Option M.κ) : ℂ :=
  p.2.elim M.ζ (M.ratio C.i₀ (y p.1))

/-- The pair of points with the affine coordinates `s false`, `s true` is degenerate: they coincide,
off the boundary if the chart is diagonal and on it otherwise. -/
structure IsDegenerate (s : Bool → M.κ → ℂ) : Prop where
  /-- The two points have the same coordinates. -/
  eq : s false = s true
  /-- The chart is diagonal if and only if one of the monomials that cut out the boundary is nonzero
  at the first point. -/
  diagonal_iff : C.diagonal ↔ IsOffZeroLocus M.boundary (s false)

/-- A family through the pair `x`: a universal cover `Y` of the complex points of the variety `𝓜`
off its discriminant, and two lifts `Y → Pt` of the coordinates of `𝓜` (`Lift`) that
take the given values at a base point. The points of `Y` are the *members* of the family. It
imitates the pull-back of the uniformisation `Pt × Pt → Γ\Pt × Γ\Pt` to a subvariety. The fields
inherited from `ComplexPoint.Cover` are the universal covering `p` of the base and the
surjective map `branch` to the points of `𝓜`, a continuous map over the base (not a Puiseux branch);
`group` consists of the deck maps that keep `branch`. -/
structure FamilyThroughPair (𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z) extends
    ComplexPoint.Cover 𝓜.base (𝓜.disc.map (Int.castRingHom AlgebraicNumber)) where
  /-- The two points of `Pt` that a member gives. -/
  point : Bool → M.Lift toCover
  /-- The member of the family that is the given pair. -/
  basePoint : toCover.Y
  point_base : ∀ j, point j basePoint = x j
  branch_base : toCover basePoint = 𝓜.point
  /-- The coordinates of the point of `𝓜` below are the affine coordinates of the two points. -/
  branch_coord : ∀ q i, toCover q (𝓜.coord i) = C.affinePoint (point · q) i

namespace FamilyThroughPair

variable {C} {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z} (R : C.FamilyThroughPair 𝓜)
  (Λ : M.Cover)

/-- The deck group of `Y` over `𝓜`. -/
abbrev G : Type := R.group

theorem discr_p : R.p.discr = 𝓜.disc.map (Int.castRingHom ℂ) :=
  R.discr_eq.trans ((map_map ..).trans congr(𝓜.disc.map $(RingHom.ext_int ..)))

theorem eval_discr (ξ : Fin d → ℂ) : eval ξ R.p.discr = aeval ξ 𝓜.disc := by
  simp [R.discr_p, eval_map, aeval_def]

/-- The affine coordinates of the two points of a member of the family. -/
abbrev coord (q : R.Y) : Bool × Option M.κ → ℂ := C.affinePoint (R.point · q)

/-- Deck maps do not change the affine coordinates of the two points. -/
theorem coord_smul (γ : R.G) (q : R.Y) : R.coord (γ • q) = R.coord q :=
  funext fun p => by simp only [affinePoint, Lift.map_smul, ratio_smul]

/-- All members of the family lie in the chart, as the given pair does. -/
theorem θ_ne_zero (j : Bool) (q : R.Y) : M.θ (R.point j q) C.i₀ ≠ 0 :=
  have base : M.θ (R.point j R.basePoint) C.i₀ ≠ 0 := by simpa [R.point_base] using C.θ_ne_zero j
  (R.point j).θ_ne_zero_of_ne_zero base q

/-- If an automorphism of `ℂ` carries the affine coordinates of one member to those of another, the
points of the two members are conjugate. -/
theorem isConjugate_point {τ : ℂ ≃+* ℂ} {q q' : R.Y} (carries : ∀ i, τ (R.coord q i) = R.coord q' i)
    (j : Bool) : M.IsConjugate τ (R.point j q) (R.point j q') :=
  isConjugate_of_map_ratio (R.θ_ne_zero j q) (carries (j, none)) fun c ↦ carries (j, some c)

/-- The coordinates of a member `q` on the cover `Λ` of the model (a finite cover given by finitely
many functions, such as a level structure): the affine coordinates of the two points, and the values
of the functions of `Λ` at them. -/
def coverCoordinates (q : R.Y) : (Bool × Option M.κ) ⊕ Bool × Λ.Index → ℂ :=
  Sum.elim (R.coord q) fun p => Λ.value C.i₀ (R.point p.1 q) p.2

/-- A map between index sets of `coverCoordinates`. It fixes the indices of the affine coordinates,
and at the point `j` of the pair it applies `u j` to the index of a function of the cover. It has
two uses. If the `u j` lie in `Λ.twists`, the self-maps of the indices that number the points of a
fibre, composing with it gives another point of `Λ × Λ` above the same pair. If they are `Sum.inl`,
it projects a point of a fibre product of covers to the first factor. -/
def reindex {A I J : Type} (u : Bool → I → J) : A ⊕ Bool × I → A ⊕ Bool × J :=
  Sum.map id fun p ↦ (p.1, u p.1 p.2)

/-- All coordinates of a member on the cover `Λ` are integral over its affine coordinates, and their
absolute values are bounded by a power of these that `Λ.size` controls
(`IsIntegralOfGrowth`). -/
theorem isIntegralOfGrowth_coverCoordinates (q : R.Y) (i) :
    IsIntegralOfGrowth Λ.size Λ.size (R.coord q) (R.coverCoordinates Λ q i) := by
  obtain i | ⟨j, a⟩ := i
  · exact (IsIntegralOfGrowth.self _ i).mono zero_le Λ.size_pos
  · exact (Λ.isIntegralOfGrowth_value (R.θ_ne_zero j q) a).of_range_subset
      (range_comp_subset_range (j, some ·) (R.coord q))

/-- The coordinates `t` of `𝓜` have, below `q`, the point of the base as their values. -/
theorem branch_comp_base (q : R.Y) : R.branch q ∘ 𝓜.base = R.p q := R.branch.apply_eq q

/-- The generic members: the members of the family that lie over the generic point of `𝓜`. This
point is the inclusion `𝓜.ring.val` of the coordinate ring in `ℂ`, so their coordinates are `𝓜.t`
and `𝓜.ξ` themselves (`GenericMember.p_eq`, `GenericMember.coord_eq`). -/
abbrev GenericMember : Type := {q : R.Y // R.branch q = 𝓜.ring.val}

theorem nonempty_genericMember : Nonempty R.GenericMember := nonempty_subtype.2 (R.surjective _)

variable {R} in
theorem GenericMember.p_eq (𝔮 : R.GenericMember) : R.p 𝔮 = 𝓜.t :=
  (R.branch_comp_base _).symm.trans congr($(𝔮.2) ∘ 𝓜.base)

variable {R} in
theorem GenericMember.coord_eq (𝔮 : R.GenericMember) : R.coord 𝔮 = 𝓜.ξ :=
  funext fun i ↦ (R.branch_coord _ i).symm.trans congr($(𝔮.2) (𝓜.coord i))

/-- The variety `𝓜` has at most `X` sheets over the base. As its points off the discriminant form
`Y / G`, the number of sheets is the index of `G` in the deck group of `Y` over the base. -/
theorem degree_le : R.group.index ≤ X := by
  -- The translates of `branch` have different values over `t` at a generic member `𝔮`.
  obtain ⟨𝔮⟩ := R.nonempty_genericMember
  have := ComplexPoint.finite_branch R.finiteEtale R.discr_eq
  have count := (ComplexPoint.bijOn_branch R.finiteEtale R.discr_eq 𝔮).ncard_eq
  calc R.group.index = (orbit _ R.branch).ncard := index_stabilizer ..
    _ ≤ {z : 𝓜.Point | z ∘ 𝓜.base = R.p 𝔮}.ncard :=
      (ncard_le_ncard (subset_univ _)).trans_eq count
    _ ≤ X := 𝔮.p_eq ▸ 𝓜.ncard_fiber_le

/-- Let the discriminant `Δ` clear the poles of a regular function `a` on `𝓜`: the product `Δ a` is
integral over `ℤ[t]` and at most `2 ^ X max(1, |t|) ^ X`. Then at each member of the family `a` is
at most the power `2 X + 1` of the exhaustion `H = 2 + ‖t‖ + |Δ(t)|⁻¹`. -/
theorem norm_branch_le {a : 𝓜.ring} (growth : IsIntegralOfGrowth X X 𝓜.t (aeval 𝓜.t 𝓜.disc * a))
    (q : R.Y) : ‖R.branch q a‖ ≤ R.p.discr.exhaustion (R.p q) ^ (2 * X + 1) := by
  -- The value of `Δ a` is not large, and the value `v` of `Δ` is not small.
  set H := R.p.discr.exhaustion (R.p q)
  have two_le : 2 ≤ H := R.p.discr.two_le_exhaustion _
  let Δ : 𝓜.ring := aeval 𝓜.base 𝓜.disc
  replace growth : IsIntegralOfGrowth X X 𝓜.base (Δ * a) :=
    .of_map (f := 𝓜.ring.val.toRingHom) Subtype.val_injective <| by
      simpa only [Δ, map_mul, RingHom.map_aeval] using! growth
  have above := R.branch_comp_base q
  have base_le : 1 + ‖R.branch q ∘ 𝓜.base‖ ≤ H := above ▸ R.p.discr.one_add_norm_le_exhaustion _
  have product_le : ‖R.branch q (Δ * a)‖ ≤ 2 ^ X * H ^ X :=
    growth.norm_map_le (R.branch q).toRingHom (by linarith)
      fun j ↦ (norm_le_pi_norm (R.branch q ∘ 𝓜.base) j).trans (by linarith)
  let v := eval (R.p q) R.p.discr
  have value : R.branch q Δ = v := by
    simp only [v, R.eval_discr, ← above]
    exact (R.branch q).toRingHom.map_aeval 𝓜.base _
  have v_ne : v ≠ 0 := R.p.eval_discr_ne_zero q
  have inv_le : ‖v‖⁻¹ ≤ H := R.p.discr.inv_norm_aeval_le_exhaustion _
  calc _ = ‖R.branch q (Δ * a)‖ * ‖v‖⁻¹ := by simp [value, field]
    _ ≤ H ^ X * H ^ X * H := by grw [product_le, inv_le, two_le]
    _ = _ := by ring

end FamilyThroughPair

end PairChart

/-- **Coordinates grow polynomially.** In a family over a variety of size `X` with discriminant `Δ`,
the ratio of any two homogeneous coordinates of a lift is at most the power `4 X + 2` of the
exhaustion `H = 2 + ‖t‖ + |Δ(t)|⁻¹` at the point `t` of the base. A coordinate that is zero at one
point is zero at all points, and a ratio with the denominator `0` is read as `0`. -/
theorem Lift.norm_θ_div_le_exhaustion_pow {M : UniformizedModel Pt} {x} {C : M.PairChart x}
    {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z} {R : C.FamilyThroughPair 𝓜}
    (f : M.Lift R.toCover) (q : R.Y) (c c') :
    ‖M.θ (f q) c / M.θ (f q) c'‖ ≤ R.p.discr.exhaustion (R.p q) ^ (4 * X + 2) := by
  -- It is a ratio of the coordinates `i`, `i'` of `𝓜`. If the second is not zero, it is a unit `u`,
  -- and the discriminant clears the poles of the first and of `u⁻¹`.
  set H := R.p.discr.exhaustion (R.p q)
  have two_le : 2 ≤ H := R.p.discr.two_le_exhaustion _
  let i := f.index c
  let i' := f.index c'
  have ratio : M.θ (f q) c / M.θ (f q) c' = R.branch q (𝓜.coord i) / R.branch q (𝓜.coord i') :=
    ((f.proportional q).div_eq c c').symm
  obtain zero | ne := eq_or_ne (R.branch q (𝓜.coord i')) 0
  · simp [ratio, zero, zero_le_two.trans two_le]
  obtain ⟨u, eq⟩ := 𝓜.isUnit_coord ne
  have inverse : (u⁻¹).1 = (𝓜.ξ i')⁻¹ := (map_units_inv 𝓜.ring.val u).trans (by rw [eq]; rfl)
  calc _ = ‖R.branch q (𝓜.coord i)‖ * ‖R.branch q u⁻¹.1‖ := by simp [ratio, eq, div_eq_mul_inv]
    _ ≤ H ^ (2 * X + 1) * H ^ (2 * X + 1) := by
      gcongr
      · exact R.norm_branch_le (𝓜.isDiscriminant.mul i) q
      · exact R.norm_branch_le (by simpa only [inverse] using 𝓜.isDiscriminant.mul_inv i') q
    _ = _ := by ring

end UniformizedModel

