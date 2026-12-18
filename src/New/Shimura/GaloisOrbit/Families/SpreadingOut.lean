import New.Shimura.GaloisOrbit.Families.FamilyThroughPair
import New.Shimura.GaloisOrbit.UniformizedModel.DiscLifting

/-!
# Spreading out a pair of points in a family

This file constructs the family, over `ℂ`, in which the step "Dichotomy" deforms two given points.
Let `M` be a uniformised model: a connected space `Pt` with a freely acting group `Γ` and
coordinates `θ` that embed `Γ \ Pt` in projective space, such as a Shimura variety. Let `x` be a
pair of points in an affine chart `C`, and `𝓜` a variety through its affine coordinates, finite
étale over affine space off a discriminant, whose generic point `ξ` satisfies all equations of size
`Z` of the pair (`SmallVarietyThrough`; size bounds the degree and the logarithm of the
coefficients).

Main result (`PairChart.nonempty_familyThroughPair`): let equations and inequations of size `b`
describe the image of `θ`, and let `Z` be far above `b`. Then the universal covering of `𝓜` off the
discriminant has two equivariant maps to `Pt` that pass through `x`. The reason is that `𝓜` lies in
the closure of each constructible set of size `b` that contains the given point
(`mem_closure_of_isSmallConstructible`). It stays off the boundary, because the nonzero coordinates
are units off the discriminant. So it maps continuously to `(Γ \ Pt)²`, and this map lifts to the
universal covering.
-/

open Size Set

/-! ### Small conditions on the given point hold on the variety

A polynomial has *size* `b` if its degree is at most `b` and its `ℓ¹`-norm at most `2 ^ b`, and a
number has size `b` if it is a root of a nonzero integer polynomial of that size (`smallPolyRoots b
∅`). A set is *constructible of size* `b` if it is given by equations and inequations of that size
in the coordinates and these numbers (`IsSmallConstructible`).

In this file `Z` is far above `b` (`large`). There are at most `b · 2 ^ n` numbers of size
`b`, for `n = (b + 2) (b + 1)`. As the bound `σ.dim` for numbers of variables doubles at each step
of the scale `σ`, they can serve as variables at the level `b + n`. Adding them to `ξ` costs `11`
more.
-/

variable {d X Z b : ℕ} {σ : GrowthScale}

namespace Size.SmallVarietyThrough

variable {κ ι : Type} {S : κ → ℂ} {A : Set (ι → ℂ)} {f : ι → κ} (𝓜 : SmallVarietyThrough S d X Z)
  (large : σ (b + (b + 2) * (b + 1) + 11) ≤ Z)
include large

/-- **The generic point lies in each small constructible set that contains `S`.** Let `𝓜` be a
variety through `S`, on which `S` satisfies no further equation of size
`Z ≥ σ (b + (b + 2) (b + 1) + 11)`. Let `A` be given by equations and inequations of size `b` in the
coordinates that `f` selects. If `S` satisfies them, so does the generic point `ξ` of `𝓜`. -/
theorem generic_mem_of_isSmallConstructible (hA : IsSmallConstructible b A) (mem : S ∘ f ∈ A) :
    𝓜.ξ ∘ f ∈ A := by
  -- The specialization `π` sends `ξ` to `S`, fixes the numbers `N` of size `b`, and creates no
  -- small relation.
  let π := 𝓜.place.toSpecialization
  set N := smallPolyRoots b (∅ : Set ℂ)
  set n := (b + 2) * (b + 1)
  -- The numbers are few: there are at most `2 ^ n` polynomials, each with at most `b` roots.
  obtain ⟨finite : N.Finite, count : N.ncard ≤ (smallUnivariatePolys b ∅).ncard * b⟩ :=
    ncard_smallPolyRoots_le_mul (R := ℂ) finite_empty
  have polys : (smallUnivariatePolys b (∅ : Set ℂ)).ncard ≤ 2 ^ n := by
    grw [(ncard_smallPolyValues_le (by simp)).2]
    simp [n]
  have hb : b ≤ σ.dim b := σ.le_dim_of_le_add_two le_self_add
  have few : N.ncard ≤ σ.dim (b + n) :=
    calc N.ncard ≤ 2 ^ n * b := by grw [count, polys]
      _ ≤ σ.dim (b + n) := GrowthScale.two_pow_mul_le_dim hb n
  -- So `π`, generic up to size `σ (b + n + 11)` on `ξ`, stays generic when `N` is added.
  have b_le : b ≤ σ (b + n) := GrowthScale.le_size_of_le_dim hb le_self_add
  have on_ξ : π.IsGenericUpTo (σ (b + n + 11)) (range 𝓜.ξ) :=
    𝓜.isGenericUpTo.mono (large.trans le_self_add) subset_union_right
  have on_union : π.IsGenericUpTo (σ (b + n + 1)) (range 𝓜.ξ ∪ N) :=
    on_ξ.union finite (by small) (smallPolyRoots_mono (by small) (empty_subset _))
  have alike : SameSmallRelations b (graphOn π (range 𝓜.ξ ∪ N)) :=
    on_union.sameSmallRelations.mono b_le subset_rfl
  -- The pairs `(a, a)` and `(S i, ξ i)` are pairs `(π z, z)`. So `S` and `ξ` have the same
  -- equations over `N`, and these decide membership in `A`.
  have fixes (a) (ha : a ∈ N) : π a = a :=
    𝓜.place.toSpecialization_algebraMap ⟨a, smallPolyRoots_subset_algebraicClosure ha⟩
  have on_graph :
      graphOn id N ∪ pairs (S ∘ f) (𝓜.ξ ∘ f) ⊆ Prod.swap '' graphOn π (range 𝓜.ξ ∪ N) := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨(a, π a), ⟨a, .inr ha, rfl⟩, by simp [fixes a ha]⟩
    · exact ⟨_, ⟨𝓜.ξ (f i), by simp, rfl⟩, by simp [π, 𝓜.toSpecialization_ξ]⟩
  exact hA _ _ (alike.swap.mono le_rfl on_graph) mem

variable [Fintype κ]

/-- **The variety lies in the closure of each small constructible set that contains `S`.** If the
coordinates of `S` that `f` selects lie in a constructible set `A` of size `b`, then those of each
point `z` of the variety lie in the closure of `A`. -/
theorem mem_closure_of_isSmallConstructible (hA : IsSmallConstructible b A) (mem : S ∘ f ∈ A)
    (z : 𝓜.Point) : z ∘ 𝓜.coord ∘ f ∈ closure A := by
  -- The conjugates of `ξ` over `ℚ̄` keep its equations, and they are dense in the variety.
  have conjugates (τ : Gal(ℂ/AlgebraicNumber)) : τ ∘ 𝓜.ξ ∘ f ∈ A :=
    hA.ringHom_comp_mem τ (fun a ha ↦ τ.commutes ⟨a, smallPolyRoots_subset_algebraicClosure ha⟩)
      (𝓜.generic_mem_of_isSmallConstructible large hA mem)
  have continuous : Continuous fun z : 𝓜.Point ↦ z ∘ 𝓜.coord ∘ f :=
    continuous_pi fun _ ↦ ComplexPoint.continuous_apply _
  exact (map_mem_closure continuous (ComplexPoint.denseRange_conjugate _ z)
    (forall_mem_range.2 conjugates) :)

/-- If a coordinate of `S` is a number `a` of size `b`, that coordinate is constant on the variety.
-/
theorem apply_coord_eq (pos : 0 < b) {i a} (small : a ∈ smallPolyRoots b ∅) (eq : S i = a)
    (z : 𝓜.Point) : z (𝓜.coord i) = a :=
  have constructible : IsSmallConstructible b {v : κ → ℂ | v i = a} := fun _ _ alike ↦
    (alike.eq_iff_eq (.inr ⟨i, rfl⟩) (.inl ⟨a, small, rfl⟩) pos).1
  have closed : IsClosed {v : κ → ℂ | v i = a} := isClosed_eq (by fun_prop) (by fun_prop)
  closed.closure_subset <|
    𝓜.mem_closure_of_isSmallConstructible large constructible (f := id) eq z

end Size.SmallVarietyThrough

/-! ### The family over a small variety -/

namespace UniformizedModel.PairChart

variable {Pt : Type} [TopologicalSpace Pt] {M : UniformizedModel Pt} {x : Bool → Pt}
  {C : M.PairChart x} (𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z)
  (equations : M.HasEquationsOfSize b) (large : σ (b + (b + 2) * (b + 1) + 11) ≤ Z)
include equations large

/-- **The points of the variety come from pairs of points of the model.** Let equations and
inequations of size `b` describe the image of `Γ \ Pt` in projective space (`equations`). Let `𝓜` be
a variety that contains the pair `x`, and on which the pair satisfies no further equation of the far
larger size `Z` (`large`). Each point `z` of `𝓜` off its discriminant is a pair of points of
projective space, and the `j`-th of them lies in the image: its homogeneous coordinates lie in the
cone over it. -/
theorem mem_coneOver (z : 𝓜.Point) (j : Bool) : z ∘ 𝓜.coord ∘ (j, some ·) ∈ coneOver M.θ univ := by
  have given : C.affinePoint x ∘ (j, some ·) ∈ coneOver M.θ univ :=
    ⟨x j, trivial, .div (C.θ_ne_zero j)⟩
  -- A coordinate that is not zero at the given point is a unit, so `z` lies off the boundary.
  have interior : IsOffZeroLocus M.boundary fun c ↦ z (𝓜.coord (j, some c)) :=
    M.isBoundary.isOffZeroLocus_of_forall given fun c ne ↦
      ((𝓜.isUnit_coord ((congrFun 𝓜.point_comp_coord _).trans_ne ne)).map z).ne_zero
  -- It lies in the closure of the cone, which is closed off the boundary.
  exact M.mem_coneOver_of_mem_closure interior
    (𝓜.mem_closure_of_isSmallConstructible large equations.isSmallConstructible given z)

/-- **Spreading out.** Let `𝓜` be a variety through the affine coordinates of two points `x` of the
model. Let equations and inequations of size `b` describe the image of the model (`equations`), and
let `x` be generic on `𝓜` up to a size `Z` far above `b` (`large`). Then the points of `𝓜` off
its discriminant lift to a connected family of pairs of points that contains `x`.
-/
theorem nonempty_familyThroughPair : Nonempty (C.FamilyThroughPair 𝓜) := by
  -- Take a universal cover `π` of `𝓜` and a point above the given pair, and lift to `Pt`.
  obtain ⟨π⟩ := ComplexPoint.nonempty_cover 𝓜.finiteEtaleAway
  obtain ⟨basePoint, branch_base⟩ := π.surjective 𝓜.point
  -- Here `g j q` is the `j`-th point of projective space below `q`.
  let g (j : Bool) (q : π.Y) : M.κ → ℂ := (π q ∘ 𝓜.coord) ∘ (j, some ·)
  have start (j) : Proportional (M.θ (x j)) (g j basePoint) := by
    unfold g
    rw [branch_base, 𝓜.point_comp_coord]
    exact .div (C.θ_ne_zero j)
  have continuous (j) : Continuous (g j) := (π.holomorphic_comp (𝓜.coord ⟨j, some ·⟩)).continuous
  have lift (j) : ∃ (point : C(π.Y, Pt)) (ρ : π.group →* M.Γ), point basePoint = x j ∧
      (∀ γ q, point (γ • q) = ρ γ • point q) ∧ ∀ q, Proportional (M.θ (point q)) (g j q) :=
    M.isUniformization.exists_equivariant_lift (continuous j) (by simp [g])
      (fun q ↦ mem_coneOver 𝓜 equations large (π q) j) (start j)
  choose point monodromy point_base map_smul above using lift
  -- The coordinates `ζ` and `1` are constant on `𝓜`. So `g` lists the affine coordinates of the
  -- lifts.
  have pos := equations.pos
  have ζ_eq (j q) : π q (𝓜.coord (j, none)) = M.ζ :=
    𝓜.apply_coord_eq large pos equations.ζ_mem_smallPolyRoots rfl (π q)
  have one : 1 ∈ smallPolyRoots b (∅ : Set ℂ) :=
    mem_smallPolyRoots_of_pow_eq_one one_pos pos (one_pow 1)
  have chart (j q) : g j q C.i₀ = 1 :=
    𝓜.apply_coord_eq large pos (i := (j, some C.i₀)) one (div_self (C.θ_ne_zero j)) (π q)
  have affine (j q c) : g j q c = M.ratio C.i₀ (point j q) c := by
    simpa [ratio, chart] using (above j q).div_eq c C.i₀
  exact .intro
    { basePoint, point_base, branch_base
      toCover := π
      point j :=
        { toContinuousMap := point j
          monodromy := monodromy j
          map_smul := map_smul j
          index := (j, some ·)
          proportional := above j }
      branch_coord
        | q, (j, none) => ζ_eq j q
        | q, (j, some c) => affine j q c }

end UniformizedModel.PairChart
