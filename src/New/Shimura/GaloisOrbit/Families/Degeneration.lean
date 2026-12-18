import Lib.LinearAlgebra.Integral.SubringGL
import Lib.LinearAlgebra.Denominator.Projector
import Lib.LinearAlgebra.Spectrum.MinimalDegree
import New.Shimura.GaloisOrbit.UniformizedModel.DiscLifting
import New.Shimura.GaloisOrbit.Families.AlgebraicCover

/-!
# Degenerations of a family of pairs, and their monodromy quotients

The height bound of `Families.Main` moves a point `y = x false` and a conjugate `x true` together in
an algebraic family `R` (`FamilyThroughPair`: a covering `Y`, with deck group `G`, that maps twice
to `Pt`). This file defines the degenerations of the family and their monodromy. A *degeneration* is
a punctured disc, lifted to `Y`; let `λ ∈ G` be the turn about the puncture. There are two cases.
* `C.diagonal = true`: at the centre `y` meets a `Γ`-translate `y'` of the second point, as on a
  curve in `Y(m) × Y(m)` that crosses the diagonal.
* `C.diagonal = false`: `y` has no limit in `Pt`, as at a cusp; put `y' = y`.

So the *partner* `y'` is a translate of the point with index `C.diagonal`. For the monodromies
`ρ, ρ' : G → Γ` of `y` and `y'`, the *monodromy quotients* are the `ρ'(γ) ρ(λ) ^ k ρ(γ)⁻¹`, for
`γ ∈ G` and `k ≥ 0`. `ActsAsGaloisConjugation` compares them with the Galois action, for later
files. A point that extends over the puncture is holomorphic on the disc
(`isHolomorphicOn_of_extendsOverPuncture`), which `SmallMonodromy` needs for the maximum principle.

Main result, `Degeneration.exists_sub_mem_and_smul_sub_mem`, used in `Families.SubHodgeStructure`
and `Mixed.Dichotomy.DegenerationDescends`: let `K` be a continuous function, such as a Weil
operator, and `W` a closed subgroup such that `K y' - K (c y)` is constant modulo `W` on the family
for each quotient `c`; at the boundary let it lie in `W` at the given pair, and let `ρ(λ) ≠ 1`. Then
`K (c y) - K y ∈ W` for all `c`, and `K p - K y ∈ W` for some `p ≠ y`. If the points meet, the
difference tends to zero along a translate of the disc, so lies in `W` as well, and `1` is a
quotient. For `p` take `y'`, or `ρ(λ) y` at the boundary.
-/

open MvPolynomial Size Set Filter Topology Complex Metric Function.Periodic
open UpperHalfPlane hiding I

noncomputable section

namespace UniformizedModel.PairChart.FamilyThroughPair

variable {Pt : Type} [TopologicalSpace Pt] {M : UniformizedModel Pt}
  {x : Bool → Pt} {d X Z : ℕ} {C : M.PairChart x} {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z}
  (R : C.FamilyThroughPair 𝓜) {j : Bool} {f : ℂ → Pt}

/-- A punctured disc in the base of the family `R` of pairs of points, at whose centre the pair
degenerates. It is given by a holomorphic map from the upper half-plane to the family, the *branch*,
along which the affine coordinates of the two points are holomorphic functions of
`q = exp (2 π i u)` on the unit disc. At `q = 0` the two points coincide in projective space: off
the boundary if `C.diagonal` holds, and otherwise on it, like a point of a modular curve that tends
to a cusp. -/
structure Degeneration where
  /-- The branch, a map from the upper half-plane to the total space `Y` (not `R.branch`, which maps
  `Y` to the variety `𝓜`). -/
  branch : C(ℍ, R.Y)
  /-- The deck transformation `λ ∈ G` given by one turn around the puncture. -/
  localMonodromy : R.G
  /-- The affine coordinates `disc q j` of the point with index `j`, as functions of `q` on the unit
  disc (unrelated to the discriminant `𝓜.disc`). -/
  disc : ℂ → Bool → M.κ → ℂ
  isHolomorphicAt : ∀ u ∈ upperHalfPlaneSet, R.p.IsHolomorphicAt (branch ∘ ofComplex) u
  /-- One turn around the puncture acts by the local monodromy. -/
  vadd_one (u) : branch ((1 : ℝ) +ᵥ u) = localMonodromy • branch u
  differentiableOn (j : Bool) : DifferentiableOn ℂ (disc · j) (ball 0 1)
  /-- The affine coordinates along the branch are the values of `disc` off the centre. -/
  extendsOverPuncture (j : Bool) :
    ExtendsOverPuncture (disc · j) (M.ratio C.i₀ ∘ R.point j ∘ branch)
  /-- The two points coincide at the centre, off the boundary exactly in a diagonal chart. -/
  degenerates : C.IsDegenerate (disc 0)

variable {R}

/-! ### Along a degeneration

The member `R.basePoint` of the family is the given pair, with first point `x false`. -/

namespace Degeneration

variable (𝔡 : R.Degeneration)

/-- Let the first or second point (index `j`) along the branch be a continuous function `f` of
`q = exp (2 π i u)` on the unit disc. Then all `f q`, the centre included, lie in the chart
`θ_{i₀} ≠ 0`, and the extended affine coordinates `𝔡.disc q j` give their images in projective
space. -/
theorem θ_ne_zero_and_proportional (hf : ExtendsOverPuncture f (R.point j ∘ 𝔡.branch)) {q : ℂ}
    (mem : q ∈ ball 0 1) : M.θ (f q) C.i₀ ≠ 0 ∧ Proportional (M.θ (f q)) (𝔡.disc q j) := by
  -- We have `θ_c = θ_{i₀} (θ_c / θ_{i₀})` off the centre.
  let scaled (q) := M.θ (f q) C.i₀ • 𝔡.disc q j
  have off_centre : EqOn (M.θ ∘ f) scaled (ball 0 1 ∩ {0}ᶜ) := fun q hq ↦ by
    obtain ⟨u, rfl⟩ := exists_qParam_eq one_pos hq.1 hq.2
    simp only [scaled, Function.comp_apply, hf.apply_qParam, (𝔡.extendsOverPuncture j).apply_qParam]
    exact funext fun c ↦ (mul_div_cancel₀ _ (R.θ_ne_zero j _)).symm
  -- Both sides are continuous on the disc, in which the punctured disc is dense.
  have left : ContinuousOn (M.θ ∘ f) (ball 0 1) := (hf.comp M.continuous_θ).continuousOn
  have right : ContinuousOn scaled (ball 0 1) :=
    (continuousOn_pi.1 left _).smul (𝔡.extendsOverPuncture j).continuousOn
  have eq : M.θ (f q) = scaled q := off_centre.of_subset_closure left right inter_subset_left
    ((dense_compl_singleton 0).open_subset_closure_inter isOpen_ball) mem
  -- The factor is not zero, as the `θ_c` have no common zero.
  have ne : M.θ (f q) C.i₀ ≠ 0 := fun zero ↦ M.ne_zero _ (by simpa [scaled, zero] using eq)
  exact ⟨ne, .symm ⟨_, ne, eq⟩⟩

/-- **A point that extends over the puncture is holomorphic on the disc.** Let the first or second
point (index `j`) at the parameter `u` of the branch be `f (exp (2 π i u))`, for a map `f` that is
continuous on the unit disc, centre included (`ExtendsOverPuncture`). Then `f` is holomorphic on
the disc, since its coordinates `𝔡.disc` are. -/
theorem isHolomorphicOn_of_extendsOverPuncture
    (hf : ExtendsOverPuncture f (R.point j ∘ 𝔡.branch)) :
    IsProjectivelyHolomorphicOn M.θ f (ball 0 1) where
  continuousAt _ mem := hf.continuousOn.continuousAt (isOpen_ball.mem_nhds mem)
  exists_analyticAt _ mem :=
    have near := isOpen_ball.mem_nhds mem
    ⟨(𝔡.disc · j), (𝔡.differentiableOn j).analyticAt near,
      eventually_of_mem near fun _ mem ↦ (𝔡.θ_ne_zero_and_proportional hf mem).2⟩

/-- Along the branch the first or second point (index `j`) extends over the puncture, as a map to
`Pt`, if and only if the centre lies off the boundary, that is, the chart is diagonal. -/
theorem exists_extendsOverPuncture_iff (j : Bool) :
    (∃ f, ExtendsOverPuncture f (R.point j ∘ 𝔡.branch)) ↔ C.diagonal := by
  -- The two points have the same centre, so `C.diagonal` says that it lies off the boundary.
  have interior_iff : C.diagonal ↔ IsOffZeroLocus M.boundary (𝔡.disc 0 j) := by
    cases j <;> simpa [𝔡.degenerates.eq] using 𝔡.degenerates.diagonal_iff
  rw [interior_iff]
  constructor
  · -- The centre `f 0` of an extension has the coordinates `𝔡.disc 0 j`, which so lie in the cone
    -- over the image of `Pt`. This cone misses the boundary.
    rintro ⟨f, hf⟩
    have above : Proportional (M.θ (f 0)) (𝔡.disc 0 j) :=
      (𝔡.θ_ne_zero_and_proportional hf (mem_ball_self one_pos)).2
    exact M.isBoundary.isOffZeroLocus_of_mem ⟨f 0, trivial, above⟩
  · -- The affine coordinates of the point `y` extend to the disc. If its centre is interior, the
    -- disc lifts to `Pt`.
    intro interior
    let y := (R.point j).toContinuousMap.comp 𝔡.branch
    have above (u) : Proportional (M.θ (y u)) (M.ratio C.i₀ (y u)) := .div (R.θ_ne_zero j _)
    exact M.exists_extendsOverPuncture y.continuous (𝔡.extendsOverPuncture j) above interior

/-- In the case `C.diagonal`, where the family crosses the diagonal, both points of the family
extend from the punctured disc to the whole disc, and their values at `0` differ by an element of
`Γ`. -/
theorem exists_centre_eq_smul (diagonal : C.diagonal) : ∃ (a : M.Γ) (f : Bool → ℂ → Pt),
    (∀ j, ExtendsOverPuncture (f j) (R.point j ∘ 𝔡.branch)) ∧ f false 0 = a • f true 0 := by
  choose f hf using fun j ↦ (𝔡.exists_extendsOverPuncture_iff j).2 diagonal
  have centre (j) : Proportional (M.θ (f j 0)) (𝔡.disc 0 j) :=
    (𝔡.θ_ne_zero_and_proportional (hf j) (mem_ball_self one_pos)).2
  obtain ⟨a, meet⟩ := (M.isUniformization.proportional_iff ..).1
      ((centre true).trans (𝔡.degenerates.eq ▸ centre false).symm)
  exact ⟨a, f, hf, meet⟩

/-- The element of `Γ` that takes the centre of the second point to that of the first, in a diagonal
chart, so that the first point and the translate of the second, its `partner`, have one limit in
`Pt`. In a boundary chart, where the first point is its own partner, it is `1`. -/
def toPartner : M.Γ :=
  if diagonal : C.diagonal then (𝔡.exists_centre_eq_smul diagonal).choose else 1

/-- In a diagonal chart both points extend over the puncture, and `toPartner` takes the second
centre to the first. -/
theorem meets (diagonal : C.diagonal) :
    ∃ f : Bool → ℂ → Pt, (∀ j, ExtendsOverPuncture (f j) (R.point j ∘ 𝔡.branch)) ∧
      f false 0 = 𝔡.toPartner • f true 0 := by
  simpa only [toPartner, dite_eq_left diagonal] using (𝔡.exists_centre_eq_smul diagonal).choose_spec

theorem toPartner_eq_one (boundary : ¬ C.diagonal) : 𝔡.toPartner = 1 := dite_eq_right boundary

/-- On the strip `0 < im u < 4`, an annulus of the disc, the branch stays away from infinity and
from the zeros of the discriminant `Δ = 𝓜.disc`: at the point `ξ ∈ ℂ^d` of the base below it the
exhaustion `2 + ‖ξ‖ + |Δ(ξ)|⁻¹` is at most `2 ^ g` (`sublevelSet`). The height `4` lets the strip
hold the discs of radius `2` centred on `im u = 2`, whose inner halves reach from `u` to `u + 1`,
one turn further. -/
def ExhaustionLE (g : ℕ) : Prop := ∀ u : ℍ, u.im < 4 → R.p (𝔡.branch u) ∈ R.p.sublevelSet g

/-- The partner of the first point of the family: the second point translated so that both have
one limit along the branch (diagonal chart), or the first point itself (boundary chart). The flag
`C.diagonal` serves as the index of the point that is translated. -/
def partner : M.Lift R.toCover := (R.point C.diagonal).smul 𝔡.toPartner

/-- In a boundary chart the first point is its own partner. -/
theorem partner_eq (boundary : ¬ C.diagonal) : 𝔡.partner = R.point false := by
  simp [partner, Lift.smul, boundary, 𝔡.toPartner_eq_one]
  rfl

/-- The element `ρ(λ)` of `Γ` by which one turn around the puncture moves the first point. -/
abbrev turn : M.Γ := (R.point false).monodromy 𝔡.localMonodromy

/-- The *monodromy quotient* with index `(k, γ)`: the element `ρ'(γ) ρ(λ) ^ k ρ(γ)⁻¹` of `Γ`.
Here `ρ` and `ρ'` are the monodromies of the first point and of its `partner`, and `λ` is the local
monodromy. In a diagonal chart `ρ(λ) = 1`, so `k` plays no part, and the quotients `ρ'(γ) ρ(γ)⁻¹`
measure how the two monodromies differ. In a boundary chart `ρ' = ρ`, and they are the conjugates of
the powers of `ρ(λ)`; for a point of `Y(m)`, `m ≥ 3`, that tends to a cusp these are unipotent
matrices. -/
def monodromyQuotient : ℕ × R.G → M.Γ
  | (k, γ) => 𝔡.partner.monodromy γ * 𝔡.turn ^ k * ((R.point false).monodromy γ)⁻¹

/-- The deck transformation `γ` *acts as Galois conjugation*: the cover `Λ` cannot tell its
monodromy quotients from quotients that come from the Galois group on the cover `Λ'`. Precisely,
let `y = x false` be the first point of the given pair and `y'` its partner (the value of `partner`
at `R.basePoint`). Call `c ∈ Γ` Galois if an automorphism `τ` of `ℂ` takes `y` to `c⁻¹ y'`, together
with the coordinates of `Λ'`. For each number `k` of turns, `monodromyQuotient (k, γ)` has to lie in
the same left coset as some Galois monodromy quotient `c` modulo `Λ.group`, the subgroup of `Γ` that
fixes the coordinates of `Λ`.

In use `Λ` is the level structure modulo a fixed `2 ^ m`, so that agreement is a congruence modulo
`2 ^ m`, and `Λ'` is arbitrarily deep. Without a Galois degeneration few `γ` have the property
(`Families.GaloisDegeneration`), and `Families.FewBranches` deduces that few Puiseux expansions
imitate a ramified prime. Example: let `y` move to a cusp of a modular curve. If all of `Γ` is
Galois on `Λ'`, every `γ` has the property. If `y` is CM and `Λ'` is deep, a unipotent Galois
element is `1` modulo `2 ^ m`; so no `γ` has it, unless the turn is `1` modulo `2 ^ m`. -/
def ActsAsGaloisConjugation (Λ Λ' : M.Cover) (γ : R.G) : Prop :=
  ∀ k : ℕ, ∃ c ∈ range 𝔡.monodromyQuotient,
    (𝔡.monodromyQuotient (k, γ))⁻¹ * c ∈ Λ.group ∧
    ∃ τ : ℂ ≃+* ℂ, Λ'.IsConjugate τ (x false) (c⁻¹ • 𝔡.partner R.basePoint)

/-- Turning `n` times around the puncture acts by the `n`-th power of the local monodromy. -/
theorem vadd_natCast (n : ℕ) (u) :
    𝔡.branch ((n : ℝ) +ᵥ u) = 𝔡.localMonodromy ^ n • 𝔡.branch u := by
  simpa using Function.Semiconj.iterate_right 𝔡.vadd_one n u

/-- One turn around the puncture moves the first point by `turn`. -/
theorem point_vadd_one (u) :
    R.point false (𝔡.branch ((1 : ℝ) +ᵥ u)) = 𝔡.turn • R.point false (𝔡.branch u) := by
  rw [𝔡.vadd_one, Lift.map_smul]

/-- In a diagonal chart the local monodromy of the first point in `Γ` is trivial. -/
theorem turn_eq_one (diagonal : C.diagonal) : 𝔡.turn = 1 :=
  have ⟨_, hf⟩ := (𝔡.exists_extendsOverPuncture_iff false).2 diagonal
  M.monodromy_eq_one hf 𝔡.point_vadd_one

/-- In a diagonal chart the two points have limits `z j` along the translate `γ β` of the branch, in
the chart. The monodromy quotients for `γ` take the first limit to that of the partner. -/
theorem exists_tendsto_smul (diagonal : C.diagonal) (γ : R.G) : ∃ z : Bool → Pt,
    (∀ j, M.θ (z j) C.i₀ ≠ 0) ∧
    (∀ j, Tendsto (fun u ↦ R.point j (γ • 𝔡.branch u)) atImInfty (𝓝 (z j))) ∧
    ∀ k, 𝔡.monodromyQuotient (k, γ) • z false = 𝔡.toPartner • z true := by
  -- They are the translates of the centres on `β` by the monodromies of `γ`.
  obtain ⟨f, hf, centre⟩ := 𝔡.meets diagonal
  refine ⟨fun j ↦ (R.point j).monodromy γ • f j 0, fun j ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
  · exact θ_smul_ne_zero (𝔡.θ_ne_zero_and_proportional (hf j) (by simp)).1 _
  · simpa only [Lift.map_smul] using! ((hf j).comp (continuous_const_smul _)).tendsto
  · simp [monodromyQuotient, partner, 𝔡.turn_eq_one diagonal, diagonal, centre, mul_smul]

/-- The deck group permutes the monodromy quotients `c` by `c ↦ ρ'(δ) c ρ(δ)⁻¹`. -/
theorem monodromyQuotient_mul (k δ γ) : 𝔡.monodromyQuotient (k, δ * γ) =
    𝔡.partner.monodromy δ * 𝔡.monodromyQuotient (k, γ) * ((R.point false).monodromy δ)⁻¹ := by
  simp [monodromyQuotient, mul_assoc]

/-- In a boundary chart the monodromy quotients are the conjugates of the powers of the turn in the
monodromy group of the first point. -/
theorem monodromyQuotient_eq (boundary : ¬ C.diagonal) (k γ) :
    𝔡.monodromyQuotient (k, γ) = (R.point false).monodromy (γ * 𝔡.localMonodromy ^ k * γ⁻¹) := by
  simp [monodromyQuotient, 𝔡.partner_eq boundary]

/-! ### Functions modulo the monodromy quotients -/

section

variable {𝕜 ι : Type} [Field 𝕜] [Fintype ι] [DecidableEq ι] (ρ : M.Γ →* Matrix ι ι 𝕜)

/-- The *monodromy algebra*: the algebra that the matrices of the monodromy quotients generate in a
representation `ρ` of `Γ`. -/
abbrev monodromyAlgebra : Subalgebra 𝕜 (Matrix ι ι 𝕜) :=
  Algebra.adjoin 𝕜 (range (ρ ∘ 𝔡.monodromyQuotient))

open Matrix in
/-- Let `c` be a monodromy quotient (`monodromyQuotient`). Let `ρ'` be the
monodromy of the `partner` of the first point `z` of the family, and `ρ''` that of `c z`. Take the
matrices of the `ρ'(δ) ρ''(δ)⁻¹` in a representation `ρ` of `Γ`. Their span, which occurs in the
theorem of the fixed part for these two points, lies in the monodromy algebra. -/
theorem span_quotients_le (i) : Submodule.span 𝕜 (range fun δ ↦
      ρ (𝔡.partner.monodromy δ) *
        ρ (((R.point false).smul (𝔡.monodromyQuotient i)).monodromy δ⁻¹)) ≤
      (𝔡.monodromyAlgebra ρ).toSubmodule := by
  -- Each of them is a quotient of two generators of the algebra `A`.
  obtain ⟨k, γ⟩ := i
  let A := 𝔡.monodromyAlgebra ρ
  have mem (i) : ρ (𝔡.monodromyQuotient i) ∈ A := Algebra.subset_adjoin ⟨i, rfl⟩
  have quotient (δ) : 𝔡.partner.monodromy δ *
      ((R.point false).smul (𝔡.monodromyQuotient (k, γ))).monodromy δ⁻¹ =
      𝔡.monodromyQuotient (k, δ * γ) * (𝔡.monodromyQuotient (k, γ))⁻¹ := by
    simp [monodromyQuotient_mul, mul_assoc]
  have inverse : ρ (𝔡.monodromyQuotient (k, γ))⁻¹ ∈ A :=
    Algebra.adjoin_singleton_le (mem (k, γ)) (GeneralLinearGroup.inv_mem_adjoin (ρ.toHomUnits _))
  refine Submodule.span_le.2 (range_subset_iff.2 fun δ ↦ ?_)
  rw [← map_mul, quotient, map_mul]
  exact A.mul_mem (mem (k, δ * γ)) inverse

end

/-- **The monodromy quotients do not change `K y` modulo `W`.** Let `K` be a continuous function on
`Pt`, in use the Weil operator or the cocharacter of a Hodge structure, and `W` a closed subgroup of
its target. Each member of the family `R` is a pair of points of `Pt`. Let `z` be the first and `z'`
its `partner`: the translate of the second point with the same limit as `z` at the puncture, or `z`
itself if it has no limit (`¬ C.diagonal`).
For each monodromy quotient `c` let `K z' - K (c z)` be constant modulo `W` on the
family; for Hodge structures this is the theorem of the fixed part. If `z` has no limit, let the
monodromy `turn` about the puncture not be `1`, and let `K (c y) - K y ∈ W` at the given point
`y = x false`. Then `K p - K y ∈ W` for some point `p ≠ y`, and for each `p = c y`. -/
theorem exists_sub_mem_and_smul_sub_mem {E S : Type} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [SetLike S E] [AddSubgroupClass S E] {W : S}
    (isClosed : IsClosed (W : Set E)) {K : Pt → E} (continuous : Continuous K)
    (constant : ∀ i q q', K (𝔡.partner q) - K (𝔡.monodromyQuotient i • R.point false q) -
      (K (𝔡.partner q') - K (𝔡.monodromyQuotient i • R.point false q')) ∈ W)
    (boundary : ¬ C.diagonal →
      𝔡.turn ≠ 1 ∧ ∀ i, K (𝔡.monodromyQuotient i • x false) - K (x false) ∈ W) :
    (∃ p ≠ x false, K p - K (x false) ∈ W) ∧
      ∀ i, K (𝔡.monodromyQuotient i • x false) - K (x false) ∈ W := by
  set y := x false
  obtain not_diagonal | diagonal := em' C.diagonal
  · -- At the boundary the turn is a quotient, and it moves `y`, as `Γ` acts freely.
    obtain ⟨turn_ne, moved⟩ := boundary not_diagonal
    have turn_eq : 𝔡.monodromyQuotient (1, 1) = 𝔡.turn := by simp [monodromyQuotient]
    have ne : 𝔡.turn • y ≠ y := mt IsCancelSMul.eq_one_of_smul turn_ne
    exact ⟨⟨𝔡.turn • y, ne, by simpa only [turn_eq] using moved (1, 1)⟩, moved⟩
  -- If the two points meet, the constant is zero.
  let y' := 𝔡.toPartner • x true
  have zero (k γ) : K y' - K (𝔡.monodromyQuotient (k, γ) • y) ∈ W := by
    -- Along `γ β` the partner and the translate by `c` of the first point have one limit.
    let c := 𝔡.monodromyQuotient (k, γ)
    obtain ⟨z, -, centre, meet⟩ := 𝔡.exists_tendsto_smul diagonal γ
    have first : Tendsto (fun u ↦ c • R.point false (γ • 𝔡.branch u)) atImInfty (𝓝 (c • z false)) :=
      (centre false).const_smul c
    have second : Tendsto (fun u ↦ 𝔡.partner (γ • 𝔡.branch u)) atImInfty (𝓝 (c • z false)) := by
      simpa [partner, diagonal, c, meet] using (centre true).const_smul 𝔡.toPartner
    -- So the difference `D` tends to zero. It is constant modulo the closed subgroup `W`.
    let D (q) := K (𝔡.partner q) - K (c • R.point false q)
    have vanishes : Tendsto (fun u ↦ D (γ • 𝔡.branch u)) atImInfty (𝓝 0) := by
      simpa [D] using! ((continuous.tendsto _).comp second).sub ((continuous.tendsto _).comp first)
    have limit : D R.basePoint - 0 ∈ W := isClosed.mem_of_tendsto (tendsto_const_nhds.sub vanishes)
      (.of_forall fun _ ↦ constant (k, γ) R.basePoint _)
    simpa [D, partner, diagonal, R.point_base] using limit
  -- One quotient is `1`, and the two given points lie in different orbits of `Γ`.
  have partner_mem : K y' - K y ∈ W := by simpa [monodromyQuotient] using zero 0 1
  refine ⟨⟨y', C.smul_ne diagonal _, partner_mem⟩, fun (k, γ) ↦ ?_⟩
  simpa only [sub_sub_sub_cancel_left] using sub_mem partner_mem (zero k γ)

end Degeneration

end UniformizedModel.PairChart.FamilyThroughPair

