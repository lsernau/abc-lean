import Lib.Definable.Descent
import Lib.MixedDomain.Reduction.Near
import New.Mixed.ThetaModel.Bounded
import Lib.MixedDomain.Model.Height
import New.Period.AlgebraicPoint.Height

/-!
# Points of small height detect the equations of a special subvariety

To find equations over `ℤ[ζ]` for the special subvarieties of a mixed Shimura variety, `Effective`
needs many algebraic points of small height on them. This file shows that there are enough: a form
of degree at most `N` vanishes on a special subvariety of complexity at most `N` once it vanishes at
its points of height at most `(N + 2) ^ c`, with `c` depending only on the model
(`ConstantsLE.mem_ideal_of_absLogHeight₁_le`). Here `M` is a mixed datum with points
`(y, v, s)`, the theta tower `𝒯` embeds the quotient by `Γ` with coordinates `θ`, and a subalgebra
`U` gives the special subvariety `Γ X_U`, whose *complexity* bounds integral generators of `U`.

Torsion points (`v`, `s` rational) are Zariski dense in `X_U`. Fix such `v`, `s` and move `y` inside
`X_U`: the form becomes a holomorphic function of polynomial growth. The points `y` of small degree
and height include translates of CM points that lie close to every point away from the cusps, and a
function with so dense zeros is zero by the maximum principle. Over such `y` the torsion points have
small height, whatever their order. Sizes are measured in a scale `σ` (`GrowthScale`), such as the
powers of `N + 2`. It has a second sequence `σ.dim` of bounds for exponents, which bounds the
constants of the model; `σ.DimAbsorbs f` says that `x ≤ σ.dim t` implies `f x ≤ σ.dim (t + 1)`.
-/

open Matrix MvPolynomial NumberField HermitianDatum SiegelSpace Set Size
open scoped Pointwise

/-! ### The pure case -/

/-- **Zeros at points of small degree and height suffice: the pure case.** Let `T` be a tower of
projective models of a pure Shimura variety with domain `D`. Let `U` be a rational subalgebra, with
special subdomain `D ∩ U_ℝ`. Let `f = O ((1 + ‖y‖) ^ σ s)` be holomorphic on `D` (`growthLE`). If
`f` vanishes at each point `y` of this subdomain whose image is defined over a number field `k`,
with `[k : ℚ]` and the height at most `σ (s + 236)` (`DegreeHeightLE`), it vanishes on all of it.
Here `σ s` also bounds `D.den U`, the denominator of the Killing-orthogonal projection onto `U`. The
bound `σ.dim s` for exponents bounds all constants of `T` in height estimates (`IsEffective`) and
the constant of a Siegel set whose translates cover `D` (`reduces`). By `hσ` each estimate costs a
bounded number of steps in `s`; `236` suffices for the degree and height of small CM points. -/
theorem HermitianDatum.CongruenceTower.IsEffective.eqOn_zero_of_degreeHeightLE {n}
    {D : HermitianDatum n}
    {T : D.CongruenceTower} {σ : GrowthScale} {s U f} (hT : T.IsEffective (σ.dim s))
    (hσ : σ.DimAbsorbs (2 ^ ·)) (reduces : D.SiegelSetCovers T.Γ (σ.dim s))
    (hU : U.IsSubalgebra) (den : D.den U ≤ σ s) (hf : f ∈ D.growthLE (σ s))
    (zero : ∀ y ∈ D.subdomain U, ∀ k, T.DegreeHeightLE k y (σ (s + 236)) → f y = 0) :
    EqOn f 0 (D.subdomain U) := by
  -- A small special point `γ y` has small degree and height, and `y` has the same image.
  have at_special (y) (hy : y ∈ D.subdomain U) (γ) (hγ : γ ∈ T.baseModel.Γ) (moved)
      (pointed : (D.recenter (γ • y) moved).IsSmallWithSpecialBasePoint (σ (s + 151))) :
        f y = 0 := by
    obtain ⟨k, small : T.DegreeHeightLE k (γ • y) (σ (s + 236))⟩ :=
      (hT.mono (by small)).exists_degreeHeightLE_of_special hσ (reduces.mono (by small)) pointed
    exact zero y hy k ⟨by simpa using small.act ⟨γ, hγ⟩⁻¹, small.finrank_le,
      (T.proportional_act hγ hy.1).absLogHeight_eq.ge.trans small.height_le⟩
  -- These `y` are a set of uniqueness for functions of this growth.
  exact reduces.eqOn_zero_subdomain_of_special hU den hT.sizeLE.toSizeLE hσ hf
    at_special

namespace PolarizedMixedDatum.ThetaTower

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {𝒯 : M.ThetaTower} {σ : GrowthScale} {s : ℕ} {p : M.Point}
  {U : LieSubalgebra ℚ (M.LieAlg ℚ)}

/-! ### Heights of torsion points -/

open Complex in
/-- The height of a torsion point of a fibre is bounded polynomially in terms of its base point,
whatever its order. Let the image of `y` in the pure Shimura variety be defined over a field `k` of
degree at most `σ s` and have height at most `σ s`. Then the point `(y, l, m)` over it, for rational
`l` and `m`, is algebraic of height at most `σ (s + 20)`. Here `σ.dim s ≤ σ s` are bounds with
`σ s ^ σ.dim s ≤ σ (s + 1)` (`GrowthScale`), and `σ.dim s` bounds the ranks, structure constants and
other constants of the model (`ConstantsLE`). -/
theorem ConstantsLE.absLogHeight_torsionPoint_le (bounded : 𝒯.ConstantsLE (σ.dim s)) {k y}
    (hy : 𝒯.pureTower.DegreeHeightLE k y (σ s)) (l m) :
    HasRatiosIn (algebraicClosure ℚ ℂ) (𝒯.θ (M.torsionPoint y l m)) ∧
      absLogHeight (𝒯.θ (M.torsionPoint y l m)) ≤ σ (s + 20) := by
  -- The local bounds for the theta coordinates `x` make them algebraic and bound their height.
  have := hy.finiteDimensional
  set x := M.unitaryCoord (M.torsionPoint y l m)
  have ne : x ≠ 0 := (M.proportional_unitaryCoord _).symm.ne_zero coord_ne_zero
  have degree :
      AbsoluteValue.arithmeticPlaces.DegreeLE (M.τ y).logThetaBound (M.τ y).heightDiffBound :=
    (degreeLE_heightDiffBound (hasAlgebraicModuli hy.1)).1
  have le (w : AbsoluteValue ℂ ℝ) (_ : w.IsPlace) (i) :
      w (x i) ≤ Real.exp ((M.τ y).logThetaBound w) := by
    -- It is a root of unity times a theta value at a torsion point, of canonical local height zero.
    let q := character ℚ i.1 m
    have phase : w (exp (2 * Real.pi * I * q)) = 1 :=
      map_eq_one_of_pow_eq_one w q.den_nz (isPrimitiveRoot_exp_rat q).pow_eq_one
    unfold x
    grw [unitaryCoord_torsionPoint, map_mul, phase, one_mul, apply_unitaryThetaVector_le,
      (IsTorsionPoint.intMulVec ⟨l, rfl⟩ _).canonicalLocalHeight_eq_zero, add_zero]
  have theta : HasRatiosIn (algebraicClosure ℚ ℂ) x :=
    fun i j => (degree.isAlgebraic_div le i j).isIntegral
  -- Add the height of `y`: the point has the coordinates `x ⊗ θ y`, up to a scalar.
  have pure : HasRatiosIn (algebraicClosure ℚ ℂ) (𝒯.pureTower.θ y) :=
    hy.hasRatiosIn.mono (le_algebraicClosure ℚ ℂ k)
  have same : Proportional (segreProduct x (𝒯.pureTower.θ y)) (𝒯.θ (M.torsionPoint y l m)) :=
    (M.proportional_unitaryCoord _).segreProduct .rfl
  refine ⟨(theta.segreProduct pure).of_proportional (f := id) same.symm,
    same.absLogHeight_eq.trans_le ?_⟩
  grw [absLogHeight_segreProduct theta pure ne (𝒯.pureTower.ne_zero y hy.mem),
    degree.absLogHeight_le le ne, heightDiffBound_le bounded.datum hy.1 hy.height_le, hy.height_le]
  small

/-! ### The mixed case -/

/-- **Zeros at points of small height suffice.** Let `S` be the preimage of a special subvariety,
given by a rational subalgebra spanned by integral vectors with entries at most `σ s`, and let `G`
be a form of degree at most `σ s` in the coordinates `θ`. Let `G` vanish at the vectors of the cone
over `S` whose coordinates are algebraic numbers, of any degree, of height at most `σ (s + 1000)`.
Then `G` vanishes on `S`.

Here `σ.dim s`, the bound of the scale for exponents, bounds the constants of the model
(`ConstantsLE`); by `hσ` it grows so fast that each estimate raises the index `s` by a bounded
amount. -/
theorem ConstantsLE.mem_ideal_of_absLogHeight₁_le (hσ : σ.DimAbsorbs (2 ^ ·))
    (bounded : 𝒯.ConstantsLE (σ.dim s)) {S} (hS : IsSpecialOfComplexityLE 𝒯.Γ S (σ s)) {G k}
    (hG : IsHomogeneous G k) (hk : k ≤ σ s)
    (zero : ∀ v ∈ 𝒯.model.cone S,
      (∀ i, IsAlgebraic ℚ (v i) ∧ absLogHeight₁ (v i) ≤ σ (s + 1000)) → eval v G = 0) :
    G ∈ 𝒯.model.ideal S := by
  suffices ∀ p ∈ S, eval (𝒯.θ p) G = 0 from hG.mem_vanishingIdeal_coneOver_iff.2 this
  -- Let `U` be small. Torsion points are Zariski dense in `X_U`, so treat them.
  obtain ⟨U, -, small : U.SpanSizeLE (σ s), rfl⟩ := hS
  rintro _ ⟨a, ha, x, hx, rfl⟩
  rw [← (proportional_θ_smul ha hx.1).eval_eq_zero_iff hG]
  refine (isHolomorphic_eval G).eq_zero_of_forall_torsionPoint hx.1
    (deligneGrading_mem_complexSpan hx)
    fun l m grading => ?_
  -- The grading element is constant along the flat section `z` through such a point. So over the
  -- pure part of `X_U` the section lies on `X_U`.
  let z (y) := M.torsionPoint y l m
  have z_mem {y} (hy : y ∈ M.pure.subdomain (purePart U)) : z y ∈ specialSubdomain U :=
    mem_specialSubdomain_iff.2 ⟨hy.1, hy.2, grading⟩
  -- Along it `G`, read in unitary coordinates `u`, is a function `f` of polynomial growth.
  let u (y) := segreProduct (M.unitaryCoord (z y)) (𝒯.pureTower.θ y)
  let f (y) := eval (u y) G
  have growth : f ∈ M.pure.growthLE (σ (s + 40)) :=
    growthLE_mono (show k * _ ≤ _ by small [bounded.datum.genus_le]) <| hG.eval_mem_graded fun i =>
      SetLike.mul_mem_graded (M.unitaryCoord_mem_growthLE _ _ i.1)
        (bounded.pure.mem_growthLE i.2)
  have same (y) : Proportional (u y) (𝒯.θ (z y)) :=
    (M.proportional_unitaryCoord _).segreProduct .rfl
  -- It vanishes at each `y` of small degree and height. Indeed the torsion point `z y` has small
  -- height, so the ratios `v` of its coordinates have.
  have at_low (y) (hy : y ∈ M.pure.subdomain (purePart U)) (K)
      (low : 𝒯.pureTower.DegreeHeightLE K y (σ (s + 276))) : f y = 0 := by
    obtain ⟨algebraic, height_le : absLogHeight (𝒯.θ (z y)) ≤ σ (s + 296)⟩ :=
      (bounded.mono (by small)).absLogHeight_torsionPoint_le low l m
    obtain ⟨j, ne⟩ := Function.ne_iff.1 (θ_ne_zero (z_mem hy).1)
    let v := (𝒯.θ (z y) · / 𝒯.θ (z y) j)
    have multiple : Proportional (𝒯.θ (z y)) v := .div ne
    refine (((same y).trans multiple).eval_eq_zero_iff hG).2 (zero v ?_ fun i => ?_)
    · exact ⟨z y, Zariski.subset_orbit (z_mem hy), multiple⟩
    · exact ⟨(algebraic i j).isAlgebraic, (algebraic.absLogHeight₁_div_le i j).trans (by small)⟩
  -- As the pure tower is effective, zeros `236` steps above the growth `σ (s + 40)` force `f = 0`.
  have den : M.pure.den (purePart U) ≤ σ (s + 20) := bounded.datum.den_purePart_le small
  have vanishes : EqOn f 0 (M.pure.subdomain (purePart U)) :=
    (bounded.pure.mono (by small)).eqOn_zero_of_degreeHeightLE hσ
      (bounded.siegelSetCovers.mono (by small)) isSubalgebra_purePart (den.trans (by small)) growth
      at_low
  exact ((same x.y).eval_eq_zero_iff hG).1 (vanishes ⟨hx.1, y_mem_realSpan_purePart hx⟩)

end PolarizedMixedDatum.ThetaTower
