import Lib.Abelian.LogGroup.UenoFibration
import New.Faltings.Cosets.UenoForms
import New.GeneralType.BigPairs.DimensionInduction

/-!
# Height of the points off the infinite cosets of a subvariety

This file proves the core of the first height bound in `Main`: a point of a subvariety of a
commutative group variety satisfies a height bound unless it lies on a coset of an infinite subgroup
inside the subvariety. The cotangent spaces of the group must be spanned by invariant forms with
logarithmic poles (`GroupWithLogForms`), as for abelian varieties and tori. Unlike `Coset`, the file
needs no bound on the group law or on the invariant forms, and the forms need not be closed. The
ground field is a number field `F`, and the glossary is in `UenoForms`. By
`CutsOutSubvariety.absLogHeight_le`, if the coefficients of the equations have height at most `H`,
the height of the point is linear in `H`, `∑ log N v` over its boundary primes, and the error term.

The point is generic up to a high level on a small subvariety `Y`. Unless `Y` is a point, it is no
coset, so its tangent space, translated to the origin, is not constant. The coordinates of this
space are ratios of wedges of invariant forms, such as `ω₂ / ω₁` on a curve in its Jacobian.
Whatever their size, these wedges are combinations of small forms with logarithmic poles, so some
ratio of small forms is not constant. If the point is high, the short tangent theorem gives it one
more equation with coefficients of smaller height, for instance the one that fixes the value of this
ratio. This lowers the dimension, and induction ends the proof
(`New.GeneralType.BigPairs.DimensionInduction`).
-/

open MvPolynomial NumberField IsDedekindDomain Set Function Size FunctionField

variable {F ι : Type} [Field F] [NumberField F] {σ : GrowthScale} {r s : ℕ} {H : ℝ}

namespace Faltings.GroupWithLogForms

/-- **The Gauss map is a function of ratios of small forms.** Let `X` be an affine model of a
function field `L / F`: generators `X.x`, here coordinates of a point `P ∈ G(L)`, with equations of
size `𝒮 s = ack 5 s` over a transcendence basis `X.parameters` and constants `𝔠` (`IsSmallModel`).
Let `D` be a basis of vector fields dual to some of the invariant forms. Then the value
`G.logDeriv P (D j) a` of the `a`-th form on `D j` lies in the field generated over `F` by the
ratios of pluricanonical forms with logarithmic poles on the boundary and size bounded in terms of
`s` (`tensorRatios`, whose last argument `0` stands for forms). These values are the coordinates of
the Gauss map, which sends a point to its tangent space translated to the origin. -/
theorem Point.IsDualFrame.logDeriv_mem_adjoin_tensorRatios {L : Type} [Field L] [Algebra F L]
    {𝔠 : Finset F} {G : GroupWithLogForms F r} {X : AffineModel F L _ 𝔠} {P : G.Point L} {D}
    (frame : P.IsDualFrame D) (has : (G.proj P).HasCoordinates X.x) (hX : X.IsSmallModel 𝒮 s)
    (j : Fin X.n) (a) :
    G.logDeriv P (D j) a ∈ IntermediateField.adjoin F
      (X.tensorRatios 𝒮 s (G.boundaryRings X.x) X.parameters 0) := by
  -- Let `Ω` be the wedge product of the forms dual to `D`. The value is the ratio to `Ω` of the
  -- product in which the `a`-th form replaces the `j`-th factor.
  -- In the parameters `t` the form `Ω` is `γ dt`. Its value on fields `θ` is `D.det θ`.
  set t := X.parameters
  have basis : IsTranscendenceBasis F t := X.basis
  have jacobian_ne : jacobian D t ≠ 0 := basis.jacobian_ne_zero D.linearIndependent
  let γ := (jacobian D t)⁻¹
  have form (θ) : γ * jacobian θ t = D.det θ := by
    simp [γ, D.jacobian_eq_jacobian_mul_det θ, jacobian_ne]
  -- The form `Ω` and its multiple have values in `O` on fields `θ` that are tangent at `O`.
  set Δ := G.boundaryRings X.x
  have regular (O : ValuationSubring L) (hO : O.IsOver F) (θ : Fin X.n → Derivation F L L)
      (hθ : ∀ l, IsTangentAt Δ O (θ l) (X.smallFunctions 𝒮 (s + 20))) :
      γ * jacobian θ t ∈ O ∧ γ * jacobian θ t * G.logDeriv P (D j) a ∈ O := by
    have integral (l a) : G.logDeriv P (θ l) a ∈ O := logDeriv_mem has hX hO (hθ l) a
    obtain ⟨det_mem, cramer⟩ := frame.det_mem_and_det_mul_mem integral
    rw [form]
    exact ⟨det_mem, cramer (.proj a ∘ₗ P.isLinearMap_logDeriv.mk') (integral · a) j⟩
  -- So their ratio lies in the field of the ratios of small forms.
  exact hX.subset_adjoin_tensorRatios absorbs_ack
    (fun _ ↦ mem_smallPolyRoots_of_mem ∘ .inr) basis.1
    (𝒮.one_le _) (g := γ) (inv_ne_zero jacobian_ne) (by simpa using regular)
    (Set.mem_singleton _)

namespace CutsOutSubvariety

variable {E : Type} [Field E] [IsAlgClosed E] [Algebra F E] [Algebra.IsAlgebraic F E]
  {G : GroupWithLogForms F r} {e : ι → MvPolynomial (Fin (r + 1)) F} {p : G.Point E}
  {y : Fin (r + 1) → F} {V : Set (G.Point E)} (cuts : G.CutsOutSubvariety e V) (mem : p ∈ V)
  (off : ¬ ∃ B : AddSubgroup (G.Point E), Infinite B ∧ ∀ b ∈ B, p + b ∈ V)
include cuts mem off

/-- **Off the infinite cosets, subvarieties have nonconstant ratios of forms** (after Ueno). Let `p`
be a point of the group `G` over the algebraic closure `E` of `F`, with affine coordinates `y` in
`F` in a chart `o` without boundary. Let it lie in the subvariety `V`, whose equations `e` have size
`s` over the constants `C` (`smallPolysOver`), and on no infinite coset in `V`. Take a variety of
positive dimension through `y`, with equations of size `𝒮 t` over few constants `C' ⊇ C`, where
`s ≤ t` and `t + 3420 ≤ 𝒮 (s + 20)`, whose parameters have no relation of size `𝒮 (t + 3420)` at
`y`. Then it has a nonconstant ratio of pluricanonical forms of level `t + 300` with logarithmic
poles on a boundary that `y` meets only at `boundaryPrimes` (`HasFormRatio`). This is
`SubvarietiesHaveFormRatio`, the hypothesis of the induction on the dimension. -/
theorem subvarietiesHaveFormRatio {C : Finset F}
    (small : ∀ i, e i ∈ smallPolysOver s (C : Set F) _) {o}
    (inChart : p.InChart o (algebraMap F E ∘ y)) :
    SubvarietiesHaveFormRatio s C y (G.boundaryPrimes y) := by
  -- Let `X` be a variety of positive dimension and of some level `t` for the scale `𝒮`, with
  -- constants `C' ⊇ C`, and let `y` be a point `z` of it that is generic up to a higher level.
  refine .of_forall_isGenericAtLevel fun t (start : s ≤ 𝒮 t) C' (subset : C ⊆ C') L _ _ X z
    (tame : X.IsGenericAtLevel 𝒮 t (t + 3300) z) hom point (pos : 0 < X.n) ↦ ?_
  obtain rfl : z ∘ X.x = y := point
  -- The equations are small, so the generic point `P` and its specializations lie in `V`.
  have e_small (i) : e i ∈ smallPolysOver (𝒮 t) (smallPolyRoots (𝒮 t) C') _ :=
    smallPolysOver_mono start (fun _ hc ↦ mem_smallPolyRoots_of_mem (subset hc)) (small i)
  obtain ⟨P, chart : P.InChart o X.x, locus : ∀ q : G.Point E, P.Specializes F q → q ∈ V⟩ :=
    cuts.exists_inChart_of_isGenericAtLevel e_small tame hom inChart mem
  -- The forms have level `t + 300` and poles on the boundary `Δ` of the group.
  let Δ := G.boundaryRings X.x
  have meets : X.MeetsBoundaryOnlyAt 𝒮 (t + 300) Δ z (G.boundaryPrimes (z ∘ X.x)) :=
    meetsBoundaryOnlyAt tame hom chart (by omega)
  refine ⟨Δ, meets, fun ratios :
    X.tensorRatios 𝒮 (t + 300) Δ X.parameters 0 ⊆ algebraicClosure F L ↦ ?_⟩
  -- Suppose that all ratios of small forms are constant. Then so are the values of the invariant
  -- forms on a dual frame.
  obtain ⟨D, frame : P.IsDualFrame D⟩ := chart.exists_isDualFrame X.adjoin_x X.basis
  have model : X.IsSmallModel 𝒮 (t + 300) := tame.toIsSmallModel.mono le_self_add
  have constant (j a) : G.logDeriv P (D j) a ∈ algebraicClosure F L :=
    IntermediateField.adjoin_le_iff.2 ratios
      (frame.logDeriv_mem_adjoin_tensorRatios chart.hasCoordinates model j a)
  -- So `P`, which specializes to `p`, specializes to an infinite coset `p + B`. It lies in the
  -- subvariety.
  have value : SpecializesOver F X.x (z ∘ X.x) :=
    hom.specializesOver fun l ↦ tame.mem_domain (tame.x_mem l)
  have to_p : P.Specializes F p := Point.specializes_of_specializesOver chart.hasCoordinates
    inChart.hasCoordinates (value.trans (.algHom_comp _ (Algebra.ofId F E)))
  have : Algebra.Transcendental F L := X.basis.nonempty_iff_transcendental.1 ⟨⟨0, pos⟩⟩
  obtain ⟨B, infinite, stable : ∀ b ∈ B, P.Specializes F (p + b)⟩ :=
    chart.exists_infinite_addSubgroup_specializes_coset X.adjoin_x constant to_p
  exact off ⟨B, infinite, fun b hb ↦ locus _ (stable b hb)⟩

/-- **Points off the infinite cosets have small height.** Let `s` bound the degrees of the equations
`e` of the subvariety and their number plus `r`, let their coefficients have absolute height at most
`H`, and let `p` be a point of the subvariety with coordinates `y` in `F`. If `p + B` lies in the
subvariety for no infinite subgroup `B`, the absolute height of `y` is at most `σ (s + 40)` times
the sum of `H`, the truncated count of the boundary primes of `y` and an error term in the degree
and discriminant of `F`. The scale `σ` absorbs `ack 6`: if `x ≤ σ u`, then
`ack 6 x ≤ σ.dim (u + 1)`, as for `σ = ack 7`. This is enough for the induction on the dimension
(`SubvarietiesHaveFormRatio.affineAbsLogHeight_le`). -/
theorem absLogHeight_le [Fintype ι] (hσ : σ.Absorbs (ack 6)) (card : Fintype.card ι + r ≤ s)
    (deg : ∀ i, (e i).totalDegree ≤ s) (hH : 0 ≤ H)
    (low : ∀ i a, absLogHeight₁ ((e i).coeff a) ≤ H)
    (has : (G.proj p).HasCoordinates (algebraMap F E ∘ y)) :
    absLogHeight y ≤ σ (s + 40) * (truncatedCount (G.boundaryPrimes y) + H +
      degreeDiscrError F (σ (s + 40))) := by
  -- The equations are small over numbers of height at most `H`, and a few of them, `C`, suffice.
  have over_low (i) : e i ∈ smallPolysOver (σ (s + 3)) (numbersOfHeightLE F H) _ :=
    mem_smallPolysOver_of_coeff (by small [hσ.id_of_ack]) ((deg i).trans (by small))
      fun a ↦ mem_smallPolyValues_of_mem (low i a)
  obtain ⟨C, low_C, few, small⟩ := exists_finset_forall_mem_smallPolyValues over_low
  replace few : Nat.card (Fin (r + 1)) + C.card ≤ σ (s + 20) := by
    grw [few]
    small [hσ.id_of_ack]
  -- Descend over these constants, with affine coordinates `x`.
  obtain ⟨o, x, inChart, primes, height⟩ := has.exists_inChart
  have step : SubvarietiesHaveFormRatio (σ (s + 20)) C x (G.boundaryPrimes x) :=
    cuts.subvarietiesHaveFormRatio mem off (by small) inChart
  rw [← primes, ← height]
  exact (absLogHeight_le_affineAbsLogHeight x).trans <|
    step.affineAbsLogHeight_le low_C (hσ.of_ack_le (by norm_num)) few hH (by small)

end CutsOutSubvariety

end Faltings.GroupWithLogForms


