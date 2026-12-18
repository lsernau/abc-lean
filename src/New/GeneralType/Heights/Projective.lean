import Lib.Birational.Effective.Theorem
import New.GeneralType.Heights.General
import New.GeneralType.Heights.IntegralPoints
import Lib.Projective.FinitePoints
import Lib.Elimination.Arithmetic.CommonHypersurface
import Lib.Height.House
import Lib.Pluricanonical.Transport
import Definitions.Variety.Projective

/-!
# Heights on projective varieties of general type over a number field

This file applies the height bound of `Heights.General`, without boundary, to projective varieties.
Let `V ⊆ ℙ^M` be of general type and dimension `n` over a number field `k`. In a chart `x_b ≠ 0` the
*parameters* are `n` algebraically independent ratios `t l = x_(T l) / x_b`. The chart has *size*
`g` if all `xᵢ / x_b` satisfy integer equations of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`
over them; every `V` has a chart of some size (`exists_chart_of_bounded_size`). Fix a chart of size
`g ≥ M`, and let `G s = ack 8 (s + 1)`; `Heights.General` explains the rows of the Ackermann
function.

A point `x` of the chart over a number field `F` lies on a hypersurface of size `G g` in the
parameters, or its height relative to `F` is at most `G (g + [F : ℚ]) (1 + log |D_F|)`
(`exceptional_or_logHeight_le_of_isPoint`). So one explicit hypersurface contains all points over
fields of bounded degree and discriminant (`exists_hypersurface`). For in the second case the first
parameter is a number of bounded degree and height, so one of finitely many (Northcott); this needs
`n > 0`. Multiply its possible equations and the hypersurfaces of the first case, homogenize, and
multiply by `x_b` to cover the points off the chart. Over finitely generated fields, finiteness off
one hypersurface is the case of empty boundary of `Heights.IntegralPoints`
(`exists_isHomogeneous_finite_points`). Used in `Theorems.BombieriLang`.
-/

namespace FunctionField

open MvPolynomial NumberField Module Height Size Filter

variable {k : Type} [Field k] {V : ProjVariety k} {b : Fin (V.M + 1)} {n g : ℕ}

/-! ### A chart

The hypothesis `hb` says that the chart `x_b ≠ 0` meets `V`. Then `V.affineCoord hb i` is
`xᵢ / x_b`, and `V.affineCoord hb (T l)` is the parameter `t l`. -/

/-- The ideal of the variety consists of the relations among its homogeneous coordinates. -/
theorem mem_ideal_iff_aeval_coord (p : MvPolynomial (Fin (V.M + 1)) k) :
    p ∈ V.ideal ↔ aeval V.coord p = 0 := by
  have aeval_eq : aeval V.coord =
      (IsScalarTower.toAlgHom k _ V.FracField).comp (Ideal.Quotient.mkₐ k V.ideal) :=
    algHom_ext fun i => aeval_X V.coord i
  simp [aeval_eq, Ideal.Quotient.eq_zero_iff_mem]

instance [CharZero k] : IsScalarTower ℚ k V.functionField :=
  .of_algebraMap_eq' (Subsingleton.elim _ _)

variable (hb : X b ∉ V.ideal)
include hb

theorem coord_ne_zero : V.coord b ≠ 0 := fun h =>
  hb ((mem_ideal_iff_aeval_coord _).2 (by simpa using h))

/-- The affine coordinates of one chart generate the function field. -/
theorem adjoin_affine_coord :
    IntermediateField.adjoin k (Set.range (V.affineCoord hb)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_top]
  refine le_antisymm (IntermediateField.lift_le _) (IntermediateField.adjoin_le_iff.2 ?_)
  rintro _ ⟨i, j, -, rfl⟩
  -- `xᵢ / xⱼ = (xᵢ / x_b) / (xⱼ / x_b)`
  rw [IntermediateField.lift_adjoin, ← div_div_div_cancel_right₀ (coord_ne_zero hb)]
  exact div_mem (IntermediateField.subset_adjoin k _ ⟨_, ⟨i, rfl⟩, rfl⟩)
    (IntermediateField.subset_adjoin k _ ⟨_, ⟨j, rfl⟩, rfl⟩)

omit hb in
/-- The function field of a projective variety is finitely generated. -/
instance : Algebra.EssFiniteType k V.functionField :=
  .of_adjoin_eq_top (Set.finite_range _) (adjoin_affine_coord V.relevant.choose_spec)

/-- A form vanishes on `V` if and only if it vanishes at the affine coordinates of a chart. -/
theorem aeval_affineCoord_eq_zero_iff {G : MvPolynomial (Fin (V.M + 1)) k} {e : ℕ}
    (homogeneous : G.IsHomogeneous e) : aeval (V.affineCoord hb) G = 0 ↔ G ∈ V.ideal := by
  have value : V.functionField.val (aeval (V.affineCoord hb) G) = aeval V.coord G / V.coord b ^ e :=
    (comp_aeval_apply ..).trans (homogeneous.aeval_div ..)
  rw [mem_ideal_iff_aeval_coord, ← map_eq_zero V.functionField.val, value]
  simp [coord_ne_zero hb]

omit hb in
/-- **Finitely many points off one hypersurface.** Let `V` be of general type over a field `k`
finitely generated over `ℚ`. Off some hypersurface over `k` that does not contain `V` there are
finitely many points over each finitely generated field `F ⊇ k`. This is the finiteness of integral
points for the empty boundary `1 = 0`. -/
theorem exists_isHomogeneous_finite_points [CharZero k] [Algebra.EssFiniteType ℚ k]
    (general : IsGeneralType k V.functionField) :
    ∃ (G : MvPolynomial (Fin (V.M + 1)) k) (e : ℕ), G.IsHomogeneous e ∧ G ∉ V.ideal ∧
      ∀ (F : Type) [Field F] [Algebra k F] [Algebra.EssFiniteType k F],
        {y : Projectivization F (Fin (V.M + 1) → F) |
          V.IsPoint y.rep ∧ aeval y.rep G ≠ 0}.Finite := by
  obtain ⟨b, hb⟩ := V.relevant
  obtain ⟨G, e, homogeneous, ne, finite⟩ := exists_isHomogeneous_finite_integralPoints
    (Subtype.ext (div_self (coord_ne_zero hb))) (adjoin_affine_coord hb)
    (fun _ : Unit ↦ isHomogeneous_one _ k) general.isOfLogGeneralType
  refine ⟨G, e, homogeneous, mt (aeval_affineCoord_eq_zero_iff hb homogeneous).2 ne,
    fun F _ _ _ ↦ (finite F ∅).subset fun y ⟨point, off⟩ ↦ ⟨⟨point.1, fun P d hP zero ↦ ?_⟩, off,
      by simp [commonZeroValuations]⟩⟩
  exact point.2 P ((aeval_affineCoord_eq_zero_iff hb hP).1 zero)

/-- **Every chart has some size.** Let the chart `x_b ≠ 0` meet the variety `V ⊆ ℙ^M` over a number
field. There is a transcendence basis `t` among the `xᵢ / x_b`, and for all large `g` the `xᵢ / x_b`
satisfy equations of size `g` over `t`. -/
theorem exists_chart_of_bounded_size [NumberField k] : ∃ (n : ℕ) (T : Fin n → Fin (V.M + 1)),
    IsTranscendenceBasis ℚ (V.affineCoord hb ∘ T) ∧
      ∀ᶠ g in atTop, ∀ i, IsAlgebraicOfSize g (V.affineCoord hb ∘ T) (V.affineCoord hb i) := by
  obtain ⟨n, z, hz⟩ := exists_isTranscendenceBasis_fin (k := k) (K := V.functionField) inferInstance
  obtain ⟨T, basis⟩ : ∃ T : Fin n → Fin (V.M + 1), IsTranscendenceBasis k (V.affineCoord hb ∘ T) :=
    hz.exists_comp_of_isAlgebraic
      (Algebra.isAlgebraic_adjoin_of_adjoin_eq_top (adjoin_affine_coord hb))
  have basis_rat : IsTranscendenceBasis ℚ (V.affineCoord hb ∘ T) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 basis
  -- There are finitely many coordinates, so one `g` bounds the sizes of their equations.
  refine ⟨n, T, basis_rat, eventually_all.2 fun i ↦ ?_⟩
  exact (eventually_mem_smallPolyRoots (basis_rat.isAlgebraic_field.isAlgebraic _)).mono
    fun g ↦ (exceptional_optionElim_iff basis_rat.1).2

omit hb in
/-- The size budget of `exists_hypersurface`: two polynomials of sizes `2 ^ a` and `2 ^ c` are
multiplied, homogenised, and multiplied by a variable. -/
private theorem one_add_two_mul_two_pow_add_le {d D a c : ℕ}
    (ha : a = (ack 8 (g + 1) + 2) * (ack 8 (g + 1) + 1) ^ (g + 1) + ack 8 (g + 1))
    (hc : c = 4 * (d + 1) ^ 2 * (ack 8 (g + d + 1) * (Nat.log 2 D + 2) + 1)) :
    1 + 2 * (2 ^ a + 2 ^ c) ≤ (D + 2) ^ ack 9 (g + d + 1) := by
  -- Both exponents are at most `σ (s + 10) * L`, and `2 ^ L ≤ (D + 2) ^ 2`.
  let σ := GrowthScale.ackermann 7 (by norm_num)
  have absorbs := (GrowthScale.absorbs_ackermann (m := 7) (by norm_num)).id_of_ack
  set s := g + d + 1
  set L := Nat.log 2 D + 2
  have g_le : g + 1 ≤ σ.dim s := (by omega : g + 1 ≤ s).trans (lt_ack_right 8 s).le
  have d_le : d + 1 ≤ σ s := (by omega : d + 1 ≤ s).trans (lt_ack_right 8 s).le
  have γ_le : ack 8 (g + 1) ≤ σ s := ack_mono_right 8 (by omega)
  have a_le : a + 3 ≤ σ (s + 10) := by
    rw [ha]
    small
  have factor_le : 4 * (d + 1) ^ 2 * (σ s + 1) + 3 ≤ σ (s + 10) := by small
  have c_le : c + 3 ≤ σ (s + 10) * L :=
    calc c + 3 ≤ 4 * (d + 1) ^ 2 * (σ s * L + L) + 3 * L := by
          rw [hc]
          gcongr <;> first | rfl | omega
      _ = (4 * (d + 1) ^ 2 * (σ s + 1) + 3) * L := by ring
      _ ≤ _ := by gcongr
  have two_pow_le : 2 ^ L ≤ (D + 2) ^ 2 := by
    obtain rfl | ne := eq_or_ne D 0
    · simp [L]
    · nlinarith [Nat.pow_log_le_self 2 ne, pow_add 2 (Nat.log 2 D) 2]
  have last : 2 * σ (s + 10) ≤ ack 9 s :=
    (by small : _ ≤ σ (s + 11)).trans (Growth.ack_le_ack_succ_of_le_mul_sq (by lia))
  calc 1 + 2 * (2 ^ a + 2 ^ c)
    _ ≤ 2 ^ (max a c + 3) := by
        have := Nat.pow_le_pow_right two_pos (le_max_left a c)
        have := Nat.pow_le_pow_right two_pos (le_max_right a c)
        grind [Nat.two_pow_pos a]
    _ ≤ 2 ^ (L * σ (s + 10)) := by
        have := Nat.le_mul_of_pos_right (σ (s + 10)) (by omega : 0 < L)
        exact Nat.pow_le_pow_right two_pos (by grind)
    _ ≤ ((D + 2) ^ 2) ^ σ (s + 10) := by grw [pow_mul, two_pow_le]
    _ ≤ _ := by grw [← pow_mul, last]

/-! ### The height bound and one hypersurface

The standing hypotheses are these. The parameters are algebraically independent (`indep`), the chart
has size `g` (`size`), `M ≤ g` (`hM`), and `V` is of general type (`general`). This is a property
of the function field; `V` itself may be singular. -/

variable [NumberField k] {T : Fin n → Fin (V.M + 1)}
  (indep : AlgebraicIndependent ℚ (V.affineCoord hb ∘ T))
  (size : ∀ i, IsAlgebraicOfSize g (V.affineCoord hb ∘ T) (V.affineCoord hb i))
  (hM : V.M ≤ g)
include indep size

/-- The affine model of `V` whose coordinates are the ratios `xᵢ / x_b`, with the transcendence
basis `x_(T l) / x_b`. The general height bound is stated for such models. -/
noncomputable def chartCoordinates : AffineModel k V.functionField (Fin (V.M + 1)) :=
  ⟨n, _, T, adjoin_affine_coord hb,
    isTranscendenceBasis_of_mem_smallPolyRoots (S := ∅) (indep.extendScalars k)
      (adjoin_affine_coord hb)
      <| Set.range_subset_iff.2 fun i => by
        simpa using! (exceptional_optionElim_iff indep).1 (size i)⟩

variable (general : IsGeneralType k V.functionField)
include hM general

/-- **The effective Bombieri–Lang bound**, the case of empty boundary of
`AffineModel.exceptional_or_relativeHeightLE`. Let `x` be a point of `V ⊆ ℙ^M` with `x_b ≠ 0`
over a number field `F ⊇ k`. Then the parameters `x_(T l) / x_b` are a zero of a nonzero integer
polynomial of size `G g`, or the height of `x` relative to `F` is at most
`G (g + [F : ℚ]) * (1 + log |D_F|)`, where `G s = ack 8 (s + 1)`. Here the chart has size `g ≥ M`
(`indep`, `size`, `hM`), and `V` is of general type. -/
theorem exceptional_or_logHeight_le_of_isPoint {F : Type} [Field F] [NumberField F] [Algebra k F]
    {x : Fin (V.M + 1) → F} (hx : V.IsPoint x) (hxb : x b ≠ 0) :
    HasRelationOfSize (ack 8 (g + 1)) (fun l => x (T l) / x b) ∨
      logHeight x ≤ ack 8 (g + finrank ℚ F + 1) * (1 + Real.log |(discr F : ℝ)|) := by
  -- Apply the general bound to the affine coordinates of the point. The empty boundary is the zero
  -- set of the form `1`.
  let G (s : ℕ) := ack 8 (s + 1)
  let X := chartCoordinates hb indep size
  -- By effective bigness, a pluricanonical system of bounded degree is generically finite.
  have big : ∃ m ≤ ack 6 (g + 4), HasBigPluricanonicalSystem k V.functionField m :=
    general.isOfLogGeneralType.exists_hasBigPluricanonicalSystem
      (trdeg_le_of_adjoin_eq_top X.adjoin_x (s := g + 1) (by simpa))
  have chart : SpecializesOver k (V.coord · / V.coord b) (x · / x b) :=
    .div_of_forall_isHomogeneous (fun p _ _ ↦ hx.2 p ∘ (mem_ideal_iff_aeval_coord p).2) hxb
  have specializes : SpecializesOver k X.x (x · / x b) :=
    (SpecializesOver.algHom_comp X.x V.functionField.val).trans chart
  let B (_ : Unit) : MvPolynomial (Fin (V.M + 1)) k := 1
  have homogeneous (j) : (B j).IsHomogeneous 0 := isHomogeneous_one _ k
  have dichotomy : HasSmallRelation (G g) ∅ ((x · / x b) ∘ X.basisIndex) ∨
      RelativeHeightLE G g B (fun _ ↦ 0) (x · / x b) :=
    X.exceptional_or_relativeHeightLE (fun _ ↦ le_rfl) (by simpa)
      (fun i ↦ (exceptional_optionElim_iff indep).1 (size i)) specializes
      (forms := fun j ↦ ⟨homogeneous j, one_mem_smallPolyValues⟩)
      (proper := by simp [B]) (big := by simpa [commonZeroValuations, B] using big)
  obtain relation | chart_bound := dichotomy
  · exact .inl (hasSmallRelation_empty_iff.1 relation)
  · -- The bound passes from the chart to `x`, and the sum over the boundary primes is empty.
    have bound : RelativeHeightLE G g B (fun _ ↦ 0) x := chart_bound.of_div homogeneous hxb
    exact .inr
      (by simpa [RelativeHeightLE, boundaryPrimeSum, commonZeroValuations, B, G] using bound)

/-- **One explicit hypersurface** contains all points of `V` over number fields `F ⊇ k` with
`[F : ℚ] ≤ d` and `|D_F| ≤ D`, but not `V`. Let `V` and `g` be as in
`exceptional_or_logHeight_le_of_isPoint`, with `dim V = n > 0`. The hypersurface is cut out by an
integer form of size `(D + 2) ^ ack 9 (g + d + 1)`. -/
theorem exists_hypersurface (n_pos : 0 < n) (d D : ℕ) :
    ∃ (Ψ : MvPolynomial (Fin (V.M + 1)) ℤ) (e : ℕ), Ψ.IsHomogeneous e ∧
      PolySizeLE ((D + 2) ^ ack 9 (g + d + 1)) Ψ ∧
      map (Int.castRingHom k) Ψ ∉ V.ideal ∧
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank ℚ F ≤ d →
        (discr F).natAbs ≤ D → ∀ x : Fin (V.M + 1) → F, V.IsPoint x → aeval x Ψ = 0 := by
  -- Take the product `H` of a polynomial `P` that vanishes on all hypersurfaces of size `γ` and a
  -- polynomial `Q` that vanishes where the first parameter has height at most `B`.
  let γ := ack 8 (g + 1)
  let B := ack 8 (g + d + 1) * (Nat.log 2 D + 2)
  let l : Fin n := ⟨0, n_pos⟩
  have n_le : n ≤ g + 1 := (chartCoordinates hb indep size).n_le_card.trans (by simpa)
  obtain ⟨P, P_ne, P_le, exceptional_zero⟩ := exists_common_equation_of_hasSmallRelation (k := ℤ)
    (τ := Fin n) (n := g + 1) Set.finite_empty (by simpa) γ
  obtain ⟨Q, Q_ne, Q_le, low_zero⟩ := exists_common_equation_of_absLogHeight₁_le d B
  set a := (γ + 2) * (γ + 1) ^ (g + 1) + γ
  set c := 4 * (d + 1) ^ 2 * (B + 1)
  let H := P * Q.toMvPolynomial l
  have H_ne : H ≠ 0 :=
    mul_ne_zero P_ne ((map_ne_zero_iff _ (Polynomial.toMvPolynomial_injective l)).2 Q_ne)
  have H_le : H ∈ smallPolysOver (2 ^ a + 2 ^ c) ∅ (Fin n) :=
    mul_mem_smallPolyValues_add P_le (map_mem_smallPolyValues _ (by simp) Q_le)
  -- Homogenise it, which at most doubles the size.
  let Ψ := X b * homogenize b T (2 ^ a + 2 ^ c) H
  have degree := totalDegree_le_of_mem_smallPolysOver H_le
  have zero_iff {L : Type} [Field L] [Algebra ℤ L] (x : Fin (V.M + 1) → L) :
      aeval x Ψ = 0 ↔ x b = 0 ∨ aeval (fun l => x (T l) / x b) H = 0 :=
    aeval_X_mul_homogenize_eq_zero_iff degree x
  have Ψ_le : Ψ ∈ smallPolysOver (1 + 2 * (2 ^ a + 2 ^ c)) ∅ _ :=
    mul_mem_smallPolyValues_add (X_mem_smallPolysOver b) (homogenize_mem_smallPolysOver H_le b T)
  refine ⟨Ψ, _, (isHomogeneous_X ℤ b).mul (isHomogeneous_homogenize ..),
    (mem_smallPolysOver_empty.1 Ψ_le).mono (one_add_two_mul_two_pow_add_le rfl rfl), ?_,
    fun F _ _ _ hd hD x hx => ?_⟩
  · -- The parameters of the generic point are independent.
    have indep_int : AlgebraicIndependent ℤ fun l => V.coord (T l) / V.coord b :=
      (indep.map' (f := V.functionField.val.toRingHom.toRatAlgHom)
        Subtype.val_injective).restrictScalars (algebraMap ℤ ℚ).injective_int
    have H_value : aeval (fun l => V.coord (T l) / V.coord b) H ≠ 0 :=
      mt (indep_int.eq_zero_of_aeval_eq_zero H) H_ne
    rw [mem_ideal_iff_aeval_coord, ← algebraMap_int_eq, aeval_map_algebraMap, zero_iff]
    exact not_or.2 ⟨coord_ne_zero hb, H_value⟩
  -- At a point of the chart one of `P`, `Q` vanishes.
  refine (zero_iff x).2 (or_iff_not_imp_left.2 fun hxb => ?_)
  let t (l) := x (T l) / x b
  suffices aeval t P = 0 ∨ Q.aeval (t l) = 0 by rwa [map_mul, mul_eq_zero, aeval_toMvPolynomial]
  obtain exceptional | bound :=
    exceptional_or_logHeight_le_of_isPoint hb indep size hM general hx hxb
  · have relation : HasSmallRelation γ ∅ t := hasSmallRelation_empty_iff.2 exceptional
    exact .inl (exceptional_zero F t (relation.mono le_rfl (by simp)))
  · refine .inr (low_zero F hd _ ?_)
    calc absLogHeight₁ (t l) ≤ absLogHeight x := absLogHeight₁_div_le_absLogHeight ..
      _ ≤ logHeight x := by
        rw [absLogHeight_eq_logHeight_div_finrank]
        exact div_le_self (logHeight_nonneg x) (Nat.one_le_cast.2 finrank_pos)
      _ ≤ ack 8 (g + d + 1) * (Nat.log 2 D + 2 : ℕ) := by
        grw [bound, one_add_log_abs_discr_le hD, hd]
      _ = B := (Nat.cast_mul ..).symm

end FunctionField
