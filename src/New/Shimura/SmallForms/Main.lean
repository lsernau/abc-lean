import Lib.Optimal.Projective.Degree
import New.Shimura.SmallForms.Deformation.Rigidity

/-!
# Rigidity with bounds: forms with algebraic values at special points

This file, the main one of the folder, prepares step 16 of the overview, *Large orbits*. A modular
form over `ℚ`, divided by a power of a period, has algebraic values at the Hecke translates of a CM
point. Here the order is reversed: forms are normalised by their values at a few translates, and the
algebraicity of all values and of the equations between the forms follows, with bounds. Let the
`θ_i` span the cusp forms of a large weight `k`, and so embed a quotient of a hermitian symmetric
domain with a special point `y₀`. A *Hecke map* is a rational automorphism of the domain, like
`z ↦ N z`. *Small* means of degree and logarithmic height (`smallPolyRoots`) at most a term of a
fast growing sequence `σ`, or of `σ.exp 2 s = 2 ^ σ s`.

Main result (`exists_heckeValue_mem_smallPolyRoots`): let `σ s` bound the Lie algebra, `y₀`, the
index, the weight and the number of the `θ_i`, and let the values `(θ_i ∣ w)(y₀)` be small for
`w = 1` and for some Hecke maps `w` of denominator at most `σ s`, enough to determine a cusp form
(`HasSmallTestValues`). Then they are small for all `w` of denominator at most `σ s`, and `s` may be
raised at will. So are those of the `ω W ^ k`, for the Wronskians `W = det (θ_i, dθ_i)` and one
number `ω ≠ 0`. These values are among the constants in the equations of the Hecke correspondences
(`Deformation.Defs`), written in forms of a deep level (`exists_heckeCoordinates`). An analytic arc
of constants that keeps their small relations does not move the values (`Deformation.Rigidity`), and
a number that no such arc moves is small (`mem_smallPolyRoots_of_forall_isArc`). This is Faltings'
plan for models over `ℚ̄`, with arcs in place of derivations of `ℂ`. Consequence: small modular
equations, like that of `j(N z)` over `ℤ[j]` (`slash_div_mem_smallPolyRoots`). Used in `Model`,
`SmallWronskians`, `JetProductPolynomials` and `CanonicalTower`.

Reference: Faltings, Arithmetic varieties and rigidity, 1984, per Peters, Rigidity of spreadings and
fields of definition, 2017, Prop. 2.1 (no bounds); Varshavsky, On the characterization of complex
Shimura varieties, 1999.
-/

open Matrix MvPolynomial Set Size

namespace HermitianDatum

variable {n k g : ℕ} {D : HermitianDatum n} {κ : Type} {θ : (Fin n → ℝ) → κ → ℂ}
  {Λ : Subgroup D.aut} {σ : GrowthScale} {s u : ℕ} {w : GL (Fin n) ℚ}
  {J : Fin (D.dim + 1) → κ}

/-- The form `θ_i` as a meromorphic function. -/
local notation "Θ[" i "]" => meromorphicOfFun D (θ · i)
/-- The ratios `θ_(J l) / θ_(J 0)`. -/
local notation "𝓉" => affineCoord D (θ · ∘ J)

/-! ### Values at Hecke translates -/

namespace HasSmallTestValues

variable [Fintype κ] (hθ : D.HasSmallTestValues Λ k θ σ s)
include hθ

/-- **Coordinates for the Hecke correspondences.** Let the `θ` span the cusp forms of a large weight
`k` for `Λ`, and so embed `Λ \ X`, with weight, number, index and values at CM points bounded in
terms of `σ s` (`HasSmallTestValues`). Then `θ` extends to cusp forms `x` for a group `L` in the
principal congruence subgroup of level `σ (s + 310)` that embed `L \ X`, and for some Wronskian `W`
of `θ` a number `ω` makes `ω W ^ k` equal to `1` at `y₀`. These are the data (`HeckeCoordinates`) in
which the rigidity proof writes the graphs of the rational automorphisms of denominator at most
`σ (s + 300)`. -/
theorem exists_heckeCoordinates : Nonempty (D.HeckeCoordinates Λ k θ σ s) := by
  -- Complete `θ` to forms `x` for the group `L` of the elements of `Λ` of level `σ (s + 310)`.
  let L := Λ ⊓ D.congruenceSubgroup (σ (s + 310))
  have := hθ.finiteIndex
  have level : L.index ≤ σ (s + 313) :=
    index_inf_congruenceSubgroup_le (by small [hθ.discrLE.dim_le])
      ⟨σ.one_le _, le_rfl⟩ (hθ.index_le.trans (by small))
  obtain ⟨q, z, hz⟩ := exists_isFormBasis L k
  let x (y) := θ y ⊕ᵥ z y
  -- The weight is large, so the basis `z` and the spanning family `x` embed `L \ X`.
  have three : L ≤ D.congruenceSubgroup 3 := inf_le_left.trans hθ.le_congruenceSubgroup
  have basis : D.IsEmbeddingOfSizeLE L k (σ (s + 233 + 90)) z :=
    hz.isEmbeddingOfSizeLE (hθ.discrLE.mono le_self_add) hθ.toIsLargeWeight three level
      (by small [hθ.weight_le])
  have spans : D.SpansCuspForms L k x := .of_comp .inr hz.toSpansCuspForms
    (Sum.rec (boundedForms_anti inf_le_left <| hθ.mem_boundedForms ·) hz.mem_boundedForms)
  have embeds : D.IsEmbeddingOfSizeLE L k (σ (s + 340)) x :=
    { spans, basis.mono (by small) with
      card_le := by
        grw [Fintype.card_sum, hθ.card_le, basis.card_le]
        small }
  -- Some Wronskian `W` of `θ` is not zero at `y₀`. Let `ω` be the inverse of `W ^ k` there.
  obtain ⟨J, ne⟩ := hθ.exists_wronskian_ne_zero D.fixedChart _ base_mem_domain
  exact .intro
    { tested := hθ
      ν := κ ⊕ Fin q
      x
      f := .inl
      x_f _ _ := rfl
      level := L
      deep := inf_le_right
      embeds
      J
      ω := (D.wronskians θ D.base J ^ k)⁻¹
      one := inv_mul_cancel₀ (pow_ne_zero k ne) }

/-- **The values at all Hecke translates of the base point are small algebraic numbers.** Let the
`θ_i` have small test values (`HasSmallTestValues`), and let `W_I` be the Wronskian of the
`θ_(I l)`. There is a number `ω ≠ 0` such that for `f = θ_i` or `ω W_I ^ k`, and each Hecke map `w`
of denominator at most `σ s`, the value `(f ∣ w)(y₀)` is a root of a nonzero integer polynomial of
degree and logarithmic height at most `2 ^ σ (s + 1428)`. The factor `ω` is there because `W_I`
involves derivatives: its values are algebraic after division by one common number, a period. The
shifts are absolute constants, which count steps of the fast growing sequence `σ`. -/
theorem exists_heckeValue_mem_smallPolyRoots : ∃ ω ≠ 0, ∀ w ∈ D.autDenLE (σ s),
    (∀ i, D.heckeValue k (θ · i) w ∈ smallPolyRoots (σ.exp 2 (s + 1428)) ∅) ∧ ∀ I,
      D.heckeValue (k * D.wronskianDegree k) (D.wronskianPowers k θ ω · I) w ∈
        smallPolyRoots (σ.exp 2 (s + 1428)) ∅ := by
  -- These values are among the few constants in the equations of the Hecke correspondences.
  obtain ⟨𝓒⟩ := hθ.exists_heckeCoordinates
  refine ⟨𝓒.ω, 𝓒.ω_ne_zero, fun w hw ↦ ?_⟩
  have card : Fintype.card 𝓒.constants ≤ σ (s + 1420) := by
    simpa using by small [𝓒.finite_constants.2]
  lift w to D.autDenLE (σ (s + 300)) using autDenLE_mono (σ.mono le_self_add) hw
  -- By rigidity they rest on every arc through the constants, so they are small.
  have small (i) (rests : ∀ γ, IsArc (σ.exp 2 (s + 1420)) ∅ 𝓒.a γ →
      ∀ᶠ z in nhds 0, γ z (𝓒.value w i) = 𝓒.value w i) :
      ↑(𝓒.value w i) ∈ smallPolyRoots (σ.exp 2 (s + 1428)) (∅ : Set ℂ) :=
    mem_smallPolyRoots_of_forall_isArc finite_empty card rests
  -- The constant `value w i` is the value of the coordinate `i` at `w`. Take `θ_i` and `ω W_I ^ k`.
  constructor
  · intro i
    simpa [𝓒.Θ_f] using small (𝓒.form (𝓒.f i))
      fun γ arc ↦ (𝓒.eventually_eq_of_isArc arc).mono fun _ eq ↦ (eq w).1 i
  · intro I
    simpa [𝓒.Θ_wronskianPower, 𝓒.Θ_f, wronskianPowers] using small (𝓒.wronskianPower (𝓒.f ∘ I))
      fun γ arc ↦ (𝓒.eventually_eq_of_isArc arc).mono fun _ eq ↦ (eq w).2 I

/-- For `u ≥ s` and every Hecke map `w` of denominator at most `σ u`, not only the test points, the
value `(θ_i ∣ w)(y₀)` has an equation of degree and logarithmic height at most `g`, for each
`g ≥ 2 ^ σ (u + 1428)`. The bound is left free so that it may be a term of `σ` or of `σ.exp 2`. -/
theorem heckeValue_mem_smallPolyRoots (hu : s ≤ u) (hw : w ∈ D.autDenLE (σ u))
    (le : 2 ^ σ (u + 1428) ≤ g) (i : κ) : D.heckeValue k (θ · i) w ∈ smallPolyRoots g ∅ :=
  have ⟨_, _, values⟩ := (hθ.mono hu).exists_heckeValue_mem_smallPolyRoots
  smallPolyRoots_mono le subset_rfl ((values w hw).1 i)

/-! ### Modular equations -/

variable (le : 2 ^ σ (s + 2440) ≤ g)
include le

/-- **Modular equations with bounds.** Let the `θ_i` have small test values (`HasSmallTestValues`),
let `g ≥ 2 ^ σ (s + 2440)`, and let the ratios `t_l = θ_(J l) / θ_(J 0)` be algebraically
independent. For a Hecke map `w` of denominator at most `σ s` the function `(θ_i ∣ w) / θ_(J 0)` is
a root of a nonzero polynomial over `ℤ[t]` of degree and logarithmic height at most `g`. -/
theorem slash_div_mem_smallPolyRoots (free : AlgebraicIndependent ℂ 𝓉) (hw : w ∈ D.autDenLE (σ s))
    (i) :
    D.meromorphicOfFun (D.slash k (w.1.map (↑)) (θ · i)) / Θ[J 0] ∈ smallPolyRoots g (range 𝓉) := by
  -- The translate `f` and the `θ_l` are forms for one group of small index.
  set f := D.slash k (w.1.map (↑)) (θ · i)
  have := hθ.finiteIndex
  let Γ := Λ ⊓ conjInto w Λ
  have index : Γ.index ∈ Icc 1 (σ (s + 6)) :=
    index_inf_conjInto_mem_Icc hθ.index_le hθ.discrLE.dim_le hw
  have : Γ.FiniteIndex := ⟨ne_of_gt index.1⟩
  have f_form : f ∈ D.automorphicForms Γ k :=
    automorphicForms_anti inf_le_right
      ((hw.1).slash_mem_automorphicForms_conjInto (hθ.mem_automorphicForms i))
  have θ_forms (l) : (θ · (J l)) ∈ D.automorphicForms Γ k :=
    automorphicForms_anti inf_le_left (hθ.mem_automorphicForms (J l))
  -- The `θ_l` have small values, and so has `f`, because `f ∣ v = θ_i ∣ w v`.
  have values {v} (hv : v ∈ D.autDenLE (σ (s + 1002))) (l) :
      D.heckeValue k (θ · l) v ∈ smallPolyRoots (σ.exp 2 (s + 2430)) ∅ :=
    hθ.heckeValue_mem_smallPolyRoots le_self_add hv le_rfl l
  have f_values (v) (hv : v ∈ D.autDenLE (σ (s + 926))) :
      D.heckeValue k f v ∈ smallPolyRoots (σ.exp 2 (s + 2430)) ∅ := by
    rw [heckeValue_slash hv.1]
    exact values (autDenLE_mono (by small) (mul_mem_autDenLE hw hv)) i
  -- Forms with small values have small equations.
  have later : D.HasSmallTestValues Λ k θ σ (s + 6) := hθ.mono le_self_add
  have root : D.meromorphicOfFun f / Θ[J 0] ∈ smallPolyRoots (σ.exp 2 (s + 2440)) (range 𝓉) :=
    later.toHasSmallSpecialBasePoint.div_mem_smallPolyRoots hθ.dimAbsorbs index.2 later.weight_le
      (u := s + 2430) (by omega) f_form θ_forms free f_values
      fun _ hv l ↦ values (autDenLE_mono (by small) hv) (J l)
  exact smallPolyRoots_mono le subset_rfl root

/-- Let `g ≥ 2 ^ σ (s + 2440)`, and let the `t_l` be algebraically independent. Then the ratios
`θ_i / θ_(J 0)` are roots of nonzero polynomials of size `g` over `ℤ[t]`. -/
theorem div_mem_smallPolyRoots (free : AlgebraicIndependent ℂ 𝓉) (i) :
    Θ[i] / Θ[J 0] ∈ smallPolyRoots g (range 𝓉) := by
  convert hθ.slash_div_mem_smallPolyRoots le free (one_mem_autDenLE (σ.one_le s)) i using 2
  exact meromorphicOfFun_congr fun y hy ↦ by simp [slash_one hy]

end HasSmallTestValues

end HermitianDatum
