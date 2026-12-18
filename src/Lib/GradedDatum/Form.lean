import Lib.GradedDatum.Volume

/-!
# Automorphic forms on a mixed Shimura variety

This file defines automorphic forms on a mixed Shimura variety `Γ \ X`. Here `X` is the domain of a
graded Shimura datum `D` with Lie algebra `P = P₀ ⊕ P₁ ⊕ P₂`. A form of weight `k` is a
`Γ`-invariant section of the `k`-th power of the canonical bundle, written as a holomorphic function
`F` on `X` with `F ∣ γ = F` (`slash`) and a growth condition. It has a Jacobi index, a rational
linear form `χ`: as for Jacobi forms, translation by `-s`, for `s ∈ P₂`, multiplies it by
`exp (2 π i χ(s))` (`IsAutomorphicForm`).

The *lift* of `F` is the function `f B = F μ / det B ^ k` of the frames `B` (bases of the cotangent
space) at the points `μ`. Automorphisms act on lifts by substitution, so the translates of a form
are forms for the trivial group (`IsAutomorphicForm.slash`). The growth condition says that the lift
is bounded on each orbit of the real automorphisms (`growth_iff_bounded_on_orbits`).
`Lib.GradedDatum.Closed` defines the Zariski closed sets through forms, and
`New.Mixed` constructs some.

Reference: Pink, Arithmetical compactification of mixed Shimura varieties, 1990; Baily, Borel,
Compactification of arithmetic quotients of bounded symmetric domains, 1966; cf. Eichler, Zagier,
The Theory of Jacobi Forms, 1985.
-/

open Matrix Complex Set Asymptotics
open scoped Real

noncomputable section

namespace GradedShimuraDatum

variable {n : ℕ} (D : GradedShimuraDatum n)

/-- The character `s ↦ exp (2 π i χ(s))` of complex vectors `s`, for a rational linear form `χ`. -/
def character (χ : Fin n → ℚ) (s : Fin n → ℂ) : ℂ := exp (2 * π * I * ((fun i => (χ i : ℂ)) ⬝ᵥ s))

/-- The function `F` on the domain has Jacobi index `χ`: `F (μ - s) = exp (2 π i χ(s)) F μ` for all
complex `s ∈ P₂`. This is how the centre of the Heisenberg group acts on Jacobi forms. -/
def HasJacobiIndex (χ : Fin n → ℚ) (F : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ s ∈ D.gradedPiece ℂ 2, ∀ μ ∈ D.domain, F (μ - s) = character χ s * F μ

variable {D} in
/-- The translate `F ∣ a` in weight `k` of a function `F` on the domain by a real automorphism `a`:
its value at `μ` is `F (a μ)` times the `k`-th power of the factor of automorphy, as in
`F (a z) a' (z) ^ k` on the unit disc. -/
def slash (k : ℕ) (a : D.realAut) : Module.End ℂ ((Fin n → ℂ) → ℂ) :=
  .pi fun μ => automorphyFactor a μ ^ k • .proj (a • μ)

variable (Γ : Subgroup D.aut)

/-- An automorphic form of weight `k` and Jacobi index `χ` for `Γ`: a holomorphic `Γ`-invariant
section of the `k`-th power of the canonical bundle, written as a function `F` on the domain. For
modular forms the growth condition says that `y ^ k |F|` is bounded, as it is for cusp forms of
classical weight `2 k`. -/
structure IsAutomorphicForm (k : ℕ) (χ : Fin n → ℚ) (F : (Fin n → ℂ) → ℂ) : Prop where
  holomorphic : D.IsHolomorphic F
  /-- `F ∣ γ = F` for all `γ ∈ Γ`. -/
  invariant : ∀ γ ∈ Γ, EqOn (slash k (toRealAut γ) F) F D.domain
  /-- `F` has Jacobi index `χ`. -/
  index : D.HasJacobiIndex χ F
  /-- The growth condition: the function `a ↦ (F ∣ a) μ₀` on the group of real automorphisms is
  bounded, `μ₀` the base point. A modular form `f` of classical weight `2 k` gives
  `f (g i) / j (g, i) ^ (2 k)` on `SL₂(ℝ)`. -/
  growth : (slash k · F D.basePoint) =O[⊤] fun _ : D.realAut => (1 : ℝ)

/-- The index `χ` has size at most `δ`: each entry `a / b`, in lowest terms, has `|a| + b ≤ 2 ^ δ`.
With this logarithmic height, the bounds `δ` add when indices are added, as in a product of
forms. -/
def IndexSizeLE (δ : ℕ) (χ : Fin n → ℚ) : Prop := ∀ i, (χ i).num.natAbs + (χ i).den ≤ 2 ^ δ

variable {D Γ} {F G : (Fin n → ℂ) → ℂ} {f : D.CovectorMatrix → ℂ}
  {k l δ δ' : ℕ} {χ χ' : Fin n → ℚ} {μ s : Fin n → ℂ} {B : D.CovectorMatrix} {γ : D.realAut}

/-! ### Indices and characters -/

theorem IndexSizeLE.abs_le (h : IndexSizeLE δ χ) (i : Fin n) : |χ i| ≤ 2 ^ δ :=
  calc |χ i| = (χ i).num.natAbs / (χ i).den := by
        simpa [abs_div] using congr(|$((χ i).num_div_den.symm)|)
    _ ≤ (χ i).num.natAbs := div_le_self (by positivity) (mod_cast (χ i).pos)
    _ ≤ 2 ^ δ := mod_cast le_of_add_le_left (h i)

theorem IndexSizeLE.mono (h : IndexSizeLE δ χ) (le : δ ≤ δ') : IndexSizeLE δ' χ :=
  fun i => (h i).trans (Nat.pow_le_pow_right two_pos le)

/-- The sum of Jacobi indices of sizes at most `δ` and `δ'` has size at most `δ + δ'`. -/
theorem IndexSizeLE.add (h : IndexSizeLE δ χ) (h' : IndexSizeLE δ' χ') :
    IndexSizeLE (δ + δ') (χ + χ') := by
  intro i
  -- Before cancellation, the sum of `x = a / b` and `y = c / d` is `(a d + c b) / (b d)`.
  let x := χ i
  let y := χ' i
  calc (x + y).num.natAbs + (x + y).den
      ≤ (x.num * y.den + y.num * x.den).natAbs + x.den * y.den := by
        grw [Rat.num_add, Rat.den_add, Int.natAbs_ediv_le_natAbs, Nat.div_le_self]
    _ ≤ x.num.natAbs * y.den + y.num.natAbs * x.den + x.den * y.den := by
        grw [Int.natAbs_add_le]
        simp [Int.natAbs_mul]
    _ ≤ (x.num.natAbs + x.den) * (y.num.natAbs + y.den) := by
        linarith [Nat.zero_le (x.num.natAbs * y.num.natAbs)]
    _ ≤ 2 ^ (δ + δ') := by grw [h i, h' i, pow_add]

/-- An index whose entries are roots of size `σ s` has size at most `σ (s + 3)`, by the rational
root theorem for the entries and their inverses. -/
theorem IndexSizeLE.of_mem_smallPolyRoots {σ : GrowthScale} {s : ℕ}
    (small : ∀ i, χ i ∈ Size.smallPolyRoots (σ s) ∅) : IndexSizeLE (σ (s + 3)) χ := fun i =>
  -- The numerator is at most the denominator of the inverse.
  calc (χ i).num.natAbs + (χ i).den ≤ (χ i)⁻¹.den + (χ i).den := by grind [Rat.den_inv]
    _ ≤ 2 ^ σ (s + 2) + 2 ^ σ s := add_le_add
      (Size.den_le_of_mem_smallPolyRoots (Size.inv_mem_smallPolyRoots (small i)))
      (Size.den_le_of_mem_smallPolyRoots (small i))
    _ ≤ 2 ^ σ (s + 3) := by small

@[simp] theorem character_zero_left (s : Fin n → ℂ) : character 0 s = 1 := by
  simp [character, dotProduct]

theorem character_add_left (χ χ' : Fin n → ℚ) (s : Fin n → ℂ) :
    character (χ + χ') s = character χ s * character χ' s := by
  simp [character, dotProduct, add_mul, mul_add, Finset.sum_add_distrib, exp_add]

/-! ### Translates -/

theorem slash_apply_eq_zero_iff (hμ : μ ∈ D.domain) : slash k γ F μ = 0 ↔ F (γ • μ) = 0 := by
  simp [slash, automorphyFactor_ne_zero hμ]

theorem slash_congr (eq : EqOn F G D.domain) : EqOn (slash k γ F) (slash k γ G) D.domain :=
  fun _ hμ => congrArg (_ * ·) (eq (realAut_smul_mem γ hμ))

theorem slash_mul : slash (k + l) γ (F * G) = slash k γ F * slash l γ G :=
  funext fun _ => by simp [slash, pow_add, field]

theorem slash_tsum {ι : Type} (F : ι → (Fin n → ℂ) → ℂ) :
    slash k γ (∑' i, F i ·) μ = ∑' i, slash k γ (F i) μ := tsum_mul_left.symm

/-- **The cocycle relation**: `(F ∣ γ) ∣ β = F ∣ γ β` on the domain. -/
theorem slash_slash (hμ : μ ∈ D.domain) (β : D.realAut) :
    slash k β (slash k γ F) μ = slash k (γ * β) F μ := by
  simp [slash, automorphyFactor_mul hμ, mul_smul, mul_pow]

/-! ### Lifts to frames -/

section Lifts

variable (lifts : D.frameBundle.IsHomogeneousLift k F f)
include lifts

/-- If `f` is the lift of `F`, then `f` after the pull-back along `γ⁻¹` is the lift of `F ∣ γ`. -/
theorem isHomogeneousLift_slash (γ : D.realAut) :
    D.frameBundle.IsHomogeneousLift k (slash k γ F) (f ∘ pull (γ⁻¹.1.1.map ofReal)) := by
  -- A frame `B` at `μ` gives a frame `B'` at `γ μ`, which `γ` pulls back to `B`.
  intro μ B hB
  let B' := pull (γ⁻¹.1.1.map ofReal) B
  have hB' : D.IsFrame (γ • μ) B' := IsFrame.pull_realAut hB γ⁻¹
  have back : pull (γ.1.1.map ofReal) B' = B := by
    rw [← pull_mul, ← map_ofReal_mul]
    ext
    simp [pull]
  calc f B' * D.frameBundle.relativeDet B ^ k
    _ = automorphyFactor γ μ ^ k * (f B' * D.frameBundle.relativeDet B' ^ k) := by
      rw [← back, hB'.relativeDet_pull, mul_pow, mul_left_comm]
    _ = automorphyFactor γ μ ^ k * F (γ • μ) := by rw [lifts _ _ hB']

/-- A function `F` has Jacobi index `χ` if and only if pulling frames back by `1 + ad s`, for `s` of
degree two, multiplies its lift `f` by `exp (2 π i χ(s))`. -/
theorem hasJacobiIndex_iff : D.HasJacobiIndex χ F ↔
    ∀ s ∈ D.gradedPiece ℂ 2, ∀ μ B, D.IsFrame μ B →
      f (pull (1 + D.ad ℂ s) B) = character χ s * f B := by
  -- Two functions agree on the domain if and only if their lifts agree on frames.
  refine forall₂_congr fun s hs => ?_
  have translate : D.frameBundle.IsHomogeneousLift k (fun μ => F (μ - s))
      fun B => f (pull (1 + D.ad ℂ s) B) := fun μ B hB => by
    obtain ⟨moved, det_eq⟩ := IsFrame.pull_one_add_ad hB hs
    rw [← det_eq, lifts _ _ moved]
  have multiple : D.frameBundle.IsHomogeneousLift k (character χ s * F ·) (character χ s * f ·) :=
    fun μ B hB => by rw [mul_assoc, lifts μ B hB]
  exact translate.eqOn_iff multiple

omit lifts in
/-- A translate of a function of Jacobi index `χ` has Jacobi index `χ`. -/
theorem HasJacobiIndex.slash (index : D.HasJacobiIndex χ F) (γ : D.realAut) :
    D.HasJacobiIndex χ (slash k γ F) := by
  -- Pass to the lifts. The matrix `g` of `γ⁻¹` fixes `s`, so it commutes with `1 + ad s`.
  obtain ⟨f, lifts⟩ := D.frameBundle.exists_isHomogeneousLift k F
  refine (hasJacobiIndex_iff (isHomogeneousLift_slash lifts γ)).2 fun s hs μ B hB => ?_
  set g := γ⁻¹.1.1.map ofReal
  have commute : g * D.ad ℂ s = D.ad ℂ s * g :=
    ((IsRealAut.isAutomorphism γ⁻¹.2).isHom s).trans (by rw [IsRealAut.map_mulVec_eq γ⁻¹.2 hs])
  calc f (pull g (pull (1 + D.ad ℂ s) B))
    _ = f (pull (1 + D.ad ℂ s) (pull g B)) := by simp [← pull_mul, mul_add, add_mul, commute]
    _ = character χ s * f (pull g B) :=
      (hasJacobiIndex_iff lifts).1 index s hs _ _ (hB.pull_realAut γ⁻¹)

/-- Let `F` have Jacobi index `χ`, and let `f B = F μ / det B ^ k` be its lift to frames. Then `F`
satisfies the growth condition of forms if and only if `f` is bounded on each orbit of the real
automorphisms. -/
theorem growth_iff_bounded_on_orbits (index : D.HasJacobiIndex χ F) :
    ((slash k · F D.basePoint) =O[⊤] fun _ : D.realAut => (1 : ℝ)) ↔
      ∀ μ B, D.IsFrame μ B → ∃ C : ℝ, ∀ a, D.IsRealAut a → ‖f (pull (a.map ofReal) B)‖ ≤ C := by
  simp only [isBigO_top, norm_one, mul_one]
  constructor
  · -- Let `B` be a frame at `μ = a₀ μ₀ - s`. On its orbit the values of `f` are the
    -- `(F ∣ a⁻¹ a₀) μ₀` times a constant `c`.
    rintro ⟨C, bound⟩ μ B hB
    obtain ⟨a₀, s, hs, rfl⟩ := exists_eq_smul_basePoint_sub hB.1
    let d := D.frameBundle.relativeDet B
    let j := automorphyFactor a₀ D.basePoint
    have ne : j ≠ 0 := automorphyFactor_ne_zero basePoint_mem a₀
    let c := character χ s / (j ^ k * d ^ k)
    refine ⟨‖c‖ * C, fun a ha => ?_⟩
    lift a to D.realAut using ha
    have value := calc f (pull (a.1.1.map ofReal) B)
      _ = slash k a⁻¹ F (a₀ • D.basePoint - s) / d ^ k :=
        (isHomogeneousLift_slash lifts a⁻¹).eq_div hB
      _ = c * (j ^ k * slash k a⁻¹ F (a₀ • D.basePoint)) := by
        rw [index.slash a⁻¹ s hs _ (realAut_smul_mem a₀ basePoint_mem)]
        simp [c, field]
      _ = c * slash k (a⁻¹ * a₀) F D.basePoint := congrArg _ (slash_slash basePoint_mem a₀)
    grw [value, norm_mul, bound]
  · -- The values `(F ∣ a) μ₀` are those of `f` on the orbit of the standard frame at the base
    -- point.
    intro bounded
    obtain ⟨C, bound⟩ := bounded _ _ (isFrame_frame basePoint_mem)
    refine ⟨C, fun a => ?_⟩
    rw [← (isHomogeneousLift_slash lifts a).eqOn basePoint_mem]
    exact bound _ a⁻¹.2

end Lifts

/-! ### Forms -/

/-- Constants are automorphic forms of weight `0` and index `0`. -/
theorem isAutomorphicForm_const (c : ℂ) : D.IsAutomorphicForm Γ 0 0 fun _ => c where
  holomorphic := ChartedSet.isHolomorphic_const c
  invariant := by simp [slash, EqOn]
  index := by simp [HasJacobiIndex]
  growth := by simpa [slash] using isBigO_const_one ℝ c _

namespace IsAutomorphicForm

variable (hF : D.IsAutomorphicForm Γ k χ F)
include hF

/-- Whether a function is a form depends only on its values on the domain. -/
theorem congr (eq : EqOn G F D.domain) : D.IsAutomorphicForm Γ k χ G where
  holomorphic := hF.holomorphic.congr eq.symm
  invariant γ hγ := ((slash_congr eq).trans (hF.invariant γ hγ)).trans eq.symm
  index s hs μ hμ := by
    rw [eq hμ, ← hF.index s hs μ hμ, sub_eq_add_neg, eq (add_mem_domain hμ (neg_mem hs))]
  growth := hF.growth.congr_left fun _ => (slash_congr eq basePoint_mem).symm

/-- The product of two automorphic forms is an automorphic form; weights and indices add. -/
theorem mul (hG : D.IsAutomorphicForm Γ l χ' G) :
    D.IsAutomorphicForm Γ (k + l) (χ + χ') (F * G) where
  holomorphic := hF.holomorphic.mul hG.holomorphic
  invariant γ hγ μ hμ := by simp [slash_mul, hF.invariant γ hγ hμ, hG.invariant γ hγ hμ]
  index s hs μ hμ := by
    simp only [Pi.mul_apply, hF.index s hs μ hμ, hG.index s hs μ hμ, character_add_left,
      mul_mul_mul_comm]
  growth := by simpa [slash_mul] using hF.growth.mul hG.growth

/-- The translate of a form by a real automorphism is a form for the trivial group, of the same
weight and index. -/
protected theorem slash (γ : D.realAut) : D.IsAutomorphicForm ⊥ k χ (slash k γ F) where
  holomorphic := by
    -- The lift of the translate is the lift `f` of `F` after a linear map `L` of frames, the
    -- product with a fixed matrix.
    obtain ⟨f, lifts⟩ := D.frameBundle.exists_isHomogeneousLift k F
    let L : D.CovectorMatrix →ₗ[ℂ] D.CovectorMatrix := mulLeftLinearMap _ ℂ (γ⁻¹.1.1.map ofReal)ᵀ
    have analytic : AnalyticOn ℂ (f ∘ L) D.frameSet :=
      ((analyticOn_iff_isHolomorphic lifts).2 hF.holomorphic).comp
        (L.toContinuousLinearMap.analyticOn _) fun _ ⟨_, hB⟩ => ⟨_, hB.pull_realAut γ⁻¹⟩
    exact (analyticOn_iff_isHolomorphic (isHomogeneousLift_slash lifts γ)).1 analytic
  invariant β hβ μ hμ := by rw [slash_slash hμ, Subgroup.mem_bot.1 hβ, map_one, mul_one]
  index := hF.index.slash γ
  -- By the cocycle relation the function on the group is translated by `γ`.
  growth := (hF.growth.comp_tendsto (k := (γ * ·)) Filter.tendsto_top).congr_left
    fun a => (slash_slash basePoint_mem a).symm

end IsAutomorphicForm

variable (D Γ k χ) in
/-- The vector space of the automorphic forms for `Γ` of weight `k` and Jacobi index `χ`. -/
def automorphicFormsOfIndex : Submodule ℂ ((Fin n → ℂ) → ℂ) where
  carrier := {F | D.IsAutomorphicForm Γ k χ F}
  zero_mem' := ⟨ChartedSet.isHolomorphic_const 0, by simp [EqOn],
    by simp [HasJacobiIndex], (isBigO_zero ..).congr_left (by simp)⟩
  add_mem' hF hG := {
    holomorphic := hF.holomorphic.add hG.holomorphic
    invariant γ hγ μ hμ := by simp [hF.invariant γ hγ hμ, hG.invariant γ hγ hμ]
    index s hs μ hμ := by simp [hF.index s hs μ hμ, hG.index s hs μ hμ, mul_add]
    growth := by simpa using hF.growth.add hG.growth }
  smul_mem' c _ hF := by simpa using! (isAutomorphicForm_const c).mul hF

end GradedShimuraDatum
