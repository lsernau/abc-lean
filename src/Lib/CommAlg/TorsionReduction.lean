import Lib.Valuation.LinearAlgebra.MaxValue

/-!
# Reduction is injective on torsion prime to the residue characteristic

This file proves the classical injectivity of reduction on torsion points from the group law alone.
Let `K` be a field with a valuation `v`, and let `U` map a commutative group to projective space
over `K`. If `U g` and `U (g + t)` have the same reduction, and `U (g + n • t) = U g` with
`v n = 1`, then `U (g + t) = U g` (`Valuation.SameReduction.eq_of_torsion`). The hypothesis, a form
of good reduction, concerns families of points: if two families are points of projective space over
a local ring of functions (`IsDefinedOver`), then so is their difference.

The idea is that a group law is additive to first order. The functions of a set of steps that are
additive to first order form a local ring, and it holds the affine coordinates after steps by `t`.
So in `n` steps they change by `n` times the change in one step, up to smaller terms, and Nakayama's
lemma concludes. The result is applied to plane cubics and to theta functions.

Reference: Silverman, The Arithmetic of Elliptic Curves, VII.3.1; Serre, Tate, Good reduction of
abelian varieties, 1968.
-/

open Finset IsLocalRing

namespace Ideal

variable {R : Type*} [CommRing R] (𝔞 : Ideal R) (ι : Type*) [Fintype ι]

/-- The ring of functions `F` on the subsets of `ι` that are additive to first order in the ideal
`𝔞`. They are constant modulo `𝔞`, and modulo `𝔞²` the increment from `∅` to `ι` is the sum of the
increments from `∅` to the singletons. By Taylor's formula, an example is a polynomial evaluated at
the vertices of the cube `{0, a}^ι` with `a ∈ 𝔞`. -/
def firstOrderAdditive : Subalgebra R (Finset ι → R) where
  carrier := {F | (∀ T, F T - F ∅ ∈ 𝔞) ∧ ∑ i, (F {i} - F ∅) - (F univ - F ∅) ∈ 𝔞 * 𝔞}
  algebraMap_mem' c := by simp
  add_mem' := fun ⟨const, additive⟩ ⟨const', additive'⟩ ↦ by
    simp only [Set.mem_ofPred, Pi.add_apply, add_sub_add_comm, sum_add_distrib]
    exact ⟨fun T ↦ add_mem (const T) (const' T), add_mem additive additive'⟩
  mul_mem' := fun {F G} ⟨const, additive⟩ ⟨const', additive'⟩ ↦ by
    refine ⟨fun T ↦ 𝔞.mul_sub_mul_mem (const T) (const' T), ?_⟩
    -- Leibniz's rule holds up to the product of the increments, which lies in `𝔞²`.
    have leibniz (T) : F T * G T - F ∅ * G ∅ =
        F ∅ * (G T - G ∅) + G ∅ * (F T - F ∅) + (F T - F ∅) * (G T - G ∅) := by ring
    have small (T) : (F T - F ∅) * (G T - G ∅) ∈ 𝔞 * 𝔞 := mul_mem_mul (const T) (const' T)
    simp only [Pi.mul_apply, leibniz, sum_add_distrib, add_sub_add_comm, ← mul_sum, ← mul_sub]
    exact add_mem (add_mem (mul_mem_left _ _ additive') (mul_mem_left _ _ additive))
      (sub_mem ((𝔞 * 𝔞).sum_mem fun i _ ↦ small _) (small _))

/-- For a proper ideal of a local ring, the functions that are additive to first order form a local
ring. -/
theorem isLocalRing_firstOrderAdditive [IsLocalRing R] (le : 𝔞 ≤ maximalIdeal R) :
    IsLocalRing (𝔞.firstOrderAdditive ι) := by
  -- Evaluation at `∅` is a local homomorphism to `R`. If the value at `∅` is a unit, so are all
  -- values. Then the function is a unit in the ring of all functions, which is integral over `A`.
  let A := 𝔞.firstOrderAdditive ι
  have : Algebra.IsIntegral A (Finset ι → R) := .tower_top R
  let eval := (Pi.evalRingHom _ ∅).comp A.val.toRingHom
  have : IsLocalHom eval := .mk fun x origin ↦ by
    refine .of_map (algebraMap A (Finset ι → R)) x (Pi.isUnit_iff.2 fun T ↦ ?_)
    by_contra nonunit
    exact ((maximalIdeal R).sub_mem_iff_right nonunit).1 (le (x.prop.left T)) origin
  exact eval.domain_isLocalRing

end Ideal

namespace Valuation

variable {K G κ I : Type} {Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation K Γ) [Fintype κ]

local notation "O" => v.valuationSubring
local notation "ℙ" => MulAction.orbitRel.Quotient Kˣ (κ → K)

/-- A family `f` of projective points, each a class `⟦x⟧` of vectors up to nonzero scalars,
is *defined over* the ring `A` of integral functions of `T`: there is a vector over `A` with a unit
among its coordinates whose value at each `T` lies in the class `f T`. If `A` is local, this says
that the family is a point of projective space over `A`. -/
def IsDefinedOver (A : Subalgebra O (I → O)) (f : I → ℙ) : Prop :=
  ∃ s : κ → A, (∀ T, ⟦fun c ↦ ((s c).1 T : K)⟧ = f T) ∧ ∃ c, IsUnit (s c)

variable {v} {A : Subalgebra v.valuationSubring (I → v.valuationSubring)}

/-- A member of a local ring of integral functions is a unit if and only if its value at a given
index `o` is a unit. -/
theorem isUnit_iff_apply [IsLocalRing A] (o : I) (x : A) : IsUnit x ↔ IsUnit (x.1 o) := by
  -- Evaluation at `o` maps `A` onto the valuation ring, so it is a local homomorphism.
  let eval := (Pi.evalRingHom _ o).comp A.val.toRingHom
  have : IsLocalHom eval := .of_surjective _ fun y ↦ ⟨algebraMap O A y, rfl⟩
  exact (isUnit_map_iff eval x).symm

/-- Let `A` be a local ring of functions on `I` with values in the valuation ring, and fix `o : I`.
The projective points with the coordinates `f T` are defined over `A` (`IsDefinedOver`) if and only
if some vector `s` over `A` has values `μ T • f T`, and the largest coordinate of `μ o • f o` has
valuation one. -/
theorem isDefinedOver_iff [IsLocalRing A] (o : I) {f : I → κ → K} :
    v.IsDefinedOver A (⟦f ·⟧) ↔ ∃ (s : κ → A) (μ : I → K),
      (∀ T c, ((s c).1 T : K) = μ T * f T c) ∧ v (μ o) * maxValue v (f o) = 1 := by
  refine exists_congr fun s ↦ ?_
  -- The values at `o` are integral, so one is a unit if and only if the largest has valuation one.
  let value (T c) : K := (s c).1 T
  have primitive : (∃ c, IsUnit (s c)) ↔ maxValue v (value o) = 1 := by
    have integral (c) : v (value o c) ≤ 1 := ((s c).1 o).2
    have unit (c) : IsUnit (s c) ↔ v (value o c) = 1 :=
      (isUnit_iff_apply o _).trans (valuationSubring.integers v).isUnit_iff_valuation_eq_one
    simp [unit, maxValue, le_antisymm_iff, integral, Finset.le_sup_iff, bot_eq_zero]
  constructor
  · intro ⟨represents, unit⟩
    choose μ _ (scaled : ∀ T, value T = μ T • f T) using
      fun T ↦ Units.mk_eq_mk_iff.1 (represents T)
    exact ⟨μ, fun T ↦ congrFun (scaled T), by rwa [← maxValue_smul, ← scaled, ← primitive]⟩
  · intro ⟨μ, entries, one⟩
    have scaled (T) : value T = μ T • f T := funext (entries T)
    obtain ⟨c, unit⟩ : ∃ c, IsUnit (s c) := by rwa [primitive, scaled, maxValue_smul]
    -- The unit `s c` has no zero, so the scalars are not zero.
    have ne (T) : μ T * f T c ≠ 0 := by
      simpa [← entries] using ((isUnit_iff_apply T _).1 unit).ne_zero
    exact ⟨fun T ↦ Units.mk_eq_mk_iff.2 ⟨_, left_ne_zero_of_mul (ne T), scaled T⟩, c, unit⟩

omit [Fintype κ] in
/-- **Affine coordinates lie in `A`.** Let a family of points be defined over the local ring `A`,
and let one member `f o` have integral coordinates `w` in the affine chart `j`. Then the coordinate
`k` in this chart is a member `F` of `A`. -/
theorem IsDefinedOver.exists_apply_eq [IsLocalRing A] {f : I → ℙ} (hf : v.IsDefinedOver A f) {j o}
    {w : κ → O} (w_one : w j = 1) (hw : ⟦fun c ↦ (w c : K)⟧ = f o) (k) : ∃ F : A,
      ∀ (T) {z : κ → O}, z j = 1 → ⟦fun c ↦ (z c : K)⟧ = f T → F.1 T = z k := by
  -- The value at `T` of the given vector `s` is `s j` times the affine coordinates `z` of the
  -- point.
  obtain ⟨s, represents, c, unit_c⟩ := hf
  have multiple_of {T} {z : κ → O} (one : z j = 1) (hz : ⟦fun c ↦ (z c : K)⟧ = f T) (c) :
      (s c).1 T = (s j).1 T * z c := by
    obtain ⟨μ, -, scaled⟩ := Units.mk_eq_mk_iff.1 ((represents T).trans hz.symm)
    have entry (c) : ((s c).1 T : K) = μ * z c := congrFun scaled c
    exact Subtype.ext (by simp [entry, one])
  -- At `o` the function `s j` divides a unit, so it is a unit in `A`. Take `F = s k / s j`.
  have unit_j : IsUnit (s j) := by
    rw [isUnit_iff_apply o] at unit_c ⊢
    exact isUnit_of_dvd_unit ⟨w c, multiple_of w_one hw c⟩ unit_c
  obtain ⟨F, quotient : s k = s j * F⟩ := unit_j.dvd
  exact ⟨F, fun T _ one hz ↦ ((isUnit_iff_apply T _).1 unit_j).mul_left_cancel
    (by simp [← multiple_of one hz, quotient])⟩

variable [Nonempty κ]

/-- **Reduction is injective on torsion prime to the residue characteristic.** Let `U` map a
commutative group to projective space, as for an abelian variety. The hypothesis `sub` expresses
good reduction for the valuation `v`: if two families of points, indexed by a set `I`, are defined
over a local ring `A` of functions on `I` (`IsDefinedOver`), then so is their difference. Let `U g`
and `U h` have coordinates `x` and `y` with the same reduction. If `g + n • (h - g)` goes to the
same point as `g`, and `v n = 1`, then so does `h`. -/
theorem SameReduction.eq_of_torsion [AddCommGroup G] {U : G → ℙ} {g h : G} {x y : κ → K}
    (same : v.SameReduction x y) (hx : ⟦x⟧ = U g) (hy : ⟦y⟧ = U h)
    (sub : ∀ {I : Type} [Nonempty I] {A : Subalgebra O (I → O)} [IsLocalRing A] {f f' : I → G},
      v.IsDefinedOver A (U ∘ f) → v.IsDefinedOver A (U ∘ f') → v.IsDefinedOver A (U ∘ (f - f')))
    {n : ℕ} (unit : v n = 1) (period : U (g + n • (h - g)) = U g) : U h = U g := by
  -- In the chart `j` of a largest coordinate, let `p` and `q` be the affine coordinates of `h` and
  -- `g`. Their differences generate a proper ideal `𝔞`. We show `𝔞 ≤ 𝔞²`, and Nakayama's lemma
  -- gives `𝔞 = 0`.
  classical
  obtain ⟨j, largest⟩ := exists_eq_maxValue v x
  have minor (c) : v (x j * y c - x c * y j) < v (x j * y j) := by
    simpa [largest, same.eq_maxValue largest] using sameReduction_iff_minor_lt.1 same j c
  have ⟨x_ne, y_ne⟩ : x j ≠ 0 ∧ y j ≠ 0 := by simpa using (minor j).ne_zero
  have close (c) : v (y c / y j - x c / x j) < 1 := by
    simpa [div_sub_div, div_lt_one₀, zero_lt_iff, mul_comm, x_ne, y_ne] using minor c
  let p (c) : O := ⟨y c / y j, (eq_maxValue_iff y_ne).1 (same.eq_maxValue largest) c⟩
  let q (c) : O := ⟨x c / x j, (eq_maxValue_iff x_ne).1 largest c⟩
  have ⟨p_one, q_one⟩ : p j = 1 ∧ q j = 1 := by simp [Subtype.ext_iff, p, q, x_ne, y_ne]
  have affine {z : κ → K} (ne : z j ≠ 0) : (⟦(z · / z j)⟧ : ℙ) = ⟦z⟧ :=
    Units.mk_eq_mk_iff.2 (.div ne)
  have hp : ⟦fun c ↦ (p c : K)⟧ = U h := (affine y_ne).trans hy
  have hq : ⟦fun c ↦ (q c : K)⟧ = U g := (affine x_ne).trans hx
  let 𝔞 := Ideal.span (.range (p - q))
  have le_iff {𝔟} : 𝔞 ≤ 𝔟 ↔ ∀ c, p c - q c ∈ 𝔟 := Ideal.span_le.trans Set.range_subset_iff
  have proper : 𝔞 ≤ maximalIdeal O :=
    le_iff.2 fun c ↦ v.mem_maximalIdeal_iff.2 (close c)
  suffices square : 𝔞 ≤ 𝔞 * 𝔞 by
    have zero : 𝔞 = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson 𝔞 𝔞
      (Submodule.fg_span (Set.finite_range _)) square (by rwa [ringJacobson_eq_maximalIdeal])
    have eq : p = q := funext fun c ↦ sub_eq_zero.1 (le_iff.1 zero.le c)
    rw [← hp, ← hq, eq]
  refine le_iff.2 fun k ↦ ?_
  -- The functions that are additive to first order in `𝔞` form a local ring `A`. The families
  -- defined over `A` form a group. It contains the constant family `g`, and the family that jumps
  -- from `g` to `h` when `i ∈ T`.
  let A := 𝔞.firstOrderAdditive (Fin n)
  have : IsLocalRing A := 𝔞.isLocalRing_firstOrderAdditive _ proper
  have constant : v.IsDefinedOver A (U ∘ fun _ ↦ g) :=
    ⟨fun c ↦ algebraMap O A (q c), fun _ ↦ hq, j, by simp [q_one]⟩
  let Λ : AddSubgroup (Finset (Fin n) → G) := .ofSub {f | v.IsDefinedOver A (U ∘ f)}
    ⟨_, constant⟩ fun f hf f' hf' ↦ sub_eq_add_neg f f' ▸ sub hf hf'
  let jump (i : Fin n) (T : Finset (Fin n)) := if i ∈ T then h else g
  have jump_mem (i) : jump i ∈ Λ := by
    have additive (c) : (if i ∈ · then p c else q c) ∈ A :=
      ⟨by simp [ite_sub, apply_ite (· ∈ 𝔞), le_iff.1 le_rfl], by simp [ite_sub, -sum_sub_distrib]⟩
    refine ⟨fun c ↦ ⟨_, additive c⟩, fun T ↦ ?_, j, (isUnit_iff_apply ∅ _).2 (by simp [q_one])⟩
    by_cases hT : i ∈ T <;> simp [jump, hT, hp, hq]
  -- So the family `T ↦ g + |T| (h - g)` is defined over `A`.
  have mem : (g + #· • (h - g)) ∈ Λ := by
    convert Λ.add_mem constant
      (sum_mem fun i (_ : i ∈ univ) ↦ Λ.sub_mem (jump_mem i) constant) using 2
    simp [jump, ite_sub, -sum_sub_distrib, smul_sub]
  -- Its affine coordinate `k` is a member `F` of `A`. It is `q k` at `∅` and, by periodicity, after
  -- all `n` jumps, and it is `p k` after one jump.
  obtain ⟨F, values⟩ := IsDefinedOver.exists_apply_eq mem (o := ∅) q_one (by simpa) k
  have empty : F.1 ∅ = q k := values ∅ q_one (by simpa)
  have full : F.1 univ = q k := values univ q_one (by simpa [period])
  have edge (i) : F.1 {i} = p k := values {i} p_one (by simpa)
  -- By additivity `n (p k - q k)` lies in `𝔞²`, and `n` is a unit.
  have additive : n * (p k - q k) ∈ 𝔞 * 𝔞 := by
    simpa [empty, full, edge, mul_sub] using F.prop.right
  rwa [Ideal.unit_mul_mem_iff_mem _ ((valuationSubring.integers v).isUnit_of_one' unit)] at additive

end Valuation
