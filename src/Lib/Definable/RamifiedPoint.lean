import Lib.Definable.SmallSet
import Lib.Elimination.Root.Sign
import Lib.NumberField.Place.FewPlaces

/-!
# Points of bounded degree that are much ramified

This file finds, on a variety of positive dimension over `ℚ̄`, points of bounded degree that are
ramified at a prime whose logarithm is at least a fixed share of their height. The *mass* of a set
of places is its logarithmic size (`OutsideFewPlaces`); the places above a prime `ℓ` have the mass
`log ℓ`. For
arbitrarily large `T` some point `y` off a given hypersurface has bounded degree over some number
field `K` and height at most `T`, while the places whose inertia group fixes `K` and not `y` have a
mass above a fixed share of `T` (`IsSmallFamily.exists_not_outsideFewPlaces`). Take independent
coordinates as parameters, among them a given transcendental one. Give it the value `√ℓ`, with `ℓ` a
large prime, and the others fixed general values; then `y` is ramified at all places above `ℓ`, and
`K` at none.

The variety is given by a generic point `x`, and its points are the specialisations of `x`. A
polynomial *of size `b` over `S`* arises from an integer polynomial of degree at most `b` and
`ℓ¹`-norm at most `2 ^ b` by substituting elements of `S` for some variables, and a *root of size
`b`* is a root of a nonzero one. Sizes are terms of a fast growing sequence `σ`. The coordinates of
`x` are roots of size `σ s` over `ℚ̄` and algebraically independent parameters (`IsSmallFamily`);
this bounds the degree. The result is used in `New.Mixed.Dichotomy.Transcendental`.
-/

open Filter Function IntermediateField MvPolynomial NumberField Set

namespace Size.IsSmallFamily

local notation "ℚ̄" => AlgebraicNumber

variable {κ : Type} [Fintype κ] {σ : GrowthScale} {s : ℕ} {x : κ → ℂ} {F : MvPolynomial κ ℚ̄}
  (family : IsSmallFamily σ s (univ : Set ℚ̄) (range x)) {k : κ} (moves : Transcendental ℚ (x k))
  (ne : aeval x F ≠ 0)
include family moves ne

/-- **A specialisation with a prescribed coordinate.** Let `x` be a generic point of a variety over
`ℚ̄`, with `x k` transcendental (`moves`) and degree bounded by a term `σ s` of a fast growing
sequence (`family`), and let `F(x) ≠ 0`. Each algebraic number `w` outside a finite set `S` is the
coordinate `y k` of a point `y` of the variety with `F(y) ≠ 0`. All coordinates of `y` are algebraic
over `w` and `S`, by integer equations of degree and logarithmic height at most `σ (s + 10)`. -/
theorem exists_specializesOver_apply_eq : ∃ S : Set ℚ̄, S.Finite ∧ ∀ w ∉ S, ∃ y,
    SpecializesOver ℚ̄ x y ∧ aeval y F ≠ 0 ∧ (∀ i, y i ∈ smallPolyRoots (σ (s + 10)) (insert w S)) ∧
      y k = w := by
  -- Choose among the coordinates a transcendence basis `u` that contains `x k`. Send it to a tuple
  -- with `x k ↦ w` and no small relation. A place that does so is finite at `x` and keeps
  -- `F(x) ≠ 0`.
  let φ := algebraMap ℚ̄ ℂ
  let x₀ (_ : Unit) := x k
  obtain ⟨J, -, over_k, algebraic⟩ :=
    exists_finset_algebraicIndependent_card_eq_pointDim (K := adjoin ℚ̄ (range x₀)) x
  let u : J ⊕ Unit → ℂ := Sum.elim (x ·) x₀
  have free₀ : AlgebraicIndependent ℚ̄ x₀ :=
    algebraicIndependent_unique_type_iff.2 (moves.extendScalars _)
  have free : AlgebraicIndependent ℚ̄ u := free₀.sumElim (algebraicIndependent_adjoin_iff.1 over_k)
  replace algebraic (i) : IsAlgebraic (adjoin ℚ̄ (range u)) (x i) := by
    rw [Sum.elim_range, union_comm, ← adjoin_adjoin_left]
    exact algebraic i
  -- The coordinates are small roots over `u` and finitely many constants `C`.
  obtain ⟨C, -, -, over_B : ∀ i, x i ∈ smallPolyRoots (σ (s + 10)) (φ '' C ∪ range u)⟩ :=
    exists_finset_forall_mem_smallPolyRoots fun i => family.mem_smallPolyRoots_of_isAlgebraic
      (by grind) ⟨i, rfl⟩ (algebraic i) le_rfl
  set B := φ '' C ∪ range u
  -- Over `B` the inverse of `F(x)` is a root of some size `σ t`.
  have F_mem : aeval x F ∈ algebraicClosure (adjoin ℚ B) ℂ :=
    eval₂_mem (fun m _ => IsIntegral.tower_top (F.coeff m).2) fun i =>
      (isAlgebraic_of_mem_smallPolyRoots (subset_adjoin ℚ B) (over_B i)).isIntegral
  obtain ⟨t, lt, inverse⟩ : ∃ t > s + 10, (aeval x F)⁻¹ ∈ smallPolyRoots (σ t) B :=
    ((eventually_gt_atTop _).and (σ.strictMono.tendsto_atTop.eventually
      (eventually_mem_smallPolyRoots (inv_mem F_mem).isAlgebraic))).exists
  -- The tuples with a relation of this size over `C` lie on a hypersurface. Fix a tuple `c` off it.
  obtain ⟨Q, Q_ne, -, vanishes⟩ :=
    exists_common_equation_of_hasSmallRelation (τ := J) C.finite_toSet le_rfl (σ t)
  obtain ⟨c, off⟩ : ∃ c, eval c Q ≠ 0 := by simpa [MvPolynomial.funext_iff] using Q_ne
  have general : ¬ HasSmallRelation (σ t) C c := fun related => off (vanishes ℚ̄ c (by simpa))
  -- Let `S` be the set of roots of this size over `C` and `c`. For `w ∉ S` the tuple `a = (c, w)`
  -- has no such relation.
  let S := smallPolyRoots (σ t) (C ∪ range c)
  refine ⟨S, finite_smallPolyRoots (toFinite _), fun w notMem => ?_⟩
  let a := Sum.elim c fun _ : Unit => w
  have free_a : ¬ HasSmallRelation (σ t) C a := hasSmallRelation_sumElim_iff.not.2
    (not_or.2 ⟨general, mt mem_smallPolyRoots_iff_hasSmallRelation.2 notMem⟩)
  -- So a place `π` with `u ↦ a` is finite at `x` and `1 / F(x)`, and keeps the equations of `x`.
  obtain ⟨π, value : π.toSpecialization ∘ u = a,
      generic : π.toSpecialization.IsGenericUpTo (σ t) B⟩ :=
    (free.specializesOver a).exists_isGenericUpTo (T := id) (by simpa using free_a)
  have mem (i) : x i ∈ π.ring := generic (mem_smallPolyRoots_of_le (over_B i) lt.le)
  let y := π.toSpecialization ∘ x
  have y_ne : aeval y F ≠ 0 := by
    rw [← π.toSpecialization_aeval mem]
    exact π.toSpecialization.map_ne_zero (π.isAlgHomOn.aeval_mem mem F) (generic inverse) ne
  have values : π.toSpecialization '' B ⊆ insert w S := calc
    _ = ↑C ∪ range a := by
      simp only [B, φ, image_union, image_image, ← range_comp, value, π.toSpecialization_algebraMap]
      simp
    _ = insert w (↑C ∪ range c) := by simp [a]
    _ ⊆ insert w S := insert_subset_insert fun _ => mem_smallPolyRoots_of_mem
  have root (i) : y i ∈ smallPolyRoots (σ (s + 10)) (insert w S) :=
    smallPolyRoots_mono le_rfl values (generic.val_mem_smallPolyRoots (over_B i))
  exact ⟨y, π.specializesOver mem, y_ne, root, congrFun value (.inr ())⟩

/-- **Points of bounded degree that are much ramified.** Let `x` be a generic point of a variety
over `ℚ̄` with `x k` transcendental, let its at most `σ s` coordinates form a small family of level
`s` (`IsSmallFamily`), and let `F(x) ≠ 0`. There are a number field `K` containing a given algebraic
number, a real `T ≥ B` for a given `B`, and a point `y` of the variety with `F(y) ≠ 0` and these
properties. Its coordinates have degree at most `σ (s + 40)` over `K`, and its height as a
projective point (`absLogHeight`) is at most `T`. And `y` is
much ramified: the places whose inertia group fixes `K` and moves `y k` have a *mass* above
`T / σ (s + 41)` (`OutsideFewPlaces`). All places above a prime `ℓ` together have the mass `log ℓ`,
and those above a prime of a number field have the share given by its local degree. -/
theorem exists_not_outsideFewPlaces (card : Fintype.card κ ≤ σ s) (ζ : ℚ̄) (B : ℕ) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K), ↑ζ ∈ K ∧
      ∃ T ≥ (B : ℝ), ∃ y : κ → ℚ̄, SpecializesOver ℚ̄ x y ∧ aeval y F ≠ 0 ∧
        (∀ i, ↑(y i) ∈ smallPolyRoots (σ (s + 40)) (K : Set ℂ)) ∧ absLogHeight y ≤ T ∧
        ¬OutsideFewPlaces (T / σ (s + 41)) fun v =>
          K ≤ v.v.inertiaField → ↑(y k) ∈ v.v.inertiaField := by
  -- Let `K` contain the constants `S`. Let `w` be a square root of a prime `ℓ > |disc K|`, so large
  -- that `h(w) = (log ℓ) / 2` exceeds `B` and the heights in `S`. Then `w ∉ S`.
  obtain ⟨S, finite, points⟩ := family.exists_specializesOver_apply_eq moves ne
  lift S to Finset ℚ̄ using finite
  let φ := algebraMap ℚ̄ ℂ
  let K := adjoin ℚ (φ '' insert ζ S)
  have in_K : φ '' insert ζ S ⊆ K := subset_adjoin ..
  have : FiniteDimensional ℚ K := finiteDimensional_adjoin (forall_mem_image.2 fun c _ => c.2)
  have grows : Tendsto (fun ℓ : ℕ => Real.log ℓ / 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const two_pos
  obtain ⟨ℓ, prime, discr_lt, large, B_le⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ (discr K).natAbs < ℓ ∧
      ∑ c ∈ S, absLogHeight₁ c + 1 ≤ Real.log ℓ / 2 ∧ B ≤ Real.log ℓ / 2 :=
    ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).and_eventually
      ((eventually_gt_atTop _).and
        ((grows.eventually_ge_atTop _).and (grows.eventually_ge_atTop _)))).exists
  obtain ⟨w, square⟩ := IsAlgClosed.exists_pow_nat_eq (ℓ : ℚ̄) two_pos
  have height : Real.log ℓ / 2 = absLogHeight₁ w := by
    simpa [div_eq_iff, mul_comm] using congrArg absLogHeight₁ square.symm
  rw [height] at large B_le
  replace square : φ w ^ 2 = ℓ := by simpa using congrArg φ square
  have notMem : w ∉ S := fun mem => by
    linarith [S.single_le_sum (fun c _ => absLogHeight₁_nonneg c) mem]
  -- Take the point `y` with `y k = w`, and `T = σ (s + 41) h(w)`.
  obtain ⟨y, to_y, y_ne, root, value⟩ := points w notMem
  refine ⟨K, {}, in_K ⟨ζ, by simp, rfl⟩, σ (s + 41) * absLogHeight₁ w,
    by grw [← B_le, ← σ.one_le_cast, one_mul], y, to_y, y_ne, fun i => ?degree, ?height,
    fun few => ?ramified⟩
  case degree =>
    -- The point `y` for `w` has small degree over `K(w)`, hence over `K`.
    have quadratic : φ w ∈ smallPolyRoots (σ (s + 30)) K :=
      mem_smallPolyRoots_of_pow_mem_smallPolyRoots
      (mem_smallPolyRoots_of_mem (by simp [square])) two_pos (σ.two_le (s + 18))
    exact mem_smallPolyRoots_insert_trans (smallPolyRoots_mono (by small) (by grind)
      ((map_mem_smallPolyRoots_iff φ.injective).2 (root i))) quadratic
  case height =>
    -- The heights of `w` and of the members of `S`, listed by `c`, add up to at most `2 h(w)`.
    let c : S.cons w notMem → ℚ̄ := (↑)
    calc absLogHeight y ≤ σ (s + 12) * (affineAbsLogHeight c + 1) :=
          (absLogHeight_le_affineAbsLogHeight y).trans <|
            affineAbsLogHeight_le_of_mem_smallPolyRoots (by small) (by simpa [c] using! root)
      _ ≤ σ (s + 12) * 2 * absLogHeight₁ w := by
          grw [affineAbsLogHeight_le_sum, Finset.sum_coe_sort, S.sum_cons, add_assoc, large,
            ← two_mul, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by small) (absLogHeight₁_nonneg w)
  case ramified =>
    -- At a place above `ℓ` inertia fixes `K` and moves `y k = w`, as `|w| ^ 2 = |ℓ|`.
    have := Fact.mk prime
    have fixed (v : PadicPlace ℓ) : K ≤ v.inertiaField := v.le_inertiaField_of_not_dvd_discr
      (Nat.not_dvd_of_pos_of_lt (by positivity [discr_ne_zero K]) discr_lt)
    have moved (v : PadicPlace ℓ) : ↑(y k) ∉ v.inertiaField :=
      value ▸ v.notMem_inertiaField_of_abs_sq (x := φ w) (by rw [← map_pow, square])
    rw [mul_div_cancel_left₀ _ (σ.cast_pos _).ne'] at few
    linarith [few.log_le fun v good => moved v (good (fixed v)),
      Real.log_pos (Nat.one_lt_cast.2 prime.one_lt)]

end Size.IsSmallFamily
