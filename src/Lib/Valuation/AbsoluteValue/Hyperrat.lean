import Lib.Field.Hyperrat
import Lib.Height.Northcott
import Lib.Valuation.ZariskiRiemann.Compact

/-!
# The growth rate of a family of rational numbers

This file turns the absolute value of families of rational numbers into a real valuation. The field
`Hyperrat L` consists of the families of logarithmic height `O(L)` modulo an ultrafilter. The
*growth rate* (`growthRate`) of a number with the terms `x i` is the limit of `|x i| ^ (1 / L i)`;
it ignores factors `exp (o(L))`.

The field imitates a field of rational functions `k(T)`: the logarithm of the growth rate is the
degree, the numbers with a denominator of growth rate one (`smallDenominatorRing`) are the
polynomials, and those among them of growth rate at most one are the constants. These numbers of
*small height* (`smallHeightField`) are the numbers of height `o(L)`, and the numbers without pole
at any place (`IsPlace`). Finitely many families, unless they stay in a finite set, are not all of
small height for a suitable scale (`exists_notMem_smallHeightField`).
`New.Corollaries.IntegerValues.Derivations` uses this analogy.

Reference: Lightstone, Robinson, *Nonarchimedean Fields and Asymptotic Expansions*, 1975, ch. 3 and
p. 79.
-/

open Filter Asymptotics NumberField Topology Real
open scoped NNReal

namespace Hyperrat

variable {ι κ : Type} {U : Ultrafilter ι} {L : U.Scale} {a b : Hyperrat L} {x y : ι → ℚ}
  {δ : ι → ℝ} {γ θ : ℝ≥0}

/-! ### The growth rate -/

/-- The numbers `|x i| ^ (1 / L i)` have a limit along `U`, the same for all families `x` that
represent `a`. -/
theorem exists_tendsto_rpow (a : Hyperrat L) :
    ∃ c : ℝ≥0, ∀ x : ι → ℚ, x = a.1 → Tendsto (fun i ↦ |(x i : ℝ)| ^ (L.1 i)⁻¹) U (𝓝 c) := by
  obtain ⟨n, le⟩ := exists_absLogHeight₁_le fun _ : Unit ↦ a
  have bounded : ∀ᶠ i in U, |(term a i : ℝ)| ^ (L.1 i)⁻¹ ∈ Set.Icc 0 (exp n) := by
    filter_upwards [le, L.eventually_pos] with i le pos
    refine ⟨by positivity, ?_⟩
    grw [Rat.abs_le_exp_absLogHeight₁, le (), ← exp_mul, mul_inv_cancel_right₀ pos.ne']
  obtain ⟨c, mem, limit⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map _) bounded
  exact ⟨⟨c, mem.1⟩, fun x eq ↦ .congr' ((term_eq eq).mono (by simp +contextual)) limit⟩

/-- A factor `exp (o(L))` does not change these limits. -/
theorem le_of_tendsto_rpow {u v : ι → ℝ} (hu : Tendsto (fun i ↦ |u i| ^ (L.1 i)⁻¹) U (𝓝 γ))
    (hv : Tendsto (fun i ↦ |v i| ^ (L.1 i)⁻¹) U (𝓝 θ)) (small : δ =o[U] L.1)
    (le : ∀ᶠ i in U, |u i| ≤ exp (δ i) * |v i|) : γ ≤ θ := by
  have factor : Tendsto (fun i ↦ exp (δ i / L.1 i)) U (𝓝 1) :=
    tendsto_exp_nhds_zero_nhds_one.comp small.tendsto_div_nhds_zero
  refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto hu (by simpa using factor.mul hv) ?_)
  filter_upwards [le, L.eventually_pos] with i le pos
  grw [le, mul_rpow (by positivity) (by positivity), ← exp_mul, div_eq_mul_inv]

/-- The *growth rate* of `a`: the limit of `|x i| ^ (1 / L i)` for the terms `x i` of `a`. It is a
valuation, which measures absolute values up to factors `exp (o(L))`. For example, nonzero rational
constants have growth rate one, and an integer near `exp (c L)` has growth rate `exp c`. -/
noncomputable def growthRate : Valuation (Hyperrat L) ℝ≥0 :=
  have limit (a : Hyperrat L) := (exists_tendsto_rpow a).choose_spec
  { toFun a := (exists_tendsto_rpow a).choose
    map_zero' := NNReal.eq <| tendsto_nhds_unique (limit 0 0 rfl)
      (tendsto_const_nhds.congr' (L.eventually_pos.mono fun i pos ↦ by simp [pos.ne']))
    map_one' := NNReal.eq <| tendsto_nhds_unique (limit 1 1 rfl) (by simp)
    map_mul' a b := NNReal.eq <| tendsto_nhds_unique (limit _ (term a * term b) (by simp))
      (by simpa [mul_rpow] using (limit a _ coe_term).mul (limit b _ coe_term))
    map_add_le_max' a b := by
      -- Let `|a| ≤ |b|` for almost all terms. Then those of `a + b` are at most twice those of `b`.
      wlog le : ∀ᶠ i in U, |term a i| ≤ |term b i| generalizing a b with symm
      · simpa only [add_comm, max_comm] using
          symm b a ((U.eventually_not.2 le).mono fun _ ↦ le_of_not_ge)
      refine le_max_of_le_right (le_of_tendsto_rpow (limit _ (term a + term b) (by simp))
        (limit b _ coe_term) (L.const_isLittleO (log 2)) ?_)
      filter_upwards [le] with i le
      rify at le
      grw [exp_log two_pos, Pi.add_apply, Rat.cast_add, abs_add_le, le, two_mul] }

theorem tendsto_growthRate (hx : x = a.1) :
    Tendsto (fun i ↦ |(x i : ℝ)| ^ (L.1 i)⁻¹) U (𝓝 (growthRate a)) :=
  (exists_tendsto_rpow a).choose_spec x hx

/-- If the terms of `a` are at most `θ ^ (-L) exp (o(L))` times those of `b`, then
`θ * growthRate a ≤ growthRate b`. -/
theorem mul_growthRate_le (hx : x = a.1) (hy : y = b.1) (small : δ =o[U] L.1) (pos : 0 < θ)
    (le : ∀ᶠ i in U, |(x i : ℝ)| ≤ exp (δ i - log θ * L.1 i) * |(y i : ℝ)|) :
    θ * growthRate a ≤ growthRate b := by
  -- The family `u = θ ^ L * x` has the limit `θ * growthRate a`. Compare it with `y`.
  let u (i) := exp (log θ * L.1 i) * x i
  have root : ∀ᶠ i in U, θ * |(x i : ℝ)| ^ (L.1 i)⁻¹ = |u i| ^ (L.1 i)⁻¹ :=
    L.eventually_pos.mono fun i L_pos ↦ by
      simp [u, mul_rpow, exp_nonneg, ← exp_mul, L_pos.ne', exp_log (NNReal.coe_pos.2 pos)]
  have limit : Tendsto (fun i ↦ |u i| ^ (L.1 i)⁻¹) U (𝓝 (θ * growthRate a)) :=
    ((tendsto_growthRate hx).const_mul (θ : ℝ)).congr' root
  have u_le : ∀ᶠ i in U, |u i| ≤ exp (δ i) * |(y i : ℝ)| := le.mono fun i le ↦ by
    grw [abs_mul, abs_exp, le, ← mul_assoc, ← exp_add, add_sub_cancel]
  exact le_of_tendsto_rpow (γ := θ * growthRate a) limit (tendsto_growthRate hy) small u_le

theorem growthRate_le_one (hx : x = a.1) (small : δ =o[U] L.1)
    (le : ∀ᶠ i in U, |(x i : ℝ)| ≤ exp (δ i)) : growthRate a ≤ 1 :=
  le_of_tendsto_rpow (tendsto_growthRate hx) (v := 1) (by simp) small (by simpa)

/-- If `growthRate a ≤ 1` and `ε > 0`, almost all terms of `a` are less than `exp (ε L)`. -/
theorem eventually_abs_lt_exp (hx : x = a.1) (le : growthRate a ≤ 1) {ε : ℝ} (ε_pos : 0 < ε) :
    ∀ᶠ i in U, |(x i : ℝ)| < exp (ε * L.1 i) := by
  have lt : growthRate a < exp ε := (NNReal.coe_le_one.2 le).trans_lt (one_lt_exp_iff.2 ε_pos)
  filter_upwards [(tendsto_growthRate hx).eventually_lt_const lt, L.eventually_pos] with i lt pos
  rwa [exp_mul, ← rpow_inv_lt_iff_of_pos (by positivity) (by positivity) pos]

/-- If `exp c < growthRate a`, almost all terms of `a` are greater than `exp (c L)`. -/
theorem eventually_exp_lt_abs (hx : x = a.1) {c : ℝ} (lt : exp c < growthRate a) :
    ∀ᶠ i in U, exp (c * L.1 i) < |(x i : ℝ)| := by
  filter_upwards [(tendsto_growthRate hx).eventually_const_lt lt, L.eventually_pos] with i lt pos
  rwa [exp_mul, ← lt_rpow_inv_iff_of_pos (by positivity) (by positivity) pos]

/-- The growth rate is monotone in the absolute values of the terms. -/
theorem growthRate_mono (hx : x = a.1) (hy : y = b.1) (le : ∀ᶠ i in U, |x i| ≤ |y i|) :
    growthRate a ≤ growthRate b :=
  le_of_tendsto_rpow (tendsto_growthRate hx) (tendsto_growthRate hy) (isLittleO_zero ..)
    (by simpa using mod_cast le)

/-- A nonzero integer has growth rate at least one. -/
theorem one_le_growthRate_of_mem_integers (mem : a ∈ integers L) (ha : a ≠ 0) :
    1 ≤ growthRate a := by
  -- Almost all terms are nonzero integers `n i`. Compare them with the constant family one.
  obtain ⟨n, eq : (fun i ↦ (n i : ℚ)) = a.1⟩ := mem
  have terms : ∀ᶠ i in U, |(1 : ℚ)| ≤ |(n i : ℚ)| :=
    ((ne_zero_iff eq).1 ha).mono fun i ne ↦ mod_cast Int.one_le_abs (mod_cast ne)
  calc 1 = growthRate (1 : Hyperrat L) := growthRate.map_one.symm
    _ ≤ growthRate a := growthRate_mono (x := fun _ ↦ 1) rfl eq terms

/-! ### Small denominators and numbers of small height -/

variable (L) in
/-- The ring of the numbers with a small denominator: those that become integers on multiplication
by a nonzero integer of growth rate at most one (a `Subalgebra.saturation` of the integers). It
plays the part of the ring of polynomials in a field of rational functions, with `growthRate` as the
place at infinity. -/
noncomputable def smallDenominatorRing : Subalgebra ℚ (Hyperrat L) where
  __ := ((subalgebraOfSubring (integers L)).saturation
    ((integers L ⊓ growthRate.integer).toSubmonoid ⊓ nonZeroDivisors _) fun _
      ⟨⟨hd, _⟩, _⟩ ↦ hd).copy
    {a | ∃ d ∈ integers L ⊓ growthRate.integer, d ≠ 0 ∧ d * a ∈ integers L}
    (Set.ext fun _ ↦ exists_congr (by simp [and_assoc]))
  algebraMap_mem' c := ⟨c.den, natCast_mem _ _, by simp, by simp [Rat.cast_def, mul_div_cancel₀]⟩

theorem integers_le_smallDenominatorRing : integers L ≤ (smallDenominatorRing L).toSubring :=
  fun _ mem ↦ ⟨1, one_mem _, one_ne_zero, by simpa⟩

/-- A nonzero number with a small denominator has growth rate at least one. -/
theorem one_le_growthRate (mem : a ∈ smallDenominatorRing L) (ha : a ≠ 0) : 1 ≤ growthRate a := by
  obtain ⟨d, ⟨-, small : growthRate d ≤ 1⟩, ne, mem⟩ := mem
  calc 1 ≤ growthRate (d * a) := one_le_growthRate_of_mem_integers mem (mul_ne_zero ne ha)
    _ ≤ growthRate a := by grw [map_mul, small, one_mul]

variable (L) in
/-- The field of the numbers of *small height*: those with a small denominator and growth rate at
most one. They are the numbers of height `o(L)` (`mem_smallHeightField_iff_isLittleO`), and play the
part of the constants. -/
noncomputable def smallHeightField : IntermediateField ℚ (Hyperrat L) :=
  Subfield.toIntermediateField
    { (smallDenominatorRing L).toSubring ⊓ growthRate.integer with
      inv_mem' a := fun ⟨⟨d, hd, ne, mem⟩, le⟩ ↦ by
        obtain rfl | ha := eq_or_ne a 0
        · simp
        exact ⟨⟨d * a, ⟨mem, mul_mem hd.2 le⟩, mul_ne_zero ne ha, by simpa [ha] using hd.1⟩,
          (map_inv₀ ..).trans_le (inv_le_one_of_one_le₀ (one_le_growthRate ⟨d, hd, ne, mem⟩ ha))⟩ }
    (by simp)

theorem mem_smallHeightField :
    a ∈ smallHeightField L ↔ a ∈ smallDenominatorRing L ∧ growthRate a ≤ 1 := .rfl

/-- The numbers of small height are the fractions of integers of growth rate at most one. -/
theorem adjoin_eq_smallHeightField :
    .adjoin ℚ ↑(integers L ⊓ growthRate.integer) = smallHeightField L := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 fun a ⟨mem, le⟩ ↦
    ⟨integers_le_smallDenominatorRing mem, le⟩) fun a ⟨⟨d, hd, ne, integer⟩, le⟩ ↦ ?_
  -- A number `a` of small height with the denominator `d` is the quotient of `d a` by `d`.
  have numerator : d * a ∈ integers L ⊓ growthRate.integer := ⟨integer, mul_mem hd.2 le⟩
  rw [← mul_div_cancel_left₀ a ne]
  exact div_mem (IntermediateField.subset_adjoin _ _ numerator)
    (IntermediateField.subset_adjoin _ _ hd)

/-- A number has a small denominator if and only if its denominator in lowest terms has growth rate
at most one. -/
theorem mem_smallDenominatorRing_iff : a ∈ smallDenominatorRing L ↔ growthRate (den a) ≤ 1 := by
  refine ⟨fun mem ↦ ?_, fun le ↦ ⟨den a, ⟨den_mem_integers, le⟩, den_ne_zero, den_mul_mem⟩⟩
  have one_le : 1 ≤ growthRate (den a)⁻¹ :=
    one_le_growthRate ((inv_den_mem_iff integers_le_smallDenominatorRing).2 mem)
      (inv_ne_zero den_ne_zero)
  exact (one_le_inv_iff₀.1 (by rwa [← map_inv₀])).2

/-- A number has small height if and only if the heights of its terms are `o(L)`. -/
theorem mem_smallHeightField_iff_isLittleO (hx : x = a.1) :
    a ∈ smallHeightField L ↔ (absLogHeight₁ <| x ·) =o[U] L.1 := by
  -- Both sides say that numerator and denominator have growth rate at most one.
  refine ⟨fun low ↦ .of_bound fun ε pos ↦ ?_, fun small ↦ ?_⟩
  · have den_le : growthRate (den a) ≤ 1 := mem_smallDenominatorRing_iff.1 low.1
    have num_le : growthRate (den a * a) ≤ 1 :=
      (growthRate.map_mul ..).trans_le (mul_le_one' den_le low.2)
    filter_upwards [eventually_abs_lt_exp (coe_num hx) num_le pos,
      eventually_abs_lt_exp (coe_den hx) den_le pos] with i num_lt den_lt
    have le : absLogHeight₁ (x i) ≤ ε * L.1 i :=
      Rat.absLogHeight₁_le_iff.2 ⟨mod_cast num_lt.le, mod_cast den_lt.le⟩
    grw [norm_of_nonneg (absLogHeight₁_nonneg _), le, ← le_norm_self]
  · have den_le : growthRate (den a) ≤ 1 := growthRate_le_one (coe_den hx) small
      (.of_forall fun i ↦ mod_cast (Rat.absLogHeight₁_le_iff.1 le_rfl).2)
    have le : growthRate a ≤ 1 :=
      growthRate_le_one hx small (.of_forall fun i ↦ (x i).abs_le_exp_absLogHeight₁)
    exact ⟨mem_smallDenominatorRing_iff.2 den_le, le⟩

/-- Let `y` be a family of points of `ℚ ^ κ` that leaves every finite set along `U`. For a
suitable scale `L` the family represents a point `z` of `Hyperrat L` with a coordinate whose height
is not `o(L)`. -/
theorem exists_notMem_smallHeightField [Fintype κ] {y : κ → ι → ℚ}
    (infinite : Tendsto (fun i ↦ (y · i)) U cofinite) :
    ∃ (L : U.Scale) (z : κ → Hyperrat L), (∀ l, y l = (z l).1) ∧ ∃ l, z l ∉ smallHeightField L := by
  -- Take for `L` the sum `h` of the heights of the coordinates, which is not `o(L)`. It tends to
  -- infinity by Northcott's theorem.
  let h (p : κ → ℚ) := ∑ l, absLogHeight₁ (p l)
  have le (p l) : absLogHeight₁ (p l) ≤ h p :=
    Finset.single_le_sum (fun l _ ↦ absLogHeight₁_nonneg (p l)) (Finset.mem_univ l)
  have northcott : Tendsto h cofinite atTop := tendsto_atTop.2 fun H ↦
    (Set.Finite.pi' fun _ ↦ finite_setOf_absLogHeight₁_le ℚ H).subset
      fun p small l ↦ (le p l).trans (le_of_not_ge small)
  let L : U.Scale := ⟨_, northcott.comp infinite⟩
  let z (l) : Hyperrat L := ⟨y l, _, absLogHeight₁_isBigO (.of_forall fun i ↦ le (y · i) l), rfl⟩
  refine ⟨L, z, fun _ ↦ rfl, not_forall.1 fun low ↦ ?_⟩
  have small : L.1 =o[U] L.1 :=
    .fun_sum fun l _ ↦ (mem_smallHeightField_iff_isLittleO rfl).1 (low l)
  exact isLittleO_irrefl (L.eventually_pos.mono fun _ ↦ ne_of_gt).frequently small

/-- A family of height `o(L)` represents a number of small height. -/
theorem exists_smallHeightField_of_isLittleO (small : (absLogHeight₁ <| x ·) =o[U] L.1) :
    ∃ a : smallHeightField L, x = (a : Hyperrat L).1 :=
  ⟨⟨⟨x, x, small.isBigO, rfl⟩, (mem_smallHeightField_iff_isLittleO rfl).2 small⟩, rfl⟩

/-! ### Places -/

variable {O : ValuationSubring (Hyperrat L)}

variable (O) in
/-- The valuation ring `O` is a place: it is the ring of the numbers of growth rate at most one, the
place at infinity, or it contains the numbers with a small denominator. The latter play the part of
the points of an affine curve. -/
def IsPlace : Prop :=
  O = growthRate.valuationSubring ∨ (smallDenominatorRing L).toSubring ≤ O.toSubring

/-- Numbers of small height have no poles. -/
theorem IsPlace.isOver (hO : IsPlace O) : O.IsOver (smallHeightField L) :=
  fun c ↦ hO.elim (· ▸ c.2.2) (· c.2.1)

/-- A number without poles has small height. -/
theorem mem_smallHeightField_of_forall_isPlace (mem : ∀ O, IsPlace O → a ∈ O) :
    a ∈ smallHeightField L :=
  ⟨mem_of_forall_valuationSubring integers_le_smallDenominatorRing fun O le ↦ mem O (.inr le),
    mem _ (.inl rfl)⟩

/-- A number that is algebraic over the field of small height has small height, as it has no
poles. -/
theorem mem_smallHeightField_of_isAlgebraic (algebraic : IsAlgebraic (smallHeightField L) a) :
    a ∈ smallHeightField L :=
  mem_smallHeightField_of_forall_isPlace fun _ hO ↦ hO.isOver.mem_of_isIntegral algebraic.isIntegral

end Hyperrat
