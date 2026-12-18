import Lib.Analysis.TensorPowerTrick
import Lib.NumberField.Place.Degree

/-!
# The parallelogram law and Tate's limit

This file contains the two limit arguments behind canonical heights, in a form that mentions no
variety. First, let `G` be an abelian group. A real function on `G` that satisfies the parallelogram
law is a quadratic form (`QuadraticMap.ofParallelogram`). A function that satisfies one half of the
law, and nearly quadruples on doubling, is close to a quadratic form (Tate's lemma,
`Height.exists_quadraticMap_mem_Icc`), namely to the limit of `h (2ⁿ a) / 4ⁿ`.

Second, let `F` be a real function on the places of an algebraically closed field with a product
formula, such as `ℂ` (`PlaceSystem`). Like an Arakelov divisor, `F` may have a
degree (`HasDegree`). If `2 k² F` has
the degree `h (r + k) + h (r - k)` up to an error independent of `k`, as the theorem of the square
gives for the heights `h n` of the multiples of a point, then `F` has the degree `lim h n / n²`
(`exists_hasDegree_tendsto_div_sq`). The canonical local heights of theta functions and the
estimates for regulators use these results.

Reference: Néron, *Quasi-fonctions et hauteurs sur les variétés abéliennes*, 1965; Bombieri, Gubler,
*Heights in Diophantine Geometry*, 2006; Jordan, von Neumann, *On inner products in linear, metric
spaces*, 1935.
-/

open Filter Topology

variable {G : Type*} [AddCommGroup G]

/-! ### The parallelogram law -/

namespace QuadraticMap

/-- A quadratic form satisfies `Q(n x) = n² Q(x)` for integers `n`. -/
theorem map_zsmul_eq (Q : QuadraticMap ℤ G ℝ) (n : ℤ) (x : G) : Q (n • x) = n ^ 2 * Q x := by
  simpa [pow_two] using Q.map_smul n x

/-- A quadratic form satisfies `Q(n x) = n² Q(x)` for natural numbers `n`. -/
theorem map_nsmul_eq (Q : QuadraticMap ℤ G ℝ) (n : ℕ) (x : G) : Q (n • x) = n ^ 2 * Q x :=
  mod_cast Q.map_zsmul_eq n x

/-- A quadratic form satisfies the **parallelogram law**. -/
theorem map_add_add_map_sub (Q : QuadraticMap ℤ G ℝ) (a b : G) :
    Q (a + b) + Q (a - b) = 2 * Q a + 2 * Q b := by
  simp [sub_eq_add_neg, QuadraticMap.map_add Q]
  ring

/-- The polar form summed over all pairs from a family is twice the value at the sum. -/
theorem sum_sum_polarBilin (Q : QuadraticMap ℤ G ℝ) {κ : Type*} [Fintype κ] (z : κ → G) :
    ∑ a, ∑ b, Q.polarBilin (z a) (z b) = 2 * Q (∑ a, z a) := by
  simp only [← map_sum, ← LinearMap.sum_apply]
  simp [-map_sum]

/-- **Jordan–von Neumann.** A function `q` that satisfies the parallelogram law is a quadratic
form. -/
def ofParallelogram (q : G → ℝ) (law : ∀ a b, q (a + b) + q (a - b) = 2 * q a + 2 * q b) :
    QuadraticMap ℤ G ℝ :=
  -- The polar form `q (a + b) - q a - q b` is additive in `a`, hence linear, and is `2 q` on the
  -- diagonal.
  have add (a b c : G) : polar q (a + b) c = polar q a c + polar q b c := by
    -- Combine four cases of the law, whose left sides share their terms.
    grind [polar, law (a + b) c, law b c, law a (b - c), law (a + c) b, add_sub_assoc a b c,
      sub_sub_eq_add_sub a b c, add_right_comm a b c]
  have smul (r : ℤ) (a b : G) : polar q (r • a) b = r • polar q a b :=
    map_zsmul (AddMonoidHom.mk' (polar q · b) (add · · b)) r a
  have diagonal (a : G) : q a = polar q a a / 2 := by
    have zero : q 0 = 0 := by grind [law 0 0, sub_self, add_zero]
    grind [polar, law a a, sub_self]
  have square (r : ℤ) (a : G) : q (r • a) = (r * r) • q a := by
    rw [diagonal, smul, polar_comm, smul, diagonal a, smul_smul, smul_div_assoc]
  .ofPolar q square add smul

end QuadraticMap

namespace Height

/-! ### Tate's limit -/

/-- **Tate's lemma.** Suppose that `2 h a + 2 h b ≤ h (a + b) + h (a - b)` and
`h (2 a) ≤ 4 h a + 3 C` for all `a` and `b`. Then there is a quadratic form between `h` and
`h + C`. -/
theorem exists_quadraticMap_mem_Icc {h : G → ℝ} {C : ℝ}
    (lower : ∀ a b, 2 * h a + 2 * h b ≤ h (a + b) + h (a - b))
    (upper : ∀ a, h (a + a) ≤ 4 * h a + 3 * C) :
    ∃ q : QuadraticMap ℤ G ℝ, ⇑q ∈ Set.Icc h (h · + C) := by
  -- The functions between `h` and `h + C` that satisfy this half of the law form a closed set `S`.
  let S := {g ∈ Set.Icc h (h · + C) | ∀ a b, 2 * g a + 2 * g b ≤ g (a + b) + g (a - b)}
  have closed : IsClosed S := by
    simp only [S, Set.ofPred_and, Set.ofPred_forall]
    exact isClosed_Icc.inter <|
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) (by fun_prop)
  -- The monotone map `Φ g = g (2 ·) / 4` has `h ≤ Φ h`, as `h 0 ≤ 0`, and it keeps `S`.
  let Φ (g : G → ℝ) (a) := g (a + a) / 4
  have mono : Monotone Φ := fun _ _ le a ↦ by grind [le (a + a)]
  have grows : h ≤ Φ h := fun a ↦ by grind [lower a a, lower 0 0, sub_self, add_zero]
  have keeps : S.MapsTo Φ S := fun g ⟨⟨ge, le⟩, law⟩ ↦ by
    refine ⟨⟨grows.trans (mono ge), fun a ↦ by grind [le (a + a), upper a]⟩, fun a b ↦ ?_⟩
    simp only [Φ, add_add_add_comm a b, sub_add_sub_comm]
    linarith [law (a + a) (b + b)]
  have le_add : h ≤ (h · + C) := fun a ↦ by grind [grows a, upper a]
  have mem (n) : Φ^[n] h ∈ S := keeps.iterate n ⟨⟨le_rfl, le_add⟩, lower⟩
  -- So the iterates `h (2ⁿ ·) / 4ⁿ` increase to a fixed point `q ∈ S`.
  obtain ⟨q, limit⟩ : ∃ q, Tendsto (Φ^[·] h) atTop (𝓝 q) :=
    ⟨_, tendsto_atTop_ciSup (mono.monotone_iterate_of_le_map grows)
      (bddAbove_Icc.mono (Set.range_subset_iff.2 (mem · |>.1)))⟩
  have double : ∀ a, q (a + a) / 4 = q a :=
    congrFun (isFixedPt_of_tendsto_iterate limit (by fun_prop))
  obtain ⟨between, half⟩ : q ∈ S := closed.mem_of_tendsto limit (.of_forall mem)
  -- The half of the law at `(a + b, a - b)` gives the other half.
  refine ⟨.ofParallelogram q fun a b ↦ ?_, between⟩
  have reverse : 2 * q (a + b) + 2 * q (a - b) ≤ q (a + a) + q (b + b) := by
    simpa using half (a + b) (a - b)
  linarith [half a b, double a, double b]

/-- The quotient `(n² a + C) / n²` tends to `a`. -/
theorem tendsto_sq_mul_add_div_sq (a C : ℝ) :
    Tendsto (fun n : ℕ ↦ (n ^ 2 * a + C) / n ^ 2) atTop (𝓝 a) :=
  .congr' ((eventually_ne_atTop 0).mono fun n ne ↦ by simp [field]) <|
    add_zero a ▸ (tendsto_const_div_pow C 2 two_ne_zero).const_add a

/-- **Tate's limit.** Let the function `h` be at bounded distance from the quadratic form `q`, say
`0 ≤ B + q - h ≤ E`. Then `h (n x) / n²` tends to `q x`. -/
theorem tendsto_div_sq {q : QuadraticMap ℤ G ℝ} {h : G → ℝ} {B E : ℝ}
    (mem : ∀ y, B + q y - h y ∈ Set.Icc 0 E) (x : G) :
    Tendsto (fun n : ℕ ↦ h (n • x) / n ^ 2) atTop (𝓝 (q x)) := by
  -- The numerator lies between `n² q x + (B - E)` and `n² q x + B`.
  refine (tendsto_sq_mul_add_div_sq _ (B - E)).squeeze (tendsto_sq_mul_add_div_sq _ B) ?_ ?_ <;>
    exact fun n ↦ div_le_div_of_nonneg_right (by grind [mem (n • x), q.map_nsmul_eq n x])
      (sq_nonneg _)

end Height

/-! ### Degrees -/

/-- **Tate's limit.** Suppose that for all integers `r` and `k` the degree of `2 k² F` is bounded on
both sides by `h (r + k) + h (r - k)`, up to an error that depends on `r` only. Then `F` has a
degree, and `h n / n²` tends to it. -/
theorem PlaceSystem.exists_hasDegree_tendsto_div_sq {Ω P : Type} [Field Ω] [IsAlgClosed Ω]
    {𝒱 : PlaceSystem Ω P} [𝒱.HasProductFormula] {F : P → ℝ} {h C : ℤ → ℝ}
    (square : ∀ r k : ℤ, 𝒱.DegreeGE (2 * k ^ 2 * F ·) (h (r + k) + h (r - k) - C r) ∧
      𝒱.DegreeLE (2 * k ^ 2 * F ·) (h (r + k) + h (r - k) + C r)) :
    ∃ a, 𝒱.HasDegree F a ∧ Tendsto (fun n : ℕ ↦ h n / n ^ 2) atTop (𝓝 a) := by
  -- The case `r = 0` gives bounds at the distance `C 0 / k²`, so `F` has a degree `a`.
  let a := 𝒱.degree F
  have degree : 𝒱.HasDegree F a := hasDegree_degree fun ε pos ↦ by
    obtain ⟨k, ne, small⟩ : ∃ k ≠ (0 : ℕ), C 0 / k ^ 2 ≤ ε := ((eventually_ne_atTop 0).and
      ((tendsto_const_div_pow _ 2 two_ne_zero).eventually_le_const pos)).exists
    obtain ⟨lower, upper⟩ := square 0 k
    exact ⟨_, (lower.div_const (2 * k ^ 2)).mono (by simp [neg_div, ne]) (neg_div ..).le,
      (upper.div_const (2 * k ^ 2)).mono (by simp [ne]) (by linear_combination small)⟩
  -- The degree `2 k² a` of `2 k² F` lies between the bounds.
  have close (r k : ℤ) : |h (r + k) + h (r - k) - 2 * k ^ 2 * a| ≤ C r := by
    obtain ⟨upper, lower⟩ := degree.const_mul (2 * k ^ 2)
    exact abs_le.2 ⟨by linarith [lower.le (square r k).2], by linarith [(square r k).1.le upper]⟩
  -- The cases `r = 1` and `r = 0` show that `h n - n² a` changes by `O(1)` from `n` to `n + 2`.
  -- So it is `O(n)`.
  let D := |h 1| + |a| + |C 0| + |C 1|
  have step (n : ℤ) : |h (n + 2) - h n - (4 * n + 4) * a| ≤ 2 * D := by
    have one : |h (n + 2) + h (-n) - 2 * (n + 1) ^ 2 * a| ≤ C 1 := by
      simpa [add_assoc, add_left_comm] using close 1 (n + 1)
    grind [close 0 n]
  have linear (n : ℕ) : |h n - n ^ 2 * a| ≤ D * (n + 1) := by
    induction n using Nat.twoStepInduction with
    | zero => grind [close 0 0]
    | one => grind
    | more n ih _ =>
      convert (abs_add_le ..).trans (add_le_add ih (step n)) using 2 <;> push_cast <;> ring
  -- Divide by `n²`.
  have near (n : ℕ) (ne : n ≠ 0) : |h n / n ^ 2 - a| ≤ D / n ^ 1 + D / n ^ 2 := by
    simpa [div_sub', abs_div, ne, field] using linear n
  have limit : Tendsto (fun n : ℕ ↦ h n / n ^ 2) atTop (𝓝 a) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero' (by simp) ((eventually_ne_atTop 0).mono near) <| add_zero (0 : ℝ) ▸
      (tendsto_const_div_pow D 1 one_ne_zero).add (tendsto_const_div_pow D 2 two_ne_zero)
  exact ⟨a, degree, limit⟩
