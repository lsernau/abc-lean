import Lib.Cartier.Curve
import Lib.CurveFamily.HodgeBundle
import Lib.GeometricField.Minkowski

/-!
# Semipositivity of the Hodge bundles in characteristic `p`

This file proves that the direct images of the powers `ωⁿ`, `n ≥ 2`, of the dualising sheaf of a
family of curves are nef in characteristic `p` above the gonality, in terms of norms on the generic
fibre. Let `F` be a function field of genus `g ≥ 2` over `k(t)^alg`, where `k = k̄` has
characteristic `p`, with a nonconstant function `x` of degree less than `p`. Write `E n` for the
space of regular forms `φ (dx)ⁿ`, of *weight* `n`. A form has *length* `q` if its canonical norm is
at most `max 1 |t| ^ q` at all places (`shortForms`): think of a section of `ωⁿ` twisted by `q`
times the poles of `t`.

In each weight `n ≥ 2` the forms of any positive length span (`le_span_shortForms`). Indeed, some
length spans. Weights and lengths add in products, while the Cartier operator maps the weight
`n p + 1` onto the weight `n + 1` for `n > 0` and divides lengths by `p`. So it lowers the length
per unit of weight by a fixed factor in the weights `2, …, 5`, which govern all others,
and this can be repeated. Used in `Lib.CurveFamily.Slope` and
`Lib.CurveFamily.Ample`.

Reference: Kollár, Projectivity of complete moduli, 1990, Thm 4.3 (in terms of quotients:
`kollar_semipositivity`); Patakfalvi, Semi-positivity in positive characteristics, 2014, Thm 1.9
(arXiv); Arakelov, Families of algebraic curves with fixed degeneracies, 1971 (characteristic 0);
Szpiro, Astérisque 64, 1979, Thm 1 (curves in characteristic `p`); for the filtration by lengths,
Boucksom, Chen, Okounkov bodies of filtered linear series, Compos. Math. 147, 2011.
-/

open Filter GeometricField IntermediateField Module Real Submodule

namespace Curve

variable {k F : Type} [Field k] [Field F] [Algebra (Ω k) F] [IsFunctionField (Ω k) F]
  {x φ ψ : F} {m n : ℕ} {q q' : ℝ}

local notation "K" => Ω k
local notation "E" => pluricanonical K x

/-! ### Lengths of forms -/

variable (k x n) in
/-- The regular forms `φ (dx)ⁿ` of length at most `q`: their canonical norm is at most
`max 1 |t| ^ q` at every place of `k(t)^alg`. -/
noncomputable abbrev shortForms : ℝ → Set F := shortVectors (canonicalNorm ·.abs x n) (E n)

local notation "B" => shortForms k x

variable [IsTame (Ω k) x] (hx : Transcendental (Ω k) x)
include hx

/-- The length of a form can be tested at the Gauss points. -/
theorem mem_shortForms : φ ∈ B n q ↔ φ ∈ E n ∧ ∀ (v : GeometricField.Place k)
    (V : ConstantReduction v.ring F), V.size x n φ ≤ exp (q * (places k).infinity v) :=
  and_congr_right fun hφ ↦ forall_congr' fun _ ↦ canonicalNorm_le_iff hx hφ (exp_nonneg _)

/-- In a product of forms the weights add, and so do the lengths. -/
theorem mul_mem_shortForms (hφ : φ ∈ B m q) (hψ : ψ ∈ B n q') : φ * ψ ∈ B (m + n) (q + q') := by
  rw [mem_shortForms hx] at hφ hψ ⊢
  refine ⟨mul_mem_pluricanonical hφ.1 hψ.1, fun v V ↦ ?_⟩
  grw [V.size_mul, NNReal.coe_mul, hφ.2, hψ.2, add_mul, exp_add]

open scoped Pointwise in
/-- A product of `m` forms of weight `n` and length `q` has weight `n m` and length `m q`. -/
theorem pow_subset_shortForms (m : ℕ) : B n q ^ m ⊆ B (n * m) (m * q) := by
  induction m with
  | zero =>
    simp [mem_shortForms hx, pluricanonical, Divisor.mem_sections, ConstantReduction.size]
  | succ m ih =>
    rintro _ ⟨f, hf, g, hg, rfl⟩
    simpa [mul_add, add_mul] using mul_mem_shortForms hx (ih hf) hg

/-- Weights and lengths add in a product of the spaces spanned by short forms. -/
theorem span_shortForms_mul_le : span K (B m q) * span K (B n q') ≤ span K (B (m + n) (q + q')) :=
  (span_mul_span ..).trans_le
    (span_mono (Set.mul_subset_iff.2 fun _ hφ _ ↦ mul_mem_shortForms hx hφ))

/-! ### The Cartier operator -/

variable (p : ℕ) [Fact p.Prime] [CharP k p] (hg : 2 ≤ genus (Ω k) F)
include hg

/-- **The Cartier operator divides lengths by `p`.** Write `E m` for the regular forms `φ (dx)ᵐ`,
and `B m q` for those of length at most `q` (`shortForms`). If `n > 0` and `B (n p + 1) q` spans
`E (n p + 1)`, then `B (n + 1) (q / p)` spans `E (n + 1)`. -/
theorem le_span_shortForms_div (pos : 0 < n) (spans : E (n * p + 1) ≤ span K (B (n * p + 1) q)) :
    E (n + 1) ≤ span K (B (n + 1) (q / p)) := by
  -- By Tango's theorem it suffices that the images of the short forms are short.
  have dx_ne := hx.diff_ne_zero
  have : CharP F p := charP_of_injective_algebraMap' (Ω k) p
  rw [← span_image_cartierOperator p dx_ne hg pos (span_shortVectors_le.antisymm spans)]
  refine span_mono (Set.forall_mem_image.2 fun φ hφ ↦ ?_)
  set C := Cartier.cartierOperator p fun _ : Unit ↦ x
  rw [mem_shortForms hx] at hφ ⊢
  refine ⟨cartierOperator_mem_pluricanonical dx_ne hφ.1, fun v V ↦ ?_⟩
  have size_le : V.size x (n + 1) (C φ) ^ p ≤ V.size x (n * p + 1) φ :=
    (map_pow ..).symm.trans_le <| (v.abs.isEquiv_toValuation _).valueGroupHom_strictMono.monotone
      (norm_cartierOperator_pow_le dx_ne V)
  have power : (V.size x (n + 1) (C φ) : ℝ) ^ p ≤ exp (q / p * (places k).infinity v) ^ p := by
    grw [← NNReal.coe_pow, size_le, hφ.2, ← exp_nat_mul, ← mul_assoc,
      mul_div_cancel₀ _ (NeZero.ne _)]
  exact le_of_pow_le_pow_left₀ (NeZero.ne p) (exp_nonneg _) power

/-- If the forms of length `n t` span in the weights `n = 2, …, 5`, they do so in all weights
`n ≥ 2`. -/
theorem le_span_shortForms_mul {t : ℝ} (start : ∀ n ∈ Set.Icc 2 5, E n ≤ span K (B n (n * t)))
    (hn : 2 ≤ n) : E n ≤ span K (B n (n * t)) := by
  induction n using Nat.strong_induction_on with | _ n ih
  obtain le | lt := le_or_gt n 5
  · exact start n ⟨hn, le⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  have pencil : E 2 * E n = E (2 + n) :=
    pluricanonical_mul_pluricanonical hx.diff_ne_zero hg (by omega)
  grw [← pencil, ih n (by omega) (by omega), start 2 (by simp), span_shortForms_mul_le hx,
    Nat.cast_add, add_mul]

include p

/-- **Lengths contract in characteristic `p`.** Write `E n` for the regular forms of weight `n`, and
`B n q` for those of length at most `q`: their canonical norm is at most `max 1 |t| ^ q` at all
places of `k(t)^alg`. Let `s ≥ 0` be a length per unit of weight. If `B n (n s)` spans `E n` for
`n = 2, …, 5`, then so does `B n (n s')` with `s' = (9 / 10) s`. -/
theorem le_span_shortForms_shorter {s : ℝ} (hs : 0 ≤ s)
    (spans : ∀ n ∈ Set.Icc 2 5, E n ≤ span K (B n (n * s))) :
    ∀ n ∈ Set.Icc 2 5, E n ≤ span K (B n (n * (9 / 10 * s))) := by
  -- Come down from the weight `m p + 1` to `m + 1 ≤ 5` by the Cartier operator: the length per unit
  -- of weight is multiplied by `(m + 1 / p) / (m + 1) ≤ 9 / 10`.
  rintro (_ | m) ⟨lower, upper⟩
  · omega
  have two_le : 2 ≤ p := Nat.Prime.two_le Fact.out
  have ratio : (m * p + 1 : ℝ) / p ≤ (m + 1) * (9 / 10) := by
    rify at two_le upper
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [two_le, upper]
  refine (le_span_shortForms_div hx p hg (by omega)
    (le_span_shortForms_mul hx hg spans (by nlinarith))).trans (span_mono (shortVectors_mono ?_))
  push_cast
  linear_combination s * ratio

/-- **Forms of any positive length span** in each weight `n ≥ 2`, in characteristic `p > deg x`: for
`q > 0` the regular forms of canonical norm at most `max 1 |t| ^ q` at all places span all regular
forms. This is how we say that the direct image of `ωⁿ` is nef: arbitrarily small twists of it are
generically generated by their sections. -/
theorem le_span_shortForms [IsAlgClosed k] (hn : 2 ≤ n) (hq : 0 < q) : E n ≤ span K (B n q) := by
  -- The lengths `t i` per unit of weight tend to infinity, so one of them spans in low weights.
  let t (i : ℕ) := (10 / 9) ^ i * (q / n)
  have grows : Tendsto t atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const (by positivity)
  have large (c) (hc : c ∈ Set.Icc 2 5) : ∀ᶠ i in atTop, E c ≤ span K (B c (c * t i)) :=
    (grows.const_mul_atTop (Nat.cast_pos.2 (two_pos.trans_le hc.1))).eventually
      (isAdelic_canonicalNorms hx).eventually_le_span
  obtain ⟨i, spans⟩ := ((Set.finite_Icc 2 5).eventually_all.2 large).exists
  -- Shorten it again and again, down to `t 0 = q / n`.
  induction i with
  | zero =>
    simpa [t, mul_div_cancel₀, (two_pos.trans_le hn).ne'] using
      le_span_shortForms_mul hx hg spans hn
  | succ i ih =>
    have step : t i = 9 / 10 * t (i + 1) := by ring
    rw [step] at ih
    exact ih (le_span_shortForms_shorter hx p hg (by positivity) spans)

end Curve
