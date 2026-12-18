import New.Zeta.HeightUpperBound.Tree.Mass

/-!
# The height of a step and of the tree

This file bounds the height that one step (`Step`) adds, and so the height of the tree (`Defs`), for
the upper bound of the Castelnuovo–Severi inequality. A *family* `x` assigns a point of the
filtration cone to each uniform vector in `(ℤ/q)^κ`; `1` is the family `𝓘`, of height at most zero
and squared norm the entropy, and the *mass* is `⟪x, 1⟫` (words in `Tree.Defs`). The step `x'` of
weight `r` is a fibre less `2 r 𝓘(X, Y)`. The constants `Q`, `n`, `R = w n`, `ϖ` are from
`Parameters`; `log q` is about `R log Q`, large against `n log Q`.

One step (`heightLE_step`): let `r ≤ 1 / 2` and `q = Q ^ l`, `l ≤ R + 9 n`. Let `x` have height at
most `B`, lie nearly below `𝓘` and have mass at most `2 n #κ`. Then `x'` has height at most
`2 B + ϖ #κ (r² log 2 · R log Q + O(n log Q))`. Idea: by `QuadrantDiscs` the fibre `h` of points
`z v` has height at most `∑ ht (z v) + (log 2 / 2 + 1 / Q) ∑ ‖z v‖² + log Q ‖h‖²`, where `log 2`
comes from discs of radius near `1 / 2`. First subtract `r 𝓘(X, Y) / 2` from each datum. For `x = 0`
each is left with the squared norm `r² #κ log q / 2`, and four of these times `log 2 / 2` give the
main term. The errors are small as `x` and `x'` are light. Main result (`heightLE_tree`): the tree
is light (`Mass`), so after `t ≤ n` steps of growing weights `r s ≤ 1 / 2`, for `t + l ≤ R + 9 n`,
its height on `m` coordinates is at most `m log Q · ϖ (R (∑ (r s)² / 2) log 2 + 2000 t n)`.
-/

open Function Discrete CatZeroCone ModP ParabolicBundle FiltrationCone
open Fintype (card)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

/-! ### The mass of a step -/

variable {L Δ κ : Type} [Field L] [NumberField L] {X : FiltrationCone L} [Fintype Δ] [Nonempty Δ]
  [Fintype κ] [DecidableEq κ]

namespace HeightBoundParameters

variable (S : HeightBoundParameters L) (r : ℝ≥0) {q : ℕ} [NeZero q]
  {x : CenteredFamily X (κ → ZMod q)}

/-- The mass `⟪·, 1⟫` of the step on a cube is at most twice that of `x` plus `24 r card κ`. -/
theorem inner_step_one_le : ⟪S.step r x, 1⟫ ≤ r * (24 * card κ) + 2 * ⟪x, 1⟫ := by
  -- The step is the fibre less `2 r 𝓘`, whose mass cancels the `log q` in the four entropies.
  have one_le : (1 : ℝ) ≤ q := mod_cast NeZero.one_le
  let line (v) := linearForm v ∘ leastResidue (κ := κ ⊕ κ) (q := q)
  -- An entry of a line is an entry of the pair, or a sum or difference of two.
  have entry_le (v Z k) : (line v Z k : ℝ) ^ 2 ≤ (2 * q) ^ 2 := by
    have le := abs_leastResidue_le Z
    fin_cases v <;> simp [line, linearForm, sq_le_sq] <;> grind
  have entropy_le (v) : Finset.univ.entropy (line v) ≤ card κ * (Real.log (2 * q) + 4) := by
    simpa using entropy_le_of_expect_sq_le (by nlinarith) fun k =>
      Finset.expect_le Finset.univ_nonempty fun Z _ => entry_le v Z k
  calc ⟪S.step r x, 1⟫
      = ⟪S.step r x ∔ (2 * r) • 1, 1⟫ - r * (4 * (card κ * Real.log q)) := by
        simp [inner_coneAdd_one, CatZeroCone.inner_smul_left, inner_self, norm_one_sq]
        ring
    _ = r * (∑ v, Finset.univ.entropy (line v) - 4 * (card κ * Real.log q)) + 2 * ⟪x, 1⟫ := by
        rw [← S.fibre_markedPointFamily, S.inner_fibre_one]
        simp [inner_markedPointFamily_one, line, Fin.sum_univ_three]
        ring
    _ ≤ r * (4 * (card κ * (Real.log 2 + 4))) + 2 * ⟪x, 1⟫ := by
        grw [entropy_le, Real.log_mul two_ne_zero (NeZero.ne _)]
        simp [mul_add, add_right_comm]
    _ ≤ _ := by
        grw [Real.log_le_self zero_le_two]
        linarith

/-! ### The height of a step

The cone has no differences, but for uniform `E` there is a point `o` of height at most zero that
serves as `-𝓘(E)` for the values of families at `E` (`oppositeInfo`). Adding `r o / 2` at each of
the four marked points raises no height, adds `2 r o` to the fibre `x' ∔ 2 r 𝓘`, which leaves `x'`,
and turns the squared norm of a weight `a` into `‖a‖² - r ⟪a, 1⟫ + r² ‖𝓘‖² / 4`. -/

/-- **The height of a fibre less `2 r 𝓘`.** This is the height bound behind `heightLE_step`. Here
`∔` is the sum of the cone, `𝓘`, written `1`, is the information point, of squared norm the entropy
`log #Δ`, and `⟪a, 1⟫` is the mass of `a`. Let the fibre of the `a v`, in the unit `ϖ`, be
`z ∔ 2 r 𝓘`. Let `a v` have height at most `B` and `‖a v‖² ≤ r ⟪a v, 1⟫ + ε`, where `ε = 0` would do
if the `a v` were `r` times information points. Then `z` has height at most
`4 B + ϖ ((log 2 / 2 + 1 / Q) (r² log #Δ + 4 ε) + log Q ‖z‖ ^ 2)`. The
constants are those of `height_fibre_hnFiltration_fourMarkedPoints_le` for the prime `N = Q = S.Q`.
-/
theorem heightLE_of_fibre_eq {a : Option (Fin 3) → CenteredFamily X Δ} {z : CenteredFamily X Δ}
    {B ε : ℝ} {E} (hE : Uniform E) (fibre_eq : S.fibre a = z ∔ (2 * r) • 1)
    (height : ∀ v, HeightLE (a v E) B) (short : ∀ v, ‖a v‖ ^ 2 ≤ r * ⟪a v, 1⟫ + ε) :
    HeightLE (z E) (4 * B + S.ϖ * ((Real.log 2 / 2 + 1 / S.Q) *
      (r ^ 2 * Real.log (card Δ) + 4 * ε) + Real.log S.Q * ‖z‖ ^ 2)) := by
  -- Subtract `r 𝓘 / 2` at each marked point by adding a multiple of the opposite `o` of `𝓘(E)`.
  -- Products with `o` are masses up to sign, so they add, and the resulting points `b` have the
  -- fibre `z`.
  let o := oppositeInfo X E
  have product (x : CenteredFamily X Δ) : ⟪x E, o⟫ = -⟪x, 1⟫ := x.inner_apply_oppositeInfo hE
  let b (v) := a v E ∔ (r / 2) • o
  have fibre_b := calc hnFibreInUnit S.ϖ (fourMarkedPoints L) b (S.I : L)
    _ = S.fibre a E ∔ (∑ _ : Option (Fin 3), r / 2) • o := by
      rw [hnFibreInUnit_coneAdd_smul, S.fibre_apply hE]
      simp [← S.fibre_apply hE, product, S.inner_fibre_one]
    _ = z E ∔ (2 * r) • info X E ∔ (2 * r) • o := by
      norm_num [fibre_eq, hE, show 4 * (r / 2) = 2 * r by ring]
    _ = z E := hE.coneAdd_smul_info_coneAdd_smul_oppositeInfo (z.dependsOnVar hE) _
  -- This costs no height, and leaves about a quarter of `r² ‖𝓘‖² = r² log #Δ` of each squared norm.
  have height_b (v) : HeightLE (S.ϖ • b v) (S.ϖ * B) := by
    simpa using ((height v).coneAdd_smul (heightLE_oppositeInfo_zero E) (r / 2)).smul S.ϖ
  have norm_b (v) : ‖S.ϖ • b v‖ ^ 2 ≤ S.ϖ ^ 2 * (r ^ 2 * Real.log (card Δ) / 4 + ε) := by
    -- Expand `‖b v‖² = ‖a v‖² - r ⟪a v, 1⟫ + r² ‖𝓘‖² / 4`.
    grw [CatZeroCone.norm_smul, mul_pow, norm_coneAdd_sq, CenteredFamily.norm_apply, short]
    simp [CatZeroCone.norm_smul, mul_pow, CatZeroCone.inner_smul_right, product, o,
      hE.isOpposite_oppositeInfo.norm_eq, hE.norm_info_sq]
    exact le_of_eq (by ring)
  -- Bound the height of the fibre `ϖ z` of the points `ϖ b`, and divide by `ϖ`.
  have law := height_fibre_hnFiltration_fourMarkedPoints_le (N := S.Q) S.I_sq height_b
    (by linarith [S.le_Q])
  -- Insert the norms: four times `norm_b`, and `ϖ ‖z‖` for the fibre.
  refine fibre_b ▸ (law.smul S.ϖ⁻¹).mono (by simp) ?_
  grw [norm_b, (inv_smul_eq_iff₀ S.ϖ_pos.ne').1 fibre_b]
  simp [CatZeroCone.norm_smul]
  exact le_of_eq (by field [S.ϖ_pos.ne'])

/-- The main term of the height of a step: the constant `log 2 / 2 + 1 / Q` of the harmonic fibre
bound times the entropy `2 #κ l log Q` of a uniform pair of vectors modulo `q = Q ^ l`. For
`l ≤ R + 9 n` it is at most `R log Q log 2 + 20 n log Q` for each coordinate. -/
theorem mul_log_card_le {l : ℕ} (q_eq : q = S.Q ^ l) (hl : l ≤ S.R + 9 * S.n) :
    (Real.log 2 / 2 + 1 / S.Q) * Real.log (card (κ ⊕ κ → ZMod q)) ≤
      card κ * (Real.log S.Q * (S.R * Real.log 2 + 20 * S.n)) :=
  calc _ = card κ * (Real.log S.Q * (l * Real.log 2) + 2 * (l * Real.log S.Q / S.Q)) := by
        simp [q_eq]
        ring
    -- Here `l log Q / Q ≤ n`.
    _ ≤ card κ * (Real.log S.Q * ((S.R + 9 * S.n) * Real.log 2) + 2 * S.n) := by
        grw [S.mul_log_le_mul hl, hl, mul_div_cancel_right₀ _ (NeZero.ne _)]
        push_cast
        rfl
    -- Use `log 2 ≤ 2` and `1 ≤ log Q` in the multiples of `n`.
    _ ≤ _ := by
        linear_combination (card κ : ℝ) * S.n *
          (9 * Real.log S.Q * Real.log_le_self zero_le_two + 2 * S.one_le_log_Q)

/-- **A step doubles the height and adds about `ϖ r² log 2` times the entropy.** Let `x` attach a
point `x E` of height at most `B` and mass `⟪x E, 𝓘(E)⟫ ≤ 2 n #κ` to each uniform `E` in `(ℤ/q)^κ`,
where `q = Q ^ l` and `l ≤ R + 9 n`. Let `x` lie below `𝓘` along all maps up to `4 √#κ` (`LeAlong`),
twice the bound `carryBound κ` for the root of the entropy of a carry. Then the step of weight
`r ≤ 1 / 2` has height at most `2 B + #κ log Q · ϖ (R r² log 2 + 4000 n)`.
The constant `4000` is crude. -/
theorem heightLE_step {l : ℕ} (q_eq : q = S.Q ^ l) (hl : l ≤ S.R + 9 * S.n) (hr : (r : ℝ) ≤ 2⁻¹)
    (below : ∀ f : (κ ⊕ κ → ZMod q) → _, LeAlong f x 1 (2 * carryBound κ))
    (light : ⟪x, 1⟫ ≤ 2 * (card κ * S.n)) {B : ℝ}
    (height : ∀ ⦃E⦄, Uniform E → HeightLE (x E) B) ⦃E⦄ (hE : Uniform E) :
    HeightLE (S.step r x E)
      (2 * B + card κ * (Real.log S.Q * (S.ϖ * (S.R * (r ^ 2 * Real.log 2) + 4000 * S.n)))) := by
  -- Apply `heightLE_of_fibre_eq` to the weights `a v`. All errors are multiples of `M = n #κ`.
  let a := markedPointFamily r leastResidue (onPartner x)
  set M : ℝ := card κ * S.n
  let e := carryBound (κ ⊕ κ)
  have card_le : card κ ≤ M := le_mul_of_one_le_right (by positivity) (mod_cast S.n_pos)
  have e_sq : e ^ 2 ≤ 8 * M := by
    simp [e, mul_pow]
    linarith
  -- Each `a v = r i ∔ x / 2` lies below `(r + 1 / 2) 𝓘` up to `2 e`, as the pair determines the
  -- line in the information point `i`, at the cost of two carries, and the vector that `x` reads.
  let i (v) := infoComp X (linearForm v ∘ leastResidue (κ := κ ⊕ κ) (q := q))
  have old (v) : LeAlong id (onPartner x v) 1 (2 * carryBound κ) :=
    (below _).comap_left _ _ (comp_id _)
  have cap (v) : LeAlong id (a v) ((r + 2⁻¹) • 1) (2 * e) := by
    rw [← smul_coneAdd_smul]
    refine (leAlong_markedPointFamily r (hasSmallCarry_leastResidue id)
      (injective_id.factorsThrough _) (old v)).mono ?_
    grw [hr, carryBound_le_carryBound_sum (κ := κ)]
    exact le_of_eq (by simp [← two_mul, e])
  -- The squared norm of `i` is its mass, and the light family `x / 2` adds little to it.
  have weight (v) : ‖a v‖ ^ 2 ≤ r * ⟪a v, 1⟫ + 34 * M := by
    have mass_a : ⟪a v, 1⟫ = r * ‖i v‖ ^ 2 + ⟪x, 1⟫ / 2 := by
      rw [inner_markedPointFamily_one, norm_infoComp_sq, onPartner, inner_comap_one, inv_mul_eq_div]
    calc ‖a v‖ ^ 2 ≤ r ^ 2 * ‖i v‖ ^ 2 + 2 * (r + 2⁻¹) * (2⁻¹ * ⟪x, 1⟫) + (2 * e) ^ 2 := by
          simpa [CatZeroCone.norm_smul, CatZeroCone.inner_smul_left, inner_comap_one, mul_pow]
            using (cap v).norm_coneAdd_sq_le
      _ = r * ⟪a v, 1⟫ + ((r + 1) / 2 * ⟪x, 1⟫ + 4 * e ^ 2) := by
          rw [mass_a]
          ring
      _ ≤ r * ⟪a v, 1⟫ + (2 / 2 * (2 * M) + 4 * (8 * M)) := by
          grw [light, e_sq, show (r : ℝ) + 1 ≤ 2 by linarith]
      _ = _ := by ring
  -- The fibre `z ∔ 2 r 𝓘` lies below the fibre `(4 r + 2) 𝓘` of the bounds. Cancel `2 r 𝓘`.
  set z := S.step r x
  have step_le : LeAlong id z ((2 * r + 2) • 1) (4 * (2 * e)) := by
    -- Four equal weights have the constant filtration given by their sum.
    have bounds : S.fibre (fun _ => (r + 2⁻¹) • 1) =
        ((2 * r + 2) • 1 ∔ (2 * r) • 1 : CenteredFamily X (κ ⊕ κ → ZMod q)) := by
      apply hnFibreInUnit_eq_of_eq_const
      simp [smul_smul, smul_coneAdd_smul, hnFiltration_smul_eq_const_sum_smul]
      ring_nf
    refine .of_add_smul_one (θ := 2 * r) ?_
    rw [← S.fibre_markedPointFamily, ← bounds]
    exact (S.leAlong_fibre cap).mono (by simp)
  -- The step `z` is light too, so it is short.
  have mass := calc ⟪z, 1⟫
    _ ≤ r * (24 * card κ) + 2 * ⟪x, 1⟫ := S.inner_step_one_le r
    _ ≤ 2⁻¹ * (24 * M) + 2 * (2 * M) := by grw [light, card_le, hr]
    _ = 16 * M := by ring
  have short := calc ‖z‖ ^ 2
    _ ≤ 2 * (2 * r + 2) * ⟪z, 1⟫ + (4 * (2 * e)) ^ 2 := by
        -- Write `z` as `0 ∔ z`.
        rw [← zero_coneAdd z] at step_le
        simpa using step_le.norm_coneAdd_sq_le
    _ ≤ 2 * (2 * 2⁻¹ + 2) * (16 * M) + 4 ^ 2 * (2 ^ 2 * (8 * M)) := by
        grw [mass, hr, mul_pow, mul_pow, e_sq]
    _ = 608 * M := by ring
  -- Entropy points have height at most zero, so only half of `x` counts at a marked point.
  have halves (v) : HeightLE (a v E) (2⁻¹ * B) := by
    simpa [a, hE, infoComp_apply] using ((heightLE_info_zero _).smul r).coneAdd
      ((height (hE.comp (isBalanced_linearForm _))).smul 2⁻¹)
  refine (S.heightLE_of_fibre_eq r hE (S.fibre_markedPointFamily r x) halves weight).mono le_rfl ?_
  -- It remains to insert the bounds, `4 · 34 M` from `weight` and `608 M` from `short`. The factor
  -- `c` is at most `log Q` in the error terms, and `H` is the entropy of the pair.
  set c := Real.log 2 / 2 + 1 / S.Q
  set H := Real.log (card (κ ⊕ κ → ZMod q))
  have c_le : c ≤ Real.log S.Q := by
    unfold c
    grw [← S.one_le_log_Q, ← S.le_Q, Real.log_two_lt_d9]
    norm_num
  calc _ = 2 * B + S.ϖ * (r ^ 2 * (c * H) + c * (136 * M) + Real.log S.Q * ‖z‖ ^ 2) := by ring
    _ ≤ 2 * B + S.ϖ * (r ^ 2 * (card κ * (Real.log S.Q * (S.R * Real.log 2 + 20 * S.n))) +
          Real.log S.Q * (136 * M) + Real.log S.Q * (608 * M)) := by
        grw [S.mul_log_card_le q_eq hl, c_le, short]
    _ = 2 * B + card κ * (Real.log S.Q *
          (S.ϖ * (S.R * (r ^ 2 * Real.log 2) + (20 * r ^ 2 + 744) * S.n))) := by ring
    _ ≤ _ := by
        gcongr
        grw [hr]
        norm_num

end HeightBoundParameters

/-! ### The height of the tree -/

variable {t l : ℕ} {S : HeightBoundParameters L} {r : ℕ → ℝ≥0}
  {x : CenteredFamily X (κ → ZMod (S.Q ^ l))} (tree : S.IsTree r t x)
include tree

/-- A tree lies below `𝓘` in the order of families (`LeAlong`), along every map and up to the error
`4 √#κ`, as it is zero or a clip. -/
theorem tree_le_one (f : Δ → _) : LeAlong f x 1 (2 * carryBound κ) := by
  cases tree with
  | zero => exact CenteredFamily.LeAlong.zero_left.mono (by simp)
  | succ => exact clipped_le_one f

/-- **The height of a tree.** Start from zero and apply `t` steps of growing weights `r s ≤ 1 / 2`,
each of which doubles the number of coordinates and is followed by a clip that divides the modulus
by `Q` (`IsTree`); the result is a family on `(ℤ / Q ^ l) ^ κ`. For
`t ≤ n` and `t + l ≤ R + 9 n` its height at each uniform variable is at most
`#κ log Q · ϖ (R (∑ (r s)² / 2) log 2 + 2000 t n)`. -/
theorem heightLE_tree (mono : Monotone r) (hr : ∀ s, (r s : ℝ) ≤ 2⁻¹) (ht : t ≤ S.n)
    (hl : t + l ≤ S.R + 9 * S.n) ⦃E⦄ (hE : Uniform E) :
    HeightLE (x E) (card κ * (Real.log S.Q * (S.ϖ *
      (S.R * ((∑ s ∈ .range t, r s ^ 2) / 2 * Real.log 2) + t * (2000 * S.n))))) := by
  induction tree with
  | zero => simpa using heightLE_zero
  | @succ t κ _ _ l x tree ih =>
    -- The tree lies below `𝓘` and has small mass. So the step doubles the height and adds the
    -- bound of `heightLE_step` for each old coordinate. The clip adds nothing.
    have r_le (s) : (r s : ℝ) ≤ 1 := (hr s).trans (by norm_num)
    have sum_le : ∑ s ∈ .range t, (r s : ℝ) ≤ S.n := by
      grw [r_le, ← ht]
      simp
    have light := calc ⟪x, 1⟫
      _ ≤ card κ * ((∑ s ∈ .range t, r s) / 2 * Real.log 2) + card κ * S.n / S.Q ^ S.w :=
          S.errorUnit_sq κ ▸ inner_tree_one_le tree mono hr (by omega)
      _ ≤ card κ * (S.n / 2 * 2) + card κ * S.n / 1 := by
          grw [NNReal.coe_sum, sum_le, Real.log_le_self zero_le_two,
            ← one_le_pow₀ (mod_cast S.Q.pos)]
      _ = 2 * (card κ * S.n) := by ring
    have step := S.heightLE_step _ rfl (by omega) (hr t) (tree_le_one tree) light
      (ih (by omega) (by omega))
    refine (heightLE_clipped step hE).mono le_rfl (le_of_eq ?_)
    push_cast [Finset.sum_range_succ, Fintype.card_sum]
    ring

end HeightUpperBound
