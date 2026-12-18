import New.Zeta.HeightUpperBound.Tree.Defs

/-!
# The mass of a tree

This file bounds the mass `⟪x, 1⟫` of the tree (`Defs`) from above, for the upper bound for heights
in the Castelnuovo–Severi inequality. The family `1` is `𝓘`, of squared norm the entropy `H`. A
family `x` *lies below* `y` *along* `f` if `x (E + f D) ∔ y D` is near `x E ∔ y D`
(`LeAlong f x y`): `y D` knows as much of the shift as `x` sees, as `𝓘(f D)` does for `x = 𝓘`. Along
the identity this bounds the mass of `x` by that of `y`.

Main result (`inner_tree_one_le`): the mass of a tree of steps of growing weights `r s ≤ 1 / 2`, on
a cube of side at most `Q ^ (R + 9 n)`, is at most `(∑ r s / 2) log 2` for each coordinate, up to a
small error. A step on `(X, Y)` doubles the mass and adds `r (H(X + Y) + H(X - Y) - H(X) - H(Y))`.
The pairs in the tree are uniform, and for them the bracket is near `1` for each pair, more than
`log 2`; so the clips remove mass. After a clip a step is seen only through shifts that are short
against its cube, and it lies below a point whose bracket is that of the law of the shift. Going
back along the tree, this law is replaced by the difference of two copies at each step. It
approaches a Gaussian, for which the bracket is `log 2`.

Let the coordinates `κ` of `z` be independent copies of an integer variable of mean square `≤ v`
(`v ≥ 1`), bounded by the side of the cube, and let `z'` be the difference of two copies of `z`.
The mean square `2 v` bounds the entropy: the *deficit* `#κ (log (2 v) / 2 + 4) - H(z')` is
nonnegative. Claim (`exists_tree_le`): the tree lies nearly below some `y` along `z`, with
`⟪y, 1⟫ ≤ #κ (∑ r s / 2) log 2 + r t · deficit`. Step along `(X, Y) = z'`: the entropies of `X + Y`
and `X - Y`, differences of copies of a vector of mean square `2 v`, cancel against the two old
deficits, and the weight of the new deficit may grow. Finally `z` is uniform in a cube of side `q`,
`v = q²`, and `H(z') ≥ #κ log q`.
-/

open Discrete CatZeroCone ModP LatticeBox
open Fintype (card)
open scoped NNReal RealInnerProductSpace BigOperators

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {ι Θ : Type} [Fintype ι]
  [DecidableEq ι] [Fintype Θ] [Nonempty Θ] {t l : ℕ} {S : HeightBoundParameters L} {r : ℕ → ℝ≥0}

/-- The entropy of a function on a finite set with the uniform law. -/
local notation "H" => Finset.entropy Finset.univ

/-- The difference of two independent copies of a random variable `ζ`. -/
abbrev difference {G : Type} [Sub G] (ζ : Θ → G) (p : Θ × Θ) : G := ζ p.1 - ζ p.2

section Moment

variable {v : ℝ} {ζ : Θ → ℤ} (moment : 𝔼 θ, (ζ θ : ℝ) ^ 2 ≤ v)
include moment

/-- The difference of two independent copies has at most twice the mean square. -/
theorem expect_sub_sq_le : 𝔼 p, ((difference ζ p : ℤ) : ℝ) ^ 2 ≤ 2 * v := by
  simp [sub_sq, ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_add_distrib,
    Finset.expect_sub_distrib, ← Finset.mul_expect, ← Finset.expect_mul]
  linarith [mul_self_nonneg (𝔼 θ, (ζ θ : ℝ))]

/-- Let the coordinates of two independent vectors be independent copies of an integer variable `ζ`
of mean square at most `v`, `v ≥ 1`. Their difference has entropy at most `log (2 v) / 2 + 4` for
each coordinate. -/
theorem entropy_sub_le (hv : 1 ≤ v) :
    H (difference (ζ ∘ · : (ι → Θ) → _)) ≤ card ι * (Real.log (2 * v) / 2 + 4) := by
  refine entropy_le_of_expect_sq_le (by linarith) fun k => ?_
  have eval := isBalanced_eval (α := fun _ : ι => Θ) k
  exact ((eval.prodMap eval).expect_comp _).trans_le (expect_sub_sq_le moment)

end Moment

/-- Let the coordinates of two independent vectors `X`, `Y` be independent differences of two copies
of `ζ`. Then `X + Y` and `X - Y` have the same entropy, as `Y` has the law of `-Y`. -/
theorem entropy_add_eq_entropy_sub (ζ : Θ → ℤ) :
    H (fun p : (ι → Θ × Θ) × (ι → Θ × Θ) => difference ζ ∘ p.1 + difference ζ ∘ p.2) =
      H (difference (difference ζ ∘ · : (ι → Θ × Θ) → _)) := by
  -- To change the sign of `Y`, exchange the two copies in each of its coordinates.
  have swap : IsBalanced (Prod.map id (Prod.swap ∘ ·) : (ι → Θ × Θ) × (ι → Θ × Θ) → _) :=
    isBalanced_id.prodMap (.of_bijective Prod.swap_bijective.comp_left)
  refine (congrArg H ?_).trans (swap.entropy_comp _)
  ext p k
  simp [difference]
  ring


/-- **One step.** Let `τ = (X, Y)` be a pair of independent copies of an integer vector `w`. Add
`τ mod q` to a uniform point of `(ℤ/q)^(ι ⊕ ι)`, and let the carry, the multiple of `q` lost by
wrapping around, have entropy at most `e²` (`HasSmallCarry`). Let `x` be a family on `(ℤ/q)^ι` that
lies below `y` along `w` up to `δ`: for independent uniform `E` in the cube and `D` among the
samples of `w`, the sum in the cone `x (E + w D) ∔ y D` is within `δ` of `x E ∔ y D` (`LeAlong`).
The step of `x` of weight `r` is the family on pairs made by `step`: a fibre of a
Harder–Narasimhan filtration, less `2 r 𝓘`. It lies below some `u` along `τ` up to `8 r e + 2 δ`,
and the mass `⟪u, 1⟫` is at most `2 ⟪y, 1⟫ + r (H(X + Y) + H(X - Y) - H(τ))`, with `H` the
entropy. -/
theorem HeightBoundParameters.exists_step_le (r : ℝ≥0) {w : Θ → ι → ℤ} {τ : Θ × Θ → ι ⊕ ι → ℤ}
    (τ_eq : τ = fun p => Sum.elim (w p.1) (w p.2)) {q : ℕ} [NeZero q] {e δ : ℝ}
    (adds : HasSmallCarry e leastResidue (cubeMod q ∘ τ) τ) {x} {y : CenteredFamily X Θ}
    (below : LeAlong (cubeMod q ∘ w) x y δ) :
    ∃ u, LeAlong (cubeMod q ∘ τ) (S.step r x) u (8 * r * e + 2 * δ) ∧ ⟪u, 1⟫ + r * H τ ≤
      2 * ⟪y, 1⟫ + r * (H (linearForm (some 1) ∘ τ) + H (linearForm (some 2) ∘ τ)) := by
  -- At `0, 1, -1, ∞` the step reads `x` on `X, Y, X, Y` (`onPartner`); read `y` on their samples.
  let left := y.comap _ (isBalanced_fst (β := Θ))
  let right := y.comap _ (isBalanced_snd (α := Θ))
  let y' (v : Option (Fin 3)) := v.elim right ![left, right, left]
  have read (v) : LeAlong (cubeMod q ∘ τ) (onPartner x v) (y' v) δ := by
    -- The shift `τ` of the pair shifts `X` by `w p.1` and `Y` by `w p.2`; pull `below` back.
    subst τ_eq
    fin_cases v <;> exact below.comap _ _ _ rfl
  -- The point `u` is the fibre `h` for `τ` and `y'` less `2 r 𝓘(τ)`: if `z ∔ 2 r 𝓘` lies below `h`,
  -- then `z` lies below `u` (`bounds`). The step is such a `z`.
  let h := S.fibre (markedPointFamily r τ y')
  obtain ⟨k, known : τ.FactorsThrough (cubeMod (2 ^ k) ∘ τ),
      above : LeAlong (cubeMod (2 ^ k) ∘ τ) ((2 * r) • 1) h⟩ := S.exists_leAlong_fibre r τ y'
  obtain ⟨u, mass : ⟪u, 1⟫ + 2 * r * H (cubeMod (2 ^ k) ∘ τ) ≤ ⟪h, 1⟫, bounds⟩ :=
    above.exists_sub_infoComp
  have fibre_le : LeAlong (cubeMod q ∘ τ) (S.step r x ∔ (2 * r) • 1) h (8 * r * e + 2 * δ) := by
    -- Add the errors `2 r e + δ / 2` of the four marked points.
    rw [← S.fibre_markedPointFamily]
    refine (S.leAlong_fibre fun v => leAlong_markedPointFamily r adds .rfl (read v)).mono
      (le_of_eq ?_)
    simp
    ring
  refine ⟨u, bounds fibre_le, ?_⟩
  -- The mass of `h` is the sum of the masses `r H(line) + ⟪y, 1⟫ / 2` at the four points.
  let line (v) := H (linearForm v ∘ τ)
  have mass_y' (v) : ⟪y' v, 1⟫ = ⟪y, 1⟫ := by fin_cases v <;> exact inner_comap_one ..
  have mass_h := calc ⟪h, 1⟫
    _ = ∑ v, (r * line v + 2⁻¹ * ⟪y' v, 1⟫) := by
        simp only [h, line, S.inner_fibre_one, inner_markedPointFamily_one]
    _ = r * (line (some 0) + line none) + r * (line (some 1) + line (some 2)) + 2 * ⟪y, 1⟫ := by
        norm_num [mass_y', Fin.sum_univ_three]
        ring
  -- The entropies of the independent lines `X` and `Y` cancel against that of `τ`.
  have apart : line (some 0) + line none ≤ H τ := by
    subst τ_eq
    exact (entropy_prodMap w w).symm.trans_le <| Finset.entropy_le_of_factorsThrough
      (.comp_left .rfl (Equiv.sumArrowEquivProdArrow ι ι ℤ))
  calc ⟪u, 1⟫ + r * H τ = ⟪u, 1⟫ + 2 * r * H τ - r * H τ := by ring
    _ ≤ ⟪h, 1⟫ - r * (line (some 0) + line none) := by
        grw [apart, ← mass, ← Finset.entropy_le_of_factorsThrough known]
    _ = _ := by linear_combination mass_h

variable {κ : Type} [Fintype κ] [DecidableEq κ] {x : CenteredFamily X (κ → ZMod (S.Q ^ l))}
  (tree : S.IsTree r t x) (mono : Monotone r) (hr : ∀ s, (r s : ℝ) ≤ 2⁻¹)
include tree mono hr

/-- **The mass of a tree along a random vector.** Let `x` be a family made by
`t` steps of growing weights `r s ≤ 1 / 2` on the cube `(ℤ / Q ^ l)^κ`. Let `ζ` be an integer random
variable with `Λ ^ 4 |ζ| ≤ Q ^ l` and `𝔼 ζ² ≤ v`, where `Λ, v ≥ 1`. Let `z` be a vector of `#κ`
independent copies of `ζ`, and `z'` the difference of two copies of `z`. Then there is a family `y`
on the samples of `z` such that for `E` uniform in the cube, `x (E + z) ∔ y` is within `7 e` of
`x E ∔ y` (`LeAlong`), and
`⟪y, 1⟫ ≤ #κ ∑_{s < t} r s log 2 / 2 + r t (#κ (log (2 v) / 2 + 4) - H(z'))`. Here `r t` is the
weight of the next step, `H` is the entropy, the last bracket is the deficit of `H(z')` against its
bound `entropy_sub_le`, and `e = 2 √#κ / Λ` (`carryBound`) bounds the root of the entropy of the
carry when `z` is added to `E`. -/
theorem exists_tree_le {v Λ : ℝ} (hv : 1 ≤ v) (hΛ : 1 ≤ Λ) {ζ : Θ → ℤ}
    (small : ∀ θ, Λ ^ 4 * |(ζ θ : ℝ)| ≤ (S.Q ^ l : ℕ))
    (moment : 𝔼 θ, (ζ θ : ℝ) ^ 2 ≤ v) :
    ∃ y, LeAlong (cubeMod _ ∘ (ζ ∘ ·)) x y (7 * (carryBound κ / Λ)) ∧
      ⟪y, 1⟫ ≤ card κ * ((∑ s ∈ .range t, r s) / 2 * Real.log 2) +
        r t * (card κ * (Real.log (2 * v) / 2 + 4) - H (difference (ζ ∘ · : (κ → Θ) → _))) := by
  -- Induct on `t`: a step along `ζ` uses the old tree along the difference `ζ'` of two copies, with
  -- `2 v` and `4 Λ`. So the error stays bounded, by `(4 + 2 · 7 + 2) e / 4 + 2 e = 7 e`.
  induction tree generalizing Θ v Λ with
  | zero =>
    refine ⟨0, CenteredFamily.LeAlong.zero_left.mono (by positivity), ?_⟩
    grw [entropy_sub_le moment hv]
    simp
  | @succ t κ _ _ l x _ ih =>
    -- The old tree `x` has the coordinates `κ`, the new one `κ ⊕ κ`.
    -- Bound the old tree by `y` along the differences `ζ'`. Its cube is `Q` times longer, so
    -- carries are rarer.
    let ζ' := difference ζ
    have small' (p) : (4 * Λ) ^ 4 * |(ζ' p : ℝ)| ≤ (S.Q ^ (l + 1) : ℕ) := by
      grw [Int.cast_sub, abs_sub, pow_succ _ l, Nat.cast_mul, ← S.le_Q]
      linarith [small p.1, small p.2, (S.Q ^ l : ℕ).cast_nonneg (α := ℝ)]
    obtain ⟨y, below : LeAlong (cubeMod _ ∘ (ζ' ∘ ·)) x y (7 * (carryBound κ / (4 * Λ))), mass⟩ :=
      ih (by linarith) (by linarith) small' (expect_sub_sq_le moment)
    -- A difference `τ` of two new vectors is a pair of old vectors, with the coordinates `ζ'`; the
    -- bijection `π` regroups the samples in this way.
    let π : (κ → Θ × Θ) × (κ → Θ × Θ) ≃ (κ ⊕ κ → Θ) × (κ ⊕ κ → Θ) :=
      (Equiv.sumArrowEquivProdArrow ..).symm.trans (.arrowProdEquivProdArrow ..)
    have balanced : IsBalanced π := .of_bijective π.bijective
    let z' := difference (ζ ∘ · : (κ ⊕ κ → Θ) → _)
    let τ := z' ∘ π
    -- With `ε = carryBound (κ ⊕ κ) / Λ`, on the old cube `τ` has the carry `ε' = ε / 4`.
    let ε' := carryBound (κ ⊕ κ) / (4 * Λ)
    have τ_carry : HasSmallCarry ε' leastResidue (cubeMod (S.Q ^ (l + 1)) ∘ τ) τ :=
      hasSmallCarry_leastResidue_of_abs_le (by linarith) fun p k => small' ((π p).1 k, (π p).2 k)
    -- The step lies below some `u` along `τ`. The entropies of `X + Y` and `X - Y` are `line 1` and
    -- `line 2`.
    let line (i : Fin 3) := H (linearForm i ∘ τ)
    let δ := 8 * r t * ε' + 2 * (7 * (carryBound κ / (4 * Λ)))
    obtain ⟨u, step_le : LeAlong (cubeMod _ ∘ τ) (S.step (r t) x) u δ,
        step : ⟪u, 1⟫ + r t * H τ ≤ 2 * ⟪y, 1⟫ + r t * (line 1 + line 2)⟩ :=
      S.exists_step_le (r t) (τ := τ) (by ext p (k | k) <;> rfl) τ_carry below
    -- The clip lies below `u` plus `𝓘` of the subtracted vector, at the further cost of carries on
    -- both cubes. Project this vector away; the mass falls to that of `u`.
    let u' := u ∔ infoComp X (Prod.snd ∘ π)
    have clip_le : LeAlong (cubeMod _ ∘ (ζ ∘ ·) ∘ Prod.fst ∘ π)
        (clipped (S.step (r t) x) (S.Q ^ l)) u' (δ + 2 * (ε' + carryBound (κ ⊕ κ) / Λ)) :=
      step_le.clipped_le_coneAdd τ_carry
        (hasSmallCarry_leastResidue_of_abs_le (τ := fun p => ζ ∘ (π p).1) hΛ fun _ _ => small _)
        fun p p' (same : (π p).2 = (π p').2) => by simp [τ, z', same]
    have first := isBalanced_fst.comp balanced
    refine ⟨u'.map _ first, .map_right (clip_le.mono ?_), ?_⟩
    · -- The error doubles, but carries on the old cube are four times smaller: as `r t ≤ 1 / 2`,
      -- `δ + 2 (ε' + ε) ≤ (4 + 14 + 2) ε' + 2 ε = 7 ε`.
      unfold δ ε'
      grw [hr t, carryBound_le_carryBound_sum (κ := κ)]
      exact le_of_eq (by ring)
    have forget : ⟪u'.map _ first, 1⟫ ≤ ⟪u, 1⟫ := by
      unfold u'
      rw [← one_comap (isBalanced_snd.comp balanced)]
      exact u.inner_map_add_comap_one_le π.bijective first _ 1
    -- The line `X - Y` is a difference of two old vectors, and `X + Y` has the same entropy.
    -- The old bound has the sum `σ` over `s < t` and the mean square `2 v`.
    set σ := (∑ s ∈ .range t, r s : ℝ≥0)
    set b := Real.log (2 * v) / 2 + 4
    replace mass : ⟪y, 1⟫ ≤
        card κ * (σ / 2 * Real.log 2) + r t * (card κ * (Real.log 2 / 2 + b) - line 2) := by
      rwa [Real.log_mul two_ne_zero (by positivity), add_div, add_assoc] at mass
    have sum_eq : line 1 = line 2 := entropy_add_eq_entropy_sub ζ
    have deficit : 0 ≤ card (κ ⊕ κ) * b - H z' := sub_nonneg.2 (entropy_sub_le moment hv)
    -- The entropies of the two lines cancel against the old deficits, and the number of coordinates
    -- doubles. The new deficit is nonnegative, so its weight may grow.
    calc _ ≤ 2 * ⟪y, 1⟫ + r t * (2 * line 2 - H z') := by
          rw [← show H τ = H z' from balanced.entropy_comp z']
          linear_combination forget + step + r t * sum_eq
      _ ≤ card (κ ⊕ κ) * ((σ + r t) / 2 * Real.log 2) + r t * (card (κ ⊕ κ) * b - H z') := by
          push_cast [Fintype.card_sum]
          linear_combination 2 * mass
      _ ≤ _ := by
          grw [Finset.sum_range_succ, NNReal.coe_add,
            ← show (r t : ℝ) ≤ r (t + 1) from mono t.le_succ]

/-- **The mass of a tree.** Let `x` be a family made by `t` steps (`IsTree`) of growing weights
`r s ≤ 1 / 2` on the cube `(ℤ / Q ^ l)^κ`. Its mass `⟪x, 1⟫`, the inner product with the family
`E ↦ 𝓘(E)` of squared norm the entropy, is at most `#κ (∑ r s / 2) log 2 + errorUnit ^ 2`: the step
`s` adds `r s log 2 / 2` for each coordinate. The error `errorUnit ^ 2 = #κ n / Q ^ w` (`Q`, `w`,
`n`, `R = w n` are the parameters of `S`) absorbs the constant and the carries of `exists_tree_le`;
the hypothesis `l ≤ R + 9 n` bounds `‖𝓘‖`, the factor of the carries. -/
theorem inner_tree_one_le (hl : l ≤ S.R + 9 * S.n) :
    ⟪x, 1⟫ ≤ card κ * ((∑ s ∈ .range t, r s) / 2 * Real.log 2) + S.errorUnit κ ^ 2 := by
  -- Take for `ζ` a uniform residue in `[0, q)`, where `q` is the side; its square is at most `q²`.
  let q : ℕ := S.Q ^ l
  have small (θ : ZMod q) : |((θ.cast : ℤ) : ℝ)| ≤ q := abs_leastResidue_le (fun _ : Unit => θ) ()
  have moment : 𝔼 θ : ZMod q, ((θ.cast : ℤ) : ℝ) ^ 2 ≤ q ^ 2 :=
    Finset.expect_le Finset.univ_nonempty fun θ _ => by grw [← sq_abs, small]
  set main := (∑ s ∈ .range t, r s) / 2 * Real.log 2
  let z' := difference (ZMod.cast ∘ · : (κ → ZMod q) → κ → ℤ)
  obtain ⟨y, below,
      mass : ⟪y, 1⟫ ≤ card κ * main + r t * (card κ * (Real.log (2 * q ^ 2) / 2 + 4) - H z')⟩ :=
    exists_tree_le tree mono hr (Λ := 1) (mod_cast NeZero.one_le) le_rfl
      (by simpa only [one_pow, one_mul] using small) moment
  -- The class of `z` is the point of the cube itself, and the mass is monotone up to the
  -- error `7 ε` times the norm `N = ‖𝓘‖`.
  let ε := carryBound κ
  let N := ‖(1 : CenteredFamily X (κ → ZMod q))‖
  have mass_le : ⟪x, 1⟫ ≤ ⟪y, 1⟫ + 7 * (ε / 1) * N :=
    (below.congr (f' := id) (coordMod_boxRep _ q)).inner_one_le
  -- A difference determines its class, which is uniform. So `log q` cancels in the bound for the
  -- mass.
  let cls (p : (κ → ZMod q) × (κ → ZMod q)) := p.1 + -p.2
  have uniform : IsBalanced cls :=
    isBalanced_fst.comp (CenteredFamily.isBalanced_shear fun d : κ → ZMod q => -d)
  have classes : card κ * Real.log q ≤ H z' :=
    calc _ = Real.log (card (κ → ZMod q)) := by simp
      _ = H cls := uniform.entropy_eq.symm
      _ ≤ H z' := Finset.entropy_le_of_factorsThrough fun _ _ same => by
        simpa [cls, z', sub_eq_add_neg, coordMod, funext_iff] using congr(cubeMod q $same)
  have light := calc ⟪y, 1⟫
    _ ≤ card κ * (main + r t * (Real.log 2 / 2 + 4)) := by
        rw [Real.log_mul two_ne_zero (mod_cast NeZero.ne _), Real.log_pow] at mass
        linear_combination mass + (r t : ℝ) * classes
    _ ≤ card κ * (main + 2⁻¹ * (2 / 2 + 4)) := by
        grw [Real.log_le_self zero_le_two, hr t]
    _ = card κ * main + 5 / 8 * ε ^ 2 := by
        simp [ε, mul_pow]
        ring
  -- Finally `7 ε N + 5 ε² / 8 ≤ e²`, as `2 ε = 4 √#κ` is negligible.
  have negligible : 100 * (2 * ε * (N + 3 * (2 * ε))) ≤ S.errorUnit κ ^ 2 :=
    S.mul_le_errorUnit_sq κ X hl (by positivity) (S.carryBound_le κ)
  linarith only [mass_le, light, negligible, sq_nonneg (S.errorUnit κ), sq_nonneg ε]

end HeightUpperBound
