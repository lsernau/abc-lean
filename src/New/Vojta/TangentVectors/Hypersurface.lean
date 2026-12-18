import Lib.Height.Hypersurface
import Lib.NumberField.Adelic.Minkowski
import Lib.Height.Northcott
import Lib.Combinatorics.MonomialsOfDegree
import New.WittVanishing.Main

/-!
# From a relation modulo `p` to a hypersurface of low height

This file is item 3 of the outline in `Main`, and it holds the one call of the Witt vanishing
theorem in the short tangent theorem; its definition `HasIntegralPolynomial` is read by
`Extrapolation`, and its namespace is that of atlases, as nothing here is special to tangent
vectors. Let `x` be a point over a number field `F`. If `|λ_v G|_v ≤ 1` at each place `v` and
`log |λ_v|_v` has positive average, then `G = 0` by the product formula. The Witt vanishing theorem
is an analogue that needs a large average, the surplus. It replaces `x` by Witt vectors `x̄` over an
`𝔽̄_p`-algebra `S` with valuations and a homomorphism `π : S → 𝔽̄_p` (a vanishing chain), and
`π G = 0` for the polynomials `G` of bounded degree with `λ_v G` bounded.

Main result (`Atlas.hasBoundedHeightRelation`): let an atlas `𝒜` have the surplus `s` at `x` (the
statement writes `a g`), and let `t` be some coordinates of `x`. On each chain of `𝒜` let `P(t̄)`
have no pole, for some nonconstant `P` of degree `≤ D`. If `s` is large and at least a fixed
fraction of the height of `x`, and the sizes are in the range of the Witt vanishing theorem, then
`t` lies on a hypersurface of degree `≤ D` with coefficients of height `≤ 2 s`. The proof is by
contradiction: without such a hypersurface, `𝒜` with one more family of charts still has the surplus
`s`, so it has a chain, which is also a chain of `𝒜` and on which each `P(t̄)` has a pole.

The case of one number `t` and `D = 1`. It is enough to show `h(t) ≤ 2 s`; suppose not. Add an
invertible variable `z`, and give it the value `1` (any small nonzero integer serves). The new
family has two
charts, with the coordinate `± z` and the multipliers `1` and `t`; allow `z` the log size
`τ = h(t) - s ≥ 0` at infinity. A place `v` uses the larger multiplier, so
`log |λ_v|_v = log max (1, |t|_v)` has the average `h(t) = τ + s`, and the surplus is `s`. If `t̄`
has no pole on the chain, then `z̄` and `t̄ z̄` are both bounded like `z̄`. So `π z̄ = 0`, which is
absurd for an invertible `z̄`.

In general let `Y` list the monomials `≠ 1` of degree `≤ D` in `t`, and write `P(t) = R · Y`. As
`(1, Y)` has no small linear relation, transference gives a basis of vectors `z` nearly parallel to
`Y` (`exists_basis_abs_minor_le`, a form of Kronecker's approximation theorem): the `z c` and the
`Y c * z j - Y j * z c` are integers of log size at most `τ = h(Y) - s`. These are the coordinates
of the new charts, and the multipliers are `1` and the `Y c`. If `R · Y` has no pole, then
`Y c (R · z) = R · (Y c * z - z c * Y) + z c (R · Y)` is bounded like the coordinates. So
`π (R · z) = 0` for all `z`, while `det z` is inverted; hence `R = 0`.
-/

open MvPolynomial WittJet NumberField Real Fintype Size
open WittVector (ghostComponent_eq_pow)
open scoped Matrix

noncomputable section

namespace WittVanishing

variable {A F σ ι δ : Type} [CommRing A] [Field F] [NumberField F] {n b k k' a w D e : ℕ}
  {H g : ℝ}

/-- The substitute for an equation among the coordinates `i l` of the point of a chain of length
`b + 1`. It is a polynomial `P ≠ 0` over `𝔽̄_p` without constant term, of degree at most `D`, whose
value at their first Witt coordinates has no pole on `T b`. In a function field such a value is a
constant, so the coordinates are algebraically dependent. -/
def Atlas.VanishingChain.HasIntegralPolynomial {𝒜 : Atlas A ι δ} (𝒯 : 𝒜.VanishingChain n (b + 1) k)
    (i : σ → ι) (D : ℕ) : Prop :=
  ∃ P : MvPolynomial σ 𝔽̄_[𝒯.p], P ≠ 0 ∧ P.coeff 0 = 0 ∧ P.totalDegree ≤ D ∧
    ∀ V ∈ 𝒯.T b, aeval (fun l ↦ (𝒯.x (.inl (i l))).coeff 0) P ∈ V.v.ball 𝔽̄_[𝒯.p] 0

/-! ### The hyperplane atlas -/

variable [DecidableEq σ] (𝒜 : Atlas A ι δ) (i : σ → ι) (M : Finset (σ →₀ ℕ)) (τ : ℝ)

/-- The atlas `𝒜` with new variables and one more family of charts (`ChartFamily`). The map `i`
picks variables `t = x ∘ i` of `𝒜`, the set `M` lists the exponents of monomials `Y j` in `t`, and
`τ` is a log size at infinity. The new variables are the entries of an `M × M` matrix, with rows
`z`, and the inverse of its determinant; the new family and this inverse have the index `none`.
Put `Y none = 1` and `z none = 0`. For each `c : Option M` the family has a chart with the
multiplier (the denominator `λ`) `Y c` and the coordinates `Y c z j - Y j z c`, among them `-z c`;
these have the weight `τ`, and the bound `γ` is `τ` too. The family rules out that a linear form
`R · Y` is constant (a hyperplane). The rows are to be nearly parallel to `Y`: the coordinates are
integral, at most `exp τ` at infinity. A place uses a chart with large `|Y c|`. If `R · Y` is
integral, then `Y c (R · z) = ∑ R j (Y c z j - Y j z c) + (R · Y) z c` is bounded like them. -/
abbrev hyperplaneAtlas : Atlas A (ι ⊕ M × M) (Option δ) where
  J := Option 𝒜.J
  den
    | some j => rename .inl (𝒜.den j)
    | none => (Matrix.of fun b j ↦ X (.inr (b, j))).det
  chartFamily
    | some j =>
      let ρ := 𝒜.chartFamily j
      { ρ with
        coord c l := rename (Sum.map .inl some) (ρ.coord c l)
        multiplier c := rename (Sum.map .inl some) (ρ.multiplier c) }
    | none =>
      -- The places of `t l` and of the matrix entry `(b, j)` among the variables and inverses.
      let t (l : σ) : (ι ⊕ M × M) ⊕ Option δ := .inl (.inl (i l))
      let entry (b j : M) : (ι ⊕ M × M) ⊕ Option δ := .inl (.inr (b, j))
      let Y (c : Option M) := rename t (monomial (c.elim 0 Subtype.val) 1)
      let z (b : M) (c : Option M) := c.elim 0 fun j ↦ X (entry b j)
      { ChartIndex := Option M
        CoordIndex := M × Option M
        coord c := fun (b, j) ↦ Y c * z b j - Y j * z b c
        coordWeight _ := τ
        multiplier := Y
        γ := τ }

variable {𝒜 i M τ}

/-- A vanishing chain of the hyperplane atlas of degree `k'` gives one of `𝒜` of any degree
`k ≤ k'`, with the same prime, ring and valuations. -/
def Atlas.VanishingChain.restrict (𝒯 : (hyperplaneAtlas 𝒜 i M τ).VanishingChain n b k')
    (hk : k ≤ k') : 𝒜.VanishingChain n b k :=
  𝒯.pullback (g := some) (fun _ ↦ rfl) fun j a G hG clears ↦ by
    -- A larger degree asks less for clearing and gives more decay.
    have clears' (V) (hV : V ∈ 𝒯.T a) :
        ((hyperplaneAtlas 𝒜 i M τ).chartFamily j).ClearsPoles n k' 𝒯.σ 𝒯.x V.v G := by
      simp only [ChartFamily.ClearsPoles, eval₂_rename]
      exact fun c α hα β hβ le ↦ Valuation.ball_mono (by gcongr) (clears V hV c α hα β hβ le)
    obtain ⟨decays, vanishes⟩ := 𝒯.cleared j a G (valuesDegreeLE_mono hk hG) clears'
    exact ⟨fun V hV ↦ Valuation.ball_mono (by gcongr) (decays V hV), vanishes⟩

variable (hM : ∀ a, a ∈ M ↔ a ≠ 0 ∧ a.degree ≤ D)
include hM

omit [DecidableEq σ] in
/-- The monomials `Y c`, with `Y none = 1`, have degree at most `D`. -/
theorem degree_elim_le (c : Option M) : (c.elim 0 (↑) : σ →₀ ℕ).degree ≤ D := by
  cases c <;> simp [(hM _).1]

/-- **No linear form in the monomials is integral on a vanishing chain of `hyperplaneAtlas`.** The
chain is a point with Witt vectors of length `n > 0` over an `𝔽̄_p`-algebra as coordinates, a set
`T b` of valuations and a homomorphism `π` to `𝔽̄_p` such that `π G = 0` whenever `G` has degree at
most `k > 0` and `Y c G` is bounded on `T b` like the minors `Y c z j - Y j z c` (`VanishingChain`).
Then each form `R · Y`, `R ≠ 0` over `𝔽̄_p`, in the monomials `Y j ≠ 1` of degree at most `D` has a
pole on `T b`. -/
theorem not_hasIntegralPolynomial_hyperplaneAtlas (hn : 0 < n) (hk : 0 < k)
    (𝒯 : (hyperplaneAtlas 𝒜 i M τ).VanishingChain n (b + 1) k) :
    ¬ 𝒯.HasIntegralPolynomial (.inl ∘ i) D := by
  -- Let `R` list the coefficients of `h`. If `R · Y` is integral, the new family clears the poles
  -- of `G r ^ q` for each row `z r`, where `G r = R · z r` and `q = p ^ (n - 1)`.
  rintro ⟨h, h_ne_zero, coeff_zero, degree_le, integral⟩
  have support_subset : h.support ⊆ M := fun a ha ↦
    (hM a).2 ⟨by grind, (le_totalDegree ha).trans degree_le⟩
  -- Read all polynomials at the point through first coordinates; the matrix `w` gives `z`.
  let ρ := (hyperplaneAtlas 𝒜 i M τ).chartFamily none
  let value (P) := WittVector.constantCoeff (𝒯.value P)
  let w : Matrix M M _ := .of fun b j ↦ 𝒯.x (.inl (.inr (b, j)))
  let z := WittVector.constantCoeff.mapMatrix w
  let t (l) := WittVector.constantCoeff (𝒯.x (.inl (.inl (i l))))
  let R (j : M) := h.coeff j
  let G (r) := ∑ j, R j • z r j
  -- The polynomial `h` is the form `R` in the monomials.
  have expand : h = ∑ j : M, monomial j.1 (R j) := by
    rw [Finset.sum_coe_sort M fun j ↦ monomial j (h.coeff j),
      ← Finset.sum_subset support_subset (by simp +contextual), ← as_sum]
  let Y (c) := value (ρ.multiplier c)
  have form_eq : aeval t h = ∑ j : M, R j • Y j := by
    rw [expand, map_sum]
    simp [Y, value, t, ρ, eval₂_rename, eval₂_monomial, aeval_monomial, Finsupp.prod,
      Algebra.smul_def, -WittVector.constantCoeff_apply]
  let q := 𝒯.p ^ (n - 1)
  have clears (r g) (hg : g ∈ 𝒯.T b) : ρ.ClearsPoles n k 𝒯.σ 𝒯.x g.v (G r ^ q) := by
    -- The coordinates of the chart `c` are the minors `Y c z j - Y j z c`, with `-z c` at `none`.
    intro c α _ s hs hz
    let minor (j) := value (ρ.coord c (r, j))
    have minor_eq (j : M) : Y c * z r j = minor j - Y j * minor none := by
      simp [minor, Y, value, z, w, ρ, -WittVector.constantCoeff_apply]
    have minor_mem (j) : minor j ∈ g.v.ball _ (α * τ + k * s) :=
      ((hz (r, j)).mono (by grw [← hk.nat_succ_le]; simp [ρ])).coeff_zero_mem hn
    -- Apply `R`: as `R · Y` is integral, `Y c (R · z)` is bounded like the minors.
    have mul_sum_eq : Y c * G r = ∑ j : M, R j • minor j - aeval t h * minor none := by
      simp only [G, form_eq, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
        minor_eq, smul_sub, Finset.sum_sub_distrib]
    have mul_mem : Y c * G r ∈ g.v.ball 𝔽̄_[𝒯.p] (α * τ + k * s) := by
      rw [mul_sum_eq]
      exact sub_mem (Submodule.sum_smul_mem _ _ fun j _ ↦ minor_mem j)
        (by simpa using! Valuation.mul_mem_ball (integral g hg) (minor_mem none))
    -- The `q`-th power of this bound is the claim.
    rw [ghostComponent_eq_pow, ← mul_pow, mul_comm (_ + _)]
    exact mod_cast Valuation.pow_mem_ball mul_mem q
  -- So `R` is orthogonal to the rows of the matrix `π z` of constants.
  have G_mem (r) : G r ∈ valuesWeightLE n 𝒯.x 1 := Submodule.sum_smul_mem _ _ fun j _ ↦
    (isIsobaricBelow_valuesWeightLE _ _ _).coeff_zero_mem hn
  have pow_mem (r) : G r ^ q ∈ valuesDegreeLE n k 𝒯.x := valuesDegreeLE_mono hk <| by
    simpa [valuesDegreeLE] using SetLike.pow_mem_graded q (G_mem r)
  have zero (r) : 𝒯.π (G r) ^ q = 0 :=
    map_pow 𝒯.π .. ▸ (𝒯.cleared none b _ (pow_mem r) (clears r)).2 b.lt_succ_self
  have orthogonal : 𝒯.π.mapMatrix z *ᵥ R = 0 := funext fun r ↦ by
    simpa [G, Matrix.mulVec, dotProduct, mul_comm] using eq_zero_of_pow_eq_zero (zero r)
  -- But `det w` is inverted in the atlas, so `π z` is invertible and `h = 0`.
  have unit : IsUnit w := w.isUnit_iff_isUnit_det.2 <|
    .of_mul_eq_one _ (by simpa only [eval₂_det_X] using! 𝒯.isPoint none)
  have invertible : IsUnit (𝒯.π.mapMatrix z) := (unit.map _).map _
  have coeff_eq : R = 0 := invertible.smul_eq_zero.1 orthogonal
  exact h_ne_zero (expand.trans (by simp [coeff_eq]))

omit hM in
/-- The new family adds at most `(|M| + 2) ^ 3` to the width (`Atlas.width`, a count of variables).
The cube arises from `|M| + 1` charts with about `|M| ^ 2` coordinates each. -/
theorem width_hyperplaneAtlas_le [Fintype ι] [Fintype δ] :
    (hyperplaneAtlas 𝒜 i M τ).width ≤ 𝒜.width + (M.card + 2) ^ 3 := by
  -- The new atlas has `m ^ 2 + 1` more variables and one more family, of `m + 1` charts.
  set m := M.card
  calc _ = 𝒜.width + (m ^ 2 + 2 + (m + 1) * (m * (m + 1) + 2)) := by
        simp [Atlas.width, m]
        ring
    _ ≤ _ := by lia

/-- Let the polynomials of `𝒜` have degree and log norm at most `e ≥ (|M| + D + 2) ^ 2`, where `M`
lists the monomials `≠ 1` of degree at most `D`. Then so do those of the hyperplane atlas. -/
theorem sizeLE_hyperplaneAtlas {C} (size : 𝒜.SizeLE e C) (he : (M.card + D + 2) ^ 2 ≤ e) :
    (hyperplaneAtlas 𝒜 i M τ).SizeLE e C := by
  -- The monomials have size `D`, the minors size `D + 2`, and the determinant size about `|M| ^ 2`.
  let ρ := (hyperplaneAtlas 𝒜 i M τ).chartFamily none
  have monomial_mem (c) : ρ.multiplier c ∈ smallPolysOver D C _ :=
    rename_mem_smallPolysOver (zero_add D ▸
      monomial_mem_smallPolysOver_add one_mem_smallPolyValues (degree_elim_le hM c)) _
  have entry_mem (c : Option M) (l : M → (ι ⊕ M × M) ⊕ Option δ) :
      c.elim 0 (X <| l ·) ∈ smallPolysOver 1 C _ :=
    c.rec zero_mem_smallPolyValues fun _ ↦ X_mem_smallPolysOver _
  have minor_size_lt : D + 1 < e := by lia
  have minor_mem (c j) : ρ.coord c j ∈ smallPolysOver e C _ :=
    sub_mem_smallPolyValues_of_lt (mul_mem_smallPolyValues_add (monomial_mem _) (entry_mem ..))
      (mul_mem_smallPolyValues_add (monomial_mem _) (entry_mem ..)) (by omega)
  have det_size_le : card M * (1 + card M) ≤ e := by
    rw [card_coe]
    lia
  exact
    { den
        | some j => rename_mem_smallPolysOver (size.den j) _
        | none => det_mem_smallPolyValues_of_le (fun _ _ ↦ X_mem_smallPolysOver _) det_size_le
      coord
        | some j, c, l => rename_mem_smallPolysOver (size.coord j c l) _
        | none, c, l => minor_mem c l
      mult
        | some j, c => rename_mem_smallPolysOver (size.mult j c) _
        | none, c => smallPolysOver_mono (by omega) subset_rfl (monomial_mem c) }

/-! ### Large multipliers -/

variable [Fintype σ] {𝒜 : Atlas (𝓞 F) ι δ} {x : ι ⊕ δ → F}

/-- Let `𝒜` have large multipliers at `x`, with the height bound `H` and the surplus `g ≤ H`
(`HasLargeMultipliers`). Let `M` list the nonconstant monomials of degree at most `D` in the chosen
coordinates `t` of `x` (`hM`), and let `t` lie on no hypersurface of degree `≤ D` with coefficients
of height `≤ 2 g`. Let `g ≥ (|M| + 2) ^ 2 * logDegreeRootDiscr F`, the constant of Minkowski's
theorem over `F`; `exists_basis_abs_minor_le` asks for this and for `2 g`. Let `|σ| D < e`, so that
`e H` bounds the height of the monomials. Then for some `τ` the hyperplane atlas has large
multipliers at some point `y`, with the height bound `e H` and the same surplus `g`. -/
theorem exists_hasLargeMultipliers_hyperplaneAtlas (large : 𝒜.HasLargeMultipliers (.top F) H g x)
    (no_relation : ¬ HasBoundedHeightRelation D (2 * g) (x ∘ .inl ∘ i))
    (le_g : (M.card + 2) ^ 2 * logDegreeRootDiscr F ≤ g) (g_le : g ≤ H) (he : card σ * D < e) :
    ∃ τ y, (hyperplaneAtlas 𝒜 i M τ).HasLargeMultipliers (.top F) (e * H) g y := by
  -- Take `τ = h(Y) - g` for the tuple `Y` of the monomials, and for `y` the point `x` with an
  -- invertible matrix `z`. All `Y c z j - Y j z c` are integral (at most `exp τ` at infinity), and
  -- each place `v` chooses an index `c` so that `log |Y c|_v` has the average `τ + g`.
  set t := x ∘ .inl ∘ i
  let Y (c : Option M) : F := eval t (monomial (c.elim 0 (↑)) 1)
  have one : Y none = 1 := map_one (eval t)
  -- A small linear relation among the `Y c` would be a hypersurface through `t`.
  have independent : ¬ ∃ c ≠ 0, absLogHeight c ≤ 2 * g ∧ c ⬝ᵥ Y = 0 :=
    fun ⟨c, ne, le, relation⟩ ↦ no_relation <| hasBoundedHeightRelation_of_dotProduct_eq_zero
      (Option.injective_iff.2 ⟨Subtype.val_injective, by simp [hM]⟩) (degree_elim_le hM) ne le
      relation
  -- So Kronecker's theorem gives a basis `z` with small minors `Y c z j - Y j z c`.
  set τ := absLogHeight Y - g
  obtain ⟨z, minor_le⟩ : ∃ z : Module.Basis M F (M → F), ∀ r (w : Place F) (c j : Option M),
      w.abs (Y c * j.elim 0 (z r) - Y j * c.elim 0 (z r)) ≤ exp (w.arch * τ) :=
    exists_basis_abs_minor_le one (by simpa using le_g) independent
  -- All heights that occur are at most `e H`.
  have g_nonneg : 0 ≤ g := le_trans (by positivity [one_le_logDegreeRootDiscr F]) le_g
  have H_nonneg := g_nonneg.trans g_le
  have Y_height_le := calc absLogHeight Y
    _ ≤ ∑ l, D * absLogHeight₁ (x (.inl (i l))) := by
        simpa [Y, eval_monomial, Finsupp.prod_fintype] using!
          absLogHeight_prod_pow_le t fun c l ↦ (Finsupp.le_degree l _).trans (degree_elim_le hM c)
    _ ≤ e * H := by
        grw [large.height_le, ← he]
        simp [mul_assoc]
  have le_mul : H ≤ e * H := le_mul_of_one_le_left H_nonneg (mod_cast he.pos)
  replace large := large.mono le_mul le_rfl
  have size_le : |τ| ≤ e * H := abs_sub_le_of_nonneg_of_le (absLogHeight_nonneg Y) Y_height_le
    g_nonneg (g_le.trans le_mul)
  -- The entries of `z` are minors, hence integers of log house at most `τ`.
  have z_height_le (r j) : absLogHeight₁ (z r j) ≤ e * H :=
    (absLogHeight₁_le_abs_of_abs_le fun w ↦ by simpa [one] using minor_le r w none j).trans size_le
  -- The point `y` consists of `x`, the basis and the inverse of its determinant.
  let y : (ι ⊕ M × M) ⊕ Option δ → F := Sum.elim (Sum.elim (x ∘ .inl) (Function.uncurry z))
    (Option.elim · (Matrix.of z).det⁻¹ (x ∘ .inr))
  have x_eq : y ∘ Sum.map .inl some = x := by ext (l | j) <;> rfl
  have det_ne_zero : (Matrix.of z).det ≠ 0 := z.linearIndependent.det_ne_zero
  have isPoint : (hyperplaneAtlas 𝒜 i M τ).IsPoint (algebraMap _ F) y
    | some j => by simpa [eval₂_rename] using! large.isPoint j
    | none => by
      rw [eval₂_det_X]
      exact mul_inv_cancel₀ det_ne_zero
  -- The minors are bounded in every chart, and the multipliers are the `Y c`, of height `τ + g`.
  let ρ := (hyperplaneAtlas 𝒜 i M τ).chartFamily none
  have value (c) : aeval y (ρ.multiplier c) = Y c := by
    simp [ρ, y, t, Y, aeval_rename, aeval_monomial, eval_monomial]
  have coord_le (c r j) (w : Place F) : w.abs (aeval y (ρ.coord c (r, j))) ≤ exp (w.arch * τ) := by
    convert minor_le r w c j
    cases c <;> cases j <;> simp [ρ, ← value, y]
  -- At each place take the chart of the largest `|Y c|`.
  obtain ⟨chart, ne_zero, mean⟩ : ∃ chart : Place F → Option M,
      (∀ w, Y (chart w) ≠ 0) ∧ absLogHeight Y = placeAverage fun w ↦ log (w.abs (Y (chart w))) :=
    exists_absLogHeight_eq_placeAverage Y ⟨none, by simp [one]⟩
  simp only [← value] at ne_zero mean
  -- The old variables and families (`some j`) inherit their bounds from `𝒜`, as `y` extends `x`;
  -- the new family `ρ` (`none`) has all weights and `γ` equal to `τ`.
  exact ⟨τ, y,
    { isPoint
      height_le
        | .inl l => large.height_le l
        | .inr (r, j) => z_height_le r j
      abs_coordWeight_le
        | some j => large.abs_coordWeight_le j
        | none => fun _ ↦ size_le
      abs_γ_le
        | some j => large.abs_γ_le j
        | none => size_le
      exists_chart
        | some j => by simpa only [aeval_rename, x_eq] using large.exists_chart j
        | none => ⟨chart, fun w (r, j) ↦ OrderWithModulus.isNear_top (coord_le _ r j w),
            ne_zero, (sub_add_cancel ..).le.trans_eq mean⟩ }⟩

omit hM [DecidableEq σ] in
/-- **A relation modulo `p` gives a true relation of low height.** In all vanishing chains of `𝒜` of
degree `k ≤ e ^ 2` at primes `p > k` let some nonconstant polynomial of degree at most `D > 0` in
the coordinates `i l` have no pole (`relation`). Let the Witt vanishing theorem apply to atlases of
size `e` and width `w` with the height bound `H = e ^ 2 g`, for which it asks the surplus
`H / e ^ 2 = g` (`range`, see `InVanishingRange`). Let `𝒜` have size `e` and width at most
`w - a`, where `a ≥ (D + 1) ^ (3 (|σ| + 2))` leaves room for the family of `hyperplaneAtlas`. Let
`𝒜` have the larger surplus `a g`, which pays for transference, at a point `x` of height at most
`e g` (`large`). Then these coordinates of `x` are a zero of a nonzero polynomial of degree `≤ D`
with coefficients of height `≤ 2 a g`. -/
theorem Atlas.hasBoundedHeightRelation [Fintype ι] [Fintype δ] {Λ : ℝ}
    (relation : ∀ 𝒯 : 𝒜.VanishingChain n (b + 1) k, k < 𝒯.p → 𝒯.HasIntegralPolynomial i D)
    (large : 𝒜.HasLargeMultipliers (.top F) (e * g) (a * g) x)
    (size : 𝒜.SizeLE e ((OrderWithModulus.top F).logHouseBall Λ)) (room : 𝒜.width + a ≤ w)
    (degree_le : k ≤ e ^ 2) (range : InVanishingRange (.top F) w (b + 1) n e Λ (e ^ 2 * g))
    (hD : 0 < D) (ha : ((D + 1) ^ (card σ + 2)) ^ 3 ≤ a) :
    HasBoundedHeightRelation D (2 * (a * g)) (x ∘ .inl ∘ i) := by
  -- Otherwise the hyperplane atlas for the monomials of degree at most `D` has large multipliers.
  classical
  by_contra no_relation
  obtain ⟨M, card_le, hM⟩ := Finsupp.exists_finset_degree_le_card_le_pow σ D
  have sum_le : card σ + M.card + D + 2 ≤ (D + 1) ^ card σ * (D + 1) ^ 2 := by
    have lt : card σ < (D + 1) ^ card σ := Nat.lt_pow_self (by omega)
    nlinarith [Nat.mul_le_mul_left ((D + 1) ^ card σ) (Nat.mul_pos hD hD)]
  have cube_le : (card σ + M.card + D + 2) ^ 3 ≤ a := by grw [sum_le, ← pow_add, ha]
  -- In the vanishing range `e` bounds `w ≥ a`, and `g` the constant of Minkowski's theorem.
  have a_le : a ≤ e := (le_of_add_le_right room).trans range.width_mem.2
  have e_pos := range.size_pos
  have surplus_eq : e ^ 2 * g / e ^ 2 = g := mul_div_cancel_left₀ g (by positivity)
  have field_le : logDegreeRootDiscr F ≤ g / 2 := by
    simpa [surplus_eq] using range.logDegreeRootDiscr_le
  have g_nonneg : 0 ≤ g := by linarith [one_le_logDegreeRootDiscr F]
  -- The cube bounds all that the two lemmas on the hyperplane atlas ask of `a` and `e`.
  have square_le : (M.card + 2 : ℝ) ^ 2 ≤ a := mod_cast by lia
  have le_surplus : (M.card + 2) ^ 2 * logDegreeRootDiscr F ≤ a * g := by
    grw [field_le, half_le_self g_nonneg, square_le]
  have added_le : (M.card + 2) ^ 3 ≤ a := by lia
  have added_size_le : (M.card + D + 2) ^ 2 ≤ e := by lia
  have degree_lt : card σ * D < e := by lia
  obtain ⟨τ, y, gains⟩ : ∃ τ y,
      (hyperplaneAtlas 𝒜 i M τ).HasLargeMultipliers (.top F) (e * (e * g)) (a * g) y :=
    exists_hasLargeMultipliers_hyperplaneAtlas hM large no_relation le_surplus (by grw [a_le])
      degree_lt
  -- So it has a chain, which is also a chain of `𝒜`, with the same valuations and coordinates.
  have surplus_le : e ^ 2 * g / e ^ 2 ≤ a * g :=
    surplus_eq.trans_le (le_mul_of_one_le_left g_nonneg (mod_cast by lia))
  have width_le : (hyperplaneAtlas 𝒜 i M τ).width ≤ w := by
    grw [width_hyperplaneAtlas_le, added_le, room]
  obtain ⟨𝒯, hp⟩ : ∃ 𝒯 : (hyperplaneAtlas 𝒜 i M τ).VanishingChain n (b + 1) (e ^ 2), k < 𝒯.p :=
    exists_vanishingChain range width_le (sizeLE_hyperplaneAtlas hM size added_size_le)
      (gains.mono (le_of_eq (by ring)) surplus_le) k
  -- On it a polynomial in the coordinates has no pole, which the new family rules out.
  obtain ⟨P, ne_zero, coeff_zero, P_degree, integral⟩ := relation (𝒯.restrict degree_le) hp
  exact not_hasIntegralPolynomial_hyperplaneAtlas hM range.depth_pos (by positivity) 𝒯
    ⟨P, ne_zero, coeff_zero, P_degree, Set.forall_mem_image.1 integral⟩

end WittVanishing

