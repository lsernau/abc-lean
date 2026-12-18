import Lib.Elimination.Derivation.Tangent
import Lib.Elimination.Root.Derivative
import New.Vojta.TangentLifting.OneVariable
import New.Vojta.TangentLifting.ScalingFactors

/-!
# The tangent lifting theorem

The tangent lifting theorem (L, in step 9 of the overview), the main result of the folder, carries
short tangent vectors over to algebraic functions. Let `x` be a point over a number field `F`, and
let `y = x ∘ e` be some of its coordinates; typically the others are roots of polynomials over `y`.
At a place `w` with uniformiser `π`, a number `s` with the velocity `s′` is *slow* for the pole `c`
and the bound `r ≥ |π c|` if `|s′ / s - c ord(s)| ≤ r`, and for `s = 0` if `s′ = 0` (`IsSlow`). The
space `relationTangentSpace a x` holds the vectors tangent to the integer relations of `x` of *size*
`a` (degree `≤ a`, `ℓ¹`-norm `≤ 2 ^ a`). Bounds for `y` alone do not pass to `x`: for
`t ^ 2 = y₁ + y₂` one has `t′ / t = s′ / (2 s)` with `s = y₁ + y₂`. So ask them also of the values
of some polynomials in `y`, such as `s`.

By `exists_liftsTangentVectors` a set `S` of few polynomials of bounded size `b` suffices: a vector
at `y` along which the members of `S` are slow extends to a tangent vector at `x` along which all
coordinates are slow. The bound grows by at most `exp (m w)`, with `m` of mean at most a small
fraction of the height plus `2 ^ b`. If `y` is all of `x`, take the variables and few relations.
Then eliminate one variable at a time, by `OneVariable` with the polynomials of `ScalingFactors`; so
`b` grows fast with the number of further coordinates. If the relations determine the lift, it is
one vector over `F`, bounded at all places. Else lifts at two places differ by a vector that
vanishes on `y`, and the users work modulo these: `Foliation.AlgebraicLeaves`,
`ShortBasis.MovingCoefficients` and `GeneralType.BigPairs.LogTensorBound`.
-/

open NumberField Real TrivSqZeroExt DualNumber Size Set Polynomial

namespace Vojta

open TangentLift

variable {F γ ι : Type} [Field F] [NumberField F] [Fintype γ] [Fintype ι] {σ : GrowthScale}
  {s a b : ℕ} {δ : ℝ} {m : Place F → ℝ} {x : ι → F}

variable (a b m x) in
/-- The set `S` of polynomials in the coordinates `y = x ∘ e` controls lifts of tangent vectors from
`y` to `x`: bounds for the logarithmic derivatives of its members along a vector at `y` pass to the
coordinates of `x` along some extension of the vector, and grow by `exp (m w)` at the place `w`. So
`S` acts as an eliminant to first order. Example: let `x = (y₁, y₂, t)` with `t ^ 2 = y₁ + y₂ ≠ 0`,
and let all relations of size `a` be multiples of this one. Take `S = {y₁, y₂, y₁ + y₂}` and
`m w = log⁺ |1 / 2|_w`. -/
structure LiftsTangentVectors (e : γ → ι) (S : Finset (MvPolynomial γ ℤ)) : Prop where
  /-- The set `S` has at most `b` members. -/
  card_le : S.card ≤ b
  /-- They have degree at most `b` and `ℓ¹`-norm at most `2 ^ b`. -/
  small : ∀ P ∈ S, PolySizeLE b P
  /-- Let the values of the members at `y + ε u` be slow at `w`, with the pole `c` and the bound
  `r`. Then `u` extends to a vector `v` tangent to the relations of `x` of size `a`, such that the
  coordinates of `x + ε v` are slow with the same pole. -/
  lifts {w c r} {u : γ → F}
    (slow : ∀ P ∈ S, IsSlow w c r {P.aeval fun j ↦ inl (x (e j)) + inr (u j)}) :
    ∃ v ∈ relationTangentSpace a x, v ∘ e = u ∧
      ∀ l, IsSlow w c (exp (m w) * r) {inl (x l) + inr (v l)}

open LogTangent in
/-- Lifts in terms of the norm modulo simple poles (`logTangentNorm`). Let `u` be tangent to the
relations of `y = x ∘ e` of size `b`, and let the logarithmic derivatives along `u` of the values of
`S` have norm at most `r` at a place `w` with `m w ≥ 0`. Then `u` extends to a tangent vector at `x`
of norm at most `exp (m w) r`. -/
theorem LiftsTangentVectors.exists_logTangentNorm_le_mul {e : γ → ι} {S}
    (h : LiftsTangentVectors a b m x e S) {u} (hu : u ∈ relationTangentSpace b (x ∘ e)) {w r}
    (hm : 0 ≤ m w) (le : logTangentNorm (fun P : S ↦ P.1.aeval (x ∘ e)) w
      (fun P ↦ P.1.derivAlong (x ∘ e) u / P.1.aeval (x ∘ e)) ≤ r) :
    ∃ v ∈ relationTangentSpace a x, v ∘ e = u ∧ logTangentNorm x w (v / x) ≤ exp (m w) * r := by
  -- The values of `S` follow one pole `c`, and `u` keeps their zeros. So they are slow.
  obtain ⟨c, pole, near⟩ := logTangentNorm_le_iff.1 le
  have slow (P) (hP : P ∈ S) : IsSlow w c r {P.aeval fun j ↦ inl ((x ∘ e) j) + inr (u j)} := by
    rw [P.aeval_inl_add_inr, isSlow_singleton_iff pole]
    exact ⟨mem_relationTangentSpace.1 hu P (h.small P hP), near ⟨P, hP⟩⟩
  obtain ⟨v, tangent, above, lifted⟩ := h.lifts slow
  -- The lift has the same pole, with the error `exp (m w) r`.
  have nonneg : 0 ≤ r := (apply_nonneg ..).trans le
  have simple : w.abs c ≤ exp w.valueGroupStep * (exp (m w) * r) := by
    grw [pole, ← one_le_exp hm, one_mul]
  exact ⟨v, tangent, above, logTangentNorm_le_iff.2 ⟨c, simple, (lifted · |>.abs_div_sub_le)⟩⟩

open LogTangent in
/-- Lifts of vectors tangent to the graph of `S`, in terms of `logTangentNorm`. Let the point `p`
list `y = x ∘ e` and the values of `S`, and let `u` be tangent to its relations of a size `g > b`.
Then, for a place `w` with `m w ≥ 0`, the part of `u` on `y` extends to a tangent vector at `x`
whose norm at `w` is at most `exp (m w)` times that of `u`. -/
theorem LiftsTangentVectors.exists_logTangentNorm_le {e : γ → ι} {S}
    (h : LiftsTangentVectors a b m x e S) {p}
    (hp : p = Sum.elim (x ∘ e) fun P : S ↦ P.1.aeval (x ∘ e)) {g} (hg : b < g) {u}
    (hu : u ∈ relationTangentSpace g p) {w} (hm : 0 ≤ m w) :
    ∃ v ∈ relationTangentSpace a x, v ∘ e = u ∘ .inl ∧
      logTangentNorm x w (v / x) ≤ exp (m w) * logTangentNorm p w (u / p) := by
  -- The part of `u` on `y` is tangent, and its other entries are the derivatives of `S`.
  have base : u ∘ .inl ∈ relationTangentSpace b (p ∘ .inl) :=
    relationTangentSpace_anti hg.le le_rfl (comp_mem_relationTangentSpace hu .inl)
  have chain (P : S) : u (.inr P) = P.1.derivAlong (p ∘ .inl) (u ∘ .inl) :=
    apply_eq_derivAlong_of_lt hu (h.small P P.2) hg (hp ▸ rfl)
  have part_le : logTangentNorm (p ∘ .inr) w (fun P ↦ u (.inr P) / p (.inr P)) ≤
      logTangentNorm p w (u / p) := logTangentNorm_comp_le (ξ := u / p) .inr
  -- So the norm of `u` bounds that of the logarithmic derivatives.
  simp only [chain] at part_le
  subst hp
  exact h.exists_logTangentNorm_le_mul base hm part_le

/-- If `e` lists all of the at most `σ s` coordinates of `x`, some set of at most `b ≥ σ (s + 1)`
polynomials of size `b` controls lifts that keep the relations of size `a ≤ σ s`, without loss. Here
`σ` is a fast-growing sequence of bounds (`GrowthScale`). -/
theorem exists_liftsTangentVectors_equiv (card : Fintype.card γ ≤ σ s) (e : γ ≃ ι)
    (ha : a ≤ σ s) (hb : σ (s + 1) ≤ b) : ∃ S, LiftsTangentVectors a b 0 x e S := by
  -- Few relations `Q` cut out the tangent space. Take them and the variables.
  classical
  obtain ⟨Q, small, -, cuts⟩ :=
    exists_tangentSpace_le (R := {P | PolySizeLE a P}) (by simp [PolySizeLE]) (x ∘ e)
  let S := Finset.univ.image (Sum.elim .X Q)
  have card_le : S.card ≤ σ (s + 1) := Finset.card_image_le.trans (by small)
  have size : ∀ P ∈ S, PolySizeLE (σ (s + 1)) P :=
    Finset.forall_mem_image.2 (Sum.rec (by small) fun i _ ↦ (small i).mono (by small))
  refine ⟨S, card_le.trans hb, fun P hP ↦ (size P hP).mono hb, fun {w c r} u slow ↦ ?_⟩
  -- Slow relations stay zero, so `u` is tangent, and the variables are slow.
  simp only [MvPolynomial.aeval_inl_add_inr] at slow
  have keeps : u ∈ relationTangentSpace a (x ∘ e) := mem_relationTangentSpace.2 <|
    cuts (forall_mem_range.2 fun i ↦ (slow (Q i) (by simp [S])).eq_zero)
  have tangent : u ∘ e.symm ∈ relationTangentSpace a x := by
    simpa [Function.comp_assoc] using comp_mem_relationTangentSpace keeps e.symm
  exact ⟨u ∘ e.symm, tangent, by simp [Function.comp_assoc],
    fun l ↦ by simpa using slow (.X (e.symm l)) (by simp [S])⟩

/-- Let `N` be a natural number with `log N ≤ C`. The function that is `-log |N|_w` at a prime and
`C - log N` at infinity is effective of degree at most `C`, by the product formula. -/
theorem _root_.NumberField.isEffectiveOfDegreeLE_mul_arch_sub_log_abs {N : ℕ} {C : ℝ}
    (le : log N ≤ C) : IsEffectiveOfDegreeLE C fun w : Place F ↦ C * w.arch - log (w.abs N) where
  hasFiniteSupport := by fun_prop
  nonneg
    | .infinite v => by simpa
    | .finite v => by
      simpa using log_nonpos (apply_nonneg _ _)
        (Place.abs_finite_le_one_of_isIntegral v (isIntegral_natCast N))
  placeAverage_le := by
    rw [placeAverage_sub, placeAverage_const_mul, placeAverage_arch, placeAverage_log_abs]
    simp

/-- **Elimination of one variable.** Let at most `σ s` polynomials `Φ` of size `σ s` control lifts
from the coordinates `e`, indexed by `Option γ` with `#γ ≤ σ s`. Then for each `b ≥ σ (s + 32)` some
polynomials `S` of number and size at most `b` control lifts from these coordinates without
`e none`. Errors grow by a further factor `exp (m' w)`, where `m' ≥ 0` has finite support and mean
at most `δ (h(x) + 1) + 2 ^ σ (s + 32)` over the places (`IsEffectiveOfDegreeLE`). Here
`δ ≥ 1 / σ (s + 3)`, or `δ = 0` on a very fast scale `σ` (`IsAdmissibleHeightFraction`). -/
theorem LiftsTangentVectors.exists_comp_some {e : Option γ → ι} {Φ}
    (h : LiftsTangentVectors a (σ s) m x e Φ) (card : Fintype.card γ ≤ σ s)
    (hδ : σ.IsAdmissibleHeightFraction (s + 3) δ) (hb : σ (s + 32) ≤ b) :
    ∃ S m', IsEffectiveOfDegreeLE (δ * (affineAbsLogHeight x + 1) + 2 ^ σ (s + 32)) m' ∧
      LiftsTangentVectors a b (m + m') x (e ∘ some) S := by
  -- Read `Φ` as polynomials in one variable and add `X`. List their derivatives `P l` twice, as
  -- `exists_forall_isSlow` compares any two of them, also one with itself.
  let G (o : Option Φ) := o.elim X (MvPolynomial.optionEquivLeft ℤ γ ·)
  have G_mem : ∀ o, G o ∈ smallUnivariatePolys (σ s) (range .X)
    | none => mem_smallPolyValues_of_mem (.inl rfl)
    | some P => map_mem_smallPolyValues _ (forall_mem_range.2 (by simp [Option.forall]))
        (mem_smallPolyValues_range_X.2 (h.small P P.2))
  let L := (Fin 2 × Option Φ) × Fin (σ s)
  let P (l : L) := derivative^[l.2] (G l.1.2)
  have P_mem (l) : P l ∈ smallUnivariatePolys (σ (s + 3)) (range .X) :=
    mem_smallPolyValues_of_le (iterate_derivative_mem_smallPolyValues_add_two (G_mem _) _)
      (by omega)
  have card_P : Fintype.card L ≤ σ (s + 3) := by simpa [L] using by small [h.card_le]
  -- Let `S` make their evaluation slow; this costs `28` levels above `s + 3`, and the loss `β`.
  let b₀ := σ (s + 3 + 28)
  have b₀_le : b₀ ≤ b := le_trans (by small) hb
  obtain ⟨S, card_S : S.card ≤ b₀, size_S : ∀ Q ∈ S, PolySizeLE b₀ Q, β,
      cost : IsEffectiveOfDegreeLE (δ * (affineAbsLogHeight x + 1) + 2 ^ b₀) β, slow⟩ :=
    exists_hasSlowEvaluation card_P x e (card_V := by small) P_mem hδ
  -- Taylor's relation loses `ν`: a count of terms at infinity, and division by `N = (σ s)!`. One
  -- more level absorbs it.
  let N := (σ s).factorial
  let ν (w : Place F) := 2 ^ b₀ * w.arch - log (w.abs N)
  have exp_ν (w) : exp (ν w) = exp (2 ^ b₀ * w.arch) / w.abs N := by
    rw [exp_sub, exp_log (w.abs.pos (mod_cast (σ s).factorial_ne_zero))]
  have ν_cost : IsEffectiveOfDegreeLE (2 ^ b₀) ν :=
    isEffectiveOfDegreeLE_mul_arch_sub_log_abs ((log_factorial_le_sq _).trans (mod_cast by small))
  have constant_le : (2 ^ b₀ + 2 ^ b₀ : ℝ) ≤ 2 ^ σ (s + 32) := mod_cast by small
  let m' (w : Place F) := ν w + β w
  have loss : IsEffectiveOfDegreeLE (δ * (affineAbsLogHeight x + 1) + 2 ^ σ (s + 32)) m' :=
    (ν_cost.add cost).mono (by linarith)
  refine ⟨S, m', loss,
    { card_le := card_S.trans b₀_le
      small Q hQ := (size_S Q hQ).mono b₀_le
      lifts {w c r} u base := ?_ }⟩
  -- Let the values of `S` at the point `y` be slow with the bound `r`. Then `z none` has a velocity
  -- `v` with which the values of `G` are slow with the bound `ρ`.
  let z := x ∘ e
  let y (j) : F[ε] := inl (z (some j)) + inr (u j)
  let φ := (MvPolynomial.aeval (R := ℤ) y).toRingHom
  have position (Q) : (φ Q).fst = Q.aeval (z ∘ some) := by
    simp [show φ Q = _ from Q.aeval_inl_add_inr (z ∘ some) u]
  let ρ := exp (2 ^ b₀ * w.arch) / w.abs N * (exp (β w) * r)
  have evaluation : HasSlowEvaluation w c (exp (β w) * r) (z none) (map φ ∘ P) :=
    slow w c r φ position base
  have degree (o) : ((G o).map φ).natDegree ≤ σ s :=
    natDegree_map_le.trans (natDegree_le_of_mem_smallPolyValues (G_mem o))
  obtain ⟨v, rate⟩ : ∃ v, ∀ o, IsSlow w c ρ {((G o).map φ).eval (inl (z none) + inr v)} :=
    exists_forall_isSlow ⟨none, map_X φ⟩ degree (by small)
      (by simpa [P, Function.comp_def] using evaluation)
  -- So the members of `Φ` are slow along `(v, u)`, which therefore lifts.
  have follows (Q) (hQ : Q ∈ Φ) : IsSlow w c ρ {Q.aeval fun o ↦ inl (z o) + inr (o.elim v u)} := by
    have point : (fun o ↦ inl (z o) + inr (o.elim v u)) = (·.elim (inl (z none) + inr v) y) :=
      funext (Option.rec rfl fun _ ↦ rfl)
    rw [point, Q.aeval_optionElim]
    exact rate (some ⟨Q, hQ⟩)
  obtain ⟨t, tangent, above : t ∘ e = (·.elim v u),
      lifted : ∀ l, IsSlow w c (exp (m w) * ρ) {inl (x l) + inr (t l)}⟩ := h.lifts follows
  exact ⟨t, tangent, congr($above ∘ some),
    by simpa [ρ, m', exp_add, exp_ν, mul_assoc] using lifted⟩

variable (x) in
/-- **Tangent lifting theorem.** Let `x` have at most `σ s` coordinates, `n` of them outside the
coordinates `y = x ∘ e`. A set `S` of at most `b` polynomials of size `b` controls lifts of tangent
vectors from `y` to `x` that keep the relations of size `a ≤ σ s` (`LiftsTangentVectors`). Errors
grow by `exp (m w)` at `w`, where `m ≥ 0` has finite support and mean at most `n δ (h + 1) + 2 ^ b`
over the places, weighted as in the product formula, with `h` the affine height of `x`. Any
`b ≥ σ (s + 33 n + 1)` serves, as a variable costs `33` terms of the growth scale `σ`. Any
`δ ≥ 1 / σ s` is allowed, so a smaller `δ > 0` needs a larger `s` and `b`; also `δ = 0` if
`σ t ≤ σ.dim (t + 1)` for all `t` (`IsAdmissibleHeightFraction`). No relation between the
coordinates is assumed. -/
theorem exists_liftsTangentVectors (e : γ ↪ ι) {n : ℕ} (hn : Fintype.card γ + n = Fintype.card ι)
    (card : Fintype.card ι ≤ σ s) (ha : a ≤ σ s) (hb : σ (s + 33 * n + 1) ≤ b)
    (hδ : σ.IsAdmissibleHeightFraction s δ) :
    ∃ S m, IsEffectiveOfDegreeLE (n * δ * (affineAbsLogHeight x + 1) + 2 ^ b) m ∧
      LiftsTangentVectors a b m x e S := by
  induction n generalizing γ b with
  | zero =>
    have bijective := (Fintype.bijective_iff_injective_and_card e).2 ⟨e.injective, hn⟩
    obtain ⟨S, lifts⟩ :=
      exists_liftsTangentVectors_equiv (x := x) (by omega) (.ofBijective e bijective) ha hb
    exact ⟨S, 0, ⟨Function.hasFiniteSupport_zero, by simp, by simp [placeAverage]⟩, lifts⟩
  | succ n ih =>
    -- Vectors lift from the coordinates `e` and one more, `i`. Eliminate it.
    obtain ⟨i, new⟩ : ∃ i, i ∉ range e :=
      not_forall.1 fun onto ↦ by grind [Fintype.card_le_of_surjective e onto]
    obtain ⟨Φ, m, cost, lifts⟩ := ih (e.optionElim i new) (by grind [Fintype.card_option]) le_rfl
    obtain ⟨S, m', cost', lifts'⟩ := lifts.exists_comp_some (b := b)
      (by small [show Fintype.card γ ≤ σ s by omega]) (hδ.mono (by omega)) (le_trans (by small) hb)
    -- The shares of the height add, and so do the constants.
    have constant_le : (2 ^ σ (s + 33 * n + 1) + 2 ^ σ (s + 33 * n + 1 + 32) : ℝ) ≤ 2 ^ b :=
      mod_cast le_trans (by small) (Nat.pow_le_pow_right two_pos hb)
    refine ⟨S, m + m', (cost.add cost').mono ?_, lifts'⟩
    push_cast
    linarith

/-- **Tangent lifting for coordinates of bounded height.** Let `x` have at most `σ s` coordinates,
each of height at most `σ s J` with `J ≥ 1`, for a growth scale `σ`. Let `a ≤ σ (s + 4)` and
`b ≥ σ (s + 4 + 33 #ι + 1)`. A set `S` of at most `b` polynomials of size `b` controls lifts of
tangent vectors from the first coordinates `x ∘ inl` to `x` that keep the relations of size `a`
(`LiftsTangentVectors`). The bounds grow by `exp (m w)` at the place `w`, where `m ≥ 0` has mean at
most `J / σ (s + 3) + 2 ^ b`. -/
theorem exists_liftsTangentVectors_of_height_le (x : γ ⊕ ι → F)
    (card : Fintype.card (γ ⊕ ι) ≤ σ s) {J : ℝ} (one_le : 1 ≤ J)
    (height_le : ∀ l, absLogHeight₁ (x l) ≤ σ s * J) (ha : a ≤ σ (s + 4))
    (hb : σ (s + 4 + 33 * Fintype.card ι + 1) ≤ b) :
    ∃ S m, IsEffectiveOfDegreeLE (J / σ (s + 3) + 2 ^ b) m ∧
      LiftsTangentVectors a b m x .inl S := by
  -- Take the fraction `δ = 1 / σ (s + 4)` of the height for each further coordinate.
  obtain ⟨S, m, cost, lifts⟩ :=
    exists_liftsTangentVectors x .inl Fintype.card_sum.symm (by small) ha hb (.inl le_rfl)
  have few : Fintype.card ι ≤ σ s := le_of_add_le_right (Fintype.card_sum.ge.trans card)
  have share := calc Fintype.card ι * (σ (s + 4) : ℝ)⁻¹ * (affineAbsLogHeight x + 1)
    _ ≤ Fintype.card ι * σ (s + 2) * (J / σ (s + 4)) := by
      grw [σ.affineAbsLogHeight_add_one_le one_le card height_le]
      exact le_of_eq (by ring)
    _ ≤ J / σ (s + 3) := σ.mul_div_le (by linarith) (by small) (by omega)
  exact ⟨S, m, cost.mono (by grw [share]), lifts⟩

end Vojta
