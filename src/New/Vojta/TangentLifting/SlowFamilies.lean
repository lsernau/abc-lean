import Lib.Elimination.Arithmetic.FewCombinations
import New.Vojta.TangentLifting.MovingSpaces

/-!
# Few numbers make a large family slow

This file bounds the derivatives of exponentially many integer polynomials by the logarithmic
derivatives of a few, at all places at once. Let `w` be a place of a number field `F`, `c ∈ F`, and
`ψ = z + ε u` a point over the dual numbers `F[ε]`. A set of dual numbers is *slow* with the bound
`r` if, whenever its multiples by `a + ε c ord(a) a` are all at most one modulo `ε`, their `ε`-parts
are at most `r` (`IsSlow`). For one number `s + ε s′` this implies `|s′ / s - c ord(s)| ≤ r`.
*Size* `g` means degree at most `g` and `ℓ¹`-norm at most `2 ^ g` (`PolySizeLE`).

A property *follows from the slowness* of few polynomials (`FollowsFromSlow`) if it holds whenever
their values are slow, for one set of polynomials that serves all `F`, `w` and `ψ`.

Main result (`exists_isSlow`): for at most `2 ^ g` polynomials `Δ p` of size `g` in few variables
`V` there are `g` polynomials, independent of `F`, `w` and `ψ`, such that if the value of each at
`ψ` is slow, then the set of values of the `Δ p` is slow, up to a constant factor at infinity. The
idea: the `ε`-parts are values of polynomials in `2 #V + 1` variables, additive in `Δ p`, and by a
theorem of Kronecker type few subset sums bound all of these at all places
(`exists_sums_forall_abs_le`). `Foliation.SecondFundamentalForm` applies this to the minors of a
matrix. `ScalingFactors` needs it for a matrix with columns scaled by monomials in a few numbers,
where it is applied in each multidegree (`exists_isSlow_scaled_maximalMinor`). The exponent `w.arch`
is `1` at infinite places and `0` at primes.
-/

open NumberField Real Set Size TrivSqZeroExt DualNumber

namespace Vojta.TangentLift

variable {V P : Type} [Fintype V] {g : ℕ}

/-! ### Properties that follow from the slowness of few polynomials -/

section Follows

/-- Let `p w c r ψ` be a property of a place `w` of a number field `F`, a pole `c`, a bound `r` and
a point `ψ` over `F[ε]`, given as evaluation of integer polynomials in the variables `V`.
It *follows from the slowness* of `n` polynomials of size `g` if one set `S` of at most `n` such
polynomials serves all fields, places and points: `p w c r ψ` holds whenever the value at `ψ` of
each member of `S` is slow at `w` with the pole `c` and the bound `r` (`IsSlow`). Example: that the
set of values of `X` and `2 X` is slow follows from the slowness of these two polynomials. -/
def FollowsFromSlow (n g : ℕ) (p : ∀ ⦃F : Type⦄ [Field F] [NumberField F],
    Place F → F → ℝ → (MvPolynomial V ℤ →+* F[ε]) → Prop) : Prop :=
  ∃ S : Finset (MvPolynomial V ℤ), S.card ≤ n ∧ (∀ Q ∈ S, PolySizeLE g Q) ∧
    ∀ ⦃F : Type⦄ [Field F] [NumberField F] w c r (ψ : _ →+* F[ε]),
      (∀ Q ∈ S, IsSlow w c r {ψ Q}) → p w c r ψ

variable {n n' g' : ℕ} {p p' : ∀ ⦃F : Type⦄ [Field F] [NumberField F],
  Place F → F → ℝ → (MvPolynomial V ℤ →+* F[ε]) → Prop}

omit [Fintype V]

/-- A weaker property follows from the same polynomials. -/
theorem FollowsFromSlow.mono (h : FollowsFromSlow n g p) (hn : n ≤ n') (hg : g ≤ g')
    (imp : ∀ ⦃F : Type⦄ [Field F] [NumberField F] w c r (ψ : _ →+* F[ε]),
      p w c r ψ → p' w c r ψ) : FollowsFromSlow n' g' p' :=
  have ⟨S, card, size, follows⟩ := h
  ⟨S, card.trans hn, fun Q hQ ↦ (size Q hQ).mono hg,
    fun _ _ _ w c r ψ slow ↦ imp w c r ψ (follows w c r ψ slow)⟩

/-- Finitely many properties follow from the union of their sets of polynomials. -/
protected theorem FollowsFromSlow.forall {p : P → _} (h : ∀ α, FollowsFromSlow n g (p α))
    (I : Finset P) :
    FollowsFromSlow (V := V) (I.card * n) g fun _ _ _ w c r ψ ↦ ∀ α ∈ I, p α w c r ψ := by
  classical
  choose S card size follows using h
  exact ⟨I.biUnion S, Finset.card_biUnion_le_card_mul _ _ _ fun α _ ↦ card α,
    by simpa using fun Q α _ ↦ size α Q,
    fun _ _ _ w c r ψ slow α hα ↦ follows α w c r ψ fun Q hQ ↦
      slow Q (Finset.mem_biUnion.2 ⟨α, hα, hQ⟩)⟩

end Follows

/-! ### Families of polynomials -/

section Families

open MvPolynomial

variable {Δ : P → MvPolynomial V ℤ}

omit [Fintype V] in
/-- **Derivatives are values of polynomials in more variables.** To each integer polynomial `Q` in
the variables `V` there belongs a polynomial `x Q` in twice as many variables and one more, with
this property. For each commutative ring `F`, each point `ψ` with coordinates in the dual numbers
`F[ε]` and each `a ∈ F[ε]` there is a point `χ` over `F` at which `x Q` has as value the `ε`-part of
`a Q(ψ)`, for all `Q`. If `Q` has size `g` (degree at most `g`, `ℓ¹`-norm at most `2 ^ g`), then
`x Q` has size `2 g + 2`. So bounds for values of polynomials apply to these derivatives. -/
theorem exists_polynomial_eq_snd_mul :
    ∃ x : MvPolynomial V ℤ → MvPolynomial (V ⊕ Option V) ℤ,
      (∀ Q ∈ smallPolyValues g (range X), x Q ∈ smallPolyValues (2 * g + 2) (range X)) ∧
      ∀ ⦃F : Type⦄ [CommRing F] (ψ : _ →+* F[ε]) a, ∃ χ : _ →+* F,
        ∀ Q, χ (x Q) = (a * ψ Q).snd := by
  -- At `z + ε u` the `ε`-part is `a′ Q(z)` plus the derivative `D` of `Q` along `a u`. The new
  -- variables stand for `a′` and the `a uᵢ`.
  let D := mkDerivation ℤ
    (Sum.elim (X ∘ .inr ∘ some) 0 : V ⊕ Option V → MvPolynomial (V ⊕ Option V) ℤ)
  refine ⟨fun Q ↦ X (.inr none) * rename .inl Q + D (rename .inl Q), fun Q size ↦ ?_,
    fun F _ ψ a ↦ ?_⟩
  · have renamed : rename .inl Q ∈ smallPolyValues g (range (X : V ⊕ Option V → _)) :=
      map_mem_smallPolyValues _ (by simp) size
    have derivative : D (rename .inl Q) ∈ smallPolyValues (g + 1 + g) (range X) :=
      derivation_mem_smallPolyValues_add D renamed .rfl
        (by simp [D, zero_mem_smallPolyValues, mem_smallPolyValues_self])
    have product : X (Sum.inr none) * rename Sum.inl Q ∈ smallPolyValues (1 + g) (range X) :=
      mul_mem_smallPolyValues_add (mem_smallPolyValues_self le_rfl (by simp)) renamed
    exact add_mem_smallPolyValues_of_lt product derivative (by omega)
  -- Let `χ` be the point `(z, a′, a u)`. There `Q` has the value `Q(z)`, and `D Q` is `a` times the
  -- `ε`-part of `Q(z + ε u)`, as both obey the product rule and agree on the variables.
  let χ := eval₂Hom (Int.castRingHom F)
    (Sum.elim (fun i ↦ (ψ (X i)).fst) (Option.elim · a.snd fun i ↦ a.fst * (ψ (X i)).snd))
  have position (Q) : χ (rename .inl Q) = (ψ Q).fst := by
    induction Q using MvPolynomial.induction_on <;> simp_all [χ]
  have velocity (Q) : χ (D (rename .inl Q)) = a.fst * (ψ Q).snd := by
    induction Q using MvPolynomial.induction_on with
    | C => simp
    | add Q Q' hQ hQ' => simp [hQ, hQ', mul_add]
    | mul_X Q i hQ =>
      have variable_eq : χ (D (X (.inl i))) = a.fst * (ψ (X i)).snd := by simp [χ, D]
      simp [hQ, variable_eq, position Q, ← position (X i)]
      ring
  have new : χ (X (.inr none)) = a.snd := by simp [χ]
  exact ⟨χ, fun Q ↦ by simp [position, velocity, new, add_comm]⟩

/-- Let the dual number `z` be slow with the bound `r` (`IsSlow`), and let `n` be a positive
integer. If `a z` has absolute value modulo `ε` at most `1` at a prime, or `n` at infinity, then the
`ε`-part of `(a + ε c ord(a) a) z` is at most `r` at a prime, or `n r` at infinity. This serves sums
of `n` terms of absolute value at most one. -/
theorem IsSlow.abs_snd_le_pow_arch_mul {F : Type} [Field F] [NumberField F] {w : Place F} {c a : F}
    {r : ℝ} {z : F[ε]} {n : ℕ} (slow : IsSlow w c r {z}) (pos : 0 < n)
    (bounded : w.abs (a * z.fst) ≤ n ^ w.arch) :
    w.abs (withLogDeriv w c a * z).snd ≤ n ^ w.arch * r := by
  cases w with
  | finite v => simpa using slow a (by simpa using bounded) z rfl
  | infinite v =>
    -- The scaling factors do not move, as orders are zero. Scale by `a / n`.
    have scaled := slow (a / n) (by simpa [div_mul_eq_mul_div, div_le_one, pos] using bounded) z rfl
    simpa [Place.ord, div_mul_eq_mul_div, div_le_iff₀', pos] using scaled

/-- **Few polynomials control the derivatives of many.** A set of dual numbers is *slow* with the
pole `c` and the bound `r` if, whenever its multiples by `a + ε c ord(a) a` are all at most one
modulo `ε`, their `ε`-parts are at most `r` (`IsSlow`). Let at most `2 ^ g` polynomials `Δ p` in the
variables `V` have degree at most `g` and `ℓ¹`-norm at most `2 ^ g` (size `g`). Then `g` polynomials
of size
`2 g` (in the proof, sums of some `Δ p`) serve all places of all number fields `F` and all points
`ψ` over `F[ε]` (`FollowsFromSlow`): if the value of each is slow with the bound `r`, then so is
the set of values of the `Δ p`, with the loss of the factor `exp (2 ^ (3 g))` at infinity. The
variables are few, `200 (#V + 1) ^ 2 ≤ g`, so that `g` sums suffice in
`exists_sums_forall_abs_le`. -/
theorem exists_isSlow [Fintype P] (size : ∀ p, Δ p ∈ smallPolyValues g (range X))
    (few : 200 * (Fintype.card V + 1) ^ 2 ≤ g) (card : Fintype.card P ≤ 2 ^ g) :
    FollowsFromSlow g (2 * g) fun _ _ _ w c r ψ ↦
      IsSlow w c (exp (2 ^ (3 * g) * w.arch) * r) (range (ψ ∘ Δ)) := by
  -- The `ε`-part of a multiple of `Q` is a value of the polynomial `x Q` in more variables. The
  -- sums of the `x (Δ p)` over `g` sets `I i` bound all of them, up to `L` at infinity. Let `Q i`
  -- be the sum of the `Δ p` over the same set.
  classical
  obtain ⟨x, x_mem, velocities⟩ := exists_polynomial_eq_snd_mul (V := V) (g := g)
  -- They are values at `2 #V + 1` variables, few enough for the theorem on subset sums.
  have few_variables : 50 * ((range (X : V ⊕ Option V → MvPolynomial _ ℤ)).ncard + 1) ^ 2 ≤ g := by
    grw [ncard_range_le_card, Fintype.card_sum, Fintype.card_option]
    linarith
  let L : ℝ := 2 ^ ((g + 3) * Fintype.card P)
  obtain ⟨I, -, bound : ∀ ⦃F : Type⦄ [Field F] (v : AbsoluteValue F ℝ) (χ : _ →+* F) {ρ},
      (∀ i, v (χ (∑ q ∈ I i, x (Δ q))) ≤ ρ) →
        ∀ p ∈ Finset.univ, v (χ (x (Δ p))) ≤ L ^ v.arch * ρ⟩ :=
    exists_sums_forall_abs_le (finite_range _) few_variables (by lia)
      (fun p ↦ x_mem _ (size p)) .univ (card.trans (Nat.pow_le_pow_right two_pos (by omega)))
  let Q (i) := ∑ q ∈ I i, Δ q
  have Q_size (i) : PolySizeLE (g + g) (Q i) := mem_smallPolyValues_range_X.1 <|
    sum_mem_smallPolyValues_add ((I i).card_le_univ.trans card) fun q _ ↦ size q
  refine ⟨Finset.univ.image Q, Finset.card_image_le.trans (by simp), by simpa [two_mul], ?_⟩
  -- Let `a` bring the `Δ p` to absolute value at most one. Then it brings the `Q i` to at most
  -- one at a prime and `N = 2 ^ g` at infinity.
  rintro F _ _ w c r ψ slow a bounded _ ⟨p, rfl⟩
  set N := 2 ^ g
  have position (i) : w.abs (a * (ψ (Q i)).fst) ≤ N ^ w.arch :=
    calc _ = w.abs (∑ q ∈ I i, a * (ψ (Δ q)).fst) := by simp [Q, fst_sum, Finset.mul_sum]
      _ ≤ (I i).card ^ w.arch * 1 :=
          w.abs.sum_le_card_pow_arch_mul zero_le_one fun q _ ↦ bounded _ ⟨q, rfl⟩
      _ ≤ _ := by grw [(I i).card_le_univ, card, mul_one]
  -- So the velocities of the scaled `Q i` are small, and they bound that of `Δ p`. All are values
  -- of the `x Q` at one point `χ`.
  set a' := withLogDeriv w c a
  obtain ⟨χ, velocity : ∀ Q, χ (x Q) = (a' * ψ Q).snd⟩ := velocities ψ a'
  have rate (i) : w.abs (χ (∑ q ∈ I i, x (Δ q))) ≤ N ^ w.arch * r :=
    calc _ = w.abs (a' * ψ (Q i)).snd := by simp [Q, velocity, Finset.mul_sum, snd_sum]
      _ ≤ _ := (slow _ (by simp)).abs_snd_le_pow_arch_mul g.two_pow_pos (position i)
  have le : w.abs (χ (x (Δ p))) ≤ L ^ w.arch * (N ^ w.arch * r) := bound w.abs χ rate p (by simp)
  -- The factor lost at infinity is `2 ^ e`, and `e ≤ N ^ 3` as `g < N`.
  set e := (g + 3) * Fintype.card P + g with he
  have lt : g < N := g.lt_two_pow_self
  have e_le := calc e
    _ ≤ (g + 4) * N := by nlinarith
    _ ≤ N ^ 3 := by grw [show g + 4 ≤ N ^ 2 by nlinarith [show 2 ≤ g by lia], ← pow_succ]
  have hr : 0 ≤ r := (slow (Q ⟨0, by lia⟩) (by simp)).nonneg rfl
  calc w.abs (a' * ψ (Δ p)).snd
    _ ≤ (2 ^ e) ^ w.arch * r := by simpa [velocity, e, L, N, pow_add, mul_pow, mul_assoc] using le
    _ ≤ exp (N ^ 3 : ℕ) ^ w.arch * r := by grw [exp_one_gt_two, exp_one_pow, e_le]
    _ = _ := by simp [N, ← exp_nat_mul, ← pow_mul, mul_comm]

end Families

/-! ### Matrices with scaled columns -/

/-- **Few polynomials make the minors slow, however the columns are scaled.** Let a matrix `A` with
`n` rows have entries of size `g` (degree at most `g`, `ℓ¹`-norm at most `2 ^ g`) in the variables
`V`, and give each column `j ∈ J` an exponent vector `W j : ω → ℕ` with entries at most `E`. Let `b`
bound `200 (#V + 1) ^ 2`, the a priori size `n (g + n)` of the maximal minors and the binary
logarithm of the number `#J ^ n` of choices of columns. Then `(n E + 1) ^ #ω b` polynomials of size
`2 b` have this property at all places of all number fields (`FollowsFromSlow`). Let the value of
each at a point `ψ` be slow with the pole `c` and the bound `r` (`IsSlow`), and scale the column
`j` by `a + ε c ord(a) a` for `a = ∏ o, t o ^ W j o`, with any numbers `t o`. Then the set of the
maximal minors is slow with the bound `r`, times `exp (2 ^ (3 b))` at infinity. The point is that
the polynomials do not depend on `t`. -/
theorem exists_isSlow_scaled_maximalMinor {J ω : Type} [Fintype J] [Fintype ω] {n E b : ℕ}
    {A : Matrix (Fin n) J (MvPolynomial V ℤ)} (size : ∀ i j, A i j ∈ smallPolyValues g (range .X))
    {W : J → ω → ℕ} (W_le : ∀ j o, W j o ≤ E) (few : 200 * (Fintype.card V + 1) ^ 2 ≤ b)
    (hb : n * (g + n) ≤ b) (card : Fintype.card J ^ n ≤ 2 ^ b) :
    FollowsFromSlow ((n * E + 1) ^ Fintype.card ω * b) (2 * b) fun F _ _ w c r ψ ↦ ∀ t : ω → F,
      IsSlow w c (exp (2 ^ (3 * b) * w.arch) * r) (range (Matrix.of fun i j ↦
        withLogDeriv w c (∏ o, t o ^ W j o) * ψ (A i j)).maximalMinor) := by
  -- Class the minors by their multidegree, the sum of the exponent vectors of their columns. Few
  -- sums make the minors of one multidegree `α` slow. Take them for all `α ≤ n E`.
  classical
  let degree (p : Fin n → J) := ∑ l, W (p l)
  have degree_le (p) : degree p ≤ fun _ ↦ n * E := fun o ↦ by
    simpa [degree] using Finset.sum_le_card_nsmul .univ _ _ fun l _ ↦ W_le (p l) o
  have minor_mem (p) : A.maximalMinor p ∈ smallPolyValues b (range .X) :=
    det_mem_smallPolyValues_of_le (fun i l ↦ size i (p l)) (by simpa)
  have classes (α) : FollowsFromSlow b (2 * b) fun _ _ _ w c r ψ ↦
      IsSlow w c (exp (2 ^ (3 * b) * w.arch) * r)
        (range (ψ ∘ fun p : {p // degree p = α} ↦ A.maximalMinor p)) :=
    exists_isSlow (minor_mem ·) few ((Fintype.card_subtype_le _).trans (by simpa))
  refine (FollowsFromSlow.forall classes (.Iic fun _ ↦ n * E)).mono (by simp [Pi.card_Iic]) le_rfl
    fun F _ _ w c r ψ slow t ↦ ?_
  -- A minor is scaled by the monomial `ρ` of its multidegree.
  set C := Matrix.of fun i j ↦ withLogDeriv w c (∏ o, t o ^ W j o) * ψ (A i j)
  let ρ (α : ω → ℕ) := ∏ o, t o ^ α o
  have weight (p) : ρ (degree p) = ∏ l, ρ (W (p l)) := by
    simp [ρ, degree, ← Finset.prod_pow_eq_pow_sum, Finset.prod_comm (t := .univ (α := ω))]
  have minor (p) : C.maximalMinor p = withLogDeriv w c (ρ (degree p)) * ψ (A.maximalMinor p) := by
    rw [weight, map_prod, Matrix.maximalMinor, Matrix.maximalMinor, ψ.map_det, ← Matrix.det_mul_row]
    rfl
  -- If `a` bounds all scaled minors, then `a ρ(α)` bounds the minors of `A` of multidegree `α`.
  rintro a bounded _ ⟨p, rfl⟩
  set α := degree p
  have class_le (q : {q // degree q = α}) :
      w.abs (a * ρ α * (ψ (A.maximalMinor q)).fst) ≤ 1 := by
    simpa [minor, q.2, mul_assoc] using bounded _ ⟨q, rfl⟩
  rw [minor, ← mul_assoc, ← map_mul]
  exact slow α (Finset.mem_Iic.2 (degree_le p)) _ (forall_mem_range.2 class_le) _ ⟨⟨p, rfl⟩, rfl⟩

end Vojta.TangentLift
