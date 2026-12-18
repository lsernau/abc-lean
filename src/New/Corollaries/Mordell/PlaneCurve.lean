import Lib.Height.House
import New.Corollaries.Mordell.Height
import New.Corollaries.Mordell.SmallModel

/-!
# Effective Mordell and Siegel theorems for plane curves

This is the main file of the folder; its theorems, at the end, are corollaries of the Witt vanishing
theorem. The glossary is in `Model`. Let `F` be a number field of degree
`d`, and `G(x, y) = 0` a geometrically irreducible curve over `F` of degree at most `δ` and genus
`g`, with coefficients of height at most `H`.

* Mordell (`absLogHeight₁_le_of_two_le_genus`): for `g ≥ 2` the coordinates of an `F`-point have
  height at most `n ^ (2 · 10⁸) (H + log |disc F| / d) + (n (1 + log d)) ^ 10 ^ 15` for `n = 15 δ`.
* Siegel (`absLogHeight₁_le_of_places_at_infinity`): if `2 g - 2 + r > 0` for the `r` places at
  infinity, `S`-integral points obey this bound with `n = 225 δ³` and
  `H + ∑_{v ∈ S} log N v / d` for `H`.

Idea: take a function `t` with `n'` distinct poles and `deg t < m (2 g - 2 + n')`: `1 / (x - e)`
with `m = 1` for Mordell, `x + y ^ (δ + 1)` with `m = 15 δ²` for Siegel. `SmallModel` gives a
hyperbolic model in `t` and `s ^ m`, and `Height` bounds the value of `t` at the point. As `t` is
not constant, its equation with a coordinate then bounds the point.
-/

open NumberField IsDedekindDomain IntermediateField Module Real Curve Size Set

noncomputable section

namespace PlaneModel

variable {F : Type} [Field F] [NumberField F] {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
  {i : F →+* k} {D δ m n : ℕ} {Λ : ℝ}

/-! ### Heights of small numbers

A polynomial has *size* `e` over a set `T` of numbers (`smallPolysOver`) if it is an integer
polynomial in the variables and `T`, of degree at most `e` and `ℓ¹`-norm at most `2 ^ e`. The roots
of such nonzero polynomials in one variable form `smallPolyRoots e T`. A function has size `e` if it
is a quotient of polynomials of size `e` in `x`, `y` (`smallFractions`), and `P ∈ fibre k t a` says
that `t` has the value `a` at the place `P`. Throughout, `k` is an algebraic closure of `ℚ` with
`i : F → k`, and `IsPlaneModel G x y` says that `G` is the irreducible equation of generators
`x`, `y` of the function field `Ω`.
-/

variable {x y t : Ω} {p : Fin 2 → F} {S : Set (HeightOneSpectrum (𝓞 F))} {T : Finset F}

/-- **The height of a root of a small polynomial.** Let `T` consist of fewer than `D` numbers of
height at most `Λ ≥ 1`, where `D ≥ 2`. Let `a` be a root of a nonzero polynomial that is an integer
polynomial in `X` and `T`, of degree at most `e = (2 D) ^ 33` and `ℓ¹`-norm at most `2 ^ e`. Then
`h(a) ≤ D ^ 68 Λ`. This `e` is the size of the equation between two functions of size `D`. -/
theorem absLogHeight₁_le_pow_mul_of_mem_smallPolyRoots (hD : 2 ≤ D) (card_lt : T.card < D)
    (one_le : 1 ≤ Λ) (height_le : ∀ c ∈ T, absLogHeight₁ c ≤ Λ) {a : F}
    (mem : a ∈ smallPolyRoots ((2 * D) ^ 33) T) : absLogHeight₁ a ≤ D ^ 68 * Λ :=
  calc absLogHeight₁ a ≤ 2 * (2 * D) ^ 33 * (T.card + 1) * Λ :=
        mod_cast absLogHeight₁_le_card_mul_of_mem_smallPolyRoots mem one_le height_le
    _ ≤ D * (D * D) ^ 33 * D * Λ := by gcongr <;> exact mod_cast by omega
    _ = D ^ 68 * Λ := by ring

variable [IsAlgClosed k]

/-- **The values of functions at a point of large height**, a crude arithmetic Bézout theorem. Let
`T` be a set of fewer than `D - 1` numbers of height at most `Λ ≥ 1`. Let `G` be an
integer polynomial in the variables and `T`, of degree at most `D` and `ℓ¹`-norm at most `2 ^ D`.
Let `P` be a place above an `F`-point `p` of `G = 0` with a coordinate of height more than
`D ^ 68 Λ`. Then each quotient `t` of two such polynomials has a value in `F` at `P`, and this has
height at most `Λ` only if `t` is constant. -/
theorem exists_mem_fibre_of_large_height {G : MvPolynomial (Fin 2) k} (model : IsPlaneModel G x y)
    (hG : G ∈ smallPolysOver D (i '' T) (Fin 2)) (card_lt : T.card + 1 < D)
    (one_le : 1 ≤ Λ) (height_le : ∀ c ∈ T, absLogHeight₁ c ≤ Λ) {P : Place k Ω}
    (above : ∀ l, P ∈ fibre k (![x, y] l) (i (p l))) {j : Fin 2}
    (large : ¬absLogHeight₁ (p j) ≤ D ^ 68 * Λ)
    (t_mem : t ∈ smallFractions D (planeGenerators (i '' T) x y)) :
    ∃ a, P ∈ fibre k t (i a) ∧ (absLogHeight₁ a ≤ Λ → t = algebraMap k Ω (i a)) := by
  -- If a small `u` has the value `a ≠ u`, then `p j` is a small root over `T` and `a`. So `a` is
  -- high.
  classical
  have constant {u a} (mem : u ∈ smallFractions D (planeGenerators (i '' T) x y))
      (value : P ∈ fibre k u (i a)) (low : absLogHeight₁ a ≤ Λ) : u = algebraMap k Ω (i a) := by
    by_contra ne
    have root : p j ∈ smallPolyRoots ((2 * D) ^ 33) (insert a T : Finset F) := by
      rw [← map_mem_smallPolyRoots_iff i.injective, Finset.coe_insert, image_insert_eq]
      exact model.mem_smallPolyRoots_of_mem_fibre hG mem (coord_mem_smallFractions (by omega) j)
        value (above j) ne
    exact large <| absLogHeight₁_le_pow_mul_of_mem_smallPolyRoots (by omega)
      ((T.card_insert_le a).trans_lt card_lt) one_le (by simpa using ⟨low, height_le⟩) root
  -- A polynomial `Q` over `F` has the value `Q(p)`.
  have value {q} (hq : q ∈ smallPolyValues D (planeGenerators (i '' T) x y)) :
      ∃ a, P ∈ fibre k q (i a) := by
    obtain ⟨_, mem, rfl⟩ := mem_smallPolyValues_iff_exists_aeval.1 hq
    obtain ⟨Q, -, rfl⟩ := (image_map_smallPolysOver i).ge mem
    exact ⟨Q.eval p, Q.map_eval i p ▸ P.aeval_mem_fibre above _⟩
  -- The denominator `q` of `t` does not have the value `0`, of height zero, as it would be
  -- constant.
  obtain ⟨_, hr, q, hq, unit, rfl⟩ := id t_mem
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (value hr) (value hq)
  have ne : b ≠ 0 := by
    rintro rfl
    have zero : q = algebraMap k Ω (i 0) :=
      constant (mem_smallFractions_of_mem_smallPolyValues hq) hb (by grind [absLogHeight₁_zero])
    exact unit.ne_zero (by simpa using zero)
  have quotient : P ∈ fibre k t (i (b⁻¹ * a)) := by
    simpa [unit.ne_zero] using mul_mem_fibre (inv_mem_fibre hb (by simpa)) ha
  exact ⟨_, quotient, constant t_mem quotient⟩

/-! ### The main theorems

The standing hypotheses: `G` is a polynomial over the number field `F`, of total degree at most `δ`
(`degree_le`), with coefficients of height at most `H` (`height_le`). Over an algebraic closure `k`
of `ℚ`, along `i : F → k`, it is the irreducible equation of generators `x`, `y` of the function
field `Ω` (`hG`), so `genus k Ω` is the genus of the curve.
-/

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] {H : ℝ} {G : MvPolynomial (Fin 2) F}
  (hG : IsPlaneModel (G.map i) x y) (degree_le : G.totalDegree ≤ δ)
  (height_le : ∀ e, absLogHeight₁ (G.coeff e) ≤ H)
include degree_le

omit [NumberField F] in
/-- A plane curve of degree at most `δ` has at most `(δ + 1)²` coefficients. -/
theorem card_coeffs_le : G.coeffs.card ≤ (δ + 1) ^ 2 := by
  classical
  exact Finset.card_image_le.trans (G.card_support_le_pow_of_totalDegree_le degree_le)

include hG height_le

/-- **The common form of the Mordell and Siegel bounds.** Let `p` be an `F`-point of a curve `G = 0`
of degree at most `δ` and genus `g`, with coefficients of height at most `H`, and let `Ω` be its
function field over the algebraic closure `k`. Suppose that:
* a nonconstant function `t` with `n` distinct poles has degree less than `m (2 g - 2 + n)`;
* `t` is a quotient of integer polynomials in `x`, `y` and the coefficients of `G`, of degree at
  most `7 δ` and `ℓ¹`-norm at most `2 ^ (7 δ)`;
* if `t` has a value `a ∈ F` at a place above `p`, the poles of `a` outside the finite set `S` of
  primes have orders divisible by `m`.
Then the coordinates of `p` have height at most `(15 δ m) ^ (2 · 10⁸)` times
`H + ∑_{v ∈ S} log N v / d + log |disc F| / d`, plus `(15 δ m (1 + log d)) ^ 10 ^ 15`, for
`d = [F : ℚ]`. -/
theorem absLogHeight₁_le_of_finrank_lt (hp : G.eval p = 0) (ht : Transcendental k t)
    (ramified : (finrank k⟮t⟯ Ω : ℤ) < m * (2 * genus k Ω - 2 + (poles k t).support.card))
    (t_mem : t ∈ smallFractions (7 * δ) (planeGenerators (i '' G.coeffs) x y)) (hS : S.Finite)
    (dvd : ∀ P, (∀ l, P ∈ fibre k (![x, y] l) (i (p l))) → ∀ a, P ∈ fibre k t (i a) →
      ∀ v ∉ S, v.ord a < 0 → (m : ℤ) ∣ v.ord a) (j : Fin 2) :
    absLogHeight₁ (p j) ≤
      (15 * δ * m : ℕ) ^ (2 * 10 ^ 8) * (H + truncatedCount S + log (rootDiscr F)) +
        ((15 * δ * m : ℕ) * (1 + log (finrank ℚ F))) ^ 10 ^ 15 := by
  -- Powers of one number `D` bound all degrees, sizes and losses. Take a small
  -- hyperbolic model `E (t, s ^ m) = 0`. The coefficients of `G` bound those of `E`, these bound
  -- the value of `t` at `p`, and this bounds `p`. The first and the last step go through roots of
  -- small polynomials and lose a factor `D ^ 68`. The middle one is the height bound on the model
  -- (`IsOrbifoldHyperbolic.affineAbsLogHeight_le`) and loses `D ^ (7 · 10⁶)`.
  obtain ⟨D, hD⟩ : ∃ D, D = (15 * δ * m) ^ 24 := exists_eq
  have degree_le' := (G.totalDegree_map_of_injective i.injective).trans_le degree_le
  have δ_pos := hG.totalDegree_pos.trans_le degree_le'
  have G_mem : G.map i ∈ smallPolysOver (7 * δ) (i '' G.coeffs) (Fin 2) :=
    smallPolysOver_mono le_rfl (G.coe_coeffs_map i)
      (mem_smallPolysOver_coeffs degree_le' (show δ * 2 + (1 + δ) ≤ 7 * δ by omega))
  obtain ⟨s, s_mem, N, N_le, E', E'_mem, hyperbolic, equation : E'.aeval ![t, s ^ m] = 0⟩ :=
    exists_isOrbifoldHyperbolic ht ramified hG degree_le' G_mem t_mem hD.ge
  obtain ⟨E, E_mem, rfl⟩ := (image_map_smallPolysOver i).ge E'_mem
  -- The coefficients of `G` are few and of height at most `Λ`.
  have sq_le : (15 * δ) ^ 2 ≤ D :=
    calc _ ≤ (15 * δ) ^ 24 := Nat.pow_le_pow_right (by omega) (by simp)
      _ ≤ D := by grw [hD, ← hyperbolic.one_le, mul_one]
  obtain ⟨eight_le, δ_le, card_lt⟩ : 8 ≤ D ∧ 7 * δ ≤ D ∧ G.coeffs.card + 1 < D := by
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith only [sq_le, δ_pos, card_coeffs_le degree_le]
  have hH : 0 ≤ H := (absLogHeight₁_nonneg _).trans (height_le 0)
  have count_nonneg := truncatedCount_nonneg (S := S)
  set Λ := H + truncatedCount S + fieldErrorOfDegree F D
  obtain ⟨one_le, H_le, field_le⟩ :
      1 ≤ Λ ∧ H ≤ Λ ∧ truncatedCount S + fieldErrorOfDegree F D ≤ Λ := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith [one_le_logDegreeRootDiscr F,
      logDegreeRootDiscr_le_fieldErrorOfDegree (F := F) eight_le]
  have coeff_le : ∀ c ∈ G.coeffs, absLogHeight₁ c ≤ Λ := by
    simp [MvPolynomial.coeffs, (height_le _).trans H_le]
  -- The bounds `Λ₁` for the coefficients of `E` and `Λ₂` for the value of `t`.
  have one_le_pow (n : ℕ) : (1 : ℝ) ≤ D ^ n := one_le_pow₀ (mod_cast by omega)
  let Λ₁ := D ^ 68 * Λ
  let Λ₂ := D ^ (7 * 10 ^ 6) * Λ₁
  have le₁ : Λ ≤ Λ₁ := le_mul_of_one_le_left (by positivity) (one_le_pow _)
  have le₂ : Λ ≤ Λ₂ := le₁.trans (le_mul_of_one_le_left (by positivity) (one_le_pow _))
  have E_le (e) : absLogHeight₁ (E.coeff e) ≤ Λ₁ := by
    have root : E.coeff e ∈ smallPolyRoots (D ^ 33 + 1) G.coeffs :=
      mem_smallPolyRoots_succ_of_mem_smallPolyValues (coeff_mem_smallPolyValues E_mem e)
    have size_le : D ^ 33 + 1 ≤ (2 * D) ^ 33 := Nat.pow_lt_pow_left (by omega) (by simp)
    exact absLogHeight₁_le_pow_mul_of_mem_smallPolyRoots (by omega) card_lt.le one_le coeff_le
      (smallPolyRoots_mono size_le le_rfl root)
  -- The stated bound is `D ^ 68 Λ₂`, written out and with the exponents rounded up.
  suffices absLogHeight₁ (p j) ≤ D ^ 68 * Λ₂ by
    have pow_le {a b : ℕ} (le : 24 * a ≤ b) : (D : ℝ) ^ a ≤ (15 * δ * m : ℕ) ^ b := by
      rw [hD, Nat.cast_pow, ← pow_mul]
      exact pow_le_pow_right₀ (Nat.one_le_cast.2 (Nat.mul_pos (by omega) hyperbolic.one_le)) le
    have one_le_log := one_le_one_add_log_finrank F
    have discr_nonneg := log_rootDiscr_nonneg F
    calc _ ≤ D ^ 68 * Λ₂ := this
      _ = D ^ (7 * 10 ^ 6 + 136) * (H + truncatedCount S + log (rootDiscr F)) +
          D ^ (7 * 10 ^ 6 + 136 + 2 ^ 45) * (1 + log (finrank ℚ F)) ^ (2 ^ 21 * 2) := by
        simp only [Λ₂, Λ₁, Λ, fieldErrorOfDegree]
        generalize 1 + log (finrank ℚ F) = L
        ring
      _ ≤ _ := by
        grw [mul_pow, pow_le (b := 2 * 10 ^ 8) (by simp), pow_le (b := 10 ^ 15) (by simp),
          show 2 ^ 21 * 2 ≤ 10 ^ 15 by simp]
  -- Suppose the bound fails, and take a place `P` above `p` (Chevalley). Then `t` and `s` have
  -- values `a` and `b` in `F` at `P`, and `h(a) ≤ Λ₂` would force `t` to be constant.
  by_contra large
  have := hG.isFunctionField
  obtain ⟨P, above⟩ : ∃ P : Place k Ω, ∀ l, P ∈ fibre k (![x, y] l) (i (p l)) :=
    hG.exists_mem_fibre (p := i ∘ p) (by simp [← MvPolynomial.eval₂_comp, hp])
  have values {u} (mem : u ∈ smallFractions D (planeGenerators (i '' G.coeffs) x y)) :
      ∃ a, P ∈ fibre k u (i a) ∧ (absLogHeight₁ a ≤ Λ₂ → u = algebraMap k Ω (i a)) :=
    exists_mem_fibre_of_large_height hG (smallPolysOver_mono δ_le le_rfl G_mem) card_lt
      (one_le.trans le₂) (fun c hc ↦ (coeff_le c hc).trans le₂) above large mem
  obtain ⟨a, ha, constant : absLogHeight₁ a ≤ Λ₂ → t = algebraMap k Ω (i a)⟩ :=
    values (smallFractions_mono δ_le le_rfl t_mem)
  obtain ⟨b, hb, -⟩ := values s_mem
  -- Evaluate the equation of the model at `P`.
  have root : E.eval ![a, b ^ m] = 0 := by
    have point : ∀ l, P ∈ fibre k (![t, s ^ m] l) ((i ∘ ![a, b ^ m]) l) :=
      Fin.forall_fin_two.2 ⟨ha, by simpa using pow_mem_fibre hb m⟩
    rw [← map_eq_zero i, E.map_eval, ← fibre.value_eq (P.aeval_mem_fibre point _), equation,
      map_zero]
  -- The poles of `b ^ m` have orders divisible by `m`; this is why the model has `s ^ m`. So the
  -- height bound applies to the point `(a, b ^ m)` of the model, and `t` is constant after all.
  algebraize [i]
  have low : affineAbsLogHeight ![a, b ^ m] ≤ Λ₂ :=
    hyperbolic.affineAbsLogHeight_le E_le root N_le hS (field_le.trans le₁)
      fun v hv ↦ Fin.forall_fin_two.2 ⟨dvd P above a ha v hv, by simp⟩
  have t_eq : t = algebraMap k Ω (i a) :=
    constant ((absLogHeight₁_le_affineAbsLogHeight ![a, b ^ m] 0).trans low)
  exact ht (t_eq ▸ isAlgebraic_algebraMap _)

/-- **Effective Mordell.** On a plane curve of genus at least two and
degree at most `δ`, with coefficients of height at most `H`, the coordinates of an `F`-point have
height at most `(15 δ) ^ (2 · 10⁸) (H + log |disc F| / d) + (15 δ (1 + log d)) ^ 10 ^ 15`,
for `d = [F : ℚ]`. -/
theorem absLogHeight₁_le_of_two_le_genus (genus : 2 ≤ genus k Ω)
    (hp : MvPolynomial.eval p G = 0) (j : Fin 2) :
    absLogHeight₁ (p j) ≤ (15 * δ) ^ (2 * 10 ^ 8) * (H + log (rootDiscr F)) +
      (15 * δ * (1 + log (finrank ℚ F))) ^ 10 ^ 15 := by
  -- Take `t = 1 / (x - e)`, for a constant `e` such that its poles are simple.
  have := hG.isFunctionField
  have degree_le' := (G.totalDegree_map_of_injective i.injective).trans_le degree_le
  have δ_pos := hG.totalDegree_pos.trans_le degree_le'
  have dx := hG.transcendental.diff_ne_zero
  obtain ⟨t, t_mem, ht, simple, -⟩ := exists_small_simplePoles hG degree_le' dx
    (coord_mem_smallFractions δ_pos 0) (Z := ∅) (by simp)
  -- So `deg t` is the number of poles, and the inequality for `m = 1` says `0 < 2 g - 2`.
  have ramified : (finrank k⟮t⟯ Ω : ℤ) < 2 * Curve.genus k Ω - 2 + (poles k t).support.card := by
    lia [finrank_eq_card_support simple]
  -- Apply the common bound with `m = 1`, which divides all orders, so no prime is excluded.
  have bound := absLogHeight₁_le_of_finrank_lt hG degree_le height_le hp (m := 1) ht
    (ramified := by simpa)
    (smallFractions_mono (by omega) subset_rfl t_mem) finite_empty
    (dvd := by simp) j
  rwa [mul_one, truncatedCount_empty, add_zero, Nat.cast_mul, Nat.cast_ofNat] at bound

/-- **Effective Siegel.** On an affine plane curve of genus `g` with `n` places at infinity and
`2 g - 2 + n > 0`, of degree at most `δ` and with coefficients of height at most `H`, the
coordinates of an `S`-integral point have height at most
`(225 δ³) ^ (2 · 10⁸) (H + ∑_{v ∈ S} log N v / d + log |disc F| / d)` plus
`(225 δ³ (1 + log d)) ^ 10 ^ 15`, where `S` is finite and `d = [F : ℚ]`. -/
theorem absLogHeight₁_le_of_places_at_infinity
    (card_infinite : {v : Place k Ω | 1 < v.1 x ∨ 1 < v.1 y}.encard = n)
    (hyperbolic : 2 < 2 * genus k Ω + n) (hS : S.Finite)
    (hp : MvPolynomial.eval p G = 0) (integral : ∀ v ∉ S, ∀ j, v.valuation F (p j) ≤ 1)
    (j : Fin 2) :
    absLogHeight₁ (p j) ≤
      (225 * δ ^ 3) ^ (2 * 10 ^ 8) * (H + truncatedCount S + log (rootDiscr F)) +
        (225 * δ ^ 3 * (1 + log (finrank ℚ F))) ^ 10 ^ 15 := by
  -- The function `t = x + y ^ (δ + 1)` has a pole at each of the `n` places at infinity, and it is
  -- integral at integral points.
  have := hG.isFunctionField
  have degree_le' := (G.totalDegree_map_of_injective i.injective).trans_le degree_le
  classical
  let Z := (poles k x).support ∪ (poles k y).support
  have mem_iff {P} : P ∈ Z ↔ 1 < P.1 x ∨ 1 < P.1 y := by
    simp [Z, poles_apply, P.one_lt_valuation_iff]
  obtain rfl : Z.card = n := by simpa [← mem_iff] using card_infinite
  have card_le : Z.card ≤ δ + δ := by
    grw [Finset.card_union_le, card_support_poles_le, card_support_poles_le,
      hG.finrank_le_totalDegree, hG.finrank_snd_le_totalDegree, degree_le']
  -- The curve is not a line: `δ ≤ 1` would give `g < δ² ≤ 1` and `n ≤ 2 δ ≤ 2`.
  have hδ : 2 ≤ δ := by
    have genus_lt : genus k Ω < δ ^ 2 := hG.genus_lt_totalDegree_sq.trans_le (by gcongr)
    nlinarith only [genus_lt, card_le, hyperbolic]
  -- The orders of `x` are at most `δ` in size, so the two terms do not cancel at infinity.
  let t := x + y ^ (δ + 1)
  have pole {P} (hP : P ∈ Z) : P.ord t < 0 := by
    have bounded : |P.ord x| < δ + 1 := by
      grw [P.abs_ord_le_finrank, hG.finrank_le_totalDegree, degree_le', ← lt_add_one]
    have distinct : P.1 x ≠ P.1 (y ^ (δ + 1)) := fun eq ↦ by
      have multiple : P.ord x = (δ + 1) * P.ord y := by simpa using P.1.ord_congr eq
      have x_unit : P.ord x = 0 := Int.eq_zero_of_abs_lt_dvd ⟨_, multiple⟩ bounded
      have y_unit : P.ord y = 0 := by nlinarith
      simp [mem_iff, P.one_lt_valuation_iff, x_unit, y_unit] at hP
    simpa [← P.one_lt_valuation_iff, t, P.1.map_add_of_distinct_val distinct, one_lt_pow_iff]
      using mem_iff.1 hP
  have le_card : Z.card ≤ (poles k t).support.card :=
    Finset.card_le_card fun P hP ↦ by simpa [poles_apply] using pole hP
  obtain ⟨P, x_pole⟩ := exists_one_lt_valuation_of_transcendental hG.transcendental
  have ht : Transcendental k t :=
    P.transcendental_of_ord_ne_zero (pole (mem_iff.2 (.inl x_pole))).ne
  -- It has size `δ + 3 ≤ 7 δ`, so degree at most `14 δ²`. Take `m = 15 δ²`.
  have small : t ∈ smallFractions (7 * δ) (planeGenerators (i '' G.coeffs) x y) :=
    smallFractions_mono (by omega) subset_rfl <| add_mem_smallFractions
      (coord_mem_smallFractions one_pos 0)
      (pow_mem_smallFractions (coord_mem_smallFractions one_pos 1) (δ + 1))
  have degree_lt := calc finrank k⟮t⟯ Ω
    _ ≤ 7 * δ * (2 * δ) := by grw [hG.finrank_le_of_mem_smallFractions small, degree_le']
    _ < 15 * δ ^ 2 := by nlinarith
  -- As `t` has `n' ≥ n` distinct poles, `2 g - 2 + n' ≥ 1`. So `deg t < m (2 g - 2 + n')`.
  have ramified := calc (finrank k⟮t⟯ Ω : ℤ)
    _ < (15 * δ ^ 2 : ℕ) * (1 : ℤ) := by simpa only [mul_one] using mod_cast degree_lt
    _ ≤ (15 * δ ^ 2 : ℕ) * (2 * genus k Ω - 2 + (poles k t).support.card) := by
      gcongr
      lia
  -- The value of `t` at the point is `p₀ + p₁ ^ (δ + 1)`, so it has no pole outside `S`.
  have no_pole {P a v} (above : ∀ l, P ∈ fibre k (![x, y] l) (i (p l)))
      (value : P ∈ fibre k t (i a)) (hv : v ∉ S) : 0 ≤ v.ord a := by
    have sum : P ∈ fibre k t (i (p 0 + p 1 ^ (δ + 1))) := by
      simpa using P.aeval_mem_fibre above (.X 0 + .X 1 ^ (δ + 1))
    obtain rfl : a = p 0 + p 1 ^ (δ + 1) := i.injective (fibre.unique value sum)
    have regular (l) : p l ∈ (v.valuation F).integer := integral v hv l
    exact v.ord_nonneg_iff.2 (add_mem (regular 0) (pow_mem (regular 1) _))
  -- So the condition on the orders of its poles is empty, and the common bound applies.
  have bound := absLogHeight₁_le_of_finrank_lt hG degree_le height_le hp ht ramified small hS
    (fun _ above _ value _ hv pole ↦ absurd (no_pole above value hv) pole.not_ge) j
  -- Its parameter is `15 δ m = 225 δ³`.
  have parameter : ((15 * δ * (15 * δ ^ 2) : ℕ) : ℝ) = 225 * δ ^ 3 := by
    push_cast
    ring
  rwa [parameter] at bound

end PlaneModel

