import Lib.Valuation.AbsoluteValue.Hyperrat
import Lib.Arithmetic.BinaryValues
import New.Corollaries.FieldCount.RigidPoints
import Lib.Elimination.Derivation.SmallRelations

/-!
# Arithmetic derivations of an ultrapower of ℚ

This folder proves that `f ∈ ℚ[x, y]` takes *few* values on `ℤ²`, that is `O(N / √(log N))` in
`[-N, N]`, unless `f(q(T)) = T` on a polynomial path `q` (`hasLandauBound_image` in `Main`). If the
values are not few, an ultrafilter turns them into one *typical* number `s = f(z)` of a field that
imitates `k(T)`. The short tangent theorem gives this field derivations like `d/ds`. They show that
`z = q(s)`, or else that Jacobians obey a bound by which changes of coordinates lower the degree of
`f` until a path is in sight. Reading order: `Derivations`, `Frames`, `Rigid` (derivations;
`RationalValues.HilbertIrreducibility` is a side result); `TermCancellation`, `JacobianBound`,
`Fibres`, `Jacobian` (the bound); `Section`, `Main` (the descent); `Packing`, `FueterPolya`
(bijections).

This file constructs derivations with prescribed bounds. The field is `Hyperrat L`: families `(aᵢ)`
of rationals of height `O(Lᵢ)` modulo an ultrafilter `U`, where `Lᵢ → ∞` (`L : U.Scale`). Slow
tangent vectors at the terms of a point are the terms of a derivation
(`exists_forall_exists_derivation`; `Frames` uses this too). Main result
(`IsTypical.exists_derivation_mul_growthRate_le`), like Minkowski's theorem on boxes: let the
coordinate `s` of a point `y` be typical with `growthRate s > 1`, and let the weights `θₗ ≥ 1` have
a product at most `growthRate s`. Then some derivation `δ` over the low numbers moves the point,
makes no new poles, and has `growthRate (δ yₗ / yₗ) ≤ 1 / θₗ`. With all the weight on `s` it is like
`d/ds` (`Fibres`, `Rigid`); `Rigid` also moves weight to another coordinate `a`, which makes `δ`
slow at `a` at the price of a larger `δ s`.

## Glossary

* *terms* (`Hyperrat.term`, `point y i`): the `aᵢ`; `a.1` is their family.
* *growth rate* (`growthRate a`): the limit of `|aᵢ| ^ (1 / Lᵢ)`, the order of magnitude of `a`. It
  is a non-archimedean valuation, like `e ^ degree`.
* *small denominator* (`smallDenominatorRing`): the denominators of the terms have height `o(L)`.
  Such numbers imitate the polynomials: their growth rate is at least one unless they are zero.
* *low* (`smallHeightField`): the terms themselves have height `o(L)`. The low numbers imitate the
  constants. An integer near `e ^ L` has a small denominator and growth rate `e`, and is not low.
* *typical* (`IsTypical`): a number with a small denominator whose terms leave every set with few
  elements.
* *slow* (`IsSlowLogTangent`): said of a tangent vector `v` at a rational point `x` that lies in a
  box `|vₗ| ≤ exp (-eₗ) |xₗ|` and for which `v / x` has at most a simple pole at each prime, in the
  direction of the orders of `x`, as `f′ / f` has.

* *rigid* has two senses. A rational point is rigid (`rigidPoints`, in this folder only here) if
  only `v = 0` is slow. A set of numbers is *rigid over `F(s)`* (`IsRigidOver`, in `Rigid` and later
  files) if the derivations over `F(s)` of small norm kill it, as if it were algebraic over `F(s)`.

Later files define *frame* (`Frames`), *norm* on a set (`Rigid`), *Jacobian bound*
(`TermCancellation`), *section* (`Section`) and *packing polynomial* (`Packing`).
-/

open MvPolynomial Filter Set NumberField IsDedekindDomain Hyperrat LogTangent FieldCount Asymptotics
open Real Size
open scoped NNReal

namespace BinaryValues

variable {ι κ ν : Type} [Fintype κ] [Fintype ν] {U : Ultrafilter ι} {L : U.Scale}
  {s : Hyperrat L} {y : κ → Hyperrat L} {c : ν → Hyperrat L}

/-! ### Typical numbers -/

/-- A number of `Hyperrat L` with a small denominator, such as the class of a family of integers, is
*typical* if almost all its terms lie outside any given set with only `O(N / √(log N))` elements in
`[-N, N]` (`Set.HasLandauBound`); in Lean, they tend to the filter `coLandau`. It stands for an
integer in general position: a typical integer is no square, no sum of two squares, and so on. The
rate is that of the sums of two squares. -/
structure IsTypical (s : Hyperrat L) : Prop where
  /-- The denominators of the terms have height `o(L)`. -/
  mem : s ∈ smallDenominatorRing L
  tendsto_coLandau : Tendsto (term s) U coLandau

/-- A typical number is transcendental over `ℚ`, as its terms leave every finite set. -/
theorem IsTypical.transcendental (typical : IsTypical s) : Transcendental ℚ s :=
  transcendental_of_tendsto coe_term (typical.tendsto_coLandau.mono_right coLandau_le_cofinite)

/-! ### From the terms to the limit

The *relations bounded by `g`* at a point `x`, over some constants, are the integer polynomials of
degree at most `g` and coefficient sum at most `2 ^ g` in the variables and the constants that
vanish at `x`. The vectors tangent to them form the space `relationTangentSpace`.

A *slow log tangent vector* (`IsSlowLogTangent g C e x v`) is a vector `v` tangent to the
relations bounded by `g` over the constants `C`, in the box `|v l| ≤ exp (-e l) |x l|`, such that at
each prime `v / x` is integral up to a simple pole in the direction `(ord (x l))ₗ`, as a logarithmic
derivative is.
-/

/-- **The quotient rule.** Let `v` be a slow log tangent vector at the rational point `x`. If
`x l = n ^ 2 * c / d` with integers `d`, `n`, `c`, then `d ^ 2 * v l` is an integer multiple of `n`,
as for the derivative of such a fraction of polynomials. -/
theorem _root_.FieldCount.IsSlowLogTangent.isIntegral_sq_mul_div {g : ℕ} {C : Set ℚ} {e : κ → ℝ}
    {x v : κ → ℚ} (slow : IsSlowLogTangent g C e x v) (l : κ)
    {d n c : ℚ} (hd : IsIntegral ℤ d) (hn : IsIntegral ℤ n) (hc : IsIntegral ℤ c)
    (eq : x l = n ^ 2 * c / d) : IsIntegral ℤ (d ^ 2 * v l / n) := by
  -- This is `d n c` times `v l / x l`, which has at most simple poles, at the primes of `x l`.
  have keeps (zero : x l = 0) : v l = 0 := by simpa [zero] using slow.le l
  have product : d ^ 2 * v l / n = d * n * c * (v / x) l := by
    rw [← div_mul_cancel_of_imp keeps, ← Pi.div_apply, eq]
    field
  rw [product, Place.isIntegral_iff_abs_finite_le_one] at *
  intro p
  set w := Place.finite p
  by_cases units : w.abs d = 1 ∧ w.abs n = 1 ∧ w.abs c = 1
  · -- If the prime divides none of `d`, `n`, `c`, then `x l` is a unit, and there is no pole.
    grw [map_mul, abs_le_exp_abs_log_mul_logTangentNorm (x := x), slow.mem_lattice p]
    simp [eq, units]
  -- Otherwise it divides `d n c`, which cancels the simple pole.
  have lt : w.abs (d * n * c) < 1 := by
    contrapose! units
    simp only [map_mul] at units
    refine ⟨(hd p).antisymm ?_, (hn p).antisymm ?_, (hc p).antisymm ?_⟩
    · grw [units, hn p, hc p, mul_one, mul_one]
    · grw [units, hd p, hc p, one_mul, mul_one]
    · grw [units, hd p, hn p, one_mul, one_mul]
  grw [map_mul, w.abs_le_exp_neg_valueGroupStep lt,
    abs_le_exp_valueGroupStep_mul_logTangentNorm (x := x), slow.mem_lattice p]
  simp [← exp_add]

/-- Let `v i` be a vector at the rational point `x = point y i`, the `i`-th term of `y`, such that
`v i / x` has at most simple poles at the primes and `|v i l| ≤ exp (-e i l) |x l|`
(`IsSlowLogTangent`; its tangency, to which `g` and `C` refer, is not used). If `e i l = O(L)`, the
`v i l` are the terms of a number `b` of `Hyperrat L`. As for a derivative, if `n ^ 2` divides `y l`
in a subring with the integers, then `n` divides `b` there (`IsDivisibleLikeDeriv`). -/
theorem exists_germ_isDivisibleLikeDeriv {g : ℕ} {C : ι → Set ℚ} {e : ι → κ → ℝ} {v : ι → κ → ℚ}
    (slow : ∀ᶠ i in U, IsSlowLogTangent g (C i) (e i) (point y i) (v i)) (l : κ)
    (bounded : (e · l) =O[U] L.1) :
    ∃ b : Hyperrat L, (v · l) = b.1 ∧ IsDivisibleLikeDeriv (y l) b := by
  -- Times the square `d` of the denominator the terms are integers, by the quotient rule for
  -- `x = 1 ^ 2 * num / den`. They have height `O(L)`, so they represent a number `m`.
  let d (i) : ℚ := (point y i l).den ^ 2
  have hd : d = (den (y l) ^ 2).1 := rfl
  have integral : ∀ᶠ i in U, IsIntegral ℤ (d i * v i l) := by
    filter_upwards [slow] with i slow
    set x := point y i l
    have lowest : x = 1 ^ 2 * x.num / x.den := by simp [Rat.num_div_den]
    simpa using slow.isIntegral_sq_mul_div l
      (isIntegral_natCast _) isIntegral_one (isIntegral_intCast _) lowest
  have bound : ∀ᶠ i in U, |(↑(d i * v i l) : ℝ)| ≤ exp (-e i l) * |(↑(d i * point y i l) : ℝ)| :=
    slow.mono fun i slow ↦ by
      grw [Rat.cast_mul, Rat.cast_mul, abs_mul, abs_mul, slow.le l, mul_left_comm]
  obtain ⟨m, -, hm⟩ : ∃ m ∈ integers L, (fun i ↦ d i * v i l) = m.1 :=
    exists_mem_integers_coe_eq integral (coe_mul hd coe_term) bounded.neg_left bound
  let b := m / den (y l) ^ 2
  have hb : (v · l) = b.1 := by simpa [d, b] using coe_div hm hd
  -- Let `y l = n ^ 2 * c / q` with integers `q`, `n`, `c`. The quotient rule holds term by term.
  refine ⟨b, hb, .of_quotient_rule fun q hq n hn c hc (eq : y l = n ^ 2 * c / q) ↦ ?_⟩
  show q ^ 2 * b / n ∈ integers L
  have terms : (↑(term q ^ 2 * (v · l) / term n) : Germ U.1 ℚ) = (q ^ 2 * b / n).1 := by
    simp [hb]
  have fraction : term (y l) =ᶠ[U] term n ^ 2 * term c / term q := (term_eq (by simp [eq])).symm
  rw [mem_integers_iff coe_term] at hq hn hc
  rw [mem_integers_iff terms]
  filter_upwards [slow, hq, hn, hc, fraction] with i slow hq hn hc fraction
  show IsIntegral ℤ (term q i ^ 2 * v i l / term n i)
  exact slow.isIntegral_sq_mul_div l hq hn hc fraction

/-- Almost all terms of low integers are integers less than `exp (η L)`, for each `η > 0`. -/
theorem eventually_isIntegral_and_abs_lt_exp (low : ∀ j, c j ∈ integers L ⊓ growthRate.integer)
    {η : ℝ} (pos : 0 < η) :
    ∀ᶠ i in U, ∀ j, IsIntegral ℤ (point c i j) ∧ |(point c i j : ℝ)| < exp (η * L.1 i) :=
  eventually_all.2 fun j ↦ ((mem_integers_iff coe_term).1 (low j).1).and
    (eventually_abs_lt_exp coe_term (low j).2 pos)

/-- Let the vectors `v i` be the terms of `V`. Suppose that almost every `v i` is tangent at the
`i`-th term of `y` to the polynomials of size `g` over the `i`-th terms of the constants `c` that
vanish there (`relationTangentSpace`). Then `V` is so tangent at `y`, over the constants `c`. -/
theorem mem_relationTangentSpace_of_eventually {g : ℕ} {V : κ → Hyperrat L} {v : ι → κ → ℚ}
    (hv : ∀ l, (v · l) = (V l).1)
    (terms : ∀ᶠ i in U, v i ∈ relationTangentSpace g (point y i) (range (point c i))) :
    V ∈ relationTangentSpace g y (range c) := by
  -- Read the constants as further coordinates, in which the vectors are zero. Then the relations
  -- are integer polynomials, and they and their derivatives are evaluated term by term.
  simp only [← elim_mem_relationTangentSpace, mem_relationTangentSpace] at terms ⊢
  have base : ∀ l, (fun i ↦ Sum.elim (point c i) (point y i) l) = (Sum.elim c y l).1 :=
    Sum.rec (fun j ↦ coe_term) fun l ↦ coe_term
  have vector : ∀ l : ν ⊕ κ, (fun i ↦ l.elim (fun _ ↦ 0) (v i)) = (l.elim (fun _ ↦ 0) V).1 :=
    Sum.rec (fun _ ↦ rfl) hv
  -- A relation `ρ` vanishes at almost all terms. So does its derivative along `v i`.
  intro ρ small root
  have root_terms : ∀ᶠ i in U, aeval (Sum.elim (point c i) (point y i)) ρ = 0 :=
    (eq_zero_iff (coe_aeval base ρ)).1 root
  rw [eq_zero_iff (coe_derivAlong base vector ρ)]
  filter_upwards [terms, root_terms] with i tangent root_term
  exact tangent ρ small root_term

variable (y) in
/-- **From tangent vectors to derivations.** For each point `y` of `Hyperrat L`, whose terms are
taken along the ultrafilter `U`, there are a bound `g` and `n` integers `c j` of height `o(L)`, the
coefficients of the equations of `y` over the numbers of height `o(L)`, with the following
property. Let the exponents `e i l` be `O(L)`. For almost all `i` let `v i` be a vector at the
`i`-th term `x` of `y` that is tangent to the equations of size at most `g` with coefficients from
the terms of `c`, lies in the box with exponents `e i`, and makes simple poles of `v i / x`
(`IsSlowLogTangent`). Then there is a derivation `δ` that vanishes on the numbers of height `o(L)`
such that `m` divides `δ (y l)` if `m ^ 2` divides `y l` (`IsDivisibleLikeDeriv`; so `δ (y l)` has
poles only where `y l` has), and the `v i l` are the terms of `δ (y l)`. -/
theorem exists_forall_exists_derivation :
    ∃ g > 0, ∃ (n : ℕ) (c : Fin n → Hyperrat L),
      (∀ j, c j ∈ integers L ⊓ growthRate.integer) ∧
      ∀ (v : ι → κ → ℚ) (e : ι → κ → ℝ),
        (∀ l, (e · l) =O[U] L.1) →
        (∀ᶠ i in U, IsSlowLogTangent g (range (point c i)) (e i) (point y i) (v i)) →
        ∃ δ : Derivation (smallHeightField L) (Hyperrat L) (Hyperrat L),
          (∀ l, IsDivisibleLikeDeriv (y l) (δ (y l))) ∧ ∀ l, (v · l) = (δ (y l)).1 := by
  -- The relations of `y` over the low numbers have their coefficients in a finite set `C` of low
  -- integers, and each vector tangent to them comes from a derivation.
  obtain ⟨g, pos, C, low, derivation : ∀ V ∈ relationTangentSpace g y C,
      ∃ δ : Derivation (smallHeightField L) _ _, δ ∘ y = V⟩ :=
    Derivation.exists_comp_eq_of_mem_relationTangent adjoin_eq_smallHeightField y
  obtain ⟨n, c, -, range_eq⟩ := C.finite_toSet.fin_param
  refine ⟨g, pos, n, c, range_subset_iff.1 (range_eq ▸ low), fun v e bounded slow ↦ ?_⟩
  -- The `v i` are the terms of a vector `V`, which is tangent again.
  choose V represents mem using fun l ↦ exists_germ_isDivisibleLikeDeriv slow l (bounded l)
  have limit : V ∈ relationTangentSpace g y C :=
    range_eq ▸ mem_relationTangentSpace_of_eventually represents (slow.mono fun _ ↦ (·.tangent))
  obtain ⟨δ, rfl : δ ∘ y = V⟩ := derivation V limit
  exact ⟨δ, mem, represents⟩

/-! ### Derivations in a box

There are three steps: few rational points lack a tangent vector in a given box
(`FieldCount.cardLE_rigid`, from the short tangent theorem); so almost all terms of a point with a
typical coordinate have one; and these vectors are the terms of a derivation. A point at
which only `v = 0` is slow is a *rigid point* (`rigidPoints`); this is unrelated to the rigid sets
of the file `Rigid`.

Let the weights be `growthRate s / β` at `s` and `β` at `a`. The box bounds `δ s` by `β` and `δ a /
a` by `1 / β`. For `β = 1` the model is `d/ds`. For a large `β` it is Dirichlet's approximation
theorem: if `s = a b + 1` with independent squarefree integers `a, b > 0`, and `n < a`, it gives
integers `δ a`, `δ b` with `0 < δ a < a / n` and `|δ s| = |b δ a + a δ b| ≤ n`, up to factors `exp
(o(L))`.
-/

/-- **Small integer coordinates rest.** A slow log tangent vector `v` at `x`, in the box
`|v l| ≤ exp (-e l) |x l|`, vanishes at each coordinate `x l` that is an integer with
`|x l| < exp (e l)`. -/
theorem _root_.FieldCount.IsSlowLogTangent.apply_eq_zero {g : ℕ} {C : Set ℚ} {e : κ → ℝ}
    {x v : κ → ℚ} (slow : IsSlowLogTangent g C e x v) {l : κ} (integral : IsIntegral ℤ (x l))
    (small : |(x l : ℝ)| < exp (e l)) : v l = 0 := by
  -- The coordinate moves by an integer of absolute value less than one.
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = v l := by
    simpa [IsIntegrallyClosed.isIntegral_iff] using
      slow.isIntegral_sq_mul_div l isIntegral_one isIntegral_one integral
  have lt : |(v l : ℝ)| < 1 :=
    (slow.le l).trans_lt (by rwa [exp_neg, inv_mul_lt_one₀ (exp_pos _)])
  rw [← hn] at lt ⊢
  exact mod_cast Int.abs_lt_one_iff.1 (mod_cast lt)

variable {o : κ} {e : κ → ℝ}

/-- **A typical number avoids small sets.** Let `s` be a family of rationals `sᵢ` in general
position (`IsTypical`), with `|sᵢ|` about `(growthRate s) ^ Lᵢ`. Let the sets `S J` increase with
`J` and have at most `A exp (α J)` elements for `J > 0`. If `0 ≤ α < log (growthRate s)`, almost
all terms `sᵢ` lie outside `S Lᵢ`. -/
theorem IsTypical.eventually_notMem (typical : IsTypical s) {S : ℝ → Set ℚ}
    (mono : Monotone S) {A : ℕ} {α : ℝ} (nonneg : 0 ≤ α)
    (few : ∀ J > 0, (S J).CardLE (A * exp (α * J))) (lt : α < log (growthRate s)) :
    ∀ᶠ i in U, term s i ∉ S (L.1 i) := by
  -- The terms are at least `exp (β L)`, where `β > α`. Such large members of the `S J` are few,
  -- since up to `N` only `J ≤ log N / β` count.
  obtain ⟨β, lt_β, β_lt⟩ := exists_between lt
  rw [lt_log_iff_exp_lt (mod_cast growthRate.pos_iff.2 typical.transcendental.ne_zero)] at β_lt
  have β_pos : 0 < β := nonneg.trans_lt lt_β
  have landau : {r : ℚ | ∃ J, exp (β * J) ≤ |(r : ℝ)| ∧ r ∈ S J}.HasLandauBound := by
    refine .of_cardLE_rpow A.cast_nonneg ((div_lt_one β_pos).2 lt_β) fun N hN ↦ ?_
    have N_pos : 0 < N := by linarith
    rw [rpow_def_of_pos N_pos, mul_div_left_comm]
    refine (few (log N / β) (div_pos (log_pos (by linarith)) β_pos)).mono ?_ le_rfl
    rintro r ⟨⟨J, large, mem⟩, small⟩
    have le : β * J ≤ log N := (le_log_iff_exp_le N_pos).2 (large.trans small)
    exact mono ((le_div_iff₀' β_pos).2 le) mem
  filter_upwards [typical.tendsto_coLandau.eventually landau.eventually_notMem,
    eventually_exp_lt_abs coe_term β_lt] with i notMem large mem using notMem ⟨_, large.le, mem⟩

/-- **Points with a typical coordinate can be moved.** Let the coordinate `y o` of the point `y` be
in general position (`IsTypical`), let `e l ≥ 0` and `∑ e l < log (growthRate (y o))`. Then
almost every term `x = point y i` has a vector `v ≠ 0` with simple poles, tangent to the relations
bounded by `g` (`IsSlowLogTangent`), in the box `|v l| ≤ exp (-e l * L i) |x l|`. -/
theorem IsTypical.eventually_isSlowLogTangent (typical : IsTypical (y o)) (nonneg : ∀ l, 0 ≤ e l)
    (lt : ∑ l, e l < log (growthRate (y o))) (g : ℕ) :
    ∀ᶠ i in U, ∃ v, IsSlowLogTangent g ∅ (e · * L.1 i) (point y i) v ∧ v ≠ 0 := by
  -- The rigid points of height at most `n J` for the exponents `e l * J` increase with `J`. They
  -- are `O(exp (α J))` in number, where `α = n / G + ∑ e l` is below `log (growthRate (y o))` for
  -- large `G`.
  obtain ⟨n, height_le⟩ := exists_absLogHeight₁_le y
  let S (J : ℝ) := rigidPoints g ∅ (e · * J) (n * J)
  have mono : Monotone S := fun J J' le ↦
    rigidPoints_mono (fun l ↦ mul_le_mul_of_nonneg_left le (nonneg l)) (by gcongr)
  have large : ∀ᶠ G : ℕ in atTop,
      Fintype.card κ ≤ G ∧ g ≤ G ∧ n / G < log (growthRate (y o)) - ∑ l, e l :=
    (eventually_ge_atTop _).and <| (eventually_ge_atTop g).and <|
      (tendsto_const_div_atTop_nhds_zero_nat _).eventually_lt_const (sub_pos.2 lt)
  -- The counting bound asks for a term `σ t` of a growth scale; any scale has such large terms.
  let σ := GrowthScale.slowest
  obtain ⟨t, card_le, g_le, share_lt⟩ := (σ.strictMono.tendsto_atTop.eventually large).exists
  let α := n / σ t + ∑ l, e l
  obtain ⟨A, few⟩ : ∃ A : ℕ, ∀ J > 0, (S J).CardLE (A * exp (α * J)) := by
    -- Split `exp (α J)` into `exp (n J / σ t)` and `exp (∑ e l * J)`.
    simp only [α, add_mul, exp_add, Finset.sum_mul, div_mul_eq_mul_div, ← mul_assoc]
    exact ⟨_, fun J pos ↦ cardLE_rigid card_le g_le (by positivity [nonneg ·]) (by positivity)⟩
  -- So the terms of `y o` are no coordinates of such points.
  have avoids : ∀ᶠ i in U, point y i o ∉ (· o) '' S (L.1 i) :=
    typical.eventually_notMem (monotone_image.comp mono)
      (add_nonneg (by positivity) (Fintype.sum_nonneg nonneg))
      (fun J pos ↦ (few J pos).image (· o)) (lt_sub_iff_add_lt.1 share_lt)
  filter_upwards [height_le, avoids] with i height_le notMem
  by_contra! rigid
  have mem : point y i ∈ S (L.1 i) := ⟨empty_subset _, height_le, rigid⟩
  exact notMem (mem_image_of_mem _ mem)

/-- **Low integers can be kept fixed.** Let `y o` be in general position (`IsTypical`), let
`e l ≥ 0` and `∑ e l < log (growthRate (y o))`, and let the `c j` be integers whose terms are
`exp (o(L))`. Then almost every term `x = point y i` has a vector `v ≠ 0` in the box
`|v l| ≤ exp (-e l * L i) |x l|`, with at most simple poles of `v / x`, that is tangent to the
equations of `x` bounded by `g` in which the terms of `c` count as constants
(`IsSlowLogTangent`). -/
theorem IsTypical.eventually_isSlowLogTangent_range (typical : IsTypical (y o))
    (nonneg : ∀ l, 0 ≤ e l) (lt : ∑ l, e l < log (growthRate (y o)))
    (low : ∀ j, c j ∈ integers L ⊓ growthRate.integer) (g : ℕ) :
    ∀ᶠ i in U, ∃ v ≠ 0, IsSlowLogTangent g (range (point c i)) (e · * L.1 i) (point y i) v := by
  -- Add the constants as further coordinates, with a small exponent `η`.
  obtain ⟨η, η_pos, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) (Fintype.card ν)
  have sum_lt : ∑ l, Sum.elim (fun _ : ν ↦ η) e l < log (growthRate (y o)) := by
    simpa [lt_sub_iff_add_lt] using small
  filter_upwards [IsTypical.eventually_isSlowLogTangent (y := Sum.elim c y) (o := .inr o) typical
      (Sum.rec (fun _ ↦ η_pos.le) nonneg) sum_lt g,
    eventually_isIntegral_and_abs_lt_exp low η_pos] with i ⟨v, slow, ne_zero⟩ terms
  -- Their terms are integers less than `exp (η L)`, so they rest, and the other coordinates move.
  have rests (j) : v (.inl j) = 0 := slow.apply_eq_zero (terms j).1 (terms j).2
  have moves : v ∘ .inr ≠ 0 := fun zero ↦ ne_zero (funext (Sum.rec rests (congrFun zero)))
  exact ⟨_, moves, slow.comp le_rfl (funext rests) subset_rfl .inr⟩

/-- **Minkowski's theorem for derivations.** Let the coordinate `s = y o` of the point `y` be in
general position (`IsTypical`), with an order of magnitude (`growthRate`) above one. Let the weights
`θ l ≥ 1` have a product at most `growthRate s`. Then some derivation `δ` over the numbers of height
`o(L)` is not zero on `y`, and each `δ (y l)` has at most `1 / θ l` times the growth rate of
`y l`. As for polynomials, if `n ^ 2` divides `y l`, then `n` divides `δ (y l)`
(`IsDivisibleLikeDeriv`). -/
theorem IsTypical.exists_derivation_mul_growthRate_le (typical : IsTypical (y o))
    (large : 1 < growthRate (y o)) {θ : κ → ℝ≥0} (one_le : ∀ l, 1 ≤ θ l)
    (volume : ∏ l, θ l ≤ growthRate (y o)) :
    ∃ δ : Derivation (smallHeightField L) _ _, (∃ l, δ (y l) ≠ 0) ∧
      ∀ l, IsDivisibleLikeDeriv (y l) (δ (y l)) ∧
        θ l * growthRate (δ (y l)) ≤ growthRate (y l) := by
  -- It is enough to find slow vectors at the terms, for some bound `g` and constants `c`. The box
  -- has the exponents `e l = log (θ l)`, whose sum is at most `log (growthRate s)`.
  obtain ⟨g, -, n, c, low : ∀ j, c j ∈ integers L ⊓ growthRate.integer, derivation⟩ :=
    exists_forall_exists_derivation y
  let e (l) := log (θ l)
  have pos (l) : 0 < θ l := one_pos.trans_le (one_le l)
  have nonneg (l) : 0 ≤ e l := log_nonneg (one_le l)
  have sum_le : ∑ l, e l ≤ log (growthRate (y o)) := by
    rw [← log_prod fun l _ ↦ mod_cast (pos l).ne']
    exact log_le_log (Finset.prod_pos fun l _ ↦ pos l) (mod_cast volume)
  -- For `0 < ε ≤ 1` the exponents `(1 - ε) e l` have a smaller sum, so this larger box has a vector
  -- at almost every term.
  let E (ε : ℝ) (i l) := e l * L.1 i - e l * (ε * L.1 i)
  have larger_box (ε) (ε_pos : 0 < ε) (ε_le : ε ≤ 1) :
      ∀ᶠ i in U, ∃ v ≠ 0, IsSlowLogTangent g (range (point c i)) (E ε i) (point y i) v := by
    have factor : 0 ≤ 1 - ε := sub_nonneg.2 ε_le
    have sum_lt : ∑ l, (1 - ε) * e l < log (growthRate (y o)) := by
      grw [← Finset.mul_sum, sum_le]
      exact mul_lt_of_lt_one_left (log_pos large) (sub_lt_self 1 ε_pos)
    filter_upwards [typical.eventually_isSlowLogTangent_range (by positivity [nonneg ·]) sum_lt low
      g] with i ⟨v, ne_zero, slow⟩
    exact ⟨v, ne_zero, slow.mono fun l ↦ le_of_eq (by ring)⟩
  -- So the terms have vectors `v i` in the given box, up to factors `exp (o(L))`. They are the
  -- terms of some `δ`, which inherits the bounds.
  obtain ⟨ε, small : (fun i ↦ ε i * L.1 i) =o[U] L.1, terms⟩ := L.exists_isLittleO larger_box
  obtain ⟨v, ne_zero : ∀ᶠ i in U, v i ≠ 0,
      slow : ∀ᶠ i in U, IsSlowLogTangent g (range (point c i)) (E (ε i) i) (point y i) (v i)⟩ := by
    simpa only [Filter.skolem, eventually_and] using terms
  have bounded (l) : (fun i ↦ E (ε i) i l) =O[U] L.1 :=
    (isBigO_const_mul_self ..).sub (small.isBigO.const_mul_left _)
  obtain ⟨δ, divisible, represents : ∀ l, (v · l) = (δ (y l)).1⟩ := derivation v _ bounded slow
  have moves : ∃ l, δ (y l) ≠ 0 := by
    simp only [Hyperrat.ne_zero_iff (represents _), ← U.eventually_exists_iff]
    exact ne_zero.mono fun _ ↦ Function.ne_iff.1
  have in_box (l) : θ l * growthRate (δ (y l)) ≤ growthRate (y l) :=
    mul_growthRate_le (represents l) coe_term (small.const_mul_left (e l)) (pos l)
      (slow.mono fun i slow ↦ by simpa [E] using slow.le l)
  exact ⟨δ, moves, fun l ↦ ⟨divisible l, in_box l⟩⟩

end BinaryValues
