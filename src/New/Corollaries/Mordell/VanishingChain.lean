import New.Corollaries.Mordell.AuxiliaryFunction
import New.WittVanishing.Main

/-!
# No vanishing chain on a hyperbolic plane curve at large primes

This is the step in characteristic `p` of the effective Mordell and Siegel theorems: on a hyperbolic
curve `G(t, s) = 0` the conclusion of the Witt vanishing theorem fails. Its input (`coneAtlas`) has
a further variable `w`, where `w ^ m` is a common denominator of `t`, `s` (`m = 1` for a rational
point), so that `w = 0` is the line at infinity. It lists integral coordinates
`w, w ^ m t, w ^ m s, G / w ^ (k + 1)` and multipliers `λ = 1, t ^ (4 N), s ^ (4 N)`. The last
coordinate is zero at a point of the curve. The output is a *vanishing chain*: Witt vectors
`t, s, w` over an `𝔽̄_p`-algebra `S`, with `w` a unit, and a point `π : S → 𝔽̄_p`. These `t, s` need
not lie on the curve: all that is left of `G = 0` is the bound for the last coordinate, which says
that `G` has a zero of high order at infinity. The atlas *clears the poles* of `y` at a valuation
`v` of `S` if each `λ₀ ^ p y` is no larger than a polynomial of prescribed weight in the coordinates
could be (`ClearsPoles`). If this holds at all `v`, for `y` of degree at most `d`, then `π y = 0`.

Main result (`vanishingChain_prime_le`): for `deg G ≤ N`, `k ≥ 160 (m N)³`, `d ≥ 2 k` and a bound
`β ≥ 0` for `log |w|`, there is no such chain at a prime `p > k` of hyperbolic reduction. `Height`
reads it.

1. `AuxiliaryFunction` gives `y` with `π y ≠ 0`, of jet weight at most `n = 4 N p - κ`, that
   vanishes at infinity: the products `φ(t₀, s₀) y` with `deg φ ≤ 4 N p` are functions of jet
   weight `n` up to multiples of `G₁` and `G₀ ^ κ`, where `G₀`, `G₁` are Witt coordinates of `G`.
2. At infinity `G₁` has a zero of order `k p`, but `G₀` only one of order `k`. The cofactors have
   poles of order up to `8 m N p`, so one needs `G₀ ^ κ` with `k κ ≥ 8 m N p` to cancel them. Then
   the atlas clears the poles of `w₀ ^ (m n) y`, and `π y = 0`, a contradiction.
-/

open MvPolynomial WittJet WittVanishing Valuation
open WittVector (ghostComponent)
open Real (log)

noncomputable section

namespace PlaneModel

variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S] [Algebra 𝔽̄_[p] S]
  {N m k d n : ℕ} {z : Fin 2 → WittVector p S}

/-- The field of constants, `𝔽̄_p`. -/
local notation "K" => 𝔽̄_[p]

/-! ### Sizes of functions of bounded jet weight

The Witt vectors are `x`, with `w = x (.inl none)`, `1 / w = x (.inr ())` and
`z = (t, s) = x ∘ .inl ∘ some`.

* *Size* at a valuation is a logarithm: `v.ball K c` is the set of the `u` with `log v u ≤ c`, and a
  Witt vector has size `b` (`WittSizeLE K 2 b`) if its coordinates `j = 0, 1` have size `p ^ j b`.
  If `w` has size `b`, then `ν = b - log v w₀ ≥ 0` measures how near the point is to infinity.
* The *weight* of a polynomial in Witt coordinates (`valuesWeightLE`) counts the first coordinates
  as `1` and the second as `p`. *Degree* `d` (`valuesDegreeLE`) means weight `d p`. The *jet weight*
  counts `t₁, s₁` more, as `p + p / m + 1`. The *weights* `β`, `m β`, `γ` of a chart family
  are real numbers, bounds for `log |·|` at the infinite places of the number field.
* The parameters are `N ≥ deg G`, `m`, `k ≥ 160 (m N)³`, `d ≥ 2 k`, all fixed, and
  `κ ≈ p / (10 (m N)²)`, `n = 4 N p - κ`. In `VanishingChain 2 1 d` the `2` is the length of the
  Witt vectors, the `1` that of the chain.
-/

/-- Let `𝒜` be a filtration of `S`, by the degree or by `log v` for a valuation `v`. If `t₀, s₀` lie
in `𝒜 μ` and `t₁, s₁` in `𝒜 ((p + p / m + 1) μ)`, where `μ ≥ 0`, then the functions of jet weight
at most `n` lie in `𝒜 (n μ)`. -/
theorem jetFunctions_le {M : Type} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    {𝒜 : M → Submodule K S} [SetLike.GradedMonoid 𝒜] (mono : Monotone 𝒜) {μ : M} (nonneg : 0 ≤ μ)
    (head : ∀ l, (z l).coeff 0 ∈ 𝒜 μ) (jet : ∀ l, (z l).coeff 1 ∈ 𝒜 ((p + p / m + 1) • μ)) :
    jetFunctions K m z n ≤ 𝒜 (n • μ) := by
  -- Multiply all weights by `μ`, and substitute.
  rintro _ ⟨u, hu, rfl⟩
  have scaled : u ∈ weightLE K (Sum.elim (fun _ ↦ μ) fun _ ↦ (p + p / m + 1) • μ) (n • μ) :=
    weightLE_le_weightLE_nsmul nonneg (by simp [jetWeight]) hu
  exact aeval_mem_of_mem_weightLE 𝒜 mono (Sum.forall.2 ⟨head, jet⟩) scaled

/-! ### Sizes at a valuation -/

section Point

variable [CharP S p] {v : Valuation S NNReal} {w u ρ : WittVector p S}
  {a b ν : ℝ} (unit : w * u = 1) (hw : v.WittSizeLE 𝔽̄_[p] 2 b w)
  (hν : b - log (v (w.coeff 0)) = ν)
include unit hw hν

/-- **Poles at infinity.** At the real valuation `v` let the unit `w` have size at most `b`
(`log v wⱼ ≤ p ^ j b` for `j < 2`), and put `ν = b - log v w₀`. For
the point `z = (t, s)` let `w ^ m t` and `w ^ m s` have size at most `m b`, where `m ≥ 1`. Then the
polynomials in `t₀, s₀, t₁, s₁` of jet weight at most `n` (the degree in which `t₁, s₁` count
`p + p / m + 1`) have size at most `n m ν`. The extra `p / m` is needed as `t₁, s₁` have the
denominator `w₀ ^ (p (m + 1))`. -/
theorem jetFunctions_le_ball (hm : 1 ≤ m) (hz : ∀ l, v.WittSizeLE K 2 (m * b) (w ^ m * z l)) :
    jetFunctions K m z n ≤ v.ball K (n * (m * ν)) := by
  -- Coordinate `j` of the quotient by `w ^ m` has the denominator `w₀ ^ (p ^ j (m + j))`.
  have ne : v (w.coeff 0) ≠ 0 := apply_coeff_zero_ne_zero_of_mul_eq_one unit
  have nonneg : 0 ≤ ν := by linarith [log_le_of_mem_ball ne (hw.coeff_zero_mem two_pos)]
  have divide (l) {j : ℕ} (hj : j < 2) : v.WittSizeLE K (j + 1) ((m + j) * ν) (z l) := by
    rw [← hν, mul_sub, add_mul _ _ b]
    exact .of_pow_mul le_rfl (fun i hi ↦ hw i (by omega)) ne fun i hi ↦ hz l i (by omega)
  have head (l) : (z l).coeff 0 ∈ v.ball K (m * ν) := by simpa using divide l two_pos 0 one_pos
  have jet (l) : (z l).coeff 1 ∈ v.ball K (p * (m + 1) * ν) := by
    simpa [mul_assoc] using divide l one_lt_two 1 one_lt_two
  -- So `t₀, s₀` have size `m ν`, and `t₁, s₁` have at most their jet weight times that.
  have weight_le : p * (m + 1) * ν ≤ (p + p / m + 1) • (m * ν) := by
    have le : (p * (m + 1) : ℝ) ≤ (p + p / m + 1 : ℕ) * m :=
      mod_cast by linarith [Nat.lt_mul_div_succ p hm]
    grw [le, mul_assoc, nsmul_eq_mul]
  rw [← nsmul_eq_mul]
  exact jetFunctions_le ball_mono (by positivity) head fun l ↦ ball_mono weight_le (jet l)

/-- **A zero at infinity.** Let the unit `w`, with inverse `u`, have size at most `b`, and put
`ν = b - log v w₀`. If `ρ / w ^ (k + 1)` has size at most `a`, then `ρ` has size at most
`a + (k + 1) b - k ν`. Only `k` factors gain `ν`, since the second coordinate of `w ^ (k + 1)` is
`(k + 1) w₀ ^ (k p) w₁`. -/
theorem wittSizeLE_of_inv_pow_mul (hρ : v.WittSizeLE K 2 a (u ^ (k + 1) * ρ)) :
    v.WittSizeLE K 2 (a + (k + 1) * b - k * ν) ρ := by
  -- The power `w ^ (k + 1)` has the size of its first coordinate plus `ν`. Multiply by it.
  have power : v.WittSizeLE K 2 ((k + 1) * log (v (w.coeff 0)) + ν) (w ^ (k + 1)) := by
    simpa [hν, zpow_add_one, pow_succ] using
      WittSizeLE.zpow (u := .mkOfMulEqOne w u unit) hw (k + 1)
  have eq : w ^ (k + 1) * (u ^ (k + 1) * ρ) = ρ := by simp [← mul_assoc, ← mul_pow, unit]
  exact .mono (eq ▸ power.mul hρ) (by rw [← hν]; linarith)

end Point

variable {x : Option (Fin 2) ⊕ Unit → WittVector p S}

/-! ### The atlas of the cone, and functions whose poles it clears -/

variable (N m k) in
/-- The three standard charts of the projective plane, at a point `(t, s)` of the curve `G = 0` with
the common denominator `w ^ m`, as a `ChartFamily` for the Witt vanishing theorem. Here `N ≥ deg G`,
and `k` is the order to which `G` is to vanish at infinity. The variables are `w` (index
`.inl none`), `t, s` (`.inl (some l)`) and `1 / w` (`.inr ()`). All charts have the integral
coordinates `w, w ^ m t, w ^ m s` and `G / w ^ (k + 1)`, indexed in the same way. Their
weights are `β` times the exponent of `w`. At the infinite places `β` is to bound `log |w|`, and
`m β` is to bound `log |w ^ m t|` and `log |w ^ m s|`;
the last coordinate is zero at the point, so it obeys any bound. The charts differ in
the *multiplier* `λ = 1`, `t ^ (4 N)` or `s ^ (4 N)`, the factor that is to make a function
integral; at each place the largest serves. It picks the chart of `ℙ²`, and its absolute value is
the power `4 N` of the local height of `(1 : t : s)`.

The Witt vanishing theorem applies to functions `y` for which each `λ y` is no larger than a
polynomial of weight `γ = (4 N m - 2 / k) β` in the coordinates. It needs `γ` below the mean
`4 N h` of `log |λ|`, where the height `h` of the point is about `m β`. Without the
saving `2 / k` the function `y = w ^ (4 N m)` would qualify; with it `y` has to vanish at
infinity. -/
abbrev coneCharts (G : MvPolynomial (Fin 2) R) (β : ℝ) : ChartFamily R (Option (Fin 2) ⊕ Unit) where
  ChartIndex := Option (Fin 2)
  CoordIndex := Option (Fin 2) ⊕ Unit
  coord _
    -- `w`
    | .inl none => .X (.inl none)
    -- `w ^ m t` and `w ^ m s`
    | .inl (some l) => .X (.inl none) ^ m * .X (.inl l)
    -- `(1 / w) ^ (k + 1) G(t, s)`
    | .inr _ => .X (.inr ()) ^ (k + 1) * G.rename (.inl ∘ some)
  coordWeight
    | .inl none => β
    | .inl (some _) => m * β
    | .inr _ => -((k + 1) * β)
  -- `1` in the chart `none`, and `t ^ (4 N)`, `s ^ (4 N)` in the charts `some l`
  multiplier c := c.elim 1 (fun l ↦ .X (.inl l)) ^ (4 * N)
  γ := (4 * N * m - 2 / k) * β

variable (N m k) in
/-- The `Atlas` used for a point `(t, s)` of the curve `G = 0` with a common denominator `w ^ m`:
the variables are `t`, `s`, `w`, and `w` is inverted, so that `(w ^ m t, w ^ m s, w)` is a point of
a weighted cone over the curve. Its one chart family is `coneCharts`. -/
abbrev coneAtlas (G : MvPolynomial (Fin 2) R) (β : ℝ) : Atlas R (Option (Fin 2)) Unit where
  J := Unit
  den _ := .X none
  chartFamily _ := coneCharts N m k G β

/-- **Functions that vanish at infinity have their poles cleared.** Let `z = (t, s)` be a point in
Witt vectors with the common denominator `w ^ m`, where `w` is a unit, and put `ρ = G(t, s)`. Let
`m ≥ 1` and `β ≥ 0`. Let
`y` vanish at infinity modulo `ρ₁` and `ρ₀ ^ κ`: its products with polynomials of degree `4 N p` in
`t₀, s₀` have degree at most `n`, with cofactors of degree at most `8 N p`, if `t₁, s₁` count
`p + p / m + 1` (`VanishesAtInfinity`). Then at every real-valued
valuation, for `λ = 1, t₀ ^ (4 N), s₀ ^ (4 N)`, the product of `λ ^ p` and
`w₀ ^ (m n) y` is no larger than a polynomial in the integral coordinates
`w, w ^ m t, w ^ m s, G / w ^ (k + 1)` of `coneCharts` could be (`ClearsPoles`). By `8 m N p ≤ k κ`
and `κ ≤ p` the zero of order `k` of `G` at infinity cancels the poles of the cofactors of `ρ₁`,
`ρ₀ ^ κ`. By `hn` and `hd` the number `n` is within the two bounds, `γ` of `coneCharts` and the
degree `d`, that are set for that polynomial. -/
theorem clearsPoles_coneCharts [CharP S p] {G : MvPolynomial (Fin 2) R} {σ : R →+* WittVector p K}
    {ρ : WittVector p S} {y : S} {κ : ℕ} (thick : 8 * (m * N) * p ≤ k * κ) (κ_le : κ ≤ p)
    (hn : n * m ≤ (4 * N * m - 2 / k : ℝ) * p) {β : ℝ}
    (hd : n * m + p * (k + 2) ≤ d * p) (hβ : 0 ≤ β) (hm : 1 ≤ m) (hz : z = x ∘ .inl ∘ some)
    (hρ : ρ = WittJet.valueAt z (G.map σ)) (unit : x (.inl none) * x (.inr ()) = 1)
    (vanishes : VanishesAtInfinity (jetFunctions K m z) (z · |>.coeff 0) (ρ.coeff 1)
      (ρ.coeff 0 ^ κ) n (p * (4 * N)) y)
    (v : Valuation S NNReal) :
    (coneCharts N m k G β).ClearsPoles 2 d σ x v (((x (.inl none)).coeff 0 ^ m) ^ n * y) := by
  -- Let `α, e ≥ 0` be the real parameters of `ClearsPoles`: if each coordinate has the size
  -- `α` times its weight plus `e`, the product must have size `(α γ + d e) p`. The first Witt
  -- coordinate of the multiplier of the chart `o` is a power of `1`, `t₀` or `s₀`. Its power `p` is
  -- `b = φ(t₀, s₀)`.
  intro o α hα e he size
  let φ : MvPolynomial (Fin 2) K := o.elim 1 X ^ (p * (4 * N))
  set w := x (.inl none)
  let b := aeval (z · |>.coeff 0) φ
  have multiplier_eq : ghostComponent 1
      (((coneCharts N m k G β).multiplier o).eval₂ (baseChange S σ) x) = b := by
    cases o <;> simp [b, φ, hz, WittVector.ghostComponent_eq_pow 1 (x _), ← pow_mul]
  suffices (w.coeff 0 ^ m) ^ n * (b * y) ∈
      v.ball K ((α * ((4 * N * m - 2 / k) * β) + d * e) * p) by
    simpa only [Nat.add_one_sub_one, multiplier_eq, pow_one, mul_left_comm b] using this
  -- The sizes of the coordinates `w`, `w ^ m z` and `ρ / w ^ (k + 1)`.
  have w_le : v.WittSizeLE K 2 (α * β + e) w := by simpa using size (.inl none)
  have z_le (l : Fin 2) : v.WittSizeLE K 2 (α * (m * β) + e) (w ^ m * z l) := by
    simpa [hz] using size (.inl l)
  have ρ_le : v.WittSizeLE K 2 (α * -((k + 1) * β) + e) (x (.inr ()) ^ (k + 1) * ρ) := by
    simpa [hρ, hz, eval₂_rename, eval₂_map] using size (.inr ())
  -- In terms of the nearness `ν` to infinity, these bound the poles of functions of given jet
  -- weight and give `ρ` a zero of order `k`.
  let ν := α * β + e - log (v (w.coeff 0))
  let a := (k + 2) * e
  have ν_nonneg : 0 ≤ ν := sub_nonneg.2 (w_le.log_le (by positivity))
  have poles (i) : jetFunctions K m z i ≤ v.ball K (i * (m * ν)) :=
    jetFunctions_le_ball unit w_le rfl hm fun l ↦
      (z_le l).mono (by linarith [le_mul_of_one_le_left he (Nat.one_le_cast.2 hm)])
  have zero : v.WittSizeLE K 2 (a - k * ν) ρ :=
    (wittSizeLE_of_inv_pow_mul unit w_le rfl ρ_le).mono (by linarith)
  -- Now `b y` is `ρ₁ r + ρ₀ ^ κ q` plus a function of jet weight `n`. Each term has size `c`, as
  -- `ρ₁` and `ρ₀ ^ κ`, of weights `i = p` and `i = κ`, cancel the poles of their cofactors.
  let c := n * (m * ν) + p * a
  obtain ⟨r, hr, q, hq, light : b * y - ρ.coeff 1 * r - ρ.coeff 0 ^ κ * q ∈ jetFunctions K m z n⟩ :=
    vanishes φ (by cases o <;> simp [φ])
  have cancel {i : ℕ} {f g : S} (le_i : κ ≤ i) (i_le : i ≤ p) (hf : f ∈ v.ball K (i * (a - k * ν)))
      (hg : g ∈ jetFunctions K m z (2 * (p * (4 * N)))) : f * g ∈ v.ball K c := by
    refine ball_mono ?_ (mul_mem_ball hf (poles _ hg))
    calc _ = i * a + ((8 * (m * N) * p : ℕ) - (k * i : ℕ)) * ν := by
          push_cast
          ring
      _ ≤ p * a := by grw [thick, le_i, sub_self, zero_mul, add_zero, i_le]
      _ ≤ c := le_add_of_nonneg_left (by positivity)
  have first : ρ.coeff 1 * r ∈ v.ball K c :=
    cancel (i := p) κ_le le_rfl (by simpa using zero 1 one_lt_two) hr
  have second : ρ.coeff 0 ^ κ * q ∈ v.ball K c :=
    cancel (i := κ) le_rfl κ_le (pow_mem_ball (zero.coeff_zero_mem two_pos) κ) hq
  have rest : b * y - ρ.coeff 1 * r - ρ.coeff 0 ^ κ * q ∈ v.ball K c :=
    ball_mono (le_add_of_nonneg_right (by positivity)) (poles n light)
  have y_mem : b * y ∈ v.ball K c := by simpa using add_mem (add_mem rest second) first
  -- The power of `w₀` cancels the terms in `log v w₀`. Compare the terms in `α` and those in `e`.
  have w_mem : (w.coeff 0 ^ m) ^ n ∈ v.ball K (n * (m * log (v (w.coeff 0)))) :=
    pow_mem_ball (pow_mem_ball (mem_ball_log _) m) n
  refine ball_mono ?_ (mul_mem_ball w_mem y_mem)
  calc n * (m * log (v (w.coeff 0))) + c = n * m * (α * β) + (n * m + p * (k + 2) : ℕ) * e := by
        push_cast
        ring
    _ ≤ (4 * N * m - 2 / k) * p * (α * β) + (d * p : ℕ) * e := by grw [hn, hd]
    _ = _ := by
        push_cast
        ring

/-- Jet weight bounds weight, as `t₁, s₁` have the weight `p`. -/
theorem jetFunctions_le_valuesWeightLE :
    jetFunctions K m (x ∘ .inl ∘ some) n ≤ valuesWeightLE 2 x n := by
  have isobaric := isIsobaricBelow_valuesWeightLE 2 x
  simpa using jetFunctions_le (z := x ∘ .inl ∘ some) valuesWeightLE_mono zero_le_one
    (fun l ↦ isobaric _ 0 two_pos)
    fun l ↦ valuesWeightLE_mono (by simp [add_assoc]) (isobaric _ 1 one_lt_two)

/-- **The conclusion of the Witt vanishing theorem fails on a hyperbolic curve of large
characteristic.** This conclusion, a vanishing chain `𝒯`, consists of Witt vectors `t, s, w` in
characteristic `p`, where `w ^ m` is a common denominator of `t`, `s` and `G(t, s)` has a zero of
order `k` along `w = 0`, and of a common zero `π` of the polynomials of degree at most `d` in their
Witt coordinates that vanish enough along `w = 0` (`coneCharts`). Let `G` have total degree at most
`N` and hyperbolic reduction at `p`. Let `160 (m N)³ ≤ k`, `2 k ≤ d`, and let the bound `β` for
`log |w|` be nonnegative. Then `p ≤ k`. -/
theorem vanishingChain_prime_le {G : MvPolynomial (Fin 2) R} {β : ℝ}
    (𝒯 : (coneAtlas N m k G β).VanishingChain 2 1 d)
    (hyperbolic : IsOrbifoldHyperbolic N m ((G.map 𝒯.σ).map WittVector.constantCoeff))
    (hG : G.totalDegree ≤ N) (hk : 160 * (m * N) ^ 3 ≤ k) (hd : 2 * k ≤ d) (hβ : 0 ≤ β) :
    𝒯.p ≤ k := by
  -- Otherwise the numerator `w₀ ^ (m n) y` of the auxiliary function `y` is not zero at `π`,
  -- although the charts of the cone clear its poles.
  by_contra! hp
  have hm := hyperbolic.one_le
  have hN := hyperbolic.pos
  set a := m * N with ha
  have a_pos : 0 < a := mul_pos hm hN
  have le_k : 8 * a ≤ k := by linarith [Nat.le_self_pow three_ne_zero a]
  let z := 𝒯.x ∘ .inl ∘ some
  -- Work modulo `G₀ ^ κ`. The auxiliary function needs `10 a² κ ≤ p`, and the charts need
  -- `8 a p ≤ k κ`. The largest `κ` with the first bound satisfies the second.
  let κ := 𝒯.p / (10 * a ^ 2)
  have κ_pos : 0 < κ := Nat.div_pos (by nlinarith) (by positivity)
  have κ_le : κ ≤ 𝒯.p := Nat.div_le_self ..
  have thick := calc 8 * a * 𝒯.p
    _ ≤ 8 * a * (10 * a ^ 2 * (κ + 1)) := by grw [← Nat.lt_mul_div_succ _ (by positivity)]
    _ ≤ 160 * a ^ 3 * κ := by nlinarith [pow_pos a_pos 3]
    _ ≤ k * κ := by gcongr
  obtain ⟨n, sum_eq⟩ : ∃ n, n + κ = 𝒯.p * (4 * N) := ⟨_, Nat.sub_add_cancel (by nlinarith)⟩
  obtain ⟨y, hy, value_ne : 𝒯.π y ≠ 0, vanishes⟩ :=
    hyperbolic.exists_auxiliaryFunction ((totalDegree_map_le ..).trans hG) κ_pos
      (Nat.mul_div_le ..) sum_eq z 𝒯.π
  -- The numerator has weight `n m + n ≤ n m + (k + 2) p ≤ d p`, as `n ≤ 4 N p` and `8 a ≤ k`.
  let w := (𝒯.x (.inl none)).coeff 0
  have room := calc n * m + 𝒯.p * (k + 2)
    _ ≤ (4 * a + (k + 2)) * 𝒯.p := by nlinarith
    _ ≤ d * 𝒯.p := Nat.mul_le_mul_right _ (by omega)
  have degree_le : n * m + n ≤ d * 𝒯.p := by nlinarith [Nat.le_mul_of_pos_left N hm]
  have mem : (w ^ m) ^ n * y ∈ valuesDegreeLE 2 d 𝒯.x :=
    valuesWeightLE_mono (by simpa using degree_le) <| SetLike.mul_mem_graded
      (SetLike.pow_mem_graded n <| SetLike.pow_mem_graded m <|
        isIsobaricBelow_valuesWeightLE 2 𝒯.x _ 0 two_pos)
      (jetFunctions_le_valuesWeightLE hy)
  -- The saving `κ m ≥ 2 p / k` in the weight is the one that the charts ask for.
  have n_le : n * m ≤ (4 * N * m - 2 / k : ℝ) * 𝒯.p := by
    have le : 2 * 𝒯.p ≤ κ * m * k :=
      calc _ ≤ 8 * a * 𝒯.p := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := by grw [thick, ← hm, mul_one, mul_comm]
    have div_le : (2 * 𝒯.p / k : ℝ) ≤ κ * m :=
      div_le_of_le_mul₀ k.cast_nonneg (by positivity) (mod_cast le)
    rify at sum_eq
    linear_combination m * sum_eq + div_le
  -- So the charts clear the poles of the numerator at every valuation, and the chain makes it
  -- vanish at `π`. But `w₀` is a unit.
  have unit : 𝒯.x (.inl none) * 𝒯.x (.inr ()) = 1 := by simpa using 𝒯.isPoint ()
  have clears (V : BoundedValuation 2 𝒯.x) :
      (coneCharts N m k G β).ClearsPoles 2 d 𝒯.σ 𝒯.x V.v ((w ^ m) ^ n * y) :=
    clearsPoles_coneCharts thick κ_le n_le room hβ hm rfl rfl unit vanishes V.v
  have zero : 𝒯.π ((w ^ m) ^ n * y) = 0 := (𝒯.cleared () 0 _ mem fun V _ ↦ clears V).2 one_pos
  have isUnit : IsUnit w := (IsUnit.of_mul_eq_one _ unit).map WittVector.constantCoeff
  simp [value_ne, (isUnit.map 𝒯.π).ne_zero] at zero

end PlaneModel
