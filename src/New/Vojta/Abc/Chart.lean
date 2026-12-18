import Lib.NumberField.Approximation.Scale
import New.Vojta.Abc.Centre
import New.Vojta.Abc.OrderApproximation
import New.Vojta.AuxiliaryPolynomial.Poles

/-!
# Coordinates `x = c + U ^ k w` adapted to all places

For the proof of abc in `Abc.WittVanishingOnLine`, this file chooses a coordinate at each place of a
number field `F` and bounds the mean denominator of the form `dx ^ D x ^ j` in them, that is,
`f(x) (dx) ^ D` for a general integer polynomial `f` of degree `j`. Let `x ∈ F` have height `h` and
logarithmic radical `rad`, let `c` be the nearer of `0` and `1` at `v`, and call `-log |a|_v` the
order of `a`. If `U` is a uniformiser at a prime of the radical and `k = ord (x - c)`, then
`U ^ (1 - k) dx` is integral in `U` and `w`. We call this factor the *denominator* of `dx`, also for
`k > 1`. Its mean order is about `rad - h`, and for the form `D rad - (D - j) h`; a negative mean
order means a positive mean of `log |·|_v`, that is, large multipliers. The Witt vanishing theorem
takes a short list of charts in few variables, so one number `u` must serve as `U` at all places
where the order `ℓ` of `x - c` is not zero, with `|k| ≤ r` for a fixed `r`. Its order there is about
`|ℓ| / r`, rounded up; where it is no uniformiser, this is an error of mean `O(h / r)`. The poles of
`u` lie at other places, where `U = 1` is taken.

That is all for `F = ℚ`, where `e = 1`, `i = 0` and `a = 0` below. In general only numbers congruent
to elements of a subring `R ⊆ 𝓞 F` modulo an ideal `I` count as integral (`OrderWithModulus`). At a
prime of `I` write `w = a + b` with `a` such a number and `b` as small as `U`. If `U ^ (i + 1) ∈ I`,
with `i < e` for a fixed `e`, the forms of degree `i + 1` in `U` and `b` lie in `I`, and `U ^ i` is
a denominator for `dU` and `dw` (example at `Chart`). Main result:
`Chart.exists_isValidAt_placeAverage_le`, where `D avg δ` pays for `U ^ i`; here `δ_v` is the order
of `I` less that of a uniformiser, if positive (`differentialOrder`), so `0` for `ℚ`. Letters: `s`,
`σ`, `d` are the orders of `U`, of a uniformiser and of `I`; `y ∈ R` is the common value of `a`.
-/

open Function Real NumberField WittVanishing OrderWithModulus

noncomputable section

namespace Abc

variable {F : Type} [Field F] [NumberField F] {r D j : ℕ} {x : F}

/-- A change of coordinate `x = c + U ^ k w` on the line, from `x` to `w`, together with a point `a`
about which `w = a + b` is expanded. A chart records only finitely many choices: the centre `c`, the
exponent `k` with `|k| ≤ r`, a degree `i < e`, whether the scale `U` is `1` or `u`, and whether `a`
is `0` or `y`. The parameters `r` and `e` are bounds (`e` is not a ramification index). The unit `u`
and the number `y` of the field serve all charts and are arguments of `scale`, `coordinate` and
`IsValidAt`. A place may use the chart if `a` and the forms of degree `i + 1` in `U` and `b` are
integral there, that is, congruent to elements of a subring `R` modulo an ideal `I` (`IsValidAt`).

Example with `i = 0`: at a prime that does not divide `I`, with uniformiser `u`, take `U = u`,
`k = ord (x - c)` and `a = 0`; then `U` and the unit `b = w` are integral. Example with `i = 3`: let
`F = ℚ(√2)`, `R = ℤ[4 √2]`, `I = (4)`, `U = √2` and `w = 1 + √2`. Neither `U` nor `w` is congruent
to an element of `R` modulo `4`, but `a = 1` and, for `b = √2`, `U ^ 4 = U ^ 3 b = b ^ 4 = 4` are.
From `d(U ^ 4) = 4 U ^ 3 dU`, in a large characteristic `p`, the denominator of `dU` is `U ^ 3`, a
generator of the different. -/
structure Chart (r e : ℕ) where
  /-- The centre, the number `0` or `1`. -/
  c : Fin 2
  /-- The exponent of the scale `U`, with `|k| ≤ r`. -/
  k : Set.Icc (-r : ℤ) r
  /-- One less than the degree of the forms in `U` and `b`, so that `U ^ i` is a denominator for
  `dU` and `dw`; `0` serves for `ℚ`. -/
  i : Fin e
  /-- Whether the scale `U` is `u`, not `1`. -/
  scaled : Bool
  /-- The factor `0` or `1` in `a = shifted * y`, so that `w` is expanded about `0` or about `y`;
  `0` serves for `ℚ`. -/
  shifted : Fin 2

instance {r e : ℕ} : Fintype (Chart r e) := .ofEquiv _ (proxy_equiv% (Chart r e))

namespace Chart

variable {e : ℕ} (f : Chart r e)

section Ring

variable {A : Type} [CommRing A] (x : A)

/-- The scale `U` of the chart: the unit `u`, or `1`. -/
def scale (u : Aˣ) : Aˣ := bif f.scaled then u else 1

/-- The new coordinate `w = (x - c) / U ^ k`. -/
def coordinate (u : Aˣ) : A := (x - (f.c : ℕ)) * (f.scale u ^ (-f.k.val)).val

/-- The four numbers that must be integral where the chart is used, its local integers: `a`,
`U ^ (i + 1)`, `U ^ i b` and `b ^ (i + 1)`, for `b = w - a`. If they and their derivatives are
integral, so are `U`, `w`, `U ^ i dU` and `U ^ i dw`, by Leibniz's rule, for a unit `i + 1`. -/
def localInteger (a U w : A) : Fin 4 → A :=
  ![a, U ^ (f.i.val + 1), U ^ f.i.val * (w - a), (w - a) ^ (f.i.val + 1)]

end Ring

/-- The exponent `ν` such that `U ^ ν` is a denominator for `dx ^ D x ^ j` in the chart. Put
`t = x - c = U ^ k w`. The form is `(dt / t) ^ D` times a polynomial in `t` with terms of degrees
`D` to `D + j`, whose order in powers of `U` is at least the smaller of `D k` and `(D + j) k`. Each
factor `w dt / t = k w dU / U + dw` has a simple pole unless `k = 0`, and `dU` or `dw` adds `i`. So
`ν = D (i + min |k| 1) - min (D k) ((D + j) k)`, a `poleOrder` in one variable. For `dx` itself
(`D = 1`, `j = 0`), `k ≠ 0` and `i = 0` it is `1 - k`. -/
def poleExponent (D j : ℕ) : ℤ :=
  WittJet.poleOrder (D * (f.i + min f.k.val.natAbs 1)) D (D + j) fun _ : Unit ↦ f.k

/-- The order `-log |U|_v` of the scale at the place `v`. -/
abbrev order (u : Fˣ) (v : Place F) : ℝ := -log (v.abs (f.scale u).val)

/-- The chart can be used for `x` at the place `v`: its local integers are congruent to elements of
`R` modulo the modulus if `v` is a prime, and at most `1` if `v` is infinite. -/
def IsValidAt (R : OrderWithModulus F) (x y : F) (u : Fˣ) (v : Place F) : Prop :=
  ∀ l, R.IsNear 0 (f.localInteger (f.shifted.val * y) (f.scale u).val (f.coordinate x u) l) v

variable {R : OrderWithModulus F} {u : Fˣ}

theorem hasFiniteSupport_order (f : Place F → Chart r e) (u : Fˣ) :
    HasFiniteSupport fun v ↦ (f v).order u v :=
  (hasFiniteSupport_log_abs_apply (fun g : Chart r e ↦ (g.scale u).val) f).neg

/-- In a chart about the centre nearer to `x`, the order of `w` is at least that of `x - c` less `k`
times that of `U`. -/
theorem abs_coordinate_le {v : Place F} (hc : orderAtCentre x v = -log (v.abs (x - (f.c : ℕ)))) :
    v.abs (f.coordinate x u) ≤ exp (-(orderAtCentre x v - f.k.val * f.order u v)) := by
  grw [neg_sub, coordinate, map_mul, le_exp_log (v.abs (x - _)), hc,
    sub_neg_eq_add, exp_add, mul_comm]
  simp [← log_zpow, exp_neg, exp_log, zpow_pos]

/-- In the chart `x = c + U ^ k w` put `w = a + b`, with `a = shifted * y`, and let `U ^ (i + 1)`
lie in the modulus `I` of `R` at `v`. The chart can be used there (`IsValidAt`) if `a` is congruent
to an element of `R` modulo `I`, and `b` is divisible by `U` or lies in `I`. -/
theorem isValidAt_of_abs_le {y : F} {v : Place F}
    (le : R.modulusSize v ≤ (f.i.val + 1) * f.order u v) (near : R.IsNear 0 (f.shifted.val * y) v)
    (b_le : v.abs (f.coordinate x u - f.shifted.val * y) ≤
      exp (-min (f.order u v) (R.modulusSize v))) : f.IsValidAt R x y u v := by
  -- Both `U` and `b` have order at least `κ`, so their forms of degree `i + 1` lie in the modulus.
  set κ := min (f.order u v) (R.modulusSize v)
  have scale_le : v.abs (f.scale u).val ≤ exp (-κ) := by
    grw [show κ ≤ f.order u v from min_le_left .., neg_neg, ← le_exp_log]
  have le_mul : R.modulusSize v ≤ (f.i.val + 1) * κ := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact le_min le (le_mul_of_one_le_left (R.modulusSize_nonneg v) (by simp))
  have form {a b : F} (ha : v.abs a ≤ exp (-κ)) (hb : v.abs b ≤ exp (-κ)) :
      R.IsNear 0 (a ^ f.i.val * b) v := .of_abs_le <|
    calc _ ≤ exp (-κ) ^ (f.i.val + 1) := by grw [map_mul, map_pow, ha, hb, pow_succ]
      _ ≤ _ := by simpa [← exp_nat_mul] using le_mul
  -- The local integers are `a`, `U ^ i U`, `U ^ i b` and `b ^ i b`.
  intro l
  rw [localInteger, pow_succ, pow_succ]
  fin_cases l
  · exact near
  · exact form scale_le scale_le
  · exact form scale_le b_le
  · exact form b_le b_le

/-- **The pole at a place.** Let `x` have the order `ℓ` at its centre `c`, the nearer of `0` and `1`
at the place `v` (`orderAtCentre`), and let `f` be a chart `x = c + U ^ k w` in which `U ^ i` is the
denominator of `dU` and `dw`. Suppose that `U` is a uniformiser and `w` a unit, up to an error `η`:
the order `s` of `U` lies between `0` and `σ + η`, for the order `σ` of a uniformiser, and the order
`ℓ - k s` of `w` between `0` and `η`. Then the denominator `U ^ ν` of `dx ^ D x ^ j`
(`poleExponent`) has the order `ν s ≤ D (i s - ω) + j log⁺ |x| + 2 (D + j) η`, where `ω` is the
order of `dx` (`differentialOrder`). -/
theorem poleExponent_mul_le (v : Place F) {s η : ℝ} (hs : s ∈ Set.Icc 0 (v.valueGroupStep + η))
    (rest : orderAtCentre x v - f.k.val * s ∈ Set.Icc 0 η) :
    f.poleExponent D j * s ≤ D * (f.i.val * s - differentialOrder (orderAtCentre x) v) +
      j * log⁺ (v.abs x) + 2 * (D + j) * η := by
  -- The order `t = k s` of `U ^ k` is within `η` of `ℓ`. So up to the error the simple pole is the
  -- difference `ℓ - ω = min |ℓ| σ`, and the degrees beyond `D` cost the pole `log⁺ |x|` of `x`.
  set ℓ := orderAtCentre x v
  set t := f.k.val * s
  set ω := differentialOrder (orderAtCentre x) v
  have simple_le : min |t| s ≤ ℓ - ω + η := by
    rw [show ℓ - ω = min |ℓ| v.valueGroupStep from sub_sub_cancel .., ← min_add_add_right]
    exact min_le_min (by grind) hs.2
  have le_order : D * ℓ - j * log⁺ (v.abs x) ≤ min (D * ℓ) ((D + j) * ℓ) :=
    le_min (sub_le_self _ (by positivity [posLog_nonneg (x := v.abs x)]))
      (by linear_combination (j : ℝ) * neg_orderAtCentre_le x v)
  calc f.poleExponent D j * s
      ≤ D * (f.i.val * s + min |t| s) + ((D + j) * η - min (D * ℓ) ((D + j) * ℓ)) := by
        -- Read the pole order off `ℓ`. As `s ≥ 0`, it moves into the minimum.
        grw [poleExponent, WittJet.poleOrder_mul_le_add_sum le_self_add hs.1 fun _ ↦ rest]
        simp [t, add_mul, mul_assoc, min_mul_of_nonneg, abs_of_nonneg, hs.1]
    _ ≤ D * (f.i.val * s + (ℓ - ω + η)) + ((D + j) * η - (D * ℓ - j * log⁺ (v.abs x))) := by gcongr
    _ ≤ _ := by linear_combination (j : ℝ) * rest.1.trans rest.2

/-- **The choice of `k`.** Let `σ` and `d` be the orders at `v` of a uniformiser and of the modulus
`I` of `R`. Let the scale `U` have an order `s` between `0` and `σ + η`, for an error `η ≥ 0`, and
let `|ℓ| + d ≤ r s` for the order `ℓ` of `x - c` (`orderAtCentre`). For some `|k| ≤ r` the order
`ℓ - k s` of `w = (x - c) / U ^ k` lies between `0` and `3 η`, and `w` is divisible by `U` or lies
in `I` if `s > σ`, as `exists_isNear_and_abs_sub_le` asks. -/
theorem exists_orderAtCentre_sub_mul_mem_Icc {v : Place F} {s η : ℝ} (hη : 0 ≤ η)
    (s_mem : s ∈ v.valueGroup) (hs : s ∈ Set.Icc 0 (v.valueGroupStep + η))
    (le : |orderAtCentre x v| + R.modulusSize v ≤ r * s) :
    ∃ k : Set.Icc (-r : ℤ) r, orderAtCentre x v - k.val * s ∈ Set.Icc 0 (3 * η) ∧
      (v.valueGroupStep < s → min s (R.modulusSize v) ≤ orderAtCentre x v - k.val * s) := by
  set ℓ := orderAtCentre x v
  set d := R.modulusSize v
  have d_nonneg : 0 ≤ d := R.modulusSize_nonneg v
  obtain rfl | s_pos := hs.1.eq_or_lt
  · -- If `s = 0`, then `ℓ = 0`, and `w` has the order `0`.
    have ℓ_eq : ℓ = 0 := abs_nonpos_iff.1 (by linarith)
    exact ⟨⟨0, by simp⟩, by simpa [ℓ_eq]⟩
  -- Otherwise put `t = s - σ ≤ η` and `κ = min (2 t) d`, and divide `ℓ - κ` by `s`.
  let t := s - v.valueGroupStep
  let κ := min (2 * t) d
  have t_mem : t ∈ v.valueGroup := sub_mem s_mem v.valueGroupStep_mem
  have κ_mem : κ ∈ v.valueGroup :=
    min_rec' (· ∈ v.valueGroup) (v.natCast_mul_mem t_mem 2) (R.modulusSize_mem v)
  have κ_nonneg : 0 ≤ κ := le_min (by linarith [v.valueGroupStep_le s_mem s_pos]) d_nonneg
  have abs_le : |ℓ - κ| ≤ r * s := by
    grw [abs_sub, abs_of_nonneg κ_nonneg, show κ ≤ d from min_le_right .., le]
  obtain ⟨k, (lower : 0 ≤ ℓ - κ - k.val * s), (upper : ℓ - κ - k.val * s ≤ t)⟩ :=
    v.exists_sub_mul_mem_Icc (sub_mem (by simp [ℓ]) κ_mem) s_mem s_pos abs_le
  refine ⟨k, ⟨by linarith, by linarith [show κ ≤ 2 * t from min_le_left .., hs.2]⟩, fun σ_lt ↦ ?_⟩
  -- If `t > 0`, then `t ≥ σ`, and so `2 t ≥ s`.
  have s_le : s ≤ 2 * t := by linarith [v.valueGroupStep_le t_mem (sub_pos.2 σ_lt)]
  linarith [show min s d ≤ κ from min_le_min_right d s_le]

/-- **The choice of `i`.** Let the scale `U` have the order `s` at `v`, and let `U ^ e`, `e > 0`,
lie in the modulus `I` of `R` at `v`. Then for some `i < e` the power `U ^ (i + 1)` lies in `I` at
`v`, and the order `i s` of `U ^ i` is at most `δ`, the order of `I` less that of a uniformiser if
`v ∣ I` and `0` otherwise (`differentialOrder`). -/
theorem exists_mul_le_differentialOrder {v : Place F} {s : ℝ} (he : 0 < e)
    (s_mem : s ∈ v.valueGroup) (le : R.modulusSize v ≤ e * s) :
    ∃ i : Fin e, i.val * s ≤ differentialOrder R.modulusSize v ∧
      R.modulusSize v ≤ (i.val + 1) * s := by
  -- Lower `e` as long as the power stays in `I`.
  induction e, he using Nat.le_induction with
  | base => simpa using ⟨differentialOrder_nonneg (R.modulusSize_nonneg v), by simpa using le⟩
  | succ e _ ih =>
    obtain mem | lt := le_or_gt (R.modulusSize v) (e * s)
    · obtain ⟨i, hi⟩ := ih mem
      exact ⟨i.castSucc, hi⟩
    -- If `U ^ e` is not in `I`, its order is smaller by at least a step.
    refine ⟨.last e, ?_, mod_cast le⟩
    exact (v.le_sub_valueGroupStep (v.natCast_mul_mem s_mem e) (R.modulusSize_mem v) lt).trans
      (sub_le_sub_left (min_le_right ..) _)

/-- **The choice of `a`.** Let the scale `U` have the order `s` at `v`, and let `w` be integral. If
`U` has a larger order than a uniformiser, let `w` be divisible by `U` or lie in the modulus `I` of
`R`. Then `w = a + b` with `a` congruent to an element of `R` modulo `I` and `b` divisible by `U` or
in `I`, as `isValidAt_of_abs_le` asks. Here `a = shifted * y` is `0` or `y`, and the same choice
serves every `y ∈ R` that is congruent to `w` modulo `v` if `v ∣ I`. -/
theorem exists_isNear_and_abs_sub_le {v : Place F} {w : F} {s : ℝ} (integral : v.abs w ≤ 1)
    (divisible : v.valueGroupStep < s → v.abs w ≤ exp (-min s (R.modulusSize v))) :
    ∃ shifted : Fin 2, ∀ y ∈ R.toSubring, (R.modulusSize v ≠ 0 → v.abs (w - y) < 1) →
      R.IsNear 0 (shifted.val * y) v ∧
        v.abs (w - shifted.val * y) ≤ exp (-min s (R.modulusSize v)) := by
  set d := R.modulusSize v
  by_cases small : v.abs w ≤ exp (-min s d)
  · -- If `w` itself is divisible by `U` or lies in `I`, take `a = 0`.
    exact ⟨0, fun y _ _ ↦ ⟨.of_abs_le (by simp [exp_nonneg]), by simpa using small⟩⟩
  -- Otherwise `v ∣ I`, as `w` is integral, and `U` divides a uniformiser, hence `w - y`. Take
  -- `a = y`.
  have d_ne : d ≠ 0 := fun d_eq ↦ small (integral.trans (by simp [d_eq]))
  have s_le : s ≤ v.valueGroupStep := not_lt.1 (mt divisible small)
  refine ⟨1, fun y hy near ↦ ⟨?_, ?_⟩⟩
  · -- The place `v` is a prime, as `d = 0` at infinity, and `y ∈ R` is congruent to itself.
    obtain _ | v := v
    · exact absurd rfl d_ne
    · exact ⟨y, hy, by simp [exp_nonneg]⟩
  · -- The number `w - y` is divisible by a uniformiser.
    grw [show min s d ≤ s from min_le_left .., s_le]
    simpa using v.abs_le_exp_neg_valueGroupStep (near d_ne)

/-- **At each place some valid chart has a small denominator.** At the place `v`, write `ℓ` for the
order of `x` at its centre, `σ` for that of a uniformiser (`0` at infinity) and `d` for that of the
modulus `I` of `R`. Let `q ≥ 0`, the order wanted for the scale, have `|ℓ| + d ≤ r q` and `d ≤ e q`,
with the bounds `r` and `e > 0` of `Chart`. Unless `q = 0`, let the order of `u` exceed `q` by at
most `σ`, or by at most `1` at infinity (`rounded`, as in
`exists_forall_neg_log_abs_sub_mem_Ioc`). Then there is a chart `x = c + U ^ k w`, with the scale
`U = u` or `U = 1`, such that:

* the coordinate `w` is integral at `v`;
* the chart is valid at `v` for every `y ∈ R` that is congruent to `w` modulo `v` if `v ∣ I` (as in
  `exists_mem_logHouseBall_abs_sub_lt_one`);
* the denominator of `dx ^ D x ^ j` has order at most `D (δ - ω) + j log⁺ |x|` plus the rounding
  error `6 (D + j) q`, with `q + 1` for `q` at infinity. Here `δ = d - σ` and `ω = ℓ - σ`, except
  that `δ = 0` if `d = 0` and `ω = 0` if `ℓ = 0` (`differentialOrder`); `ω` is the order of `dx`. -/
theorem exists_isValidAt_poleExponent_mul_order_le (v : Place F) {q : ℝ} (hq : 0 ≤ q) (he : 0 < e)
    (add_le : |orderAtCentre x v| + R.modulusSize v ≤ r * q) (le_mul : R.modulusSize v ≤ e * q)
    (rounded : q ≠ 0 → -log (v.abs u) - q ∈ Set.Ioc 0 (v.valueGroupStep + v.arch)) :
    ∃ f : Chart r e, v.abs (f.coordinate x u) ≤ 1 ∧
      (∀ y ∈ R.toSubring, (R.modulusSize v ≠ 0 → v.abs (f.coordinate x u - y) < 1) →
        f.IsValidAt R x y u v) ∧
      f.poleExponent D j * f.order u v ≤
        D * (differentialOrder R.modulusSize v - differentialOrder (orderAtCentre x) v) +
          j * log⁺ (v.abs x) + 6 * (D + j) * (q + v.arch) := by
  -- Choose `c`, `U`, `k`, `i` and `a` in turn. The rounding error is `η`.
  set ℓ := orderAtCentre x v
  set d := R.modulusSize v
  set σ := v.valueGroupStep
  set δ := differentialOrder R.modulusSize v
  set ω := differentialOrder (orderAtCentre x) v
  set η := q + v.arch
  have η_nonneg : 0 ≤ η := by positivity
  obtain ⟨c, hc⟩ := exists_orderAtCentre_eq x v
  -- The scale `U` is `u`, or `1` if `q = 0`. Its order `s` lies between `q` and `σ + η`.
  let scaled := decide (q ≠ 0)
  let s := -log (v.abs (bif scaled then u else 1).val)
  have ⟨q_le, s_le⟩ : q ≤ s ∧ s ≤ σ + η := by
    by_cases zero : q = 0
    · simpa [s, scaled, zero] using add_nonneg v.valueGroupStep_nonneg η_nonneg
    · have s_eq : s = -log (v.abs u) := by simp [s, scaled, zero]
      constructor <;> linarith [(rounded zero).1, (rounded zero).2]
  have s_mem : s ∈ v.valueGroup := by simp [s]
  obtain ⟨k, rest : ℓ - k.val * s ∈ Set.Icc 0 (3 * η), min_le⟩ :=
    exists_orderAtCentre_sub_mul_mem_Icc η_nonneg s_mem ⟨hq.trans q_le, s_le⟩
      (add_le.trans (by gcongr))
  obtain ⟨i, i_le : i.val * s ≤ δ, power_le : d ≤ (i.val + 1) * s⟩ :=
    exists_mul_le_differentialOrder he s_mem (le_mul.trans (by gcongr))
  let f : Chart r e := { c, k, i, scaled, shifted := 0 }
  have w_le : v.abs (f.coordinate x u) ≤ exp (-(ℓ - k.val * s)) := f.abs_coordinate_le hc
  have integral : v.abs (f.coordinate x u) ≤ 1 := w_le.trans (by simpa using rest.1)
  have divisible (lt : σ < s) : v.abs (f.coordinate x u) ≤ exp (-min s d) := by
    grw [w_le, min_le lt]
  -- The choice of `a` changes neither `U` nor `w`.
  obtain ⟨shifted, splits⟩ := exists_isNear_and_abs_sub_le integral divisible
  refine ⟨{ f with shifted }, integral, fun y hy near ↦ ?_, ?_⟩
  · -- The number `a` is integral, and `b = w - a` is small.
    obtain ⟨a_near, b_le⟩ := splits y hy near
    exact isValidAt_of_abs_le _ power_le a_near b_le
  -- The denominator is the pole times `D` factors `U ^ i`, whatever `a` is chosen.
  calc f.poleExponent D j * s
      ≤ D * (i.val * s - ω) + j * log⁺ (v.abs x) + 2 * (D + j) * (3 * η) :=
        f.poleExponent_mul_le v ⟨hq.trans q_le, by linarith⟩ rest
    _ ≤ D * (δ - ω) + j * log⁺ (v.abs x) + 2 * (D + j) * (3 * η) := by gcongr
    _ = _ := by ring

/-- **Charts whose denominators have mean order about `D (rad + avg δ) - (D - j) h`**, for the form
`dx ^ D x ^ j` and the height `h` and logarithmic radical `rad` of `x ≠ 0, 1`. Here `δ_v` is the
order of the modulus `I` of `R` less that of a uniformiser, if positive (`differentialOrder`). Let
`0 < e ≤ r`, let `μ` be the mean order of `I` and `φ` the constant of Minkowski's theorem for `I`
(`minkowskiThreshold`). There are `y` and `u` of height at most `18 h + 10 φ + 6` and a chart valid
at each place, such that the denominators `U ^ poleExponent` have at most this mean order plus the
rounding error `6 (D + j) (3 h / r + μ / e + 3)`. -/
theorem exists_isValidAt_placeAverage_le (he : 0 < e) (e_le : e ≤ r) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    ∃ (y : F) (u : Fˣ) (f : Place F → Chart r e),
      (∀ l, absLogHeight₁ (![x, y, u] l) ≤ 18 * absLogHeight₁ x + 10 * R.minkowskiThreshold + 6) ∧
      (∀ v, (f v).IsValidAt R x y u v) ∧
      placeAverage (fun v ↦ (f v).poleExponent D j * (f v).order u v) ≤
        D * (logRadical x + placeAverage (differentialOrder R.modulusSize)) -
          (D - j) * absLogHeight₁ x +
          6 * (D + j) * (3 * (absLogHeight₁ x / r) + placeAverage R.modulusSize / e + 3) := by
  -- Take `u` of order about `q = |ℓ| / r + d / e`. The mean of `|ℓ|` is at most `3 h + 1`.
  set h := absLogHeight₁ x
  set φ := R.minkowskiThreshold
  set ℓ := orderAtCentre x
  set d := R.modulusSize
  set δ := differentialOrder d
  have hr : 0 < r := he.trans_le e_le
  have d_nonneg (v) : 0 ≤ d v := R.modulusSize_nonneg v
  have h_nonneg : 0 ≤ h := absLogHeight₁_nonneg x
  have φ_nonneg : 0 ≤ φ := R.minkowskiThreshold_nonneg
  let q (v) := (r : ℝ)⁻¹ * |ℓ v| + (e : ℝ)⁻¹ * d v
  have ℓ_mean : placeAverage (|ℓ ·|) ≤ 3 * h + 1 := placeAverage_abs_orderAtCentre_le hx₀ hx₁
  have mean_le : placeAverage q ≤ 3 * (h / r) + placeAverage d / e + 1 :=
    calc _ ≤ (r : ℝ)⁻¹ * (3 * h + 1) + (e : ℝ)⁻¹ * placeAverage d := by
          grw [placeAverage_add, placeAverage_const_mul, placeAverage_const_mul, ℓ_mean]
      _ ≤ _ := by linear_combination Nat.cast_inv_le_one (α := ℝ) r
  -- The orders `q` are at most `|ℓ| + d`, which lies in the value groups and has mean at most
  -- `3 h + 1 + avg d`.
  have q_mem (v) : q v ∈ Set.Icc 0 (|ℓ v| + d v) := by
    refine ⟨by positivity [d_nonneg v], add_le_add ?_ ?_⟩ <;>
      exact mul_le_of_le_one_left (by positivity [d_nonneg v]) (Nat.cast_inv_le_one _)
  obtain ⟨u, height_u, rounded⟩ : ∃ u : Fˣ,
      absLogHeight₁ u.val ≤ 6 * placeAverage (fun v ↦ |ℓ v| + d v) + 10 * logDegreeRootDiscr F ∧
      ∀ v, q v ≠ 0 → -log (v.abs u) - q v ∈ Set.Ioc 0 (v.valueGroupStep + v.arch) :=
    exists_forall_neg_log_abs_sub_mem_Ioc (by fun_prop)
      (fun v ↦ add_mem (by simp [ℓ]) (R.modulusSize_mem v)) q_mem
  replace height_u : absLogHeight₁ u.val ≤ 18 * h + 10 * φ + 6 := by
    grw [height_u, placeAverage_add, ℓ_mean]
    linarith [show φ = logDegreeRootDiscr F + placeAverage d from rfl, placeAverage_nonneg d_nonneg]
  -- Choose a chart at each place, and then the point `y` of expansion.
  have add_le (v) : |ℓ v| + d v ≤ r * q v := by
    have d_nonneg := d_nonneg v
    rw [← inv_mul_le_iff₀ (by positivity), mul_add]
    unfold q
    gcongr
  have le_mul (v) : d v ≤ e * q v :=
    (inv_mul_le_iff₀ (by positivity)).1 (le_add_of_nonneg_left (by positivity))
  choose f integral valid pole_le using fun v ↦
    exists_isValidAt_poleExponent_mul_order_le v (q_mem v).1 he (add_le v) (le_mul v) (rounded v)
  obtain ⟨y, ⟨mem, house_le⟩, near⟩ : ∃ y ∈ R.logHouseBall φ,
      ∀ v, d v ≠ 0 → v.abs ((f v).coordinate x u - y) < 1 :=
    R.exists_mem_logHouseBall_abs_sub_lt_one integral
  have height_y : absLogHeight₁ (y : F) ≤ φ :=
    absLogHeight₁_le_of_house_le y.isIntegral_coe φ_nonneg house_le
  have heights (l) : absLogHeight₁ (![x, y, u] l) ≤ 18 * h + 10 * φ + 6 := by
    fin_cases l
    · exact show h ≤ _ by linarith
    · exact height_y.trans (by linarith)
    · exact height_u
  refine ⟨y, u, f, heights, fun v ↦ valid v y mem (near v), ?_⟩
  -- Average the bounds for the denominators. The mean order of `dx` is at least `h - rad - 1`.
  have finite_order := hasFiniteSupport_order f u
  let ω := differentialOrder ℓ
  calc placeAverage (fun v ↦ (f v).poleExponent D j * (f v).order u v)
      ≤ placeAverage fun v ↦
          D * (δ v - ω v) + j * log⁺ (v.abs x) + 6 * (D + j) * (q v + v.arch) :=
        placeAverage_mono pole_le
    _ = D * (placeAverage δ - placeAverage ω) + j * h + 6 * (D + j) * (placeAverage q + 1) := by
        -- The mean is linear.
        rw [placeAverage_add, placeAverage_add, placeAverage_const_mul, placeAverage_const_mul,
          placeAverage_const_mul, placeAverage_sub, placeAverage_add, placeAverage_arch,
          ← absLogHeight₁_eq_placeAverage]
    _ ≤ D * (placeAverage δ - (h - logRadical x - 1)) + j * h +
          6 * (D + j) * (3 * (h / r) + placeAverage d / e + 1 + 1) := by
        grw [mean_le, le_placeAverage_differentialOrder hx₀ hx₁]
    _ ≤ _ := by linarith [D.cast_nonneg (α := ℝ), j.cast_nonneg (α := ℝ)]

end Chart

end Abc
