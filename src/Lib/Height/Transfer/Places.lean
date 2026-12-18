import Lib.GeometricField.Duality
import Lib.Height.Transfer.Close
import Lib.Height.Transfer.Generic
import Lib.NumberField.Place.Degree

/-!
# The transfer theorem between places

This file deduces a bound for the degree of a function of the places of `ℚ̄` from the same kind of
bound over `Ω`, the algebraic closure of `ℂ(t)`. *Small* means of degree and height bounded by a
given term of the fast growing sequence `Size.𝒮`; *level* `s` refers to the term `𝒮 s`. A
point `y` over `ℚ̄` and a point `x` over `Ω` have the *same relations* if the same small integer
polynomials vanish at both. Places `w` of `ℚ̄` and `v` of `Ω` are *`ε`-close* if each *small
fraction*, a quotient of two such polynomials, has the same absolute value at `y` and at `x` up to a
factor `exp ε`.

Let `α` be a real function of `w`. Suppose that at each such `x` some function of degree at most
zero (`PlaceSystem.DegreeLE`) lies above the values of `α` at close places. Then `α` has Arakelov
degree at most a small multiple of a large bound for the height of `y`
(`arakelovDegreeLE_of_degreeLE`). In the proof `y` is a general point of a small variety, and `x`
its generic point. A multiple of `α` is approximated by a minimum of maxima of `log |q|` over small
functions `q`. This is a difference of two hyperplane divisors, to which
`absLogHeight_le_of_isNonnegOnMovableCurves` applies.
`New.Curves.CanonicalClass.NumberField.KappaBound` uses the result.

Reference: Ben Yaacov, Hrushovski, Globally valued function fields: existential closure, 2022, Thm
2.1 and Cor. 10.10.
-/

open Real Set Size Height NumberField AbsoluteValue GeometricField FunctionField
open scoped Pointwise

namespace Size

variable {ι : Type} [Fintype ι] {s : ℕ}

/-! ### Points in the plane -/

/-- A minimax lemma in the plane. Let finitely many points `(y m, z m)` be given, such that no line
of negative slope through the origin lies strictly above all of them. Then the segment from one of
them to another, not further left, meets the closed positive quadrant. -/
theorem exists_segment_meets_quadrant {M : Type*} [Finite M] {y z : M → ℝ}
    (above : ∀ c > 0, ∃ m, 0 ≤ c * y m + z m) :
    ∃ m n, y n ≤ y m ∧ ∃ t ∈ Icc (0 : ℝ) 1,
      0 ≤ y n + t * (y m - y n) ∧ 0 ≤ z n + t * (z m - z n) := by
  -- Suppose not. Then no point lies in the quadrant.
  by_contra! miss
  have below (m) (hm : 0 ≤ y m) : z m < 0 := by simpa using miss m m le_rfl 0 (by simp) (by simpa)
  -- The line `c y + z = 0` lies above the points on the left if `c` exceeds their slopes, and above
  -- those on the right if `c` is less than theirs. The first slopes, and `0`, are below the second.
  let lower := insert 0 ((fun n ↦ z n / -y n) '' {n | y n < 0})
  let upper := (fun m ↦ -z m / y m) '' {m | 0 < y m}
  have lt : ∀ a ∈ lower, ∀ b ∈ upper, a < b := by
    rintro _ (rfl | ⟨n, neg : y n < 0, rfl⟩) _ ⟨m, pos : 0 < y m, rfl⟩
    · exact div_pos (neg_pos.2 (below m pos.le)) pos
    -- The segment from `n` to `m` crosses the vertical axis below the origin, at a positive
    -- multiple of the difference of the slopes.
    have apart : 0 < y m - y n := by linarith
    let t := -y n / (y m - y n)
    have t_pos : 0 < t := div_pos (neg_pos.2 neg) apart
    refine sub_neg.1 (neg_of_mul_neg_right (a := t * y m) ?_ (by positivity))
    calc t * y m * (z n / -y n - -z m / y m) = z n + t * (z m - z n) := by
          unfold t
          field [neg.ne]
      _ < 0 := miss m n (by linarith) t ⟨t_pos.le, (div_le_one apart).2 (by linarith)⟩
          (by simp [t, apart.ne'])
  -- A slope `c` in between gives a line strictly above all points.
  obtain ⟨c, lower_lt, lt_upper⟩ := (toFinite lower).exists_between' (toFinite upper) lt
  obtain ⟨m, le⟩ := above c (lower_lt 0 (mem_insert ..))
  obtain neg | zero | pos := lt_trichotomy (y m) 0
  · linarith [(div_lt_iff₀ (neg_pos.2 neg)).1 (lower_lt _ (.inr ⟨m, neg, rfl⟩))]
  · simp [zero, (below m zero.ge).not_ge] at le
  · linarith [(lt_div_iff₀ pos).1 (lt_upper _ ⟨m, pos, rfl⟩)]

/-! ### Small functions

A function on a variety has *level* `r` if it has an equation of degree and logarithmic height at
most `𝒮 r` over the transcendence basis. The coordinates of the variety have level `r` if each of
them has and there are at most `𝒮 r` of them.
-/

section Functions

variable {F L : Type} [Field F] [Field L] [Algebra F L] {r : ℕ}
  {X : AffineModel F L ι} {z : Specialization L F}

/-- The sets of functions of bounded size have a common multiple of bounded size, for the product of
sets. *Level* `r` means an equation of degree and logarithmic height at most `𝒮 r`, a term of the
fast growing sequence. Let the variety have at most `𝒮 r` coordinates, of level `r` (`hX`).
There is a set `P`
of functions such that each set `U` of functions of level `r` with a nonzero member has a cofactor
`C`, with `U * C = P`. So `max |U| = max |P| / max |C|` for every absolute value. Both `P` and `C`
contain `1` and have level `r + 40`; the offset pays for a long product and one quotient. -/
theorem exists_common_multiple (hX : X.IsSmallModel 𝒮 r) :
    ∃ P ⊆ X.smallFunctions 𝒮 (r + 40), 1 ∈ P ∧ ∀ U ⊆ X.smallFunctions 𝒮 r, (∃ f ∈ U, f ≠ 0) →
      ∃ C ⊆ X.smallFunctions 𝒮 (r + 40), 1 ∈ C ∧ U * C = P := by
  -- There are few such sets, so products of one member of each are small.
  classical
  have finite : (X.smallFunctions 𝒮 r).Finite := X.finite_smallFunctions
  obtain ⟨𝒰, eq⟩ := (finite.powerset.sep fun U ↦ ∃ f ∈ U, f ≠ 0).exists_finset_coe
  have few : 𝒰.card ≤ 𝒮.dim (r + 10) := by
    grw [← ncard_coe_finset, eq, ncard_le_ncard (sep_subset ..) finite.powerset,
      ncard_powerset _ finite]
    small [absorbs_id, hX.ncard_le absorbs_id subset_rfl le_rfl]
  have product {I} (hI : I ⊆ 𝒰) : ∏ U ∈ I, U ⊆ X.smallFunctions 𝒮 (r + 21) := fun _ hp ↦ by
    obtain ⟨f, hf, rfl⟩ := (mem_finsetProd ..).1 hp
    exact prod_mem_smallPolyRoots ((Finset.card_le_card hI).trans few)
      fun U hU ↦ mem_smallPolyRoots_of_le ((eq.le (hI hU)).1 (hf hU)) le_self_add
  -- Divide these products by all functions of their level, so that `1` is among the quotients.
  let R (I : Finset (Set L)) := (∏ U ∈ I, U) / X.smallFunctions 𝒮 (r + 21)
  have subset {I} (hI : I ⊆ 𝒰) : R I ⊆ X.smallFunctions 𝒮 (r + 40) :=
    div_subset_iff.2 fun _ hp _ hc ↦ by small [product hI hp, hc]
  have one {I} (hI : I ⊆ 𝒰) : 1 ∈ R I := by
    choose! f hf ne using fun U (hU : U ∈ I) ↦ (eq.le (hI hU)).2
    have chosen : ∏ U ∈ I, f U ∈ ∏ U ∈ I, U := finsetProd_mem_finsetProd _ _ _ hf
    exact ⟨_, chosen, _, product hI chosen, div_self (Finset.prod_ne_zero_iff.2 ne)⟩
  -- Take all sets for `P`, and all but `U` for its cofactor.
  refine ⟨R 𝒰, subset le_rfl, one le_rfl, fun U small ne ↦
    ⟨R (𝒰.erase U), subset (𝒰.erase_subset U), one (𝒰.erase_subset U), ?_⟩⟩
  rw [← mul_div_assoc, 𝒰.mul_prod_erase (fun U ↦ U) (eq.ge ⟨small, ne⟩)]

section Between

variable (tame : X.IsGenericAtLevel 𝒮 r (r + 1140) z) (level : s < r) (χ : L →+* Ω)
include tame level

/-- A general point and the generic point satisfy the same small integer equations. -/
theorem sameSmallRelationsAt_pairs : SameSmallRelationsAt 𝒮 (pairs (z ∘ X.x) (χ ∘ X.x)) s :=
  have generic : z.IsGenericUpTo (𝒮 (s + 1)) (range X.x) :=
    tame.isGenericUpTo (range_subset_iff.2 tame.x_mem)
  ⟨absorbs_id, finite_range _, by
    simpa [pairs, graphOn, ← range_comp'] using (sameSmallRelations_image_prodMap_iff
      (RingHom.id F).injective χ.injective).2 generic.sameSmallRelations.swap⟩

variable {w : AbsoluteValue F ℝ} (hw : w.IsPlace) {v : GeometricField.Place}
include hw

/-- A test for closeness of places that reads functions on a variety instead of fractions in the
coordinates. *Level* `r` means an equation of degree and logarithmic height at most `𝒮 r`. Let the
coordinates have level `r`, let all functions of level `r + 1140` (the margin of the transfer
theorem below) be defined at the point `z`, and let `χ` embed the function field in `Ω`. If
`log |χ f|_v - log |f(z)|_w < ε` for all `f ≠ 0` of level `r + 30`, then the places `w` and `v` are
`ε`-close on the coordinates at each level `s < r` (`IsClose`). -/
theorem isClose_of_log_sub_lt {ε : ℝ}
    (near : ∀ f ∈ X.smallFunctions 𝒮 (r + 30) \ {0}, log (v.abs (χ f)) - log (w (z f)) < ε) :
    IsClose s ε (pairs (z ∘ X.x) (χ ∘ X.x)) w v.abs :=
  have usual : w.IsNontrivial ∧ (IsNonarchimedean w ∨ w 2 = 2) := by
    obtain τ | padic := hw
    · exact ⟨⟨2, by simp [map_ofNat, ← map_ne_zero τ]⟩, .inr (by simp [map_ofNat])⟩
    · exact ⟨padic.isNontrivial, .inl padic.isNonarchimedean⟩
  have alike := sameSmallRelationsAt_pairs tame level χ
  { alike with
    -- Take `f = 1`.
    pos := by simpa using near 1 ⟨one_mem_smallPolyRoots, one_ne_zero⟩
    nontrivial := ⟨usual.1, v.isNontrivial⟩
    isNonarchimedean_or_map_two := ⟨usual.2, .inl v.isNonarchimedean⟩
    trivial_on_nat := .inr fun _ hm ↦ v.abs_natCast (mod_cast hm)
    le {a b} same := by
      -- Two corresponding fractions are `z f` and `χ f` for a quotient `f` of small polynomials in
      -- the coordinates, as `z` respects such quotients.
      have coordinates : range X.x ⊆ X.smallFunctions 𝒮 r := range_subset_iff.2 tame.x_mem
      have fractions : smallFractions (𝒮 s) (pairs (z ∘ X.x) (χ ∘ X.x)) =
          (fun f ↦ (z f, χ f)) '' smallFractions (𝒮 s) (range X.x) :=
        (tame.isGenericUpTo coordinates).smallFractions_pairs χ
      obtain ⟨f, hf, ⟨⟩⟩ : ∃ f ∈ smallFractions (𝒮 s) (range X.x), (z f, χ f) = (a, b) :=
        fractions.le (same alike)
      have small : f ∈ X.smallFunctions 𝒮 (r + 30) := mem_smallPolyRoots_of_subset_smallPolyRoots
        absorbs_id (mem_smallPolyRoots_of_mem_smallFractions hf) coordinates
      -- Unless `f = 0`, take the exponential of the hypothesis.
      obtain rfl | ne := eq_or_ne f 0
      · simp
      calc v.abs (χ f) ≤ exp (log (v.abs (χ f))) := le_exp_log _
        _ ≤ exp (ε + log (w (z f))) := by grw [sub_lt_iff_lt_add.1 (near f ⟨small, ne⟩)]
        _ = exp ε * w (z f) := by rw [exp_add, exp_log (w.pos (tame.map_ne_zero small ne))] }

/-- Some function of bounded size is small at a place `w` of the point `z` and large at a place `v`
of the generic point, which `χ` embeds in `Ω = ℂ(t)^alg`. *Level* `r` means an equation of degree
and logarithmic height at most `𝒮 r`, a term of the fast growing sequence; offsets only count
operations. Let the coordinates have level `r`, let all functions of level `r + 1140` be defined at
`z`, and fix `s < r`. Let `e` bound `|log |g(z)|_w|` for all `g` of level `r + 30`, with
`log 0 = 0`. Suppose that `c γ < α + 𝒮 (r + 63) * ε` whenever `c > 0` and `|·|_v ^ c` agrees with
`|·|_w` up to `exp ε` on the fractions of level `s` in the coordinates (`IsClose`). Then some `f`
of level `r + 90` has `|f(z)|_w ≤ exp (α + 2 e)` and `exp γ ≤ |χ f|_v`. -/
theorem exists_mem_smallFunctions_separating {α γ e : ℝ}
    (bound : ∀ g ∈ X.smallFunctions 𝒮 (r + 30), |log (w (z g))| ≤ e)
    (below : ∀ {c} (hc : 0 < c) ε,
      IsClose s ε (pairs (z ∘ X.x) (χ ∘ X.x)) w (v.rpow hc).abs → c * γ < α + 𝒮 (r + 63) * ε) :
    ∃ f ∈ X.smallFunctions 𝒮 (r + 90), w (z f) ≤ exp (α + 2 * e) ∧ exp γ ≤ v.abs (χ f) := by
  -- The logarithms `u` and `x` of the sizes of the nonzero small functions `M` measure how close
  -- `w` is to a power of `v`. We look for `f = g ^ a * h ^ (N - a)` with `g` and `h` in `M`.
  let M := X.smallFunctions 𝒮 (r + 30) \ {0}
  have : Finite M := X.finite_smallFunctions.sdiff.to_subtype
  have small (g : M) : g.1 ∈ X.smallFunctions 𝒮 (r + 30) := g.prop.left
  have ne (g : M) : g.1 ≠ 0 := g.prop.right
  set N := 𝒮 (r + 63)
  have N_pos : (0 : ℝ) < N := 𝒮.cast_pos _
  let u (f : L) := log (v.abs (χ f))
  let x (f : L) := log (w (z f))
  have above : ∀ c > 0, ∃ g : M, 0 ≤ c * (N * u g - γ) + (α - N * x g) := by
    -- Otherwise the places are `ε`-close for the `ε` with `c γ = α + N ε`.
    intro c hc
    by_contra! near
    have close : IsClose s ((c * γ - α) / N) (pairs (z ∘ X.x) (χ ∘ X.x)) w (v.rpow hc).abs :=
      isClose_of_log_sub_lt tame level χ hw fun g hg ↦ by
        rw [v.log_abs_rpow, lt_div_iff₀' N_pos]
        linarith [near ⟨g, hg⟩]
    simpa [mul_div_cancel₀ _ N_pos.ne'] using below hc _ close
  -- So a real exponent `a = N t` would do. Rounding it up raises `u`, and `x` by at most `2 e`.
  obtain ⟨g, h, le, t, ⟨t_nonneg, t_le⟩, γ_le, le_α⟩ := exists_segment_meets_quadrant above
  let a := ⌈N * t⌉₊
  have a_le : a ≤ N := Nat.ceil_le.2 (mul_le_of_le_one_right N_pos.le t_le)
  have u_rounding : 0 ≤ (a - N * t) * (u g - u h) :=
    mul_nonneg (sub_nonneg.2 (Nat.le_ceil _)) (by simpa [N_pos] using le)
  have x_rounding : (a - N * t) * (x g - x h) ≤ 2 * e := by
    grw [le_abs_self (_ * (x g - _)), abs_mul, Nat.abs_ceil_sub_le (by positivity), abs_sub]
    linarith [bound g (small g), bound h (small h)]
  -- The product is small, and its logarithmic sizes are linear in the exponents.
  let f : L := g ^ a * h ^ (N - a)
  have power (g : M) {b} (le : b ≤ 𝒮 (r + 63)) : g.1 ^ b ∈ X.smallFunctions 𝒮 (r + 79) := by
    small [small g]
  have u_eq : u f = a * u g + (N - a) * u h := by simp [f, u, log_mul, ne, a_le]
  have x_eq : x f = a * x g + (N - a) * x h := by
    simp [f, x, tame.map_mul (power g a_le) (power h (N.sub_le a)), tame.map_pow (small _), log_mul,
      tame.map_ne_zero (small _) (ne _), a_le]
  exact ⟨f, by small [power g a_le, power h (N.sub_le a)], le_exp_of_log_le (by linarith),
    (le_log_iff_exp_le (by simp [f, ne])).1 (by linarith)⟩

end Between

/-! ### The transfer -/

variable [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]

/-- Let `F` be an algebraic closure of `ℚ`, and let the members of `S ⊆ F` have absolute logarithmic
height at most `H ≥ 1`. Take at most `𝒮 (t + 10)` numbers `c i`, each a root of a nonzero polynomial
built from `S` with degree and height bounded by `𝒮 t` (`smallPolyRoots`). Then the function
`∑ |log |c i|_w|` of the place `w` has Arakelov degree at most `𝒮 (t + 12) * H` (`DegreeLE`). Here
`𝒮` is the fast growing sequence, and the offsets only count operations. -/
theorem degreeLE_sum_abs_log {t} {κ : Type*} [Fintype κ]
    (card : Fintype.card κ ≤ 𝒮 (t + 10)) {S} {c : κ → F} (root : ∀ i, c i ∈ smallPolyRoots (𝒮 t) S)
    {H : ℝ} (one_le : 1 ≤ H) (low : ∀ a ∈ S, absLogHeight₁ a ≤ H) :
    arithmeticPlaces.DegreeLE (fun w ↦ ∑ i, |log (w (c i))|) (𝒮 (t + 12) * H) := by
  -- The function `|log |c i||` has degree at most twice the height of `c i`.
  refine .trans_le (a := ∑ i, 2 * absLogHeight₁ (c i))
    (.sum (fun _ ↦ degreeLE_abs_log (Algebra.IsAlgebraic.isAlgebraic _)) _) ?_
  grw [← Finset.mul_sum,
    sum_absLogHeight₁_le_mul_of_mem_smallPolyRoots absorbs_id card root one_le low,
    ← mul_assoc]
  gcongr
  small

open CartierBDivisor in
/-- A degree inequality over function fields gives one over number fields. *Level* `r` means an
integer equation of degree and logarithmic height at most `𝒮 r` over the transcendence basis. Let
there be at most `𝒮 r` coordinates, of level `r`, and let
all functions of level `r + 1050` be defined at the
algebraic point `z`, with coordinates `y`. Let a real number `a w` be given for each place `w` of
`F`, and let `U w` be the set of the `f` of level `r` with `log |f(z)|_w ≤ a w`. For an embedding
`χ` of the function field in `Ω`, the algebraic closure of `ℂ(t)`, consider the divisor
`μ v = min_w max_{f ∈ U w} log |χ f|_v` on the places `v` of `Ω`. If for each `χ` some divisor `ψ`
of degree `≥ 0` is at most `μ`, then `-a` has Arakelov degree at most `2 h(1, y) + 𝒮 (r + 821)`, the
error of the transfer theorem at level `r + 50`. -/
theorem arakelovDegreeLE_neg_of_le_minimax (tame : X.IsGenericAtLevel 𝒮 r (r + 1050) z)
    {a : AbsoluteValue F ℝ → ℝ}
    (geometric : ∀ χ : L →+* Ω, ∃ ψ, (places ℂ).DegreeGE ψ 0 ∧ ∀ v w, w.IsPlace →
      ∃ f ∈ X.smallFunctions 𝒮 r, w (z f) ≤ exp (a w) ∧ exp (ψ v) ≤ v.abs (χ f)) :
    arithmeticPlaces.DegreeLE (-a ·) (2 * affineAbsLogHeight (z ∘ X.x) + 𝒮 (r + 821)) := by
  -- Each place `w` cuts out a set `U w` of functions. Any embedding shows a nonzero member, so
  -- `U w` has a cofactor `C w` in the common multiple `P`.
  have := Algebra.IsAlgebraic.countable_of_rat F
  have := X.fg
  let U (w : AbsoluteValue F ℝ) := {f ∈ X.smallFunctions 𝒮 r | w (z f) ≤ exp (a w)}
  have ne (w) (hw : w.IsPlace) : ∃ f ∈ U w, f ≠ 0 := by
    have := Algebra.charZero_of_charZero F L
    have := Algebra.EssFiniteType.countable F L
    obtain ⟨χ⟩ := Complex.nonempty_ringHom_of_countable L
    obtain ⟨ψ, -, large⟩ := geometric ((algebraMap ℂ Ω).comp χ)
    obtain ⟨f, small, le, f_large⟩ := large (Classical.arbitrary _) w hw
    exact ⟨f, ⟨small, le⟩, by simpa using (exp_pos _).trans_le f_large⟩
  obtain ⟨P, P_small, P_one, cofactor⟩ := exists_common_multiple tame.toIsSmallModel
  choose C C_small C_one (split : ∀ w hw, U w * C w hw = P) using
    fun w hw ↦ cofactor (U w) (sep_subset ..) (ne w hw)
  -- So `μ = log ‖P‖ - log ‖Q‖`, where `Q` is the union of the cofactors.
  let Q := ⋃ w, ⋃ hw, C w hw
  have Q_small : Q ⊆ X.smallFunctions 𝒮 (r + 40) := iUnion₂_subset C_small
  have : Fintype P := (X.finite_smallFunctions.subset P_small).fintype
  have : Fintype Q := (X.finite_smallFunctions.subset Q_small).fintype
  let p₁ : P := ⟨1, P_one⟩
  let q₁ : Q := ⟨1, mem_iUnion₂_of_mem (.infinite (Classical.arbitrary _)) (C_one ..)⟩
  -- A function `ψ` below `μ` lies below `[P] - [Q]`. Indeed, at a place of `Ω` the largest member
  -- `q` of `Q` lies in some `C w`, and `q` times a large member `f` of `U w` lies in `P`.
  let D (R : Set L) [Fintype R] := hyperplaneDivisor F ((↑) : R → L)
  have curves : (D P - D Q).IsNonnegOnMovableCurves := by
    refine isNonnegOnMovableCurves_of_degreeGE fun χ ρ (ρ_eq : ∀ v f, v.abs (χ f) = (ρ v).1 f) ↦ ?_
    obtain ⟨ψ, degree, large⟩ := geometric χ
    refine degree.of_le fun v _ ↦ neg_le_neg (show ψ v ≤ D P (ρ v) - D Q (ρ v) from ?_)
    have : Nonempty Q := ⟨q₁⟩
    obtain ⟨q, largest⟩ := exists_eq_maxValue (ρ v).1 ((↑) : Q → L)
    obtain ⟨w, hw, hq : q.1 ∈ C w hw⟩ := mem_iUnion₂.1 q.2
    obtain ⟨f, small, f_le, f_large : exp (ψ v) ≤ v.abs (χ f)⟩ := large v w hw
    have q_eq : exp (D Q (ρ v)) = (ρ v).1 q := by
      rw [exp_hyperplaneDivisor_apply (Function.ne_iff.2 ⟨q₁, one_ne_zero⟩), largest]
    have mem : f * q ∈ P := (split w hw).le (mul_mem_mul ⟨small, f_le⟩ hq)
    have product := calc exp (ψ v + D Q (ρ v))
      _ ≤ (ρ v).1 (f * q) := by grw [exp_add, f_large, ρ_eq, q_eq, map_mul, NNReal.coe_mul]
      _ ≤ exp (D P (ρ v)) := mem_sections_hyperplaneDivisor (x := ((↑) : P → L)) ⟨_, mem⟩ _
    linarith [exp_le_exp.1 product]
  -- The transfer theorem bounds `h(Q) - h(P)` at `z`, the degree of `log ‖Q‖ - log ‖P‖`.
  have transfer : absLogHeight (fun q : Q ↦ z q) ≤ absLogHeight (fun p : P ↦ z p) +
      2 * affineAbsLogHeight (z ∘ X.x) + 𝒮 (r + 821) * 1 :=
    absLogHeight_le_of_isNonnegOnMovableCurves (S_one := ⟨p₁, rfl⟩) (T_one := ⟨q₁, rfl⟩)
      curves (hS := fun p ↦ by small [P_small p.2]) (hT := fun q ↦ by small [Q_small q.2])
      le_rfl (by simp) (tame.mono le_self_add)
  have degree : arithmeticPlaces.DegreeLE
      (fun w ↦ log (⨆ q : Q, w (z q)) - log (⨆ p : P, w (z p)))
      (absLogHeight (fun q : Q ↦ z q) - absLogHeight fun p : P ↦ z p) := by
    have height (R : Set L) [Fintype R] := hasDegree_log_iSup (x := fun f : R ↦ z f)
      fun _ _ ↦ Algebra.IsIntegral.isIntegral _
    exact (height Q).upper.add (height P).lower
  refine (degree.trans_le (by linarith)).of_le fun w hw ↦ ?_
  -- This function is at least `-a`, as each member of `P` is one of `U w` times one of `Q`.
  have P_le (p : P) : w (z p) ≤ exp (a w + log (⨆ q : Q, w (z q))) := by
    obtain ⟨f, ⟨small, le⟩, q, hq, eq : f * q = p⟩ := (split w hw).ge p.2
    replace hq : q ∈ Q := mem_iUnion₂_of_mem hw hq
    calc w (z p) = w (z f) * w (z q) := by rw [← eq, tame.map_mul small (Q_small hq), map_mul]
      _ ≤ exp (a w) * ⨆ q : Q, w (z q) := by grw [le, ← Finite.le_ciSup _ (⟨q, hq⟩ : Q)]
      _ ≤ _ := by grw [exp_add, ← le_exp_log]
  have one_le : 1 ≤ ⨆ p : P, w (z p) := Finite.le_ciSup_of_le p₁ (by simp [p₁])
  have log_le : log (⨆ p : P, w (z p)) ≤ a w + log (⨆ q : Q, w (z q)) :=
    (log_le_iff_le_exp (by linarith)).2 (Real.iSup_le P_le (exp_nonneg _))
  linarith

end Functions

/-- **The transfer theorem between places**: an inequality for degrees passes from `Ω`, the
algebraic closure of `ℂ(t)`, to `ℚ̄`. Let `𝒮 s` be a term of the fast growing sequence. Let `y` be
an algebraic point with at most `𝒮 s` coordinates, of heights at most a large number `H`, and let
`α` be a real function of the places `w` of `F = ℚ̄`. Consider the points `x` over `Ω` that solve
the same integer equations as `y` of degree and logarithmic height at most `𝒮 s`; the set
`pairs y x` matches their coordinates. Suppose (`geometric`) that each `x` has a function `ψ` of the
places `v` of `Ω`, of degree `≤ 0` as a divisor, with `α w ≤ ψ v + 𝒮 s * ε` whenever `w` at `y` and
`v` at `x` agree up to the factor `exp ε` (`IsClose`). Then `α`, as an Arakelov divisor, has degree
at most `H / 𝒮 s`. -/
theorem arakelovDegreeLE_of_degreeLE {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    [Algebra.IsAlgebraic ℚ F] (card : Fintype.card ι ≤ 𝒮 s) {y : ι → F}
    {H : ℝ} (large : 𝒮 (𝒮 (s + 30)) ≤ H) (low : ∀ i, absLogHeight₁ (y i) ≤ H)
    {α : AbsoluteValue F ℝ → ℝ}
    (geometric : ∀ x : ι → Ω, SameSmallRelationsAt 𝒮 (pairs y x) s →
      ∃ ψ : GeometricField.Place → ℝ, (places ℂ).DegreeLE ψ 0 ∧
        ∀ w : AbsoluteValue F ℝ, w.IsPlace → ∀ (v : GeometricField.Place) (ε : ℝ),
          IsClose s ε (pairs y x) w v.abs → α w ≤ ψ v + 𝒮 s * ε) :
    arithmeticPlaces.DegreeLE α (H / 𝒮 s) := by
  -- The point is a general point `z` of a variety `X` of some level `r`. The margin
  -- `1140 = 90 + 1050` is that of the last theorem for functions of level `r + 90`.
  obtain ⟨r, ⟨le_r : s + 1 ≤ r, r_le : r ≤ s + 1 + 1260 * Nat.card ι⟩, L, _, _, X, z,
      tame : X.IsGenericAtLevel 𝒮 r (r + 1140) z, rfl, -⟩ :=
    AffineModel.exists_isGenericAtLevel_comp_eq F absorbs_id (s := s + 1)
      (by simpa using by small [absorbs_id]) 1140 y
  set y := z ∘ X.x
  -- Each bound `2 E w - n α w` cuts out a set of functions, where `E` is the sum of the `|log |g||`
  -- over the small functions `g`. Transfer the least of the largest sizes in these sets.
  let n : ℝ := 𝒮 (r + 60)
  have n_pos : 0 < n := 𝒮.cast_pos _
  have room : n * 𝒮 s < 𝒮 (r + 63) := by
    rw [← Nat.cast_mul, Nat.cast_lt]
    small [𝒮.mono le_r]
  let M := X.smallFunctions 𝒮 (r + 30)
  have : Fintype M := X.finite_smallFunctions.fintype
  let E (w : AbsoluteValue F ℝ) := ∑ g : M, |log (w (z g))|
  have le_E (w) (g) (hg : g ∈ M) : |log (w (z g))| ≤ E w :=
    Finset.single_le_sum (f := fun g : M ↦ |log (w (z g))|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ ⟨g, hg⟩)
  -- These functions have level `r + 90`, so the constant is `C`.
  let C := 𝒮 (r + 90 + 821)
  have degree :
      arithmeticPlaces.DegreeLE (fun w ↦ -(n * -α w + 2 * E w)) (2 * affineAbsLogHeight y + C) := by
    refine arakelovDegreeLE_neg_of_le_minimax (tame.mono le_self_add) fun χ ↦ ?_
    -- At a point over `Ω` let `φ` lie below `-ψ` at all powers of a place. Then `n φ` lies below
    -- the least of the largest sizes.
    obtain ⟨ψ, hψ, above⟩ := geometric _ (sameSmallRelationsAt_pairs tame le_r χ)
    have degree_neg : (places ℂ).DegreeGE (-ψ ·) 0 := hψ.mono (by simp) (by simp)
    obtain ⟨φ, hφ, φ_le : ∀ v {c} (pos : 0 < c), c * φ v ≤ -ψ (v.rpow pos)⟩ :=
      exists_degreeGE_mul_le degree_neg
    refine ⟨(n * φ ·), by simpa using! hφ.const_mul n, fun v w hw ↦ ?_⟩
    show ∃ f ∈ X.smallFunctions 𝒮 (r + 90),
      w (z f) ≤ exp (n * -α w + 2 * E w) ∧ exp (n * φ v) ≤ v.abs (χ f)
    -- Such an `f` exists if an inequality holds whenever `w` is close to a power `v ^ c`.
    refine exists_mem_smallFunctions_separating tame le_r χ hw (le_E w) fun {c} pos ε close ↦ ?_
    have le : c * φ v ≤ -α w + 𝒮 s * ε := by linarith [φ_le v pos, above w hw _ ε close]
    -- Multiply by `n`. The error `n * 𝒮 s * ε` is less than `𝒮 (r + 63) * ε`.
    show c * (n * φ v) < n * -α w + 𝒮 (r + 63) * ε
    have ε_pos : 0 < ε := close.pos
    linear_combination n * le + ε * room
  -- The degree of `E` is a bounded multiple of `H`, as the few values `z g` are small roots over
  -- `y`.
  have one_le : 1 ≤ H := (𝒮.one_le_cast _).trans large
  have few : Fintype.card M ≤ 𝒮 (r + 40) := by
    simpa using (tame.ncard_le absorbs_id (subset_refl M)).trans (by small)
  have error : arithmeticPlaces.DegreeLE E (𝒮 (r + 42) * H) :=
    degreeLE_sum_abs_log few (root := (tame.generic.val_mem_smallPolyRoots ·.2)) one_le
      (low := by simpa [y] using fun _ ↦ low _)
  -- Add `2 E` and divide by `n`.
  have divided : arithmeticPlaces.DegreeLE α
      ((2 * affineAbsLogHeight y + C + 2 * (𝒮 (r + 42) * H)) / n) :=
    ((degree.add (error.const_mul 2)).div_const (𝒮 (r + 60))).of_le (by simp [n, n_pos.ne'])
  -- The constant is bounded in terms of `s`, as `r` is linear in `𝒮 s`.
  have C_le : C ≤ H := large.trans' <| Nat.cast_le.2 <| 𝒮.mono <| by
    grw [r_le]
    small [𝒮.strictMono.le_apply (x := s)]
  -- The height of `y` is a bounded multiple of `H` too. These multiples are small against `n`.
  have y_le : affineAbsLogHeight y ≤ 𝒮 s * H := affineAbsLogHeight_le_mul card low
  refine divided.trans_le ((div_le_div_iff₀ n_pos (𝒮.cast_pos s)).2 ?_)
  calc (2 * affineAbsLogHeight y + C + 2 * (𝒮 (r + 42) * H)) * 𝒮 s
    _ ≤ (2 * (𝒮 s * H) + H + 2 * (𝒮 (r + 42) * H)) * 𝒮 s := by gcongr
    _ = H * ((2 * 𝒮 s + 1 + 2 * 𝒮 (r + 42)) * 𝒮 s) := by ring
    _ ≤ H * 𝒮 (r + 60) := mul_le_mul_of_nonneg_left (by small [𝒮.mono le_r]) (by linarith)

end Size
