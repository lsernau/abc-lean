import New.Lift.FibreHeight.Main
import New.Zeta.HeightUpperBound.Cut
import New.Lift.FullNorm.Interpolation

/-!
# The height bound on Taylor coefficients at an integer of the field

This file is the first half of the passage from `ℤ` to `𝓞 L` in the upper bound for heights in the
Castelnuovo–Severi inequality; `Integers` is the second. *The bound* is `HeightLEMainTerm` (file
`MainTerm`), known on integer vectors (`houseBall ρ ⊥`); `cubeSide b = Q ^ (R + b n)`.

Why interpolation. Trees are built over `ℤ`, as a step costs a height proportional to the entropy,
and a box of size `e ^ z` in `𝓞 L` has `[L : ℚ]` times the entropy `z`. An integral basis does not
transfer the bound. Let `V = X + s Y` with integers `X`, `Y`, say for `s = √-1`. The change from
`(X, Y)` to `(X + s Y, Y)` keeps a digit point if `Y` has at least the weight of `X`
(`digitFamily_linearEquiv_comp`); then the main term counts `Y` too, and no threshold (`Cut`)
removes `Y` alone. But for integers `t` the pairs `(X + t Y, Y)`, the *jets* (Taylor coefficients)
at `t` of `X + Y T`, are integer vectors, and interpolation moves the bound from them to `s`, like
the extrapolation step in transcendence proofs. For one digit over `c ≤ μ ≤ ϖ`, where `c = 2 ϖ / m`,
put the weight `c` on `X + t Y` at `m` integers `t`, and `ϖ` on `Y` at `∞`. The Harder–Narasimhan
fibre at `s` has `2 ϖ` on `X + s Y` and `ϖ` on `Y`, and the excess over `ϖ` lies on `X + s Y` alone.

Main result (`exists_heightLEMainTerm_jet`): let `w` be an indicator within `c ≤ μ ≤ ϖ`, and let the
*stairs* `Γ ≤ n w` fall from each digit `j` to the next by at least `w (j + 1)`. If both obey the
bound on integer vectors, then on the jets at `s ≠ -1, …, -m` so do some weights `σ l` that fall
with the order `l`, are at least `w` for `l < n` and vanish from `l = 4 n` on. They must vanish for
large `l`, as only the share `1 / [L : ℚ]` of the jets at `s` can be prescribed (`Integers`). In
degree `M` put the *ramp* `c ((M - l) w + Γ)` on the jets at `m` integers, and the *flag* `ϖ l w` at
`∞`, on the coefficient of degree `l`. The ramp falls by `c w ≤ μ` with each order, and by the
stairs the digit `j + 1` of the order `l` weighs no more than the digit `j` of the order `l + 1`
(`IsInterlacedWithSmallGaps`); the flag rises by `ϖ ≥ μ` (`IsDegreeBalancedBy`). So the fibre at `s`
is the digit point of the sum `ϖ ((2 M - l) w + 2 Γ)` (`New.Lift.FullNorm.Interpolation`). Its
height is at most the sum of the main terms, up to a crude constant in the error term
(`lipschitzHeight_fibre_hnFiltration_le`). Divide by `ϖ n` and keep the excess over `2 M / n - 2`.
-/

open Function Set Discrete CatZeroCone NumberField ModP FiltrationCone
  ModP.DigitProfile
open ParabolicBundle SpectralMeasure
open scoped NNReal RealInnerProductSpace House

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {β : Type} [Fintype β]
  {S : HeightBoundParameters L} {s : 𝓞 L} {M m : ℕ} {C : ℝ≥0} {w : DigitProfile}

/-- If polynomials of degree at most `M = P.r` have integer coefficients up to `q`, then their jets
(`P.chart`) at an integer `x` with `|x| ≤ m` are integers up to `(4 m) ^ M q`, for `m > 0`. -/
theorem chart_mem_houseBall {κ} [Fintype κ] {P : PolynomialCoords κ} {x : ℤ} {q : ℕ}
    {A : κ → ℤ} (le : ∀ k, |(A k : ℝ)| ≤ q) (pos : 0 < m) (node : |x| ≤ m) :
    P.chart (.some (x : 𝓞 L)) (Int.cast ∘ A) ∈ houseBall ((4 * m) ^ P.r * q) ⊥ := fun i => by
  -- Taylor's formula has `M + 1 ≤ 2 ^ M` terms, and that of `X ^ k` is at most `2 ^ k m ^ k q`.
  obtain ⟨⟨b, l⟩, rfl⟩ := P.coord.surjective i
  let M := P.r
  let a (k) := A (P.coord (b, k))
  let t (k : Fin (M + 1)) : ℤ := k.1.choose l * x ^ (k - l : ℕ)
  have taylor : P.chart (.some (x : 𝓞 L)) (Int.cast ∘ A) (P.coord (b, l)) =
      (∑ k, t k * a k : ℤ) := by
    simp [t, a, M, P.chart_coe_coord]
  have t_le (k) : |t k| ≤ 2 ^ M * m ^ M :=
    calc _ = k.1.choose l * |x| ^ (k - l : ℕ) := by simp [t]
      _ ≤ (2 ^ k.1 : ℕ) * m ^ (k - l : ℕ) := by grw [Nat.choose_le_two_pow, node]
      _ ≤ 2 ^ M * m ^ M := by
        push_cast
        gcongr <;> omega
  rw [taylor]
  refine ⟨?_, intCast_mem _ _⟩
  calc house _ = |∑ k, (t k * a k : ℝ)| := by simpa using house_intCast (K := L) (∑ k, t k * a k)
    _ ≤ ∑ k, |t k| * |(a k : ℝ)| := by
        grw [Finset.abs_sum_le_sum_abs]
        simp
    _ ≤ ∑ _ : Fin (M + 1), (2 ^ M * m ^ M : ℤ) * (q : ℝ) := by grw [t_le, le]
    _ = (M + 1 : ℕ) * (2 ^ M * m ^ M * q) := by simp
    _ ≤ (2 ^ M : ℕ) * (2 ^ M * m ^ M * q) := by grw [show M + 1 ≤ 2 ^ M from Nat.lt_two_pow_self]
    _ = (4 * m) ^ M * q := by norm_num [← mul_assoc, ← mul_pow]

variable (X) in
/-- **The height of a fibre.** Put points `z v` of the cone at the marked points `-1, …, -m, ∞`, and
take the fibre of their Harder–Narasimhan filtration at another integer `s`. Let each `z v` have
height at most `D v` up to the distance `r v` (`NearHeightLE`). Then the fibre has height at most
`∑ D v + c ∑ ‖z v‖²` up to the distance `∑ r v`, where `c` depends on `X`, `s` and `m` only. -/
theorem exists_nearHeightLE_fibre_hnFiltration (off : ↑(s : L) ∉ range (negMarkedPoints L m)) :
    ∃ c : ℝ≥0, ∀ {z : Option (Fin m) → X} {r D : Option (Fin m) → ℝ},
      (∀ v, NearHeightLE (r v) (z v) (D v)) →
      NearHeightLE (∑ v, r v) ((hnFiltration (negMarkedPoints L m) z).fibre (s : L))
        (∑ v, D v + c * ∑ v, ‖z v‖ ^ 2) := by
  -- Let `H ≥ 1` bound the sizes of `s` and of the marked points (zero at `∞`), and let `c` bound
  -- the constant of `lipschitzHeight_fibre_hnFiltration_le` for `m + 1` points.
  let size (v : Option (Option (Fin m))) :=
    ‖(v.elim (.some s) (negMarkedPoints (𝓞 L) m)).elim 0 id‖₊
  obtain ⟨H, one_le, size_le⟩ : ∃ H ≥ 1, ∀ v, size v ≤ H :=
    (Finite.exists_le size).elim fun H le => ⟨max 1 H, le_max_left .., (le_max_of_le_right <| le ·)⟩
  let c : ℝ≥0 := 4 * (m + 1 + 1) ^ 2 * (2 * H)
  refine ⟨c * (m + 1), fun {z r D} bound Λ => ?_⟩
  calc lipschitzHeight Λ ((hnFiltration (negMarkedPoints L m) z).fibre (s : L))
    _ ≤ ∑ v, lipschitzHeight Λ (z v) + 4 * (m + 1 + 1) ^ 2 * Real.log (2 * H) * (∑ v, ‖z v‖) ^ 2 :=
        lipschitzHeight_fibre_hnFiltration_le (fun v => (map_negMarkedPoints _ v).symm) off one_le
          size_le (by simp) le_rfl
    _ ≤ ∑ v, lipschitzHeight Λ (z v) + c * (∑ v, ‖z v‖) ^ 2 := by
        grw [Real.log_le_self (by positivity)]
        norm_num [c]
    _ ≤ ∑ v, (D v + Λ * r v) + c * ((m + 1) * ∑ v, ‖z v‖ ^ 2) := by
        grw [bound _ Λ, sq_sum_le_card_mul_sum_sq]
        norm_num
    _ = _ := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum]
        ring

open HeightBoundParameters in
variable (X) in
/-- **The height bound `HeightLEMainTerm` passes from the points `-1, …, -m, ∞` to another integer
`s`.** Fix `m > 0` and `A ≥ 0`; the letters `Q`, `n`, `ϖ`, `R` are the constants of `S`
(`HeightBoundParameters`). Let `P` read vectors as coefficients of polynomials of degree at most
`M = P.r`. Put the weights `a l j` on the digit `j` of the jet of order `l` at each finite point,
and at `∞` the weights `u l` on the coefficient of `X ^ l`. Let `a l (j + 1) ≤ a (l + 1) j ≤ a l j`
with a fall of at most `μ` per order (`IsInterlacedWithSmallGaps`), and let `u l = (l + d) ω` with
`d ∈ ℕ` for each polynomial and a fixed profile `ω` that is at least `μ` where `a ≠ 0`
(`IsDegreeBalancedBy`). Let `a` and `u` obey
the bound on integer vectors up to `(4 m) ^ M Q ^ (R + 5 n)`, with the constant `C = ϖ n A`. Then
`u + m a` obeys it on the jets at `s` of integer polynomials with coefficients up to
`Q ^ (R + 5 n)`, with the constant `A' C`, where `A'` depends only on `X`, `s`, `m` and `A`. The
form of `C` makes the bound `C² #κ n` for the squared norms, a multiple of which interpolation adds
to the height, at most `A C` times the error term `ϖ #κ n² log Q`. -/
theorem exists_heightLEMainTerm_interpolation (off : ↑(s : L) ∉ range (negMarkedPoints L m))
    (pos : 0 < m) (A : ℝ≥0) :
    ∃ A' : ℝ≥0, ∀ {S : HeightBoundParameters L} {κ : Type} [Fintype κ]
      {P : PolynomialCoords κ} {a u},
      letI C := S.ϖ * S.n * A
      letI B := houseBall ((4 * m) ^ P.r * S.cubeSide 5) ⊥
      P.IsInterlacedWithSmallGaps a → P.IsDegreeBalancedBy a u →
      S.HeightLEMainTerm X C a B → S.HeightLEMainTerm X C u B →
      S.HeightLEMainTerm X (A' * C) (u + (m : ℝ≥0) • a)
        (P.chart (.some s) '' houseBall (S.cubeSide 5) ⊥) := by
  obtain ⟨c, height⟩ := exists_nearHeightLE_fibre_hnFiltration X off
  let b := m + 1 + c * (m + 1) * A
  refine ⟨b + (m + 1), ?_⟩
  intro S κ _ P a u interlaced saturated member flag
  classical
  set C := S.ϖ * S.n * A
  set B : Set (κ → 𝓞 L) := houseBall ((4 * m) ^ P.r * S.cubeSide 5) ⊥
  set p := u + (m : ℝ≥0) • a
  -- It suffices to bound the point `x D` of the sum `p` for a uniform point `D` of the cube,
  -- as `p` is at most `C + m C` times the roof.
  let x := digitFamily X p (P.chart s ∘ S.cubePoint κ 5)
  suffices ∀ ⦃D⦄, Uniform D →
      S.HeightLEUpToError κ (b * C) (x D) (S.heightMainTerm p) from
    (heightLEMainTerm_of_cube (flag.add (member.smul m)).le_support this).mono
      (le_of_eq (by ring))
  intro D hD
  let W := S.cubePoint κ 5 ∘ D
  -- It is the fibre of the points `z v` of the weights `y v` at the marked points; that at `∞`
  -- reads the coefficients, which are the jets at `0`.
  have full : X.HasFullNorm (fun _ => C • S.roof) W :=
    ((S.hasIsometricDigits_cubePoint κ 5 X).hasFullNorm hD).of_le_smul fun _ => by
      grw [S.roof_le_roofBox]
  let y (v : Option (Fin m)) := v.elim u fun _ => a
  let node (v : Option (Fin m)) : 𝓞 L := v.elim 0 fun i => -((i : ℕ) + 1)
  let z (v) := X.digitPoint (y v) (P.chart (node v) ∘ W)
  have fibre_eq : (hnFiltration (negMarkedPoints L m) z).fibre (s : L) = x D := by
    -- This is interpolation of digit points; the marked points are integers.
    rw [show x D = X.digitPoint p (P.chart s ∘ W) from digitFamily_apply hD]
    simpa only [Fintype.card_fin] using full.fibre_hnFiltration_eq_digitPoint
      member.le_support flag.le_support interlaced saturated
      (fun v => by rw [← negMarkedPoints_apply, map_negMarkedPoints]) off
  -- These obey the bound with the constant `C`, as the nodes are integers `i` with `|i| ≤ m`, and
  -- their squared norms are small.
  have priced : ∀ v, S.HeightLEMainTerm X C (y v) B := Option.rec flag fun _ => member
  have at_node (v) : X.HasFullNorm (y v) (P.chart (node v) ∘ W) :=
    (full.chart_comp _).of_le (priced v).le_support
  have node_eq : ∀ v, ∃ i : ℤ, |i| ≤ m ∧ node v = i :=
    Option.rec ⟨0, by simp, by simp [node]⟩ fun i => ⟨-(i + 1), by grind, by simp [node]⟩
  have bound (v) : S.HeightLEUpToError κ C (z v) (S.heightMainTerm (y v)) := by
    refine (priced v).nearHeightLEOn _ (fun o => ?_) (at_node v)
    obtain ⟨i, i_le, eq⟩ := node_eq v
    rw [eq]
    exact chart_mem_houseBall (abs_leastResidue_le _) pos i_le
  let ℓ := S.heightErrorTerm κ
  have short (v) : ‖z v‖ ^ 2 ≤ A * (C * ℓ) :=
    calc _ ≤ (C : ℝ) ^ 2 * (Fintype.card κ * S.n) :=
          (at_node v).norm_sq_eq.trans_le (profileInner_self_le (priced v).le_support)
      _ = A * (C * (S.ϖ * (Fintype.card κ * (S.n ^ 2 * 1)))) := by push_cast [C]; ring
      _ ≤ A * (C * ℓ) := by grw [S.one_le_log_Q]
  -- So the fibre obeys the sum of these bounds, up to `c` times the squared norms.
  have total : NearHeightLE (∑ _ : Option (Fin m), C * S.errorUnit κ) (x D)
      (∑ v, (S.heightMainTerm (y v) + C * ℓ) + c * ∑ v, ‖z v‖ ^ 2) := by
    rw [← fibre_eq]
    exact height bound
  refine total.mono ?_ ?_
  · -- There are `m + 1 ≤ b` distances.
    calc _ = (m + 1 : ℝ≥0) * C * S.errorUnit κ := by simp [mul_assoc]
      _ ≤ b * C * S.errorUnit κ := by
          have := S.errorUnit_nonneg κ
          grw [show m + 1 ≤ b from le_self_add]
  · -- The main terms add up, and the errors grow by the factor `b`.
    have main : ∑ v, S.heightMainTerm (y v) = S.heightMainTerm p := by simp [p, y, NNReal.smul_def]
    calc _ ≤ ∑ v, (S.heightMainTerm (y v) + C * ℓ) + c * ∑ _ : Option (Fin m), A * (C * ℓ) := by
          grw [short]
      _ = S.heightMainTerm p + (m + 1) * (C * ℓ) + c * ((m + 1) * (A * (C * ℓ))) := by
          simp [Finset.sum_add_distrib, main]
      _ = S.heightMainTerm p + b * C * ℓ := by push_cast [b]; ring

/-! ### Weights linear in the order -/

/-- **Multiples that depend on the copy.** Let `w` obey the height bound `HeightLEMainTerm` with the
constant `C` on integer vectors with entries of absolute value at most `ρ`, indexed by any number of
copies of `β`. Give the copy `l` the weights `k l · w`, `k l ≤ r`. These weights obey the bound with
the constant `r C`. -/
theorem heightLEMainTerm_natCast_smul {ρ : ℝ} {J : Type} [Fintype J] {r : ℕ} (k : J → ℕ)
    (le : ∀ l, k l ≤ r)
    (h : ∀ (J : Type) [Fintype J], S.HeightLEMainTerm X C (fun _ : β × J => w) (houseBall ρ ⊥)) :
    S.HeightLEMainTerm X (r * C) (fun t : β × J => (k t.2 : ℝ≥0) • w) (houseBall ρ ⊥) := by
  -- The layer `i` is `w` on the copies with `i < k l`.
  have layer (i) : S.HeightLEMainTerm X C
      (fun t : β × J => if i < k t.2 then w else 0) (houseBall ρ ⊥) :=
    (h {l // i < k l}).of_comp (.prodMap (.refl β) (.subtype _))
      (eq := fun t => (ite_eq_left t.2.2).symm)
      (off := fun t off => ite_eq_right fun mem => off ⟨(t.1, ⟨t.2, mem⟩), rfl⟩)
  have layers (l) : {i ∈ Finset.range r | i < k l} = .range (k l) := by grind
  simpa [Finset.sum_fn, ← Finset.sum_filter, layers, Nat.cast_smul_eq_nsmul] using
    HeightBoundParameters.HeightLEMainTerm.sum (I := .range r) fun i _ => layer i

omit [Fintype β] in
/-- Let `c w j μ ≤ μ` for `μ > 0`, and `w (j + 1) + Γ (j + 1) ≤ Γ j` (`Interlaced`). Put
`c ((M - l) w + Γ)` on the jet of order `l ≤ M` (the *ramp* of the file head). These weights satisfy
`IsInterlacedWithSmallGaps`, the condition on the finite points in
`exists_heightLEMainTerm_interpolation`. -/
theorem isInterlacedWithSmallGaps_ramp {Γ : DigitProfile} {c : ℝ≥0}
    (small : ∀ j, ∀ μ > (0 : ℝ), c * w j μ ≤ μ) (stairs : Interlaced (w + Γ) Γ) :
    (stdPolynomialCoords β M).IsInterlacedWithSmallGaps fun t =>
      c • (((M - t.2 : ℕ) : ℝ≥0) • w + Γ) := by
  -- Consecutive orders `l`, `l + 1` have the weights `a (r + 1) = a r + c w` and `a r`.
  let a (r : ℕ) := c • ((r : ℝ≥0) • w + Γ)
  have interlaced (r) : (a (r + 1)).Interlaced (a r) := by
    -- Add `b = r w`, which falls with the digit, to `w + Γ` and to `Γ`.
    let b := (r : ℝ≥0) • w
    have raised : Interlaced (b + (w + Γ)) (b + Γ) :=
      ⟨by simp, fun j μ => add_le_add (b.antitone j.le_succ μ) (stairs.succ_le j μ)⟩
    simpa [a, b, add_smul, add_assoc] using raised.smul c
  have gap (r j μ) (pos : 0 < μ) : (a (r + 1) j μ : ℝ) ≤ a r j μ + μ := by
    simpa [a, add_smul, add_right_comm] using small j μ pos
  have succ (l : Fin M) : M - l = M - (l + 1) + 1 := by omega
  exact ⟨fun t => by simpa only [← succ] using! interlaced (M - (t.2 + 1)),
    fun t => by simpa only [← succ] using! gap (M - (t.2 + 1))⟩

variable (X) in
/-- **From integer vectors to Taylor coefficients at `s`.** Let the weights `w j μ` be `0` or `1`,
and let them vanish unless `2 ϖ / m ≤ μ ≤ ϖ`. Let `e ≥ 2`, `Γ ≤ n w` and
`w (j + 1) + Γ (j + 1) ≤ Γ j`. Suppose that `w` and `Γ / n` obey the height bound
`HeightLEMainTerm`, with the constant `B`, on integer vectors up to `Q ^ (R + 6 n)` indexed by
copies of `β`, and let `(4 m) ^ e ≤ Q`. Then the bound holds on the Taylor coefficients at
`s ≠ -1, …, -m` of integer polynomials of degree at most `e n`, for some weights `σ l` on the
coefficient of `(X - s) ^ l`. They fall with `l`, are zero from `l = 4 n` on and wherever `w` is,
and are at least `w` for `l < n`. The constant depends on `X, s, m, e, B` only. The polynomials have
coefficients up to `Q ^ (R + 4 n)`: the jets at the marked points and the final cut each cost a
factor `Q ^ n`. -/
theorem exists_heightLEMainTerm_jet (off : ↑(s : L) ∉ range (negMarkedPoints L m)) (pos : 0 < m)
    {e : ℕ} (he : 2 ≤ e) (B : ℝ≥0) : ∃ C : ℝ≥0, ∀ (S : HeightBoundParameters L) {β : Type}
      [Fintype β] {w Γ : DigitProfile}, (∀ j μ, w j μ = 0 ∨ w j μ = 1) →
      (∀ j μ, w j μ ≠ 0 → μ ∈ Icc (2 * S.ϖ / m : ℝ) S.ϖ) → Interlaced (w + Γ) Γ →
      Γ ≤ (S.n : ℝ≥0) • w → (4 * m : ℝ) ^ e ≤ S.Q →
      (∀ (J : Type) [Fintype J],
        S.HeightLEMainTerm X B (fun _ : β × J => w) (houseBall (S.cubeSide 6) ⊥)) →
      S.HeightLEMainTerm X (S.n * B) (fun _ : β × Fin (e * S.n + 1) => Γ)
        (houseBall (S.cubeSide 6) ⊥) →
      ∃ σ : ℕ → DigitProfile, Antitone σ ∧ σ (4 * S.n) = 0 ∧
        (∀ l j μ, w j μ = 0 → σ l j μ = 0) ∧ (∀ l < S.n, w ≤ σ l) ∧
        S.HeightLEMainTerm X C (fun t : β × Fin (e * S.n + 1) => σ t.2)
          (jet (.some s) '' houseBall (S.cubeSide 4) ⊥) := by
  -- The constant is `f A` for the data, where `f = ϖ n`, and `A' f A` for their sum.
  let A : ℝ≥0 := (2 * (e + 1) / m + e) * B
  obtain ⟨A', interpolate⟩ := exists_heightLEMainTerm_interpolation X off pos A
  refine ⟨5 * (A' * A), ?_⟩
  intro S β _ w Γ indicator inside stairs Γ_le le_Q priced Γ_priced
  -- The degree is `M`, and `t : κ` is an index in `β` with an order `l = t.2`.
  let M := e * S.n
  let κ := β × Fin (M + 1)
  let f := S.ϖ * S.n
  have ϖ_pos := S.ϖ_pos
  -- The ramp `a` and the flag `u` obey the bound on integer vectors; their constants add up to
  -- `f A`.
  let c : ℝ≥0 := 2 * S.ϖ / m
  let a (t : κ) := c • (((M - t.2 : ℕ) : ℝ≥0) • w + Γ)
  let u (t : κ) := (t.2 : ℝ≥0) • S.ϖ • w
  have falling : S.HeightLEMainTerm X (M * B) (fun t : κ => ((M - t.2 : ℕ) : ℝ≥0) • w) _ :=
    heightLEMainTerm_natCast_smul (fun l : Fin (M + 1) => M - l) (fun _ => Nat.sub_le ..) priced
  have ramp : S.HeightLEMainTerm X (c * (M * B + S.n * B)) a _ := (falling.add Γ_priced).smul c
  have flag : S.HeightLEMainTerm X (M * (S.ϖ * B)) u _ :=
    heightLEMainTerm_natCast_smul Fin.val Fin.is_le fun J _ => (priced J).smul S.ϖ
  have constants : c * (M * B + S.n * B) + M * (S.ϖ * B) = f * A := by
    push_cast [M, f, A, c]
    ring
  -- The ramp is interlaced, as `c w ≤ μ`: where `w = 1` we have `c ≤ μ`.
  have interlaced : (stdPolynomialCoords β M).IsInterlacedWithSmallGaps a := by
    refine isInterlacedWithSmallGaps_ramp (fun j μ μ_pos => ?_) stairs
    obtain zero | one := indicator j μ
    · simpa [zero] using μ_pos.le
    · simpa [c, one] using (inside j μ (by simp [one])).1
  -- The flag saturates it: it starts at `0` and has the step `ϖ w`. Where `a ≠ 0` we have `w = 1`
  -- and `μ ≤ ϖ`.
  have off_w (j μ) (zero : w j μ = 0) : Γ j μ = 0 := by simpa [zero] using le_def.1 Γ_le j μ
  have le_step (t j μ) (ne : a t j μ ≠ 0) : μ ≤ (S.ϖ • w) j μ := by
    have ne : w j μ ≠ 0 := fun zero => ne (by simp [a, zero, off_w j μ zero])
    simpa [(indicator j μ).resolve_left ne] using (inside j μ ne).2
  have saturated : (stdPolynomialCoords β M).IsDegreeBalancedBy a u := ⟨_, 0, le_step, by simp [u]⟩
  -- So their sum over the marked points obeys the bound on the jets at `s`. Divided by `f`, it is
  -- `p l = ((2 M - l) w + 2 Γ) / n`.
  have n_pos : (0 : ℝ≥0) < S.n := mod_cast S.n_pos
  let p (l : ℕ) := (S.n : ℝ≥0)⁻¹ • (((2 * M - l : ℕ) : ℝ≥0) • w + (2 : ℝ≥0) • Γ)
  have sum_eq : f⁻¹ • (u + (m : ℝ≥0) • a) = fun t => p t.2 := by
    ext t j μ : 3
    have factor : 2 * M - t.2 = t.2 + 2 * (M - t.2) := by omega
    simp [p, u, a, c, f, factor, -Nat.cast_tsub]
    field
  have mean : S.HeightLEMainTerm X (A' * A) (fun t : κ => p t.2)
      (jet (.some s) '' houseBall (S.cubeSide 5) ⊥) := by
    have room : (4 * m : ℝ) ^ M * S.cubeSide 5 ≤ S.cubeSide 6 :=
      S.mul_cubeSide_le (by grw [pow_mul, le_Q]) 5
    have total : S.HeightLEMainTerm X (A' * (f * A)) (u + (m : ℝ≥0) • a) _ :=
      interpolate interlaced saturated
        (ramp.mono (le_self_add.trans_eq constants) (houseBall_subset room))
        (flag.mono (le_add_self.trans_eq constants) (houseBall_subset room))
    rw [← sum_eq]
    exact (total.smul f⁻¹).mono (by rw [mul_left_comm, inv_mul_cancel_left₀ (by positivity)])
  -- Keep the excess over the threshold `2 e - 2 = 2 i + 2`, where `e = 2 + i`.
  obtain ⟨i, rfl⟩ := exists_add_of_le he
  let σ (l) := (p l).excessOver ((2 * i + 2 : ℝ≥0) • 1)
  -- The cut keeps the bound for the excess, at five times the constant and for shorter
  -- coefficients.
  have excess : S.HeightLEMainTerm X (5 * (A' * A)) (fun t : κ => σ t.2)
      (jet (.some s) '' houseBall (S.cubeSide 4) ⊥) := (mean.cut (2 * i + 2) (by norm_num)).2
  have value (l j μ) :
      σ l j μ = ((2 * M - l : ℕ) * w j μ + 2 * Γ j μ) / S.n - (2 * i + 2) := by
    simp [σ, p, div_eq_inv_mul, mul_add]
  refine ⟨σ, fun _ _ le => le_def.2 fun j μ => ?_, ?_, fun l j μ zero => ?_,
    fun l lt => le_def.2 fun j μ => ?_, excess⟩
  · -- The factor `2 M - l` falls with `l`.
    grw [value, value, Nat.sub_le_sub_left le]
  · -- At `l = 4 n` the factor is `2 i n`, and `Γ ≤ n w ≤ n`.
    ext j μ : 2
    have factor : 2 * M - 4 * S.n = 2 * i * S.n := by grind
    have le_one : w j μ ≤ 1 := by grind [zero_le]
    refine (value ..).trans (tsub_eq_zero_of_le ?_)
    calc _ ≤ ((2 * i * S.n : ℕ) * 1 + 2 * (S.n * 1)) / (S.n : ℝ≥0) := by
          grw [factor, show Γ j μ ≤ S.n * w j μ from Γ_le j μ, le_one]
      _ = 2 * i + 2 := by push_cast; field
  · -- Where `w` is zero, so is `Γ`.
    simp [value, zero, off_w j μ zero]
  · -- For `l < n` the factor is at least `(2 i + 3) n`. Where `w = 1`, drop `Γ`: the quotient is at
    -- least `2 i + 3`.
    obtain zero | one := indicator j μ
    · simp [zero]
    have factor : (2 * i + 3) * S.n ≤ 2 * M - l := by grind
    rw [value, one]
    refine le_tsub_of_add_le_right ?_
    calc 1 + (2 * i + 2) = ((2 * i + 3) * S.n : ℕ) / (S.n : ℝ≥0) := by
          push_cast
          field
      _ ≤ ((2 * M - l : ℕ) * 1 + 2 * Γ j μ) / S.n := by grw [factor, mul_one, ← le_self_add]

end HeightUpperBound
