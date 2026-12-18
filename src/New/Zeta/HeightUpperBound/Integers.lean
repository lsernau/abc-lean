import Lib.Polynomial.ProjectiveLine.HermiteTrace
import New.Zeta.HeightUpperBound.Jets
import New.Zeta.HeightUpperBound.Tents

/-!
# From rational integers to integers of the field

This file carries the upper bound for heights in the Castelnuovo–Severi inequality from vectors of
rational integers to vectors of integers of a Galois number field `L` that contains `√-1`. `Tents`
proves the bound over `ℤ`, and `Jets` and this file transfer it. *The bound* `HeightLEMainTerm`
(file `MainTerm`) says that the digit point `ζ_a(V)`, if of full norm, has height at most
`R log Q ∑ ∫ a dμ` up to errors with a constant `C`; here `Q` is a large prime, `a j μ = 0` for
`j ≥ n` or `μ > ϖ`, and `V` has size about `Q ^ R`; these numbers obey the inequalities of
`HeightBoundParameters`. Notation: `cubeSide b = Q ^ (R + b n)`; `houseBall q` holds the vectors of
house at most `q`, and `houseBall ρ ⊥` the integer vectors up to `ρ`.

Main result (`exists_heightLEMainTerm_windowStack`): for large `Q`, a stack `w` of `h ≤ n / 4`
windows of ratio `q ≥ 3` at the scale `ϖ / (2 q)` obeys the bound on integers of `L` of house at
most `Q ^ (R + 2 n)`, in vectors of sufficiently divisible length. It obeys the bound on rational
integers, together with its stairs (`Tents`). `Jets` gives it for the Taylor coefficients at an
integer `α` of integer polynomials with coefficients up to `Q ^ (R + 4 n)`, with weights that
fall with the order `l`. By Hermite interpolation, which spends another factor `Q ^ n`, `T V` is a
list of such coefficients for a fixed triangular `T` and all `V`, and `T` keeps the digit point
(`exists_heightLEMainTerm_of_jet`). The weights are at least `w` on the block `l < n`, but vanish
for large `l`. Add their cyclic shifts by multiples of `n` and cut the sum off at one; the cut
removes the excess with its main term (`of_low_orders`).
-/

open Filter Function Set Discrete CatZeroCone NumberField ModP FiltrationCone
open ParabolicBundle DigitProfile Mellin
open scoped NNReal RealInnerProductSpace House

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {β : Type} [Fintype β]
  {S : HeightBoundParameters L} {C : ℝ≥0}

/-- **From jets to integers.** The idea is Hermite interpolation
(`exists_bounded_hermite_interpolation`): for a lower triangular `m × m` matrix `T` of nonzero
determinant and all `V`, `T V` lists the first `m` Taylor coefficients at `α` of an integer
polynomial of degree below `[L : ℚ] m`. For `m = 1`, with `f` the minimal polynomial of `α`, the
trace of `V f / (X - α)` has the value `f'(α) V` at `α`. Modulo the large primes that define digit
points `T` is invertible, and it adds to a coordinate only coordinates of no smaller weight; so
`T V` and `V` have the same digit point (`FiltrationCone.digitPoint_linearMap`).

Let `α` have distinct conjugates. There is a `K` with the following property. Let the weights `σ l`
of the digits of the Taylor coefficient of order `l` decrease with `l` and vanish for `l ≥ m`. Let
`[L : ℚ] m ≤ r + 1` and `K ^ m q ≤ ρ`. Suppose that the upper bound for heights of digit points
(`HeightLEMainTerm`) holds on the Taylor coefficients at `α` of the integer polynomials of degree at
most `r` with coefficients at most `ρ`. Then it holds, with the same constant, on all vectors of
integers of `L` of house at most `q`. -/
theorem exists_heightLEMainTerm_of_jet [IsGalois ℚ L] (X : FiltrationCone L) {α : 𝓞 L}
    (hα : Injective fun τ : Gal(L/ℚ) => τ • α) : ∃ K : ℝ≥0,
    ∀ {S : HeightBoundParameters L} {C : ℝ≥0} {β : Type} [Fintype β] {m r : ℕ}
      {σ : ℕ → DigitProfile} {q ρ : ℝ}, Antitone σ → σ m = 0 →
      Module.finrank ℚ L * m ≤ r + 1 → K ^ m * q ≤ ρ →
      S.HeightLEMainTerm X C (fun k : β × Fin (r + 1) => σ k.2) (jet (.some α) '' houseBall ρ ⊥) →
      S.HeightLEMainTerm X C (fun k : β × Fin (r + 1) => σ k.2) (houseBall q) := by
  obtain ⟨K, hermite⟩ := exists_bounded_hermite_interpolation hα
  refine ⟨K, fun {S C β _ m r σ q ρ} anti zero degree_le room h => ?_⟩
  classical
  -- Only the coordinates of order below `m` have a nonzero weight.
  refine ⟨h.le_support, fun V small detached => ?_⟩
  have le : m ≤ r + 1 := (Nat.le_mul_of_pos_left m Module.finrank_pos).trans degree_le
  let low : β × Fin m ↪ β × Fin (r + 1) := .prodMap (.refl β) (Fin.castLEEmb le)
  have off (k) (hk : k ∉ range low) : σ k.2 = 0 := by
    have large : m ≤ k.2 := not_lt.1 fun lt => hk ⟨(k.1, ⟨k.2, lt⟩), rfl⟩
    exact le_antisymm ((anti large).trans_eq zero) zero_le
  -- Interpolate them, for each `i : β`, by a short polynomial `Z`. Let `A x` list the coefficients
  -- of these polynomials and `J x` their jets.
  obtain ⟨T, det_ne, triangular, interpolate⟩ := hermite m
  choose Z degree_lt short jets using interpolate
  let block (x : β × Fin (r + 1) → 𝓞 L) (i : β) (l : Fin m) := x (low (i, l))
  let A (x) (k : β × Fin (r + 1)) := (Z (block x k.1)).coeff k.2
  let J (x) : β × Fin (r + 1) → 𝓞 L := jet (.some α) (A x)
  have isLocal : DependsOnFinite (J ∘ V) := detached.dependsOnFinite.comp J
  -- The low jets are `T x` for the triangular matrix `T`, so the digit point is the same.
  have J_eq (x i) (k : Fin m) := calc J x (low (i, k))
    _ = (Polynomial.taylor α (Z (block x i))).coeff k :=
        jet_coeff α (fun _ => by grw [degree_lt, degree_le]) i (k.castLE le)
    _ = T.mulVec (block x i) k := jets _ k
  -- The matrix `B` applies `T` to each polynomial.
  let B := (1 : Matrix β β (𝓞 L)).kronecker T
  have graded : DependsOnHeavier B.toLin' (fun k => σ k.2) fun k => σ k.2 := fun k l ne =>
    anti (not_lt.1 fun lt => ne (by simp [B, triangular lt]))
  have same := calc X.digitPoint (fun k => σ k.2) (J ∘ V)
    _ = digitPoint (fun k : β × Fin m => σ k.2) fun o => J (V o) ∘ low :=
        (X.digitPoint_comp low isLocal off).symm
    _ = digitPoint (fun k : β × Fin m => σ k.2) fun o => B.toLin' (V o ∘ low) :=
        congrArg _ <| funext₂ fun o k => (J_eq (V o) k.1 k.2).trans <| by
          simp [B, block, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
    _ = digitPoint (fun k : β × Fin m => σ k.2) fun o => V o ∘ low :=
        X.digitPoint_linearMap (detached.dependsOnFinite.comp (· ∘ low))
          (by simp [B, Matrix.det_kronecker, det_ne]) graded
    _ = digitPoint (fun k => σ k.2) V := X.digitPoint_comp low detached.dependsOnFinite off
  -- So the hypothesis applies to `J ∘ V`.
  have norm_le (o i) : ‖block (V o) i‖ ≤ q :=
    (pi_norm_le_iff_of_nonneg ((house_nonneg _).trans (small o (i, 0)).1)).2 fun _ => (small o _).1
  have mem (o) : J (V o) ∈ jet (.some α) '' houseBall ρ ⊥ :=
    ⟨_, fun k => (short ..).imp_left fun le => le.trans (by grw [norm_le, room]), rfl⟩
  have full : HasFullNorm X (fun k => σ k.2) (J ∘ V) := detached.of_norm_eq isLocal congr(‖$same‖)
  rw [← same]
  exact h.nearHeightLEOn (J ∘ V) mem full

/-- **From the low orders to all orders.** Let the coordinates be `e n + 1` copies of `β`, numbered
by an order `l ≤ e n` with `n > 0`, and give the digits of the copy `l` the weights `σ l`. Let the
weights `w` be `0` or `1`, let all `σ l` vanish where `w` does, and let `w ≤ σ l` for `l < n`. If
the height bound `HeightLEMainTerm` holds for `σ` with the constant `C` on vectors of house at most
`Q ^ (R + 3 S.n)`, then it holds for `w` on all copies, with `5 (e + 1) C`, on vectors of house at
most `Q ^ (R + 2 S.n)`. A sum of `e + 1` shifts of `σ` has the constant `(e + 1) C`, and cutting it
off at one turns `C'` into `5 C'` (`heightLEMainTerm_of_cover`). -/
theorem HeightBoundParameters.HeightLEMainTerm.of_low_orders {e n : ℕ}
    {σ : ℕ → DigitProfile} {w : DigitProfile}
    (h : S.HeightLEMainTerm X C (fun k : β × Fin (e * n + 1) => σ k.2)
      (houseBall (S.cubeSide 3)))
    (pos : 0 < n) (indicator : ∀ j μ, w j μ = 0 ∨ w j μ = 1)
    (inside : ∀ l j μ, w j μ = 0 → σ l j μ = 0) (low : ∀ l < n, w ≤ σ l) :
    S.HeightLEMainTerm X (5 * ((e + 1) * C)) (fun _ : β × Fin (e * n + 1) => w)
      (houseBall (S.cubeSide 2)) := by
  -- The cyclic shift by `i n` puts weights at least `w` on the block `i n ≤ l < (i + 1) n`, so `w`
  -- is the sum of the shifts with `i ≤ e`, cut off at one. Such a shift preserves the ball.
  let start (i : ℕ) := Fin.ofNat (e * n + 1) (i * n)
  have shifted (i) : S.HeightLEMainTerm X C (fun k : β × Fin (e * n + 1) => σ (k.2 - start i).1)
      (houseBall (S.cubeSide 3)) :=
    let move := Equiv.prodCongr (.refl β) (.addRight (start i))
    h.of_comp move.toEmbedding (eq := by simp [move])
      (off := fun k off => absurd (move.surjective k) off)
  -- The shift with `i = l / n ≤ e` takes the order `l` below `n`.
  have cover (l : Fin (e * n + 1)) : ∃ i < e + 1, (l - start i).1 < n := by
    obtain ⟨i, left, right⟩ : ∃ i, i * n ≤ l ∧ l < i * n + n :=
      ⟨l / n, Nat.div_mul_le_self .., Nat.lt_div_mul_add pos⟩
    have start_eq : (start i).1 = i * n := Nat.mod_eq_of_lt (by omega)
    refine ⟨i, by nlinarith [l.2], ?_⟩
    rw [Fin.sub_val_of_le (by omega)]
    omega
  -- So these shifts cover `w`.
  exact_mod_cast heightLEMainTerm_of_cover le_rfl (fun i _ => shifted i) (fun _ => indicator)
    (fun _ _ _ => inside _) fun k j μ one =>
      (cover k.2).imp fun i => .imp_right fun lt => one.ge.trans (low _ lt j μ)

variable (X) [IsGalois ℚ L]

/-- **The height bound for a stack of any ratio `q ≥ 3`**, in terms of the parameters `S`
(`Parameters`): the auxiliary prime `Q`, unramified in `L`, a bound `n = S.n` for the number of
digits, an exponent `R` that is a multiple of `n`, a scale `ϖ` and a square root of `-1` in `L`.
They obey the inequalities of `HeightBoundParameters`: `n` is large against `Q`, and
`3 ≤ R / n < Q / log Q`. As `n` counts digits here, the number of windows is `h`. There is a `C`
such that the following holds for all large `Q`. Let `w` be the stack of the `h` intervals
`(l, q l]`, `l = 2 h a / k` with `h < k ≤ 2 h` (`windowStack`). Let `n ≥ 4 h` and `ϖ = 2 q a`.
Take `N` random integers of `L` of house
at most `Q ^ (R + 2 n)`, where `N` is a multiple of some `m` that depends on `S`. If their digit
point for the weights `w` has the largest possible norm, its height is at most
`N (R log Q ∑ⱼ ∫ wⱼ dμ + C ϖ n² log Q)` up to a small distance (`HeightLEMainTerm`). -/
theorem exists_heightLEMainTerm_windowStack {q : ℝ} (hq : 3 ≤ q) : ∃ C : ℝ≥0,
    ∀ᶠ y : ℝ in atTop, ∀ S : HeightBoundParameters L, y ≤ S.Q → ∃ m > 0,
      ∀ {h : ℕ} {a : ℝ}, 4 * h ≤ S.n → S.ϖ = 2 * q * a →
      ∀ {γ : Type} [Fintype γ], m ∣ Fintype.card γ →
        S.HeightLEMainTerm X C (fun _ : γ => windowStack q a h) (houseBall (S.cubeSide 2)) := by
  -- Pass from integers to Taylor coefficients at `α` of polynomials of degree `e n`, from these by
  -- interpolation to integers of `L`, and then cover all orders by shifts of the low ones.
  let e := Module.finrank ℚ L * 4
  -- The bound has the constant `A` on integers. Mark `m > 4 q` points.
  obtain ⟨A, on_integers⟩ := HeightBoundParameters.exists_heightLEMainTerm_windowStack_int X hq
  obtain ⟨m, lt_m⟩ := exists_nat_gt (4 * q)
  have m_pos : (0 : ℝ) < m := by linarith
  -- The integer `α` has distinct conjugates and is none of the marked points.
  obtain ⟨α, hα, off⟩ := exists_injective_smul
    ((finite_range (negMarkedPoints L m)).preimage OnePoint.coe_injective.injOn)
  -- The bound has the constant `B` on jets.
  obtain ⟨B, on_jets⟩ := exists_heightLEMainTerm_jet X off (mod_cast m_pos) (e := e)
    (by grind [Module.finrank_pos]) A
  -- Interpolation enlarges the entries by the factor `(K ^ 4) ^ n`.
  obtain ⟨K, of_jet⟩ := exists_heightLEMainTerm_of_jet X hα
  -- The constant is that of the last step. Each of the others asks for a lower bound on `Q`.
  refine ⟨5 * ((e + 1) * B), ?_⟩
  filter_upwards [eventually_ge_atTop (2 * q), eventually_ge_atTop ((4 * m) ^ e : ℝ),
    eventually_ge_atTop (K ^ 4 : ℝ)] with y q_le jets_le K_le S le_Q
  -- From now on these three bounds are read for `Q ≥ y`.
  grw [le_Q] at q_le jets_le K_le
  -- A tree has `2 ^ n` leaves, and there are `e n + 1` orders of jets. So number the integers by a
  -- set `β` of polynomials and by the orders.
  refine ⟨2 ^ S.n * (e * S.n + 1), by positivity, ?_⟩
  intro h a hn ϖ_eq γ _ ⟨N, card_eq⟩
  let β := Fin (2 ^ S.n * N)
  let κ := β × Fin (e * S.n + 1)
  let ι : κ ≃ γ := Fintype.equivOfCardEq (by simp [κ, β, card_eq, mul_right_comm])
  let w := windowStack q a h
  have indicator (j μ) : w j μ = 0 ∨ w j μ = 1 := by grind [ofCount_apply]
  -- Each passage makes the vectors one or two cubes shorter. The stacks of `t ≤ h` windows obey
  -- the bound on integer vectors up to `cubeSide 6`.
  have priced {t} (le : t ≤ h) (J : Type) [Fintype J] :
      S.HeightLEMainTerm X A (fun _ : β × J => windowStack q a t) (houseBall (S.cubeSide 6) ⊥) :=
    on_integers q_le ϖ_eq (by omega) (by simp [β, mul_assoc])
  -- So do the stairs `Γ` of `w`.
  obtain ⟨Γ, stairs : Interlaced (w + Γ) Γ, Γ_le : Γ ≤ (S.n : ℝ≥0) • w,
      Γ_priced : S.HeightLEMainTerm X (S.n * A) (fun _ : κ => Γ) (houseBall (S.cubeSide 6) ⊥)⟩ :=
    S.exists_stairs_windowStack (ι := κ) (by linarith) (by omega) fun t lt => priced lt.le _
  -- The stack lives on `(a, ϖ]`, and `2 ϖ / m = 4 q a / m ≤ a`.
  have pos : 0 < a := pos_of_mul_pos_right (ϖ_eq ▸ NNReal.coe_pos.2 S.ϖ_pos) (by linarith)
  have inside (j μ) (ne : w j μ ≠ 0) : μ ∈ Icc (2 * S.ϖ / m : ℝ) S.ϖ := by
    have count : windowCount q h (μ / a) ≠ 0 := fun zero => ne (by simp [w, ofCount_apply, zero])
    obtain ⟨lower : a < μ, upper : μ ≤ 2 * q * a⟩ := support_windowCount (by linarith) pos count
    rw [ϖ_eq, mem_Icc, div_le_iff₀ m_pos]
    exact ⟨by nlinarith, upper⟩
  -- So weights `σ` that fall with the order obey it on Taylor coefficients, and on integers of `L`
  -- of house at most `cubeSide 3`. Below the order `n` they are at least `w`.
  obtain ⟨σ, anti : Antitone σ, vanish : σ (4 * S.n) = 0,
      off_w : ∀ l j μ, w j μ = 0 → σ l j μ = 0, low : ∀ l < S.n, w ≤ σ l,
      jets : S.HeightLEMainTerm X B (fun k : κ => σ k.2)
        (jet (.some α) '' houseBall (S.cubeSide 4) ⊥)⟩ :=
    on_jets S indicator inside stairs Γ_le jets_le (priced le_rfl) Γ_priced
  have room : (K : ℝ) ^ (4 * S.n) * S.cubeSide 3 ≤ S.cubeSide 4 :=
    S.mul_cubeSide_le (by grw [pow_mul, K_le]) 3
  have falling : S.HeightLEMainTerm X B (fun k : κ => σ k.2) (houseBall (S.cubeSide 3)) :=
    of_jet anti vanish (by simp [e, mul_assoc]) room jets
  have all : S.HeightLEMainTerm X (5 * ((e + 1) * B)) (fun _ : κ => w) (houseBall (S.cubeSide 2)) :=
    falling.of_low_orders S.n_pos indicator off_w low
  exact all.of_comp ι.toEmbedding (eq := fun _ => rfl) (off := by simp)

end HeightUpperBound
