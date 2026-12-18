import Lib.BDivisor.Pencil

/-!
# The volume of a b-divisor, and big b-divisors

This file defines the volume of a b-divisor and proves that it is a limit. Let `K / k` be a function
field of dimension `n` in characteristic zero. A b-divisor `D` is a `ℚ`-Cartier divisor on a model
of `K`, up to pull-back to higher models, `ℓ(D)` is the dimension over `k` of its space of sections,
and `(x)` is the divisor of poles of a finite family `x` of functions.

For every b-divisor `B`, the quotient `n! ℓ(t D + B) / tⁿ` tends to the volume of `D` as the
integer `t` tends to infinity (`tendsto_volume`). Two facts give the limit:
`lⁿ ℓ(D) ≤ ℓ(l (D + n (z)))` for a transcendence basis `z`, and, as `ℓ` is convex along pencils, a
change of `B` alters `ℓ(t D + B)` by `o(tⁿ)`. The volume is monotone, homogeneous of degree `n`,
and multiplied by the degree on a finite extension (`volume_pullback`). A b-divisor is *big* if its
volume is positive. Then each `m D - B` has a section for some `m > 0` (Kodaira's lemma,
`IsBig.exists_mem_sections`), and conversely a section of `m D - A` with `A` big makes `D` big
(`IsBig.of_mem_sections`). As `(z)` is big, bigness passes up and down algebraic extensions
(`IsBig.pullback`, `IsBig.of_pullback`). The volume is used for duality, Seshadri
constants and curvature masses in `Lib.BDivisor`, and in `New.Curves.SharpMordell.MilnorWood`.

Reference: Lazarsfeld, Positivity in Algebraic Geometry, 2004, I 2.2, II 11.4; Boucksom, Favre,
Jonsson, Differentiability of volumes of divisors, 2006, Thm 3.2; cf. Lazarsfeld, Mustață 2009, Thm
2.13.
-/

open Filter Module Topology

noncomputable section

namespace FunctionField.CartierBDivisor

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    {D D' A B H : CartierBDivisor k K} {m : ℕ} {c : ℝ}

/-- The volume of `D`: the limit of `n! ℓ(t D) / tⁿ` as `t → ∞`, where `n` is the dimension of
`K / k`. The limit exists in characteristic zero (`tendsto_volume`). For an ample divisor on a model
it is the self-intersection number `Dⁿ`. -/
def volume (D : CartierBDivisor k K) : ℝ :=
  let n := (Algebra.trdeg k K).toNat
  n.factorial * limUnder atTop fun t : ℕ ↦ ((t • D).ell / t ^ n : ℝ)

/-- A b-divisor is big if its volume is positive. -/
def IsBig (D : CartierBDivisor k K) : Prop := 0 < D.volume

variable [CharZero k] [HasDimension k K n]
include n

/-- Changing `B` changes the number of sections of `m (t D + B)` by `o((m t)ⁿ)` as `t → ∞`,
uniformly in `m`. -/
theorem eventually_ell_lt_add (D B B' : CartierBDivisor k K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ m > (0 : ℕ),
      (m • (t • D + B)).ell < (m • (t • D + B')).ell + ε * (m * t) ^ n := by
  -- Take a divisor of poles `V ≥ B, B - B'`. By convexity, subtracting the divisor of poles `m V`
  -- from `m X` lowers `ℓ` by at most `ℓ(m (X + t V)) / t ≤ C (m t)ⁿ / t`.
  obtain ⟨_, x, sup_le⟩ := (B ⊔ (B - B')).exists_le_poleDivisor
  obtain ⟨le, sub_le⟩ := sup_le_iff.1 sup_le
  set V := poleDivisor k x
  obtain ⟨C, growth⟩ := (D + 2 • V).exists_ell_nsmul_le (n := n)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (C : ℝ)).eventually_lt_const hε] with t ht small m hm
  set X := t • D + B with X_eq
  have last : m • X + t • m • V ≤ (m * t) • (D + 2 • V) := by
    grw [X_eq, le.trans (le_self_nsmul poleDivisor_nonneg ht.ne')]
    exact le_of_eq (by module)
  have count := calc t * (m • X).ell
    _ ≤ t * (m • X - m • V).ell + (m • X + t • m • V).ell := by
      simpa only [poleDivisor_pow] using mul_ell_le_add (x ^ m) (m • X) t
    _ ≤ t * (m • (X - V)).ell + C * (m * t) ^ n := by
      grw [last, (growth _ (mul_pos hm ht)).2, smul_sub]
    _ ≤ t * (m • (t • D + B')).ell + C * (m * t) ^ n := by
      grw [← sub_le, add_sub_assoc, sub_sub_cancel]
  rify at count
  grw [← small]
  simpa [field, mul_comm] using count

/-- **The volume is a limit**: for every b-divisor `B`, the quotient `n! ℓ(t D + B) / tⁿ` tends to
the volume of `D` as the integer `t` tends to infinity. -/
theorem tendsto_volume (D B : CartierBDivisor k K) :
    Tendsto (fun t : ℕ ↦ (n.factorial * (t • D + B).ell / t ^ n : ℝ)) atTop (𝓝 D.volume) := by
  -- Write `a B t` for `ℓ(t D + B) / tⁿ`. A change of `B` changes it by `o(1)`.
  let a (B) (t : ℕ) : ℝ := (t • D + B).ell / t ^ n
  have twist (B B') {ε} (hε : 0 < ε) : ∀ᶠ t in atTop, a B t < a B' t + ε := by
    filter_upwards [eventually_gt_atTop 0, eventually_ell_lt_add D B B' hε] with t ht lt
    simpa [a, field, mul_comm] using lt 1 one_pos
  -- The limit is the supremum `σ` of the `a (-Z) s`, where `Z = n (z)` is as in Fujita's bound.
  obtain ⟨z, hz⟩ := HasDimension.exists_isTranscendenceBasis k K
  let Z := n • poleDivisor k z
  let σ := ⨆ s : ℕ+, a (-Z) s
  suffices limit : ∀ B, Tendsto (a B) atTop (𝓝 σ) by
    simpa only [volume, HasDimension.trdeg_eq, Cardinal.toNat_natCast, ← (limit 0).limUnder_eq, a,
      add_zero, mul_div_assoc] using (limit B).const_mul _
  refine fun B ↦ tendsto_order.2 ⟨fun c lt ↦ ?lower, fun c lt ↦ ?upper⟩
  case lower =>
    -- Let `c < a (-Z) s`. Rounding `t` up to a multiple `q s` adds at most `s V` to `t D`.
    obtain ⟨⟨s, hs⟩, lt : c < a (-Z) s⟩ := exists_lt_of_lt_ciSup lt
    obtain ⟨V, nonneg, D_le⟩ := exists_ge_ge 0 D
    filter_upwards [twist (s • V) B (sub_pos.2 lt), eventually_gt_atTop 0] with t twist ht
    obtain ⟨q, i, le, eq⟩ : ∃ q, ∃ i ≤ s, q * s = t + i :=
      ⟨t / s + 1, s - t % s, by simp, by
        linarith [Nat.div_add_mod' t s, Nat.sub_add_cancel (Nat.mod_lt t hs).le]⟩
    have fujita := calc t ^ n * (s • D + -Z).ell
      _ ≤ s ^ n * (q ^ n * (s • D + -Z).ell) := by
        grw [← mul_assoc, ← mul_pow, mul_comm s, eq, ← le_self_add]
      _ ≤ s ^ n * (q • s • D).ell := by
        grw [pow_mul_ell_le hz.isAlgebraic (neg_add_cancel_right ..).le (by grind)]
      _ ≤ s ^ n * (t • D + s • V).ell := by
        grw [smul_smul, eq, add_nsmul, ← nsmul_le_nsmul_left nonneg le, ← D_le]
    have reached : a (-Z) s ≤ a (s • V) t := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm, mul_comm _ (_ ^ n)]
      exact_mod_cast fujita
    linarith
  case upper =>
    obtain ⟨C, growth⟩ := D.exists_ell_nsmul_le (n := n)
    have nonpos : -Z ≤ 0 := neg_nonpos.2 (nsmul_nonneg poleDivisor_nonneg n)
    have bounded : BddAbove (Set.range fun s : ℕ+ ↦ a (-Z) s) :=
      ⟨C, Set.forall_mem_range.2 fun s ↦ (div_le_iff₀ (by positivity)).2
        (by grw [nonpos, add_zero, (growth s s.2).2, Nat.cast_mul, Nat.cast_pow])⟩
    filter_upwards [twist B (-Z) (sub_pos.2 lt), eventually_gt_atTop 0] with t twist ht
    linarith [show a (-Z) t ≤ σ from le_ciSup bounded ⟨t, ht⟩]

theorem volume_nonneg (D : CartierBDivisor k K) : 0 ≤ D.volume :=
  ge_of_tendsto' (tendsto_volume D 0) fun _ ↦ by positivity

/-- If `n! ℓ(t D + A) + c tⁿ ≤ n! ℓ(t D' + B)` for all `t > 0`, then `vol D + c ≤ vol D'`. -/
theorem volume_add_le_of_ell (count : ∀ t > (0 : ℕ),
    n.factorial * (t • D + A).ell + c * t ^ n ≤ n.factorial * (t • D' + B).ell) :
    D.volume + c ≤ D'.volume := by
  refine le_of_tendsto_of_tendsto ((tendsto_volume D A).add_const c) (tendsto_volume D' B) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  grw [← count t ht, div_add' _ _ _ (by positivity)]

/-- If `ℓ(m D) ≤ ℓ(m D')` for all integers `m ≥ 0`, then `vol D ≤ vol D'`. -/
theorem volume_le_of_ell_le (le : ∀ m : ℕ, (m • D).ell ≤ (m • D').ell) : D.volume ≤ D'.volume :=
  le_of_tendsto_of_tendsto' (tendsto_volume D 0) (tendsto_volume D' 0) fun m ↦ by
    grw [add_zero, add_zero, le]

@[gcongr] theorem volume_mono_of_le (le : D ≤ D') : D.volume ≤ D'.volume :=
  volume_le_of_ell_le fun m ↦ by grw [le]

/-- If `ℓ(m D) ≤ C (m + 1)ⁿ` for all `m`, then `vol D ≤ n! C`. -/
theorem volume_le_factorial_mul {C : ℕ} (growth : ∀ m : ℕ, (m • D).ell ≤ C * (m + 1) ^ n) :
    D.volume ≤ n.factorial * C := by
  refine le_of_tendsto' ((tendsto_volume D (-D)).comp (tendsto_add_atTop_nat 1)) fun m ↦ ?_
  grw [Function.comp_apply, succ_nsmul, add_neg_cancel_right, growth]
  simp [field]

/-- The volume is homogeneous of degree `n`. -/
theorem volume_nsmul (m : ℕ) (D : CartierBDivisor k K) : (m • D).volume = m ^ n * D.volume := by
  obtain rfl | hm := m.eq_zero_or_pos
  · -- The zero divisor has volume zero if `n > 0`, and all b-divisors are zero if `n = 0`.
    obtain rfl | hn := eq_or_ne n 0
    · simp [eq_zero_of_hasDimension_zero D]
    · simpa [hn] using tendsto_nhds_unique (tendsto_volume 0 0)
        (by simpa using tendsto_const_div_pow _ n hn)
  -- The quotient `n! ℓ(t (m D)) / tⁿ` is `mⁿ` times the quotient for `D` at `t m`.
  refine tendsto_nhds_unique (tendsto_volume _ 0) ?_
  convert ((tendsto_volume D 0).comp (tendsto_id.atTop_mul_const' hm)).const_mul (m ^ n : ℝ) using
    2 with t
  simp [mul_smul, mul_pow, field]

omit n [CharZero k] [HasDimension k K n] in
/-- Adding a principal divisor does not change the volume. -/
theorem volume_add_principal {f : K} (ne : f ≠ 0) : (D + principal k f).volume = D.volume := by
  simp only [volume, smul_add, ← principal_pow, ell_add_principal (pow_ne_zero _ ne)]

/-- If `vol D < c`, then `vol(t D + B) < c tⁿ` for all large integers `t`. -/
theorem eventually_volume_add_lt (lt : D.volume < c) (B : CartierBDivisor k K) :
    ∀ᶠ t : ℕ in atTop, (t • D + B).volume < c * t ^ n := by
  -- The term `B` adds `o(tⁿ)` to the volume, as it does to the number of sections.
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) n.factorial
  filter_upwards [eventually_gt_atTop 0, eventually_ell_lt_add D B 0 hε] with t ht count
  have twist : (t • D + B).volume ≤ (t • D).volume + n.factorial * ε * t ^ n := by
    refine add_neg_le_iff_le_add.1 (volume_add_le_of_ell (A := 0) (B := 0) fun m hm ↦ ?_)
    simpa [field, mul_pow, mul_comm, mul_left_comm] using (count m hm).le
  grw [twist, volume_nsmul, small]
  linarith

/-- **Fujita's bound** for the volume. Let `K` be algebraic over `k(x)`, and let `(x)` be the
divisor of poles of `x`. If `D + n (x) ≤ N`, then `n! ℓ(D) ≤ vol N`. The name refers to Fujita's
approximation theorem, which is another statement. -/
theorem factorial_mul_ell_le_volume {σ : Type} [Fintype σ] {x : σ → K}
    (algebraic : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K) {N : CartierBDivisor k K}
    (le : D + n • poleDivisor k x ≤ N) : n.factorial * D.ell ≤ N.volume := by
  refine ge_of_tendsto (tendsto_volume _ 0) ((eventually_gt_atTop 0).mono fun m hm ↦ ?_)
  grw [add_zero, ← pow_mul_ell_le algebraic le hm.ne']
  simp [field]

/-! ### Big b-divisors -/

theorem IsBig.mono (hD : D.IsBig) (le : D ≤ D') : D'.IsBig :=
  hD.trans_le (volume_mono_of_le le)

/-- A positive multiple of a big b-divisor is big. -/
theorem IsBig.nsmul (hD : D.IsBig) (hm : 0 < m) : (m • D).IsBig :=
  (mul_pos (by positivity) hD).trans_eq (volume_nsmul m D).symm

/-- If a multiple of `D` lies above a big b-divisor, then `D` is big. -/
theorem IsBig.of_le_nsmul (hA : A.IsBig) (le : A ≤ m • D) : D.IsBig :=
  pos_of_mul_pos_right ((hA.mono le).trans_eq (volume_nsmul m D)) (by positivity)

/-- **Kodaira's lemma.** If `D` is big, then for every b-divisor `B` the difference `m D - B` has a
nonzero section for some integer `m > 0`. -/
theorem IsBig.exists_mem_sections (big : D.IsBig) (B : CartierBDivisor k K) :
    ∃ m > (0 : ℕ), ∃ f ∈ (m • D - B).sections, f ≠ 0 := by
  -- The quotient `n! ℓ(m D - B) / mⁿ` tends to `vol D > 0`.
  obtain ⟨m, hm, pos⟩ :=
    ((eventually_gt_atTop 0).and ((tendsto_volume D (-B)).eventually_const_lt big)).exists
  rw [← sub_eq_add_neg] at pos
  refine ⟨m, hm, Submodule.exists_mem_ne_zero_of_ne_bot fun bot ↦ ?_⟩
  simp [ell, Submodule.finrank_eq_zero.2 bot] at pos

/-- A big b-divisor becomes effective if some `P` is added that changes no volume. In the proof `P`
is a rational multiple of the divisor of a function. -/
theorem IsBig.exists_nonneg_add (big : A.IsBig) :
    ∃ P, 0 ≤ A + P ∧ ∀ X : CartierBDivisor k K, (X + P).volume = X.volume := by
  -- Take `m P = div h` for a section `h ≠ 0` of some `m A`.
  obtain ⟨m, hm, h, mem, ne⟩ := big.exists_mem_sections 0
  obtain ⟨P, eq⟩ := (principal k h).exists_nsmul_eq hm
  have effective : 0 ≤ m • (A + P) := by simpa [eq, mem_sections_iff_nonneg ne] using mem
  have same (X : CartierBDivisor k K) : (m • (X + P)).volume = (m • X).volume := by
    rw [smul_add, eq, volume_add_principal ne]
  exact ⟨P, by simpa [le_def, hm, -smul_add] using effective,
    by simpa [volume_nsmul m, hm.ne', -smul_add] using same⟩

/-- Adding a big b-divisor does not lower the volume. -/
theorem IsBig.volume_le_volume_add (big : A.IsBig) (D : CartierBDivisor k K) :
    D.volume ≤ (D + A).volume := by
  obtain ⟨P, nonneg, same⟩ := big.exists_nonneg_add
  grw [← same (D + A), add_assoc, ← nonneg, add_zero]

omit n [HasDimension k K n] in
/-- If `D` is big and `x` is a finite family, then some multiple `m • D` has a section `s ≠ 0` such
that all `x a * s` are also sections of it. -/
theorem IsBig.exists_mul_mem_sections_nsmul [Algebra.EssFiniteType k K] (big : D.IsBig) {σ : Type}
    [Fintype σ] (x : σ → K) :
    ∃ (m : ℕ) (s : K), s ≠ 0 ∧ ∀ t ∈ insert 1 (Set.range x), t * s ∈ (m • D).sections := by
  obtain ⟨_, _⟩ := exists_hasDimension k K
  obtain ⟨m, -, s, hs, s_ne⟩ := big.exists_mem_sections (poleDivisor k x)
  exact ⟨m, s, s_ne, by simpa [mul_comm s] using mem_sections_sub_poleDivisor.1 hs⟩

/-- If `m D - A` has a section `f ≠ 0` for some big `A`, then `D` is big. -/
theorem IsBig.of_mem_sections (hA : A.IsBig) {f : K} (hf : f ∈ (m • D - A).sections)
    (ne : f ≠ 0) : D.IsBig := by
  -- The b-divisor `m D + div f` lies above `A` and has the volume of `m D`.
  have le : A ≤ m • D + principal k f := by
    simpa [mem_sections_iff_nonneg ne, sub_add_eq_add_sub] using hf
  have big : (m • D).IsBig := (hA.mono le).trans_eq (volume_add_principal ne)
  exact big.of_le_nsmul le_rfl

/-- The sum of two big b-divisors is big. -/
theorem IsBig.add (hD : D.IsBig) (hH : H.IsBig) : (D + H).IsBig :=
  hD.trans_le (hH.volume_le_volume_add D)

/-- If `H` is big, then for any `D` the b-divisor `m H - D` is big for some integer `m > 0`. -/
theorem IsBig.exists_nsmul_sub (hH : H.IsBig) (D : CartierBDivisor k K) :
    ∃ m > (0 : ℕ), (m • H - D).IsBig := by
  obtain ⟨m, hm, f, hf, ne⟩ := hH.exists_mem_sections (D + H)
  exact ⟨m, hm, hH.of_mem_sections (m := 1) (by simpa [sub_sub] using hf) ne⟩

/-- If `K` is algebraic over `k(x)`, the divisor of poles of the finite family `x` is big. -/
theorem isBig_poleDivisor {σ : Type} [Fintype σ] {x : σ → K}
    (algebraic : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K) :
    (poleDivisor k x).IsBig := by
  -- Fujita's bound for the zero divisor, which has the section `1`.
  have one : 1 ∈ (0 : CartierBDivisor k K).sections := one_mem_sections.2 le_rfl
  have big : (n • poleDivisor k x).IsBig :=
    calc (0 : ℝ) < n.factorial * (0 : CartierBDivisor k K).ell := mod_cast mul_pos n.factorial_pos
          (finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, one⟩, by simp⟩)
      _ ≤ _ := factorial_mul_ell_le_volume algebraic (zero_add _).le
  exact big.of_le_nsmul le_rfl

/-- Let `F / k₀` be a function field of the same dimension `n` as `K / k`, with `F ⊆ K` and
`k₀ ⊆ k`. Let `x` be functions in `F` that form a transcendence basis of `K / k`. Then the pull-back
of a big b-divisor of `F / k₀` to `K / k` is big. -/
theorem IsBig.pullback {k₀ F σ : Type} [Field k₀] [Field F] [Algebra k₀ F] [Algebra k₀ k]
    [Algebra F K] [Algebra k₀ K] [IsScalarTower k₀ F K] [IsScalarTower k₀ k K] [Fintype σ]
    [CharZero k₀] [HasDimension k₀ F n] {x : σ → F} {D : CartierBDivisor k₀ F} (hD : D.IsBig)
    (hx : IsTranscendenceBasis k (algebraMap F K ∘ x)) : (pullback k K D).IsBig := by
  -- Some `m D - (x)` has a section, on `F` and hence on `K`.
  obtain ⟨m, -, f, hf, ne⟩ := hD.exists_mem_sections (poleDivisor k₀ x)
  exact (isBig_poleDivisor hx.isAlgebraic).of_mem_sections
    (by simpa using algebraMap_mem_sections_pullback (k' := k) (E := K) hf) (by simpa)

/-- The volume of the pull-back of `D` to a finite extension `L / K` is `[L : K]` times that of
`D`. -/
theorem volume_pullback (L : Type) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    [FiniteDimensional K L] (D : CartierBDivisor k K) :
      (pullback k L D).volume = finrank K L * D.volume := by
  -- Let `e` be a basis of `L / K` and `B` its hyperplane divisor.
  have : CharZero K := Algebra.charZero_of_charZero k K
  have : HasDimension k L n := .of_finite K L
  let e := finBasis K L
  let B := hyperplaneDivisor k e
  have e_mem (i) : e i ∈ B.sections := mem_sections_hyperplaneDivisor i
  have below := (tendsto_volume D 0).const_mul (finrank K L : ℝ)
  refine le_antisymm (le_of_tendsto_of_tendsto' (tendsto_volume _ (-B)) below fun m ↦ ?_)
    (le_of_tendsto_of_tendsto' below (tendsto_volume _ B) fun m ↦ ?_)
  · -- The coordinates of a section `f` of `m D - B` in the dual basis are the traces of the `f eᵢ`.
    have traces (f) (hf : f ∈ (m • pullback k L D + -B).sections) (i) :
        e.traceDual.repr f i ∈ (m • D).sections := by
      simpa using trace_mem_sections (by simpa using mul_mem_sections hf (e_mem i))
    grw [ell, e.traceDual.finrank_le_card_mul traces, add_zero, Fintype.card_fin, Nat.cast_mul,
      mul_left_comm, mul_div_assoc, ell]
  · -- For sections `c` of `m D` the products `c eᵢ` are sections of `m D + B`.
    have products (c) (hc : c ∈ (m • D).sections) (i) :
        c • e i ∈ (m • pullback k L D + B).sections := by
      simpa [Algebra.smul_def] using
        mul_mem_sections (algebraMap_mem_sections_pullback hc) (e_mem i)
    grw [ell, ell, ← e.linearIndependent.card_mul_finrank_le products, add_zero, Fintype.card_fin,
      Nat.cast_mul, mul_left_comm, ← mul_div_assoc]

open IntermediateField in
/-- If the pull-back of `D` to an algebraic extension `E / k'` of `K / k` is big, then `D` is
big. -/
theorem IsBig.of_pullback {k' E : Type} [Field k'] [Field E] [Algebra k k'] [Algebra k' E]
    [Algebra K E] [Algebra k E] [IsScalarTower k K E] [IsScalarTower k k' E]
    [Algebra.IsAlgebraic k k'] [Algebra.IsAlgebraic K E] [HasDimension k' E n]
    (big : (CartierBDivisor.pullback k' E D).IsBig) : D.IsBig := by
  -- Let `z` be a transcendence basis and `g` a nonzero section of `m D - (z)` on `E`. Then `D`
  -- has positive volume on the finite extension `K(g)`, where it is a multiple of that on `K`.
  have : CharZero k' := Algebra.charZero_of_charZero k k'
  obtain ⟨z, hz⟩ := HasDimension.exists_isTranscendenceBasis k K
  obtain ⟨m, -, g, hg, g_ne⟩ :=
    big.exists_mem_sections (CartierBDivisor.pullback k' E (poleDivisor k z))
  have : HasDimension k K⟮g⟯ n := .of_finite K _
  have mem : AdjoinSimple.gen K g ∈
      (CartierBDivisor.pullback k K⟮g⟯ (m • D - poleDivisor k z)).sections :=
    mem_sections_of_pullback (k' := k') (E := E) hg
  have above : (CartierBDivisor.pullback k K⟮g⟯ D).IsBig :=
    (isBig_poleDivisor hz.algebraMap_comp.isAlgebraic).of_mem_sections
      (by simpa using mem) (by simpa [Subtype.ext_iff])
  simpa [IsBig, volume_pullback, finrank_pos] using above

end FunctionField.CartierBDivisor
