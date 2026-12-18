import Lib.BDivisor.Volume
import Lib.CommAlg.Submodule.DegreeFiltration
import Lib.Elimination.Root.PrimitiveElement

/-!
# Counting sections by degrees of fields

This file compares numbers of sections with degrees of field extensions. Let `K / k` be a function
field of dimension `n` in characteristic zero. Write `(u)` for the divisor of poles
`v ↦ log max(1, |uᵢ|ᵥ)` of a finite family `u`, and `ℓ(D)` for the dimension of the space of
sections of `D`. For `n` functions `z` the degree `[K : k(z)]` plays the part of the intersection
number `(z)ⁿ`.

For a transcendence basis `z` the volume of `(z)` is `[K : k(z)]` (`volume_poleDivisor`), since
`(z)` is pulled back from `k(z)`, where its sections are polynomials. By Noether normalisation the
divisor of poles of generators is some `(z)` (`exists_noetherNormalization`). So on a fibre many
sections give a large degree (`exists_factorial_mul_finrank_le`), and a large degree gives many
sections (`mul_pow_le_factorial_mul_finrank`), for `Lib.BDivisor.MeanValue`. This bounds
`m ↦ ℓ(m (w))` from below for generators `w` (`exists_volume_eq_and_mul_pow_le`), for
`Lib.BDivisor.EffectiveDuality`.

Reference: Chardin, Une majoration de la fonction de Hilbert et ses conséquences pour
l'interpolation algébrique, 1989; Lazarsfeld, Positivity in Algebraic Geometry I, 2004, §2.2.
-/

open Module IntermediateField Submodule Cartier Set

namespace FunctionField

variable {k K κ : Type} [Field k] [Field K] [Algebra k K] [Fintype κ] {n r d : ℕ} {w : κ → K}

/-- The fields `k(S)(T)` and `k(T)(S)` have the same index in `K`. -/
theorem finrank_adjoin_adjoin_comm (S T : Set K) :
    finrank (adjoin (adjoin k S) T) K = finrank (adjoin (adjoin k T) S) K :=
  congr(finrank ↥$(adjoin_adjoin_comm k S T) K)

/-- In dimension `n`, if `K` has finite degree over `k(z)` for `n` functions `z`, these form a
transcendence basis. An infinite degree counts as zero. -/
theorem HasDimension.isTranscendenceBasis_of_finrank_pos [HasDimension k K n] {z : Fin n → K}
    (pos : 0 < finrank (adjoin k (range z)) K) : IsTranscendenceBasis k z :=
  have := finite_of_finrank_pos pos
  (isAlgebraic_adjoin_iff_top.1 inferInstance).isTranscendenceBasis_of_le_trdeg_of_finite k z
    (by simp [HasDimension.trdeg_eq])

namespace CartierBDivisor

/-- The polynomials in `w` of degree at most `m` are sections of `m (w)`. -/
theorem affineForms_pow_le_sections (m : ℕ) :
    affineForms k (range w) ^ m ≤ (m • poleDivisor k w).sections := by
  grw [← graded_pow_le sections, affineForms, ← Option.range_elim,
    span_le.2 (range_subset_iff.2 mem_sections_hyperplaneDivisor), poleDivisor]

open MvPolynomial in
/-- The polynomials of degree at most `j` in `n` algebraically independent functions form a space of
dimension `(j + n).choose n`. -/
theorem finrank_affineForms_pow {z : Fin n → K} (hz : AlgebraicIndependent k z) (j : ℕ) :
    finrank k ↥(affineForms k (range z) ^ j) = (j + n).choose n := by
  rw [affineForms_pow_range_eq_map, ← (equivMapOfInjective (aeval z).toLinearMap hz _).finrank_eq,
    finrank_restrictTotalDegree, Fintype.card_fin]

instance : FiniteDimensional k (affineForms k (range w)) := .span_of_finite k (toFinite _)

variable [CharZero k]

/-! ### Noether normalisation -/

open MvPolynomial in
/-- **Projection from a point at infinity.** In dimension `n`, let `a` and `z₁, …, zₙ` be functions.
For suitable integers `c` the function `a` has at most the poles of the differences `zᵢ - cᵢ a`. -/
theorem exists_mem_sections_poleDivisor_sub [HasDimension k K n] (a : K) (z : Fin n → K) :
    ∃ c : Fin n → ℕ, a ∈ (poleDivisor k fun i ↦ z i - c i • a).sections := by
  -- Take an equation `Q` of `p = (1 / a, z / a)` that the first variable does not divide. It does
  -- not vanish at some point `q = (0, c)`.
  obtain rfl | ne := eq_or_ne a 0
  · exact ⟨0, zero_mem _⟩
  let p (o : Option (Fin n)) : K := o.elim 1 z / a
  obtain ⟨P, root, P_ne⟩ : ∃ P : MvPolynomial _ k, aeval p P = 0 ∧ P ≠ 0 := by
    by_contra! free
    simpa [HasDimension.trdeg_eq] using (algebraicIndependent_iff.2 free).cardinalMk_le_trdeg
  obtain ⟨_, Q, not_dvd, rfl⟩ := WfDvdMonoid.max_power_factor P_ne (prime_X (i := none)).irreducible
  replace root : aeval p Q = 0 := by simpa [p, ne] using root
  have at_infinity : (optionEquivLeft k _ Q).coeff 0 ≠ 0 := by
    rwa [Ne, ← Polynomial.X_dvd_iff, ← optionEquivLeft_X_none, map_dvd_iff]
  obtain ⟨c, -, off⟩ :=
    exists_eval_add_natCast_ne_zero at_infinity le_rfl Nat.cast_injective.injOn 0
  let q (o : Option (Fin n)) : k := o.elim 0 (c ·)
  have value : eval q Q ≠ 0 := by
    simpa [q, optionEquivLeft_elim_eval, ← Polynomial.coeff_zero_eq_eval_zero] using off
  -- Where `a` is larger than `1` and the differences, `p` would have the value `q`.
  refine ⟨c, fun v ↦ le_of_not_gt fun large ↦ ?_⟩
  have close (o) : v.1 (p o - algebraMap k K (q o)) < 1 := by
    have eq : p o - algebraMap k K (q o) = o.elim 1 (fun i ↦ z i - c i • a) / a := by
      cases o <;> simp [p, q, sub_div, ne]
    rw [eq, map_div₀, div_lt_one₀ (v.1.pos_iff.2 ne)]
    exact_mod_cast (mem_sections_hyperplaneDivisor o v).trans_lt large
  have congruent : v.1 (aeval p Q - algebraMap k K (eval q Q)) < 1 :=
    v.1.map_aeval_sub_eval_lt_one v.isOver_valuationSubring close Q
  simp [root, Valuation.IsTrivialOn.eq_one _ value] at congruent

variable {F : Type} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] [HasDimension F K r]

variable (F) in
/-- **Projection to `ℙʳ`.** Let `W` be a space of finite dimension over `k` on a fibre `K / F` of
dimension `r`. Then `W` contains `r` functions `z` such that, on the fibre, the members of `W` have
at most the poles of `z`. -/
theorem exists_subset_sections_poleDivisor {W : Submodule k K} (fg : W.FG) :
    ∃ z : Fin r → K, (∀ i, z i ∈ W) ∧ W ≤ (poleDivisor F z).sections.restrictScalars k := by
  -- Take the members of a spanning set of `W` one after another. Projection from a point adds each
  -- to the sections of `(z)`, and keeps the earlier ones.
  have := Algebra.charZero_of_charZero k F
  induction W, fg using fg_sup_span_induction with
  | bot => exact ⟨0, by simp, bot_le⟩
  | sup U a _ ih =>
    obtain ⟨z, mem, poles⟩ := ih
    obtain ⟨c, new⟩ := exists_mem_sections_poleDivisor_sub (k := F) a z
    set z' := fun i ↦ z i - c i • a
    have old : poleDivisor F z ≤ poleDivisor F z' := poleDivisor_le_iff.2 ⟨poleDivisor_nonneg,
      fun i ↦ by simpa [z'] using add_mem (mem_sections_poleDivisor i) (nsmul_mem new (c i))⟩
    exact ⟨z', fun i ↦ sub_mem_sup (mem i) (nsmul_mem (mem_span_singleton_self a) _),
      sup_le (fun _ hb ↦ sections_mono old (poles hb)) (by simpa)⟩

/-- **Noether normalisation.** Let `w` generate a fibre `K / F` of dimension `r`, and let `(w) ≤ A`.
Some sections `z` of `A` form a transcendence basis of `K / F` such that, on the fibre, the sections
of `A` have at most the poles of `z`. So `(1 : z)` is a finite projection to `ℙʳ` of the projective
variety given by the sections of `A`. -/
theorem exists_noetherNormalization [Algebra.EssFiniteType k K] (top : adjoin F (range w) = ⊤)
    {A : CartierBDivisor k K} (le : poleDivisor k w ≤ A) :
    ∃ z : Fin r → K, IsTranscendenceBasis F z ∧
      poleDivisor k z ≤ A ∧ (A.sections : Set K) ⊆ (poleDivisor F z).sections := by
  obtain ⟨nonneg, hw⟩ := poleDivisor_le_iff.1 le
  obtain ⟨z, mem, poles⟩ := exists_subset_sections_poleDivisor F (W := A.sections) .of_finite
  -- The generators `w` are integral over `F[z]`.
  have integral (i) : IsIntegral (Algebra.adjoin F (range z)) (w i) :=
    isIntegral_of_mem_polesLE (sections_le_polesLE (m := 1) (by simpa using poles (hw i)))
  have := Subalgebra.isAlgebraic_of_adjoin_eq_top _ top
    (forall_mem_range.2 fun i ↦ (integral i).isAlgebraic)
  exact ⟨z, this.isTranscendenceBasis_of_le_trdeg_of_finite F z (by simp [HasDimension.trdeg_eq]),
    poleDivisor_le_iff.2 ⟨nonneg, mem⟩, poles⟩

/-- Each b-divisor is at most the divisor of poles of a transcendence basis. -/
theorem exists_isTranscendenceBasis_le_poleDivisor [HasDimension k K n] (D : CartierBDivisor k K) :
    ∃ z : Fin n → K, IsTranscendenceBasis k z ∧ D ≤ poleDivisor k z := by
  -- Let `(y)` bound `D` and `(S)`, for generators `S`. Normalise the sections of `(y)`.
  obtain ⟨S, top⟩ := fg_top k K
  obtain ⟨_, y, le⟩ := (D ⊔ poleDivisor k ((↑) : S → K)).exists_le_poleDivisor
  obtain ⟨D_le, S_le⟩ := sup_le_iff.1 le
  obtain ⟨z, basis, -, poles : ((poleDivisor k y).sections : Set K) ⊆ (poleDivisor k z).sections⟩ :=
    exists_noetherNormalization (F := k) (by simpa using top) S_le
  -- The `y i` are sections of `(y)`, so of `(z)`.
  have le_z : poleDivisor k y ≤ poleDivisor k z :=
    poleDivisor_le_iff.2 ⟨poleDivisor_nonneg, fun i ↦ poles (mem_sections_poleDivisor i)⟩
  exact ⟨z, basis, D_le.trans le_z⟩

/-! ### The volume of a divisor of poles is a degree -/

open Filter in
/-- For a transcendence basis `z` the volume of `(z)` is the degree `[K : k(z)]`. -/
theorem volume_poleDivisor [HasDimension k K n] {z : Fin n → K} (hz : IsTranscendenceBasis k z) :
    (poleDivisor k z).volume = finrank (adjoin k (range z)) K := by
  -- The divisor `(z)` is pulled back from `F = k(z)`, so it is enough to find volume one there.
  have := hz.finiteDimensional_adjoin
  let F := adjoin k (range z)
  let ξ (i) : F := ⟨z i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hξ : IsTranscendenceBasis k ξ := .of_comp_algebraMap (A' := K) hz
  have : HasDimension k F n := hξ.hasDimension inferInstance
  suffices (poleDivisor k ξ).volume = 1 by
    simpa [this] using! volume_pullback K (poleDivisor k ξ)
  -- On `F` the sections of `t (z)` are the polynomials of degree at most `t`.
  have count (t : ℕ) : (t • poleDivisor k ξ).ell = (t + n).choose n := by
    have polynomials : (t • poleDivisor k ξ).sections ≤ affineForms k (range ξ) ^ t := fun _ mem ↦
      mem_affineForms_pow_range_iff_exists_aeval.2 (exists_aeval_eq_of_mem_polesLE hξ.1
        (adjoin_range_coord_eq_top k z) (sections_le_polesLE mem))
    rw [ell, polynomials.antisymm (affineForms_pow_le_sections t), finrank_affineForms_pow hξ.1]
  -- So `n! ℓ((t - n) (z)) / tⁿ` is `t (t - 1) ⋯ (t - n + 1) / tⁿ`, which tends to one.
  have limit : Tendsto (fun t : ℕ ↦ (t.descFactorial n / t ^ n : ℝ)) atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one ((eventually_ne_atTop 0).mono fun _ ne ↦
      pow_ne_zero n (mod_cast ne))).1 (isEquivalent_descFactorial n)
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_volume _ (-(n • poleDivisor k ξ))) limit ?_
  filter_upwards [eventually_ge_atTop n] with t ht
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [add_nsmul, add_neg_cancel_right, count, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]

/-! ### Sections and degrees on a fibre -/

variable (top : adjoin k (range w) = ⊤)
include top

variable (F) in
/-- **Many sections give a large degree.** Let `w` generate `K / k`, and let the fibre `K / F` have
dimension `r`. If `D ≥ 0` has rank `ρ` over `F` (its sections span a space of dimension `ρ`), some
`r` sections `z` of `D + (r + 1) (w)` are a transcendence basis over `F` with
`[K : F(z)] ≥ r! ρ`. -/
theorem exists_factorial_mul_finrank_le [Algebra.EssFiniteType k K] {D : CartierBDivisor k K}
    (nonneg : 0 ≤ D) : ∃ z : Fin r → K,
      IsTranscendenceBasis F z ∧ poleDivisor k z ≤ D + (r + 1) • poleDivisor k w ∧
        r.factorial * (D.sections : Set K).finrank F ≤ finrank (adjoin F (range z)) K := by
  -- Take Noether coordinates `z` on the fibre for the sections of `A = D + (r + 1) (w) ≥ (w)`.
  set A := D + (r + 1) • poleDivisor k w
  replace top : adjoin F (range w) = ⊤ := adjoin_eq_top_of_adjoin_eq_top k top
  obtain ⟨z, basis, le, poles⟩ := exists_noetherNormalization top (A := A)
    (le_add_of_nonneg_of_le nonneg (le_self_nsmul poleDivisor_nonneg r.succ_ne_zero))
  -- On the fibre the sections of `D` are sections of `(z) - (r + 1) (w)`.
  have on_fibre (f) (hf : f ∈ D.sections) :
      f ∈ (poleDivisor F z - (r + 1) • poleDivisor F w).sections := by
    rw [poleDivisor.eq_1 F w, ← hyperplaneDivisor_pow,
      mem_sections_sub_hyperplaneDivisor (by simp [funext_iff, Option.forall])]
    intro o
    exact poles (mul_mem_sections hf (pow_mem_sections (mem_sections_hyperplaneDivisor o) _))
  refine ⟨z, basis, le, ?_⟩
  -- Apply Fujita's bound on the fibre. The volume of `(z)` is the degree.
  have := Algebra.charZero_of_charZero k F
  rify
  calc (r.factorial * (D.sections : Set K).finrank F : ℝ)
    _ ≤ r.factorial * (poleDivisor F z - (r + 1) • poleDivisor F w).ell := by
      grw [Set.finrank, Submodule.finrank_mono (span_le.2 on_fibre), ell]
    _ ≤ (poleDivisor F z).volume :=
      factorial_mul_ell_le_volume (Algebra.isAlgebraic_adjoin_of_adjoin_eq_top top) <| by
        grw [nsmul_le_nsmul_left poleDivisor_nonneg r.le_succ, sub_add_cancel]
    _ = finrank (adjoin F (range z)) K := volume_poleDivisor basis

/-- **A large degree gives many sections.** Let `w` generate `K / k`, and let the fibre `K / F` have
dimension `r`. If `r` sections `z` of `N ≥ 0` have `[K : F(z)] = d`, then `j N + d (w)` has rank at
least `d jʳ / r!` over `F`. -/
theorem mul_pow_le_factorial_mul_finrank [Algebra.EssFiniteType k K] {z : Fin r → K}
    (degree : finrank (adjoin F (range z)) K = d) {N : CartierBDivisor k K}
    (le : poleDivisor k z ≤ N) (j : ℕ) : d * j ^ r ≤
      r.factorial * ((j • N + d • poleDivisor k w).sections : Set K).finrank F := by
  -- Over `E = F(z)` there is a basis `b` of polynomials in `w` of degree less than `d`.
  obtain rfl | pos := d.eq_zero_or_pos
  · simp
  subst degree
  set E := adjoin F (range z)
  have hz := HasDimension.isTranscendenceBasis_of_finrank_pos pos
  have := hz.finiteDimensional_adjoin
  have := Algebra.charZero_of_charZero k E
  obtain ⟨b, low⟩ : ∃ b : Basis (Fin (finrank E K)) E K,
      ∀ i : Fin _, b i ∈ affineForms k (range w) ^ i.1 :=
    Field.exists_basis_mem_graded (affineForms k (range w) ^ ·)
      (adjoin_eq_top_of_adjoin_eq_top k top)
      fun i ↦ by simpa using mem_affineForms (mem_range_self i)
  have hb (i) : b i ∈ (finrank E K • poleDivisor k w).sections :=
    affineForms_pow_le_sections _ (affineForms_pow_mono subset_rfl i.2.le (low i))
  -- The space `V ⊆ E` of polynomials of degree at most `j` in `z` is spanned by sections of `j N`.
  let ξ (i) : E := ⟨z i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  let V := affineForms F (range ξ) ^ j
  have V_le : V.map E.val.toLinearMap ≤ span F ((j • N).sections : Set K) := by
    grw [← sections_mono (nsmul_le_nsmul_right le j), ← affineForms_pow_le_sections, span_coe_pow]
    simp [V, Submodule.map_pow, affineForms, Submodule.map_span, image_insert_eq, ← range_comp', ξ]
  -- So the products of `V` with the `b i`, which are independent over `E`, lie in the span `W`.
  let W := span F ((j • N + finrank E K • poleDivisor k w).sections : Set K)
  have products (i) : span F ((j • N).sections : Set K) ≤ W.comap (.mulRight F (b i)) :=
    span_le.2 fun _ hf ↦ subset_span (mul_mem_sections hf (hb i))
  have count := b.linearIndependent.card_mul_finrank_le (V := V) (W := W)
    fun c hc i ↦ products i (V_le ⟨c, hc, rfl⟩)
  rw [finrank_affineForms_pow (hz.1.of_comp (x := ξ) E.val), Fintype.card_fin] at count
  grw [Set.finrank, ← count, mul_left_comm, ← Nat.succ_pow_le_factorial_mul_choose,
    ← j.le_add_right 1]

/-- **A lower bound for `ℓ(m (w))`.** Let `w` generate `K / k`, of dimension `n`. The volume of
`(w)` is an integer `d`, the degree of the variety with the coordinates `w`, and `(j + d) (w)` has
at least `d jⁿ / n!` independent sections. -/
theorem exists_volume_eq_and_mul_pow_le [HasDimension k K n] :
    ∃ d : ℕ, (poleDivisor k w).volume = d ∧
      ∀ j : ℕ, d * j ^ n ≤ n.factorial * ((j + d) • poleDivisor k w).ell := by
  -- Take Noether coordinates `z`, with `(z) = (w)`. So `d = [K : k(z)]`.
  obtain ⟨z, hz, le, poles⟩ := exists_noetherNormalization (k := k) top le_rfl
  have same : poleDivisor k z = poleDivisor k w := le.antisymm
    (poleDivisor_le_iff.2 ⟨poleDivisor_nonneg, fun i ↦ poles (mem_sections_poleDivisor i)⟩)
  let d := finrank (adjoin k (range z)) K
  refine ⟨d, by rw [← same, volume_poleDivisor hz], fun j ↦ ?_⟩
  -- The `z i` are sections of `N = (w)`, and the rank over `F = k` is the dimension `ℓ`.
  have rank : d * j ^ n ≤ n.factorial *
      ((j • poleDivisor k w + d • poleDivisor k w).sections : Set K).finrank k :=
    mul_pow_le_factorial_mul_finrank top rfl le j
  rwa [Set.finrank, span_eq, ← add_nsmul] at rank

end CartierBDivisor

end FunctionField
