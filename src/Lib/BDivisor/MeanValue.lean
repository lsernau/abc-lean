import Lib.BDivisor.HilbertFunction

/-!
# The mean value inequality for volumes

This file proves the inequality from which `Lib.BDivisor.Duality` derives the duality between
pseudo-effective divisors and curves. Let `K / k` be a function field of dimension `n` and
characteristic zero. A b-divisor is a divisor on all models of `K` at once, `ℓ` counts its
independent sections, and `(x)` is the divisor of poles of a finite family `x`; for one function
it is a *pencil*. A curve through the generic point is an extension `K / F` of
transcendence degree one, for an intermediate field `F` of `K / k`.

Let `(x)` have at most the degree of `(u)` on these curves. Then adding `(u)` gains at least as much
volume as subtracting `(x)` loses (`IsNonnegOnMovableCurves.two_mul_volume_le`). The loss of
sections is at most the rank `ρ` over `k(y)` of the sections of `D`, for a general pencil
`(y) ≤ (x)`. So some `n - 1` functions `z` have `[K : k(y, z)] ≥ (n - 1)! ρ`. On the curve
`K / k(z)` a pencil `(g) ≤ (u)` has at least the degree of `(y)`, by Siu's inequality
(`volume_le_volume_sub_add`), and the degree `[K : k(g, z)]` bounds the gain from below
(`volume_add_mul_le`). The resulting bound (`factorial_mul_ell_add_volume_le`) with `u = x` is also
used in `Lib.BDivisor.EffectiveDuality`.

Reference: compare Boucksom, Favre, Jonsson, Differentiability of volumes of divisors, 2006, Thm A,
Prop 2.3; Boucksom, Demailly, Păun, Peternell, 2004/2013, §4.
-/

open Module IntermediateField Submodule Set

namespace FunctionField.CartierBDivisor

variable {k K σ τ υ : Type} [Field k] [Field K] [Algebra k K] {D N : CartierBDivisor k K}
    {n r : ℕ}
  [Fintype σ] [Fintype τ] [Fintype υ] {x : σ → K} {w : τ → K} {u : υ → K} {y : K}

variable (D) in
/-- `D` is *nonnegative on movable curves*: it has nonnegative degree on all curves through the
generic point, that is, on the generic fibres `K / F` of dimension one. On a curve the big divisors
are those of positive degree, so we ask that `-D` be big on no such fibre. Their members on a model
are curves that move in a family covering it, so this is the condition `D · C ≥ 0` for these movable
curves `C`. By duality (`Lib.BDivisor.Duality`) such a `D` is pseudo-effective: its sum with each
big b-divisor is big. -/
def IsNonnegOnMovableCurves : Prop :=
  ∀ (F : IntermediateField k K) [HasDimension F K 1], ¬(pullback F K (-D)).IsBig

variable [CharZero k]

theorem isNonnegOnMovableCurves_zero : (0 : CartierBDivisor k K).IsNonnegOnMovableCurves :=
  fun F _ big ↦ big.ne' (by simpa using volume_nsmul 0 (0 : CartierBDivisor F K))

theorem IsNonnegOnMovableCurves.mono (h : D.IsNonnegOnMovableCurves) (le : D ≤ N) :
    N.IsNonnegOnMovableCurves :=
  fun F _ big ↦ h F (big.mono (pullback_mono (neg_le_neg le)))

theorem IsNonnegOnMovableCurves.nsmul (h : D.IsNonnegOnMovableCurves) (m : ℕ) :
    (m • D).IsNonnegOnMovableCurves :=
  fun F _ big ↦ h F (big.of_le_nsmul (m := m) (by simp))

theorem IsNonnegOnMovableCurves.of_nsmul {m : ℕ} (h : (m • D).IsNonnegOnMovableCurves)
    (hm : m ≠ 0) :
    D.IsNonnegOnMovableCurves :=
  fun F _ big ↦ h F (by simpa using big.nsmul hm.pos)

/-- **The degree on curves is tested by sections.** Suppose that on each curve through the generic
point, with any coordinate `t` and its divisor of poles `(t)`, no `-n D - (t)` with `n > 0` has a
nonzero section. Then `D` is nonnegative on movable curves. It is enough to test the geometrically
irreducible curves, whose constants `F ⊇ k` are algebraically closed in `K`. -/
theorem IsNonnegOnMovableCurves.of_sections_eq_zero
    (h : ∀ (F : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
      [Algebra.EssFiniteType F K] [IsIntegrallyClosedIn F K] (t : Unit → K),
      IsTranscendenceBasis F t → ∀ n > (0 : ℕ),
        ∀ s ∈ (n • pullback F K (-D) - poleDivisor F t).sections, s = 0) :
    D.IsNonnegOnMovableCurves := by
  intro F _ big
  obtain ⟨t, basis⟩ : ∃ t : Unit → K, IsTranscendenceBasis F t :=
    have ⟨_, basis⟩ := HasDimension.exists_isTranscendenceBasis F K
    ⟨_, basis.comp_equiv finOneEquiv.symm⟩
  obtain ⟨n, hn, s, hs, ne⟩ := big.exists_mem_sections (poleDivisor F t)
  -- A section stays a section when the constants are enlarged to their algebraic closure in `K`.
  let C := algebraicClosure F K
  have : Algebra.EssFiniteType C K := .of_comp F C K
  rw [Algebra.IsAlgebraic.isTranscendenceBasis_iff F C] at basis
  refine ne (h C t basis n hn s ?_)
  simpa [pullback_pullback] using algebraMap_mem_sections_pullback (k' := C) (E := K) hs

/-- **Siu's inequality on a curve.** Subtracting the poles of a function `g` lowers the volume by at
most the degree of `g`. -/
theorem volume_le_volume_sub_add [HasDimension k K 1] (g : K) (D : CartierBDivisor k K) :
    D.volume ≤ (D - poleDivisor k ![g]).volume + finrank k⟮g⟯ K := by
  -- A constant has no poles. Otherwise subtracting `t (g)` from `t D` loses at most `t deg g`
  -- sections.
  obtain constant | hg : IsAlgebraic k g ∨ Transcendental k g := em _
  · simp [poleDivisor_eq_zero_of_isAlgebraic (x := ![g]) (by simpa)]
  have := hg.hasDimension (r := 0)
  have := HasDimension.finite k⟮g⟯ K
  set P := poleDivisor k ![g]
  set d := finrank k⟮g⟯ K
  -- The sections of `t D` have rank at most `d` over `k(g)`.
  have count (t : ℕ) : (t • D).ell ≤ (t • (D - P)).ell + t * d := by
    grw [(ell_mem_Icc_of_eq_add hg (sub_add_cancel _ _).symm).2, Set.finrank, finrank_le, smul_sub]
  -- On a curve the volume is the slope of `t ↦ ℓ(t D)`.
  suffices D.volume + -d ≤ (D - P).volume by linarith
  refine volume_add_le_of_ell (A := 0) (B := 0) fun t _ ↦ ?_
  simpa [mul_comm] using mod_cast count t

/-- **Comparison of degrees on a curve.** Let the pencil `(y)` have at most the degree of `(u)` on
curves, and let `y` be nonconstant on the curve `K / F` (an infinite degree counts as zero). Its
degree `[K : F(y)]` is at most that of some nonconstant function `g` with at most the poles of
`u`. -/
theorem IsNonnegOnMovableCurves.exists_finrank_le [Algebra.EssFiniteType k K]
    (h : (poleDivisor k u - poleDivisor k ![y]).IsNonnegOnMovableCurves)
    (F : IntermediateField k K) [HasDimension F K 1] (pos : 0 < finrank F⟮y⟯ K) :
    ∃ g, Transcendental k g ∧ poleDivisor k ![g] ≤ poleDivisor k u ∧
      finrank F⟮y⟯ K ≤ finrank F⟮g⟯ K := by
  -- By projection some section `g` of `(u)` has all its poles on the curve.
  obtain ⟨g, mem, poles⟩ := exists_subset_sections_poleDivisor F
    (W := (poleDivisor k u).sections) .of_finite
  obtain ⟨g, rfl⟩ : ∃ a, ![a] = g := ⟨g 0, FinVec.etaExpand_eq g⟩
  have le_g : poleDivisor F u ≤ poleDivisor F ![g] :=
    poleDivisor_le_iff.2 ⟨poleDivisor_nonneg, fun i ↦ poles (mem_sections_poleDivisor i)⟩
  -- The degree of `y` is the volume of `(y)`, and `(y) - (u)` is not big on the curve.
  have basis {f : K} (pos : 0 < finrank F⟮f⟯ K) : IsTranscendenceBasis F ![f] :=
    HasDimension.isTranscendenceBasis_of_finrank_pos (by rwa [Matrix.range_cons_empty])
  have nonpos : (poleDivisor F ![y] - poleDivisor F u).volume ≤ 0 := by
    simpa [IsBig] using! h F
  have larger : finrank F⟮y⟯ K ≤ finrank F⟮g⟯ K := by
    rify
    calc _ = (poleDivisor F ![y]).volume := by
          rw [volume_poleDivisor (basis pos), Matrix.range_cons_empty]
      _ ≤ (poleDivisor F ![y] - poleDivisor F ![g]).volume + finrank F⟮g⟯ K :=
        volume_le_volume_sub_add ..
      _ ≤ finrank F⟮g⟯ K := by grw [← le_g, nonpos, zero_add]
  -- So `g` has positive degree, and is not constant.
  have hg : Transcendental F g := (basis (pos.trans_le larger)).1.transcendental 0
  exact ⟨g, hg.restrictScalars (algebraMap k F).injective,
    poleDivisor_le_iff.2 ⟨poleDivisor_nonneg, mem⟩, larger⟩

variable (top : adjoin k (range w) = ⊤)
include top

/-- **A large degree gives a large gain.** Let `K / k` have dimension `r + 1`. Let `g` be
transcendental, and let `z` be `r` functions with `(z) ≤ N`, that is, `N ≥ 0` and each `zᵢ` is a
section of `N`. Let `d = [K : k(g, z)]`, read as `0` if the degree is infinite. Then
`vol N + (r + 1) d ≤ vol (N + (g))`. The finite family `w` that generates `K / k` does not
enter the bound; the proof uses its poles. -/
theorem volume_add_mul_le [HasDimension k K (r + 1)] {g : K} (hg : Transcendental k g)
    {z : Fin r → K} {d : ℕ} (degree : finrank (adjoin k⟮g⟯ (range z)) K = d)
    (le : poleDivisor k z ≤ N) : N.volume + (r + 1) * d ≤ (N + poleDivisor k ![g]).volume := by
  -- Count the sections of `X = j N + d (w)`. The degree bounds its rank `ρ` over `k(g)` from below.
  refine volume_add_le_of_ell (A := d • poleDivisor k w) (B := d • poleDivisor k w) fun j _ ↦ ?_
  set X := j • N + d • poleDivisor k w
  set ρ := (X.sections : Set K).finrank k⟮g⟯
  have := hg.hasDimension (r := r)
  have rank : d * j ^ r ≤ r.factorial * ρ := mul_pow_le_factorial_mul_finrank top degree le j
  -- Each of the `j` additions of `(g)` gains `ρ` sections.
  have gain : X.ell + j * ρ ≤ (j • (N + poleDivisor k ![g]) + d • poleDivisor k w).ell :=
    (ell_mem_Icc_of_eq_add hg (by unfold X; module)).1
  rify [Nat.factorial_succ] at rank gain ⊢
  linear_combination (r + 1) * r.factorial * gain + (r + 1) * j * rank

/-- **The loss of sections is at most the gain of volume.** Let `w` generate `K / k`, of dimension
`n`, and let `(x)` have at most the degree of `(u)` on curves. If `N ≥ D + n (w)`, then
`n! (ℓ(D) - ℓ(D - (x))) ≤ vol (N + (u)) - vol N`. -/
theorem factorial_mul_ell_add_volume_le [HasDimension k K n]
    (h : (poleDivisor k u - poleDivisor k x).IsNonnegOnMovableCurves)
    (le : D + n • poleDivisor k w ≤ N) :
    n.factorial * D.ell + N.volume ≤
      n.factorial * (D - poleDivisor k x).ell + (N + poleDivisor k u).volume := by
  have grows (N : CartierBDivisor k K) : N.volume ≤ (N + poleDivisor k u).volume := by
    grw [← poleDivisor_nonneg, add_zero]
  wlog nonneg : 0 ≤ D generalizing D N with effective
  · -- The claim is clear if `D` has no section. Otherwise divide by a section `f`.
    obtain zero | pos := D.ell.eq_zero_or_pos
    · simpa [zero] using le_add_of_nonneg_of_le (by positivity) (grows N)
    obtain ⟨f, hf, ne⟩ := exists_mem_ne_zero_of_ne_bot (one_le_finrank_iff.1 pos)
    have shifted := effective (D := D + principal k f) (N := N + principal k f)
      (by grw [add_right_comm, le]) ((mem_sections_iff_nonneg ne).1 hf)
    simpa only [add_right_comm N (principal k f), ← sub_add_eq_add_sub, ell_add_principal ne,
      volume_add_principal ne] using shifted
  -- The subtraction loses nothing, or at most the rank `ρ` of `D` over `k(y)`.
  -- Then `n = r + 1`, as `y` is not constant.
  obtain same | ⟨y, hy, y_le, loss⟩ := ell_le_ell_sub_or x D
  · grw [← same, ← grows]
  set ρ := (D.sections : Set K).finrank k⟮y⟯
  replace loss : D.ell ≤ (D - poleDivisor k x).ell + ρ := loss
  obtain _ | r := n
  · have := HasDimension.finite k K
    exact absurd (.of_finite k y) hy
  -- On the fibre `K / k(y)` some sections `z` of `N` have degree at least `r! ρ`.
  have : HasDimension k⟮y⟯ K r := hy.hasDimension
  obtain ⟨z, basis, z_le, degree : r.factorial * ρ ≤ finrank (adjoin k⟮y⟯ (range z)) K⟩ :=
    exists_factorial_mul_finrank_le k⟮y⟯ top nonneg
  -- So `y` has finite degree on the curve `K / F`, `F = k(z)`, and some `g` has at least this
  -- degree.
  let F := adjoin k (range z)
  have : HasDimension F K 1 :=
    (basis.1.restrictScalars (algebraMap k _).injective).hasDimension_adjoin (add_comm 1 r)
  have comm (f : K) : finrank (adjoin k⟮f⟯ (range z)) K = finrank F⟮f⟯ K :=
    finrank_adjoin_adjoin_comm ..
  have pos : 0 < finrank F⟮y⟯ K :=
    have := basis.finiteDimensional_adjoin
    comm y ▸ finrank_pos
  obtain ⟨g, hg, g_le, larger : finrank F⟮y⟯ K ≤ finrank F⟮g⟯ K⟩ :=
    (h.mono (sub_le_sub_left y_le _)).exists_finrank_le F pos
  -- Adding `(g) ≤ (u)` gains `r + 1` times this degree.
  have gain := calc N.volume + (r + 1) * (r.factorial * ρ : ℕ)
    _ ≤ N.volume + (r + 1) * finrank F⟮g⟯ K := by grw [degree, comm, larger]
    _ ≤ (N + poleDivisor k ![g]).volume := volume_add_mul_le top hg (comm g) (z_le.trans le)
    _ ≤ (N + poleDivisor k u).volume := by grw [g_le]
  -- So the gain `(r + 1)! ρ` is at least `(r + 1)!` times the loss.
  rify [Nat.factorial_succ] at loss gain ⊢
  linear_combination gain + (r + 1) * r.factorial * loss

omit top in
/-- **The mean value inequality.** Let the divisor of poles `(x)` have at most the degree of `(u)`
on curves. Then `2 vol D ≤ vol (D + (u)) + vol (D - (x))`. -/
theorem IsNonnegOnMovableCurves.two_mul_volume_le [HasDimension k K n]
    (h : (poleDivisor k u - poleDivisor k x).IsNonnegOnMovableCurves) (D : CartierBDivisor k K) :
    2 * D.volume ≤ (D + poleDivisor k u).volume + (D - poleDivisor k x).volume := by
  -- Let `A` be `-n` times the poles of generators `S`. Compare the loss of sections of `t D + A`
  -- with the gain of volume of `t D`, for the `t`-th powers of `x` and `u`.
  obtain ⟨S, top⟩ := fg_top k K
  let A := -(n • poleDivisor k ((↑) : S → K))
  let L := poleDivisor k u
  let V := poleDivisor k x
  suffices D.volume + (D.volume - (D + L).volume) ≤ (D - V).volume by linarith
  refine volume_add_le_of_ell (A := A) (B := A) fun t _ ↦ ?_
  have ⟨L_eq, V_eq⟩ : t • L = poleDivisor k (u ^ t) ∧ t • V = poleDivisor k (x ^ t) := by
    simp [L, V, poleDivisor_pow]
  have powers : (t • L - t • V).IsNonnegOnMovableCurves := smul_sub t L V ▸ h.nsmul t
  have count : n.factorial * (t • D + A).ell + (t • D).volume ≤
      n.factorial * (t • D + A - t • V).ell + (t • D + t • L).volume := by
    rw [L_eq, V_eq] at powers ⊢
    exact factorial_mul_ell_add_volume_le (by simpa using top) powers (neg_add_cancel_right ..).le
  -- The volume is homogeneous.
  rw [← smul_add, volume_nsmul, volume_nsmul, add_sub_right_comm, ← smul_sub] at count
  linarith

end FunctionField.CartierBDivisor
