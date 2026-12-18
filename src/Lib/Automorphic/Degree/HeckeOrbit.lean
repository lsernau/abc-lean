import Lib.Automorphic.FormRing.Defs
import Lib.Hermitian.Automorphism.RealApproximation
import Lib.Automorphic.Degree.Peak
import Lib.Hermitian.Thick.AutBelow
import Lib.CommAlg.Submodule.HilbertFunction

/-!
# A nonzero automorphic form does not vanish on a bounded part of a Hecke orbit

This file makes effective the fact that a form which vanishes on a Hecke orbit is zero. Let `X` be
the hermitian symmetric domain of a Lie algebra on `ℤⁿ` (`D : HermitianDatum n`). A rational
automorphism `α` has *denominator* `N` if `N α` and `N α⁻¹` are integral. Bounds are terms of a fast
growing sequence `τ` (`GrowthScale`), with `2 ^ τ.dim t ≤ τ.dim (t + 1)` for all `t`.

Let `f ≠ 0` be a form and `x ∈ X`. If `τ s` bounds the weight and the index of the group of `f`, the
coordinates of `x` and the structure constants, and if `n ≤ τ.dim s`, then `f(α x) ≠ 0` for some `α`
of denominator at most `τ (s + c)`, with `c` absolute (`exists_apply_mulVec_ne_zero`). Idea: many
nodes of a Lagrange basis of the cusp forms have translates near `x`. For each nonzero combination
of their members, the Petersson norm at one of these points is within a small factor of its
supremum. It stays large at near
points, and some `α x` is near (`IsLargeAt.exists_heckeTranslate`). So these members are linearly
independent on the points `α x`. A count of dimensions shows that `f` divides a combination of them.

Used in `Lib.Automorphic.Degree.HeckeContraction` and `New.Shimura.SmallForms.SmallTestValues`.
-/

open Matrix

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {τ : GrowthScale} {s k : ℕ} {Γ : Subgroup D.aut}
  {f : (Fin n → ℝ) → ℂ} {p x : Fin n → ℝ}

/-- **A function that is nearly largest at one point is so at a point of each Hecke orbit.** Let `f`
be holomorphic, with `|f| < A |f|(x)` on the domain for the Petersson norm of weight `k`. Let
`τ s` bound `k`, `A`, the structure constants and the coordinates of `x` and `p`, and let
`n ≤ τ.dim s`. Then `|f| < 6 A |f|(α p)` for a rational automorphism `α` of denominator at most
`τ (s + 210)`. Here `τ.dim s ≤ τ s` are the bounds for exponents and for sizes of a growth scale,
and `hτ` says that `2 ^ τ.dim t ≤ τ.dim (t + 1)` for all `t`. -/
theorem IsLargeAt.exists_heckeTranslate {A} (large : D.IsLargeAt k f x A) (hf : D.IsHolomorphic f)
    (size : D.SizeIn τ s) (hτ : τ.DimAbsorbs (2 ^ ·)) (hk : k ≤ τ s) (hA : A ≤ τ s)
    (hx : x ∈ D.domainNormLE (τ s)) (hp : p ∈ D.domainNormLE (τ s)) :
    ∃ α ∈ D.autDenLE (τ (s + 210)), D.IsLargeAt k f (α • p) (6 * A) := by
  -- A Hecke map of small denominator takes `p` so near to `x` that the norm changes little.
  obtain ⟨α, hα, close⟩ : ∃ α ∈ D.autDenLE (τ (s + 210)),
      D.HodgeNormsComparable (1 + (τ (s + 20) : ℝ)⁻¹) (α • p) x :=
    exists_isHecke_mulVec_near (size.mono le_self_add) hτ (domainNormLE_mono (by small) hx)
      (domainNormLE_mono (by small) hp)
  have one_lt : 1 < A := (lt_mul_iff_one_lt_left large.pos).1 (large x hx.1)
  set P := D.peterssonNorm k f x
  set Q := D.peterssonNorm k f (α • p)
  have stays : P ≤ 3 * Q + A * P / (2 * A) :=
    (isNormalisedSubalgebra_top hx.1).peterssonNorm_le_add hf (L := n * k + 1) (by omega) one_lt.le
      (by small [size.rank_le]) (fun z hz _ => (large z hz.1).le) ((slice_top x).ge close.mem)
      close.symm
  have le : P ≤ 6 * Q := by
    rw [mul_comm 2, mul_div_mul_left _ _ (by positivity)] at stays
    linarith
  have scaled : A * P ≤ 6 * A * Q := by grw [le, mul_left_comm, mul_assoc]
  exact ⟨α, hα, large.of_le scaled⟩

/-- **A bounded part of a Hecke orbit imposes many conditions on cusp forms.** Let the term `τ s` of
a fast growing sequence bound the structure constants of the Lie algebra and the coordinates of a
point `x` of the domain. Let the rank `n` be at most `τ.dim s`, where `2 ^ τ.dim t ≤ τ.dim (t + 1)`
for all `t` (`hτ`). Let `Γ` lie in the principal congruence subgroup of level `τ (s + 45)` and have
an index at most `L = τ (s + 95)`, and let `N = D.dim` be the dimension of the domain. In each
weight `k` with `L ≤ k ≤ τ (s + 110)` there are `L ^ N` cusp forms (`boundedForms`) that are
linearly independent as functions on the points `α x`, for the rational automorphisms `α` of
denominator at most `τ (s + 320)`. The offsets only count steps of estimates. -/
theorem exists_independent_on_heckeTranslates (size : D.SizeIn τ s) (hx : x ∈ D.domainNormLE (τ s))
    (hτ : τ.DimAbsorbs (2 ^ ·)) (deep : Γ ≤ D.congruenceSubgroup (τ (s + 45)))
    [Γ.FiniteIndex] (hΓ : Γ.index ≤ τ (s + 95)) (hk : τ (s + 95) ≤ k) (k_le : k ≤ τ (s + 110)) :
    ∃ F : Fin (τ (s + 95) ^ D.dim) → _, (∀ i, F i ∈ D.boundedForms Γ k) ∧ ∀ a : _ → ℂ, a ≠ 0 →
      ∃ α ∈ D.autDenLE (τ (s + 320)), (∑ i, a i • F i) (α • x) ≠ 0 := by
  -- Take `L ^ dim` members of a Lagrange basis whose nodes have translates `κ`-near to `x`. The
  -- lemma on nodes is used at the level `s + 10`, where `x` is thick, and with `R = 1`, as `L ≤ k`.
  set L := τ (s + 95) with hL
  have thick : D.IsThick (τ (s + 10)) x :=
    (isShortBasis_one_of_mem_domainNormLE size hx).isThick
  have disc : D.DiscrLE τ (s + 10) := (size.discrLE hτ).mono (by omega)
  obtain ⟨m, q, ℓ, nodes : D.IsLagrangeBasis Γ k q ℓ⟩ := exists_isLagrangeBasis Γ k
  let κ : ℝ := 3 * (τ.dim (s + 10) * (1 : ℕ)) * 96 ^ 2
  obtain ⟨e, close⟩ : ∃ e : Fin (L ^ D.dim) ↪ Fin m,
      ∀ i, ∃ γ ∈ Γ, D.HodgeNormsComparable κ x (γ • q (e i)) :=
    nodes.exists_nodes_near thick disc deep (hΓ.trans hk) hk ⟨le_rfl, τ.one_le _⟩ (by simpa)
  refine ⟨ℓ ∘ e, fun _ ↦ nodes.mem_boundedForms _, fun a ne ↦ ?_⟩
  -- A combination `g` is large at the translate `p` of the node of its largest coefficient.
  have := (Function.ne_iff.1 ne).nonempty
  obtain ⟨i, largest : ‖a i‖ = ‖a‖⟩ := (IsGreatest.pi_norm a).1
  obtain ⟨γ, hγ, near⟩ := close i
  set p := γ • q (e i)
  have node (j) : D.peterssonNorm k (ℓ (e j)) p = if i = j then 1 else 0 := by
    simp [p, nodes.peterssonNorm_act, hγ]
  let g := ∑ j, a j • ℓ (e j)
  let A : ℝ := L ^ D.dim * 2
  have large : D.IsLargeAt k g p A := by
    simpa [A] using isLargeAt_sum ne largest (fun j ↦ nodes.lt_two (e j)) node
  -- All data are at most `τ (s + 110)`, so `g` is large, and not zero, at some `α x` whose
  -- denominator lies `210` steps higher.
  have hg : g ∈ D.boundedForms Γ k := Submodule.sum_smul_mem _ a fun j _ ↦ nodes.mem_boundedForms _
  have A_le : A ≤ τ (s + 110) := by small [A, D.dim_le_rank.trans size.rank_le]
  have norm_le := calc ‖p‖
    _ ≤ τ (s + 9) * (1 + ‖x‖) * κ := near.norm_right_le_mul_one_add_norm_left size
    _ ≤ τ (s + 110) := by small [κ, hx.2]
  obtain ⟨α, hα, translate⟩ : ∃ α ∈ D.autDenLE (τ (s + 110 + 210)),
      D.IsLargeAt k g (α • x) (6 * A) :=
    large.exists_heckeTranslate hg.1 (size.mono le_self_add) hτ k_le A_le
      ⟨near.mem_right, norm_le⟩ (domainNormLE_mono (by small) hx)
  exact ⟨α, hα, translate.ne_zero⟩

/-- **A nonzero form is nonzero at a Hecke translate of a given point.** Let `f` be a form of weight
`k` for `Γ`, not identically zero on the domain. Let `τ s` bound `k`, the index of `Γ`, the
structure constants and the coordinates of `x`, and let `n ≤ τ.dim s`. Then `f(α x) ≠ 0` for a
rational automorphism `α` of denominator at most `τ (s + 320)`. Here `τ.dim s ≤ τ s` are the bounds
for exponents and for sizes of a growth scale, and `hτ` says that `2 ^ τ.dim t ≤ τ.dim (t + 1)` for
all `t`. -/
theorem exists_apply_mulVec_ne_zero (size : D.SizeIn τ s) (hx : x ∈ D.domainNormLE (τ s))
    (hτ : τ.DimAbsorbs (2 ^ ·)) [Γ.FiniteIndex] (hΓ : Γ.index ≤ τ s)
    (hf : f ∈ D.automorphicForms Γ k) (hk : k ≤ τ s) (ne : D.restrict f ≠ 0) :
    ∃ α ∈ D.autDenLE (τ (s + 320)), f (α • x) ≠ 0 := by
  -- By a count of dimensions `f` divides a cusp form that is not zero at some `α x`.
  -- Pass to a subgroup `Λ` of high level. Its index is small, which bounds its spaces of forms.
  let Λ := Γ ⊓ D.congruenceSubgroup (τ (s + 45))
  have hΛ : Λ.index ≤ τ (s + 48) := index_inf_congruenceSubgroup_le
    (size.mono le_self_add).rank_le ⟨τ.one_le _, le_rfl⟩ (hΓ.trans (by small))
  -- The weights `w r` go up in steps of `k`. For `r < L` take `L ^ dim` cusp forms `F r` of weight
  -- `w (r + 1)` that are independent on the Hecke translates of `x`.
  have dim_le := D.dim_le_rank.trans size.rank_le
  set L := τ (s + 95) with hL
  let w (r) := r * k + L
  choose! F mem independent using fun r (lt : r < L) ↦
    exists_independent_on_heckeTranslates (k := w (r + 1)) size hx hτ inf_le_right
      (hΛ.trans (by small)) le_add_self (by small [w, lt.le])
  -- The weight `w L` is linear in `L`, and `L` is far above the constants. So there are fewer than
  -- `L ^ (dim + 1)` independent forms of this weight.
  have pos : 0 < L := τ.one_le _
  have many := calc Module.finrank ℂ (D.formSpace Λ (w L))
    _ ≤ τ (s + 85) * τ (s + 48) * ((k + 2) * L) ^ D.dim := by
      grw [finrank_formSpace_le (size.discrLE hτ), hΛ, show w L + 1 ≤ (k + 2) * L by lia]
    _ < L * L ^ D.dim := by
      rw [mul_pow, ← mul_assoc]
      gcongr
      exact Nat.add_one_le_iff.1 (by small)
  -- So the products `f ^ (L - 1 - r) F r i` are dependent, and `f` divides a combination of
  -- some `F r`.
  have value := toHolomorphic_apply hf.1.1
  have f_ne : D.toHolomorphic f ≠ 0 :=
    fun zero => ne (funext fun y => (value y).symm.trans congr(($zero).1 y))
  let T (r) := Fintype.linearCombination ℂ (D.toHolomorphic ∘ F r)
  have combination (r) (lt : r < L) (a) : T r a ∈ D.formSpace Λ (w (r + 1)) :=
    Submodule.sum_smul_mem _ _ fun i _ =>
    toHolomorphic_mem_formSpace (boundedForms_le_automorphicForms (mem r lt i))
  have product (r G) (hG : G ∈ D.formSpace Λ (w r)) :
      D.toHolomorphic f * G ∈ D.formSpace Λ (w (r + 1)) := by
    rw [show w (r + 1) = k + w r by lia]
    exact SetLike.mul_mem_graded
      (toHolomorphic_mem_formSpace (automorphicForms_anti inf_le_left hf)) hG
  obtain ⟨r, lt, a, a_ne, dvd : D.toHolomorphic f ∣ ∑ i, a i • D.toHolomorphic (F r i)⟩ :=
    Submodule.exists_dvd_of_finrank_lt product (by simp [f_ne]) combination (by simpa using many)
  -- This combination is not zero at some `α x`, so neither is `f`.
  obtain ⟨α, hα, off⟩ := independent r lt a a_ne
  have divides : f (α • x) ∣ (∑ i, a i • F r i) (α • x) := by
    simpa [toHolomorphic_apply (mem r lt _).1, value] using!
      map_dvd (evalAtPoint ⟨α • x, hα.1.mapsTo hx.1⟩) dvd
  exact ⟨α, hα, ne_zero_of_dvd_ne_zero off divides⟩

end HermitianDatum
