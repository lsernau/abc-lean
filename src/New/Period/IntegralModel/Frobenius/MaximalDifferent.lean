import Lib.LinearAlgebra.Determinant.Cramer
import Lib.Ramification.Log.Resolvent

/-!
# A tower with the largest different

This file gives a criterion for an extension of valued fields to behave like `K(t ^ (1 / p)) / K`,
in which `dt` is divisible by `p`. A group `G` acts on a field `L` of characteristic zero that
contains the `p`-th roots of unity and is algebraic over the fixed field `K`, and preserves a
valuation of rank at most one, with ring `O`; derivations `d₁, …, dₙ` commute with `G` and raise
no value on `K`. An isometry `β` of `L` conjugates `G` into itself,
`φ g = β⁻¹ g β`, so `φ G` has the fixed field `β⁻¹ K ⊇ K`; the model is `β t = t ^ p`. Assume that
this extension has the degree `p ^ n` and holds integers `s` whose Jacobian has the size of
`p ^ (-n)` (the different is as large as the degree), and that it becomes abelian of exponent `p`
over the fixed field of a normal subgroup `H = φ⁻¹ H` of finite index; let `L` contain the `p`-th
roots of unity and `H` fix them (`IsMaximalDifferentStep`).

Main results: `|p dᵢ x| ≤ |x|` on `β⁻¹ K` (`valuation_mul_apply_le`), so `p` divides the derivatives
along `s` of the integers of `K` (`valuation_le_of_apply_eq_sum`). The *mean* of `y` is the average
of its conjugates. First, the mean over `H` raises no value on what `φ H` fixes
(`valuation_mean_le`). So the Lagrange resolvents `e` of `x` for `H` are no larger than `x`. The
group permutes the forms `p de / e = d(e ^ p) / e ^ p`, so the trace inequality bounds their sums.
Used in `Frobenius.Differential`.
-/

open Derivation Finset Matrix MulAction

namespace ValuationSubring

variable {G : Type*} {L : Type} [Group G] [Field L] [MulSemiringAction G L] {O : ValuationSubring L}
  {R : Type*} [CommRing R] [Algebra R L] {p n : ℕ} {d : Fin n → Derivation R L L}
  {β : L ≃+* L} {φ : G →* G} {H : Subgroup G} {s : Fin n → L} {x y : L}

variable (O p d β φ H s) in
/-- The hypotheses on one step `β⁻¹ K / K` of the tower `K ⊆ β⁻¹ K ⊆ β⁻² K ⊆ ⋯` under which it
resembles the extraction of `p`-th roots. The group `G` preserves `O`, the derivations `d` commute
with it and raise no value on its fixed field `K` (`IsLogBase`),
and the isometry `β` conjugates `G` into itself by `φ`. The different is as large
as the degree, and over the fixed field of `H` the step is a Kummer extension of exponent `p`. The
model is `β t = t ^ p` and `s = t ^ (1 / p)`, for the Gauss valuation in the variables `t`. -/
structure IsMaximalDifferentStep : Prop extends O.IsLogBase d G where
  /-- The map `β` preserves the valuation. -/
  isometry (y : L) : O.valuation (β y) = O.valuation y
  /-- The element `φ g` acts as `β⁻¹ g β`. -/
  conj (g : G) (y : L) : g • β y = β (φ g • y)
  /-- The step has the degree `p ^ n`. -/
  index_eq : φ.range.index = p ^ n
  /-- The elements `s` lie in `β⁻¹ K`, the fixed field of `φ G`. -/
  mem_fixed (i) : s i ∈ FixedPoints.subfield φ.range L
  /-- They are integers. -/
  valuation_le (i) : O.valuation (s i) ≤ 1
  /-- Their Jacobian makes up for the degree. -/
  valuation_det : O.valuation (p ^ n * (jacobian d s).det) = 1
  /-- The subgroup `H` is normal. -/
  normal : H.Normal
  /-- It has finite index. -/
  finiteIndex : H.FiniteIndex
  /-- It is its own preimage under `φ`. -/
  comap_eq : H.comap φ = H
  /-- It fixes the `p`-th roots of unity. -/
  smul_root (g : H) (ζ : L) : ζ ^ p = 1 → g • ζ = ζ
  /-- The `p`-th powers in `H` fix `β⁻¹ K`. -/
  pow_mem (g : H) : g.1 ^ p ∈ φ.range
  /-- So do the commutators. -/
  commutator_le : ⁅H, H⁆ ≤ φ.range

namespace IsMaximalDifferentStep

variable (h : O.IsMaximalDifferentStep p d β φ H s)
include h

/-- One has `G = (φ G) H`. -/
theorem exists_mul_eq (g : G) : ∃ k : φ.range, ∃ a : H, k.1 * a = g := by
  -- The map induced by `φ` on the finite group `G / H` is injective, so onto.
  have := h.finiteIndex
  have := h.normal
  let ψ := QuotientGroup.map H H φ h.comap_eq.ge
  have injective : ψ.ker = ⊥ := by simp [ψ, QuotientGroup.ker_map, h.comap_eq]
  obtain ⟨⟨k⟩, eq⟩ := Finite.surjective_of_injective (ψ.ker_eq_bot_iff.1 injective) g
  exact ⟨⟨_, k, rfl⟩, ⟨_, QuotientGroup.eq.1 eq⟩, by simp⟩

variable [CharZero L] [Algebra.IsIntegral (FixedPoints.subfield G L) L]

/-- In a step with the largest different (`IsMaximalDifferentStep`), the isometry `β` does not lower
the value of a mean: `|mean x| ≤ |mean (β x)|`, where `mean` is the average of the conjugates under
`G`. The proof of `valuation_mean_le` applies this repeatedly. -/
theorem valuation_mean_le_mean_map (x) : O.valuation (mean G L x) ≤
    O.valuation (mean G L (β x)) := by
  -- The mean `y` of `x` over `φ G` lies in `β⁻¹ K`, and `β y` is the mean of `β x`.
  let y := mean φ.range L x
  have hy : β y = mean G L (β x) :=
    map_mean_eq_mean_map β.toAddMonoidHom φ.rangeRestrict_surjective h.conj x
  -- In the trace inequality for `y` and `s` the degree and the Jacobian cancel.
  calc _ = O.valuation (φ.range.index * (jacobian d s).det * mean G L y) := by
        rw [map_mul, h.index_eq, Nat.cast_pow, h.valuation_det, one_mul, mean_mean]
    _ ≤ O.valuation y * ∏ i, O.valuation (s i) :=
        h.valuation_index_mul_det_mul_mean_le (smul_mean · x) h.mem_fixed
    _ ≤ _ := by grw [prod_le_one fun i _ ↦ h.valuation_le i, mul_one, ← hy, h.isometry]

variable [MulArchimedean O.ValueGroup]

/-- **The mean over `H` contracts.** If `φ H` fixes `y`, then the average of the conjugates of `y`
under `H` has valuation at most `|y|`. -/
theorem valuation_mean_le (hy : y ∈ FixedPoints.subfield (H.map φ) L) :
    O.valuation (mean H L y) ≤ O.valuation y := by
  -- Otherwise the quotient `w` of `y` by its mean `m` has `|w| < 1`. It is fixed by `φ H ⊆ H` and
  -- has the mean one over `H`.
  set m := mean H L y
  by_contra! lt
  have ne : m ≠ 0 := O.valuation.ne_zero_iff.1 (ne_zero_of_lt lt)
  let w := m⁻¹ * y
  have small : O.valuation w < 1 := by simpa [w, inv_mul_lt_one₀, zero_lt_iff, ne] using lt
  have le : FixedPoints.subfield H L ≤ FixedPoints.subfield (H.map φ) L :=
    fixedPoints_subgroup_antitone G L (Subgroup.map_le_iff_le_comap.2 h.comap_eq.ge)
  have hw : w ∈ FixedPoints.subfield (H.map φ) L :=
    Subfield.mul_mem _ (inv_mem (le (smul_mean · y))) hy
  have one : mean H L w = 1 := by rw [mean_mul (inv_mem (smul_mean · y)), inv_mul_cancel₀ ne]
  -- For all `z` that `H` fixes, the trace `[G : H] mean z` is at most `|w| ^ r |z|`: pass from `z`
  -- to `β (z w)`, whose mean is no smaller.
  have bound (r : ℕ) (z) (fixed : z ∈ FixedPoints.subfield H L) :
      O.valuation H.index * O.valuation (mean G L z) ≤ O.valuation w ^ r * O.valuation z := by
    induction r generalizing z with
    | zero => simpa using (h.comp ![]).valuation_index_mul_det_mul_mean_le (u := 0) fixed (·.elim0)
    | succ r ih =>
      have same : mean G L (z * w) = mean G L z := by
        rw [← mean_mean H, mean_mul fixed, one, mul_one]
      have stays : β (z * w) ∈ FixedPoints.subfield H L := fun g ↦
        (h.conj g _).trans (congrArg β (Subfield.mul_mem _ (le fixed) hw ⟨_, g, g.2, rfl⟩))
      calc _ ≤ O.valuation H.index * O.valuation (mean G L (β (z * w))) := by
            grw [← h.valuation_mean_le_mean_map, same]
        _ ≤ O.valuation w ^ r * O.valuation (β (z * w)) := ih _ stays
        _ = _ := by rw [h.isometry, map_mul _ z, mul_comm (O.valuation z), pow_succ, mul_assoc]
  -- For `z = 1` this says that the powers of `w` do not tend to zero.
  obtain ⟨r, power : O.valuation w ^ r < O.valuation H.index⟩ :=
    exists_pow_lt₀ small (.mk0 (O.valuation H.index) (by simp [h.finiteIndex.index_ne_zero]))
  exact power.not_ge (by simpa [mean_eq_self] using bound r 1 (Subfield.one_mem _))

/-- Let `w` and `x` lie in `β⁻¹ K`, the fixed field of `φ G`, and let `e` be a Lagrange resolvent of
`x` for `H`: `H` fixes `e ^ p`, and the conjugates of `x / e` under `H` have the average one
(`IsResolvent`). Then the average of the conjugates of `w e` under `H` has valuation at most
`|w x|`. The factor `w` is the inverse of a derivative of `x` in `valuation_mul_apply_le`. -/
theorem valuation_mean_mul_le {w e} (hw : w ∈ FixedPoints.subfield φ.range L)
    (hx : x ∈ FixedPoints.subfield φ.range L) (he : IsResolvent H p x e) :
    O.valuation (mean H L (w * e)) ≤ O.valuation (w * x) := by
  -- The subgroup `φ H` of `H` fixes `x` and `e ^ p`, so `e`.
  have := h.normal
  have below : FixedPoints.subfield φ.range L ≤ FixedPoints.subfield (H.map φ) L :=
    fixedPoints_subgroup_antitone G L (H.map_le_range φ)
  have stays : e ∈ FixedPoints.subfield (H.map φ) L := by
    rintro ⟨_, g, hg, rfl⟩
    have moved : IsResolvent H p x (φ g • e) := hx ⟨_, g, rfl⟩ ▸ he.smul (φ g)
    exact moved.eq_of_pow_eq h.smul_root he (by simpa using! he.pow_mem ⟨_, h.comap_eq.ge hg⟩)
  -- The mean contracts on `x / e`, where it is one, so `|e| ≤ |x|`. It contracts on `w e` too.
  have le : O.valuation e ≤ O.valuation x := by
    simpa [he.mean_div, one_le_div₀, zero_lt_iff, he.ne_zero] using
      h.valuation_mean_le (div_mem (below hx) stays)
  calc _ ≤ O.valuation (w * e) := h.valuation_mean_le (Subfield.mul_mem _ (below hw) stays)
    _ ≤ _ := by grw [map_mul, map_mul, le]

variable [NeZero p] [HasEnoughRootsOfUnity L p]

/-- **The derivatives have the denominator `p`**: one has `|p dᵢ x| ≤ |x|` for `x` in `β⁻¹ K`, as
for an extension by `p`-th roots. -/
theorem valuation_mul_apply_le (fixed : x ∈ FixedPoints.subfield φ.range L) (i) :
    O.valuation (p * d i x) ≤ O.valuation x := by
  -- Let `w dᵢ x = 1`, and write `x` as the sum of its resolvents `e ∈ E` for `H`.
  classical
  have := h.normal
  obtain zero | ne := eq_or_ne (d i x) 0
  · simp [zero]
  let w := (d i x)⁻¹
  have hw : w ∈ FixedPoints.subfield φ.range L := inv_mem (h.apply_mem fixed i)
  have abelian : commutator H ≤ stabilizer H x := fun g hg ↦
    fixed ⟨g, h.commutator_le (H.map_subtype_commutator.le ⟨g, hg, rfl⟩)⟩
  obtain ⟨E, total, mem⟩ :=
    exists_sum_eq_of_commutator_le h.smul_root abelian fun g ↦ fixed ⟨_, h.pow_mem g⟩
  -- Write `p mean (w de) = mean (w e) d(e ^ p) / e ^ p` as `a db`. The pairs `P e = (a, b)` are
  -- fixed by `H` and permuted by `φ G`, so by `G = (φ G) H`.
  let P (e : L) := ![mean H L (w * e) / e ^ p, e ^ p]
  have stable (g : G) : ∀ z ∈ E.image P, g • z ∈ E.image P := forall_mem_image.2 fun e he ↦ by
    obtain ⟨k, a, rfl⟩ := h.exists_mul_eq g
    have base : a • P e = P e := by
      simp [P, smul_div₀', smul_mean, (mem.1 he).pow_mem a, -smul_pow']
    have image : k.1 • P e = P (k.1 • e) := by
      simp [P, smul_div₀', smul_mean_of_normal, show k.1 • w = w from hw k]
    rw [mul_smul, ← Subgroup.smul_def a, base, image]
    exact mem_image_of_mem P <| by
      simpa [mem, show k.1 • x = x from fixed k] using (mem.1 he).smul k.1
  -- The term `a dᵢ b` is the mean of `p w dᵢ e`. So these terms add up to `p`.
  have term (e) (he : e ∈ E) : P e 0 * d i (P e 1) = p • mean H L (w * d i e) := by
    have logarithm : d i (e ^ p) / e ^ p ∈ FixedPoints.subfield H L :=
      div_mem (h.apply_mem (mem.1 he).pow_mem i) (mem.1 he).pow_mem
    have e_ne := (mem.1 he).ne_zero
    change mean H L (w * e) / e ^ p * d i (e ^ p) = _
    rw [div_mul_comm, ← mean_mul logarithm, ← map_nsmul]
    exact congrArg _ (by simp [pow_sub₀ _ e_ne NeZero.one_le, field])
  have injective : Set.InjOn P E := fun _ he _ he' eq ↦
    (mem.1 he).eq_of_pow_eq h.smul_root (mem.1 he') (congrFun eq 1)
  have sum : ∑ z ∈ E.image P, z 0 * d i (z 1) = p := calc
    _ = p • mean H L (w * d i (∑ e ∈ E, e)) := by
      simp [sum_image injective, sum_congr rfl term, mul_sum]
    _ = p := by simp [total, w, ne, mean_eq_self]
  -- As `|a b| ≤ |w x|`, the trace inequality gives `|p| ≤ |w x|`.
  have trace : O.valuation (∑ z ∈ E.image P, z 0 * d i (z 1)) ≤ O.valuation (w * x) :=
    h.valuation_sum_mul_apply_le stable (forall_mem_image.2 fun e he ↦ by
      simpa [-map_mul, P, (mem.1 he).ne_zero] using h.valuation_mean_mul_le hw fixed (mem.1 he)) i
  simpa [sum, w, le_inv_mul_iff₀', zero_lt_iff, ne] using trace

/-- **The differentials of the base are divisible by `p`.** If `y` lies in `K` and
`d y = ∑ cⱼ d sⱼ`, then `|cⱼ| ≤ |p| |y|`. -/
theorem valuation_le_of_apply_eq_sum (fixed : y ∈ FixedPoints.subfield G L) {c : Fin n → L}
    (chain : ∀ l, d l y = ∑ j, c j * d l (s j)) (j) :
    O.valuation (c j) ≤ O.valuation p * O.valuation y := by
  -- The matrix `M`, which is `p` times the Jacobian matrix, is invertible over the integers.
  let M : Matrix (Fin n) (Fin n) O.valuation.integer := of fun i k ↦ ⟨p * d k (s i),
    (h.valuation_mul_apply_le (h.mem_fixed i) k).trans (h.valuation_le i)⟩
  have det : algebraMap _ L M.det = ((p : L) • jacobian d s).det := RingHom.map_det _ M
  have unit : IsUnit M.det :=
    (Valuation.integer.integers _).isUnit_of_one' (by simpa [det] using h.valuation_det)
  -- The entries of `c M = p d y` are at most `|p| |y|`, and so are those of `c`.
  refine Valuation.mem_leSubmodule_iff.1
    (mem_of_sum_smul_mem (isUnit_det_transpose M unit) (fun k ↦ ?_) j)
  have row : ∑ i, Mᵀ k i • c i = p * d k y := by
    simp [M, chain, mul_sum, mul_left_comm, mul_comm, Subring.smul_def]
  grw [Valuation.mem_leSubmodule_iff, row, map_mul, h.apply_le fixed]

end IsMaximalDifferentStep

end ValuationSubring
