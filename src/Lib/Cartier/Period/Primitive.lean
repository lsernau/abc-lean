import Lib.Cartier.Period.Logarithmic

/-!
# The period of Frobenius

This file constructs, from lifts of Frobenius, a top form modulo `p` that has controlled poles and
is not exact. Let `k ⊆ K ⊆ L` be fields of characteristic zero and `z₁, …, zₙ` a transcendence basis
of `L / K`. We compute in the ultraproduct of the reductions `R` of `L` modulo almost all primes
`p`. A set `S ⊆ L` stands for the open set where its members are regular; *bounded poles* are poles
of order bounded independently of `p`. The *Frobenius cocycle* is the Čech–de Rham cocycle given by
the pullbacks of `dz` along local lifts `x ↦ x^p + p δx` of Frobenius, times `n! / pⁿ`.

Fix a form `f (dz)^m ≠ 0` and put `φ = f^((p-1)/m)`. If a cocycle has a primitive `b` such that
`φ b` has bounded poles, the global `n`-form in `b` is called a *period* of the cocycle
(`HasPeriod`). On the generic fibre the Frobenius cocycle has a period if `f (dz)^m` is locally a
regular multiple of one of finitely many forms `(dlog x₁ ∧ ⋯ ∧ dlog xₙ)^m`
(`exists_hasPeriod_genericFibre`): then `φ` times the cocycle has bounded poles, and a vanishing
theorem gives `b`. A period of this cocycle is `n! (z₁ ⋯ zₙ)^(p-1) dz` up to an exact form, so by
the Cartier operator it is not exact (`HasPeriod.notMem_exactTopForms`). The files `SecondKind` and
`LeadingPart` of this folder use it.

Reference: Deligne, Illusie, Relèvements modulo p² et décomposition du complexe de de Rham, 1987.
-/

open Filter FunctionField Set Cech

variable {k K L : Type} [Field k] [Field K] [CharZero K] [Field L] [Algebra k K] [Algebra k L]
  [Algebra K L] [IsScalarTower k K L] {n m : ℕ}

namespace Cartier.Reduction

variable {R : Reduction k L} {z : Fin n → L}
  (hz : IsTranscendenceBasis K z) {f : L} {β : Fin n → R.FrobeniusLift K}

/-! ### Periods -/

variable (R K z) in
/-- The form `η dz` is a *period* of the Čech–de Rham cochain `γ` on the open set `S`, for the
multiplier `φ`. This means that `γ` is the total differential of a cochain `b` whose global `n`-form
(its top component on the empty list of charts) is `η dz`, and that `φ b` has bounded poles on `S`.
The poles are bounded only on overlaps of charts from some set in the filter `logCharts`, which
plays the role of a fine enough cover. So `η dz` is a global form that represents the class of `γ`,
in analogy with a differential of the second kind, which represents a de Rham class on a curve. -/
def HasPeriod (φ : R.Ultraproduct) (S : Set L) (γ : Cochain R.Ultraproduct (RelativeChart K L n) n)
    (η : R.Ultraproduct) : Prop :=
  ∃ 𝒢 ∈ R.logCharts K n, ∃ b ∈ R.boundedPoleCochains φ S 𝒢,
    totalDifferential (R.frame K z) b = γ ∧ b [] (.finRange n) = η

namespace HasPeriod

variable {φ η η' : R.Ultraproduct} {S : Set L}
  {γ γ' : Cochain R.Ultraproduct (RelativeChart K L n) n}

theorem zero : R.HasPeriod K z φ S 0 0 := ⟨univ, univ_mem, 0, zero_mem _, map_zero _, rfl⟩

/-- The sum of periods of two cochains is a period of their sum. -/
theorem add (h : R.HasPeriod K z φ S γ η) (h' : R.HasPeriod K z φ S γ' η') :
    R.HasPeriod K z φ S (γ + γ') (η + η') := by
  obtain ⟨𝒢, large, b, mem, rfl, rfl⟩ := h
  obtain ⟨𝒢', large', b', mem', rfl, rfl⟩ := h'
  exact ⟨𝒢 ∩ 𝒢', inter_mem large large', b + b',
    add_mem (mem_boundedPoleCochains_of_subset mem subset_rfl inter_subset_left)
      (mem_boundedPoleCochains_of_subset mem' subset_rfl inter_subset_right), map_add .., rfl⟩

/-- Periods are linear over the *constants*, the elements `e` of the ultraproduct on which all
derivations over `K` vanish. If `η dz` is a period of `γ` for the multiplier `φ`, then `e η dz` is a
period of `e γ`. As `e` may have unbounded poles, the multiplier changes, to any `φ'` such that
`φ' e = ψ φ` with `ψ` of bounded poles on `S`. -/
theorem smul (h : R.HasPeriod K z φ S γ η) {e φ' ψ : R.Ultraproduct} (constant : e ∈ R.constants K)
    (bounded : ψ ∈ R.boundedPoleRing S) (eq : φ' * e = ψ * φ) :
    R.HasPeriod K z φ' S (e • γ) (e * η) := by
  obtain ⟨𝒢, large, b, mem, rfl, rfl⟩ := h
  refine ⟨𝒢, large, (⟨e, constant⟩ : R.constants K) • b, fun l hl w ↦ ?_, map_smul .., rfl⟩
  show φ' * (e * b l w) ∈ _
  rw [← mul_assoc, eq, mul_assoc]
  exact mul_mem (boundedPoleRing_le_of_subset subset_union_left bounded) (mem l hl w)

/-- A period on `S` is a period on each smaller open set, that is, for each larger set `S'` of
functions. -/
theorem mono (h : R.HasPeriod K z φ S γ η) {S' : Set L} (subset : S ⊆ S') :
    R.HasPeriod K z φ S' γ η :=
  have ⟨𝒢, large, b, mem, eq⟩ := h
  ⟨𝒢, large, b, mem_boundedPoleCochains_of_subset mem subset subset_rfl, eq⟩

/-- If `η dz` is a period on `S` for the multiplier `φ`, then `φ η` has bounded poles on `S`. -/
theorem mul_mem_boundedPoleRing (h : R.HasPeriod K z φ S γ η) :
    φ * η ∈ R.boundedPoleRing S := by
  obtain ⟨_, -, b, mem, -, rfl⟩ := h
  simpa using mem [] (by simp) _

include hz

/-- **Periods are unique up to exact forms.** Put `φ = f^((p - 1) / m)` with `f ≠ 0` and `m > 0`,
and let `S` contain `K`, so that it is an open subset of the generic fibre. The difference of two
periods of one cochain on `S` lies in each additive group `N` that contains the derivatives `∂y/∂zᵢ`
of all `y` such that `φ y` has bounded poles on `S`. -/
theorem sub_mem [CharZero k] (h : R.HasPeriod K z (R.powPredDiv m f) S γ η)
    (h' : R.HasPeriod K z (R.powPredDiv m f) S γ η') (hm : 0 < m) (hf : f ≠ 0)
    (generic : range (algebraMap K L) ⊆ S) {N : AddSubgroup R.Ultraproduct}
    (derivatives : ∀ i y, R.powPredDiv m f * y ∈ R.boundedPoleRing S →
      R.extend (partials K z i) y ∈ N) :
    η - η' ∈ N := by
  -- The difference is the global `n`-form of a closed cochain `b`. The charts on which its poles
  -- are bounded cover `S`, so `b` has a primitive with bounded poles.
  obtain ⟨𝒢, large, b, bounded, closed, eq⟩ :
      R.HasPeriod K z (R.powPredDiv m f) S 0 (η - η') := by
    simpa [sub_eq_add_neg] using
      h.add (h'.smul (e := -1) (by simp) (neg_mem (one_mem _)) (mul_comm ..))
  obtain ⟨g, mem, rfl⟩ :=
    exists_totalDifferential_eq hz hm hf bounded (isCover_genericFibre hz generic large) closed
  rw [← eq]
  exact extDeriv_mem (R.frame K z)
    (fun i w ↦ derivatives i _ (by simpa using mem [] (by simp) w)) _

/-! ### A period of the Frobenius cocycle is not exact -/

variable (h : R.HasPeriod K z φ S (frobeniusCocycle z β) η)
include h

/-- A period of the Frobenius cocycle is `n! (z₁ ⋯ zₙ)^(p-1) dz` up to an exact form. -/
theorem sub_mem_exactTopForms :
    η - n.factorial * ∏ j, R.pow (· - 1) (z j) ∈ exactTopForms (R.frame K z) := by
  -- On the chart `e` with the coordinates `z` the lifts have `δz = 0`. So there the cocycle is
  -- `n! z^(p-1) dz`, and it is also `b [] - d (b [e])`, for a primitive `b`.
  obtain ⟨_, -, b, -, total, rfl⟩ := h
  set F := R.frame K z
  let e : RelativeChart K L n := ⟨∅, hz⟩
  let u (j : Fin n) := R.pow (· - 1) (z j)
  have form (r j s) : (frobeniusPullback z (β r) (z j)).1 e s = if j = s then u j else 0 := by
    simp [frobeniusPullback, oneCochain, e, u, hz.1.partials_apply, eq_comm]
  have value : frobeniusCocycle z β [e] (.finRange n) = n.factorial * (Matrix.diagonal u).det :=
    alternatingProduct_singleton (fun r j ↦ funext (form r j)) fun _ _ ↦ sub_self _
  have difference (w) : b [] w - extDeriv F (b [e]) w = frobeniusCocycle z β [e] w :=
    congr($total [e] w)
  rw [← Matrix.det_diagonal, ← value, ← difference, sub_sub_cancel]
  exact extDeriv_mem F (N := (exactTopForms F).toAddSubgroup)
    (fun _ _ ↦ apply_mem_exactTopForms F _ _) _

variable [CharZero k]

/-- Let `Φ` be the Cartier operator in the coordinates `(t, z)`, where `t` is a transcendence basis
of `K / k`. If `η dz` is a period of the Frobenius cocycle, then `Φ (r η) = 1` for some `r` in the
internal ring of `K`, that is, for some polynomial `r` of degree `O(p)` in finitely many members of
`K`. -/
theorem exists_cartier_mul_eq_one {ι : Type} [Fintype ι] [DecidableEq ι] {t : ι → K}
    (ht : IsTranscendenceBasis k t) :
    ∃ r ∈ R.internalRingOf K,
      R.cartier (Sum.elim (algebraMap K L ∘ t) z) (r * η) = 1 := by
  -- Take `r = ∏ tᵢ^(p-1) / n!`. Up to an exact form, which `Φ` kills, `r η` is the product of the
  -- `(p-1)`-st powers of all coordinates `x`, which `Φ` takes to `1`.
  set x := Sum.elim (algebraMap K L ∘ t) z
  let r := (n.factorial : K)⁻¹ • ∏ i, R.pow (· - 1) (t i)
  have r_mem : r ∈ R.internalRingOf K := smul_mem_internalRing
    (mem_range_self _) (prod_pow_pred_mem_internalRing fun _ ↦ mem_range_self _)
  have top : r * (n.factorial * ∏ j, R.pow (· - 1) (z j)) = ∏ i, R.pow (· - 1) (x i) := by
    simp [r, x, pow_apply, Algebra.smul_def, mul_mul_mul_comm, n.factorial_ne_zero]
  have hx : AlgebraicIndependent k x := (ht.sumElim_algebraMap hz).1
  have difference :=
    cartier_mul_eq_zero_of_mem_exactTopForms hz ht r_mem (h.sub_mem_exactTopForms hz)
  rw [mul_sub, top, map_sub, cartier_prod_pow hx, sub_eq_zero] at difference
  exact ⟨r, r_mem, difference⟩

/-- **A period `η dz` of the Frobenius cocycle is not exact**: `η` is not of the form
`∑ ∂yᵢ/∂zᵢ`. -/
theorem notMem_exactTopForms : η ∉ exactTopForms (R.frame K z) := by
  -- The Cartier operator takes some `r η` to `1`, with `r` in the internal ring of `K`. If `η dz`
  -- were exact, this value would be `0`.
  classical
  have := R.fg.tower_bot K
  obtain ⟨t, ht⟩ := exists_finset_isTranscendenceBasis k K
  obtain ⟨r, hr, one⟩ := h.exists_cartier_mul_eq_one hz ht
  exact fun exact ↦ by simpa [one] using cartier_mul_eq_zero_of_mem_exactTopForms hz ht hr exact

end HasPeriod

/-! ### Existence -/

variable [CharZero k]
include hz

/-- **The Frobenius cocycle has a period** on `S`, for the multiplier `f^((p-1)/m)`, if its local
lifts are no more singular than the form `f (dz)^m ≠ 0` allows. Precisely, let `𝒢` be a set of
charts that covers `S` and belongs to the filter `logCharts` of the definition of a period. Suppose
that at each valuation ring `W ⊇ S` there are forms `ρⱼ dxⱼ` with `ρⱼ xⱼ ∈ W` (a *frame*, such as
the `dlog xⱼ`) with two properties. First, `f (dz)^m` is a regular multiple of
`(ρ₁ dx₁ ∧ ⋯ ∧ ρₙ dxₙ)^m`. Second, on each chart of `𝒢` around `W` each of the `n` lifts `β s` of
Frobenius extends to a lift `x^p + p δx`, the one with `δ = 0` on the coordinates, for which the
`ρⱼ^p δxⱼ` have bounded poles at `W`. -/
theorem exists_hasPeriod_of_frames (hm : 0 < m) (hf : f ≠ 0) {S : Set L} {𝒢}
    (large : 𝒢 ∈ R.logCharts K n) (cover : IsCover k S RelativeChart.domain 𝒢)
    (frames : ∀ W : ValuationSubring L, S ⊆ W → ∃ x ρ : Fin n → L, (∀ j, ρ j * x j ∈ W) ∧
      (∃ b ∈ W, f = b * (jacobian (partials K z) x * ∏ j, ρ j) ^ m) ∧
      ∀ i ∈ 𝒢, (i.domain : Set L) ⊆ W → ∀ s j,
        R.frob (ρ j) * (β s).onChart i.basis (x j) ∈ R.boundedPoleRing (W : Set L)) :
    ∃ η, R.HasPeriod K z (R.powPredDiv m f) S (frobeniusCocycle z β) η := by
  -- By the vanishing theorem it is enough to bound the poles of the cocycle.
  suffices bounded : frobeniusCocycle z β ∈ R.boundedPoleCochains (R.powPredDiv m f) S 𝒢 from
    have ⟨b, mem, total⟩ :=
      exists_totalDifferential_eq hz hm hf bounded cover (totalDifferential_frobeniusCocycle hz)
    ⟨_, 𝒢, large, b, mem, total, rfl⟩
  intro l respects ξ
  -- At a point `W` of an intersection let `f = b J ^ m`, where `J dz = ρ dx`. Up to a bounded
  -- factor the multiplier is `J ^ p`.
  refine mem_boundedPoleRing_of_valuationSubring fun W hW ↦ ?_
  obtain ⟨above, overlap⟩ := union_subset_iff.1 hW
  obtain ⟨x, ρ, regular, ⟨b, hb, eq⟩, bounded⟩ := frames W above
  set J := jacobian (partials K z) x * ∏ j, ρ j
  set y := frobeniusCocycle z β l ξ
  have ne : J ≠ 0 := ne_zero_pow hm.ne' (right_ne_zero_of_mul (eq ▸ hf))
  have factor : R.powPredDiv m f * y = J⁻¹ • (R.powPredDiv m b * (R.frob J * y)) := by
    simp [eq, R.frob_eq_smul_powPredDiv_pow hm J, ne, mul_assoc]
  have product_mem : R.frob J * y ∈ R.boundedPoleRing (W : Set L) :=
    frob_mul_frobeniusCocycle_mem hz regular
      (fun i occurs ↦ bounded i (respects i occurs) (iUnion₂_subset_iff.1 overlap i occurs)) ξ
  exact mem_of_eq_of_mem factor (Subalgebra.smul_mem _
    (mul_mem (mem_boundedPoleRing_of_mem_internalRing
      (powPredDiv_mem_internalRing hb)) product_mem) _)

variable (R K z) in
/-- The form `f (dz)^m` on the fibres of `L / K` has *bounded primitives* above the open set of the
base where the functions in `S ⊆ K` are regular. This means the following, if `f ≠ 0`. Take any `n`
lifts of Frobenius on `K` that are *logarithmic* on `U ⊆ K`: for each `b ∈ U` the quotient
`δb / b^p` has bounded poles above `S`. Then their Frobenius cocycle has a period above `S`
(`HasPeriod`), for the multiplier `f^((p-1)/m)`. The members of `U` are called *test functions*. The
model case is a relative logarithmic form on a log smooth family. -/
def HasBoundedPrimitives (m : ℕ) (f : L) (S U : Set K) : Prop :=
  f ≠ 0 → ∀ β : Fin n → R.FrobeniusLift K,
    (∀ r, ∀ b ∈ U, (β r).log b ∈ R.boundedPoleRing (algebraMap K L '' S)) →
    ∃ η, R.HasPeriod K z (R.powPredDiv m f) (algebraMap K L '' S) (frobeniusCocycle z β) η

/-- **Locally logarithmic forms have bounded primitives.** Let `U ⊆ K` contain a subfield `E`, and
let `S ⊆ K` contain the image of a ring `A`. Take finitely many forms
`dlog x = dlog x₁ ∧ ⋯ ∧ dlog xₙ` with all `xⱼ` algebraic over `E[z]`. Suppose that at each valuation
ring of `L` over `A` the form `f (dz)^m ≠ 0` is a regular multiple of one of the `(dlog x)^m`, where
`m > 0`. Take lifts of Frobenius on `K` such that `δu / u^p` has bounded poles above `S` for each
`u ∈ U`. Then their Frobenius cocycle has a primitive `b` such that `f^((p-1)/m) b` has bounded
poles above `S` (`HasBoundedPrimitives`). -/
theorem hasBoundedPrimitives_of_isValuativelyDominated {ι : Type} [Finite ι] {x : ι → Fin n → L}
    {A E : Type} [CommRing A] [Algebra A K] [Algebra A L] [IsScalarTower A K L] [Field E]
    [Algebra E K] [Algebra E L] [IsScalarTower E K L] {S U : Set K} (hm : 0 < m)
    (hS : ∀ a, algebraMap A K a ∈ S) (hU : ∀ b, algebraMap E K b ∈ U)
    (algebraic : ∀ c j, IsAlgebraic (Algebra.adjoin E (range z)) (x c j))
    (dominated : IsValuativelyDominated A f fun c ↦ logJacobian (partials K z) (x c) ^ m) :
    R.HasBoundedPrimitives K z m f S U := by
  -- Take the charts that are logarithmic for all pairs of a lift and a function `x c j`. These
  -- charts cover `S`.
  intro hf β log
  let 𝒢 := {i : RelativeChart K L n | ∀ q : Fin n × ι × Fin n,
    ((β q.1).onChart i.basis).log (x.uncurry q.2) ∈ R.boundedPoleRing i.domain}
  have large : 𝒢 ∈ R.logCharts K n := eventually_all.2 fun _ ↦ eventually_log_mem ..
  have cover : IsCover k (algebraMap K L '' S) RelativeChart.domain 𝒢 :=
    isCover_logCharts hz (fun _ ↦ algebraic ..) fun _ b ↦ log _ _ (hU b)
  refine exists_hasPeriod_of_frames hz hm hf large cover fun W above ↦ ?_
  -- At `W` the form is `b (dlog x)^m`, with `b` regular, for a member `x c` of the family. Take the
  -- frame of the `dlog xⱼ`, with the factors `ρⱼ = 1 / xⱼ`.
  obtain ⟨c, le⟩ := dominated W fun a ↦ above ⟨_, hS a, (IsScalarTower.algebraMap_apply ..).symm⟩
  obtain ⟨b, form : b * logJacobian (partials K z) (x c) ^ m = f⟩ := (W.valuation_le_iff ..).1 le
  refine ⟨x c, (x c)⁻¹, fun j ↦ ?_, ⟨b, b.2, ?_⟩, fun i hi inside s j ↦ ?_⟩
  · -- The product `ρⱼ xⱼ` is `0` or `1`.
    by_cases x c j = 0 <;> simp [*]
  · -- The form is a regular multiple of `(dlog x)^m`, and `dlog x = dx / ∏ xⱼ`.
    simp [← form, logJacobian_eq_jacobian_div_prod, div_eq_mul_inv]
  · -- The `δxⱼ / xⱼ^p` have bounded poles on the chart `i`, hence at `W`.
    have bounded : ((β s).onChart i.basis).log (x c j) ∈ R.boundedPoleRing (W : Set L) :=
      boundedPoleRing_le_of_subset inside (hi (s, c, j))
    simpa [PDerivation.log, div_eq_inv_mul] using bounded

/-- Suppose that at each valuation ring of `L` over `K` the form `f (dz)^m ≠ 0`, with `m > 0`, is a
regular multiple of one of finitely many forms `(dlog x₁ ∧ ⋯ ∧ dlog xₙ)^m`. Then the Frobenius
cocycle of any `n` lifts has a period on the generic fibre, for the multiplier `f^((p-1)/m)`. -/
theorem exists_hasPeriod_genericFibre (hm : 0 < m) (hf : f ≠ 0) {ι : Type} [Finite ι]
    {x : ι → Fin n → L}
    (dominated : IsValuativelyDominated K f fun c ↦ logJacobian (partials K z) (x c) ^ m)
    (β : Fin n → R.FrobeniusLift K) :
    ∃ η, R.HasPeriod K z (R.powPredDiv m f) (range (algebraMap K L)) (frobeniusCocycle z β) η := by
  -- All functions are algebraic over `K[z]`, and all lifts are logarithmic on `K`.
  have bounded : R.HasBoundedPrimitives K z m f univ univ :=
    hasBoundedPrimitives_of_isValuativelyDominated (E := K) hz hm mem_univ mem_univ
      (fun _ _ ↦ hz.isAlgebraic.1 _) dominated
  simpa using bounded hf β fun r b _ ↦ by simpa using (β r).log_mem b

end Cartier.Reduction
