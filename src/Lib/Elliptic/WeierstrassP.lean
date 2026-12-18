import Mathlib

/-!
# Values, second derivative and scaling of the Weierstrass function

This file proves the facts on the Weierstrass function that the uniformisation of elliptic curves
(`Lib.Elliptic.Uniformization`) needs. Let `L` be a lattice in `ℂ`, given by a pair of periods, with
Weierstrass function `℘` and invariants `g₂`, `g₃`.

The function `℘` takes every complex value `x` (`exists_weierstrassP_eq`), since otherwise
`1 / (℘ - x)` would be entire and periodic, hence constant by Liouville's theorem. Differentiating
the equation `℘' ^ 2 = 4 ℘ ^ 3 - g₂ ℘ - g₃` gives `℘'' = 6 ℘ ^ 2 - g₂ / 2`
(`hasDerivAt_derivWeierstrassP`). Finally, `℘` and the Eisenstein sums are homogeneous in the
lattice (`weierstrassP_mul`, `G_eq_div_of_mul_mem_iff`).

Reference: Silverman, The Arithmetic of Elliptic Curves, 2nd ed., 2009.
-/

open Filter Topology Bornology

namespace PeriodPair

variable (L : PeriodPair) {z w : ℂ}

/-! ### Poles and periods -/

@[fun_prop] theorem analyticAt_weierstrassP (hz : z ∉ L.lattice) : AnalyticAt ℂ ℘[L] z :=
  L.analyticOnNhd_weierstrassP z hz

@[fun_prop] theorem analyticAt_derivWeierstrassP (hz : z ∉ L.lattice) : AnalyticAt ℂ ℘'[L] z :=
  L.analyticOnNhd_derivWeierstrassP z hz

/-- `℘` has the same value at two points that are congruent modulo the lattice. -/
theorem weierstrassP_eq_of_sub_mem (h : z - w ∈ L.lattice) : ℘[L] z = ℘[L] w := by
  simpa using L.weierstrassP_add_coe w ⟨z - w, h⟩

/-- `℘` tends to infinity at each lattice point. -/
theorem tendsto_weierstrassP (hz : z ∈ L.lattice) : Tendsto ℘[L] (𝓝[≠] z) (cobounded ℂ) :=
  tendsto_cobounded_of_meromorphicOrderAt_neg ((L.order_weierstrassP z hz).trans_lt (by decide))

/-- The complement in `ℂ` of two translates of lattices is connected, since both are countable. -/
theorem isConnected_notMem_lattice (L' : PeriodPair) (z w : ℂ) :
    IsConnected {t | z + t ∉ L.lattice ∧ w + t ∉ L'.lattice} := by
  have countable (L : PeriodPair) (z : ℂ) : {t | z + t ∈ L.lattice}.Countable :=
    L.latticeEquivProd.injective.countable.to_set.preimage (add_right_injective z)
  simpa using! ((countable L z).union (countable L' w)).isConnected_compl_of_one_lt_rank (by simp)

/-! ### `℘` is onto -/

open Classical in
/-- `℘` takes every complex value at some point outside the lattice. -/
theorem exists_weierstrassP_eq (x : ℂ) : ∃ z ∉ L.lattice, ℘[L] z = x := by
  -- Otherwise `f = 1 / (℘ - x)` is entire and periodic, so it equals its value `0` at the origin.
  by_contra! hx
  let f (z : ℂ) := if z ∈ L.lattice then 0 else (℘[L] z - x)⁻¹
  have entire : Differentiable ℂ f := fun z ↦ by
    -- Near `z` there is no other lattice point.
    have agrees : (fun u ↦ (℘[L] u - x)⁻¹) =ᶠ[𝓝[≠] z] f := by
      filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds z),
        self_mem_nhdsWithin] with u isolated ne using (ite_eq_right fun hu ↦ isolated ⟨hu, ne⟩).symm
    have limit : Tendsto (fun u ↦ (℘[L] u - x)⁻¹) (𝓝[≠] z) (𝓝 (f z)) := by
      unfold f
      split_ifs with hz
      · exact tendsto_inv₀_cobounded.comp
          ((tendsto_sub_const_cobounded x).comp (L.tendsto_weierstrassP hz))
      · exact (((L.analyticAt_weierstrassP hz).continuousAt.tendsto.sub_const x).inv₀
          (sub_ne_zero.2 (hx z hz))).mono_left nhdsWithin_le_nhds
    exact ((MeromorphicAt.congr (by fun_prop) agrees).analyticAt
      (continuousAt_iff_punctured_nhds.2 (limit.congr' agrees))).differentiableAt
  have compact := IsZLattice.isCompact_range_of_periodic L.lattice f entire.continuous
    fun z l hl ↦ by simp [f, L.lattice.add_mem_iff_left hl, L.weierstrassP_add_coe z ⟨l, hl⟩]
  have half := L.ω₁_div_two_notMem_lattice
  simpa [f, half, sub_eq_zero, hx _ half] using
    entire.apply_eq_apply_of_bounded compact.isBounded (L.ω₁ / 2) 0

/-! ### The differential equation -/

/-- Outside the lattice the derivative of `℘` is `℘'`. -/
theorem hasDerivAt_weierstrassP (hz : z ∉ L.lattice) : HasDerivAt ℘[L] (℘'[L] z) z :=
  L.deriv_weierstrassP ▸ (L.analyticAt_weierstrassP hz).differentiableAt.hasDerivAt

/-- Outside the lattice the derivative of `℘'` is `6 ℘ ^ 2 - g₂ / 2`. -/
theorem hasDerivAt_derivWeierstrassP (hz : z ∉ L.lattice) :
    HasDerivAt ℘'[L] (6 * ℘[L] z ^ 2 - L.g₂ / 2) z := by
  -- Differentiate the equation of the cubic.
  have product (u) (hu : u ∉ L.lattice) : ℘'[L] u *
      (deriv ℘'[L] u - (6 * ℘[L] u ^ 2 - L.g₂ / 2)) = 0 := by
    have cubic : (℘'[L] · ^ 2) =ᶠ[𝓝 u] fun v ↦ 4 * ℘[L] v ^ 3 - L.g₂ * ℘[L] v - L.g₃ :=
      mem_of_superset (L.isClosed_lattice.isOpen_compl.mem_nhds hu) L.derivWeierstrassP_sq
    have derivative := cubic.deriv_eq
    simp (disch := fun_prop (disch := assumption)) at derivative
    linear_combination derivative / 2
  -- The factor `℘'` is not zero, since not all values of `℘` are roots of the cubic.
  obtain zero | zero := L.analyticOnNhd_derivWeierstrassP.eq_zero_or_eq_zero_of_mul_eq_zero
    (fun u hu ↦ by fun_prop (disch := assumption)) product
    (by simpa using! (L.isConnected_notMem_lattice L 0 0).2)
  · have root (x) : 4 * x ^ 3 - L.g₂ * x - L.g₃ = 0 := by
      obtain ⟨u, hu, rfl⟩ := L.exists_weierstrassP_eq x
      simp [← L.derivWeierstrassP_sq u hu, zero u hu]
    grind [root 0, root 1, root 2]
  · exact (L.analyticAt_derivWeierstrassP hz).differentiableAt.hasDerivAt.congr_deriv
      (sub_eq_zero.1 (zero z hz))

/-! ### Scaling -/

variable {c : ℂ} (hc : c ≠ 0)
include hc

/-- A non-zero multiple `c L` of a lattice is a lattice. -/
theorem exists_mul_mem_iff : ∃ L' : PeriodPair, ∀ z, c * z ∈ L'.lattice ↔ z ∈ L.lattice := by
  refine ⟨⟨c * L.ω₁, c * L.ω₂, LinearIndependent.pair_iff.2 fun s t h => ?_⟩, fun z => ?_⟩
  · exact LinearIndependent.pair_iff.1 L.indep s t <|
      mul_left_cancel₀ hc (by simpa [mul_add, mul_left_comm] using h)
  · simp only [mem_lattice, mul_left_comm _ c, ← mul_add, mul_right_inj' hc]

variable {L} {L' : PeriodPair} (h : ∀ z, c * z ∈ L'.lattice ↔ z ∈ L.lattice)
include h

/-- A sum over the lattice `L' = c L`, written as a sum over `L`. -/
theorem tsum_lattice_eq_of_mul_mem_iff (f : ℂ → ℂ) :
    ∑' l : L'.lattice, f l = ∑' l : L.lattice, f (c * l) :=
  let e : L.lattice ≃ L'.lattice := (Equiv.mulLeft₀ c hc).subtypeEquiv fun z => (h z).symm
  (e.tsum_eq fun l => f l).symm

/-- The Eisenstein sum `G n` is homogeneous of degree `-n` in the lattice: if `L' = c L`, then
`G n L' = G n L / c ^ n`. -/
theorem G_eq_div_of_mul_mem_iff (n : ℕ) : L'.G n = L.G n / c ^ n := by
  rw [G, G, tsum_lattice_eq_of_mul_mem_iff hc h fun l => (l ^ n)⁻¹, ← tsum_div_const]
  exact tsum_congr fun l => by ring

/-- The Weierstrass function is homogeneous of degree `-2` in the lattice and the argument: if
`L' = c L`, then `℘[L'] (c z) = ℘[L] z / c ^ 2`. -/
theorem weierstrassP_mul (z : ℂ) : ℘[L'] (c * z) = ℘[L] z / c ^ 2 := by
  rw [weierstrassP, weierstrassP, ← tsum_div_const,
    tsum_lattice_eq_of_mul_mem_iff hc h fun l => 1 / (c * z - l) ^ 2 - 1 / l ^ 2]
  exact tsum_congr fun l => by field_simp

end PeriodPair
