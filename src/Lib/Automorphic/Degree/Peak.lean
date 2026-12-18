import Lib.Automorphic.Degree.Basis
import Lib.Hermitian.Thick.Bernstein
import Lib.Hermitian.Thick.Net

/-!
# Cusp forms with a peak, and the density of interpolation nodes

This file constructs cusp forms that are close to a given bounded holomorphic function times a peak,
like peak sections of a line bundle. Let `D` be a Lie algebra on `ℤⁿ` with a hermitian symmetric
domain of dimension `N`. A point is *thick* (far from the cusps) if no nonzero integral vector is
short for its Hodge norm. Two points are *within `κ`* if their Hodge norms agree up to the factor
`κ`.

Let the automorphism `g` take the thick point `p` to the base point, and let `h` be bounded and
holomorphic. The Petersson norm of `h ∣ g` is small far from `p`, as the canonical kernel decays
with the distance from the base point. So for a deep congruence subgroup its Poincaré series is
close to the first term near `p`, and small on orbits far from `p` (`IsThick.exists_peak`).
It follows that,
for a large weight `k` and level and a bounded integer `κ ≥ 1`, a Lagrange basis of the cusp forms
for a group of index at most `k` has at least `(κ k) ^ N` nodes with a translate within a small
multiple of `κ` of `p` (`IsLagrangeBasis.exists_nodes_near`): through fewer nodes there is a
polynomial, and its series would be tiny at all nodes. Used in `Series.SlowWronskian`,
`Degree.HeckeOrbit` and `New.Period.JetConditions.LowerBound`.

Reference: Tian, On a set of polarized Kähler metrics on algebraic manifolds, 1990, Lemmas 1.2, 2.3;
cf. Marzo, Ortega-Cerdà, Equidistribution of Fekete points on the sphere, 2010.
-/

open Matrix

open MvPolynomial in
/-- Through fewer than `L ^ N` points of `ℂ ^ N` there is a hypersurface of degree at most `N L`. -/
theorem MvPolynomial.exists_totalDegree_le_and_eval_eq_zero {N L : ℕ} {J : Type} [Fintype J]
    (v : J → Fin N → ℂ) (few : Fintype.card J < L ^ N) :
    ∃ P : MvPolynomial (Fin N) ℂ, P ≠ 0 ∧ P.totalDegree ≤ N * L ∧ ∀ j, eval (v j) P = 0 := by
  -- The monomials of degree less than `L` in each variable outnumber the conditions.
  let α : (Fin N → Fin L) ↪ Fin N →₀ ℕ :=
    Fin.valEmbedding.arrowCongrRight.trans Finsupp.equivFunOnFinite.symm.toEmbedding
  obtain ⟨P, mem, ne, zero⟩ := exists_ne_zero_forall_eq_zero_of_card_lt (S := .range α)
    (fun j ↦ (aeval (v j)).toLinearMap) (by simpa [α.injective.encard_range] using mod_cast few)
  refine ⟨P, ne, Finset.sup_le fun _ hβ ↦ ?_, zero⟩
  obtain ⟨i, rfl⟩ := mem hβ
  simpa [Finsupp.sum_fintype] using! Finset.sum_le_card_nsmul .univ _ _ fun l _ ↦ (i l).is_le'

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut} {p y : Fin n → ℝ}
  {k M s : ℕ} {τ : GrowthScale} {g : Matrix (Fin n) (Fin n) ℝ} {h : (Fin n → ℝ) → ℂ}
  {r S δ : ℝ} (hp : D.IsThick (τ s) p) (disc : D.DiscrLE τ s)
include hp disc

/-! ### The Poincaré series of a function with a peak -/

section Series

variable (hg : D.IsRealAut g) (centre : g *ᵥ p = D.base) (bounded : ∀ y ∈ D.domain, ‖h y‖ ≤ S)
  (hk : 8 * n ^ 2 ≤ k) (hr : 0 < r)
  (hδ : τ (s + 20) * (S * (2 / r) ^ k) ≤ δ)
include hg centre bounded hk hr hδ

/-- **The terms far from `p` are small.** Let the term `τ s` of a fast growing sequence bound the
discriminant and the inverse squared Hodge norms of nonzero integral vectors at `p`, and let the
rank be small (`DiscrLE`). Let `g` take
`p` to the base point, let `‖h‖ ≤ S`, `k ≥ 8 n²` and `r > 0`. Take finitely many points `γ y` whose
Hodge norms do not agree with those at `p` up to the factor `r²`. The Petersson norms of `h ∣ g`
there add up to at most `δ`, for any `δ ≥ τ (s + 20) S (2 / r) ^ k`. Half of the weight outweighs
the number of points of an orbit at a given distance, and the other half gives the gain. -/
theorem IsThick.sum_peterssonNorm_le (hy : y ∈ D.domain) (T : Finset Γ)
    (far : ∀ γ ∈ T, ¬ D.HodgeNormsComparable (r ^ 2) p (γ.1 • y)) :
    ∑ γ ∈ T, D.peterssonNorm k (D.slash k g h) (γ.1 • y) ≤ δ := by
  -- Each unit of weight gives the term of `γ` a factor `K γ`, and `γ y` is within `4 / K γ` of `p`.
  have mem (γ : Γ) := act_mem_domain γ.1 hy
  let K (γ : Γ) : ℝ := D.kernelMetric (g *ᵥ γ.1 • y)
  have near (γ) : D.HodgeNormsComparable (4 / K γ) p (γ.1 • y) :=
    hg.hodgeNormsComparable_iff.1
      (centre ▸ hodgeNormsComparable_div_kernelMetric (hg.mapsTo (mem γ)))
  have nonneg : 0 ≤ S := (norm_nonneg _).trans (bounded _ hy)
  -- In a short basis at `p` a power of `K` is summed by counting integral matrices.
  have sum_le : ∑ γ ∈ T, K γ ^ (4 * n ^ 2) ≤ τ (s + 20) := by
    obtain ⟨P, short⟩ : ∃ P, D.IsShortBasis P p (τ (s + 8)) := hp.exists_isShortBasis disc
    simpa only [inv_inv] using short.sum_inv_pow_le (w := fun γ => (K γ)⁻¹) (by small [disc.dim_le])
      (fun γ => (near γ).mono (by grw [div_eq_mul_inv, show (4 : ℝ) ≤ τ (s + 8) by small])) T
  grw [← hδ, ← sum_le, Finset.sum_mul]
  refine Finset.sum_le_sum fun γ hγ => ?_
  have moved := hg.mapsTo (mem γ)
  have K_pos : 0 < K γ := kernelMetric_pos moved
  have small : K γ ≤ (2 / r) ^ 2 := by
    have lt : r ^ 2 < 4 / K γ := lt_of_not_ge fun le => far γ hγ ((near γ).mono le)
    rw [div_pow, le_div_comm₀ K_pos (by positivity)]
    linarith
  have gain : K γ ^ k ≤ K γ ^ (4 * n ^ 2) * (2 / r) ^ k := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq, mul_pow, ← pow_mul, pow_right_comm]
    gcongr ?_ * ?_ ^ k
    exact pow_le_pow_of_le_one K_pos.le (kernelMetric_le_one moved) (by omega)
  grw [peterssonNorm_slash hg (mem γ), peterssonNorm, bounded _ moved, gain, mul_left_comm]

/-- **Cusp forms with a peak.** Let `τ s` bound the discriminant and the inverse squared Hodge norms
of nonzero integral vectors at `p`, and let the rank be small (`DiscrLE`). Let `g` take `p` to the
base point, let `h` be holomorphic with
`‖h‖ ≤ S`, let `k ≥ 8 n²` and `r > 0`, and let `Γ` have a level `M ≥ τ (s + 20) r⁴`. Let
`δ ≥ τ (s + 20) S (2 / r) ^ k`. Some cusp form `f` of weight `k` for `Γ` differs from `h ∣ g` by at
most `δ` within `r²` of `p`, in the Petersson norm. At any point `y` its norm is at most `A + δ`, if
`A ≥ 0` bounds `h ∘ g` at the points of the orbit of `y` within `r²` of `p`. -/
theorem IsThick.exists_peak (hh : D.IsHolomorphic h) (deep : Γ ≤ D.congruenceSubgroup M)
    (level : τ (s + 20) * r ^ 4 ≤ M) : ∃ f ∈ D.boundedForms Γ k,
      (∀ y, D.HodgeNormsComparable (r ^ 2) p y → D.peterssonNorm k (f - D.slash k g h) y ≤ δ) ∧
      ∀ y ∈ D.domain, ∀ A ≥ 0,
        (∀ γ ∈ Γ, D.HodgeNormsComparable (r ^ 2) p (γ • y) → ‖h (g *ᵥ γ • y)‖ ≤ A) →
          D.peterssonNorm k f y ≤ A + δ := by
  -- Take the Poincaré series `f` of `φ = h ∣ g`. At most one term comes from within `r²` of `p`.
  set φ := D.slash k g h
  let f := D.poincareSeries Γ k φ
  have hf : f ∈ D.boundedForms Γ k :=
    poincareSeries_mem_boundedForms (q := 0) (by omega)
      (hg.slash_mem_growthLE (mem_growthLE_of_le hh S (by simpa)))
  have close (y) (near : D.HodgeNormsComparable (r ^ 2) p y) : D.peterssonNorm k (f - φ) y ≤ δ := by
    have hy := near.mem_right
    have alone (γ : Γ) (close : D.HodgeNormsComparable (r ^ 2) p (γ.1 • y)) : γ = 1 :=
      Subtype.ext <| hp.eq_of_hodgeNormsComparable disc (deep γ.2) (one_mem _) close (by simpa)
        (by rwa [← pow_mul])
    simpa [peterssonNorm, slash_one hy] using
      D.peterssonNorm_poincareSeries_sub_sum_le hy {1} fun T outside =>
        hp.sum_peterssonNorm_le disc hg centre bounded hk hr hδ hy T
          fun γ hγ close => outside γ hγ (Finset.mem_singleton.2 (alone γ close))
  refine ⟨f, hf, close, fun y hy A nonneg le_A ↦ ?_⟩
  by_cases! meets : ∃ γ ∈ Γ, D.HodgeNormsComparable (r ^ 2) p (γ • y)
  · obtain ⟨γ, hγ, near⟩ := meets
    have hz := near.mem_right
    calc _ = D.peterssonNorm k f (γ • y) := by rw [hf.2.1.peterssonNorm_act hγ hy]
      _ ≤ D.peterssonNorm k φ (γ • y) + D.peterssonNorm k (f - φ) (γ • y) :=
          sub_le_iff_le_add'.1 (le_of_abs_le abs_peterssonNorm_sub_le)
      _ ≤ A + δ := by
          grw [close _ near, peterssonNorm_slash hg hz, peterssonNorm_le_norm (hg.mapsTo hz),
            le_A γ hγ near]
  · -- On an orbit that stays away from `p` all terms are small.
    have far : D.peterssonNorm k f y ≤ δ := by
      simpa using D.peterssonNorm_poincareSeries_sub_sum_le hy ∅ fun T _ =>
        hp.sum_peterssonNorm_le disc hg centre bounded hk hr hδ hy T fun γ _ => meets γ γ.2
    linarith

end Series

/-! ### Nodes near a thick point -/

namespace IsLagrangeBasis

variable {m : ℕ} {q : Fin m → Fin n → ℝ} {ℓ : Fin m → (Fin n → ℝ) → ℂ}
  (nodes : D.IsLagrangeBasis Γ k q ℓ)
include nodes

/-- **A function that is nearly largest at a point and zero at the nodes near it is zero.** Let
`τ s` bound the discriminant and the inverse squared Hodge norms of nonzero integral vectors at `p`,
and let the rank be small (`DiscrLE`).
Let `q` be the nodes, at most `8 ^ k` in number, of a Lagrange basis of the cusp forms of weight
`k ≥ τ (s + 25)` and level `τ (s + 30)`. Let `h` be holomorphic, with `‖h‖ ≤ 3 ^ k ‖h p‖` on the
domain. If `h` is zero at the translates of nodes within `96²` of `p`, then `h p = 0`. With `r = 96`
the factor `(2 / r) ^ k` of `exists_peak` outweighs `3 ^ k` and the number of nodes. -/
theorem apply_eq_zero_of_nodes (few : m ≤ 8 ^ k)
    (deep : Γ ≤ D.congruenceSubgroup (τ (s + 30))) (hk : τ (s + 25) ≤ k)
    (hh : D.IsHolomorphic h) (largest : ∀ y ∈ D.domain, ‖h y‖ ≤ 3 ^ k * ‖h p‖)
    (zero : ∀ j, ∀ γ ∈ Γ, D.HodgeNormsComparable (96 ^ 2) p (γ • q j) → h (γ • q j) = 0) :
    h p = 0 := by
  -- Take a cusp form `f` within `δ = V / (4 · 8 ^ k)` of `h` times a peak at `p`, where
  -- `V = ‖h p‖`.
  obtain ⟨g, hg, sq, centre⟩ := exists_isRealAut_mulVec_eq hp.mem base_mem_domain
  have back (y) : g *ᵥ g *ᵥ y = y := by simp [sq]
  set V := ‖h p‖
  let δ := V / 4 / 8 ^ k
  have constant : (τ (s + 20) * 4 : ℝ) ≤ 2 ^ k :=
    mod_cast (hk.trans' (by small)).trans k.lt_two_pow_self.le
  have error := calc τ (s + 20) * (3 ^ k * V * (2 / 96) ^ k)
    _ ≤ 2 ^ k / 4 * (3 ^ k * V * (2 / 96) ^ k) := by grw [(le_div_iff₀ four_pos).2 constant]
    _ = V / 4 * (2 * 3 * (2 / 96)) ^ k := by
        simp only [mul_pow]
        ring
    _ = δ := by norm_num [δ, div_eq_mul_inv _ (_ ^ k), div_pow]
  obtain ⟨f, hf, close, le⟩ := hp.exists_peak disc hg centre (h := h ∘ g.mulVec)
    (fun y hy ↦ largest _ (hg.mapsTo hy)) (hk.trans' (by small [disc.dim_le])) (by norm_num) error
    (hh.comp_mulVec hg.toIsMorphism) deep (by small)
  -- It is at most `δ` at all nodes, so at most `V / 2` at `p`.
  have tiny (j) : D.peterssonNorm k f (q j) ≤ δ := by
    simpa using le _ (nodes.mem_domain j) 0 le_rfl fun γ hγ near ↦ by simp [back, zero j γ hγ near]
  have upper : D.peterssonNorm k f p ≤ 2 * (V / 4) := by
    grw [nodes.peterssonNorm_le_sum hf hp.mem, tiny, Fin.sum_const, few]
    simp [δ, mul_div_cancel₀]
  -- But at `p` it is within `δ ≤ V / 4` of the peak, of height `V`.
  have height : D.peterssonNorm k (D.slash k g (h ∘ g.mulVec)) p = V := by
    rw [peterssonNorm_slash hg hp.mem, peterssonNorm, Function.comp, back, centre,
      kernelMetric_base]
    simp [V]
  have lower : |D.peterssonNorm k f p - V| ≤ δ := by
    grw [← height, abs_peterssonNorm_sub_le,
      close p ((HodgeNormsComparable.refl hp.mem).mono (by norm_num))]
  have δ_le : δ ≤ V / 4 := div_le_self (by positivity) (by bound)
  exact norm_le_zero_iff.1 (by linarith [neg_le_of_abs_le lower])

open MvPolynomial in
/-- **Many nodes lie near a thick point.** Let the term `τ s` of a fast growing sequence bound the
discriminant and the inverse squared Hodge norms of nonzero integral vectors at `p`. Let `q` be the
nodes of a Lagrange basis of the cusp forms of weight `k ≥ τ (s + 85)` for a group of level
`τ (s + 35)` and index at most `k`. Let `1 ≤ R ≤ τ (s + 1)` and `L ≤ R k`. Then at least `L ^ D.dim`
nodes have a translate whose Hodge norms agree with those at `p` up to the factor `3 · 96² d R`,
where `d = τ.dim s` bounds `3 ^ n`, for the rank `n` of the lattice (`DiscrLE`). -/
theorem exists_nodes_near (deep : Γ ≤ D.congruenceSubgroup (τ (s + 35))) [Γ.FiniteIndex]
    (hΓ : Γ.index ≤ k) (hk : τ (s + 85) ≤ k)
    {L R : ℕ} (hR : R ∈ Set.Icc 1 (τ (s + 1))) (hL : L ≤ R * k) :
    ∃ e : Fin (L ^ D.dim) ↪ Fin m,
      ∀ a, ∃ γ ∈ Γ, D.HodgeNormsComparable (3 * (τ.dim s * R) * 96 ^ 2) p (γ • q (e a)) := by
  classical
  let J := {j // ∃ γ ∈ Γ, D.HodgeNormsComparable (3 * (τ.dim s * R) * 96 ^ 2) p (γ • q j)}
  suffices many : L ^ D.dim ≤ Fintype.card J from
    (Function.Embedding.nonempty_of_card_le (by simpa using many)).elim
      fun e ↦ ⟨e.trans (.subtype _), (e · |>.2)⟩
  -- Otherwise a polynomial `P ≠ 0` in a chart centred at `p` is zero at these translates `γ j q j`.
  by_contra! fewer
  choose γ hγ close using fun j : J ↦ j.2
  obtain ⟨g, hg, sq, rfl⟩ := exists_isRealAut_mulVec_eq base_mem_domain hp.mem
  let c := D.fixedChart
  obtain ⟨P, P_ne, P_le, zero : ∀ j : J, eval (c.coord (g *ᵥ γ j • q j)) P = 0⟩ :=
    exists_totalDegree_le_and_eval_eq_zero (L := L) _ fewer
  let h := ((eval · P) ∘ c.coord) ∘ g.mulVec
  have hh : D.IsHolomorphic h :=
    .comp_mulVec (c.isHolomorphic_comp_coord fun v _ ↦ AnalyticOnNhd.eval_mvPolynomial P v trivial)
      hg.toIsMorphism
  -- By Bernstein's inequality it is nearly largest at a point `g z` within `3 d R` of `p`.
  have P_le : P.totalDegree ≤ τ.dim s * R * k := by
    grw [P_le, D.dim_le_rank, disc.dim_le, hL, mul_assoc]
  obtain ⟨z, near, largest : ∀ x ∈ D.domain,
      ‖eval (c.coord x) P‖ ≤ 3 ^ k * ‖eval (c.coord z) P‖⟩ :=
    c.exists_norm_eval_le P_le (mul_pos (two_pos.trans_le (τ.two_le_dim s)) hR.1)
  have value : h (g *ᵥ z) = eval (c.coord z) P := by simp [h, sq]
  replace near : D.HodgeNormsComparable (3 * (τ.dim s * R)) _ _ := mod_cast near.mulVec hg
  have thick : D.IsThick (τ (s + 5)) (g *ᵥ z) := hp.of_hodgeNormsComparable near (by small [hR.2])
  -- It is zero at each `β q j` near `g z`: this point is near `p` and the level is deep, so
  -- `β = γ j`.
  have vanishes (j β) (hβ : β ∈ Γ) (close' : D.HodgeNormsComparable (96 ^ 2) (g *ᵥ z) (β • q j)) :
      h (β • q j) = 0 := by
    let j' : J := ⟨j, β, hβ, near.trans close'⟩
    have same : β = γ j' := hp.eq_of_hodgeNormsComparable disc (deep hβ) (deep (hγ j'))
      (near.trans close') (close j') (by small [hR.2])
    exact same ▸ zero j'
  -- So it is zero at `g z`, hence on the whole domain.
  have eq : h (g *ᵥ z) = 0 := nodes.apply_eq_zero_of_nodes thick (disc.mono le_self_add)
    (nodes.card_le_pow disc hΓ hk) deep (hk.trans' (by small)) hh
    (fun y hy ↦ by simpa only [value] using! largest _ (hg.mapsTo hy)) vanishes
  obtain ⟨v, off, hv⟩ := (dense_eval_ne_zero P_ne).inter_nhds_nonempty c.target_mem_nhds
  exact off (by simpa [← value, eq, c.coord_point hv] using largest _ (c.point_mem hv))

end IsLagrangeBasis

end HermitianDatum
