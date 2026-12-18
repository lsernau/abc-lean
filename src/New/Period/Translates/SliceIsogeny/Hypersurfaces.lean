import Lib.Automorphic.Degree.Embedding
import Lib.Automorphic.Wronskian.CovariantWord
import Lib.Derivation.HomogeneousOrder
import Lib.Hermitian.Slice.Irreducible
import New.Period.Translates.AuxiliaryForms.Translate
import New.Period.JetConditions.UpperBound

/-!
# From zeros of high order to hypersurfaces of small degree

This file proves zero estimates for the determinant method: a modular form of any level and weight
with zeros of high order on a set `Ω` vanishes on a whole subdomain. They bound from below the
number of conditions that `Ω` imposes. Forms `θ` embed `Γ \ 𝔛` in projective space, where `𝔛` is the
hermitian domain of the Lie algebra `D`. The set `Ω` lies in a *slice* `W = 𝔛 ∩ (y + V_ℝ)`, for a
rational subalgebra `V` normalised by `y`. The constant `C` is polynomial in the size of the
embedding (the index of `Γ`, the weight and the number of the `θ`) and the Killing discriminant,
with an exponent that depends on the dimension.

If each hypersurface of degree `d` that contains `Ω` contains `W`, and `(d + 1) c ≥ C`, then a form
of weight `l` with zeros of order `c (l + 1)` on `Γ Ω` vanishes on `W`
(`IsNormalisedSubalgebra.forcesVanishing_of_hypersurfaces`, used in `LeastSlice`). For `d = 0` and
`Ω ≠ ∅` the first hypothesis holds, so a form with zeros of order `C (l + 1)` on one orbit is zero
(`forcesVanishing_univ`, used in `DeterminantOnPowers`). For the proof, the trace of a power of the
form has level `Γ` and keeps the ratio of order and weight, a multiple of it is a polynomial in the
`θ`, and the zero estimate of `Lib.Derivation.HomogeneousOrder` applies.
-/

open Derivation Matrix Module MvPolynomial Set

namespace HermitianDatum

variable {n w d l i : ℕ} {D : HermitianDatum n} {Γ Λ : Subgroup D.aut} {Ω : Set (Fin n → ℝ)}
  {F : D.holomorphic}

/-- **Lowering the level by a trace** keeps the ratio of order and weight. Let `F` be a form of
weight `l` for a group `Λ` of finite index, with `F p ≠ 0` and order at least `i` on the orbit of a
set `Ω` under `Γ`. For some `m > 0` there is a form `E` of weight `m l` for `Γ` with `E p ≠ 0` and
order at least `m i` on `Ω`. In the proof `E` is the trace of `F ^ m`. -/
theorem exists_mem_formSpace_mem_vanishingIdeal_mul [Λ.FiniteIndex]
    (hF : F ∈ D.formSpace Λ l) {p} (ne : F.1 p ≠ 0)
    (order : ∀ x : D.domain, x.1 ∈ Zariski.orbit Γ Ω → F ∈ D.vanishingIdeal x i) :
    ∃ m > 0, ∃ E ∈ D.formSpace Γ (m * l), E.1 p ≠ 0 ∧
      ∀ y : D.domain, y.1 ∈ Ω → E ∈ D.vanishingIdeal y (m * i) := by
  -- The values `v` at `p` of the translates of `F` have a nonzero power sum.
  obtain ⟨T, hT, one_mem, -⟩ := Λ.exists_transversal Γ
  have aut (γ : T) := isRealAut_coe γ.1.1
  let v (γ : T) := ((aut γ).slashHom l F).1 p
  obtain ⟨m, m_pos, -, sum_ne⟩ := Finset.univ.exists_sum_pow_ne_zero (x := v)
    ⟨⟨1, one_mem⟩, by simp [v, ne]⟩
  -- It is the value of the trace `E` of `F ^ m`, the first symmetric function of its translates.
  let E := ∑ γ, (aut γ).slashHom (m * l) (F ^ m)
  have form : E ∈ D.formSpace Γ (m * l) := by
    simpa [Finset.esymm_map_val, Finset.powersetCard_one, -Finset.attach_val] using!
      esymm_slashHom_mem_formSpace hT (SetLike.pow_mem_graded m hF) 1
  have value : E.1 p = ∑ γ, v γ ^ m := by
    simp [E, v, IsRealAut.slashHom_apply, div_pow, pow_mul']
  refine ⟨m, m_pos, E, form, value.trans_ne sum_ne, fun y hy ↦ sum_mem fun γ _ ↦ ?_⟩
  -- The order of `F ^ m` on the orbit is `m i`, and translation keeps it.
  rw [(aut γ).slashHom_mem_vanishingIdeal, vanishingIdeal, pow_mul']
  exact Ideal.pow_mem_pow (order _ ⟨γ, γ.1.2, y, hy, rfl⟩) m

/-! From here on `V` is a rational subalgebra that the point `y` normalises (`hV`). -/

variable {V : Submodule ℚ (Fin n → ℚ)} {y : Fin n → ℝ} (hV : D.IsNormalisedSubalgebra V y)
include hV

/-- Let `F` be nonzero at some point `p` of the slice `𝔛 ∩ (y + V_ℝ)`. If `F H` has order at least
`j` at all points of the slice, so has `H`. -/
theorem IsNormalisedSubalgebra.mem_vanishingIdeal_of_mul {p x : D.domain} {H j}
    (hp : p.1 ∈ D.slice V y) (ne : F.1 p ≠ 0)
    (order : ∀ z : D.domain, z.1 ∈ D.slice V y → F * H ∈ D.vanishingIdeal z j)
    (hx : x.1 ∈ D.slice V y) : H ∈ D.vanishingIdeal x j := by
  -- A derivative `g` of `H` of order less than `j` is zero at the points where `F = f` is not.
  refine D.fixedChart.mem_vanishingIdeal_iff.2 fun α lt ↦ ?_
  obtain ⟨f, hf, f_eq⟩ := exists_isHolomorphic_apply_eq F
  obtain ⟨g, hg, g_eq⟩ := exists_isHolomorphic_apply_eq (multiIterate D.fixedChart.derivation α H)
  have continuous : ContinuousWithinAt f (D.slice V y) p :=
    (hf.continuousOn p p.2).mono (Set.sep_subset ..)
  have near : ∀ᶠ z in nhdsWithin p (D.slice V y), g z = 0 := by
    filter_upwards [continuous.eventually_ne (f_eq p ▸ ne), self_mem_nhdsWithin] with z ne hz
    lift z to D.domain using hz.1
    rw [← f_eq] at ne
    exact g_eq z ▸ D.fixedChart.mem_vanishingIdeal_iff.1
      ((Ideal.IsMaximal.mul_mem_pow _ (order _ hz)).resolve_left ne) α lt
  -- So it is zero near `p`, and on all of the slice by the identity theorem in a chart.
  obtain ⟨c⟩ := hV.nonempty_sliceChart
  exact (g_eq x).trans (c.eqOn_zero (hg.mono (Set.sep_subset ..)) hp near hx)

/-! From here on bounds are terms of a growth scale `τ`: read `τ (s + c)` as a polynomial in `τ s`.
The offsets `c` count steps of the proof and are not sharp. By `disc` the power `3 ^ n` is at most
`τ.dim s` and the Killing discriminant at most `τ s`. -/

variable {τ : GrowthScale} {s M r : ℕ} {θ : (Fin n → ℝ) → Fin r → ℂ} (disc : D.DiscrLE τ s)
include disc

/-- **A zero estimate for hypersurfaces gives one for forms of any level.** Let the forms `θ` embed
`Γ \ 𝔛` in projective space with size at most `τ s` (`IsEmbeddingOfSizeLE`), and let `τ s` also
bound the Killing discriminant. Let `V` be a rational subalgebra normalised by `y`, and `Ω` a subset
of `W = 𝔛 ∩ (y + V_ℝ)`. Suppose that each homogeneous polynomial of degree `d` that vanishes on
`θ (Ω)` vanishes on `θ (W)`, and that `(d + 1) c ≥ τ (s + 200)`. Then a form of weight `l`, for any
arithmetic group, that has order at least `c (l + 1)` on the orbit `Γ Ω` is zero on `W`
(`ForcesVanishing`). So the higher the order, the lower the degree that has to be tested. -/
theorem IsNormalisedSubalgebra.forcesVanishing_of_hypersurfaces (subset : Ω ⊆ D.slice V y)
    (hθ : D.IsEmbeddingOfSizeLE Γ w (τ s) θ)
    (contains : ∀ Q, IsHomogeneous Q d → (∀ x ∈ Ω, eval (θ x) Q = 0) →
      ∀ q ∈ D.slice V y, eval (θ q) Q = 0) {c} (large : τ (s + 200) ≤ (d + 1) * c) :
    D.ForcesVanishing c (Zariski.orbit Γ Ω) (D.slice V y) := by
  intro Λ hΛ l F hF order p hp
  by_contra ne
  -- A form `E` for `Γ` has the ratio of order and weight of `F`. Let `t` be its order.
  have := hθ.finiteIndex
  obtain ⟨m, m_pos, E, hE : E ∈ D.formSpace Γ (m * l), E_ne : E.1 p ≠ 0, high⟩ :=
    exists_mem_formSpace_mem_vanishingIdeal_mul hF ne order
  set t := m * (c * (l + 1))
  have pos : 0 < t := by positivity [Nat.pos_of_mul_pos_left ((τ.one_le _).trans large)]
  -- A multiple `G` of `E` is a homogeneous polynomial in `θ`, and is not zero at `p`.
  let a := D.holomorphicComponent θ
  obtain ⟨β, boundary, β_ne⟩ := hθ.exists_isBoundaryForm p p.2
  let G := D.toHolomorphic β ^ (m * l + 1) * E ^ w
  have hG : G ∈ Submodule.span ℂ (range a) ^ (2 * (m * l) + 1) :=
    boundary.pow_mul_mem_span_pow hθ.le_congruenceSubgroup hθ.toSpansCuspForms
      (SetLike.pow_mem_graded w hE)
  have G_ne : G.1 p ≠ 0 := by simp [G, E_ne, toHolomorphic_apply boundary.mem.1, β_ne]
  have G_order (x : D.domain) (hx : x.1 ∈ Ω) : G ∈ D.vanishingIdeal x t :=
    Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (high x hx) w hθ.pos)
  -- Its degree is small against its order.
  have low := calc τ (s + 100) * (2 * (m * l) + 1)
    _ ≤ 2 * τ (s + 100) * (m * (l + 1)) := by nlinarith
    _ ≤ τ (s + 200) * (m * (l + 1)) := Nat.mul_le_mul_right _ (by small)
    _ ≤ (d + 1) * t := by grw [large, mul_assoc, mul_left_comm c]
  -- The `θ` give local coordinates at each point, so the zero estimate applies to the slice.
  let ι : D.slice V y → D.domain := inclusion (sep_subset ..)
  have etale (x) : ∃ J, evalAtPoint (ι x) (wronskian D.fixedChart.derivation (a ∘ J)) ≠ 0 :=
    hθ.exists_wronskian_component_ne_zero (ι x)
  have spreads (g) (hg : g ∈ Submodule.span ℂ (range a) ^ d) :
      (∀ x : D.slice V y, x.1 ∈ Ω → g.1 (ι x) = 0) → ∀ q, g.1 (ι q) = 0 := by
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_span_range_pow_iff.1 hg
    simp only [a, aeval_holomorphicComponent_apply
      (isHolomorphic_of_mem_automorphicForms <| hθ.mem_automorphicForms ·)]
    exact fun zero q ↦ contains Q hQ (fun x hx ↦ zero ⟨x, subset hx⟩ hx) q q.2
  have regular (H) (order : ∀ z, G * H ∈ D.vanishingIdeal (ι z) t) (x) :
      H ∈ D.vanishingIdeal (ι x) t :=
    hV.mem_vanishingIdeal_of_mul hp G_ne (fun z hz ↦ order ⟨z, hz⟩) x.2
  let W := D.formSpace Γ (w * (r * (2 * t)))
  have many : τ (s + 100) * t ^ D.dim ≤ D.dim.factorial * finrank ℂ W := by
    grw [← Submodule.finrank_mono (span_pow_le_formSpace hθ.mem_formSpace)]
    exact mul_pow_le_factorial_mul_finrank etale (Ω := Subtype.val ⁻¹' Ω) ⟨p, hp⟩ spreads hG pos
      (fun x ↦ G_order (ι x)) regular low
  -- But there are not so many forms: the dimension of `W` is at most `K t ^ dim` with `K` small.
  let K := τ (s + 80) * τ s * (2 * w * r + 1) ^ D.dim
  have few : finrank ℂ W ≤ K * t ^ D.dim := by
    grw [finrank_formSpace_le disc, hθ.index_le,
      show w * (r * (2 * t)) + 1 ≤ (2 * w * r + 1) * t by lia, mul_pow, ← mul_assoc]
  have K_lt : D.dim.factorial * K + 1 ≤ τ (s + 100) := by
    have r_le : r ≤ τ s := by simpa using hθ.card_le
    unfold K
    grw [Nat.factorial_le_pow]
    small [hθ.weight_le, D.dim_le_rank.trans disc.dim_le]
  grw [few, ← mul_assoc] at many
  exact many.not_gt (Nat.mul_lt_mul_of_pos_right K_lt (by positivity))

omit hV

/-- Let `τ s` bound the Killing discriminant (`disc`) and the level `M > 0`. Then the principal
congruence subgroup `Γ(M)` has a subgroup `Γ` whose quotient is embedded in projective space by `r`
forms `θ` of weight `w`, with *size* at most `τ (s + 1100)`: this number bounds the index of `Γ`,
`w` and `r` (`IsEmbeddingOfSizeLE`). The offset `1100` is a generous count of steps. -/
theorem exists_isEmbeddingOfSizeLE_congruenceSubgroup (hM : M ∈ Ioc 0 (τ s)) :
    ∃ Γ ≤ D.congruenceSubgroup M, ∃ w r, ∃ θ : _ → Fin r → ℂ,
      D.IsEmbeddingOfSizeLE Γ w (τ (s + 1100)) θ :=
  -- The group `Γ(3 M)` has the level three, as the embedding of Baily and Borel asks.
  have level : 3 * M ∈ Ioc 0 (τ (s + 5)) := ⟨mul_pos three_pos hM.1, by small [hM.2]⟩
  have := D.finiteIndex_congruenceSubgroup level.1
  have hΓ := D.index_congruenceSubgroup_le (disc.mono le_self_add).dim_le level
  have ⟨r, θ, basis⟩ := exists_isFormBasis (D.congruenceSubgroup (3 * M)) (τ (s + 300))
  ⟨_, congruenceSubgroup_anti (dvd_mul_left ..), _, r, θ,
    basis.isEmbeddingOfSizeLE (disc.mono (s.le_add_right 1010)) (.of_discrLE disc le_rfl)
      (congruenceSubgroup_anti (dvd_mul_right ..)) (hΓ.trans (by small)) (by small)⟩

/-- **A zero estimate on one orbit.** A form of any level and weight `l` with order at least
`C (l + 1)` on the orbit under the integral automorphisms of a set `Ω` that meets the domain is zero
on the whole domain (`ForcesVanishing`). Here `τ s` bounds the discriminant of the Killing form, in
the rapidly growing sequence `τ`, and `C = τ (s + 1300)` is ample. -/
theorem forcesVanishing_univ (hy : y ∈ Ω ∩ D.domain) :
    D.ForcesVanishing (τ (s + 1300)) (Zariski.orbit (⊤ : Subgroup D.aut) Ω) univ := by
  obtain ⟨Γ, -, w, r, θ, hθ⟩ :=
    exists_isEmbeddingOfSizeLE_congruenceSubgroup disc ⟨one_pos, τ.one_le s⟩
  -- A constant that is zero at `y` is zero everywhere.
  have contains (Q) (hQ : IsHomogeneous Q 0) (zero : ∀ x ∈ ({y} : Set _), eval (θ x) Q = 0) (q)
      (_ : q ∈ D.slice ⊤ y) : eval (θ q) Q = 0 := by
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hQ.totalDegree_le)] at zero ⊢
    simpa using zero
  -- So the criterion applies, with the whole domain as the slice.
  have forces := (isNormalisedSubalgebra_top hy.2).forcesVanishing_of_hypersurfaces
    (disc.mono le_self_add) (subset := by simpa [slice_top] using hy.2) hθ contains (one_mul _).ge
  have inside : Zariski.orbit Γ {y} ⊆ Zariski.orbit (⊤ : Subgroup D.aut) Ω :=
    smul_subset_smul (subset_univ _) (singleton_subset_iff.2 hy.1)
  exact fun Λ hΛ l F hF order x _ ↦
    forces.mono inside subset_rfl hΛ l F hF order x ((slice_top y).ge x.2)

end HermitianDatum
