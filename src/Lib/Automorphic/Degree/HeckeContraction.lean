import Lib.Automorphic.Degree.HeckeOrbit
import Lib.Automorphic.HeckeTranslate

/-!
# Cusp forms are bounded by powers of Hecke translates

This file bounds a cusp form by high powers of finitely many Hecke translates of any nonzero cusp
form. Let `D` be a Lie algebra `𝔤` over `ℤ` with a hermitian symmetric domain (`HermitianDatum`),
`Λ` an arithmetic group and `|f|` the pointwise Petersson norm. A *Hecke map* is an automorphism `β`
of `𝔤_ℚ` that preserves the domain; its denominator `N` makes `N β` and `N β⁻¹` integral. Effective
bounds are terms of a sequence `τ` (`GrowthScale`) whose steps outgrow Ackermann's function `ack 4`:
if `τ s` bounds the rank, structure constants and base point of `D`, the index of `Λ` and the weight
`k` of the cusp form `w ≠ 0`, then *small* means at most `τ (s + c)` with `c` absolute.

Main result (`exists_isBigO_slash_pow`): there are finitely many Hecke maps `β` of small
denominator with `|g| ≤ C max |w ∣ β| ^ r`, for a cusp form `g` for `Λ` and a small `r`. Idea: write
a point as `x = exp (i ∑ t_j ad N_j) x₀` with nilpotent `N_j`, *depths* `t_j ≥ 0` and `x₀` *thick*,
that is, far from the cusps (`CuspPosition`); on the upper half plane `x = x₀ + i t`. At any given
thick point some Hecke translate of `w` is *large*, or comparable with its supremum. Then
Cartwright's theorem (`Cusp.DecayRate`) gives `|w|(β x) ≥ exp (-‖t‖ / A) / C` for some `β`,
where the bound `A` is so large that `g` decays faster than `exp (-r ‖t‖ / A)`. Used in
`Lib.Automorphic.Tower.Invariants` and in `EffectiveProperness` and `Szpiro` of
`New.Shimura.CanonicalTower`.
-/

open Matrix Set Filter

namespace HermitianDatum.IsSmallQuotient

variable {n k s : ℕ} {D : HermitianDatum n} {Λ : Subgroup D.aut} [Λ.FiniteIndex]
  {τ : GrowthScale} {w : (Fin n → ℝ) → ℂ} (hΛ : D.IsSmallQuotient Λ (τ s))
  (hk : k ∈ Icc 1 (τ s)) (hw : w ∈ D.boundedForms Λ k) (ne : D.restrict w ≠ 0)
  (hτ : τ.Absorbs (ack 4))
include hΛ hk hw ne hτ

/-- **A cusp form is large at a Hecke translate of each thick point.** Let `τ s` bound the rank, the
structure constants and the base point of `D`, the index of `Λ` and the weight `k ≥ 1` of the cusp
form `w ≠ 0`. Let the nonzero integral vectors have squared Hodge norm at least `1 / τ (s + 100)` at
`p`. Then `|w| < 12 |w|(β p)` on the domain, for some Hecke map `β` of denominator at most
`τ (s + 350)`. One step of `τ` outgrows Ackermann's function `ack 4` (`hτ`); an exponential would
do. -/
theorem exists_isLargeAt_smul_of_isThick {p} (hp : D.IsThick (τ (s + 100)) p) :
    ∃ β ∈ D.autDenLE (τ (s + 350)), D.IsLargeAt k w (β • p) (6 * 2) := by
  -- Take any point `z` where the Petersson norm exceeds half its supremum.
  have fast : τ.Absorbs id := hτ.id_of_ack
  obtain ⟨⟨y, hy⟩, y_ne : w y ≠ 0⟩ := Function.ne_iff.1 ne
  obtain ⟨z, hz, large : D.IsLargeAt k w z 2⟩ :=
    Real.exists_forall_lt_two_mul hw.2.2 hy ((peterssonNorm_pos_iff hy).2 y_ne)
  -- Cusp forms decay with the depth, and `2 ≤ exp 1`. So the depths of `z` are small: `z` is thick.
  obtain ⟨c : D.CuspPosition z (τ (s + 40)), -⟩ := exists_cuspPosition (hΛ.discrLE fast) hz
  have depth_le : ‖c.depth‖ ≤ Λ.index * (n * k + 1) :=
    (large.mono Real.exp_one_gt_two.le).norm_depth_le c hk.1 hw
  have thick : D.IsThick (τ (s + 100)) z :=
    c.isThick.of_hodgeNormsComparable c.hodgeNormsComparable <| by
      grw [half_le_self (norm_nonneg _), depth_le]
      small [hΛ.sizeLE.dim_le, hk.2, hΛ.index_le]
  -- Both thick points have translates `γ z` and `δ p` of small norm. The form is large at the
  -- first, so also at a Hecke translate `α δ p` of the second.
  obtain ⟨γ, hγ, z_small⟩ := hΛ.exists_act_mem_domainNormLE_of_isThick fast thick
  obtain ⟨δ, -, p_small⟩ := hΛ.exists_act_mem_domainNormLE_of_isThick fast hp
  have invariant : D.peterssonNorm k w (γ • z) = D.peterssonNorm k w z :=
    hw.2.1.peterssonNorm_act hγ hz
  replace large : D.IsLargeAt k w (γ • z) 2 := large.of_le (by rw [invariant])
  obtain ⟨α, hα, moved : D.IsLargeAt k w (α • δ • p) (6 * 2)⟩ := large.exists_heckeTranslate hw.1
    ((hΛ.sizeIn fast).mono (by omega)) hτ.dimAbsorbs.two_pow_of_ack (by small [hk.2]) (by small)
    z_small p_small
  refine ⟨α * δ.1.toRat, ?_, by simpa [mul_smul, Subgroup.smul_def] using moved⟩
  simpa using mul_mem_autDenLE hα (toRat_mem_autDenLE δ one_pos)

/-- **A cusp form is large at a Hecke translate of each point, up to a slowly growing loss.** Let
`τ s` bound the rank, the structure constants and the base point of `D`, the index of `Λ` and the
weight of the cusp form `w ≠ 0`. The *cusp position* `c` writes `x = exp (i ∑ t_j ad N_j) x₀`, with
`x₀` far from the cusps, nilpotent integral vectors `N_j` and `t_j ≥ 0`, like `x₀ + i t` on the
upper half plane. Put `A = τ (s + 40)`, so that `c.loss = exp (A² + ‖t‖ / A)`. Then
`|w| < c.loss · |w|(β x)` on the domain, for some rational automorphism `β` of the domain with
denominator at most `τ (s + 420)`. -/
theorem exists_isLargeAt_heckeTranslate {x} (c : D.CuspPosition x (τ (s + 40))) :
    ∃ β ∈ D.autDenLE (τ (s + 420)), D.IsLargeAt k w (β • x) c.loss := by
  -- Some translate `w ∣ α` is large at the thick point `p` of Cartwright's theorem.
  obtain ⟨p, hp, cartwright⟩ := c.cartwright (hΛ.discrLE hτ.id_of_ack)
  obtain ⟨α, hα, large⟩ := hΛ.exists_isLargeAt_smul_of_isThick hk hw ne hτ (hp.mono (by small))
  have peak : D.IsLargeAt k (D.slash k (α.1.map (↑)) w) p (2 ^ τ (s + 32)) :=
    (hα.1.isLargeAt_slash_iff hp.mem).2 (large.mono (mod_cast by small))
  -- So it is large, up to the loss, at some `γ x`. Take `β = α γ`, which has the denominator of
  -- `α`.
  obtain ⟨γ, slow⟩ := cartwright (hw.1.slash hα.1) (by small [hk.2]) peak
  replace slow : D.IsLargeAt k w (α • γ • x) c.loss :=
    (hα.1.isLargeAt_slash_iff (act_mem_domain γ c.isTranslate.1)).1 slow
  refine ⟨α * γ.1.toRat, ?_, by simpa [mul_smul, Subgroup.smul_def] using slow⟩
  exact autDenLE_mono (by small) (mul_mem_autDenLE hα (toRat_mem_autDenLE γ one_pos))

/-- **Cusp forms are bounded by powers of Hecke translates of any nonzero cusp form.** Let `τ s`
bound `D`, the index of `Λ` and the weight `k` of the cusp form `w ≠ 0`, as in
`exists_isLargeAt_heckeTranslate`. Let `g` be a form of bounded Petersson norm for `Λ`, and let
`r ≤ τ (s + 10)`; if `r > 0`, let `g` have positive weight, so that it is a cusp form. Then
`|g| = O(max |w ∣ β| ^ r)` on the domain, in the Petersson norms, where `β` runs over a nonempty
finite set of Hecke maps (rational automorphisms of the domain) of denominator at most
`τ (s + 420)`. -/
theorem exists_isBigO_slash_pow {l r g} (hg : g ∈ D.boundedForms Λ l) (l_pos : 0 < r → 0 < l)
    (hr : r ≤ τ (s + 10)) : ∃ R : Finset (GL (Fin n) ℚ),
      ↑R ⊆ D.autDenLE (τ (s + 420)) ∧ Nonempty R ∧ D.peterssonNorm l g =O[𝓟 D.domain]
        (D.peterssonNorm k (fun x (β : R) ↦ D.slash k (β.1.1.map (↑)) w x) · ^ r) := by
  -- The maps in a finite set `R` give all translates of `w` by maps `β` of small denominator.
  have disc := hΛ.discrLE hτ.id_of_ack
  obtain ⟨R, below, -, represents⟩ := exists_eqOn_slash (s := s + 420) (τ := τ)
    (hΛ.index_le.trans (by small)) (disc.mono (by omega)).dim_le
  refine ⟨R, below, (represents 1 (one_mem_autDenLE (τ.one_le _))).nonempty, ?_⟩
  obtain rfl | r_pos := r.eq_zero_or_pos
  · simpa using isBigO_one_of_mem_boundedForms hg
  -- At each point one of the translates is large, up to the factor in Cartwright's theorem.
  refine peterssonNorm_isBigO_pow (hΛ.index_le.trans (by small)) disc (l_pos r_pos) hg
    (by small) fun c ↦ ?_
  obtain ⟨β, hβ, large⟩ := hΛ.exists_isLargeAt_heckeTranslate hk hw ne hτ c
  obtain ⟨α, same⟩ := represents β hβ
  have hy := c.isTranslate.1
  exact ⟨Pi.single α 1, ((IsRealAut.isLargeAt_slash_iff hβ.1 hy).2 large).congr hy
    fun x hx ↦ by simp [Pi.single_apply, same hw.2.1 hx]⟩

end HermitianDatum.IsSmallQuotient
