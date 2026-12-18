import Lib.Automorphic.Holomorphic.Slash
import Lib.Automorphic.Series.SlowWronskian
import Lib.Automorphic.Wronskian.Division
import Lib.Hermitian.Thick.AutBelow

/-!
# Automorphic forms separate orbits and tangent vectors

This file shows by Poincaré series that there are enough automorphic forms to embed an arithmetic
quotient. Here `D` is a Lie algebra on `ℤⁿ` with a hermitian symmetric domain of dimension `dim`,
and `Γ` lies in the principal congruence subgroup of level three, so it acts freely. A function is
moderate if it is holomorphic of polynomial growth. The Wronskian of `dim + 1` forms is the
determinant of their values and first derivatives; where it is nonzero they immerse the domain in
projective space.

Forms of bounded Petersson norm and of any weight above a bound in `n` and the discriminant separate
the orbits of `Γ` (`exists_mem_boundedForms_ne_zero`) and immerse the domain
(`Chart.exists_wronskian_ne_zero`). The idea is to find a
`G` of small growth that isolates `y`: it vanishes on the orbit of `y` except at `y`. The Poincaré
series of a multiple of `G²` then agrees at `y` with its first term to the first order.
`Series.Generation` and `BailyBorel.Embedding` use this result.

Reference: Baily, Borel, Compactification of arithmetic quotients of bounded symmetric domains,
1966, §10 (as stated in Milne, Shimura varieties and moduli, 2011, Theorem 4.2); Wang, Williams,
Free algebras of modular forms on ball quotients, 2021, Thm 3.1(1).
-/

open Matrix Filter Topology

namespace HermitianDatum

variable {n k : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut} {y : Fin n → ℝ}

/-! ### Isolating a point in its orbit -/

variable {τ : GrowthScale} {s : ℕ} (disc : D.DiscrLE τ s)

include disc in
/-- For points `y` and `z` of the domain, some holomorphic function that is
`O((1 + ‖x‖) ^ τ (s + 180))` is nonzero at `y` and vanishes at every point `γ z ≠ y`, where `γ` is
an automorphism of the Lie lattice `ℤⁿ` that preserves the domain. Here `τ` is a growth scale whose
term `τ s` bounds the determinant of the Killing form and whose bound `τ.dim s` for exponents is at
least `3 ^ n` (`DiscrLE`). -/
theorem exists_ne_zero_and_eq_zero_on_orbit (hy : y ∈ D.domain) {z} (hz : z ∈ D.domain) :
    ∃ G ∈ D.growthLE (τ (s + 180)), G y ≠ 0 ∧ ∀ γ : D.aut, γ • z ≠ y → G (γ • z) = 0 := by
  -- Take forms `t` of weight `w` and a small level `Λ` whose Wronskian is nonzero at `y`.
  have n_le := disc.dim_le
  have level := D.index_congruenceSubgroup_le (τ := τ) (s := s + 90) (by small) ⟨τ.one_le _, le_rfl⟩
  set w := 8 * (n ^ 2 + 1) with hw
  have disc' := disc.mono (s.le_add_right 10)
  obtain ⟨a, -⟩ := exists_cuspPosition disc' hy
  obtain ⟨t, cusp, large⟩ := a.exists_isLargeAt_wronskian disc' hw.ge le_rfl (by small)
  have etale : D.fixedChart.wronskian t y ≠ 0 := large.ne_zero
  set Λ := D.congruenceSubgroup (τ (s + 90))
  have ht (l) : t l ∈ D.automorphicForms Λ w := boundedForms_le_automorphicForms (cusp l)
  have growth (l) := automorphicForms_le_growthLE w (ht l)
  -- An orbit of `Λ` has its values of `t` on one line. Take the product of the functions that
  -- isolate `y` on these lines, over the few orbits of `Λ` in the orbit of `z`.
  choose h mem ne zero using D.fixedChart.exists_ne_zero_and_eq_zero_on_line growth hy etale
  obtain ⟨T, hT, -, card⟩ := Λ.exists_transversal ⊤
  refine ⟨∏ δ ∈ T, h (t · (δ.1 • z)), growthLE_mono ?_
    (SetLike.prod_mem_graded _ _ _ fun β _ => mem _), ?_, fun γ moved => ?_⟩
  · grw [Finset.sum_const, smul_eq_mul, card, Λ.relIndex_top_right, level]
    small
  · simp [Finset.prod_eq_zero_iff, ne]
  · -- Write `γ = β δ` with `β ∈ Λ` and `δ ∈ T`.
    obtain ⟨⟨β, δ⟩, ⟨⟩⟩ := hT.2 ⟨γ, trivial⟩
    have line : ∃ j : ℂ, ∀ l, t l (β.1.1 • δ.1.1 • z) = j * t l (δ.1.1 • z) :=
      ⟨_, fun l => (ht l).2.apply_act β.2 (act_mem_domain _ hz)⟩
    rw [Finset.prod_apply]
    exact Finset.prod_eq_zero δ.2 (zero _ _ (act_mem_domain _ hz) moved (by rwa [mul_smul]))

/-! ### Separation by Poincaré series -/

/-- Let `G` and `F` be holomorphic of growth `a` and `b`, and vanish at `γ y` for all `γ ≠ 1`. Then
the Poincaré series of `G F`, in a weight `k ≥ a + b + 4 n²`, has at `y` the value and the first
derivatives of `G F`. -/
theorem Chart.firstJet_poincareSeries (c : D.Chart) {G F a b}
    (hG : G ∈ D.growthLE a) (hF : F ∈ D.growthLE b) (hk : a + b + 4 * n ^ 2 ≤ k) (hy : y ∈ D.domain)
    (isolate : ∀ γ : Γ, γ ≠ 1 → G (γ.1 • y) = 0 ∧ F (γ.1 • y) = 0) :
    c.firstJet (D.poincareSeries Γ k (G * F)) y = c.firstJet (G * F) y := by
  refine funext <| Fin.cases
    (poincareSeries_eq_of_forall_eq_zero (by simp +contextual [isolate]) hy) fun p => ?_
  -- Differentiate termwise.
  have termwise : HasSum (fun γ : Γ => c.partialDeriv p (D.slash k (D.realMatrix γ) (G * F)) y)
      (c.partialDeriv p (D.poincareSeries Γ k (G * F)) y) :=
    (isHolomorphic_poincareSeries hk (SetLike.mul_mem_graded hG hF)).2 c p y hy
  -- The term of `γ = 1` is `G F`. The others are products of two functions that vanish at `y`.
  refine (termwise.unique (hasSum_single 1 fun γ ne => ?_)).trans
    (c.partialDeriv_congr (fun x hx => by simp [slash_one hx]) hy p)
  have real := isRealAut_coe γ.1
  rw [← add_zero k, slash_mul_slash, c.partialDeriv_mul (hG.1.slash real) (hF.1.slash real) hy]
  simp [slash, ← aut_smul_def, isolate γ ne]

variable (three : Γ ≤ D.congruenceSubgroup 3) (hk : τ (s + 200) ≤ k) (hy : y ∈ D.domain)
include disc three hk hy

/-- **Cusp forms separate orbits.** Let `Γ` consist of elements congruent to `1` modulo `3`, and let
`k ≥ τ (s + 200)`. For points `x` and `y` of the domain some form of weight `k` for `Γ` and of
bounded Petersson norm (a cusp form, if `Γ` has finite index) is nonzero at `y`, and vanishes at `x`
unless `y ∈ Γ x`. Here `τ` is a growth scale whose term `τ s` bounds the determinant of the Killing
form and whose bound `τ.dim s` for exponents is at least `3 ^ n` (`DiscrLE`). In weight `k` the
Poincaré series of a product of two functions of growth `τ (s + 180)` converges. -/
theorem exists_mem_boundedForms_ne_zero {x} (hx : x ∈ D.domain) :
    ∃ g ∈ D.boundedForms Γ k, g y ≠ 0 ∧ ((∀ γ ∈ Γ, y ≠ γ • x) → g x = 0) := by
  -- Let `G` and `F` vanish on the orbits of `y` and `x`, but not at `y`. Take the series of `G F`.
  obtain ⟨G, hG, G_ne, G_zero⟩ := exists_ne_zero_and_eq_zero_on_orbit disc hy hy
  obtain ⟨F, hF, F_ne, F_zero⟩ := exists_ne_zero_and_eq_zero_on_orbit disc hy hx
  have large : τ (s + 180) + τ (s + 180) + 4 * n ^ 2 ≤ k := hk.trans' (by small [disc.dim_le])
  refine ⟨_, poincareSeries_mem_boundedForms large (SetLike.mul_mem_graded hG hF), ?_,
    fun other ↦ ?_⟩
  · -- Only the first term is left at `y`.
    rw [poincareSeries_eq_of_forall_eq_zero
      (fun γ ne ↦ by simp [G_zero γ (act_ne_of_ne_one three hy ne)]) hy]
    exact mul_ne_zero G_ne F_ne
  · -- All terms vanish at `x`.
    have vanishes (γ : Γ) : F (γ.1 • x) = 0 := F_zero γ (other γ γ.2).symm
    simp [poincareSeries, slash, ← aut_smul_def, vanishes]

/-- **Cusp forms separate tangent vectors.** For `Γ` and `k` as in `exists_mem_boundedForms_ne_zero`
some `dim + 1` forms of weight `k` for `Γ` and of bounded Petersson norm (cusp forms, if `Γ` has
finite index) have a nonzero Wronskian at `y`. -/
theorem Chart.exists_wronskian_ne_zero (c : D.Chart) :
    ∃ g : Fin (D.dim + 1) → _, (∀ i, g i ∈ D.boundedForms Γ k) ∧ c.wronskian g y ≠ 0 := by
  -- Let `G` vanish on the orbit of `y`, but not at `y`, and let `h = (1, z)` for the coordinates
  -- `z`. Take the Poincaré series of the `G² h_i`.
  obtain ⟨G, hG, G_ne, G_zero⟩ := exists_ne_zero_and_eq_zero_on_orbit disc hy hy
  let h := c.homogeneousCoord
  have hh := c.homogeneousCoord_mem_growthLE
  have hGh (i) := SetLike.mul_mem_graded hG (hh i)
  have large : τ (s + 180) + τ (s + 180) + 4 * n ^ 2 ≤ k := hk.trans' (by small [disc.dim_le])
  refine ⟨fun i ↦ D.poincareSeries Γ k (G * (G * h i)),
    fun i ↦ poincareSeries_mem_boundedForms large (SetLike.mul_mem_graded hG (hGh i)), ?_⟩
  -- They have the first jets of their first terms, whose Wronskian is a power of `G²`.
  calc _ = c.wronskian (fun i ↦ G * (G * h i)) y :=
        congrArg det <| funext fun i ↦ c.firstJet_poincareSeries hG (hGh i) large hy
          fun γ ne ↦ by simp [G_zero γ (act_ne_of_ne_one three hy ne)]
    _ = (G * G) y ^ (D.dim + 1) * c.wronskian h y := by
        simpa only [mul_assoc] using c.wronskian_mul (hG.1.mul hG.1) (hh · |>.1) hy
    _ ≠ 0 := by simp [h, c.wronskian_homogeneousCoord hy, G_ne]

end HermitianDatum
