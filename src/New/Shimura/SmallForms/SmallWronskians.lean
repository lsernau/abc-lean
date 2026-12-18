import Lib.Elimination.Integral.Dominates
import New.Shimura.SmallForms.Main
import New.Shimura.SmallForms.WronskianPowers

/-!
# At a deep level the Wronskians dominate cusp forms at all places

This file gives the geometric input of the Szpiro inequality: an effective, arithmetic estimate
behind the known theorem of Tai and Mumford that Shimura varieties of deep level are of general
type. (On the modular curve of level `M` the form `Δ(τ) dτ ^ 6` vanishes to the order `M - 6` at
each cusp.) Take a hermitian symmetric domain of dimension `N` with a special base point of bounded
size. Let the `θ_i` span the cusp forms of a large bounded weight `k` and embed the quotient, and
let their values at enough points to determine a form be algebraic of bounded degree and height
(`HasSmallTestValues`); put `ℓ = (N + 1) k`. The powers `G = ω W ^ k` of their Wronskians `W`, with
`ω ∈ ℂ`, have weight `k (ℓ + 1)` and play the part of pluricanonical forms. Say that `θ_b` *decays
faster* than the Wronskians if `|θ_b| ≤ C max |W| ^ (2 k)` in Petersson norms (`IsBelowWronskians`).

Main result (`exists_integrallyDominates_wronskianPowers`): let the `θ` include the coordinates of
an automorphic model of weight `k`, with a Wronskian chart for the constant `ω`
(`Model.WronskianChart`). For such `θ_b` and one bounded integer `q`, the form
`q θ_i ^ (2 ℓ + 1) θ_b`, of the weight of `G ^ 2`, is at most `max |G| ^ 2` at all valuations, and
up to a bounded factor at complex points (`IntegrallyDominates`). Indeed it is integral over `ℂ[G]`
(`WronskianPowers`), and both have small equations: in the chart, `G` is a monomial times a power of
a determinant of derivatives of the ratios of `θ`. If the group is a principal congruence subgroup
of bounded level, then once forms of a deeper level are adjoined, all the given `θ_i` decay faster
than the Wronskians (`exists_isBelowWronskians`). Also read by `AuxiliaryForms.ExponentialHeight`.
-/

open Derivation Matrix Polynomial Set Size

namespace HermitianDatum

variable {n k : ℕ} {κ : Type} {D : HermitianDatum n} {σ : GrowthScale} {s : ℕ}
  {θ : (Fin n → ℝ) → κ → ℂ} {Γ : Subgroup D.aut} {ω : ℂ} {P : D.Model}

/-- The forms `θ_i`, in the ring of holomorphic functions. -/
local notation "Θ" => holomorphicComponent D θ
/-- The number `ℓ = (N + 1) k`. The `k`-th powers of the Wronskians have the weight `k (ℓ + 1)`. -/
local notation "ℓ" => (dim D + 1) * k
/-- The powers `ω W ^ k` of the Wronskians, in the ring of holomorphic functions. -/
local notation "G" => holomorphicComponent D (wronskianPowers k D θ ω)

section Chart

variable (hP : P.IsAutomorphic k) (J : P.WronskianChart k ω)
include hP

/-- The first member of the chart. -/
local notation "θ₀" => meromorphicOfFun D (Model.θ P · (J 0))
/-- The coordinates of the chart. -/
local notation "𝓉" => affineCoord D (Model.θ P · ∘ J)
/-- The ratios `θ_i / θ₀`. -/
local notation "𝓍" => fun i ↦ meromorphicOfFun D (θ · i) / θ₀
/-- The roots of nonzero polynomials over `ℤ[t]` of degree and logarithmic height at most
`2 ^ σ u`. -/
local notation "𝒮" u:max => smallPolyRoots (GrowthScale.size (GrowthScale.exp σ 2) u) (range 𝓉)

namespace HasSmallTestValues

variable [Fintype κ] (hθ : D.HasSmallTestValues Γ k θ σ s) {e : P.κ → κ} (he : P.θ = (θ · ∘ e))
include hθ he

/-- **Equations of bounded size over a chart.** Let the forms `θ` include the coordinates of an
automorphic model `P` of weight `k` with a Wronskian chart `J` for `ω`, and let the term `σ s` of a
fast growing sequence bound their weight, their level and their values at points that determine a
form (`HasSmallTestValues`). Then the `θ_i / θ₀` and the `G / θ₀ ^ (ℓ + 1)`, for the powers
`G = ω W ^ k` of the Wronskians of `θ`, are roots of nonzero polynomials over `ℤ[t]` of degree and
logarithmic height at most `2 ^ σ (s + 2500)`; the offset counts steps of `σ`. Compare
`(dj / dτ) ^ 6 / Δ ∈ ℚ[j]`, up to a constant. -/
theorem div_mem_smallPolyRoots_of_wronskianChart : (∀ i, 𝓍 i ∈ 𝒮 (s + 2500)) ∧
    ∀ I, toMeromorphic (G I) / θ₀ ^ (ℓ + 1) ∈ 𝒮 (s + 2500) := by
  have det_ne := hP.det_jacobian_ne_zero J
  have ratio {r} (le : s + 2440 ≤ r) (i) : 𝓍 i ∈ 𝒮 r := by
    have free := hP.algebraicIndependent_affineCoord J
    rw [he] at free ⊢
    exact hθ.div_mem_smallPolyRoots (J := e ∘ J) ((σ.exp 2).mono le) free i
  refine ⟨ratio (by omega), fun I ↦ ?_⟩
  -- By the chain rule this is `u w ^ k`, for a product `u` of `ℓ + 1` ratios and the Wronskian `w`
  -- along the `∂ / ∂t`.
  let u := J.monomial fun i ↦ D.meromorphicOfFun (P.θ · i) / θ₀
  let w := wronskian (D.fixedChart.partialDerivWrt 𝓉) (𝓍 ∘ I)
  have eq : toMeromorphic (G I) / θ₀ ^ (ℓ + 1) = u * w ^ k :=
    hP.wronskianPowers_div_eq J (hθ.mem_boundedForms · |>.1) (Chart.wronskian_del_eq det_ne _)
  -- Derivatives, determinants, products and powers of small roots are small. Each costs a few steps
  -- of `σ`.
  obtain ⟨k_le, N_le⟩ := hθ.weight_le, hθ.dim_domain_le
  have small_w : w ∈ 𝒮 (s + 2467 + 13) := det_mem_smallPolyRoots (show _ ≤ σ _ by small) fun l ↦
    Fin.cases (by simpa using ratio (by omega) _)
      (Chart.partialDerivWrt_mem_smallPolyRoots det_ne (ratio (by omega) _))
  have small_u : u ∈ 𝒮 (s + 2479 + 11) :=
    prod_mem_smallPolyRoots ((Finset.card_fin _).trans_le (show ℓ + 1 ≤ σ _ by small)) fun l _ ↦ by
      simpa only [he] using! ratio (by omega) (e (J.factor l))
  exact eq ▸ mul_mem_smallPolyRoots small_u
    (pow_mem_smallPolyRoots small_w (σ.le_two_pow_of_le (by small)))

include J in
/-- **Wronskians dominate at all places**: an analytic bound by Wronskians holds at all primes too.
Let `σ s` bound forms `θ` of weight `k` as in `HasSmallTestValues`, and let them include the
coordinates of an automorphic model `P` of weight `k` with a chart `J`: its Wronskian has
`ω W₀ ^ k = ∏ u_l`. Put `G = ω W ^ k` for all Wronskians `W` of `θ`, `ℓ = (dim X + 1) k` and
`g = 2 ^ σ (s + 3210)`. For one integer `0 < q ≤ 2 ^ g`, each member `θ_b` with
`|θ_b| ≤ C max |W| ^ (2 k)` in Petersson norms (`IsBelowWronskians`) has
`|q θ_i ^ (2 ℓ + 1) θ_b| ≤ max |G| ^ 2` at all valuations, and up to the factor `2 ^ g` at all
complex points. -/
theorem exists_integrallyDominates_wronskianPowers :
    ∃ q ∈ Ioc (0 : ℕ) (2 ^ σ.exp 2 (s + 3210)), ∀ b, D.IsBelowWronskians k θ b → ∀ i,
      IntegrallyDominates (σ.exp 2 (s + 3210)) 2 G (q * (Θ i ^ (2 * ℓ + 1) * Θ b)) := by
  -- The products `θ_i ^ (2 ℓ + 1) θ_b` with a fast `θ_b` have small equations, and are integral
  -- over `G`.
  obtain ⟨small_θ, small_G⟩ := hθ.div_mem_smallPolyRoots_of_wronskianChart hP J he
  obtain ⟨k_le, card_le, N_le⟩ := hθ.weight_le, hθ.card_le, hθ.dim_domain_le
  classical
  let fast := {b // D.IsBelowWronskians k θ b}
  let product (p : fast × κ) := Θ p.2 ^ (2 * ℓ + 1) * Θ p.1
  have small_product (p) : toMeromorphic (product p) / (θ₀ ^ (ℓ + 1)) ^ 2 ∈ 𝒮 (s + 2970) := by
    rw [map_mul, map_pow, show (θ₀ ^ (ℓ + 1)) ^ 2 = θ₀ ^ (2 * ℓ + 1) * θ₀ by ring,
      mul_div_mul_comm, ← div_pow]
    exact mul_mem_smallPolyRoots
      (pow_mem_smallPolyRoots (mem_smallPolyRoots_of_le (small_θ p.2) (by omega))
      (σ.le_two_pow_of_le (by small))) (mem_smallPolyRoots_of_le (small_θ p.1) (by omega))
  have integral (p) :
      IsIntegral (Algebra.adjoin ℂ (range (monomial 1 ∘ G))) (monomial 2 (product p)) :=
    have := hθ.finiteIndex
    p.1.prop.isIntegral hθ.mem_boundedForms (hP.factor_ne_zero J) p.2
  -- There are few coordinates, powers and products, so one small `q` makes these dominated.
  have few_coords : Fintype.card (Fin D.dim) ≤ σ (s + 2970) := by small
  have few_powers : Fintype.card (Fin (D.dim + 1) → κ) ≤ σ (s + 2970) := by simpa using by small
  have few_products : Fintype.card (fast × κ) ≤ σ (s + 2970) := by
    grw [Fintype.card_prod, Fintype.card_subtype_le]
    small
  obtain ⟨q, hq, dominates⟩ :=
    exists_integrallyDominates_of_isIntegral (σ := σ.exp 2) (s := s + 2970) few_coords few_powers
      few_products (hj := by small)
      (hP.algebraicIndependent_affineCoord J) (pow_ne_zero _ (hP.meromorphicOfFun_ne_zero _))
      (fun I ↦ mem_smallPolyRoots_of_le (small_G I) (by omega)) small_product integral
  exact ⟨q, hq, fun b hb i ↦ dominates (⟨b, hb⟩, i)⟩

end HasSmallTestValues

end Chart

/-- **Passing to a deeper level.** Let cusp forms `θ` of weight `k` and level `L ≤ σ s` have
algebraic values of bounded degree and height on a set of CM points on which no nonzero cusp form
vanishes (`HasSmallTestValues`). There are cusp forms `η` of the level `L σ (s + 80)` such that the
family `v = (θ, η)` has this property too, and `|θ_i| ≤ C max |W| ^ (2 k)` in Petersson norms, for
the Wronskians `W` of `v`. -/
theorem HasSmallTestValues.exists_isBelowWronskians [Fintype κ] {L} (hL : L ∈ Ioc 0 (σ s))
    (hθ : D.HasSmallTestValues (D.congruenceSubgroup L) k θ σ s) :
    ∃ (r : ℕ) (η : (Fin n → ℝ) → Fin r → ℂ), let v (y) := Sum.elim (θ y) (η y)
      D.HasSmallTestValues (D.congruenceSubgroup (L * σ (s + 80))) k v σ (s + 2228) ∧
        ∀ i, D.IsBelowWronskians k v (.inl i) := by
  -- Let `η` be a basis of the cusp forms of the deep level `Λ`, with small test values.
  let Λ := D.congruenceSubgroup (L * σ (s + 80))
  have le : Λ ≤ D.congruenceSubgroup L := congruenceSubgroup_anti (dvd_mul_right ..)
  have pos : 0 < L * σ (s + 80) := mul_pos hL.1 (σ.one_le _)
  have := D.finiteIndex_congruenceSubgroup pos
  have level : Λ.index ≤ σ (s + 100) :=
    index_congruenceSubgroup_le (by small [hθ.discrLE.dim_le]) ⟨pos, by small [hL.2]⟩
  obtain ⟨r, η, tested : D.HasSmallTestValues Λ k η σ (s + 800), -⟩ :=
    (hθ.mono le_self_add).exists_hasSmallTestValues hθ.dimAbsorbs hθ.toIsLargeWeight
      (le.trans hθ.le_congruenceSubgroup) level (by small [hθ.weight_le])
  use r, η
  intro v
  -- The values of `θ` are small at all small points, so we may adjoin `θ` to `η`.
  have values (i w) (hw : w ∈ D.autDenLE (σ (s + 800))) :
      D.heckeValue k (θ · i) w ∈ smallPolyRoots (σ.exp 2 (s + 2228)) ∅ :=
    hθ.heckeValue_mem_smallPolyRoots le_self_add hw le_rfl i
  have card_le : Fintype.card (κ ⊕ Fin r) ≤ σ (s + 2228) := by
    grw [Fintype.card_sum, hθ.card_le, tested.card_le]
    small
  have hv : D.HasSmallTestValues Λ k v σ (s + 2228) :=
    tested.sumElim (.refl _) (by omega) (boundedForms_anti le <| hθ.mem_boundedForms ·) card_le
      values
  -- As the level is deep, the `θ_i` decay faster than the Wronskians of `v`.
  have := hθ.finiteIndex
  exact ⟨hv, fun i ↦ isBelowWronskians hθ.discrLE hθ.le_weight le_rfl hθ.weight_le
    (congruenceSubgroup_anti (dvd_mul_left ..)) hv.toSpansCuspForms hθ.index_le
    (hθ.mem_boundedForms i)⟩

end HermitianDatum
