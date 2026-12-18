import New.Shimura.SmallForms.Model.Values

/-!
# Small models

This file constructs Baily–Borel type projective models of arithmetic quotients with equations of
bounded degree and height; that models over `ℚ̄` exist is Faltings' theorem. Let `X` be the
hermitian symmetric domain of a Lie algebra over `ℤ` with a special base point `y₀`. *Small* means
at most a fixed later term `σ (s + c)` of a fast growing sequence (`GrowthScale`). Let cusp forms
`θ` embed `Λ \ X`. A *boundary form* is a cusp form of level `3` that *decays faster*,
`|β| ≤ C |θ| ^ 2` in Petersson norms, and whose powers turn all forms into polynomials in `θ`
(`IsBoundaryForm`).
A *chart* (`Model.WronskianChart`) consists of `dim X + 1` coordinates, the first a boundary form,
that are étale off the first. In a *small model* (`Model.IsSmall`) the `θ_i` span the cusp
forms of their weight, charts cover the quotient, and the values at enough points `w y₀` to
determine a form are algebraic, of degree and logarithmic height at most `2 ^ σ (s + c)`. If
`σ.Absorbs id`, this is small, and so are the equations (`Model.Values`). The main result assumes
the stronger `σ.Absorbs (ack 4)`.

Main result (`IsSmallWithSpecialBasePoint.exists_model_isSmall`): if the Lie algebra and `y₀` are
small, each arithmetic `Λ` that is trivial modulo `3` has a model that is small in terms of its
index, in one weight for all `Λ`. Take a basis `θ` of level `3` with small values, the powers
`G = ω W ^ k` of its Wronskians and the monomials `θ_i ^ ℓ θ_j` of that weight. The model lists
their products and a basis for `Λ` with small values. The `G θ_0 ^ ℓ θ_l` are the charts; the values
are small by `Main`. Used in `CanonicalTower` and `New.Period`.

Reference: Faltings, Arithmetic varieties and rigidity, 1984, per Peters, arXiv 1704.03410, 2017,
Prop. 2.1 (models over Q̄); Baily, Borel, Compactification of arithmetic quotients of bounded
symmetric domains, 1966, §10.
-/

open Matrix MvPolynomial Size

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {σ : GrowthScale} {s t k : ℕ}

/-! ### Charts -/

section Charts

variable {ι : Type} {θ : (Fin n → ℝ) → ι → ℂ} {ω : ℂ} {J : Fin (D.dim + 1) → ι}
  {Γ : Subgroup D.aut}

local notation "ℓ" => (dim D + 1) * k

variable (D k θ ω) in
/-- Let `θ_i` be forms of weight `k`, let `ω` be a number, `N = dim X` and `ℓ = (N + 1) k`. The
*chart factors* are the forms `ω W ^ k` for the Wronskian `W` of `θ_(J 0), …, θ_(J N)` (index `J`)
and `θ_i ^ ℓ θ_j` (index `(i, j)`), all of weight `k (ℓ + 1)`. Products of two of them are the
coordinates of a Wronskian chart (`Model.exists_wronskianChart`). -/
noncomputable def chartFactors : (Fin (D.dim + 1) → ι) ⊕ ι × ι → (Fin n → ℝ) → ℂ
  | .inl J => (D.wronskianPowers k θ ω · J)
  | .inr (i, j) => (θ · i) ^ ℓ * (θ · j)

local notation "φ" => chartFactors D k θ ω

theorem chartFactors_mem_boundedForms (hθ : ∀ i, (θ · i) ∈ D.boundedForms Γ k) :
    ∀ o, φ o ∈ D.boundedForms Γ (k * (ℓ + 1))
  | .inl J => wronskianPowers_mem_boundedForms hθ J
  | .inr _ => mul_mem_boundedForms (pow_mem_boundedForms (hθ _) _) (hθ _)

/-- **The coordinates of the charts have small values.** Let the forms `θ_i` have algebraic values
of bounded size at points that determine a form (`HasSmallTestValues`). There is a number `ω ≠ 0`
with the following property. Let `f` be a product of two `chartFactors`: each is `ω W ^ k` for a
Wronskian `W` of the `θ_i`, or some `θ_i ^ ℓ θ_j` with `ℓ = (dim X + 1) k`.
For each rational automorphism `w` of denominator at most `σ s`, the value `(f ∣ w)(y₀)` at the base
point is algebraic, of degree and logarithmic height at most `2 ^ σ (s + 2058)`. -/
theorem HasSmallTestValues.exists_heckeValue_chartFactors_mul_mem [Fintype ι]
    (hθ : D.HasSmallTestValues Γ k θ σ s) : ∃ ω ≠ 0, ∀ o o', ∀ w ∈ D.autDenLE (σ s),
      D.heckeValue (k * (ℓ + 1) * 2) (D.chartFactors k θ ω o * D.chartFactors k θ ω o') w ∈
        smallPolyRoots (σ.exp 2 (s + 2058)) ∅ := by
  obtain ⟨ω, ne, values⟩ := hθ.exists_heckeValue_mem_smallPolyRoots
  refine ⟨ω, ne, fun o o' w hw ↦ ?_⟩
  let f := D.chartFactors k θ ω
  suffices factor : ∀ o,
      D.heckeValue (k * (ℓ + 1)) (f o) w ∈ smallPolyRoots (σ.exp 2 (s + 2048)) ∅ by
    simpa only [heckeValue, mul_two, ← Pi.mul_apply, ← slash_mul_slash] using
      mul_mem_smallPolyRoots (factor o) (factor o')
  -- The values `v` of the `θ_i` and those of the powers are small. So are products of few of them.
  obtain ⟨coords, powers⟩ := values w hw
  rintro (J | ⟨i, j⟩)
  · exact mem_smallPolyRoots_of_le (powers J) (by omega)
  let v (i) := D.heckeValue k (θ · i) w
  have value : D.heckeValue (k * (ℓ + 1)) (f (.inr (i, j))) w = v i ^ ℓ * v j := by
    simp only [f, v, chartFactors, slash, Pi.mul_apply, Pi.pow_apply]
    ring
  have exponent : ℓ ≤ σ.exp 2 (s + 1428) :=
    σ.le_two_pow_of_le (by small [hθ.weight_le, hθ.dim_domain_le])
  rw [value]
  small

/-- Let `θ` be cusp forms of level three and of a weight `k ≥ 8 n² + 8` (from which on Poincaré
series converge). Let `G = ω W ^ k` for a Wronskian `W` of them, and let `f` be a cusp form of level
three and the weight of `G`. Then `G f` is a boundary form. -/
theorem isBoundaryForm_wronskianPowers_mul (large : 8 * (n ^ 2 + 1) ≤ k)
    (hθ : ∀ i, (θ · i) ∈ D.boundedForms (D.congruenceSubgroup 3) k) {f}
    (hf : f ∈ D.boundedForms (D.congruenceSubgroup 3) (k * (ℓ + 1))) :
    D.IsBoundaryForm (k * (ℓ + 1) * 2) ((D.wronskianPowers k θ ω · J) * f) := by
  -- The weight is as large as `isBoundaryForm_wronskian_sq_mul` asks.
  have room : (D.dim + 1) * (3 * n * k + 1) + 4 * n ^ 2 + 2 ≤ k * (ℓ + 1) := by
    have linear : 3 * n + 4 ≤ k := by nlinarith
    nlinarith [Nat.mul_le_mul_left ((D.dim + 1) * k) linear]
  -- The product is `W ^ 2 ρ` with the cusp form `ρ = ω W ^ (k - 2) f`.
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, k = l + 2 := ⟨k - 2, by omega⟩
  let W := D.fixedChart.wronskian fun i x => θ x (J i)
  have cusp : ω • W ^ l * f ∈ D.boundedForms _ _ := mul_mem_boundedForms (Submodule.smul_mem _ ω
    (pow_mem_boundedForms (wronskian_mem_boundedForms (hθ <| J ·)) l)) hf
  have eq : (D.wronskianPowers (l + 2) θ ω · J) * f = W ^ 2 * (ω • W ^ l * f) := funext fun y => by
    simp only [wronskianPowers, W, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [eq]
  exact isBoundaryForm_wronskian_sq_mul (by omega) (hθ <| J ·) cusp (by positivity) (by ring)

/-- **Products give charts.** Let `θ` span the cusp forms of level three and a large weight `k`
(`GeneratesForms`), let `ω ≠ 0` and `ℓ = (dim X + 1) k`. Let the coordinates of the model `P`
include the nonzero products of two `chartFactors` of `θ`. Then each point lies in a chart of `P`
(`Model.WronskianChart`) of weight `2 k (ℓ + 1)`, with the constant `ω ^ (2 (ℓ + 1))`. -/
theorem Model.exists_wronskianChart (P : D.Model) [Fintype ι]
    (hθ : D.GeneratesForms (D.congruenceSubgroup 3) k θ) (ne : ω ≠ 0)
    (members : ∀ o o', D.restrict (φ o * φ o') ≠ 0 → ∃ i, (P.θ · i) = φ o * φ o')
    (y) (hy : y ∈ D.domain) :
    ∃ I : P.WronskianChart (k * (ℓ + 1) * 2) (ω ^ (2 * (ℓ + 1))), P.θ y (I 0) ≠ 0 := by
  -- Some Wronskian `W` is not zero at `y`, so one of its forms is not. Let it be the first, `θ₀`.
  obtain ⟨J, first, W_ne⟩ : ∃ J : _ → ι, θ y (J 0) ≠ 0 ∧ D.wronskians θ y J ≠ 0 := by
    obtain ⟨J, W_ne⟩ := hθ.exists_wronskian_ne_zero D.fixedChart y hy
    obtain ⟨l, first⟩ := Function.ne_iff.1 (Chart.ne_zero_of_wronskian_ne_zero W_ne)
    exact ⟨J ∘ Equiv.swap 0 l, first, (det_permute ..).trans_ne (mul_ne_zero (by simp) W_ne)⟩
  -- Put `G = ω W ^ k`, `m l = θ₀ ^ ℓ θ_(J l)` and `u = G θ₀ ^ ℓ`. The coordinates of the chart are
  -- the `G * m l = u θ_(J l)`.
  have cusp := hθ.mem_boundedForms
  have forms := chartFactors_mem_boundedForms (ω := ω) cusp
  let G := φ (.inl J)
  let m (l) := φ (.inr (J 0, J l))
  let u := G * (θ · (J 0)) ^ ℓ
  have wronskian {x} (hx : x ∈ D.domain) :
      D.fixedChart.wronskian (fun l => G * m l) x = u x ^ (D.dim + 1) * D.wronskians θ x J := by
    simpa only [u, mul_assoc] using! D.fixedChart.wronskian_mul
      (mul_mem_boundedForms (forms (.inl J)) (pow_mem_boundedForms (cusp (J 0)) ℓ)).1
        (fun l => (cusp (J l)).1) hx
  have G_ne : G y ≠ 0 := mul_ne_zero ne (pow_ne_zero k W_ne)
  have power_ne : m 0 y ≠ 0 := mul_ne_zero (pow_ne_zero _ first) first
  have etale : D.fixedChart.wronskian (fun l ↦ G * m l) y ≠ 0 := by
    simp [wronskian hy, u, G_ne, first, W_ne]
  have coords (l) : ∃ i, (P.θ · i) = G * m l :=
    members _ _ (D.fixedChart.restrict_ne_zero hy etale l)
  choose I I_eq using coords
  -- The squares of `G` and `θ₀ ^ (ℓ + 1)` are coordinates, with the product `(u θ₀) ^ 2`.
  have square {o} (ne : φ o y ≠ 0) : ∃ i, (P.θ · i) = φ o * φ o :=
    members o o (Function.ne_iff.2 ⟨⟨y, hy⟩, mul_ne_zero ne ne⟩)
  obtain ⟨g, g_eq : (P.θ · g) = G * G⟩ := square G_ne
  obtain ⟨c, c_eq : (P.θ · c) = m 0 * m 0⟩ := square power_ne
  have mul (x) : P.θ x g * P.θ x c = P.θ x (I 0) ^ 2 := by
    simp only [congrFun g_eq x, congrFun c_eq x, congrFun (I_eq 0) x, Pi.mul_apply]
    ring
  -- The first coordinate is a multiple of `G`, so a boundary form.
  have boundary : D.IsBoundaryForm _ (G * m 0) :=
    isBoundaryForm_wronskianPowers_mul hθ.le_weight cusp (forms _)
  -- The factors are the two squares, `(ℓ + 1) ^ 2` and `ℓ ^ 2` times. Each is a unit by `mul`.
  obtain ⟨factor, units, prod⟩ : ∃ factor : Fin (D.wronskianDegree (k * (ℓ + 1) * 2)) → P.κ,
      (∀ l, ∃ i, ∀ x ∈ D.domain, P.θ x (factor l) * P.θ x i = P.θ x (I 0) ^ 2) ∧
        ∀ x, ∏ l, P.θ x (factor l) = P.θ x g ^ (ℓ + 1) ^ 2 * P.θ x c ^ ℓ ^ 2 := by
    rw [show D.wronskianDegree _ = (ℓ + 1) ^ 2 + ℓ ^ 2 by ring]
    exact ⟨Fin.append (fun _ ↦ g) fun _ ↦ c,
      Fin.addCases (fun _ ↦ ⟨c, by simp [mul]⟩) fun _ ↦ ⟨g, by simp [← mul, mul_comm]⟩,
      by simp [Fin.prod_univ_add]⟩
  refine ⟨⟨I, by simpa only [I_eq] using boundary, factor, units, fun x hx ↦ ?_⟩,
    (congrFun (I_eq 0) y).trans_ne (mul_ne_zero G_ne power_ne)⟩
  -- Both sides are `G ^ (2 (ℓ + 1) ^ 2) θ₀ ^ (2 ℓ ^ 2 (ℓ + 1))`.
  rw [prod, wronskianPowers, wronskians, funext I_eq, wronskian hx, congrFun g_eq x,
    congrFun c_eq x]
  simp only [u, G, m, chartFactors, wronskianPowers, Pi.mul_apply, Pi.pow_apply]
  ring

/-- **A small model from small test values.** Let `θ` span the cusp forms of level three and weight
`k`, and let nonzero `z_i` span those for `Γ` of weight `2 k (ℓ + 1)`, where `ℓ = (dim X + 1) k`.
Let both have small test values (`HasSmallTestValues`): their weights are large, they embed their
quotients, `σ s` bounds the Lie algebra, its base point and the indices, weights and numbers of
forms, and their values at points that determine a form are algebraic, of size `2 ^ σ s`. Then some
finite list `η` of cusp forms for `Γ` of that weight has such values of size `2 ^ σ (s + 2058)`, and
affine étale charts cover the projective model of `Γ \ X` that it defines (`Model.IsSmall`). The
proof adjoins to `z` the nonzero products of two of the forms `ω W ^ k` and `θ_i ^ ℓ θ_j`
(`chartFactors`). -/
theorem HasSmallTestValues.exists_model_isSmall [Fintype ι] {μ : Type} [Fintype μ] {z : _ → μ → ℂ}
    (hθ : D.HasSmallTestValues (D.congruenceSubgroup 3) k θ σ s)
    (hz : D.HasSmallTestValues Γ (k * (ℓ + 1) * 2) z σ s) (z_ne : ∀ i, D.restrict (z · i) ≠ 0) :
    ∃ (r : ℕ) (η : _ → Fin r → ℂ) (hη : D.GeneratesFormsLocally Γ (k * (ℓ + 1) * 2) η),
      hη.toModel.IsSmall (k * (ℓ + 1) * 2) σ (s + 2058) := by
  -- Let `f` list the nonzero products `π` and `z`, and let `η` be this list, numbered by `c`.
  classical
  obtain ⟨ω, ω_ne, values⟩ := hθ.exists_heckeValue_chartFactors_mul_mem
  let F := D.chartFactors k θ ω
  let π : _ × _ → _ := fun (o, o') ↦ F o * F o'
  let ν := {p // D.restrict (π p) ≠ 0} ⊕ μ
  let f (y) : ν → ℂ := Sum.elim (π · y) (z y)
  let c := (Fintype.equivFin ν).symm
  let η (y) := f y ∘ c
  set w := k * (ℓ + 1) * 2
  -- The products are few cusp forms with small values, so we may adjoin them to `z`.
  have factors : ∀ o, F o ∈ D.boundedForms Γ (k * (ℓ + 1)) :=
    chartFactors_mem_boundedForms
      (boundedForms_anti hz.le_congruenceSubgroup <| hθ.mem_boundedForms ·)
  have cusp (p) : π p ∈ D.boundedForms Γ w := by
    simpa only [← mul_two] using mul_mem_boundedForms (factors _) (factors _)
  have card_le : Fintype.card (Fin (Fintype.card ν)) ≤ σ (s + 2058) := by
    grw [Fintype.card_fin, Fintype.card_sum, hz.card_le, Fintype.card_subtype_le, Fintype.card_prod,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, hθ.card_le]
    small [hz.dim_domain_le]
  have hη : D.HasSmallTestValues Γ w η σ (s + 2058) :=
    hz.sumElim c le_self_add (cusp ·) card_le fun _ ↦ values _ _
  -- The products give charts, so this is an automorphic model.
  let P := hη.generatesFormsLocally.toModel
  have members (p) (ne : D.restrict (π p) ≠ 0) : ∃ a, (η · a) = π p :=
    ⟨c.symm (.inl ⟨p, ne⟩), by simp [η, f]⟩
  have charts : ∃ ω', ∀ y ∈ D.domain, ∃ I : P.WronskianChart w ω', P.θ y (I 0) ≠ 0 :=
    ⟨_, P.exists_wronskianChart hθ.toGeneratesForms ω_ne fun o o' => members (o, o')⟩
  have ne_zero : ∀ i, D.restrict (f · i) ≠ 0 := Sum.rec Subtype.prop z_ne
  exact ⟨_, η, hη.generatesFormsLocally,
    { hη with restrict_ne_zero a := ne_zero (c a), exists_cover := charts }⟩

end Charts

/-- **Small models.** Let the term `σ s` of a fast growing sequence bound the Lie algebra, its base
point (a point with complex multiplication) and `m > 0`. For one multiple `w` of `m` between
`σ (s + 300)` and `σ (s + 400)`, every group `Λ` of elements congruent to `1` modulo `3`, of index
at most `σ t` with `t ≥ s`, has a small model (`Model.IsSmall`) by cusp forms `η_1, …, η_r` of
weight `w`: they span all such forms, charts cover the quotient, and their values at points that
determine a cusp form are algebraic, of size `2 ^ σ (t + 6500)`. The hypothesis `hσ` says that the
companion sequence `σ.dim`, which bounds the rank, has `2 ^ σ.dim r ≤ σ.dim (r + 1)` for all `r`. -/
theorem HasSmallSpecialBasePoint.exists_model_isSmall (base : D.HasSmallSpecialBasePoint σ s)
    (hσ : σ.DimAbsorbs (2 ^ ·)) {m : ℕ} (pos : 0 < m) (hm : m ≤ σ s) :
    ∃ w ∈ Set.Icc (σ (s + 300)) (σ (s + 400)), m ∣ w ∧ ∀ t ≥ s, ∀ {Λ : Subgroup D.aut}
      [Λ.FiniteIndex], Λ ≤ D.congruenceSubgroup 3 → Λ.index ≤ σ t →
        ∃ (r : ℕ) (η : _ → Fin r → ℂ) (hη : D.GeneratesFormsLocally Λ w η),
          hη.toModel.IsSmall w σ (t + 6500) := by
  -- A basis with small values exists once the weight is at least `σ (s + 300)`, and costs `700`
  -- levels. Take such a basis `θ` of level three and weight `k`, starting from the level `s + 310`.
  have large {v} (le : σ (s + 300) ≤ v) : D.IsLargeWeight v := .of_discrLE base.discrLE le
  let k := m * σ (s + 300)
  have le_k : σ (s + 300) ≤ k := Nat.le_mul_of_pos_left _ pos
  have k_le : k ≤ σ (s + 310) := by small
  have three : (D.congruenceSubgroup 3).index ≤ σ (s + 310) :=
    base.index_congruenceSubgroup_three_le.trans (by small)
  obtain ⟨_, θ, hθ : D.HasSmallTestValues (D.congruenceSubgroup 3) k θ σ (s + 310 + 700), -⟩ :=
    (base.mono le_self_add).exists_hasSmallTestValues hσ (large le_k) le_rfl three k_le
  -- The products of two of its chart factors have the weight `w`.
  let w := k * ((D.dim + 1) * k + 1) * 2
  have le_w : σ (s + 300) ≤ w := le_k.trans (by lia)
  have w_le : w ≤ σ (s + 400) := by small [base.dim_domain_le]
  refine ⟨w, ⟨le_w, w_le⟩, ((dvd_mul_right ..).mul_right _).mul_right 2,
    fun t ht Λ _ le hΛ => ?_⟩
  -- Adjoin them to a basis `z` of weight `w` for `Λ`. This costs `2058` levels, so start from the
  -- level `u` with `u + 700 + 2058 = t + 6500`, which bounds the index and the weight.
  let u := t + 3742
  have index_le : Λ.index ≤ σ u := hΛ.trans (σ.mono le_self_add)
  obtain ⟨_, z, hz : D.HasSmallTestValues Λ w z σ (u + 700), basis⟩ :=
    (base.mono (by omega)).exists_hasSmallTestValues hσ (large le_w) le index_le
      (w_le.trans (σ.mono (by omega)))
  exact (hθ.mono (by omega)).exists_model_isSmall hz basis.linearIndependent.ne_zero

/-- Let the Lie algebra and its special base point be bounded by `σ s`
(`IsSmallWithSpecialBasePoint`), where one step of `σ` allows applying the Ackermann function `ack
4`, so that the rank needs no bound of its own. There is one weight `k` between `σ s` and `σ (s +
2700)` such that every arithmetic group inside the congruence subgroup of level `3`, of index at
most `σ t` with `t ≥ s`, has a small model of weight `k` with the bound `σ (t + 6510)`, so with
values of size `2 ^ σ (t + 6510)`. -/
theorem IsSmallWithSpecialBasePoint.exists_model_isSmall (hσ : σ.Absorbs (ack 4))
    (hD : D.IsSmallWithSpecialBasePoint (σ s)) :
    ∃ k ∈ Set.Icc (σ s) (σ (s + 2700)), ∀ t ≥ s, ∀ {Λ : Subgroup D.aut} [Λ.FiniteIndex],
      Λ ≤ D.congruenceSubgroup 3 → Λ.index ≤ σ t →
        ∃ (r : ℕ) (θ : _ → Fin r → ℂ) (hθ : D.GeneratesFormsLocally Λ k θ),
          hθ.toModel.IsSmall k σ (t + 6510) := by
  have base : D.HasSmallSpecialBasePoint σ (s + 10) :=
    hD.hasSmallSpecialBasePoint_of_absorbs hσ.id_of_ack
  obtain ⟨k, ⟨le_weight, weight_le⟩, -, models⟩ :=
    base.exists_model_isSmall hσ.dimAbsorbs.two_pow_of_ack one_pos (σ.one_le _)
  exact ⟨k, ⟨le_weight.trans' (by small), by small⟩, fun t ht Λ _ le index_le =>
    models (t + 10) (by omega) le (index_le.trans (by small))⟩

end HermitianDatum
