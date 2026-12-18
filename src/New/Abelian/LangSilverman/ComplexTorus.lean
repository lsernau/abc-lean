import Lib.Theta.Height.Canonical
import Lib.Theta.SmallHeight.MatrixLemma
import New.Abelian.LangSilverman.Inertia

/-!
# The Lang–Silverman inequality and the height gap for a complex torus

This file proves the Lang–Silverman inequality for principally polarised tori; `ZarhinModel` carries
it to all abelian varieties. Let `τ` be such a torus, of height `h` and with a reduced period
matrix, defined with its `32`-torsion over a field of degree `d`. Let `S` be its rational points of
canonical height at most `t`, and let `C` denote polynomials in `d` that depend on `dim τ`. If
`τ ≠ 0` and `S` *generates* it (no nonzero endomorphism kills `End(τ) S`), then `h + 1 ≤ C t`
(`absLogHeight_thetaNull_le_of_isGeneratedBy`). If `C t < 1`, one integer `1 ≤ n ≤ C` kills `S`
(`exists_nsmul_mem_of_lt_one`); so rational points of infinite order have height at least `1 / C`,
the *height gap*. Write `R(τ) ≤ x` if the *conductor*, one plus the mass of the ramified places, is
at most `x` (`ConductorLE`).

1. Szpiro's inequality gives `h + 1 ≤ C R(τ)` (`szpiro_inequality`).
2. If `S` is dense up to level `C` (`IsDenseUpToLevel`), then `Inertia` and 1 give
   `R(τ) ≤ C (1 + t)`: take `G = ⊤` and `x = 1` in `conductorLE_of_dense`. For `τ ≠ 0` also
   `C t ≥ 1`, since for tiny `t` this bounds `h`, and then `S` is torsion of small order.
   So `R(τ) ≤ C t` (`conductorLE_of_dense_of_nonempty`).
3. Generating does not imply being dense: `(P, 0)` on the square of an elliptic curve is killed by
   the second projection. If a projection kills `S`, pass to the complementary factor, until the
   points are dense. This gives a torus `W`, zero or with `R(W) ≤ C t`, and a map `ψ = π† : W → τ`
   whose image contains a multiple of `S` (`exists_isComplexTorusHom_nsmul_mem_image`).
4. Let `S` generate. Then no nonzero endomorphism kills the images of all `φ ψ`, `φ ∈ End τ`. So
   `W ≠ 0`, and the images of the `6 ^ j`-torsion points of `W` under the `φ ψ` are dense.
   They have height zero and are unramified where `W` is. Step 2 for these points, with `G` the
   group `towerStabilizer` of `W`, gives `R(τ) ≤ C R(W)`; apply 1.
-/

open Matrix ProfiniteInt NumberField Module AbsoluteValue

noncomputable section

namespace SiegelSpace

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {τ : SiegelSpace ι}
  {W : SiegelSpace κ} {E G : Subgroup (ℂ ≃+* ℂ)} {σ : GrowthScale} {s : ℕ} {t x : ℝ}

/-- Let `ψ : W → τ` be a homomorphism of complex tori, and let the group `G ≤ Aut ℂ` fix `W` with
its points of order `6 ^ j` for all `j` (`towerStabilizer`). If an integer matrix `q` kills, modulo
periods, all points of `τ` of canonical height at most zero that `G` fixes (among them are the
images of these torsion points), then `q ψ = 0`. -/
theorem mul_eq_zero_of_pointsOfHeightLE_subset {ψ}
    (hψ : IsComplexTorusHom W.complexStructure τ.complexStructure ψ) (le : G ≤ W.towerStabilizer)
    {q : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} (kills : τ.pointsOfHeightLE G 0 ⊆ q.torusKer) : q * ψ = 0 := by
  -- It is enough that large powers `m` of `6` divide `q ψ`.
  refine eq_zero_of_forall_exists_eq_nsmul fun d : ℕ => ?_
  let m := 6 ^ (d + 5)
  have lt : d < m := le_self_add.trans_lt (Nat.lt_pow_self (by norm_num))
  have dvd : 32 ∣ m := .trans (by norm_num) (pow_dvd_pow 6 le_add_self)
  replace le : G ≤ W.levelStabilizer m := le.trans (iInf_le _ (d + 5))
  -- As `G` fixes the images of the points of order `m`, the matrix kills these points, so `m`
  -- divides it.
  have low (a : κ ⊕ κ → ℤ) : ψ.map (↑) *ᵥ (a · / m : _ → ℝ) ∈ τ.pointsOfHeightLE G 0 := by
    have fixed : (a · / m : _ → ℝ) ∈ W.fixedBy G := div_mem_fixedBy le dvd a
    exact ⟨mulVec_mem_fixedBy fixed (le.trans (levelStabilizer_anti dvd)) hψ,
      ((isTorsionPoint_div a m).intMulVec ψ).canonicalHeightLE⟩
  exact ⟨m, lt, exists_eq_nsmul fun a => mem_torusKer_mul.2 (kills (low a))⟩

variable (hτ : τ.HasDefinitionFieldOfSmallDegree E σ s)
include hτ

/-- **The inequality of Szpiro type in terms of places.** Let `x` bound the conductor of
`τ.towerStabilizer`: one plus the mass of the places whose inertia group is not contained in it.
Then the height of `τ` plus one is at most `σ (s + 30) x`. This restates
`Siegel.absLogHeight_thetaNull_le_degreeDiscrError`, as the log root discriminant of the field of
the theta nulls is at most this mass plus six times its degree. -/
theorem HasDefinitionFieldOfSmallDegree.szpiro_inequality (few : τ.towerStabilizer.ConductorLE x) :
    absLogHeight (τ.thetaNull 4) + 1 ≤ σ (s + 30) * x := by
  -- The ratios of the theta nulls of the large level `M` lie in the field of moduli `k₁`, which
  -- has small degree and is fixed by `towerStabilizer`.
  set M := largeThetaLevel (Fintype.card ι)
  let k₁ := τ.fieldOfModuli (2 * M ^ 2)
  have ratios : HasRatiosIn k₁ (τ.thetaNull M) := hasRatiosIn_fieldOfModuli
  have M_le : M ≤ σ.dim (s + 6) := hτ.dimAbsorbs.largeThetaLevel_le hτ.card_le_dim
  obtain ⟨_, degree_le⟩ : NumberField k₁ ∧ finrank ℚ k₁ ≤ σ (s + 20) :=
    numberField_fixedPoints ((hτ.add 12).index_levelStabilizer_mem (by small))
  have four_dvd : 4 ∣ M := four_dvd_of_largeThetaLevel_dvd dvd_rfl
  have le : τ.towerStabilizer ≤ τ.levelStabilizer (2 * M ^ 2) := by
    -- The level `M` is a power `6 ^ e`, so `2 M²` divides `6 ^ (2 e + 1) = 2 M² · 3`.
    obtain ⟨e, he⟩ : ∃ e : ℕ, M = 6 ^ e := ⟨_, rfl⟩
    exact iInf_le_of_le (2 * e + 1) (levelStabilizer_anti ⟨3, by rw [he]; ring⟩)
  have unramified : OutsideFewPlaces (x - 1) (k₁ ≤ ·.v.inertiaField) :=
    few.mono fun _ deep _ ha g => ha ⟨g, le (deep g.2)⟩
  -- Szpiro's inequality over `k₁` holds with the constant `b = ack 5 (ack 5 (g + 80))`,
  -- `g = dim τ`. Its error term is `(1 + log [k₁ : ℚ]) ^ b` plus the log root discriminant of `k₁`.
  have ack_le : ack 5 (Fintype.card ι + 80) ≤ σ.dim (s + 19) :=
    hτ.dimAbsorbs _ _ (by small [hτ.card_le_dim])
  obtain ⟨b, b_le, szpiro⟩ : ∃ b ≤ σ.dim (s + 20),
      absLogHeight (τ.thetaNull M) ≤ b * degreeDiscrError k₁ b :=
    ⟨_, hτ.dimAbsorbs _ _ ack_le,
      Siegel.absLogHeight_thetaNull_le_degreeDiscrError ratios⟩
  calc absLogHeight (τ.thetaNull 4) + 1 ≤ b * degreeDiscrError k₁ b + 1 := by
        grw [absLogHeight_thetaNull_four_le ratios four_dvd, szpiro]
    _ ≤ σ (s + 30) * (x - 1 + 1) := unramified.mul_degreeDiscrError_le b_le degree_le
    _ = σ (s + 30) * x := by ring

/-- The standing hypothesis and the points of small height pass to an isogeny factor; this serves
the induction on the dimension. Let `π : τ → W` be a homomorphism with `π π† = n ≤ σ s`, where `†`
is the adjoint for the polarisations. Then some group `E'` of index at most `σ (s + 20)` fixes `W`
with its level-`32` structure, and `π` maps the points of height at most `t` fixed by `E` to points
of height at most `n t` fixed by `E'`. -/
theorem HasDefinitionFieldOfSmallDegree.exists_mapsTo_of_isPolarizedQuotient {π n}
    (factors : τ.IsPolarizedQuotient W π n) (n_le : n ≤ σ s) :
    ∃ E', W.HasDefinitionFieldOfSmallDegree E' σ (s + 20) ∧
    (τ.pointsOfHeightLE E t).MapsTo (π.map (↑) *ᵥ ·) (W.pointsOfHeightLE E' (n * t)) := by
  -- What fixes the level-`32 n` structure of `τ` fixes the level-`32` structure of `W`, as
  -- `n = π π†`.
  have := NeZero.of_pos factors.pos
  let E' := E ⊓ τ.levelStabilizer (n * 32)
  have le : τ.levelStabilizer (n * 32) ≤ W.levelStabilizer 32 :=
    factors.levelStabilizer_le (by norm_num)
  have index : E'.index ∈ Set.Icc 1 (σ s * σ (s + 10 + 8)) :=
    Subgroup.index_inf_mem_Icc hτ.index_mem ((hτ.add 10).index_levelStabilizer_mem (by small))
  have hW : W.HasDefinitionFieldOfSmallDegree E' σ (s + 20) :=
    { le := inf_le_of_right_le le
      dimAbsorbs := hτ.dimAbsorbs
      card_le_dim := factors.card_le.trans (hτ.add 20).card_le_dim
      index_mem := Set.Icc_subset_Icc_right (by small) index }
  exact ⟨E', hW, fun y ⟨fixed, low⟩ =>
    ⟨fixedBy_anti inf_le_left (mulVec_mem_fixedBy fixed hτ.le factors.hom),
      low.mulVec factors.hom factors.isProjection hτ.hasAlgebraicModuli⟩⟩

variable (nonneg : 0 ≤ t)
include nonneg

/-- **A bound for the ramification that does not involve the height of `τ`.** Let `E ≤ Aut ℂ` fix
`τ` with its level-`32` structure and have index at most `σ s`; the terms `σ (s + i)` act as
polynomials in this index. Call a `p`-adic place of `ℂ` ramified if its inertia group does not fix
`τ` with all its level-`6 ^ j` structures, and let the conductor of `τ` be one plus the mass,
about `∑ log p`, of these places (`ConductorLE`). Let `G ≤ Aut ℂ` have conductor at most `x`.
Let the points of height at most `t` fixed by `E ⊓ G` lie in no proper algebraic subgroup of small
degree (`dense`: no nonzero projection with denominator at most `σ (s + 75)` kills them). Then the
conductor of `τ` is at most `C (x + t)`, for `C = σ (s + 90)`; so Szpiro's inequality bounds
the height plus one by a multiple of `x + t`. -/
theorem HasDefinitionFieldOfSmallDegree.conductorLE_of_dense (few : G.ConductorLE x)
    (dense : τ.IsDenseUpToLevel (τ.pointsOfHeightLE (E ⊓ G) t) (σ (s + 75))) :
    τ.towerStabilizer.ConductorLE (σ (s + 90) * (x + t)) := by
  -- Let `V` be the height of `τ` plus one and `u = x + t`. Apply `Inertia` with the bound
  -- `H = V + σ (s + 75) u`, at the index `s + 30`: then the fraction `y = H / σ (s + 32)` that it
  -- adds to the conductor is small against the constant `σ (s + 30)` of Szpiro's inequality.
  set V := absLogHeight (τ.thetaNull 4) + 1
  set u := x + t with hu
  let H := V + σ (s + 75) * u
  have V_nonneg : 0 ≤ V := by positivity [absLogHeight_nonneg (τ.thetaNull 4)]
  have one_le : 1 ≤ x := few.one_le
  have u_le : u ≤ H / σ (s + 75) :=
    (le_div_iff₀' (σ.cast_pos _)).2 (le_add_of_nonneg_left V_nonneg)
  -- `Inertia` asks that `H` bound `V` and `σ (s + 75)`, and that the points of height at most
  -- `H / σ (s + 75)` be dense; this height exceeds `t`.
  have V_le : V ≤ H := le_add_of_nonneg_right (by positivity)
  have top : σ (s + 75) ≤ H := (one_le_div (σ.cast_pos _)).1 (by linarith)
  replace dense : τ.IsDenseUpToLevel (τ.pointsOfHeightLE (E ⊓ G) (H / σ (s + 75))) (σ (s + 75)) :=
    dense.mono (fun _ ⟨fixed, low⟩ => ⟨fixed, low.trans_le (by linarith)⟩) le_rfl
  set y := H / σ (s + 32)
  have inertia : τ.towerStabilizer.ConductorLE (x + y) :=
    (hτ.add 30).conductorLE_towerStabilizer V_le dense top few
  -- Szpiro's inequality bounds `V / σ (s + 30)` by `x + y`. So `2 y ≤ x + y + σ (s + 75) u`,
  -- which bounds `y`.
  have szpiro : V / σ (s + 30) ≤ x + y :=
    (div_le_iff₀' (σ.cast_pos _)).2 (hτ.szpiro_inequality inertia)
  have share := calc 2 * y
    _ ≤ H / σ (s + 30) := σ.mul_div_le (by positivity) (by small) (by omega)
    _ ≤ V / σ (s + 30) + σ (s + 75) * u := by
      grw [add_div, div_le_self (a := _ * u) (by positivity) (σ.one_le_cast _)]
  refine inertia.trans_le ?_
  calc x + y ≤ (2 + σ (s + 75)) * u := by linarith [share, szpiro]
    _ ≤ σ (s + 90) * u := mul_le_mul_of_nonneg_right (by small) (by positivity)

variable (reduced : τ.IsReduced)
include reduced

/-- **Dense small points bound the ramification, and have a height gap.** Let the period matrix of
`τ ≠ 0` be reduced (`IsReduced`), so that its height bounds its complex structure. Let no nonzero
projection with denominator at most `σ (s + 200)` kill the points of height at most `t` fixed by
`E`. Then the conductor, one plus the mass (about `∑ log p`) of the places whose inertia group is
not in `τ.towerStabilizer`, is at most `C t`, for `C = σ (s + 210)`, a polynomial in the index of
`E`. As conductors are at least one, this includes `t ≥ 1 / C`. -/
theorem HasDefinitionFieldOfSmallDegree.conductorLE_of_dense_of_nonempty [Nonempty ι]
    (dense : τ.IsDenseUpToLevel (τ.pointsOfHeightLE E t) (σ (s + 200))) :
    τ.towerStabilizer.ConductorLE (σ (s + 210) * t) := by
  -- The last bound for `G = ⊤` is a multiple of `1 + t`. So it suffices that `t` is not tiny.
  have all : Subgroup.ConductorLE ⊤ 1 :=
    (OutsideFewPlaces.of_forall fun _ => le_top).trans_le (by simp)
  have few : τ.towerStabilizer.ConductorLE (σ (s + 90) * (1 + t)) :=
    hτ.conductorLE_of_dense nonneg all (by simpa using dense.mono subset_rfl (by small))
  suffices gap : 1 ≤ σ (s + 200) * t by
    refine few.trans_le ?_
    calc σ (s + 90) * (1 + t) ≤ σ (s + 90) * (σ (s + 200) * t + t) := by gcongr
      _ = σ (s + 90) * (σ (s + 200) + 1) * t := by ring
      _ ≤ σ (s + 210) * t := mul_le_mul_of_nonneg_right (by small) nonneg
  -- Otherwise, by Szpiro's inequality, the height of `τ` is small. So its complex structure has
  -- small entries, and then a small integer kills the points. This contradicts their density.
  by_contra! tiny
  have t_le : t ≤ 1 := (le_mul_of_one_le_left nonneg (σ.one_le_cast _)).trans tiny.le
  have height_le := calc absLogHeight (τ.thetaNull 4)
    _ ≤ σ (s + 30) * (σ (s + 90) * (1 + t)) := by linarith [hτ.szpiro_inequality few]
    _ ≤ σ (s + 30) * (σ (s + 90) * (1 + 1)) := by grw [t_le]
    _ ≤ σ (s + 140) := by small
  have entry_le : ∀ i j, |τ.complexStructure i j| ≤ σ (s + 160) :=
    reduced.abs_complexStructure_le_of_height_le (hτ.add 140).card_le_dim
      (Subgroup.index_mem_Icc_of_le hτ.le (hτ.add 140).index_mem) height_le
  obtain ⟨n, ⟨pos, n_le⟩, kills⟩ : ∃ n ∈ Set.Icc 1 (σ (s + 200)),
      ∀ y ∈ τ.pointsOfHeightLE E t, n • y ∈ intVectors _ :=
    (hτ.add 160).exists_nsmul_mem (by small) entry_le tiny.le
  -- Multiplication by `n` is a projection with denominator `n` that kills the points.
  have projection : τ.IsProjection (n • 1) n := by simpa using τ.isProjection_one.nsmul pos
  have zero : n • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) = 0 :=
    dense projection n_le fun y hy => mem_torusKer_nsmul.2 (by simpa using kills y hy)
  exact smul_ne_zero (Nat.ne_zero_of_lt pos) one_ne_zero zero

variable {r : ℕ} (hr : s + 300 * (Fintype.card ι + 1) ≤ r)
include hr

/-- **Small points come from a torus with little ramification.** Let `τ`, of dimension `g`, have a
reduced period matrix and be fixed, with its level-`32` structure, by `E ≤ Aut ℂ`, of index
at most `σ s`. Let `r ≥ s + 300 (g + 1)`;
each step of the induction on `g` raises the index by less than `300`. There
is a torus `W` that is zero or has conductor, one plus the mass (about `∑ log p`) of the ramified
places, at most `σ r * t`. There are also a homomorphism `π : τ → W`, with adjoint `π† : W → τ`, and
`1 ≤ n ≤ σ r` such that `n y = π† π y` modulo periods, for all points `y` of height at most `t`
fixed by `E`. So the image of `π†` contains the multiples `n y`. -/
theorem HasDefinitionFieldOfSmallDegree.exists_isComplexTorusHom_nsmul_mem_image :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (W : SiegelSpace κ),
      (Nonempty κ → W.towerStabilizer.ConductorLE (σ r * t)) ∧
      ∃ π, IsComplexTorusHom τ.complexStructure W.complexStructure π ∧ ∃ n ∈ Set.Icc 1 (σ r),
        τ.pointsOfHeightLE E t ⊆ (n • 1 - π† * π).torusKer := by
  -- Induct on the dimension `g`: while the points are not dense, pass to a smaller factor.
  induction hg :
      Fintype.card ι using Nat.strong_induction_on generalizing ι E s t r with | _ g ih => ?_
  by_cases dense : τ.IsDenseUpToLevel (τ.pointsOfHeightLE E t) (σ (s + 200))
  · -- The torus itself serves.
    use ι, ‹_›, ‹_›, τ
    refine ⟨fun _ => ?_, 1, isComplexTorusHom_one _, 1, ⟨le_rfl, σ.one_le r⟩,
      fun y _ => ⟨0, by simp [symplecticAdjoint_one]⟩⟩
    exact (hτ.conductorLE_of_dense_of_nonempty nonneg reduced dense).trans_le
      (by grw [σ.mono (show s + 210 ≤ r by lia)])
  -- A projection `p ≠ 0` kills the points. Its complement passes through a smaller factor `π`.
  obtain ⟨p, n, hp, n_le, kills, ne⟩ : ∃ p n, τ.IsProjection p n ∧ n ≤ σ (s + 200) ∧
      τ.pointsOfHeightLE E t ⊆ p.torusKer ∧ p ≠ 0 := by
    simpa only [IsDenseUpToLevel, not_forall, exists_prop] using dense
  obtain ⟨c, V, π, V_reduced, factors, compl : π† * π = n • 1 - p⟩ :=
    hp.compl.exists_isPolarizedQuotient
  have lt : c < g := by simpa [hg] using factors.card_lt (by simpa [compl])
  obtain ⟨E', hV, maps⟩ : ∃ E', V.HasDefinitionFieldOfSmallDegree E' σ (s + 220) ∧
      (τ.pointsOfHeightLE E t).MapsTo (π.map (↑) *ᵥ ·) (V.pointsOfHeightLE E' (n * t)) :=
    (hτ.add 200).exists_mapsTo_of_isPolarizedQuotient factors n_le
  -- By induction the images come from some `W`, with a map `χ : V → W`. The smaller dimension
  -- leaves room for the index `l = r - 1`, and the last step of the index absorbs the factor `n`.
  obtain ⟨l, rfl⟩ : ∃ l, r = l + 1 := ⟨r - 1, by lia⟩
  have room : s + 220 + 300 * (Fintype.card (Fin c) + 1) ≤ l := by grind [Fintype.card_fin]
  obtain ⟨κ, _, _, W, few, χ, hχ, m, ⟨pos, m_le⟩, comes⟩ :=
    ih c lt hV (t := n * t) (by positivity) V_reduced room (Fintype.card_fin c)
  replace n_le : n ≤ σ l := σ.le_size_of_level_le n_le (by lia)
  have le : σ l * (n * t) ≤ σ (l + 1) * t := by
    grw [n_le, σ.mul_mul_le (r := l + 1) nonneg (by simp)]
  have level : m * n ∈ Set.Icc 1 (σ (l + 1)) := ⟨mul_pos pos hp.pos, σ.mul_le m_le n_le⟩
  -- The torus `W` serves for `τ`, with the map `χ π` and the multiple `m n`.
  refine ⟨κ, inferInstance, inferInstance, W, fun ne => (few ne).trans_le (by grw [le]),
    χ * π, hχ.mul factors.hom, m * n, level, fun y hy => ?_⟩
  -- The map `a = m - χ† χ` kills `π y`, and `p = n - π† π` kills `y`.
  set a := m • 1 - χ† * χ with ha
  have first : y ∈ (π† * (a * π)).torusKer :=
    torusKer_le_torusKer_mul _ _ (mem_torusKer_mul.2 (comes (maps hy)))
  have second : y ∈ (m • p).torusKer := mem_torusKer_nsmul.2 (nsmul_mem (kills hy) m)
  have split : (m * n) • 1 - (χ * π)† * (χ * π) = π† * (a * π) + m • p := by
    simp only [ha, symplecticAdjoint_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_assoc, compl]
    module
  rw [split]
  simpa [Matrix.map_add, add_mulVec] using (intVectors _).add_mem first second

/-- **Torsion bound and height gap.** Let `τ` be reduced, and `C = σ r` for an index
`r ≥ s + 300 (dim τ + 1)`. If `C t < 1`, one integer `1 ≤ n ≤ C` kills, modulo periods, all points
of height at most `t` fixed by `E`. -/
theorem HasDefinitionFieldOfSmallDegree.exists_nsmul_mem_of_lt_one (tiny : σ r * t < 1) :
    ∃ n ∈ Set.Icc 1 (σ r), ∀ y ∈ τ.pointsOfHeightLE E t, n • y ∈ intVectors _ := by
  -- The multiples `n y` come from a torus `W`, which is zero since a conductor is at least one.
  obtain ⟨κ, _, _, W, few, π, -, n, hn,
      comes : ∀ ⦃y⦄, y ∈ τ.pointsOfHeightLE E t → y ∈ torusKer (n • 1 - π† * π)⟩ :=
    hτ.exists_isComplexTorusHom_nsmul_mem_image nonneg reduced hr
  have zero : IsEmpty κ := not_nonempty_iff.1 fun ne => (few ne).one_le.not_gt tiny
  obtain rfl : π = 0 := Subsingleton.elim ..
  rw [Matrix.mul_zero, sub_zero] at comes
  exact ⟨n, hn, fun y hy => by simpa using mem_torusKer_nsmul.1 (comes hy)⟩

/-- **The Lang–Silverman inequality for the torus.** Let `τ ≠ 0` be reduced (`IsReduced`), let
`E ≤ Aut ℂ`, of index at most `σ s`, fix it with its level-`32` structure (`hτ`), and let `t ≥ 0`.
Let `h` be the height of its theta nulls of level four. If the points of height at most `t` fixed by
`E` generate `τ` (`full`: no nonzero endomorphism kills their module over `End τ`), then
`h + 1 ≤ C t`. Here `C = σ (r + 5)` for any
`r ≥ s + 300 (dim τ + 1)` (`hr`); it stands for a polynomial in the degree of the fixed field of
`E`. -/
theorem HasDefinitionFieldOfSmallDegree.absLogHeight_thetaNull_le_of_isGeneratedBy [Nonempty ι]
    (full : τ.IsGeneratedBy (τ.pointsOfHeightLE E t)) :
    absLogHeight (τ.thetaNull 4) + 1 ≤ σ (r + 5) * t := by
  -- The `n`-th multiples of the points come from a torus `W` through a map `π†`. If all `q b π†`
  -- vanish, then `n q` kills the module of the points, so `q = 0`.
  obtain ⟨κ, _, _, W, few, π, hπ, n, ⟨pos, -⟩,
      comes : ∀ ⦃y⦄, y ∈ τ.pointsOfHeightLE E t → y ∈ torusKer (n • 1 - π† * π)⟩ :=
    hτ.exists_isComplexTorusHom_nsmul_mem_image nonneg reduced hr
  have eq_zero {q} (hq : q ∈ τ.endomorphismRing)
      (kills : ∀ b ∈ τ.endomorphismRing, q * (b * π†) = 0) : q = 0 := by
    refine (smul_eq_zero_iff_right (Nat.ne_zero_of_lt pos)).1
      (full _ (nsmul_mem hq n) fun b hb => ?_)
    have factor : n • q * b = q * b * (n • 1 - π† * π) := by
      rw [mul_sub, ← Matrix.mul_assoc, q.mul_assoc b π†, kills b hb]
      simp [-nsmul_eq_mul, -nsmul_one]
    rw [factor]
    exact fun y hy => torusKer_le_torusKer_mul _ _ (comes hy)
  -- Hence `W ≠ 0`, so it has few ramified places, and the torsion points that come from `W` are
  -- dense.
  have nonempty : Nonempty κ := not_isEmpty_iff.1 fun _ =>
    one_ne_zero (eq_zero (one_mem _) fun _ _ => Subsingleton.elim ..)
  have dense : τ.IsDenseUpToLevel (τ.pointsOfHeightLE (E ⊓ W.towerStabilizer) 0) (σ (s + 75)) := by
    intro q _ hq _ kills
    refine eq_zero hq.hom fun b hb => ?_
    exact mul_eq_zero_of_pointsOfHeightLE_subset (.mul hb hπ.symplecticAdjoint) inf_le_right kills
  -- So `τ` has few ramified places too, and Szpiro's inequality applies.
  have ramified : τ.towerStabilizer.ConductorLE (σ (s + 90) * (σ r * t)) := by
    simpa using hτ.conductorLE_of_dense le_rfl (few nonempty) dense
  calc _ ≤ σ (s + 30) * σ (s + 90) * σ r * t := by
        simpa only [mul_assoc] using hτ.szpiro_inequality ramified
    _ ≤ σ (r + 5) * t := mul_le_mul_of_nonneg_right (by small) nonneg

end SiegelSpace
