import Lib.Abelian.Period.Endomorphisms
import New.Shimura.CMTorsion.AntilinearSubtorus
import Lib.Theta.Marking.Existence
import New.Shimura.SiegelVariety.Bounds

/-!
# Endomorphisms congruent to antilinear maps

This is the key step for torsion points over CM fields (plan and glossary: `CMTorsion.Main`), which
`CMTorsion.Gluing` turns into endomorphisms `φ` congruent modulo `n` to an *antilinear* map, an
integer matrix that anticommutes with the complex structure `J`. Let `X = ℝ^{2g} / ℤ^{2g}` be a
principally polarised torus over a number field of degree `d`. Some `m ≥ 1`, at most polynomial
in `d` for fixed `g` and whatever `n` and `φ` are, has `m φ ≡ 0` modulo `n`
(`Siegel.exists_nsmul_eq_nsmul_of_isAntilinearMod`).

**Idea.** Induct on `g`; *small* means polynomial in `d`. We show that each such `X` has an
averaging ring `C` (see `AntilinearSubtorus`) with a small trace denominator. By the dichotomy
(for Siegel space see `SiegelVariety.Bounds`), `X` has small height or a Galois degeneration. At
small height `End X` has a small trace denominator `N` (essentially its discriminant) by the
estimate of Masser and Wüstholz; let `C = End X` and `u = 1`.

In a *Galois degeneration*, `X` and a second torus `X'` move in an algebraic family of pairs, which
degenerates at the puncture of a disc: the two tori become equal there, or `X` has no limit, as at a
cusp (then put `X' = X`). Let `ρ`, `ρ'` be their monodromies on `ℤ^{2g}`, and `λ` the turn about the
puncture. The *monodromy quotients* `ρ'(γ) ρ(λ) ^ k ρ(γ)⁻¹`, not the monodromies themselves, lie in
the span of the Galois action on the torsion of `X`, so commute with `End X`; the algebra `A` that
they generate has small generators. By the theorem of the fixed part `A` is kept by `[·, J]` and
contains `u = J - J'` for a complex structure `J' ≠ J`: that of `X'` if the tori meet, else
`ρ(λ) J ρ(λ)⁻¹`. So `A` holds `J u = (u² - [u, J]) / 2` too. The commutant `C ⊇ End X` of `A` has a
small trace denominator.

In both cases an antilinear `z ∈ C` commutes with `u` and `J u`, so `u z = 0`. Hence a small
multiple of `φ` factors modulo `n` through a proper subtorus
(`IsAveragingRing.exists_isProjection`).

**The case `g = 1`.** Move `X` to a cusp of a modular curve: the quotients are the conjugates of the
powers of a unipotent matrix. Any such `A` is all of `M₂(ℝ)`, so `C = End X = ℤ`, the subtorus is
zero, and indeed `n ∣ 2 φ`, as antilinear maps have trace zero. So a CM curve has no Galois
degeneration: its height, and with it the discriminant of `End X`, is polynomial in `d`.
-/

open Matrix Module SiegelSpace ProfiniteInt

/-- What is at most `g` is below every bound for the iterated Ackermann value at `g`. -/
theorem le_of_ack_ack_le {m c g b : ℕ} (le : c ≤ g) (ack_le : ack m (ack m g) ≤ b) : c ≤ b := by
  grw [le, ← ack_le, ← lt_ack_right, ← lt_ack_right]

namespace Siegel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {σ : GrowthScale} {s M : ℕ}
  [NeZero M] {large : largeThetaLevel (Fintype.card ι) ∣ M}

/-! ### The commutant of a Galois degeneration

The theta nulls of a level `M` that is a multiple of `largeThetaLevel g` (`large`) embed the
quotient of Siegel space by their stabiliser, a congruence subgroup of `Sp_{2g}(ℤ)`.
`periodVariation large` is the first homology `ℤ^{2g}` of the universal abelian variety over it. Its
field `φ`, not to be confused with an endomorphism `φ`, sends an element of the stabiliser to its
matrix. -/

/-- **Matrices that interpolate Galois conjugation commute with endomorphisms.** Let an automorphism
of `ℂ` fix the polarised torus of `τ` and act on its torsion points by a matrix `v ≡ 1` modulo
`2 M` over `ℤ̂`. Take the integral linear forms `ψ` such that, for all `r`, `r ∣ ψ γ` for each `γ`
in the stabiliser of the theta nulls that is congruent modulo `r` to such a `v`. The Galois span
(`LevelLattice.galoisSpan`) consists of the integer matrices that all these `ψ` kill. Each of its
members commutes with every endomorphism of `τ`. -/
theorem commute_of_mem_galoisSpan {φ}
    (hφ : IsComplexTorusHom τ.complexStructure τ.complexStructure φ) {z}
    (mem : z ∈ (periodVariation large).galoisSpan τ) : Commute z φ := by
  -- The entries of `z φ - φ z` are linear forms in `z`. So it is enough to show `γ φ ≡ φ γ` modulo
  -- `r` when an automorphism `g` carries `τ` to `γ⁻¹ τ` with the level structures modulo `r`.
  let L := periodVariation large
  suffices ∀ (r : ℕ) [NeZero r] ⦃g γ⦄, L.IsConjugateMod r g τ (γ⁻¹ • τ) →
      (L.φ γ * φ).map ((↑) : ℤ → ZMod r) = (φ * L.φ γ).map (↑) from
    L.eq_of_mem_galoisSpan mem (F := .mulRight ℤ φ) (G := .mulLeft ℤ φ) this
  -- On the torsion `g` acts by a matrix `u ≡ 1` (`IsMarking`) from `τ` to `γ⁻¹ τ`, so by `v = γ u`
  -- from `τ` to `τ`.
  rintro r _ g γ ⟨u, marking : IsMarking g τ (γ⁻¹ • τ) u,
    base : u.map (reduce (2 * M)) = 1, level : u.map (reduce r) = 1⟩
  let v := (L.φ γ).map (↑) * u
  have v_marking : IsMarking g τ (γ • γ⁻¹ • τ) v := marking.trans (isMarking_one_smul _ γ.1)
  rw [smul_inv_smul] at v_marking
  -- Like `γ` and `u` the matrix `v` has level `2 M`, so it commutes with `φ` by rigidity.
  have γ_level : ((L.φ γ).map (↑)).map (reduce (2 * M)) = 1 := map_reduce_thetaNullStabilizer γ.2
  have v_level : v.map (reduce (2 * M)) = 1 := by rw [Matrix.map_mul, γ_level, base, mul_one]
  have commute : v * φ.map (↑) = φ.map (↑) * v :=
    v_marking.commute_of_reduce_eq_one (three_le_two_mul_of_largeThetaLevel_dvd large) v_level hφ
  -- Reduce modulo `r`, where `v ≡ γ`.
  have v_mod : v.map (reduce r) = (L.φ γ).map (↑) := by simp [v, level, Function.comp_def]
  have reduced : (v * φ.map Int.cast).map (reduce r) = (φ.map Int.cast * v).map (reduce r) := by
    rw [commute]
  simpa [map_mul_intCast, v_mod, Function.comp_def] using reduced

/-- Let `J² = -1`, and let the bracket `[·, J]` keep a set `A` of matrices. Then `z ↦ J z J` keeps
the commutant of `A`: the bracket keeps it, and `J z J = -z - [[z, J], J] / 2`. -/
theorem mul_mul_mem_centralizer {J z : Matrix ι ι ℝ} (sq : J * J = -1) {A : Set (Matrix ι ι ℝ)}
    (lie_mem : ∀ u ∈ A, u * J - J * u ∈ A) (hz : z ∈ Subalgebra.centralizer ℝ A) :
    J * z * J ∈ Subalgebra.centralizer ℝ A := by
  have derivation {w} (hw : w ∈ Subalgebra.centralizer ℝ A) :
      w * J - J * w ∈ Subalgebra.centralizer ℝ A := fun u hu ↦ by
    linear_combination (norm := noncomm_ring) hw u hu * J - J * hw u hu - hw _ (lie_mem u hu)
  have eq : J * z * J = -z - (2⁻¹ : ℝ) • ((z * J - J * z) * J - J * (z * J - J * z)) := by
    simp only [mul_sub, sub_mul, ← mul_assoc, mul_assoc z, sq, neg_one_mul, mul_neg_one]
    module
  rw [eq]
  exact sub_mem (neg_mem hz) (SMulMemClass.smul_mem _ (derivation (derivation hz)))

/-- **A torus with a Galois degeneration has an averaging ring.** Let `τ` have dimension `g` and a
Galois degeneration: an algebraic family of pairs of tori over a punctured disc, in which the
first torus starts at `τ`, and whose monodromy quotients (`Degeneration.monodromyQuotient`, see the
head of this file) lie in the span of the Galois action on torsion. Let the span of the quotients,
hence their algebra, have generators with entries at most `σ s` in some basis of the lattice
(`HasSmallMonodromy`). Here `σ` is a
`GrowthScale`, and each step from `σ s` to `σ (s + 1)` allows raising to the power
`σ.dim s ≥ (2 g)²`. Then `τ` has an averaging ring with trace denominator at most `σ (s + 10)`. The
proof takes the commutant of the quotients. -/
theorem exists_isAveragingRing_of_galoisDegeneration
    (card : Fintype.card ((ι ⊕ ι) × (ι ⊕ ι)) ≤ σ.dim s)
    (link : (periodVariation large).HasGaloisDegeneration τ (σ s)) :
    ∃ N ≤ σ (s + 10), ∃ C, τ.IsAveragingRing N C := by
  -- The matrices `T` of the degeneration generate a real algebra `A`. It holds `u = J - J'`, where
  -- `J'` belongs to a second point `τ'`, and `[·, J]` keeps it.
  obtain ⟨𝔡, start, generators, spans⟩ := link
  set J := τ.complexStructure
  let L := periodVariation large
  let T := Set.range (L.φ ∘ 𝔡.monodromyQuotient)
  let A := 𝔡.monodromyAlgebra (L.ρ ℝ)
  obtain ⟨⟨τ', τ'_ne, u_mem⟩, lie_mem⟩ :
      (∃ τ' ≠ τ, J - τ'.complexStructure ∈ A) ∧ ∀ v ∈ A, v * J - J * v ∈ A := by
    -- The Weil operator of the period lattice is `K = -J`.
    simpa [start, L, periodVariation, Ring.lie_def, neg_add_eq_sub]
      using! L.exists_K_sub_mem_and_lie_mem 𝔡
  -- So it holds `J u` too, as `u² = J u + u J`.
  set u := J - τ'.complexStructure
  have J_mul_mem : J * u ∈ A := by
    have eq : J * u = (2⁻¹ : ℝ) • (u * u - (u * J - J * u)) := by
      simp only [u, J, mul_sub, sub_mul, complexStructure_mul_self]
      module
    rw [eq]
    exact A.smul_mem (sub_mem (mul_mem u_mem u_mem) (lie_mem u u_mem)) _
  -- Let `C` be the ring of integer matrices that commute with `T`. It holds the endomorphisms, as
  -- `T` lies in the span of the Galois group. It is kept by `z ↦ z†`, and `z ↦ J z J` maps it to
  -- its real span.
  let C := Subring.centralizer T
  have mem_C (k : Type) [Field k] [CharZero k] {z} :
      z ∈ C ↔ ∀ v ∈ 𝔡.monodromyAlgebra (L.ρ k), Commute v (z.map (↑)) := by
    rw [mem_centralizer_iff_forall_mem_adjoin k, ← Set.range_comp]
    rfl
  have commute {z} (hz : z ∈ C) : ∀ v ∈ A, Commute v (z.map (↑)) := (mem_C ℝ).1 hz
  have mem (e) (he : IsComplexTorusHom J J e) : e ∈ C :=
    Set.forall_mem_range.2 fun i ↦ commute_of_mem_galoisSpan he (spans i)
  have adjoint_mem (z) (hz : z ∈ C) : z† ∈ C :=
    Set.forall_mem_range.2 fun i ↦ commute_symplecticAdjoint (hz _ ⟨i, rfl⟩)
  have stable (z) (hz : z ∈ C) : J * z.map (↑) * J ∈ spanOver ℤ ℝ C :=
    mem_spanOver_centralizer <| Set.forall_mem_range.2 fun i ↦ mul_mul_mem_centralizer
      τ.complexStructure_mul_self lie_mem (commute hz) _ (Algebra.subset_adjoin ⟨i, rfl⟩)
  -- So the trace form is nondegenerate on `C`, by the positivity of `z ↦ -J z† J`.
  have regular := eq_zero_of_forall_trace_mul_eq_zero adjoint_mem stable
  -- Small matrices `S` generate the same algebra as `T`. Hence `C` has a small denominator.
  obtain ⟨a, -, S, small, adjoin_eq⟩ := generators.exists_adjoin_eq
  have C_eq : Subring.centralizer S = C := Subring.ext fun z ↦ by
    rw [mem_centralizer_iff_forall_mem_adjoin ℚ, adjoin_eq, mem_C ℚ]
  obtain ⟨N, N_le, den⟩ := exists_hasTraceDenominator_centralizer card small (by rwa [C_eq])
  rw [C_eq] at den
  exact ⟨N, N_le, C, { den with
    le := mem
    stable
    exists_commute := ⟨u, sub_ne_zero.2 (complexStructure_injective.ne τ'_ne.symm),
      fun _ hw ↦ ⟨commute hw u u_mem, commute hw _ J_mul_mem⟩⟩ }⟩

/-- **A torus with few conjugates has an averaging ring with a small denominator.** Let `τ` have
dimension `g > 0`, bounded real part and imaginary part bounded below (`IsReduced`), and at most
`σ s` conjugates (`index`). Let the exponents `σ.dim t` of the scale `σ` be large against `g`
(`ack_le`), with `2 ^ σ.dim t ≤ σ.dim (t + 1)` (`hσ`). Then `τ` has an averaging ring with trace
denominator at most `σ (s + 123)`, which is polynomial in `σ s` in a scale such as
`GrowthScale.polySameDim`. The proof takes its endomorphism ring if its height is small, and else
the commutant of a Galois degeneration. -/
theorem exists_isAveragingRing [Nonempty ι] (reduced : τ.IsReduced) (hσ : σ.DimAbsorbs (2 ^ ·))
    (ack_le : ack 5 (ack 5 (Fintype.card ι + 80)) ≤ σ.dim s)
    (index : (τ.levelStabilizer 1).index ∈ Set.Icc 1 (σ s)) :
    ∃ N ≤ σ (s + 123), ∃ C, τ.IsAveragingRing N C := by
  -- Steps of the scale: `13` for the field of moduli, `40` for the dichotomy (small height or a
  -- Galois degeneration) and at most `70` for the denominator.
  -- The field of moduli `k` of the level `2 M²` is small.
  let M := largeThetaLevel (Fintype.card ι)
  have large : largeThetaLevel (Fintype.card ι) ∣ M := dvd_rfl
  have M_le : M ≤ σ.dim s := (largeThetaLevel_le_ack _).trans <|
    (ack_mono_right 5 ((lt_ack_right ..).le.trans' (by omega))).trans ack_le
  have card_le : Fintype.card ι ≤ σ.dim s := le_of_ack_ack_le (by omega) ack_le
  have few : (τ.levelStabilizer (2 * M ^ 2)).index ∈ Set.Icc 1 (σ (s + 13)) :=
    index_levelStabilizer_mem_Icc_size (r := 5) hσ card_le index (by small)
  let k := τ.fieldOfModuli (2 * M ^ 2)
  obtain ⟨_, degree_le⟩ : NumberField k ∧ Module.finrank ℚ k ≤ σ (s + 13) :=
    numberField_fixedPoints few
  obtain (height_le : NumberField.absLogHeight (τ.thetaNull M) ≤ σ (s + 53)) |
      (link : (periodVariation large).HasGaloisDegeneration τ (σ (s + 53))) :=
    sizeLE_periodVariation.height_le_or_hasGaloisDegeneration
      (σ.le_dim_of_level_le ack_le le_self_add) hasSzpiroBound hasRatiosIn_fieldOfModuli degree_le
      hσ
  · -- The nulls of level four are among those of level `M`, so they have small height too.
    have low : NumberField.absLogHeight (τ.thetaNull 4) ≤ σ (s + 53) :=
      (absLogHeight_thetaNull_four_le (k := k) hasRatiosIn_fieldOfModuli
        (four_dvd_of_largeThetaLevel_dvd large)).trans height_le
    -- So `End τ` has a small denominator, by the period bound. It commutes with `u = 1` and `J u`.
    obtain ⟨N, N_le, den⟩ := endomorphism_estimate reduced hσ (by small)
      (index_levelStabilizer_mem_Icc_size (r := 45) hσ card_le index (by small)) low
    exact ⟨N, N_le, _, { den with
      le := le_rfl
      stable := mul_mul_mem_spanOver_endomorphismRing
      exists_commute := ⟨1, one_ne_zero, fun _ hw ↦ ⟨.one_left _, by simpa using! hw⟩⟩ }⟩
  · obtain ⟨N, N_le, ring⟩ := exists_isAveragingRing_of_galoisDegeneration (by small) link
    exact ⟨N, N_le.trans (σ.mono (by omega)), ring⟩

/-- **Endomorphisms congruent to antilinear maps have bounded order modulo `n`.** Let `τ` have
dimension at most `g`, bounded real part and imaginary part bounded below (`IsReduced`). The
automorphisms of `ℂ` that fix its polarised torus form the group `τ.levelStabilizer 1`, whose index
is the number of conjugates of the torus. Let it be finite, and let the endomorphism `φ` be
congruent modulo `n` to an integer matrix that anticommutes with the complex structure. Then `m φ`
is divisible by `n` for some `m ≥ 1` that is at most polynomial in the index for fixed `g`, whatever
`n` and `φ` are.

The bound is a term of a scale (`GrowthScale`): index at most `σ s` gives `m ≤ σ (s + 140 g)`.
One step allows raising `σ t` to the power `σ.dim t`. These exponents have to exceed what depends on
`g` alone. With `ack` Ackermann's function, `ack 5 (ack 5 (g + 80)) ≤ σ.dim s` (`ack_le`) is a crude
bound for the theta level and the constants of the Siegel variety, and the dichotomy asks that
`x ≤ σ.dim t` imply `2 ^ x ≤ σ.dim (t + 1)` (`hσ`). The sizes may still be powers of the index
`d`, such as `σ t = (d + σ.dim 0) ^ (σ.dim t ^ t)` (`GrowthScale.polySameDim`). The steps are
counted in the proof. -/
theorem exists_nsmul_eq_nsmul_of_isAntilinearMod {g : ℕ} (dim_le : Fintype.card ι ≤ g)
    (reduced : τ.IsReduced) (hσ : σ.DimAbsorbs (2 ^ ·)) (ack_le : ack 5 (ack 5 (g + 80)) ≤ σ.dim s)
    (index : (τ.levelStabilizer 1).index ∈ Set.Icc 1 (σ s)) {n φ}
    (hφ : IsAntilinearMod τ.complexStructure n φ) :
    ∃ m ∈ Set.Icc 1 (σ (s + 140 * g)), ∃ y, m • φ = n • y := by
  induction g using Nat.strong_induction_on generalizing ι s φ with | _ g ih => ?_
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact ⟨1, ⟨le_rfl, σ.one_le _⟩, 0, Subsingleton.elim ..⟩
  -- Steps of the scale for a passage to a subtorus: `123` for the averaging ring, `10` for the
  -- torsion of order `4 N` and `5` for the factor `N²`, and `138 ≤ 140`.
  have ack_le' {c r} (le : c ≤ g + 80) : ack 5 (ack 5 c) ≤ σ.dim (s + r) :=
    σ.le_dim_of_level_le ((ack_mono_right 5 (ack_mono_right 5 le)).trans ack_le) le_self_add
  -- An averaging ring gives a projection `q` of small level `N` onto a proper subtorus with
  -- `N² φ ≡ q φ q` modulo `n`.
  obtain ⟨N, N_le : N ≤ σ (s + 123), C, ring⟩ :=
    exists_isAveragingRing reduced hσ (ack_le' (r := 0) (by omega)) index
  obtain ⟨q, q_ne, hq : τ.IsProjection q N, y, outer : N ^ 2 • φ = q * φ * q + n • y⟩ :=
    ring.exists_isProjection hφ
  have card_le : Fintype.card ι ≤ σ.dim s := le_of_ack_ack_le (by omega) ack_le
  -- The projection passes through a torus `W` of smaller dimension, `q = π† π`, on which the
  -- stabiliser of the level `4 N` acts. There some `m` kills `π φ π†` modulo `n`.
  obtain ⟨d, W, π, reduced', factors : τ.IsPolarizedQuotient W π N, rfl : π† * π = q⟩ :=
    hq.exists_isPolarizedQuotient
  have lt : d < g := by simpa using (factors.card_lt q_ne).trans_le dim_le
  have := NeZero.of_pos hq.pos
  have level_le : τ.levelStabilizer (N * 4) ≤ W.levelStabilizer 4 :=
    factors.levelStabilizer_le (by decide)
  replace index : (τ.levelStabilizer (N * 4)).index ∈ Set.Icc 1 (σ (s + 133)) :=
    index_levelStabilizer_mem_Icc_size (r := 125) hσ card_le index (by small)
  obtain ⟨m, ⟨m_pos, m_le : m ≤ σ (s + 133 + 140 * d)⟩, y',
      inner : m • (π * φ * π†) = n • y'⟩ :=
    ih d lt (Fintype.card_fin d).le reduced' (ack_le' (by omega))
    (Subgroup.index_mem_Icc_of_le (level_le.trans (levelStabilizer_anti (one_dvd 4))) index)
    (hφ.mul_mul factors.hom factors.hom.symplecticAdjoint)
  have le : m * N ^ 2 ≤ σ (s + 133 + 140 * d + 5) := by small
  -- Modulo `n` we have `N² φ ≡ π† (π φ π†) π`, and `m` kills the middle factor.
  refine ⟨m * N ^ 2, ⟨Nat.mul_pos m_pos (pow_pos hq.pos 2), le.trans (σ.mono (by omega))⟩,
    π† * y' * π + m • y, ?_⟩
  calc (m * N ^ 2) • φ = π† * m • (π * φ * π†) * π + m • n • y := by
        simp only [mul_smul, outer, smul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = _ := by rw [inner, Matrix.mul_smul, Matrix.smul_mul, smul_comm m, smul_add]

end Siegel


