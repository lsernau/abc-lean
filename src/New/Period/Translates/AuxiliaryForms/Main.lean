import Lib.Growth.Ackermann
import Lib.Hermitian.Thick.Net
import New.Period.AlgebraicPoint.SplittingExtension
import New.Period.Translates.AuxiliaryForms.AuxiliaryFamily
import New.Period.Translates.AuxiliaryForms.ExponentialHeight
import New.Period.Translates.AuxiliaryForms.Jets
import New.Shimura.SmallForms.SmallBase
import Lib.Automorphic.BailyBorel.EtaleLocus
import New.Shimura.CanonicalTower.LevelDetection

/-!
# Auxiliary forms for the determinant method

This is the main file of the folder `AuxiliaryForms`, a part of the period bound in step 16, *Large
orbits*. The bound compares two sets of Hecke translates by an interpolation determinant. The folder
builds the functions that fill it, in the role of the monomials in a transcendence proof. Let `𝒳` be
the hermitian symmetric domain of a Lie algebra that is quasi-split at every prime, embedded modulo
a congruence group by forms `θ_i`. Let `𝒳_F` be the domain of its Weil restriction from a totally
real field `F`: a power of `𝒳` with `𝒳` as its diagonal, like `ℍ ^ d` for Hilbert modular forms.

Main result (`exists_isAuxiliaryFamily`, used in `SliceIsogeny.DeterminantOnPowers`): for each `M`
with `Q ≤ M ≤ 2 ^ τ s` there are functions `Ψ_a` on `𝒳_F`, a group `Λ` of finite index in the
principal congruence subgroup of level `M`, and an order `m` with two main properties;
`Q = τ (s + 2 * 10 ^ 8)` bounds all losses. The products of two `Ψ_a` have many independent jets, in
proportion to the index of `Λ`. Their jets of order below `j = m Q ^ 4` at translates of points of
`𝒳`, by Hecke maps of denominator at most `2 ^ τ s`, lie in the span of values of forms on `𝒳` of
degree and logarithmic height `2 j Q` relative to `θ`. In the proof the `Ψ_a` are monomials in the
translates, by rational automorphisms `η` of one denominator `N`, of fixed forms of level `3`. They
are forms for `Λ`, the *Hecke core* (`heckeCore`): the `γ` of level `3` with all `η γ η⁻¹` of level
`3`. For `SL₂`, level one and the single map `x ↦ N x` this recipe gives `Γ₀(N)`.

The data are bounded by terms of two *growth scales* (`GrowthScale`), increasing sequences; in use
`τ (s + c)` is at most a fixed power of `τ s`. The term `σ s` bounds `θ` and its level
(`IsBoundedQuasiSplit`), `τ s` bounds the discriminant of `F`, and `τ.dim s` its degree
(`IsSmallNumberField`).

The reading order is: heights of translates (`SchwarzAllPlaces`, `Translate`,
`ChartRing`, `ExponentialHeight`, `Coordinates`); interpolation
(`BorderedInterpolation`, `Interpolation`, `Torus`); heights of jets (`Rotation`,
`ProductChart`, `DiagonalJets`, `Jets`); the number of independent jets (`HeckeCore`,
`AuxiliaryFamily`); this file.
-/

open Pointwise Size

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {E : D.WeilRestriction}
    {σ τ : GrowthScale} {s : ℕ}

namespace CongruenceTower.IsBoundedQuasiSplit

variable (hT : T.IsBoundedQuasiSplit σ τ s) (hF : E.F.IsSmallNumberField τ s)
include hT hF

/-- The bounds for `𝔤` pass to `𝔤 ⊗ F`; later files take its rank, structure constants and
discriminant from here. Let the tower satisfy the standing hypothesis `IsBoundedQuasiSplit`, and let
the field `F` have degree at most `τ.dim s` and discriminant at most `τ s`. Then the base point of
`𝔤 ⊗ F` is special, and it and the Lie lattice are bounded by `τ (s + 89)`
(`HasSmallSpecialBasePoint`). Of these steps `64` give the bound for `𝔤`, and `25` pay for the
Weil restriction. -/
theorem hasSmallSpecialBasePoint_datum : E.datum.HasSmallSpecialBasePoint τ (s + 89) :=
  E.hasSmallSpecialBasePoint hT.hasSmallSpecialBasePoint (hF.mono le_self_add) hT.dimAbsorbs_two_pow

/-- **The jet theorem at a fixed cost.** Let `σ s` bound the tower (`hT`) and `τ s` the field `F`
(`hF`). Let forms `Ψ i` on `𝒳_F`, of a weight divisible by that of
`θ`, have small values on the Hecke orbit of the base point (`HasSmallHeckeValues`, for the rate `m`
and the bound `τ (s + 10 ^ 8)`). Then their jets of order below `m` at `(y, …, y)` lie in the span
of values at `y` of vectors of forms on `𝒳` of degree and logarithmic height `m τ (s + 2 * 10 ^ 8)`
(`HasDominatedJets`). -/
theorem hasDominatedJets {w m : ℕ} (dvd : T.weight ∣ w) {ι : Type} [Fintype ι] {Ψ : ι → _}
    (orbit : E.datum.HasSmallHeckeValues w Ψ m (τ (s + 10 ^ 8))) (y : D.domain) :
    T.HasDominatedJets
      (fun x i ↦ (E.datum.vanishingIdeal (E.isMorphism_diagonal.onDomain x) i).jets ℂ Ψ)
      y m (m * τ (s + 2 * 10 ^ 8)) := by
  -- The jet theorem costs a number of steps that grows with `[F : ℚ]`. So apply it on a slower
  -- scale `ρ`: the powers of `τ t` with exponents from a scale `υ` that grows fast, but slower than
  -- `σ`. At the step `r` it exceeds the bounds of `τ` at `t`.
  obtain ⟨υ, fast : υ.Absorbs (ack 4), absorbed : σ.Absorbs υ⟩ :=
    (hT.absorbs.of_ack_le (m := 5) (by omega)).exists_absorbed_growthScale_of_ack_succ le_rfl
  obtain ⟨t, ht⟩ : ∃ t, s + 10 ^ 8 = t := exists_eq'
  let ρ := υ.polySameDim (τ t)
  let r := τ.dim t
  have dim_le : τ.dim t ≤ ρ.dim r := υ.le_dim_of_le_add_two le_self_add
  have size_le : τ t ≤ ρ r := υ.le_polySameDim ..
  have coordinates : T.HasDominatedCoordinates ρ r :=
    (hT.hasDominatedCoordinates ht.le).of_le (fast.dimAbsorbs.two_pow_of_ack.polySameDim _)
      dim_le size_le
  have base : E.datum.HasSmallSpecialBasePoint ρ r :=
    .of_le ((hT.hasSmallSpecialBasePoint_datum hF).mono (by omega)) dim_le size_le
  -- All the steps of `ρ` fit into few steps of `τ`.
  have degree : Module.finrank ℚ E.F ≤ τ.dim t := hF.finrank_le.trans (τ.dim_mono (by omega))
  let r' := r + 2000 * Module.finrank ℚ E.F + 820
  have steps : r' + 2 ≤ τ.dim (t + 20) := by
    unfold r' r
    small [hT.dimAbsorbs_two_pow]
  have exponent : υ (r' + 2) ≤ τ.dim (t + 21) := by
    rw [hT.dim_eq] at steps ⊢
    exact absorbed.dimAbsorbs _ _ steps
  have cost := calc ρ r'
    _ ≤ τ t ^ υ (r' + 2) := υ.polySameDim_le_pow_size (τ.two_le t) _
    _ ≤ τ (t + 22) := by small
    _ ≤ τ (s + 2 * 10 ^ 8) := τ.mono (by omega)
  exact coordinates.hasDominatedJets (degree.trans dim_le) base cost dvd
    (orbit.mono (ht ▸ size_le)) y

/-- **Auxiliary forms exist.** Let the tower be quasi-split and bounded by `σ s` (`hT`), and let
`τ s` bound the field `F` (`hF`). Put `Q = τ (s + 2 * 10 ^ 8)`, the loss in all estimates, and let
`Q ≤ M ≤ 2 ^ τ s`; so `Q` too is at most exponential in `τ s`. There are a group `Λ` of finite index
in the principal congruence subgroup of level `M`, an order `m > 0` and `r ≤ 2 ^ Q` functions `Ψ_a`
on `𝒳_F` with the three properties below, the main fields of `IsAuxiliaryFamily`. Its last two
arguments are `τ s` and `Q`. For a set `Ξ ⊆ 𝒳_F` let `C(Ξ, j)` be the space of linear conditions on
a combination of the `Ψ_a (x) Ψ_b (x')` to vanish to order `j` in each variable at all `(ξ, ξ)`,
`ξ ∈ Ξ` (`jetConditions`).

* `index_mul_le`: `[Γ(1) : Λ] m ^ (2 dim 𝒳_F) ≤ Q dim C(𝒳_F, m)`, where `Γ(1)` is the group of
  integral automorphisms.
* `jetConditions_le`: let `c < Q`, and let each form of weight `l` that vanishes to order
  `c (l + 1)` on `Λ Ξ'` vanish on `Ξ` (`ForcesVanishing`). Then `C(Ξ, j) ⊆ C(Ξ', j Q ^ 2)` for
  `j ≥ m`. With `Ξ = 𝒳_F` this carries the lower bound to a set `Ξ'` of test points.
* `hasDominatedJets`: let `j = m Q ^ 4`, and let `β` be a Hecke map of denominator at most
  `2 ^ τ s`. For `y ∈ 𝒳` the space `C({β y}, j)` lies in the span of the values at `y`
  of vectors of forms `f` on `𝒳` of degree `2 j Q`, integral over `ℤ[θ]` with
  `|f| ≤ 2 ^ (2 j Q) |θ| ^ (2 j Q)`, whose jets of order below `i` at `x` lie in
  `C({β x}, i + 2 j Q)`. So Liouville's inequality applies to the minors of the matrix of these
  vectors (`Determinant.Main`).

In the proof `Λ` is a Hecke core and not a principal congruence subgroup, because its forms are, up
to one factor, polynomials in translates of forms of level `3`, whose heights are known. The offset
in `Q` exceeds the `10 ^ 8` steps that the jet theorem needs. -/
theorem exists_isAuxiliaryFamily {M : ℕ} (hM : M ∈ Set.Icc (τ (s + 2 * 10 ^ 8)) (2 ^ τ s)) :
    ∃ Λ ≤ E.datum.congruenceSubgroup M, ∃ (m r : ℕ) (Ψ : Fin r → _),
      T.IsAuxiliaryFamily E Λ m Ψ (τ s) (τ (s + 2 * 10 ^ 8)) := by
  -- The family consists of monomials in Hecke translates of fixed forms, for a Hecke core `Λ`.
  -- Each offset in a term of a scale is the cost named in the theorem that is applied.
  -- Take forms `z_i` whose translates have heights exponential in a small number `τ u`.
  have base : E.datum.HasSmallSpecialBasePoint τ (s + 89) := hT.hasSmallSpecialBasePoint_datum hF
  have model := hT.isSmall_baseModel
  have k_le : T.weight ≤ τ (s + 89) := by small [model.weight_le.trans (hT.size_le_dim _)]
  obtain ⟨w, P, dvd : T.weight ∣ w, degree, values⟩ :=
    exists_hasSmallHeckeValues hT.dimAbsorbs_two_pow base model.pos k_le
  -- Levels, indices and orders are powers of `2 ^ τ u`, which exceeds `M` and the loss `Q`. They
  -- stay below `2 ^ τ (u + 400)`.
  set u := s + 89 + 6510 + 11000
  set Q := τ (s + 2 * 10 ^ 8)
  have le_Q {v} (le : v ≤ s + 2 * 10 ^ 8 := by omega) : τ v ≤ Q := τ.mono le
  have M_le : M ≤ 2 ^ τ u := hM.2.trans ((τ.exp 2).mono (by omega))
  have Q_le : Q ≤ 2 ^ τ u := hM.1.trans M_le
  -- For a Hecke core `Λ` of level `M` and some degree `j`, there are many conditions of an order
  -- `m` on the products of monomials `Ψ`.
  have disc : E.datum.DiscrLE τ u := base.discrLE.mono (by omega)
  have thick : E.datum.IsThick (τ u) _ := base.isThick.mono (mod_cast τ.mono (by omega))
  replace degree := degree.mono (τ.mono (by omega) : _ ≤ τ u)
  obtain ⟨N, hN, deep, m, m_le : m ≤ 2 ^ τ (u + 390), j, j_pos, le_m : j * 2 ^ τ u ≤ m, r',
      r'_le : r' ≤ 2 ^ τ (u + 400), Ψ, hΨ, many_conditions⟩ :=
    degree.exists_monomials_le_diagonalConditionCount
      (E.isQuasiSplitAtAllPrimes hT.isQuasiSplitAtAllPrimes) (E.isFaithful T.isFaithful) thick disc
      ⟨(τ.one_le _).trans hM.1, M_le⟩
  set Λ := E.datum.heckeCore N
  -- The monomials have small Hecke values at the rate `m Q ^ 4 ≥ j 2 ^ τ u`, the order that is
  -- wanted in the jet theorem. So have their translates.
  have two_le : 2 ≤ Q := τ.two_le _
  have orbit : E.datum.HasSmallHeckeValues (w * j) Ψ (m * Q ^ 4) (τ (u + 395)) :=
    ((values.heckeTranslates hN).mono (by small)).of_mem_pow j_pos
      ⟨le_m.trans (by bound), by small⟩ hΨ
  have translates {β} (hβ : β ∈ E.datum.autDenLE (2 ^ τ s)) :
      E.datum.HasSmallHeckeValues (w * j) (hβ.1.slashHom (w * j) ∘ Ψ) (m * Q ^ 4) (τ (u + 400)) :=
    (orbit.slashHom hβ).mono (by small [τ.mono (by omega : s ≤ u)])
  -- They are forms for `Λ`, of a degree `j ≤ m`, so conditions spread as zeros do.
  have j_le : j ≤ m := le_of_mul_le_of_one_le_left le_m Nat.one_le_two_pow
  have rate : 3 * (E.datum.dim + 2) * w ^ 2 ≤ τ (u + 20) := by
    small [degree.weight_le, E.datum.dim_le_rank.trans disc.dim_le]
  have : Λ.FiniteIndex := finiteIndex_heckeCore hN.1
  have forms (b) : Ψ b ∈ E.datum.formSpace Λ (w * j) := degree.mem_formSpace_heckeCore (hΨ b)
  have spread (i) (le_i : m ≤ i) (c) (c_lt : c < Q) ⦃Ξ Ξ'⦄ :
      E.datum.ForcesVanishing c (Zariski.orbit Λ Ξ') Ξ →
        E.datum.jetConditions Bool Ψ Ξ i ≤ E.datum.jetConditions Bool Ψ Ξ' (i * Q ^ 2) :=
    degree.jetConditions_le_of_forcesVanishing heckeCore_le ⟨j_pos, j_le.trans le_i⟩ c_lt
      (rate.trans le_Q) forms
  -- The conditions at `β (x, …, x)` are products of two jets at `(x, …, x)` of the translates.
  have jets (β) (hβ : β ∈ E.datum.autDenLE (2 ^ τ s)) (y) :
      T.HasDominatedJets (fun x ↦ E.datum.jetConditions Bool Ψ {β • E.diagonalPoint x}) y
        (m * Q ^ 4) (2 * (m * Q ^ 4 * Q)) := by
    simpa only [← hβ.1.jetConditions_singleton, Fintype.card_bool] using!
      HasDominatedJets.tensor fun _ : Bool ↦
        hT.hasDominatedJets hF (dvd.mul_right _) ((translates hβ).mono (τ.mono (by omega))) y
  exact ⟨Λ, deep, m, r', Ψ,
    { finiteIndex := this
      two_le
      pos := j_pos.trans_le j_le
      card_le := by grw [r'_le, le_Q]
      jetConditions_le := spread
      index_mul_le := by grw [many_conditions, le_Q (v := u + 300)]
      hasDominatedJets := jets }⟩

end CongruenceTower.IsBoundedQuasiSplit

end HermitianDatum

