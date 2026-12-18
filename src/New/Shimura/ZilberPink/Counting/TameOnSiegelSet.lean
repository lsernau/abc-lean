import Lib.Analysis.Normed.FiniteNet
import New.Shimura.SmallForms.Model.Size
import Lib.Automorphic.Degree.Embedding
import New.Shimura.ZilberPink.Counting.TameNearCusp

/-!
# Tameness of the uniformising map on a Siegel set

This file has the second main theorem of `Counting`: the substitute for the definability of the
uniformising map `θ`, a projective embedding of `Γ \ X`, `X ⊆ 𝔤_ℝ`, which `Incidence` assumes. Call
`θ` *tame* of degree `d` over `𝔉` (`IsTameOn`, with the picture for `j` in `TameMap`) if the pairs
`(y, c θ(y))`, `c ∈ ℂ`, over `𝔉` are a *tame limit* in those over `X`: any finite set of them is
covered by `d` Pfaffian-like sets of degree `d` that miss a given compact set of other pairs. A
count then loses only the factor `d`; it takes small spheres about the points as the compact set.
The *format* bounds the number of variables. The *Siegel set* of a basis of `𝔤`, with
constant `C`, consists of the points `y` whose Hodge form `⟨v, v'⟩ = -B(v, (1 + 2 (ad y)²) v')`, `B`
the Killing form, has `|⟨m, e⟩| ≤ C ⟨m, m⟩` for all integral `m` and basis vectors `e` (example
below).

Main result (`Model.isTameOn_siegelSet`): `θ` is tame over the Siegel set of any basis. The degree
is polynomial in the discriminant of `𝔤`, the constant `C`, the index of `Γ` and the order of growth
of `θ`; exponent and format depend only on the rank. `Model.SizeLE.isTameOn` is the form with a
single bound, for the standard basis, that `OptimalPoints` uses. In the given basis the datum is
small, and the model pulls back to it (`Model.comap`). Few *regions*, bounded sets moved towards
a cusp, cover the Siegel set, and over each vectors of forms are tame (`Cusp.isTameOn_region`).
The coordinates `θ` need not be forms, but only their lines matter: a scalar function `v`, nonzero
at the finitely many given points, makes `v θ` a vector of forms. The growth scale `σ` is
explained in `ControlledArea`.
-/

open Khovanskii Matrix Set

variable {n s : ℕ} {σ : GrowthScale}

namespace HermitianDatum

variable {D : HermitianDatum n} {Γ : Subgroup D.aut} {Q : GL (Fin n) ℤ} {y : Fin n → ℝ}

/-! ### Regions cover the Siegel set

For `𝔰𝔩₂` with the basis `E`, `H`, `F` and the point `x + i η` of the upper half plane,
`⟨E, E⟩ = 4 / η²` and `⟨E, H⟩ = 2 x ⟨E, E⟩`, so `m = E` gives `|2 x| ≤ C`. No cusp is preferred: for
`x = 0` the basis is orthogonal, and all `η > 0` satisfy the condition with `C = 1`. So the set is
like a union of the usual Siegel sets `|Re τ| ≤ C`, `Im τ ≥ 1 / C`, moved to the cusps of small
height. -/

/-- There are few small cusps: at most `(n + 1) (2 R + 1) ^ (n n)` have generators of norm at most
`R`, as the number `m ≤ n` of these and their place in a box of integral vectors fix the cusp. -/
theorem Cusp.encard_setOf_norm_le (R : ℕ) :
    {a : D.Cusp | ‖a.N‖ ≤ R}.encard ≤ ((n + 1) * ((2 * R + 1) ^ n) ^ n : ℕ) := by
  -- Send a cusp to the pair `(m, N)`, which lies in one of the boxes for `m ≤ n`.
  let boxes := (Finset.Iic n).sigma fun m ↦ Finset.Icc (-R : Fin m → Fin n → ℤ) R
  have box : MapsTo (fun a : D.Cusp ↦ ⟨a.m, a.N⟩) {a | ‖a.N‖ ≤ R} (SetLike.coe boxes) :=
    fun a ha ↦ by
      simpa [boxes, a.card_le, pi_norm_le_iff_of_nonneg, Int.norm_eq_abs, abs_le, Pi.le_def,
        forall_and, ← Int.cast_le (R := ℝ)] using ha
  calc _ ≤ (SetLike.coe boxes).encard :=
        encard_le_encard_of_injOn box fun _ _ _ _ ↦ by simp [Cusp.ext_iff]
    _ = (∑ m ≤ n, ((2 * R + 1) ^ n) ^ m : ℕ) := by
        simp [boxes, -Finset.coe_sigma, Pi.card_Icc,
          show (R + 1 + R : ℤ).toNat = 2 * R + 1 by omega]
    _ ≤ (∑ m ≤ n, ((2 * R + 1) ^ n) ^ n : ℕ) := by
        gcongr with m hm
        exact Finset.mem_Iic.1 hm
    _ = _ := by simp

/-- **Reduction theory.** Every point of the Siegel set of the standard basis is a bounded point of
the domain moved towards a cusp. That is, `y = exp (i ∑ τ_j ad N_j) · x` in the compact dual,
with all `τ_j ≥ 0`, where the
`N_j` are commuting nilpotent integral vectors (a `Cusp`); the set of these translates is called a
`region`. In the upper half plane, at the cusp `∞`, this says `y = x + i τ`. The bounds are terms of
the growth scale `σ`.
If `σ s` bounds the discriminant of the Lie algebra and the constant of the Siegel set, and
`σ.dim s` bounds `3 ^ n`, then `σ (s + 85)` bounds the `N_j` and `x`. The `85` steps are a crude
count of the losses in lattice reduction. -/
theorem exists_mem_region (disc : D.DiscrLE σ s) (hy : y ∈ D.siegelSet 1 (σ s)) :
    ∃ a : D.Cusp, ‖a.N‖ ≤ σ (s + 85) ∧ y ∈ a.region (D.domainNormLE (σ (s + 85))) := by
  -- Write `y` as a translate, towards a cusp `c`, of a point `c.x` with no very short integral
  -- vector. There the Hodge form agrees with the standard form up to a small factor.
  obtain ⟨c, short⟩ := exists_cuspPosition disc hy.1
  have standard : D.IsShortBasis 1 c.x (σ (s + 85)) :=
    (short 1 (siegelSet_mono (by small) hy)).mono (mod_cast σ.mono (by omega))
  -- So a bound on the Hodge norm at `c.x` bounds the coordinates.
  have norm_le (w) (hw : D.hodgeNormSq c.x w ≤ σ (s + 85)) : ‖w‖ ≤ σ (s + 85) := by
    simpa using standard.norm_act_inv_le hw (by positivity) (sq _).ge
  -- The square of the Hodge norm is at most the rank for the point, and `1` for the generators.
  have x_le : ‖c.x‖ ≤ σ (s + 85) :=
    norm_le _ ((hodgeNormSq_self_le_rank standard.mem).trans (by small [disc.dim_le]))
  have N_short (j) : D.hodgeNormSq c.x ((↑) ∘ c.N j) ≤ 1 := by
    simpa [Cusp.combination, Pi.norm_single] using c.hodgeNormSq_sum_le (Pi.single j 1)
  have N_le : ‖c.N‖ ≤ σ (s + 85) := by
    simpa [pi_norm_le_iff_of_nonneg, Int.norm_eq_abs] using
      fun j ↦ norm_le _ ((N_short j).trans (σ.one_le_cast _))
  exact ⟨c.toCusp, N_le, c.depth, c.depth_nonneg, c.x, ⟨standard.mem, x_le⟩, c.isTranslate⟩

section

variable (hσ : σ.DimAbsorbs (2 ^ ·))
include hσ

section

variable (size : D.SizeIn σ s) (base : ‖D.base‖ ≤ σ s)
include size base

/-- **Automorphic forms are tame towards a cusp.** Move the points of norm at most `σ s` towards a
cusp; they sweep out a `region`, like a vertical strip in the upper half plane. Let `ψ` be a vector
of forms for `Γ` of weight `(4 n² + 2) σ s`, a multiple of the weight of the charts at the cusps.
Then few Pfaffian-like sets cover the lines `ℂ ψ(y)` over the region (`IsTameOn`). Here the term
`σ s` of a fast growing sequence bounds the structure constants, the base point, the cusp and the
index of `Γ`; `σ.dim s` bounds the rank, and `2 ^ σ.dim r ≤ σ.dim (r + 1)` (`hσ`). The later term
`σ (s + 471)` bounds the number and degree of the sets, and `σ.dim (s + 470)` their number of
variables; the proof counts these steps. -/
theorem Cusp.isTameOn_region {a : D.Cusp} (small : ‖a.N‖ ≤ σ s) [Γ.FiniteIndex]
    (hΓ : Γ.index ≤ σ s) {κ : Type} [Fintype κ] {ψ : _ → κ → ℂ}
    (hψ : ∀ i, (ψ · i) ∈ D.automorphicForms Γ ((4 * n ^ 2 + 2) * σ s)) :
    IsTameOn (σ (s + 471)) (σ.dim (s + 470)) ψ (a.region (D.domainNormLE (σ s))) D.domain := by
  -- Cover the points by few small balls. The region over each ball has a cusp chart
  -- (`Cusp.exists_cuspChart`), which asks for the level `L = σ (s + 140) ^ 5` and the radius
  -- `1 / σ (s + 400)`. The group `Γ'` of this level still has small index; the dimension bound for
  -- its forms adds `80` steps, and the product with the index ten more.
  set L := σ (s + 140) ^ 5 with hL
  let Γ' := Γ ⊓ D.congruenceSubgroup L
  have pos : 0 < L := by bound [σ.one_le]
  have below : Γ'.index ≤ σ (s + 320) := index_inf_congruenceSubgroup_le (by small [size.rank_le])
    ⟨pos, by small⟩ (hΓ.trans (σ.mono le_self_add))
  have rank_le (j) :
      Module.rank ℂ (D.formSpace Γ' j) ≤ (σ (s + 410) * (j + 1) ^ D.dim : ℕ) := by
    grw [rank_formSpace_le Γ' (s := s + 320) ((size.discrLE hσ).mono (by omega)),
      below, show σ (s + 320 + 80) * σ (s + 320) ≤ σ (s + 410) by small]
  -- The ball `B p` is taken in the fixed chart, where the domain lies in the unit ball. The cusp
  -- chart has forms of weight `k` and `K = σ (s + 140) ^ 2`. These numbers have level `s + 410`.
  let B (p) := {x ∈ D.domain | ‖D.fixedChart.coord x - D.fixedChart.coord p‖ ≤ (σ (s + 400) : ℝ)⁻¹}
  let k := 4 * n ^ 2 + 2
  let K := σ (s + 140) * σ (s + 140)
  have sizes : k + K ≤ σ (s + 410) := by small [size.rank_le]
  have n_le : n ≤ σ.dim (s + 410) := size.rank_le.trans (σ.dim_mono le_self_add)
  -- The `ψ_i` are forms for `Γ'`, so `60` more steps make `ψ` tame over the region of a ball.
  have tame (p) (hp : p ∈ D.domainNormLE (σ s)) :
      IsTameOn (σ (s + 470)) (σ.dim (s + 470)) ψ (a.region (B p)) D.domain := by
    obtain ⟨A, covers⟩ : ∃ A : D.CuspChart Γ' a.m k K, a.region (B p) ⊆ A.coveredSet :=
      a.exists_cuspChart size base hp small inf_le_right
    have forms (i) : (ψ · i) ∈ D.automorphicForms Γ' (k * σ s) :=
      automorphicForms_anti inf_le_left (hψ i)
    have chart :
        IsTameOn (σ (s + 410 + 60)) (σ.dim (s + 410 + 60)) ψ A.coveredSet D.domain :=
      A.isTameOn_automorphicForms hσ (a.card_le.trans n_le) n_le sizes rank_le
        (σ.mono le_self_add) forms
    exact chart.mono le_rfl le_rfl covers subset_rfl
  -- The centres of the balls form a net `S`, and the cover by their regions costs the last step.
  obtain ⟨S, subset, card, near⟩ := exists_finset_net (σ.one_le (s + 400))
    fun x (hx : x ∈ D.domainNormLE (σ s)) ↦ norm_fixedChart_coord_le hx.1
  have few : S.card ≤ σ (s + 470) :=
    card.trans (by simpa using by small [D.dim_le_rank.trans size.rank_le])
  refine .of_cover (fun p hp ↦ tame p (subset hp)) (by simpa using few) ?_
  rintro y ⟨depth, nonneg, x, hx, translate⟩
  obtain ⟨p, mem, close⟩ := near x hx
  exact ⟨p, mem, depth, nonneg, x, ⟨hx.1, close⟩, translate⟩

/-! ### Models -/

/-- **The case of small structure constants and the standard basis**, to which
`Model.isTameOn_siegelSet` reduces. Let `θ` be the coordinates of a projective embedding of `Γ \ X`.
Let the term `σ s` of a fast growing sequence bound the structure constants, the base point, the
index of `Γ` and the exponent of polynomial growth of `θ`. Let `σ.dim s` bound the rank (`SizeIn`),
and let one step of `σ.dim` absorb `2 ^ ·` (`hσ`). Then few Pfaffian-like sets cover the lines
`ℂ θ(y)` over the Siegel set with constant `σ s` (`IsTameOn`): `σ (s + 562)` bounds
their number and degree, and `σ.dim (s + 560)` their number of variables. The offsets count the
steps of the proof and are far from sharp. -/
theorem Model.isTameOn_of_sizeIn (P : D.Model) (index : P.Γ.index ≤ σ s)
    (growth : ∀ l, (P.θ · l) ∈ D.growthLE (σ s)) :
    IsTameOn (σ (s + 562)) (σ.dim (s + 560)) P.θ (D.siegelSet 1 (σ s)) D.domain := by
  -- The functions `v` that multiply `θ` to forms of a large weight `k` are a vector space `T` with
  -- no common zero. Only lines matter, so it is enough that the vectors of forms `v • θ` are tame.
  let k := (4 * n ^ 2 + 2) * σ (s + 90)
  let T := ⨅ l, (D.automorphicForms P.Γ k).comap (.mulRight ℂ (P.θ · l))
  have mem_T (v) : v ∈ T ↔ ∀ l, v * (P.θ · l) ∈ D.automorphicForms P.Γ k := by simp [T]
  have large : σ (s + 90) ≤ k := Nat.le_mul_of_pos_left _ (by omega)
  have ne (x) (hx : x ∈ D.siegelSet 1 (σ s)) : ∃ v ∈ T, v x ≠ 0 := by
    obtain ⟨v, forms, one⟩ :=
      P.exists_mul_mem_boundedForms growth (large.trans' (by small [size.rank_le])) hx.1
    exact ⟨v, (mem_T v).2 fun l ↦ boundedForms_le_automorphicForms (forms l),
      one.trans_ne one_ne_zero⟩
  refine .of_smul T (fun v hv ↦ ?_) ne
  -- They are tame over the region `Ω a` of each small cusp `a`. The discriminant has level `s + 5`,
  -- so reduction theory gives cusps and points of level `s + 90`.
  let Ω (a : D.Cusp) := a.region (D.domainNormLE (σ (s + 90)))
  have tame (a : D.Cusp) (small : ‖a.N‖ ≤ σ (s + 90)) :
      IsTameOn (σ (s + 561)) (σ.dim (s + 560)) (v • P.θ) (Ω a) D.domain :=
    a.isTameOn_region hσ (size.mono le_self_add) (by small) small (index.trans (by small))
      ((mem_T v).1 hv)
  -- The small cusps are few, and their regions cover the Siegel set.
  have few : {a : D.Cusp | ‖a.N‖ ≤ σ (s + 90)}.encard ≤ σ (s + 561) :=
    (Cusp.encard_setOf_norm_le _).trans <| mod_cast by small [size.rank_le]
  exact .of_cover tame few fun y hy ↦
    exists_mem_region (size.discrLE hσ) (siegelSet_mono (by small) hy)

end

/-- **The uniformising map is tame on Siegel sets**, in place of definability in an o-minimal
structure. Let `θ` be the coordinates of a projective embedding of `Γ \ X`. Let `σ.dim s` bound
`3 ^ n`, and `σ s` the discriminant of the Killing form (`DiscrLE`), the index of `Γ` and the
exponent of polynomial growth of `θ`. Let one step of `σ.dim` absorb `2 ^ ·` (`hσ`). Then `θ` is
tame over the Siegel set of a basis `Q` with constant `σ s`, of degree `σ (s + 660)` and format
`σ.dim (s + 660)`. So the degree is polynomial in the data, and does not depend on `Q`. -/
theorem Model.isTameOn_siegelSet (P : D.Model) (disc : D.DiscrLE σ s)
    (index : P.Γ.index ≤ σ s) (growth : ∀ l, (P.θ · l) ∈ D.growthLE (σ s)) :
    IsTameOn (σ (s + 660)) (σ.dim (s + 660)) P.θ (D.siegelSet Q (σ s)) D.domain := by
  -- Over an empty Siegel set there are no pairs, so nothing to cover. Otherwise the datum
  -- `D'` that is `D` in the basis `Q` is small. There the Siegel set is the standard one, and the
  -- pulled-back model is tame over it.
  obtain empty | ⟨y, hy⟩ := (D.siegelSet Q (σ s)).eq_empty_or_nonempty
  · exact .of_cover (𝒞 := ∅) (U := id) (by simp) (by simp) (by simp [empty])
  obtain ⟨D', hQ, size, base⟩ :=
    exists_isMorphism_sizeIn_of_mem_siegelSet disc (siegelSet_mono (by small) hy)
  have tame : IsTameOn (σ (s + 635)) (σ.dim (s + 633)) (P.θ ∘ (Q • ·))
      (D'.siegelSet 1 (σ (s + 73))) D'.domain :=
    (P.comap hQ).isTameOn_of_sizeIn hσ size base ((P.index_comap_le ..).trans (by small))
      fun l ↦ growthLE_mono (by small) (hQ.comp_mem_growthLE (growth l))
  have siegel : (Q • ·) ⁻¹' D.siegelSet Q (σ s) ⊆ D'.siegelSet 1 (σ s) :=
    fun _ hx ↦ (smul_mem_siegelSet_iff hQ).1 (by simpa)
  -- Tameness does not depend on the linear coordinates.
  exact .of_comp (DistribMulAction.toLinearEquiv ℝ _ Q).toContinuousLinearEquiv
    (tame.mono (by small) (by small) (siegel.trans (siegelSet_mono (by small))) hQ.mapsTo)

end

/-- **A model of bounded size is tame on the Siegel set of the standard basis**: this is
`Model.isTameOn_of_sizeIn` with one bound for all data. Let `σ s` bound the rank, the structure
constants, the base point, the index of `Γ` and the order of growth of `θ` (`Model.SizeLE`). Then
any finite set of pairs `(y, c θ(y))` over the Siegel set with constant `σ s` is covered by few
Pfaffian-like sets that miss a given compact set of other pairs (`IsTameOn`); `σ (s + 3322)`, far
from sharp, bounds their number, degree and number of variables. As the rank enters the exponents,
the scale must grow fast: `ack 4 (σ r) ≤ σ.dim (r + 1)`. -/
theorem Model.SizeLE.isTameOn {P : D.Model} (hP : P.SizeLE (σ s)) (hσ : σ.Absorbs (ack 4)) :
    IsTameOn (σ (s + 3322)) (σ (s + 3322)) P.θ (D.siegelSet 1 (σ s)) D.domain := by
  -- One step later `σ.dim (s + 1) ≥ σ s` bounds the rank.
  have size : D.SizeIn σ (s + 1) := hP.sizeIn hσ.id_of_ack
  have tame :
      IsTameOn (σ (s + 563)) (σ.dim (s + 561)) P.θ (D.siegelSet 1 (σ (s + 1))) D.domain :=
    P.isTameOn_of_sizeIn hσ.dimAbsorbs.two_pow_of_ack size
      (base := hP.sizeLE.norm_base_le.trans (by small)) (index := hP.index_le.trans (by small))
      (growth := fun l ↦ growthLE_mono (by small) (hP.mem_growthLE l))
  exact tame.mono (by small) (by small) (siegelSet_mono (by small)) subset_rfl

end HermitianDatum
