import New.Mixed.Quotient.Series

/-!
# Automorphic forms proportional to the coordinates of a theta model

This file expresses the projective coordinates `θ` of a mixed Shimura variety by automorphic forms,
so that forms can serve as projective coordinates (in `FewForms`, `Weight` and `Heights`). A theta
model `R` maps the domain `X` of the graded datum `D`, of rank `n`,
to an ambient domain of points `p = (y, v, s)`, the pure, abelian and toric parts, and embeds
`Λ \ X`. The torus has `n + 1` coordinates `s_k`, `k : Option (Fin n)`, one for each of the
polarisations that span the dual of `P₂`. Up to a common factor each `θ_i` is `e · ϑ · φ(y)`, with
`φ` a coordinate of the pure Shimura variety and `ϑ` a theta function of level four of `v`. The
factor `e` is `1` or `exp (-2 π i s_k)`, so that ratios give the coordinates of the torus; this
choice is the *kind* `o`, `none` or `some k`.

The main result, an effective form of the known embedding by automorphic forms, is
`exists_isAutomorphicForm_coords_mul`: for a point `μ₁` and `Γ ≤ Λ` that contains the *translations*
(the elements of `Λ` that fix `y`), some forms for `Γ` of any large weight are `t θ`, where `t` is
nonzero at `μ₁` and zero on `Λ μ₁` outside `Γ μ₁`. The forms are Poincaré series of
`twistedTheta = exp (2 π i ∑ s_k) · e · ϑ` times `φ` and a cutoff. The twist makes `e · ϑ` invariant
under translations: a lattice vector `l` multiplies it by `exp (-π i E (l, v))`, `E` the
polarisation, and adds `ψ_k (l, v) / 2` to `s_k`, `ψ` the bracket; and `∑ ψ_k (l, v) = E (l, v)` on
the image of `X`. Bounds are terms `σ s` of a fast-growing sequence (`GrowthScale`); this `s` is
only an index.

Reference: Baily, Borel, Compactification of arithmetic quotients of bounded symmetric domains,
1966, §10 (embedding by automorphic forms); cf. Pink, Arithmetical compactification of mixed Shimura
varieties, 1990.
-/

open Matrix PolarizedMixedDatum Complex Set
open scoped Real

noncomputable section

namespace GradedShimuraDatum.ThetaModel

variable {n : ℕ} {D : GradedShimuraDatum n} (R : D.ThetaModel) {γ : D.aut} {μ μ₁ : Fin n → ℂ}
  {σ : GrowthScale} {s : ℕ} {Γ : Subgroup D.aut}

/-! ### The twisted theta functions -/

/-- The twisted theta functions: at a point with ambient image `(y, v, s)`, the theta coordinates in
the unitary normalisation times `exp (2 π i ∑ s_k)`. In that normalisation (`unitaryCoord`) periods
change a theta function only by factors of modulus one, as they do `exp (π i a z) ϑ(z, τ)` at
`z = a τ + b` on an elliptic curve; the twist cancels these factors (`twistedTheta_act`). A label
consists of a kind and a characteristic. -/
def twistedTheta (μ : Fin n → ℂ) :
    Option (Option (Fin n)) × ThetaChar (Fin R.g × (Option (Fin n) ⊕ Option (Fin n))) 4 → ℂ :=
  exp (2 * π * I * ∑ k, (R.toFun μ).s k) • R.ambientDatum.unitaryCoord (R.toFun μ)

/-- The twisted theta functions are the holomorphic theta coordinates times `exp (2 π i ∑ η_k)`,
where `η` is the holomorphic coordinate `centralCoord` of the ambient point along the torus; it
differs from `s` by a function of `y` and `v`. -/
theorem twistedTheta_eq (hμ : μ ∈ D.domain) (c) : R.twistedTheta μ c =
    exp (2 * π * I * ∑ k, (R.toFun μ).centralCoord R.ambientDatum.pure.base k) *
      R.ambientDatum.thetaCoord (R.toFun μ) c := by
  -- On the image of the domain `2 π i (∑ s_k - ∑ η_k)` is the logarithm of the factor that
  -- makes `θ` holomorphic: again `E = ∑ ψ_k` there, since all `x'_k` are zero.
  set p := R.toFun μ with hp
  have exponent : 2 * π * I * ∑ k, p.s k =
      2 * π * I * ∑ k, p.centralCoord R.ambientDatum.pure.base k + R.ambientDatum.logFactor p := by
    rw [logFactor, bilinForm_neg_J_eq_sum_pairing_heisenberg (universalFamily ..) _ _
      (by simp [Function.comp_assoc, hp, R.v_toFun_inr hμ])]
    simp only [Point.centralCoord, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [twistedTheta, ← hp, exponent, exp_add, mul_smul]
  rfl

/-- The Jacobi index of the twisted theta functions of kind `o`: the rational linear form `λ` on the
Lie algebra `P = ℚⁿ` of the datum, given by its coefficients `λ_i`, such that the shift by `-z`, for
`z ∈ P₂ ⊗ ℂ`, multiplies them by `exp (2 π i λ(z))`. It is `-∑ χ_k` for `o = none` and
`-∑ χ_k + χ_l` for `o = some l`: the embedding maps `z` to the vector `(χ_k z)_k`, for the `n + 1`
polarisations `χ_k = R.χ k` with `k : Option (Fin n)`, the sum comes from the twist, and `χ_l` from
the theta function. Here `PolarizedMixedDatum.character ℚ o` is a linear form, `0` or `s ↦ -s_l`,
while `character λ` below is the exponential `z ↦ exp (2 π i λ(z))`. -/
def jacobiIndex (o : Option (Option (Fin n))) (i : Fin n) : ℚ :=
  -(∑ k, R.χ k i + PolarizedMixedDatum.character ℚ o (R.χ · i))

/-- For a model of size `σ s` the Jacobi index of each kind `o` has size at most `σ (s + 100)`, as
its entries are sums of few entries of the polarisations `R.χ k`. The hypothesis `hσ` says that the
scale grows fast enough for such sums. -/
theorem indexSizeLE_jacobiIndex (hσ : σ.Absorbs id) (size : R.SizeLE (σ s))
    (o : Option (Option (Fin n))) : IndexSizeLE (σ (s + 100)) (R.jacobiIndex o) := by
  have n_le := size.embedding.dim_le
  refine .of_mem_smallPolyRoots (s := s + 97) fun j => ?_
  have χ (k) := size.embedding.χ k j
  cases o <;> simp only [jacobiIndex, character_none, character_some] <;> small

/-- Let `s` be the toric part of the image of `z ∈ P_ℂ` in the ambient Lie algebra. The value of
`jacobiIndex o` at `z` is `-∑ s_k` for `o = none`, and `-∑ s_k + s_l` for `o = some l`. -/
theorem dotProduct_jacobiIndex (o) (z : Fin n → ℂ) : (fun i => (R.jacobiIndex o i : ℂ)) ⬝ᵥ z =
    -(∑ k, (R.hom ℂ z).s k + PolarizedMixedDatum.character ℂ o (R.hom ℂ z).s) := by
  -- The entries are `s_k = ∑ χ_k(j) z_j`; in `∑ s_k` exchange the two sums.
  have central (k) : (R.hom ℂ z).s k = ∑ j, R.χ k j * z j := rfl
  have twist : ∑ j, ∑ k, R.χ k j * z j = ∑ k, (R.hom ℂ z).s k := Finset.sum_comm
  cases o <;> simp [jacobiIndex, dotProduct, add_mul, Finset.sum_mul, Finset.sum_add_distrib, twist,
    ← central, -Fintype.sum_option]

/-- The translations in `Λ` do not change the twisted theta functions. The ambient `v` is a family
of pairs `(x_k, x'_k)`; the polarisation `E` is the sum of the symplectic forms of all members, and
the bracket `ψ_k` is that of `x_k` minus that of `x'_k`. On the image of `X` all `x'_k` are zero, so
`E (l, v) = ∑ ψ_k (l, v)` there for every `l`. -/
theorem twistedTheta_act (hγ : γ ∈ R.translations) (hμ : μ ∈ D.domain) :
    R.twistedTheta (γ • μ) = R.twistedTheta μ := by
  -- The element is the restriction of a translation `a`, with cocycle `ω`.
  obtain ⟨l, m, restricts⟩ := R.exists_restrictsTo_translation hγ
  let a := R.ambientDatum.intTranslation l m
  set p := R.toFun μ with hp
  let ω : ℝ := ∑ k, R.ambientDatum.pairing ℝ ((4 : ℝ) • (↑) ∘ l) p.v k
  have moved : R.toFun (γ • μ) = a • p := restricts.toFun_apply hμ
  -- It adds an integer and `ω / 2` to the sum of the coordinates `s` along the torus,
  have toric : ∑ k, (a • p).s k = ∑ k, (m k : ℂ) + ∑ k, p.s k + 2⁻¹ * ω := by
    rw [intTranslation_smul]
    simp [ω, Point.translate, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  -- and multiplies the theta functions in real coordinates by `exp (-π i ω)`.
  have theta : R.ambientDatum.unitaryCoord (a • p) =
      exp (-π * I * ω) • R.ambientDatum.unitaryCoord p := by
    rw [R.ambientDatum.unitaryCoord_intTranslation_smul,
      bilinForm_neg_J_eq_sum_pairing_heisenberg (universalFamily ..) _ _
        (by simp [hp, R.v_toFun_inr hμ])]
  -- So the exponents differ by `2 π i ∑ m_k`.
  rw [twistedTheta, moved, theta, smul_smul, ← exp_add, toric, twistedTheta, ← hp]
  congr 1
  rw [exp_eq_exp_iff_exists_int]
  use ∑ k, m k
  push_cast
  ring

/-- **The twisted theta functions are forms for the translations**, so they have Poincaré series.
The weight is `2 d`, where `d` is the dimension of the ambient abelian varieties. Each function is
holomorphic and invariant under the translations in `Λ`. On the real translates of the base point it
is `O((1 + ‖y‖) ^ d)`, where `y` is the pure part of the ambient image. Under complex shifts by `P₂`
it transforms by the character of `jacobiIndex o`, as a Jacobi form does under the centre of the
Heisenberg group; the kind `o` is the first entry of the index `c`. -/
theorem isAutomorphicForm_twistedTheta (c) : D.IsAutomorphicForm R.translations
    (2 * Fintype.card (Fin R.g × (Option (Fin n) ⊕ Option (Fin n)))) (R.jacobiIndex c.1)
    (R.twistedTheta · c) := by
  obtain ⟨A, -, ϑ_le⟩ := R.ambientDatum.exists_thetaMax_le
  refine R.isAutomorphicForm_translations ?holomorphic (fun z hz μ hμ => ?index)
    (fun _ hγ _ hμ => congrFun (R.twistedTheta_act hγ hμ) c) ?growth le_rfl
  case holomorphic =>
    have exponent : R.ambientDatum.IsHolomorphic fun p =>
        2 * π * I * ∑ k, p.centralCoord R.ambientDatum.pure.base k :=
      ((Point.isHolomorphic_centralCoord R.ambientDatum.pure.base_mem_domain).linear_comp
        ((2 * π * I) • ∑ k, .proj k)).congr fun _ _ => by simp [mul_add]
    have ambient := exponent.exp.mul (R.ambientDatum.isHolomorphic_coord c)
    exact (R.isHolomorphic_comp R.mapsTo ambient).congr fun μ hμ => (R.twistedTheta_eq hμ c).symm
  case growth =>
    refine .of_const_mul_right (c := A) (Filter.Eventually.isBigO (.of_forall fun a => ?_))
    -- At a translate `μ` the toric coordinates are real, so the twist has modulus one.
    set μ := a • D.basePoint
    have zero (o) : ((R.toFun μ).s o).im = 0 := R.im_eq_zero a o
    have real : (PolarizedMixedDatum.character ℂ c.1 (R.toFun μ).s).im = 0 := by
      cases c.1 <;> simp [zero]
    calc ‖R.twistedTheta μ c‖ ≤ (R.ambientDatum.τ (R.toPure μ)).thetaMax := by
          simpa [twistedTheta, norm_exp, zero, real] using!
            R.ambientDatum.norm_unitaryCoord_le_exp_mul (R.toFun μ) c
      _ ≤ A * R.pureSize μ ^ _ := ϑ_le _ (R.mapsTo (realAut_smul_mem a basePoint_mem))
  case index =>
    -- The shift by `-z` subtracts the image `t` of `z` from the toric part. So the twist and the
    -- factor of the kind are divided by their values at `t`.
    let p := R.toFun μ
    let t := (R.hom ℂ z).s
    have moved : R.toFun (μ - z) = .mk p.y p.v (p.s - t) := R.toFun_sub hz
    have twist : ∑ k, (p.s - t) k = ∑ k, p.s k - ∑ k, t k := Finset.sum_sub_distrib ..
    have theta : R.ambientDatum.unitaryCoord (.mk p.y p.v (p.s - t)) c =
        R.ambientDatum.unitaryCoord p c / exp
          (2 * π * I * PolarizedMixedDatum.character ℂ c.1 t) := by
      simp [unitaryCoord, torusPoint_apply, mul_sub, exp_sub, mul_div_right_comm]
    rw [twistedTheta, moved, Pi.smul_apply, Point.s_mk, twist, theta, character,
      dotProduct_jacobiIndex]
    simp only [twistedTheta, Pi.smul_apply, smul_eq_mul, mul_sub, mul_neg, mul_add, exp_sub,
      exp_neg, exp_add, p, t]
    ring

/-! ### Forms -/

/-- **The coordinates are proportional to forms.** Let the term `σ s` of a fast-growing sequence
bound the dimensions and heights of the theta model, let `Γ ≤ Λ` contain the translations, and fix a
point `μ₁`. In every weight `k ≥ σ (s + 100)` (a crude bound that outweighs their growth) there is a
function `t` on `X` whose products `θ_i t` with the projective coordinates are automorphic forms for
`Γ`, with Jacobi indices of size at most `σ (s + 100)`. It is nonzero at `μ₁`, and zero at `β μ₁`
for `β ∈ Λ` outside `Γ`. So the forms separate the orbits of `Γ` that `θ` does not. By `hσ` the
sequence grows fast enough for sums of few small numbers. -/
theorem exists_isAutomorphicForm_coords_mul (hσ : σ.Absorbs id) (size : R.SizeLE (σ s))
    (le : Γ ≤ R.Λ) (translations_le : R.translations ≤ Γ) {k} (hk : σ (s + 100) ≤ k)
    (hμ₁ : μ₁ ∈ D.domain) :
    ∃ t, (∀ i, ∃ χ, IndexSizeLE (σ (s + 100)) χ ∧
        D.IsAutomorphicForm Γ k χ ((R.model.coords · i) * t)) ∧
      t μ₁ ≠ 0 ∧ ∀ β ∈ R.Λ, t (β • μ₁) ≠ 0 → β ∈ Γ := by
  -- The coordinate `θ_i` is the product of a theta function and a pure coordinate. Twist the first,
  -- multiply the second by a function `G` that isolates `μ₁`, and take the series of this form for
  -- the translations over representatives `T ∋ 1` of `Γ` modulo them.
  obtain ⟨G, hG, isolates⟩ := R.exists_ne_zero_iff_mem_translations size hμ₁
  obtain ⟨T, hT, one_mem_T⟩ := (R.translations.subgroupOf Γ).exists_isComplement_right 1
  have pure (i : R.model.κ) := SetLike.mul_mem_graded (size.constantsLE.pure.mem_growthLE i.2) hG
  let H (i : R.model.κ) :=
    (R.twistedTheta · i.1) * ((R.ambient.pureTower.θ · i.2) * G) ∘ R.toPure
  have series (i) : D.IsAutomorphicForm Γ k (R.jacobiIndex i.1.1 + 0)
      (∑' ε : T, slash k (toRealAut ε.1.1) (H i) ·) :=
    R.poincareSeries_mem hT size le
      ((R.isAutomorphicForm_twistedTheta i.1).mul (R.comp_toPure_mem (pure i) le_rfl))
      (hk.trans' (by small [size.constantsLE.datum.genus_le]))
  -- The untwisted product is `θ (γ μ)`, a multiple of `θ μ`. So each term is proportional to the
  -- coordinates at `μ`, with a factor `c`. Let `t` be the sum of the factors.
  have proportional (μ) (hμ : μ ∈ D.domain) (γ : Γ) : Proportional (R.model.coords μ)
      fun i => R.twistedTheta (γ.1 • μ) i.1 * R.ambient.pureTower.θ (R.toPure (γ.1 • μ)) i.2 := by
    simpa only [R.twistedTheta_eq (act_mem_domain γ.1 hμ), mul_assoc] using!
      (R.proportional_act (le γ.2) hμ).smul (exp_ne_zero _)
  choose! u u_ne hu using proportional
  let c (μ) (γ : Γ) := u μ γ * slash k (toRealAut γ.1) (G ∘ R.toPure) μ
  -- At `β μ₁` the factor of `γ` is nonzero exactly if `γ β` is a translation.
  have ne_zero_iff {β} (hβ : β ∈ R.Λ) (γ : Γ) : c (β • μ₁) γ ≠ 0 ↔ γ * β ∈ R.translations := by
    have mem := act_mem_domain β hμ₁
    rw [← isolates _ (mul_mem (le γ.2) hβ), mul_smul]
    simp [c, u_ne _ mem, slash_apply_eq_zero_iff mem]
  refine ⟨fun μ => ∑' ε : T, c μ ε, fun i => ⟨_, R.indexSizeLE_jacobiIndex hσ size i.1.1,
    .congr (by simpa using series i) fun μ hμ => ?value⟩,
    ?nonzero, fun β hβ ne => ?orbit⟩
  case value =>
    rw [Pi.mul_apply, ← tsum_mul_left]
    exact tsum_congr fun ε => by simp [c, H, slash, ← mul_assoc, congrFun (hu μ hμ ε) i, field]
  case nonzero =>
    -- At `μ₁` the factor of `γ` is nonzero exactly if `γ` is a translation. In `T` only `1` is one.
    have translation (γ : Γ) : c μ₁ γ ≠ 0 ↔ γ ∈ R.translations.subgroupOf Γ := by
      simpa [one_smul] using! ne_zero_iff (one_mem _) γ
    have zero (ε : T) (ne : ε ≠ ⟨1, one_mem_T⟩) : c μ₁ ε = 0 := by_contra fun c_ne =>
      ne (Subtype.ext (hT.eq_of_mul_inv_mem ε.2 one_mem_T (by simpa [translation] using c_ne)))
    exact (tsum_eq_single _ zero).trans_ne ((translation 1).2 (one_mem _))
  case orbit =>
    obtain ⟨ε, term_ne⟩ : ∃ ε : T, c (β • μ₁) ε ≠ 0 := by
      contrapose! ne
      simp [ne]
    exact (Γ.mul_mem_cancel_left ε.1.2).1 (translations_le ((ne_zero_iff hβ _).1 term_ne))

end GradedShimuraDatum.ThetaModel

