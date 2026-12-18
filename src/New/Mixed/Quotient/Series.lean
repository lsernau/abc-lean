import Lib.Automorphic.Series.Separation
import Lib.GradedDatum.Closed
import New.Mixed.Quotient.Model

/-!
# Poincaré series in a theta model

`Definitions.Shimura.Mixed` defines closed sets by automorphic forms, so the proof needs enough
forms of bounded weight. This file constructs them as Poincaré series, after Baily and Borel, for
use in `Forms`. Here `R` is a theta model: a group `Λ` with projective coordinates `θ` on `Λ \ X`,
`X` the domain of the graded datum `D`.
* A *frame* `B` at `μ ∈ X` is a basis of the cotangent space, a matrix of type `CovectorMatrix`. Its
  determinant `det B` (`relativeDet`) is taken against the *standard frame* of the Harish-Chandra
  chart, `dz` on the unit disc.
* A real automorphism `a` translates a function `F` on `X` to `F ∣ a` (`slash`), whose value at `μ`
  is `F (a μ) j(a, μ) ^ k`. The factor of automorphy `j` is the determinant of the pull-back of the
  standard frame at `a μ`. The translates `a μ₀` of the base point have real toric coordinate.
* A *form* of weight `k` and *Jacobi index* `χ` for `Γ` is a holomorphic function `F` on `X` with
  `F ∣ γ = F` for `γ ∈ Γ`, `F (μ - z) = exp (2 π i χ(z)) F μ` for complex `z ∈ P₂`, and
  `(F ∣ a) μ₀` bounded in `a`. On the upper half plane it is `F(τ) dτ ^ k` with
  `(Im τ) ^ k |F|` bounded.
* Each `μ` has a *pure point* `y` in a hermitian domain, a vector of a real Lie algebra (not the
  bounded coordinate `z`). On the disc `pureSize μ = 1 + ‖y‖` has the order of `1 / (1 - |z|²)`.
* The *translations* are the elements of `Λ` that fix the pure point `y` of every `μ ∈ X`.

Main result (`poincareSeries_mem`): let `H` be a form of Jacobi index `χ` for the translations. If
`Γ ≤ Λ` and `k` is large, then `∑ H (γ μ) j(γ, μ) ^ k`, over `γ ∈ Γ` modulo translations, is a form
of weight `k` and index `χ` for `Γ`. At `a μ₀` we have `j(a, μ₀)² = O(1 / (1 + ‖y‖))`. So invariant
functions of polynomial growth in `y` are forms for the translations, and the terms decay like a
large power of `1 / (1 + ‖y‖)`. Such powers are summable over an orbit, and Vitali's theorem
applies. Forms have moderate growth (`Embedding.exists_norm_eq_exp_mul`), so they are also sections
on the ambient domain (`Embedding.SizeLE.mem_sections`), which `FewForms` uses.

Reference: Baily, Borel, Compactification of arithmetic quotients of bounded symmetric domains,
1966, §10 (the theorem as stated in Milne, Shimura varieties and moduli, 2011, Thm 4.2); cf. Pink
1990 (mixed case).
-/

open Matrix PolarizedMixedDatum Complex Set Asymptotics Filter

noncomputable section

namespace GradedShimuraDatum

variable {n : ℕ} {D : GradedShimuraDatum n} {k q : ℕ} {χ : Fin n → ℚ}
  {H : (Fin n → ℂ) → ℂ} {Γ : Subgroup D.aut} {σ : GrowthScale} {s : ℕ}

/-- On the group of real automorphisms `a` the translate `1 ∣ a` of the constant, at the base point
`μ₀`, is `O((1 + ‖y‖) ^ (-q))` in weight `k ≥ 2 q`, where `y` is the pure point of `a μ₀`. This is
the decay that makes Poincaré series converge. -/
theorem Embedding.slash_one_isBigO (e : D.Embedding) (hk : 2 * q ≤ k) :
    (slash k · 1 D.basePoint) =O[⊤] fun a : D.realAut => (e.pureSize (a • D.basePoint))⁻¹ ^ q := by
  -- The left side is `j ^ k` for the factor of automorphy `j`. Compare the squares:
  -- `(j²) ^ k = O(r ^ k)` and `r ^ k ≤ r ^ (2 q)`, as `r = 1 / (1 + ‖y‖) ≤ 1`.
  let r (a : D.realAut) := (e.pureSize (a • D.basePoint))⁻¹
  refine .of_pow two_ne_zero ?_
  calc (slash k · 1 D.basePoint ^ 2) =O[⊤] (r · ^ k) :=
      (e.automorphyFactor_sq_isBigO.pow k).congr_left fun _ => by simp [slash, pow_right_comm]
    _ =O[⊤] fun a => (r a ^ q) ^ 2 := .of_norm_le fun a => by
      have one_le := e.one_le_pureSize (a • D.basePoint)
      rw [← pow_mul', Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ one_le) hk

/-- **Growth along the torus.** The growth condition of forms speaks of the real translates of the
base point `μ₀`, whose toric coordinate is real; this lemma passes from them to all points. For
`μ ∈ X` let `t` be the toric coordinate of its image `e μ` in the ambient domain. There is a
translate `ν = b μ₀`, whose pure point has the same size, such that `|F μ| = exp (a ⬝ Im t) |F ν|`
for all functions `F` of Jacobi index `χ`. Here `a` is `2 π χ` as a linear form in `t`, by way of
the left inverse `mapBack` of the embedding. -/
theorem Embedding.exists_norm_eq_exp_mul (e : D.Embedding) (χ : Fin n → ℚ) :
    ∃ a : Option (Fin n) → ℝ,
    (∀ o, a o = 2 * Real.pi * ∑ i, (χ i : ℝ) * e.mapBackMatrix i (.inr (.inr (.inr o)))) ∧
    ∀ μ ∈ D.domain, ∃ b : D.realAut, e.pureSize (b • D.basePoint) = e.pureSize μ ∧
      ∀ ⦃F⦄, D.HasJacobiIndex χ F →
        ‖F μ‖ = Real.exp (a ⬝ᵥ im ∘ (e μ).s) * ‖F (b • D.basePoint)‖ := by
  -- A complex shift `ν = μ + z` by some `z ∈ P₂` is a translate of the base point. The two values
  -- differ by a character.
  let a (o) : ℝ := 2 * Real.pi * ∑ i, (χ i : ℝ) * e.mapBackMatrix i (.inr (.inr (.inr o)))
  refine ⟨a, fun _ => rfl, fun μ hμ => ?_⟩
  obtain ⟨b, z, hz, rfl⟩ := exists_eq_smul_basePoint_sub hμ
  set ν := b • D.basePoint
  have hν : ν ∈ D.domain := realAut_smul_mem b basePoint_mem
  refine ⟨b, by simp [ν, pureSize, toPure, e.toFun_sub hz], fun F index => ?_⟩
  -- The map back recovers `z` from its image `c`, and `Im t = -Im c` as `e ν` is real.
  let c := (e.hom ℂ z).s
  have expand : e.mapBack ℂ (.mk 0 0 0 c) = z := by
    rw [← e.hom_of_mem_gradedPiece_two hz]
    exact e.mapBack_hom_of_tangent hν (gradedPiece_two_le_tangent hν hz)
  have central : im ∘ ((e ν).s - c) = -im ∘ c :=
    funext fun o => by simp [ν, e.im_eq_zero]
  -- So the character has modulus `exp (a ⬝ Im t)`.
  have modulus : ‖character χ z‖ = Real.exp (a ⬝ᵥ -im ∘ c) := by
    simp [← expand, a, character, norm_exp, mapBack, mulVec, dotProduct, LieAlg.mk,
      Finset.mul_sum, Finset.sum_mul, mul_assoc, -Fintype.sum_option]
    exact Finset.sum_comm
  rw [index z hz ν hν, norm_mul, modulus, e.toFun_sub hz, Point.s_mk, central]

/-- For some `A`, the value of every function `F` at a translate `a μ₀` of the base point is at most
`A (1 + ‖y‖) ^ (k dim X)` times `|(F ∣ a) μ₀|`, where `y` is the pure point of `a μ₀`. So forms have
polynomial growth there. -/
theorem Embedding.exists_norm_le_pureSize_pow (e : D.Embedding) (k) :
    ∃ A ≥ 0, ∀ (a : D.realAut) F, ‖F (a • D.basePoint)‖ ≤
      A * e.pureSize (a • D.basePoint) ^ (D.dim * k) * ‖slash k a F D.basePoint‖ := by
  -- The value is `(F ∣ a) μ₀ / j ^ k` for the factor of automorphy `j`, and `1 / j` has polynomial
  -- growth.
  obtain ⟨A, hA, bound⟩ : ∃ A ≥ 0, ∀ a : D.realAut, ‖(automorphyFactor a D.basePoint ^ k)⁻¹‖ ≤
      A * e.pureSize (a • D.basePoint) ^ (D.dim * k) := by
    simpa [isBigOWith_top, abs_of_nonneg, pureSize, add_nonneg, pow_mul] using
      (e.inv_automorphyFactor_isBigO.pow k).exists_nonneg
  refine ⟨A, hA, fun a F => ?_⟩
  grw [← bound a, ← norm_mul]
  simp [slash, automorphyFactor_ne_zero basePoint_mem]

/-- **Forms are sections.** Let `f` be a sum of forms of weight `k` for `Γ`, read on the image of
`S ⊆ X` in the ambient domain (`e.back` inverts the embedding `e`). Let the term `σ s` of a
fast-growing sequence bound `k`, the sizes of the Jacobi indices, and the dimensions and heights of
entries of `e` (`SizeLE`). Then `f` is a section of degree `w = σ (s + 20)`: it is holomorphic, and
`|f| metric ^ w` is bounded, where `metric = exp (-fibreSize) √K` with `√K` the metric of Petersson
norms on the pure domain. By `hσ` (`σ s ≤ σ.dim (s + 1)`: sizes may serve as exponents) sums and
products of few such numbers cost a few steps in `s`; `20` is a crude count of these. -/
theorem Embedding.SizeLE.mem_sections {e : D.Embedding} (size : e.SizeLE (σ s))
    (hσ : σ.Absorbs id) (hk : k ≤ σ s) {f} (hf : f ∈ D.automorphicForms Γ (k, σ s)) {S}
    (subset : S ⊆ D.domain) :
    f ∘ e.back ∈ e.ambientDatum.sections (e '' S) (σ (s + 20)) := by
  -- We may take a single form `f`.
  let sections := e.ambientDatum.sections (e '' S) (σ (s + 20))
  suffices le : D.automorphicForms Γ (k, σ s) ≤ sections.comap (.funLeft ℂ ℂ e.back) from le hf
  refine Submodule.span_le.2 ?_
  rintro f ⟨χ, small : IndexSizeLE (σ s) χ, hf : D.IsAutomorphicForm Γ k χ f⟩
  -- At the real translates of the base point `f` has polynomial growth.
  obtain ⟨A, hA, norm_le⟩ := e.exists_norm_le_pureSize_pow k
  obtain ⟨C, hC, bounded⟩ := hf.growth.exists_nonneg
  -- Passing to the other points costs a factor `exp (a ⬝ Im s)`. The entries of `a` are small, by
  -- the sizes of `χ` and of the map back, and `2 π ≤ 8`.
  obtain ⟨a, a_eq, comparison⟩ := e.exists_norm_eq_exp_mul χ
  have n_le := size.dim_le
  have dim_le : D.dim ≤ σ s := (Submodule.finrank_le _).trans (by simpa)
  have a_le (o) : |a o| ≤ σ (s + 10) := by
    have χ_le (i) : |(χ i : ℝ)| ≤ 2 ^ σ s := mod_cast small.abs_le i
    grw [a_eq, abs_mul, abs_of_nonneg Real.two_pi_pos.le, Real.pi_le_four, ← dotProduct,
      abs_dotProduct_le_card_mul χ_le (size.mapBackMatrix.abs_le hσ · _),
      Fintype.card_fin]
    norm_cast
    small
  refine mem_sections_of_norm_le (e.mapsTo.mono_left subset).image_subset
    ((hf.holomorphic.comp_back e).mono (image_mono subset)) (A * C) le_rfl
    (j := D.dim * k) (by small) (forall_mem_image.2 fun μ hμ => ?_)
  obtain ⟨b, size_eq, value⟩ := comparison μ (subset hμ)
  set x := e μ
  have toric : a ⬝ᵥ im ∘ x.s ≤ σ (s + 20) * x.fibreSize := by
    grw [le_abs_self (a ⬝ᵥ _), ← Point.norm_im_le_fibreSize (e.mapsTo (subset hμ)),
      abs_dotProduct_le_card_mul a_le (norm_le_pi_norm (im ∘ x.s)), ← mul_assoc,
      size.datum.card_β]
    gcongr
    norm_cast
    small
  calc ‖f (e.back x)‖ = Real.exp (a ⬝ᵥ im ∘ x.s) * ‖f (b • D.basePoint)‖ := by
        rw [e.back_toFun (subset hμ), value hf.index]
    _ ≤ Real.exp (a ⬝ᵥ im ∘ x.s) * (A * C * (1 + ‖x.y‖) ^ (D.dim * k)) := by
        grw [norm_le, size_eq, pureSize, toPure, isBigOWith_top.1 bounded b, norm_one, mul_one,
          mul_right_comm A]
    _ ≤ A * C * (Real.exp (σ (s + 20) * x.fibreSize) * (1 + ‖x.y‖) ^ (D.dim * k)) := by
        grw [toric, mul_left_comm]

/-- A series of forms is a form if the partial sums of the absolute values satisfy the growth
condition uniformly. -/
theorem isAutomorphicForm_tsum {ι : Type} {F : ι → (Fin n → ℂ) → ℂ}
    (hF : ∀ i, D.IsAutomorphicForm Γ k χ (F i)) {C : ℝ}
    (bound : ∀ (a : D.realAut) (S : Finset ι), ∑ i ∈ S, ‖slash k a (F i) D.basePoint‖ ≤ C) :
    D.IsAutomorphicForm Γ k χ (∑' i, F i ·) where
  holomorphic := by
    -- Read the series on the image under an embedding `e`. At a point `x` there the partial sums
    -- are at most an exponential in the toric coordinate times a power of the pure point. This is
    -- continuous, so Vitali's theorem applies.
    obtain ⟨e⟩ := D.nonempty_embedding
    obtain ⟨a, -, comparison⟩ := e.exists_norm_eq_exp_mul χ
    obtain ⟨A, hA, norm_le⟩ := e.exists_norm_le_pureSize_pow k
    let majorant (x : e.ambientDatum.Point) :=
      Real.exp (a ⬝ᵥ im ∘ x.s) * (A * (1 + ‖x.y‖) ^ (D.dim * k) * C)
    suffices image : ChartedSet.IsHolomorphic (e '' D.domain) Point.coord
        fun x => ∑' i, F i (e.back x) from
      (e.isHolomorphic_comp (mapsTo_image ..) image).congr fun _ hμ => by simp [e.back_toFun hμ]
    refine (ChartedSet.isHolomorphic_tsum (fun i => (hF i).holomorphic.comp_back e) (b := majorant)
      (by fun_prop) ?_).1
    rintro _ ⟨μ, hμ, rfl⟩ S
    obtain ⟨b, size_eq, value⟩ := comparison μ hμ
    calc ∑ i ∈ S, ‖F i (e.back (e μ))‖
      _ = Real.exp (a ⬝ᵥ im ∘ (e μ).s) * ∑ i ∈ S, ‖F i (b • D.basePoint)‖ := by
        simp only [e.back_toFun hμ, value (hF _).index, Finset.mul_sum]
      _ ≤ majorant (e μ) := by
        grw [Finset.sum_le_sum fun i _ => norm_le b (F i), ← Finset.mul_sum, size_eq,
          Embedding.pureSize, Embedding.toPure, bound b S]
  invariant γ hγ μ hμ := (slash_tsum F).trans (tsum_congr fun i => (hF i).invariant γ hγ hμ)
  index z hz μ hμ := (tsum_congr fun i => (hF i).index z hz μ hμ).trans tsum_mul_left
  growth := isBigO_top.2 ⟨C, fun a => by
    -- The bound for the partial sums passes to the limit.
    simpa [slash_tsum] using norm_tsum_sub_sum_le ∅ fun S _ => bound a S⟩

namespace ThetaModel

variable (R : D.ThetaModel) {μ μ₁ : Fin n → ℂ} {γ : D.aut}

/-! ### The action on the ambient pure domain -/

/-- An element of `Λ` acts on the pure points `y(μ)`, the images of the points of `X` in the
hermitian symmetric domain below the ambient domain, as an element of the group of the pure
tower. -/
theorem exists_toPure_act_eq (hγ : γ ∈ R.Λ) : ∃ ε : R.ambient.pureTower.Γ,
    ∀ μ ∈ D.domain, R.toPure (γ • μ) = ε.1 • R.toPure μ :=
  have ⟨a, ha, restricts⟩ := hγ
  ⟨⟨a.γ, ThetaTower.γ_mem_pure ha⟩, fun _ hμ => congrArg Point.y (restricts.toFun_apply hμ)⟩

/-- The group of the *translations* in `Λ`: the elements that fix `y(μ)` for all `μ ∈ X`. They
are restrictions of ambient translations (`exists_restrictsTo_translation`). -/
def translations : Subgroup D.aut where
  carrier := {γ ∈ R.Λ | ∀ μ ∈ D.domain, R.toPure (γ • μ) = R.toPure μ}
  one_mem' := ⟨one_mem _, by simp [one_smul]⟩
  mul_mem' := fun ⟨hγ, fixes⟩ ⟨hδ, fixes'⟩ => ⟨mul_mem hγ hδ, fun μ hμ => by
    rw [mul_smul, fixes _ (act_mem_domain _ hμ), fixes' μ hμ]⟩
  inv_mem' := fun ⟨hγ, fixes⟩ => ⟨inv_mem hγ, fun μ hμ => by
    rw [← fixes _ (act_mem_domain _ hμ), ← mul_smul, mul_inv_cancel, one_smul]⟩

/-- A translation in `Λ` is the restriction of an ambient translation by a lattice vector. -/
theorem exists_restrictsTo_translation (hγ : γ ∈ R.translations) :
    ∃ l m, R.RestrictsTo (R.ambientDatum.intTranslation l m) (γ • ·) := by
  -- An element `a` of the ambient group that fixes a pure point has trivial linear part.
  obtain ⟨⟨a, ha, restricts⟩, fixes⟩ := hγ
  obtain ⟨γ_eq : a.γ = 1, g_eq : a.g = 1⟩ := R.ambient.γ_eq_one_of_y_smul_eq ha
    (R.mapsTo basePoint_mem) (restricts.toFun_apply basePoint_mem ▸ fixes _ basePoint_mem)
  have a_eq : a = R.ambientDatum.intTranslation a.l a.m := Aut.ext γ_eq g_eq rfl rfl
  exact ⟨a.l, a.m, by rwa [← a_eq]⟩

/-- **Translations are unipotent `N`-th powers**, where `N` is the level of the group `Λ` of the
model. A translation is `η ^ N` for an integral automorphism `η`, and it is `exp (ad x)` for an `x`
in the unipotent radical. -/
theorem exists_pow_eq_of_mem_translations (hγ : γ ∈ R.translations) : ∃ η : D.aut, η ^ R.N = γ ∧
    ∃ x ∈ D.unipotentRadicalOf ℝ, γ.1.1.map (↑) = D.innerAut ℝ x := by
  -- One ambient translation restricts both to `γ` and to some `η ^ N = exp (ad x)`.
  obtain ⟨l, m, restricts⟩ := R.exists_restrictsTo_translation hγ
  obtain ⟨η, -, unipotent, power⟩ := Embedding.exists_restrictsTo_translation R.isDeep
    basePoint_mem (act_mem_domain γ basePoint_mem) (restricts.toFun_apply basePoint_mem).symm
  obtain rfl : η ^ R.N = γ := power.unique restricts
  exact ⟨η, rfl, unipotent⟩

/-- A cutoff function, which makes a Poincaré series have a single nonzero term at a given point
`μ₁ ∈ X`. Let `σ s` bound the data of the model. Some holomorphic `G = O((1 + ‖y‖) ^ σ (s + 5))` on
the hermitian symmetric domain is nonzero at the pure point of `γ μ₁`, for `γ ∈ Λ`, exactly if `γ`
is a translation. -/
theorem exists_ne_zero_iff_mem_translations (size : R.SizeLE (σ s)) (hμ₁ : μ₁ ∈ D.domain) :
    ∃ G ∈ R.ambientDatum.pure.growthLE (σ (s + 5)),
      ∀ γ ∈ R.Λ, G (R.toPure (γ • μ₁)) ≠ 0 ↔ γ ∈ R.translations := by
  -- Take a function that isolates `y(μ₁)` in its orbit under the group of the pure model.
  obtain ⟨G, hG, one, zero⟩ := R.ambient.pureTower.exists_eq_one_and_eq_zero_on_orbit
    size.constantsLE.pure.mem_growthLE (R.mapsTo hμ₁)
  refine ⟨G, HermitianDatum.growthLE_mono (by small [size.embedding.datum.pure.dim_le]) hG,
    fun γ hγ => ⟨fun ne => ?_, fun mem => by simp [mem.2 μ₁ hμ₁, one]⟩⟩
  -- On the pure domain `γ` acts as some `ε`, and `G` vanishes at `ε y(μ₁)` unless `ε = 1`.
  obtain ⟨ε, acts⟩ := R.exists_toPure_act_eq hγ
  obtain rfl : ε = 1 := by_contra fun other => ne (by simp [acts _ hμ₁, zero ε other])
  exact ⟨hγ, by simpa using acts⟩

/-! ### Forms for the translations -/

/-- **Periodic functions are forms for the translations.** Let `H` be holomorphic, of Jacobi index
`χ`, invariant under the translations in `Λ` (so periodic along the fibres over the pure domain),
and `O((1 + ‖y‖) ^ q)` on the real translates of the base point, `y` the pure point. Then `H` is a
form for the group of translations in each weight `k ≥ 2 q`. The theta functions `twistedTheta` of
`Forms` are examples. -/
theorem isAutomorphicForm_translations (holomorphic : D.IsHolomorphic H)
    (index : D.HasJacobiIndex χ H)
    (periodic : ∀ γ ∈ R.translations, ∀ μ ∈ D.domain, H (γ • μ) = H μ)
    (growth : (fun a : D.realAut => H (a • D.basePoint)) =O[⊤]
      fun a => R.pureSize (a • D.basePoint) ^ q) (hk : 2 * q ≤ k) :
    D.IsAutomorphicForm R.translations k χ H where
  holomorphic := holomorphic
  invariant γ hγ μ hμ := by
    -- Translations are unipotent, so their factor of automorphy is one.
    obtain ⟨-, -, x, hx, eq⟩ := R.exists_pow_eq_of_mem_translations hγ
    simp [slash, periodic γ hγ μ hμ, automorphyFactor_eq_one (u := toRealAut γ) hμ hx eq]
  index := index
  growth := by
    -- The translate of `H` is `(1 ∣ a) H (a μ₀) = O(r ^ (-q) r ^ q)`, where `r = 1 + ‖y‖`.
    have ne (μ) : R.pureSize μ ≠ 0 := (one_pos.trans_le (R.one_le_pureSize μ)).ne'
    simpa [slash, ne] using (R.slash_one_isBigO hk).mul growth

/-- A holomorphic function `φ = O((1 + ‖y‖) ^ q)` of the pure point `y` (`growthLE q`), such as `z`
on the disc, is a form of index `0` for the translations in each weight `k ≥ 2 q`, as they and the
shifts by `P₂` keep `y`. -/
theorem comp_toPure_mem {φ} (hφ : φ ∈ R.ambientDatum.pure.growthLE q) (hk : 2 * q ≤ k) :
    D.IsAutomorphicForm R.translations k 0 (φ ∘ R.toPure) := by
  obtain ⟨holomorphic, growth⟩ := hφ
  refine R.isAutomorphicForm_translations (R.isHolomorphic_comp R.mapsTo
    (isHolomorphic_comp_y holomorphic)) (fun z hz μ hμ => ?_) (fun γ hγ μ hμ => ?_) ?_ hk
  · -- Index `0`: the shift by `z ∈ P₂` keeps the pure point.
    simp [Embedding.toPure, R.toFun_sub hz]
  · -- Periodicity: so does the translation `γ`.
    exact congrArg φ (hγ.2 μ hμ)
  · -- Growth: the estimate for `φ` holds on the pure domain, which contains the pure points.
    exact growth.comp_tendsto <| tendsto_principal.2 <| .of_forall
      fun a : D.realAut => R.mapsTo (realAut_smul_mem a basePoint_mem)

/-! ### Poincaré series -/

variable {T : Set Γ} (hT : Subgroup.IsComplement (R.translations.subgroupOf Γ : Set Γ) T)

include hT in
/-- The majorant of the Poincaré series. Let `Γ ≤ Λ`, let `σ s` bound the data of the model, and let
`y(μ)` be the pure point of `μ`, so that `pureSize μ = 1 + ‖y(μ)‖`. The finite sums of
`(1 + ‖y(γ μ)‖) ^ (-σ (s + 5))`, over representatives `γ ∈ T` of `Γ` modulo translations, are
bounded uniformly in `μ`. -/
theorem exists_sum_inv_pow_le (size : R.SizeLE (σ s)) (le : Γ ≤ R.Λ) :
    ∃ C, ∀ μ ∈ D.domain, ∀ S : Finset T,
      ∑ t ∈ S, (R.pureSize (t.1.1 • μ))⁻¹ ^ σ (s + 5) ≤ C := by
  -- Different representatives act on the pure points by different elements `ε t` of the pure group.
  choose ε acts using fun t : T => R.exists_toPure_act_eq (le t.1.2)
  have injective : ε.Injective := fun t t' eq => by
    -- The quotient of the two representatives fixes the pure points.
    refine Subtype.ext (hT.eq_of_mul_inv_mem t.2 t'.2 ⟨le (t.1 * t'.1⁻¹).2, fun μ hμ => ?_⟩)
    have mem := act_mem_domain t'.1.1⁻¹ hμ
    rw [Subgroup.subtype_apply, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, acts t _ mem, eq,
      ← acts t' _ mem, smul_inv_smul]
  refine (R.ambientDatum.pure.exists_sum_inv_pow_le R.ambient.pureTower.Γ).imp fun C
    sum_le μ hμ S => ?_
  grw [← sum_le _ (R.mapsTo hμ) (S.map ⟨ε, injective⟩), Finset.sum_map]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [Embedding.pureSize, acts t μ hμ]
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by simp))
    (by small [size.embedding.datum.pure.dim_le])

include hT in
/-- **Poincaré series.** Let `Γ` be a subgroup of `Λ`, and let the term `σ s` of a fast-growing
sequence bound the dimensions and heights of the model. Let `H` be a form of weight `j` and Jacobi
index `χ` for the translations, and let `k ≥ j + 2 σ (s + 5)`, so that the terms decay like the
summable `(1 + ‖y‖) ^ (-σ (s + 5))`. Then the sum of the translates `H ∣ γ` in weight `k` is a form
of weight `k` and Jacobi index `χ` for `Γ`. Here `γ` runs over representatives `T` of the right
cosets of the translations in `Γ`. This imitates Poincaré's series `∑ H (γ z) γ' (z) ^ k` on the
unit disc. -/
theorem poincareSeries_mem (size : R.SizeLE (σ s)) (le : Γ ≤ R.Λ) {j}
    (hH : D.IsAutomorphicForm R.translations j χ H) (hk : j + 2 * σ (s + 5) ≤ k) :
    D.IsAutomorphicForm Γ k χ (∑' t : T, slash k (toRealAut t.1.1) H ·) := by
  -- The constant `1` is a form of any weight `m` for the translations, so `H` is one of weight
  -- `j + m`.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hk)
  have form : D.IsAutomorphicForm R.translations (j + m) χ H := by
    simpa using hH.mul (R.comp_toPure_mem (SetLike.one_mem_graded _) (k := m) zero_le)
  -- On the group the translate of `H = H · 1` is a bounded factor times a factor that decays.
  have product (a : D.realAut) : slash (j + m) a H = slash j a H * slash m a 1 := by
    rw [← slash_mul, mul_one]
  obtain ⟨K, hK, decay⟩ : ∃ K ≥ 0, ∀ a : D.realAut, ‖slash (j + m) a H D.basePoint‖ ≤
      K * (R.pureSize (a • D.basePoint))⁻¹ ^ σ (s + 5) := by
    simpa [isBigOWith_top, abs_of_nonneg, Embedding.pureSize, add_nonneg, product] using
      (hH.growth.mul (R.slash_one_isBigO (q := σ (s + 5)) (k := m) (by omega))).exists_nonneg
  -- So the sums over an orbit are bounded, and the series is a form for the trivial group.
  obtain ⟨C, sum_le⟩ := R.exists_sum_inv_pow_le hT size le
  refine form.tsum_slash hT (isAutomorphicForm_tsum (fun t => form.slash _) (C := K * C) ?_)
  intro a S
  grw [← sum_le _ (realAut_smul_mem a basePoint_mem) S, Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ => by
    simpa [slash_slash basePoint_mem, mul_smul] using decay (toRealAut t.1.1 * a)

end ThetaModel

end GradedShimuraDatum
