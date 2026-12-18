import Lib.Analysis.TensorPowerTrick
import Lib.Complex.Germ.Puiseux
import Lib.Complex.Holomorphic.Extension
import Lib.Complex.Uniformization.Curve
import Lib.Complex.Uniformization.Plane
import Lib.Curve.Weierstrass.Extension
import Lib.Curve.Weierstrass.Series
import Lib.Valuation.AbsoluteValue.NormedAlgClosed

/-!
# Convergent expansions at a point of a curve

This file provides analytic coordinate discs about a point of a complex algebraic curve, in which
the functions on the curve are the sums of their Laurent series. Let `L` be a function field over
`ℂ` and `x` a place with a uniformiser `t`. A *parametrisation* (`IsParametrization`) is a Laurent
expansion `κ` at `x`, in a parameter `s = t + ⋯`, that converges on the punctured unit disc for all
functions regular off `x`, together with the map `F` to the curve given by the sums. We write
`s = exp (2 π i z)`, the *nome* of `z ∈ ℍ`, and read `F` as a map of period one on the half plane,
so that the circles about zero are the lines `im z = η`.

Let `c = t ^ (-q) + ⋯` and `a = t ^ (-k) + ⋯` be regular off `x`, with `q` and `k` coprime
(`IsWeierstrassPair`). If `ρ` is large compared with the coefficients of their equation, there is a
parametrisation, in a parameter `s = ρ t + ⋯`, along which `‖c‖ = (ρ / ‖s‖) ^ q`
(`exists_isParametrization_mapsTo`): the series of `a` converges by Cauchy's majorants, and all
others follow by Euler's lemma on the different. At a point outside the image the value of a
function is a residue at `x`, by the residue theorem (`exists_apply_eq_coeff`). Cauchy's inequality
for the powers of the function then gives the maximum principle outside the image of a disc about
zero (`norm_le_of_circle`). It bounds the growth of the functions at a cusp of a covering
(`IsParametrization.of_comp`), and shows that an embedded disc omits infinitely many points
(`IsEmbeddedDisc.infinite_compl_range`). `Uniformization.Cusp` uses this for the `q`-expansions at a
cusp, `Uniformization.Radius` for embedded discs.
-/

open Complex ComplexPoint Filter LaurentSeries Metric Modular Set Topology Weierstrass
open UpperHalfPlane hiding I im re
open Function.Periodic (qParam)
open scoped ContDiff LaurentSeries Manifold Real

/-- A function with a `q`-expansion is bounded on each horizontal line. -/
theorem Modular.HasQExpansion.exists_forall_norm_le {f : ℍ → ℂ} {φ} (hf : HasQExpansion 1 f φ)
    (w : ℍ) : ∃ M, ∀ z : ℍ, z.im = w.im → ‖f z‖ ≤ M :=
  ⟨_, fun z same ↦ (hf z).norm_le_of_bounded (hf w).summable.norm.hasSum
    (by simp [Function.Periodic.norm_qParam, same])⟩

/-- A function with a `q`-expansion other than zero has a finite order at each point. -/
theorem Modular.QSeriesFunction.orderAt_ne_top {G : QSeriesFunction 1} (ne : G.series ≠ 0)
    (z : ℍ) : orderAt G z ≠ ⊤ := fun top ↦
  ne (G.hasQExpansion.eq_zero_iff.1 (eq_zero_of_frequently G.mdifferentiable
    ((orderAt_eq_top.1 top).filter_mono nhdsWithin_le_nhds).frequently))

/-- Let `F τ : A → ℂ` be `k`-algebra homomorphisms indexed by the upper half plane. If each function
`τ ↦ F τ a` is the sum of a Laurent series in `q = exp (2πiτ)`, then the map from `a` to this
series is a `k`-algebra homomorphism. -/
theorem Modular.exists_algHom_hasQExpansion {k A : Type*} [CommRing k] [CommRing A] [Algebra k ℂ]
    [Algebra k A] {F : ℍ → A →ₐ[k] ℂ} (expands : ∀ a, ∃ φ, HasQExpansion 1 (F · a) φ) :
    ∃ ψ : A →ₐ[k] ℂ⸨X⸩, ∀ a, HasQExpansion 1 (F · a) (ψ a) := by
  choose φ hφ using expands
  let sum : A →+* QSeriesFunction 1 :=
    { toFun a := (hφ a).toQSeriesFunction
      map_one' := by ext; simp
      map_zero' := by ext; simp
      map_mul' _ _ := by ext; simp
      map_add' _ _ := by ext; simp }
  refine ⟨⟨QSeriesFunction.series.comp sum, fun c ↦ (hφ _).unique ?_⟩, hφ⟩
  simpa [algebraMap_eq_hahnSeriesC] using hasQExpansion_const (algebraMap k ℂ c)

namespace LaurentSeries

variable {φ δ : ℂ⸨X⸩}

/-- The series `φ` converges on the punctured unit disc if it has no pole there: for each point it
is a quotient `H / G` of convergent series such that `H` vanishes at this point to at least the
order of `G`. -/
theorem mem_convergent_of_forall_exists_orderAt_le (quotients : ∀ z : ℍ, ∃ G H : QSeriesFunction 1,
    G.series ≠ 0 ∧ H.series = G.series * φ ∧ orderAt G z ≤ orderAt H z) : φ ∈ convergent 1 := by
  -- The difference of the orders does not depend on the quotient. So `G i` divides `H i`.
  choose G H ne eq le using quotients
  have order (z) : orderAt (G .I) z ≤ orderAt (H .I) z := by
    have cross : G z * H .I = G .I * H z := QSeriesFunction.series_injective (by simp [eq]; ring)
    have sum : orderAt (G z) z + orderAt (H .I) z = orderAt (G .I) z + orderAt (H z) z := by
      simpa [orderAt_mul, QSeriesFunction.mdifferentiable] using congr(orderAt ($cross :) z)
    grw [← ENat.add_le_add_iff_left (QSeriesFunction.orderAt_ne_top (ne z) z), sum, ← le, add_comm]
  obtain ⟨K, product⟩ := QSeriesFunction.dvd_of_orderAt_le (ne .I) order
  obtain rfl : K.series = φ := by simpa [product, ne] using eq .I
  exact K.hasQExpansion.mem_convergent

/-- If, for one series `δ ≠ 0`, all the series `δ φ ^ n` converge on the punctured unit disc, then
so does `φ`. -/
theorem mem_convergent_of_mul_pow_mem (ne : δ ≠ 0) (mem : ∀ n : ℕ, δ * φ ^ n ∈ convergent 1) :
    φ ∈ convergent 1 := by
  obtain rfl | φ_ne := eq_or_ne φ 0
  · exact zero_mem _
  -- At a given point take the sum `H n` of the least order, and write `φ = H (n + 1) / H n`.
  let H (n : ℕ) : QSeriesFunction 1 := (hasQExpansion_eval (mem n)).toQSeriesFunction
  refine mem_convergent_of_forall_exists_orderAt_le fun z ↦ ?_
  let n := Function.argmin fun n ↦ orderAt (H n) z
  exact ⟨H n, H (n + 1), by simp [H, ne, φ_ne], by simp [H, pow_succ, mul_assoc],
    Function.argmin_le (fun n ↦ orderAt (H n) z) _⟩

/-- A series with bounded coefficients converges on the punctured unit disc. -/
theorem mem_convergent_of_norm_coeff_le {C : ℝ} (le : ∀ n, ‖φ.coeff n‖ ≤ C) : φ ∈ convergent 1 := by
  -- From the order `m` on, the terms are bounded by those of a geometric series.
  intro s hs
  let m := φ.order
  have bound (n : ℕ) : ‖φ.coeff (m + n) * s ^ (m + n)‖ ≤ C * ‖s ^ m‖ * ‖s‖ ^ n := by
    grw [zpow_add₀ hs.2, norm_mul, norm_mul, le, zpow_natCast, norm_pow, mul_assoc]
  have geometric := summable_geometric_of_lt_one (norm_nonneg s) (mem_ball_zero_iff.1 hs.1)
  exact ((hasSum_coeff_mul_zpow_iff_nat (startsWith_order φ).le).2
    ((geometric.mul_left _).of_norm_bounded bound).hasSum).summable

end LaurentSeries

namespace Curve.Place

variable {L : Type} [Field L] [Algebra ℂ L] [IsFunctionField ℂ L] {x : Place ℂ L} {t : L}
  {κ κ' : L →ₐ[ℂ] ℂ⸨X⸩} {F : ℍ → x.AffinePoint} {c a : x.affineRing} {Y : Set x.AffinePoint}
  {q k : ℕ} {e : Term q k → ℂ} {μ : ℂ}

/-- **One pole determines an expansion.** Let `χ` embed the functions without a pole off `x` in the
Laurent series. If one series `χ c` has a pole, of no higher order than that of `c` at `x`, then `χ`
is the Laurent expansion at `x` in a parameter `μ t + ⋯`, for some number `μ`. -/
theorem exists_isExpansionAlong_of_order_neg (ht : x.ord t = 1) {χ : x.affineRing →ₐ[ℂ] ℂ⸨X⸩}
    (injective : Function.Injective χ) (pole : (χ c).order < 0) (le : x.ord c ≤ (χ c).order) :
    ∃ (μ : ℂ) (κ : _), x.IsExpansionAlong (μ • t) κ ∧ ∀ a : x.affineRing, κ a = χ a := by
  -- Extend `χ` to the function field. There the order of series is a valuation `v`. It is a pole of
  -- `c`, so it has the same ring as `x`.
  let κ : L →ₐ[ℂ] ℂ⸨X⸩ := IsFractionRing.liftAlgHom injective
  have extends_χ (a : x.affineRing) : κ a = χ a := IsFractionRing.lift_algebraMap injective a
  obtain ⟨Q, hQ⟩ := exists_isExpansionAlong_of_startsWith (j := .id ℂ _) (startsWith_single 1 1)
  let v := Q.1.comap κ.toRingHom
  have order (f) : (κ f).order = v.ord f := hQ.order_map _
  rw [← extends_χ, order] at pole le
  have equiv : v.IsEquiv x.1 := isEquiv_comap_of_pole (fun _ ↦ by simp [Q.algebraMap_mem_ring]) c.2
    (Q.one_lt_valuation_iff.2 pole)
  -- By the bound for `c` the two valuations are equal.
  have same : x.1 = v := equiv.symm.eq_of_ord_neg ht (le.trans_lt pole) le
  have one : v.ord t = 1 := by rwa [← same]
  obtain ⟨μ, start : (κ (μ • t)).StartsWith 1 1⟩ :=
    exists_startsWith_smul (by simpa using v.ne_zero_of_ord_eq_one one) ((order t).trans one)
  exact ⟨μ, κ, ⟨fun f ↦ (hQ.valuation_map _).trans congr($same.symm f), start⟩, extends_χ⟩

variable (t κ F) in
/-- An analytic disc about `x` given by power series: the expansion `κ` at `x`, in a parameter
`s = t + ⋯`, converges on the punctured unit disc for all functions regular off `x`, and `F z` is
the point of the curve given by the sums at `s = exp (2 π i z)`. An example is the
`q`-parametrisation of a modular curve at a cusp. -/
structure IsParametrization : Prop extends x.IsExpansionAlong t κ where
  /-- The value of `a` at `F z` is the sum of `κ a`. -/
  hasQExpansion (a : x.affineRing) : HasQExpansion 1 (F · a) (κ a)

variable (t κ F) in
/-- An embedded disc about `x` with the coordinate `s = t + ⋯`, the complex counterpart of a residue
disc: a parametrisation that takes distinct circles about zero to disjoint sets. This is all that is
used of injectivity on the punctured unit disc. -/
structure IsEmbeddedDisc : Prop extends IsParametrization t κ F where
  /-- The point `F z` determines the modulus of `s = exp (2 π i z)`. -/
  im_eq ⦃z w : ℍ⦄ : F z = F w → z.im = w.im

/-- The set `Y` contains an embedded unit disc about `x` with the coordinate `t + ⋯`. -/
abbrev ContainsDisc (Y : Set x.AffinePoint) (t : L) : Prop :=
  ∃ F κ, IsEmbeddedDisc t κ F ∧ range F ⊆ Y

omit [IsFunctionField ℂ L] in
/-- In an embedded disc the points on or outside a circle about zero are not points inside it. -/
theorem IsEmbeddedDisc.notMem_image (hF : IsEmbeddedDisc t κ F) {η} {z : ℍ} (low : z.im ≤ η) :
    F z ∉ F '' {z | η < z.im} :=
  fun ⟨_, high, eq⟩ ↦ (low.trans_lt high).ne' (hF.im_eq eq)

/-- Let `c` and `a` be regular off `x`, with coprime pole orders, and let `e` list the coefficients
of their equation; the uniformiser `t'` that normalises them is arbitrary. If the expansions of `c`
and `a` converge on the punctured unit disc, then so do those of all functions regular off `x`, and
their sums define a parametrisation. -/
theorem IsWeierstrassPair.exists_isParametrization {t'} (h : x.IsWeierstrassPair t' c a e)
    (hκ : x.IsExpansionAlong t κ) (fst : κ c ∈ convergent 1) (snd : κ a ∈ convergent 1) :
    ∃ F : ℍ → x.AffinePoint, IsParametrization t κ F := by
  -- By Euler's lemma the different is a common denominator of the powers of a function.
  let j := κ.comp x.affineRing.val
  have ne : j (different e c a) ≠ 0 := by simpa [j] using h.different_ne_zero
  have converges (b) : j b ∈ convergent 1 := mem_convergent_of_mul_pow_mem ne fun n ↦ by
    simpa using h.different_mul_mem (T := (convergent 1).comap j) fst snd (b ^ n)
  exact ⟨fun z ↦ (evalHom z.nome_mem_puncturedDisc).comp (j.codRestrict _ converges), hκ,
    fun b ↦ hasQExpansion_eval (converges b)⟩

namespace IsParametrization

variable (hF : IsParametrization t κ F)
include hF

/-- A parametrisation is holomorphic. -/
theorem contMDiff : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F :=
  contMDiff_of_apply (hF.hasQExpansion · |>.mdifferentiable.contMDiff)

omit [IsFunctionField ℂ L] in
/-- The sum of the expansion of `a` at `s = exp (2 π i z)` is the value of `a` at the point
`F z`. -/
theorem eval_nome (a : x.affineRing) (z : ℍ) : (κ a).eval z.nome = F z a :=
  (hF.hasQExpansion a).eval_qParam z

omit [IsFunctionField ℂ L] in
/-- Near the centre of the disc each function is asymptotic to the first term of its expansion. -/
theorem tendsto_zpow_mul (a : x.affineRing) : Tendsto (fun z ↦ z.nome ^ (-(κ a).order) * F z a)
    atImInfty (𝓝 ((κ a).coeff (κ a).order)) :=
  (hF.hasQExpansion a).tendsto_zpow_mul (startsWith_order _)

omit [IsFunctionField ℂ L] in
/-- A function with a pole at `x` tends to infinity at the centre of the disc. -/
theorem tendsto_apply_cocompact (pole : 1 < x.1 c) : Tendsto (F · c) atImInfty (cocompact ℂ) := by
  -- It is about `b s ^ n` with `b ≠ 0` and `n < 0`.
  rw [one_lt_valuation_iff, ← hF.order_map] at pole
  set n := (κ c).order
  have ne : (κ c).coeff n ≠ 0 := by simpa [n] using fun zero ↦ by simp [n, zero] at pole
  have power : Tendsto (fun z : ℍ ↦ ‖z.nome ^ n‖) atImInfty atTop :=
    tendsto_norm_cobounded_atTop.comp ((tendsto_zpow_nhdsNE_zero_cobounded pole).comp tendsto_nome)
  have product : Tendsto (fun z ↦ ‖z.nome ^ n‖ * ‖z.nome ^ (-n) * F z c‖) atImInfty atTop :=
    power.atTop_mul_pos (norm_pos_iff.2 ne) (hF.tendsto_zpow_mul c).norm
  rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  simpa [zpow_ne_zero] using product

/-- For a parametrisation, `F z` tends to `x` as `im z → ∞`: it leaves each compact subset of the
curve without `x`. -/
theorem tendsto_cocompact : Tendsto F atImInfty (cocompact _) :=
  have ⟨c, regular, _, pole⟩ := x.exists_isSeparating_mem_affineRing
  (tendsto_comap_iff.2 (hF.tendsto_apply_cocompact (c := ⟨c, regular⟩) pole)).mono_right
    (comap_cocompact_le (continuous_apply _))

/-- A parametrisation leaves each point, so it is not constant. -/
theorem not_isConst : ¬F.IsConst :=
  have ⟨_, ne⟩ :=
    (hF.tendsto_cocompact.eventually (isCompact_singleton (x := F .I)).compl_mem_cocompact).exists
  Function.not_isConst_of_apply_ne ne

/-- A parametrisation is not constant, so it is open. -/
theorem isOpenMap : IsOpenMap F := hF.contMDiff.isOpenMap hF.not_isConst

/-- A parametrisation with values in `Y` is a puncture of `Y`. -/
theorem isPuncturedDiscIn (mem : ∀ z, F z ∈ Y) : IsPuncturedDiscIn Y F :=
  ⟨hF.contMDiff, fun z ↦ AlgHom.ext (by simp [← hF.eval_nome]), mem,
    fun hK _ ↦ hF.tendsto_cocompact hK.compl_mem_cocompact⟩

end IsParametrization

/-- **The disc of a small equation.** Let `c` have a pole of order `q`, and let the moduli of the
coefficients `e` of the Weierstrass equation of `(c, a)` add up to at most `1 / 9`. Then the
expansions at `x` in the parameter `s = t + ⋯` with `c = s ^ (-q)` converge on the punctured unit
disc, and their sums at `s = exp (2 π i z)`, the nome of `z`, parametrise the curve near `x`. -/
theorem IsWeierstrassPair.exists_isParametrization_of_small (h : x.IsWeierstrassPair t c a e)
    (small : 9 * ∑ p, ‖e p‖ ≤ 1) :
    ∃ κ F, IsParametrization t κ F ∧ ∀ z, F z c = z.nome ^ (-q : ℤ) := by
  -- By Cauchy's majorants the series of `a` has bounded coefficients, so it converges.
  obtain ⟨κ, along, fst⟩ := h.exists_isExpansionAlong_single (by simp [h.pos_fst.ne'])
  obtain ⟨-, monic, solves⟩ := h.series along
  rw [fst] at solves
  have bounded : ∀ m, ‖(κ a).coeff m‖ ≤ 1 :=
    norm_coeff_root_le_one h.pos_fst (Complex.norm_natCast _) small monic solves
  obtain ⟨F, hF⟩ := h.exists_isParametrization along
    (fst ▸ (hasQExpansion_single (N := 1) _ _).mem_convergent)
    (mem_convergent_of_norm_coeff_le bounded)
  exact ⟨κ, F, hF, fun z ↦ by simp [← hF.eval_nome, fst]⟩

/-- **The disc of a Weierstrass equation.** Let `c = t ^ (-q) + ⋯` at `x`. Let `ρ ≥ 1` be at least
nine times the sum of the moduli of the coefficients of the equation of `(c, a)`, so that the
equation becomes small for the uniformiser `ρ t`, and let the set `Y` contain the points with
`‖c‖ > ρ`. Then there is a parametrisation with values in `Y`, in a parameter `s = ρ t + ⋯`, along
which `‖c‖ = (ρ / ‖s‖) ^ q`. -/
theorem IsWeierstrassPair.exists_isParametrization_mapsTo (h : x.IsWeierstrassPair t c a e) {ρ : ℝ}
    (one_le : 1 ≤ ρ) (small : 9 * ∑ p, ‖e p‖ ≤ ρ) (outside : ∀ P ∉ Y, ‖P c‖ ≤ ρ) :
    ∃ κ F, IsParametrization ((ρ : ℂ) • t) κ F ∧ (∀ z, F z ∈ Y) ∧
      ∀ z, ‖F z c‖ = (ρ / ‖z.nome‖) ^ q := by
  -- For the uniformiser `ρ t` the functions `c / ρ ^ q` and `a / ρ ^ k` have a small equation.
  have pos : 0 < ρ := by positivity
  let μ : ℂ := (ρ : ℂ)⁻¹
  have ne : μ ≠ 0 := by simpa [μ] using pos.ne'
  have pair : x.IsWeierstrassPair (μ⁻¹ • t) (μ ^ q • c : x.affineRing) (μ ^ k • a : x.affineRing)
      fun p ↦ μ ^ p.weight * e p := h.smul ne
  have le (p : Term q k) : ‖μ ^ p.weight‖ ≤ ρ⁻¹ := by
    simpa [μ, abs_of_pos pos] using inv_anti₀ pos (le_self_pow₀ one_le p.weight_pos.ne')
  obtain ⟨κ, F, hF, fst⟩ := pair.exists_isParametrization_of_small <| by
    grw [norm_mul_le, le, ← Finset.mul_sum, mul_left_comm, small, inv_mul_cancel₀ pos.ne']
  have value (z) : ‖F z c‖ = (ρ / ‖z.nome‖) ^ q := by
    simpa [μ, abs_of_pos pos, inv_mul_eq_iff_eq_mul₀, pos.ne', div_eq_mul_inv, mul_pow]
      using congr(‖$(fst z)‖)
  -- On the disc `‖c‖ > ρ`, so its points lie in `Y`.
  refine ⟨κ, F, by simpa [μ] using hF, fun z ↦ by_contra fun off ↦ (outside _ off).not_gt ?_, value⟩
  have large : ρ < ρ / ‖z.nome‖ := by
    simpa [lt_div_iff₀, pos] using z.nome_mem_puncturedDisc.1
  exact value z ▸ large.trans_le (le_self_pow₀ (one_le.trans large.le) h.pos_fst.ne')

/-- A set `Y` of points other than `x` with a compact complement contains some analytic disc `F`
about `x` (`IsParametrization`), with some parameter `t + ⋯` and expansion `κ`. -/
theorem exists_isParametrization_mem (hY : IsCompact Yᶜ) :
    ∃ t κ F, IsParametrization t κ F ∧ ∀ z, F z ∈ Y := by
  -- Take the disc of an equation, for a large bound `ρ` of `‖c‖` outside `Y`.
  obtain ⟨_, _, c, a, e, pair⟩ := exists_isWeierstrassPair x.deg_eq_one x.ord_uniformizer
  lift c to x.affineRing using pair.isMonic_fst.regular
  lift a to x.affineRing using pair.isMonic_snd.regular
  obtain ⟨M, le : ∀ P ∉ Y, ‖P c‖ ≤ M⟩ :=
    hY.exists_bound_of_continuousOn (ComplexPoint.continuous_apply c).continuousOn
  obtain ⟨ρ, one_le, small, large⟩ : ∃ ρ : ℝ, 1 ≤ ρ ∧ 9 * ∑ p, ‖e p‖ ≤ ρ ∧ M ≤ ρ :=
    ⟨max 1 (max (9 * ∑ p, ‖e p‖) M), by simp⟩
  obtain ⟨κ, F, hF, mem, -⟩ :=
    pair.exists_isParametrization_mapsTo one_le small (le · · |>.trans large)
  exact ⟨_, κ, F, hF, mem⟩

/-! ### Cauchy's formula and the maximum principle -/

/-- **Cauchy's kernel** on a curve. For a place `Q ≠ x` there is a differential `α` without poles
off `Q` and `x` such that the value at `Q` of each function `a`, regular off `x`, is the residue of
`a α` at `x`. On the line it is `dv / (Q - v)`. -/
theorem exists_value_eq_res {Q : Place ℂ L} (Q_ne : Q ≠ x) :
    ∃ α : Ω[L⁄ℂ], (∀ R ≠ x, R ≠ Q → 0 ≤ R.ordForm α) ∧
      ∀ a : x.affineRing, Q.value a = x.res (a.1 • α) := by
  -- Take a uniformiser `v` at `Q` and a function `φ` with the polar part `-1 / v` there, both
  -- without other poles off `x`.
  obtain ⟨v, hv, zero : Q.ord v = 1⟩ := exists_mem_affineRing_ord_eq_one Q_ne
  let polar := -v⁻¹ • Repartition.oneOn {Q}
  obtain ⟨φ, close⟩ := strong_approximation polar 0 x
  have regular {R} (ne : R ≠ x) (a : x.affineRing) :
      0 ≤ R.ordForm (a.1 • (φ - polar.1 R) • diff ℂ v) :=
    R.le_ordForm_smul (a.2 R ne) le_rfl <|
      R.le_ordForm_smul (close R ne) le_rfl (R.ordForm_diff_nonneg (hv R ne))
  refine ⟨φ • diff ℂ v, fun R ne_x ne_Q ↦ ?_, fun a ↦ ?_⟩
  · simpa [polar, ne_Q] using regular ne_x 1
  -- The residue of `η = a φ dv` at `Q` is that of `-a dv / v`, and those at `Q` and `x` add up to
  -- zero.
  set η := a.1 • φ • diff ℂ v
  have at_Q : Q.res η + Q.value a = 0 := by
    simpa [polar, add_smul, res_smul_inv_smul_diff (a.2 Q Q_ne), zero] using
      res_eq_zero_of_ordForm_nonneg (regular Q_ne a)
  have others (R) (off : R ∉ ({Q, x} : Set _)) : R.res η = 0 := by
    simpa [polar, (not_or.1 off).1] using res_eq_zero_of_ordForm_nonneg (regular (not_or.1 off).2 a)
  have sum : Q.res η + x.res η = 0 := by
    rw [← finsum_mem_pair Q_ne (f := (·.res η)), finsum_mem_def,
      indicator_eq_self.2 (Function.support_subset_iff'.2 others), finsum_res_eq_zero]
  linear_combination at_Q - sum

namespace IsParametrization

variable (hF : IsParametrization t κ F)
include hF

/-- The expansion of a differential converges on the punctured unit disc if the differential has no
pole at the places `Q` of the points in the image of the disc. -/
theorem expandForm_mem_convergent {η : Ω[L⁄ℂ]}
    (regular : ∀ Q ne, character ⟨Q, ne⟩ ∈ range F → 0 ≤ Q.ordForm η) :
    expandForm κ η ∈ convergent 1 := by
  -- Near each `z` write the expansion as a quotient by that of a function `s` without poles off
  -- `x`. The sum of the denominator does not vanish at `z` if `s` does not at `F z`.
  refine mem_convergent_of_forall_exists_orderAt_le fun z ↦ ?_
  suffices ∃ s : x.affineRing, F z s ≠ 0 ∧ κ s * expandForm κ η ∈ convergent 1 by
    obtain ⟨s, value_ne, product⟩ := this
    have s_ne : s ≠ 0 := fun zero ↦ by simp [zero] at value_ne
    have order : orderAt (F · s) z = 0 := orderAt_of_ne_zero value_ne
    exact ⟨(hF.hasQExpansion s).toQSeriesFunction, (hasQExpansion_eval product).toQSeriesFunction,
      by simpa, rfl, by simp [order]⟩
  -- Let `v` be a uniformiser at the place `Q` of `F z`. Then `η = φ dv` with `φ` regular at `Q`.
  obtain ⟨⟨Q, Q_ne : Q ≠ x⟩, eq⟩ := character_surjective (F z)
  obtain ⟨v, hv, ord_eq : Q.ord v = 1⟩ := exists_mem_affineRing_ord_eq_one Q_ne
  have dv_ne := Q.diff_ne_zero_of_ord_eq_one ord_eq
  obtain ⟨φ, rfl⟩ := exists_smul_eq_of_ne_zero dv_ne η
  have φ_regular : Q.1 φ ≤ 1 := by
    simpa [Q.ordForm_smul_nonneg_iff dv_ne, Q.ordForm_diff_of_ord_eq_one ord_eq]
      using regular Q Q_ne ⟨z, eq.symm⟩
  -- Take a unit `s` at `Q` that clears the poles of `φ` off `x`.
  obtain ⟨s, hs, unit, cleared : s * φ ∈ x.affineRing⟩ :=
    (x.coe_localAt_affineRing Q_ne).ge φ_regular
  replace unit : Q.1 s = 1 := Q.1.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.2 unit
  have value : F z ⟨s, hs⟩ = Q.value s := congr($eq.symm ⟨s, hs⟩)
  refine ⟨⟨s, hs⟩, value.trans_ne (Q.value_ne_zero Q.deg_eq_one unit), ?_⟩
  have converges {a} (ha : a ∈ x.affineRing) : κ a ∈ convergent 1 :=
    (hF.hasQExpansion ⟨a, ha⟩).mem_convergent
  have product : κ s * expandForm κ (φ • diff ℂ v) = κ (s * φ) * derivative ℂ (κ v) := by
    simp [mul_assoc, -derivative_apply]
  rw [product]
  exact mul_mem (converges cleared) (derivative_mem_convergent (converges hv))

/-- **Cauchy's formula.** Let the point `P` lie outside the image of the disc. The value at `P` of
each function `a` is the residue at zero of `a χ ds`, for one convergent series `χ`. -/
theorem exists_apply_eq_coeff {P} (hP : P ∉ range F) :
    ∃ χ ∈ convergent 1, ∀ a : x.affineRing, P a = (κ a * χ).coeff (-1) := by
  -- Expand Cauchy's kernel of the place `Q` of `P`, which has no pole on the disc.
  obtain ⟨⟨Q, Q_ne⟩, rfl⟩ := character_surjective P
  obtain ⟨α, no_pole, residue⟩ := exists_value_eq_res Q_ne
  refine ⟨expandForm κ α, hF.expandForm_mem_convergent fun R ne_x mem ↦
    no_pole R ne_x fun eq ↦ hP (eq ▸ mem), fun a ↦ (residue a).trans ?_⟩
  simp [res_eq_coeff hF.toIsExpansionAlong]

/-- If the function `a` has modulus at most `M` on the image of a circle about zero, then also at
each point outside the image of the unit disc. -/
theorem norm_le_of_notMem_range {w : ℍ} {M : ℝ} (le : ∀ z : ℍ, z.im = w.im → ‖F z a‖ ≤ M)
    {P} (hP : P ∉ range F) : ‖P a‖ ≤ M := by
  -- Cauchy's inequality bounds the residue `(P a)ⁿ` of `aⁿ χ ds` by a multiple of `Mⁿ`.
  obtain ⟨χ, converges, cauchy⟩ := hF.exists_apply_eq_coeff hP
  have hχ := hasQExpansion_eval (N := 1) converges
  obtain ⟨C, hC⟩ := hχ.exists_forall_norm_le w
  have nonneg : 0 ≤ M := (norm_nonneg _).trans (le w rfl)
  have power (n : ℕ) : ‖P (a ^ n) * w.nome ^ (-1 : ℤ)‖ ≤ M ^ n * C := by
    simpa only [cauchy] using! ((hF.hasQExpansion (a ^ n)).mul hχ).norm_coeff_mul_le
      (fun z hz ↦ by grw [Pi.mul_apply, norm_mul, map_pow, norm_pow, le z hz, hC z hz]) (-1)
  -- The constant disappears on taking roots.
  refine le_of_forall_pow_le_pow_mul_exp (c := .log (C * ‖w.nome‖)) (d := 0) nonneg
    fun (n : ℕ) _ ↦ ?_
  calc ‖P a‖ ^ n = ‖P (a ^ n) * w.nome ^ (-1 : ℤ)‖ * ‖w.nome‖ := by simp
    _ ≤ M ^ n * (C * ‖w.nome‖) := by grw [power, mul_assoc]
    _ ≤ _ := by grw [zero_mul, add_zero, ← Real.le_exp_log]

omit [IsFunctionField ℂ L] in
/-- A parametrisation stays one after a rotation or a restriction to a smaller disc, that is, after
a self-map `v` of the half plane that multiplies the nome by a number `ζ`. -/
theorem comp_mul {ζ : ℂ} {v : ℍ → ℍ} (nome_eq : ∀ z, (v z).nome = ζ * z.nome) :
    ∃ κ', IsParametrization (ζ⁻¹ • t) κ' (F ∘ v) :=
  have ne : ζ ≠ 0 := fun zero ↦ by simpa [zero] using nome_eq .I
  ⟨(rescale (.mk0 ζ ne)).comp κ, hF.rescale_comp (.mk0 ζ ne),
    fun a ↦ (hF.hasQExpansion a).comp_of_qParam_eq nome_eq⟩

omit hF in
/-- The map determines the tangent vector. Let `v` multiply the nome by `ζ`. If `F` and `F ∘ v`
are parametrisations in parameters `μ t + ⋯` and `ν t + ⋯`, then `μ = ζ ν`. -/
theorem scale_eq {ν ζ : ℂ} {v : ℍ → ℍ} (nome_eq : ∀ z, (v z).nome = ζ * z.nome)
    (hF : IsParametrization (μ • t) κ F) (hF' : IsParametrization (ν • t) κ' (F ∘ v)) :
    μ = ζ * ν := by
  obtain ⟨ι, hι⟩ := hF.comp_mul nome_eq
  obtain rfl : ι = κ' := AlgHom.toRingHom_injective <| IsFractionRing.ringHom_ext
    fun a : x.affineRing ↦ (hι.hasQExpansion a).unique (hF'.hasQExpansion a)
  -- Both `μ / ζ` and `ν` are inverse to the first coefficient of `ι t`.
  have fst : ζ⁻¹ * (μ * (ι t).coeff 1) = 1 := by simpa [algHom_smul] using hι.startsWith.coeff_eq
  have snd : ν * (ι t).coeff 1 = 1 := by simpa [algHom_smul] using hF'.startsWith.coeff_eq
  grind

/-- **The maximum principle.** Let the function `a`, regular off `x`, have modulus at most `M` on
the image under `F` of a circle about zero. Then `‖a‖ ≤ M` at each point other than `x` outside the
image of a larger disc. -/
theorem norm_le_of_circle {u w : ℍ} (above : u.im < w.im) {M : ℝ}
    (le : ∀ z : ℍ, z.im = w.im → ‖F z a‖ ≤ M)
    {P} (hP : P ∉ F '' {z | u.im < z.im}) : ‖P a‖ ≤ M := by
  -- Restrict `F` to the disc that misses `P`, where the circle passes through `w - u`.
  obtain ⟨κ', restricted⟩ := hF.comp_mul u.nome_shift
  exact restricted.norm_le_of_notMem_range (w := ⟨w - u, sub_pos.2 above⟩)
    (fun z hz ↦ le _ (by simp [hz])) fun ⟨z, eq⟩ ↦ hP ⟨_, by simp [z.im_pos], eq⟩

/-- The maximum principle with a weight. The points `z` above `u` form the disc of radius
`‖u.nome‖` in the coordinate `z.nome`. If `‖z.nome ^ n * a‖ ≤ M` on this disc, then
`‖u.nome ^ n * a‖ ≤ M` at the points of the curve outside its image. -/
theorem norm_zpow_mul_le {u : ℍ} {n : ℤ} {M : ℝ}
    (le : ∀ z : ℍ, u.im < z.im → ‖z.nome ^ n * F z a‖ ≤ M) {P} (hP : P ∉ F '' {z | u.im < z.im}) :
    ‖u.nome ^ n * P a‖ ≤ M := by
  -- This holds for each circle inside the disc in place of its boundary, so also in the limit.
  have inner (w : ℍ) (above : u.im < w.im) : ‖w.nome ^ n * P a‖ ≤ M := by
    simpa using hF.norm_le_of_circle (a := w.nome ^ n • a) above
      (fun z same ↦ by simpa [norm_nome, same] using le z (above.trans_eq same.symm)) hP
  have boundary : u ∈ closure {w : ℍ | u.im < w.im} :=
    isOpenMap_im.preimage_closure_subset_closure_preimage (s := Ioi u.im) (by simp)
  have continuous : Continuous fun w : ℍ ↦ ‖w.nome ^ n * P a‖ :=
    ((contMDiff_nome.continuous.zpow₀ n (by simp)).mul_const _).norm
  exact le_on_closure (s := {w : ℍ | u.im < w.im}) inner continuous.continuousOn
    continuousOn_const boundary

omit hF in
/-- **Expansions at a cusp.** Let `F` be holomorphic with the period one, and let the points of a
fibre above the height one lie on one horizontal line, as at a cusp of a covering. Let `F ∘ φ` be an
analytic disc about `x` (`IsParametrization`), where `im (φ w) ≥ im w`. Then `F` is such a disc too:
the functions have `q`-expansions along `F`, with `q = μ t + ⋯` for a given uniformiser `t` and some
number `μ`. -/
theorem of_comp {t' φ} (hd : IsParametrization t' κ (F ∘ φ)) (above : ∀ w, w.im ≤ (φ w).im)
    (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F) (periodic : ∀ z, F ((1 : ℝ) +ᵥ z) = F z)
    (level : ∀ ⦃z z'⦄, F z = F z' → 1 < z.im → 1 < z'.im → z.im = z'.im) (ht : x.ord t = 1) :
    ∃ (μ : ℂ) (κ' : _), IsParametrization (μ • t) κ' F := by
  -- For high `z` the point `F z` lies off the disc `im w > im z` of `F ∘ φ`. So by the maximum
  -- principle the functions have expansions `ψ a` along `F`, with poles of no higher orders.
  have off {z} (high : 1 < z.im) : F z ∉ F ∘ φ '' {w | z.im < w.im} := fun ⟨w, lt, eq⟩ ↦
    have higher : z.im < (φ w).im := lt.trans_le (above w)
    higher.ne' (level eq (high.trans higher) high)
  have growth (a : x.affineRing) : IsBoundedAtImInfty fun z ↦ z.nome ^ (-(κ a).order) * F z a := by
    obtain ⟨M, A, le⟩ := isBoundedAtImInfty_iff.1 ((hd.tendsto_zpow_mul a).isBigO_one ℝ)
    refine .of_bound M ?_
    filter_upwards [tendsto_comap.eventually_ge_atTop A, tendsto_comap.eventually_gt_atTop 1]
      with z ge high
    simpa using hd.norm_zpow_mul_le (fun w lt ↦ le w (ge.trans lt.le)) (off high)
  choose ψ hψ order using fun a ↦
    exists_hasQExpansion (((contMDiff_apply a).comp hF).mdifferentiable (by simp))
      (by simp [periodic]) (growth a)
  -- They define an embedding `χ`, as only zero vanishes along `F ∘ φ`.
  obtain ⟨χ, hχ : ∀ a, HasQExpansion 1 (F · a) (χ a)⟩ := exists_algHom_hasQExpansion (⟨_, hψ ·⟩)
  obtain rfl : χ = ψ := funext fun a ↦ (hχ a).unique (hψ a)
  have injective : Function.Injective χ := (injective_iff_map_eq_zero χ).2 fun a zero ↦ by
    have vanishes : (F · a) = 0 := (hχ a).eq_zero_iff.2 zero
    simpa using (hd.hasQExpansion a).eq_zero_iff.1 congr($vanishes ∘ φ)
  -- A function `c` with a pole at `x` has no limit along `F ∘ φ`, so it has a pole along `F`.
  obtain ⟨c, regular, -, large⟩ := x.exists_isSeparating_mem_affineRing
  lift c to x.affineRing using regular
  have high : Tendsto φ atImInfty atImInfty :=
    tendsto_comap_iff.2 (tendsto_atTop_mono above tendsto_comap)
  have pole : (χ c).order < 0 := by
    by_contra! nonneg
    have lim : Tendsto (F · c) atImInfty (𝓝 ((χ c).coeff 0)) :=
      (hχ c).tendsto_coeff_zero ((startsWith_order _).le_orderTop nonneg)
    exact (lim.comp high).not_tendsto (disjoint_nhds_cocompact _) (hd.tendsto_apply_cocompact large)
  have ne : χ c ≠ 0 := fun zero ↦ by simp [zero] at pole
  have le : x.ord c ≤ (χ c).order := by
    simpa [hd.order_map, ← HahnSeries.order_eq_orderTop_of_ne_zero ne] using order c
  obtain ⟨μ, κ', along, eq⟩ := exists_isExpansionAlong_of_order_neg ht injective pole le
  exact ⟨μ, κ', along, by simpa only [eq]⟩

/-- The complement of the image of a punctured disc `im z > im u` about zero is compact. -/
theorem isCompact_compl (u : ℍ) : IsCompact (F '' {z | u.im < z.im})ᶜ := by
  -- It is closed, as `F` is open, and on it each function `a` is bounded by the maximum principle.
  have isOpen : IsOpen (F '' {z | u.im < z.im}) :=
    hF.isOpenMap _ (isOpen_lt continuous_const UpperHalfPlane.continuous_im)
  refine isCompact_of_norm_le isOpen.isClosed_compl fun a ↦ ?_
  obtain ⟨M, le⟩ := (hF.hasQExpansion a).exists_forall_norm_le (u.shift .I)
  exact ⟨M, fun P ↦ hF.norm_le_of_circle (by simp) le⟩

end IsParametrization

/-- An embedded disc omits infinitely many points of the curve. -/
theorem IsEmbeddedDisc.infinite_compl_range (hF : IsEmbeddedDisc t κ F) : (range F)ᶜ.Infinite := by
  -- Otherwise a function `a ≠ 0` vanishes at the omitted points.
  intro finite
  obtain ⟨a, ne, zero⟩ := exists_ne_zero_forall_eq_zero finite
  -- The compact complements `K η` of the discs decrease to this set, so `a` is small on one of
  -- them.
  let K (η : ℝ) := (F '' {z | η < z.im})ᶜ
  have nested : Directed (· ⊇ ·) (K ∘ UpperHalfPlane.im) :=
    (Std.Total.directed (r := (· ≥ ·)) _).mono_comp _ fun _ _ le ↦ by
      unfold K
      gcongr
  have omitted {P} (hP : P ∈ ⋂ u : ℍ, K u.im) : P ∉ range F := fun ⟨z, eq⟩ ↦
    mem_iInter.1 hP ⟨⟨0, _⟩, half_pos z.im_pos⟩ ⟨z, half_lt_self z.im_pos, eq⟩
  have small {ε : ℝ} (pos : 0 < ε) : ∃ w : ℍ, K w.im ⊆ {P | ‖P a‖ < ε} :=
    exists_subset_nhds_of_isCompact nested hF.isCompact_compl <|
      (isOpen_lt (by fun_prop) continuous_const).mem_nhdsSet.2 fun P hP ↦ by
        simpa [zero P (omitted hP)]
  -- It contains the circle `im z = η`. So by Cauchy's inequality the polar part and the constant
  -- term of `a` vanish.
  have polar (j : ℕ) : ‖(κ a).coeff (-j)‖ ≤ 0 := le_of_forall_gt_imp_ge_of_dense fun ε pos ↦ by
    obtain ⟨w, lt⟩ := small pos
    have large : 1 ≤ ‖w.nome‖ ^ (-j : ℤ) :=
      one_le_zpow_of_nonpos₀ (by simp) (norm_qParam_lt_one 1 w).le (by simp)
    calc ‖(κ a).coeff (-j)‖ ≤ ‖(κ a).coeff (-j) * w.nome ^ (-j : ℤ)‖ := by
          grw [norm_mul, norm_zpow, ← large, mul_one]
      _ ≤ ε :=
        (hF.hasQExpansion a).norm_coeff_mul_le (fun z hz ↦ (lt (hF.notMem_image hz.le)).le) _
  exact ne (Subtype.ext (hF.eq_zero_of_coeff_poleOrders a.2 fun j _ ↦
    norm_le_zero_iff.1 (polar j)))

end Curve.Place
