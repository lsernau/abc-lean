import Lib.Automorphic.Tower.Canonical
import Lib.Automorphic.Tower.FunctionField

/-!
# The Jacobian formula fixes the scale of a Hecke map

Let `P` be a principal model of weight `k` (`Model.IsPrincipal`) over a hermitian symmetric domain
of dimension `N` with group `G`: its group is the principal congruence subgroup of a level divisible
by `3`, and its coordinates `θ` are defined over `ℚ̄` and span the cusp forms of weight `k`. The
closure `𝒜` in `G(𝔸_f)` of `G(ℚ)`, which here means the rational automorphisms of the Lie algebra
that preserve the domain (`rationalGroup`), acts on its ring of forms by *Hecke maps*. The `k`-th
power `W` of the Wronskian of a chart (`Model.WronskianChart`) is, up to a constant, a monomial in
`θ`, and Hecke maps commute with Wronskians. By the chain rule the ratio `x W / W` can be computed
in the function field (`wronskian_pow_mul_monomial_eq`): forms of weight `k` are `k`-fold canonical
forms.

Let embeddings `χ`, `ξ` of the ring in `ℂ` agree on `θ`. If `χ (x θ) = c ξ (x' θ)` for Hecke maps
`x` and `x'` and `c ≠ 0`, then `c = 1` (`apply_smul_coord_eq_of_proportional`). For `W` has the
degree `(N + 1) k + 1` in `θ`, but the degree `(N + 1) k` in `θ` and its derivatives.
`Lib.Automorphic.Tower.Conjugation` uses this, and `Lib.Hermitian.IntegralModel.FunctionField` the
formula.

Reference: Milne, Canonical models of (mixed) Shimura varieties and automorphic vector bundles,
1990, II Thms 4.2(b), 6.1(b); Varshavsky, On the characterization of complex Shimura varieties,
1999, Cor. 4.5, 4.7.
-/

open Matrix

namespace HermitianDatum.CongruenceTower

open Model

variable {n k : ℕ} {D : HermitianDatum n}

variable {P : D.Model} {M : ℕ} [hP : P.IsPrincipal k M] {χ ξ : D.formRing k →+* ℂ}

open Derivation

variable {ω : ℂ} (J : P.WronskianChart k ω) (x : D.adelicClosure)

/-- For a factor `θ_u` of the monomial of a chart, `θ_u / θ_(J 0)` has an inverse
`θ_i / θ_(J 0)`. -/
theorem exists_coord_factor_mul_eq (l) :
    ∃ i, P.coord (J.factor l) * P.coord i = P.coord (J 0) ^ 2 :=
  (J.exists_mul_eq l).imp fun i eq => ext_evalForm fun z => by
    simp only [map_mul, map_pow, evalForm_coord, mul_pow, ← eq _ z.1.2]
    ring

open CongruenceTower.FunctionField _root_.FunctionField

local notation "θ" => Model.coord P
local notation "ν" => divCoord k (J 0)
local notation "∂" => partials ℚ (chartCoord J)

/-- **The Jacobian formula**: forms of weight `k` are sections of the `k`-th power of the canonical
bundle. Let `J`, `J'` be charts of a principal model. The `k`-th powers of their Wronskians are, up
to the constant `ω`, monomials `W`, `W'` in the coordinates `θ` (`monomial`). The map `ν` sends a
form `F` of degree `j` to the function `F / θ_(J 0) ^ j`, and `∂` are the partial derivatives in the
affine coordinates of `J`. For `x` in the closure of `G(ℚ)` in `G(𝔸_f)`, the function `x W' / W` is
the `k`-th power of the Wronskian along `∂` of the functions `ν (x θ_(J' i))`. -/
theorem wronskian_pow_mul_monomial_eq (J' : P.WronskianChart k ω) :
    wronskian ∂ (fun i => ν (x • θ (J' i))) ^ k * ν (J.monomial θ) = ν (x • J'.monomial θ) := by
  -- On the given forms `x` acts as a rational `g⁻¹`, that is, by the slash operator of `g`.
  obtain ⟨g, c, hc, eq⟩ := inv_surjective.exists.1 (exists_eq_toAdelicClosure_mul x hP.level_pos)
  have coords (i) : g⁻¹ • θ i = x • θ i := inv_smul_coord_eq (by simpa [eq]) i
  let f (y i) := D.slash k (g.1.1.map (↑)) (P.θ · i) y
  let θ₀ := D.meromorphicOfFun (P.θ · (J 0))
  have quotient {F j φ} (values : HasValues F j φ) :
      val (ν F) = D.meromorphicOfFun φ / θ₀ ^ j := by
    rw [val_divCoord values.isHomogeneous, values.formToMeromorphic_eq, formToMeromorphic_coord]
  have ratio (i) : val (ν (x • θ i)) = D.meromorphicOfFun (f · i) / θ₀ := by
    rw [← coords, quotient (hasValues_inv_smul_coord g i), pow_one]
  -- It commutes with Wronskians, so the identity of the chart `J'` at `g y` gives the same identity
  -- for `f` at `y`. Thus `x W'` is the power `G` of the Wronskian of the `f_(J' i)`.
  let G := (D.wronskianPowers k f ω · J')
  have slashed (y : D.domain) : G y = J'.monomial (f y) := by
    let d := D.wronskianDegree k
    calc G y
      _ = ω * D.slash d (g.1.1.map (↑)) (D.wronskians P.θ · J') y ^ k := congrArg (ω * · ^ k)
          (D.fixedChart.wronskian_slash (fun _ => P.isHolomorphic _) g.2 y.2)
      _ = D.slash (k * d) (g.1.1.map (↑)) (D.wronskianPowers k P.θ ω · J') y := by
          simp only [slash, wronskianPowers, div_pow, mul_div_assoc, ← pow_mul, mul_comm k]
      _ = J'.monomial (f y) := by
          simp [f, d, slash, J'.wronskian_pow _ (g.2.mapsTo y.2), pow_mul]
  have power : HasValues (x • J'.monomial θ) (D.wronskianDegree k) G := fun z => by
    have factor (i) : evalForm z (x • θ i) = z.2 * f z.1 i := by
      simpa [coords] using hasValues_inv_smul_coord g i z
    simp [slashed, Finset.smul_prod', factor, Finset.prod_mul_distrib]
  -- The chain rule compares the Wronskian `a` in the chart with that on the domain.
  set a := wronskian ∂ fun i => ν (x • θ (J' i))
  have chain : wronskian D.fixedChart.del ((fun i => D.meromorphicOfFun (f · i) / θ₀) ∘ J') =
      val a * (Derivation.jacobian D.fixedChart.del (D.affineCoord (P.θ · ∘ J))).det := by
    rw [← funext ratio, ← val_comp_chartCoord]
    exact wronskian_comp val _ fun _ _ => derivation_apply_eq_sum J val _ _
  apply val.injective
  calc val (a ^ k * ν (J.monomial θ))
    _ = J.monomial (fun i ↦ D.meromorphicOfFun (P.θ · i) / θ₀) * val a ^ k := by
        simp [θ₀, val_divCoord (isHomogeneous_coord _), formToMeromorphic_coord, mul_comm]
    _ = D.meromorphicOfFun G / θ₀ ^ D.wronskianDegree k := .symm <|
        hP.wronskianPowers_div_eq J (fun i => (P.isHolomorphic i).slash g.2) chain
    _ = val (ν (x • J'.monomial θ)) := (quotient power).symm

/-- **Proportional translates are equal.** Let `χ` agree on the coordinates `θ` of a principal model
with an embedding `ξ` of the ring of forms in `ℂ`. If the vectors `χ (x θ)` and `ξ (x' θ)` are
proportional for Hecke maps `x`, `x'`, they are equal. -/
theorem apply_smul_coord_eq_of_proportional (hξ : Function.Injective ξ)
    (coord : ∀ i, χ (θ i) = ξ (θ i)) {x x' : D.adelicClosure}
    (near : Proportional (ξ ∘ (x' • θ)) (χ ∘ (x • θ))) (i) : χ (x • θ i) = ξ (x' • θ i) := by
  -- The factor `c` has to be `1`.
  obtain ⟨c, ne, eq⟩ := near
  have scale (i) : χ (x • θ i) = c * ξ (x' • θ i) := congrFun eq i
  suffices c = 1 by rw [scale, this, one_mul]
  have hχ : Function.Injective χ := injective_of_coord_eq hξ coord
  -- Divide by the first coordinate of a chart `J`: then `χ` and `ξ` become `π ∘ η` and `π' ∘ η`,
  -- for embeddings `π`, `π'` of the function field.
  obtain ⟨J⟩ : Nonempty (P.Atlas k) := inferInstance
  let η := divCoord k (J 0)
  obtain ⟨⟨π, hπ⟩, π', hπ'⟩ := exists_apply_divCoord_eq hχ (J 0), exists_apply_divCoord_eq hξ (J 0)
  replace scale (i) : π (η (x • θ i)) = c * π' (η (x' • θ i)) := by
    simp only [η, hπ, hπ', (isHomogeneous_coord i).adelic_smul, scale, coord, mul_div_assoc]
  replace coord (i) : π (η (θ i)) = π' (η (θ i)) := by
    simp only [η, hπ, hπ', isHomogeneous_coord, coord]
  -- The derivations `d π` of `ℂ` that are dual to the values of the affine coordinates extend the
  -- partial derivatives, so the Jacobian formula holds for them.
  let w := J.monomial θ
  let d (π : _ →+* ℂ) := partials ℚ (π ∘ chartCoord J)
  have formula (π : _ →+* ℂ) (x : D.adelicClosure) :
      π (η (x • w)) = wronskian (d π) (fun i => π (η (x • θ (J i)))) ^ k * π (η w) := by
    have basis := isTranscendenceBasis_chartCoord J
    have extension (b f) : d π b (π f) = π (partials ℚ (chartCoord J) b f) :=
      basis.partials_algHom (j := π.toRatAlgHom) (basis.1.map' π.injective) b f
    rw [← wronskian_pow_mul_monomial_eq J x J, map_mul π, map_pow,
      map_wronskian fun b _ => extension b _]
    rfl
  -- As `d π = d π'`, the two translates of the monomial `w` differ by `c ^ ((N + 1) k)`. But `w`
  -- has the degree `(N + 1) k + 1`.
  have same : d π = d π' := congrArg (partials ℚ) (funext fun _ => coord _)
  have low : π (η (x • w)) = c ^ ((D.dim + 1) * k) * π' (η (x' • w)) := by
    rw [formula, formula π', same]
    simp only [w, map_prod, coord, scale, wronskian_mul]
    ring
  have high : π (η (x • w)) = c ^ D.wronskianDegree k * π' (η (x' • w)) := by
    simp [w, Finset.smul_prod', scale, Finset.prod_mul_distrib]
  have value_ne : π' (η (x' • w)) ≠ 0 := by
    simp [w, η, hπ', (isHomogeneous_coord _).adelic_smul, map_eq_zero_iff ξ hξ, Finset.smul_prod',
      Finset.prod_ne_zero_iff,
      smul_eq_zero_iff_eq, coord_ne_zero]
  simpa [pow_succ, ne] using mul_right_cancel₀ value_ne (high.symm.trans low)

end HermitianDatum.CongruenceTower
