import Lib.Cartier.Level
import Lib.Cartier.Limit
import Lib.Pluricanonical.Values
import Lib.Valuation.IntegralClosure.Domination
import Lib.Valuation.ZariskiRiemann.GraphClosure

/-!
# Bounding poles on a fibre by logarithmic forms

This file bounds the poles of a function on the generic fibre of a family by quotients of top forms,
and reduces the bound modulo `p`. Let `Y / Ω` be the generic fibre of a family over a field `K` of
characteristic zero. Let `u` be a transcendence basis of `Y / K`, and let the function `γ` vanish at
the poles of the top form `du`.

Take local coordinates on the fibre in which `γ` has no indeterminacy and has poles only along
coordinate hyperplanes, of order at most `N` (`IsLogResolutionChart`). Then a pole of `γ` is bounded
by that of `η^N`, where `η = dlog v / du` for suitable coordinates `v` on `Y`
(`isValuativelyDominated_logJacobian_pow`). Indeed `du` is regular near a pole of `γ`, so `η` has a
pole along every coordinate hyperplane. Modulo `p` the Cartier operator of `du` fixes `η`, and this
bounds the poles of the powers `γ^j` with `j ≤ q` if `p = N q + 1`
(`eventually_exists_mul_pow_mem_span`). Both facts are used in `Lib.Birational.Effective.BigLevel`.

Reference: cf. Schwede, A canonical linear system associated to adjoint divisors in characteristic
p>0, 2014, Prop. 5.3.
-/

namespace FunctionField

open Cartier Filter IntermediateField Set Size Submodule

/-- **Logarithmic forms bound the poles on the fibre.** Let `Y / Ω` be the generic fibre of a family
over `K`. Let `u` be a transcendence basis of `Y / K` whose top form `du` is regular at each prime
divisor `V` where `1 / γ` is (`regular`: the form `1 · du` lies in the stalk `formsAt K ∅ V u 1` of
the canonical divisor). Let each valuation ring `O` over `Ω` have a log resolution chart `R` for a
set `T ∋ γ`: in its coordinates `y` the function `γ` has no indeterminacy and has poles only along
coordinate hyperplanes, of order at most `N`. Then `γ` is valuatively dominated over `Ω` by `1`
(index `none`) and the powers `η^N` (index `some v`), where `v` runs over the transcendence bases of
`Y / K` and `η = dlog v / du` is `logJacobian (partials K u) v`. -/
theorem isValuativelyDominated_logJacobian_pow {K Ω Y ι : Type} [Field K] [CharZero K] [Field Ω]
    [Field Y] [Algebra K Ω] [Algebra K Y] [Algebra Ω Y] [IsScalarTower K Ω Y] [Fintype ι]
    [DecidableEq ι] {u : ι → Y} {γ : Y} (fg : Algebra.EssFiniteType K Y)
    (hu : IsTranscendenceBasis K u)
    (regular : ∀ V, IsDivisorial K V → γ⁻¹ ∈ V → 1 ∈ formsAt K ∅ V u 1)
    {T : Set Y} {N : ℕ}
    (charts : ∀ O : ValuationSubring Y, O.IsOver Ω →
      ∃ (d : ℕ) (R : Subalgebra Ω Y) (y : Fin d → Y), IsLogResolutionChart T N O R y)
    (mem : γ ∈ T) :
    IsValuativelyDominated Ω γ fun index : Option {v : ι → Y // IsTranscendenceBasis K v} ↦
      index.elim 1 (logJacobian (partials K u) ·.1 ^ N) := by
  -- Where `γ` is regular, `1` bounds it. At a pole take a chart `R` with coordinates `y`.
  intro O hO
  obtain inside | pole := em (γ ∈ O)
  · exact ⟨none, by simpa⟩
  obtain ⟨_, R, y, chart⟩ := charts O hO
  -- A transcendence basis `t` of `Ω / K` completes `y` to coordinates `v` on `R` over `K`.
  have base : Algebra.EssFiniteType K Ω := fg.tower_bot Ω
  obtain ⟨q, t, ht⟩ := exists_isTranscendenceBasis_fin base
  obtain ⟨e, hv⟩ := (chart.isLocalCoordinates.sumElim ht).exists_equiv hu.trdeg_eq_fintypeCard
  set v := Sum.elim (algebraMap Ω Y ∘ t) y ∘ e
  -- As `γ` has no zero on `R`, the form `du` is regular at each prime divisor `V ⊇ R`. By Hartogs'
  -- theorem `J = du / dv` lies in `R`.
  have centre := chart.dominates.subset
  have inv_mem : γ⁻¹ ∈ R := (chart.mem_or_inv_mem mem).resolve_left (mt (centre ·) pole)
  let J := jacobian (partials K v) u
  have J_mem : J ∈ R := by
    simpa using hv.mul_jacobian_partials_pow_mem fun V hV inside ↦ regular V hV (inside inv_mem)
  -- So the value `γ (∏ v)^N J^N` of `γ (du)^N` on the fields `v ∂/∂v` is regular.
  have product : ∏ i, v i = (∏ i, t i) • ∏ i, y i := by simp [v, e.prod_comp, Algebra.smul_def]
  have value := calc γ * jacobian (logPartials K v) u ^ N
    _ = γ * ((∏ i, v i) * J) ^ N := congr(γ * $(jacobian_smul ..) ^ N)
    _ = (∏ i, t i) ^ N • (γ * (∏ i, y i) ^ N * J ^ N) := by
      simp [product, mul_pow, smul_pow, mul_assoc]
  refine ⟨some ⟨v, hv.basis⟩, (hu.valuation_le_logJacobian_pow_iff hv.basis O).2 ?_⟩
  rw [value]
  exact centre (R.smul_mem (mul_mem (chart.mul_pow_mem mem) (pow_mem J_mem N)) _)

/-- **Common denominators.** Let `G` generate the field `Y` over `Ω`. Some `θ ≠ 0` multiplies a
given finite-dimensional space `W` into the polynomials in `G` of degree at most some `e`. -/
theorem exists_common_denominator {Ω Y : Type} [Field Ω] [Field Y] [Algebra Ω Y] {G : Set Y}
    (top : adjoin Ω G = ⊤) {W : Submodule Ω Y} (fg : W.FG) :
    ∃ θ : Y, θ ≠ 0 ∧ ∃ e : ℕ, (Ω ∙ θ) * W ≤ affineForms Ω G ^ e := by
  obtain ⟨T, rfl⟩ := fg
  let B := Algebra.adjoin Ω G
  have := B.isFractionRing_of_adjoin_eq_top top Algebra.subset_adjoin
  obtain ⟨θ, cleared⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors B) T
  have degree (a) (ha : a ∈ T) : ∀ᶠ e : ℕ in atTop, θ * a ∈ affineForms Ω G ^ e :=
    eventually_mem_affineForms_pow (by simpa [IsLocalization.IsInteger] using! cleared a ha)
  obtain ⟨e, he⟩ := (T.eventually_all.2 degree).exists
  exact ⟨θ, by simp, e, by simpa [span_mul_span, span_le, Set.mul_subset_iff] using! he⟩

/-- **Integral dependence as in the determinant trick.** Let `G` generate the field `Y` over `Ω`,
and let `γ` be valuatively dominated over `Ω` by `1` and a family `b`. Let `B` be the span of `1`
and a suitable finite set `T` of members of `b`. Some finite-dimensional space `U ≠ 0` has
`γ U ⊆ B U`, and `B U` consists of polynomials in `G` of degree at most some `e`. -/
theorem exists_mul_le_affineForms_mul {Ω Y ι : Type} [Field Ω] [Field Y] [Algebra Ω Y] {G : Set Y}
    (top : adjoin Ω G = ⊤) {γ : Y} {b : ι → Y}
    (dominated : IsValuativelyDominated Ω γ (Option.elim · 1 b)) :
    ∃ T ⊆ range b, T.Finite ∧ ∃ U : Submodule Ω Y, U.FG ∧ (∃ θ ∈ U, θ ≠ 0) ∧
      (Ω ∙ γ) * U ≤ affineForms Ω T * U ∧ ∃ e : ℕ, affineForms Ω T * U ≤ affineForms Ω G ^ e := by
  -- By the valuative criterion the span `V` of `γ` and `B` has `V^(n + 1) = B V^n` for some `n`.
  obtain ⟨s, criterion⟩ := dominated.exists_isReduction
  let T := b '' s.eraseNone
  let B := affineForms Ω T
  let V := (Ω ∙ γ) ⊔ B
  obtain ⟨-, n, eq : V ^ (n + 1) = B * V ^ n⟩ := criterion B
    (Option.rec (fun _ ↦ one_mem_affineForms) fun i hi ↦ mem_affineForms ⟨i, by simpa, rfl⟩)
  -- Take `U = θ V^n`, where `θ` clears the denominators of `V^(n + 1)`.
  have fg : V.FG := (fg_span_singleton γ).sup (fg_span (toFinite _))
  obtain ⟨θ, ne, e, cleared⟩ := exists_common_denominator top (fg.pow (n + 1))
  have mem : θ * 1 ^ n ∈ (Ω ∙ θ) * V ^ n := mul_mem_mul (mem_span_singleton_self θ)
    (pow_mem_pow V (mem_sup_right one_mem_affineForms) n)
  refine ⟨T, image_subset_range .., toFinite _, _, (fg_span_singleton θ).mul (fg.pow n),
    ⟨_, mem, by simpa⟩, ?_, e, by rwa [mul_left_comm, ← eq]⟩
  -- Indeed `γ θ V^n ⊆ θ V^(n + 1) = B θ V^n`.
  grw [show (Ω ∙ γ) ≤ V from le_sup_left, mul_left_comm, ← pow_succ', eq, mul_left_comm]

/-- **The poles of high powers on the fibre, modulo `p`.** If logarithmic forms bound the poles of a
function `γ`, then modulo `p` its powers up to about `p / N` lie, after multiplication by one
factor, in a fixed step of a filtration that the Cartier operator respects. In detail, let
`Y = Ω(G)`, with `G` finite, be the generic fibre of a fibration with base field `Ω`, and let `u` be
a transcendence basis of `Y / K`. At each valuation ring over `Ω` let `γ ∈ G` be at most as large as
`1` or some `η^N`, where `η = dlog v / du` for a transcendence basis `v`. Modulo `p` let `M` be a
multiplicative filtration with `G` in `M c` such that the Cartier operator of `du` maps each
`M (l p)` into `M (l + 1)`. Let `Ω` reduce into subfields `F`, and for almost all `p` let some
`a ≠ 0` multiply `F` into the `F^p`-span of `M (μ p)` (`IsConductorElement`). Then for almost all
`p`, if `p = N q + 1`, some `b ≠ 0` multiplies the `γ^j` with `j ≤ q` into the span of
`M ((2 μ + 3) p)` over the `p`-th powers, a step that does not depend on `c`. -/
theorem eventually_exists_mul_pow_mem_span {K Ω Y ι : Type} [Field K] [CharZero K] [Field Ω]
    [Field Y] [Algebra K Y] [Algebra Ω Y] [Fintype ι] [DecidableEq ι] {u : ι → Y}
    (hu : IsTranscendenceBasis K u) {G : Set Y} (hG : G.Finite)
    (top : adjoin Ω G = ⊤) {γ : Y} (hγ : γ ∈ G) {N c μ : ℕ}
    (poles : IsValuativelyDominated Ω γ
      fun index : Option {v : ι → Y // IsTranscendenceBasis K v} ↦
        index.elim 1 (logJacobian (partials K u) ·.1 ^ N))
    {R : Reduction K Y} {M : ∀ p, ℕ → Submodule (R.κ p) (R.Λ p)}
    (stable : ∀ p : Nat.Primes, IsCartierStableFiltration p (cartierOperator p (R.red p ∘ u)) (M p))
    (mem : ∀ p, R.red p '' G ⊆ M p c) {F : ∀ p, Subfield (R.Λ p)}
    (inside : ∀ c, ∀ᶠ p in primeUltrafilter, R.red p (algebraMap Ω Y c) ∈ F p)
    (conductor : ∀ᶠ p : Nat.Primes in primeUltrafilter, ∃ a, IsConductorElement p (M p) (F p) a μ) :
    ∀ᶠ p : Nat.Primes in primeUltrafilter, ∀ q : ℕ, p = N * q + 1 → ∃ b ≠ 0, ∀ j ≤ q,
      b * R.red p γ ^ j ∈
        span (frobenius (R.Λ p) p).fieldRange (M p ((2 * μ + 3) * p) : Set (R.Λ p)) := by
  -- The reduction `r` is linear over its restriction `ρ` to the scalars.
  classical
  set r := R.red
  let ρ (c : Ω) (p) : F p := if mem : r p (algebraMap Ω Y c) ∈ F p then ⟨_, mem⟩ else 0
  have hom : IsAlmostAlgHom (fun c ↦ primeUltrafilter.classOf (ρ c)) r :=
    { R.hom with
      commutes c := Ultrafilter.Ultraproduct.classOf_eq_iff.2 <|
        (inside c).mono fun p mem ↦ by simp [ρ, mem, Subfield.algebraMap_ofSubfield] }
  -- Let `B` be spanned by `1` and a finite set `T` of powers `η^N`, and `U ∋ θ` by a finite set
  -- `S`, such that `γ U ≤ B U` and `B U` has degree at most `e` in `G`.
  obtain ⟨T, subset, finite, _, ⟨S, rfl⟩, ⟨θ, θ_mem, θ_ne⟩, integral, e, degree⟩ :=
    exists_mul_le_affineForms_mul top poles
  -- Both facts hold for the reductions `B p` and `U p`, as reduction keeps inclusions.
  let B (p) := affineForms (F p) (r p '' T)
  let U (p) := span (F p) (r p '' S)
  have red_U : hom.Reduces (span Ω S) U := hom.reduces_span S.finite_toSet
  have red_BU : hom.Reduces (affineForms Ω T * span Ω S) fun p ↦ B p * U p :=
    (hom.reduces_affineForms finite).mul red_U
  replace integral : ∀ᶠ p in primeUltrafilter, (F p ∙ r p γ) * U p ≤ B p * U p := by
    simpa using ((hom.reduces_span (finite_singleton γ)).mul red_U).le red_BU integral
  replace degree : ∀ᶠ p in primeUltrafilter, B p * U p ≤ affineForms (F p) (r p '' G) ^ e :=
    red_BU.le ((hom.reduces_affineForms hG).pow e) degree
  -- The Cartier operator fixes the forms `dlog v`.
  have powers : ∀ᶠ p : Nat.Primes in primeUltrafilter, ∀ t ∈ T,
      ∃ η, cartierOperator p (R.red p ∘ u) η = η ∧ η ^ N = r p t := by
    refine finite.eventually_all.2 fun t ht ↦ ?_
    obtain ⟨⟨v, hv⟩, rfl⟩ := subset ht
    filter_upwards [R.cartierOperator_logJacobian hv hu,
      hom.map_pow (logJacobian (partials K u) v) N]
      with p fixed eq using ⟨_, fixed, eq.symm⟩
  have large : ∀ᶠ p : Nat.Primes in primeUltrafilter, c * e ≤ p :=
    tendsto_coe_primeUltrafilter_atTop.eventually_ge_atTop _
  -- For such `p` the space `B U` lies in the span of step `p`, and the theorem for one prime
  -- applies.
  filter_upwards [conductor, integral, degree, powers, large, red_U.eventually_mem θ_mem,
    hom.map_ne_zero θ_ne] with p ⟨a, ha⟩ integral degree powers large θ_mem ne q hp
  have level : B p * U p ≤ span (F p) (M p p : Set _) :=
    degree.trans (affineForms_pow_le_span_step (stable p).1 (mem p) large)
  refine ⟨a * r p θ * a, by simp [ha.ne_zero, ne], fun j le ↦ ?_⟩
  have bound : (F p ∙ a * r p γ ^ j) * (B p * U p) ≤ span (F p) (M p ((μ + 3) * p) : Set _) :=
    ha.mul_pow_mul_le_span_step_of_integral (stable p) hp
      (forall_mem_image.2 powers) (mem p ⟨γ, hγ, rfl⟩) integral level le
  -- The space `B U` contains `θ`, as `B` contains `1`.
  have over_F : a * r p γ ^ j * r p θ ∈ span (F p) (M p ((μ + 3) * p) : Set _) := by
    simpa using
      bound (mul_mem_mul (mem_span_singleton_self _) (mul_mem_mul one_mem_affineForms θ_mem))
  -- One more factor `a` passes from `F` to the `p`-th powers and raises the level to
  -- `(μ + (μ + 3)) p`.
  rw [mul_right_comm, mul_right_comm a, two_mul, add_assoc]
  exact ha.mul_mem_span (stable p).1 _ (fun e _ ↦ (frobenius _ p).mem_fieldRange_self e) over_F

end FunctionField
