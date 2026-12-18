import New.Curves.SharpMordell.PointedCurve.Monodromy.Main
import New.Curves.SharpMordell.MilnorWood.Pseudoeffective
import New.Curves.SharpMordell.PointedCurve.Hodge

/-!
# Positivity of `K + D - ψ` on the moduli of pointed curves

This file proves the positivity theorem, the geometric input of the sharp Mordell inequality:
its section goes into Vojta's inequality in `HeightBound`. Let `x` be the normal
form of a pointed curve, `2 g + n ≥ 2` (see the glossary in `PointedCurve.Defs`), over a field `L`
of transcendence degree `d + 1` that is algebraic over `ℚ(powers x)`. On its models `K` is
the canonical divisor, `H` the divisor of poles of `powers x`, and `ψ = log |a|`, for the least
radius `a`, is the cotangent line at the centre. The *bad locus* `D` is where `x` is not good: where
the curve degenerates, and also where `ψ ≠ 0`, as for two marks `0`, `δ` on the line where `δ` is no
unit. (From `HeightBound.Cone` on, `D` is the smaller locus where no rescaling of `x` is good.)

**Result** (`IsModuliPoint.exists_mul_mem_adjointSections`): for each `j ≥ 0` the class
`m (K + D) - j ψ - H` has a nonzero section, if extra poles `e ψ⁻` are allowed, where
`ψ⁻ = max (-ψ, 0)`. Here `m = j + e + 1`, and `e` is explicit in `g` and `d`. The theorem is stated
with `max_p log |powers x p|` for `H`, which is smaller only where all coordinates vanish.

Example: for `g = 0` and the marks `0, 1, c` over the `c`-line, `D = {0, 1, ∞}` and
`ψ = log max (1, |c|)` is the point `∞`. The form `dc / (c (c - 1))` has simple poles at `0` and `1`
and no zero, so it generates `K + D - ψ`, of degree zero. Hence the class need not be big, a section
with `-H` needs `m > j`, and `m / j → 1` is the factor `1 + ε` of the height bound.

Over a base curve `Z` of genus `γ` with `s` bad points and `2 γ - 2 + s ≥ 0`, the bound
`deg ψ ≤ 2 γ - 2 + s` is the Milnor–Wood
inequality, as the monodromy has the translation numbers `ψ` (`Monodromy.Main`). But the base
has any dimension: Vojta's inequality needs a subvariety of the moduli space on which the given
point is nearly generic (`HeightBound.Main`). Testing on its curves, as in `Hodge`, fails, since
`2 γ - 2` exceeds the degree of `K` on `Z` by that of the normal bundle; for a plane curve of degree
`b` they are `b² - 3 b` and `-3 b`. So the folder `MilnorWood` shows in another way that `K + D - ψ`
is pseudo-effective.

So is `W² ψ⁺ - H`, for `W = weightMultiple g` (`Hodge`). By adjoint nonvanishing, `K + D`
plus a big class plus `(d + 1) Z` has a section if the sum is integral off `D`, where `Z ≤ H` is
the divisor of poles of a
transcendence basis among the `powers x` (`OrderedMonodromy.adjoint_nonvanishing`). With
`e = (d + 3) W²` apply this to
`(j + e) (K + D - ψ) + (d + 3) (W² ψ⁺ - H) + (d + 2) H + (K + D)`. As `ψ⁺ - ψ = ψ⁻`, it equals
`m (K + D) - j ψ + e ψ⁻ - H` with `m = j + e + 1`.
-/

open FunctionField CartierBDivisor IntermediateField Module

namespace PointedCurve

variable {g n d : ℕ} {L ι : Type} [Field L] [CharZero L] [Fintype ι] [DecidableEq ι]

/-- The set of the functions `f` such that the `m`-form `f (dz)^m`, where `dz` is the wedge product
of the `dz i`, is a section of `m (K + D) - j ψ + N ψ⁻` on the models of `L`. The sections
are called adjoint as the class involves the canonical divisor `K`. Here `D` is the bad locus
(where `x` is not good) and `ψ` the logarithm of the least radius. The condition says that at each
prime divisor `O` a multiple of `f (dz)^m` lies in the stalk of `m (K + D)` (`formsAt`, with
tangency to `D` tested on `ℚ(x)`), with one factor for each other term:
* `a ^ j` for `-j ψ`, where `a` is at most every radius (`IsBelowRadii`), so `|a| ≤ exp ψ`;
* `b ^ N` for `N ψ⁻`, where `b` is integral and at most every radius, so
  `|b| ≤ min (1, exp ψ) = exp (-ψ⁻)`; this allows extra poles where `ψ < 0`.

Lower bounds stand in for the least radius, which may lie only in an extension of `L`. -/
def adjointSections (x : WeierstrassCoord g n → L) (z : ι → L) (N j m : ℕ) : Set L :=
  {f | ∀ O, IsDivisorial ℚ O → ∀ a, IsBelowRadii x O a → ∀ b ∈ O, IsBelowRadii x O b →
    b ^ N * (a ^ j * f) ∈ formsAt ℚ {V | IsGoodAt x V}ᶜ O z m (adjoin ℚ (Set.range x))}

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {x : WeierstrassCoord g n → K}

namespace IsPsiDivisor

variable {ψ : CartierBDivisor k K} (R : IsPsiDivisor x ψ)
include R

/-- **The section over the field of the point.** Let some powers of the coordinates of `x` be a
transcendence basis of the field `K`, of dimension `d + 1` over its countable field of constants
`k`. Let `ψ` be the logarithm of the least radius, `H` the divisor of poles of `powers x`,
`W = weightMultiple g`, and `ω` the log canonical class, with poles where `x` has bad reduction. Put
`e = (d + 3) W²`. For each `j` the class `(j + e + 1) ω - j ψ + e ψ⁻ - H` has a nonzero
section. The proof adds `d + 3` times `W² ψ⁺ - H`, which is nonnegative on movable curves
(`Hodge`): `d + 1` copies of `H` pay for adjoint non-vanishing, one for bigness, one remains. -/
theorem exists_mem_logCanonicalSections [Countable k] [IsIntegrallyClosedIn k K]
    [HasDimension k K (d + 1)] {T : Fin (d + 1) → WeierstrassCoord g n}
    (hz : IsTranscendenceBasis k (powers x ∘ T)) (j : ℕ) :
    letI e := (d + 3) * weightMultiple g ^ 2
    ∃ f ∈ logCanonicalSections (powers x ∘ T) {O | IsGoodAt x O}ᶜ (j + e + 1)
      (e • ψ⁻ - j • ψ - poleDivisor k (powers x)), f ≠ 0 := by
  -- The divisor `Z` of poles of the basis is at most `H`, so `H` is big.
  set W := weightMultiple g
  set H := poleDivisor k (powers x)
  let Z := poleDivisor k (powers x ∘ T)
  have Z_le : Z ≤ H :=
    poleDivisor_le_iff.2 ⟨poleDivisor_nonneg, fun i ↦ mem_sections_poleDivisor (T i)⟩
  have H_big : H.IsBig := (isBig_poleDivisor hz.isAlgebraic).mono Z_le
  -- With the Hodge bound `B` this makes the class of adjoint non-vanishing big, for the twist `X`.
  let B := W ^ 2 • ψ⁺ - H
  have hodge : B.IsNonnegOnMovableCurves := R.isNonnegOnMovableCurves_smul_sub_poleDivisor
  set X := ((d + 3) * W ^ 2) • ψ⁻ - j • ψ - H
  have big : (X + (j + (d + 3) * W ^ 2) • ψ - (d + 1) • Z).IsBig := by
    refine ((hodge.nsmul (d + 3)).add_isBig H_big).mono ?_
    calc (d + 3) • B + H = X + (j + (d + 3) * W ^ 2) • ψ - (d + 1) • H := by
          -- As `ψ⁺ - ψ⁻ = ψ`.
          linear_combination (norm := module) ((d + 3) * W ^ 2) • posPart_sub_negPart ψ
      _ ≤ _ := by gcongr
  -- Where `ψ` vanishes, `X = -H`. So the monodromy `A` of the point, for an embedding of `k` in
  -- `ℂ`, gives the section.
  have off (w) (zero : ψ w = 0) : X w = -H w := by simp [X, zero]
  obtain ⟨φ⟩ : Nonempty (k →+* ℂ) := Complex.nonempty_ringHom_of_countable k
  let := φ.toAlgebra
  obtain ⟨_, M, ⟨A⟩⟩ := R.exists_orderedMonodromy
  exact A.adjoint_nonvanishing R.isModuliPoint.exists_finset_hasPolesAlong hz off big

/-- **Transfer of sections from `K = ℚ(x)` to an algebraic extension `L`.** Let the coordinates of
the normal form `x` generate the field `K` over `ℚ` (`generated`), let `k` be algebraic over `ℚ`
with a transcendence basis `z` of `K / k`, and let `L / K` be algebraic. Let `ψ` be the
logarithm of the least radius of `x` (`IsPsiDivisor`) and `ω` the log canonical class, with poles
where `x` is not good (`K + D` in the head of the file). If `f (dz)^ν` is a section of
`ν ω - j ψ + N ψ⁻` over `K`, by orders of poles (`logCanonicalSections`), then the image of `f` lies
in `adjointSections` over `L` for the same `ν`, `j`, `N`. This is the form that the height bound
uses: the values on tangent vector fields are integral. -/
theorem map_mem_adjointSections [CharZero K] [Algebra.EssFiniteType k K] [Algebra.IsAlgebraic ℚ k]
    [Algebra K L] [Algebra k L] [IsScalarTower k K L] [FinTrdeg ℚ L] [Algebra.IsAlgebraic K L]
    (generated : ∀ a, algebraMap K L a ∈ adjoin ℚ (Set.range (algebraMap K L ∘ x)))
    {z : Fin d → K} (hz : IsTranscendenceBasis k z) {ν j N : ℕ} {f : K}
    (hf : f ∈ logCanonicalSections z {O | IsGoodAt x O}ᶜ ν (N • ψ⁻ - j • ψ)) :
    algebraMap K L f ∈ adjointSections (algebraMap K L ∘ x) (algebraMap K L ∘ z) N j ν := by
  -- We are given a prime divisor `O` of `L`, numbers `a` and `b` below the radii with `b` integral,
  -- and vector fields `δ` that are logarithmic along `O`.
  let x' := algebraMap K L ∘ x
  intro O (hO : IsDivisorial ℚ O) a (a_below : IsBelowRadii x' O a)
    b (b_mem : b ∈ O) (b_below : IsBelowRadii x' O b)
    δ (log : ∀ l, IsTangentAt {V | IsGoodAt x' V}ᶜ O (δ l) (adjoin ℚ (Set.range x')))
  -- The ring `P = O ∩ K` is a prime divisor. At its valuation `w` some `h (dz)^ν` is logarithmic,
  -- with `h / f` as large as the twist allows.
  let P := O.comap (algebraMap K L)
  have proper : P ≠ ⊤ := O.comap_ne_top_of_isAlgebraic hO.ne_top
  have prime : IsDivisorial k P :=
    (hO.comap_algHom (IsScalarTower.toAlgHom ℚ K L) proper).extendScalars
  let w := P.realValuation k
  obtain ⟨h, size, form⟩ := exists_isLogFormAt_eq_exp (Δ := {O | IsGoodAt x O}ᶜ) hz prime ν
  have large : Real.exp (-(ψ w)⁻) ^ N * (Real.exp (ψ w) ^ j * w.1 f) ≤ w.1 h := by
    grw [hf P prime, size]
    -- The exponents of the twist cancel.
    simp [w, ← Real.exp_add, ← Real.exp_nat_mul]
    linarith
  -- The fields `δ` vanish on the algebraic numbers `k` and are logarithmic on `K`. So this form has
  -- an integral value on them.
  have kills (l c) : δ l (algebraMap k L c) = 0 := (δ l).apply_eq_zero_of_mem_algebraicClosure
    (mem_algebraicClosure_iff.2 (Algebra.IsAlgebraic.isAlgebraic c).algebraMap)
  let J := jacobian δ (algebraMap K L ∘ z)
  have value : algebraMap K L h * J ^ ν ∈ O :=
    form.map_mul_jacobian_pow_mem (j := IsScalarTower.toAlgHom k K L) hz
      (δ := fun l ↦ (δ l).extendScalars k (kills l))
      fun l ↦ (log l).mono (mt IsGoodAt.comap) (Set.range_subset_iff.2 generated)
  -- Extend `w` to a valuation `v` with the ring `O`. The size of `a` is at most `exp ψ`, and
  -- that of `b` at most `min (exp ψ, 1) = exp (-ψ⁻)`.
  have := prime.isDiscreteValuationRing
  obtain ⟨v, extends_w, rfl⟩ := exists_valuation_comap_eq_and_valuationSubring_eq w.1 O
    (O.exists_valuation_pow_eq <| Algebra.IsAlgebraic.isAlgebraic ·)
    (valuationSubring_realValuation prime.isOver).symm
  have a_le : v a ≤ Real.exp (ψ w) := R.le_exp extends_w a_below
  have b_le : v b ≤ Real.exp (-(ψ w)⁻) := by
    rw [negPart_eq_neg_inf_zero, neg_neg, Real.exp_monotone.map_min, Real.exp_zero]
    exact le_min (R.le_exp extends_w b_below) b_mem
  -- So these factors and `f` together are at most `h`.
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]
  calc _ = (v b ^ N * (v a ^ j * w.1 f) * v J ^ ν : ℝ) := by simp [← extends_w, J]
    _ ≤ w.1 h * v J ^ ν := by grw [b_le, a_le, large]
    _ = v (algebraMap K L h * J ^ ν) := by simp [← extends_w]
    _ ≤ 1 := value

end IsPsiDivisor

/-- **The positivity theorem: the log canonical class dominates the cotangent line.** Let `x` be the
normal form of a pointed curve over a field `L ⊇ ℚ` of transcendence degree `d + 1`,
with a transcendence basis `y`. Let `L` be algebraic over the field of `powers x`, the coordinates
raised to the common weight `W = weightMultiple g`, and let `H = max_p log |powers x p|`. Let `K` be
the canonical divisor, `D` the bad locus and `ψ = log |a|` for the least radius `a`. Put
`e = (d + 3) W²`. For each `j` there is a nonzero section `f (dy)^m` of
`m (K + D) - j ψ + e ψ⁻ - H`, with `m = j + e + 1`: the product of `f` with each
entry of `powers x` lies in `adjointSections`. As `j → ∞` this says that
`K + D - ψ` is pseudo-effective; over a base curve, that `deg ψ ≤ deg (K + D)`. The dimension is
positive, and written `d + 1`, as the theorem is applied to the cone over a variety of dimension `d`
(`HeightBound.Cone`). -/
theorem IsModuliPoint.exists_mul_mem_adjointSections
    {x : WeierstrassCoord g n → L} (hx : IsModuliPoint x)
    [Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (powers x))) L] {y : ι → L}
    (hy : IsTranscendenceBasis ℚ y) (card : Fintype.card ι = d + 1) (j : ℕ) :
    letI e := (d + 3) * weightMultiple g ^ 2
    ∃ f ≠ 0, ∀ p, powers x p * f ∈ adjointSections x y e j (j + e + 1) := by
  -- Read `x` as a point `x₀` over `K = ℚ(x)`. Some powers of it are coordinates `z` of `K` and `L`.
  let K := adjoin ℚ (Set.range x)
  let x₀ (p) : K := ⟨x p, subset_adjoin ℚ _ ⟨p, rfl⟩⟩
  have point : IsModuliPoint x₀ := mem_forms_of_map (algebraMap K L) hx
  let ε := (Fintype.equivFinOfCardEq card).symm
  have : FinTrdeg ℚ L := .of_isTranscendenceBasis hy
  have hyε : IsTranscendenceBasis ℚ (y ∘ ε) := hy.comp_equiv ε
  obtain ⟨T, basis : IsTranscendenceBasis ℚ (algebraMap K L ∘ powers x₀ ∘ T)⟩ :=
    hyε.exists_comp_of_isAlgebraic (x := powers x) ‹_›
  let z := powers x₀ ∘ T
  have algebraic : Algebra.IsAlgebraic K L :=
    basis.isAlgebraic_iff.2 fun i ↦ isAlgebraic_algebraMap (z i)
  have basis₀ : IsTranscendenceBasis ℚ z := basis.of_comp_algebraMap
  -- Let `k` be the exact constants of `K`, and let `ψ` be the logarithm of the least radius.
  let k := algebraicClosure ℚ K
  have hz := (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).1 basis₀
  have : HasDimension k K (d + 1) := hz.hasDimension (.of_comp ℚ k K)
  obtain ⟨ψ, R⟩ := point.exists_isPsiDivisor k
  -- Take the section `f (dz)^ν` over `K`.
  set ν := j + (d + 3) * weightMultiple g ^ 2 + 1
  obtain ⟨f, hf, f_ne⟩ := R.exists_mem_logCanonicalSections hz j
  -- Multiply it by the sections `powers x₀ p` of `H`, transfer the products to `L`, and change to
  -- the coordinates `y` by the chain rule.
  let J := jacobian (partials ℚ (y ∘ ε)) (algebraMap K L ∘ z)
  have J_ne : J ≠ 0 := (hyε.jacobian_ne_zero_iff _).2 basis
  refine ⟨f * J ^ ν, by simp [f_ne, J_ne], fun p O hO a a_below b b_mem b_below δ tangent ↦ ?_⟩
  have chain : jacobian (δ ∘ ε) (algebraMap K L ∘ z) = jacobian δ y * J := by
    rw [hyε.jacobian_chain_rule, jacobian_comp_equiv]
  have mem : b ^ _ * (a ^ j * (powers x p * f)) * (jacobian δ y * J) ^ ν ∈ O :=
    chain ▸ R.map_mem_adjointSections Subtype.prop hz
      (mul_mem_logCanonicalSections (mem_sections_poleDivisor p) hf)
      O hO a a_below b b_mem b_below (δ ∘ ε) (tangent <| ε ·)
  exact Set.mem_of_eq_of_mem (by ring) mem

end PointedCurve



