import Lib.Elimination.ComplexPoints.Siegel
import Lib.Field.Adjoin
import Lib.Polynomial.Roots.PowerSum
import Lib.Ramification.SmallDisc
import Lib.Ramification.SmallSeries
import New.Shimura.GaloisOrbit.Families.FewBranches

/-!
# An auxiliary function that vanishes along prescribed branches

The step "Dichotomy" bounds the primes at which a pair of points degenerates by the product formula;
this file constructs the function to which it is applied. Let `E` be the function field of a family
`R` of pairs with level structure `Λ`, of degree `N` over `ℚ(t)`, `t` independent, unramified off
the discriminant `h = 0` of the base `𝓜`. Take the monomial curve with exponents `b` through the
generic point `t`, such as `(t₀ T, t₁ T²)`. A *branch* is an embedding `φ` of `E` in `ℂ⸨X⸩` with
`t i ↦ t i T ^ b i`, for `T = X ^ e`. Modulo each such prime of good reduction at which this curve
resolves `𝓜`, the pair lies on a branch from the set `B` of `gluingBranches`; a function that
vanishes along `B` is then very divisible at all of them.
A *twist* of a branch (unrelated to those of a cover) applies an automorphism to the coefficients
and scales `X`. Example: for `E = ℚ(√t)`, `h = t`, `b = 1` and `e = 2` the branches are
`√t ↦ ± √t X`, and `X ↦ -X` swaps them. The twists that keep the curve permute `B`.

Main result (`FamilyThroughPair.exists_auxiliary`): if `|B| / N` is small, some `f ≠ 0` of bounded
size vanishes along `B` to an order that is a large multiple of its degree.
It suffices that the sums `∑_{φ ∈ B} φ(u ^ k f)` vanish to this order, for a primitive element `u`
integral over `ℤ[t]`, with minimal polynomial `P`: then `P'(u) f` vanishes along each branch.
As the `t i` are independent, some automorphism `τ` of `ℂ` multiplies each by
`(2 ^ e) ^ b i`; with `X ↦ X / 2` it keeps the curve, so fixes the sums. Hence their coefficients
are eigenvectors of `τ` for different eigenvalues, and a truncated sum that vanishes at `T = 1` is
zero. Siegel's lemma solves these equations. `Families.DegeneratePlaces` uses the function.
-/

open IntermediateField LaurentSeries MvPolynomial Module Ramification Size
open Set (range mem_range_self)
open scoped Finset UpperHalfPlane

variable {d e N L r s : ℕ} {σ : GrowthScale} {b : Fin d → ℕ}

/-! ### Small functions and their series

A function has *growth* `(g, D)` (`IsIntegralOfGrowth g D t`) if it is integral over `ℤ[t]` and at
most `2 ^ g max(1, |t|) ^ D` at complex points. A polynomial has *size* `g` if it has degree at most
`g` and `ℓ¹` norm at most `2 ^ g`, and a *root of size* `g` (`smallPolyRoots`) is a root of such a
nonzero polynomial. `m ≤ f.orderTop` says that the series `f` vanishes to order `m`.

Bounds are terms of a sequence with `σ s ^ σ.dim s ≤ σ (s + 1)` (`GrowthScale`), where the second
sequence `σ.dim` bounds exponents such as `d`. *Small* means at most `σ (s + c)` for a numeral `c`,
when `σ s` bounds the given quantities. Two indices occur: `σ r` bounds `b` and `h`, and
`σ s` bounds the field `E`. The bound asked of `|B| / N` depends on `r` alone, because the level
structure, and with it `E`, is chosen afterwards so as to meet it. -/

namespace AffineBranch

variable {t : Fin d → ℂ} {E : IntermediateField (adjoin ℚ (range t)) ℂ} {φ : E →+* ℂ⸨X⸩} {f : E}

/-- Let `u` have degree `N` over `ℚ(t)`, and let its powers up to `N` have growth `(g, D)`. There
are `N D ^ d` linearly independent functions of growth `(g, (d + 1) D)`: the monomials `t ^ μ u ^ j`
with all `μ i < D` and `j < N`. -/
theorem exists_linearIndependent_isIntegralOfGrowth (independent : AlgebraicIndependent ℚ t) {u : E}
    {D g : ℕ} (degree : (minpoly (adjoin ℚ (range t)) u).natDegree = N)
    (growth : ∀ j ≤ N, IsIntegralOfGrowth g D t ((u : ℂ) ^ j)) : ∃ b : (Fin d → Fin D) × Fin N → E,
      LinearIndependent ℤ b ∧ ∀ i, IsIntegralOfGrowth g ((d + 1) * D) t (b i : ℂ) := by
  let x (i) : adjoin ℚ (range t) := ⟨t i, subset_adjoin _ _ (mem_range_self i)⟩
  let monomial (μ : Fin d → Fin D) : adjoin ℚ (range t) := ∏ i, x i ^ (μ i : ℕ)
  refine ⟨fun (μ, j) => monomial μ • u ^ (j : ℕ), ?_, fun ⟨μ, j⟩ => ?_⟩
  · -- The monomials in `t` are independent over `ℤ`, and the powers of `u` over `ℚ(t)`. By the
    -- tower law, their products are independent over `ℤ`.
    subst degree
    have free : AlgebraicIndependent ℤ x :=
      (independent.of_comp (x := x) (val _)).restrictScalars Int.cast_injective
    have exponents : Function.Injective fun μ : Fin d →
        Fin D => Finsupp.equivFunOnFinite.symm (Fin.val ∘ μ) :=
      Finsupp.equivFunOnFinite.symm.injective.comp Fin.val_injective.comp_left
    have monomials : LinearIndependent ℤ monomial := by
      simpa [monomial, Finsupp.prod_fintype, Function.comp_def] using
        (algebraicIndependent_iff_linearIndependent_monomials.1 free).comp _ exponents
    exact (linearIndependent_smul monomials (linearIndependent_pow u) :)
  · have power (i) : IsIntegralOfGrowth 0 D t (t i ^ (μ i : ℕ)) :=
      .mono ((IsIntegralOfGrowth.self t i).pow _) le_rfl (by simp)
    simpa [monomial, x, add_mul, IntermediateField.smul_def] using
      (IntegrallyDominates.prod (I := .univ) fun i _ => power i).mul (growth j j.is_lt.le)

/-- The unknowns outnumber the conditions in the use of Siegel's lemma in `exists_auxiliary`. The
unknowns are the coefficients of `N D ^ d` monomials `t ^ μ u ^ j`. With `c = σ r` and
`L = (d + 2) D c`, making `n` sums vanish to order `L` takes `n ((c + 1) L + 1) ^ d` linear
conditions. These are fewer if `n / N ≤ 1 / σ (r + 10)`, since the scale `σ` allows a `d`-th power
per step. -/
theorem card_conditions_lt_card_unknowns {n D : ℕ} (hd : d ≤ σ.dim r) (hN : 0 < N) (hD : 0 < D)
    (few : n * σ (r + 10) ≤ N) :
    n * ((σ r + 1) * ((d + 2) * D * σ r) + 1) ^ d < N * D ^ d := by
  -- The left side is at most `c n D ^ d` with `c` small, and `c n < N`.
  let u := (d + 2) * ((σ r + 1) * σ r) + 1
  have c_lt : u ^ d < σ (r + 10) := by
    unfold u
    small
  have c_mul_lt : n * u ^ d < N := by
    generalize u ^ d = c at c_lt
    nlinarith only [few, c_lt, hN]
  have le : (σ r + 1) * ((d + 2) * D * σ r) + 1 ≤ u * D := by
    unfold u
    linarith only [hD]
  calc _ ≤ n * u ^ d * D ^ d := by grw [le, mul_pow, mul_assoc]
    _ < N * D ^ d := by gcongr

variable (independent : AlgebraicIndependent ℚ t) [FiniteDimensional (adjoin ℚ (range t)) E]
  (hd : d ≤ σ.dim s) (N_le : finrank (adjoin ℚ (range t)) E ≤ σ s)
include independent hd N_le

/-- The series of a small function along a branch satisfies a small equation. Let `E` have degree at
most `σ s` over `ℚ(t)`, with `d ≤ σ.dim s` coordinates `t`, and let `f` be integral over `ℤ[t]` and
at most `2 ^ σ s max (1, |t|) ^ σ s`. Along a branch of index `1` with small exponents `b`, the
series `φ f` is a root of a polynomial over `ℤ[X, t]` of degree and logarithmic height at most
`σ (s + 20)`. -/
theorem IsPuiseuxBranch.mem_smallPolyRoots (hφ : IsPuiseuxBranch 1 b t φ)
    (hb : ∀ i, b i ≤ σ (s + 1)) (growth : IsIntegralOfGrowth (σ s) (σ s) t (f : ℂ)) :
    φ f ∈ smallPolyRoots (σ (s + 20)) (arcParameters (range t)) := by
  -- It is a small root over the monomials, as `f` is over `t`. These are small polynomials.
  let t' (i) : E := ⟨t i, generator_mem_intermediateField E i⟩
  have in_ℂ : (f : ℂ) ∈ smallPolyRoots (σ (s + 10)) (range t) :=
    growth.mem_smallPolyRoots independent (by simpa using hd)
      ((natDegree_minpoly_le_finrank f.2).trans N_le)
  have root : φ f ∈ smallPolyRoots (σ (s + 10)) (range (φ ∘ t')) := by
    rwa [Set.range_comp, map_mem_smallPolyRoots_iff φ.injective,
      ← map_mem_smallPolyRoots_iff (algebraMap E ℂ).injective, ← Set.range_comp]
  have monomial (i) : φ (t' i) ∈ smallPolyValues (σ (s + 10)) (arcParameters (range t)) := by
    have small : HahnSeries.C (t i) * .single 1 1 ^ b i ∈
        smallPolyValues (σ (s + 10)) (arcParameters (range t)) := by
      small [hb i]
    simpa [t', hφ i, HahnSeries.single_mul_single, mul_comm] using small
  have over_t := mem_smallPolyRoots_of_subset_smallPolyValues root (Set.range_subset_iff.2 monomial)
  exact mem_smallPolyRoots_of_le over_t (by omega)

/-- The coefficients of a small function along a branch are small roots. Let `E`, `t` and `f` be as
in `IsPuiseuxBranch.mem_smallPolyRoots`, and let `σ s` bound the exponents and `n`. The coefficient
of `(X ^ e) ^ n` in `φ f` is a root of a polynomial over `ℤ[t]` of degree and logarithmic height at
most `σ (s + 66)`, whatever the index `e`. -/
theorem IsPuiseuxBranch.coeff_mem_smallPolyRoots [NeZero e] (hφ : IsPuiseuxBranch e b t φ)
    (hb : ∀ i, b i ≤ σ s) (growth : IsIntegralOfGrowth (σ s) (σ s) t (f : ℂ)) {n : ℕ}
    (hn : n ≤ σ s) : (φ f).coeff (e * n) ∈ smallPolyRoots (σ (s + 66)) (range t) := by
  -- The branch is `ψ (X ^ m)`, where `e = k m` with `k` at most the degree of `E`.
  obtain ⟨k, k_le, m, _, ψ, index : e = k * m, branch, φ_eq⟩ := hφ.exists_substXPow_eq
  have coeff_eq : (φ f).coeff (e * n) = (ψ f).coeff (k * n : ℕ) := by
    rw [← coeff_substXPow m (ψ f), φ_eq]
    simp [index, mul_assoc, mul_left_comm]
  -- The series `ψ f` is a small root without a pole, so its first coefficients are small roots.
  have exponent (j) : k * b j ≤ σ (s + 1) := by small [k_le.trans N_le, hb j]
  have series : ψ f ∈ smallPolyRoots (σ (s + 20)) (arcParameters (range t)) :=
    branch.mem_smallPolyRoots independent hd N_le exponent growth
  exact coeff_eq ▸ AffineBranch.coeff_mem_smallPolyRoots series
    (branch.zero_le_orderTop growth.isIntegral) (by small [k_le.trans N_le])

omit independent hd in
/-- **From sums over branches to single branches.** Let `u` be a primitive element of `E` of growth
`(σ s, σ s)`, with minimal polynomial `P` of degree at most `σ s`, and `B` a finite set of branches.
If the sums `∑_{φ ∈ B} φ (u ^ k f)` have order at least `n` for all `k < |B|`, then so has each
`φ (w f)`, `φ ∈ B`, where `w = P' (u)`. -/
theorem le_orderTop_derivative_mul {B : Finset (E →+* ℂ⸨X⸩)}
    (branch : ∀ φ ∈ B, IsPuiseuxBranch e b t φ) {u : E}
    (growth : IsIntegralOfGrowth (σ s) (σ s) t (u : ℂ)) (primitive : (adjoin ℚ (range t))⟮u⟯ = ⊤)
    {n : ℤ} (sums : ∀ k < #B, n ≤ (∑ φ ∈ B, φ (u ^ k * f)).orderTop) (hφ : φ ∈ B)
    {w : E} (hw : w = (minpoly (adjoin ℚ (range t)) u).derivative.aeval u) :
    n ≤ (φ (w * f)).orderTop := by
  -- The branches agree on `K = ℚ(t)`. So the series of `u` are distinct roots of one polynomial.
  let K := adjoin ℚ (range t)
  let χ := φ.comp (algebraMap K E)
  have series (ψ : B) (Q : Polynomial K) : (Q.map χ).eval (ψ.1 u) = ψ.1 (Q.aeval u) := by
    rw [Q.aeval_def, Q.hom_eval₂, Q.eval_map, (branch ψ ψ.2).comp_algebraMap_eq (branch φ hφ)]
  let P := (minpoly K u).map χ
  have root (ψ : B) : P.IsRoot (ψ.1 u) := by simp [P, series]
  have distinct : Function.Injective fun ψ : B ↦ ψ.1 u := fun ψ ψ' eq ↦
    Subtype.ext ((branch ψ ψ.2).eq_of_apply_eq (branch ψ' ψ'.2) primitive eq)
  -- The roots and the coefficients have no pole, as they come from integral functions.
  have regular (ψ : B) {c : E} (integral : c.1 ∈ integralOver ℤ (range t)) : Valued.v (ψ.1 c) ≤ 1 :=
    (le_orderTop_iff_valuation_le (n := 0)).1 ((branch ψ ψ.2).zero_le_orderTop integral)
  have coeff_le (k) : Valued.v (P.coeff k) ≤ 1 := by
    rw [Polynomial.coeff_map, minpoly_eq]
    exact regular ⟨φ, hφ⟩ (c := algebraMap K E _)
      (growth.coeff_minpoly ((natDegree_minpoly_le_finrank u.2).trans N_le) k).isIntegral
  -- Hence the power sums bound each term times the derivative.
  replace sums : ∀ k < Fintype.card B, Valued.v (∑ ψ : B, ψ.1 u ^ k * ψ.1 f) ≤ .exp (-n) := by
    simpa [le_orderTop_iff_valuation_le, ← B.sum_attach] using sums
  have term : Valued.v (P.derivative.eval (φ u) * φ f) ≤ .exp (-n) :=
    Valued.v.map_eval_derivative_mul_le (regular · growth.isIntegral) coeff_le distinct root sums
      ⟨φ, hφ⟩
  rwa [Polynomial.derivative_map, series ⟨φ, hφ⟩, ← hw, ← map_mul,
    ← le_orderTop_iff_valuation_le] at term

omit independent hd in
/-- Let `f` be integral over `ℤ[t]` and at most `2 ^ σ s max (1, |t|) ^ σ s`, with minimal
polynomial `P` over `ℚ(t)`, and let `[E : ℚ(t)] ≤ σ s`. Then `P' (f)` has the same properties with
`s + 6`. -/
theorem isIntegralOfGrowth_derivative_minpoly (growth : IsIntegralOfGrowth (σ s) (σ s) t (f : ℂ)) :
    IsIntegralOfGrowth (σ (s + 6)) (σ (s + 6)) t
      ((minpoly (adjoin ℚ (range t)) f).derivative.aeval f : E) := by
  -- It is the sum of the terms `c (k + 1) (k + 1) f ^ k`, `k < σ s`, for the coefficients `c` of
  -- `P`.
  rw [minpoly_eq]
  set P := minpoly (adjoin ℚ (range t)) f.1
  have degree_le : P.natDegree ≤ σ s := (natDegree_minpoly_le_finrank f.2).trans N_le
  have lt : P.derivative.natDegree < σ s := by grind [P.natDegree_derivative_le, σ.one_le s]
  let term (k : Fin (σ s)) : ℂ := P.coeff (k + 1) * (k + 1 : ℕ) * f ^ (k : ℕ)
  have expand : (P.derivative.aeval f : E) = ∑ k, term k := by
    simp [term, Polynomial.aeval_eq_sum_range' lt, Finset.sum_range, P.coeff_derivative,
      IntermediateField.smul_def]
  -- Each of the three factors has small growth.
  have term_growth (k) : IsIntegralOfGrowth (σ (s + 5)) (σ (s + 5)) t (term k) :=
    have coeff := growth.coeff_minpoly degree_le (k + 1)
    have factor : IsIntegralOfGrowth (σ s) 0 t (k + 1 : ℕ) :=
      .natCast (GrowthScale.le_two_pow_of_le k.is_lt)
    .mono ((coeff.mul factor).mul (growth.pow k)) (by small [k.is_lt.le]) (by small [k.is_lt.le])
  have sum : IsIntegralOfGrowth (σ (s + 5) + σ s) (σ (s + 5)) t (∑ k, term k) :=
    .sum (GrowthScale.le_two_pow_of_le (by simp)) fun k _ ↦ term_growth k
  rw [expand]
  exact sum.mono (by small) (by small)

end AffineBranch

/-! ### Sums over the gluing branches

From here on `t = 𝓜.t`, `E = 𝔮.functionField Λ` for a generic member `𝔮` of the family, and `B`
lists the gluing branches. -/

namespace UniformizedModel.PairChart.FamilyThroughPair

open AffineBranch

variable {Pt : Type} [TopologicalSpace Pt] {M : UniformizedModel Pt} {x : Bool → Pt}
  {X Z : ℕ} {C : M.PairChart x} {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z}
  {R : C.FamilyThroughPair 𝓜} {𝔮 : R.GenericMember} {Λ Λ' : M.Cover}
  {le : 𝔮.functionField Λ ≤ 𝔮.functionField Λ'} {f : 𝔮.functionField Λ}

local notation "B" => gluingBranches le e b

variable (le e b L f) in
/-- The sum of the coefficients of `(X ^ e) ^ i`, `i < L`, in `∑_{φ ∈ B} φ f`: the value at
`T = 1` of this series in `T = X ^ e`, cut off at `T ^ L`. It is the one number that has to vanish
for the series to vanish to order `L`. -/
noncomputable def truncatedSum : ℂ := ∑ i ∈ .range L, (∑ φ ∈ B, φ f).coeff (e * i)

variable (e b le f) in
/-- Twist a branch: apply `τ` to the coefficients and put `μ X` for `X`. If this keeps the monomial
curve, that is `(μ ^ e) ^ b i τ (t i) = t i` for all `i`, it permutes the set `B` of gluing
branches. So each coefficient `a n` of `∑_{φ ∈ B} φ f` satisfies `μ ^ n τ (a n) = a n`. -/
theorem zpow_mul_map_coeff_sum (τ : ℂ ≃+* ℂ) {μ : ℂ} (ne : μ ≠ 0)
    (keeps : weightedSMul b (μ ^ e) (τ ∘ 𝓜.t) = 𝓜.t) (n : ℤ) :
    μ ^ n * τ ((∑ φ ∈ B, φ f).coeff n) = (∑ φ ∈ B, φ f).coeff n := by
  lift μ to ℂˣ using ne.isUnit
  have maps : ∀ φ ∈ B, (twist τ μ).comp φ ∈ B := by
    intro _ mem
    obtain ⟨φ, ⟨branch, glues⟩, rfl⟩ := mem_gluingBranches.1 mem
    exact mem_gluingBranches.2 ⟨_, ⟨branch.twist τ μ keeps, glues.twist τ μ⟩, rfl⟩
  have injective : Set.InjOn (twist τ μ).comp (B : Set (𝔮.functionField Λ →+* ℂ⸨X⸩)) :=
    fun _ _ _ _ ↦ (RingHom.cancel_left (RingHom.injective _)).1
  simp only [HahnSeries.coeff_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_nbij _ maps injective
    (Finset.surjOn_of_injOn_of_card_le _ maps injective le_rfl) fun _ _ ↦ by simp

variable [NeZero e]

/-- **One condition for vanishing to order `L`.** Let `f` be integral over `ℤ[t]`. If the first `L`
coefficients of `∑_{φ ∈ B} φ f` at powers of `T = X ^ e` add up to zero, the sum vanishes to order
`L` in `T`. For the coefficients are homogeneous of different degrees, so cannot cancel. -/
theorem le_orderTop_sum_of_sum_coeff_eq_zero (integral : ↑f ∈ integralOver ℤ (range 𝓜.t))
    (zero : truncatedSum e L b le f = 0) : (e * L : ℤ) ≤ (∑ φ ∈ B, φ f).orderTop := by
  have twists := zpow_mul_map_coeff_sum e b le f
  set S := ∑ φ ∈ B, φ f
  -- Some `τ` multiplies each `t i` by `(2 ^ e) ^ b i`. With `X ↦ X / 2` it keeps the curve.
  have ht := 𝓜.algebraicIndependent
  obtain ⟨τ, scales : τ ∘ 𝓜.t = weightedSMul b (2 ^ e : ℂ) 𝓜.t⟩ :=
    ht.exists_algEquiv_comp_eq (by simpa using ht.weightedSMul b (c := (2 ^ e : ℚ)) (by positivity))
  -- So the coefficient of `(X ^ e) ^ i` is an eigenvector of `τ` over `ℚ` for `(2 ^ e) ^ i`.
  let V (i : ℕ) := End.eigenspace τ.toLinearMap ((2 ^ e) ^ i)
  have eigenvector (i) : S.coeff (e * i) ∈ V i := by
    simpa [V, zpow_mul, inv_mul_eq_iff_eq_mul₀, Algebra.smul_def] using
      twists τ (μ := 2⁻¹) (by simp) (by simp [scales]) (e * i)
  have independent : iSupIndep V := (End.eigenspaces_iSupIndep _).comp
    (pow_right_injective₀ (by positivity) (one_lt_pow₀ one_lt_two (NeZero.ne e)).ne')
  replace zero : ∀ i ∈ Finset.range L, S.coeff (e * i) = 0 :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero V).1 independent _ _ (fun i _ ↦ eigenvector i) zero
  -- The sum has no pole, so a nonzero coefficient has an index `n ≥ 0`.
  have regular : (0 : ℤ) ≤ S.orderTop := (HahnSeries.addVal ℤ ℂ).map_le_sum fun φ hφ ↦
    (isPuiseuxBranch_of_mem_gluingBranches hφ).zero_le_orderTop integral
  refine le_orderTop_iff.2 fun n lt ↦ by_contra fun ne ↦ ?_
  lift n to ℕ using le_of_le_orderTop regular ne
  -- A rotation of order `e` keeps the curve too, so `e` divides `n`.
  have primitive := Complex.isPrimitiveRoot_exp e (NeZero.ne e)
  obtain ⟨i, rfl⟩ : e ∣ n := primitive.dvd_of_pow_eq_one n <| by
    simpa [mul_eq_right₀ ne] using
      twists (.refl ℂ) (primitive.ne_zero (NeZero.ne e)) (by simp [primitive.pow_eq_one]) n
  exact ne (by simpa using zero i (by simpa [NeZero.pos e] using lt))

/-- **Height of the coefficients.** Let `d ≤ σ.dim s`, let `σ s` bound the exponents, `L` and
`[E : ℚ(t)]`, and let at most `σ (s + 1)` functions `f i` be integral
over `ℤ[t]` and at most `2 ^ σ s max (1, |t|) ^ σ s`. The sums of the coefficients of
`(X ^ e) ^ n`, `n < L`, in `∑_{φ ∈ B} φ (f i)` are fractions `P i (t) / β (t)`, where the integer
polynomials `P i` have degree and logarithmic height at most `σ (s + 93)`. -/
theorem exists_mul_truncatedSum_mem_smallPolyValues (hb : ∀ i, b i ≤ σ s) (hd : d ≤ σ.dim s)
    (N_le : finrank 𝓜.baseField (𝔮.functionField Λ) ≤ σ s)
    {ν : Type} [Fintype ν] {f : ν → 𝔮.functionField Λ}
    (growth : ∀ i, IsIntegralOfGrowth (σ s) (σ s) 𝓜.t (f i : ℂ))
    (card_le : Fintype.card ν ≤ σ (s + 1))
    (L_le : L ≤ σ s) : ∃ β : MvPolynomial (Fin d) ℤ, aeval 𝓜.t β ≠ 0 ∧ ∀ i,
      aeval 𝓜.t β * truncatedSum e L b le (f i) ∈ smallPolyValues (σ (s + 93)) (range 𝓜.t) := by
  -- The terms are small roots over `t`, so they have a small common denominator `β`.
  have few : #B ≤ σ s := N_le.trans' <|
    card_le_finrank_of_isPuiseuxBranch fun _ ↦ isPuiseuxBranch_of_mem_gluingBranches
  let a : ν × Fin L × B → ℂ := fun (i, n, φ) ↦ (φ.1 (f i)).coeff (e * n)
  have term : ∀ p, a p ∈ smallPolyRoots (σ (s + 66)) (range 𝓜.t) := fun (i, n, ⟨_, hφ⟩) ↦
    (isPuiseuxBranch_of_mem_gluingBranches hφ).coeff_mem_smallPolyRoots
      𝓜.algebraicIndependent hd N_le
      hb (growth i) (n.is_lt.le.trans L_le)
  obtain ⟨β, -, β_ne, clears :
      ∀ p ∈ _, IsIntegralOfGrowth (σ (s + 69) + 1) (σ (s + 69)) 𝓜.t (aeval 𝓜.t β * a p)⟩ :=
    exists_isIntegralOfGrowth_aeval_mul (I := .univ) (d := σ (s + 69)) (fun p _ ↦ term p)
      (by simpa using by small)
  refine ⟨β, β_ne, fun i ↦ ?_⟩
  -- The coefficients of the sum are fixed by the automorphisms over `ℚ(t)`, so they are rational.
  have fixed (n : ℤ) (τ : Gal(ℂ/𝓜.baseField)) :
      τ ((∑ φ ∈ B, φ (f i)).coeff n) = (∑ φ ∈ B, φ (f i)).coeff n := by
    have keeps : τ ∘ 𝓜.t = 𝓜.t := funext fun j ↦ τ.commutes ⟨_, subset_adjoin ℚ _ ⟨j, rfl⟩⟩
    -- As `τ` keeps `t`, applying it to the coefficients permutes the branches in `B`.
    simpa using zpow_mul_map_coeff_sum e b le (f i) τ (μ := 1) one_ne_zero (by simpa using keeps) n
  have rational : truncatedSum e L b le (f i) ∈ 𝓜.baseField := sum_mem fun n _ ↦
    Subtype.range_val.le (IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv (fixed (e * n)))
  -- The product with `β` is a sum of `L |B|` terms of small growth. A rational function of small
  -- growth is a small polynomial.
  have sum : IsIntegralOfGrowth (σ (s + 69) + 1 + σ s + σ s) (σ (s + 69)) 𝓜.t
      (aeval 𝓜.t β * truncatedSum e L b le (f i)) := by
    simp only [truncatedSum, HahnSeries.coeff_sum, Finset.sum_range, Finset.mul_sum]
    exact .sum (GrowthScale.le_two_pow_of_le (by simpa)) fun n _ ↦
      .sum (GrowthScale.le_two_pow_of_le few) fun φ hφ ↦ clears (i, n, ⟨φ, hφ⟩) (by simp)
  have β_mem : aeval 𝓜.t β ∈ 𝓜.baseField :=
    eval₂_mem (by simp) (Set.range_subset_iff.1 (subset_adjoin ℚ _))
  -- Its size is `d + 2` times the sum of the two growth bounds, which is at most `σ (s + 93)`.
  exact smallPolyValues_mono (by simpa using by small) subset_rfl
    (sum.mem_smallPolyValues 𝓜.algebraicIndependent (mul_mem β_mem rational))

variable (hb : ∀ i, b i ≤ σ r) (hX : X ≤ σ r)
include hb hX

/-- **Growth of the coefficients.** Let `σ r` bound the exponents `b` and the size `X` of `𝓜`, and
fix `L`. There is an integer polynomial `J ≠ 0` with this property. Let `f` be integral over `ℤ[t]`
and at most `2 ^ g max (1, |t|) ^ L`, and let `c` be the sum of the coefficients of `X ^ (e i)`,
`i < L`, in `∑_{φ ∈ B} φ f` (`truncatedSum`). Then `τ (J(t) c) = O((1 + ‖τ t‖) ^ ((σ r + 1) L))`
as `τ` runs through all automorphisms of `ℂ`. This bounds the denominator and degree of `c` as a
function of `t`. -/
theorem exists_denom_truncatedSum_isBigO :
    ∃ J : MvPolynomial (Fin d) ℤ, J ≠ 0 ∧ ∀ {f : 𝔮.functionField Λ} {g : ℕ},
      IsIntegralOfGrowth g L 𝓜.t (f : ℂ) →
        (fun τ : Gal(ℂ/ℚ) ↦ τ (aeval 𝓜.t J * truncatedSum e L b le f)) =O[⊤]
          fun τ ↦ (1 + ‖τ ∘ 𝓜.t‖) ^ ((σ r + 1) * L) := by
  -- Apply Cauchy's inequality to each conjugate branch, on a disc on which the discriminant has no
  -- zero off the centre. Its radius `c` is `|J (τ t)|` over a multiple of a power of `1 + ‖τ t‖`,
  -- and `J ^ L` is the denominator.
  obtain ⟨J, J_ne, J_small, dominates⟩ :=
    𝓜.disc.exists_norm_pow_le_norm_aeval 𝓜.disc_ne_zero (𝓜.isDiscriminant.polySizeLE.mono hX) hb
  refine ⟨J ^ L, pow_ne_zero L J_ne, fun {f g} growth ↦ ?_⟩
  -- It is enough to bound each of the coefficients in the sum.
  simp only [truncatedSum, HahnSeries.coeff_sum, Finset.mul_sum, map_sum]
  refine .fun_sum fun i lt ↦ .fun_sum fun φ hφ ↦
    .of_bound (2 ^ g * (2 * 2 ^ σ r) ^ L) (.of_forall fun τ ↦ ?_)
  have value : τ (aeval 𝓜.t J) = aeval (τ ∘ 𝓜.t) J := (τ : ℂ →+* ℂ).map_aeval 𝓜.t J
  have value_ne : aeval (τ ∘ 𝓜.t) J ≠ 0 := value ▸ (map_ne_zero τ).2
    ((map_ne_zero_iff _ (𝓜.algebraicIndependent.restrictScalars Int.cast_injective)).2 J_ne)
  let c := J.dominanceRadius (σ r) (τ ∘ 𝓜.t)
  have c_pos : 0 < c := div_pos (norm_pos_iff.2 value_ne) (by positivity)
  have c_le : c ≤ 1 := J_small.dominanceRadius_le_one _
  let G := 2 * (2 ^ σ r * (1 + ‖τ ∘ 𝓜.t‖) ^ σ r)
  have ratio : ‖aeval (τ ∘ 𝓜.t) J‖ = G * c := (mul_div_cancel₀ _ (by positivity)).symm
  -- The twist of the branch `φ` by `τ` and `μ`, where `μ ^ e = c`, lies above the conjugate curve
  -- on that disc. It has multiplied the coefficient by `c ^ i`.
  obtain ⟨μ, root⟩ := Complex.exists_units_pow_eq e (c := c) (mod_cast c_pos.ne')
  let y := weightedSMul b (c : ℂ) (τ ∘ 𝓜.t)
  have twisted : IsPuiseuxBranch e b y ((twist τ μ).comp φ) :=
    (isPuiseuxBranch_of_mem_gluingBranches hφ).twist τ μ (by simp [root, y])
  have misses (u : ℍ) : aeval (monomialDisc b y u) 𝓜.disc ≠ 0 := by
    let q := c * Function.Periodic.qParam 1 u
    have q_ne : q ≠ 0 := mul_ne_zero (mod_cast c_pos.ne') (Function.Periodic.qParam_ne_zero _)
    have inside : ‖q‖ ≤ c := by
      grw [norm_mul, Function.Periodic.norm_qParam_lt_one one_pos u.im_pos]
      simp [abs_of_pos c_pos]
    rw [monomialDisc, weightedSMul_weightedSMul, mul_comm, ← norm_pos_iff]
    exact (dominates (τ ∘ 𝓜.t) q inside).trans_lt' (by positivity)
  have cauchy : c ^ i * ‖τ ((φ f).coeff (e * i))‖ ≤ 2 ^ g * (1 + ‖y‖) ^ L := by
    simpa [zpow_mul, root, abs_of_pos c_pos] using norm_coeff_le twisted misses growth (e * i)
  have y_le : ‖y‖ ≤ ‖τ ∘ 𝓜.t‖ := norm_weightedSMul_le (by simpa [abs_of_pos c_pos])
  calc _ = G ^ L * (c ^ L * ‖τ ((φ f).coeff (e * i))‖) := by
        simp [value, ratio, mul_pow, mul_assoc]
    _ ≤ G ^ L * (2 ^ g * (1 + ‖τ ∘ 𝓜.t‖) ^ L) := by
        grw [pow_le_pow_of_le_one c_pos.le c_le (Finset.mem_range.1 lt).le, cauchy, y_le]
    _ = _ := by
        rw [Real.norm_of_nonneg (by positivity)]
        ring

variable (hd : d ≤ σ.dim r) (hr : r ≤ s)
include hd hr

/-- **Siegel's lemma.** Given functions `f m k ∈ E` (`m ∈ μ`, `k ∈ κ`) of growth `(σ s, L)`, there
are integers `z m`, not all zero, such that each `∑_{φ ∈ B} φ (∑ z m f m k)` vanishes to order `L`
in `X ^ e`, if the `|μ|` unknowns outnumber the `|κ| ((σ r + 1) L + 1) ^ d` equations. Here the
exponents and `𝓜` have size `σ r`, `d ≤ σ.dim r`, `r ≤ s`, and `σ s` bounds `L`, `|μ|` and
`[E : ℚ(t)]`. The solution has `|z m| ≤ 2 ^ σ (s + 95)`. -/
theorem exists_small_combination_le_orderTop_sum
    (N_le : finrank 𝓜.baseField (𝔮.functionField Λ) ≤ σ s) (L_le : L ≤ σ s)
    {μ κ : Type} [Fintype μ] [Fintype κ] {f : μ → κ → 𝔮.functionField Λ}
    (growth : ∀ m k, IsIntegralOfGrowth (σ s) L 𝓜.t (f m k : ℂ)) (card_μ : Fintype.card μ ≤ σ s)
    (count : Fintype.card κ * ((σ r + 1) * L + 1) ^ d < Fintype.card μ) :
    ∃ z : μ → ℤ, z ≠ 0 ∧ (∀ m, (z m).natAbs ≤ 2 ^ σ (s + 95)) ∧
      ∀ k, (e * L : ℤ) ≤ (∑ φ ∈ B, φ (∑ m, z m * f m k)).orderTop := by
  -- The sums of the first coefficients are fractions of small height, and `J` makes them
  -- polynomials of low degree. By Siegel's lemma they cancel in a small combination.
  have card_κ : Fintype.card κ ≤ σ s :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans (count.le.trans card_μ)
  obtain ⟨β, β_ne, size⟩ := exists_mul_truncatedSum_mem_smallPolyValues (e := e) (le := le)
    (by small [hb ·]) (by small) N_le (fun p : μ × κ ↦ (growth p.1 p.2).mono le_rfl L_le)
    (by simpa using by small) L_le
  obtain ⟨J, J_ne, degree⟩ := exists_denom_truncatedSum_isBigO (e := e) (L := L) (le := le) hb hX
  obtain ⟨z, z_ne, cancel : ∀ k, ∑ m, z m * truncatedSum e L b le (f m k) = 0, z_le⟩ :=
    𝓜.algebraicIndependent.exists_small_int_relation J_ne β_ne
      (fun m k ↦ degree (growth m k)) (fun m k ↦ size (m, k)) (by small) (by simpa)
  -- The combination is integral, and this one condition makes its sum vanish to order `L`.
  refine ⟨z, z_ne, z_le, fun k ↦ le_orderTop_sum_of_sum_coeff_eq_zero ?_ ?_⟩
  · push_cast
    exact sum_mem fun m _ ↦ mul_mem (intCast_mem _ _) (growth m k).isIntegral
  · simpa [truncatedSum, ← zsmul_eq_mul, Finset.smul_sum, Finset.sum_comm (s := .univ)] using
      cancel k

/-- **The auxiliary function.** If the set `B` of `gluingBranches` is small against the degree `N`
of the function field of the cover `Λ`, a nonzero function vanishes along `B` to a large multiple
`c` of its degree. Precisely, let there be `d ≤ σ.dim r` coordinates `t`, let `c = σ r` bound the
exponents and the size `X` of the equations of `𝓜`, and let `|B| / N ≤ 1 / σ (r + 10)`. For some
`s ≥ r` let `σ s` bound the sheets and the growth of `Λ` (`Cover.size`). For some `D > 0`, some
`f ≠ 0` of growth `(σ (s + 159), D)`, a root of size `σ (s + 169)` over `t`, vanishes to order
`D c` in `X ^ e` along every branch in `B`. -/
theorem exists_auxiliary (size : Λ.size ≤ σ s)
    (share : #B * σ (r + 10) ≤ finrank 𝓜.baseField (𝔮.functionField Λ)) :
    ∃ D > 0, ∃ f : 𝔮.functionField Λ, f ≠ 0 ∧ IsIntegralOfGrowth (σ (s + 159)) D 𝓜.t (f : ℂ) ∧
      ↑f ∈ smallPolyRoots (σ (s + 169)) (range 𝓜.t) ∧
        ∀ φ ∈ B, (e * (D * σ r : ℕ) : ℤ) ≤ (φ f).orderTop := by
  -- The field has a small primitive element `u`.
  obtain ⟨u, primitive, growth : IsIntegralOfGrowth (σ (s + 9)) (σ (s + 9)) 𝓜.t u.1⟩ :=
    𝔮.exists_primitive_element size (hX.trans (σ.mono hr))
  have N_le : finrank 𝓜.baseField (𝔮.functionField Λ) ≤ σ (s + 9) :=
    𝔮.finrank_functionField_le.trans (by small [hX.trans (σ.mono hr)])
  -- Take `f = ∑ z m v m` for monomials `v m` in `t` and `u`, such that the sums over `B` of the
  -- series of `u ^ k f` vanish to order `L` for `k < |B|`. Then `w f` serves, where `w = P' (u)`
  -- for the minimal polynomial `P` of `u`. The levels in the scale:
  -- * `D` bounds the growth of `w` and the exponents of `t`, and has level `s + 15`;
  -- * the number of monomials, `L` and the growth of the `u ^ k v m` have level at most `s + 59`;
  -- * so Siegel's lemma gives `z` of level `s + 59 + 95`, and `w f` has a few levels more.
  set N := finrank 𝓜.baseField (𝔮.functionField Λ)
  set D := σ (s + 15) with hD
  let L := (d + 2) * D * σ r
  have D_le := hD.le
  have d_le : d ≤ σ.dim s := GrowthScale.le_dim_of_level_le hd hr
  have branch : ∀ φ ∈ B, IsPuiseuxBranch e b 𝓜.t φ := fun _ ↦ isPuiseuxBranch_of_mem_gluingBranches
  have few : #B ≤ σ (s + 9) := (card_le_finrank_of_isPuiseuxBranch branch).trans N_le
  have degree_u : (minpoly 𝓜.baseField u).natDegree = N :=
    (Field.primitive_element_iff_minpoly_natDegree_eq ..).1 primitive
  have power {j} (hj : j ≤ σ (s + 9)) : IsIntegralOfGrowth D D 𝓜.t (u ^ j) :=
    .mono (growth.pow j) (by small [hD.ge]) (by small [hD.ge])
  -- The monomials outnumber the conditions, so there are small coefficients `z`.
  obtain ⟨v, linearIndependent, hv : ∀ m, IsIntegralOfGrowth D ((d + 1) * D) 𝓜.t (v m : ℂ)⟩ :=
    exists_linearIndependent_isIntegralOfGrowth 𝓜.algebraicIndependent degree_u
      fun j hj ↦ power (hj.trans N_le)
  let μ := (Fin d → Fin D) × Fin N
  have monomials_le : Fintype.card μ ≤ σ (s + 54) := by
    simpa [μ] using by small
  have product_growth (m) (k : Fin #B) :
      IsIntegralOfGrowth (σ (s + 59)) L 𝓜.t (u ^ (k : ℕ) * v m : 𝔮.functionField Λ) :=
    .mono ((power (k.is_lt.le.trans few)).mul (hv m))
      (by small) (le_mul_of_le_of_one_le (by linarith) (σ.one_le _))
  have count : #B * ((σ r + 1) * L + 1) ^ d < N * D ^ d :=
    card_conditions_lt_card_unknowns hd finrank_pos (σ.one_le _) share
  obtain ⟨z, z_ne, z_le, vanish⟩ : ∃ z : μ → ℤ, z ≠ 0 ∧ (∀ m, (z m).natAbs ≤ 2 ^ σ (s + 154)) ∧
      ∀ k : Fin #B, (e * L : ℤ) ≤ (∑ φ ∈ B, φ (∑ m, z m * (u ^ (k : ℕ) * v m))).orderTop :=
    exists_small_combination_le_orderTop_sum (s := s + 59) hb hX hd (hr := by omega)
      (N_le := by small) (L_le := by small) product_growth
      (card_μ := by small) (count := by simpa [μ, mul_comm N] using count)
  -- The combination `f` is not zero, and inherits the growth of the monomials.
  let f := ∑ m, z m * v m
  have f_ne : f ≠ 0 := fun zero ↦
    z_ne (funext (Fintype.linearIndependent_iff.1 linearIndependent z (by simpa using zero)))
  have f_growth : IsIntegralOfGrowth (σ (s + 154) + D + σ (s + 54)) ((d + 1) * D) 𝓜.t f := by
    simpa [f] using IntegrallyDominates.sum (I := .univ)
      (GrowthScale.le_two_pow_of_le monomials_le) fun m _ ↦
      (IntegrallyDominates.intCast (z_le m)).mul (hv m)
  have sums (k) (hk : k < #B) : (e * L : ℤ) ≤ (∑ φ ∈ B, φ (u ^ k * f)).orderTop := by
    simpa only [f, Finset.mul_sum, mul_left_comm (u ^ k)] using vanish ⟨k, hk⟩
  -- So `w f` vanishes to order `L` along each branch. It is not zero, as `P` is separable.
  let w := (minpoly 𝓜.baseField u).derivative.aeval u
  have vanishes (φ) (hφ : φ ∈ B) : (e * L : ℤ) ≤ (φ (w * f)).orderTop :=
    le_orderTop_derivative_mul N_le branch growth primitive sums hφ rfl
  have w_ne : w ≠ 0 := (Algebra.IsSeparable.isSeparable _ u).aeval_derivative_ne_zero (by simp)
  -- It has the degree `(d + 2) D = L / σ r` and small growth, so a small equation.
  have w_growth : IsIntegralOfGrowth D D 𝓜.t w := isIntegralOfGrowth_derivative_minpoly N_le growth
  have total : IsIntegralOfGrowth (σ (s + 159)) ((d + 2) * D) 𝓜.t (w * f :) :=
    .mono (w_growth.mul f_growth) (by small) (by linarith)
  have root : ↑(w * f) ∈ smallPolyRoots (σ (s + 169)) (range 𝓜.t) :=
    (total.mono le_rfl (by small)).mem_smallPolyRoots 𝓜.algebraicIndependent
      (by simpa using by small) ((natDegree_minpoly_le_finrank (w * f).2).trans (by small))
  exact ⟨(d + 2) * D, Nat.mul_pos (by omega) (σ.one_le _), w * f, mul_ne_zero w_ne f_ne, total,
    root, vanishes⟩

end UniformizedModel.PairChart.FamilyThroughPair
