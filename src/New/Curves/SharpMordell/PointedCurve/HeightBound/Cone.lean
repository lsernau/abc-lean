import Lib.Valuation.Gauss.RatFuncDerivation
import New.Curves.SharpMordell.PointedCurve.Positive

/-!
# Positivity without the tangent vector: from the cone to a slice

This file readies the positivity theorem (`Positive`) for the height bound by removing two defects:
the bad locus contains all places with `ψ ≠ 0`, and extra poles are allowed where `ψ < 0`. The
conductor pays for neither. Let `ξ` be the normal form of a pointed curve over a
field `L ⊇ ℚ`, `2 g + n ≥ 2` (see the glossary in `PointedCurve.Defs`). Let one entry of `powers ξ`
be `1`, which fixes the tangent vector up to a root of unity, and let the entries contain a
transcendence basis. The variety of `L` is then a *slice* of a *cone* with the function field
`L(t)`, like the line `a₄ = 1` in the plane of the `(t⁴ a₄, t⁶ a₆)`. (This `t` is a variable.)

**Result** (`exists_mul_mem_sliceAdjointSections`): on the slice `m (K + D) - j ψ - H` has a
nonzero section without extra poles, where `D` is now the locus on which *no* rescaling of `ξ` is
good, and `K`, `ψ`, `H` are as in `Positive`. The numbers `m`, `j` are bounded, and `m / j` is at
most the `1 + ε` of the height bound. A section on the cone is a Laurent polynomial in
`t`. Each prime divisor of the slice extends to the cone with `|a t| = 1` for the least radius `a`
(Gauss), so with `ψ = 0`. This bounds the coefficients; take the leading one.
-/

open FunctionField Set RatFunc IntermediateField Size

namespace PointedCurve

variable {g n : ℕ} {L : Type} [Field L] [CharZero L] {ξ : WeierstrassCoord g n → L}
    {p₀ : WeierstrassCoord g n}

/-! ### The cone -/

variable (ξ) in
/-- The generic point `t · ξ` of the cone over `ξ`: the same pointed curve over `L(t)`, with the
tangent vector multiplied by the variable `t = X`. A coordinate of weight `w` is multiplied by
`t ^ w` (`scale`). -/
noncomputable def cone : WeierstrassCoord g n → RatFunc L := scale X (C ∘ ξ)

omit [CharZero L] in
/-- On the cone all powers are multiplied by `t ^ weightMultiple g`. -/
theorem powers_cone (p : WeierstrassCoord g n) :
    powers (cone ξ) p = X ^ weightMultiple g * C (powers ξ p) := by
  rw [cone, powers_scale, map_powers]

omit [CharZero L] in
/-- The cone over `ξ` is the cone over `scale a⁻¹ ξ`, in the variable `a t`. -/
theorem cone_eq_scale {a : L} (ha : a ≠ 0) : cone ξ = scale (C a * X) (C ∘ scale a⁻¹ ξ) := by
  rw [map_scale, scale_scale, mul_right_comm, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul, cone]

/-- The cone is `(a t) (a⁻¹ ξ)`, so it is defined over `ℚ(a⁻¹ ξ)(a t)`. -/
theorem adjoin_cone_le {a : L} (ha : a ≠ 0) : adjoin ℚ (range (cone ξ)) ≤
    (adjoin ℚ (range (scale a⁻¹ ξ)))⟮C a * X⟯.restrictScalars ℚ := by
  set Y := adjoin ℚ (range (scale a⁻¹ ξ))
  rw [adjoin_le_iff, range_subset_iff, cone_eq_scale ha]
  exact fun p ↦ scale_mem (mem_adjoin_simple_self Y _)
    (Y⟮C a * X⟯.algebraMap_mem ⟨_, subset_adjoin ℚ _ (mem_range_self p)⟩)

/-! ### Sections on the slice -/

variable {d N j m : ℕ} {z : Fin d → L}

variable (ξ z m j) in
/-- The *adjoint sections* on the slice, those of `m (K + D) - j ψ`, written `f (dz₁ ∧ ⋯ ∧ dz_d)^m`
for functions `z`. Here `D` is the locus on which no rescaling of `ξ` has good reduction and `ψ` is
the logarithm of the least radius. The condition: for each prime divisor `O` and each `a ≠ 0` of
size at most all radii of `ξ` there (`IsBelowRadii`), the form `a ^ j f (dz)^m` has logarithmic
poles along the bad locus of `x = a⁻¹ ξ` (`formsAt`, with tangency tested on `ℚ(x)`). For `j = 0`
this imitates the `m`-canonical forms with logarithmic poles along `D`. -/
def sliceAdjointSections : Set L :=
  {f | ∀ O, IsDivisorial ℚ O → ∀ a ≠ 0, IsBelowRadii ξ O a → letI x := scale a⁻¹ ξ
    a ^ j * f ∈ formsAt ℚ {V | IsGoodAt x V}ᶜ O z m (adjoin ℚ (range x))}

variable (hξ : IsModuliPoint ξ) (one : powers ξ p₀ = 1)
    (hz : IsTranscendenceBasis ℚ z)

section

variable {f : RatFunc L}
    (hf : f ∈ adjointSections (cone ξ) (Sum.elim (C ∘ z) fun _ : Unit ↦ X) N j m)
include hf

include hξ hz in
/-- **A section on the cone is a Laurent polynomial in `t`.** The cone is the variety of `L(t)`,
with the Weierstrass coefficients `ξ` rescaled by `t`. On it `K + D` is the logarithmic canonical
class and `ψ` the logarithm of the least radius (`IsRadius`). If
`f (dz ∧ dt)^m` is a section of `m (K + D) - j ψ + N ψ⁻` (`adjointSections`), then
`t ^ (N + j + m) f` is a polynomial over `L` of degree at most `N`. -/
theorem exists_polynomial_of_mem_adjointSections :
    ∃ P : Polynomial L, P.natDegree ≤ N ∧ algebraMap _ (RatFunc L) P = X ^ (N + j + m) * f := by
  -- It is enough to bound `f` at each place `U` over `L`, with a factor `γ ^ N` where `γ` and
  -- `γ t` lie in `U`. There the parameter `t` is below the radii, and so is `γ t`.
  refine exists_natDegree_le_of_pole_le fun U hU γ hγ cancels ↦ ?_
  show γ ^ N * (X ^ (N + j + m) * f) ∈ U
  have good : IsGoodAt (C ∘ ξ) U := hξ.isGoodAt hU.isOver
  have below : IsBelowRadii (cone ξ) U X := good.isBelowRadii_scale X_ne_zero
  have multiple : IsBelowRadii (cone ξ) U (γ * X) :=
    below.mono (by grw [map_mul, (U.valuation_le_one_iff γ).2 hγ, one_mul])
  -- Test the section on `t ∂/∂t` and the `∂/∂zᵢ`, whose Jacobian is `t`. They are tangent, since
  -- the cone is good where `t` is a unit.
  obtain ⟨θ, jacobian_eq : jacobian θ (Sum.elim (C ∘ z) _) = X, log⟩ :=
    exists_logarithmic_derivations_at_place transcendental_X RatFunc.adjoin_X hz hU
  have tangent (l) : IsTangentAt {V | IsGoodAt (cone ξ) V}ᶜ U (θ l) (adjoin ℚ (range (cone ξ))) :=
    (log l).mono (mt good.scale) (subset_univ _)
  have tested : (γ * X) ^ N * (X ^ j * f) * X ^ m ∈ U := by
    simpa only [jacobian_eq] using hf U hU.restrictScalars X below _ cancels multiple θ tangent
  exact mem_of_eq_of_mem (by ring) tested

/-- The coefficients of a section on the cone (the variety of `L(t)`) are sections on the slice
(that of `L`), and no longer have extra poles. Here `K + D` is the logarithmic canonical class and
`ψ` the logarithm of the least radius. Let `f (dz ∧ dt)^m` be a section of
`m (K + D) - j ψ + N ψ⁻` on the cone and let `P = t ^ (N + j + m) f` be a polynomial. For
`i + e = N` the `i`-th coefficient of `P` is a section of `m (K + D) - (j + e) ψ` on the slice. -/
theorem coeff_mem_sliceAdjointSections {P : Polynomial L}
    (hP : algebraMap _ (RatFunc L) P = X ^ (N + j + m) * f) {i e : ℕ} (hi : i + e = N) :
    P.coeff i ∈ sliceAdjointSections ξ (j + e) m z := by
  -- Let `a` be below the radii at the divisor `O`, and let the fields `δ` be tangent for `a⁻¹ ξ`.
  intro O hO a ha below δ log
  set J := jacobian δ z
  show a ^ (j + e) * P.coeff i * J ^ m ∈ O
  -- At the Gauss extension `U` for `s = a t` this unit is below the radii of the cone.
  let s := C a * X
  obtain ⟨U, rfl : U.comap C = O, divisor, gauss : U.valuation.IsGaussFamily L fun _ ↦ s⟩ :=
    exists_isDivisorial_isGaussFamily (transcendental_algebraMap_mul transcendental_X ha)
      trdeg_le_one hO
  have s_mem : s ∈ U := U.mem_of_valuation_le_one s (gauss.le_one ())
  have below_cone : IsBelowRadii (cone ξ) U s := by
    simpa only [s, mul_comm] using! below.map.scale X_ne_zero
  have good_cone (good : IsGoodAt (scale a⁻¹ ξ) (U.comap C)) : IsGoodAt (cone ξ) U :=
    cone_eq_scale ha ▸ good.map.scale (gauss.valuation_eq_one ())
  -- The fields `δ` extend, together with `t ∂/∂t`, to fields `θ` that are logarithmic on
  -- `Y(s)`, `Y = ℚ(a⁻¹ ξ)`, for the boundary `Δ` above the bad locus of `a⁻¹ ξ`. The field `Y(s)`
  -- contains the cone, and `U ∈ Δ` if the cone is bad at `U`. So they are tangent for the cone.
  let Y := adjoin ℚ (range (scale a⁻¹ ξ))
  obtain ⟨θ, monomials, extension : ∀ l, IsTangentAt _ U (θ l) Y⟮s⟯⟩ :=
    exists_logarithmic_derivations_at_gauss gauss Y z fun l ↦ (log l).mono id Subtype.range_coe.le
  have value : jacobian θ (Sum.elim (C ∘ z) fun _ ↦ X) = X * C J := by
    simpa [s, ha] using monomials a⁻¹ 1
  have tangent (l) : IsTangentAt {V | IsGoodAt (cone ξ) V}ᶜ U (θ l) (adjoin ℚ (range (cone ξ))) :=
    (extension l).mono (mt good_cone) (adjoin_cone_le ha)
  -- Test the section on the fields `θ`.
  have tested : s ^ N * (s ^ j * f) * (X * C J) ^ m ∈ U := by
    simpa only [value] using hf U divisor s below_cone s s_mem below_cone θ tangent
  -- This is a multiple of `P`, and the Gauss valuation of `P` bounds its coefficients.
  have multiple : C (a ^ (j + e) * J ^ m * a ^ i) * P.aeval X =
      s ^ N * (s ^ j * f) * (X * C J) ^ m := by
    simp only [s, aeval_X_left_eq_algebraMap, hP, ← hi, map_mul, map_pow]
    ring
  rw [mul_right_comm]
  exact gauss.mul_coeff_mem_of_mul_aeval_mem ha (mem_of_eq_of_mem multiple tested)

end

include hξ one hz in
/-- **Positivity on the slice.** Let `L` have a transcendence basis `z` over `ℚ` that consists of
`d` entries of `powers ξ`, and let one entry be `1`. For each `k` there are `m` and `j > 0`,
bounded in terms of `g`, `n`, `d` and `k`, with `m / j ≤ 1 + 1 / (k + 1)`, and an `f ≠ 0` whose
product with each entry of `powers ξ` lies in `sliceAdjointSections`. That is, `f (dz)^m` is a
section of `m (K + D) - j ψ - H`, where `H` is the hyperplane class of `powers ξ`. The bound is
stated with the fast growing sequence `𝒮`: if the level `s` is large for `g` and `n` and
`d, k ≤ 𝒮 s`, then `m, j ≤ 𝒮 (s + 20)`. Twenty levels are ample for the few sums and products that
give `m` and `j`. -/
theorem exists_mul_mem_sliceAdjointSections (subset : range z ⊆ range (powers ξ))
    {s k : ℕ} (hs : g + n + 1000 ≤ s) (hd : d ≤ 𝒮 s) (hk : k ≤ 𝒮 s) :
    ∃ m j : ℕ, ∃ f ≠ 0, (∀ q, powers ξ q * f ∈ sliceAdjointSections ξ j m z) ∧
      0 < j ∧ (m / j : ℝ) ≤ 1 + 1 / (k + 1) ∧ m ≤ 𝒮 (s + 20) ∧ j ≤ 𝒮 (s + 20) := by
  -- The field `L(t)` is algebraic over the powers of the cone: `t` is a root of one of them, and
  -- each `z i` is a quotient of two.
  have basis := hz.sumElim_algebraMap isTranscendenceBasis_X
  let R := Algebra.adjoin ℚ (range (powers (cone ξ)))
  have power (q) : IsAlgebraic R (X ^ weightMultiple g * C (powers ξ q)) :=
    powers_cone (ξ := ξ) q ▸ .of_mem (Algebra.subset_adjoin ⟨q, rfl⟩)
  have parameter : IsAlgebraic R (X ^ weightMultiple g : RatFunc L) := by
    simpa [one] using power p₀
  have coordinate (i) : IsAlgebraic R (C (z i)) := by
    obtain ⟨q, eq⟩ := subset ⟨i, rfl⟩
    exact .of_mul (by simp [X_ne_zero]) parameter (eq ▸ power q)
  have : Algebra.IsAlgebraic R (RatFunc L) :=
    basis.isAlgebraic_iff.2 (Sum.rec coordinate fun _ ↦ parameter.of_pow (weightMultiple_pos g))
  -- Positivity on the cone gives a section `f` whose weight `m` exceeds `j` by some `c + 1`, so
  -- take `j = (k + 1) (c + 1)`. The section on the slice is the leading coefficient of its
  -- polynomial `P`, of degree `c - e`.
  have point : IsModuliPoint (cone ξ) := (hξ.map C).scale X_ne_zero
  let c := (d + 3) * weightMultiple g ^ 2
  let j := (k + 1) * (c + 1)
  let m := j + c + 1
  obtain ⟨f, f_ne, hf : ∀ q, powers (cone ξ) q * f ∈ adjointSections (cone ξ) _ c j m⟩ :=
    point.exists_mul_mem_adjointSections (d := d) basis (by simp) j
  obtain ⟨P, degree_le : P.natDegree ≤ c,
      hP : algebraMap _ (RatFunc L) P = X ^ (c + j + m) * (powers (cone ξ) p₀ * f)⟩ :=
    exists_polynomial_of_mem_adjointSections hξ hz (hf p₀)
  have lead_ne : P.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.2 fun zero ↦ by
      simp [zero, powers_cone, one, X_ne_zero, f_ne] at hP
  obtain ⟨e, he : c = P.natDegree + e⟩ := Nat.exists_eq_add_of_le degree_le
  -- The polynomial that belongs to another power `q` is `P` times that entry of `powers ξ`, as
  -- the entry `p₀` is `1`.
  have section_mul (q) : powers ξ q * P.leadingCoeff ∈ sliceAdjointSections ξ (j + e) m z := by
    have hP' : algebraMap _ (RatFunc L) (.C (powers ξ q) * P : Polynomial L) =
        X ^ (c + j + m) * (powers (cone ξ) q * f) := by
      simp only [map_mul, map_one, algebraMap_C, hP, powers_cone, one]
      ring
    rw [Polynomial.leadingCoeff, ← Polynomial.coeff_C_mul]
    exact coeff_mem_sliceAdjointSections (hf q) hP' he.symm
  -- The pair `m`, `j + e` is bounded, and has the required ratio.
  have W_le : weightMultiple g ≤ 𝒮 s := weightMultiple_le_size
  have e_le : e ≤ 𝒮 (s + 5) := (he.ge.trans' le_add_self).trans (by small)
  have ratio : (m : ℝ) / (j + e) ≤ 1 + 1 / (k + 1) :=
    calc (m : ℝ) / (j + e) ≤ m / j := by grw [← e.cast_nonneg, add_zero]
      _ = 1 + 1 / (k + 1) := by
        push_cast [m, j]
        field
  exact ⟨m, j + e, P.leadingCoeff, lead_ne, section_mul,
    by positivity, mod_cast ratio, by small, by small⟩

end PointedCurve
