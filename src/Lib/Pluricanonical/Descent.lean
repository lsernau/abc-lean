import Lib.Birational.Effective.Theorem
import Lib.Valuation.Divisorial.Tower

/-!
# Descent of a logarithmic form by the norm

This file takes the norm of a logarithmic form with an algebraic coefficient, to get logarithmic
forms over the base field. Let `K` be a finitely generated field of characteristic zero, with a
boundary `Δ` (a set of valuation rings) and algebraically independent elements `t`. Let `s ≠ 0`, in
an extension `Ω` of `K`, be algebraic over `ℚ(t)`. Suppose that `s (dt)^m` and its multiples by the
`t i` have only logarithmic poles, and these along `Δ` (`IsLogRegularAbove`). Then the `t i` are
algebraic over the ratios of the forms `g (dt)^l` with `g ∈ K` and only logarithmic poles along `Δ`,
for some `l` bounded in terms of the number of the `t i`
(`isAlgebraicOverFormRatios_of_isAlgebraic`). The norm gives such forms of some weight, and
`exists_isAlgebraic_ratios_pluriforms` bounds the weight. The result is applied to the moduli of
smooth hypersurfaces in `Lib.Projective.Hypersurface.LogModuli`.

Reference: cf. Hacon, McKernan, Xu, ACC for log canonical thresholds, 2014, Thm 1.3, and On the
birational automorphisms of varieties of general type, 2013, Thm 1.4.
-/

open Set MvPolynomial IntermediateField

/-- A form of the fact that the norm of an integral element is integral. Let `s ≠ 0` be algebraic
over a field `K` of characteristic zero. There are `d > 0` and a nonzero `N ∈ K` such that for
`c ∈ K` and every ring `R` that maps to `K`: if `c s` is integral over `R`, then so is `N c ^ d`. In
the proof `d` and `N` are the degree and the norm of `s`. -/
theorem IsAlgebraic.exists_forall_isIntegral_mul {K Ω : Type} [Field K] [CharZero K] [Field Ω]
    [Algebra K Ω] {s : Ω} (hs : IsAlgebraic K s) (ne : s ≠ 0) : ∃ d ≠ 0, ∃ N ≠ (0 : K),
      ∀ (R : Type) [CommRing R] [Algebra R K] [Algebra R Ω] [IsScalarTower R K Ω] (c : K),
        IsIntegral R (c • s) → IsIntegral R (N * c ^ d) := by
  have := adjoin.finiteDimensional hs.isIntegral
  let g := AdjoinSimple.gen K s
  refine ⟨Module.finrank K K⟮s⟯, Module.finrank_pos.ne', Algebra.norm K g,
    Algebra.norm_ne_zero_iff.2 (Subtype.coe_ne_coe.1 ne), fun R _ _ _ _ c hc ↦ ?_⟩
  have integral : IsIntegral R (c • g) :=
    (isIntegral_algHom_iff (K⟮s⟯.val.restrictScalars R) Subtype.val_injective).1 hc
  simpa [Algebra.smul_def, Algebra.norm_algebraMap, mul_comm] using
    Algebra.isIntegral_norm K integral

namespace FunctionField

/-! ### Descent of a form -/

variable {K Ω σ : Type} [Field K] [CharZero K] [Field Ω] [CharZero Ω] [Algebra K Ω] [Fintype σ]
  [DecidableEq σ] {m : ℕ} {Δ : Set (ValuationSubring K)} {t : σ → K} {s : Ω}

variable (m Δ s) in
/-- The `m`-canonical form `ω = s (du)^m` on `Ω` and the forms `u i * ω` have only logarithmic
poles, and these above the boundary `Δ` of `K`; the `u i * ω` are included so that the `u i` are
ratios of such forms. At each valuation ring `W ⊇ ℚ` of `Ω` the forms take values in `W` on all
vector fields `δ i` of the following two kinds. The first are logarithmic, like `z ∂/∂z`: they have
`δ i z / z ∈ W` for all `z ∈ ℚ(u)`. The second are regular off the boundary, like `∂/∂z`: they map
into `W` a valuation ring `O ∉ Δ` of `K` that `W` contains. -/
def IsLogRegularAbove (u : σ → Ω) : Prop :=
  ∀ W : ValuationSubring Ω, W.IsOver ℚ → ∀ δ : σ → Derivation ℚ Ω Ω,
    (∀ i, (∀ z ∈ adjoin ℚ (range u), δ i z / z ∈ W) ∨
      ∃ O ∉ Δ, W.IsOver O ∧ ∀ b ∈ O, δ i (algebraMap K Ω b) ∈ W) →
    ∀ a ∈ insert 1 (range u), a * jacobian δ u ^ m * s ∈ W

variable (tensor : IsLogRegularAbove m Δ s (algebraMap K Ω ∘ t))
include tensor

/-- The norm of a form with logarithmic poles has logarithmic poles. Assume that `s (dt)^m`, with
`s` in the extension `Ω` of `K`, and its multiples by the `t i` have only logarithmic poles, all on
the boundary `Δ`. Let `N c ^ d` be integral over a valuation ring of `K` whenever `c s` is, as for
the norm and degree of `s`. Then for `a = 1` or `a = t i` the form `N a (dt)^(m d)` on `K` has only
such poles (`pluriforms`): at each prime divisor it takes regular values on the vector fields that
are regular there and, if the divisor `x = 0` is in `Δ`, tangent to it like `x ∂/∂x`. -/
theorem norm_mul_mem_pluriforms {N : K} {d : ℕ} (hd : d ≠ 0)
    (norm : ∀ (O : ValuationSubring K) (c : K), IsIntegral O (c • s) → IsIntegral O (N * c ^ d)) :
    ∀ a ∈ insert 1 (range t), N * a ∈ pluriforms ℚ t (m * d) Δ := by
  intro a ha O divisor δ tangent
  -- Let `J` be the Jacobian. The `d`-th power of `N a J ^ (m d)` is the norm of `J ^ m s`, taken
  -- `d - 1` times, times the norm of `a J ^ m s`. So it suffices that these two are integral.
  suffices integral : ∀ b ∈ insert 1 (range t), IsIntegral O ((b * jacobian δ t ^ m) • s) by
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hd
    refine O.isIntegral_iff_mem.1 (.of_pow e.add_one_pos ?_)
    convert ((norm O _ (integral 1 (.inl rfl))).pow e).mul (norm O _ (integral a ha)) using 1
    ring
  -- Extend the vector fields to `Ω`. At each valuation ring `W` above `O` the extensions are of
  -- one of the two kinds of `IsLogRegularAbove`.
  refine fun b hb ↦ isIntegral_iff_forall_mem_valuationSubring.2 fun W hW ↦ ?_
  let j := IsScalarTower.toAlgHom ℚ K Ω
  choose δ' (extension : ∀ i, (δ' i).Extends (δ i)) using fun i ↦ (δ i).exists_extension_algHom j
  have image : algebraMap K Ω b ∈ insert 1 (range (algebraMap K Ω ∘ t)) := by
    simpa [range_comp, -mem_range] using hb
  suffices regular : algebraMap K Ω b * jacobian δ' (algebraMap K Ω ∘ t) ^ m * s ∈ W by
    simpa [jacobian_hom_comp extension, Algebra.smul_def] using regular
  refine tensor W (divisor.isOver.trans hW) δ' (fun i ↦ ?_) _ image
  by_cases boundary : O ∈ Δ
  · -- On the boundary the fields are logarithmic on `K`, which contains `ℚ(t)`.
    refine .inl fun z hz ↦ ?_
    obtain ⟨c, rfl : algebraMap K Ω c = z⟩ : z ∈ j.fieldRange :=
      adjoin_le_iff.2 (range_comp_subset_range t j) hz
    simpa [extension i c, ← map_div₀] using! hW ⟨_, (tangent i).logDeriv_mem c boundary⟩
  · -- Elsewhere they preserve `O`.
    exact .inr ⟨O, boundary, hW, fun c hc ↦ extension i c ▸ hW ⟨_, (tangent i).apply_mem hc⟩⟩

/-- **Descent by the norm.** From a logarithmic form with an algebraic coefficient come enough forms
on `K` to determine the functions `t` up to finitely many choices. Let `K` be finitely generated
over `ℚ`, with `t` algebraically independent and `s ≠ 0` algebraic over `ℚ(t)`. Let
`s (dt)^m` and its multiples by the `t i` have only logarithmic poles, all on the boundary `Δ`. Then
the `t i` are algebraic over the ratios of the forms `g (dt)^l`, `g ∈ K`, with only such poles
(`IsAlgebraicOverFormRatios`), for an `l ≤ ack 6 (n + 3)`, where `n` is the number of the `t i`. -/
theorem isAlgebraicOverFormRatios_of_isAlgebraic (fg : Algebra.EssFiniteType ℚ K)
    (ht : AlgebraicIndependent ℚ t) (ne : s ≠ 0) (algebraic : IsAlgebraic (adjoin ℚ (range t)) s) :
    ∃ l ≤ ack 6 (Fintype.card σ + 3), IsAlgebraicOverFormRatios ℚ l Δ t := by
  -- The norm `N` of `s` lies in the algebraic closure `E` of `ℚ(t)` in `K`. Write `τ` for `t` and
  -- `n` for `N` in `E`, and `d` for the degree of `s`.
  obtain ⟨d, d_ne, N, N_ne, norm⟩ := (algebraic.tower_top K).exists_forall_isIntegral_mul ne
  have N_integral : IsIntegral (adjoin ℚ (range t)) N := by
    simpa [algebraic.isIntegral] using norm (adjoin ℚ (range t)) 1
  obtain ⟨E, τ, n, basis, rfl, rfl⟩ : ∃ (E : IntermediateField ℚ K) (τ : σ → E) (n : E),
      IsTranscendenceBasis ℚ τ ∧ E.val ∘ τ = t ∧ algebraMap E K n = N :=
    ⟨_, _, ⟨N, mem_algebraicHull.2 N_integral.isAlgebraic⟩,
      ht.isTranscendenceBasis_algebraicHull, rfl, rfl⟩
  have norm_E (V : ValuationSubring E) (c : E) (hc : IsIntegral V (c • s)) :
      IsIntegral V (n * c ^ d) := (isIntegral_algebraMap_iff (B := K)).1 (norm V c hc)
  -- The forms `n a (dτ) ^ (m d)`, for `a = 1` or `a = τ i`, are regular on the tangent vector
  -- fields of `K`, and logarithmic on `E`.
  have tangent : ∀ a ∈ insert 1 (range τ), E.val (n * a) ∈ pluriforms ℚ (E.val ∘ τ) (m * d) Δ := by
    simpa using norm_mul_mem_pluriforms tensor d_ne fun O ↦ norm O
  have logarithmic : ∀ a ∈ insert 1 (range τ), n * a ∈ pluriforms ℚ τ (m * d) univ := by
    refine norm_mul_mem_pluriforms (fun W hW δ kind ↦ ?_) d_ne norm_E
    -- All of `E` counts as boundary, so only logarithmic vector fields occur.
    exact tensor W hW δ fun i ↦ .inl (by simpa using! kind i)
  -- The effective bound for pluricanonical systems on `E` now gives forms of bounded weight.
  exact exists_isAlgebraic_ratios_pluriforms E.val fg basis (ne_zero_of_map N_ne)
    logarithmic tangent

end FunctionField
