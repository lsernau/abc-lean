import Lib.Projective.Smooth.FunctionField
import Lib.Projective.ZariskiMain

/-!
# Uniqueness of canonical models and of minimal surfaces

This file proves that birational smooth projective varieties over a field `K` of characteristic zero
are isomorphic if both are canonically polarised (`isomorphic_of_isCanonicallyPolarised`), or if
both are surfaces on which regular pluricanonical forms have no common zero, as on minimal surfaces
of general type (`isomorphic_of_hasSemiampleCanonicalClass`). A *model* of a function field `R` is
the projective variety with generic point `x : Fin N → R`, and `localRing K x O` is its local ring
at the centre of a valuation ring `O`. `GeneratesPluricanonical K n x ψ` says that `ψ` lists the
coefficients of regular pluricanonical forms without common zero on `x`.

The idea is that if such forms exist on `x`, then functions regular on `x` have an integral Jacobian
in the coordinates of every other smooth model (`jacobian_mem_of_generate`). So the pluricanonical
map of one model is a morphism on the other. On surfaces, no curve is contracted, and Zariski's main
theorem applies. The results are used for Shafarevich's conjecture in
`New.Faltings.Shafarevich.GeneralType.Main`.

Reference: Zariski, Introduction to the problem of minimal models in the theory of algebraic
surfaces, 1958; Iitaka, Algebraic Geometry, 1982.
-/

open MvPolynomial FunctionField Set ValuationSubring
open ProjectiveIdeal

namespace FunctionField

variable {K R : Type} [Field K] [Field R] [Algebra K R] {N r r' n d : ℕ} {x x' : Fin N → R}
  {ψ : Fin r → R} {ψ' : Fin r' → R} {O : ValuationSubring R} {B : Subalgebra K R} {b : Fin N}

/-! ### The local rings of a model -/

/-- If `O` dominates `B`, and `B` contains the affine coordinates `x i / x b`, then `B` contains the
local ring of the model `x` at the centre of `O`. So a rational map whose affine coordinates are
regular at a point is a morphism there. -/
theorem local_subset (hO : Dominates O B) (hb : InChart x b B) : localRing K x O ⊆ B := by
  -- The ring `B` contains the coordinate ring of every affine chart `x l ≠ 0` that `O` contains.
  rintro _ ⟨f, g, e, l, hf, hg, hl, inside, unit, rfl⟩
  have ratio : x b / x l ∈ B := hO.mem_of_inv_mem (inside b) (by simpa using hb.2 l)
  have le : chart K x l ≤ B := chart_le_iff.2 fun i ↦ by
    simpa only [div_mul_div_cancel₀ hb.1] using mul_mem (hb.2 i) ratio
  rw [← div_div_div_cancel_right₀ (pow_ne_zero e hl), div_eq_mul_inv]
  exact mul_mem (le (aeval_div_pow_mem_chart hf))
    (hO.inv_mem _ (le (aeval_div_pow_mem_chart hg)) unit)

/-- If the centre of `O` lies in the affine chart `x b ≠ 0`, then `localRing K x O` is the
localisation of the coordinate ring of this chart at that centre. -/
theorem local_eq_localAt_chart (hO : O.IsOver K) (hb : InChart x b O) :
    localRing K x O = localAt (chart K x b) O := by
  refine (local_subset (hb.dominates_localAt hO) hb.localAt).antisymm ?_
  -- Homogenise the numerator `s * a` and the denominator `s` to a common degree.
  rintro a ⟨s, hs, unit, hsa⟩
  obtain ⟨e, ⟨f, hf, f_eq⟩, g, hg, g_eq⟩ :=
    ((eventually_exists_isHomogeneous hb.1 hsa).and
      (eventually_exists_isHomogeneous hb.1 hs)).exists
  have denominator : aeval x g / x b ^ e = s := by simp [g_eq, hb.1]
  have fraction : a = aeval x f / aeval x g := by
    simp [f_eq, g_eq, ← mul_assoc, hb.1, ne_zero_of_valuation_eq_one unit]
  exact ⟨f, g, e, b, hf, hg, hb.1, hb.2, denominator ▸ unit, fraction⟩

/-- The local ring at the trivial valuation is the whole field if and only if the coordinates of an
affine chart generate the field. -/
theorem local_top_eq_univ_iff (hb : x b ≠ 0) :
    localRing K x ⊤ = univ ↔ IsFractionRing (chart K x b) R := by
  rw [local_eq_localAt_chart isOver_top ⟨hb, fun _ ↦ trivial⟩, ← localAt_top_eq_top_iff,
    ← Algebra.coe_top (R := K), SetLike.coe_set_eq]

/-- The local ring of a smooth model at the centre of `O` is a subalgebra that has étale coordinates
`u` and is dominated by `O`. -/
theorem exists_local_eq (hx : IsSmoothModel K n x) (hO : O.IsOver K) :
    ∃ (B : Subalgebra K R) (u : Fin n → R), IsLocalCoordinates B u ∧ Dominates O B ∧
      localRing K x O = B := by
  obtain ⟨b, hb, u, chart⟩ := hx O hO
  exact ⟨_, _, chart, hb.dominates_localAt hO, local_eq_localAt_chart hO hb⟩

/-- The local ring of a smooth variety along a prime divisor is a valuation ring: if `B` has `n`
étale coordinates `u`, is dominated by `O` and contains `n - 1` functions `y` whose residues are
algebraically independent over `K`, then `B = O`. -/
theorem coe_eq_valuationSubring_of_isGaussFamily {u : Fin n → R} (chart : IsLocalCoordinates B u)
    (hO : Dominates O B) {τ : Type} [Fintype τ] {y : τ → R} (free : O.valuation.IsGaussFamily K y)
    (mem : ∀ l, y l ∈ B) (card : n ≤ Fintype.card τ + 1) : (B : Set R) = O :=
  have := chart.isFractionRing
  have := chart.isIntegrallyClosed
  hO.coe_eq_of_trdeg_le mem free
    (chart.basis.trdeg_eq_fintypeCard.trans_le (by simpa using mod_cast card))

/-! ### Models with a globally generated pluricanonical sheaf -/

variable [CharZero K]

section Generate

variable {u : Fin n → R}

/-- **A weak form of Hartogs' theorem.** If `B` has étale coordinates `u` and the form `g (du)^m` is
regular at every discrete valuation ring over `K`, then `g` lies in `B`. -/
theorem mem_of_regular (chart : IsLocalCoordinates B u) {m g}
    (hg : IsRegularCoefficient (partials K u) m g) : g ∈ B := by
  simpa [chart.basis.jacobian_self] using
    chart.exists_eq_mul_jacobian_pow chart.basis (mem_formsAt_of_regular chart.basis hg)

variable (h : GeneratesPluricanonical K n x ψ)
include h

/-- **Change of coordinates.** Let `ψ` list the coefficients of regular pluricanonical forms without
common zero on the model `x`, let `u` be any transcendence basis of `R / K`, and let
`O` be a valuation ring over `K`. Then there are `c ≠ 0` and `m > 0` such that the forms
`(ψ j / c) (du)^m` are regular at all discrete valuation rings over `K`, and for some `i` the
Jacobian determinant satisfies `|∂v/∂u|^m ≤ |ψ i / c|` for all `n`-tuples `v` from the local ring of
`x` at the centre of `O`. Here `|·|` is the multiplicative valuation, with `|a| ≤ 1` iff `a ∈ O`. -/
theorem exists_regular_div_and_valuation_le (hu : IsTranscendenceBasis K u) (hO : O.IsOver K) :
    ∃ c ≠ 0, ∃ m > 0, (∀ j, IsRegularCoefficient (partials K u) m (ψ j / c)) ∧
      ∃ i, ∀ v, (∀ j, v j ∈ localRing K x O) →
        O.valuation (jacobian (partials K u) v) ^ m ≤ O.valuation (ψ i / c) := by
  -- The forms are given as `ψ j (dz)^m`, so `c = (∂u/∂z)^m`. Use the chain rule.
  obtain ⟨z, D, m, hz, dual, pos, regular, largest⟩ := h
  obtain rfl := hz.eq_partials (congrFun₂ dual)
  obtain ⟨i, hi⟩ := largest O hO
  let c := jacobian (partials K z) u ^ m
  have ne : c ≠ 0 := pow_ne_zero m ((hz.jacobian_ne_zero_iff u).2 hu)
  have chain (v) : jacobian (partials K z) v ^ m = jacobian (partials K u) v ^ m * c := by
    rw [hu.jacobian_chain_rule, mul_pow, mul_comm]
  simp only [IsRegularCoefficient, det_derivation_eq_jacobian, ← map_pow, chain] at regular hi ⊢
  exact ⟨c, ne, m, pos, by simpa only [div_eq_iff ne, mul_assoc] using regular, i,
    by simpa [le_div_iff₀, ne, zero_lt_iff] using hi⟩

/-- Suppose that the regular pluricanonical forms `ψ` have no common zero on the model `x`. Let
`B ⊆ O` have étale coordinates `u`, and let the functions `v` lie in the local ring of `x` at the
centre of `O`. Then the Jacobian `∂v/∂u` lies in `O`. -/
theorem jacobian_mem_of_generate (chart : IsLocalCoordinates B u) (hO : (B : Set R) ⊆ O)
    {v : Fin n → R} (hv : ∀ j, v j ∈ localRing K x O) : jacobian (partials K u) v ∈ O := by
  obtain ⟨c, -, m, pos, regular, i, le⟩ :=
    exists_regular_div_and_valuation_le h chart.basis (.of_subalgebra_subset hO)
  grw [← valuation_le_one_iff, ← pow_le_one_iff pos.ne', le v hv, valuation_le_one_iff]
  exact hO (mem_of_regular chart (regular i))

/-- Let `x` and `x'` be smooth models, with regular pluricanonical forms `ψ` and `ψ'` that have no
common zero on them. Then the map given by `ψ'` is a morphism on `x`: at the centre of each `O`, the
local ring of `ψ'` is contained in that of `x`. -/
theorem local_pluricanonical_subset_of_generate (h' : GeneratesPluricanonical K n x' ψ')
    (hx : IsSmoothModel K n x) (hx' : IsSmoothModel K n x') (hO : O.IsOver K) :
    localRing K ψ' O ⊆ localRing K x O := by
  -- In local coordinates `u` of `x` the forms have regular coefficients `ψ' j / c`.
  obtain ⟨B, u, chart, dominates, local_x⟩ := exists_local_eq hx hO
  obtain ⟨c, ne, m, -, forms, i, largest⟩ := exists_regular_div_and_valuation_le h' chart.basis hO
  have mem (j) : ψ' j / c ∈ B := mem_of_regular chart (forms j)
  -- One of them is a unit, because `∂u/∂u'` is regular for local coordinates `u'` of `x'`.
  obtain ⟨B', u', chart', dominates', local_x'⟩ := exists_local_eq hx' hO
  have regular : O.valuation (jacobian (partials K u') u) ≤ 1 := (O.valuation_le_one_iff _).2 <|
    jacobian_mem_of_generate h chart' dominates'.subset (local_x.ge <| chart.mem ·)
  have one_le := calc 1
    _ = O.valuation (jacobian (partials K u') u * jacobian (partials K u) u') ^ m := by
      simp [chart.basis.jacobian_mul_jacobian_eq_one chart'.basis]
    _ ≤ O.valuation (ψ' i / c) := by
      grw [map_mul, regular, one_mul, largest u' (local_x'.ge <| chart'.mem ·)]
  have unit : O.valuation (ψ' i / c) = 1 :=
    ((O.valuation_le_one_iff _).2 (dominates.subset (mem i))).antisymm one_le
  have ψ_ne : ψ' i ≠ 0 := fun zero ↦ by simp [zero] at unit
  exact local_x ▸ local_subset dominates ⟨ψ_ne, fun j ↦ by
    simpa [div_mul_div_cancel₀ ne] using mul_mem (mem j) (dominates.inv_mem _ (mem i) unit)⟩

end Generate

/-! ### Minimal surfaces -/

/-- Let `x` be a smooth surface with regular pluricanonical forms `ψ` without common zero. Then no
curve of `x` is contracted to a point of another smooth model. Precisely, let `B` be a local ring
with two étale coordinates that is dominated by `O`. If the centre of `O` on `x` is not a closed
point, that is, a function `y` of the local ring of `x` there has a residue transcendental over
`K`, then `B = O`. For a curve as centre, `B` is the local ring along a curve too. -/
theorem curve_not_contracted_of_generate {u : Fin 2 → R} (chart : IsLocalCoordinates B u)
    (hO : Dominates O B) {y : R} (nonconstant : O.valuation.IsGaussFamily K fun _ : Unit ↦ y)
    (h : GeneratesPluricanonical K 2 x ψ) (hx : IsSmoothModel K 2 x) (hy : y ∈ localRing K x O) :
    (B : Set R) = O := by
  -- The function `y` is not constant on the centre, so `O` is the local ring `B'` of `x` along a
  -- curve.
  have isOver : O.IsOver K := IsOver.of_subalgebra_subset hO.subset
  obtain ⟨B', u', chart', dominates, local_x⟩ := exists_local_eq hx isOver
  have ring_eq : localRing K x O = O := local_x.trans <| coe_eq_valuationSubring_of_isGaussFamily
    chart' dominates nonconstant (fun _ ↦ local_x.le hy) (by simp)
  -- The fields `∂/∂uᵢ` preserve `O`, since `∂a/∂uᵢ` is the Jacobian of `u` with `a` in the place
  -- `i`.
  have regular (j) : u j ∈ O := hO.subset (chart.mem j)
  have stable (i a) (ha : a ∈ O) : partials K u i a ∈ O := by
    have updated : ∀ j, Function.update u i a j ∈ O :=
      (Function.forall_update_iff u fun _ ↦ (· ∈ O)).2 ⟨ha, fun j _ ↦ regular j⟩
    simpa [jacobian_update chart.basis.1.partials_apply] using
      jacobian_mem_of_generate h chart hO.subset (ring_eq.ge <| updated ·)
  -- So one of the two coordinates is not constant on the centre, and `B` too is `O`.
  obtain ⟨i, free⟩ := chart.basis.exists_isGaussFamily_of_partials_mem isOver regular stable
  exact coe_eq_valuationSubring_of_isGaussFamily chart hO free (chart.mem ·) (by simp)

/-- A birational map from a smooth surface `x` to a minimal surface `x'` (one on which regular
pluricanonical forms `ψ'` have no common zero) is a morphism: at the centre of each `O`, the local
ring of `x'` is contained in that of `x`. -/
theorem local_subset_of_minimal_surface (h' : GeneratesPluricanonical K 2 x' ψ')
    (hx : IsSmoothModel K 2 x) (hx' : IsSmoothModel K 2 x') (hO : O.IsOver K) :
    localRing K x' O ⊆ localRing K x O := by
  -- Let `B` be the local ring of `x`. It has to contain the affine coordinates `s` of a chart of
  -- `x'` at `O`.
  obtain ⟨B, u, chart, dominates, local_x⟩ := exists_local_eq hx hO
  have : IsFractionRing B R := chart.isFractionRing
  have : IsIntegrallyClosed B := chart.isIntegrallyClosed
  obtain ⟨b, ⟨hb, inside⟩, -⟩ := hx' O hO
  let s := range fun i ↦ x' i / x' b
  suffices s ⊆ B from local_x ▸ local_subset dominates ⟨hb, range_subset_iff.1 this⟩
  -- Otherwise, by Zariski's main theorem, a coordinate `y` is not constant on the centre of a ring
  -- `U` over `B`. Then `B = U`, as no curve of `x'` is contracted.
  obtain subset | ⟨U, hU : Dominates U B, subset : s ⊆ U, y, hy, gauss⟩ :=
    subset_or_exists_isGaussFamily (fun c _ ↦ B.algebraMap_mem c) dominates (finite_range _)
      (range_subset_iff.2 inside)
  · exact subset
  have finite : InChart x' b U := ⟨hb, range_subset_iff.1 subset⟩
  have regular : y ∈ localRing K x' U :=
    (local_eq_localAt_chart (.of_subalgebra_subset hU.subset) finite).ge (subset_localAt_adjoin hy)
  exact subset.trans (curve_not_contracted_of_generate chart hU gauss h' hx' regular).ge

/-! ### Birational varieties that are isomorphic -/

variable {I J : Ideal (MvPolynomial (Fin N) K)}

/-- A smooth canonically polarised variety is of general type. -/
theorem isOfGeneralType_of_isCanonicallyPolarised (hI : IsSmoothVariety n d I)
    (polarised : IsCanonicallyPolarised n I) : IsOfGeneralType I := by
  -- Let `x` be a generic point, with function field `R`. The forms `ψ` define the same model.
  intro R _ _ x hx
  obtain ⟨r, ψ, generate : GeneratesPluricanonical K n x ψ, same : SameLocalRings K x ψ⟩ :=
    polarised R x hx
  have birational : IsBirationalSystem K (range x) := isBirationalSystem_range_iff.2 hx.2
  have fg : (⊤ : IntermediateField K R).FG :=
    birational.adjoin_eq_top ▸ IntermediateField.fg_adjoin_of_finite (finite_range x)
  -- The local ring of `x` at the trivial valuation is the whole field, and it is also that of `ψ`.
  obtain ⟨b, hb : x b ≠ 0⟩ := Function.ne_iff.1 (ne_zero_of_mem_iff_aeval_eq_zero hI hx.1)
  have x_fractions : IsFractionRing (chart K x b) R := Subalgebra.isFractionRing_of_adjoin_eq_top
    (birational.adjoin_div_eq_top hb) Algebra.subset_adjoin
  have whole : localRing K ψ ⊤ = univ := by
    rwa [← same ⊤ isOver_top, local_top_eq_univ_iff hb]
  -- So some `ψ o` is not zero, or else this ring is empty. The ratios `ψ i / ψ o` generate `R`.
  obtain ⟨o, ne⟩ : ∃ o, ψ o ≠ 0 := by
    by_contra! zero
    simpa [localRing, zero] using whole.ge (mem_univ 1)
  have fractions : IsFractionRing (chart K ψ o) R := (local_top_eq_univ_iff ne).1 whole
  -- The transcendence degree is `n`, so `n` of the ratios form a transcendence basis `z`.
  obtain ⟨y, hy⟩ : ∃ y : Fin n → R, IsTranscendenceBasis K y := by grind [GeneratesPluricanonical]
  obtain ⟨T, basis⟩ := hy.exists_comp_of_isAlgebraic fractions.isAlgebraic
  let z (i : Fin n) := ψ (T i) / ψ o
  -- Write the forms as `(ψ j / c) (dz)^m`. The multiples of the form `o` by the `z i` are among
  -- them, so it witnesses general type.
  obtain ⟨c, c_ne, m, -, regular : ∀ j, IsRegularCoefficient (partials K z) m (ψ j / c), -⟩ :=
    exists_regular_div_and_valuation_le (u := z) generate basis isOver_top
  have multiple (i) : IsRegularCoefficient (partials K z) m (ψ o / c * z i) := by
    simpa only [z, div_mul_div_cancel₀' ne] using regular (T i)
  exact isGeneralType_of_isRegularCoefficient (IntermediateField.fg_top_iff.1 fg) basis
    (div_ne_zero ne c_ne) (regular o) multiple

/-- **Uniqueness of the canonical model.** Birational smooth canonically polarised varieties are
isomorphic. -/
theorem isomorphic_of_isCanonicallyPolarised (hI : IsSmoothVariety n d I)
    (hJ : IsSmoothVariety n d J) (polarised : IsCanonicallyPolarised n I)
    (polarised' : IsCanonicallyPolarised n J) (h : Birational I J) : Isomorphic I J := by
  -- The pluricanonical embedding of each model is a morphism on the other.
  obtain ⟨R, _, _, x, x', hx, hx'⟩ := h
  obtain ⟨_, ψ, hψ, same⟩ := polarised R x hx
  obtain ⟨_, ψ', hψ', same'⟩ := polarised' R x' hx'
  have model := isSmoothModel_of_isGenericZero hI hx
  have model' := isSmoothModel_of_isGenericZero hJ hx'
  exact ⟨R, _, _, x, x', hx, hx', fun O hO ↦ Subset.antisymm
    ((same O hO).trans_le (local_pluricanonical_subset_of_generate hψ' hψ model' model hO))
    ((same' O hO).trans_le (local_pluricanonical_subset_of_generate hψ hψ' model model' hO))⟩

/-- **Uniqueness of the minimal model of a surface.** Birational smooth surfaces with semiample
canonical class are isomorphic. -/
theorem isomorphic_of_hasSemiampleCanonicalClass (hI : IsSmoothVariety 2 d I)
    (hJ : IsSmoothVariety 2 d J) (minimal : HasSemiampleCanonicalClass 2 I)
    (minimal' : HasSemiampleCanonicalClass 2 J) (h : Birational I J) : Isomorphic I J := by
  obtain ⟨R, _, _, x, x', hx, hx'⟩ := h
  obtain ⟨_, ψ, hψ⟩ := minimal R x hx
  obtain ⟨_, ψ', hψ'⟩ := minimal' R x' hx'
  have model := isSmoothModel_of_isGenericZero hI hx
  have model' := isSmoothModel_of_isGenericZero hJ hx'
  exact ⟨R, _, _, x, x', hx, hx', fun O hO ↦ Subset.antisymm
    (local_subset_of_minimal_surface hψ model' model hO)
    (local_subset_of_minimal_surface hψ' model model' hO)⟩

end FunctionField
