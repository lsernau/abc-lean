import Lib.Cartier.Period.LeadingPart
import Lib.Pluricanonical.Values
import Lib.Projective.Variety
import Lib.Resolution.Small
import Lib.Resolution.TestFrames
import Lib.Valuation.Place.Conjugate

/-!
# Poles of a relative pluricanonical form, above the base

This file bounds the poles, above the base, of a pluricanonical form on the fibres of a family of
varieties.

Let `K / ℚ` be the function field of the base, and let `τᵢ` lie in `K`. Let `L / K` be the function
field of the generic fibre, with transcendence basis `x`. Let `ω (dτ dx)^l` be a regular form on a
subfield of `L` with transcendence basis `(τ, x)` over `ℚ` (`IsRegularOnSubfield`). Inserting vector
fields `v` of the base into `dτ` turns it into a pluricanonical form of `L / K`, the *relative
form*.

Let `O` be a valuation ring of `K` that contains `ℚ`. If the `v` are *logarithmic* at `O`, that is,
`v a / a ∈ O` for all `a`, the relative form has at most logarithmic poles above `O`, so the
Frobenius cocycle has a period there (`hasBoundedPrimitives_of_logarithmic`). If `O` is discrete and
the `v` *preserve* it (map it into itself), the form has no poles on smooth charts over `O`
(`mul_jacobian_pow_mem_of_isLocalCoordinates`); so it has bounded primitives above `O` if `L / K`
has a smooth projective model over `O` (`hasBoundedPrimitives_of_isSmoothModel`). This gives the
hypotheses of Arakelov's inequality, which `Lib.Pluricanonical.Moduli.Theorem` applies.

Reference: Viehweg, Zuo, Base spaces of non-isotrivial families of smooth minimal models, 2002,
proof of Thm 1.4; Popa, Schnell, Viehweg's hyperbolicity conjecture for families with maximal
variation, 2017, Thm B.
-/

open FunctionField MvPolynomial Set Cartier

namespace FunctionField

variable {K L σ : Type} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L] [Fintype σ]
  [DecidableEq σ] {l d : ℕ} {x : Fin d → L} {O : ValuationSubring K} {ω : L}

variable (l ω) in
/-- The form `ω (du)^l` is a regular `l`-canonical form on a finitely generated subfield `M` of `L`
that contains `ω` and has the transcendence basis `u` over `ℚ`. So it is the pull-back of such a
form under a dominant rational map, whose fibres may have positive dimension. -/
def IsRegularOnSubfield (u : σ → L) : Prop :=
  ∃ (M : IntermediateField ℚ L) (w : σ → M) (_ : Algebra.EssFiniteType ℚ M),
    IsTranscendenceBasis ℚ w ∧ M.val ∘ w = u ∧ ω ∈ M.val '' pluriforms ℚ w l

namespace IsRegularOnSubfield

variable {u : σ → L} (hω : IsRegularOnSubfield l ω u)
include hω

/-- A form that is regular on a subfield is regular at every valuation ring that contains `ℚ`. -/
theorem mem_formsAt {W : ValuationSubring L} (hW : W.IsOver ℚ) : ω ∈ formsAt ℚ ∅ W u l := by
  obtain ⟨M, w, fg, basis, rfl, ω, hω, rfl⟩ := hω
  exact map_mem_formsAt fg basis M.val hW hω

/-- **Finitely many functions bound the values of the form.** Let the ring `A` contain the `u`. The
`u` lie in a finite set `T`, algebraic over `A`, such that at each valuation ring `W ⊇ ℚ` the form
`ω (du)^l` has a regular value on all vector fields that are logarithmic on `T`. -/
theorem exists_finset_forall_mul_jacobian_pow_mem (A : Subalgebra ℚ L) (mem : ∀ j, u j ∈ A) :
    ∃ T : Finset L, range u ⊆ T ∧ (∀ t ∈ T, IsAlgebraic A t) ∧
      ∀ W : ValuationSubring L, W.IsOver ℚ → ∀ V : σ → Derivation ℚ L L,
        (∀ j, ∀ t ∈ T, V j t / t ∈ W) → ω * jacobian V u ^ l ∈ W := by
  -- The form comes from a regular form `f (dw)^l` on a subfield `M`. At each valuation ring this is
  -- a regular multiple of some `(dlog z)^l`, with `z` in a finite set `T₀`. Take `T₀` and the `w`.
  classical
  obtain ⟨M, w, _, basis, rfl, f, regular : f ∈ pluriforms ℚ w l, rfl⟩ := hω
  obtain ⟨T₀, dominated⟩ := basis.exists_isValuativelyDominated regular
  refine ⟨(T₀ ∪ .image w .univ).image M.val, by simp [range_comp, image_union],
    Finset.forall_mem_image.2 fun t _ ↦ basis.isAlgebraic_apply M.val A mem t,
    fun W hW V logarithmic ↦ ?_⟩
  obtain ⟨z, le⟩ := dominated (W.comap M.val.toRingHom) fun a ↦ by simpa using hW a
  obtain ⟨⟨b, coefficient : M.val b ∈ W⟩, eq : b * logJacobian (partials ℚ w) (z ·) ^ l = f⟩ :=
    (ValuationSubring.valuation_le_iff ..).1 le
  -- The form `dlog z` has a regular value on `V`. By the chain rule it gives the value in question.
  have frame : logJacobian V (M.val ∘ (z ·)) ∈ W :=
    logJacobian_mem fun j i ↦ logarithmic j _ (Finset.mem_image_of_mem M.val (by simp))
  have value :
      M.val f * jacobian V (M.val ∘ w) ^ l = M.val b * logJacobian V (M.val ∘ (z ·)) ^ l := by
    rw [← eq, basis.logJacobian_map, map_mul, map_pow]
    ring
  exact value ▸ mul_mem coefficient (pow_mem frame l)

end IsRegularOnSubfield

/-! ### Where the vector fields are logarithmic -/

/-- **A relative form with logarithmic poles has bounded primitives.** Let `ω (dτ dx)^l` be a
regular form on a subfield of `L` (`IsRegularOnSubfield`), and let `K'` be a subfield of the base
that contains `τ`. Let vector fields `v` of `K'` be logarithmic at a valuation ring `O ⊇ ℚ` of `K'`,
that is, `v a / a ∈ O` for all `a`. Insert them into `dτ`. The resulting form `ω (dτ(v) dx)^l` on
the fibres satisfies the hypothesis `HasBoundedPrimitives` of Arakelov's inequality, for any sets
`S ⊇ O` and `U ⊇ K'` in `K`: let its coefficient `f` be nonzero. In the reduction `R` modulo almost
all primes `p` (those in a set of `primeUltrafilter`, so `p ≡ 1` modulo `l`),
for lifts of Frobenius that are logarithmic on `U`, the Deligne–Illusie cocycle has
a primitive whose product with `f^((p-1)/l)` has, where the functions `S` are regular, poles of
order bounded independently of `p`. -/
theorem hasBoundedPrimitives_of_logarithmic {K' : Type} [Field K'] [Algebra ℚ K'] [Algebra K' K]
    [Algebra K' L] [IsScalarTower K' K L] {τ : σ → K'}
    (hω : IsRegularOnSubfield l ω (Sum.elim (algebraMap K' L ∘ τ) x))
    (hx : IsTranscendenceBasis K x) {O : ValuationSubring K'} (hO : O.IsOver ℚ)
    {v : σ → Derivation ℚ K' K'} (hv : ∀ j a, v j a / a ∈ O) (R : Reduction ℚ L) (hl : 0 < l)
    {S U : Set K} (hS : ∀ a ∈ O, algebraMap K' K a ∈ S) (hU : ∀ b, algebraMap K' K b ∈ U) :
    R.HasBoundedPrimitives K x l (algebraMap K' L (jacobian v τ) ^ l * ω) S U := by
  -- At each valuation ring above `O` the form is a regular multiple of some `(dlog y)^l`, with `y`
  -- in a fixed finite set `T` that is algebraic over `K'[x]`. Take for `T` a set such that
  -- `ω (dτ dx)^l` has regular `values` on the fields that are logarithmic on it.
  obtain ⟨T, coordinates, algebraic, values⟩ := hω.exists_finset_forall_mul_jacobian_pow_mem
    ((Algebra.adjoin K' (range x)).restrictScalars ℚ)
    (by simpa using fun q ↦ Algebra.subset_adjoin (mem_range_self q))
  refine R.hasBoundedPrimitives_of_isValuativelyDominated (A := O) (x := fun y : Fin d → T ↦ (y ·))
    hx hl (fun a ↦ hS a a.2) hU (fun y q ↦ algebraic _ (y q).2) fun W hW ↦ ?_
  -- At `W` take extensions `v'` of the `v` that are logarithmic on `T`, and the `y ⊆ T` of largest
  -- logarithmic Jacobian, so that the fields `y ∂/∂y` are logarithmic on `T` too.
  choose v' extend (hv' : ∀ j, ∀ t ∈ T, v' j t / t ∈ W) using fun j ↦
    exists_extends_logDeriv_mem (hO.trans hW) T fun a ↦ hW ⟨_, hv j a⟩
  obtain ⟨y, mem, hy, hu : ∀ q, ∀ t ∈ T, logPartials K y q t / t ∈ W⟩ :=
    hx.exists_forall_logPartials_div_mem T.finite_toSet
      (fun _ kills i ↦ kills _ (coordinates ⟨.inr i, rfl⟩)) W
  -- The value of the relative form on the latter is that of `ω (dτ dx)^l` on all these fields.
  have value : algebraMap K' L (jacobian v τ) ^ l * ω * jacobian (logPartials K y) x ^ l ∈ W := by
    rw [mul_right_comm, ← mul_pow, ← jacobian_sumElim_of_extends extend, mul_comm]
    exact values W (hO.trans hW) _ (Sum.forall.2 ⟨hv', hu⟩)
  -- So `(dlog y)^l` bounds the relative form at `W`.
  exact ⟨fun q ↦ ⟨y q, mem q⟩, (hx.valuation_le_logJacobian_pow_iff hy W).2 value⟩

/-! ### Where the model is smooth -/

/-- **Relative forms have no poles on smooth charts.** Let `ω (dτ dx)^l` be regular on a subfield,
and let the vector fields `v` preserve a discrete valuation ring `O` of `K` that contains `ℚ`. On a
ring `B` with coordinates `y` over `O`, the value of the relative form `ω (dτ(v) dx)^l` on the
fields `∂/∂y` lies in `B`. -/
theorem mul_jacobian_pow_mem_of_isLocalCoordinates {τ : σ → K}
    (hω : IsRegularOnSubfield l ω (Sum.elim (algebraMap K L ∘ τ) x))
    [IsDiscreteValuationRing O] (hO : O.IsOver ℚ)
    {v : σ → Derivation ℚ K K} (hv : ∀ j, ∀ a ∈ O, v j a ∈ O) {B : Subalgebra O L}
    {y : Fin d → L} (hB : IsLocalCoordinates B y) :
    algebraMap K L (jacobian v τ) ^ l * ω * jacobian (partials K y) x ^ l ∈ B := by
  -- The fields `∂/∂y` preserve `B`, and so do the extensions `v'` of the `v` that kill `y`.
  have hy : IsTranscendenceBasis K y := hB.isTranscendenceBasis
  choose v' extend kills using fun j ↦ (v j).exists_extends hy.1 0
  have stable_v (j a) (ha : a ∈ B) : v' j a ∈ B := by
    have on_base (c : O) : v' j (algebraMap K L c) ∈ B :=
      mem_of_eq_of_mem (extend j c) (B.algebraMap_mem ⟨_, hv j c c.2⟩)
    have on_coordinates (q) : v' j (y q) ∈ B := mem_of_eq_of_mem (kills j q) (zero_mem B)
    exact (v' j).map_mem_of_span_eq_top hB.span_eq_top B.subtype (fun b _ ↦ mul_mem b.2) on_base
      on_coordinates ⟨a, ha⟩
  -- The value in question is that of the regular form `ω (dτ dx)^l` on these fields. So it lies in
  -- `B` (Hartogs).
  rw [mul_right_comm, ← mul_pow, ← jacobian_sumElim_of_extends extend, mul_comm]
  exact hB.mul_jacobian_pow_mem (Sum.forall.2 ⟨stable_v, fun q _ ↦ hB.partials_mem q⟩)
    fun U local_eq _ ↦ hω.mem_formsAt (hO.trans fun c ↦ local_eq.le (algebraMap_mem _ c))

open Reduction Cech Filter in
/-- **Bounded primitives above good reduction.** Let `x` be a smooth projective model of `L / K`
over `O`, let `z` be coordinates of `L / K`, and let `U ⊆ K` contain the units of `O`. For each ring
with coordinates `y` over `O`, let the value of the form `f (dz)^l` on the fields `∂/∂y` lie in that
ring. Then the form has bounded primitives above `O`. -/
theorem hasBoundedPrimitives_of_isSmoothModel {ν : Type} [Finite ν] {x : ν → L}
    (hx : IsSmoothModel O d x) (R : Reduction ℚ L) {z : Fin d → L}
    (hz : IsTranscendenceBasis K z) (hl : 0 < l) {f : L} {U : Set K}
    (hU : ∀ b, O.valuation b = 1 → b ∈ U)
    (values : ∀ (B : Subalgebra O L) y, IsLocalCoordinates B y →
      f * jacobian (partials K y) z ^ l ∈ B) :
    R.HasBoundedPrimitives K z l f O U := by
  -- Take the charts `𝒢` whose local lifts have bounded poles on the affine coordinates `x / x c`,
  -- where these are regular.
  intro hf β (log : ∀ s, ∀ b ∈ U, (β s).log b ∈ R.boundedPoleRing (algebraMap K L '' O))
  show ∃ η, R.HasPeriod K z (R.powPredDiv l f) (algebraMap K L '' O) (frobeniusCocycle z β) η
  have power {c S} (hc : InChart x c S) (r) : R.frob (x r / x c) ∈ R.boundedPoleRing S :=
    mem_boundedPoleRing_of_mem_internalRing (frob_mem_internalRing (hc.2 r))
  let 𝒢 := {i : RelativeChart K L d | ∀ s c r, ∀ S ⊇ (i.domain : Set L), InChart x c S →
    (β s).onChart i.basis (x r / x c) ∈ R.boundedPoleRing S}
  have cover : IsCover ℚ (algebraMap K L '' O) RelativeChart.domain 𝒢 := by
    -- At `W` let `δ` kill the coordinates of the local ring of the model.
    intro W _ above
    have hW : W.IsOver O := fun a ↦ above ⟨a, a.2, rfl⟩
    obtain ⟨b, hb, t, hB⟩ := hx W hW
    let δ (s) := (β s).onChart hB.isTranscendenceBasis
    have regular (s r) : δ s (x r / x b) ∈ R.boundedPoleRing (W : Set L) :=
      boundedPoleRing_le_of_subset (hb.dominates_localAt hW).subset
        (FrobeniusLift.onChart_mem_boundedPoleRing hB (fun a unit ↦ log s a (hU a unit)) _
          (hb.localAt.2 r))
    -- The bounds involve only a finite part of `W`, which is the domain of the chart.
    obtain ⟨T, subset : (T : Set L) ⊆ W,
        bounded : ∀ q : Fin d × ν, δ q.1 (x q.2 / x b) ∈ R.boundedPoleRing T⟩ :=
      exists_finite_forall_mem_boundedPoleRing fun q : Fin d × ν ↦ regular q.1 q.2
    refine ⟨⟨T, hB.isTranscendenceBasis⟩, fun s c r S inside hc ↦ ?_, subset⟩
    have mem (r) : δ s (x r / x b) ∈ R.boundedPoleRing S :=
      boundedPoleRing_le_of_subset inside (bounded (s, r))
    -- Other affine coordinates are quotients of `x r / x b` and `x c / x b`.
    have quotient : x r / x b / (x c / x b) = x r / x c := div_div_div_cancel_right₀ hb.1 ..
    show δ s (x r / x c) ∈ R.boundedPoleRing S
    rw [← quotient, PDerivation.apply_div, quotient, inv_div]
    exact mul_mem (power hc b) (sub_mem (mem r) (mul_mem (power hc r) (mem c)))
  -- Lifts that are logarithmic on all affine coordinates have bounded poles on them.
  have large : ∀ᶠ i in R.logCharts K d, i ∈ 𝒢 := by
    simp only [𝒢, mem_ofPred_eq, eventually_all]
    refine fun s c r ↦ (eventually_log_mem (β s) (x r / x c)).mono fun i log S inside hc ↦ ?_
    rw [← PDerivation.mul_log]
    exact mul_mem (power hc r) (boundedPoleRing_le_of_subset inside log)
  -- At each point `W` write the form in the coordinates of the local ring of the model.
  refine exists_hasPeriod_of_frames hz hl hf large cover fun W above ↦ ?_
  have hW : W.IsOver O := fun a ↦ above ⟨a, a.2, rfl⟩
  obtain ⟨b, hb, t, hB⟩ := hx W hW
  let y (q) := x (t q) / x b
  have coefficient : f * jacobian (partials K y) z ^ l ∈ W :=
    (hb.dominates_localAt hW).subset (values _ y hB)
  have form : f = f * jacobian (partials K y) z ^ l * jacobian (partials K z) y ^ l := by
    simp [y, mul_assoc, ← mul_pow, hz.jacobian_mul_jacobian_eq_one hB.isTranscendenceBasis]
  -- The `y` are affine coordinates that are regular at `W`.
  have bounded (i) (hi : i ∈ 𝒢) (inside : ↑i.domain ⊆ (W : Set L)) (s q) :
      (β s).onChart i.basis (y q) ∈ R.boundedPoleRing (W : Set L) := hi s b (t q) W inside hb
  exact ⟨y, 1, fun q ↦ by simpa using hb.2 (t q), ⟨_, coefficient, by simpa using form⟩,
    by simpa using bounded⟩

end FunctionField
