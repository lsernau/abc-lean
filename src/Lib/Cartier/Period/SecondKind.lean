import Lib.Cartier.Period.Primitive
import Lib.Pluricanonical.Logarithmic
import Lib.Resolution.TestFrames

/-!
# The period of a regular pluricanonical form is of the second kind

This file constructs, for the proof of weak positivity in `Lib.Cartier.WeakPositivity`, a top form
modulo `p` whose poles are locally those of exact forms. Let `k ⊆ K ⊆ L` be function fields of
characteristic zero and `z₁, …, zₙ` a transcendence basis of `L / K`. We compute in the ultraproduct
of the reductions `R` of `L` modulo almost all primes `p`. Let the form `f (dz)^m ≠ 0` be regular at
all prime divisors of `L / K`, and put `φ = f^((p - 1) / m)`. For `a ∈ L`, call `(a / φ) dz` a *form
of the second kind* at a prime divisor, and `a` *of the second kind* there, if `((a - r) / φ) dz` is
exact for some `r` that is regular there, that is, if `a - r` is an exact coefficient
(`exactCoeffs`, `formsOfSecondKind`). This imitates the classical differentials of the second kind,
which are locally the sum of an exact and a regular form.

The main result (`exists_period`) gives a form `η dz` that the Cartier operator takes to `1`, with
`φ η = ∑ rⱼ aⱼ`, where the `rⱼ` are polynomials of degree `O(p)` in elements of `K` and the `aⱼ` are
of the second kind at all prime divisors. This form is a multiple of a *period* (`HasPeriod`): the
global top-degree part of a primitive of the Deligne–Illusie cocycle in the Čech–de Rham complex
(`frobeniusCocycle`). For the proof, write `f (dz)^m = b (dlog v)^m` at a prime divisor, with `b`
vanishing there. The periods of this form and of `(dlog v)^m` differ by derivatives of polynomials
in `b`, whose terms of high degree have regular coefficients, while the other terms can be written
without `b`.
-/

open Cartier Cech Filter FunctionField Set Submodule

namespace Cartier.Reduction

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  [Algebra K L] [IsScalarTower k K L] {R : Reduction k L} {n m : ℕ}
  {S M : Set L} {b : L} {x : R.Ultraproduct}

/-! ### Polynomials in a function that clears poles

A *polynomial in `S` over `M`* is a member of `M S°` (`internalSpan`): a combination of members of
the subset `M` of `L` over the ring `S°` of polynomials of degree `O(p)` in finitely many members of
the set `S` (`internalRing`). A polynomial in `S` over `L` is said to have *bounded poles* on `S`
(`boundedPoleRing`): where `S` is regular, its poles have order bounded independently of `p`. -/

section Clears

variable (clears : ∀ a, ∀ᶠ N : ℕ in atTop, b ^ N * a ∈ M)
include clears

/-- **A factor divisible by all powers of `b` clears bounded poles.** Let `M` be a subset of `L`
such that, for each `a ∈ L`, the product `b^N a` lies in `M` for all large `N`; think of the local
ring at a divisor where `b` vanishes. Suppose that for each `N` the element `ρ` is `b^N` times a
polynomial in `S` over the constants. If `x` is a polynomial in `S` with coefficients in `L`, then
`ρ x` is one with coefficients in `M`. All polynomials have degree at most a constant times the
prime `p`. The examples are `ρ = b^((p - 1) / m)` if `b ∈ S`, and `ρ = 1` if `1 / b ∈ S`. -/
theorem mul_mem_internalSpan {ρ}
    (divisible : ∀ N : ℕ, ∃ s ∈ R.internalRing S, ρ = b ^ N • s) (hx : x ∈ R.boundedPoleRing S) :
    ρ * x ∈ R.internalSpan M S := by
  -- The claim is linear over `S°`, so let `x = a` lie in `L`. A power `b^N` takes `a` into `M`.
  refine (span_le (p := (R.internalSpan M S).comap (.mulLeft _ ρ))).2 ?_
    (mem_boundedPoleRing_iff.1 hx)
  rintro _ ⟨a, -, rfl⟩
  obtain ⟨N, cleared : b ^ N * a ∈ M⟩ := (clears a).exists
  obtain ⟨s, hs, rfl⟩ := divisible N
  have product : b ^ N • s * algebraMap L _ a = (b ^ N * a) • s := by
    simp [Algebra.smul_def, mul_right_comm]
  exact mem_comap.2 (mem_of_eq_of_mem product (smul_mem_internalSpan cleared hs))

variable (ne : b ≠ 0)
include ne

/-- Let `b ≠ 0`, and suppose that for each `a ∈ L` the product `b^N a` lies in `M` for all large
`N`. Then an element with bounded poles on `S` is a polynomial in `1 / b` and `S` over `M`. -/
theorem mem_internalSpan_insert_inv (hx : x ∈ R.boundedPoleRing S) :
    x ∈ R.internalSpan M (insert b⁻¹ S) := by
  have inverse : b⁻¹ • 1 ∈ R.internalRing (insert b⁻¹ S) :=
    smul_mem_internalRing (mem_insert ..) (one_mem _)
  simpa using mul_mem_internalSpan clears (ρ := 1)
    (fun N ↦ ⟨_, pow_mem inverse N, by simp [ne, smul_pow]⟩)
    (boundedPoleRing_le_of_subset (subset_insert ..) hx)

/-- **Truncation.** Let `b ≠ 0`, and suppose that for each `a ∈ L` the product `b^N a` lies in `M`
for all large `N`. Let `x` have bounded poles on `b` and `S`, that is, be a polynomial of degree
`O(p)` in them with coefficients in `L`. Then `x` is the sum of such a polynomial with coefficients
in `M` (the terms of high degree in `b`) and an element with bounded poles on `S` alone. -/
theorem exists_sub_mem_boundedPoleRing [CharZero k] (hx : x ∈ R.boundedPoleRing (insert b S)) :
    ∃ u ∈ R.internalSpan M (insert b S), x - u ∈ R.boundedPoleRing S := by
  -- It is a Laurent polynomial in `b` over `M`. Split it into polynomials in `b` and in `1 / b`.
  have laurent : x ∈ R.internalSpan M (insert b (insert b⁻¹ S)) :=
    insert_comm b⁻¹ b S ▸ mem_internalSpan_insert_inv clears ne hx
  obtain ⟨u, hu, rest⟩ := exists_sub_mem_internalSpan ne laurent
  -- Then `x - u` has bounded poles where `b` is regular and where `1 / b` is. Glue.
  have pos : x - u ∈ R.boundedPoleRing (insert b S) :=
    sub_mem hx (mem_boundedPoleRing_of_mem_internalSpan hu)
  have neg : x - u ∈ R.boundedPoleRing (insert b⁻¹ S) :=
    mem_boundedPoleRing_of_mem_internalSpan rest
  exact ⟨u, hu, mem_boundedPoleRing_of_insert_of_insert_inv ne pos neg⟩

end Clears

/-! ### Forms of the second kind -/

variable [CharZero k] [CharZero K] {z : Fin n → L} (hz : IsTranscendenceBasis K z) {f : L}

variable (R m z f) in
/-- The *forms of the second kind* at a prime divisor `O` of `L / K`, each form `(a / φ) dz` given
by its function `a`, where `φ = f^((p - 1) / m)`: the sums of a member of `O` and a function whose
form is exact (`exactCoeffs`). -/
noncomputable def formsOfSecondKind {O : ValuationSubring L} (hO : IsDivisorial K O) :
    Submodule (algebraicClosure K L) L :=
  R.exactCoeffs K m z f ⊔ hO.extendScalars.isOver.toSubalgebra.toSubmodule

variable (hm : 0 < m) (hf : f ≠ 0)
include hz hm hf

section Period

variable (hS : S = range (algebraMap K L)) {A : Submodule k L}
include hS

section Clears

variable (clears : ∀ a, ∀ᶠ N : ℕ in atTop, b ^ N * a ∈ A) (ne : b ≠ 0)
include clears ne

omit hz in
/-- **Derivatives of polynomials in `b`.** Let `S` be the image of the base field `K`, let `b ≠ 0`,
and suppose that for each `a ∈ L` the product `b^N a` lies in `A` for all large `N`. Put
`φ = f^((p - 1) / m)`, and let `φ y` be a polynomial of degree `O(p)` in `b` and `S` over `L`. Then
`φ ∂y/∂zᵢ` is the sum of a polynomial in `S` with exact coefficients (`exactCoeffs`) and a
polynomial in `b` and `S` with coefficients in `A`. -/
theorem mul_extend_mem_exact_sup_regular (i) {y}
    (hy : R.powPredDiv m f * y ∈ R.boundedPoleRing (insert b S)) :
    R.powPredDiv m f * R.extend (partials K z i) y ∈
      (R.internalSpan (R.exactCoeffs K m z f) S).toAddSubgroup ⊔
        (R.internalSpan A (insert b S)).toAddSubgroup := by
  -- Let `M` consist of the `a` such that `a' + v a` and `a b'` lie in `A`, where `v = -φ' / φ`.
  set φ := R.powPredDiv m f
  let δ := partials K z i
  let v := δ f / f / m
  let M := {a | δ a + v * a ∈ A ∧ a * δ b ∈ A}
  have clears_M (a) : ∀ᶠ N : ℕ in atTop, b ^ N * a ∈ M := by
    filter_upwards [clears (δ a + v * a), (tendsto_sub_atTop_nat 1).eventually (clears (a * δ b)),
      clears (a * δ b)] with N first second third
    have leibniz : δ (b ^ N * a) + v * (b ^ N * a) =
        b ^ N * (δ a + v * a) + N • (b ^ (N - 1) * (a * δ b)) := by
      simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
      ring
    rw [mem_ofPred_eq, leibniz, mul_assoc]
    exact ⟨add_mem first (nsmul_mem second N), third⟩
  -- Remove from `φ y` a part `φ u` over `M`. The rest does not involve `b`, so its derivative has
  -- coefficients `a` with `(a / φ) dz` exact.
  obtain ⟨u, hu, truncated⟩ := exists_sub_mem_boundedPoleRing clears_M ne hy
  obtain ⟨u, rfl : φ * u = _⟩ := mul_left_surjective₀ (powPredDiv_ne_zero hf) u
  have rest : φ * R.extend δ (y - u) ∈ R.internalSpan (R.exactCoeffs K m z f) S := by
    subst hS
    exact powPredDiv_mul_extend_mem hm hf i (by rwa [mul_sub])
  -- By the Leibniz rule and the chain rule, `φ u' = (φ u)' + v φ u` has coefficients in `A`.
  have chain : ∀ s ∈ insert b S, ∀ a ∈ M, a * δ s ∈ A := by simp +contextual [M, δ, hS]
  have part : φ * R.extend δ u ∈ R.internalSpan A (insert b S) := by
    rw [R.powPredDiv_mul_extend hm hf]
    exact extend_add_smul_mem_internalSpan chain (fun _ ha ↦ ha.1) hu
  exact AddSubgroup.mem_sup.2 ⟨_, rest, _, part, by simp [mul_sub, δ]⟩

/-- **Comparison of two periods.** Let `f = b g`, where for each `a ∈ L` the product `b^N a` lies in
`A` for all large `N`; think of the local ring `A` at a divisor where `b` vanishes. Let `S` be the
image of the base field `K`, and put `φ = f^((p - 1) / m)`. On the open set where `b` and `S` have
no poles, let a Čech–de Rham cochain `γ` have the periods `η dz` for the form `f (dz)^m` and `η' dz`
for the form `g (dz)^m`, the global top forms of two primitives (`HasPeriod`). Then `φ η` is the sum
of a polynomial of degree `O(p)` in `S` with exact coefficients (`exactCoeffs`) and one in `b` and
`S` with coefficients in `A`. -/
theorem mul_period_mem_exact_sup_regular {g γ η η'} (eq : f = b * g)
    (period : R.HasPeriod K z (R.powPredDiv m f) (insert b S) γ η)
    (period' : R.HasPeriod K z (R.powPredDiv m g) (insert b S) γ η') :
    R.powPredDiv m f * η ∈
      (R.internalSpan (R.exactCoeffs K m z f) S).toAddSubgroup ⊔
        (R.internalSpan A (insert b S)).toAddSubgroup := by
  -- As `b` is regular, `η'` is a period for `f (dz)^m` too.
  set φ := R.powPredDiv m f
  have factor : φ = R.powPredDiv m b * R.powPredDiv m g := by rw [← map_mul, ← eq]
  have second : R.HasPeriod K z φ (insert b S) γ η' := by
    simpa using period'.smul (one_mem _)
      (mem_boundedPoleRing_of_mem_internalRing (powPredDiv_mem_internalRing (mem_insert b S)))
      ((mul_one φ).trans factor)
  -- So the periods differ by a sum of derivatives, which `φ` takes into the group `Y` of the claim.
  set Y := (R.internalSpan _ S).toAddSubgroup ⊔ _
  have difference : φ * (η - η') ∈ Y :=
    period.sub_mem hz second hm hf (hS.superset.trans (subset_insert b S))
      (N := Y.comap (.mulLeft φ))
      fun i _ ↦ mul_extend_mem_exact_sup_regular hm hf hS clears ne i
  -- The high power of `b` in `φ` clears the poles of the second period.
  have regular : φ * η' ∈ Y := by
    rw [factor, mul_assoc]
    exact AddSubgroup.mem_sup_right (mul_mem_internalSpan clears
      (R.exists_powPredDiv_eq_pow_smul hm (mem_insert b S)) period'.mul_mem_boundedPoleRing)
  simpa [mul_sub] using add_mem difference regular

end Clears

/-- **The period at one prime divisor.** Let `f (dz)^m` be regular at the prime divisor `O` of
`L / K`, put `φ = f^((p - 1) / m)`, and let `η dz` be a period of the Frobenius cocycle
(`HasPeriod`). Then `φ η` is a polynomial of degree `O(p)` in the image `S` of `K` with coefficients
of the second kind at `O` (`formsOfSecondKind`). -/
theorem mul_period_mem_of_isDivisorial {β η}
    (period : R.HasPeriod K z (R.powPredDiv m f) S (frobeniusCocycle z β) η)
    {O : ValuationSubring L} (hO : IsDivisorial K O) (form : f ∈ formsAt K ∅ O z m) :
    R.powPredDiv m f * η ∈ R.internalSpan (R.formsOfSecondKind m z f hO) S := by
  -- Write the form as `b (dlog v)^m`, where `b` vanishes at `O`. Take a period `η'` for
  -- `(dlog v)^m`.
  obtain ⟨v, b, vanishes : O.valuation b < 1, eq : f = b * logJacobian (partials K z) v ^ m⟩ :=
    exists_eq_mul_logJacobian_pow R.fg.tower_top hz hO form hm
  obtain ⟨ne : b ≠ 0, log_ne⟩ := mul_ne_zero_iff.1 (eq.symm.trans_ne hf)
  obtain ⟨η', period'⟩ := exists_hasPeriod_genericFibre hz hm log_ne (x := fun _ : Unit ↦ v)
    (fun _ _ ↦ ⟨(), le_rfl⟩) β
  -- Compare the periods: `φ η = s + t`, where `s` has exact coefficients and `t` is a polynomial in
  -- `b` over the local ring `A = O`.
  have divisor : IsDivisorial k O := hO.restrictScalars
  have := R.fg
  have := divisor.isDiscreteValuationRing
  let A := divisor.isOver.toSubalgebra
  have clears : ∀ a, ∀ᶠ N : ℕ in atTop, b ^ N * a ∈ A.toSubmodule := eventually_pow_mul_mem vanishes
  let P := R.internalSpan A
  obtain ⟨s, hs, t, pos : t ∈ P (insert b S), sum⟩ :=
    AddSubgroup.mem_sup.1 (mul_period_mem_exact_sup_regular hz hm hf hS clears ne eq
      (period.mono (subset_insert b S)) (period'.mono (hS.superset.trans (subset_insert b S))))
  -- As `t` can be written without `b`, it is a polynomial in `1 / b` over `A` too.
  have bounded : t ∈ R.boundedPoleRing S := by
    rw [eq_sub_of_add_eq' sum]
    exact sub_mem period.mul_mem_boundedPoleRing (mem_boundedPoleRing_of_mem_internalSpan hs)
  have neg : t ∈ P (insert b⁻¹ S) := mem_internalSpan_insert_inv clears ne bounded
  -- The two expansions glue, since `A` has coordinates `w` over `k`.
  have glued : t ∈ P S := by
    have : IsLocalRing A := inferInstanceAs (IsLocalRing O)
    obtain ⟨q, _, basis⟩ := exists_isTranscendenceBasis_fin R.fg
    obtain ⟨w, -, ⟨independent, w_mem, generate⟩, -⟩ :=
      divisor.exists_isLocalCoordinates basis.trdeg_eq_fintypeCard
    have subset : insert b S ⊆ A := insert_subset (O.mem_of_valuation_le_one b vanishes.le)
      (hS.trans_subset (range_subset_iff.2 hO.isOver))
    exact mem_internalSpan_of_insert_of_insert_inv ne (g := A.val)
      (z := fun l ↦ ⟨w l, w_mem l⟩) independent generate Subtype.range_coe subset pos neg
  -- Exact coefficients and members of `A` are of the second kind.
  exact sum ▸ add_mem (span_mono (image_mono fun _ ↦ mem_sup_left) hs)
    (span_mono (image_mono fun _ ↦ mem_sup_right) glued)

end Period

variable (R) in
/-- **A period of the second kind.** Let `f (dz)^m ≠ 0`, with `m > 0`, be regular at all prime
divisors of `L / K`, and put `φ = f^((p - 1) / m)`. Let `t` be coordinates of `K`. The Cartier
operator for `t` and `z` takes to `1` some `η` such that `φ η` is a finite sum `∑ rⱼ aⱼ`, where the
`rⱼ` are polynomials of degree `O(p)` in elements of `K` and the `aⱼ ∈ L` are of the second kind at
all prime divisors of `L / K` (`formsOfSecondKind`). The proof takes for `η` a multiple of a period
of the Frobenius cocycle (`HasPeriod`). -/
theorem exists_period (form : f ∈ pluriforms K z m) {ι : Type} [Fintype ι] [DecidableEq ι]
    {t : ι → K} (ht : IsTranscendenceBasis k t) :
    ∃ η, R.cartier (Sum.elim (algebraMap K L ∘ t) z) η = 1 ∧ R.powPredDiv m f * η ∈
      R.internalSpan {a | ∀ O (hO : IsDivisorial K O), a ∈ R.formsOfSecondKind m z f hO}
        (range (algebraMap K L)) := by
  -- Fix a lift `β` of Frobenius on the base and a period `η` of its cocycle; it exists because
  -- finitely many logarithmic forms bound the poles of `f`.
  set S := range (algebraMap K L)
  set C := R.internalRing S
  set φ := R.powPredDiv m f
  obtain ⟨u, hu⟩ := exists_isTranscendenceBasis ℚ K
  obtain ⟨β, -⟩ := FrobeniusLift.exists_apply_eq R hu 0
  have : Algebra.EssFiniteType K L := R.fg.tower_top
  obtain ⟨T, dominated⟩ := hz.exists_isValuativelyDominated form
  obtain ⟨η, period : R.HasPeriod K z φ S (frobeniusCocycle z fun _ ↦ β) η⟩ :=
    exists_hasPeriod_genericFibre hz hm hf dominated fun _ ↦ β
  -- A multiple `g η` with `g ∈ C` has the image `1`. It remains to expand `x = φ η` over `C`.
  obtain ⟨g, hg : g ∈ C, one : R.cartier _ (g * η) = 1⟩ := period.exists_cartier_mul_eq_one hz ht
  let x := φ * η
  have multiple : φ * (g * η) = (⟨g, hg⟩ : C) • x := mul_left_comm ..
  refine ⟨g * η, one, mem_of_eq_of_mem multiple (smul_mem _ _ ?_)⟩
  -- It is a combination over `C` of members of `L`. At each divisor `O` these can be chosen in the
  -- space `V O` of functions of the second kind, a space over the closure `K'` of `K` in `L`.
  let K' := algebraicClosure K L
  let V (O : {O // IsDivisorial K O}) : Submodule K' L := R.formsOfSecondKind m z f O.2
  have bounded : x ∈ R.internalSpan univ S :=
    mem_boundedPoleRing_iff.1 period.mul_mem_boundedPoleRing
  have single (O) : x ∈ R.internalSpan (V O) S :=
    mul_period_mem_of_isDivisorial hz hm hf rfl period O.2 (form O.1 O.2)
  -- One choice serves all divisors, as `C` is linearly disjoint from `L` over `K'`.
  have constants : range (algebraMap C R.Ultraproduct) ⊆ R.constants K' := by
    rintro _ ⟨r, rfl⟩
    exact mem_constants_of_mem_internalRing
      (range_subset_iff.2 fun a ↦ ⟨algebraMap K K' a, rfl⟩) r.2
  have disjoint : (IntermediateField.adjoin K' (range (algebraMap C _))).LinearDisjoint L :=
    (R.linearDisjoint_constants K').of_le_left (IntermediateField.adjoin_le_iff.2 constants)
  have all : x ∈ R.internalSpan ↑(⨅ O, V O) S := mem_span_image_iInf disjoint bounded single
  refine span_mono (image_mono ?_) all
  exact fun a ha O hO ↦ (mem_iInf V).1 ha ⟨O, hO⟩

end Cartier.Reduction

