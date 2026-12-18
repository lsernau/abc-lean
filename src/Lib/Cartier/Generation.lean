import Lib.Cartier.Order
import Lib.Cartier.Period.Acyclic
import Lib.Pluricanonical.Relative

/-!
# Generic generation of adjoint linear systems

This file produces pluricanonical forms as images of the Cartier operator `Φ`, and proves Kollár's
generation theorem at the generic point, for a generically finite map to projective space.
Let `L / k` be a function field of dimension `n` in
characteristic zero, with canonical divisor `K`. We compute in the ultraproduct of its reductions
modulo almost all primes `p`. A *combination* has its coefficients in the ultraproduct of the
constants (`constantSpan`).

Let `H` be the divisor of poles of the coordinates `x` of a subfield `Ω`, and let `ξ` and `r` be
polynomials of degree `O(p)` in members of `L` and of `Ω`. Suppose that at each prime divisor the
images `Φ (ξ w)` have poles at most `m K + e H` for almost all multipliers `w` in `x`
(`multipliers`). As the images lie in a space of finite dimension, almost all `w` serve all
divisors. So if a sum of such `Φ (ξ r)` lies in `L`, it is a combination over `Ω` of sections of
`m K + e H` (`mem_span_twistedPluriforms_of_cartier_eq`; also used in
`Lib.Cartier.WeakPositivity`). If `L` is finite over `Ω = k(x)`, each function is such a sum, with
all `ξ` in `L`. So the sections of `K + (n + 1) H` span `L`
(`span_twistedPluriforms_eq_top`), and `K + (n + 2) H` defines a birational map
(`isBirationalSystem_twistedPluriforms`). This is used in `Lib.Pluricanonical.Birational` and
`Lib.Birational.Effective`.

Reference: Kollár, 1986, as in Popa, Schnell, On direct images of pluricanonical bundles, 2014,
Prop. 1.2.
-/

namespace FunctionField

open Cartier Reduction IntermediateField Set Submodule

variable {k L σ : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype σ] [DecidableEq σ]
  {z : σ → L}

/-- **Cartier images are spanned by sections.** This produces sections of `m K + e H`. Here `K` is
the canonical divisor of `L`, written against the top form `dz` of a transcendence basis `z` of
`L / k`, and `H` is the divisor of poles of a family `x`. Let `t` be a transcendence basis of a
subfield `Ω`. Reduce `L` modulo almost all primes `p` (the reduction `R`), and let `Φ` be the
Cartier operator of `dz` on the ultraproduct of the reductions. Let `f = Φ (ψ y)` lie in `L`. The
factor `ψ` is a polynomial of degree `O(p)` in members of `L` (`internalRing`), and `y = ∑ rₐ a`
with `a` in a subset `A` of `L` and such polynomials `rₐ` in members of `Ω` (`internalSpan`).

The hypothesis `poles` says that for `a ∈ A` the forms `Φ (a ψ w) (dz)^m` have poles at most
`m K + e H`. It follows the definition of `twistedPluriforms`, one line for each datum: a prime
divisor `O`; a function `β` with `β, β xₗ ∈ O`, which cancels the pole of `H`; vector fields `v`
that preserve `O`, on which `dz` takes the value `jacobian v z`. For all sufficiently divisible
polynomials `w` of degree `O(p)` in `t` (`multipliers`; how divisible may depend on these data),
the value of `β^e Φ (a ψ w) (dz)^m` on `v` must be a combination of members of `O` over the
ultraproduct of the constants (`constantSpan`). Then `f` is a linear combination over `Ω` of
sections of `m K + e H`. -/
theorem mem_span_twistedPluriforms_of_cartier_eq {Ω τ : Type} [Field Ω] [Algebra k Ω]
    [Algebra Ω L] [IsScalarTower k Ω L] [Fintype τ]
    {R : Reduction k L} (hz : IsTranscendenceBasis k z) {t : τ → Ω} (ht : IsTranscendenceBasis k t)
    {x : τ → L} {ψ y : R.Ultraproduct} {A : Set L}
    (hψ : ψ ∈ R.internalRing univ) (hy : y ∈ R.internalSpan A (range (algebraMap Ω L)))
    {m e : ℕ}
    (poles : ∀ a ∈ A, ∀ O, IsDivisorial k O →
      ∀ β ∈ O, (∀ l, β * x l ∈ O) →
      ∀ v : σ → Derivation k L L, (∀ i, IsTangentAt ∅ O (v i)) →
      ∀ᶠ w in R.multipliers t,
        (β ^ e * jacobian v z ^ m) • R.cartier z (a • ψ * w) ∈ R.constantSpan O)
    {f : L} (hf : R.cartier z (ψ * y) = f • 1) :
    f ∈ span Ω (twistedPluriforms k z m e x : Set L) := by
  -- Write `y = ∑ rₐ a`. Apply a retraction `ρ` onto `L`, and treat one term. Put `Φ w = Φ (a ψ w)`.
  obtain ⟨T, subset : (T : Set L) ⊆ A, r, rfl : ∑ a : T, r a • algebraMap L _ a.1 = y⟩ :=
    (mem_span_image_iff_exists_fun _).1 hy
  obtain ⟨ρ, fixes : ρ 1 = 1,
      keeps : ∀ O : ValuationSubring L, O.IsOver k → ∀ y ∈ R.constantSpan O, ρ y ∈ O⟩ :=
    R.exists_retraction
  have value : ∑ a : T, ρ (R.cartier z (a.1 • ψ * r a)) = f := by
    simpa [fixes, Finset.mul_sum, Subalgebra.smul_def, Algebra.algebraMap_eq_smul_one]
      using congrArg ρ hf
  rw [← value]
  refine Submodule.sum_mem _ fun a _ ↦ ?_
  let Φ (w) := R.cartier z (a.1 • ψ * w)
  -- The images `Φ w` lie in a space of finite dimension. So almost all of them lie in every
  -- subspace `G` that holds almost all of them.
  obtain ⟨V, -, fg, finite : ∀ᶠ w in R.multipliers t, Φ w ∈ V⟩ :=
    exists_fg_eventually_cartier_mem hz
      (smul_mem_internalRing ⟨a, rfl⟩ (internalRing_mono (by simp) hψ)) t
  have uniform : ∀ᶠ w in R.multipliers t, ∀ G : Submodule R.InternalConstants R.Ultraproduct,
      (∀ᶠ w' in R.multipliers t, Φ w' ∈ G) → Φ w ∈ G := fg.eventually_forall_mem finite
  -- Each bound on poles cuts out such a subspace `G`, and `ρ` keeps the bound.
  have sections : ∀ᶠ w in R.multipliers t, ρ (Φ w) ∈ twistedPluriforms k z m e x := by
    filter_upwards [uniform] with w all O hO β hβ cancels v tangent
    let μ := β ^ e * jacobian v z ^ m
    let G := (R.constantSpan O).comap (.mulLeft R.InternalConstants (algebraMap L _ μ))
    have most : ∀ᶠ w' in R.multipliers t, Φ w' ∈ G :=
      poles a (subset a.2) O hO β hβ cancels v tangent
    have bound : ρ (μ • Φ w) ∈ O := keeps O hO.isOver _ (all G most)
    show β ^ e * ρ (Φ w) * jacobian v z ^ m ∈ O
    simpa [μ, mul_right_comm] using bound
  -- Let `G` be the preimage under `ρ` of the span of the sections. It holds almost all images
  -- `Φ w`, hence also `Φ rₐ`.
  let G := (span Ω (twistedPluriforms k z m e x : Set L)).comap (ρ.restrictScalars Ω)
  have most : ∀ᶠ w in R.multipliers t, Φ w ∈ G := sections.mono fun _ ↦ (subset_span ·)
  exact cartier_mul_mem_of_eventually ht (r a).2 most

variable {x : σ → L} (hx : IsTranscendenceBasis k x) (fg : Algebra.EssFiniteType k L)
  (hz : IsTranscendenceBasis k z)
include hx fg hz

/-- **Generic generation** (Kollár). Let `L / k` be a function field of dimension `n` with canonical
divisor `K`, and let `H` be the divisor of poles of a transcendence basis `x`. The sections of
`K + (n + 1) H` span `L` over `k(x)`. -/
theorem span_twistedPluriforms_eq_top :
    span (adjoin k (range x)) (twistedPluriforms k z 1 (Fintype.card σ + 1) x : Set L) = ⊤ := by
  -- The field `L` is finite over `Ω = k(x)`, so no valuation ring but `L` contains `Ω`.
  set Ω := adjoin k (range x)
  have := hx.isAlgebraic_field
  have whole {O : ValuationSubring L} (hO : O.IsOver Ω) : O = ⊤ :=
    top_unique fun a _ ↦ hO.mem_of_isIntegral (Algebra.IsIntegral.isIntegral a)
  let t (i) : Ω := ⟨x i, subset_adjoin k _ ⟨i, rfl⟩⟩
  have ht : IsTranscendenceBasis k t := hx.of_comp Ω.val Ω.val.injective
  -- A function `f` is the image of `f^p z^(p-1)`. This has bounded poles at each valuation ring
  -- over `Ω`, so it is a sum `∑ aⱼ rⱼ` with `aⱼ ∈ L` and polynomials `rⱼ` in members of `Ω`.
  obtain ⟨R⟩ := nonempty_reduction fg
  refine eq_top_iff.2 fun f _ ↦ ?_
  let y := R.frob f * ∏ i, R.pow (· - 1) (z i)
  have polynomial : y ∈ R.internalRing univ :=
    mul_mem (frob_mem_internalRing trivial) (prod_pow_pred_mem_internalRing fun _ ↦ trivial)
  have bounded : y ∈ R.boundedPoleRing (range (algebraMap Ω L)) :=
    mem_boundedPoleRing_of_valuationSubring fun W above ↦
      whole (range_subset_iff.1 above) ▸ mem_boundedPoleRing_of_mem_internalRing polynomial
  have expansion : y ∈ R.internalSpan univ (range (algebraMap Ω L)) :=
    mem_boundedPoleRing_iff.1 bounded
  have image : R.cartier z (1 * y) = f • 1 := by simp [y, cartier_frob_mul, cartier_prod_pow hz.1]
  refine mem_span_twistedPluriforms_of_cartier_eq hz ht (one_mem _) expansion
    (fun a _ O hO β hβ cancels v tangent ↦ ?_) image
  -- At a prime divisor `O` the forms `Φ (a w) dz` have at most the poles of `(n + 1) H`: the value
  -- of `a dz` on `v` is a fixed function, and the multipliers `w` remove its pole, as `Ω ⊈ O`.
  have not_over : ¬O.IsOver Ω := fun base ↦ hO.ne_top (whole base)
  have value : jacobian v z • a • (1 : R.Ultraproduct) = (jacobian v z * a) • 1 := smul_smul ..
  rw [pow_one, ← image_id (O : Set L)]
  exact eventually_smul_cartier_mem_constantSpan hz hO ht tangent hβ cancels
    not_over.elim (one_mem _) value

/-- Let `L / k` be a function field of dimension `n` with canonical divisor `K`, and let `H` be the
divisor of poles of a transcendence basis `x`. Then `K + (n + 2) H` defines a birational map: it
has a nonzero section, and the ratios of its sections generate the field `L` over `k`. -/
theorem isBirationalSystem_twistedPluriforms :
    (∃ e ∈ twistedPluriforms k z 1 (Fintype.card σ + 2) x, e ≠ 0) ∧
      IsBirationalSystem k (twistedPluriforms k z 1 (Fintype.card σ + 2) x : Set L) := by
  -- The sections `V` of `K + (n + 1) H` span `L` over `k(x)`. Their products with `1` and the `xᵢ`
  -- are sections `W` of `K + (n + 2) H`.
  have spans := span_twistedPluriforms_eq_top hx fg hz
  set V := twistedPluriforms k z 1 (Fintype.card σ + 1) x
  set W := twistedPluriforms k z 1 (Fintype.card σ + 2) x
  have le : V ≤ W := twistedPluriforms_mono (by simp)
  obtain ⟨e, he, ne⟩ : ∃ e ∈ V, e ≠ 0 :=
    exists_apply_ne_zero_of_mem_span (spans.ge (mem_top (x := 1))) .id one_ne_zero
  -- So the field of ratios of `W` contains the `xᵢ`, and `W` is birational.
  have mem (i) : e * x i ∈ W := by
    simpa only [mul_comm e, add_comm 1] using mul_mem_twistedPluriforms (self_mem_polesLE i) he
  have base : adjoin k (range x) ≤ fieldOfRatios k (W : Set L) := adjoin_le_fieldOfRatios ne <| by
    simpa [le he] using mem
  exact ⟨⟨e, le he, ne⟩, .of_span_eq_top base (eq_top_mono (span_mono le) spans)⟩

end FunctionField
