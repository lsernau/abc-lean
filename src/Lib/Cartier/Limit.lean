import Lib.CommAlg.IntegralExtension.Basic
import Lib.Cartier.Reduction
import Lib.Field.LinearDisjointness.Basic
import Lib.Field.Transcendence.Derivation
import Lib.Valuation.ZariskiRiemann.Compact

/-!
# The ultraproduct of the reductions of a function field

This file carries derivations from a function field `Ω / k` of characteristic zero to its reductions
modulo primes, and back to their ultraproduct. A reduction `R` (`Reduction`) consists of maps from
`Ω` to fields `R.Λ p` of characteristic `p` that respect any given sum or product for almost all
`p`, in the sense of a fixed ultrafilter, and take some transcendence basis to separating ones. The
ultraproduct of the `R.Λ p` is a field of characteristic zero that contains `Ω`. Its elements are
called *internal functions*, and those of the ultraproduct of the reductions of `k` *internal
constants*.

A derivation of `Ω` has reductions (`Reduction.reduce`), which extend it to the ultraproduct
(`Reduction.extend`). So a transcendence basis stays `p`-independent modulo almost all `p`, and the
action of its Cartier operator on top forms does not depend on the basis
(`cartierOperator_jacobian_mul`). If a subfield `K` is algebraically closed in `Ω`, the common
kernel of the extensions of the derivations over `K` is
linearly disjoint from `Ω` over `K` (`linearDisjoint_constants`), since a space of relations is
stable under differentiation. So, if `k` itself is algebraically closed in `Ω`, a function that is a
combination of a set `S` over the internal constants is one over `k` (`mem_span_of_red_mem_span`).

Reference: Kolchin, Differential Algebra and Algebraic Groups, 1973, Ch. II, Cor. 1; Schoutens, The
Use of Ultraproducts in Commutative Algebra, 2010.
-/

open Filter FunctionField Set Submodule Ultrafilter.Ultraproduct

theorem AlgebraicIndependent.algebraMap_comp {k K L ι : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] {t : ι → K} (ht : AlgebraicIndependent k t) :
    AlgebraicIndependent k (algebraMap K L ∘ t) :=
  ht.map' (f := IsScalarTower.toAlgHom k K L) (algebraMap K L).injective

/-! ### The ultraproducts of the constants and of the functions -/

namespace Cartier.Reduction

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (R : Reduction k Ω)

/-- The field `k°` of *internal constants*: the ultraproduct of the fields of constants `R.κ p`. -/
abbrev InternalConstants : Type := primeUltrafilter.Product R.κ

/-- The field of *internal functions*: the ultraproduct of the reductions `R.Λ p` of the function
field `Ω`. It has characteristic zero, and contains `Ω` and the internal constants. -/
abbrev Ultraproduct : Type := primeUltrafilter.Product R.Λ

instance (p : Nat.Primes) : CharP (R.Λ p) p := charP_of_injective_algebraMap' (R.κ p) p

/-- A subfield of `Ω` embeds in the ultraproduct: a function goes to the class of its reductions. -/
noncomputable instance (priority := 50) (L : Type) [CommRing L] [Algebra L Ω] :
    Algebra L R.Ultraproduct :=
  (R.hom.toUltraproduct.comp (algebraMap L Ω)).toAlgebra

instance (K L : Type) [CommRing K] [CommRing L] [Algebra K L] [Algebra K Ω] [Algebra L Ω]
    [IsScalarTower K L Ω] : IsScalarTower K L R.Ultraproduct :=
  .of_algebraMap_eq fun a ↦
    congrArg R.hom.toUltraproduct (IsScalarTower.algebraMap_apply K L Ω a)

variable {R}

/-- The image in the ultraproduct of an element of a subfield of `Ω` is the class of its
reductions. -/
theorem algebraMap_eq_classOf {L : Type} [CommRing L] [Algebra L Ω] (a : L) :
    algebraMap L R.Ultraproduct a = primeUltrafilter.classOf fun p ↦ R.red p (algebraMap L Ω a) :=
  rfl

/-- A function acts on the class of a family by multiplying each member by its reduction. -/
theorem smul_classOf {L : Type} [CommRing L] [Algebra L Ω] (a : L) (y : ∀ p, R.Λ p) :
    a • primeUltrafilter.classOf y =
      primeUltrafilter.classOf fun p ↦ R.red p (algebraMap L Ω a) * y p := by
  rw [Algebra.smul_def, algebraMap_eq_classOf, ← map_mul]
  rfl

/-! ### Derivations of the reductions and of the ultraproduct -/

variable (R)

/-- **Derivations reduce.** For a derivation `δ` of `Ω / k` there are derivations `δ' p` modulo the
primes that agree with `δ` on each given function for almost all `p`. -/
theorem exists_derivation_red (δ : Derivation k Ω Ω) :
    ∃ δ' : ∀ p, Derivation (R.κ p) (R.Λ p) (R.Λ p),
      ∀ a, ∀ᶠ p in primeUltrafilter, δ' p (R.red p a) = R.red p (δ a) := by
  -- Prescribe the values of `δ' p` on a transcendence basis that reduces to a separating one.
  have := R.charZero
  obtain ⟨_, _, z, hz, separating⟩ := R.exists_isSeparable
  obtain ⟨δ', values⟩ : ∃ δ' : ∀ p, Derivation (R.κ p) (R.Λ p) (R.Λ p),
      ∀ᶠ p in primeUltrafilter, ∀ i, δ' p (R.red p (z i)) = R.red p (δ (z i)) :=
    skolem.1 <| separating.mono fun p ⟨independent, _⟩ ↦
      independent.exists_derivation_apply_eq_of_isSeparable _
  -- The induced derivation `Δ` of the ultraproduct vanishes on `k` and agrees with `δ` on the
  -- basis, hence on `Ω`.
  let Δ := mapDerivation primeUltrafilter δ'
  have kills (a) : Δ (algebraMap k R.Ultraproduct a) = 0 :=
    (congrArg Δ (R.hom.commutes a)).trans (Δ.map_algebraMap _)
  have extension : (Δ.extendScalars k kills).Extends δ :=
    Derivation.extends_of_apply_eq hz fun i ↦ classOf_eq_iff.2 (values.mono fun _ eq ↦ eq i)
  exact ⟨δ', fun a ↦ (classOf_eq_iff (a := fun p ↦ δ' p _)).1 (extension a)⟩

section Extension

variable {K : Type} [Field K] [Algebra k K] [Algebra K Ω] [IsScalarTower k K Ω]
    (δ : Derivation K Ω Ω)

/-- The *reductions* of a derivation `δ`: a choice of derivations modulo the primes that agree with
`δ` on each given function for almost all `p` (`reduce_red`). -/
noncomputable def reduce : ∀ p, Derivation (R.κ p) (R.Λ p) (R.Λ p) :=
  (R.exists_derivation_red (δ.restrictScalars k)).choose

/-- For almost all `p`, the reduction of `δ` takes the reduction of `a` to the reduction of `δ a`.
-/
theorem reduce_red (a : Ω) :
    ∀ᶠ p in primeUltrafilter, R.reduce δ p (R.red p a) = R.red p (δ a) :=
  (R.exists_derivation_red (δ.restrictScalars k)).choose_spec a

/-- The *extension* of a derivation of `Ω` to the ultraproduct: the derivation that its reductions
induce. It is linear over the internal constants. -/
noncomputable def extend : Derivation R.InternalConstants R.Ultraproduct R.Ultraproduct :=
  mapDerivation primeUltrafilter (R.reduce δ)

/-- The extension of `δ` acts on the class of a family by the reductions of `δ`, prime by prime. -/
theorem extend_classOf (x : ∀ p, R.Λ p) :
    R.extend δ (primeUltrafilter.classOf x) = primeUltrafilter.classOf fun p ↦ R.reduce δ p (x p) :=
  rfl

/-- The extension of `δ` agrees with `δ` on `Ω`. -/
@[simp] theorem extend_algebraMap (a : Ω) :
    R.extend δ (algebraMap Ω R.Ultraproduct a) = algebraMap Ω R.Ultraproduct (δ a) :=
  classOf_eq_iff.2 (R.reduce_red δ a)

/-- The extensions of two commuting derivations commute. -/
theorem extend_comm {δ' : Derivation K Ω Ω} (comm : ∀ a, δ (δ' a) = δ' (δ a)) (x : R.Ultraproduct) :
    R.extend δ (R.extend δ' x) = R.extend δ' (R.extend δ x) := by
  -- Modulo almost all `p` the commutator vanishes on a separating transcendence basis.
  obtain ⟨x, rfl⟩ := classOf_surjective _ x
  obtain ⟨_, _, z, -, separating⟩ := R.exists_isSeparable
  have basis (i) : R.extend δ (R.extend δ' (algebraMap Ω _ (z i))) =
      R.extend δ' (R.extend δ (algebraMap Ω _ (z i))) := by simp [comm]
  simp only [algebraMap_eq_classOf, extend_classOf, classOf_eq_iff] at basis ⊢
  filter_upwards [separating, eventually_all.2 basis] with p ⟨_, separable⟩ basis
  exact sub_eq_zero.1 <| ⁅R.reduce δ p, R.reduce δ' p⁆.apply_eq_zero_of_isSeparable
    (forall_mem_range.2 fun i ↦ sub_eq_zero.2 (basis i)) (separable.isSeparable _ _)

end Extension

/-! ### Coordinates and the Cartier operator modulo `p` -/

section Derivations

open IntermediateField

variable {σ K : Type} [Fintype σ] [DecidableEq σ] {z : σ → Ω} [Field K] [Algebra k K]

/-- If `δ = ∂/∂zᵢ`, then for almost all `p` the reduction of `δ` is the `i`-th partial derivative
with respect to the reductions of `z`. -/
theorem reduce_dual [Algebra K Ω] [IsScalarTower k K Ω] {δ : Derivation K Ω Ω} {i : σ}
    (dual : ∀ j, δ (z j) = if i = j then 1 else 0) :
    ∀ᶠ p in primeUltrafilter, ∀ j, R.reduce δ p (R.red p (z j)) = if i = j then 1 else 0 := by
  filter_upwards [eventually_all.2 fun j ↦ R.reduce_red δ (z j), R.hom.map_zero,
    R.hom.map_one] with p eq zero one
  simp [eq, dual, apply_ite (R.red p), zero, one]

variable [CharZero k]

/-- Let `ι` embed a field `K` with transcendence basis `z` in `Ω`. Each member of `K` reduces into
the field `Λ^p(z)` for almost all `p`. -/
theorem red_mem_pthField (ι : K →ₐ[k] Ω) {z : σ → K} (hz : IsTranscendenceBasis k z) (a : K) :
    ∀ᶠ p : Nat.Primes in primeUltrafilter, R.red p (ι a) ∈ pthField p (R.red p ∘ ι ∘ z) := by
  -- The polynomials of degree at most `p` in `a`, so the affine ones, are sums `∑ a_α^p z^α`.
  have := R.fg.of_algHom ι
  obtain ⟨S, -, -, expand⟩ := R.hom.exists_finite_affineForms_pow_le ι
    hz.span_range_kaehlerDifferential_eq_top (finite_singleton (ι a)) (by simp) 1
  filter_upwards [expand] with p expand
  have le : affineForms (R.κ p) (R.red p '' {ι a}) ≤
      pthExpansions p (span (R.κ p) (R.red p '' S)) (R.red p ∘ ι ∘ z) :=
    (le_self_pow (Submodule.one_le.2 one_mem_affineForms) (by simp [p.2.ne_zero])).trans expand
  exact mem_pthField_of_mem_pthExpansions (le (mem_affineForms (by simp)))

/-- For almost all `p`, the reductions of a transcendence basis generate the reduction of `Ω` over
its `p`-th powers. -/
theorem mem_pthField (hz : IsTranscendenceBasis k z) :
    ∀ᶠ p : Nat.Primes in primeUltrafilter, ∀ f, f ∈ pthField p (R.red p ∘ z) := by
  -- Some transcendence basis `y` stays separating, so `Λ = Λ^p(y) ⊆ Λ^p(z)`.
  obtain ⟨_, _, y, -, separating⟩ := R.exists_isSeparable
  filter_upwards [separating, eventually_all.2 (R.red_mem_pthField (.id k Ω) hz <| y ·)]
    with p ⟨_, separable⟩ mem f
  exact adjoin_le_iff.2 (range_subset_iff.2 mem) (mem_pthField_of_isSeparable separable f)

/-- If `z` is algebraically independent, then its reductions are `p`-independent for almost all
`p`. -/
theorem isPIndependent (hz : AlgebraicIndependent k z) :
    ∀ᶠ p : Nat.Primes in primeUltrafilter, IsPIndependent p (R.red p ∘ z) := by
  exact (eventually_all.2 fun i ↦ R.reduce_dual (hz.partials_apply i)).mono fun p dual ↦
    Derivation.linearIndependent_monomial p (frobenius (R.Λ p) p).range
      (by simp [frobenius_def]) dual

/-- **The Cartier operator on top forms does not depend on the coordinates.** Let `z` and `v` be
transcendence bases of a field `K` embedded in `Ω`, with `dz = J dv`, and `C_z`, `C_v` their Cartier
operators modulo `p`. For almost all `p`, `C_v (J f) = J C_z f` for every `f` in the field
`Λ^p(z)`. -/
theorem cartierOperator_jacobian_mul (ι : K →ₐ[k] Ω) {z v : σ → K}
    (hz : IsTranscendenceBasis k z) (hv : IsTranscendenceBasis k v) :
    ∀ᶠ p : Nat.Primes in primeUltrafilter, ∀ f ∈ pthField p (R.red p ∘ ι ∘ z),
      cartierOperator p (R.red p ∘ ι ∘ v) (R.red p (ι (jacobian (partials k v) z)) * f) =
        R.red p (ι (jacobian (partials k v) z)) * cartierOperator p (R.red p ∘ ι ∘ z) f := by
  -- Pass from `v` to `z` by exchanges. Replacing `w j` by `b` multiplies the Jacobian by `∂b/∂wⱼ`.
  let r (p a) := R.red p (ι a)
  have hr : IsAlmostAlgHom R.constHom r := R.hom.comp_algHom ι
  let C (w : σ → K) (p : Nat.Primes) := cartierOperator p (r p ∘ w)
  let F (w : σ → K) (p : Nat.Primes) := pthField p (r p ∘ w)
  let P (w : σ → K) : Prop := ∀ᶠ p in primeUltrafilter, ∀ f ∈ F w p,
    C v p (r p (jacobian (partials k v) w) * f) = r p (jacobian (partials k v) w) * C w p f
  have base : P v := hr.map_one.mono fun p one f _ ↦ by simp [hv.jacobian_self, one]
  refine hv.exchange_induction hz base fun w hw (ih : P w) j b basis ↦ ?_
  set w' := Function.update w j b
  set d := partials k w j b
  have product : jacobian (partials k v) w' = jacobian (partials k v) w * d := by
    rw [hw.jacobian_chain_rule, jacobian_update hw.1.partials_apply]
  have factor : ∀ᶠ p in primeUltrafilter, r p d ∈ F w p := R.red_mem_pthField ι hw d
  have le : ∀ᶠ p in primeUltrafilter, F w' p ≤ F w p :=
    (eventually_all.2 (R.red_mem_pthField ι hw <| w' ·)).mono fun _ mem ↦
      adjoin_le_iff.2 (range_subset_iff.2 mem)
  have exchange : ∀ᶠ p in primeUltrafilter, ∀ f ∈ F w' p, C w p (r p d * f) = r p d * C w' p f := by
    -- Extend `∂/∂wⱼ` to a derivation `δ` of `Ω`. Modulo `p` it is still `∂/∂wⱼ`.
    obtain ⟨δ, hδ⟩ := (partials k w j).exists_extension_algHom ι
    have dual (l) : δ ((ι ∘ w) l) = if j = l then 1 else 0 := by simp [hδ, hw.1.partials_apply]
    filter_upwards [R.reduce_dual dual, R.reduce_red δ (ι b), le, factor,
      R.isPIndependent (hw.1.map' ι.injective), R.isPIndependent (basis.1.map' ι.injective)]
      with p dual derivative le factor old new f hf
    -- Change the coordinate `j` modulo `p`. The derivative of the new one is the reduction of `d`.
    simpa [w', derivative, hδ] using! old.cartierOperator_mul_derivation dual new
      (by simp +contextual [w']) le hf (by simpa [w', derivative, hδ])
  filter_upwards [ih, exchange, le, factor, hr.map_mul (jacobian (partials k v) w) d]
    with p ih exchange le factor reduced f hf
  rw [product, reduced, mul_assoc, ih _ (mul_mem factor (le hf)), exchange f hf, mul_assoc]

/-- **The Cartier operator fixes logarithmic forms.** Let `z` be a transcendence basis, and write
`dlog z = dlog z₁ ∧ ⋯ ∧ dlog zₙ` in the coordinates `v`. For almost all `p`, the Cartier operator
fixes the reduction of this form. -/
theorem cartierOperator_logJacobian {v} (hz : IsTranscendenceBasis k z)
    (hv : IsTranscendenceBasis k v) : ∀ᶠ p : Nat.Primes in primeUltrafilter,
    cartierOperator p (R.red p ∘ v) (R.red p (logJacobian (partials k v) z)) =
      R.red p (logJacobian (partials k v) z) := by
  -- With `Z = ∏ zᵢ` the form is `dz / Z`. In the coordinates `z` the operator fixes
  -- `1 / Z = (1 / Z)^p Z^(p-1)`.
  rw [logJacobian_eq_jacobian_div_prod, div_eq_mul_inv, ← zpow_neg_one]
  filter_upwards [R.cartierOperator_jacobian_mul (.id k Ω) hz hv, R.isPIndependent hz.1,
    R.mem_pthField hz, R.hom.map_mul (jacobian (partials k v) z) ((∏ i, z i) ^ (-1 : ℤ)),
    R.hom.map_zpow (∏ i, z i) (-1), R.hom.map_prod .univ z]
    with p forms independent all mul inverse product
  set Z := ∏ i, R.red p (z i)
  have split : Z⁻¹ ^ (p : ℕ) * Z ^ (p - 1 : ℕ) = Z⁻¹ := by
    by_cases Z = 0 <;> simp [*, p.2.ne_zero, pow_sub₀ _ _ p.2.one_le]
  have fixed : cartierOperator p (R.red p ∘ z) Z⁻¹ = Z⁻¹ := by
    simpa only [Finset.prod_pow, Function.comp, Z, split] using
      independent.cartierOperator_pow_mul_prod_pow_sub_one Z⁻¹
  rw [mul, inverse, product]
  simpa [fixed] using forms Z⁻¹ (all _)

end Derivations

/-! ### Constants -/

variable (K : Type) [Field K] [Algebra k K] [Algebra K Ω] [IsScalarTower k K Ω]

/-- The *constants* over `K`: the elements of the ultraproduct on which the extensions of all
derivations of `Ω / K` vanish. They are the internal functions with zero derivatives along the
fibres of `Ω / K`; the classes of `p`-th powers are among them. -/
def constants : IntermediateField K R.Ultraproduct where
  carrier := {x | ∀ δ : Derivation K Ω Ω, R.extend δ x = 0}
  mul_mem' ha hb δ := by simp [ha δ, hb δ]
  add_mem' ha hb δ := by simp [ha δ, hb δ]
  algebraMap_mem' a δ := by simp [IsScalarTower.algebraMap_apply K Ω R.Ultraproduct]
  inv_mem' a ha δ := by simp [Derivation.leibniz_inv, ha δ]

/-- **Linear disjointness.** If `K` is algebraically closed in `Ω`, then the constants over `K` and
the field `Ω` are linearly disjoint over `K`. -/
theorem linearDisjoint_constants [IsIntegrallyClosedIn K Ω] : (R.constants K).LinearDisjoint Ω :=
  have := R.charZero
  have : CharZero K := Algebra.charZero_of_charZero k K
  IntermediateField.linearDisjoint_of_forall_derivation_extends fun δ ↦
    ⟨R.extend δ, fun _ ↦ by simp, fun _ hx ↦ hx δ⟩

/-! ### Spans over the internal constants -/

variable {R} {S : Set Ω} {y : ∀ p, R.Λ p}

variable (R S) in
/-- The span of a set `S` of functions, in the ultraproduct of the fields modulo `p`, over the
ultraproduct `k°` of the constants. Its members are given, modulo almost all `p`, by linear
combinations of the reductions of finitely many fixed members of `S`. -/
noncomputable abbrev constantSpan : Submodule R.InternalConstants R.Ultraproduct :=
  span R.InternalConstants (algebraMap Ω R.Ultraproduct '' S)

/-- Let `f` map an algebra to `Ω`, and let a subspace of it reduce to the spaces `V' p` (`Reduces`).
The class of a family of members of the `V' p` lies in the `k°`-span of the image of `f`. -/
theorem classOf_mem_constantSpan {A : Type} [CommRing A] [Algebra k A] {f : A →ₐ[k] Ω} {V V'}
    (hV : (R.hom.comp_algHom f).Reduces V V') (hy : ∀ᶠ p in primeUltrafilter, y p ∈ V' p) :
    primeUltrafilter.classOf y ∈ R.constantSpan (range f) := by
  obtain ⟨T, hT, -, spans⟩ := hV
  refine span_mono (image_mono (image_subset_range ..)) (R.hom.classOf_mem_span (hT.image f) ?_)
  filter_upwards [hy, spans] with p hy spans
  rwa [image_image, ← spans]

variable (R) in
open IntermediateField in
/-- If `K` is algebraically closed in `Ω`, the field generated over `K` by the ultraproduct `k°` of
the constants is linearly disjoint from `Ω`. -/
theorem linearDisjoint_internalConstants [IsIntegrallyClosedIn K Ω] :
    (adjoin K (range (algebraMap R.InternalConstants R.Ultraproduct))).LinearDisjoint Ω :=
  (R.linearDisjoint_constants K).of_le_left
    (adjoin_le_iff.2 (range_subset_iff.2 fun _ δ ↦ (R.extend δ).map_algebraMap _))

/-- Let `k` be algebraically closed in `Ω`. A function that modulo almost all `p` is a combination
of a finite set `S` lies in the span of `S`. -/
theorem mem_span_of_red_mem_span [IsIntegrallyClosedIn k Ω] (hS : S.Finite) {a : Ω}
    (ha : ∀ᶠ p in primeUltrafilter, R.red p a ∈ span (R.κ p) (R.red p '' S)) : a ∈ span k S :=
  mem_span_of_algebraMap_mem_span (R.linearDisjoint_internalConstants k)
    (R.hom.classOf_mem_span hS ha)

variable (R) in
/-- **A retraction of the ultraproduct onto `Ω` that does not raise poles.** Some `Ω`-linear form
`ρ` with `ρ 1 = 1` takes the combinations of members of `O` over the ultraproduct of the constants
into `O`, for all valuation rings `O` that contain `k`, at once. -/
theorem exists_retraction : ∃ ρ : Module.Dual Ω R.Ultraproduct, ρ 1 = 1 ∧
    ∀ O : ValuationSubring Ω, O.IsOver k → ∀ x ∈ R.constantSpan O, ρ x ∈ O := by
  -- Each `O` is a space over the field `F` of algebraic constants.
  let F := algebraicClosure k Ω
  obtain ⟨ρ, one, values⟩ := exists_dual_apply_one (R.linearDisjoint_internalConstants F)
  refine ⟨ρ, one, fun O hO x hx ↦ ?_⟩
  have constants : O.IsOver F := hO.of_isIntegral F
  exact (span_eq constants.toSubalgebra.toSubmodule).le (values _ x hx)

end Cartier.Reduction
