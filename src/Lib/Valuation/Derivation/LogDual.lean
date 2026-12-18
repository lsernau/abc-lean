import Lib.Valuation.LocalAt
import Lib.Derivation.Jacobian

/-!
# Logarithmic vector fields of a transcendence basis

This file finds coordinates whose logarithmic vector fields have no poles at a given valuation. Let
`K / k` be a function field in characteristic zero, and `O` a valuation ring of `K`. A
transcendence basis `z` has the logarithmic vector fields `zᵢ ∂/∂zᵢ` (`logPartials`), which are
dual to the forms `dlog zᵢ`. The chain rule is stated in terms of them, for derivations and for the
logarithmic Jacobians `det (Dⱼ uᵢ / uᵢ)`.

A finite set `T` that includes a transcendence basis includes one, `u`, with `(uᵢ ∂t/∂uᵢ) / t ∈ O`
for all `t ∈ T` (`IsTranscendenceBasis.exists_forall_logPartials_div_mem`): among the forms `dlog t`
choose a basis in which all the others have coefficients in `O`. This is used in
`Lib.Pluricanonical.Moduli.Integrality`, `New.GeneralType.BigPairs.SmallTensors` and
`New.Vojta.Inequality.Scheme.FrameLemma`. The first section passes from a subalgebra `A` to its
localisation `localAt A O` at the centre of `O`, for derivations and for generators of the
differentials.
-/

namespace FunctionField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The logarithmic derivative `D a / a` has value at most `γ` if and only if `|D a| ≤ γ |a|`; this
includes `a = 0`. -/
theorem _root_.Valuation.logDeriv_le_iff {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {D : Derivation k K K} {a : K} {γ : Γ} :
    v (D a / a) ≤ γ ↔ v (D a) ≤ γ * v a := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  · rw [map_div₀, div_le_iff₀ (v.pos_iff.2 ha)]

/-- The logarithmic derivative `D a / a` lies in `O` if and only if `|D a| ≤ |a|`. -/
theorem _root_.ValuationSubring.logDeriv_mem_iff {O : ValuationSubring K}
    {D : Derivation k K K} {a : K} :
    D a / a ∈ O ↔ O.valuation (D a) ≤ O.valuation a := by
  rw [← O.valuation_le_one_iff, Valuation.logDeriv_le_iff, one_mul]

/-- The logarithmic derivative of `a` times `a` is the derivative of `a`, also for `a = 0`. -/
theorem _root_.Derivation.div_self_mul_self (δ : Derivation k K K) (a : K) : δ a / a * a = δ a :=
  div_mul_cancel_of_imp fun zero => by simp [zero]

/-! ### Derivations and local rings -/

section LocalAt

variable {R : Type*} [CommRing R] [Algebra R K] {A B : Subalgebra R K} {O : ValuationSubring K}

/-- Let `O` be the localisation of `A` at its centre. A derivation that maps `A` into `O` maps `O`
into itself. -/
theorem derivation_mem_of_localAt_eq (eq : (localAt A O : Set K) = O) {D : Derivation k K K}
    (hD : ∀ a ∈ A, D a ∈ O) {a : K} (ha : a ∈ O) : D a ∈ O :=
  have : Algebra.FormallyUnramified A (localAt A O) := .of_isLocalization (valueOneSubmonoid A O)
  D.map_mem_of_formallyUnramified A (localAt A O).val.toRingHom
    (fun b _ ↦ O.mul_mem _ _ (eq.le b.2)) (fun a ↦ hD a a.2) ⟨a, eq.ge ha⟩

/-- **Vector fields without poles at a point have none on an affine neighbourhood.** Let `L` be the
localisation of `k[S]` at the centre of `O`, with `S` finite, and let finitely many derivations
preserve `L`. Each finite part `F` of `L` lies in a subring `k[y]`, with `y` finite, that the
derivations preserve. -/
theorem exists_subset_adjoin_and_mapsTo {S : Finset K} {L : Subalgebra k K}
    (eq : localAt (Algebra.adjoin k S) O = L) {κ : Type*} [Finite κ] {D : κ → Derivation k K K}
    (preserves : ∀ i, Set.MapsTo (D i) L L) {F : Set K} (hF : F.Finite) (subset : F ⊆ L) :
    ∃ y : Finset K, (y : Set K) ⊆ L ∧ F ⊆ Algebra.adjoin k (y : Set K) ∧
      ∀ i, Set.MapsTo (D i) (Algebra.adjoin k (y : Set K)) (Algebra.adjoin k (y : Set K)) := by
  -- Adjoin to `S` the inverse of a common denominator `u` of `F` and the derivatives of `S`.
  classical
  subst eq
  obtain ⟨u, hu, unit, clears⟩ :=
    exists_forall_mul_mem (hF.union (Set.image2 (D ·) .univ S).toFinite) <| Set.union_subset subset
      (Set.image2_subset_iff.2 fun i _ _ hs ↦ preserves i (subset_localAt_adjoin hs))
  use insert u⁻¹ S
  rw [Finset.coe_insert]
  set B := Algebra.adjoin k (insert u⁻¹ S : Set K)
  have inverse : u⁻¹ ∈ B := Algebra.subset_adjoin (by simp)
  have le : Algebra.adjoin k S ≤ B := Algebra.adjoin_mono (by simp)
  have fraction {t} (ht : u * t ∈ Algebra.adjoin k S) : t ∈ B := by
    simpa [O.ne_zero_of_valuation_eq_one unit] using mul_mem inverse (le ht)
  have generator (i) (s) (hs : s ∈ S) : D i s ∈ B :=
    fraction (clears _ (.inr (Set.mem_image2_of_mem trivial hs)))
  refine ⟨Set.insert_subset (inv_mem_localAt hu unit) subset_localAt_adjoin,
    fun t ht ↦ fraction (clears t (.inl ht)), fun i t ↦ (D i).apply_mem_of_mem_adjoin
      Algebra.subset_adjoin (Set.forall_mem_insert.2 ⟨?_, generator i⟩)⟩
  -- The derivative of `1 / u` is a multiple of that of `u`.
  rw [(D i).leibniz_inv]
  exact mul_mem (neg_mem (pow_mem inverse 2))
    ((D i).apply_mem_of_mem_adjoin (Algebra.adjoin_le_iff.1 le) (generator i) hu)

open KaehlerDifferential

variable {κ : Type*}

/-- If the `d uᵢ` generate the differentials of `A`, they generate those of its localisation at the
centre of `O`. -/
theorem span_range_D_localAt {u : κ → A}
    (span : Submodule.span A (.range fun i ↦ D R A (u i)) = ⊤) :
    Submodule.span (localAt A O) (.range fun i ↦ D R _ (algebraMap A (localAt A O) (u i))) = ⊤ := by
  -- The differentials of a localisation are the localisation of the differentials.
  simpa [← Set.range_comp, Function.comp_def] using span_eq_top_of_isLocalizedModule
    (localAt A O) (valueOneSubmonoid A O) (map R R A (localAt A O)) span

/-- If `B` is the localisation of `R[y]` at the centre of `O`, then the `d yᵢ` generate `Ω[B⁄R]`. -/
theorem span_range_eq_top_of_eq_localAt {y : κ → B}
    (eq : B = localAt (Algebra.adjoin R (.range (B.val ∘ y))) O) :
    Submodule.span B (.range fun i ↦ D R B (y i)) = ⊤ := by
  -- They generate the differentials of `A = R[y]`, and `B` is its localisation.
  generalize hA : Algebra.adjoin R (.range (B.val ∘ y)) = A at eq
  subst eq
  let u (i) : A := ⟨y i, hA.le (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
  have span : Submodule.span A (.range fun i ↦ D R A (u i)) = ⊤ := by
    refine eq_top_of_eq_adjoin hA.symm ?_
    rintro ⟨_, _⟩ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, rfl⟩
  exact span_range_D_localAt (u := u) span

end LocalAt

/-! ### Logarithmic vector fields -/

variable {ι : Type*} {z : ι → K}

variable (k) in
/-- The logarithmic vector field `zᵢ ∂/∂zᵢ` of a transcendence basis `z` of `K / k`: the derivation
that fixes `z i` and vanishes on the other coordinates. These fields are dual to the forms
`dlog zᵢ`. The value is arbitrary if `partials` is, as may happen in positive characteristic. -/
noncomputable def logPartials (z : ι → K) (i : ι) : Derivation k K K :=
  z i • partials k z i

variable [CharZero k]

/-- In characteristic zero, the field `zᵢ ∂/∂zᵢ` fixes `z i` and vanishes on the other
coordinates. -/
theorem _root_.AlgebraicIndependent.logPartials_apply [DecidableEq ι]
    (hz : AlgebraicIndependent k z) (i j : ι) :
    logPartials k z i (z j) = if i = j then z j else 0 := by
  simp +contextual [logPartials, hz.partials_apply]

section

variable (hz : IsTranscendenceBasis k z)
include hz

/-- In characteristic zero, the fields `zᵢ ∂/∂zᵢ` of a finite transcendence basis `z` on an
extension `j : K → L` extend those on `K`. -/
theorem _root_.IsTranscendenceBasis.logPartials_algHom [Fintype ι] {L : Type*} [Field L]
    [Algebra k L] (j : K →ₐ[k] L) (i : ι) (a : K) :
    logPartials k (j ∘ z) i (j a) = j (logPartials k z i a) := by
  simp [logPartials, hz.partials_algHom (hz.1.map' j.injective)]

/-- In characteristic zero, the logarithmic derivatives of the coordinates along the fields
`zᵢ ∂/∂zᵢ` are `0` or `1`, so they lie in every subring. -/
theorem _root_.IsTranscendenceBasis.logPartials_div_self_mem {S : Type*} [SetLike S K]
    [SubringClass S K] (O : S) (i j : ι) : logPartials k z i (z j) / z j ∈ O := by
  classical
  simp [hz.1.logPartials_apply, hz.1.ne_zero, ite_div, ite_mem]

variable [Fintype ι]

/-- **Chain rule** for Jacobian matrices, for a finite transcendence basis `z` in characteristic
zero: `Dⱼ yᵢ = ∑ₗ (zₗ ∂yᵢ/∂zₗ) (Dⱼ zₗ / zₗ)`. -/
theorem _root_.IsTranscendenceBasis.jacobianMatrix_eq_mul {σ κ : Type*}
    (D : κ → Derivation k K K) (y : σ → K) : Derivation.jacobian D y =
      Derivation.jacobian (logPartials k z) y * Matrix.of fun l j ↦ D j (z l) / z l := by
  ext i j
  simpa [Matrix.mul_apply, logPartials, mul_comm, mul_div_cancel₀, ← mul_assoc, hz.1.ne_zero] using
    hz.apply_eq_sum_smul (D j) (y i)

variable [DecidableEq ι]

/-- **Chain rule**, for a finite transcendence basis `z` in characteristic zero. The Jacobian of `y`
with respect to `D` is the product of that of `y` with respect to the fields `zᵢ ∂/∂zᵢ` and the
logarithmic Jacobian of `z` with respect to `D`. -/
theorem _root_.IsTranscendenceBasis.jacobian_eq_mul_logJacobian (D : ι → Derivation k K K)
    (y : ι → K) : jacobian D y = jacobian (logPartials k z) y * logJacobian D z :=
  (congrArg Matrix.det (hz.jacobianMatrix_eq_mul D y)).trans (Matrix.det_mul ..)

/-- Let `z` and `u` be finite transcendence bases in characteristic zero. The quotient of the form
`f (dz) ^ m` by `(dlog u) ^ m` is its value on the fields `uᵢ ∂/∂uᵢ`. -/
theorem _root_.IsTranscendenceBasis.div_logJacobian_pow {u : ι → K}
    (hu : IsTranscendenceBasis k u) (f : K) (m : ℕ) :
    f / logJacobian (partials k z) u ^ m = f * jacobian (logPartials k u) z ^ m := by
  have inverse : jacobian (logPartials k u) z * logJacobian (partials k z) u = 1 :=
    (hu.jacobian_eq_mul_logJacobian _ z).symm.trans hz.jacobian_self
  rw [eq_inv_of_mul_eq_one_left inverse, inv_pow, div_eq_mul_inv]

/-- Let `z` and `u` be finite transcendence bases in characteristic zero. At a valuation ring `O`,
the form `(dlog u) ^ m` bounds the form `f (dz) ^ m` if and only if the value of the latter on the
fields `uᵢ ∂/∂uᵢ` lies in `O`. -/
theorem _root_.IsTranscendenceBasis.valuation_le_logJacobian_pow_iff {u : ι → K}
    (hu : IsTranscendenceBasis k u) (O : ValuationSubring K) {f : K} {m : ℕ} :
    O.valuation f ≤ O.valuation (logJacobian (partials k z) u ^ m) ↔
      f * jacobian (logPartials k u) z ^ m ∈ O := by
  have ne := hz.logJacobian_ne_zero_of_isTranscendenceBasis hu
  rw [O.valuation_le_iff_div_mem (pow_ne_zero m ne), hz.div_logJacobian_pow hu]

end

variable [Fintype ι]

section

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {τ : σ → K}

open Matrix in
/-- **Cauchy–Binet formula** for the Jacobian `det (Dⱼ τᵢ)`, along the fields `δ l = z l ∂/∂z l` of
a finite transcendence basis `z` in characteristic zero, before the terms are collected into minors.
It is the sum, over all maps `l` from the indices of `τ` to those of `z`,
of `∏ Dᵢ (z (l i)) / z (l i)` times the Jacobian of `τ` with respect to the fields `δ (l i)`. -/
theorem _root_.IsTranscendenceBasis.jacobian_eq_sum_logPartials (hz : IsTranscendenceBasis k z)
    (D : σ → Derivation k K K) (τ : σ → K) : jacobian D τ =
      ∑ l : σ → ι, (∏ i, D i (z (l i)) / z (l i)) * jacobian (logPartials k z ∘ l) τ :=
  (congrArg det (hz.jacobianMatrix_eq_mul D τ)).trans (det_mul_eq_sum ..)

/-- In characteristic zero, finitely many algebraically independent functions `τ` have a nonzero
Jacobian with respect to some of the vector fields `zᵢ ∂/∂zᵢ` of a finite transcendence basis
`z`. -/
theorem _root_.IsTranscendenceBasis.exists_jacobian_ne_zero (hz : IsTranscendenceBasis k z)
    (hτ : AlgebraicIndependent k τ) : ∃ j : σ → ι, jacobian (logPartials k z ∘ j) τ ≠ 0 := by
  -- Otherwise the value `1` of `dτ` on the fields `∂/∂τᵢ` would be a combination of zeros.
  by_contra! zero
  simpa [zero, jacobian_eq_one hτ.partials_apply] using
    hz.jacobian_eq_sum_logPartials (partials k τ) τ

end

/-- **Logarithmic coordinates**, in characteristic zero. Let `T` be a finite set such that every
derivation that vanishes on `T` vanishes on the finite transcendence basis `z`. Then `T` includes a
transcendence basis `u` whose fields `δ i = uᵢ ∂/∂uᵢ` satisfy `δ i t / t ∈ O` for all `t ∈ T`. -/
theorem _root_.IsTranscendenceBasis.exists_forall_logPartials_div_mem
    (basis : IsTranscendenceBasis k z) {T : Set K} (finite : T.Finite)
    (hz : ∀ E : Derivation k K K, (∀ t ∈ T, E t = 0) → ∀ i, E (z i) = 0) (O : ValuationSubring K) :
    ∃ u : ι → K, (∀ i, u i ∈ T) ∧ IsTranscendenceBasis k u ∧
      ∀ i, ∀ t ∈ T, logPartials k u i t / t ∈ O := by
  -- Take the best coordinates for the forms `dt / t`.
  classical
  have := finite.to_subtype
  have detect (E : Derivation k K K) (kills : ∀ t : T, E t / t = 0) : E = 0 :=
    derivation_ext basis <| hz E fun t ht ↦ by
      rw [← E.div_self_mul_self, kills ⟨t, ht⟩, zero_mul]
  obtain ⟨u, hu, mem⟩ := basis.exists_comp_forall_apply_div_mem O _ _ detect
  exact ⟨_, fun i ↦ (u i).2, hu, fun i t ht ↦ mem i ⟨t, ht⟩⟩

end FunctionField
