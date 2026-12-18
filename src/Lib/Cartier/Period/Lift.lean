import Lib.Cartier.Period.Bounded
import Lib.Valuation.Derivation.Coordinates
import Lib.Valuation.Derivation.Modulo
import Lib.WittVector.SecondCoeff

/-!
# Lifts of Frobenius modulo `p²`

This file constructs lifts of Frobenius modulo `p²` for a function field `L / k` of characteristic
zero. Here `K` is an intermediate field and `R` a reduction of `L` modulo almost all primes; all
values lie in the ultraproduct of the reduced fields. A lift `a ↦ a^p + p δa` is given by a
`p`-derivation `δ` (`PDerivation`): it satisfies `δ(ab) = a^p δb + b^p δa` and is additive up to the
carry `(a^p + b^p - (a + b)^p) / p`. An additive map with this product rule is a derivation along
Frobenius.

A `p`-derivation exists (`nonempty_pDerivation`): the second coordinate is one on the Witt vectors
of length two, and `L` maps to these, as it is formally smooth over `ℤ`. Two of them differ by a
derivation along Frobenius, so a `p`-derivation is given by its values on a transcendence basis over
`ℚ`, which are arbitrary. Hence a lift (`Reduction.FrobeniusLift`) on a subfield `E` of `K` extends
to a lift on `K` that kills given coordinates of `K / E` (`FrobeniusLift.onChart`). The lifts are
used for the cocycle of `Lib.Cartier.Period.Cocycle` and for the canonical class inequality on
curves.

Reference: Deligne–Illusie, Relèvements modulo p² et décomposition du complexe de de Rham, 1987;
Joyal, δ-anneaux et vecteurs de Witt, 1985; Buium, Differential characters of abelian varieties over
p-adic fields, 1995.
-/

open Filter FunctionField Set Ultrafilter.Ultraproduct

namespace Cartier

/-! ### `p`-derivations -/

variable {A L : Type} [CommRing A] [Field L] {Λ : Nat.Primes → Type} [∀ p, Field (Λ p)]

/-- The carry `(x^p + y^p - (x + y)^p) / p` in the ultraproduct, formed prime by prime. It is the
correction term in the second coordinate of a sum of Witt vectors. -/
noncomputable def carry :
    primeUltrafilter.Product Λ → primeUltrafilter.Product Λ → primeUltrafilter.Product Λ :=
  Quotient.map₂ (fun x y p ↦ WittVector.carry p (x p) (y p))
    fun _ _ hx _ _ hy ↦ (hx.and hy).mono (by simp +contextual)

theorem carry_classOf (x y : ∀ p, Λ p) :
    carry (primeUltrafilter.classOf x) (primeUltrafilter.classOf y) =
      primeUltrafilter.classOf fun p : Nat.Primes ↦ WittVector.carry p (x p) (y p) := rfl

variable [∀ p : Nat.Primes, CharP (Λ p) p]

/-- A `p`-derivation `δ` along a homomorphism `φ` to the ultraproduct of the `Λ p`. It records a
lift `a ↦ a^p + p δa` of Frobenius modulo `p²`, for almost all `p` at once. -/
structure PDerivation (φ : A →+* primeUltrafilter.Product Λ) where
  /-- The underlying map. -/
  toFun : A → primeUltrafilter.Product Λ
  /-- It is additive up to the carry. -/
  apply_add (a b : A) : toFun (a + b) = toFun a + toFun b + carry (φ a) (φ b)
  /-- It satisfies the product rule along Frobenius. -/
  apply_mul (a b : A) : toFun (a * b) = frob φ a * toFun b + frob φ b * toFun a

namespace PDerivation

/-- A `p`-derivation pulls back along a ring homomorphism. -/
def comp {φ : A →+* primeUltrafilter.Product Λ} (δ : PDerivation φ) (f : L →+* A) {ψ}
    (eq : ψ = φ.comp f) : PDerivation ψ where
  toFun a := δ.toFun (f a)
  apply_add a b := by simpa [eq] using δ.apply_add (f a) (f b)
  apply_mul a b := by simpa [eq] using! δ.apply_mul (f a) (f b)

variable [Algebra A L] {φ : L →+* primeUltrafilter.Product Λ} (δ : PDerivation φ)

instance : CoeFun (PDerivation φ) fun _ ↦ L → primeUltrafilter.Product Λ := ⟨toFun⟩

/-- The logarithmic derivative `δa / a^p`, the analogue of `Da / a` for a derivation `D`. -/
noncomputable def log (a : L) : primeUltrafilter.Product Λ := δ a / frob φ a

/-- The `p`-derivation `a ↦ δ a + x (D a)^p`: it differs from `δ` by a multiple of the Frobenius
pullback of the vector field `D`. -/
@[simps] noncomputable def move (D : Derivation A L L) (x : primeUltrafilter.Product Λ) :
    PDerivation φ where
  toFun a := δ a + x * frob φ (D a)
  apply_add a b := by
    simp only [δ.apply_add, map_add]
    ring
  apply_mul a b := by
    simp only [δ.apply_mul, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    ring

/-- A `p`-derivation vanishes at `0`. -/
@[simp] theorem apply_zero : δ 0 = 0 := by simpa using δ.apply_mul 0 0

/-- The quotient rule for a `p`-derivation. -/
theorem apply_div (a b : L) : δ (a / b) = frob φ b⁻¹ * (δ a - frob φ (a / b) * δ b) := by
  obtain rfl | ne := eq_or_ne b 0
  · simp
  have product : δ a = frob φ (a / b) * δ b + frob φ b * δ (a / b) := by
    rw [← δ.apply_mul, div_mul_cancel₀ a ne]
  simp [product, ne]

/-- The value of a `p`-derivation is `a^p` times the logarithmic derivative. -/
theorem mul_log (a : L) : frob φ a * δ.log a = δ a := by
  obtain rfl | ne := eq_or_ne a 0
  · simp
  exact mul_div_cancel₀ _ (by simpa)

/-- The difference of two `p`-derivations is a derivation along Frobenius: the carries cancel. -/
theorem isDerivationMod_sub (β : PDerivation φ) :
    IsDerivationMod univ (frob φ) ⊥ fun a ↦ β a - δ a where
  mul_mem := by simp
  sub_mem a _ b _ := by
    simp [apply_add]
    ring
  leibniz a b := by
    simp only [apply_mul]
    ring

/-- **Two `p`-derivations differ by Frobenius pullbacks of vector fields.** Let `t` be coordinates
of `L / ℚ`. Then `βa = δa + ∑ (∂a/∂tᵢ)^p (βtᵢ - δtᵢ)`. -/
theorem apply_eq_add_sum [CharZero L] {σ : Type} [Fintype σ] {t : σ → L}
    (ht : IsTranscendenceBasis ℚ t) (β : PDerivation φ) (a : L) :
    β a = δ a + ∑ i, frob φ (partials ℚ t i a) * (β (t i) - δ (t i)) := by
  have derivation := δ.isDerivationMod_sub β
  exact eq_add_of_sub_eq' (ht.apply_eq_sum_map_smul (frob φ)
    (fun a b ↦ sub_eq_zero.1 (derivation.sub_mem a trivial b trivial)) derivation.leibniz
    (derivation.apply_rat_mem _ fun _ ↦ trivial) a)

end PDerivation

/-! ### Existence -/

section Existence

variable [CharZero L] (φ : L →+* primeUltrafilter.Product Λ)

open WittVector in
/-- **Existence of `p`-derivations.** Each homomorphism from a field of characteristic zero to an
ultraproduct of fields of characteristic `p` has a `p`-derivation along it. -/
theorem nonempty_pDerivation : Nonempty (PDerivation φ) := by
  -- Let `W p` be the ring of Witt vectors of length two, and `π p` its first coordinate.
  let W (p : Nat.Primes) := TruncatedWittVector p 2 (Λ p)
  have onto (p : Nat.Primes) := truncate_surjective p 2 (Λ p)
  have add (p) : ∀ x y : W p, (x + y).coeff 0 = x.coeff 0 + y.coeff 0 ∧
      (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + WittVector.carry p (x.coeff 0) (y.coeff 0) :=
    (onto p).forall₂.2 (by simp [← map_add, add_coeff_zero, add_coeff_one_eq_add_carry])
  have mul (p) : ∀ x y : W p, (x * y).coeff 0 = x.coeff 0 * y.coeff 0 ∧
      (x * y).coeff 1 = x.coeff 0 ^ (p : ℕ) * y.coeff 1 + y.coeff 0 ^ (p : ℕ) * x.coeff 1 :=
    (onto p).forall₂.2 (by simp [← map_mul, mul_coeff_zero, mul_coeff_one])
  let π (p) : W p →+* Λ p :=
    .mk' ⟨⟨(·.coeff 0), (coeff_truncate 1 0).trans (one_coeff_zero ..)⟩, fun x y ↦ (mul p x y).1⟩
      fun x y ↦ (add p x y).1
  -- The induced map `τ` of ultraproducts is onto, and its kernel has square zero.
  let τ := Ultrafilter.Ultraproduct.map primeUltrafilter π
  have surjective : Function.Surjective τ := (classOf_surjective _).forall.2
    fun y ↦ ⟨primeUltrafilter.classOf fun p ↦ truncate 2 (teichmuller p (y p)), rfl⟩
  have square : RingHom.ker τ ^ 2 = ⊥ := by
    simp only [sq, eq_bot_iff, Ideal.mul_le, (classOf_surjective _).forall]
    refine fun v hv w hw ↦ classOf_eq_zero_iff.2 ?_
    filter_upwards [classOf_eq_zero_iff.1 hv, classOf_eq_zero_iff.1 hw] with p
      (hv : (v p).coeff 0 = 0) (hw : (w p).coeff 0 = 0)
    exact TruncatedWittVector.ext (by simp [mul, hv, hw, p.2.ne_zero])
  -- The second coordinate is a `p`-derivation along `τ`.
  let second : PDerivation τ :=
    { toFun := Quotient.map (fun x p ↦ (x p).coeff 1) fun _ _ eq ↦ eq.mono fun _ ↦ congrArg _
      apply_add := (classOf_surjective _).forall₂.2 fun _ _ ↦
        classOf_eq_iff.2 (.of_forall fun p ↦ (add p ..).2)
      apply_mul := (classOf_surjective _).forall₂.2 fun _ _ ↦
        classOf_eq_iff.2 (.of_forall fun p ↦ (mul p ..).2) }
  -- By formal smoothness `φ` factors through `τ`. Pull the second coordinate back.
  have : Algebra.FormallySmooth ℤ L := .of_charZero ℤ L
  obtain ⟨f, rfl⟩ : ∃ f, τ.comp f = φ :=
    ⟨_, congrArg AlgHom.toRingHom (Algebra.FormallySmooth.comp_liftOfSurjective
      φ.toIntAlgHom τ.toIntAlgHom surjective ⟨2, square⟩)⟩
  exact ⟨second.comp f rfl⟩

/-- A `p`-derivation can take any given values on algebraically independent elements. -/
theorem exists_pDerivation_apply_eq {ι : Type} {s : ι → L} (hs : AlgebraicIndependent ℚ s)
    (g : ι → primeUltrafilter.Product Λ) :
    ∃ δ : PDerivation φ, ∀ i, δ (s i) = g i := by
  -- Subtract a derivation `Δ` of the ultraproduct with the right values on the `p`-th powers of
  -- `s`.
  obtain ⟨δ, add, mul⟩ := nonempty_pDerivation φ
  obtain ⟨Δ, values : ∀ i, Δ (frob φ (s i)) = δ (s i) - g i⟩ :=
    Derivation.exists_apply_eq_of_algebraicIndependent
      (hs.map' (f := (frob φ).toRatAlgHom) (frob φ).injective) _
  refine ⟨⟨fun a ↦ δ a - Δ (frob φ a), fun a b ↦ ?_, fun a b ↦ ?_⟩, by simp [values]⟩ <;>
    simp only [add, mul, map_add, map_mul, Derivation.leibniz, smul_eq_mul] <;> ring

end Existence

/-! ### Lifts of Frobenius for a reduction -/

namespace Reduction

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k L] [Algebra K L]
  [IsScalarTower k K L] (R : Reduction k L)

/-- The derivative of the carry of `a` and `b` is
`a^(p-1) Da + b^(p-1) Db - (a + b)^(p-1) D(a + b)`. -/
theorem extend_carry (D : Derivation K L L) (a b : L) :
    R.extend D (carry (algebraMap L _ a) (algebraMap L _ b)) =
      D a • R.pow (· - 1) a + D b • R.pow (· - 1) b - D (a + b) • R.pow (· - 1) (a + b) := by
  -- Modulo `p` this is `WittVector.derivation_carry` for the reduction of `D`.
  refine (R.extend_classOf D _).trans ?_
  simp only [pow_apply, smul_classOf, Algebra.algebraMap_self_apply]
  rw [← map_add, ← map_sub, classOf_eq_iff]
  filter_upwards
    [R.reduce_red D a, R.reduce_red D b, R.reduce_red D (a + b), R.hom.map_add a b]
    with p ha hb hab add
  simp only [WittVector.derivation_carry, ← add, ha, hb, hab, Pi.add_apply, Pi.sub_apply, mul_comm]

variable {R} {U : Set L}
omit [IsScalarTower k K L] [Algebra k K]

/-- The carry of two members of `U` lies in the internal ring of `U`, which consists of the classes
of the polynomials of degree `O(p)` in the reductions of finitely many members of `U`. -/
theorem carry_mem_internalRing {a b : L} (ha : a ∈ U) (hb : b ∈ U) :
    carry (algebraMap L _ a) (algebraMap L _ b) ∈ R.internalRing U := by
  -- The carry is a polynomial of degree `p` in `a` and `b`.
  have degree (p : Nat.Primes) : WittVector.carry p (R.red p a) (R.red p b) ∈
      affineForms (R.κ p) (R.red p '' {a, b}) ^ (1 * p : ℕ) := by
    simp only [WittVector.carry, ← nsmul_eq_mul, smul_mul_assoc]
    refine neg_mem (sum_mem fun i hi ↦ nsmul_mem ?_ _)
    exact mul_mem_affineForms_pow (pow_mem_affineForms_pow (by simp) _)
      (pow_mem_affineForms_pow (by simp) _) (by grind)
  exact ⟨_, rfl, {a, b}, pair_subset ha hb, toFinite _, 1, .of_forall degree⟩

/-- On a subset `O` of `K`, a lift is a derivation along Frobenius modulo any ring `A` that
contains the internal ring of a set `S ⊇ O`, since the carries that spoil its additivity lie in
`A`. -/
theorem _root_.Cartier.PDerivation.isDerivationMod {O : Set K}
    (δ : PDerivation (algebraMap K R.Ultraproduct)) {S : Set L}
    (inside : ∀ a ∈ O, algebraMap K L a ∈ S) {A : Subring R.Ultraproduct}
    (le : ↑(R.internalRing S) ⊆ (A : Set R.Ultraproduct)) :
    IsDerivationMod O R.frob A.toAddSubgroup δ where
  mul_mem r hr _ := A.mul_mem (le (frob_mem_internalRing (inside r hr)))
  sub_mem a ha b hb := by
    simpa [δ.apply_add] using! le (carry_mem_internalRing (inside a ha) (inside b hb))
  leibniz := δ.apply_mul

variable (K R) in
/-- A lift `a ↦ a^p + p δa` of Frobenius modulo `p²` on a subfield `K` of `L`: a `p`-derivation `δ`
of `K`, with values in the ultraproduct of the reductions of `L`. -/
structure FrobeniusLift extends PDerivation (algebraMap K R.Ultraproduct) where
  /-- Each value is the class of polynomials of degree `O(p)` in the reductions of finitely many
  members of `K`. -/
  apply_mem (a : K) : toFun a ∈ R.internalRingOf K

instance : CoeFun (R.FrobeniusLift K) fun _ ↦ K → R.Ultraproduct := ⟨(·.toFun)⟩

/-- For a lift on `K` and `a ∈ K`, the quotient `δa / a^p` has bounded poles above `K`. -/
theorem FrobeniusLift.log_mem (δ : R.FrobeniusLift K) (a : K) :
    δ.log a ∈ R.boundedPoleRing (range (algebraMap K L)) := by
  simpa [PDerivation.log, div_eq_mul_inv] using mem_boundedPoleRing_of_mem_internalRing
    (mul_mem (δ.apply_mem a) (frob_mem_internalRing (mem_range_self a⁻¹)))

namespace FrobeniusLift

variable {ι : Type}

variable (R) in
/-- A lift on `K` can take any values in the internal ring of `K` on a transcendence basis of
`K / ℚ`. -/
theorem exists_apply_eq [CharZero K] {t : ι → K} (ht : IsTranscendenceBasis ℚ t)
    (g : ι → R.internalRingOf K) :
    ∃ δ : R.FrobeniusLift K, ∀ i, δ (t i) = g i := by
  -- A `p`-derivation with these values is a derivation modulo the internal ring `A` of `K`.
  let A := (R.internalRingOf K).toSubring
  obtain ⟨δ, values⟩ := exists_pDerivation_apply_eq (algebraMap K R.Ultraproduct) ht.1 (g ·)
  have derivation : IsDerivationMod univ R.frob A.toAddSubgroup δ :=
    δ.isDerivationMod (fun a _ ↦ mem_range_self a) subset_rfl
  exact ⟨⟨δ, derivation.apply_mem_of_isTranscendenceBasis ht (.id K) (fun _ ↦ trivial)
    fun i ↦ mem_of_eq_of_mem (values i) (g i).2⟩, values⟩

variable {E : Type} [Field E] [CharZero E] [Algebra E K] [Algebra E L] [IsScalarTower E K L]
  (β : R.FrobeniusLift E) {y : ι → K} (hy : IsTranscendenceBasis E y)
include hy

/-- A lift on `E` extends to a lift on `K` that kills a transcendence basis of `K / E`. -/
theorem exists_extension : ∃ δ : R.FrobeniusLift K,
    (∀ a, δ (algebraMap E K a) = β a) ∧ ∀ j, δ (y j) = 0 := by
  -- Prescribe the values on `y` and on a transcendence basis `u` of `E / ℚ`. The restriction to `E`
  -- differs from `β` by a derivation that vanishes on `u`, hence everywhere.
  have := Algebra.charZero_of_charZero E K
  obtain ⟨u, hu⟩ := exists_isTranscendenceBasis ℚ E
  have le : R.internalRingOf E ≤ R.internalRingOf K :=
    internalRing_mono <| range_subset_iff.2 fun a ↦
      Algebra.subset_adjoin ⟨_, (IsScalarTower.algebraMap_apply E K L a).symm⟩
  obtain ⟨δ, values⟩ := exists_apply_eq R (hu.sumElim_algebraMap hy)
    (Sum.elim (fun i ↦ ⟨β i, le (β.apply_mem i)⟩) 0)
  let δ_E := δ.comp (algebraMap E K) (IsScalarTower.algebraMap_eq E K _)
  have on_u (i : u) : δ_E i = β i := values (.inl i)
  refine ⟨δ, fun a ↦ sub_eq_zero.1 ?_, fun j ↦ values (.inr j)⟩
  exact (β.isDerivationMod_sub δ_E).apply_mem_of_isTranscendenceBasis hu (.id E) (fun _ ↦ trivial)
    (by simp [on_u]) a

/-- The local lift in coordinates `y` of `K / E`: the lift on `K` that agrees with a given lift on
`E` and vanishes on `y`. -/
noncomputable def onChart : R.FrobeniusLift K :=
  (β.exists_extension hy).choose

@[simp] theorem onChart_algebraMap (a : E) : β.onChart hy (algebraMap E K a) = β a :=
  (β.exists_extension hy).choose_spec.1 a

@[simp] theorem onChart_coord (j : ι) : β.onChart hy (y j) = 0 :=
  (β.exists_extension hy).choose_spec.2 j

@[simp] theorem log_onChart (a : E) : (β.onChart hy).log (algebraMap E K a) = β.log a := by
  simp [PDerivation.log, frob_algebraMap]

end FrobeniusLift

end Reduction

end Cartier
