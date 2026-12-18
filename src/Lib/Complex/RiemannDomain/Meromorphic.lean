import Lib.CommAlg.Etale.Coordinates
import Lib.CommAlg.Localization.HomOn
import Lib.Complex.RiemannDomain.Ring
import Lib.LinearAlgebra.Determinant.Bounds

/-!
# The field of meromorphic functions on a Riemann domain

This file constructs the field of meromorphic functions on a connected Riemann domain, with their
values and derivations. Here `p : X → E` is a local homeomorphism to a complex normed space,
and a meromorphic function is a quotient `P / Q` of two functions holomorphic on all of `X`. It is
regular at `a` if it can be written with `Q a ≠ 0`, and its value there is then `P a / Q a`.

The functions regular at `a` form a localisation of the ring of holomorphic functions
(`RiemannDomain.regularAt`). The values determine a function (`ext_value`). The field is the basis
of `Lib.Automorphic.Meromorphic.Basic`.
-/

open Filter RiemannDomain Set Topology

noncomputable section

variable {X E : Type} [TopologicalSpace X] [ConnectedSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
  (p : RiemannDomain X E)

/-- The field of meromorphic functions on the connected Riemann domain `p`, defined as the field of
fractions of the ring of functions that are holomorphic on the whole domain. -/
def RiemannDomain.Meromorphic : Type := FractionRing p.holomorphic

namespace RiemannDomain.Meromorphic

instance : Field p.Meromorphic := inferInstanceAs (Field (FractionRing p.holomorphic))

instance : Algebra p.holomorphic p.Meromorphic :=
  inferInstanceAs (Algebra _ (FractionRing p.holomorphic))

instance : IsFractionRing p.holomorphic p.Meromorphic :=
  inferInstanceAs (IsFractionRing _ (FractionRing p.holomorphic))

instance : FaithfulSMul p.holomorphic p.Meromorphic := IsFractionRing.instFaithfulSMul ..

instance : AddMonoidHomClass (p.holomorphic →+* p.Meromorphic) _ _ :=
  RingHomClass.toAddMonoidHomClass

/-- Meromorphic functions as an algebra over `ℂ` and over its subfields. -/
instance (priority := low) {k : Type} [Field k] [Algebra k ℂ] : Algebra k p.Meromorphic :=
  (((algebraMap p.holomorphic _).comp (algebraMap ℂ _)).comp (algebraMap k ℂ)).toAlgebra

instance : IsScalarTower ℂ p.holomorphic p.Meromorphic := .of_algebraMap_eq' rfl

instance {k : Type} [Field k] [Algebra k ℂ] : IsScalarTower k ℂ p.Meromorphic :=
  .of_algebraMap_eq' rfl

instance : CharZero p.Meromorphic :=
  charZero_of_injective_algebraMap (algebraMap ℂ _).injective

/-! ### Values -/

variable (a : X)

instance : (RingHom.ker (p.holomorphic.eval a)).IsPrime := RingHom.ker_isPrime _

/-- The ring of meromorphic functions that are regular at `a`: the quotients `P / Q` of holomorphic
functions with `Q a ≠ 0`. It is the localisation of the ring of holomorphic functions at the ideal
of those that vanish at `a`. -/
def _root_.RiemannDomain.regularAt : Subalgebra ℂ p.Meromorphic :=
  .restrictScalars ℂ <| Localization.subalgebra.ofField _ _
    (RingHom.ker (p.holomorphic.eval a)).primeCompl_le_nonZeroDivisors

instance : Algebra p.holomorphic (p.regularAt a) := Subalgebra.algebra _

instance : IsLocalization.AtPrime (p.regularAt a) (RingHom.ker (p.holomorphic.eval a)) :=
  Localization.subalgebra.isLocalization_ofField ..

variable {p a} {f f' : p.Meromorphic} {P Q : p.holomorphic}

/-- The inclusion of the ring of holomorphic functions in its field of fractions. -/
abbrev _root_.RiemannDomain.toMeromorphic : p.holomorphic →+* p.Meromorphic := algebraMap _ _

/-- A function is regular at `a` if and only if it is a quotient `P / Q` of holomorphic functions
with `Q a ≠ 0`. -/
theorem mem_regularAt : f ∈ p.regularAt a ↔
    ∃ P Q : p.holomorphic, Q.1 a ≠ 0 ∧ f = toMeromorphic P / toMeromorphic Q := by
  simp only [div_eq_mul_inv]
  exact exists₂_congr fun _ _ ↦ exists_prop

theorem div_mem_regularAt (ne : Q.1 a ≠ 0) : toMeromorphic P / toMeromorphic Q ∈ p.regularAt a :=
  mem_regularAt.2 ⟨P, Q, ne, rfl⟩

open Classical in
/-- The value of `f` at `a`. It is `P a / Q a` if `f = P / Q` with `Q a ≠ 0`, and by convention zero
if `f` is not regular at `a`. -/
def value (f : p.Meromorphic) (a : X) : ℂ :=
  if h : f ∈ p.regularAt a then IsLocalization.lift (S := p.regularAt a)
    (fun Q : (RingHom.ker (p.holomorphic.eval a)).primeCompl ↦ Ne.isUnit Q.2) ⟨f, h⟩ else 0

/-- At a point where `f` is not regular, its value is zero by convention. -/
theorem value_of_notMem (hf : f ∉ p.regularAt a) : f.value a = 0 := dite_eq_right hf

/-- A holomorphic function is regular at every point. -/
theorem toMeromorphic_mem_regularAt (P : p.holomorphic) (a : X) : toMeromorphic P ∈ p.regularAt a :=
  (algebraMap _ (p.regularAt a) P).2

/-- A holomorphic function has the same values when regarded as a meromorphic function. -/
@[simp] theorem value_toMeromorphic (P : p.holomorphic) (a : X) :
    (toMeromorphic P).value a = P.1 a :=
  (dite_eq_left (toMeromorphic_mem_regularAt P a)).trans (IsLocalization.lift_eq _ P)

/-- Evaluation at `a` is a homomorphism of `ℂ`-algebras on the ring of functions regular at `a`. -/
theorem isAlgHomOn_value (a : X) : IsAlgHomOn ℂ (value · a) (p.regularAt a) where
  toIsRingHomOn := .of_ringHom _ fun f ↦ dite_eq_left f.2
  algebraMap_mem := algebraMap_mem _
  map_algebraMap c := value_toMeromorphic (algebraMap ℂ _ c) a

@[simp] theorem value_zero : (0 : p.Meromorphic).value a = 0 :=
  (isAlgHomOn_value a).map_zero

@[simp] theorem value_algebraMap (c : ℂ) : (algebraMap ℂ p.Meromorphic c).value a = c :=
  (isAlgHomOn_value a).map_algebraMap c

/-- Evaluation at `a`, as a homomorphism from the ring of functions regular at `a` to `ℂ`. -/
def evalAt (a : X) : p.regularAt a →ₐ[ℂ] ℂ := (isAlgHomOn_value a).toAlgHom subset_rfl

/-- The value of `P / Q` at a point `a` with `Q a ≠ 0` is `P a / Q a`. -/
theorem value_div (ne : Q.1 a ≠ 0) :
    (toMeromorphic P / toMeromorphic Q).value a = P.1 a / Q.1 a := by
  simpa using (isAlgHomOn_value a).map_div (toMeromorphic_mem_regularAt P a)
    (toMeromorphic_mem_regularAt Q a) (by simpa using div_mem_regularAt (P := 1) ne)

/-- The values of a meromorphic function that is regular everywhere form a holomorphic function. -/
theorem value_mem_holomorphic (hf : ∀ a, f ∈ p.regularAt a) : f.value ∈ p.holomorphic := by
  intro a
  -- Near `a` the values are those of a quotient `P / Q` with `Q a ≠ 0`.
  obtain ⟨P, Q, hQ, rfl⟩ := mem_regularAt.1 (hf a)
  have quotient : (toMeromorphic P / toMeromorphic Q).value =ᶠ[𝓝 a] P.1 / Q.1 :=
    ((continuous_holomorphic Q).continuousAt.eventually_ne hQ).mono fun _ ↦ value_div
  exact ((P.2 a).div (Q.2 a) (by simpa)).congr (p.comp_sheet_congr quotient).symm

/-! ### The values determine the function -/

/-- Finitely many meromorphic functions are all regular near some point. -/
theorem exists_eventually_mem_regularAt {ι : Type*} [Finite ι] (f : ι → p.Meromorphic) :
    ∃ a, ∀ᶠ z in 𝓝 a, ∀ i, f i ∈ p.regularAt z := by
  -- They are regular off the zeros of a common denominator `Q`.
  obtain ⟨⟨Q, hQ⟩, integral⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors p.holomorphic) f
  choose P (eq : ∀ i, toMeromorphic (P i) = Q • f i) using integral
  have ne := nonZeroDivisors.ne_zero hQ
  obtain ⟨a, ha⟩ : ∃ a, Q.1 a ≠ 0 := Function.ne_iff.1 (Subtype.coe_ne_coe.2 ne)
  exact ⟨a, ((continuous_holomorphic Q).continuousAt.eventually_ne ha).mono fun z hz i ↦
    mem_regularAt.2 ⟨P i, Q, hz, by simp [eq, Algebra.smul_def, ne]⟩⟩

/-- Two meromorphic functions with the same values are equal. -/
theorem ext_value (eq : ∀ a, f.value a = f'.value a) : f = f' := by
  -- Otherwise the difference has a nonzero value where it and its inverse are regular.
  by_contra ne
  obtain ⟨a, near⟩ := exists_eventually_mem_regularAt ![f, f', (f - f')⁻¹]
  obtain ⟨hf, hf', inverse⟩ := by simpa [Fin.forall_fin_succ] using near.self_of_nhds
  refine (isAlgHomOn_value a).map_ne_zero (sub_mem hf hf') inverse (sub_ne_zero.2 ne) ?_
  rw [(isAlgHomOn_value a).map_sub hf hf', eq, sub_self]

/-! ### Derivatives -/

/-- A derivation of the ring of holomorphic functions extends to the field of meromorphic
functions. -/
theorem exists_derivation (δ : Derivation ℂ p.holomorphic p.holomorphic) :
    ∃ D : Derivation ℂ p.Meromorphic p.Meromorphic,
      ∀ P, D (toMeromorphic P) = toMeromorphic (δ P) :=
  have : Algebra.FormallyEtale p.holomorphic p.Meromorphic :=
    .of_isLocalization (nonZeroDivisors _)
  Algebra.FormallySmooth.exists_derivation_extension p.Meromorphic
    ((Algebra.linearMap _ p.Meromorphic).compDer δ)

end RiemannDomain.Meromorphic

end

