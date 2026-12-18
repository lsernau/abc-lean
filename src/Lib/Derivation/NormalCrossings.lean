import Definitions.Variety.SmoothProper
import Lib.Derivation.Taylor
import Lib.Derivation.Generators
import Lib.Valuation.Extension.Basic

/-!
# Derivatives and logarithmic vector fields of a normal crossings divisor

This file collects the local algebra of the equation `h` of a normal crossings divisor `D`. Let `B`
be a commutative ring with `n` derivations `δ l`, and let `h = z₁ ⋯ zᵣ` up to a unit, where the
*branches* `zᵢ` are independent: their Jacobian matrix `(δ l (z i))` is onto, so the partial
derivatives `∂ / ∂ zᵢ` exist as combinations of the `δ l`. Take a local algebra over a field of
characteristic zero, with coordinates whose differentials span and have dual derivations. There a
function with normal crossings (`HasNormalCrossings`) has this form after a faithfully flat
extension, in the proof a completion (`HasNormalCrossings.exists_branches`), and divisibility in a
valuation ring can be tested after such an extension (`exists_valuationRing_dvd_of_map_dvd`).

There are two main results. The derivatives of `h` of order at most `k` generate the same ideal as
the products that omit at most `k` branches (`jets_subset_span` and `prod_compl_mem_span_jets` are
the two inclusions). And if `n` vector fields `θ` are logarithmic, that is `zᵢ ∣ θ zᵢ` for all `i`,
then `h` divides the determinant of their coefficients (`dvd_det_of_logarithmic`). This is the
inclusion `Ωⁿ(D) ⊆ Ωⁿ(log D)` in terms of vector fields, and the divisibility behind Saito's
freeness criterion, which itself is not proved here. Used in
`New.Vojta.Inequality.Scheme.FrameLemma`.

Reference: Saito, Theory of logarithmic differential forms and logarithmic vector fields, 1980,
(1.8) ii; Kollár, Resolution of singularities - Seattle lecture, Def. 73.
-/

open Finset IsLocalRing

/-- A faithfully flat algebra `T` over a valuation ring `O` has a homomorphism to a valuation ring
`C` such that, for `a, b ∈ O`, divisibility of the images in `C` implies `a ∣ b` in `O`. -/
theorem exists_valuationRing_dvd_of_map_dvd (O T : Type) [CommRing O] [IsDomain O] [ValuationRing O]
    [CommRing T] [Algebra O T] [Module.FaithfullyFlat O T] :
    ∃ (C : Type) (_ : CommRing C) (_ : IsDomain C) (_ : ValuationRing C) (χ : T →+* C),
      ∀ a b, χ (algebraMap O T a) ∣ χ (algebraMap O T b) → a ∣ b := by
  -- Go down from a prime `Q` over the maximal ideal to a prime `P` over zero. Let `C` have the
  -- centre `Q / P`.
  obtain ⟨Q, _, closed⟩ := (maximalIdeal O).exists_isPrime_liesOver_of_faithfullyFlat (B := T)
  obtain ⟨P, le, _, generic⟩ :=
    Q.exists_ideal_le_liesOver_of_le (p := ⊥) (q := maximalIdeal O) bot_le
  obtain ⟨C, centre⟩ :=
    Q.exists_valuationSubring_lt_one_iff (algebraMap T P.ResidueField) (by simpa)
  let χ := (algebraMap T P.ResidueField).codRestrict C fun t ↦ (centre t).1
  refine ⟨C, _, inferInstance, inferInstance, χ, fun a b dvd ↦ ?_⟩
  -- Otherwise `a = b q`, where `b` is not zero and `q` is not a unit. This remains true in `C`.
  by_contra not_dvd
  obtain ⟨b_ne, q, q_mem : q ∈ maximalIdeal O, rfl⟩ :=
    dvdNotUnit_of_dvd_of_not_dvd ((ValuationRing.dvd_total a b).resolve_left not_dvd) not_dvd
  have image_ne : χ (algebraMap O T b) ≠ 0 := fun zero ↦
    have mem : algebraMap O T b ∈ P :=
      Ideal.algebraMap_residueField_eq_zero.1 (congrArg Subtype.val zero)
    b_ne (generic.over.ge mem)
  rw [map_mul, map_mul, mul_dvd_left_iff_isUnit image_ne] at dvd
  exact (C.valuation_lt_one_iff _).2 ((centre _).2.mpr (closed.over.le q_mem)) dvd

/-- A matrix over a local ring is onto if its rows are linearly independent over the residue
field. -/
theorem Matrix.mulVec_surjective_of_residue {B ι κ : Type*} [CommRing B] [IsLocalRing B] [Fintype ι]
    [Fintype κ] {J : Matrix κ ι B}
    (indep : LinearIndependent (ResidueField B) (J.map (residue B)).row) :
    Function.Surjective J.mulVec := by
  -- Lift a right inverse `a` from the residue field. Then `J * a` is invertible.
  classical
  obtain ⟨a, inverse⟩ := mulVec_surjective_iff_exists_right_inverse.1 indep.mulVec_surjective
  obtain ⟨a, rfl⟩ : ∃ a' : Matrix ι κ B, a'.map (residue B) = a :=
    residue_surjective.comp_left.comp_left a
  have unit : IsUnit (J * a) := by
    simp [isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit, RingHom.map_det, inverse]
  exact .of_comp (g := a.mulVec)
    (by simpa [Function.comp_def] using mulVec_surjective_iff_isUnit.2 unit)

namespace Derivation

/-- A derivation of `A` extends to a derivation of the `I`-adic completion of `A`, for every ideal
`I`. -/
theorem exists_extension_adicCompletion {A : Type*} [CommRing A] (I : Ideal A)
    (δ : Derivation ℤ A A) :
    ∃ δ' : Derivation ℤ (AdicCompletion I A) (AdicCompletion I A),
      ∀ a, δ' (algebraMap A _ a) = algebraMap A _ (δ a) := by
  -- The derivation induces maps `e n` from `A / I ^ (n + 1)` to `A / I ^ n`. They commute with the
  -- transition maps `τ`, and obey Leibniz's rule along them.
  let τ {m n : ℕ} (le : m ≤ n) := AdicCompletion.transitionMap I A le
  let e (n : ℕ) : A ⧸ (I ^ (n + 1) • ⊤ : Ideal A) →+ A ⧸ (I ^ n • ⊤ : Ideal A) :=
    QuotientAddGroup.map _ _ δ.toAddMonoidHom fun a ha ↦ by
      simpa using δ.apply_mem_pow I n (by simpa using ha)
  have natural {m n} (le : m ≤ n) : ∀ u, τ le (e n u) = e m (τ (Nat.succ_le_succ le) u) :=
    Ideal.Quotient.mk_surjective.forall.2 fun _ ↦ rfl
  have leibniz (n) : ∀ u v, e n (u * v) = τ n.le_succ u * e n v + τ n.le_succ v * e n u :=
    Ideal.Quotient.mk_surjective.forall₂.2 fun a b ↦ congrArg (Ideal.Quotient.mk _) (δ.leibniz a b)
  -- Apply them to the terms of a member of the completion.
  let d : AdicCompletion I A →+ AdicCompletion I A :=
    .mk' (fun x ↦ ⟨fun n ↦ e n (x.1 (n + 1)), fun le ↦ by rw [natural, x.2]⟩)
      fun x y ↦ AdicCompletion.ext fun n ↦ map_add ..
  refine ⟨.mk' d.toIntLinearMap fun x y ↦ AdicCompletion.ext fun n ↦ ?_, fun a ↦ rfl⟩
  -- Leibniz's rule holds in each term.
  show e n (x.1 (n + 1) * y.1 (n + 1)) = x.1 n * e n (y.1 (n + 1)) + y.1 n * e n (x.1 (n + 1))
  rw [leibniz, x.2, y.2]

/-! ### In a ring that contains the branches

Up to a unit let `h` be the product of the branches `z i`, whose Jacobian matrix is onto. -/

variable {B ι κ : Type*} [CommRing B] [Fintype κ] [DecidableEq κ]
  {δ : ι → Derivation ℤ B B} {h : B} {z : κ → B} (associated : Associated h (∏ i, z i))

include associated

/-- Each differentiation removes at most one branch: the iterated derivatives of `h` under the `δ l`
of order at most `k` (`jets`) are combinations of the products of the branches `z i` that omit at
most `k` of them. -/
theorem jets_subset_span (k : ℕ) :
    jets δ {h} k ⊆ Ideal.span {p | ∃ S : Finset κ, #S ≤ k ∧ p = ∏ i ∈ Sᶜ, z i} := by
  intro f hf
  induction hf with
  | base k eq =>
    exact eq ▸ Ideal.mem_of_dvd _ (by simpa using associated.symm.dvd)
      (Ideal.subset_span ⟨∅, k.zero_le, rfl⟩)
  | deriv l _ ih =>
    refine (δ l).apply_mem_of_mem_span ?_ ?_ ih <;> rintro _ ⟨S, card, rfl⟩
    · exact Ideal.subset_span ⟨S, Nat.le_succ_of_le card, rfl⟩
    · -- The term `i` of the Leibniz rule for `δ l (∏ j ∈ Sᶜ, z j)` lacks the branch `i` as well: it
      -- is a multiple of the product over `(insert i S)ᶜ`.
      simp_rw [leibniz_finsetProd, ← compl_insert]
      exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _
        (Ideal.subset_span ⟨insert i S, by grind [card_insert_le], rfl⟩)

variable [Fintype ι] (onto : Function.Surjective (jacobian δ z).mulVec)
include onto

/-- The branches in a set `S` are removed by `#S` differentiations: the product of the other
branches is a combination of the iterated derivatives of `h` of order at most `#S`. -/
theorem prod_compl_mem_span_jets (S : Finset κ) :
    ∏ i ∈ Sᶜ, z i ∈ Ideal.span (jets δ {h} #S) := by
  induction S using Finset.induction with
  | empty =>
    exact Ideal.mem_of_dvd _ (by simpa using associated.dvd) (Ideal.subset_span (.base _ rfl))
  | insert i S hi ih =>
    -- The derivation `d = ∂ / ∂ z i` is a combination of the `δ l`. It removes the branch `z i`,
    -- and it raises the order by one, as the `δ l` do.
    obtain ⟨a, ha⟩ := onto (Pi.single i 1)
    let d := ∑ l, a l • δ l
    have dual (j) : d (z j) = if j = i then 1 else 0 := by
      simpa [d, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm] using congrFun ha j
    have remove : d (∏ j ∈ Sᶜ, z j) = ∏ j ∈ (insert i S)ᶜ, z j := by
      simp [leibniz_finsetProd, dual, hi, compl_insert]
    rw [← remove, card_insert_of_notMem hi]
    refine d.apply_mem_of_mem_span ((monotone_jets (Nat.le_succ _)).trans Ideal.subset_span)
      (fun f hf ↦ ?_) ih
    simpa [d] using
      Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_left _ (a l) (Ideal.subset_span (hf.deriv l))

/-- **Saito's divisibility**, or `Ωⁿ(D) ⊆ Ωⁿ(log D)` for the divisor `D` of `h`. Let `c` be a square
matrix over a `B`-algebra `C`, and let the vector fields `θ j = ∑ l, c l j • δ l` be logarithmic
along each branch: `z i` divides `θ j (z i)` in `C`. Then `h` divides `det c` in `C`. -/
theorem dvd_det_of_logarithmic [DecidableEq ι] {C : Type*} [CommRing C] [Algebra B C]
    {c : Matrix ι ι C}
    (log : ∀ i j, algebraMap B C (z i) ∣ ∑ l, algebraMap B C (δ l (z i)) * c l j) :
    algebraMap B C h ∣ c.det := by
  -- The matrix of the `θ j (z i)` is `J * c` for the Jacobian matrix `J`, and `z i` divides its row
  -- `i`: it is `Z * e` for the diagonal matrix `Z` of the branches.
  set φ := algebraMap B C
  let J := (jacobian δ z).map φ
  let Z := Matrix.diagonal fun i ↦ φ (z i)
  obtain ⟨e, rows⟩ : ∃ e : Matrix κ ι C, J * c = Z * e := by
    choose e he using log
    exact ⟨.of e, Matrix.ext fun i j ↦ (he i j).trans (by simp [Z])⟩
  -- Border `c` by a right inverse `a` of `J`. This keeps the determinant, and `Z` splits off.
  obtain ⟨a, inverse⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 onto
  have factors : Matrix.fromBlocks c (a.map φ) 0 1 =
      Matrix.fromBlocks 1 0 J Z * Matrix.fromBlocks c (a.map φ) (-e) 0 := by
    simp [Matrix.fromBlocks_multiply, rows, J, ← Matrix.map_mul, inverse]
  have dvd : φ (∏ i, z i) ∣ c.det := ⟨_, by simpa [Z] using congrArg Matrix.det factors⟩
  exact (map_dvd φ associated.dvd).trans dvd

end Derivation

/-! ### In the local ring of a variety -/

open Derivation

/-- If `f` has normal crossings and `h` is `f` times a unit, then the image of `h` under an
isomorphism of local rings has normal crossings. -/
theorem HasNormalCrossings.map {S A : Type} [CommRing S] [IsLocalRing S] [CommRing A]
    [IsLocalRing A] {f h : S} (crossings : HasNormalCrossings f) (e : S ≃+* A)
    (hh : Associated h f) : HasNormalCrossings (e h) := by
  -- View the flat, formally smooth extension `R` of `S` as an algebra over `A`.
  obtain ⟨R, _, _, _, _, flat, smooth, map_eq, r, z, parameters, associated⟩ := crossings
  let ψ : A →+* R := (algebraMap S R).comp e.symm
  replace flat : ψ.Flat :=
    .comp (.of_bijective e.symm.bijective) (RingHom.flat_algebraMap_iff.2 flat)
  replace smooth : ψ.FormallySmooth :=
    .comp (.of_bijective e.symm.bijective) (RingHom.formallySmooth_algebraMap.2 smooth)
  replace map_eq : (maximalIdeal A).map ψ = maximalIdeal R := by
    rw [← map_eq, ← map_ringEquiv_maximalIdeal e.symm]
    exact (Ideal.map_map _ _).symm
  rw [← e.symm_apply_apply h] at hh
  exact ⟨R, _, ‹_›, ‹_›, ψ.toAlgebra, flat, smooth, map_eq, r, z, parameters,
    ((hh.map _).map _).trans associated⟩

/-! Let `A` be a local algebra over a field `k` of characteristic zero, let the `d tₗ` generate
`Ω[A⁄k]`, and let `δ l = ∂/∂tₗ` be the dual derivations. -/

variable {k A : Type} [Field k] [CharZero k] [CommRing A] [IsLocalRing A] [Algebra k A] {n : ℕ}
  {t : Fin n → A} {δ : Fin n → Derivation k A A}
  (span : Submodule.span A (.range fun l ↦ KaehlerDifferential.D k A (t l)) = ⊤)
  (dual : ∀ l m, δ l (t m) = if l = m then 1 else 0)

include span dual

/-- **Independent parameters have independent gradients.** Let `B` be a local `A`-algebra, such as
the completion, whose maximal ideal `𝔪` is generated by that of `A`, and let `δ' l` extend `δ l` to
`B`. If elements `z i` of `𝔪` are linearly independent in `𝔪/𝔪²`, then their gradients are linearly
independent modulo `𝔪`, so the Jacobian matrix `(∂zᵢ/∂tₗ)` is onto. -/
theorem IsPartOfParameters.mulVec_surjective {B : Type} [CommRing B] [IsLocalRing B] [Algebra A B]
    {δ' : Fin n → Derivation ℤ B B} {r : ℕ} {z : Fin r → B} (parameters : IsPartOfParameters z)
    (map_eq : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (extend : ∀ l a, δ' l (algebraMap A B a) = algebraMap A B (δ l a)) :
    Function.Surjective (jacobian δ' z).mulVec := by
  obtain ⟨mem, indep⟩ := parameters
  -- A relation between the gradients modulo `𝔪` gives a combination `ξ` whose derivatives lie in
  -- `𝔪`.
  apply Matrix.mulVec_surjective_of_residue
  refine Fintype.linearIndependent_iff.2 fun c relation i ↦ ?_
  obtain ⟨c, rfl⟩ := residue_surjective.comp_left c
  let ξ := ∑ i, c i * z i
  have ξ_mem : ξ ∈ maximalIdeal B := sum_mem fun i _ ↦ Ideal.mul_mem_left _ _ (mem i)
  have critical (l) : residue B (δ' l ξ) = 0 := by
    simpa [ξ, Matrix.row, (residue_eq_zero_iff _).2 (mem _)] using congrFun relation l
  suffices ξ ∈ maximalIdeal B ^ 2 from (residue_eq_zero_iff _).2 (indep c this i)
  -- Otherwise there is a tangent vector `θ = d / dξ`. It is a combination of the `δ' l` on `A`,
  -- hence on `𝔪`.
  by_contra notMem
  let κ := ResidueField B
  algebraize [(algebraMap A B).comp (algebraMap k A)]
  rw [← ker_residue (R := B)] at map_eq ξ_mem notMem
  obtain ⟨θ : Derivation k B κ, one : θ ξ = 1⟩ :=
    exists_apply_eq_one_of_notMem_ker_sq k residue_surjective ξ_mem notMem
  let ε := θ.restrictScalars ℤ - ∑ l,
      θ (algebraMap A B (t l)) • (Algebra.linearMap B κ).compDer (δ' l)
  have constants (c : k) : θ (algebraMap A B (algebraMap k A c)) = 0 := θ.map_algebraMap c
  have on_A : ∀ a, ε (algebraMap A B a) = 0 :=
    ε.map_mem_of_span_eq_top span _ (N := (⊥ : Ideal κ)) (stable := by simp +contextual)
      (const_mem := by simp [ε, extend, constants]) (coord_mem := by simp [ε, extend, dual])
  have zero : ε ξ = 0 := ε.apply_mem_of_mem_span (J := ⊥) (Ideal.subset_span.trans map_eq.le)
    (Set.forall_mem_image.2 fun a _ ↦ on_A a) (map_eq.ge ξ_mem)
  -- But `θ ξ = 1`, while the derivatives of `ξ` vanish in `κ`.
  simp [ε, κ, one, critical] at zero

/-- Let `h ∈ A` have normal crossings. There is a faithfully flat `A`-algebra `B` to which the `δ l`
extend as derivations `δ' l`, and in which `h` is a unit times a product of elements `z i` whose
Jacobian matrix `(δ' l (z i))` is onto. -/
theorem HasNormalCrossings.exists_branches {h : A} (crossings : HasNormalCrossings h) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (_ : Module.FaithfullyFlat A B)
      (δ' : Fin n → Derivation ℤ B B), (∀ l a, δ' l (algebraMap A B a) = algebraMap A B (δ l a)) ∧
      ∃ (r : ℕ) (z : Fin r → B), Associated (algebraMap A B h) (∏ i, z i) ∧
        Function.Surjective (jacobian δ' z).mulVec := by
  -- Extend the derivations first to the formally smooth `R`, then to its completion `B`.
  obtain ⟨R, _, _, _, _, _, _, map_eq, r, z, parameters, associated⟩ := crossings
  let B := AdicCompletion (maximalIdeal R) R
  choose δR hδR using fun l ↦ Algebra.FormallySmooth.exists_derivation_extension R
    ((Algebra.linearMap A R).compDer ((δ l).restrictScalars ℤ))
  choose δB hδB using fun l ↦ exists_extension_adicCompletion (maximalIdeal R) (δR l)
  have extend (l a) : δB l (algebraMap A B a) = algebraMap A B (δ l a) := by
    rw [IsScalarTower.algebraMap_apply A R B, hδB, hδR]
    rfl
  -- The completion is flat and local over `A`.
  have map_maximalIdeal : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B := by
    rw [IsScalarTower.algebraMap_eq A R B, ← Ideal.map_map, map_eq,
      AdicCompletion.maximalIdeal_eq_map]
  have : IsLocalHom (algebraMap A B) := ((local_hom_tfae _).out 3 1).1 map_maximalIdeal.le
  have : Module.Flat A B := .trans A R B
  exact ⟨B, inferInstance, inferInstance, .of_flat_of_isLocalHom, δB, extend, r, z, associated,
    parameters.mulVec_surjective span dual map_maximalIdeal extend⟩
