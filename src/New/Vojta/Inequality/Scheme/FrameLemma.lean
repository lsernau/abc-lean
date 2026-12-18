import Lib.Derivation.NormalCrossings
import Lib.Valuation.Derivation.Coordinates

/-!
# The frame lemma for a normal crossings divisor

The log Jacobian bound (`LogJacobianBound`) concerns forms `dlog u = dlog u₁ ∧ ⋯ ∧ dlog uₙ` for
tuples `u` of rational functions (*frames*). This file extends its reach to top forms with
logarithmic poles along a normal crossings divisor, whose branches need not be rational functions:
`y ^ 2 - x ^ 2 (1 + x)` is irreducible, but splits as `(y - x √(1 + x)) (y + x √(1 + x))` in
the completion at the origin. Let `A` be a local ring of a function field `K / k` of characteristic
zero, with étale coordinates `t₁, …, tₙ` (`FunctionField.IsLocalCoordinates`) and partial
derivatives `δ` (`d` on `K`), so that `dlog u = logJacobian d u · dt`. Let `h = z₁ ⋯ z_r` up to a
unit, the branches `zᵢ` being part of a regular system of parameters in the completion `B` of a
flat, formally smooth local extension of `A` (`HasNormalCrossings`, in
`Definitions.Variety.SmoothProper`). Their Jacobian matrix is onto (`exists_branches`), so
the `∂ / ∂ zᵢ` exist in `B` and `r ≤ n`.

Main result, `LogFrame.exists_valuation_jacobian_le`: at each valuation ring `O ⊇ A` of
`K` (in use, one that imitates a place) `dt / h` is an `O`-multiple of `dlog u` for a frame `u`
drawn from the *candidates*: `t` and the iterated derivatives of `h` of order `0` to `n`
(`Derivation.jets`, unrelated to Witt jets). (1) Take `u` with the largest `|dlog u / dt|`, and `θⱼ`
with `θⱼ uᵢ = uᵢ` for `i = j` and `0` otherwise. By Cramer's rule they are *logarithmic* (`f ∣ θ f`)
on all candidates `f`. (2) Pass to a valuation ring over `O ⊗ B`, where the branches can be
compared; there `θ` is logarithmic on each branch (`LogFrame.dvd_apply_branch`). For `h = z₁ z₂`
with `|z₁| ≤ |z₂|`, the derivatives of order at most one are multiples of `z₂`, so are their images
under `θ`, and `z₂` is a combination of them; so `z₂ ∣ θ z₂`, and with `h ∣ θ h` also `z₁ ∣ θ z₁`.
(3) So `h` divides `det θ(t)` (`LogFrame.valuation_jacobian_le`), by the inclusion
`Ωⁿ(D) ⊆ Ωⁿ(log D)` behind Saito's criterion (`Lib.Derivation.NormalCrossings`). Used in
`SmallFrames`.
-/

open Derivation hiding jacobian
open Finset FunctionField

namespace LogFrame

/-! ### In a ring that contains the branches -/

section Branches

variable {B ι : Type*} [CommRing B] [Fintype ι] [DecidableEq ι]

/-- Let `y` divide the `x j` with `j ∈ S` and be a multiple of each other `x j`. Then the product of
the `x j` that omits `S` divides every product that omits a set `T` of at most `#S` indices. In use
the `x j` are the branches in a valuation ring, `y` is one of them, and `S` is a set of smallest
branches. -/
theorem prod_compl_dvd {x : ι → B} {y : B} {S T : Finset ι} (inside : ∀ j ∈ S, y ∣ x j)
    (outside : ∀ j ∉ S, x j ∣ y) (card : #T ≤ #S) : ∏ j ∈ Sᶜ, x j ∣ ∏ j ∈ Tᶜ, x j := by
  have split (S T : Finset ι) : ∏ j ∈ Sᶜ, x j = (∏ j ∈ Sᶜ ∩ Tᶜ, x j) * ∏ j ∈ T \ S, x j := by
    rw [← prod_inter_mul_prod_sdiff Sᶜ Tᶜ, compl_sdiff_compl]
  rw [split S T, split T S, inter_comm]
  refine mul_dvd_mul_left _ ?_
  calc ∏ j ∈ T \ S, x j ∣ ∏ _ ∈ T \ S, y :=
        prod_dvd_prod_of_dvd _ _ fun j hj ↦ outside j (mem_sdiff.1 hj).2
    _ ∣ ∏ _ ∈ S \ T, y := by simpa using pow_dvd_pow y (card_sdiff_le_card_sdiff_iff.2 card)
    _ ∣ ∏ j ∈ S \ T, x j := prod_dvd_prod_of_dvd _ _ fun j hj ↦ inside j (mem_sdiff.1 hj).1

/-- A derivation that is logarithmic on the derivatives of `h` is logarithmic on each branch. Let
`h` be, up to a unit, the product of the branches `z i`, whose Jacobian matrix is onto, and let `C`
be a valuation ring over `B`. Let `θ` be a derivation from `B` to `C` such that `f`
divides `θ f` in `C` for each derivative `f` of `h` of order at most `n`, the number of the `δ l`;
order zero is `h` itself. Then `z i` divides `θ (z i)` for each branch. -/
theorem dvd_apply_branch {n : ℕ} {δ : Fin n → Derivation ℤ B B} {h : B} {z : ι → B}
    (associated : Associated h (∏ i, z i))
    (onto : Function.Surjective (Derivation.jacobian δ z).mulVec) {C : Type*} [CommRing C]
    [IsDomain C] [ValuationRing C] [Algebra B C] {θ : Derivation ℤ B C}
    (log : ∀ f ∈ jets δ {h} n, algebraMap B C f ∣ θ f) (i : ι) :
    algebraMap B C (z i) ∣ θ (z i) := by
  -- Omit a set `S` of smallest branches. The product `p S` of the others generates the ideal of the
  -- derivatives of order at most `#S`, so the field is logarithmic on it.
  classical
  set φ := algebraMap B C
  have := φ.domain_nontrivial
  have card : Fintype.card ι ≤ n := by
    simpa using card_le_of_surjective B (Matrix.mulVecLin _) onto
  let p (S : Finset ι) := ∏ j ∈ Sᶜ, z j
  have log_p (S) (inside : ∀ j ∈ S, φ (z i) ∣ φ (z j)) (outside : ∀ j ∉ S, φ (z j) ∣ φ (z i)) :
      φ (p S) ∣ θ (p S) := by
    have subset : jets δ {h} #S ⊆ (Ideal.span {φ (p S)}).comap φ := by
      refine (jets_subset_span associated _).trans (Ideal.span_le.2 ?_)
      rintro _ ⟨T, card, rfl⟩
      simpa [p, Ideal.mem_span_singleton] using prod_compl_dvd inside outside card
    have apply_mem (f) (hf : f ∈ jets δ {h} #S) : θ f ∈ Ideal.span {φ (p S)} :=
      Ideal.mem_of_dvd _ (log f (monotone_jets (S.card_le_univ.trans card) hf)) (subset hf)
    exact Ideal.mem_span_singleton.1 <|
      θ.apply_mem_of_mem_span subset apply_mem (prod_compl_mem_span_jets associated onto S)
  -- This holds for the multiples `S` of `z i`, with and without `z i`. Apply Leibniz's rule.
  let S : Finset ι := {j | φ (z i) ∣ φ (z j)}
  have total (j) := ValuationRing.dvd_total (φ (z i)) (φ (z j))
  have short : φ (p S) ∣ θ (p S) := log_p S (inside := by simp [S]) (outside := by grind)
  have long : φ (p (S.erase i)) ∣ θ (p (S.erase i)) :=
    log_p _ (inside := by simp [S]) (outside := by grind [dvd_refl])
  have split : p (S.erase i) = z i * p S := by simp [p, S]
  rw [split, map_mul, θ.leibniz, Algebra.smul_def,
    dvd_add_right (mul_dvd_mul_left _ short), Algebra.smul_def,
    mul_comm] at long
  -- The branches outside `S` are not zero, as zero is a multiple of `z i`.
  have p_ne : φ (p S) ≠ 0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.2 fun j hj zero ↦ by simp [S, zero] at hj
  exact (mul_dvd_mul_iff_left p_ne).1 long

end Branches

/-! ### In the local ring of a variety -/

/-- Let `φ` map `A` to a valuation ring `O`, and let `B` be faithfully flat over `A`. Some valuation
ring `C` receives both `O` and `B`, compatibly on `A`, and divisibility in `O` can be tested in
`C`. -/
theorem exists_valuationRing_over {A O : Type} (B : Type) [CommRing A] [CommRing O] [IsDomain O]
    [ValuationRing O] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B] (φ : A →+* O) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsDomain C) (_ : ValuationRing C) (_ : Algebra B C)
      (g : O →+* C), (∀ f, algebraMap B C (algebraMap A B f) = g (φ f)) ∧
        ∀ a b, g a ∣ g b → a ∣ b := by
  -- Take `C` over `O ⊗ B`, which is faithfully flat over `O`.
  let := φ.toAlgebra
  obtain ⟨C, _, _, _, χ, test⟩ := exists_valuationRing_dvd_of_map_dvd O (TensorProduct A O B)
  exact ⟨C, ‹_›, ‹_›, ‹_›, (χ.comp Algebra.TensorProduct.includeRight.toRingHom).toAlgebra,
    χ.comp (algebraMap O _), fun f ↦ congrArg χ (Algebra.TensorProduct.includeRight.commutes f),
    test⟩

section Local

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {n : ℕ} {A : Subalgebra k K}
  [IsLocalRing A] {t : Fin n → K} (ht : IsLocalCoordinates A t) {h : A}
  (crossings : HasNormalCrossings h) {O : ValuationSubring K} (hO : (A : Set K) ⊆ O)

include ht crossings hO

/-- Derivatives of `h` take the place of the branches in Saito's divisibility. Let `t` be étale
coordinates of a local ring `A` in which `h` has normal crossings, and let the valuation ring `O`
contain `A`. If the vector fields `θ j` are logarithmic at `O` (`θ j f / f ∈ O`) on `t` and on
the derivatives of `h` of order at most `n`, then `|det (θⱼ tᵢ)| ≤ |h|` at `O`. That is, the form
`dt / h` takes a value in `O` on the `θ j`. -/
theorem valuation_jacobian_le {θ : Fin n → Derivation k K K}
    (log : ∀ j, ∀ f ∈ Set.range t ∪ jets (partials k t) {↑h} n, θ j f / f ∈ O) :
    O.valuation (jacobian θ t) ≤ O.valuation (h : K) := by
  -- The fields have a matrix `c` over `O` in the partial derivatives `δ`, which restrict to `A`.
  have integral (i j) : θ j (t i) ∈ O := by
    simpa [(θ j).div_self_mul_self] using mul_mem (log j _ (.inl ⟨i, rfl⟩)) (hO (ht.mem i))
  let c : Matrix (Fin n) (Fin n) O := .of fun i j ↦ ⟨θ j (t i), integral i j⟩
  let φ : A →+* O := (algebraMap A K).codRestrict O fun a ↦ hO a.2
  let δ (l : Fin n) := (partials k t l).restrictSubalgebra A fun _ ↦ ht.partials_mem l
  have dual (l m) : δ l ⟨t m, ht.mem m⟩ = if l = m then 1 else 0 :=
    Subtype.ext ((ht.basis.1.partials_apply l m).trans (by split_ifs <;> rfl))
  -- By the chain rule `θ j` maps `A` to `O`.
  let θ₀ (j) (f : A) : O := ∑ l, φ (δ l f) * c l j
  have chain (j) (f : A) : O.subtype (θ₀ j f) = θ j f := by
    rw [ht.basis.apply_eq_sum_smul (θ j), map_sum]
    rfl
  -- For a derivative `f` of `h` the quotient `θ j f / f` lies in `O`, so `f ∣ θ j f` there.
  have dvd (j f) (hf : f ∈ jets δ {h} n) : φ f ∣ θ₀ j f := by
    have jet : ↑f ∈ jets (partials k t) {↑h} n :=
      (jets_singleton_map (δ := δ) Subtype.val (fun _ _ ↦ rfl) h n).ge ⟨f, hf, rfl⟩
    have eq : θ j f / f * f = O.subtype (θ₀ j f) := by rw [chain, (θ j).div_self_mul_self]
    exact Dvd.intro_left ⟨θ j f / f, log j _ (.inr jet)⟩ (Subtype.ext eq)
  -- In `B`, `h` is associated to the product of branches `z i` whose Jacobian matrix is onto. Pass
  -- to a valuation ring `C` over `O` and `B` in which divisibility in `O` can be tested.
  obtain ⟨B, _, _, _, δ', extend : ∀ l f, δ' l (algebraMap A B f) = algebraMap A B (δ l f),
      r, z, associated : Associated (algebraMap A B h) (∏ i, z i), onto⟩ :=
    crossings.exists_branches ht.span_eq_top dual
  obtain ⟨C, _, _, _, _, g, square : ∀ f, algebraMap B C (algebraMap A B f) = g (φ f),
      test : ∀ a b, g a ∣ g b → a ∣ b⟩ := exists_valuationRing_over B φ
  -- The fields extend to derivations from `B` to `C`, which are logarithmic on the derivatives of
  -- `h`, hence on the branches.
  let θ' (j : Fin n) : Derivation ℤ B C := ∑ l, g (c l j) • (Algebra.linearMap B C).compDer (δ' l)
  have θ'_apply (j u) : θ' j u = ∑ l, algebraMap B C (δ' l u) * g (c l j) := by simp [θ', mul_comm]
  have θ'_extend (j f) : θ' j (algebraMap A B f) = g (θ₀ j f) := by
    simp [θ'_apply, extend, square, θ₀]
  have log' (j) : ∀ f ∈ jets δ' {algebraMap A B h} n, algebraMap B C f ∣ θ' j f := by
    rw [jets_singleton_map _ extend]
    rintro _ ⟨f, hf, rfl⟩
    rw [square, θ'_extend]
    exact map_dvd g (dvd j f hf)
  have branch (i j) : algebraMap B C (z i) ∣ θ' j (z i) :=
    dvd_apply_branch associated onto (log' j) i
  -- So `h` divides their determinant in `C`, hence in `O`.
  have saito : g (φ h) ∣ g c.det := by
    rw [← square, g.map_det]
    exact dvd_det_of_logarithmic associated onto fun i j ↦ θ'_apply j (z i) ▸ branch i j
  obtain ⟨y, hy⟩ : φ h ∣ c.det := test _ _ saito
  have det_eq := calc jacobian θ t
    _ = c.det := (O.subtype.map_det c).symm
    _ = h * y := congrArg Subtype.val hy
  grw [det_eq, map_mul, O.valuation_le_one y, mul_one]

/-- **Frame lemma.** Let `t` be étale coordinates of a local ring `A` in which `h` has normal
crossings, and let the valuation ring `O` contain `A`. For any `n` derivations `D` there is a tuple
`u` among `t` and the derivatives of `h` of order at most `n` with
`|det (Dⱼ tᵢ)| ≤ |h · det (Dⱼ uᵢ / uᵢ)|` at `O`. If `det (Dⱼ tᵢ) ≠ 0`, this says that the form
`dt / h` is an `O`-multiple of `dlog u`. The valuation is written multiplicatively: `O` is the set
where it is at most `1`. -/
theorem exists_valuation_jacobian_le (D : Fin n → Derivation k K K) :
    ∃ u, (∀ i, u i ∈ Set.range t ∪ jets (partials k t) {↑h} n) ∧
      O.valuation (jacobian D t) ≤ O.valuation (h * logJacobian D u) := by
  -- Choose `u` so that the fields `θ` dual to `dlog u` are logarithmic on all candidates.
  have finite : (Set.range t ∪ jets (partials k t) {↑h} n).Finite :=
    (Set.finite_range t).union (Set.finite_of_encard_le_coe (encard_jets_le _ n))
  obtain ⟨u, hu, basis, log⟩ := ht.basis.exists_forall_logPartials_div_mem finite
    (fun _ kills i ↦ kills _ (.inl ⟨i, rfl⟩)) O
  refine ⟨u, hu, ?_⟩
  -- The determinant `det θ(t)` is the quotient `dt / dlog u`.
  calc O.valuation (jacobian D t)
      = O.valuation (jacobian (logPartials k u) t * logJacobian D u) := by
        rw [← basis.jacobian_eq_mul_logJacobian]
    _ ≤ O.valuation (h * logJacobian D u) := by
        grw [map_mul, map_mul, valuation_jacobian_le ht crossings hO log]

end Local

end LogFrame
