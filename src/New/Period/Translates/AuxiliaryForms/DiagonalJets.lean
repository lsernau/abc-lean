import New.Period.JetConditions.UpperBound
import New.Period.Translates.AuxiliaryForms.ProductChart
import New.Period.Translates.AuxiliaryForms.Translate

/-!
# Jets along the diagonal

This file builds the differential operators that turn auxiliary forms into the entries of the
determinant in the period bound; `Jets` bounds their heights. They take functions on a power of a
hermitian symmetric domain `𝒳`, with one *copy* for each embedding of a field (`ProductChart`), to
functions on `𝒳`. For two copies of `ℍ` the model is `((∂₁ + ∂₂) ^ m ∂₁ ^ m f)(x, x)`: differentiate
along one copy, then along the diagonal of both. Unlike `∂₂`, the operator `∂₁ + ∂₂` can be applied
after restriction to the diagonal, where heights are known.

To send forms to forms, the partial derivatives are replaced by *covariant derivatives*
`W ^ k ∂ / ∂ a_p`. Here `a_0, …, a_N`, `N = dim 𝒳`, are homogeneous coordinates of weight `k` with
Wronskian `W`, and a function of *degree* `j`, or weight `k j`, is extended to their cone as a
homogeneous function of degree `j`. A *word* is a composite of covariant derivatives, its *letters*.

Main results: for `k, j > 0` the operators (`diagonalJet`) for all words of length `m` detect zeros
of order `m + 1` at the points of the diagonal where `W ≠ 0`
(`mem_vanishingIdeal_of_diagonalJet_eq_zero`), and automorphisms of `𝒳` take them to the operators
in the translated coordinates (`slashHom_diagonalJet`), so they take forms to forms
(`diagonalJet_mem_formSpace`). `diagonalJet_cons` and `diagonalJet_apply_basePoint` give the
induction step for `Jets`.
-/

open Matrix Size Derivation Module
open scoped Classical

noncomputable section

namespace HermitianDatum.WeilRestriction

variable {n : ℕ} {D : HermitianDatum n} (E : D.WeilRestriction)

/-- The fixed chart of the base domain. -/
local notation "𝐜" => fixedChart D

/-! ### The operators -/

/-- The total degree in the copies in `I`, after `L` covariant derivatives, of a function of degree
`j` in each copy. Each derivative adds `(dim + 1) k`. -/
abbrev degreeAfterDeriv (I : Finset (E.F →+* ℂ)) (k j L : ℕ) : ℕ :=
  I.card * j + L * ((D.dim + 1) * k)

namespace ProductChart

variable {E} (C : E.ProductChart) (k : ℕ) (a : Fin (D.dim + 1) → D.holomorphic)
  (j : ℕ) {m : ℕ} (u : Stream' (List.Vector (Fin (D.dim + 1)) m))

/-- The sum of the `q`-th partial derivatives on the copies in `I`: the derivative along their
diagonal. -/
def diagonalDerivation (I : Finset (E.F →+* ℂ)) (q : Fin D.dim) :
    Derivation ℂ E.datum.holomorphic E.datum.holomorphic :=
  ∑ i ∈ I, C.derivation (C.index (i, q))

/-- A differential operator of order at most `m * L.length` on the product of the copies of `𝒳`, for
a list `L` of copies and functions of weight `k j` in each copy. The `a p` are homogeneous
coordinates of weight `k` on `𝒳`, with Wronskian `W`. A word lists `m` indices `p` and stands
for the composite of the covariant derivatives `W ^ k ∂ / ∂ a_p`. The sequence `u` gives a word for
each place of `L`, with `a` read on the copy at this place. For `L = [i₀, i₁]`, first apply `u 1`
along the copy `i₁`, then `u 0` along the diagonal of both copies; longer lists continue in this
way. -/
def jetOperator (u : Stream' (List.Vector (Fin (D.dim + 1)) m)) :
    List (E.F →+* ℂ) → E.datum.holomorphic →ₗ[ℂ] E.datum.holomorphic
  | [] => .id
  | i :: L =>
    let I := (i :: L).toFinset
    covariantDerivWord k (C.diagonalDerivation I) (E.pullbackProj i ∘ a)
      (E.degreeAfterDeriv I k j (L.length * m)) u.head.1 ∘ₗ jetOperator u.tail L

/-- The operator `jetOperator` followed by restriction to the diagonal. Together these operators
detect the order of vanishing at points of the diagonal. -/
def diagonalJet (L : List (E.F →+* ℂ)) : E.datum.holomorphic →ₗ[ℂ] D.holomorphic :=
  E.restrictDiagonal.toLinearMap ∘ₗ C.jetOperator k a j u L

variable {k a j u} {L : List (E.F →+* ℂ)} {F : E.datum.holomorphic}

/-- The operators preserve a subalgebra that contains the coordinates and is stable under the
derivatives along diagonals. -/
theorem jetOperator_mem {U : Subalgebra ℂ E.datum.holomorphic}
    (ha : ∀ i ∈ L, ∀ p, E.pullbackProj i (a p) ∈ U)
    (stable : ∀ I q, ∀ G ∈ U, C.diagonalDerivation I q G ∈ U) (hF : F ∈ U) :
    C.jetOperator k a j u L F ∈ U := by
  induction L generalizing u with
  | nil => exact hF
  | cons i L ih =>
    rw [List.forall_mem_cons] at ha
    exact covariantDerivWord_mem ha.1 (stable _) (ih ha.2)

/-- If the `a i` and `F` have polynomial growth (`moderateGrowthToHolomorphic`), so has the diagonal
jet of `F`. -/
theorem diagonalJet_mem_range (ha : ∀ i, a i ∈ D.moderateGrowthToHolomorphic.range)
    (hF : F ∈ E.datum.moderateGrowthToHolomorphic.range) :
    C.diagonalJet k a j u L F ∈ D.moderateGrowthToHolomorphic.range := by
  refine pullback_mem_range E.isMorphism_diagonal
    (C.jetOperator_mem (fun _ _ p ↦ pullback_mem_range _ (ha p)) (fun I q G hG ↦ ?_) hF)
  simpa [diagonalDerivation] using
    sum_mem fun i _ ↦ C.derivation_mem_range_moderateGrowthToHolomorphic _ hG

/-! ### Orders of vanishing -/

/-- Each letter lowers the order of vanishing by at most one: if `F` vanishes at the diagonal image
of `y` to order at least `d` plus the number of letters, its diagonal jet vanishes at `y` to order
`d`. -/
theorem diagonalJet_mem {y : D.domain} {d d' : ℕ} (le : d + L.length * m ≤ d')
    (hF : F ∈ E.datum.vanishingIdeal (E.isMorphism_diagonal.onDomain y) d') :
    C.diagonalJet k a j u L F ∈ D.vanishingIdeal y d := by
  suffices C.jetOperator k a j u L F ∈
      E.datum.vanishingIdeal (E.isMorphism_diagonal.onDomain y) d from
    E.isMorphism_diagonal.pullback_mem_vanishingIdeal rfl this
  induction L generalizing d u with
  | nil => exact Ideal.pow_le_pow_right (by simpa using le) hF
  | cons i L ih =>
    have earlier : C.jetOperator k a j u.tail L F ∈
        E.datum.vanishingIdeal (E.isMorphism_diagonal.onDomain y) (d + u.head.1.length) :=
      ih (le.trans' (by rw [u.head.2, List.length_cons]; lia))
    exact covariantDerivWord_mem_pow earlier

/-- The value of a diagonal jet at `y` is a functional whose order at the diagonal image of `y` is
at most the number of letters. -/
theorem diagonalJet_apply_eq_zero {y : D.domain}
    (hF : F ∈ E.datum.vanishingIdeal (E.isMorphism_diagonal.onDomain y) (L.length * m + 1)) :
    (C.diagonalJet k a j u L F).1 y = 0 :=
  Ideal.pow_le_self one_ne_zero (C.diagonalJet_mem (add_comm ..).le hF)

/-- The partial derivatives on the copies in `I` and on one more copy `i` are linear combinations of
those on the copies in `I` and of the derivatives along the diagonal of all these copies. -/
theorem image_derivation_block_subset_span (i I) :
    C.derivation '' C.block (insert i I) ⊆ Submodule.span ℂ
      (C.derivation '' C.block I ∪ .range (C.diagonalDerivation (insert i I))) := by
  refine Set.image_subset_iff.2 (C.index.surjective.forall.2 fun (i', q) mem ↦ ?_)
  obtain rfl | old : i' = i ∨ i' ∈ I := by simpa [block] using mem
  · -- The derivative on the new copy is that along the diagonal minus those on the other copies.
    have eq : C.derivation (C.index (i', q)) =
        C.diagonalDerivation (insert i' I) q - C.diagonalDerivation (I.erase i') q := by
      simp [diagonalDerivation, ← Finset.add_sum_erase _ _ (I.mem_insert_self i')]
    rw [Set.mem_preimage, eq]
    exact sub_mem (Submodule.subset_span (.inr ⟨q, rfl⟩))
      (sum_mem fun _ old ↦ Submodule.subset_span
        (.inl ⟨_, by simpa [block] using Finset.mem_of_mem_erase old, rfl⟩))
  · exact Submodule.subset_span (.inl ⟨_, by simpa [block], rfl⟩)

/-- Let `k` and `j` be positive, and let the ideal `𝔞` be prime to the Wronskian of `a`, read on any
copy. If `𝔞` contains the results on `F` of the operators for a list `L` of copies and all
words of length `m`, then it contains the derivatives of `F` of order at most `m` on these
copies. -/
theorem mem_iterate_differentialSquare_of_jetOperator_mem (pos : 0 < k) (ne : j ≠ 0)
    {𝔞 : Ideal E.datum.holomorphic} (cancel : ∀ i G,
      E.pullbackProj i (wronskian 𝐜.derivation a) * G ∈ 𝔞 → G ∈ 𝔞)
    (mem : ∀ u : Stream' (List.Vector _ m), C.jetOperator k a j u L F ∈ 𝔞) :
    F ∈ (differentialSquare (C.derivation '' C.block L.toFinset))^[m] 𝔞 := by
  induction L generalizing 𝔞 with
  | nil => simpa [block, jetOperator] using mem default
  | cons i L ih =>
    -- The last word detects the derivatives `δ` along the diagonal, and induction the others.
    let δ := C.diagonalDerivation (i :: L).toFinset
    have last (u : Stream' (List.Vector _ m)) :
        C.jetOperator k a j u L F ∈ (differentialSquare (.range δ))^[m] 𝔞 := by
      refine mem_iterate_differentialSquare_of_covariantDerivWord pos (by simp [ne]) ?_
        fun w hw ↦ mem (u.cons ⟨w, hw⟩)
      -- The Wronskian for `δ` is that of `a` on the copy `i`.
      rw [← map_wronskian (D := 𝐜.derivation)
        (by simp [δ, diagonalDerivation, derivation_pullbackProj])]
      exact cancel i
    have earlier := ih (fun i ↦ mem_iterate_differentialSquare_of_mul (cancel i)) last
    refine iterate_differentialSquare_le ?_
      (by simpa [δ] using C.image_derivation_block_subset_span i _) earlier
    -- The partial derivatives commute with `δ`.
    rintro _ ⟨x, -, rfl⟩ _ ⟨q, rfl⟩ G
    simp [δ, diagonalDerivation, C.isCommuting_derivation x]

/-- **The operators detect the order of vanishing.** Let `k` and `j` be positive and let the
Wronskian of `a` be nonzero at `y`. If the diagonal jets of `F` for the list of all copies and all
words of length `m` are zero at `y`, then `F` vanishes to order `m + 1` at the diagonal image of
`y`. Words of length exactly `m` suffice because, in a degree `j ≠ 0`, Euler's relation
`∑ a_p ∂F / ∂a_p = j F` recovers a function from its derivatives. -/
theorem mem_vanishingIdeal_of_diagonalJet_eq_zero (pos : 0 < k) (ne : j ≠ 0) {y : D.domain}
    (etale : (wronskian 𝐜.derivation a).1 y ≠ 0)
    (zero : ∀ u : Stream' (List.Vector _ m), (C.diagonalJet k a j u Finset.univ.toList F).1 y = 0) :
    F ∈ E.datum.vanishingIdeal (E.isMorphism_diagonal.onDomain y) (m + 1) := by
  -- The Wronskian on each copy is not zero at the point, so it can be cancelled modulo its ideal.
  have nonzero (i) :
      (E.pullbackProj i (wronskian 𝐜.derivation a)).1 (E.isMorphism_diagonal.onDomain y) ≠ 0 := by
    rwa [← E.restrictDiagonal_pullbackProj i (wronskian ..)] at etale
  have all : C.block Finset.univ.toList.toFinset = .univ := by simp [block]
  apply C.iterate_differentialSquare_le_vanishingIdeal
  rw [← Set.image_univ, ← all]
  exact C.mem_iterate_differentialSquare_of_jetOperator_mem pos ne
    (fun i G mem ↦ (mul_eq_zero.1 mem).resolve_left (nonzero i)) zero

/-! ### Functions of some of the copies -/

/-- The functions that depend only on the copies in `I`: their derivatives on the other copies are
zero. -/
def functionsOfCopies (I : Finset (E.F →+* ℂ)) : Subalgebra ℂ E.datum.holomorphic where
  carrier := {G | ∀ i ∉ I, ∀ q, C.derivation (C.index (i, q)) G = 0}
  mul_mem' := by simp +contextual
  add_mem' := by simp +contextual
  algebraMap_mem' := by simp

theorem pullbackProj_mem_functionsOfCopies {I i} (hi : i ∈ I) (φ : D.holomorphic) :
    E.pullbackProj i φ ∈ C.functionsOfCopies I := fun i' hi' q => by
  simp [derivation_pullbackProj, (ne_of_mem_of_not_mem hi hi').symm]

/-- The diagonal jet for the list `L` differentiates only in the copies in `L`. So a factor `G` that
depends only on the other copies can be pulled out of it. -/
theorem diagonalJet_mul {G} (hG : G ∈ C.functionsOfCopies L.toFinsetᶜ) :
    C.diagonalJet k a j u L (G * F) = E.restrictDiagonal G * C.diagonalJet k a j u L F := by
  suffices C.jetOperator k a j u L (G * F) = G *
      C.jetOperator k a j u L F by simp [diagonalJet, this]
  induction L generalizing u with
  | nil => rfl
  | cons i L ih =>
    rw [jetOperator, LinearMap.comp_apply, ih fun i hi ↦ hG i (by simp_all)]
    exact covariantDerivWord_mul fun q ↦ (sum_apply ..).trans
      (Finset.sum_eq_zero fun i hi ↦ hG i (by simpa only [Finset.notMem_compl]) q)

/-- The chain rule on the diagonal: if `F` depends only on the copies in `I`, a derivative of its
restriction is the restriction of its derivative along the diagonal of these copies. -/
theorem derivation_restrictDiagonal {I} (q : Fin D.dim) (F) (hF : F ∈ C.functionsOfCopies I) :
    𝐜.derivation q (E.restrictDiagonal F) =
      E.restrictDiagonal (C.diagonalDerivation I q F) := by
  rw [restrictDiagonal, 𝐜.derivation_pullback _ C.toExtendedChart, ← restrictDiagonal,
    diagonalDerivation, sum_apply,
    Finset.sum_subset I.subset_univ fun i _ hi => hF i hi q]
  simp [← C.index.sum_comp, Fintype.sum_prod_type, ← pullbackProj_coordinate,
    restrictDiagonal_pullbackProj, Chart.derivation_coordinate]

/-- Let `F` depend only on the copies in `i :: L`. Then its diagonal jet for this list is the
iterated covariant derivative, along the first word on `𝒳`, of its diagonal jet for `L` and the
others. -/
theorem diagonalJet_cons {i} (hF : F ∈ C.functionsOfCopies (i :: L).toFinset) :
    C.diagonalJet k a j u (i :: L) F = covariantDerivWord k 𝐜.derivation a
      (E.degreeAfterDeriv (i :: L).toFinset k j (L.length * m)) u.head.1
      (C.diagonalJet k a j u.tail L F) := by
  -- The operators preserve the functions of these copies, where the chain rule holds.
  set U := C.functionsOfCopies (i :: L).toFinset
  have coordinates : ∀ i' ∈ i :: L, ∀ p, E.pullbackProj i' (a p) ∈ U :=
    fun _ mem _ ↦ C.pullbackProj_mem_functionsOfCopies (List.mem_toFinset.2 mem) _
  rw [List.forall_mem_cons] at coordinates
  have stable (I q G) (hG : G ∈ U) : C.diagonalDerivation I q G ∈ U := fun i hi p => by
    simp [diagonalDerivation, C.isCommuting_derivation (C.index (i, p)), hG i hi p]
  let G := C.jetOperator k a j u.tail L F
  have G_mem : G ∈ U := C.jetOperator_mem coordinates.2 stable hF
  -- So restriction to the diagonal commutes with the last word, and takes `a` on the copy `i` to
  -- `a`.
  change E.restrictDiagonal (covariantDerivWord k _ (E.pullbackProj i ∘ a) _ _ G) =
    covariantDerivWord k 𝐜.derivation a _ _ (E.restrictDiagonal G)
  simpa only [Function.comp_def, restrictDiagonal_pullbackProj] using
    map_covariantDerivWord coordinates.1 (stable _) C.derivation_restrictDiagonal G_mem

/-- Put the variables of the copies outside `I` to zero in a polynomial in the coordinates. What
remains depends only on the copies in `I`. -/
theorem aeval_mem_functionsOfCopies (I) (T : MvPolynomial _ ℂ) :
    T.aeval ((C.block I).indicator C.coordinate) ∈ C.functionsOfCopies I := by
  refine MvPolynomial.eval₂_mem (by simp) (C.index.surjective.forall.2 fun (i, p) => ?_)
  simp +contextual [block, Set.indicator, apply_ite, ← pullbackProj_coordinate,
    pullbackProj_mem_functionsOfCopies]

/-- **A jet at the base point does not see the other copies.** Let `F` differ from the polynomial
`T` in the coordinates by a function that vanishes to order `L.length * m + 1` at the base point,
one more than the order of the operator. Put the variables of the copies outside `L` to zero in
`T`. The diagonal jet of the result has the same value at the base point as that of `F`.
With three copies of the disc, plain derivatives and `L = [2, 1]`, this says
that `(∂₁ + ∂₂) ^ m ∂₁ ^ m` has the same value at `0` on `F (z₁, z₂, 0)` and on `F`. -/
theorem diagonalJet_apply_basePoint {T : MvPolynomial _ ℂ} (taylor :
    F - T.aeval C.coordinate ∈ E.datum.vanishingIdeal E.datum.basePoint (L.length * m + 1)) :
    evalAtPoint D.basePoint (C.diagonalJet k a j u L F) =
      evalAtPoint D.basePoint (C.diagonalJet k a j u L
        (T.aeval ((C.block L.toFinset).indicator C.coordinate))) := by
  set z := (C.block L.toFinset).indicator C.coordinate
  let Λ := (evalAtPoint D.basePoint).toLinearMap ∘ₗ C.diagonalJet k a j u L
  -- A variable of another copy is a constant for the words, and it is zero at the base point.
  have variable_eq (G x) : Λ (C.coordinate x * G) = Λ (z x * G) := by
    obtain ⟨⟨i, p⟩, rfl⟩ := C.index.surjective x
    by_cases hi : i ∈ L
    · simp [z, block, hi]
    · rw [← pullbackProj_coordinate, LinearMap.comp_apply,
        C.diagonalJet_mul (C.pullbackProj_mem_functionsOfCopies (by simpa) _)]
      simp [z, block, hi, restrictDiagonal_pullbackProj, Chart.coordinate]
  -- Substitute the variables one by one.
  have polynomial_eq (T : MvPolynomial _ ℂ) (G) :
      Λ (T.aeval C.coordinate * G) = Λ (T.aeval z * G) := by
    induction T using MvPolynomial.induction_on generalizing G with
    | mul_X T x ih => simp [mul_assoc, ih, mul_left_comm (T.aeval z), variable_eq]
    | _ => simp [add_mul, *]
  calc Λ F = Λ (T.aeval C.coordinate) :=
        LinearMap.sub_mem_ker_iff.1 (C.diagonalJet_apply_eq_zero taylor)
    _ = Λ (T.aeval z) := by simpa using polynomial_eq T 1

/-! ### Equivariance -/

variable (pos : 0 < k) {β : Matrix (Fin n) (Fin n) ℝ} (hβ : D.IsRealAut β)
include pos

/-- Diagonal jets commute with a real automorphism `β` of `𝒳` on products `∏ φ_i (x_i)`, taken over
a set `I` of copies that holds all those in which the words differentiate. Here `β` acts on the
coordinates `a` and on each factor. -/
theorem slashHom_diagonalJet_prod (φ : (E.F →+* ℂ) → D.holomorphic) {I} (subset : L.toFinset ⊆ I) :
    hβ.slashHom (k * E.degreeAfterDeriv I k j (L.length * m))
        (C.diagonalJet k a j u L (∏ i ∈ I, E.pullbackProj i (φ i))) =
      C.diagonalJet k (hβ.slashHom k ∘ a) j u L
        (∏ i ∈ I, E.pullbackProj i (hβ.slashHom (k * j) (φ i))) := by
  induction L generalizing I u with
  | nil =>
    simp [diagonalJet, jetOperator, restrictDiagonal_pullbackProj, ← hβ.slashHom_prod,
      degreeAfterDeriv, mul_assoc, mul_comm j]
  | cons i₀ L ih =>
    -- The factors outside the set `I'` of the listed copies are constants, and on the others the
    -- last word can be applied on the base domain.
    set I' := (i₀ :: L).toFinset
    have split (a) (φ : _ → D.holomorphic) :
        C.diagonalJet k a j u (i₀ :: L) (∏ i ∈ I, E.pullbackProj i (φ i)) = (∏ i ∈ I \ I', φ i) *
          covariantDerivWord k 𝐜.derivation a (E.degreeAfterDeriv I' k j (L.length * m))
            u.head.1 (C.diagonalJet k a j u.tail L (∏ i ∈ I', E.pullbackProj i (φ i))) := by
      have outer : ∏ i ∈ I \ I', E.pullbackProj i (φ i) ∈ C.functionsOfCopies I'ᶜ :=
        prod_mem fun i hi => C.pullbackProj_mem_functionsOfCopies (by simp_all) _
      rw [← Finset.prod_sdiff subset, C.diagonalJet_mul outer,
        C.diagonalJet_cons (prod_mem fun i hi => C.pullbackProj_mem_functionsOfCopies hi _)]
      simp only [map_prod, restrictDiagonal_pullbackProj, I']
    -- There `β` commutes with the word, and by induction with the jet for `L`.
    rw [split, split, ← ih (by simp [I']), ← slashHom_covariantDerivWord hβ pos]
    -- It remains that the slash operator is multiplicative, with weights adding up.
    rw [← hβ.slashHom_prod, ← hβ.slashHom_mul]
    congr 2
    simp only [degreeAfterDeriv, ← Finset.card_sdiff_add_card_eq_card subset, u.head.2,
      List.length_cons, I']
    ring

/-- **Diagonal jets are equivariant.** Let `β` be a real automorphism of `𝒳` and `g = β ⊗ 1` its
action on all copies; write `f ∣ β` for the slash operator (`slashHom`). Then
`(jet_a F) ∣ β = jet_(a ∣ β) (F ∣ g)`, where `jet_a` is the diagonal jet for the coordinates `a`, a
list of `r` copies and words of length `m`. The weights are `k` for the `a i`, `k j` for `F`, and
for the jet `k` times `[F : ℚ] j + r m (dim 𝒳 + 1) k`, as `r m` covariant derivatives are
applied. -/
theorem slashHom_diagonalJet {g} (hg : E.datum.IsRealAut g) (eq : g = tensorOne finProdFinEquiv β) :
    hβ.slashHom (k * E.degreeAfterDeriv .univ k j (L.length * m)) (C.diagonalJet k a j u L F) =
      C.diagonalJet k (hβ.slashHom k ∘ a) j u L (hg.slashHom (k * j) F) := by
  -- The difference of the values at `y` has finite order at `β y`, and is zero on products.
  subst eq
  ext y
  let Λ := (evalAtPoint y).toLinearMap ∘ₗ
    (hβ.slashHom (k * E.degreeAfterDeriv .univ k j (L.length * m)) ∘ₗ C.diagonalJet k a j u L -
      C.diagonalJet k (hβ.slashHom k ∘ a) j u L ∘ₗ hg.slashHom (k * j))
  suffices Λ F = 0 from sub_eq_zero.1 this
  refine E.dual_apply_eq_zero_of_prod_pullbackProj
    (x := E.isMorphism_diagonal.onDomain (hβ.onDomain y)) (M := L.length * m)
    (fun F hF => ?order) (fun φ => ?products) F
  case order =>
    -- Both jets are zero, at `β y` and at `y`.
    have moved :
        hg.slashHom (k * j) F ∈
          E.datum.vanishingIdeal (E.isMorphism_diagonal.onDomain y) (L.length * m + 1) := by
      simpa only [hg.slashHom_mem_vanishingIdeal, IsMorphism.onDomain,
        E.tensorOne_mulVec_diagonalPoint] using hF
    simp [Λ, hβ.slashHom_apply, C.diagonalJet_apply_eq_zero moved,
      C.diagonalJet_apply_eq_zero (y := hβ.onDomain y) hF]
  simp [Λ, E.slashHom_prod_pullbackProj hβ,
    C.slashHom_diagonalJet_prod pos hβ φ (Finset.subset_univ _)]

/-- If the coordinates `a` are forms for `Γ`, the elements of `Γ` commute with diagonal jets. -/
theorem slashHom_coe_diagonalJet {Γ γ} (ha : ∀ p, a p ∈ D.formSpace Γ k) (hγ : γ ∈ Γ) :
    (isRealAut_coe γ).slashHom (k * E.degreeAfterDeriv .univ k j (L.length * m))
        (C.diagonalJet k a j u L F) =
      C.diagonalJet k a j u L ((isRealAut_coe (E.extendAut γ)).slashHom (k * j) F) := by
  have fixed : (isRealAut_coe γ).slashHom k ∘ a = a :=
    funext fun p => (mem_formSpace_iff.1 (ha p)).2 γ hγ
  rw [C.slashHom_diagonalJet pos _ (isRealAut_coe (E.extendAut γ))
    (map_tensorOne Int.cast_zero), fixed]

/-- **Diagonal jets of forms are forms.** Let the `a p` be forms of weight `k > 0` and level `M` on
`𝒳`, and let `F` be a form of weight `k j` and level `M` on the power of `𝒳`. Its diagonal jets for
a list of `r` copies and words of length `m` are forms of level `M` on `𝒳`, of weight
`k ([E.F : ℚ] j + r m (dim 𝒳 + 1) k)`. -/
theorem diagonalJet_mem_formSpace {M} (ha : ∀ p, a p ∈ D.formSpace (D.congruenceSubgroup M) k)
    (hF : F ∈ E.datum.formSpace (E.datum.congruenceSubgroup M) (k * j)) :
    C.diagonalJet k a j u L F ∈
      D.formSpace (D.congruenceSubgroup M) (k * E.degreeAfterDeriv .univ k j (L.length * m)) := by
  obtain ⟨growth, fixed⟩ := mem_formSpace_iff.1 hF
  have coordinates (p) : a p ∈ D.moderateGrowthToHolomorphic.range := (mem_formSpace_iff.1 (ha p)).1
  refine mem_formSpace_iff.2 ⟨C.diagonalJet_mem_range coordinates growth, fun γ hγ ↦ ?_⟩
  rw [C.slashHom_coe_diagonalJet pos ha hγ, fixed _ (E.extendAut_mem_congruenceSubgroup hγ)]

end ProductChart

end HermitianDatum.WeilRestriction
