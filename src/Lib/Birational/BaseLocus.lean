import Lib.Birational.Canonical
import Lib.Cartier.Degree
import Lib.Elimination.Variety.Component
import Lib.Elimination.Root.PrimitiveElement
import Lib.Field.LinearDisjointness.BaseChange
import Lib.Pluricanonical.GeneralType
import Lib.Polynomial.Derivative.Coefficients

/-!
# A subvariety of bounded degree that is a component of a base locus

This file covers a hypersurface by subvarieties of bounded degree, each a component of the common
zeros (base locus) of polynomials that vanish on it to an order far above their degree. They stand
in for log canonical centres in the proof of effective bigness in `Lib.Birational.Effective`.

Let `M = k(w)` be the function field of the hypersurface, in characteristic zero. A family of
subvarieties with parameters in `M` is given by the generic point `y` of its general member, with
coordinates in a field `Y ⊇ M` (`SubvarietyFamily`). A polynomial over `M` has order `a` at `y` if
its value at `y` vanishes to order `a` when the parameters in its coefficients move and `y` stays
fixed (`polynomialsOfOrder`). All bounds are terms `σ s` of one fast growing sequence of integers
`σ`. That `y` has equations of degree at most `σ s` is short for `IsSmallFamily`: its coordinates
are roots of polynomials of size `σ s` over `M` and at most `σ.dim s` free parameters.

The main result is `exists_isBaseLocusComponent`. There the parameters move over any field of
constants `K ⊆ M` over which all coordinates of `y` but one are a transcendence basis. Counting
conditions gives a nonzero polynomial of high order. A component of the base locus through `y` lies
in the hypersurface, by differentiation, and has bounded degree, by Bézout's theorem. Replace `y` by
it until the dimension stops growing. Finally, if `Y` is algebraic over `K[y]`, an infinitesimal
displacement of a parameter is, up to a unit, the value of an equation of `y`, so the diagonal is an
associated prime of the base locus (`exists_ne_zero_and_displacement_mul_eq_zero`).

Reference: Ein, Küchle, Lazarsfeld, Local positivity of ample line bundles, 1995, Prop 2.3 and §3.
-/

open IntermediateField hiding map
open Cartier Derivation Module MvPolynomial RingHom Set Size
open Submodule hiding map
open TensorProduct hiding map
open IsScalarTower (toAlgHom)
open Algebra.TensorProduct (includeRight)

variable {k K M Y ρ ν : Type} [Field k] [Field K] [Field M] [Field Y] [Algebra k M]
    {σ : GrowthScale} {s a b m : ℕ}

namespace FunctionField

/-! ### Polynomials of high order -/

section Members

variable [Algebra K M] [Algebra K Y] [Algebra M Y] [IsScalarTower K M Y] {y : ν → Y}

/-- **Taylor's formula.** Let `K` have characteristic zero.
Let `g` be a second map over `K` from `M` to an `M`-algebra `Q` that
agrees with the first modulo an ideal whose `(b + 1)`-st power is zero. Its values are polynomials
over `M` of degree at most `b` in the displacements `g tᵢ - tᵢ` of a transcendence basis `t`. -/
theorem apply_mem_affineForms_pow [CharZero K] {t : ρ → M} (ht : IsTranscendenceBasis K t)
    {Q : Type} [CommRing Q] [Algebra K Q] [Algebra M Q] [IsScalarTower K M Q] (g : M →ₐ[K] Q)
    {𝔫 : Ideal Q} (nilpotent : 𝔫 ^ (b + 1) = ⊥) (close : ∀ c, g c - algebraMap M Q c ∈ 𝔫) (c : M) :
    g c ∈ affineForms M (range fun i ↦ g (t i) - algebraMap M Q (t i)) ^ b := by
  -- Let `D` be spanned by all displacements `d c`, and `T` by the `d tᵢ`. Modulo `D²` the map `d`
  -- is a derivation, so its values are combinations of the `d tᵢ`.
  let d (c) := g c - algebraMap M Q c
  let D := span M (range d)
  let T := span M (range (d ∘ t))
  have mem (c) : d c ∈ D := subset_span ⟨c, rfl⟩
  have leibniz (c c') : d (c * c') - (c • d c' + c' • d c) = d c * d c' := by
    simp only [d, map_mul, Algebra.smul_def]
    ring
  have first : D ≤ T ⊔ D * D := span_le.2 <| range_subset_iff.2 <|
    KaehlerDifferential.apply_mem_of_leibniz ht.span_range_kaehlerDifferential_eq_top (.id M)
      (stable := fun _ _ ↦ smul_mem _ _) (add := by simp [d, add_sub_add_comm])
      (leibniz := fun c c' ↦ mem_sup_right (leibniz c c' ▸ mul_mem_mul (mem c) (mem c')))
      (const_mem := by simp [d, ← IsScalarTower.algebraMap_apply])
      (coord_mem := fun i ↦ mem_sup_left (subset_span ⟨i, rfl⟩))
  have power (n) : D ^ n ≤ T ^ n ⊔ D ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc D ^ n * D ≤ T ^ n * T ⊔ T ^ n * (D * D) ⊔ D ^ (n + 1) * D := by
            grw [ih, Submodule.sup_mul, ← Submodule.mul_sup, ← first]
        _ ≤ T ^ n * T ⊔ D ^ n * (D * D) ⊔ D ^ (n + 1) * D := by
            gcongr
            exact span_mono (range_comp_subset_range ..)
        _ = _ := by simp [pow_succ, mul_assoc]
  -- So the remainder of the expansion to degree `n` can be expanded further. It ends at degree `b`.
  let H := affineForms M (range (d ∘ t))
  have expansion (n) : 1 ⊔ D ≤ H ^ n ⊔ D ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      grw [ih, power (n + 1), show T ≤ H from span_mono (subset_insert ..),
        affineForms_pow_mono subset_rfl n.le_succ, ← sup_assoc, sup_idem]
  have remainder : D ^ (b + 1) ≤ ⊥ := by
    grw [show D ≤ 𝔫.restrictScalars M from span_le.2 (range_subset_iff.2 close),
      ← restrictScalars_pow b.succ_ne_zero, nilpotent, restrictScalars_bot]
  simpa [d, le_bot_iff.1 remainder] using! expansion b (add_mem_sup (algebraMap_mem c) (mem c))

variable (K M Y) in
/-- Restriction to the diagonal: the multiplication map `c ⊗ u ↦ c u` on `M ⊗[K] Y`. Its kernel is
the ideal of the graph of `Spec Y → Spec M` in the product over `K`, which we call the diagonal. -/
noncomputable abbrev toDiagonal : M ⊗[K] Y →ₐ[M] Y := AlgHom.liftEquiv K M Y Y (.id K Y)

variable (K Y) in
/-- The *displacement* `c ⊗ 1 - 1 ⊗ c` of a parameter `c ∈ M`: the difference of its values at the
two factors of the product. It vanishes on the diagonal. -/
noncomputable abbrev displacement (c : M) : M ⊗[K] Y := c ⊗ₜ 1 - 1 ⊗ₜ algebraMap M Y c

/-- The elements whose displacement lies in a given ideal form a field over `K`. -/
theorem exists_mem_iff_displacement_mem (J : Ideal (M ⊗[K] Y)) :
    ∃ F : IntermediateField K M, ∀ {c}, c ∈ F ↔ displacement K Y c ∈ J :=
  -- It is the field where the embeddings into the two factors agree modulo `J`.
  let left := (Ideal.Quotient.mkₐ K J).comp (toAlgHom K M _)
  let right := (Ideal.Quotient.mkₐ K J).comp (includeRight.comp (toAlgHom K M Y))
  ⟨(left.toRingHom.eqLocusField right).toIntermediateField
    fun u ↦ (left.commutes u).trans (right.commutes u).symm, Ideal.Quotient.eq⟩

/-- If `M = K(X)`, the displacements of the `X l` generate the ideal of the diagonal. -/
theorem ker_toDiagonal_eq_span {X : ν → M} (generators : adjoin K (range X) = ⊤) :
    ker (toDiagonal K M Y) = Ideal.span (range fun l ↦ displacement K Y (X l)) := by
  -- All displacements lie in the ideal `J` that those of the `X l` generate.
  set J := Ideal.span (range fun l ↦ displacement K Y (X l))
  have mem (l) : displacement K Y (X l) ∈ J := Ideal.subset_span ⟨l, rfl⟩
  obtain ⟨F, mem_F⟩ := exists_mem_iff_displacement_mem J
  have all : F = ⊤ := eq_top_mono (by simpa [range_subset_iff, mem_F]) generators
  have close (b) : b - 1 ⊗ₜ toDiagonal K M Y b ∈ J := by
    induction b with
    | tmul c u =>
      simpa [sub_mul, Algebra.smul_def] using J.mul_mem_right (1 ⊗ₜ u) (mem_F.1 (all.ge mem_top))
    | add b b' hb hb' => simpa only [map_add, tmul_add, add_sub_add_comm] using add_mem hb hb'
  exact le_antisymm (fun b zero ↦ by simpa [mem_ker.1 zero] using close b)
    (Ideal.span_le.2 (range_subset_iff.2 fun l ↦ by simp [displacement, Algebra.smul_def]))

variable (K M) in
/-- The value in `M ⊗[K] Y` of a polynomial over `M`, with the coefficients in the first factor and
the point `y` in the second. It lets the coefficients move while the point stays fixed. -/
noncomputable abbrev aevalTmul (y : ν → Y) : MvPolynomial ν M →ₐ[M] M ⊗[K] Y :=
  aeval fun i ↦ 1 ⊗ₜ y i

/-- On the diagonal, the value of a polynomial is its value at `y`. -/
theorem toDiagonal_aevalTmul (P : MvPolynomial ν M) :
    toDiagonal K M Y (aevalTmul K M y P) = aeval y P := by
  simp [comp_aeval_apply]

variable (K M) in
/-- The polynomials over `M` of degree at most `m` and order at least `a` at `y`: with coefficients
in the first factor of `M ⊗[K] Y` and `y` in the second, the value lies in the `a`-th power of the
ideal of the diagonal. For example, for `M = Y = K(t)` and `y = t`, the polynomial `(X - t) ^ a` has
order `a`. -/
def polynomialsOfOrder (y : ν → Y) (m a : ℕ) : Set (MvPolynomial ν M) :=
  {P | P.totalDegree ≤ m ∧ aevalTmul K M y P ∈ ker (toDiagonal K M Y) ^ a}

/-- **Counting conditions.** Let `K` have characteristic zero.
Let `y` be a point with coordinates in a field `Y ⊇ M`. Let `q` be the
transcendence degree of `M / K`, and `h` the dimension over `M` of the functions with at most `m`
times the poles of `y`. If `(b + 1) ^ q * h` is less than the number of monomials of degree at most
`m`, then some nonzero polynomial over `M` of degree at most `m` vanishes at `y` to order at least
`b + 1` as its coefficients move over `K` (`polynomialsOfOrder`). -/
theorem exists_mem_polynomialsOfOrder_ne_zero [CharZero K] [Fintype ρ] [Fintype ν] {t : ρ → M}
    (ht : IsTranscendenceBasis K t) [Module.Finite M (polesLE M y m)]
    (few : (b + 1) ^ Fintype.card ρ * finrank M (polesLE M y m) <
      (m + Fintype.card ν).choose (Fintype.card ν)) :
      ∃ P ∈ polynomialsOfOrder K M y m (b + 1), P ≠ 0 := by
  -- Work modulo the `(b + 1)`-st power of the ideal `I` of the diagonal. There the values of the
  -- polynomials of degree at most `m` lie in the product of two spaces: `J`, the polynomials of
  -- degree at most `b` in the `1 ⊗ tᵢ - tᵢ ⊗ 1`, and `E`, spanned by a basis `e` of the given space
  -- `W`. The space of polynomials has larger dimension, so some nonzero polynomial has value zero.
  set W := polesLE M y m
  let e := finBasis M W
  let I := ker (toDiagonal K M Y)
  let jet := Ideal.Quotient.mkₐ M (I ^ (b + 1))
  let ψ : Y →ₐ[K] _ := (jet.restrictScalars K).comp includeRight
  let g := ψ.comp (toAlgHom K M Y)
  let J := affineForms M (range fun i ↦ g (t i) - algebraMap M _ (t i)) ^ b
  let E := span M (range fun l ↦ ψ (e l))
  -- By Taylor's formula `J` contains the image of `1 ⊗ M`, so `J E` contains that of `1 ⊗ W`.
  have nilpotent : I.map jet ^ (b + 1) = ⊥ := (I.map_pow ..).symm.trans (Ideal.map_quotient_self _)
  have taylor : ∀ c, g c ∈ J := apply_mem_affineForms_pow ht g nilpotent fun c ↦
    Ideal.mem_map_of_mem jet (x := 1 ⊗ₜ algebraMap M Y c - c ⊗ₜ 1) (by simp [I, Algebra.smul_def])
  have value (w : W) : ψ w ∈ J * E := by
    rw [← e.sum_repr w]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def, map_sum, map_mul]
    exact sum_mem fun l _ ↦ mul_mem_mul (taylor _) (subset_span ⟨l, rfl⟩)
  -- The value of a monomial is `1 ⊗ w` with `w ∈ W`.
  let U := restrictTotalDegree ν M m
  let Φ := (jet.comp (aevalTmul K M y)).toLinearMap
  have monomials : U ≤ (J * E).comap Φ := by
    refine (restrictSupport_eq_span ..).trans_le (span_le.2 (forall_mem_image.2 fun α degree ↦ ?_))
    have mem : aeval y (monomial α (1 : M)) ∈ W :=
      aeval_mem_polesLE ((totalDegree_monomial_le ..).trans degree)
    simpa [Φ, ψ, aeval_monomial, Finsupp.prod_fintype, ← Algebra.TensorProduct.one_def]
      using value ⟨_, mem⟩
  -- If only zero has order `b + 1`, the polynomials embed in `J E`. Compare the dimensions.
  contrapose! few with zero
  have injective : Function.Injective (Φ.restrict (q := J * E) monomials) :=
    (injective_iff_map_eq_zero _).2 fun P hP ↦ Subtype.ext <|
      zero P ⟨(mem_restrictTotalDegree ..).1 P.2, Ideal.Quotient.eq_zero_iff_mem.1 congr($hP.1)⟩
  rw [← Nat.cast_le (α := Cardinal)]
  calc _ = Module.rank M U := by rw [← finrank_eq_rank, finrank_restrictTotalDegree]
    _ ≤ Module.rank M ↥(J * E) := LinearMap.rank_le_of_injective _ injective
    _ ≤ Module.rank M J * Module.rank M E := rank_mul_le ..
    _ ≤ ((b + 1) ^ Fintype.card ρ * finrank M W : ℕ) := by
      grw [rank_affineForms_pow_le, rank_span_le, Cardinal.mk_range_le, Cardinal.mk_fin,
        Nat.cast_mul]

/-- **Differentiation lemma.** Applying a derivation of `M / K` to the coefficients of a polynomial
of order `a + 1` at `y` gives one of order `a`, with the same bound on the degree. -/
theorem onCoeffs_mem_polynomialsOfOrder (δ : Derivation K M M) {P : MvPolynomial ν M}
    (hP : P ∈ polynomialsOfOrder K M y m (a + 1)) :
    δ.onCoeffs P ∈ polynomialsOfOrder K M y m a := by
  -- On values it acts as the derivation `D = δ ⊗ 1`.
  let D : Derivation K (M ⊗[K] Y) (M ⊗[K] Y) :=
    .mk' (δ.toLinearMap.rTensor Y) fun u u' ↦ by
      induction u with
      | add _ _ hu hv => simp only [add_mul, map_add, hu, hv, add_smul, smul_add, add_add_add_comm]
      | tmul c u =>
        induction u' <;> simp_all [mul_add, add_mul, add_tmul, mul_comm u, add_add_add_comm]
  have commutes (P) : aevalTmul K M y (δ.onCoeffs P) = D (aevalTmul K M y P) := by
    have point (i) : D (1 ⊗ₜ y i) = 0 := by simp [D]
    have parameter (c) : D (c ⊗ₜ 1) = δ c ⊗ₜ 1 := by simp [D]
    induction P using MvPolynomial.induction_on <;> simp_all
  have subset : support (δ.onCoeffs P) ⊆ P.support := fun α ↦ by simpa using ne_zero_of_map
  exact ⟨(totalDegree_le_of_support_subset subset).trans hP.1,
    commutes P ▸ D.apply_mem_pow _ a hP.2⟩

/-- In characteristic zero let `M / K` be finitely generated, and let `y` be algebraically
independent over `K`. Let `N 0, N 1, …` be sets of polynomials over `M` that vanish at `y`, such
that derivations of `M / K`, applied to the coefficients, take `N (n + 1)` into `N n`. Then a member
of `N b` of degree less than `b` is zero. -/
theorem eq_zero_of_algebraicIndependent [CharZero K] [Fintype ν]
    (fg : Algebra.EssFiniteType K M) (free : AlgebraicIndependent K y)
    {N : ℕ → Set (MvPolynomial ν M)} (root : ∀ n, ∀ P ∈ N n, aeval y P = 0)
    (moves : ∀ n (δ : Derivation K M M), MapsTo δ.onCoeffs (N (n + 1)) (N n))
    {P : MvPolynomial ν M} (hP : P ∈ N b) (degree : P.totalDegree < b) : P = 0 := by
  -- Extend `∂/∂yᵢ` to a derivation `D` of `Y`, and differentiate the equations.
  classical
  obtain ⟨_, t, ht⟩ := exists_isTranscendenceBasis_fin fg
  let δ := partials K t
  have differentiate (i) {P : MvPolynomial ν M} (root : aeval y P = 0) (moving : ∀ l,
    aeval y ((δ l).onCoeffs P) = 0) :
      aeval y (pderiv i P) = 0 := by
    obtain ⟨D, dual⟩ := Derivation.exists_apply_eq_of_algebraicIndependent free (Pi.single i 1)
    have chain_rule : D (aeval y P) = ∑ l,
        aeval y ((δ l).onCoeffs P) * D (algebraMap M Y (t l)) + derivAlong y (D ∘ y) P :=
      D.apply_aeval_eq_sum_add_derivAlong δ _ (ht.apply_eq_sum_smul (D.compAlgebraMap M)) y P
    simpa [root, moving, derivAlong_apply, dual, Pi.single_apply] using chain_rule.symm
  -- So the partial derivatives of the members of the `N (n + 1)` form sets of the same kind. By
  -- induction `P` is constant.
  have : CharZero M := Algebra.charZero_of_charZero K M
  induction b generalizing N P with
  | zero => omega
  | succ b ih =>
    have constant (i) : pderiv i P = 0 := by
      let N' (n) := pderiv i '' N (n + 1)
      have root' (n) : ∀ Q ∈ N' n, aeval y Q = 0 := forall_mem_image.2 fun Q hQ ↦
        differentiate i (root _ Q hQ) fun l ↦ root n _ (moves n (δ l) hQ)
      have moves' (n) (δ : Derivation K M M) : MapsTo δ.onCoeffs (N' (n + 1)) (N' n) := by
        rintro _ ⟨Q, hQ, rfl⟩
        exact ⟨_, moves _ δ hQ, ext _ _ (by simp [coeff_pderiv, mul_comm])⟩
      exact by_contra fun ne ↦
        ne (ih root' moves' ⟨P, hP, rfl⟩ (by linarith [totalDegree_pderiv_lt ne]))
    have value := root _ P hP
    rw [eq_C_of_pderiv_eq_zero constant] at value ⊢
    simpa using value

/-- A polynomial of positive order at `y` vanishes at `y`. -/
theorem aeval_eq_zero_of_mem_polynomialsOfOrder (ha : 0 < a) {P : MvPolynomial ν M}
    (hP : P ∈ polynomialsOfOrder K M y m a) : aeval y P = 0 :=
  (toDiagonal_aevalTmul P).symm.trans (Ideal.pow_le_self ha.ne' hP.2)

variable (K M) in
/-- The point `y` is generic over `M` on a component of a base locus: of the common zeros of the
polynomials of degree at most some `m` that vanish at `y` to positive order `A * m`. The order is
measured as the coefficients move while `K ⊆ M` stays constant. For large `A` this imitates a log
canonical centre. -/
def IsBaseLocusComponent (y : ν → Y) (A : ℕ) : Prop := ∃ m, 0 < A * m ∧
  ker (aeval y) ∈ (Ideal.span (polynomialsOfOrder K M y m (A * m))).minimalPrimes

end Members

/-! ### A small family that is a component of its base locus -/

section Family

variable {ι : Type} {w : Option ι → M}

variable (k w) in
/-- A family of subvarieties, with parameters in `M`, of the variety over `k` with the generic point
`w`. It is given by an embedding `j` of `M` in the function field `Y` of the general member, whose
generic point over `M` is `y = j ∘ w`. For `Y = M` and the identity it is the family of points. -/
structure SubvarietyFamily where
  /-- The function field of the general member. -/
  Y : Type
  [field : Field Y] [algebra : Algebra k Y] [parameters : Algebra M Y] [tower : IsScalarTower k M Y]
  /-- The restriction of functions on the variety to the general member. -/
  j : M →ₐ[k] Y
  /-- The coordinates of `y` generate `Y` over the parameter field `M`. -/
  adjoin_eq_top : adjoin M (range (j ∘ w)) = ⊤

attribute [instance] SubvarietyFamily.field SubvarietyFamily.algebra SubvarietyFamily.parameters
  SubvarietyFamily.tower

variable [CharZero k] [Algebra.EssFiniteType k M] [Fintype ι] (hσ : σ.Absorbs id)
  {Φ : SubvarietyFamily k w} (card : Fintype.card ι < σ.dim s)
  (small : IsSmallFamily σ s (univ : Set M) (range (Φ.j ∘ w))) {K : IntermediateField k M}
  (hy : IsTranscendenceBasis K (Φ.j ∘ w ∘ some))
include hσ card small hy

/-- **A polynomial of bounded degree and high order.** Let `σ` be a fast growing sequence of bounds.
Let the generic point `y` of the general member of the family `Φ` have at most `σ.dim s`
coordinates and equations over `M` of degree at most `σ s`, and let all its coordinates but one be
a transcendence basis over `K`. Then for some `m > 0`, bounded by 38 further terms of `σ`, a
nonzero polynomial of degree at most `m` has order more than `σ s * m + m` at `y`
(`polynomialsOfOrder`). -/
theorem exists_mem_polynomialsOfOrder_of_isSmallFamily : ∃ m ∈ Ioc 0 (σ (s + 38)),
    ∃ P ∈ polynomialsOfOrder K M (Φ.j ∘ w) m (σ s * m + m + 1), P ≠ 0 := by
  -- A transcendence basis `t` of `M / K` and the free parameters `u` of `y` over `M` have at most
  -- `n` elements in all.
  set y := Φ.j ∘ w
  set n := Fintype.card ι
  obtain ⟨q, t, ht : IsTranscendenceBasis K t⟩ :=
    exists_isTranscendenceBasis_fin (k := K) (.of_comp k K M)
  obtain ⟨r, u, free, -, roots⟩ := small.exists_parameters
  have dim : r + q ≤ n := by
    have independent := (ht.1.sumElim_comp free).cardinalMk_le_trdeg
    simpa [hy.trdeg_eq_fintypeCard, ← Nat.cast_add] using independent
  -- There are at least `(m + 1) ^ (n + 1) / (n + 1)!` monomials of degree at most `m`. The order
  -- `a + m + 1` imposes at most `D (A (m + 1)) ^ n` conditions, so for `m = (n + 1)! D A ^ n` some
  -- polynomial `P ≠ 0` has this order.
  let D := σ (s + 16)
  let A := σ s + 1
  let m := (n + 1).factorial * D * A ^ n
  let a := σ s * m
  have m_pos : 0 < m := by positivity [σ.one_le (s + 16)]
  have degree : m ≤ σ (s + 38) := by
    unfold m A D
    small
  have order : a + m + 1 ≤ A * (m + 1) := by grind
  have := Algebra.charZero_of_charZero k M
  replace roots := range_subset_iff.1 roots
  obtain ⟨_, values : finrank M (polesLE M y m) ≤ D * (m + 1) ^ Fintype.card (Fin r)⟩ :=
    finrank_polesLE_le_of_mem_smallPolyRoots Φ.adjoin_eq_top (by simpa) roots free m
  have count := calc (n + 1).factorial * ((a + m + 1) ^ q * (D * (m + 1) ^ r))
    _ ≤ (n + 1).factorial * ((A * (m + 1)) ^ q * (D * (A * (m + 1)) ^ r)) := by
      gcongr; omega
    _ ≤ m * (m + 1) ^ n := by
      grw [mul_left_comm _ D, ← pow_add, add_comm q, dim, mul_pow, ← mul_assoc, ← mul_assoc]
    _ < (m + 1) ^ (n + 1) := by simp [pow_succ']
    _ ≤ (n + 1).factorial * (m + (n + 1)).choose (n + 1) := by
      grw [Nat.pow_succ_le_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose]
  refine ⟨m, ⟨m_pos, degree⟩, exists_mem_polynomialsOfOrder_ne_zero ht ?_⟩
  grw [values]
  simpa using Nat.lt_of_mul_lt_mul_left count

variable (top : adjoin k (range w) = ⊤)
include top

/-- **A small family of greatest dimension is a component of a base locus.** Let `M = k(w)` be the
function field of a hypersurface, with at most `σ.dim s` coordinates. Let the general member of the
family `Φ` have equations of degree at most `σ s`, and let no family with equations of degree at
most `σ (s + 50)` have members of larger dimension. Let all coordinates of its generic point but one
be a transcendence basis over the constants `K`. Then the member is a component of the common zeros
of polynomials whose order is `σ s` times their degree. Of the 50 further terms of `σ`, 40 bound
this degree and 10 are for Bézout's theorem. -/
theorem isBaseLocusComponent_of_forall_pointDim_le
    (greatest : ∀ Ψ : SubvarietyFamily k w,
      IsSmallFamily σ (s + 50) (univ : Set M) (range (Ψ.j ∘ w)) →
        pointDim M (Ψ.j ∘ w) ≤ pointDim M (Φ.j ∘ w)) :
    IsBaseLocusComponent K M (Φ.j ∘ w) (σ s) := by
  -- Choose a polynomial `P ≠ 0` of degree `m` and order more than `a + m`.
  obtain ⟨m, ⟨m_pos, degree⟩, P, hP, ne⟩ :=
    exists_mem_polynomialsOfOrder_of_isSmallFamily hσ card small hy
  set y := Φ.j ∘ w
  set n := Fintype.card ι
  set a := σ s * m
  -- Let `y'` be the generic point of a component through `y` of the zeros of order `a`.
  have a_pos : 0 < a := by positivity [σ.one_le s]
  have := ker_isPrime (aeval (R := M) y)
  obtain ⟨𝔮, minimal, specializes⟩ :=
    (Ideal.span (polynomialsOfOrder K M y m a)).exists_minimalPrimes_le (J := ker (aeval y))
      (Ideal.span_le.2 fun _ ↦ aeval_eq_zero_of_mem_polynomialsOfOrder a_pos)
  have := minimal.isPrime
  obtain ⟨Y', _, _, y', top', rfl⟩ := 𝔮.exists_ker_aeval_eq
  replace specializes : SpecializesOver M y' y := specializes
  -- It is algebraically dependent over `K`, so it has the dimension of `y` over `K`.
  have root (b Q) (hQ : Q ∈ polynomialsOfOrder K M y m (a + b)) : aeval y' Q = 0 :=
    minimal.le (Ideal.subset_span ⟨hQ.1, Ideal.pow_le_pow_right le_self_add hQ.2⟩)
  have dependent (free : AlgebraicIndependent K y') : False :=
    ne (eq_zero_of_algebraicIndependent (.of_comp k K M) free root
      (fun _ δ _ ↦ onCoeffs_mem_polynomialsOfOrder δ) hP (Nat.lt_succ_of_le hP.1))
  have upper : pointDim K y' ≤ n := by
    refine pointDim_le_iff_forall_not_algebraicIndependent.2 fun e free ↦ dependent ?_
    have bijective :=
      (Fintype.bijective_iff_injective_and_card e).2 ⟨free.injective.of_comp, by simp [n]⟩
    exact (algebraicIndependent_equiv (.ofBijective e bijective)).1 free
  have lower : n ≤ pointDim K y := hy.1.card_le_pointDim (x := y)
  have same : SpecializesOver K y y' :=
    (specializes.restrictScalars K).symm_of_pointDim_le (upper.trans lower)
  -- So it has the equations of `w` over `k`, and is a family too, given by an embedding `j'`.
  algebraize [(algebraMap M Y').comp (algebraMap k M)]
  have forth : SpecializesOver k w y' :=
    (SpecializesOver.algHom_comp w Φ.j).trans (same.restrictScalars k)
  have back : SpecializesOver k y' w :=
    (specializes.restrictScalars k).trans (.of_injective w Φ.j Φ.j.injective)
  obtain ⟨j', rfl : j' ∘ w = y'⟩ := forth.exists_algHom_comp_eq back top
  -- It is small by Bézout's theorem. So it is no larger than the given family, and is the same.
  have small' : IsSmallFamily σ (s + 50) (univ : Set M) (range (j' ∘ w)) := by
    refine isSmallFamily_of_mem_minimalPrimes (s := s + 40) (by small) (fun Q hQ ↦ ?_) minimal
    exact mem_smallPolysOver_univ (by small) (hQ.1.trans degree)
  have eq : ker (aeval (j' ∘ w)) = ker (aeval (R := M) y) :=
    le_antisymm specializes (specializes.symm_of_pointDim_le (greatest ⟨Y', j', top'⟩ small'))
  exact ⟨m, a_pos, by rwa [← eq]⟩

omit card small hy in
/-- **Some subvariety of bounded degree is a component of a base locus.** Let `M = k(w)` be the
function field of a hypersurface of dimension `n`, and fix any `g`. There is a family `Φ` of
subvarieties of the hypersurface with parameters in `M` whose general member has equations of degree
at most `σ r` (in the sense of `IsSmallFamily`)
and is a component of the common zeros of polynomials whose order is `σ (r + g)` times
their degree. The order is measured over any field `K` of constants over which all coordinates of
the generic point but one are a transcendence basis. Each passage to a larger component costs
`g + 50` terms of `σ`, so `r - n` is at most `g + 50` times the number of coordinates. -/
theorem exists_isBaseLocusComponent (g : ℕ) :
    ∃ r ∈ Icc (Fintype.card ι) (Fintype.card ι + (g + 50) * Fintype.card (Option ι)),
      ∃ Φ : SubvarietyFamily k w, IsSmallFamily σ r (univ : Set M) (range (Φ.j ∘ w)) ∧
        ∀ K : IntermediateField k M, IsTranscendenceBasis K (Φ.j ∘ w ∘ some) →
          IsBaseLocusComponent K M (Φ.j ∘ w) (σ (r + g)) := by
  set s := Fintype.card ι
  have card : s < σ.dim s := σ.le_dim_of_le_add_two (by omega)
  -- Take the last `d` for which there is a small family of dimension at least `d`.
  let Reached (d : ℕ) := ∃ Φ : SubvarietyFamily k w,
    IsSmallFamily σ (s + (g + 50) * d) (univ : Set M) (range (Φ.j ∘ w)) ∧
      d ≤ pointDim M (Φ.j ∘ w)
  have point : IsSmallFamily σ s (univ : Set M) (range (AlgHom.id k M ∘ w)) :=
    .of_algebraicIndependent (u := Empty.elim) algebraicIndependent_empty_type zero_le
      (finite_range _) (by small) fun _ _ ↦ mem_smallPolyRoots_of_mem (by simp)
  have start : Reached 0 := ⟨⟨M, _, Subsingleton.elim ..⟩, point, zero_le⟩
  have bound {d} : Reached d → d ≤ Fintype.card (Option ι) :=
    fun ⟨_, _, dimension⟩ ↦ dimension.trans (pointDim_le_fintypeCard _)
  obtain ⟨d, reached, last⟩ := BddAbove.exists_isGreatest_of_nonempty (S := {d | Reached d})
    ⟨_, fun _ ↦ bound⟩ ⟨0, start⟩
  refine ⟨s + (g + 50) * d, ⟨le_self_add, by grw [bound reached]⟩, ?_⟩
  obtain ⟨Φ, small, dimension⟩ := reached
  -- As `d` is the last, no family of the next size is larger.
  refine ⟨Φ, small, fun K hy ↦ isBaseLocusComponent_of_forall_pointDim_le hσ
    (card.trans_le (σ.dim_mono (by omega))) (small.mono le_self_add le_rfl le_rfl) hy top
    fun Ψ small' ↦ .trans ?_ dimension⟩
  by_contra! larger
  have next : Reached (d + 1) := ⟨Ψ, by simpa only [mul_add_one, add_assoc] using small', larger⟩
  exact d.not_succ_le_self (last next)

end Family

/-! ### The diagonal as an associated prime -/

variable [Algebra K M] [Algebra K Y] [Algebra M Y] [IsScalarTower K M Y] [CharZero K] {y : ν → Y}
  (algebraic : Algebra.IsAlgebraic (Algebra.adjoin K (range y)) Y)
include algebraic

/-- In characteristic zero let `Y` be algebraic over `K[y]`.
Near the diagonal of `M ⊗[K] Y`, each displacement
`c ⊗ 1 - 1 ⊗ c` is, up to a unit `u`, the value at `1 ⊗ y` of a polynomial over `M`. -/
theorem exists_aeval_eq_mul_sub (c : M) :
    ∃ (ξ : MvPolynomial ν M) (u : M ⊗[K] Y), toDiagonal K M Y u ≠ 0 ∧
      aevalTmul K M y ξ = u * displacement K Y c := by
  -- In `Y`, the element `c` is a simple root of a polynomial `P` over `A = K[y]`.
  have : CharZero Y := Algebra.charZero_of_charZero K Y
  set A := Algebra.adjoin K (range y)
  set c₀ := algebraMap M Y c
  obtain ⟨P₀, ne, root₀⟩ := algebraic.isAlgebraic c₀
  obtain ⟨P, -, root, simple⟩ := P₀.exists_aeval_derivative_ne_zero ne root₀
  -- Put the coefficients on the right. The value at `c ⊗ 1` is a polynomial in `1 ⊗ y` over `M`.
  let i := (includeRight (R := K) (A := M) (B := Y)).toRingHom.comp (algebraMap A Y)
  let B := (aevalTmul K M y).range
  have coefficients : A ≤ (B.restrictScalars K).comap includeRight :=
    Algebra.adjoin_le (range_subset_iff.2 fun i ↦ ⟨X i, aeval_X ..⟩)
  obtain ⟨ξ, hξ : aevalTmul K M y ξ = _⟩ : (P.map i).eval (c ⊗ₜ 1) ∈ B := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    exact B.sum_mem fun j _ ↦
      B.mul_mem (coefficients (P.coeff j).2) (pow_mem (B.algebraMap_mem c) j)
  -- By Taylor's formula at `1 ⊗ c` it is `(1 ⊗ P'(c) + e d) d`, for the displacement `d`.
  set d := displacement K Y c
  have value (R : Polynomial A) : (R.map i).eval (1 ⊗ₜ c₀) = 1 ⊗ₜ R.aeval c₀ :=
    (Polynomial.eval_map ..).trans (Polynomial.hom_eval₂ ..).symm
  obtain ⟨e, taylor⟩ := (P.map i).binomExpansion (1 ⊗ₜ c₀) d
  refine ⟨ξ, 1 ⊗ₜ P.derivative.aeval c₀ + e * d, by simpa [d, c₀, Algebra.smul_def], ?_⟩
  simpa [hξ, d, c₀, value, root, add_mul, sq, mul_assoc] using taylor

/-- **The diagonal is an associated prime.** Let `K` have characteristic zero.
Let `y` be generic on a component of the common zeros
of a set `S` of polynomials, and let `Y` be algebraic over `K[y]`. Let `f` map `M ⊗[K] Y` to a ring
so that what does not vanish on the diagonal becomes a unit. If the values of `S` annihilate
`x ≠ 0`, then the product of `x` and the value of some polynomial `Q` is not zero and is annihilated
by all displacements `c ⊗ 1 - 1 ⊗ c`. -/
theorem exists_ne_zero_and_displacement_mul_eq_zero [Finite ν] {S : Set (MvPolynomial ν M)}
    (minimal : ker (aeval y) ∈ (Ideal.span S).minimalPrimes) {A : Type} [CommRing A]
    (f : M ⊗[K] Y →+* A) (unit : ∀ u, toDiagonal K M Y u ≠ 0 → IsUnit (f u)) {x : A}
    (ne : x ≠ 0) (values : ∀ P ∈ S, f (aevalTmul K M y P) * x = 0) :
    ∃ Q, f (aevalTmul K M y Q) * x ≠ 0 ∧
      ∀ c : M, f (displacement K Y c) * (f (aevalTmul K M y Q) * x) = 0 := by
  -- The ideal `I` of the polynomials that annihilate `x` lies in that of `y`, which is minimal over
  -- it. A minimal prime is associated: it is the annihilator of `Q x` for some `Q`.
  set φ := aevalTmul K M y
  let I := (Ideal.comap f (LinearMap.mulRight A x).ker).comap φ
  have le : I ≤ ker (aeval y) := fun P (mem : f (φ P) * x = 0) ↦ by_contra fun nonzero ↦
    ne ((unit _ ((toDiagonal_aevalTmul P).trans_ne nonzero)).mul_right_eq_zero.1 mem)
  have ge : Ideal.span S ≤ I := Ideal.span_le.2 values
  replace minimal : ker (aeval y) ∈ I.minimalPrimes :=
    ⟨⟨minimal.isPrime, le⟩, fun _ ⟨prime, above⟩ ↦ minimal.2 ⟨prime, ge.trans above⟩⟩
  rw [show I = I.colon {1} by ext; simp] at minimal
  obtain ⟨Q, annihilator⟩ := exists_eq_colon_of_mem_minimalPrimes minimal
  have equation (P) : aeval y P = 0 ↔ f (φ P) * (f (φ Q) * x) = 0 := by
    simpa [I, mul_assoc] using congr(P ∈ $annihilator)
  refine ⟨Q, by simpa using (equation 1).2, fun c ↦ ?_⟩
  -- Up to a unit `u`, the displacement is the value of an equation `ξ` of `y`.
  obtain ⟨ξ, u, u_ne, eq : φ ξ = _⟩ := exists_aeval_eq_mul_sub algebraic c
  have root : aeval y ξ = 0 := by simp [← toDiagonal_aevalTmul (K := K), φ, eq, Algebra.smul_def]
  simpa [eq, mul_assoc, (unit u u_ne).mul_right_eq_zero] using (equation ξ).1 root

end FunctionField
