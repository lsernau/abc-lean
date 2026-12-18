import Lib.LinearAlgebra.Determinant.AlternatingMap
import Lib.LinearAlgebra.Rank.Basic
import Lib.NumberField.Order

/-!
# Pseudo-bases, and the index of a frame in a lattice over the ring of integers

Let `M` be a finitely generated torsion-free module of rank `n` over the ring of integers `𝓞 E` of a
number field. A frame is a family `ξ` of `n` linearly independent vectors of `M`. This file
computes the index of its span.

By Steinitz's theorem `M` is a direct sum of ideals. If `M` is a lattice in an `E`-vector space,
this reads `M = 𝔞₁ b₁ ⊕ ⋯ ⊕ 𝔞ₙ bₙ` for vectors `bᵢ` of the space (`PseudoBasis`). If a frame is
`ξ = g b` for a matrix `g`, its span has the index `|N(det g)| / N(𝔞₁ ⋯ 𝔞ₙ)`
(`PseudoBasis.exists_matrix_card_quotient_mul_eq`). The wedge of `ξ` has the
same index in the top exterior power (`card_exteriorPower_quotient_eq`), because the determinant
identifies that power with `𝔞₁ ⋯ 𝔞ₙ` (`Steinitz.range_det`, `Steinitz.det_injective`).
`Lib.NodalModel.Arithmetic.SectionLattice` applies this to pluricanonical forms on a curve.

Reference: Steinitz, Rechteckige Systeme und Moduln in algebraischen Zahlkörpern I, II, 1911–12;
Cohen, Advanced Topics in Computational Number Theory, 2000, §1.2 and §1.4; for the module index,
Fröhlich, Taylor, Algebraic Number Theory, 1991, §II.4.
-/

open Module IsDedekindDomain Submodule Set Function exteriorPower
open Ideal (absNorm)
open scoped nonZeroDivisors

noncomputable section

/-- For an injective linear map `f : M → N`, the index of a submodule `S` in `M` times the index of
`f M` in `N` is the index of `f S` in `N`. -/
theorem Submodule.card_quotient_mul_card_quotient_range {R M N : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} (hf : Injective f)
    (S : Submodule R M) : Nat.card (M ⧸ S) * Nat.card (N ⧸ f.range) = Nat.card (N ⧸ S.map f) :=
  (S.toAddSubgroup.index_map_of_injective (f := f.toAddMonoidHom) hf).symm

/-- A finitely generated torsion-free module over a Dedekind domain is projective. -/
theorem IsDedekindDomain.projective (R M : Type*) [CommRing R] [IsDedekindDomain R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [IsTorsionFree R M] : Projective R M :=
  have := Module.finitePresentation_of_finite R M
  Flat.projective_of_finitePresentation

/-- **Steinitz's theorem**, existence part. Over a Dedekind domain a finitely generated torsion-free
module of rank `n` is isomorphic to a direct sum of `n` nonzero ideals. -/
theorem IsDedekindDomain.exists_linearEquiv_pi_ideal {R M : Type*} [CommRing R] [IsDedekindDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [IsTorsionFree R M] {n : ℕ}
    (rank : finrank R M = n) :
    ∃ 𝔞 : Fin n → Ideal R, (∀ i, 𝔞 i ≠ ⊥) ∧ Nonempty (M ≃ₗ[R] Π i, 𝔞 i) := by
  induction n generalizing M with
  | zero =>
    have : Subsingleton M := finrank_zero_iff.1 rank
    exact ⟨finZeroElim, finZeroElim, ⟨.ofSubsingleton _ _⟩⟩
  | succ n ih =>
    -- The range of a nonzero linear form `f` is projective, so `M` is its product with the kernel.
    have := projective R M
    have : Nontrivial M := Module.nontrivial_of_finrank_eq_succ rank
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    obtain ⟨f, hf⟩ := Projective.exists_dual_ne_zero R hx
    have := projective R f.range
    obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
    let split : (f.ker × f.range) ≃ₗ[R] M :=
      lequivProdOfRightSplitExact f.ker.injective_subtype (by simp) hs
    have range_ne : f.range ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨f x, ⟨x, rfl⟩, hf⟩
    have rank_range : finrank R f.range = 1 :=
      le_antisymm ((finrank_le _).trans_eq (finrank_self R)) (one_le_finrank_iff.2 range_ne)
    have rank_add : finrank R f.range + finrank R f.ker = finrank R M :=
      f.finrank_range_add_finrank_ker
    obtain ⟨𝔞, ne_bot, ⟨e⟩⟩ := ih (M := f.ker) (by omega)
    let 𝔟 : Fin (n + 1) → Ideal R := Fin.cons f.range 𝔞
    exact ⟨𝔟, Fin.cases range_ne ne_bot, ⟨split.symm ≪≫ₗ .prodComm .. ≪≫ₗ
      (LinearEquiv.refl R f.range).prodCongr e ≪≫ₗ Fin.consLinearEquiv R (𝔟 ·)⟩⟩

/-! ### Coordinates on a direct sum of ideals -/

namespace Steinitz

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} {𝔞 : Fin n → Ideal R}
  (e : M ≃ₗ[R] Π i, 𝔞 i)

/-- The `n` coordinates in `R` of a vector of `M`, given by the isomorphism `e` of `M` with a direct
sum of `n` ideals. -/
def coord : M →ₗ[R] Fin n → R := .piMap (fun i ↦ (𝔞 i).subtype) ∘ₗ e.toLinearMap

theorem coord_injective : Injective (coord e) :=
  (Injective.piMap fun i ↦ (𝔞 i).injective_subtype).comp e.injective

/-- The coordinate vectors of the elements of `M` are the vectors whose `i`-th entry lies in
`𝔞 i`. -/
theorem range_coord : (coord e).range = .pi univ 𝔞 := by
  rw [coord, LinearEquiv.range_comp]
  exact SetLike.coe_injective ((Set.range_piMap fun i ↦ (𝔞 i).subtype).trans (by simp))

/-- Each element of `𝔞 i` is the `i`-th coordinate of a vector whose other coordinates vanish. -/
theorem exists_coord_eq_single {i : Fin n} {a : R} (ha : a ∈ 𝔞 i) :
    ∃ x, coord e x = Pi.single i a :=
  (range_coord e).ge (le_comap_single_pi 𝔞 ha)

/-- If the ideals are nonzero, then for some `d ≠ 0` the coordinates of each vector `x` are the
coefficients of `d • x` in a fixed family `G`. -/
theorem exists_smul_eq_sum [IsDomain R] (ne_bot : ∀ i, 𝔞 i ≠ ⊥) :
    ∃ d ≠ (0 : R), ∃ G : Fin n → M, ∀ x, d • x = ∑ i, coord e x i • G i := by
  -- Take `d` in the product of the ideals, and let `G i` have the single coordinate `d`.
  obtain ⟨d, mem, ne⟩ :=
    exists_mem_ne_zero_of_ne_bot (p := ∏ i, 𝔞 i) (Finset.prod_ne_zero_iff.2 fun i _ ↦ ne_bot i)
  choose G hG using fun i ↦
    exists_coord_eq_single e (Ideal.le_of_dvd (Finset.dvd_prod_of_mem 𝔞 (Finset.mem_univ i)) mem)
  exact ⟨d, ne, G, fun x ↦ coord_injective e (funext fun j ↦ by
    simp [hG, Pi.single_apply, mul_comm])⟩

/-! ### The top exterior power of a direct sum of ideals -/

/-- The Steinitz determinant: the linear form on the top exterior power of `M` that sends the wedge
of `n` vectors to the determinant of their coordinates. It replaces the determinant in a basis when
`M` is not free. -/
def det : ⋀[R]^n M →ₗ[R] R :=
  alternatingMapLinearEquiv (Matrix.detRowAlternating.compLinearMap (coord e))

theorem det_ιMulti (ξ : Fin n → M) : det e (ιMulti R n ξ) = (Matrix.of (coord e ∘ ξ)).det :=
  alternatingMapLinearEquiv_apply_ιMulti ..

/-- The range of the Steinitz determinant is the product of the ideals `𝔞 i`. -/
theorem range_det : (det e).range = ∏ i, 𝔞 i := by
  apply le_antisymm
  · -- Each term of a determinant has one factor from each ideal.
    rw [LinearMap.range_le_iff_comap, eq_top_iff, ← ιMulti_span, span_le, range_subset_iff]
    intro ξ
    rw [SetLike.mem_coe, mem_comap, det_ιMulti, Matrix.det_apply']
    exact Ideal.sum_mem _ fun σ _ ↦
      Ideal.mul_mem_left _ _ (Ideal.prod_mem_prod fun i _ ↦ (e (ξ (σ i)) i).2)
  · -- Such a product is the determinant of a diagonal matrix.
    conv_lhs => rw [← Finset.prod_congr rfl fun i _ ↦ Ideal.span_eq (𝔞 i), Ideal.prod_span]
    refine Ideal.span_le.2 fun _ mem ↦ ?_
    obtain ⟨a, ha, rfl⟩ := (mem_fintype_prod _ _).1 mem
    choose ξ hξ using fun i ↦ exists_coord_eq_single e (ha i)
    refine ⟨ιMulti R n ξ, ?_⟩
    rw [det_ιMulti, ← Matrix.det_diagonal]
    exact congrArg _ (funext fun i ↦ (hξ i).trans (Matrix.row_diagonal a i).symm)

/-- If `R` is a domain, the ideals are nonzero and `M` is finite and projective, the Steinitz
determinant is injective. With `range_det`, it identifies the top exterior power of `M` with the
product of the ideals. -/
theorem det_injective [IsDomain R] [Module.Finite R M] [Projective R M] (ne_bot : ∀ i, 𝔞 i ≠ ⊥) :
    Injective (det e) := by
  -- The exterior power has no torsion, and `d ^ n • z = det e z • ιMulti R n G` for each `z`.
  have : IsTorsionFree R (⋀[R]^n M) := isTorsionFree_of_projective
  obtain ⟨d, ne, G, smul_eq⟩ := exists_smul_eq_sum e ne_bot
  have multiple : d ^ n • LinearMap.id = (det e).smulRight (ιMulti R n G) := by
    -- On a wedge of vectors `η`, write each `d • η i` as a combination of the `G j` and expand.
    ext η : 2
    simp [det_ιMulti, ← AlternatingMap.map_sum_smul_eq_det_smul, ← smul_eq,
      AlternatingMap.map_smul_univ]
  exact (injective_iff_map_eq_zero _).2 fun z hz ↦ by simpa [hz, ne] using congr($multiple z)

end Steinitz

/-! ### The index of a frame -/

namespace NumberField

open Steinitz

variable {E M : Type*} [Field E] [NumberField E] [AddCommGroup M] [Module (𝓞 E) M] {n : ℕ}
  {ξ : Fin n → M}

/-- If the rows of a square matrix over `𝓞 E` are linearly independent, the index of their span in
`(𝓞 E)ⁿ` is the absolute norm of the determinant. -/
theorem card_quotient_span_row {A : Matrix (Fin n) (Fin n) (𝓞 E)}
    (hA : LinearIndependent (𝓞 E) A.row) :
    Nat.card ((Fin n → 𝓞 E) ⧸ span (𝓞 E) (range A.row)) = absNorm (Ideal.span {A.det}) := by
  -- Over `ℤ` the index is the determinant of multiplication by `A`.
  let f := A.vecMulLinear.restrictScalars ℤ
  have det_eq : LinearMap.det f = Algebra.norm ℤ A.det := by
    rw [LinearMap.det_restrictScalars, ← Matrix.mulVecLin_transpose, ← Matrix.toLin'_apply',
      LinearMap.det_toLin', Matrix.det_transpose]
  rw [Ideal.absNorm_span_singleton, ← det_eq, ← range_vecMulLinear]
  exact (natAbs_det_equiv _ (LinearEquiv.ofInjective f (Matrix.vecMul_injective_iff.2 hA))).symm

section Frame

variable {𝔞 : Fin n → Ideal (𝓞 E)} (e : M ≃ₗ[𝓞 E] Π i, 𝔞 i) (hξ : LinearIndependent (𝓞 E) ξ)
include hξ

/-- Let `e` identify `M` with the direct sum of `n` ideals `𝔞 i`, and let `ξ` be `n` independent
vectors of `M`. The index of their span, times the norm of the product of the ideals, is the
absolute norm of the determinant of their coordinates. -/
theorem card_quotient_mul_absNorm_eq_absNorm_det :
    Nat.card (M ⧸ span (𝓞 E) (range ξ)) * absNorm (∏ i, 𝔞 i) =
      absNorm (Ideal.span {(Matrix.of (coord e ∘ ξ)).det}) := by
  -- Pass to the coordinates in `(𝓞 E)ⁿ`, where the image of `M` has the index `N(∏ 𝔞 i)`.
  have index_range : Nat.card (_ ⧸ (coord e).range) = absNorm (∏ i, 𝔞 i) := by
    simp only [range_coord, map_prod, Ideal.absNorm_apply]
    exact AddSubgroup.index_pi fun i ↦ (𝔞 i).toAddSubgroup
  rw [← index_range, card_quotient_mul_card_quotient_range (coord_injective e), map_span,
    ← range_comp]
  exact card_quotient_span_row (hξ.map_injOn (coord e) (coord_injective e).injOn)

/-- For a frame `ξ`, the span of `ξ 1 ∧ ⋯ ∧ ξ n` has the same index in the `n`-th exterior power of
`M` as the span of `ξ` has in `M`. -/
theorem card_exteriorPower_quotient_eq [Module.Finite (𝓞 E) M] [IsTorsionFree (𝓞 E) M]
    (rank : finrank (𝓞 E) M = n) :
    Nat.card (⋀[𝓞 E]^n M ⧸ span (𝓞 E) {ιMulti (𝓞 E) n ξ}) =
      Nat.card (M ⧸ span (𝓞 E) (range ξ)) := by
  -- The determinant identifies the exterior power with `∏ 𝔞 i`. So both indices are the norm of the
  -- determinant of `ξ` divided by that of this ideal.
  obtain ⟨𝔞, ne_bot, ⟨e⟩⟩ := exists_linearEquiv_pi_ideal rank
  have := projective (𝓞 E) M
  have absNorm_ne : absNorm (∏ i, 𝔞 i) ≠ 0 := by
    simpa [Finset.prod_ne_zero_iff, Ideal.absNorm_eq_zero_iff]
  refine mul_right_cancel₀ absNorm_ne ?_
  calc _ = absNorm (Ideal.span {det e (ιMulti _ n ξ)}) := by
        -- Indices multiply along the injective map `det e`, whose range has the index `N(∏ 𝔞 i)`.
        simpa [← range_det e, Ideal.absNorm_apply, cardQuot_apply, map_span] using
          card_quotient_mul_card_quotient_range (det_injective e ne_bot) (span _ {ιMulti _ n ξ})
    _ = _ := by rw [det_ιMulti, card_quotient_mul_absNorm_eq_absNorm_det e hξ]

end Frame

/-! ### Pseudo-bases -/

variable {V : Type*} [AddCommGroup V] [Module (𝓞 E) V] (Λ : Submodule (𝓞 E) V)

/-- A pseudo-basis of a submodule `Λ` of `V`: vectors `bᵢ` of `V` and nonzero ideals `𝔞ᵢ` with
`Λ = 𝔞₁ b₁ ⊕ ⋯ ⊕ 𝔞ₙ bₙ`. It replaces a basis when `Λ` is not free. -/
structure PseudoBasis (n : ℕ) where
  /-- The number of vectors is the rank of `Λ`. -/
  rank : finrank (𝓞 E) Λ = n
  /-- The vectors `bᵢ`. They need not lie in `Λ`. -/
  vector : Fin n → V
  /-- The ideal `𝔞ᵢ` of the coefficients of `bᵢ`. -/
  ideal : Fin n → Ideal (𝓞 E)
  ideal_ne_bot (i) : ideal i ≠ ⊥
  /-- The coordinates of the elements of `Λ`. -/
  equiv : Λ ≃ₗ[𝓞 E] Π i, ideal i
  /-- Each element of `Λ` is the combination of the `bᵢ` with its coordinates as coefficients. -/
  coe_eq (x : Λ) : x = ∑ i, coord equiv x i • vector i

variable [Module E V] [IsScalarTower (𝓞 E) E V]

/-- A lattice has a pseudo-basis. -/
theorem nonempty_pseudoBasis [Module.Finite (𝓞 E) Λ] (rank : finrank (𝓞 E) Λ = n) :
    Nonempty (PseudoBasis Λ n) := by
  -- By Steinitz each `x` has coordinates `xᵢ ∈ 𝔞ᵢ` with `d • x = ∑ xᵢ • G i`. Take `bᵢ = G i / d`.
  have : IsTorsionFree (𝓞 E) V := .trans_faithfulSMul (𝓞 E) E V
  obtain ⟨𝔞, ne_bot, ⟨e⟩⟩ := exists_linearEquiv_pi_ideal rank
  obtain ⟨d, ne, G, smul_eq⟩ := exists_smul_eq_sum e ne_bot
  refine ⟨rank, fun i ↦ (d : E)⁻¹ • (G i : V), 𝔞, ne_bot, e, fun x ↦ ?_⟩
  simp only [smul_comm _ (d : E)⁻¹, ← Finset.smul_sum,
    eq_inv_smul_iff₀ (RingOfIntegers.coe_ne_zero_iff.2 ne)]
  simpa using congrArg Λ.subtype (smul_eq x)

namespace PseudoBasis

variable {Λ} (B : PseudoBasis Λ n)

/-- The product `𝔞₁ ⋯ 𝔞ₙ` of the ideals, as a fractional ideal. The top exterior power of `Λ` is
this ideal times `b₁ ∧ ⋯ ∧ bₙ`. -/
abbrev detIdeal : FractionalIdeal (𝓞 E)⁰ E := ∏ i, B.ideal i

omit [Module E V] [IsScalarTower (𝓞 E) E V] in
theorem coe_ideal_ne_zero (i : Fin n) : (B.ideal i : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 :=
  FractionalIdeal.coeIdeal_ne_zero.2 (B.ideal_ne_bot i)

omit [NumberField E] in
/-- The multiples of `bᵢ` by elements of `𝔞ᵢ` lie in the lattice. -/
theorem smul_mem {i : Fin n} {a : E} (ha : a ∈ (B.ideal i : FractionalIdeal (𝓞 E)⁰ E)) :
    a • B.vector i ∈ Λ := by
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨x, hx⟩ := exists_coord_eq_single B.equiv ha
  simpa [B.coe_eq x, hx, Pi.single_apply] using x.2

/-- A pseudo-basis spans the same `E`-vector space as the lattice. -/
theorem span_eq : span E (range B.vector) = span E Λ := by
  refine span_eq_span (range_subset_iff.2 fun i ↦ ?_) fun x hx ↦ ?_
  · -- A nonzero multiple of `bᵢ` lies in the lattice.
    obtain ⟨a, ne, mem⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger (B.coe_ideal_ne_zero i)
    exact (smul_mem_iff _ (by simpa)).1 (subset_span (B.smul_mem mem))
  · exact (mem_span_range_iff_exists_fun E).2
      ⟨(coord B.equiv ⟨x, hx⟩ ·), by simpa using (B.coe_eq ⟨x, hx⟩).symm⟩

/-- The vectors of a pseudo-basis are linearly independent, as they span a space of dimension
`n`. -/
theorem linearIndependent : LinearIndependent E B.vector := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, B.span_eq]
  simp [Λ.finrank_span_eq_finrank_of_linearIndepOn fun _ _ ↦ .localization E (𝓞 E)⁰, B.rank]

/-- **The index of a frame.** Let `φ` identify `M` with `Λ = 𝔞₁ b₁ ⊕ ⋯ ⊕ 𝔞ₙ bₙ`, and let `ξ` be `n`
independent vectors of `M`. Then `φ (ξ j) = ∑ g j k • b k` for an invertible matrix `g` over `E`,
and the index of the span of `ξ` in `M`, times `N(𝔞₁ ⋯ 𝔞ₙ)`, is `|N(det g)|`. -/
theorem exists_matrix_card_quotient_mul_eq (φ : M ≃ₗ[𝓞 E] Λ) (hξ : LinearIndependent (𝓞 E) ξ) :
    ∃ g : Matrix (Fin n) (Fin n) E, g.det ≠ 0 ∧ (∀ j, φ (ξ j) = ∑ k, g j k • B.vector k) ∧
      Nat.card (M ⧸ span (𝓞 E) (range ξ)) * B.detIdeal.absNorm = |Algebra.norm ℚ g.det| := by
  -- The rows of `g` are the coordinates of the `ξ j`.
  let e := φ ≪≫ₗ B.equiv
  let A := Matrix.of (coord e ∘ ξ)
  let g := (algebraMap _ E).mapMatrix A
  have det_eq : g.det = A.det := (RingHom.map_det ..).symm
  have det_ne : A.det ≠ 0 := (hξ.map_injOn (coord e) (coord_injective e).injOn).det_ne_zero
  refine ⟨g, by simpa [det_eq], fun j ↦ by simpa [g, A] using! B.coe_eq (φ (ξ j)), ?_⟩
  calc _ = (absNorm (Ideal.span {A.det}) : ℚ) := by
        simp [A, ← card_quotient_mul_absNorm_eq_absNorm_det e hξ, FractionalIdeal.coeIdeal_absNorm]
    _ = _ := by simp [det_eq, ← Algebra.coe_norm_int]

/-- Let `a i` generate `𝔞ᵢ` at the prime `l`. Then each vector of the lattice is a combination of
the `a i • bᵢ` with coefficients that are integral at `l`. -/
theorem exists_integral_coeff {l : HeightOneSpectrum (𝓞 E)} {a : Fin n → E} (ne : ∀ i, a i ≠ 0)
    (ord_eq : ∀ i, l.ord (a i) = FractionalIdeal.count E l (B.ideal i)) (x : Λ) :
    ∃ c : Fin n → E, (∀ i, l.valuation E (c i) ≤ 1) ∧ x = ∑ i, c i • a i • B.vector i := by
  refine ⟨fun i ↦ coord B.equiv x i / a i, fun i ↦ ?_, by simp [B.coe_eq x, smul_smul, ne]⟩
  rw [map_div₀, l.valuation_eq_exp_neg_ord (ne i), ord_eq, div_le_one₀ WithZero.exp_pos]
  exact (FractionalIdeal.mem_iff_forall_valuation_le (B.coe_ideal_ne_zero i)).1
    (FractionalIdeal.mem_coeIdeal_of_mem _ (B.equiv x i).2) l

end PseudoBasis

end NumberField
