import Lib.Lie.Semisimple.Derivation
import Lib.Hermitian.Datum.Hom
import Lib.Elimination.Root.ChangeOfBasis

/-!
# Lie lattices: Killing form, centroid and sublattices

This file sets up Lie theory in coordinates for a Lie lattice `L`, that is, a Lie algebra structure
on `ℤⁿ` given by its structure constants. Over a ring `R` it defines a Lie algebra `𝔤_R = Rⁿ`, and
linear maps are matrices. We treat the centroid (the matrices that commute with every `ad x`) and
direct factors (`IsDirectFactor`).

Independent vectors whose brackets are integer combinations of them span a Lie lattice
(`ofLinearIndependent`, `exists_isHom_of_intCast`). Bounds for entries are stated with a
`GrowthScale` `σ`: two increasing integer sequences, `σ.dim s` for dimensions and `σ s` for other
quantities, such that `σ (s + 1)` is at least `σ s` to the power `σ.dim s`. Chevalley bases and
parts of the theory of adjoint Shimura data are built on this file.
-/

open Matrix Submodule

noncomputable section

namespace LieLattice

variable {n m : ℕ} (L : LieLattice n)

/-- Mathlib's Killing form of `𝔤_R` is the bilinear form with the Gram matrix `L.killing R`. -/
theorem killingForm_eq {L : LieLattice n} {R : Type} [CommRing R] (x y : Fin n → R) :
    killingForm R _ x y = x ⬝ᵥ L.killing R *ᵥ y := by
  rw [dotProduct_killing_mulVec_eq_trace, ← trace_toLin'_eq, toLin'_mul]
  rfl

/-- The Lie lattice spanned by a family `b` of vectors of a Lie ring that is linearly independent
over `ℤ`, if the brackets of its members have integer coordinates `c`. These are its structure
constants. -/
@[implicit_reducible]
def ofLinearIndependent {𝔤 : Type} [LieRing 𝔤] {b : Fin n → 𝔤}
    (independent : LinearIndependent ℤ b) {c : Fin n → Matrix (Fin n) (Fin n) ℤ}
    (bracket : ∀ i j, ⁅b i, b j⁆ = ∑ k, c i k j • b k) : LieLattice n :=
  -- The matrix `c i` is that of `ad (b i)`. So antisymmetry and the Jacobi identity pass to `c`.
  let f := Fintype.linearCombination ℤ b
  have injective : Function.Injective f := independent.fintypeLinearCombination_injective
  have column (i j) : f ((c i).col j) = ⁅b i, b j⁆ := (bracket i j).symm
  have acts (i y) : f (c i *ᵥ y) = ⁅b i, f y⁆ := by
    simp only [mulVec_eq_sum, op_smul_eq_smul, map_sum, map_smul]
    simp [f, Fintype.linearCombination_apply, lie_sum, bracket, -zsmul_eq_mul]
  have alt (i j) : (c i).col j = -(c j).col i :=
    injective (by rw [map_neg, column, column, lie_skew])
  { c
    alt i j := congrFun (alt i j)
    jac i j := ext_iff_mulVec.2 fun y ↦ injective <|
      calc _ = ⁅⁅b i, b j⁆, f y⁆ := by
            simp only [sub_mulVec, ← mulVec_mulVec, map_sub, acts, lie_lie]
        _ = _ := by
            simp only [bracket, sum_lie, zsmul_lie, sum_mulVec, smul_mulVec, map_sum, map_smul,
              acts] }

/-! ### Notions of Lie theory in coordinates -/

/-- The centroid of `𝔤_R`: the algebra of the matrices that commute with every `ad x`. Its
idempotents are the projections onto direct factors. -/
def centroid (R : Type) [CommRing R] : Subalgebra R (Matrix (Fin n) (Fin n) R) :=
  Subalgebra.centralizer R (Set.range (L.ad R))

variable {L}

/-! ### Homomorphisms -/

/-- The image of a subalgebra under a homomorphism is a subalgebra. -/
theorem IsHom.isSubalgebra_map {L' : LieLattice m} {R : Type} [CommRing R]
    {φ : Matrix (Fin m) (Fin n) R}
    (hφ : L.IsHom L' φ) {U : Submodule R (Fin n → R)} (hU : U.IsSubalgebra) :
    (U.map φ.mulVecLin).IsSubalgebra :=
  lie_le_iff.1 ((hφ.bracket_map U U).trans_le (Submodule.map_mono (lie_le_iff.2 hU)))

/-! ### Representations of weight one -/

section WeightOne

variable {κ : Type} [Fintype κ] [DecidableEq κ] {ρ : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ} {y : Fin n → ℝ}
  (lie : ∀ x z, ρ ⁅x, z⁆ = ρ x * ρ z - ρ z * ρ x) (square : ρ y * ρ y = (-1 / 4 : ℝ) • 1)
include lie square

/-- If `ρ` is a representation and `j = 2 ρ y` has the square `-1`, then `ρ (θ_y x) = j (ρ x) j⁻¹`,
where `θ_y = 1 + 2 (ad y)²`. -/
theorem map_cartanInvolution_mulVec (x : Fin n → ℝ) :
    ρ (L.cartanInvolution y *ᵥ x) = (-4 : ℝ) • (ρ y * ρ x * ρ y) := by
  simp only [cartanInvolution_mulVec_eq, map_add, map_smul, lie, mul_sub, sub_mul, ← mul_assoc,
    mul_assoc _ (ρ y) (ρ y), square, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  module

/-- Let `ρ` be a representation with `(2 ρ y)² = -1` and an invariant bilinear form `E`. Then the
adjoint of `ρ x` for the form `E ρ y` is `-ρ (θ_y x)`, where `θ_y = 1 + 2 (ad y)²`. -/
theorem transpose_map_mul {E : Matrix κ κ ℝ} (skew : ∀ x, (ρ x)ᵀ * E = -(E * ρ x)) (x : Fin n → ℝ) :
    (ρ x)ᵀ * (E * ρ y) = E * ρ y * -ρ (L.cartanInvolution y *ᵥ x) := by
  rw [map_cartanInvolution_mulVec lie square]
  norm_num [← mul_assoc, skew, mul_assoc _ (ρ y) (ρ y), square, smul_smul]

end WeightOne

/-! ### The centroid -/

section Centroid

variable {R R' : Type} [CommRing R] [CommRing R']

theorem commute_ad_of_mem_centroid {e : Matrix (Fin n) (Fin n) R} (central : e ∈ L.centroid R)
    (x : Fin n → R) : Commute (L.ad R x) e :=
  central _ ⟨x, rfl⟩

/-- A matrix lies in the centroid if and only if it commutes with `ad eᵢ` for every basis vector
`eᵢ`. -/
theorem mem_centroid_iff {e : Matrix (Fin n) (Fin n) R} :
    e ∈ L.centroid R ↔ ∀ i, (L.c i).map (↑) * e = e * (L.c i).map (↑) := by
  refine ⟨fun he i => he _ ⟨Pi.single i 1, L.ad_single i⟩, ?_⟩
  rintro basis _ ⟨x, rfl⟩
  simp only [ad_eq_sum, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, basis]

/-- An element of the centroid stays in it after a change of the ring of coefficients. -/
theorem map_mem_centroid {e : Matrix (Fin n) (Fin n) R} (central : e ∈ L.centroid R)
    (f : R →+* R') : e.map f ∈ L.centroid R' :=
  mem_centroid_iff.2 fun i ↦ by
    simpa [Function.comp_def] using congr(($(mem_centroid_iff.1 central i)).map f)

/-- For `e` in the centroid, `ad (e x) = e (ad x)`. -/
theorem ad_mulVec_of_mem_centroid {e : Matrix (Fin n) (Fin n) R} (central : e ∈ L.centroid R)
    (x : Fin n → R) : L.ad R (e *ᵥ x) = e * L.ad R x :=
  ext_iff_mulVec.2 fun z ↦ by
    -- Both `[e x, z]` and `e [x, z]` are the negative of `[z, e x] = e [z, x]`.
    simpa [← mulVec_mulVec, ← mulVec_neg] using
      congr(-($((commute_ad_of_mem_centroid central z).eq) *ᵥ x))

/-- The orthogonal projection onto an ideal lies in the centroid. -/
theorem proj_mem_centroid {K : Type} [Field K] {U : Submodule K (Fin n → K)} (ideal : U.IsIdeal) :
    L.proj U ∈ L.centroid K :=
  Set.forall_mem_range.2 fun x ↦ commute_ad_proj (ideal.mem_normalizer x)

/-- An idempotent of the centroid is a homomorphism. -/
theorem isHom_of_mem_centroid_of_isIdempotentElem {e : Matrix (Fin n) (Fin n) R}
    (central : e ∈ L.centroid R) (idem : IsIdempotentElem e) : L.IsHom L e := fun x ↦ by
  rw [ad_mulVec_of_mem_centroid central, mul_assoc, (commute_ad_of_mem_centroid central x).eq,
    idem.mul_self_mul]

/-- The Lie algebra `L'` is a direct factor of `L` over `R`, with the projection `π` and the
inclusion `φ`: the idempotent `φ π` commutes with all brackets, so `L` is the sum of two ideals, its
image `L'` and its kernel. -/
@[mk_iff] structure IsDirectFactor (L : LieLattice n) (L' : LieLattice m)
    (π : Matrix (Fin m) (Fin n) R) (φ : Matrix (Fin n) (Fin m) R) : Prop where
  /-- The projection is a homomorphism of Lie algebras. -/
  isHom : L.IsHom L' π
  mul_eq_one : π * φ = 1
  mem_centroid : φ * π ∈ L.centroid R

namespace IsDirectFactor

variable {L' : LieLattice m} {φ : Matrix (Fin n) (Fin m) R} {π : Matrix (Fin m) (Fin n) R}

/-- A homomorphism `π` with the section `φ` is the projection onto a direct factor if each `x` acts
on the image of `φ` through `π x`. -/
theorem of_ad_mul (hom : L.IsHom L' π) (one : π * φ = 1)
    (acts : ∀ x, L.ad R x * φ = φ * L'.ad R (π *ᵥ x)) : L.IsDirectFactor L' π φ :=
  ⟨hom, one, Set.forall_mem_range.2 fun x ↦ by
    rw [← Matrix.mul_assoc, acts, Matrix.mul_assoc, ← hom, Matrix.mul_assoc]⟩

variable (h : L.IsDirectFactor L' π φ)
include h

/-- A direct factor stays one after a change of the ring of coefficients. -/
theorem map (f : R →+* R') : L.IsDirectFactor L' (π.map f) (φ.map f) where
  isHom := h.isHom.map f
  mul_eq_one := by simp [← Matrix.map_mul, h.mul_eq_one]
  mem_centroid := by simpa only [Matrix.map_mul] using map_mem_centroid h.mem_centroid f

theorem surjective : Function.Surjective π.mulVec :=
  mulVec_surjective_iff_exists_right_inverse.2 ⟨φ, h.mul_eq_one⟩

/-- The rank of a direct factor is at most the rank of `L`. -/
theorem dim_le [Nontrivial R] : m ≤ n := by
  simpa using LinearMap.finrank_le_finrank_of_surjective (f := π.mulVecLin) h.surjective

/-- On a direct factor an element acts through its projection. -/
theorem ad_mul (x : Fin n → R) : L.ad R x * φ = φ * L'.ad R (π *ᵥ x) := by
  -- Multiply `ad x ∘ φ π = φ π ∘ ad x = φ ∘ ad (π x) ∘ π` by `φ`.
  simpa [Matrix.mul_assoc, h.isHom x, h.mul_eq_one] using
    congr($((commute_ad_of_mem_centroid h.mem_centroid x).eq) * φ)

/-- On a direct factor an element acts through its projection: `[x, φ z] = φ [π x, z]`. -/
theorem lie_mulVec (x z) : ⁅x, φ *ᵥ z⁆ = φ *ᵥ ⁅π *ᵥ x, z⁆ := by
  simpa only [← mulVec_mulVec, ad_mulVec] using congr($(h.ad_mul x) *ᵥ z)

/-- The inclusion of a direct factor is a homomorphism. -/
theorem isHom_inclusion : L'.IsHom L φ := fun z ↦ by
  rw [h.ad_mul, mulVec_mulVec, h.mul_eq_one, one_mulVec]

/-- An element of the factor acts on `L` through the projection. -/
theorem ad_inclusion (x : Fin m → R) : L.ad R (φ *ᵥ x) = φ * L'.ad R x * π := by
  simpa [Matrix.mul_assoc, h.isHom _, h.mul_eq_one] using
    ad_mulVec_of_mem_centroid h.mem_centroid (φ *ᵥ x)

/-- A direct factor of a direct factor is a direct factor. -/
theorem trans {k : ℕ} {L'' : LieLattice k} {π' : Matrix (Fin k) (Fin m) R}
    {φ' : Matrix (Fin m) (Fin k) R} (h' : L'.IsDirectFactor L'' π' φ') :
    L.IsDirectFactor L'' (π' * π) (φ * φ') :=
  of_ad_mul (h'.isHom.mul h.isHom)
    (by simp [Matrix.mul_assoc, ← Matrix.mul_assoc π, h.mul_eq_one, h'.mul_eq_one]) fun x ↦ by
      rw [← Matrix.mul_assoc, h.ad_mul, Matrix.mul_assoc, h'.ad_mul, Matrix.mul_assoc,
        mulVec_mulVec]

/-- An endomorphism `a` of a direct factor extends by the identity on the other factor. -/
theorem isEndomorphism_extension {a : Matrix (Fin m) (Fin m) R} (hom : L'.IsEndomorphism a) :
    L.IsEndomorphism (φ * a * π + (1 - φ * π)) := by
  -- Both summands are homomorphisms, and their images commute.
  have factor := (h.isHom_inclusion.mul hom).mul h.isHom
  have other : L.IsEndomorphism (1 - φ * π) :=
    isHom_of_mem_centroid_of_isIdempotentElem (sub_mem (one_mem _) h.mem_centroid) <|
      .one_sub (by simp [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc π, h.mul_eq_one])
  have right (x u) : ⁅(1 - φ * π) *ᵥ x, φ *ᵥ u⁆ = 0 := by
    simp [h.lie_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, h.mul_eq_one]
  have left (x u) : ⁅φ *ᵥ u, (1 - φ * π) *ᵥ x⁆ = 0 := lie_eq_zero_comm.1 (right x u)
  refine isHom_iff_mulVec.2 fun x y ↦ ?_
  simp only [add_mulVec, factor.mulVec_lie, other.mulVec_lie, add_lie, lie_add]
  simp only [← mulVec_mulVec, left, right, add_zero, zero_add]

/-- The inclusion is adjoint to the projection for the Killing forms `B` of `L` and `B'` of the
factor `L'`: `B(φ x, z) = B'(x, π z)`. -/
theorem transpose_mul_killing : φᵀ * L.killing R = L'.killing R * π := by
  refine ext_dotProduct_mulVec fun x z ↦ ?_
  -- The map `ad (φ x)` is `φ ∘ ad x ∘ π`. Move `φ` round the trace: `π ∘ ad z ∘ φ = ad (π z)`.
  calc _ = (φ * L'.ad R x * π * L.ad R z).trace := by
        rw [← h.ad_inclusion, ← dotProduct_killing_mulVec_eq_trace, ← mulVec_mulVec,
          dotProduct_mulVec, vecMul_transpose]
    _ = (L'.ad R x * L'.ad R (π *ᵥ z)).trace := by
        simp [Matrix.mul_assoc, trace_mul_comm φ, h.ad_mul, ← Matrix.mul_assoc π, h.mul_eq_one]
    _ = _ := by rw [← dotProduct_killing_mulVec_eq_trace, mulVec_mulVec]

/-- The Killing form of the factor is that of `L`: if the columns `u` of `U` lie in the factor, then
`B'(π u, π z) = B(u, z)` for all `z`. -/
theorem transpose_mul_killing_mul {α : Type} {U : Matrix (Fin n) α R} (fixed : φ * π * U = U) :
    (π * U)ᵀ * L'.killing R * π = Uᵀ * L.killing R := by
  conv_rhs => rw [← fixed]
  simp only [transpose_mul, Matrix.mul_assoc, h.transpose_mul_killing]

end IsDirectFactor

end Centroid

/-! ### Sublattices -/

/-- Let the columns of `P` be linearly independent over `ℤ`, and let their brackets be
combinations of them with integer coefficients `c`. Then `c` is the table of a Lie
lattice, and `P` is a homomorphism from it to `L`. -/
theorem exists_isHom_of_intCast {R : Type} [CommRing R] {P : Matrix (Fin n) (Fin m) R}
    (independent : LinearIndependent ℤ P.col) {c : Fin m → Matrix (Fin m) (Fin m) ℤ}
    (table : ∀ i, P * (c i).map ((↑) : ℤ → R) = L.ad R (P.col i) * P) :
    ∃ L' : LieLattice m, L'.c = c ∧ L'.IsHom L P := by
  have bracket (i j) : ⁅P.col i, P.col j⁆ = ∑ k, c i k j • P.col k := by
    ext k
    refine congr($(table i) k j).symm.trans ?_
    simp [Matrix.mul_apply, mul_comm]
  exact ⟨ofLinearIndependent independent bracket, rfl, isHom_iff_forall_col.2 table⟩

/-! ### Sizes -/

variable {σ : GrowthScale} {s : ℕ}

/-- If the rank and the structure constants are at most `σ s`, then each entry of the Gram matrix of
the Killing form is the value of an integer polynomial of size `σ (s + 3)` at elements of `S`, for
any set `S`. -/
theorem SizeLE.killing_apply_mem_smallPolyValues (size : L.SizeLE (σ s)) {R : Type} [CommRing R]
    {S : Set R} (i j : Fin n) : L.killing R i j ∈ Size.smallPolyValues (σ (s + 3)) S := by
  unfold killing
  small [size.natAbs_le, size.dim_le]

/-- If the rank, the structure constants and the entries of the integer vector `x` are at most `σ s`
in absolute value, then the entries of `ad x` are at most `σ (s + 2)`. Each of the two steps of the
scale `σ` pays for one operation: a product of two entries, and a sum of `n` terms. -/
theorem SizeLE.natAbs_ad_le (hL : L.SizeLE (σ s)) {x : Fin n → ℤ} (hx : ∀ i, (x i).natAbs ≤ σ s)
    (i j : Fin n) : (L.ad ℤ x i j).natAbs ≤ σ (s + 2) := by
  simp only [ad_apply, Int.cast_id]
  small [hL.dim_le, hL.natAbs_le, hx]

/-- If the rank, the structure constants and the entries of the integer vectors `x` and `y` are at
most `σ s` in absolute value, then the entries of `[x, y]` are at most `σ (s + 4)`. -/
theorem SizeLE.natAbs_lie_le (hL : L.SizeLE (σ s)) {x y : Fin n → ℤ}
    (hx : ∀ i, (x i).natAbs ≤ σ s) (hy : ∀ i, (y i).natAbs ≤ σ s) (k : Fin n) :
    (⁅x, y⁆ k).natAbs ≤ σ (s + 4) := by
  change (∑ j, L.ad ℤ x k j * y j).natAbs ≤ _
  small [hL.dim_le, hL.natAbs_ad_le hx, hy]

end LieLattice
