import Lib.GradedDatum.Factor
import Lib.Hermitian.Datum.Extension
import Lib.MixedDomain.HeisenbergDatum

/-!
# Embeddings of mixed Shimura data into Heisenberg data

This file maps a mixed Shimura datum `D` to a standard one built on Siegel space. The Lie algebra
`P = P₀ ⊕ P₁ ⊕ P₂` of `D` is graded by an element `w`.

The idea is to let `P₀` act on copies of `P₁`. A *polarisation* is a linear form `χ` on `P₂` such
that `χ [·, ·]` is a Riemann form on `P₁`. Choose polarisations `χ_o` that span the dual of `P₂`. On
the orthogonal sum `H` of the spaces `(P₁, χ_o [·, ·])` (`SymplecticSum`) this action is symplectic
up to scalars. The part of the domain that this action does not see lies in the semisimple *pure
factor* `𝔰` (`HermitianFactor.IsPure`). It is embedded diagonally in `𝔰_F = 𝔰 ⊗ F` for a totally
real field `F`; this allows a target that is quasi-split at all primes.

The target `e.ambientDatum` of such a map `e`, the *ambient* datum, has a grading element `w'` and
`𝔰𝔭(H) ⊕ 𝔰_F` in degree zero, copies of `H` in degree one, and a coordinate for each `o` in degree
two. The main results are that the map `Λ` from `P` to its Lie algebra preserves brackets
(`Embedding.hom_ad`), that its kernel `𝔨` is a direct factor whose projection `κ` vanishes on the
domain (`Embedding.kernel_mulVec_of_mem_domain`), and that a linear *map back* `ψ` satisfies
`ψ Λ = 1 - κ` (`Embedding.mapBack_hom`). `Lib.GradedDatum.Leaf` studies the induced map of domains.

Reference: Pink, Arithmetical compactification of mixed Shimura varieties, 1990, 2.26 (reduction
lemma); Gao, Towards the André-Oort conjecture for mixed Shimura varieties, 2017, Lemma 2.12.
-/

open Matrix PolarizedMixedDatum LieLattice

noncomputable section

namespace GradedShimuraDatum

variable {n : ℕ} (D : GradedShimuraDatum n) {K : Type} [Field K] [CharZero K]

namespace SymplecticSum

variable {D} (e : D.SymplecticSum) {a b : Matrix (Fin n) (Fin n) K}

/-- The map `P → P₁ → H` onto the summand `o` of `H`, in the symplectic basis. -/
abbrev inclusion (o : Option (Fin n)) : Matrix (Fin e.g ⊕ Fin e.g) (Fin n) ℚ :=
  e.coords.submatrix id (·, o)

/-- The components of `x` in `P₁` and `P₂` are recovered from its image in the first summand of `H`
and from the values of the forms `χ_o`. Here `ξ` is any matrix that expresses the rows of the
projection onto `P₂` by these forms. -/
theorem eq_proj_zero_add {ξ : Matrix (Fin n) (Option (Fin n)) ℚ} (dual : ξ * e.χ = D.proj ℚ 2)
    (x : Fin n → K) : x = D.proj K 0 *ᵥ x +
      (e.basis.submatrix (·, none) id).map (↑) *ᵥ (e.inclusion none).map (↑) *ᵥ x +
      ξ.map (↑) *ᵥ e.χ.map (↑) *ᵥ x := by
  -- The product `basis * coords` is block diagonal with blocks `proj 1`; read its first block.
  have first : e.basis.submatrix (·, none) id * e.inclusion none = D.proj ℚ 1 := by
    ext i j
    simpa using! congr($e.basis_mul_coords (i, none) (j, none))
  -- So the last two terms are the projections of `x` onto `P₁` and `P₂`.
  simp only [mulVec_mulVec, ← map_mul_ratCast, first, dual, map_proj]
  exact D.eq_proj_add_proj_add_proj x

/-! ### The standard representation -/

variable (K) in
/-- The matrix, in the symplectic basis of `H`, of an endomorphism of `P` that acts on every copy of
`P₁` through its block `P₁ → P₁`. -/
def diagonalAction :
    Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin e.g ⊕ Fin e.g) (Fin e.g ⊕ Fin e.g) K where
  toFun a := e.coords.map ((↑) : ℚ → K) * blockDiagonal (fun _ : Option (Fin n) => a) *
      e.basis.map ((↑) : ℚ → K)
  map_add' a b := by simp [← Pi.add_def, Matrix.mul_add, Matrix.add_mul, blockDiagonal_add]
  map_smul' c a := by simp [← Pi.smul_def, blockDiagonal_smul]

omit [CharZero K] in
theorem diagonalAction_apply (a : Matrix (Fin n) (Fin n) K) : e.diagonalAction K a =
    e.coords.map ((↑) : ℚ → K) * blockDiagonal (fun _ : Option (Fin n) => a) *
      e.basis.map ((↑) : ℚ → K) := rfl

/-- The diagonal action commutes with extension of scalars from `ℚ` to `K`. -/
theorem map_diagonalAction (a : Matrix (Fin n) (Fin n) ℚ) :
    (e.diagonalAction ℚ a).map (↑) = e.diagonalAction K (a.map (↑)) := by
  simp [diagonalAction_apply, map_mul_ratCast, blockDiagonal_map]

theorem diagonalAction_one : e.diagonalAction K 1 = 1 := by
  simp [diagonalAction_apply, ← Pi.one_def, ← map_mul_ratCast, coords_mul_basis]

/-- The projection onto `H` intertwines the action of `a` on each copy of `P₁` with its diagonal
action. -/
theorem diagonalAction_mul_coords (a : Matrix (Fin n) (Fin n) K) :
    e.diagonalAction K a * e.coords.map ((↑) : ℚ → K) =
      e.coords.map ((↑) : ℚ → K) * blockDiagonal fun _ : Option (Fin n) => a * D.proj K 1 := by
  simp [diagonalAction_apply, Matrix.mul_assoc, ← map_mul_ratCast, basis_mul_coords,
    blockDiagonal_map, map_proj, blockDiagonal_mul]

/-- The product of two diagonal actions passes through the projection onto `P₁`. -/
theorem diagonalAction_mul_diagonalAction (a b : Matrix (Fin n) (Fin n) K) :
    e.diagonalAction K a * e.diagonalAction K b = e.diagonalAction K (a * D.proj K 1 * b) := by
  simp only [e.diagonalAction_apply b, e.diagonalAction_apply (_ * b), ← Matrix.mul_assoc,
    diagonalAction_mul_coords, blockDiagonal_mul]

/-- The diagonal action of an endomorphism depends only on its restriction to `P₁`. -/
theorem diagonalAction_mul_proj (a : Matrix (Fin n) (Fin n) K) :
    e.diagonalAction K (a * D.proj K 1) = e.diagonalAction K a := by
  simpa [diagonalAction_one] using (e.diagonalAction_mul_diagonalAction a 1).symm

/-- The diagonal action is multiplicative if the second factor commutes with the projection onto
`P₁`. -/
theorem diagonalAction_mul (graded : Commute b (D.proj K 1)) :
    e.diagonalAction K a * e.diagonalAction K b = e.diagonalAction K (a * b) := by
  rw [diagonalAction_mul_diagonalAction, ← graded.right_comm, diagonalAction_mul_proj]

/-- Two endomorphisms of `P` have the same action on the sum `H` of copies of `P₁` if their blocks
`P₁ → P₁` agree. -/
theorem diagonalAction_congr
    (same : ∀ z ∈ D.gradedPiece K 1, D.proj K 1 *ᵥ a *ᵥ z = D.proj K 1 *ᵥ b *ᵥ z) :
    e.diagonalAction K a = e.diagonalAction K b := by
  have block (c) : e.diagonalAction K c = e.diagonalAction K (D.proj K 1 * c * D.proj K 1) := by
    simpa [diagonalAction_one, diagonalAction_mul_proj] using
      e.diagonalAction_mul_diagonalAction 1 c
  rw [block a, block b]
  exact congrArg _ (ext_iff_mulVec.2 fun z => by
    simpa only [← mulVec_mulVec] using same _ (proj_mulVec_mem 1 z))

/-- The exponential of an element of `P₁ ⊕ P₂` acts trivially on `H`, since it moves each vector of
`P₁` by a vector of `P₂`. -/
theorem diagonalAction_innerAut {x} (hx : x ∈ D.unipotentRadicalOf ℝ) :
    e.diagonalAction ℝ (D.innerAut ℝ x) = 1 := by
  rw [← e.diagonalAction_one]
  refine e.diagonalAction_congr fun z hz => ?_
  have moves : D.innerAut ℝ x *ᵥ z - z ∈ D.degreeGE (D.gradingElement ℝ) 2 :=
    innerAut_mulVec_sub_mem_degreeGE hx (k := 1) (mem_degrees_of_subset hz)
  rw [one_mulVec, ← sub_eq_zero, ← mulVec_sub]
  exact degreeProj_mulVec_eq_zero (k := 1) moves (by simp)

/-- The identity `symplectic`, over the field `K`. -/
theorem map_symplectic :
    (e.coords.map ((↑) : ℚ → K))ᵀ * -J (Fin e.g) K * e.coords.map ((↑) : ℚ → K) =
      blockDiagonal fun o => D.bracketForm ((↑) ∘ e.χ o) := by
  simpa [map_mul_ratCast, blockDiagonal_map, map_bracketForm, transpose_map, Matrix.map_neg,
    ← map_J _ (Rat.castHom K)] using congr($(e.symplectic).map ((↑) : ℚ → K))

/-- The symplectic form on `H`, with `a` applied to the first argument and `b` to the second, is the
sum of the forms `χ_o [a ·, b ·]` on the summands. -/
theorem transpose_diagonalAction_mul (a b : Matrix (Fin n) (Fin n) K) :
    (e.diagonalAction K a)ᵀ * -J (Fin e.g) K * e.diagonalAction K b =
      (e.basis.map ((↑) : ℚ → K))ᵀ *
        blockDiagonal (fun o => aᵀ * D.bracketForm ((↑) ∘ e.χ o) * b) *
        e.basis.map ((↑) : ℚ → K) := by
  simp only [diagonalAction_apply, transpose_mul, blockDiagonal_transpose, blockDiagonal_mul,
    ← map_symplectic, Matrix.mul_assoc]

/-- A graded automorphism (`IsGradedAut`) preserves the grading and fixes `P₂` pointwise, so it acts
on `H` by a symplectic matrix. -/
theorem diagonalAction_mem_symplecticGroup {g} (hg : D.IsGradedAut g) :
    e.diagonalAction ℝ g ∈ symplecticGroup (Fin e.g) ℝ := by
  have eq := (e.transpose_diagonalAction_mul g g).trans <| .symm <|
    (e.transpose_diagonalAction_mul 1 1).trans <| by
    simp only [hg.transpose_mul_bracketForm_mul, transpose_one, Matrix.one_mul, Matrix.mul_one]
  simpa [SymplecticGroup.mem_iff', diagonalAction_one] using eq

variable (K) in
/-- The standard representation of `P` on `H`: an element acts on every copy of `P₁` by the bracket
with `x₀ - t w`, where `x₀` is its component in `P₀` and `t` its coefficient of `w`. -/
def rep : (Fin n → K) →ₗ[K] Matrix (Fin e.g ⊕ Fin e.g) (Fin e.g ⊕ Fin e.g) K :=
  e.diagonalAction K ∘ₗ D.ad K ∘ₗ ((D.proj K 0).mulVecLin -
    (dotProductBilin K K ((↑) ∘ D.gradingCoeff)).smulRight (D.gradingElement K))

omit [CharZero K] in
theorem rep_apply (x : Fin n → K) : e.rep K x = e.diagonalAction K
    (D.ad K (D.proj K 0 *ᵥ x - ((↑) ∘ D.gradingCoeff ⬝ᵥ x) • D.gradingElement K)) := rfl

/-- The standard representation commutes with extension of scalars from `ℚ` to `K`. -/
theorem map_rep (x : Fin n → ℚ) : (e.rep ℚ x).map (↑) = e.rep K ((↑) ∘ x) := by
  rw [rep_apply, rep_apply, map_diagonalAction, ← map_proj (K := K), ← ratCast_comp_mulVec]
  refine congrArg _ ((D.map_ad _ (Rat.castHom K)).trans (congrArg _ ?_))
  simp [funext_iff, dotProduct, gradingElement]

omit e in
/-- An element `x₀ - t w`, with `x₀` the component of `x` in `P₀`, has degree zero. -/
theorem proj_sub_smul_mem (x : Fin n → K) (t : K) :
    D.proj K 0 *ᵥ x - t • D.gradingElement K ∈ D.gradedPiece K 0 :=
  sub_mem (proj_mulVec_mem 0 x) (Submodule.smul_mem _ t self_mem_degreePart_zero)

/-- The standard representation takes values in the symplectic Lie algebra. -/
theorem rep_mem_sp (x : Fin n → K) : e.rep K x ∈ LieAlgebra.Symplectic.sp (Fin e.g) K := by
  -- The element `y = x₀ - t w` centralises `P₂`. So its action is skew for the form of each
  -- summand, hence for their sum `-J`.
  let y := D.proj K 0 *ᵥ x - ((↑) ∘ D.gradingCoeff ⬝ᵥ x) • D.gradingElement K
  have central (s) (hs : s ∈ D.gradedPiece K 2) : ⁅y, s⁆ = 0 := by
    rw [sub_lie, lie_of_mem_gradedPiece_two _ hs, gradingCoeff_dotProduct_proj, smul_lie,
      mem_degreePart.1 hs]
    module
  have skew (χ) : D.bracketForm χ * -D.ad K y = (D.ad K y)ᵀ * D.bracketForm χ :=
    semiconjBy_bracketForm χ (proj_sub_smul_mem x _) central
  have sum_skew : (e.diagonalAction K (D.ad K y))ᵀ * -J _ K * e.diagonalAction K 1 =
      (e.diagonalAction K 1)ᵀ * -J _ K * e.diagonalAction K (-D.ad K y) := by
    simp only [transpose_diagonalAction_mul, transpose_one, one_mul, mul_one, skew]
  -- By definition `e.rep K x` is the diagonal action of `ad y`, and `1` acts as `1`.
  have rep_skew : (e.rep K x)ᵀ * -J _ K = -J _ K * -e.rep K x := by
    rwa [diagonalAction_one, transpose_one, mul_one, one_mul, map_neg] at sum_skew
  rwa [mul_neg, neg_mul, neg_inj, ← Siegel.mem_sp_iff] at rep_skew

/-- The standard representation preserves brackets. -/
theorem rep_ad (x x' : Fin n → K) :
    e.rep K ⁅x, x'⁆ = e.rep K x * e.rep K x' - e.rep K x' * e.rep K x := by
  -- The right side is the action of `[x₀ - t w, x'₀ - t' w]`. This is `[x₀, x'₀]`, the component of
  -- `[x, x']` in `P₀`, as `w` commutes with `P₀`; and a bracket has no component along `w`.
  simp only [rep_apply, e.diagonalAction_mul (commute_ad_proj (proj_sub_smul_mem _ _) 1), ← map_sub,
    ← D.ad_lie]
  simp [isEndomorphism_proj_zero.mulVec_lie, gradingCoeff_dotProduct_ad,
    lie_gradingElement_of_mem (proj_mulVec_mem 0 _), mem_degreePart_zero.1 (proj_mulVec_mem 0 _)]

/-- The action of a graded automorphism on `H` intertwines those of `x` and of the image of `x`. -/
theorem diagonalAction_mul_rep {g} (hg : D.IsGradedAut g) (x : Fin n → ℝ) :
    e.diagonalAction ℝ g * e.rep ℝ x = e.rep ℝ (g *ᵥ x) * e.diagonalAction ℝ g := by
  simp only [rep_apply, e.diagonalAction_mul (commute_ad_proj (proj_sub_smul_mem _ _) 1),
    e.diagonalAction_mul (hg.commute_proj 1), hg.isHom _, mulVec_sub, mulVec_smul, hg.mulVec_w,
    hg.gradingCoeff_dotProduct, hg.proj_mulVec_mulVec]

/-- The standard representation `rep` maps the pure part of a point `μ` of the domain (its image in
the hermitian symmetric domain) to a point of Siegel space: twice this matrix is a complex structure
on the symplectic sum `H` that the symplectic form polarises. -/
theorem ofMatrix_rep_purePart_mem_domain {μ : Fin n → ℂ} (hμ : μ ∈ D.domain) :
    Siegel.ofMatrix (e.rep ℝ (D.purePart μ)) ∈ (Siegel.datum (Fin e.g)).domain := by
  have pure := isPurePoint_purePart hμ
  set J := D.purePart μ
  have rep_eq : e.rep ℝ J = e.diagonalAction ℝ (D.ad ℝ J) := by
    simp [rep_apply, gradingCoeff_dotProduct_of_isPurePoint pure, degreeProj_mulVec pure.mem]
  have square : ((2 : ℝ) • e.rep ℝ J) ^ 2 = -1 := by
    have scalar : e.diagonalAction ℝ ((4 : ℝ) • D.ad ℝ J ^ 2) = e.diagonalAction ℝ (-1) :=
      e.diagonalAction_congr fun z hz => by rw [pure.sq_eq z hz, neg_mulVec, one_mulVec]
    simpa [rep_eq, sq, e.diagonalAction_mul (commute_ad_proj pure.mem 1), smul_smul,
      diagonalAction_one, show (2 : ℝ) * 2 = 4 by norm_num] using scalar
  -- The Hodge form is the sum of the forms `χ_o [·, [J, ·]]` on the summands.
  let R := e.basis.map ((↑) : ℚ → ℝ)
  let A := blockDiagonal fun o => D.bracketForm (((↑) : ℚ → ℝ) ∘ e.χ o) * D.ad ℝ J
  have form : -Matrix.J (Fin e.g) ℝ * e.rep ℝ J = Rᵀ * A * R := by
    simpa only [diagonalAction_one, transpose_one, Matrix.one_mul, rep_eq] using
      e.transpose_diagonalAction_mul 1 (D.ad ℝ J)
  have nonneg : A.PosSemidef := .blockDiagonal fun o => (e.isPolarization o).posSemidef hμ
  exact Siegel.ofMatrix_mem_domain square (form ▸ nonneg.conjTranspose_mul_mul_same R)

end SymplecticSum

/-! ### The map of Lie algebras -/

/-- The choices that define a map from `D` to a Heisenberg datum, injective on the domain: a
symplectic sum `H`, a pure factor `𝔰` and a totally real field `F`. -/
structure Embedding extends D.SymplecticSum where
  /-- The pure factor `𝔰`, which accounts for the part of the hermitian domain that is not
  determined by the action on `P₁`. -/
  factor : D.HermitianFactor
  isPure : factor.IsPure
  /-- The totally real field `F` to which the scalars of `𝔰` are extended. -/
  extension : factor.datum.WeilRestriction

namespace Embedding

open SymplecticSum

variable {D} (e : D.Embedding)

/-- The ambient datum: the Heisenberg datum of the universal abelian variety of dimension `g`, over
the product of Siegel space and the domain of `𝔰_F`. For each polarisation `o` it has two copies
`x_o`, `y_o` of `H` in degree one and one coordinate in degree two. -/
abbrev ambientDatum := (universalFamily e.extension.datum (Fin e.g)).heisenberg (Option (Fin n))

/-- The rational matrix of the map `Λ` from the Lie algebra `P` of `D` to the ambient Lie algebra of
the embedding `e`; it induces the map of domains. The column `i` is the image of the basis vector
`i` of `P`, given by its components `t`, `x` in degree zero, `v` in degree one and `s` in degree
two. These are the coefficient of the grading element `w`; the image in `𝔰𝔭(H) ⊕ 𝔰_F` (the standard
representation, and the projection onto the pure factor followed by the diagonal embedding); for
each polarisation `χ_o` the image in the summand `o`, put in the first copy `x_o` of `H`, and zero
in the second copy `y_o`; and the values of the forms `χ_o`. -/
def matrix : Matrix e.ambientDatum.Index (Fin n) ℚ := of fun row i =>
  LieAlg.mk (M := e.ambientDatum)
    (t := D.gradingCoeff i)
    (x := Fin.append (Siegel.ofMatrix (e.rep ℚ (Pi.single i 1)))
      ((e.extension.diagonal ℚ * e.factor.π).col i))
    (v := fun
      | .inl (a, .inl o) => e.inclusion o (.inl a) i
      | .inr (a, .inl o) => e.inclusion o (.inr a) i
      | .inl (_, .inr _) | .inr (_, .inr _) => 0)
    (s := fun o => e.χ o i) row

variable (K) in
/-- The homomorphism `Λ` from `P` to the ambient Lie algebra, over the field `K`. An element of `P₀`
goes to its coefficient of the grading element `w`, its action on the symplectic sum `H` of copies
of `P₁`, and its projection to the pure factor `𝔰`. An element of `P₁` goes to its copies in `H`,
and one of `P₂` to its values under the polarisations `χ_o`. Over `ℂ` it induces the map of domains
`toFun`. -/
def hom : (Fin n → K) →ₗ[K] e.ambientDatum.LieAlg K := (e.matrix.map (↑)).mulVecLin

/-- The component of `Λ x` in `𝔰𝔭(H) ⊕ 𝔰_F` is a pair: the coordinates of the matrix
`rep x ∈ 𝔰𝔭(H)` by which `x` acts on the symplectic space `H`, and `y ⊗ 1 ∈ 𝔰 ⊗ F`, where `y` is the
projection of `x` to the pure factor `𝔰` and `F` is the totally real field of the embedding. -/
theorem x_hom (x : Fin n → K) : (e.hom K x).x = Fin.append (Siegel.ofMatrix (e.rep K x))
    (e.extension.diagonal K *ᵥ e.factor.π.map ((↑) : ℚ → K) *ᵥ x) := by
  -- The Siegel rows are the matrix `A` of the standard representation over `ℚ`, which is also its
  -- matrix over `K`. The other rows are the product `B`.
  let A := LinearMap.toMatrix' (Siegel.ofMatrix ∘ₗ e.rep ℚ)
  let B := e.extension.diagonal ℚ * e.factor.π
  have rows : (e.hom K x).x = Fin.append (A.map (↑) *ᵥ x) (B.map (↑) *ᵥ x) := funext fun j => by
    induction j using Fin.addCases <;> simp [A, B, hom, matrix, LieAlg.mk, LieAlg.x, mulVec]
  have siegel : A.map (↑) = LinearMap.toMatrix' (Siegel.ofMatrix ∘ₗ e.rep K) :=
    LinearMap.map_toMatrix' (Rat.castHom K) fun x => by
      simpa [e.map_rep] using (Siegel.ofMatrix_map (Rat.castHom K) (e.rep ℚ x)).symm
  simp [rows, siegel, B, map_mul_ratCast]

section Components

omit [CharZero K]

theorem t_hom (x : Fin n → K) : (e.hom K x).t = (↑) ∘ D.gradingCoeff ⬝ᵥ x := (rfl)
theorem s_hom (x : Fin n → K) : (e.hom K x).s = e.χ.map ((↑) : ℚ → K) *ᵥ x := (rfl)

/-- The component `x_o` of `Λ x` is the image of `x` in the summand `o` of `H`. -/
theorem v_hom_inl (x : Fin n → K) (o) :
    (e.hom K x).v ∘ powerSummand (.inl o) = (e.inclusion o).map (↑) *ᵥ x := by
  ext (a | a) <;> rfl

/-- The components `y_o` of `Λ x` vanish. -/
theorem v_hom_inr (x : Fin n → K) (o) : (e.hom K x).v ∘ powerSummand (.inr o) = 0 := by
  ext (a | a) <;> simp [hom, matrix, LieAlg.mk, LieAlg.v, mulVec]

end Components

/-- In degree one, `Λ` intertwines the restriction of `a` to `P₁` with its diagonal action on each
copy of `H`. -/
theorem v_hom_mulVec (a : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    (e.hom K (a *ᵥ D.proj K 1 *ᵥ x)).v =
      symplecticPower _ (e.diagonalAction K a) *ᵥ (e.hom K x).v := by
  -- Compare the components in each copy `x_o`, `y_o` of `H`, on which the power acts diagonally.
  refine funext_powerSummand ?_
  rintro (o | o) <;> rw [symplecticPower_mulVec_comp]
  · -- The component `x_o` of `Λ x` is `C x`, and `C` intertwines the two actions of `a`: read the
    -- columns of the summand `o` in `diagonalAction_mul_coords`.
    let C := (e.inclusion o).map ((↑) : ℚ → K)
    have block : e.diagonalAction K a * C = C * (a * D.proj K 1) := ext fun i j => by
      simpa [C, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, -blockDiagonal_mul]
        using congr($(e.diagonalAction_mul_coords a) i (j, o))
    simp only [v_hom_inl]
    show C *ᵥ a *ᵥ D.proj K 1 *ᵥ x = e.diagonalAction K a *ᵥ C *ᵥ x
    simp [block]
  · -- The components `y_o` vanish on both sides.
    simp [v_hom_inr]

/-- The component of `Λ x` in `𝔰𝔭(H) ⊕ 𝔰_F` depends only on the component of `x` in `P₀`, as both
`rep` and the projection to the pure factor do. -/
theorem x_hom_proj (x : Fin n → K) : (e.hom K (D.proj K 0 *ᵥ x)).x = (e.hom K x).x := by
  simp only [x_hom, e.rep_apply, gradingCoeff_dotProduct_proj, mulVec_mulVec x (D.proj K 0),
    proj_mul_self 0, e.factor.mulVec_proj_zero]

/-- The component of `Λ x` in degree one depends only on the component of `x` in `P₁`, as the
identity of `P₁` acts on `H` as the identity. -/
theorem v_hom_proj (x : Fin n → K) : (e.hom K (D.proj K 1 *ᵥ x)).v = (e.hom K x).v := by
  simpa [diagonalAction_one] using e.v_hom_mulVec 1 x

/-- The component of `Λ x` in degree two depends only on the component of `x` in `P₂`, as the forms
`χ_o` factor through the projection onto `P₂`. -/
theorem s_hom_proj (x : Fin n → K) : (e.hom K (D.proj K 2 *ᵥ x)).s = (e.hom K x).s := by
  simp [s_hom, ← map_proj (K := K), ← map_mul_ratCast, e.χ_mul_proj]

/-- On real vectors the complex map `Λ` agrees with the real one. -/
theorem hom_ofReal (x : Fin n → ℝ) :
    e.hom ℂ (Complex.ofReal ∘ x) = Complex.ofReal ∘ e.hom ℝ x :=
  (ofReal_comp_ratCast_mulVec e.matrix x).symm

/-- `Λ` preserves degrees: the component of `Λ x` of degree `k` is that of the image of the
component of `x` of degree `k`. -/
theorem hom_eq_mk_hom_proj (x : Fin n → K) : e.hom K x = .mk (e.hom K (D.proj K 0 *ᵥ x)).t
    (e.hom K (D.proj K 0 *ᵥ x)).x (e.hom K (D.proj K 1 *ᵥ x)).v (e.hom K (D.proj K 2 *ᵥ x)).s :=
  LieAlg.ext (gradingCoeff_dotProduct_proj x).symm (e.x_hom_proj x).symm (e.v_hom_proj x).symm
    (e.s_hom_proj x).symm

/-- `Λ` maps `P₀` to degree zero. -/
theorem hom_of_mem_gradedPiece_zero {x : Fin n → K} (hx : x ∈ D.gradedPiece K 0) :
    e.hom K x = .mk (e.hom K x).t (e.hom K x).x 0 0 :=
  (e.hom_eq_mk_hom_proj x).trans (by simp [degreeProj_mulVec hx])

/-- `Λ` maps `P₂` to degree two. -/
theorem hom_of_mem_gradedPiece_two {x : Fin n → K} (hx : x ∈ D.gradedPiece K 2) :
    e.hom K x = .mk 0 0 0 (e.hom K x).s :=
  (e.hom_eq_mk_hom_proj x).trans (by simp [degreeProj_mulVec hx])

/-- For `v ∈ P₁` and `s ∈ P₂` the components of `Λ (v + s)` are those of `Λ v` in degree one and of
`Λ s` in degree two. -/
theorem hom_add_of_mem {v s : Fin n → K} (hv : v ∈ D.gradedPiece K 1)
    (hs : s ∈ D.gradedPiece K 2) : e.hom K (v + s) = .mk 0 0 (e.hom K v).v (e.hom K s).s :=
  (e.hom_eq_mk_hom_proj _).trans (by simp [mulVec_add, degreeProj_mulVec hv, degreeProj_mulVec hs])

/-- `Λ` maps `P₁ ⊕ P₂` to positive degrees. -/
theorem hom_of_mem_radical {x : Fin n → K} (hx : x ∈ D.unipotentRadicalOf K) :
    e.hom K x = .mk 0 0 (e.hom K x).v (e.hom K x).s := by
  rw [e.hom_eq_mk_hom_proj x]
  simp [mem_unipotentRadicalOf_iff.1 hx]

/-- The rows of the matrix of `Λ` that give the component in `𝔰𝔭(H) ⊕ (𝔰 ⊗ F)`, the Lie algebra of
the hermitian datum below the ambient one, define a homomorphism of Lie algebras. -/
theorem isHom_pure : D.IsHom e.ambientDatum.pure.toLieLattice
    ((e.matrix.submatrix (.inr <| .inl ·) id).map ((↑) : ℚ → K)) := by
  -- The bracket of `𝔰𝔭(H) ⊕ 𝔰_F` is computed in each summand, and the components `A` and `B` of
  -- the map both preserve it.
  refine LieLattice.isHom_iff_mulVec.2 fun x x' => ?_
  let A (y) := Siegel.ofMatrix (e.rep K y)
  let B := e.extension.diagonal K * e.factor.π.map ((↑) : ℚ → K)
  have components (y) : (e.hom K y).x = Fin.append (A y) (B *ᵥ y) := by rw [x_hom, mulVec_mulVec]
  have symplectic : A ⁅x, x'⁆ = ⁅A x, A x'⁆ := by
    apply Siegel.toMatrix_injective
    simpa only [A, Siegel.toMatrix_lie, Siegel.toMatrix_ofMatrix (e.rep_mem_sp _)]
      using! e.rep_ad x x'
  have factor : D.IsHom e.extension.datum.toLieLattice B :=
    (e.extension.isHom_diagonal K).mul e.factor.isHom_map
  -- The rows in question give the component `.x` of `Λ`.
  change (e.hom K ⁅x, x'⁆).x = e.ambientDatum.pure.ad K (e.hom K x).x *ᵥ (e.hom K x').x
  simp only [components, symplectic, factor.mulVec_lie]
  exact (LieLattice.append_lie_append ..).symm

/-- The homomorphism `Λ` of the embedding respects the bracket of degree zero with degree one. Let
`Λ x` have the components `t w'` and `y ∈ 𝔰𝔭(H) ⊕ 𝔰_F` in degree zero, and let `v` be the component
of `Λ x'` in degree one (the field `.v`). Then that of `Λ [x₀, x'₁]` is `t v + y · v`, where
`x₀ ∈ P₀` and `x'₁ ∈ P₁` are the components of `x` and `x'`. -/
theorem v_hom_lie (x x' : Fin n → K) : (e.hom K ⁅D.proj K 0 *ᵥ x, D.proj K 1 *ᵥ x'⁆).v =
    (e.hom K x).t • (e.hom K x').v + e.ambientDatum.rep K (e.hom K x).x *ᵥ (e.hom K x').v := by
  -- The ambient pure part acts on each copy of `H` through its Siegel coordinates, those of
  -- `rep x`.
  have siegel : Siegel.toMatrix ((e.hom K x).x ∘ Fin.castAdd _) = e.rep K x := by
    simp [x_hom, Function.comp_def, Siegel.toMatrix_ofMatrix (e.rep_mem_sp _)]
  rw [rep_heisenberg, rep_universalFamily, siegel, e.rep_apply, ← v_hom_mulVec, ← e.v_hom_proj x']
  simp [mem_degreePart.1 (proj_mulVec_mem 1 x'), t_hom, sub_mulVec, smul_mulVec, -mulVec_mulVec]

/-- `Λ` respects the bracket on degree one: the ambient pairing of the components of `Λ x` and
`Λ x'` in degree one is the image of `[x₁, x'₁]`, where `x₁` and `x'₁` are the components in
`P₁`. -/
theorem pairing_v_hom (x x' : Fin n → K) : e.ambientDatum.pairing K (e.hom K x).v (e.hom K x').v =
    (e.hom K ⁅D.proj K 1 *ᵥ x, D.proj K 1 *ᵥ x'⁆).s := funext fun o => by
  -- Only the copy `x_o` of `H` contributes to the `o`-th coordinate; `C` is the map to it.
  let C := (e.inclusion o).map ((↑) : ℚ → K)
  have form : Cᵀ * -J (Fin e.g) K * C = D.bracketForm ((↑) ∘ e.χ o) := ext fun i j =>
    congr($e.map_symplectic (i, o) (j, o)).trans (blockDiagonal_apply_eq ..)
  calc e.ambientDatum.pairing K (e.hom K x).v (e.hom K x').v o
      = C *ᵥ x ⬝ᵥ -J (Fin e.g) K *ᵥ C *ᵥ x' := by
        simp [pairing_heisenberg, v_hom_inl, v_hom_inr, C, bilinForm_apply, map_intCast_J,
          neg_mulVec, -mulVec_mulVec]
    _ = x ⬝ᵥ D.bracketForm ((↑) ∘ e.χ o) *ᵥ x' := by
        rw [← dotProduct_transpose_mul_mul_mulVec, form]
    _ = _ := dotProduct_bracketForm_mulVec ..

/-- **`Λ` is a homomorphism of Lie algebras.** -/
theorem hom_ad (x x' : Fin n → K) : e.hom K ⁅x, x'⁆ = ⁅e.hom K x, e.hom K x'⁆ := by
  -- Compare the components of each degree `k`. That of `[x, x']` is `∑ [xᵢ, x'ⱼ]` over `i + j = k`.
  -- Let `X` and `X'` be the images of `x` and `x'`.
  set X := e.hom K x
  set X' := e.hom K x'
  have degree_one : D.proj K 1 *ᵥ ⁅x, x'⁆ =
      ⁅D.proj K 0 *ᵥ x, D.proj K 1 *ᵥ x'⁆ - ⁅D.proj K 0 *ᵥ x', D.proj K 1 *ᵥ x⁆ := by
    simp [proj_mulVec_lie, proj_eq_zero, sub_eq_add_neg]
  have degree_two : D.proj K 2 *ᵥ ⁅x, x'⁆ = ⁅D.proj K 0 *ᵥ x, D.proj K 2 *ᵥ x'⁆ +
      ⁅D.proj K 1 *ᵥ x, D.proj K 1 *ᵥ x'⁆ - ⁅D.proj K 0 *ᵥ x', D.proj K 2 *ᵥ x⁆ := by
    simp [proj_mulVec_lie, sub_eq_add_neg]
  -- An element of `P₀` acts on `P₂` by twice its coefficient `t` of `w`.
  have acts (y z) : (e.hom K ⁅D.proj K 0 *ᵥ y, D.proj K 2 *ᵥ z⁆).s =
      (2 * (e.hom K y).t) • (e.hom K z).s := by
    simp [lie_of_mem_gradedPiece_two _ (proj_mulVec_mem 2 z), gradingCoeff_dotProduct_proj,
      s_hom_proj, t_hom]
  have v_eq := calc
    (e.hom K ⁅x, x'⁆).v = (e.hom K (D.proj K 1 *ᵥ ⁅x, x'⁆)).v := (e.v_hom_proj _).symm
    _ = (X.t • X'.v + e.ambientDatum.rep K X.x *ᵥ X'.v) -
          (X'.t • X.v + e.ambientDatum.rep K X'.x *ᵥ X.v) := by
      rw [degree_one, map_sub, ← v_hom_lie, ← v_hom_lie]
      rfl
    _ = ⁅X, X'⁆.v := by
      rw [LieAlg.v_lie]
      abel
  have s_eq := calc
    (e.hom K ⁅x, x'⁆).s = (e.hom K (D.proj K 2 *ᵥ ⁅x, x'⁆)).s := (e.s_hom_proj _).symm
    _ = (2 * X.t) • X'.s + e.ambientDatum.pairing K X.v X'.v - (2 * X'.t) • X.s := by
      simp [X, X', degree_two, acts, pairing_v_hom]
    _ = ⁅X, X'⁆.s := by
      rw [LieAlg.s_lie]
      abel
  exact LieAlg.ext (gradingCoeff_dotProduct_ad x x') (e.isHom_pure.mulVec_lie x x') v_eq s_eq

/-- `Λ` intertwines the exponential of an element `y` of `P₁ ⊕ P₂` with that of `Λ y`. -/
theorem hom_innerAut {𝕜 : Type} [RCLike 𝕜] {y : Fin n → 𝕜} (hy : y ∈ D.unipotentRadicalOf 𝕜) (x) :
    e.hom 𝕜 (D.innerAut 𝕜 y *ᵥ x) =
      e.ambientDatum.expAd (e.hom 𝕜 y).v (e.hom 𝕜 y).s (e.hom 𝕜 x) := by
  rw [expAd_eq_add_lie_add_half_lie_lie _ _ _ _ (e.hom_of_mem_radical hy),
    innerAut_eq_of_mem_unipotentRadicalOf hy]
  simp [sq, add_mulVec, smul_mulVec, ← mulVec_mulVec, hom_ad]

/-! ### The grading elements -/

/-- The *shift* `δ`: the grading element `w'` of the ambient datum if the grading element `w` of `D`
is zero, and zero otherwise. So `δ = w' - Λ w` for `Λ = e.hom` (`hom_add_shift`). It corrects the
map of domains in the pure case `w = 0`. -/
def shift (R : Type) [CommRing R] : e.ambientDatum.LieAlg R :=
  .mk (if D.w = 0 then 1 else 0) 0 0 0

/-- The image of the grading element `w` and the shift `δ` add up to the ambient grading element
`w' = (1, 0, 0, 0)`. -/
theorem hom_add_shift : e.hom K (D.gradingElement K) + e.shift K = .mk 1 0 0 0 := by
  by_cases zero : D.w = 0
  · simp [shift, zero, gradingElement_eq_zero zero]
  -- A nonzero `w` has coefficient one, so `rep w = 0`.
  have rep_eq : e.rep K (D.gradingElement K) = 0 := by
    simp [e.rep_apply, gradingCoeff_dotProduct_w zero, degreeProj_mulVec self_mem_degreePart_zero]
  have x_eq : (e.hom K (D.gradingElement K)).x = 0 := by
    rw [x_hom, rep_eq, e.factor.map_mulVec_w]
    exact funext (Fin.addCases (by simp) (by simp))
  rw [e.hom_of_mem_gradedPiece_zero self_mem_degreePart_zero, t_hom,
    gradingCoeff_dotProduct_w zero, x_eq]
  simp [shift, zero]

/-- The shift commutes with the image of `Λ`, for `P = P₀` if `w = 0`. -/
theorem shift_lie (x : Fin n → K) : ⁅e.shift K, e.hom K x⁆ = 0 := by
  by_cases zero : D.w = 0
  · rw [e.hom_of_mem_gradedPiece_zero
      (mem_degreePart_zero.2 (by rw [gradingElement_eq_zero zero, zero_lie]))]
    ext1 <;> simp [shift, ← ad_mulVec]
  · simp [shift, zero]

/-- The exponential of the image of an element of `P₁ ⊕ P₂` fixes the shift. -/
theorem expAd_shift {y : Fin n → K} (hy : y ∈ D.unipotentRadicalOf K) :
    e.ambientDatum.expAd (e.hom K y).v (e.hom K y).s (e.shift K) = e.shift K := by
  rw [expAd_eq_add_lie_add_half_lie_lie _ _ _ _ (e.hom_of_mem_radical hy), ← lie_skew, shift_lie]
  simp

/-! ### The kernel and the inverse -/

/-- The kernel `𝔨` of `Λ = e.hom` is a pure ideal, that is, an ideal that lies in `P₀`. -/
theorem isPureIdeal_ker : D.IsPureIdeal (e.hom ℚ).ker where
  isIdeal := ⟨le_top, fun a _ y hy => by simp [hom_ad, LinearMap.mem_ker.1 hy]⟩
  le y (zero : e.hom ℚ y = 0) := by
    -- The components of `y` in `P₁` and `P₂` are recovered from `Λ y`, so they vanish.
    obtain ⟨ξ, dual⟩ := e.exists_mul_χ
    have abelian : e.inclusion none *ᵥ y = 0 := by simpa [zero] using (e.v_hom_inl y none).symm
    have toric : e.χ *ᵥ y = 0 := congr(($zero).s)
    have pure : y = D.proj ℚ 0 *ᵥ y := by
      simpa [abelian, toric, -mulVec_mulVec] using e.eq_proj_zero_add dual y
    exact pure ▸ proj_mulVec_mem 0 y

/-- The projection `κ` onto the kernel `𝔨` of `Λ` that is orthogonal for the Killing form. -/
def kernelProj : Matrix (Fin n) (Fin n) ℚ := D.toLieLattice.proj (e.hom ℚ).ker

theorem isIdempotentElem_kernel : IsIdempotentElem e.kernelProj :=
  isIdempotentElem_orthogonalProj ..

theorem matrix_mul_kernel : e.matrix * e.kernelProj = 0 := ext_iff_mulVec.2 fun x => by
  simpa [← mulVec_mulVec] using! (orthogonalProj_mem x : e.kernelProj *ᵥ x ∈ (e.hom ℚ).ker)

theorem hom_kernel (x : Fin n → K) : e.hom K (e.kernelProj.map (↑) *ᵥ x) = 0 := by
  simp [hom, ← map_mul_ratCast, matrix_mul_kernel]

/-- The projection `κ` preserves brackets, as it is an idempotent that commutes with every
`ad x`. -/
theorem isEndomorphism_kernel : D.IsEndomorphism (e.kernelProj.map ((↑) : ℚ → K)) :=
  have central : e.kernelProj ∈ D.centroid ℚ :=
    proj_mem_centroid e.isPureIdeal_ker.isIdeal
  (isHom_of_mem_centroid_of_isIdempotentElem central e.isIdempotentElem_kernel).map (Rat.castHom K)

/-- The projection `κ` vanishes on the grading element, which commutes with `𝔨 ⊆ P₀`. -/
theorem kernel_mulVec_w : e.kernelProj.map (↑) *ᵥ D.gradingElement K = 0 :=
  e.isPureIdeal_ker.map_proj_mulVec_eq_zero e.isPureIdeal_ker.piBaseChange.w_mem_centralizer

/-- The projection `κ` vanishes on the pure parts of the points of the domain. -/
theorem kernel_mulVec_purePart {μ} (hμ : μ ∈ D.domain) :
    e.kernelProj.map (↑) *ᵥ D.purePart μ = 0 := by
  -- They commute with the kernel `𝔨` of `Λ`, which projects to zero in the pure factor.
  refine e.isPureIdeal_ker.map_proj_mulVec_eq_zero <|
    e.isPure.mem_centralizer e.isPureIdeal_ker (fun x (zero : e.hom ℚ x = 0) => ?_) μ hμ
  -- The last coordinates of `(Λ x).x` are those of `π x ⊗ 1` (`x_hom`).
  have diagonal : e.extension.diagonal ℚ *ᵥ e.factor.π *ᵥ x = 0 := funext fun j => by
    simpa only [x_hom, Fin.append_right] using! congr(($zero).x (Fin.natAdd _ j))
  show e.factor.π *ᵥ x = 0
  exact e.extension.injective_diagonal (diagonal.trans (mulVec_zero _).symm)

/-- The projection `κ` onto the kernel `𝔨` of `Λ` (`kernelProj`) vanishes at every point of the
domain. -/
theorem kernel_mulVec_of_mem_domain {μ} (hμ : μ ∈ D.domain) : e.kernelProj.map (↑) *ᵥ μ = 0 := by
  -- It sees only the component `-i J - w / 2` of degree zero, and it kills both `w` and `J`.
  rw [← mul_proj_zero_of_isHom e.isEndomorphism_kernel e.kernel_mulVec_w, ← mulVec_mulVec,
    proj_zero_mulVec hμ, point_zero_zero_eq_smul_sub_gradingElement]
  simp [mulVec_sub, mulVec_neg, mulVec_smul, kernel_mulVec_w, ← ofReal_comp_ratCast_mulVec,
    e.kernel_mulVec_purePart hμ]

/-- The matrix `(Λᵀ Λ + κᵀ κ)⁻¹ Λᵀ` of the map back `ψ`, a left inverse of `Λ` modulo its kernel.
Its entries serve to bound heights and denominators in `P` in terms of those in the ambient Lie
algebra. -/
def mapBackMatrix : Matrix (Fin n) e.ambientDatum.Index ℚ :=
  (e.matrixᵀ * e.matrix + e.kernelProjᵀ * e.kernelProj)⁻¹ * e.matrixᵀ

/-- The product of `mapBackMatrix` and `Λ` is `1 - κ`. -/
theorem mapBackMatrix_mul_matrix : e.mapBackMatrix * e.matrix = 1 - e.kernelProj := by
  -- Let `Λ` be the matrix of the map and `κ` the projection onto its kernel. The inverted matrix
  -- `G` is the Gram matrix of the injective map `(Λ, κ)`, and `G (1 - κ) = Λᵀ Λ`.
  have injective : Function.Injective (fromRows e.matrix e.kernelProj).mulVecLin :=
    (injective_iff_map_eq_zero _).2 fun x zero => by
      obtain ⟨image, kernel⟩ : e.matrix *ᵥ x = 0 ∧ e.kernelProj *ᵥ x = 0 := by
        simpa [funext_iff] using zero
      have regular := e.isPureIdeal_ker.isSemisimpleSubalgebra.nondegenerate
      exact (regular.orthogonalProj_eq_self_iff.2 image).symm.trans kernel
  set G := e.matrixᵀ * e.matrix + e.kernelProjᵀ * e.kernelProj
  have gram : G.PosDef := by
    simpa [transpose_fromRows, fromCols_mul_fromRows] using
      PosDef.conjTranspose_mul_self _ injective
  have normal : G * (1 - e.kernelProj) = e.matrixᵀ * e.matrix := by
    simp [G, mul_sub, add_mul, Matrix.mul_assoc, matrix_mul_kernel, e.isIdempotentElem_kernel.eq]
  rw [← nonsing_inv_mul_cancel_left G (1 - e.kernelProj) ((isUnit_iff_isUnit_det G).1 gram.isUnit),
    normal, mapBackMatrix, Matrix.mul_assoc]

variable (K) in
/-- The *map back* `ψ`: the linear map, over the field `K`, from the Lie algebra of the ambient
datum to the Lie algebra `P` of `D` that recovers a vector from its image under the embedding `Λ`,
up to the kernel of `Λ` (`mapBack_hom`). It serves to pull ambient points, subalgebras and
automorphisms back to `D`. -/
def mapBack : e.ambientDatum.LieAlg K →ₗ[K] Fin n → K := (e.mapBackMatrix.map (↑)).mulVecLin

/-- The map back inverts `Λ` modulo its kernel: `ψ (Λ x) = x - κ x`. -/
theorem mapBack_hom (x : Fin n → K) : e.mapBack K (e.hom K x) = x - e.kernelProj.map (↑) *ᵥ x := by
  simp [mapBack, hom, ← map_mul_ratCast, mapBackMatrix_mul_matrix, Matrix.map_sub,
    sub_mulVec]

/-- The map back vanishes on the shift, which is orthogonal to the image of `Λ`. -/
theorem mapBack_shift : e.mapBack K (e.shift K) = 0 := by
  have orthogonal : e.matrixᵀ.map (↑) *ᵥ e.shift K = 0 := by
    by_cases zero : D.w = 0 <;>
      simp [funext_iff, shift, zero, mulVec, dotProduct, LieAlg.mk, matrix, gradingCoeff,
        Function.swap]
  rw [mapBack, mapBackMatrix, map_mul_ratCast, mulVecLin_apply, ← mulVec_mulVec, orthogonal,
    mulVec_zero]

/-- An element of `P` is determined by its images under `Λ` and `κ`. -/
theorem ext_of_hom {x y : Fin n → K} (image : e.hom K x = e.hom K y)
    (kernel : e.kernelProj.map (↑) *ᵥ x = e.kernelProj.map (↑) *ᵥ y) : x = y := by
  simpa [mapBack_hom, kernel] using congrArg (e.mapBack K) image

/-! ### The map of domains -/

/-- The map of domains. A point of the domain of `D` is a Hodge cocharacter `μ ∈ P_ℂ`; its image is
the ambient point with the cocharacter `Λ μ - δ / 2`. Here `δ` is the `shift`: it vanishes unless
the grading element `w` of `D` does, and then supplies the term `-w' / 2` that every ambient
cocharacter has, `w'` being the ambient grading element. -/
def toFun (μ : Fin n → ℂ) : e.ambientDatum.Point :=
  Point.ofCocharacter (e.hom ℂ μ - (2⁻¹ : ℂ) • e.shift ℂ)

/-- The image `e.toFun μ` of a point `μ` under the map of domains is written `e μ`. -/
instance : CoeFun D.Embedding fun e => (Fin n → ℂ) → e.ambientDatum.Point := ⟨toFun⟩

/-- The image of a point `μ` of the domain of `D` in the hermitian symmetric domain below the
ambient mixed domain: apply the embedding and forget the coordinates of degrees one and two. That
domain is the product of Siegel space and the domain of `𝔰_F`. -/
abbrev toPure (μ : Fin n → ℂ) : Fin (Siegel.spDim (Fin e.g) + e.extension.lieDim) → ℝ := (e μ).y

/-- One plus the norm of the image of `μ` in the ambient hermitian symmetric domain. It measures how
close `μ` is to the boundary. -/
def pureSize (μ : Fin n → ℂ) : ℝ := 1 + ‖e.toPure μ‖

theorem one_le_pureSize (μ : Fin n → ℂ) : 1 ≤ e.pureSize μ := le_add_of_nonneg_right (norm_nonneg _)

/-! ### Size -/

/-- An embedding has size at most `b` if both data, the symplectic sum, the pure factor and the
matrices do. This bounds dimensions and the heights of rational entries. -/
structure SizeLE (b : ℕ) : Prop extends source : D.SizeLE b, sum : e.toSymplecticSum.SizeLE b where
  /-- The ambient datum has size at most `b`. -/
  datum : e.ambientDatum.SizeLE b
  /-- The matrix of `Λ` has size at most `b`. -/
  matrix : e.matrix.RatSizeLE b
  /-- The matrix of the map back `ψ` has size at most `b`. -/
  mapBackMatrix : e.mapBackMatrix.RatSizeLE b
  /-- The pure factor has size at most `b`. -/
  factor : e.factor.SizeLE b

end Embedding

end GradedShimuraDatum
