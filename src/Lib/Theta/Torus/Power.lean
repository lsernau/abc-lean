import Lib.Theta.Marking.Existence
import Lib.Abelian.Torus.Rosati
import Lib.Analysis.SumBounds
import Lib.LinearAlgebra.PositiveForm.Determinant

/-!
# Powers of a principally polarised torus

This file describes the `I`-th power of the torus with period matrix `τ`, for a finite set `I`. Its
period matrix is block diagonal (`SiegelSpace.power`), and its real coordinates are ordered so that
the sum of the symplectic forms of the factors is the standard one. A matrix acts on all factors at
once through `Matrix.symplecticPower`.

The theta nulls of the power are products of those of `τ` (`SiegelSpace.thetaNull_power`). Let an
automorphism `σ` of `ℂ` carry the abelian variety of `τ` to that of `τ'`. A marking (`IsMarking`) is
the matrix, over the profinite integers, of the induced map on torsion points. It gives a marking of
the powers (`SiegelSpace.IsMarking.power`). Powers are used for the endomorphism estimate of Masser
and Wüstholz, hence for the generalised Szpiro conjecture (`New.Abelian.FaltingsHeight.Main`), and
for mixed Shimura varieties.
-/

open Matrix

noncomputable section

variable {ι I R : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] [CommRing R]

/-! ### Powers of a symplectic space -/

/-- The inclusion of the indices of the real coordinates of the `l`-th factor into those of the
power. -/
abbrev powerSummand (l : I) : ι ⊕ ι → ι × I ⊕ ι × I := Sum.map (·, l) (·, l)

omit [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] in
/-- Renaming the factors by `f` carries the indices of the factor `l` to those of the factor
`f l`. -/
theorem map_comp_powerSummand (f : I → I) (l : I) :
    Sum.map (Prod.map id f) (Prod.map id f) ∘ powerSummand (ι := ι) l = powerSummand (f l) :=
  Sum.map_comp_map ..

namespace Matrix

variable (I) in
/-- The block diagonal matrix `A ⊗ 1` by which an endomorphism `A` of the standard symplectic space
acts on every summand of its `I`-th power, as a homomorphism of algebras. -/
abbrev symplecticPower :
    Matrix (ι ⊕ ι) (ι ⊕ ι) R →ₐ[R] Matrix (ι × I ⊕ ι × I) (ι × I ⊕ ι × I) R :=
  tensorOne (.sumProdDistrib ι ι I)

variable (A : Matrix (ι ⊕ ι) (ι ⊕ ι) R)

/-- The matrix `symplecticPower I A` acts as `A` on each summand. -/
theorem symplecticPower_mulVec_comp (x : ι × I ⊕ ι × I → R) (l : I) :
    (symplecticPower I A *ᵥ x) ∘ powerSummand l = A *ᵥ x ∘ powerSummand l := by
  rw [tensorOne_apply, reindex_apply, submatrix_mulVec_equiv]
  ext (a | a) <;> exact blockDiagonal_mulVec_apply (fun _ => A) _ _ l

/-- The symplectic form of a power is the sum of the symplectic forms of the summands. -/
theorem _root_.bilinForm_neg_J_power (x y : ι × I ⊕ ι × I → R) :
    bilinForm (-J _ ℤ) x y = ∑ l, bilinForm (-J _ ℤ) (x ∘ powerSummand l) (y ∘ powerSummand l) := by
  simp [↓bilinForm_neg_J, dotProduct, Fintype.sum_prod_type_right]

omit [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] [CommRing R] in
/-- Two vectors of a power are equal if they have the same component in each summand. -/
theorem _root_.funext_powerSummand {x y : ι × I ⊕ ι × I → R}
    (eq : ∀ l, x ∘ powerSummand l = y ∘ powerSummand l) : x = y := by
  ext (⟨a, l⟩ | ⟨a, l⟩)
  exacts [congrFun (eq l) (.inl a), congrFun (eq l) (.inr a)]

/-- The matrix that takes the component `l` of a vector of a power from its component `f l`
commutes with each block diagonal matrix that has the same block `A` on every summand. -/
theorem commute_symplecticPower (f : I → I) :
    Commute (symplecticPower I A) ((symplecticComap _ (Prod.map id f)).map (↑)) := by
  refine ext_iff_mulVec.2 fun v => funext_powerSummand fun l => ?_
  simp only [← mulVec_mulVec, symplecticComap_mulVec, symplecticPower_mulVec_comp,
    Function.comp_assoc, map_comp_powerSummand]

/-- The block diagonal power of the standard symplectic matrix is the standard symplectic matrix. -/
theorem symplecticPower_J : symplecticPower I (J ι R) = J (ι × I) R := by
  -- In each of the four blocks of `J`, the entry at `(i, l)`, `(j, k)` is the entry of `J ι R` at
  -- `i`, `j` within one summand, and vanishes between two summands.
  ext (⟨i, l⟩ | ⟨i, l⟩) (⟨j, k⟩ | ⟨j, k⟩)
  all_goals
    obtain rfl | ne := eq_or_ne l k
    · simp [tensorOne_apply, blockDiagonal_apply, J, Matrix.one_apply]
    · simp [tensorOne_apply, blockDiagonal_apply, J, ne]

end Matrix

/-! ### Powers of a torus -/

namespace SiegelSpace

variable (τ : SiegelSpace ι)

variable (I) in
/-- The period matrix of the `I`-th power of the torus: block diagonal, with `τ` in each block. -/
def power : SiegelSpace (ι × I) where
  val := blockDiagonal fun _ => τ.val
  isSymm := by simp [Matrix.IsSymm, τ.isSymm.eq]
  posDef_im := by
    rw [blockDiagonal_map _ _ Complex.zero_im, ← kronecker_one]
    exact τ.posDef_im.kronecker .one

/-- The complex structure of a power acts on each summand as the complex structure of `τ`. -/
theorem complexStructure_power :
    (τ.power I).complexStructure = symplecticPower I τ.complexStructure := by
  -- Through the period map both sides are multiplication by `i`.
  have component (x i) (l : I) :
      (τ.power I).periodMap x (i, l) = τ.periodMap (x ∘ powerSummand l) i := by
    simp [periodMap_apply, power, blockDiagonal_mulVec_apply, Function.comp_def]
  refine ext_iff_mulVec.2 fun x => (τ.power I).periodMap.injective (funext fun ⟨i, l⟩ => ?_)
  rw [periodMap_complexStructure_mulVec]
  simp [periodMap_complexStructure_mulVec, component, symplecticPower_mulVec_comp]

/-- The torus of `τ` is a factor of level one (`IsPolarizedQuotient`) of each of its powers: the
projection `π` to the `l`-th component is a homomorphism, and `π π† = 1` for its adjoint `π†`, the
inclusion. -/
theorem isPolarizedQuotient_summand (l : I) :
    (τ.power I).IsPolarizedQuotient τ (symplecticComap _ (·, l)) 1 where
  hom := ext_iff_mulVec.2 fun _ => by
    -- The complex structure of the power acts on the component `l` as that of `τ`.
    simp only [← mulVec_mulVec, symplecticComap_mulVec, complexStructure_power,
      symplecticPower_mulVec_comp]
  pos := one_pos
  mul_adjoint := by
    rw [symplecticAdjoint_symplecticComap]
    ext (_ | _) (_ | _) <;> simp [symplecticComap, Matrix.mul_apply, Matrix.one_apply]

/-! ### Theta constants and markings -/

omit [DecidableEq ι] in
/-- The theta constant of level `M` of a power with characteristic `c` is the product of the theta
constants of `τ` whose characteristics are the components of `c`. -/
theorem thetaNull_power (M : ℕ) (c : ThetaChar (ι × I) M) :
    (τ.power I).thetaNull M c = ∏ l, τ.thetaNull M (c ∘ powerSummand l) := by
  -- The lattice is the product of the lattices of the summands, and the exponent of a term is the
  -- sum of their exponents, as the period matrix is block diagonal. So the series is the product
  -- of their series.
  let e : (I → ι → ℤ) ≃ (ι × I → ℤ) := (Equiv.piComm _).trans (Equiv.curry ..).symm
  have dot_eq (u w : ι × I → ℂ) : u ⬝ᵥ w = ∑ l, (fun i ↦ u (i, l)) ⬝ᵥ fun i ↦ w (i, l) :=
    Fintype.sum_prod_type_right _
  have term_eq (n : I → ι → ℤ) : (τ.power I).thetaTerm c.toReal 0 (e n) =
      ∏ l, τ.thetaTerm (c.toReal ∘ powerSummand l) 0 (n l) := by
    simp [thetaTerm, e, power, dot_eq, blockDiagonal_mulVec_apply, ← Complex.exp_sum,
      ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [thetaNull, theta, ← e.tsum_eq, tsum_congr term_eq]
  exact (RCLike.hasSum_pi_prod fun l ↦ (τ.summable_thetaTerm _ 0).hasSum).tsum_eq

variable {τ} in
/-- If `u` is a marking of `σ` from `τ` to `τ'`, its block diagonal power is a marking between the
`I`-th powers of the two tori. -/
theorem IsMarking.power {σ : ℂ ≃+* ℂ} {τ' : SiegelSpace ι} {u : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt}
    (hu : IsMarking σ τ τ' u) : IsMarking σ (τ.power I) (τ'.power I) (symplecticPower I u) := by
  -- The complex structures and the polarisation are block diagonal too.
  rw [IsMarking, complexStructure_power, complexStructure_power, ← symplecticPower_J, ← map_neg]
  exact (hu.one_kronecker I).submatrix _

/-- An automorphism of `ℂ` that fixes a torus with its structure of level `N` also fixes its powers
with theirs. -/
theorem levelStabilizer_le_power (N : ℕ) [NeZero N] :
    τ.levelStabilizer N ≤ (τ.power I).levelStabilizer N :=
  fun _ ⟨_, hu, congr⟩ => ⟨_, hu.power, map_tensorOne_eq_one congr⟩

end SiegelSpace
