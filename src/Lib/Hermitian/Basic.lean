import Definitions.Shimura.Pure
import Lib.Complex.ChartedSet
import Lib.Group.Congruence
import Lib.Lie.Subspace
import Lib.LinearAlgebra.Denominator.Projector
import Lib.LinearAlgebra.Integral.Action
import Lib.Optimal.ClosedSets.Zariski

/-!
# Hermitian symmetric domains with an integral structure

This file makes `Rⁿ` a Lie algebra for a Lie lattice and defines congruence subgroups and weakly
special subdomains of the hermitian data of `Definitions.Shimura.Pure`, which take the place of
adjoint Shimura data.

A *Lie lattice* `L` is a Lie algebra structure on `ℤⁿ`; `𝔤_R = Rⁿ` is its extension to a ring `R`,
and `B` is the Killing form. A *period point* is a `y ∈ 𝔤_ℝ` with `(ad y)³ = -ad y` for which
`θ_y = 1 + 2 (ad y)²` is a Cartan involution, that is, the *Hodge form* `-B(x, θ_y x)` is positive
definite. A *datum* `D` is a Lie lattice with a chosen period point, and its `domain` is the
connected component of that point among the period points. For `𝔰𝔩₂` this is one sheet of a
hyperboloid, a model of the upper half-plane. The weakly special subdomains (`slice`) are
intersections of the domain with translates of rational subalgebras.
Most of `Lib.Hermitian` is built on these definitions.

Reference: Viviani, A tour on Hermitian symmetric manifolds, 2013, Def. 2.15 (after Satake 1980);
Milne, Introduction to Shimura varieties, 2017, Thm 1.21; weakly special: Moonen, Linearity
properties of Shimura varieties I, 1998.
-/

open Matrix

noncomputable section

/-! ### Lie lattices -/

attribute [class] LieLattice

namespace LieLattice

variable {n : ℕ} (L : LieLattice n)

section Bracket

variable {R S : Type} [CommRing R] [CommRing S] (x x' : Fin n → R)

theorem ad_eq_sum : L.ad R x = ∑ i, x i • (L.c i).map (↑) := rfl

/-- The entry `(k, j)` of `ad x` is the linear form in `x` whose coefficients are the structure
constants `L.c i k j`. -/
theorem ad_apply (k j : Fin n) : L.ad R x k j = ∑ i, x i * L.c i k j := by
  simp [ad_eq_sum, Matrix.sum_apply]

@[fun_prop]
theorem continuous_ad [TopologicalSpace R] [IsTopologicalRing R] : Continuous (L.ad R) :=
  (L.ad R).continuous_on_pi

theorem ad_single (i : Fin n) : L.ad R (Pi.single i 1) = (L.c i).map (↑) := by
  simp [ad]

/-- The adjoint representation commutes with a change of the coefficient ring. -/
theorem map_ad (f : R →+* S) : (L.ad R x).map f = L.ad S (f ∘ x) := by
  ext i j
  simp [ad_apply]

/-- The bracket `⁅x, y⁆` of two vectors is that of the Lie lattice at hand. -/
@[default_instance]
instance (priority := high) instBracketForallFin [L : LieLattice n] :
    Bracket (Fin n → R) (Fin n → R) :=
  ⟨fun x y ↦ L.ad R x *ᵥ y⟩

/-- The bracket in terms of the structure constants. -/
theorem lie_apply (k : Fin n) : ⁅x, x'⁆ k = ∑ j, ∑ i, x i * L.c i k j * x' j := by
  simp [Bracket.bracket, ad_apply, mulVec, dotProduct, Finset.sum_mul]

/-- A linear map is a homomorphism if the images of the basis vectors satisfy the commutation
relations of the lattice, since both sides are bilinear. -/
theorem map_lie_of_single {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤] {f : (Fin n → R) →ₗ[R] 𝔤}
    (relation : ∀ i j, ⁅f (Pi.single i 1), f (Pi.single j 1)⁆ = ∑ k, L.c i k j • f (Pi.single k 1))
    (x y : Fin n → R) : f ⁅x, y⁆ = ⁅f x, f y⁆ := by
  have expand (z) : f z = ∑ i, z i • f (Pi.single i 1) := by
    simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']
  rw [expand, expand x, expand y]
  simp only [lie_apply, sum_lie, lie_sum, smul_lie, lie_smul, relation,
    Finset.sum_smul, Finset.smul_sum,
    ← Int.cast_smul_eq_zsmul R, smul_smul, ← mul_assoc, mul_comm _ (y _)]
  exact Finset.sum_comm_cycle.symm

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- The Jacobi identity: `ad` is a homomorphism. -/
theorem ad_lie : L.ad R ⁅x, x'⁆ = L.ad R x * L.ad R x' - L.ad R x' * L.ad R x := by
  refine L.map_lie_of_single (f := L.ad R) (fun i j ↦ ?_) x x'
  simpa only [ad_single, map_sub, map_mul, map_sum, map_zsmul] using!
    congrArg (Int.castRingHom R).mapMatrix (L.jac i j)

/-- `Rⁿ` is a Lie ring under the bracket of the Lie lattice `L` at hand, not under the commutator of
the pointwise product. -/
instance (priority := high) instLieRingForallFin [L : LieLattice n] : LieRing (Fin n → R) where
  add_lie x y z := by simp only [Bracket.bracket, map_add, add_mulVec]
  lie_add x := mulVec_add _
  lie_self x := funext fun k ↦ by
    -- The terms of `(i, j)` and `(j, i)` cancel, and those on the diagonal vanish.
    rw [lie_apply, ← Fintype.sum_prod_type']
    refine Finset.sum_ninvolution Prod.swap (fun p ↦ ?_) (fun p ne eq ↦ ne ?_) (by simp) (by simp)
    · simp [L.alt p.1 p.2 k, mul_comm, mul_left_comm]
    · simp [show p.2 = p.1 from congrArg Prod.fst eq, self_eq_neg.1 (L.alt p.1 p.1 k)]
  leibniz_lie x y z := by
    change L.ad R x *ᵥ L.ad R y *ᵥ z = L.ad R ⁅x, y⁆ *ᵥ z + L.ad R y *ᵥ L.ad R x *ᵥ z
    simp [ad_lie, sub_mulVec]

/-- The bracket of the Lie lattice `L` at hand is `R`-bilinear, so `Rⁿ` is the Lie algebra `𝔤_R`. -/
instance (priority := high) instLieAlgebraForallFin [L : LieLattice n] :
    LieAlgebra R (Fin n → R) where
  lie_smul c _ := mulVec_smul _ c

@[simp] theorem ad_mulVec : L.ad R x *ᵥ x' = ⁅x, x'⁆ := rfl

end Bracket

/-- The tangent space `𝔭_y = [y, 𝔤_ℝ]` to the domain at a period point `y`: the noncompact part of
the Cartan decomposition `𝔤_ℝ = 𝔨_y ⊕ 𝔭_y`. -/
def tangent (y : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) :=
  LinearMap.range (L.ad ℝ y).mulVecLin

/-- The matrix of the projection onto `U` along its orthogonal complement for the Killing form. It
is zero if the Killing form is degenerate on `U`. -/
protected abbrev proj {K : Type} [Field K] (U : Submodule K (Fin n → K)) :
    Matrix (Fin n) (Fin n) K :=
  (L.killing K).orthogonalProj U

/-- The denominator of a rational subspace `U`: the least common denominator of the entries of the
orthogonal projection `proj U`. It measures the arithmetic complexity of `U`. -/
protected abbrev den (U : Submodule ℚ (Fin n → ℚ)) : ℕ := (L.proj U).den

end LieLattice

export LieLattice (ad_mulVec)

/-! ### Hermitian domains -/

attribute [class] HermitianDatum

namespace HermitianDatum

/-- A datum at hand supplies its Lie lattice, and so the bracket on `Rⁿ`. -/
@[reducible] instance instLieLattice {n : ℕ} [D : HermitianDatum n] : LieLattice n :=
  D.toLieLattice

variable {n : ℕ} (D : HermitianDatum n)

/-- Integral automorphisms act on subsets of `𝔤_ℝ`: `γ • S` is the image of `S` under `γ`. -/
instance instSMulSubtypeGeneralLinearGroupFinIntMemSubgroupAutSetForallReal :
    SMul D.aut (Set (Fin n → ℝ)) := Set.smulSet

/-- Taking images of subsets of `𝔤_ℝ` is a group action of `D.aut`. -/
instance instMulActionSubtypeGeneralLinearGroupFinIntMemSubgroupAutSetForallReal :
    MulAction D.aut (Set (Fin n → ℝ)) := Set.mulActionSet

theorem aut_smul_def {D : HermitianDatum n} {γ : D.aut} {y : Fin n → ℝ} :
    γ • y = γ.1.1.map (↑) *ᵥ y := rfl

/-- The principal congruence subgroup of level `M`: the elements of `D.aut` that are congruent to
the identity matrix modulo `M`. -/
abbrev congruenceSubgroup (M : ℕ) : Subgroup D.aut :=
  ((Units.coeHom _).comp D.aut.subtype).congruenceSubgroup M

/-- `U` is a rational Lie subalgebra whose real span is normalised by the point `y` of the domain.
In other words, `U` is a subalgebra and a sub-Hodge structure for the Hodge structure given by
`y`. -/
structure IsNormalisedSubalgebra (U : Submodule ℚ (Fin n → ℚ)) (y : Fin n → ℝ) : Prop where
  /-- The point `y` lies in the domain. -/
  mem : y ∈ D.domain
  /-- `U` is closed under the bracket. -/
  isSubalgebra : U.IsSubalgebra
  /-- The real span of `U` is stable under `ad y`. -/
  ad_mem : ∀ x ∈ U.realSpan, ⁅y, x⁆ ∈ U.realSpan

/-- The slice `X_U(y)`: the intersection of the domain with the affine subspace `y + U ⊗ ℝ`. If `U`
is a subalgebra normalised by `y`, it is the weakly special subdomain through `y` in the direction
of `U`. -/
def slice (U : Submodule ℚ (Fin n → ℚ)) (y : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ D.domain | x - y ∈ U.realSpan}

/-- The *Mumford–Tate algebra* of `y`: the least rational subalgebra whose real span contains it. -/
def mumfordTateAlgebra (y : Fin n → ℝ) : Submodule ℚ (Fin n → ℚ) :=
  sInf {U | U.IsSubalgebra ∧ y ∈ U.realSpan}

end HermitianDatum
