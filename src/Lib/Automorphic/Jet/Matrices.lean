import Lib.Automorphic.Meromorphic.Modular
import Lib.Hermitian.ArithmeticGroup.BorelDensity

/-!
# Derivatives and values of matrices of meromorphic functions

This file shows how to differentiate and evaluate matrices of meromorphic functions on a hermitian
symmetric domain. The domain is realised inside its real Lie algebra, a point `y` being the element
whose `ad y` defines the Hodge decomposition there; `𝔭⁺_y` is the `i`-eigenspace of `ad y` in the
complex Lie algebra `ℂⁿ`. The Killing form identifies `𝔭⁺_y` with the cotangent space at `y`.

The main result is that the spaces `𝔭⁺_y` have a holomorphic frame. Let `z_p` be the global
Harish-Chandra coordinates of a chart (`Chart.coordFun`). The basis of `𝔭⁺_y` that corresponds to
the `dz_p` is a polynomial in the coordinates of `y` (`Chart.plusBasis`), so it is the value at `y`
of one matrix of functions (`Chart.map_value_plusBasis`). The file also proves the Leibniz rule for
the Killing form, and that evaluation at `y` respects products of matrices *regular at* `y`, that
is, whose entries are quotients of holomorphic functions with denominators nonzero at `y`. These
rules are used in `Jet.Gradient`, `Jet.GradientPoles` and `Jet.Grading`.
-/

open Matrix

noncomputable section

namespace HermitianDatum

open HermitianDatum.Meromorphic RiemannDomain.Meromorphic

variable {n : ℕ} {D : HermitianDatum n} {y : D.domain} {α β γ : Type}

/-! ### Constant matrices and derivations -/

section

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] (δ : Derivation R A A)
  (M : Matrix α β R)

/-- The derivative of a constant matrix is zero. -/
@[simp] theorem _root_.Derivation.map_map_algebraMap : (M.map (algebraMap R A)).map δ = 0 := by
  ext
  simp

/-- A derivation commutes with multiplication by a constant matrix. -/
theorem _root_.Derivation.comp_map_algebraMap_mulVec [Fintype β] (w : β → A) :
    δ ∘ (M.map (algebraMap R A) *ᵥ w) = M.map (algebraMap R A) *ᵥ (δ ∘ w) := by
  rw [δ.comp_mulVec, δ.map_map_algebraMap, zero_mulVec, zero_add]

end

/-- The Leibniz rule `δ B(v, w) = B(δ v, w) + B(v, δ w)` for the Killing form `B` and two vectors of
meromorphic functions. -/
theorem _root_.Derivation.leibniz_dotProduct_killing (δ : Derivation ℂ D.Meromorphic D.Meromorphic)
    (v w : Fin n → D.Meromorphic) : δ (v ⬝ᵥ D.killing _ *ᵥ w) =
      (δ ∘ v) ⬝ᵥ D.killing _ *ᵥ w + v ⬝ᵥ D.killing _ *ᵥ (δ ∘ w) := by
  rw [← D.map_killing (algebraMap ℂ _), ← δ.comp_map_algebraMap_mulVec, add_comm,
    dotProduct_comm (δ ∘ v)]
  simp [dotProduct, Finset.sum_add_distrib]

/-! ### The value of a matrix at a point -/

namespace Meromorphic

/-- Evaluation at `y` commutes with products of matrices regular at `y`. -/
theorem map_value_mul [Fintype β] {M : Matrix α β D.Meromorphic}
    {N : Matrix β γ D.Meromorphic} (hM : ∀ i j, M i j ∈ D.riemannDomain.regularAt y)
    (hN : ∀ i j, N i j ∈ D.riemannDomain.regularAt y) :
    (M * N).map (·.value y) = M.map (·.value y) * N.map (·.value y) :=
  Matrix.ext fun i j ↦ (isAlgHomOn_value y).map_sum_mul (hM i) (hN · j)

/-- The value of a constant matrix at any point is that matrix. -/
theorem map_value_map_algebraMap (A : Matrix α β ℂ) :
    (A.map (algebraMap ℂ D.Meromorphic)).map (·.value y) = A :=
  Matrix.ext fun i j ↦ value_algebraMap (A i j)

end Meromorphic

/-! ### The coordinates of a chart -/

namespace Chart

variable (c : D.Chart)

/-- The Harish-Chandra coordinate `z_p` of the chart, as a meromorphic function. -/
def coordFun (p : Fin D.dim) : D.Meromorphic := toMeromorphic (c.coordinate p)

/-- The partial derivative `∂z_p' / ∂z_p` is `1` if `p' = p`, and `0` otherwise. -/
@[simp] theorem del_coordFun (p p') : c.del p (c.coordFun p') = if p' = p then 1 else 0 := by
  simp [coordFun, del_toMeromorphic, derivation_coordinate]

/-- The coordinates of a chart are regular at every point of the domain. -/
theorem coordFun_mem_regularAt (p) : c.coordFun p ∈ D.riemannDomain.regularAt y :=
  toMeromorphic_mem_regularAt ..

/-- The coordinates of a chart are holomorphic functions of polynomial growth. -/
theorem coordFun_mem_range_moderateGrowthToMeromorphic (p) :
    c.coordFun p ∈ D.moderateGrowthToMeromorphic.range :=
  ⟨⟨_, mem_moderateGrowth_of_mem_growthLE (c.coord_mem_growthLE p)⟩, rfl⟩

/-- The matrix `plusBasis` of the coordinate functions has holomorphic entries: it is the image of
the same matrix formed over the ring of holomorphic functions. -/
theorem plusBasis_coordFun :
    c.plusBasis c.coordFun = (c.plusBasis c.coordinate).map toMeromorphic :=
  (c.map_plusBasis _ (IsScalarTower.toAlgHom ..)).symm

/-- The value at `y` of the matrix `plusBasis` of the coordinate functions is `plusBasis` of the
coordinates of `y`. Its columns are the basis of `𝔭⁺_y` that corresponds to the `dz_p`. -/
theorem map_value_plusBasis :
    (c.plusBasis c.coordFun).map (·.value y) = c.plusBasis (c.coord y) := by
  rw [plusBasis_coordFun]
  exact .trans (Matrix.ext (by simp)) (c.map_plusBasis c.coordinate (evalAtPoint y))

end Chart

end HermitianDatum
