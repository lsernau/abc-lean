import Lib.Hermitian.Datum.Product
import Lib.Lie.Subalgebra.Simple
import Lib.CommAlg.Generators
import Lib.LinearAlgebra.Subspace.Chain
import Lib.LinearAlgebra.Spectrum.Integer
import Lib.Definable.Basic
import Lib.NumberField.House.Bounds
import Lib.LinearAlgebra.Integral.SubringGL

/-!
# Extension of scalars of a Lie lattice

This file regards `𝔤 ⊗ A` as a Lie algebra over `ℤ`, in coordinates. Here `𝔤` is a Lie lattice `L`,
that is, a Lie algebra structure on `ℤⁿ`, and `A` is a commutative ring with a `ℤ`-basis `b` of `f`
elements, such as the ring of integers of a number field. In the basis `eᵢ ⊗ bₐ`, indexed by
`Fin (n * f)`, the algebra `𝔤 ⊗ A` is a Lie lattice of rank `n f` (`LieLattice.baseChange`). On the
side of groups this is the restriction of scalars from `A` to `ℤ`.

The file also gives the basis `eᵢ ⊗ bₐ` of `𝔤 ⊗ A = Aⁿ` (`Basis.piFin`), with its entries and
coordinates. `Lib.Hermitian.Datum.Extension` uses the basis to split `𝔤 ⊗ A` over `ℂ` into copies of
`𝔤_ℂ`.
-/

open Matrix Module NumberField

noncomputable section

variable {n f : ℕ}

@[simp] theorem Fin.divNat_finProdFinEquiv (z : Fin n × Fin f) : (finProdFinEquiv z).divNat = z.1 :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply z)

@[simp] theorem Fin.modNat_finProdFinEquiv (z : Fin n × Fin f) : (finProdFinEquiv z).modNat = z.2 :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply z)

/-! ### The basis `eᵢ ⊗ bₐ` -/

namespace Module.Basis

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (b : Basis (Fin f) R A)

variable (n) in
/-- The basis `eᵢ ⊗ bₐ` of `Aⁿ = Rⁿ ⊗ A` over `R`, for a basis `b` of `A`. Its index `p` stands for
the pair `(i, a) = (p.divNat, p.modNat)`. -/
def piFin : Basis (Fin (n * f)) R (Fin n → A) :=
  (b.smulTower' (Pi.basisFun A (Fin n))).reindex finProdFinEquiv

theorem piFin_apply (p i) : b.piFin n p i = if i = p.divNat then b p.modNat else 0 := by
  simp [piFin, smulTower'_apply, Pi.single_apply]

theorem piFin_repr (x p) : (b.piFin n).repr x p = b.repr (x p.divNat) p.modNat := by
  simp [piFin, smulTower'_repr]

/-- The matrix whose columns form a `ℤ`-basis `B` of `Aⁿ` takes the coordinates of `x` to `x`. -/
theorem mulVec_repr {ι : Type} [Fintype ι] (B : Basis ι ℤ (Fin n → A)) (x : Fin n → A) :
    (of B)ᵀ *ᵥ (↑) ∘ B.repr x = x :=
  calc _ = ∑ p, B.repr x p • B p := funext fun i ↦ by simp [mulVec, dotProduct, mul_comm, -sum_repr]
    _ = x := B.sum_repr x

end Module.Basis

/-! ### The Lie lattice `𝔤 ⊗ A` -/

namespace LieLattice

variable (L : LieLattice n) {A : Type} [CommRing A] (b : Basis (Fin f) ℤ A)

/-- The extension of scalars `L ⊗ A` to a ring `A` with the `ℤ`-basis `b`, regarded as a Lie lattice
over `ℤ` with the basis `eᵢ ⊗ bₐ`. For groups this is the restriction of scalars from `A` to `ℤ`. -/
@[instance_reducible]
def baseChange : LieLattice (n * f) :=
  let B := b.piFin n
  ofLinearIndependent B.linearIndependent fun p r ↦ (B.sum_repr ⁅B p, B r⁆).symm

/-- The matrix whose columns are the vectors `eᵢ ⊗ bₐ` of `Aⁿ` is a homomorphism over `A` from
`L ⊗ A` to `L`. -/
theorem isHom_baseChange : (L.baseChange b).IsHom L (of (b.piFin n))ᵀ :=
  let B := b.piFin n
  isHom_iff_forall_col.2 fun p ↦ ext_col fun r ↦ B.mulVec_repr ⁅B p, B r⁆

/-- The structure constants of `L ⊗ A` are the products of those of `L` and those of `A`. -/
theorem c_baseChange (p q r) : (L.baseChange b).c p q r =
    L.c p.divNat q.divNat r.divNat * b.repr (b p.modNat * b r.modNat) q.modNat := by
  let B := b.piFin n
  have bracket : ⁅B p, B r⁆ q.divNat =
      L.c p.divNat q.divNat r.divNat • (b p.modNat * b r.modNat) := by
    simp [B, lie_apply, Basis.piFin_apply, mul_left_comm, mul_assoc]
  change B.repr ⁅B p, B r⁆ q = _
  rw [Basis.piFin_repr, bracket, map_smul, Finsupp.smul_apply, smul_eq_mul]

variable {L} in
/-- **Inverting an automorphism of a semisimple lattice over a subring.** Let the Killing form be
nondegenerate, and let the subring `R` of `S` be a domain of characteristic zero. An automorphism
over `S` with entries in `R` has its inverse there. For it keeps the Killing form, so its
determinant is `±1`. -/
theorem IsAutomorphism.of_map {R S : Type} [CommRing R] [IsDomain R] [CharZero R] [CommRing S]
    {g : Matrix (Fin n) (Fin n) R} (hL : L.IsKilling) {f : R →+* S}
    (injective : Function.Injective f)
    (hg : L.IsAutomorphism (g.map f)) : L.IsAutomorphism g := by
  have isometry : gᵀ * L.killing R * g = L.killing R := Matrix.map_injective injective <| by
    simpa only [Matrix.map_mul, transpose_map, map_killing] using
      hg.isHom.transpose_mul_killing_mul hg.isUnit
  exact ⟨isUnit_of_transpose_mul_mul_eq ((isKilling_iff_det_ne_zero R).1 hL) isometry,
    hg.isHom.of_map injective⟩

end LieLattice
