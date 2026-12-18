import Lib.Hermitian.PeriodPoint
import Lib.Elimination.Size
import Lib.LinearAlgebra.Spectrum.Real

/-!
# The Hodge norm and the real automorphisms of a hermitian domain

This file treats the Hodge norm at a point of a hermitian symmetric domain and defines the maps
between domains. Here `L` is a Lie algebra structure on `ℤⁿ` (a Lie lattice), `𝔤` its real Lie
algebra and `B` the Killing form. A period point is a `y ∈ 𝔤` such that `ad y` is diagonalisable
over `ℂ` with eigenvalues among `0, ±i` and `θ_y = 1 + 2 (ad y)²` is a Cartan involution. The Hodge
norm at `y` is given by `|v|²_y = -B(v, θ_y v)`. A datum `D` is a Lie lattice with a period point,
whose connected component is the domain.

An automorphism `g` is an isometry from the Hodge norm at `y` to that at `g y`
(`IsAutomorphism.hodgeNormSq_mulVec`). For `H` in the tangent space `𝔭_y = [y, 𝔤]` one has
`θ_y H = -H`. So `ad H` is self-adjoint, hence diagonalisable over `ℝ` (`isDiagonalizable_ad`), and
its spectrum is symmetric about zero (`neg_mem_spectrum_ad`). The theory of geodesics rests on
this.

Reference: Milne, Shimura varieties and moduli, 2011, §2, Theorems 2.1 and 2.5; Helgason,
Differential Geometry, Lie Groups, and Symmetric Spaces, AMS edition, 2001.
-/

open Matrix

noncomputable section

namespace LieLattice

variable {n : ℕ} (L : LieLattice n)

/-- The Gram matrix of the Hodge form `-B(·, θ_y ·)` depends continuously on `y`. -/
theorem continuous_hodgeForm : Continuous L.hodgeForm := by
  unfold hodgeForm cartanInvolution
  fun_prop

/-! ### Size -/

theorem SizeLE.mono {L : LieLattice n} {g g' : ℕ} (size : L.SizeLE g) (le : g ≤ g') :
    L.SizeLE g' :=
  ⟨size.dim_le.trans le, fun i j k => (size.natAbs_le i j k).trans le⟩

variable {L} {y H v b : Fin n → ℝ} {a : ℝ}

/-! ### The Hodge norm -/

/-- The Cartan involution at a period point `y` is an isometry of the Hodge norm at `y`. -/
theorem hodgeNormSq_cartanInvolution (hy : y ∈ L.periodPoints) (v : Fin n → ℝ) :
    L.hodgeNormSq y (L.cartanInvolution y *ᵥ v) = L.hodgeNormSq y v := by
  rw [hodgeNormSq_eq_neg_killing_cartanInvolution, hodgeNormSq_eq_neg_killing_cartanInvolution,
    cartanInvolution_mulVec_mulVec hy, killing_comm]

/-- The Hodge norm in terms of the Killing form: `|v|²_y = 2 B([y, v], [y, v]) - B(v, v)`. -/
theorem hodgeNormSq_eq_two_mul_sub (y v : Fin n → ℝ) : L.hodgeNormSq y v =
    2 * (⁅y, v⁆ ⬝ᵥ L.killing ℝ *ᵥ ⁅y, v⁆) - v ⬝ᵥ L.killing ℝ *ᵥ v := by
  rw [hodgeNormSq, dotProduct_hodgeForm_mulVec, lie_dotProduct_killing, mulVec_add,
    mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

/-- The Cauchy–Schwarz inequality `|B(v, w)| ≤ |v|_y |w|_y` for the Killing form `B` and the Hodge
norm at a period point `y`. -/
theorem killing_sq_le_hodgeNormSq_mul_hodgeNormSq (hy : y ∈ L.periodPoints) (v w : Fin n → ℝ) :
    (v ⬝ᵥ L.killing ℝ *ᵥ w) ^ 2 ≤ L.hodgeNormSq y v * L.hodgeNormSq y w := by
  have killing_eq : v ⬝ᵥ L.killing ℝ *ᵥ w = -(v ⬝ᵥ L.hodgeForm y *ᵥ L.cartanInvolution y *ᵥ w) := by
    simp [hodgeForm, neg_mulVec, ← mulVec_mulVec, cartanInvolution_mulVec_mulVec hy]
  rw [killing_eq, neg_sq, ← hodgeNormSq_cartanInvolution hy w]
  exact hy.2.posSemidef.dotProduct_mulVec_sq_le ..

/-- An isomorphism `g` is an isometry from the Hodge norm at `y` to that at `g y`. -/
theorem IsHom.hodgeNormSq_mulVec {L' : LieLattice n} {g : Matrix (Fin n) (Fin n) ℝ}
    (hg : L.IsHom L' g) (unit : IsUnit g) (y v : Fin n → ℝ) :
    L'.hodgeNormSq (g *ᵥ y) (g *ᵥ v) = L.hodgeNormSq y v := by
  rw [hodgeNormSq, ← dotProduct_transpose_mul_mul_mulVec, hg.transpose_mul_hodgeForm_mul unit,
    hodgeNormSq]

theorem IsAutomorphism.hodgeNormSq_mulVec {g : Matrix (Fin n) (Fin n) ℝ} (hg : L.IsAutomorphism g)
    (y v : Fin n → ℝ) : L.hodgeNormSq (g *ᵥ y) (g *ᵥ v) = L.hodgeNormSq y v :=
  hg.isHom.hodgeNormSq_mulVec hg.isUnit y v

/-! ### Eigenvalues -/

/-- If `ad x` is diagonal in a basis `P`, then `B(x, x) = tr (ad x)²` is the sum of the squares of
its eigenvalues. -/
theorem killing_self_of_ad_eq {K : Type} [Field K] {x d : Fin n → K} {P}
    (eq : L.ad K x = conjDiagonal P d) : x ⬝ᵥ L.killing K *ᵥ x = ∑ i, d i ^ 2 := by
  simp [dotProduct_killing_mulVec_eq_trace, eq, ← map_mul, trace_conjDiagonal, sq]

/-- A vector of `𝔨_y` with `B(v, v) ≥ 0` is zero, as the Killing form is negative definite there. -/
theorem eq_zero_of_killing_nonneg (hy : y ∈ L.periodPoints) (commute : ⁅y, v⁆ = 0)
    (nonneg : 0 ≤ v ⬝ᵥ L.killing ℝ *ᵥ v) : v = 0 :=
  by_contra fun ne ↦ (killing_neg_of_lie_eq_zero hy commute ne).not_ge nonneg

variable (hy : y ∈ L.periodPoints) (hH : H ∈ L.tangent y)
include hy hH

/-- For `H` in the tangent space `𝔭_y` at a period point `y`, the map `ad H` is self-adjoint for the
Hodge form at `y`. -/
theorem transpose_ad_mul_hodgeForm_of_mem_tangent :
    (L.ad ℝ H)ᵀ * L.hodgeForm y = L.hodgeForm y * L.ad ℝ H := by
  rw [transpose_ad_mul_hodgeForm hy, cartanInvolution_mulVec_of_mem_tangent hy hH, map_neg,
    mul_neg, neg_neg]

/-- For `H` in the tangent space `𝔭_y` at a period point `y`, the map `ad H` is diagonalisable over
`ℝ`. -/
theorem isDiagonalizable_ad : (L.ad ℝ H).IsDiagonalizable :=
  hy.2.isDiagonalizable (transpose_ad_mul_hodgeForm_of_mem_tangent hy hH)

/-- For `H ∈ 𝔭_y` the Cartan involution changes the sign of the eigenvalues of `ad H`. -/
theorem lie_cartanInvolution_mulVec (eigen : ⁅H, v⁆ = a • v) :
    ⁅H, L.cartanInvolution y *ᵥ v⁆ = -a • L.cartanInvolution y *ᵥ v := by
  rw [neg_smul, ← mulVec_smul, ← eigen, cartanInvolution_mulVec_lie hy,
    cartanInvolution_mulVec_of_mem_tangent hy hH, neg_lie, neg_neg]

/-- For `H ∈ 𝔭_y`, if `a` is an eigenvalue of `ad H`, then so is `-a`. -/
theorem neg_mem_spectrum_ad (ha : a ∈ spectrum ℝ (L.ad ℝ H)) : -a ∈ spectrum ℝ (L.ad ℝ H) := by
  obtain ⟨v, hv, eigen⟩ := mem_spectrum_iff_exists_mulVec_eq.1 ha
  refine mem_spectrum_iff_exists_mulVec_eq.2
    ⟨_, fun zero => hv ?_, lie_cartanInvolution_mulVec hy hH eigen⟩
  rw [← cartanInvolution_mulVec_mulVec hy v, zero, mulVec_zero]

/-- For `H ∈ 𝔭_y`, if `a` is an eigenvalue of `ad H`, then so is `|a|`. -/
theorem abs_mem_spectrum_ad (ha : a ∈ spectrum ℝ (L.ad ℝ H)) : |a| ∈ spectrum ℝ (L.ad ℝ H) :=
  abs_by_cases (· ∈ spectrum ℝ _) ha (neg_mem_spectrum_ad hy hH ha)

/-- The bracket of two tangent vectors at a period point `y` commutes with `y`. -/
theorem lie_lie_eq_zero_of_mem_tangent (hb : b ∈ L.tangent y) : ⁅y, ⁅H, b⁆⁆ = 0 := by
  -- The Cartan involution `θ_y = 1 + 2 (ad y)²` fixes it.
  have fixed : L.cartanInvolution y *ᵥ ⁅H, b⁆ = ⁅H, b⁆ := by
    rw [cartanInvolution_mulVec_lie hy, cartanInvolution_mulVec_of_mem_tangent hy hH,
      cartanInvolution_mulVec_of_mem_tangent hy hb, neg_lie, lie_neg, neg_neg]
  exact eq_zero_of_lie_eq_zero_of_mem_tangent hy hy
    (by simpa [cartanInvolution_mulVec_eq] using fixed) lie_mem_tangent

/-- Let `H` lie in the tangent space `𝔭_y` at a period point `y`. If the eigenvalues of `ad H`,
which come in pairs `± a`, are at most `r`, then `|H|²_y ≤ n r²`. -/
theorem hodgeNormSq_le_of_forall_mem_spectrum_le {r : ℝ}
    (le : ∀ a ∈ spectrum ℝ (L.ad ℝ H), a ≤ r) : L.hodgeNormSq y H ≤ n * r ^ 2 := by
  -- As `θ_y H = -H`, the squared norm is `B(H, H)`, the sum of the squares of the eigenvalues
  -- `d i`.
  obtain ⟨P, d, eq⟩ := (isDiagonalizable_ad hy hH).exists_eq_conjDiagonal
  have abs_le (i) : |d i| ≤ r := le _ (abs_mem_spectrum_ad hy hH (by simp [eq]))
  calc _ = ∑ i, |d i| ^ 2 := by
        simp [hodgeNormSq_eq_neg_killing_cartanInvolution, mulVec_neg, killing_self_of_ad_eq eq,
          cartanInvolution_mulVec_of_mem_tangent hy hH]
    _ ≤ _ := by
        grw [abs_le]
        simp

end LieLattice

/-! ### Hermitian data -/

namespace HermitianDatum

variable {n : ℕ} (D : HermitianDatum n)

/-- A morphism of hermitian data: a homomorphism of the real Lie algebras, given by its matrix, that
maps the domain of `D` into the domain of `D'`. -/
structure IsMorphism {n' : ℕ} (D' : HermitianDatum n') (α : Matrix (Fin n') (Fin n) ℝ) : Prop where
  /-- The map preserves brackets. -/
  isHom : D.IsHom D'.toLieLattice α
  /-- It maps the first domain into the second. -/
  mapsTo : Set.MapsTo α.mulVec D.domain D'.domain

/-- The matrix `g` is an automorphism of the real Lie algebra that maps the domain into itself: an
invertible morphism from `D` to `D`. -/
structure IsRealAut (g : Matrix (Fin n) (Fin n) ℝ) : Prop
    extends D.IsAutomorphism g, D.IsMorphism D g

/-- The points of the domain whose coordinates are at most `b` in absolute value. This is a compact
set, not a ball of the invariant metric. -/
def domainNormLE (b : ℝ) : Set (Fin n → ℝ) := {y ∈ D.domain | ‖y‖ ≤ b}

theorem domainNormLE_mono {D : HermitianDatum n} {b b' : ℝ} (le : b ≤ b') :
    D.domainNormLE b ⊆ D.domainNormLE b' :=
  fun _ hy => ⟨hy.1, hy.2.trans le⟩

/-- The datum with the same Lie lattice and the same domain, and with the point `y` of the domain as
its base point. -/
@[instance_reducible]
def recenter (y : Fin n → ℝ) (hy : y ∈ D.domain) : HermitianDatum n where
  toLieLattice := D.toLieLattice
  base := y
  base_mem := connectedComponentIn_subset _ _ hy

/-- The datum has size at most `g`: the rank, the structure constants and the coordinates of the
base point are at most `g` in absolute value. -/
structure SizeLE (g : ℕ) : Prop extends D.toLieLattice.SizeLE g where
  /-- The base point has sup norm at most `g`. -/
  norm_base_le : ‖D.base‖ ≤ g

theorem SizeLE.mono {D : HermitianDatum n} {g g' : ℕ} (size : D.SizeLE g) (le : g ≤ g') :
    D.SizeLE g' where
  toSizeLE := size.toSizeLE.mono le
  norm_base_le := size.norm_base_le.trans (mod_cast le)

end HermitianDatum
