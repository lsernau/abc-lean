import Lib.Derivation.Basic
import Lib.Hermitian.Bracket
import Lib.LinearAlgebra.Spectrum.Diagonalizable

/-!
# Derivations are inner

This file proves that every derivation `δ` of a semisimple Lie algebra with integer structure
constants is inner (`exists_ad_eq`). Let `L` be a Lie lattice (a Lie algebra structure on `ℤⁿ`) and
`𝔤` its Lie algebra over a commutative ring `R`. Let the Killing form be perfect, that is, let its
Gram matrix be invertible over `R`.

The orthogonal projection for the trace form gives a linear map `ℓ = killingProj` from matrices to
`𝔤` with `ℓ (ad x) = x` and `ℓ [M, ad v] = [ℓ M, v]`. So `δ = ad (ℓ δ)`. The map `ℓ` commutes with
automorphisms and ring homomorphisms. Written in dual bases, `ℓ (ad x) = x` says that the Casimir
operator is the identity (`sum_lie_lie_killing_inv_eq_self`). Over a field of characteristic zero,
the theorem shows that additive functions of a diagonalisable `ad a` are of the form `ad h`
(`IsKilling.exists_ad_eq_applyFun`).

Reference: Humphreys, Introduction to Lie Algebras and Representation Theory, 1972 (derivations are
inner).
-/

open Matrix

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {R : Type} [CommRing R] {M N : Matrix (Fin n) (Fin n) R}

/-- Applying a derivation `d` of the ring `R` to the entries of `ad x` gives `ad (d x)`, because the
structure constants are integers. -/
theorem map_derivation_ad (L : LieLattice n) {K : Type*} [CommRing K] [Algebra K R]
    (d : Derivation K R R) (x : Fin n → R) : (L.ad R x).map d = L.ad R (d ∘ x) := by
  ext i j
  simp [ad_eq_sum, Matrix.sum_apply, mul_comm]

variable (L R) in
/-- The map `M ↦ ∑ₐ [M eₐ, eᵃ]` from matrices to `𝔤`, where `eᵃ` is the basis dual to the standard
basis `eₐ` for the Killing form. It sends `M` to the `x` for which `ad x` is the orthogonal
projection of `M` to `ad 𝔤` for the trace form. This description needs the Killing form to be
perfect, as the definition uses the inverse of its Gram matrix. -/
noncomputable def killingProj : Matrix (Fin n) (Fin n) R →ₗ[R] Fin n → R where
  toFun M := ∑ a, ⁅M *ᵥ Pi.single a 1, (L.killing R)⁻¹ *ᵥ Pi.single a 1⁆
  map_add' := by simp [Finset.sum_add_distrib]
  map_smul' := by simp [Finset.smul_sum]

section Perfect

variable (perfect : IsUnit (L.killing R))
include perfect

/-- The Killing pairing of `w` with the projection of `M` is the trace of `ad w * M`. -/
theorem dotProduct_killing_killingProj (M : Matrix (Fin n) (Fin n) R) (w : Fin n → R) :
    w ⬝ᵥ L.killing R *ᵥ L.killingProj R M = (L.ad R w * M).trace := by
  -- By invariance `B(w, [M eₐ, eᵃ]) = B([w, M eₐ], eᵃ)`, a diagonal entry of `ad w * M`.
  change _ = ∑ a, ⁅w, M.col a⁆ a
  simp [killingProj, mulVec_sum, dotProduct_sum, ← killing_assoc, mulVec_single_one M,
    (isUnit_iff_isUnit_det _).1 perfect, -mulVec_single]

/-- The projection of `ad x` is `x`. -/
theorem killingProj_ad (x : Fin n → R) : L.killingProj R (L.ad R x) = x :=
  eq_of_forall_killing_eq perfect fun w ↦ by
    rw [dotProduct_killing_killingProj perfect, dotProduct_killing_mulVec_eq_trace]

/-- The projection is a map of `𝔤`-modules: it sends `[M, ad v]` to the bracket of the projection of
`M` with `v`. -/
theorem killingProj_lie_ad (M : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    L.killingProj R ⁅M, L.ad R v⁆ = ⁅L.killingProj R M, v⁆ :=
  eq_of_forall_killing_eq perfect fun w ↦ by
    -- Both sides pair with `w` to the trace of `ad [v, w] * M`.
    rw [dotProduct_killing_killingProj perfect, Ring.lie_def, ← trace_ad_lie_mul,
      ← dotProduct_killing_killingProj perfect, killing_assoc, killing_comm, killing_assoc]

/-- If `[M, ad v]` is `ad w`, then `w` is the bracket of the projection of `M` with `v`. -/
theorem killingProj_lie_eq {v w : Fin n → R} (eq : L.ad R w = ⁅M, L.ad R v⁆) :
    ⁅L.killingProj R M, v⁆ = w := by
  rw [← killingProj_lie_ad perfect, ← eq, killingProj_ad perfect]

/-- **Derivations are inner.** If the Killing form is perfect, a matrix `δ` that obeys Leibniz's
rule on a spanning set `s` is `ad z` for some `z`. -/
theorem exists_ad_eq {δ : Matrix (Fin n) (Fin n) R} {s} (spans : Submodule.span R s = ⊤)
    (leibniz : ∀ x ∈ s, ∀ y ∈ s, δ *ᵥ ⁅x, y⁆ = ⁅δ *ᵥ x, y⁆ + ⁅x, δ *ᵥ y⁆) :
    ∃ z, L.ad R z = δ := by
  -- The rule says that `ad (δ x) = [δ, ad x]`. Project this to `𝔤`.
  have ext {A B : Matrix (Fin n) (Fin n) R} (agree : ∀ x ∈ s, A *ᵥ x = B *ᵥ x) : A = B :=
    toLin'.injective (LinearMap.ext_on spans agree)
  have commutator (x) (hx : x ∈ s) : L.ad R (δ *ᵥ x) = ⁅δ, L.ad R x⁆ := ext fun y hy ↦ by
    simp [Ring.lie_def, sub_mulVec, ← mulVec_mulVec, leibniz x hx y hy]
  exact ⟨L.killingProj R δ, ext fun x hx ↦ killingProj_lie_eq perfect (commutator x hx)⟩

/-- The Casimir operator of the Killing form is the identity: `x = ∑ₐ [[x, eₐ], eᵃ]`, where `eᵃ` is
the basis dual to the standard basis `eₐ`. The sum is the projection of `ad x`. -/
theorem sum_lie_lie_killing_inv_eq_self (x : Fin n → R) :
    ∑ a, ⁅⁅x, Pi.single a 1⁆, (L.killing R)⁻¹ *ᵥ Pi.single a 1⁆ = x :=
  killingProj_ad perfect x

/-- The projection commutes with automorphisms: if `N = g M g⁻¹` for an automorphism `g` of the Lie
algebra, the projection of `N` is the image under `g` of the projection of `M`. -/
theorem IsHom.killingProj_eq_mulVec {g : GL (Fin n) R} (hg : L.IsEndomorphism g.1)
    (conj : N * g = g * M) : L.killingProj R N = g.1 *ᵥ L.killingProj R M := by
  refine eq_of_forall_killing_eq perfect <|
    (mulVec_surjective_iff_isUnit.2 g.isUnit).forall.2 fun w ↦ ?_
  rw [hg.mulVec_dotProduct_killing _ _ g.isUnit, dotProduct_killing_killingProj perfect,
    dotProduct_killing_killingProj perfect]
  exact (SemiconjBy.mul_right (hg w) conj.symm).trace_eq g.isUnit

/-- The projection commutes with ring homomorphisms. -/
theorem comp_killingProj {S : Type} [CommRing S] (f : R →+* S) :
    f ∘ L.killingProj R M = L.killingProj S (M.map f) := by
  -- In coordinates the sum involves integers and the entries of `M` and of the inverse Gram matrix.
  have inverse : (L.killing R)⁻¹.map f = (L.killing S)⁻¹ := by
    simpa [nonsing_inv_eq_ringInverse, map_killing] using perfect.map_ringInverse f.mapMatrix
  ext i
  simp [killingProj, lie_apply, ← inverse]

end Perfect

variable {K : Type} [Field K] [CharZero K] (hL : L.IsKilling)
include hL

/-- Let the Killing form be nondegenerate and `K` have characteristic zero. Let `T = ad c` be
diagonalisable, and let `φ (a + b) = φ a + φ b` whenever `a`, `b` and `a + b` are eigenvalues. Then
the matrix that acts by `φ a` on the eigenspace of each `a` is `ad h` for some `h`. -/
theorem IsKilling.exists_ad_eq_applyFun {c} (hT : (L.ad K c).IsDiagonalizable) {φ : K → K}
    (additive : ∀ a ∈ spectrum K (L.ad K c), ∀ b ∈ spectrum K (L.ad K c),
      a + b ∈ spectrum K (L.ad K c) → φ (a + b) = φ a + φ b) :
    ∃ h, L.ad K h = (L.ad K c).applyFun φ := by
  -- Check Leibniz's rule for `D = φ(T)` on the eigenvectors of `T`, which span.
  set T := L.ad K c
  set D := T.applyFun φ
  have acts {a : K} {x} (eigen : T *ᵥ x = a • x) : D *ᵥ x = φ a • x :=
    applyFun_mulVec_of_mulVec_eq_smul eigen φ
  refine exists_ad_eq (hL.isUnit_killing K) (s := {x | ∃ a ∈ spectrum K T, T *ᵥ x = a • x})
    (hT.eq_top fun a ha _ eigen ↦ Submodule.subset_span ⟨a, ha, eigen⟩) ?_
  rintro x ⟨a, ha, hx⟩ y ⟨b, hb, hy⟩
  -- The bracket is zero or an eigenvector for `a + b`, where `φ` is additive.
  have bracket : T *ᵥ ⁅x, y⁆ = (a + b) • ⁅x, y⁆ := lie_lie_eq_add_smul hx hy
  rw [acts hx, acts hy, acts bracket, smul_lie, lie_smul, ← add_smul]
  obtain zero | ne := eq_or_ne ⁅x, y⁆ 0
  · simp [zero]
  · rw [additive a ha b hb (mem_spectrum_iff_exists_mulVec_eq.2 ⟨_, ne, bracket⟩)]

end LieLattice
