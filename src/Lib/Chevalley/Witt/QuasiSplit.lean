import Lib.Chevalley.Witt.Lattice
import Lib.Lie.Root.SplitElement
import Lib.Lie.Padic.Exponential

/-!
# Quasi-splitness at good primes

This file shows that a semisimple Lie algebra `L` over `ℤ`, given by structure constants in a basis
of `n` elements, is quasi-split over `ℚ_p` if it has a Chevalley basis over the Witt vectors `W` of
an algebraically closed field of characteristic `p`, and `p` is large in terms of `n`. The Borel
subalgebra is the part of nonnegative degree for a regular grading over `ℚ_p`
(`LieLattice.exists_isRegularGrading_of_witt`).

A *frame* is an isomorphism onto `L` from a split Lie algebra `H` with a Chevalley basis. Frobenius
multiplies a frame over `W` by an automorphism `a` of `H`. By Lang's theorem, after a change of
frame `a` normalises the torus and permutes the positive roots. Then Frobenius fixes the sum of the
fundamental coweights. `New.Shimura.CanonicalTower.QuasiSplit` uses the result.

Reference: Lang, *Algebraic groups over finite fields*, 1956; Tits, *Reductive groups over local
fields*, 1979, §3.8.1.
-/

open Matrix ChevalleyLattice

noncomputable section

variable {n p : ℕ} [Fact p.Prime] {H : ChevalleyLattice n}

/-- Let the automorphism `g` normalise the torus and act on its cocharacters by `w`, and let `1` be
the sum of the fundamental coweights. If the positive roots are nonnegative on `w 1`, then `w`
fixes `1`. -/
theorem ChevalleyLattice.Induces.apply_one_eq_one_of_sameSide {R : Type} [CommRing R] [Nontrivial R]
    {g : GL (Fin n) R} {w} (hg : H.Induces g w) (side : H.SameSide 1 (w 1)) : w 1 = 1 := by
  -- The map `w` permutes the roots. So the simple roots are not zero on `w 1`, hence at least one.
  obtain ⟨σ, perm⟩ : ∃ σ : Equiv.Perm (Fin n), ∀ i ν, H.degree (w ν) i = H.degree ν (σ i) :=
    (hg.exists_perm (mem_gradedAut_top hg.mem)).imp fun _ perm i ↦ (perm i).2
  have root (a) : H.wt (σ (H.simpleRoot a)) ≠ 0 := fun zero ↦ by
    simpa [degree, zero] using perm (H.simpleRoot a) (w⁻¹ 1)
  have ge : 1 ≤ w 1 := fun a ↦ by
    have nonneg : 0 ≤ H.degree (w 1) (H.simpleRoot a) := side _ trivial (by simp)
    have ne : H.degree (w 1) (H.simpleRoot a) ≠ 0 := by
      simpa only [perm] using isRegular_one _ (root a)
    simpa using! nonneg.lt_of_ne' ne
  -- So no positive degree falls from `1` to `w 1`, while their sum is kept. So all are kept.
  have le (i) : max 0 (H.degree 1 i) ≤ max 0 (H.degree (w 1) i) := by
    obtain nonneg | nonpos := H.nonneg_or_nonpos i
    · exact max_le_max_left 0 (dotProduct_le_dotProduct_of_nonneg_left ge nonneg)
    · grw [degree_eq, dotProduct_le_dotProduct_of_nonneg_right nonpos zero_le_one]
      simp
  have sum : ∑ i, max 0 (H.degree 1 i) = ∑ i, max 0 (H.degree (w 1) i) := by
    simpa only [perm] using (Equiv.sum_comp σ fun i ↦ max 0 (H.degree 1 i)).symm
  ext a
  simpa [zero_le_one.trans (ge a), eq_comm] using
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦ le i).1 sum (H.simpleRoot a) (by simp)

variable {k : Type} [Field k] [CharP k p] [IsAlgClosed k]

local notation "𝕎" => WittVector p k

/-- **A Lie algebra that splits over `W` is quasi-split over `ℚ_p`.** Let `W` be the ring of Witt
vectors of an algebraically closed field of large characteristic `p`, and let `Q` be an isomorphism
over `W` onto `L` from a split Lie algebra `H`. Then `L` has a regular grading over `ℚ_p`: an
element `h` with commutative centraliser such that `ad h` is diagonalisable with integer
eigenvalues. Its part of nonnegative degree is a Borel subalgebra over `ℚ_p`. -/
theorem LieLattice.exists_isRegularGrading_of_witt {L : LieLattice n}
    (hW : H.IsLargeCharacteristic 𝕎) {Q : GL (Fin n) 𝕎} (hQ : H.IsHom L Q.1) :
    ∃ h : Fin n → ℚ_[p], L.IsRegularGrading h := by
  -- Frobenius multiplies `Q` by an automorphism, and some frame `Q h` by one, `a`, that
  -- normalises the torus and permutes the positive roots.
  let Φ : 𝕎 →+* 𝕎 := WittVector.frobenius
  have aut : Q⁻¹ * Q.map Φ ∈ H.autGroup 𝕎 := (hQ.of_mul_eq_one Q.mul_inv).mul (hQ.map _)
  obtain ⟨h, ⟨inner : h ∈ H.identityComponent _, -⟩, w, induces, side : H.SameSide 1 (w 1)⟩ :=
    hW.exists_frobenius_conj_preserving_chamber 1 (H.mem_gradedAut_top aut)
  set a := h⁻¹ * (Q⁻¹ * Q.map Φ * h.map Φ) with a_eq
  -- Let `P` be this frame, read over the fraction field of `W`.
  let P : GL (Fin n) (FractionRing 𝕎) := (Q * h).rationalize
  have hom : H.IsHom L P.1 := (hQ.mul inner.1).map _
  have twist : P.map Φ.rationalize = P * a.rationalize := by simp [P, a_eq, mul_assoc]
  -- So Frobenius fixes the sum `x` of the fundamental coweights, which therefore lies over `ℚ_p`.
  let x := P.1 *ᵥ H.coweight _ 1
  have fixed : Φ.rationalize ∘ x = x := by
    rw [comp_mulVec_coweight, twist, Units.val_mul, ← mulVec_mulVec,
      (induces.map _).mulVec_coweight (hW.map (algebraMap ..)),
      induces.apply_one_eq_one_of_sameSide side]
  have padic (i) : ∃ y, WittVector.ofPadic p k y = x i :=
    WittVector.FractionRing.frobenius_eq_self_iff.1 (congrFun fixed i)
  choose y value using padic
  -- It is a regular grading, and this can be tested over the larger field.
  have regular : L.IsRegularGrading x := hom.frame.isRegularGrading_coweight_one
  rw [← funext value] at regular
  exact ⟨y, (isRegularGrading_comp_iff _).1 regular⟩
