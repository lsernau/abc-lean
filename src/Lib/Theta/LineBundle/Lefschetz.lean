import Lib.LinearAlgebra.Integral.SymplecticBasis
import Lib.Projective.Cone.Segre
import Lib.Theta.LineBundle.Image
import Lib.Theta.LineBundle.ZeroClosure
import Lib.Theta.SiegelSpace.Reduction
import Lib.Theta.Torus.Endomorphism

/-!
# Lefschetz's theorem, and polarisations as pull-backs of principal ones

This file proves that theta functions separate points, and reduces arbitrary polarisations to
principal ones. The torus `ℝ^{2g} / ℤ^{2g}`, with `g = card ι`, has the complex structure of a point
`τ` of Siegel space. Its principal polarisation is the standard symplectic form `E`, with matrix
`-J ι ℤ`. The type of a theta function is its Chern class, and level `M` means characteristics in
`M⁻¹ ℤ^{2g}`.

Let the theta functions whose type is a given polarisation have no common zero (`IsAmpleFamily`). A
translation that preserves the zeros of each of them acts on them as a scalar, and so is a period
(`IsAmpleFamily.mem_intVectors_of_forall_eq_zero`). In particular, if `4 ∣ M`, the theta
basis of level `M` maps the torus injectively to projective space (`proportional_thetaBasis_iff`).
By Frobenius' normal form every polarisation, and more generally every semipositive form, is the
pull-back of a principal one (`exists_eq_pullback_principal_of_posSemidef`).
Chow's theorem (`Lib.Theta.LineBundle.Chow`) and Zarhin's trick read this.

Reference: Mumford, Abelian Varieties, 1970, §§2-3; Birkenhake, Lange, Complex Abelian Varieties,
2004, ch. 4.
-/

open Matrix Heisenberg

/-! ### Theta functions separate points -/

namespace Heisenberg

variable {κ α : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ}
  {G : (κ → ℝ) → α → ℂ} (ample : IsAmpleFamily j E G)
include ample

/-- A theta function `f` can be translated at the cost of doubling its type. Let `E` be the type of
`f` and of an ample family, and let `f(y - a) ≠ 0`. Then some theta function of type `2 E` vanishes
at the zeros of `x ↦ f(x - a)` and not at `y`. -/
theorem IsAmpleFamily.exists_vanishing_on_translate {f} (hf : f ∈ thetaFunctions j E) {a y}
    (ne : f (y - a) ≠ 0) :
    ∃ F ∈ thetaFunctions j (2 • E), F y ≠ 0 ∧ ∀ x, f (x - a) = 0 → F x = 0 := by
  -- Take `F x = f(-a + x) g(-a - x)`, by the theorem of the square.
  obtain ⟨g, hg, g_ne⟩ := ample.exists_apply_ne_zero (-a - y)
  refine ⟨fun x => f (-a + x) * g (-a - x), ?_, ?_, ?_⟩
  · simpa only [div_one] using
      add_mul_sub_mem_thetaFunctions ample.isRiemannForm.transpose_eq hf hg (-a)
  · simp [neg_add_eq_sub, ne, g_ne]
  · simp +contextual [neg_add_eq_sub]

open Complex Real in
/-- The main step towards Lefschetz's theorem. Let `E` be the type of an ample family. A translation
that maps the zeros of each theta function of type `E` to zeros of it is by a period. -/
theorem IsAmpleFamily.mem_intVectors_of_forall_eq_zero {ξ}
    (keeps : ∀ f ∈ thetaFunctions j E, ∀ a, f a = 0 → f (a + ξ) = 0) : ξ ∈ intVectors κ := by
  -- The values at `a` and at `a + ξ` are proportional, as `f(a) g - g(a) f` vanishes at both.
  let V := thetaFunctions j E
  let value (a) (f : V) := f.1 a
  have ne (a) : value a ≠ 0 := by simpa [value, funext_iff] using ample.exists_apply_ne_zero a
  have same (a) : Proportional (value a) (value (a + ξ)) :=
    (proportional_iff_forall_mul_eq (ne a)).2 ⟨ne _, fun f g => sub_eq_zero.1 <|
      keeps _ (value a f • g - value a g • f).2 a (sub_eq_zero.2 (mul_comm ..))⟩
  -- So the functions and their twisted translates define the same map to projective space, and the
  -- twisted translation `T ξ` acts on `V` as a scalar.
  let T := twistedTranslation E
  obtain ⟨c, -, eq : (fun a (f : V) => T ξ f a) = c • value⟩ := exists_eq_smul_of_proportional
    (fun f => twistedTranslation_mem f.2 ξ) (·.2) ne fun a => (same a).smul (exp_ne_zero _)
  have scalar {f} (hf : f ∈ V) : T ξ f = c • f := funext (congrFun₂ eq · ⟨f, hf⟩)
  -- Take the point `u` such that `E(u, ·)` is the coordinate `s`. As `T u` preserves `V`, it
  -- commutes with the scalar `T ξ` there. So the commutator `exp(2πi E(u, ξ))` is one.
  have hE := ample.isRiemannForm
  refine mem_intVectors_iff.2 fun s => ?_
  obtain ⟨u, hu⟩ := (bijective_mulVec_map_intCast hE.det_ne_zero).2 (Pi.single s (-1))
  have coordinate (x) : bilinForm E u x = x s := by
    simp [bilinForm_swap hE.transpose_eq u, bilinForm_apply x, hu]
  obtain ⟨g, mem, g_ne⟩ := ample.exists_apply_ne_zero (u + ξ)
  have commute : T ξ (T u g) = T u (T ξ g) := by
    rw [scalar mem, map_smul,
      scalar (twistedTranslation_mem_of_integral hE.transpose_eq mem fun _ => coordinate _)]
  have phase : cexp (ξ s * (2 * π * I)) = 1 := by
    rw [twistedTranslation_comm hE.transpose_eq, coordinate] at commute
    simpa [T, twistedTranslation_apply, g_ne] using congrFun commute 0
  exact (exp_eq_one_iff.1 phase).imp fun l eq => mod_cast
    (mul_right_cancel₀ two_pi_I_ne_zero eq).symm

/-- If `E` is the type of an ample family, the lattice is its own closure in the type `E`. -/
theorem boundedDegreeZariskiClosure_intVectors_le :
    boundedDegreeZariskiClosure j E (intVectors κ) ≤ intVectors κ := by
  -- The lattice and the origin have the same closure. If `f(a) = 0`, the translate of `f` by `a`
  -- vanishes at the origin, so on the closure.
  refine fun ξ hξ => ample.mem_intVectors_of_forall_eq_zero fun f hf a zero => ?_
  have origin : ξ ∈ boundedDegreeZariskiClosure j E ⊥ :=
    boundedDegreeZariskiClosure_le_of_le intVectors_le_boundedDegreeZariskiClosure hξ
  simpa using origin _ _ (twistedTranslation_mem hf a) (by simpa)

end Heisenberg

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {M : ℕ} [NeZero M]
  {Φ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ}

/-! ### Lefschetz's theorem -/

/-- **Lefschetz's theorem** for the theta basis, the half on separating points. Let `4 ∣ M`. The
vectors of the values of the theta basis of level `M` at `x` and `x'` are proportional if and only
if `x' - x` is a period. -/
theorem proportional_thetaBasis_iff (hM : 4 ∣ M) {x x' : ι ⊕ ι → ℝ} :
    Proportional (τ.thetaBasis M x) (τ.thetaBasis M x') ↔ x' - x ∈ intVectors _ := by
  obtain ⟨k, rfl⟩ := hM
  -- A period multiplies the values by a constant.
  refine ⟨fun ⟨μ, _, eq⟩ => ?_, (τ.isAmpleFamily_thetaBasis (by grind)).proportional_of_sub_mem⟩
  -- If `x' - x` is not a period, some `f` in the type of an ample family vanishes at `c` and not
  -- at `c + x' - x`. Its translate by `x - c` is a factor of a theta function `F` of type `M² E`
  -- that separates the points.
  have : NeZero k := ⟨right_ne_zero_of_mul (NeZero.ne (4 * k))⟩
  have ample := (τ.isAmpleFamily_thetaBasis (even_two_mul k)).pow two_ne_zero
  refine ample.mem_intVectors_of_forall_eq_zero fun f hf c vanish => by_contra fun f_ne => ?_
  obtain ⟨F, mem, ne : F x' ≠ 0, vanishes⟩ := ample.exists_vanishing_on_translate hf (a := x - c)
    (by rwa [← sub_add, add_comm])
  have zero : F x = 0 := vanishes x (by simpa)
  rw [smul_smul, smul_smul, show 2 * 2 * (2 * k) ^ 2 = (4 * k) ^ 2 by ring] at mem
  obtain ⟨α, expand⟩ := exists_eq_sum_thetaBasis (by grind) mem
  have multiple : F x' = μ * F x := by rw [expand, expand, eq, dotProduct_smul, smul_eq_mul]
  simp [multiple, zero] at ne

/-! ### Principal polarisations -/

/-- **Frobenius.** Let `Φ` be an integral alternating form of rank `2 g` on a complex torus, such
that `Φ(j x, y)` is symmetric and positive semidefinite. Then `Φ` is the pull-back `Qᵀ E Q` of the
principal polarisation along a homomorphism `Q` to the torus of a point `W` of Siegel space of genus
`g`. The point `W` can be taken reduced: its real part is bounded and its imaginary part bounded
below (`IsReduced`). -/
theorem exists_eq_pullback_principal_of_posSemidef {κ : Type} [Fintype κ] [DecidableEq κ]
    {j : Matrix κ κ ℝ} {Φ : Matrix κ κ ℤ} (mul_self : j * j = -1) (skew : Φᵀ = -Φ)
    (nonneg : (jᵀ * Φ.map ((↑) : ℤ → ℝ)).PosSemidef)
    (genus : (Φ.map ((↑) : ℤ → ℝ)).rank / 2 = Fintype.card ι) :
    ∃ (W : SiegelSpace ι) (Q : _), W.IsReduced ∧ IsComplexTorusHom j W.complexStructure Q ∧
      Φ = Qᵀ * -J ι ℤ * Q := by
  -- Take `Q` from Frobenius' normal form. By its rank it is onto.
  obtain ⟨Q, rfl⟩ := exists_eq_transpose_mul_neg_J_mul (ι := ι) skew (by omega)
  let R := Q.map ((↑) : ℤ → ℝ)
  have full : R.rank = Fintype.card (ι ⊕ ι) := (rank_le_card_height _).antisymm <| by
    grw [Fintype.card_sum, ← genus, map_mul_intCast, rank_mul_le_right]
    lia
  -- So `j` descends along `Q`.
  obtain ⟨W, hom⟩ := exists_complexStructure_mul_eq mul_self
    (mulVec_surjective_iff_rank_eq_card.2 full) <| by
    simpa [map_mul_intCast, transpose_map, Matrix.map_neg, Matrix.mul_assoc, map_intCast_J,
      J_transpose] using nonneg.transpose
  -- Change the symplectic basis.
  obtain ⟨γ, reduced : (γ • W).IsReduced⟩ := W.exists_isReduced_smul
  refine ⟨γ • W, γ.1 * Q, reduced, (W.isComplexTorusHom_smul γ).mul hom, ?_⟩
  simp [↓pullback_mul, SymplecticGroup.mem_iff'.1 γ.2]

/-- Every polarisation `Φ` of a complex torus is the pull-back `Qᵀ E Q` of the principal
polarisation along a homomorphism `Q` to the torus of a reduced point `W` of Siegel space. -/
theorem _root_.IsRiemannForm.exists_eq_pullback_principal {j} (hΦ : IsRiemannForm j Φ) :
    ∃ (W : SiegelSpace ι) (Q : _), W.IsReduced ∧ IsComplexTorusHom j W.complexStructure Q ∧
      Φ = Qᵀ * -J ι ℤ * Q :=
  exists_eq_pullback_principal_of_posSemidef hΦ.mul_self hΦ.transpose_eq hΦ.posDef.posSemidef <| by
    simp [rank_of_isUnit _ (isUnit_map_intCast ℝ hΦ.det_ne_zero), ← two_mul]

/-- For every polarisation `Φ` of a complex torus there is an isogeny `b` from the torus of a point
of Siegel space such that `Φ` pulls back to `M² E` for some `M > 0` divisible by `4`. -/
theorem _root_.IsRiemannForm.exists_isogeny_pullback_eq_smul_principal {j}
    (hΦ : IsRiemannForm j Φ) :
    ∃ (τ : SiegelSpace ι) (b : _) (M : ℕ) (_ : NeZero M), 4 ∣ M ∧
      IsComplexTorusHom τ.complexStructure j b ∧ b.det ≠ 0 ∧ bᵀ * Φ * b = M ^ 2 • -J ι ℤ := by
  -- It is the pull-back of a principal one along some `Q`. Take a multiple of `Q⁻¹`.
  obtain ⟨τ, Q, -, hQ, rfl⟩ := hΦ.exists_eq_pullback_principal
  have det_ne : Q.det ≠ 0 := hΦ.det_ne_zero_of_pullback
  refine ⟨τ, (4 : ℤ) • Q.adjugate, 4 * Q.det.natAbs, ⟨by simpa⟩, dvd_mul_right ..,
    (hQ.adjugate det_ne).smul _, by simp [det_adjugate, det_ne, -zsmul_eq_mul], ?_⟩
  rw [pullback_smul_adjugate_pullback, Int.natAbs_mul]
  rfl

end SiegelSpace
