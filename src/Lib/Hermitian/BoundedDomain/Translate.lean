import Lib.Hermitian.BoundedDomain.Chart
import Lib.Hermitian.SymmetricSpace.Domain

/-!
# The Hodge decomposition and the action of `Aut 𝔤_ℂ`

This file describes how complex automorphisms of a Lie algebra `𝔤` move the points of its hermitian
symmetric domain. A point `y` of the domain is a *period point*: an element of `𝔤_ℝ` with
`(ad y)³ = -ad y` for which `1 + 2 (ad y)²` is a Cartan involution. It splits `𝔤_ℂ` into the
eigenspaces `𝔭⁺_y`, `𝔨_y`, `𝔭⁻_y` of `ad y` for `i`, `0`, `-i`, the parts of degree `1`, `0`, `-1`
for the Hodge cocharacter `-i y`. The outer two are abelian and dual for the Killing form `B`, and
`π⁻_y = projMinus y` is the projection onto `𝔭⁻_y`.

Let `F⁰_y = 𝔨_y ⊕ 𝔭⁺_y` be the step of the Hodge filtration; `𝔭⁺_y` is its orthogonal. The element
`-i y` is a short grading (`IsShort`), whose *tangent part* is the part `𝔭⁻_y` of degree `-1`. The
main tool says that two short gradings with one part of degree one differ by a vector of it
(`IsKilling.sub_mem_tangent_neg`). Hence `y ↦ 𝔭⁺_y` embeds the domain in a flag variety, its compact
dual. We call `y` the *translate* `g · x` if `g` carries `𝔭⁺_x` onto `𝔭⁺_y` (`IsTranslate`). For an
automorphism `g` this gives `-i y ≡ -i g x` modulo `𝔭⁺_y`, and `y = g x` if `g` is real. For points
`x`, `y` of the domain `𝔭⁻_y` is a complement of `F⁰_x` (`isTransversal_hodgeCocharacter`). So
`x = exp (ad Z) · y` for one `Z ∈ 𝔭⁻_y`, the Harish-Chandra coordinate of `x` centred at `y`, and
`-i x ≡ -i y + Z` modulo `𝔭⁺_x`. In real terms this is the Cayley equation `y - x = [x + y, re Z]`;
it shows that the domain projects injectively to each tangent space (`eq_of_lie_eq_lie`).

Reference: Viviani, A tour on Hermitian symmetric manifolds, 2013, Thm 2.22 (Borel embedding);
Helgason, Differential Geometry, Lie Groups, and Symmetric Spaces, 2001 edition, ch. VIII.
-/

open Matrix Complex Cocharacter
open HermitianDatum (hodgeCocharacter hodgeCocharacter_apply)

noncomputable section

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {x y : Fin n → ℝ} {μ ν Z : Fin n → ℂ}
  {g : Matrix (Fin n) (Fin n) ℂ}

/-! ### The Hodge cocharacter and the projections -/

/-- The complexification of `ad y` is `ad` of `y` regarded as an element of `𝔤_ℂ`. -/
theorem map_ofReal_ad (y : Fin n → ℝ) : (L.ad ℝ y).map ofReal = L.ad ℂ (ofReal ∘ y) :=
  L.map_ad y ofRealHom

/-- The inclusion of `𝔤_ℝ` in `𝔤_ℂ` preserves brackets. -/
theorem ofReal_comp_lie (x y : Fin n → ℝ) : ofReal ∘ ⁅x, y⁆ = ⁅ofReal ∘ x, ofReal ∘ y⁆ :=
  L.comp_lie x y ofRealHom

/-- The complexification of the Hodge form at `y` is `-B(·, θ_y ·)` on `𝔤_ℂ`. -/
theorem map_ofReal_hodgeForm (y : Fin n → ℝ) :
    (L.hodgeForm y).map ofReal = -(L.killing ℂ * (L.cartanInvolution y).map ofReal) := by
  ext
  simp [hodgeForm, killing, Matrix.mul_apply]

/-- For the hermitian Killing form `B(v̄, w)`, the adjoint of `ad ν` is `-ad ν̄`. -/
theorem conjTranspose_ad_mul_killing (ν : Fin n → ℂ) :
    (L.ad ℂ ν)ᴴ * L.killing ℂ = L.killing ℂ * L.ad ℂ (-star ν) := by
  rw [map_neg, mul_neg, ← L.transpose_ad_mul_killing]
  exact congrArg (· * _) (ext (by simp [ad_eq_sum, Matrix.sum_apply]))

/-- The map `y ↦ -i y` commutes with real matrices. -/
theorem hodgeCocharacter_mulVec {n' : ℕ} (α : Matrix (Fin n') (Fin n) ℝ) (y : Fin n → ℝ) :
    hodgeCocharacter (α *ᵥ y) = α.map ofReal *ᵥ hodgeCocharacter y := by
  simp only [hodgeCocharacter_apply, ofReal_comp_mulVec, mulVec_smul]

/-- `𝔭⁻_y` is the eigenspace of `ad y` for `-i`. -/
theorem mem_pMinus_iff_lie : Z ∈ L.pMinus y ↔ ⁅ofReal ∘ y, Z⁆ = -I • Z := by
  rw [mem_tangent_iff, hodgeCocharacter_apply, smul_lie, ← inv_I, inv_smul_eq_iff₀ I_ne_zero,
    inv_I, smul_neg, neg_smul]

/-- For a period point `y` the element `μ = -i y` satisfies `(ad μ)³ = ad μ`. -/
theorem ad_hodgeCocharacter_pow_three (hy : y ∈ L.periodPoints) :
    L.ad ℂ (hodgeCocharacter y) ^ 3 = L.ad ℂ (hodgeCocharacter y) := by
  have cube : L.ad ℂ (ofReal ∘ y) ^ 3 = -L.ad ℂ (ofReal ∘ y) := by
    simpa only [map_pow, map_neg, ← map_ofReal_ad] using! congrArg ofRealHom.mapMatrix hy.1
  rw [hodgeCocharacter_apply, map_smul, smul_pow, cube]
  simp [pow_three]

section ComplexAlgebra

variable (L) {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

/-- The Lie algebra `𝔤 ⊗ R` over a complex algebra `R` is a complex Lie algebra. -/
instance (priority := low) instLieAlgebraComplexForallFin : LieAlgebra ℂ (Fin n → R) where
  lie_smul a _ := mulVec_smul _ a

theorem hodgeProj_mulVec (μ a : Fin n → R) : L.hodgeProj μ *ᵥ a = tangentProj μ a := by
  simp [tangentProj_apply, hodgeProj, smul_mulVec, sub_mulVec, mulVec_sub, ← mulVec_mulVec]

theorem map_hodgeProj (μ : Fin n → R) (f : R →ₐ[ℂ] S) :
    (L.hodgeProj μ).map f = L.hodgeProj (f ∘ μ) := by
  have ad : f.mapMatrix (L.ad R μ) = L.ad S (f ∘ μ) := L.map_ad _ f.toRingHom
  simp only [hodgeProj, ← ad, ← f.mapMatrix_apply, map_smul, map_mul, map_sub, map_one]

/-- The projections onto the parts of degree `1` and `-1` are adjoint for the Killing form. -/
theorem transpose_hodgeProj_neg_mul_killing (μ : Fin n → R) :
    (L.hodgeProj (-μ))ᵀ * L.killing R = L.killing R * L.hodgeProj μ := by
  simp [hodgeProj, add_mul, mul_assoc, transpose_ad_mul_killing,
    ← mul_assoc _ (L.killing R), sub_eq_add_neg, mul_add]

variable {L} in
/-- A homomorphism `α` of Lie algebras that maps `μ` to `μ'` intertwines their projections. -/
theorem IsHom.mul_hodgeProj {n' : ℕ} {L' : LieLattice n'} {α : Matrix (Fin n') (Fin n) R}
    (hom : L.IsHom L' α) {μ μ'} (eq : α *ᵥ μ = μ') : α * L.hodgeProj μ = L'.hodgeProj μ' * α :=
  ext_iff_mulVec.2 fun v => by
    simp [hodgeProj_mulVec, tangentProj_apply, ← mulVec_mulVec, mulVec_smul, mulVec_sub,
      hom.mulVec_lie, eq]

end ComplexAlgebra

/-- The Hodge projection of a short grading projects onto the part of degree `-1`. -/
theorem isProj_hodgeProj (hμ : IsShort μ) :
    LinearMap.IsProj (Cocharacter.tangent μ) (L.hodgeProj μ).mulVecLin := by
  rw [show (L.hodgeProj μ).mulVecLin = tangentProj μ from LinearMap.ext (L.hodgeProj_mulVec μ)]
  exact ⟨hμ.tangentProj_mem_tangent, fun _ => tangentProj_of_mem_tangent⟩

/-! ### Short gradings with one part of degree one -/

/-- An automorphism maps short gradings to short gradings. -/
theorem IsAutomorphism.isShort_mulVec (hg : L.IsAutomorphism g) (hμ : IsShort μ) :
    IsShort (g *ᵥ μ) := (mulVec_surjective_iff_isUnit.2 hg.isUnit).forall.2 fun a => by
  simp only [← hg.isHom.mulVec_lie, hμ a]

/-- An automorphism maps the tangent part of `μ` onto that of the image of `μ`. -/
theorem IsAutomorphism.tangent_mulVec (hg : L.IsAutomorphism g) :
    Cocharacter.tangent (g *ᵥ μ) = (Cocharacter.tangent μ).map g.mulVecLin :=
  Submodule.ext <| (mulVec_surjective_iff_isUnit.2 hg.isUnit).forall.2 fun a => by
    simp [mem_tangent_iff, ← hg.isHom.mulVec_lie, ← mulVec_neg,
      (mulVec_injective_of_isUnit hg.isUnit).eq_iff]

/-- An automorphism maps the part of degree one for `μ` onto that for the image of `μ`. -/
theorem IsAutomorphism.tangent_neg_mulVec (hg : L.IsAutomorphism g) :
    Cocharacter.tangent (-(g *ᵥ μ)) = (Cocharacter.tangent (-μ)).map g.mulVecLin := by
  rw [← mulVec_neg, hg.tangent_mulVec]

namespace IsKilling

variable (hL : L.IsKilling)
include hL

/-- The orthogonal of `F⁰` for a nondegenerate Killing form is the part of degree one. -/
theorem killingPerp_filtrationZero (μ : Fin n → ℂ) :
    L.killingPerp (filtrationZero μ) = Cocharacter.tangent (-μ) := Submodule.ext fun w =>
  calc _ ↔ ∀ a, (⁅μ, a⁆ + a) ⬝ᵥ L.killing ℂ *ᵥ w = 0 := mem_killingPerp.trans Set.forall_mem_range
    _ ↔ ∀ a, a ⬝ᵥ L.killing ℂ *ᵥ ⁅μ, w⁆ = a ⬝ᵥ L.killing ℂ *ᵥ w := by
        simp only [add_dotProduct, lie_dotProduct_killing, neg_add_eq_zero]
    _ ↔ ⁅μ, w⁆ = w := ⟨eq_of_forall_killing_eq (hL.isUnit_killing ℂ), fun eq a => by rw [eq]⟩
    _ ↔ _ := mem_tangent_neg_iff.symm

/-- If the Killing form `B` is nondegenerate, the trace of `ad ξ` after the projection onto the part
of degree one for `μ` is `B(ξ, μ) / 2`. -/
theorem trace_ad_mul_hodgeProj (ξ μ : Fin n → ℂ) :
    (L.ad ℂ ξ * L.hodgeProj (-μ)).trace = ξ ⬝ᵥ L.killing ℂ *ᵥ μ / 2 := by
  -- The projection is `(M² + M) / 2` for `M = ad μ`. Like its factors, `T = M ad ξ M` is skew, so
  -- has trace zero.
  let T := L.ad ℂ μ * (L.ad ℂ ξ * L.ad ℂ μ)
  have skew : SemiconjBy (L.killing ℂ) (-T) Tᵀ := by
    simp [SemiconjBy, T, mul_assoc, transpose_ad_mul_killing, ← mul_assoc _ (L.killing ℂ)]
  have zero : T.trace = 0 := by simpa [self_eq_neg] using skew.trace_eq (hL.isUnit_killing ℂ)
  rw [trace_mul_comm, mul_assoc] at zero
  simp [hodgeProj, mul_sub, mul_add, dotProduct_killing_mulVec_eq_trace, zero,
    div_eq_inv_mul]

/-- Let the Killing form `B` be nondegenerate. For `ξ` in the step `F⁰` of a short grading `μ`, the
trace of `ad ξ` on the part of degree one is `B(ξ, μ) / 2`. It may be read with any projection `g`
onto this part. -/
theorem trace_ad_mul_of_isProj (hμ : IsShort μ) {ξ} (hξ : ξ ∈ filtrationZero μ)
    (hg : LinearMap.IsProj (Cocharacter.tangent (-μ)) g.mulVecLin) :
    (L.ad ℂ ξ * g).trace = ξ ⬝ᵥ L.killing ℂ *ᵥ μ / 2 := by
  -- Compare `g` with the projection `P` of the grading. The map `ad ξ` keeps their image.
  have keeps := hμ.filtrationZero_le_normalizer hξ
  have hP := L.isProj_hodgeProj hμ.neg
  set P := L.hodgeProj (-μ)
  have left : P * g = g := ext_iff_mulVec.2 fun v => by simpa using hP.map_id _ (hg.map_mem v)
  have right : g * (L.ad ℂ ξ * P) = L.ad ℂ ξ * P := ext_iff_mulVec.2 fun v => by
    simpa only [← mulVec_mulVec] using! hg.map_id _ (keeps _ (hP.map_mem v))
  rw [← left, ← mul_assoc, trace_mul_comm, right, hL.trace_ad_mul_hodgeProj]

/-- **Gradings with one part of degree one.** In a semisimple Lie algebra, two short gradings with
the same part of degree one differ by a vector of that part. -/
theorem sub_mem_tangent_neg (hμ : IsShort μ) (hν : IsShort ν)
    (same : Cocharacter.tangent (-ν) = Cocharacter.tangent (-μ)) :
    μ - ν ∈ Cocharacter.tangent (-μ) := by
  -- This part is the orthogonal of `F⁰`. For `ξ ∈ F⁰` the trace of `ad ξ` on it is `B(ξ, μ) / 2`.
  -- Read with the projection of `ν`, it is `B(ξ, ν) / 2`.
  refine (hL.killingPerp_filtrationZero μ).le (mem_killingPerp.2 fun ξ hξ => ?_)
  have trace : (L.ad ℂ ξ * L.hodgeProj (-ν)).trace = _ :=
    hL.trace_ad_mul_of_isProj hμ hξ (same ▸ isProj_hodgeProj hν.neg)
  simpa [hL.trace_ad_mul_hodgeProj, mulVec_sub, sub_eq_zero] using trace.symm

end IsKilling

end LieLattice

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {x y y' z : Fin n → ℝ} {ν w : Fin n → ℂ}
  {g g' : Matrix (Fin n) (Fin n) ℂ}

/-! ### The decomposition at a point of the domain -/

section Decomposition

variable {Z : Fin n → ℂ} (hy : y ∈ D.domain)
include hy

/-- For a point `y` of the domain the element `-i y` grades `𝔤_ℂ` in degrees `-1`, `0`, `1`. -/
theorem isShort_hodgeCocharacter : IsShort (hodgeCocharacter y) := fun a => by
  simpa [pow_three, ← mulVec_mulVec] using
    congr($(D.ad_hodgeCocharacter_pow_three (mem_periodPoints hy)) *ᵥ a)

/-- At a point of the domain `π⁻_y` projects onto `𝔭⁻_y`. -/
theorem isProj_projMinus : LinearMap.IsProj (D.pMinus y) (D.projMinus y).mulVecLin :=
  D.isProj_hodgeProj (isShort_hodgeCocharacter hy)

/-- A vector `Z` lies in `𝔭⁻_y` if and only if its real part `b` lies in the tangent space
`𝔭_y = [y, 𝔤_ℝ]` and its imaginary part is `[y, b]`. -/
theorem mem_pMinus_iff_re : Z ∈ D.pMinus y ↔ re ∘ Z ∈ D.tangent y ∧ im ∘ Z = ⁅y, re ∘ Z⁆ := by
  -- Write `Z = b + i c`. As `ad y` is real, `[y, Z] = -i Z` says `[y, b] = c` and `[y, c] = -b`.
  have re_im : ⁅ofReal ∘ y, Z⁆ = -I • Z ↔
      ⁅y, re ∘ Z⁆ = im ∘ Z ∧ ⁅y, im ∘ Z⁆ = -(re ∘ Z) := by
    simp [funext_iff, Complex.ext_iff, mulVec, dotProduct, forall_and, ← LieLattice.ad_mulVec,
      ← D.map_ofReal_ad]
  have tangent : re ∘ Z ∈ D.tangent y ↔ ⁅y, ⁅y, re ∘ Z⁆⁆ = -(re ∘ Z) :=
    D.mem_tangent_iff_ad_ad_eq_neg (mem_periodPoints hy)
  rw [D.mem_pMinus_iff_lie, re_im, tangent]
  -- Given `c = [y, b]`, the equations `[y, c] = -b` and `[y, [y, b]] = -b` agree.
  grind

/-- An element of `𝔭⁻_y` with the real part `b` is `b + i [y, b]`. -/
theorem eq_add_of_re_eq (hZ : Z ∈ D.pMinus y) {b} (real : re ∘ Z = b) :
    Z = ofReal ∘ b + I • ofReal ∘ ⁅y, b⁆ := by
  simp [← real, ← ((mem_pMinus_iff_re hy).1 hZ).2, funext_iff, Complex.ext_iff]

/-- An element of `𝔭⁻_y` is determined by its real part. -/
theorem injOn_re_pMinus : Set.InjOn (re ∘ ·) (D.pMinus y : Set (Fin n → ℂ)) := fun _ h _ h' eq ↦
  (eq_add_of_re_eq hy h eq).trans (eq_add_of_re_eq hy h' rfl).symm

/-- The complex dimension of `𝔭⁻_y` is half the real dimension of `𝔭_y`, the rank of `ad y`. -/
theorem two_mul_finrank_pMinus : 2 * Module.finrank ℂ (D.pMinus y) = (D.ad ℝ y).rank :=
  Submodule.two_mul_finrank_eq_of_mem_iff_re fun _ => mem_pMinus_iff_re hy

end Decomposition

/-! ### Rational subspaces -/

section Rational

variable {U V : Submodule ℚ (Fin n → ℚ)}

/-- For a rational subspace `U`, the Hodge cocharacter of `y` lies in `U_ℂ` if and only if
`y ∈ U_ℝ`. -/
theorem hodgeCocharacter_mem_complexSpan_iff :
    hodgeCocharacter y ∈ U.complexSpan ↔ y ∈ U.realSpan :=
  (Submodule.smul_mem_iff _ (neg_ne_zero.2 I_ne_zero)).trans Submodule.ofReal_mem_piBaseChange_iff

theorem hodgeCocharacter_sub_mem_iff :
    hodgeCocharacter x - hodgeCocharacter y ∈ U.complexSpan ↔ x - y ∈ U.realSpan := by
  rw [← map_sub, hodgeCocharacter_mem_complexSpan_iff]

/-- The cocharacter of `y` brackets `U_ℂ` into `V_ℂ` if and only if `y` brackets `U_ℝ` into `V_ℝ`:
both say that `y` lies in the span of the transporter. -/
theorem hodgeCocharacter_lie_mem_iff :
    (∀ a ∈ U.complexSpan, ⁅hodgeCocharacter y, a⁆ ∈ V.complexSpan) ↔
      ∀ a ∈ U.realSpan, ⁅y, a⁆ ∈ V.realSpan := by
  simp only [← Submodule.mem_transporter', D.transporter_piBaseChange,
    hodgeCocharacter_mem_complexSpan_iff]

end Rational

/-! ### The eigenspace `𝔭⁺_y` -/

/-- `𝔭⁺_y` is the part of degree one for the grading by `-i y`. -/
theorem mem_pPlus : w ∈ D.pPlus y ↔ ⁅hodgeCocharacter y, w⁆ = w :=
  Cocharacter.mem_tangent_neg_iff

/-- `𝔭⁺_y` is the eigenspace of `ad y` for `i`. -/
theorem mem_pPlus_iff_lie : w ∈ D.pPlus y ↔ ⁅ofReal ∘ y, w⁆ = I • w := by
  rw [mem_pPlus, hodgeCocharacter_apply, smul_lie, ← inv_I, inv_smul_eq_iff₀ I_ne_zero]

/-- If `ν ≡ -i y` modulo `𝔭⁺_y`, then `𝔭⁺_y` is also the part of degree one for `ν`. -/
theorem mem_pPlus_iff_of_sub_mem (hy : y ∈ D.domain) (mem : hodgeCocharacter y - ν ∈ D.pPlus y) :
    w ∈ D.pPlus y ↔ ⁅ν, w⁆ = w := by
  rw [pPlus, ← (isShort_hodgeCocharacter hy).tangent_neg_eq_of_sub_mem mem,
    Cocharacter.mem_tangent_neg_iff]

/-- Real vectors whose cocharacters are congruent modulo `𝔭⁺_y` are equal. -/
theorem eq_of_sub_mem_pPlus (mem : hodgeCocharacter x - hodgeCocharacter z ∈ D.pPlus y) :
    x = z := by
  -- For `d = x - z` the imaginary part of `[-i y, -i d] = -i d` is `0 = -d`.
  ext i
  simpa [hodgeCocharacter_apply, ← D.ofReal_comp_lie, neg_add_eq_zero] using
    congr(($(mem_pPlus.1 mem) i).im).symm

/-- Let `y` be a point of the domain and `ν ≡ -i y` modulo `𝔭⁺_y`. Then for a real vector `y'` the
element `μ = -i y'` solves `[ν, μ] = μ - ν` if and only if `y' = y`. So `ν` determines `y` by a
polynomial equation. -/
theorem lie_eq_sub_iff_eq (hy : y ∈ D.domain) (mem : hodgeCocharacter y - ν ∈ D.pPlus y) :
    ⁅ν, hodgeCocharacter y'⁆ = hodgeCocharacter y' - ν ↔ y' = y :=
  calc _ ↔ hodgeCocharacter y' - ν ∈ D.pPlus y := by
        rw [mem_pPlus_iff_of_sub_mem hy mem, lie_sub, lie_self, sub_zero]
    _ ↔ y' = y :=
      ⟨fun mem' => eq_of_sub_mem_pPlus (by simpa using sub_mem mem' mem), fun eq => by rwa [eq]⟩

/-! ### Translates -/

/-- The identity translates each point of the domain to itself. -/
theorem isTranslate_one (hy : y ∈ D.domain) : D.IsTranslate 1 y y := ⟨hy, by simp, hy⟩

/-- If `y = g · x` and `z = g' · y`, then `z = (g' g) · x`. -/
theorem IsTranslate.trans (h : D.IsTranslate g x y) (h' : D.IsTranslate g' y z) :
    D.IsTranslate (g' * g) x z :=
  ⟨h'.1, by rw [mulVecLin_mul, Submodule.map_comp, ← h.2, h'.2], h.mem_left⟩

/-- If `y = g · x` for an automorphism `g`, then `-i y ≡ -i g x` modulo `𝔭⁺_y`: these two short
gradings have the part `𝔭⁺_y` of degree one. -/
theorem IsTranslate.sub_mem_pPlus (h : D.IsTranslate g x y) (hg : D.IsAutomorphism g) :
    hodgeCocharacter y - g *ᵥ hodgeCocharacter x ∈ D.pPlus y :=
  D.isKilling.sub_mem_tangent_neg (isShort_hodgeCocharacter h.1)
    (hg.isShort_mulVec (isShort_hodgeCocharacter h.mem_left))
    (hg.tangent_neg_mulVec.trans h.2.symm)

/-- **The translate is unique**: if `y = g · x` and `y' = g · x`, then `y = y'`. In other words, a
point `y` of the domain is determined by `𝔭⁺_y`. -/
theorem IsTranslate.unique (h : D.IsTranslate g x y) (h' : D.IsTranslate g x y') : y = y' :=
  eq_of_sub_mem_pPlus <| D.isKilling.sub_mem_tangent_neg
    (isShort_hodgeCocharacter h.1) (isShort_hodgeCocharacter h'.1) (h'.2.trans h.2.symm)

/-- For an automorphism `g` of `𝔤_ℝ` that maps the domain into itself, the translate `g · y` is the
image `g y`. -/
theorem IsRealAut.isTranslate {g : Matrix (Fin n) (Fin n) ℝ} (hg : D.IsRealAut g)
    (hy : y ∈ D.domain) : D.IsTranslate (g.map ofReal) y (g *ᵥ y) := by
  -- The map `g` takes the grading of `y` to that of `g y`.
  refine ⟨hg.mapsTo hy, ?_, hy⟩
  rw [pPlus, LieLattice.hodgeCocharacter_mulVec]
  exact (hg.toIsAutomorphism.map ofRealHom).tangent_neg_mulVec

/-! ### The Harish-Chandra coordinate -/

/-- The real part of an element of `𝔭⁻_y` is a tangent vector at `y`. -/
theorem re_mem_tangent (hy : y ∈ D.domain) (hw : w ∈ D.pMinus y) : re ∘ w ∈ D.tangent y :=
  ((mem_pMinus_iff_re hy).1 hw).1

/-- The Hodge gradings of two points of the domain are transversal: `𝔭⁻` at either point meets
`F⁰ = 𝔨 ⊕ 𝔭⁺` at the other only in zero. So the coordinate of one centred at the other is
defined. -/
theorem isTransversal_hodgeCocharacter (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    IsTransversal (hodgeCocharacter y) (hodgeCocharacter x) := by
  -- Let `b + i [p, b] ∈ 𝔭⁻_p` lie in `F⁰_q`. Then `[q + p, b]` commutes with `q`, so `b = 0`.
  have disjoint {p q} (hp : p ∈ D.domain) (hq : q ∈ D.domain) :
      Disjoint (D.pMinus p) (D.hodgeFiltration q) := by
    refine Submodule.disjoint_def.2 fun w minus zero => ?_
    have w_eq := eq_add_of_re_eq hp minus rfl
    set b := re ∘ w
    -- This is the real part of `[μ, [μ, w]] = [μ, w]`, `μ = -i q`.
    have real : -⁅q, ⁅q, b⁆⁆ = ⁅q, ⁅p, b⁆⁆ := funext fun i => by
      rw [(isShort_hodgeCocharacter hq).mem_filtrationZero_iff, w_eq] at zero
      simpa [hodgeCocharacter_apply, ← D.ofReal_comp_lie] using congr(($zero i).re)
    have b_eq : b = 0 := eq_zero_of_lie_add_lie_eq_zero hq hp hq (re_mem_tangent hp minus)
      (by rw [add_lie, lie_add, ← real, add_neg_cancel])
    simp [w_eq, b_eq]
  exact ⟨isShort_hodgeCocharacter hy, isShort_hodgeCocharacter hx, disjoint hy hx, disjoint hx hy⟩

/-- The Harish-Chandra coordinate centred at `y` lies in `𝔭⁻_y`. -/
theorem harishChandraCoord_mem_pMinus (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    D.harishChandraCoord y x ∈ D.pMinus y :=
  (isTransversal_hodgeCocharacter hx hy).harishChandraCoord_mem_tangent

/-- The centre has the Harish-Chandra coordinate zero. -/
@[simp] theorem harishChandraCoord_self : D.harishChandraCoord y y = 0 :=
  Cocharacter.harishChandraCoord_self _

/-- For the coordinate `Z` of `x` centred at `y`, the part of degree one for the grading `-i y + Z`
is `𝔭⁺_x`. -/
theorem tangent_neg_add_harishChandraCoord (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    tangent (-(hodgeCocharacter y + D.harishChandraCoord y x)) = D.pPlus x := by
  -- This grading has the filtration `F⁰_x`. Take orthogonals.
  have same := (isTransversal_hodgeCocharacter hx hy).filtrationZero_add_harishChandraCoord
  simpa only [D.isKilling.killingPerp_filtrationZero] using! congrArg D.killingPerp same

/-- For `w ∈ 𝔭⁻_y`, the map `exp (ad w)` takes the grading `-i y` to `-i y + w`. -/
theorem innerAut_mulVec_hodgeCocharacter (hw : w ∈ D.pMinus y) :
    D.innerAut ℂ w *ᵥ hodgeCocharacter y = hodgeCocharacter y + w := by
  have bracket : ⁅w, hodgeCocharacter y⁆ = w := by
    rw [← lie_skew, Cocharacter.mem_tangent_iff.1 hw, neg_neg]
  rw [D.innerAut_mulVec_of_lie_lie_eq_zero (by rw [bracket, lie_self]), bracket]

/-- **The Harish-Chandra embedding**: `x = exp (ad Z) · y` for the coordinate `Z` of `x` centred
at `y`. -/
theorem isTranslate_harishChandraCoord (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    D.IsTranslate (D.innerAut ℂ (D.harishChandraCoord y x)) y x := by
  refine ⟨hx, ?_, hy⟩
  rw [← tangent_neg_add_harishChandraCoord hx hy,
    ← innerAut_mulVec_hodgeCocharacter (harishChandraCoord_mem_pMinus hx hy)]
  exact (D.isAutomorphism_innerAut _).tangent_neg_mulVec

/-- Let `x` have the coordinate `Z` centred at `y`. The grading `ν = -i y + Z` is congruent to
`μ = -i x` modulo `𝔭⁺_x`, that is, `[ν, μ] = μ - ν`. -/
theorem hodgeCocharacter_sub_mem_pPlus (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    hodgeCocharacter x - (hodgeCocharacter y + D.harishChandraCoord y x) ∈ D.pPlus x := by
  rw [← innerAut_mulVec_hodgeCocharacter (harishChandraCoord_mem_pMinus hx hy)]
  exact (isTranslate_harishChandraCoord hx hy).sub_mem_pPlus (D.isAutomorphism_innerAut _)

/-- **The Cayley equation.** The real part of the coordinate of `x` centred at `y` is the one
tangent vector `b` at `y` with `y - x = [x + y, b]`, that is, `(1 - ad b) x = (1 + ad b) y`. -/
theorem re_harishChandraCoord_eq_iff (hx : x ∈ D.domain) (hy : y ∈ D.domain) {b} :
    re ∘ D.harishChandraCoord y x = b ↔ b ∈ D.tangent y ∧ y - x = ⁅x + y, b⁆ := by
  -- Take the imaginary part of `[-i x, w] = w` for `w = -i x - (-i y + Z)`, `Z = a + i [y, a]`.
  have minus := harishChandraCoord_mem_pMinus hx hy
  have plus := mem_pPlus.1 (hodgeCocharacter_sub_mem_pPlus hx hy)
  rw [eq_add_of_re_eq hy minus rfl] at plus
  set a := re ∘ D.harishChandraCoord y x
  have imaginary : ⁅x, a⁆ = -x - (-y + ⁅y, a⁆) := funext fun i ↦ by
    simpa [hodgeCocharacter_apply, ← D.ofReal_comp_lie] using! congr(($plus i).im)
  have cayley : y - x = ⁅x + y, a⁆ := by linear_combination -imaginary - add_lie x y a
  refine ⟨fun eq ↦ by simp only [← eq, re_mem_tangent hy minus, cayley, and_self, a], ?_⟩
  -- The difference of two solutions commutes with `x + y`.
  exact fun ⟨hb, eq⟩ ↦ sub_eq_zero.1 <| eq_zero_of_lie_add_lie_eq_zero hx hy hy
    (sub_mem (re_mem_tangent hy minus) hb) (by rw [lie_sub, ← cayley, eq, sub_self, lie_zero])

/-- **The domain projects injectively to each tangent space**: a point `x` is determined by
`[z, x] ∈ 𝔭_z`, as a point of a sheet of a hyperboloid is by its shadow. So points that commute are
equal. -/
theorem eq_of_lie_eq_lie (hx : x ∈ D.domain) (hy : y ∈ D.domain) (hz : z ∈ D.domain)
    (eq : ⁅z, x⁆ = ⁅z, y⁆) : x = y := by
  -- The difference `y - x = [x + y, b]` commutes with `z`, so `b = 0`.
  obtain ⟨tangent, cayley⟩ := (re_harishChandraCoord_eq_iff hx hy).1 rfl
  rwa [eq_zero_of_lie_add_lie_eq_zero hx hy hz tangent (by rw [← cayley, lie_sub, eq, sub_self]),
    lie_zero, sub_eq_zero, eq_comm] at cayley

/-! ### The dimension -/

/-- The dimension of `𝔭⁻_y` is the complex dimension of the domain. -/
theorem finrank_pMinus (hy : y ∈ D.domain) : Module.finrank ℂ (D.pMinus y) = D.dim := by
  -- Like `𝔭⁻` at the base point, it is a complement of `F⁰_y`.
  have complement {x} (hx : x ∈ D.domain) :=
    Submodule.finrank_add_eq_of_isCompl (isTransversal_hodgeCocharacter hy hx).isCompl
  rw [dim, ← two_mul_finrank_pMinus base_mem_domain, Nat.mul_div_cancel_left _ two_pos]
  exact add_right_cancel ((complement hy).trans (complement base_mem_domain).symm)

/-- Every tangent space of the domain has real dimension `2 * D.dim`. -/
theorem finrank_tangent (hy : y ∈ D.domain) : Module.finrank ℝ (D.tangent y) = 2 * D.dim :=
  finrank_pMinus hy ▸ (two_mul_finrank_pMinus hy).symm

/-- The dimension of the domain does not depend on the choice of the base point. -/
theorem dim_recenter (hy : y ∈ D.domain) : (D.recenter y hy).dim = D.dim :=
  Nat.div_eq_of_eq_mul_right two_pos (finrank_tangent hy)

/-- The dimension of `𝔭⁺_y` is the complex dimension of the domain. -/
theorem finrank_pPlus (hy : y ∈ D.domain) : Module.finrank ℂ (D.pPlus y) = D.dim := by
  -- It is the orthogonal of `F⁰_y`, which is a complement of `𝔭⁻_y`.
  have regular := LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _
    ((isUnit_iff_isUnit_det _).1 (D.isKilling.isUnit_killing ℂ)).ne_zero
  rw [pPlus, ← D.isKilling.killingPerp_filtrationZero, LieLattice.killingPerp, perp,
    LinearMap.BilinForm.finrank_orthogonal regular,
    ← Submodule.finrank_add_eq_of_isCompl (isTransversal_hodgeCocharacter hy hy).isCompl,
    Nat.add_sub_cancel, finrank_pMinus hy]

end HermitianDatum
