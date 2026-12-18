import Lib.MixedDomain.Basic
import Lib.Field.Transcendence.Derivation

/-!
# Rational subalgebras of the Lie algebra of a mixed datum

This file compares rational subalgebras with their complex spans, so that conditions on Hodge
cocharacters can be tested over `ℚ`. Here `M` is a mixed Shimura datum with Lie algebra
`P = ℚ w ⊕ 𝔢 ⊕ V ⊕ W`, `U` is a subalgebra of `P` with complex span `U_ℂ`, and `μ p ∈ P_ℂ` is the
Hodge cocharacter of a point `p`. The rational components of `a ∈ P_ℂ` are the vectors of `P`
obtained by applying a `ℚ`-linear map `ℂ → ℚ` to each coordinate of `a`.

The entries of the matrix of `ad a` (`adMatrix`) are integer linear forms in `a`, so the bracket
with a rational vector commutes with taking rational components. An element lies in `U_ℂ` if and
only if all its rational components lie in `U`. Hence complex spans commute with normalisers
(`mem_complexSpan_normalizer_iff`), and the Mumford–Tate algebra of `p` lies in `U` if and only if
`μ p ∈ U_ℂ` (`mumfordTateAlgebra_le_iff`). The last part shows that `μ` is real analytic, with a
real analytic left inverse. The file is used throughout the theory of special and weakly special
subdomains.
-/

open Matrix Complex

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {R S : Type} [CommRing R] [CommRing S]

/-! ### Components -/

namespace LieAlg

variable (a b : M.LieAlg R)

/-- Change of coefficients along a ring homomorphism preserves the bracket. -/
theorem map_lie (f : R →+* S) : f ∘ ⁅a, b⁆ = ⁅f ∘ a, f ∘ b⁆ := by
  ext i
  · simp
  · simp [RingHom.map_mulVec, LieLattice.map_ad, ← ad_mulVec]
  · simp [RingHom.map_mulVec, map_rep]
  · simp [← comp_pairing, map_ofNat]

variable (M) in
/-- A quantifier over `P_R` ranges over the four components. -/
theorem exists_iff {p : M.LieAlg R → Prop} : (∃ a, p a) ↔ ∃ t x v s, p (mk t x v s) :=
  ⟨fun ⟨a, ha⟩ => ⟨a.t, a.x, a.v, a.s, by rwa [eta]⟩, fun ⟨_, _, _, _, ha⟩ => ⟨_, ha⟩⟩

end LieAlg

/-! ### The matrix of the bracket -/

section Matrix

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable (M) in
/-- The matrix of the bracket with a vector of `P_R`, in the standard basis. -/
def adMatrix (R : Type) [CommRing R] : M.LieAlg R →ₗ⁅R⁆ Matrix M.Index M.Index R :=
  lieEquivMatrix'.toLieHom.comp (LieAlgebra.ad R _)

@[simp] theorem adMatrix_mulVec (a b : M.LieAlg R) :
    M.adMatrix R a *ᵥ b = ⁅a, b⁆ := LinearMap.toMatrix'_mulVec ..

/-- A matrix `g` that preserves brackets intertwines the bracket with `a` and the bracket with the
image of `a`. -/
theorem mul_adMatrix {g : Matrix M.Index M.Index R}
    (map_lie : ∀ a b : M.LieAlg R, g *ᵥ ⁅a, b⁆ = ⁅g *ᵥ a, g *ᵥ b⁆) (a : M.LieAlg R) :
    g * M.adMatrix R a = M.adMatrix R (g *ᵥ a) * g :=
  ext_iff_mulVec.2 fun b => by simpa [← mulVec_mulVec] using map_lie a b

variable (M) in
/-- The matrix of the exponential of `(l, m)` is `1 + A + A² / 2`, for the matrix `A` of
`ad (l, m)`. -/
theorem toMatrix'_expAd {K : Type} [Field K] [CharZero K] (l m) :
    let A := M.adMatrix K (.mk 0 0 l m)
    (M.expAd l m).toLinearMap.toMatrix' = 1 + (A + (1 / 2 : K) • (A * A)) :=
  ext_iff_mulVec.2 fun b => by
    simpa [add_mulVec, smul_mulVec, ← mulVec_mulVec, add_assoc, -expAd_apply]
      using M.expAd_eq_add_lie_add_half_lie_lie l m b rfl

variable (a : M.LieAlg R)

/-- The matrix of `ad a` is the linear combination of the integer matrices of the brackets with the
basis vectors whose coefficients are the coordinates of `a`. -/
theorem adMatrix_eq_sum : M.adMatrix R a = ∑ k, a k • (M.adMatrix ℤ (Pi.single k 1)).map (↑) := by
  have basis (k) : Int.castRingHom R ∘ (Pi.single k 1 : M.LieAlg ℤ) = Pi.single k 1 :=
    funext fun i => by simp [Pi.single_apply]
  -- The structure constants over `R` are the images of those over `ℤ`.
  have constants (k) : (M.adMatrix ℤ (Pi.single k 1)).map (↑) = M.adMatrix R (Pi.single k 1) := by
    ext i j
    have lie := LieAlg.map_lie (M := M) (Pi.single k 1) (Pi.single j 1) (Int.castRingHom R)
    rw [basis, basis] at lie
    exact congrFun lie i
  -- Expand `a` in the standard basis, and use that `adMatrix` is linear.
  conv_lhs => rw [pi_eq_sum_univ' a]
  simp only [constants, map_sum, map_smul]

/-- An additive map `φ`, applied to each entry of the matrix of `ad a`, gives the matrix of
`ad (φ a)`, where `φ` is applied to each coordinate of `a`. -/
theorem map_adMatrix {F : Type} [FunLike F R S] [AddMonoidHomClass F R S] (φ : F) :
    (M.adMatrix R a).map φ = M.adMatrix S (φ ∘ a) := by
  have integral (z : R) (k : ℤ) : φ (z * k) = φ z * k := by simp [← zsmul_eq_mul', -zsmul_eq_mul]
  rw [adMatrix_eq_sum, adMatrix_eq_sum (φ ∘ a)]
  ext
  simp [Matrix.sum_apply, integral]

end Matrix

/-! ### Complex spans -/

section Span

variable {U V : LieSubalgebra ℚ (M.LieAlg ℚ)} {a : M.LieAlg ℂ}

/-- The complex span of the normaliser is the normaliser of the complex span. -/
theorem mem_complexSpan_normalizer_iff :
    a ∈ U.normalizer.complexSpan ↔ ∀ b ∈ U.complexSpan, ⁅a, b⁆ ∈ U.complexSpan :=
  -- The normaliser is the intersection of the preimages of `U` under the rational maps `ad u`.
  have eq : U.normalizer.toSubmodule = ⨅ u ∈ U, U.toSubmodule.comap (M.adMatrix ℚ u).mulVecLin := by
    simp [Submodule.ext_iff, LieSubalgebra.mem_normalizer_iff']
  -- Complex spans commute with intersections and preimages, and rational vectors span `U_ℂ`.
  calc a ∈ U.normalizer.complexSpan
      ↔ ∀ u ∈ U, ⁅algebraMap ℚ ℂ ∘ u, a⁆ ∈ U.complexSpan := by
        simp only [eq, Submodule.piBaseChange_iInf, Submodule.mem_iInf,
          Submodule.mem_piBaseChange_comap_iff, map_adMatrix, adMatrix_mulVec]
    _ ↔ U.complexSpan ≤ U.complexSpan.comap (LieAlgebra.ad ℂ _ a) := by
        simp [Submodule.piBaseChange_le, ← lie_skew a, -lie_skew]

/-- The complex span of a rational subalgebra is closed under the bracket. -/
theorem isSubalgebra_complexSpan : Submodule.IsSubalgebra (𝔤 := M.LieAlg ℂ) U.complexSpan :=
  fun _ ha => mem_complexSpan_normalizer_iff.1 (Submodule.piBaseChange_mono U.le_normalizer ha)

@[simp ↓] theorem complexSpan_bot : (⊥ : LieSubalgebra ℚ (M.LieAlg ℚ)).complexSpan = ⊥ :=
  Submodule.piBaseChange_bot

theorem complexSpan_inf : (U ⊓ V).complexSpan = U.complexSpan ⊓ V.complexSpan :=
  Submodule.piBaseChange_inf

/-- The Mumford–Tate algebra of `p` lies in `U` if and only if `μ p` lies in `U_ℂ`. -/
theorem mumfordTateAlgebra_le_iff {p : M.Point} : mumfordTateAlgebra p ≤ U ↔ p.μ ∈ U.complexSpan :=
  have self : p.μ ∈ (mumfordTateAlgebra p).complexSpan := by
    simp [mumfordTateAlgebra, Submodule.mem_piBaseChange_sInf]
  ⟨fun le => Submodule.piBaseChange_mono le self, (sInf_le ·)⟩

instance : Countable (LieSubalgebra ℚ (M.LieAlg ℚ)) := LieSubalgebra.toSubmodule_injective.countable

end Span

/-! ### Points -/

namespace Point

variable {p : M.Point}

instance : FiniteDimensional ℝ M.Point :=
  inferInstanceAs (FiniteDimensional ℝ ((Fin n → ℝ) × (α ⊕ α → ℝ) × (β → ℂ)))

@[simp] theorem t_μ : p.μ.t = -1 / 2 := rfl

theorem x_μ : p.μ.x = HermitianDatum.hodgeCocharacter p.y := rfl

/-- The point with a given Hodge cocharacter `a`, if there is one (`ofCocharacter_μ`): solve the
formula for `μ` for `y`, `v` and `s`. -/
@[irreducible]
def ofCocharacter (a : M.LieAlg ℂ) : M.Point :=
  mk (-im ∘ a.x) ((2 : ℝ) • re ∘ a.v) (a.s - I • ofReal ∘ M.pairing ℝ (re ∘ a.v) (im ∘ a.v))

@[simp] theorem ofCocharacter_μ (p : M.Point) : ofCocharacter p.μ = p := by
  have real : re ∘ p.μ.v = (2⁻¹ : ℝ) • p.v := by simp [μ, funext_iff]
  have imaginary : im ∘ p.μ.v = M.rep ℝ p.y *ᵥ p.v := by simp [μ, funext_iff]
  rw [ofCocharacter, real, imaginary]
  ext <;> simp [μ, div_eq_mul_inv, mul_assoc]

/-- A point is determined by its Hodge cocharacter. -/
theorem μ_injective : Function.Injective (μ (M := M)) :=
  Function.LeftInverse.injective ofCocharacter_μ

/-- A point is a real polynomial, hence analytic, function of its Hodge cocharacter. -/
theorem analyticAt_ofCocharacter (a : M.LieAlg ℂ) : AnalyticAt ℝ ofCocharacter a := by
  have polynomial : ContDiff ℝ ⊤ fun a : M.LieAlg ℂ =>
      (((ofCocharacter a).y ·), ((ofCocharacter a).v ·), ((ofCocharacter a).s ·)) := by
    simp only [ofCocharacter, y_mk, v_mk, s_mk, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
      Function.comp_apply, pairing_apply, mulVec, dotProduct, LieAlg.x, LieAlg.v, LieAlg.s,
      LinearMap.funLeft_apply, ← reCLM_apply, ← imCLM_apply, ← ofRealCLM_apply]
    fun_prop
  exact polynomial.contDiffAt.analyticAt

/-- The Hodge cocharacter is a real analytic function of the point. -/
theorem analyticAt_μ (p : M.Point) : AnalyticAt ℝ μ p := by
  -- The components of `μ` are polynomials in those of `p`.
  have smooth_ofReal : ContDiff ℝ ⊤ ofReal := ofRealCLM.contDiff
  refine ContDiffAt.analyticAt (ContDiff.contDiffAt (contDiff_pi.2 ?_))
  rintro (_ | i | j | k) <;> simp [μ, LieAlg.mk, pairing_apply, rep_apply, mulVec, dotProduct,
    Matrix.sum_apply] <;> fun_prop

@[fun_prop] theorem continuous_μ : Continuous (μ (M := M)) :=
  continuous_iff_continuousAt.2 fun p => p.analyticAt_μ.continuousAt

end Point

@[simp] theorem mem_domain_iff {p : M.Point} : p ∈ M.domain ↔ p.y ∈ M.pure.domain := Iff.rfl

end PolarizedMixedDatum
