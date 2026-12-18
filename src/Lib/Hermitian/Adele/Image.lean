import Lib.Hermitian.Adele.Level
import Lib.NumberField.Adelic.Matrix
import Lib.LinearAlgebra.Denominator.Local
import Lib.LinearAlgebra.Denominator.Projector

/-!
# Adelic images of rational subspaces

Let `𝔸_f` be the ring of finite adeles and `g` an invertible matrix over it. A rational subspace
`U'` of `ℚ^ι` is the *adelic image* of `U` under `g` if `g (U ⊗ 𝔸_f) = U' ⊗ 𝔸_f` (`IsAdelicImage`).
It is unique, has the dimension of `U`, and respects sums, intersections and inclusions.

If moreover `g` is a similitude of a bilinear form, then it conjugates the orthogonal projections
onto `U` and `U'` (`IsAdelicImage.semiconjBy_orthogonalProj`), which so have the same denominator if
both `g` and `g⁻¹` are integral (`SemiconjBy.den_eq`). This is applied to the action of field
automorphisms on level structures, in `Lib.Hermitian.Adele.Marking` and
`Lib.MixedDomain.Model.FibreMarking`.
-/

open Matrix ProfiniteInt FiniteAdele Module Pointwise

namespace Submodule

variable {ι κ : Type} [Fintype ι] {U U' U'' V V' : Submodule ℚ (ι → ℚ)}

/-- The span `U ⊗ 𝔸_f` of a rational subspace over the finite adeles. -/
noncomputable abbrev adelicSpan (U : Submodule ℚ (κ → ℚ)) :
    Submodule FiniteAdele (κ → FiniteAdele) :=
  U.piBaseChange FiniteAdele

variable [DecidableEq ι] {g g' : GL ι FiniteAdele}

/-- If invertible matrices over a commutative ring map two submodules into each other, they map them
onto each other. -/
theorem smul_eq_of_smul_le {R : Type} [CommRing R] {g g' : GL ι R} {M N : Submodule R (ι → R)}
    (forth : g • M ≤ N) (back : g' • N ≤ M) : g • M = N := by
  -- The product `g g'` keeps `N`. So does its inverse, which is a polynomial in it.
  have keeps (x) (hx : x ∈ N) : (g * g') • x ∈ N :=
    forth ⟨_, back ⟨x, hx, rfl⟩, (mul_smul ..).symm⟩
  have keeps_inv : ∀ x ∈ N, (g * g')⁻¹ • x ∈ N :=
    mulVec_mem_of_mem_adjoin_singleton (g * g').inv_mem_adjoin keeps
  exact forth.antisymm fun x hx ↦
    ⟨_, back ⟨_, keeps_inv x hx, rfl⟩, (mul_smul g g' _).symm.trans (smul_inv_smul ..)⟩

/-- The rational subspace `U'` is the image of `U` under the invertible adelic matrix `g`, after
extension of scalars: `g (U ⊗ 𝔸_f) = U' ⊗ 𝔸_f`. For rational `g` this says that `U' = g U`. -/
def IsAdelicImage (g : GL ι FiniteAdele) (U U' : Submodule ℚ (ι → ℚ)) : Prop :=
  g • U.adelicSpan = U'.adelicSpan

theorem isAdelicImage_iff :
    U.IsAdelicImage g U' ↔ ∀ x, g.1 *ᵥ x ∈ U'.adelicSpan ↔ x ∈ U.adelicSpan := by
  rw [IsAdelicImage, Submodule.ext_iff, (MulAction.surjective g).forall]
  exact forall_congr' fun _ ↦ iff_comm.trans (iff_congr .rfl (Set.smul_mem_smul_set_iff (a := g)))

theorem IsAdelicImage.mulVec_mem (h : U.IsAdelicImage g U') {a} (ha : a ∈ U) :
    g.1 *ᵥ ofRat ∘ a ∈ U'.adelicSpan :=
  h.le ⟨_, algebraMap_comp_mem_piBaseChange_iff.2 ha, rfl⟩

/-- If `g φ = φ' g` for rational matrices `φ`, `φ'`, then the kernel of `φ'` is the adelic image of
that of `φ`. -/
theorem isAdelicImage_ker {φ φ' : Matrix ι ι ℚ}
    (comm : SemiconjBy g.1 (φ.map ofRat) (φ'.map ofRat)) :
    φ.mulVecLin.ker.IsAdelicImage g φ'.mulVecLin.ker := by
  -- We have `φ' g x = g φ x`, and this vanishes if and only if `φ x` does.
  refine isAdelicImage_iff.2 fun x ↦ ?_
  simp only [piBaseChange_ker, LinearMap.mem_ker, mulVecLin_apply]
  calc φ'.map ofRat *ᵥ g.1 *ᵥ x = 0
    _ ↔ g.1 *ᵥ φ.map ofRat *ᵥ x = 0 := by rw [mulVec_mulVec, mulVec_mulVec, comm]
    _ ↔ φ.map ofRat *ᵥ x = 0 := smul_eq_zero_iff_eq g

/-- Let `U'` be the adelic image of `U` under a matrix `g` that is invertible over `ℤ̂`. The image
under `g` of an integral vector of `U` is congruent modulo `N` to an integral vector of `U'`. -/
theorem IsAdelicImage.exists_mulVecModEq {g : GL ι ProfiniteInt}
    (h : U.IsAdelicImage (g.map ofProfinite) U') {z : ι → ℤ} (hz : (↑) ∘ z ∈ U) (N : ℕ) [NeZero N] :
    ∃ z' : ι → ℤ, (↑) ∘ z' ∈ U' ∧ MulVecModEq N g.1 z z' := by
  -- An integral projection `q` onto `U'` fixes `g z`, which lies in `U' ⊗ 𝔸_f`.
  obtain ⟨q, mem : ∀ v, q.map Int.cast *ᵥ v ∈ U', fixes : ∀ v ∈ U', q.map Int.cast *ᵥ v = v⟩ :=
    U'.exists_projection_of_isDedekindDomain ℤ
  have fixed : q.map (↑) *ᵥ g.1 *ᵥ (↑) ∘ z = g.1 *ᵥ (↑) ∘ z := by
    apply ofProfinite_injective.comp_left
    simp only [RingHom.comp_mulVec]
    simpa [Function.comp_def] using map_mulVec_eq_of_mem_piBaseChange
      (fun v hv ↦ (fixes v hv).trans (one_mulVec v).symm) (h.mulVec_mem hz)
  -- So it fixes an integral vector `w ≡ g z` modulo `N`. Take `q w`.
  obtain ⟨w, hw : g.1.map (reduce N) *ᵥ _ = Int.cast ∘ w⟩ :=
    ProfiniteInt.exists_mulVecModEq N g.1 z
  have reduced : q.map (↑) *ᵥ ((↑) ∘ w : ι → ZMod N) = (↑) ∘ w := by
    simpa [RingHom.comp_mulVec, Function.comp_def (reduce N) Int.cast, ← Function.comp_assoc, ← hw]
      using congr(reduce N ∘ $fixed)
  refine ⟨q *ᵥ w, by simpa only [intCast_comp_mulVec] using mem _, ?_⟩
  rw [MulVecModEq, hw, intCast_comp_mulVec, reduced]

namespace IsAdelicImage

variable (h : U.IsAdelicImage g U')
include h

theorem symm : U'.IsAdelicImage g⁻¹ U := inv_smul_eq_iff.2 (Eq.symm h)

theorem trans (h' : U'.IsAdelicImage g' U'') : U.IsAdelicImage (g' * g) U'' := by
  rwa [IsAdelicImage, mul_smul, h]

theorem inf (h' : V.IsAdelicImage g V') : (U ⊓ V).IsAdelicImage g (U' ⊓ V') := by
  simp_all [isAdelicImage_iff, piBaseChange_inf]

theorem sup (h' : V.IsAdelicImage g V') : (U ⊔ V).IsAdelicImage g (U' ⊔ V') := by
  simp_all [IsAdelicImage, piBaseChange_sup, Units.smul_def, smul_sup']

/-- Adelic images keep inclusions. -/
theorem mono (h' : V.IsAdelicImage g V') (le : U ≤ V) : U' ≤ V' :=
  piBaseChange_le_piBaseChange_iff.1 <|
    (h.ge.trans (map_mono (piBaseChange_mono le))).trans_eq h'

/-- Let `U'` be the adelic image of `U` under `g`. The image of `g` under a homomorphism from `𝔸_f`
to a `ℚ`-algebra `K`, such as `ℚ_l`, maps `U ⊗ K` onto `U' ⊗ K`. -/
theorem smul_piBaseChange {K : Type} [CommRing K] [Algebra ℚ K] (f : FiniteAdele →+* K) :
    g.map f • U.piBaseChange K = U'.piBaseChange K := by
  -- For an inclusion it suffices to treat rational vectors `a`. Apply `f` to `g a ∈ U' ⊗ 𝔸_f`.
  have cast (a : ι → ℚ) : algebraMap ℚ K ∘ a = f ∘ ofRat ∘ a := funext (by simp)
  have le {g : GL ι FiniteAdele} {U U'} (h : IsAdelicImage g U U') :
      g.map f • U.piBaseChange K ≤ U'.piBaseChange K := by
    refine map_le_iff_le_comap.2 (piBaseChange_le.2 fun a ha ↦ ?_)
    change g.1.map f *ᵥ algebraMap ℚ K ∘ a ∈ U'.piBaseChange K
    rw [cast, ← RingHom.comp_mulVec]
    simpa only [piBaseChange, cast, Set.image_image] using comp_mem_span_image f (h.mulVec_mem ha)
  exact smul_eq_of_smul_le (le h) (le h.symm)

/-- An adelic image has the same dimension: compare them over `ℚ₂`. -/
theorem finrank_eq : finrank ℚ U' = finrank ℚ U := by
  rw [← U.finrank_piBaseChange (L := ℚ_[2]), ← U'.finrank_piBaseChange (L := ℚ_[2]),
    ← h.smul_piBaseChange (component 2)]
  exact (DistribMulAction.toLinearEquiv _ _ (localPart 2 g)).finrank_map_eq _

/-- Let `U'` be the adelic image of `U` under `g`, where `gᵀ G g = c G` for a rational bilinear form
`G` and a unit `c`. Then `g π = π' g` for the orthogonal projections `π` and `π'` onto `U` and
`U'`. -/
theorem semiconjBy_orthogonalProj {G : Matrix ι ι ℚ} {c : FiniteAdele} (unit : IsUnit c)
    (similitude : g.1ᵀ * G.map ofRat * g.1 = c • G.map ofRat) :
    SemiconjBy g.1 ((G.orthogonalProj U).map ofRat) ((G.orthogonalProj U').map ofRat) := by
  -- At each prime `g` is a similitude that maps `U` onto `U'`.
  refine ext_component fun l _ ↦ ?_
  let G' := G.map (algebraMap ℚ ℚ_[l])
  have scales : (localPart l g).1ᵀ * G' * localPart l g = component l c • G' := by
    simpa only [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul (component l))] using!
      congr($(similitude).map (component l))
  simpa only [Matrix.map_mul, ← G.map_orthogonalProj, G'] using!
    (Matrix.semiconjBy_orthogonalProj (unit.map _).ne_zero scales (h.smul_piBaseChange _)).eq

end IsAdelicImage

end Submodule

/-- Rational matrices that are conjugate under an element `g` of `GL ι ℤ̂`, so that `g` and `g⁻¹`
are integral, have the same denominator. The level `N` plays no role; the level `1` is `GL ι ℤ̂`. -/
theorem SemiconjBy.den_eq {ι : Type} [Fintype ι] [DecidableEq ι] {g : GL ι FiniteAdele}
    {π π' : Matrix ι ι ℚ} (conj : SemiconjBy g.1 (π.map ofRat) (π'.map ofRat))
    {N} (integral : g ∈ FiniteAdele.congruenceSubgroup ι N) : π'.den = π.den := by
  obtain ⟨v, rfl⟩ := exists_map_ofProfinite_eq integral
  exact den_eq_of_semiconjBy
    (fun _ _ eq ↦ (exists_intCast_of_ofRat_eq_ofProfinite eq).imp fun _ ↦ And.left) conj
