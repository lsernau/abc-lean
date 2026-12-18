import Lib.Group.IndexBound
import Lib.Automorphic.Series.Separation
import Lib.Hermitian.SymmetricSpace.Geodesic
import Lib.Optimal.ArithmeticQuotient.Hermitian

/-!
# Change of basis and of base point

A Hermitian datum `D` is a Lie algebra on `ℤⁿ` with a point of a Hermitian symmetric domain in the
real Lie algebra. An isomorphism from `D'` to `D` is an invertible integral matrix `Q` that is a
morphism: it respects the brackets and matches the domains; the base points need not match. So `D'`
is `D` in the basis `Q`, or, for `Q = 1`, `D` with another base point (`D.recenter y hy`). A
projective model of `D` pulls back to one of `D'` (`Model.comap`). This lets a special point serve
as base point and a reduced basis as standard basis.
-/

open Matrix

namespace HermitianDatum

variable {n : ℕ} {D D' : HermitianDatum n} {Q : GL (Fin n) ℤ}

section

variable (hQ : D'.IsMorphism D (Q.1.map (↑)))
include hQ

/-- Conjugation `γ ↦ Q γ Q⁻¹` by an isomorphism `Q` from `D'` to `D`, as an isomorphism between the
groups of integral automorphisms. -/
def conjAut : D'.aut ≃* D.aut where
  toEquiv := (MulAut.conj Q).subtypeEquiv fun γ => by
    -- Both `Q` and `Q⁻¹` respect the brackets, and the domain of `D'` is `Q⁻¹` times that of `D`.
    have hom : D'.IsHom D.toLieLattice Q.1 := hQ.isHom_int
    have inverse : D.IsHom D'.toLieLattice Q⁻¹.1 := hom.of_mul_eq_one Q.mul_inv
    have bracket : D'.IsEndomorphism γ.1 ↔ D.IsEndomorphism (Q * γ * Q⁻¹).1 :=
      ⟨fun h ↦ (hom.mul h).mul inverse,
        fun h ↦ by simpa [mul_assoc, -coe_units_inv] using (inverse.mul h).mul hom⟩
    have preserves : γ • D'.domain = D'.domain ↔ (Q * γ * Q⁻¹) • D.domain = D.domain := by
      rw [hQ.domain_eq, Set.preimage_smul, mul_smul, mul_smul, smul_eq_iff_eq_inv_smul Q]
    exact and_congr bracket preserves
  map_mul' γ γ' := Subtype.ext (map_mul (MulAut.conj Q) γ.1 γ'.1)

/-- The pull-back of a model along an isomorphism `Q` from `D'` to `D`: the coordinates are
`θ ∘ Q` and the group is `Q⁻¹ Γ Q`. -/
noncomputable def Model.comap (P : D.Model) : D'.Model :=
  let L := (DistribMulAction.toLinearEquiv ℝ (Fin n → ℝ) Q).toContinuousLinearEquiv
  { κ := P.κ
    θ := P.θ ∘ (Q • ·)
    Γ := P.Γ.comap (conjAut hQ)
    le_congruenceSubgroup γ hγ := by
      have level : Q * γ * Q⁻¹ ∈ (Units.coeHom _).congruenceSubgroup 3 := P.le_congruenceSubgroup hγ
      simpa using! Subgroup.Normal.mem_comm inferInstance level
    finiteIndex := inferInstance
    exists_mem_growthLE := P.exists_mem_growthLE.imp fun _ growth i ↦
      hQ.comp_mem_growthLE (growth i)
    proportional_iff x hx x' hx' := by
      -- We have `Q x' = (Q γ Q⁻¹) Q x` if and only if `x' = γ x`.
      rw [Function.comp_def, P.proportional_iff (Q • x) (hQ.mapsTo hx) (Q • x') (hQ.mapsTo hx'),
        (conjAut hQ).surjective.exists]
      simp [conjAut, Subgroup.smul_def, mul_smul]
    isLocalEmbedding.isHolomorphic i :=
      (P.isHolomorphic i).comp_mulVec hQ
    isLocalEmbedding.ne_zero _ hx := P.ne_zero _ (hQ.mapsTo hx)
    isLocalEmbedding.immersion {_ _ _ β s w v} (hβ : D'.IsHolomorphicMap β s) hw eq := by
      -- The derivative of `Q β` is `Q` times that of `β`.
      have stationary : fderiv ℝ (L ∘ β) w v = 0 :=
        P.isLocalEmbedding.immersion (hβ.mulVec hQ) hw eq
      simpa [L.comp_fderiv] using stationary
    exists_isSemiproperAt_off_hypersurface x := by
      rintro ⟨p, hp, above⟩
      obtain ⟨F, ne, proper⟩ := P.exists_isSemiproperAt_off_hypersurface x ⟨_, hQ.mapsTo hp, above⟩
      have image : L '' D'.domain = D.domain := hQ.domain_eq ▸ L.surjective.image_preimage _
      exact ⟨F, ne, fun v hv ↦
        (L.toHomeomorph.isInducing.isSemiproperAt_comp_iff image).2 (proper v hv)⟩ }

/-- The group of a pulled-back model has no larger index. -/
theorem Model.index_comap_le (P : D.Model) : (P.comap hQ).Γ.index ≤ P.Γ.index :=
  (P.Γ.index_comap_of_surjective (conjAut hQ).surjective).le

end

end HermitianDatum
