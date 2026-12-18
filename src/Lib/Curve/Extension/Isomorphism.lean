import Lib.Curve.Differential.Basis
import Lib.Curve.VectorField.TangentField

/-!
# Isomorphisms of function fields

This file transports places and the genus along an isomorphism. Here `M/k` and `M'/k'` are
function fields, and `e : M ≃ M'` is a field isomorphism that restricts to an isomorphism
`ε : k ≃ k'` of the constants.

Then `e` induces a bijection of places (`Place.exists_equiv`). An isomorphism over `k` matches the
regular differentials, so it preserves the genus (`genus_congr`). This is used to compare a curve
as a scheme with its function field.
-/

open WithZero

namespace Curve

variable {k k' M M' : Type*} [Field k] [Field k'] [Field M] [Field M'] [Algebra k M] [Algebra k' M']

/-- An isomorphism `e` of function fields that acts on the constants by `ε` induces a bijection `π`
of places: the valuation of `e u` at `π Q` is that of `u` at `Q`. -/
theorem Place.exists_equiv (ε : k ≃+* k') (e : M ≃+* M')
    (he : ∀ a, e (algebraMap k M a) = algebraMap k' M' (ε a)) :
    ∃ π : Place k M ≃ Place k' M', ∀ Q u, (π Q).1 (e u) = Q.1 u := by
  let π : Valuation M ℤᵐ⁰ ≃ Valuation M' ℤᵐ⁰ :=
    { toFun := .comap e.symm.toRingHom
      invFun := .comap e.toRingHom
      left_inv v := by ext; simp
      right_inv v := by ext; simp }
  have same (v u) : π v (e u) = v u := congrArg v (e.symm_apply_apply u)
  exact ⟨π.subtypeEquiv fun v ↦ by
    simp [Function.Surjective, e.surjective.exists, ε.surjective.forall, ← he, same],
    (same ·.1)⟩

open KaehlerDifferential in
/-- Function fields that are isomorphic over `k` have the same genus. -/
theorem genus_congr [IsFunctionField k M] [Algebra k M'] (e : M ≃ₐ[k] M') :
    genus k M' = genus k M := by
  -- The isomorphism is a localisation at `1`, so the induced map `d` of differentials is injective.
  algebraize [e.toAlgHom.toRingHom]
  have := IsLocalization.away_of_isUnit_of_bijective M' isUnit_one e.bijective
  let d := (map k k M M').restrictScalars k
  have injective : Function.Injective d := (injective_iff_map_eq_zero d).2 fun ω zero ↦ by
    simpa [Submonoid.smul_def] using
      (IsLocalizedModule.eq_zero_iff (.powers (1 : M)) (map k k M M')).1 zero
  have d_apply (c u) : d (c • D k M u) = e c • D k M' (e u) := by
    simp [d, ← algebraMap_smul M' c, RingHom.algebraMap_toAlgebra]
  -- It matches the forms that are regular at corresponding places, so the regular forms.
  obtain ⟨π, same : ∀ P f, (π P).1 (e f) = P.1 f⟩ :=
    Place.exists_equiv (.refl k) e.toRingEquiv e.commutes
  have at_place (P : Place k M) : (formsOn k ↑P.ring).map d = formsOn k ↑(π P).ring := by
    refine (Submodule.map_span ..).trans (congrArg _ (Set.ext fun ω ↦ ?_))
    simp [e.surjective.exists, Place.mem_ring_iff, same, ← d_apply, eq_comm, and_assoc]
  have forms : (regularForms k M).map d = regularForms k M' := by
    simp only [regularForms, Submodule.map_iInf d injective, at_place, ← π.iInf_comp]
  rw [genus, ← forms, ← (Submodule.equivMapOfInjective d injective _).finrank_eq, genus]

end Curve
