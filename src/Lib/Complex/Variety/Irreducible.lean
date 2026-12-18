import Lib.Complex.Variety.EtaleModelExistence
import Lib.Complex.Multivalued.Galois
import Lib.Curve.Defs
import Lib.Field.LinearDisjointness.BaseChange

/-!
# Irreducible varieties are connected

This file proves that the complex points of an irreducible affine variety over `ℂ` are connected in
the Euclidean topology, and stay so when part of a hypersurface is removed
(`isConnected_of_ne_zero_subset`).

Off a hypersurface the variety is finite and étale over the complement of a hypersurface in `ℂⁿ`,
so connected (`connectedSpace` in `Lib.Complex.Multivalued.Galois`). For a variety with the ring `A`
over a subfield `k` the result applies if `ℂ ⊗[k] A` is a domain, which holds if `k` is
algebraically closed in the function field (`isDomain_tensorProduct`). The file is used in
`Lib.Complex.Multivalued.Model` and, for curves, in `Lib.Complex.Uniformization.Curve`.

Reference: Mumford, Algebraic Geometry I: Complex Projective Varieties, 1976, §4B; Grothendieck et
al., Revêtements étales et groupe fondamental (SGA 1), 1971.
-/

open MvPolynomial

namespace ComplexPoint

open scoped TensorProduct

/-- If `k` is algebraically closed in a field `K` that contains `A`, then `ℂ ⊗[k] A` is a domain. -/
theorem isDomain_tensorProduct (k A K : Type*) [Field k] [Algebra k ℂ] [CommRing A] [Field K]
    [Algebra k A] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [FaithfulSMul A K]
    [IsIntegrallyClosedIn k K] : IsDomain (ℂ ⊗[k] A) :=
  let j := IsScalarTower.toAlgHom k A K
  Function.Injective.isDomain (Algebra.TensorProduct.map (.id k ℂ) j)
    (Module.Flat.lTensor_preserves_injective_linearMap j.toLinearMap
      (FaithfulSMul.algebraMap_injective A K))

/-- An irreducible variety over an algebraically closed field stays irreducible over `ℂ`. -/
instance {k A : Type*} [Field k] [IsAlgClosed k] [Algebra k ℂ] [CommRing A] [IsDomain A]
    [Algebra k A] : IsDomain (ℂ ⊗[k] A) := isDomain_tensorProduct k A (FractionRing A)

variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]

/-- **Connectedness.** Let `g` be a non-zero element of a finitely generated domain over `ℂ`. Each
set of complex points that contains those with `g ≠ 0` is connected. -/
theorem isConnected_of_ne_zero_subset {g : A} (hg : g ≠ 0) {Y : Set (ComplexPoint ℂ A)}
    (subset : {x | x g ≠ 0} ⊆ Y) : IsConnected Y := by
  -- For a multiple `c` of `g` the set `c ≠ 0` is finite étale off a hypersurface, so connected. It
  -- is dense.
  obtain ⟨T, basis⟩ := exists_isTranscendenceBasis ℂ A
  lift T to Finset A using Cardinal.lt_aleph0_iff_set_finite.1
    (basis.cardinalMk_eq_trdeg.trans_lt trdeg_lt_aleph0_of_finiteType)
  obtain ⟨Δ, ne, dvd, finiteEtale⟩ := basis.exists_finiteEtaleAway hg
  let c := aeval (fun i : T ↦ (i : A)) Δ
  let B := Localization.Away c
  have : IsDomain B := Localization.Away.isDomain ne
  have := connectedSpace (finiteEtale B)
  have connected : IsConnected {x : ComplexPoint ℂ A | x c ≠ 0} :=
    range_domRestrict_away (k := ℂ) (B := B) c ▸ isConnected_range (continuous_comp _)
  exact connected.subset_closure
    (fun x off ↦ subset (ne_zero_of_dvd_ne_zero off (map_dvd x dvd))) fun x _ ↦ dense_ne_zero ne x

end ComplexPoint
