import Lib.CommAlg.Etale.Finite
import Lib.CommAlg.IntegralExtension.Conjugate
import Lib.Complex.Holomorphic.ZeroSet
import Lib.Polynomial.Norm.RootBound
import Lib.CommAlg.Affine.Nullstellensatz
import Lib.Field.PointSpecialization
import Lib.Complex.Variety.Point
import Lib.Field.Automorphism.Complex
import Lib.Field.Transcendence.Basis

/-!
# Finite maps in the Euclidean topology

This file proves that a non-empty Zariski open subset of an irreducible affine variety is dense in
the Euclidean topology. Here `A` is a finitely generated algebra over a subfield `k` of `ℂ`, `B` is
integral over `A`, and `domRestrict A` restricts complex points of `B` to `A`.

This map is proper (`isProperMap_domRestrict`), by Cauchy's bound for the roots of a monic
polynomial, and surjective if `B` contains `A` (`surjective_domRestrict`). If `B` is a domain that
contains the normal domain `A`, then preimages of dense sets are dense
(`dense_preimage_domRestrict`): enlarge `B` until `A` is the ring of invariants of a Galois group;
each fibre contains a limit point, and the group permutes the fibre transitively. Noether
normalisation then gives the density of the set `g ≠ 0` (`dense_ne_zero`). By Baire's theorem most
points lie off countably many hypersurfaces (`dense_forall_eq_zero`). These facts are
used for connectedness, zero loci and generic points (`Lib.Complex.Variety.Irreducible`,
`Lib.Complex.Variety.ZeroLocus`, `Lib.Complex.Variety.Generic`).

Reference: Mumford, Algebraic Geometry I: Complex Projective Varieties, 1976, §2C, §3A; Mumford, The
Red Book of Varieties and Schemes, 2nd ed. 1999, I §10, II §7.
-/

open AlgHom Filter

namespace ComplexPoint

variable {k A B : Type*} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

/-! ### Integral extensions -/

section Integral

variable [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.IsIntegral A B]

omit [Algebra.FiniteType k A] in
/-- **Lying over.** Each complex point extends to an integral extension. -/
theorem surjective_domRestrict [FaithfulSMul A B] :
    (domRestrict A : ComplexPoint k B → _).Surjective := by
  intro x
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_ringHom_extend_of_isIntegral (B := B)
    x.toRingHom (by simp)
  have restricts (a : A) : y (algebraMap A B a) = x a := RingHom.congr_fun hy a
  exact ⟨⟨y, by simp [IsScalarTower.algebraMap_apply k A B, restricts]⟩, AlgHom.ext restricts⟩

/-- An integral algebra induces a proper map of complex points. -/
theorem isProperMap_domRestrict : IsProperMap (domRestrict A : ComplexPoint k B → _) := by
  -- Cauchy's bound is a continuous function on the base.
  refine isProperMap_of_norm_le (continuous_comp _) fun b ↦ ?_
  obtain ⟨n, a, le⟩ := (Algebra.IsIntegral.isIntegral (R := A) b).exists_norm_le ℂ
  exact ⟨fun x ↦ ∑ i ∈ .range n, ‖x (a i)‖, by fun_prop, (le ·)⟩

/-- Let the domain `B` be an integral extension of the normal domain `A`. The complex points of `B`
above a dense set of points of `A` are dense. -/
theorem dense_preimage_domRestrict [IsDomain A] [IsIntegrallyClosed A] [IsDomain B]
    [FaithfulSMul A B] {S : Set (ComplexPoint k A)} (dense : Dense S) :
    Dense (domRestrict A ⁻¹' S : Set (ComplexPoint k B)) := by
  -- Embed `B` in the integral closure `C` of `A` in an algebraic closure. Each point of `B` extends
  -- to `C`, so it is enough that the points of `C` above `S` are dense.
  let K := FractionRing A
  let Ω := AlgebraicClosure K
  let C := integralClosure A Ω
  have : FaithfulSMul A Ω := .trans A K Ω
  let j : B →ₐ[A] C :=
    IsAlgClosed.lift.codRestrict C fun b ↦ .map _ (Algebra.IsIntegral.isIntegral b)
  algebraize [j.toRingHom]
  have : IsScalarTower k B C := .of_algHom (j.restrictScalars k)
  have : FaithfulSMul B C := (faithfulSMul_iff_algebraMap_injective ..).2
    (Algebra.IsAlgebraic.injective_tower_top B (FaithfulSMul.algebraMap_injective A C))
  have : Algebra.IsIntegral B C := .tower_top A
  let π : ComplexPoint k C → _ := domRestrict A
  have tower (z) : domRestrict A (domRestrict B z) = π z :=
    AlgHom.ext fun a ↦ congrArg z (j.commutes a)
  suffices Dense (π ⁻¹' S) from surjective_domRestrict.denseRange.dense_of_mapsTo
    (continuous_comp _) this (by simp [Set.MapsTo, tower])
  -- The map `π` is closed and onto, so the fibre of a point `y` has a limit `y'` of points above
  -- `S`.
  intro y
  obtain ⟨y', limit, same : π y' = π y⟩ : π y ∈ π '' closure (π ⁻¹' S) := by
    refine isProperMap_domRestrict.isClosedMap.closure_image_subset _ ?_
    rw [surjective_domRestrict.image_preimage]
    exact dense _
  -- The Galois invariants of `C` lie in `A`, so the two points are conjugate.
  have : CharZero A := Algebra.charZero_of_charZero k A
  have agree (c) (fixed : ∀ g : Gal(Ω/K), g • c = c) : y c = y' c := by
    obtain ⟨a, rfl⟩ := (Algebra.IsInvariant.integralClosure K).isInvariant c fixed
    exact (AlgHom.congr_fun same a).symm
  obtain ⟨g, conjugate : ∀ c, y c = y' (g • c)⟩ := RingHom.exists_eq_comp_smul_of_eqOn_invariants
    (f := y'.toRingHom) (f' := y.toRingHom)
    (integralClosure.isLocallyConstant_smul (AlgEquiv.isLocallyConstant_smul K)) agree
  -- The conjugation `ρ` is continuous and preserves the fibres, so `y = ρ y'` is such a limit too.
  let ρ (z : ComplexPoint k C) := z.comp ((MulSemiringAction.toAlgHom A C g).restrictScalars k)
  have fibre (z) : π (ρ z) = π z := AlgHom.ext fun a ↦ congrArg z (smul_algebraMap g a)
  rw [show y = ρ y' from AlgHom.ext conjugate]
  exact map_mem_closure (f := ρ) (continuous_comp _) limit (by simp [Set.MapsTo, fibre])

end Integral

/-! ### Density -/

variable [IsDomain A]

/-- **Density.** For a non-zero element `g` of a domain of finite type over `k`, the complex points
with `g ≠ 0` are dense in the Euclidean topology. -/
theorem dense_ne_zero {g : A} (hg : g ≠ 0) : Dense {x : ComplexPoint k A | x g ≠ 0} := by
  -- Let `A` be an integral extension of a polynomial ring, by Noether normalisation. Then `g`
  -- divides a non-zero polynomial `N`.
  obtain ⟨s, f, injective, integral⟩ := exists_integral_inj_algHom_of_fg k A
  algebraize [f.toRingHom]
  have := (faithfulSMul_iff_algebraMap_injective _ A).2 injective
  obtain ⟨N, hN, dvd⟩ : ∃ N ≠ 0, g ∣ f N :=
    (IsIntegral.isAlgebraic (integral g)).exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hg)
  -- The points of the polynomial ring form affine space, where the non-zeros of `N` are dense.
  have dense : Dense {x : ComplexPoint k (MvPolynomial (Fin s) k) | x N ≠ 0} := by
    have ne := (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap k ℂ).injective)).2 hN
    refine (isHomeomorph_aeval k _).homeomorph.isOpenQuotientMap.dense_preimage_iff.1 ?_
    simpa using! MvPolynomial.dense_eval_ne_zero ne
  exact (dense_preimage_domRestrict dense).mono fun x ne ↦
    ne_zero_of_dvd_ne_zero ne (map_dvd x dvd)

/-- Given countably many elements of a domain of finite type over `k`, the complex points at which
none but zero vanishes are dense, by Baire's theorem. -/
theorem dense_forall_eq_zero {S : Set A} (countable : S.Countable) :
    Dense {x : ComplexPoint k A | ∀ g ∈ S, x g = 0 → g = 0} :=
  have dense : Dense (⋂ g ∈ S \ {0}, {x : ComplexPoint k A | x g ≠ 0}) :=
    dense_biInter_of_isOpen (fun g _ ↦ isOpen_ne_fun (continuous_apply g) continuous_const)
      (countable.mono Set.sdiff_subset) fun _ hg ↦ dense_ne_zero hg.2
  dense.mono fun x ↦ by simp [not_imp_not]

end ComplexPoint
