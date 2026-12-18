import Lib.Curve.PlaneModel.Monic
import Lib.CommAlg.Localization.AdjoinInv
import Lib.Curve.VectorField.TangentField
import Lib.NodalModel.Basic

/-!
# The dualising derivation of a monic plane curve

This file makes affine complete intersection curves over a ring from a plane model of a function
field. Let `A` be a subring of a field `k` and let `K = k(x, y)`, where `x` is transcendental and
`G(x, y) = 0` for a polynomial `G` with coefficients in `A`, monic in `y` and irreducible over `k`
(`IsMonicPlaneModel`). Let `D = A[x, y, 1/t] ⊆ K` for a nonzero `t` in `A[x, y]`.

Let the characteristic be zero, and let `G_X`, `G_Y` and the Hessian have no common zero on `D`.
Then `D` is a nodal curve (its singular locus is unramified over `A`), and the form `dx / G_Y`
generates its dualising module (`IsMonicPlaneModel.exists_isNodal`). The reason is that division by
the monic `G` works over `A`, so `A[x, y]` is the ring of the plane curve `G = 0`, and `D` is a
localisation of it (`IsMonicPlaneModel.exists_isLocalization`). So `D` is also flat over `A`. As `G`
stays irreducible over `k`, the ring `k ⊗[A] D` embeds in `K`
(`IsMonicPlaneModel.injective_liftEquiv`). These results serve the plane charts of
`Lib.StableReduction.Families.Polarization` and the example in `Lib.NodalModel.Arithmetic.GenusTwo`.
-/

open Algebra Polynomial
open scoped Polynomial.Bivariate
open Polynomial.Bivariate (derivX)
open FunctionField (partials)

namespace Curve

variable {A B : Type} [CommRing A] [CommRing B]

/-- The variables are étale coordinates on `A[X, Y]`. -/
theorem isEtaleCoordinates_bivariate : IsEtaleCoordinates A ![C X, (Y : A[X][Y])] :=
  RingHom.Etale.of_bijective (Bivariate.equivMvPolynomial A).symm.bijective

/-- The partial derivatives for the variables of `A[X, Y]` are the usual ones. -/
theorem partials_bivariate :
    partials A ![C X, (Y : A[X][Y])] = ![derivX, derivative'.restrictScalars A] :=
  isEtaleCoordinates_bivariate.partials_eq (by simp [Fin.forall_fin_two])

/-- The Hessian determinant of a polynomial in two variables is `G_XX G_YY - G_XY²`. Classically
(not proved here), a singular point of the curve `G = 0` is an ordinary double point if the Hessian
does not vanish there. -/
theorem hessian_bivariate (G : A[X][Y]) : hessian A ![C X, Y] G =
    derivX (derivX G) * derivative (derivative G) - derivX (derivative G) ^ 2 := by
  simp [hessian, FunctionField.jacobian_fin_two, partials_bivariate,
    Bivariate.derivative_derivX, sq]

/-- The Hessian commutes with a change of the coefficient ring. -/
theorem hessian_map (φ : A →+* B) (G : A[X][Y]) :
    hessian B ![C X, Y] (G.map (mapRingHom φ)) = (hessian A ![C X, Y] G).map (mapRingHom φ) := by
  simp [hessian_bivariate, Bivariate.derivX_map]

/-! ### The ring `A[x, y, 1/t]` -/

namespace IsMonicPlaneModel

variable {k K : Type} [Field k] [Field K] [Algebra A k] [Algebra k K] [Algebra A K]
  [IsScalarTower A k K] {G : k[X][Y]} {x y t : K}

/-- The Hessian determinant `G_XX G_YY - G_XY²` of the equation, evaluated at `(x, y)`. -/
noncomputable abbrev hessian (_ : IsMonicPlaneModel G x y) : K :=
  aevalAeval x y (Algebra.hessian k ![C X, Y] G)

variable (h : IsMonicPlaneModel G x y) (G_mem : G ∈ lifts (mapRingHom (algebraMap A k)))
include G_mem

/-- The values at `(x, y)` of `G_Y` and of the Hessian of `G` lie in `A[x, y]`. -/
theorem derivY_mem_and_hessian_mem :
    h.derivY ∈ adjoin A {x, y} ∧ h.hessian ∈ adjoin A {x, y} := by
  obtain ⟨G, rfl : G.map (mapRingHom (algebraMap A k)) = _⟩ := G_mem
  simp only [derivY, hessian, derivative_map, hessian_map, Bivariate.aevalAeval_map_algebraMap,
    ← Bivariate.range_aevalAeval]
  exact ⟨⟨_, rfl⟩, _, rfl⟩

variable [FaithfulSMul A k] (ne : t ≠ 0) {D : Subalgebra A K}
  (eq : D = adjoin A {t⁻¹, x, y}) (ht : t ∈ adjoin A {x, y})
include h ne eq ht

/-- The equation `G` comes from a monic polynomial `G₀` over `A`, and the map `X ↦ x`, `Y ↦ y` makes
`D = A[x, y, 1/t]` a localisation of the ring `A[X, Y] / (G₀)` of the plane curve. -/
theorem exists_isLocalization :
    ∃ (G₀ : A[X][Y]) (φ : AdjoinRoot G₀ →ₐ[A] D) (s : AdjoinRoot G₀),
      G₀.map (mapRingHom (algebraMap A k)) = G ∧ G₀.Monic ∧ letI := φ.toAlgebra
      IsLocalization.Away s D ∧ ∀ p, φ (AdjoinRoot.mk G₀ p) = aevalAeval x y p := by
  obtain ⟨G₀, rfl, -, monic⟩ := lifts_and_natDegree_eq_and_monic G_mem h.monic
  -- Write `D = B[1/t]`, where `B = A[x, y]` is the range of the evaluation `ev` at `(x, y)`.
  let ev := aevalAeval (R := A) x y
  have range_ev : adjoin A {x, y} = ev.range := (Bivariate.range_aevalAeval ..).symm
  obtain ⟨s, rfl : ev s = t⟩ := range_ev.le ht
  replace eq : D = adjoin A (insert (ev s)⁻¹ ev.range) := by
    rw [eq, ← range_ev, adjoin_insert_adjoin]
  -- Division by the monic `G₀` works over `A`, so this curve embeds in `D`.
  let π : A[X][Y] →ₐ[A] D := ev.codRestrict D fun p ↦ eq.ge (subset_adjoin (.inr ⟨p, rfl⟩))
  let ι := mapRingHom (algebraMap A k)
  have ker_eq : RingHom.ker π = .span {G₀} := Ideal.ext fun p ↦
    calc π p = 0 ↔ aevalAeval x y (p.map ι) = 0 := by
          rw [Bivariate.aevalAeval_map_algebraMap, Subtype.ext_iff]
          rfl
      _ ↔ G₀.map ι ∣ p.map ι := h.aevalAeval_eq_zero_iff_dvd_of_irreducible
      _ ↔ G₀ ∣ p := map_dvd_map ι (map_injective _ (FaithfulSMul.algebraMap_injective A k)) monic
      _ ↔ _ := Ideal.mem_span_singleton.symm
  let φ : AdjoinRoot G₀ →ₐ[A] D := Ideal.Quotient.liftₐ _ π ker_eq.ge
  have injective : Function.Injective φ := RingHom.lift_injective_of_ker_le_ideal _ _ ker_eq.le
  have image : (Set.range fun a ↦ (φ a : K)) = ev.range :=
    (AdjoinRoot.mk_surjective.range_comp _).symm
  exact ⟨G₀, φ, .mk G₀ s, rfl, monic,
    Subalgebra.isLocalization_away φ injective ne (by rwa [image]), fun _ ↦ rfl⟩

/-- The ring `D = A[x, y, 1/t]` is flat over `A`. -/
theorem flat : Module.Flat A D := by
  -- The plane curve is free over `A[X]`, and `D` is a localisation of it.
  obtain ⟨G, φ, s, -, monic, _, -⟩ := h.exists_isLocalization G_mem ne eq ht
  have := monic.free_adjoinRoot
  have : Module.Flat A (AdjoinRoot G) := .trans A A[X] _
  algebraize [φ.toRingHom]
  have := IsLocalization.flat D (.powers s)
  exact .trans A (AdjoinRoot G) D

open scoped TensorProduct in
/-- The field `k` and the ring `D = A[x, y, 1/t]` are linearly disjoint over `A`: the
multiplication map `k ⊗[A] D → K` is injective. -/
theorem injective_liftEquiv : Function.Injective (AlgHom.liftEquiv A k D K D.val) := by
  -- Let `B` be the ring of the plane curve. Each member of `k ⊗ B` is the value `ev p` of a
  -- polynomial over `k`.
  obtain ⟨G, φ, s, rfl, -, _, value⟩ := h.exists_isLocalization G_mem ne eq ht
  let B := AdjoinRoot G
  let ι : A[X][Y] →ₐ[A] k ⊗[A] B :=
    TensorProduct.includeRight.comp ((AdjoinRoot.mkₐ G).restrictScalars A)
  let ev : k[X][Y] →ₐ[k] k ⊗[A] B := aevalAeval (ι (C X)) (ι Y)
  have ev_map (p : A[X][Y]) : ev (p.map (mapRingHom (algebraMap A k))) = 1 ⊗ₜ .mk G p :=
    (Bivariate.aevalAeval_map_algebraMap ..).trans
      congr($((aevalAevalEquiv A _).apply_symm_apply ι) p)
  have onto : ⊤ ≤ ev.range := by
    rw [← TensorProduct.adjoin_one_tmul_image_eq_top _ (adjoin_univ A B), adjoin_le_iff]
    rintro _ ⟨⟨p⟩, -, rfl⟩
    exact ⟨_, ev_map p⟩
  -- The ring `k ⊗ D` is a localisation of `k ⊗ B`, so it is enough to consider such values.
  let ψ := Algebra.TensorProduct.map (.id k k) φ
  algebraize [φ.toRingHom, ψ.toRingHom]
  have away := IsLocalization.tensorProduct_tensorProduct_right A k (.powers s) D rfl
  refine away.injective_of_map_algebraMap_zero _ (AlgHom.toRingHom _) fun z zero ↦ ?_
  obtain ⟨p, rfl⟩ := onto (x := z) trivial
  -- If `ev p` vanishes in `K`, then `p` is a multiple of `G`.
  have in_K : ((AlgHom.liftEquiv A k D K D.val).comp ψ).comp ev = aevalAeval x y := by
    ext <;> simp [ψ, ev, ι, value, -AdjoinRoot.mk_C, -AdjoinRoot.mk_X]
  obtain ⟨r, rfl⟩ := h.aevalAeval_eq_zero_iff_dvd_of_irreducible.1 (congr($in_K p).symm.trans zero)
  simp [ev_map]

/-- Let `A` embed in a field `k` of characteristic zero, let `G(x, y) = 0` be a monic plane model
with coefficients in `A`, and let `D = A[x, y, 1/t]` for a nonzero `t` in `A[x, y]`. If `G_X`, `G_Y`
and the Hessian of `G` generate the unit ideal of `D`, then `D` is a nodal curve, with a derivation
`δ` such that `da = δ a • dx / G_Y` for all `a` (`IsMonicPlaneModel.form`). -/
theorem exists_isNodal [CharZero k] (α β γ : D)
    (relation : α * aevalAeval x y (derivX G) + β * h.derivY + γ * h.hessian = 1) :
    ∃ δ : Derivation A D D, IsNodal δ ∧ ∀ a, diff k a.1 = (δ a).1 • h.form := by
  -- Lift the equation to `G₀` over `A`, and present the plane curve as `A[X, Y] / (G₀)`.
  obtain ⟨G₀, φ, s, rfl, -, away, value⟩ := h.exists_isLocalization G_mem ne eq ht
  let P : CoordinatePresentation A (AdjoinRoot G₀) 2 1 := {
    Ring := .of A A[X][Y]
    coord := ![C X, Y]
    etale := isEtaleCoordinates_bivariate
    π := (AdjoinRoot.mkₐ G₀).restrictScalars A
    surjective := AdjoinRoot.mk_surjective
    relation _ := G₀
    ker_eq := Ideal.mk_ker.trans (congrArg _ Set.range_const.symm) }
  -- As `D` is étale over the plane curve, it has the Jacobian derivation `δ`.
  algebraize [φ.toRingHom]
  have etale : φ.toRingHom.Etale := Etale.of_isLocalizationAway s
  replace relation : α * aevalAeval x y (derivX G₀) + β * aevalAeval x y (derivative G₀) +
      γ * aevalAeval x y (Algebra.hessian A ![C X, Y] G₀) = 1 := by
    simpa only [derivY, hessian, derivative_map, Bivariate.derivX_map, hessian_map,
      Bivariate.aevalAeval_map_algebraMap] using relation
  let x' : D := φ (.mk G₀ (C X))
  obtain ⟨δ, hδ, jacobian : δ x' = φ (.mk G₀ (partials A ![C X, Y] 1 G₀)), -⟩ :=
    exists_isNodal_plane P etale (fun _ ↦ rfl) α β γ
      (Subtype.ext <| by
        simpa [P, CoordinatePresentation.gradient, CoordinatePresentation.hessian, value,
          partials_bivariate] using relation)
  -- The form dual to `δ` is `dx / δ x`, and `δ x = G_Y` is not zero.
  have δ_x : (δ x' : K) = h.derivY := by
    rw [derivY, derivative_map, Bivariate.aevalAeval_map_algebraMap, jacobian, value,
      partials_bivariate]
    rfl
  have δ_ne : (δ x' : K) ≠ 0 := δ_x ▸ h.derivY_ne_zero
  refine ⟨δ, hδ, fun a ↦ ?_⟩
  calc diff k a.1 = (δ a).1 • (δ x' : K)⁻¹ • diff k (x' : K) := hδ.isDualising.D_eq_smul k δ_ne a
    _ = (δ a).1 • h.form := by rw [δ_x, value, aevalAeval_X, form]

end IsMonicPlaneModel

end Curve
