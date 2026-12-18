import Lib.Curve.Scheme.OfFunctionField
import New.Curves.SharpMordell.Family.Descent
import Lib.StableReduction.Families.WeilFamily
import New.Curves.SharpMordell.Family.Limit

/-!
# Boundedness of stable pointed curves

The heights in the sharp Mordell inequality are defined family by family; this file shows that
finitely many families suffice to give every curve a height (`SharpMordell.Main`). A
*Weil family* (`WeilFamily`) is a proper family of stable marked curves, that is, nodal curves with
`ω(Z)` relatively ample for the divisor `Z` of marks, with two linear systems that differ by a power
of `ω(Z)` and so define a Weil height. Main result (`finite_weilFamilies_complete`): the smooth
curves of genus `g` over number fields with a point and `n` marks, `2 g + n > 2`, become fibres of
finitely many Weil families. This is a weak form of the known fact that the moduli stack of stable
pointed curves is proper, with a finite cover by a scheme that carries a family.

No moduli space is built. Over `ℚ̄` such a curve is determined by the coordinate vector of its
normal Weierstrass form (`IsModuliPoint`), which generalises `a₁, …, a₆`. If no finite set of
families held all these vectors, some ultrafilter on them would avoid every family. But their limit
is a curve over the ultrapower; it has a stable model, so it is a fibre of some family, and then so
are almost all of the curves (`Family.Limit`). Fibres over `ℚ̄` descend to number fields
(`Family.Descent`).

Reference: Deligne, Mumford, The irreducibility of the space of curves of given genus, 1969; Knudsen
1983; finite covers with a family: de Jong, Smoothness, semi-stability and alterations, 1996, §2.24,
§4.17.
-/

open SmoothCurve Filter Ultrafilter.Ultraproduct
open CategoryTheory AlgebraicGeometry CommRingCat IsLocalRing PointedCurve

namespace SharpMordell

/-- **Each pointed curve is a fibre.** Let `x` be the coordinate vector of a *normal form*
(normalised Weierstrass equations, `IsModuliPoint`) of a pointed curve of genus `g` with `n` marks,
`2 g + n > 2`, over an algebraically closed field of characteristic zero. Then `x` is also that of a
normal form of a fibre of some Weil family, a proper family of stable marked curves with a Weil
height. -/
theorem exists_fibre_isNormalForm {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {g n : ℕ}
    (stable : 2 < 2 * g + n) {x : WeierstrassCoord g n → k} (hx : IsModuliPoint x) :
    ∃ (Φ : WeilFamily) (D : PointedFibre Φ.toPointedFamily k n) (t : _),
      D.pointed.IsNormalForm t x := by
  -- Let `C` be a pointed function field with the normal form `x`. An isomorphism `e` identifies it
  -- with the function field of a curve `Y`, and each place `P` with a point `y P` of `Y`.
  obtain ⟨C, -⟩ := hx k (.id k)
  obtain ⟨Y, ⟨e : C.F ≃ₐ[k] Y.field⟩⟩ := Curve.exists_smoothCurve k C.F
  obtain ⟨π, same⟩ := Curve.Place.exists_equiv (.refl k) e.toRingEquiv e.commutes
  choose y place_eq using fun P ↦ place_surjective (π P)
  have y_injective : y.Injective := fun P Q eq ↦ π.injective (by rw [← place_eq, eq, place_eq])
  have valuation_eq (P a) : (y P).place.1 (e a) = P.1 a := place_eq P ▸ same P a
  -- The curve `Y` with the marks of `C` is stable. By stable reduction it is the fibre of some Weil
  -- family `Φ` over a point `base`.
  have marks_injective : (y ∘ C.D.marked).Injective := y_injective.comp C.D.injective
  have genus_eq : Curve.genus k Y.field = g := (Curve.genus_congr e).trans C.isNormalForm.genus_eq
  obtain ⟨Φ, base, toFamily, isPullback, preimage_eq, -⟩ :=
    Curve.PolarisedAtlas.Realization.exists_weilFamily marks_injective (by rwa [genus_eq])
  let D : PointedFibre Φ.toPointedFamily k n :=
    { C := Y, base, toFamily, isPullback, preimage_eq
      x := y C.D.centre
      y := y ∘ C.D.marked
      ne j := y_injective.ne (C.D.marked_ne j)
      injective := marks_injective }
  -- As `e` respects the centre and the marks, it carries the normal form of `C` to one of `D`.
  have extension : C.D.IsExtension D.pointed (.id k) e :=
    { toIsExtension := .of_algEquiv (valuation_eq C.D.centre)
      marked j := .of_algEquiv (valuation_eq (C.D.marked j)) }
  exact ⟨Φ, D, e C.t, extension.isNormalForm C.isNormalForm⟩

/-- **Finitely many families give all heights.** A *pair* (`Pair`) is a curve over a number field
with a rational point and a reduced divisor off it. For all `g`, `n` with `2 g + n > 2` there are
finitely many Weil families `Φ i` (proper families of stable marked curves with a Weil height) such
that each pair of genus `g` with a divisor of degree `n`, over any number field, is a fibre of some
`Φ i` over a finite extension, and so has a Weil height for it (`WeilFamily.IsHeight`). -/
theorem finite_weilFamilies_complete {g n : ℕ} (stable : 2 < 2 * g + n) :
    ∃ (N : ℕ) (Φ : Fin N → WeilFamily), ∀ (F : Type) [Field F] [NumberField F] (P : Pair F),
      P.C.genus = g → P.degree = n → ∃ i w, (Φ i).IsHeight P w := by
  -- Along an ultrafilter the coordinate vectors `x` over `ℚ̄` tend to a normal form of a fibre `D`
  -- of some family. This is a limit of pointed fibres `E x`, almost all of which have the form `x`.
  have almost_all (U : Ultrafilter {x : WeierstrassCoord g n → ℚ̄ // IsModuliPoint x}) :
      ∃ Φ : WeilFamily, ∀ᶠ x in U.toFilter,
        ∃ (E : PointedFibre Φ.toPointedFamily ℚ̄ n) (t : _), E.pointed.IsNormalForm t x.1 := by
    obtain ⟨Φ, D, t, normal⟩ := exists_fibre_isNormalForm stable
      ((classOf_mem_forms_iff (𝒰 := U) (x := fun p x ↦ x.1 p)).2 (.of_forall (·.2)))
    obtain ⟨E, centre, marks⟩ := D.exists_terms
    exact ⟨Φ, (D.eventually_isNormalForm centre marks normal).mono fun x form ↦ ⟨E x, form⟩⟩
  -- By compactness finitely many families hold all coordinate vectors.
  obtain ⟨A, cover⟩ := Ultrafilter.exists_finset_cover almost_all
  obtain ⟨N, Φ, range_eq : Set.range Φ = A⟩ := A.finite_toSet.fin_embedding
  refine ⟨N, Φ, fun F _ _ P hg hn ↦ ?_⟩
  -- Over `ℚ̄` a pair splits and has a normal form `x`. Some `Φ l` has a fibre `D` with a form that
  -- has the same coordinates.
  subst hg hn
  obtain ⟨_, ⟨τ⟩⟩ := exists_split_algebraicClosure P
  obtain ⟨x, normal⟩ := (τ.isOfGenus stable.le).exists_isNormalForm τ.x.place.ord_uniformizer
  obtain ⟨_, mem, D, _, normal'⟩ := cover ⟨x, normal.isModuliPoint⟩
  obtain ⟨l, rfl⟩ := range_eq.ge mem
  -- Hence `D` and `τ.C` have isomorphic function fields, and the marks correspond.
  obtain ⟨_, form⟩ := normal.exists_form
  obtain ⟨_, form'⟩ := normal'.exists_form
  obtain ⟨e, extension, -⟩ := form'.exists_algEquiv_of_coord_eq form
  exact ⟨l, exists_isHeight_of_algEquiv τ D.toFibre D.preimage_eq e
    fun j ↦ (extension.2 j).centre⟩

end SharpMordell
