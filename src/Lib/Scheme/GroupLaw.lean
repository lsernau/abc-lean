import Lib.Scheme.Value

/-!
# A group scheme structure from subtraction of points

This file makes a proper variety into a group scheme when a group law is known on its points, so
that the law need not be written down as a morphism. Let `X` be proper and geometrically integral
over a field `K`, with a `K`-point. For each field `Ω` over `K` let `c` embed `X(Ω)` in a group
`G Ω`. The hypothesis `sub` says that any two points `a`, `b` of `X` over a local domain `R` have a
difference: an `R`-point `s` with `c s = c a - c b` at every point of `Spec R` with values in a
field.

Then `X` has a structure of group scheme for which `c` is a homomorphism
(`exists_grpObj_map_mul_eq_add`). The differences over the local rings of `X × X` agree at the
generic point, so they glue to a morphism `X × X ⟶ X` (`exists_hom_sub`), from which the unit, the
inverse and the product are built. In `Lib.Abelian.Variety.Elliptic` this gives the group law on a
power of a plane cubic.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory CommRingCat MonObj Over

namespace AlgebraicGeometry

variable {K : Type} [Field K] {T X : Over (Spec (.of K))}

instance [IsSeparated X.hom] : X.left.IsSeparated := X.hom.isSeparated_source

instance [GeometricallyIntegral X.hom] : IsIntegral X.left :=
  GeometricallyIntegral.isIntegral_of_subsingleton X.hom

instance [GeometricallyIntegral X.hom] [IsIntegral T.left] [LocallyOfFiniteType T.hom] :
    IsIntegral (T ⊗ X).left :=
  have := LocallyOfFiniteType.isLocallyNoetherian T.hom
  inferInstanceAs (IsIntegral (Limits.pullback T.hom X.hom))

variable [IsProper X.hom] {G : ∀ (Ω : Type) [Field Ω], Type} [∀ (Ω) [Field Ω], AddGroup (G Ω)]
  {c : ∀ {Ω : Type} [Field Ω] {j : Spec (.of Ω) ⟶ _}, (Over.mk j ⟶ X) ↪ G Ω}
  (sub : ∀ {R : CommRingCat} [IsDomain R] [IsLocalRing R] {i : Spec R ⟶ _}
    (a b : Over.mk i ⟶ X), ∃ s,
    ∀ {Ω : Type} [Field Ω] {j : Spec (.of Ω) ⟶ _} (r : Over.mk j ⟶ Over.mk i), c (r ≫ s) =
      c (r ≫ a) - c (r ≫ b))
include sub

/-- Let `X` be proper over `K`, and let `c` embed `X(Ω)` in a group `G Ω` for each field `Ω` over
`K`. Suppose that for any points
`a`, `b` of `X` over a local domain there is a point `s` with `c s = c a - c b` over every field
(`sub`). Then for `K`-morphisms `f`, `g` from an integral scheme `T` to `X` there is a morphism `d`
with `c (d z) = c (f z) - c (g z)` for every point `z` of `T` with values in a field. -/
theorem exists_hom_sub [IsIntegral T.left] (f g : T ⟶ X) : ∃ d : T ⟶ X,
    ∀ {Ω : Type} [Field Ω] {j : Spec (.of Ω) ⟶ _} (z : Over.mk j ⟶ T), c (z ≫ d) =
      c (z ≫ f) - c (z ≫ g) := by
  -- Let `σ y` be the point of `T` over its local ring at `y`, and `s y` the difference there.
  let S (y) := Over.mk (T.left.fromSpecStalk y ≫ T.hom)
  let σ (y) : S y ⟶ T := homMk (T.left.fromSpecStalk y)
  choose s value using fun y ↦ sub (σ y ≫ f) (σ y ≫ g)
  -- The generic point factors through each `σ y`, and the differences have the same value there.
  let r (y) : S (genericPoint _) ⟶ S y :=
    homMk (Spec.map (T.left.presheaf.stalkSpecializes (genericPoint_specializes y)))
  have generic (y) : r y ≫ σ y = σ _ := OverMorphism.ext (by simp [r, σ])
  have same (y) : r y ≫ s y = r _ ≫ s (genericPoint _) :=
    (c (Ω := T.left.functionField)).injective (by simp only [value, reassoc_of% generic])
  -- So they are the germs of a morphism `d`.
  obtain ⟨d, over_K, germ⟩ :=
    exists_fromSpecStalk_comp_eq (fun y ↦ (s y).w) fun y ↦ congr($(same y).left)
  have restrict (y) : σ y ≫ homMk d over_K = s y := OverMorphism.ext (germ y)
  -- Each point `z` factors through `σ y`, for `y` its image.
  refine ⟨homMk d over_K, fun z ↦ ?_⟩
  obtain ⟨y, u, rfl⟩ : ∃ y u, u ≫ σ y = z :=
    have factor := Scheme.Spec_stalkClosedPointTo_fromSpecStalk z.left
    have above := ((reassoc_of% factor) T.hom).trans z.w
    ⟨_, homMk _ above, OverMorphism.ext factor⟩
  simp only [Category.assoc, restrict, value]

/-- **Group laws from differences of points.** Let `X` be proper and geometrically integral over
`K`, with a `K`-point `o`, and let any two points over a local domain have a difference (`sub`).
Then `X` has a structure of group scheme for which each embedding `c : X(Ω) → G Ω` is a
homomorphism. -/
theorem exists_grpObj_map_mul_eq_add [GeometricallyIntegral X.hom] (o : 𝟙_ _ ⟶ X) : ∃ _ : GrpObj X,
    ∀ {Ω : Type} [Field Ω] {j : Spec (.of Ω) ⟶ _} (P Q : Over.mk j ⟶ X), c (P * Q) = c P + c Q := by
  -- The difference `d` gives the unit `o - o`, the inverse `0 - P` and the product `P - (0 - Q)`.
  obtain ⟨d, hd⟩ := exists_hom_sub sub (fst X X) (snd X X)
  let one := lift o o ≫ d
  let inv := lift (toUnit X ≫ one) (𝟙 X) ≫ d
  let mul := lift (fst X X) (snd X X ≫ inv) ≫ d
  -- Morphisms from a variety are determined at its generic point `z`.
  have ext {T : Over (Spec (.of K))} [IsIntegral T.left] {a b : T ⟶ X}
      (eq : ∀ {Ω : Type} [Field Ω] {j : Spec (.of Ω) ⟶ _} (z : Over.mk j ⟶ T),
        c (z ≫ a) = c (z ≫ b)) : a = b :=
    let z : Over.mk (T.left.fromSpecStalk (genericPoint _) ≫ T.hom) ⟶ T := homMk _
    OverMorphism.ext <| ext_of_isDominant (T.left.fromSpecStalk (genericPoint _))
      (congrArg Hom.left (c.injective (eq (Ω := T.left.functionField) z)))
  -- The axioms are equalities of morphisms on `X` and on `X × X × X`. At points they become
  -- identities in `G Ω`.
  have : IsProper (X ⊗ X).hom := inferInstanceAs (IsProper (pullback.fst X.hom X.hom ≫ X.hom))
  refine ⟨{ one, inv, mul
            one_mul := (Iso.inv_comp_eq_id _).1 (ext fun _ ↦ ?_)
            mul_one := (Iso.inv_comp_eq_id _).1 (ext fun _ ↦ ?_)
            mul_assoc := ext fun _ ↦ ?_
            left_inv := ext fun _ ↦ ?_
            right_inv := ext fun _ ↦ ?_ }, fun P Q ↦ show c (lift P Q ≫ mul) = _ from ?_⟩
  all_goals simp [mul, inv, one, comp_lift_assoc, hd, add_assoc, sub_eq_add_neg]

end AlgebraicGeometry
