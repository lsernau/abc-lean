import Definitions.AbelianVariety.SemiabelianReduction
import Lib.Abelian.Points
import Lib.Scheme.Centre
import Lib.Valuation.IntegralClosure.Basic

/-!
# Multiplication on a semi-abelian group is universally closed

This file shows that multiplication `[n]` by `n ≠ 0` is a universally closed morphism on a
commutative, quasi-compact semi-abelian group scheme `G` over a field `κ`, that is, on an extension
of an abelian variety `B` by a torus `T` (`IsSemiabelian.universallyClosed_pow`). The groups are
written multiplicatively, so `[n]` appears as `𝟙 G ^ n`, and `f.left` is the morphism of schemes
underlying a morphism `f` over the base.

On `T` the map `[n]` becomes integral over an algebraic closure of `κ`. Over a faithfully flat
quasi-compact cover of `B` the group `G` becomes a product with `T`, so the map `G ⟶ G × B` given by
`[n]` and the projection is universally closed, by descent; and `B` is proper. This step holds for
every homomorphism on `G` (`universallyClosed_of_kernel`).
`Lib.Abelian.Semistable.Fibre` applies the result to an open semi-abelian subgroup of each closed
fibre of a model of an abelian variety.
-/

open CategoryTheory AlgebraicGeometry Limits MonObj MonoidalCategory CartesianMonoidalCategory
open CommRingCat (ofHom)

noncomputable section

open Polynomial in
/-- For `n ≠ 0`, the endomorphism of a commutative monoid algebra that raises each monomial to its
`n`-th power is integral. -/
theorem AddMonoidAlgebra.isIntegral_lift_of_pow (R M : Type*) [CommRing R] [AddCommMonoid M] {n : ℕ}
    (hn : n ≠ 0) : (lift R _ M (of R M ^ n)).toRingHom.IsIntegral := by
  intro a
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => exact RingHom.isIntegralElem_zero _
  | add a b ha hb => exact ha.add _ hb
  | single m c =>
    -- The monomial `c x ^ m` is an `n`-th root of the image of `c ^ n x ^ m`.
    exact ⟨X ^ n - C (single m (c ^ n)), monic_X_pow_sub_C _ hn, by simp [single_pow]⟩

/-! ### Group objects -/

namespace CategoryTheory

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {T G B X Y : C}

/-- A submonoid of a commutative monoid object is commutative. -/
theorem IsCommMonObj.of_mono [BraidedCategory C] [MonObj T] [MonObj G] [IsCommMonObj G] (i : T ⟶ G)
    [IsMonHom i] [Mono i] : IsCommMonObj T :=
  (isCommMonObj_iff_isMulCommutative _).2 fun _ ↦
    ⟨⟨fun x y ↦ (cancel_mono i).1 (by rw [MonObj.mul_comp, MonObj.mul_comp, _root_.mul_comm])⟩⟩

/-- A homomorphism of monoid objects commutes with `[n]`. -/
theorem comp_id_pow [MonObj T] [MonObj G] (i : T ⟶ G) [IsMonHom i] (n : ℕ) :
    i ≫ 𝟙 G ^ n = (𝟙 T ^ n) ≫ i := by
  simp [pow_comp, MonObj.comp_pow]

variable [GrpObj B]

/-- For a group object `B`, the map `(x, y) ↦ (a x * b y, y)` from `X × Y` to `B × Y` is the base
change of `a` along `(u, y) ↦ u / b y`. -/
theorem isPullback_shear (a : X ⟶ B) (b : Y ⟶ B) : IsPullback (fst X Y)
    (lift (fst X Y ≫ a * snd X Y ≫ b) (snd X Y)) a (fst B Y / snd B Y ≫ b) := by
  refine .mk' (by simp [GrpObj.comp_div]) (fun _ _ _ first second ↦ ?_) fun _ x u above ↦ ?_
  · -- Uniqueness: the two maps give `x` and `y`.
    exact hom_ext _ _ first (by simpa using second =≫ snd B Y)
  · -- Existence: if `a x = u / b y`, then `a x * b y = u`.
    refine ⟨lift x (u ≫ snd B Y), by simp, ?_⟩
    ext1 <;> simp [MonObj.comp_mul, above, GrpObj.comp_div]

/-- Let `π : G ⟶ B` be a homomorphism of group objects with kernel `i : T ⟶ G`. Along a morphism
`σ ≫ π : X ⟶ B` that lifts to `G`, the base change of `G` is the product `T × X`, by
`(t, x) ↦ i t * σ x`. -/
theorem isPullback_of_kernel [GrpObj G] {i : T ⟶ G} {π : G ⟶ B} [IsMonHom π]
    (kernel : IsPullback i (toUnit T) π η) (σ : X ⟶ G) :
    IsPullback (snd T X) (fst T X ≫ i * snd T X ≫ σ) (σ ≫ π) π := by
  refine .mk' ?_ (fun _ a b second product ↦ ?_) fun _ x g above ↦ ?_
  · -- The square commutes, since `π (i t) = 1`.
    simp [MonObj.mul_comp, kernel.w, ← Hom.one_def]
  · -- Uniqueness: `i t * σ x` and `x` determine `i t`, by cancelling `σ x`, and `i` is injective.
    refine hom_ext _ _ (kernel.hom_ext ?_ (toUnit_unique _ _)) second
    simpa [MonObj.comp_mul, reassoc_of% second] using product
  · -- Existence: if `π g = π (σ x)`, then `g / σ x` is some `i t`.
    have mem : (g / x ≫ σ) ≫ π = toUnit _ ≫ η := by simp [GrpObj.div_comp, above, ← Hom.one_def]
    exact ⟨lift (kernel.lift _ _ mem) x, by simp [MonObj.comp_mul]⟩

end CategoryTheory

/-! ### A cover of a quotient of a group scheme -/

namespace AlgebraicGeometry

variable {S : Scheme.{0}} {T B X Y : Over S} (P : MorphismProperty Scheme.{0})
  [P.IsStableUnderBaseChange]

/-- A property `P` that is stable under base change passes from `g` to its base change `g'` in a
cartesian square of schemes over `S`. -/
theorem left_mem_of_isPullback {f : X ⟶ B} {g : Y ⟶ B} {f' : T ⟶ Y} {g' : T ⟶ X}
    (square : IsPullback f' g' g f) (hg : P g.left) : P g'.left :=
  P.of_isPullback (square.map (Over.forget S)) hg

/-- Let `P` be a property of morphisms of schemes that is stable under base change and composition,
and `B` a group scheme over `S`. If `a : X ⟶ B` and the structure morphism `Y ⟶ S` have the property
`P`, then so does the morphism `X × Y ⟶ B`, `(x, y) ↦ a x * b y`, for every `b : Y ⟶ B`. -/
theorem mul_left_mem [P.IsStableUnderComposition] [GrpObj B] {a : X ⟶ B} (b : Y ⟶ B)
    (ha : P a.left) (hY : P Y.hom) : P (fst X Y ≫ a * snd X Y ≫ b).left := by
  rw [← lift_fst (_ * _) (snd X Y)]
  exact P.comp_mem _ _ (left_mem_of_isPullback P (isPullback_shear a b) ha) (P.pullback_fst _ _ hY)

variable {κ : Type} [Field κ] {G B : Over (Spec (.of κ))} [GrpObj G] [GrpObj B] [IsIntegral B.left]
  [QuasiCompact G.hom] (π : G ⟶ B) [IsMonHom π] [Surjective π.left]

/-- Let `π : G ⟶ B` be a surjective homomorphism of group schemes over a field, with `G`
quasi-compact and `B` integral. Then `π` has a section over a cover of `B`: there is
`σ : X ⟶ G` such that `σ ≫ π` is surjective, flat and quasi-compact. -/
theorem exists_flat_surjective_comp : ∃ (X : Over _) (σ : X ⟶ G),
    Surjective (σ ≫ π).left ∧ Flat (σ ≫ π).left ∧ QuasiCompact (σ ≫ π).left := by
  -- Take the translates of a point `e` of `G` above the generic point of `B`.
  obtain ⟨y, generic⟩ := π.left.surjective (genericPoint B.left)
  let E := Over.mk (G.left.fromSpecResidueField y ≫ G.hom)
  let e : E ⟶ G := Over.homMk (G.left.fromSpecResidueField y)
  have : Unique E.left := (inferInstance : Unique (Spec (G.left.residueField y)))
  have flat : Flat (e ≫ π).left := .of_forall_eq_genericPoint fun x ↦
    (congrArg π.left (Scheme.fromSpecResidueField_apply y x)).trans generic
  -- The section is `σ (x, g) = e x * g` on `E × G`. It is surjective, as `σ (x, (e x)⁻¹ * g) = g`.
  let σ : E ⊗ G ⟶ G := fst E G ≫ e * snd E G
  let τ : E ⊗ G ⟶ E ⊗ G := lift (fst E G) ((fst E G ≫ e)⁻¹ * snd E G)
  have : Surjective (τ.left ≫ σ.left) := by
    rw [← Over.comp_left, show τ ≫ σ = snd E G by simp [σ, τ, MonObj.comp_mul]]
    exact inferInstanceAs (Surjective (pullback.snd E.hom G.hom))
  have : Surjective σ.left := .of_comp τ.left _
  -- The cover is the product of `e ≫ π` and `π`. It is flat and quasi-compact as `e ≫ π` is.
  have cover : σ ≫ π = fst E G ≫ (e ≫ π) * snd E G ≫ π := by simp [σ, MonObj.mul_comp]
  exact ⟨E ⊗ G, σ, inferInstanceAs (Surjective (σ.left ≫ π.left)),
    cover ▸ mul_left_mem @Flat π flat inferInstance,
    cover ▸ mul_left_mem @QuasiCompact π inferInstance ‹QuasiCompact G.hom›⟩

/-- Let `π : G ⟶ B` be a surjective homomorphism of group schemes over a field, with `G`
quasi-compact and `B` integral and proper. A homomorphism `φ` on `G` is universally closed if its
restriction to the kernel of `π` is. -/
theorem universallyClosed_of_kernel [IsProper B.hom] {T H} [GrpObj H] {i : T ⟶ G}
    (kernel : IsPullback i (toUnit T) π η) (φ : G ⟶ H) [IsMonHom φ]
    (on_kernel : UniversallyClosed (i ≫ φ).left) : UniversallyClosed φ.left := by
  -- Over a cover `X` of `B` the group `G` becomes `T × X`, and the map `(φ, π)` to `H × B` becomes
  -- `(t, x) ↦ (φ (i t) * φ (σ x), x)`.
  obtain ⟨X, σ, onto, flat, compact⟩ := exists_flat_surjective_comp π
  have product : IsPullback (snd H X) (H ◁ (σ ≫ π)) (σ ≫ π) (snd H B) :=
    (ChosenPullbacksAlong.cartesianMonoidalCategorySnd H B).isPullback ..
  have split := isPullback_of_kernel kernel σ
  have square : IsPullback (lift (fst T X ≫ i ≫ φ * snd T X ≫ σ ≫ φ) (snd T X)) _ _ (lift φ π) :=
    .of_right (by simpa using split) (by ext1 <;> simp [← split.w, MonObj.mul_comp _ _ φ]) product
  -- This is a base change of `i ≫ φ`. Descend.
  have cover : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty _) (H ◁ (σ ≫ π)).left :=
    ⟨⟨left_mem_of_isPullback _ product onto, left_mem_of_isPullback _ product flat⟩,
      left_mem_of_isPullback _ product compact⟩
  have graph : UniversallyClosed (lift φ π).left :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @UniversallyClosed)
      (square.map (Over.forget _)) cover
      (left_mem_of_isPullback _ (isPullback_shear ..) on_kernel)
  -- The projection to `H` is proper, as `B` is.
  have : IsProper (fst H B).left := inferInstanceAs (IsProper (pullback.fst ..))
  rw [← lift_fst φ π, Over.comp_left]
  infer_instance

end AlgebraicGeometry

/-! ### Semi-abelian groups -/

namespace GroupScheme

variable {R S : Type} [CommRing R] [CommRing S]

open scoped CategoryTheory.Obj in
/-- A homomorphism `f` from `H` to a base change of `G`, followed by the projection to `G`, commutes
with `[n]`. -/
theorem pow_comp_fst {e : R →+* S} {H : GroupScheme S} {G : GroupScheme R} (f : H ⟶ baseChange e G)
    (n : ℕ) : (f.hom.hom.left ≫ pullback.fst _ _) ≫ (𝟙 G.X ^ n).left =
      (𝟙 H.X ^ n).left ≫ f.hom.hom.left ≫ pullback.fst _ _ := by
  let F := Over.pullback (Spec.map (ofHom e))
  let φ : H.X ⟶ F.obj G.X := f.hom.hom
  have : IsMonHom φ := f.hom.isMonHom_hom
  have power : F.map (𝟙 G.X ^ n) = F.map (𝟙 G.X) ^ n := map_pow F.homMonoidHom _ n
  have commutes : φ ≫ F.map (𝟙 G.X ^ n) = (𝟙 H.X ^ n) ≫ φ := by rw [power, F.map_id, comp_id_pow]
  simpa [F] using! congr(($commutes).left ≫ pullback.fst _ _)

/-- On a split torus `[n]` is an integral morphism for `n ≠ 0`: it maps each character to its `n`-th
power. -/
theorem isIntegralHom_pow_splitTorus (r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    IsIntegralHom (𝟙 (splitTorus R r).X ^ n).left := by
  let A := AddMonoidAlgebra R (Fin r → ℤ)
  let points : (Multiplicative (Fin r → ℤ) →* A) ≃* ((splitTorus R r).X ⟶ (splitTorus R r).X) :=
    (AddMonoidAlgebra.liftMulEquiv R A _).trans Spec.mapMulEquiv
  have left (χ) :
      (points χ).left = Spec.map (ofHom (AddMonoidAlgebra.lift R A _ χ).toRingHom) := rfl
  have identity : points (AddMonoidAlgebra.of R _) = 𝟙 _ := by
    have : AddMonoidAlgebra.lift R A _ (AddMonoidAlgebra.of R _) = .id R A :=
      (AddMonoidAlgebra.lift R A _).apply_symm_apply (.id R A)
    exact Over.OverMorphism.ext (by rw [left, this]; exact Spec.map_id _)
  rw [← identity, ← map_pow, left]
  exact IsIntegralHom.SpecMap_iff.2 (AddMonoidAlgebra.isIntegral_lift_of_pow R _ hn)

variable {κ : Type} [Field κ] {G : GroupScheme κ} {n : ℕ}

/-- On a torus over a field, `[n]` is universally closed for `n ≠ 0`. -/
theorem IsTorus.universallyClosed_pow (hG : IsTorus G) (hn : n ≠ 0) :
    UniversallyClosed (𝟙 G.X ^ n).left := by
  -- The split torus over an algebraic closure maps onto `G` by an integral morphism `π`.
  obtain ⟨r, ⟨φ⟩⟩ := hG
  let k := AlgebraicClosure κ
  have : IsIso φ.inv.hom.hom.left := ((Grp.forget _ ⋙ Over.forget _).mapIso φ).isIso_inv
  have : IsIntegralHom (Spec.algebraMap κ k) :=
    IsIntegralHom.SpecMap_iff.2 Algebra.IsIntegral.isIntegral
  let fst : (baseChange (algebraMap κ k) G).X.left ⟶ G.X.left := pullback.fst _ _
  have : IsIntegralHom fst := inferInstanceAs (IsIntegralHom (pullback.fst _ _))
  have : Surjective fst := inferInstanceAs (Surjective (pullback.fst _ _))
  let π := φ.inv.hom.hom.left ≫ fst
  -- It commutes with `[n]`, which is integral on the split torus. So `π ≫ [n]` is integral.
  have commutes : π ≫ (𝟙 G.X ^ n).left = (𝟙 (splitTorus k r).X ^ n).left ≫ π :=
    pow_comp_fst φ.inv n
  have : IsIntegralHom (𝟙 (splitTorus k r).X ^ n).left := isIntegralHom_pow_splitTorus r hn
  have : IsIntegralHom (π ≫ (𝟙 G.X ^ n).left) := by
    rw [commutes]
    infer_instance
  exact .of_comp_surjective π _

/-- **Multiplication on a semi-abelian group.** On a commutative, quasi-compact extension of an
abelian variety by a torus over a field, `[n]` is universally closed for `n ≠ 0`. -/
theorem IsSemiabelian.universallyClosed_pow (hG : IsSemiabelian G) [IsCommMonObj G.X]
    [QuasiCompact G.X.hom] (hn : n ≠ 0) : UniversallyClosed (𝟙 G.X ^ n).left := by
  -- As `G` is commutative, `[n]` is a homomorphism. So it is enough to restrict it to the torus
  -- `T`.
  obtain ⟨T, B, ⟨⟨i⟩⟩, ⟨⟨π : G.X ⟶ B.toOver⟩⟩, torus, _, kernel⟩ := hG
  have := B.proper
  have : IsMonHom (𝟙 G.X ^ n) := by simpa using (𝟙 G ^ n).hom.isMonHom_hom
  refine universallyClosed_of_kernel π kernel _ ?_
  -- The restriction is `[n]` on `T`, followed by the closed immersion of `T`.
  have := torus.universallyClosed_pow hn
  have : IsClosedImmersion i.left := left_mem_of_isPullback _ kernel.flip inferInstance
  rw [comp_id_pow i n, Over.comp_left]
  infer_instance

end GroupScheme

end
