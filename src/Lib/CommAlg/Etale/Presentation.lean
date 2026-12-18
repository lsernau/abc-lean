import Lib.CommAlg.Etale.Coordinates

/-!
# Equations in étale coordinates

This file studies closed subschemes `Spec B` of a space `Spec S` with étale coordinates over a ring
`A`. An étale algebra over `B = S / I` has the form `T / I T` with `T` étale over `S`, since one can
lift its equations and invert their Jacobian (`AlgHom.exists_etale_lift`). So an étale neighbourhood
of `B`, also after base change, has the same coordinates and equations
(`CoordinatePresentation.exists_lift`).

A presentation `B = S / (f₁, …, fₘ)` with `n` coordinates (`CoordinatePresentation`) describes the
tangent vectors of `B` as the vectors that are orthogonal to the gradients of the `f j`. Where one
partial derivative of one equation is invertible, there is a presentation with one coordinate and
one equation less (`CoordinatePresentation.nonempty_away`). An equation that is superfluous near a
point can be dropped too (`nonempty_away_of_sum_eq_zero`). The files in `Lib.NodalModel` use this to
bring a singular point of a curve into a plane.

Reference: Stacks Project, tags 02GU and 04D1; Grothendieck et al., SGA 1, 1971, Exp. I, Prop. 8.1.
-/

open MvPolynomial
open FunctionField (jacobian partials)

noncomputable section

/-! ### Lifting étale algebras -/

open Algebra TensorProduct PreSubmersivePresentation in
/-- **Étale algebras lift.** If `L` is étale over `B = S / I`, then `L = T / I T` for some `T` that
is étale over `S`. -/
theorem AlgHom.exists_etale_lift {A S B L : Type} [CommRing A] [CommRing S] [CommRing B]
    [CommRing L] [Algebra A S] [Algebra A B] [Algebra A L] {π : S →ₐ[A] B}
    (surjective : Function.Surjective π) {φ : B →ₐ[A] L} (etale : φ.toRingHom.Etale) :
    ∃ (T : CommAlgCat.{0} A) (χ : S →ₐ[A] T) (ψ : T →ₐ[A] L),
      χ.toRingHom.Etale ∧ Function.Surjective ψ ∧ RingHom.ker ψ = (RingHom.ker π).map χ ∧
        ∀ s, ψ (χ s) = φ (π s) := by
  -- Write `L = B[X] / (h)` with as many equations as variables and with invertible Jacobian.
  algebraize [π.toRingHom, φ.toRingHom, φ.toRingHom.comp π.toRingHom]
  obtain ⟨ι, σ, _, _, P, dimension⟩ :=
    (Etale.iff_isStandardSmoothOfRelativeDimension_zero.1 ‹Etale B L›).out
  -- Lift the `h` to polynomials over `S`. They define `T₀` with `L = B ⊗ T₀ = T₀ / I T₀`.
  have : P.HasCoeffs S := ⟨fun b _ ↦ surjective b⟩
  let T₀ := P.ModelOfHasCoeffs S
  let P₀ : PreSubmersivePresentation S T₀ ι σ := .ofHasCoeffs P.1 S
  let e : B ⊗[S] T₀ ≃ₐ[B] L := P.tensorModelOfHasCoeffsEquiv S
  let ν : T₀ →ₐ[S] L := (e.toAlgHom.restrictScalars S).comp includeRight
  have ν_onto : Function.Surjective ν := e.surjective.comp (includeRight_surjective T₀ surjective)
  have ker_ν : RingHom.ker ν = (RingHom.ker π).map (algebraMap S T₀) :=
    (Ideal.ext (by simp [ν])).trans (ker_includeRight surjective)
  -- The Jacobian of the lifts maps to that of the `h`. Inverting it makes `T₀` étale over `S`.
  have value : ν P₀.jacobian = P.jacobian := by
    let := Classical.decEq σ
    let := Fintype.ofFinite σ
    rw [P₀.jacobian_eq_jacobiMatrix_det]
    exact (P.tensorModelOfHasCoeffsEquiv_tmul S 1 (P.jacobianOfHasCoeffs S)).trans (by simp)
  let T := Localization.Away P₀.jacobian
  have inverted : IsUnit (algebraMap T₀ T P₀.jacobian) := IsLocalization.Away.algebraMap_isUnit _
  let Q : SubmersivePresentation S T _ _ := ⟨.comp (.localizationAway T P₀.jacobian) P₀, by
    rw [comp_jacobian_eq_jacobian_smul_jacobian, localizationAway_jacobian, Algebra.smul_def]
    exact inverted.mul inverted⟩
  have : Etale S T := Etale.iff_isStandardSmoothOfRelativeDimension_zero.2 <|
    Q.isStandardSmoothOfRelativeDimension <| by
      simpa [Presentation.dimension, Nat.add_sub_add_left] using dimension
  -- It does not change `L`, where the Jacobian is a unit already.
  have unit : IsUnit (ν P₀.jacobian) := value ▸ P.jacobian_isUnit
  obtain ⟨ψ, onto, ker_ψ⟩ := ν.exists_surjective_away ν_onto unit
  have : IsScalarTower A S L := .to₁₂₄ A S B L
  rw [ker_ν] at ker_ψ
  exact ⟨.of A T, IsScalarTower.toAlgHom .., ψ.restrictScalars A,
    RingHom.etale_algebraMap.2 ‹_›, onto, ker_ψ.trans (Ideal.map_map ..), ψ.commutes⟩

/-! ### Presentations -/

namespace Algebra

/-- A presentation of the `A`-algebra `B` with `n` coordinates and `m` equations:
`B = S / (f₁, …, fₘ)`, where `S` has `n` étale coordinates. The simplest example has
`S = A[X₁, …, Xₙ]`. Allowing other rings `S` lets one solve an equation for a coordinate. Here
`CommAlgCat A` is the type of commutative `A`-algebras. -/
structure CoordinatePresentation (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    (n m : ℕ) where
  /-- The algebra `S` of functions on the ambient space. -/
  Ring : CommAlgCat.{0} A
  /-- The coordinates of the ambient space. -/
  coord : Fin n → Ring
  etale : IsEtaleCoordinates A coord
  /-- The restriction of functions from the ambient space to `Spec B`. -/
  π : Ring →ₐ[A] B
  surjective : Function.Surjective π
  /-- The equations of `Spec B`. -/
  relation : Fin m → Ring
  ker_eq : RingHom.ker π = Ideal.span (Set.range relation)

namespace CoordinatePresentation

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n m : ℕ}

/-- A presentation by polynomials, with the variables as coordinates. -/
abbrev ofPresentation (P : Presentation A B (Fin n) (Fin m)) : CoordinatePresentation A B n m where
  Ring := .of A (MvPolynomial (Fin n) A)
  coord := X
  etale := isEtaleCoordinates_X
  π := aeval P.val
  surjective := P.aeval_val_surjective
  relation := P.relation
  ker_eq := P.ker_eq_ker_aeval_val.symm.trans P.span_range_relation_eq_ker.symm

/-- An algebra with étale coordinates is its own ambient space, and needs no equation. -/
abbrev ofCoordinates {x : Fin n → B} (hx : IsEtaleCoordinates A x) :
    CoordinatePresentation A B n 0 where
  Ring := .of A B
  coord := x
  etale := hx
  π := .id A B
  surjective := Function.surjective_id
  relation := ![]
  ker_eq := by simp [Ideal.ext_iff]

variable (P : CoordinatePresentation A B n m)

@[simp] theorem π_relation (j : Fin m) : P.π (P.relation j) = 0 :=
  P.ker_eq.ge Ideal.mem_span_range_self

/-- The gradient of a function `s` on the ambient space, restricted to `Spec B`: the vector of the
partial derivatives `∂ s / ∂ x i` for the coordinates `x`. -/
abbrev gradient (s : P.Ring) (i : Fin n) : B := P.π (partials A P.coord i s)

open scoped _root_.TensorProduct in
open Algebra.TensorProduct in
/-- Let `P` present `B = S / (f)`, and let `φ` make `L` étale over the base change `A' ⊗[A] B`. Then
`L = T / (f)` in the same coordinates. Precisely, there are an `A'`-algebra `T` and maps `χ : S → T`
and `ψ : T → L` such that: the images of the coordinates are étale coordinates of `T`; the map
`A' ⊗[A] S → T` induced by `χ` (`liftEquiv`) is flat; `ψ` is onto, and the images of the equations
generate its kernel; and `χ` lies over `φ`. -/
theorem exists_lift {A' L : Type} [CommRing A'] [CommRing L] [Algebra A A']
    [Algebra A' L] {φ : A' ⊗[A] B →ₐ[A'] L} (etale : φ.toRingHom.Etale) :
    ∃ (T : CommAlgCat.{0} A') (_ : Algebra A T) (_ : IsScalarTower A A' T)
      (χ : P.Ring →ₐ[A] T) (ψ : T →ₐ[A'] L),
      IsEtaleCoordinates A' (χ ∘ P.coord) ∧ (AlgHom.liftEquiv A A' _ T χ).toRingHom.Flat ∧
        Function.Surjective ψ ∧ RingHom.ker ψ = Ideal.span (.range (χ ∘ P.relation)) ∧
          ∀ s, ψ (χ s) = φ (1 ⊗ₜ P.π s) := by
  -- Lift `L` along `π' : A' ⊗ S → A' ⊗ B`. The étale map `A' ⊗ S → T` comes from some `χ : S → T`.
  let π' := TensorProduct.map (.id A' A') P.π
  obtain ⟨T, χ', ψ, etale_χ, onto, ker_ψ, comm⟩ :=
    π'.exists_etale_lift (LinearMap.lTensor_surjective A' P.surjective) etale
  algebraize [(algebraMap A' T).comp (algebraMap A A')]
  obtain ⟨χ, rfl⟩ := (AlgHom.liftEquiv A A' _ T).surjective χ'
  have restrict : AlgHom.liftEquiv A A' _ T χ ∘ (includeRight : P.Ring →ₐ[A] _) = χ := by ext; simp
  have coordinates : IsEtaleCoordinates A' (χ ∘ P.coord) :=
    restrict ▸ (P.etale.baseChange A').map etale_χ
  have ker_eq : RingHom.ker ψ = Ideal.span (.range (χ ∘ P.relation)) := by
    rw [ker_ψ, show RingHom.ker π' = _ from lTensor_ker P.π P.surjective, P.ker_eq]
    simp [Ideal.map_span, ← Set.range_comp, Function.comp_def]
  exact ⟨T, _, ‹_›, χ, ψ, coordinates,
    (RingHom.Etale.iff_flat_and_formallyUnramified.1 etale_χ).1, onto, ker_eq,
    fun s ↦ by simpa [π'] using comm (1 ⊗ₜ s)⟩

/-- By the chain rule the values of a derivation on the coordinates generate all its values: a
submodule that contains them contains every value. -/
theorem forall_apply_mem_iff {N : Type*} [AddCommGroup N] [Module A N] [Module B N]
    [IsScalarTower A B N] (D : Derivation A B N) {W : Submodule B N} :
    (∀ b, D b ∈ W) ↔ ∀ i, D (P.π (P.coord i)) ∈ W := by
  refine ⟨fun mem i ↦ mem _, fun mem ↦ P.surjective.forall.2 fun s ↦ ?_⟩
  rw [P.etale.apply_algHom P.π D s]
  exact W.sum_mem fun i _ ↦ W.smul_mem _ (mem i)

/-- If a vector `v` is orthogonal to the gradients of the equations, then some `A`-derivation of `B`
has the values `v i` at the coordinates. -/
theorem exists_derivation_of_tangent {N : Type*} [AddCommGroup N] [Module A N] [Module B N]
    [IsScalarTower A B N] {v : Fin n → N}
    (tangent : ∀ j, ∑ i, P.gradient (P.relation j) i • v i = 0) :
    ∃ D : Derivation A B N, ∀ i, D (P.π (P.coord i)) = v i := by
  -- The derivation of the ambient ring with the values `v` vanishes on the equations, so descends.
  algebraize [P.π.toRingHom]
  let := Module.compHom N P.π.toRingHom
  have : IsScalarTower P.Ring B N := .of_compHom ..
  have : IsScalarTower A P.Ring N := .to₁₂₄ A P.Ring B N
  obtain ⟨D₀, values : ∀ i, D₀ (P.coord i) = v i⟩ := P.etale.exists_derivation v
  have kills (j) : D₀ (P.relation j) = 0 :=
    (P.etale.apply_algHom (.id ..) D₀ _).trans (by simpa [values] using! tangent j)
  obtain ⟨D, descends : ∀ p, D (P.π p) = D₀ p⟩ :=
    D₀.exists_descend P.surjective P.ker_eq (Set.forall_mem_range.2 kills)
  exact ⟨D, fun i ↦ (descends _).trans (values i)⟩

/-- Suppose that the Jacobian of `y` vanishes at a prime `p` of `B`, and that each equation is one
of the `y i` or has zero gradient there. Then some nonzero `A`-derivation from `B` to the residue
field of `p` (a tangent vector at `p`) vanishes on all the `y i`. -/
theorem exists_derivation_ne_zero_of_jacobian_mem {p : Ideal B} [p.IsPrime] {y : Fin n → P.Ring}
    (equations : ∀ j, P.relation j ∈ Set.range y ∨ ∀ i, P.gradient (P.relation j) i ∈ p)
    (zero : P.π (jacobian (partials A P.coord) y) ∈ p) :
    ∃ D : Derivation A B p.ResidueField, D ≠ 0 ∧ ∀ i, D (P.π (y i)) = 0 := by
  -- Take a vector `c` in the kernel of the Jacobian matrix.
  rw [← p.algebraMap_residueField_eq_zero, jacobian, AlgHom.map_det, RingHom.map_det] at zero
  obtain ⟨c, ne, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 zero
  have kills (j) : ∑ i, P.gradient (y j) i • c i = 0 := by
    simpa [Matrix.mulVec, dotProduct, Algebra.smul_def] using congrFun hc j
  obtain ⟨D, hD⟩ := P.exists_derivation_of_tangent (v := c) fun j ↦
    (equations j).elim (fun ⟨l, eq⟩ ↦ eq ▸ kills l)
      (by simp +contextual [Algebra.smul_def, p.algebraMap_residueField_eq_zero.2])
  refine ⟨D, fun eq ↦ ne (funext fun i ↦ by simp [← hD, eq]), fun j ↦ ?_⟩
  simpa [hD, kills] using P.etale.apply_algHom P.π D (y j)

/-- The restriction of a presentation to the open set where `r` is invertible, with the same
coordinates and equations. -/
abbrev away (r : P.Ring) : CoordinatePresentation A (Localization.Away (P.π r)) n m where
  Ring := .of A (Localization.Away r)
  coord := IsScalarTower.toAlgHom A P.Ring _ ∘ P.coord
  etale := P.etale.map (RingHom.etale_algebraMap.2 inferInstance)
  π := IsLocalization.Away.mapₐ _ _ P.π r
  surjective := IsLocalization.Away.mapₐ_surjective_of_surjective r P.surjective
  relation := algebraMap P.Ring _ ∘ P.relation
  ker_eq := (IsLocalization.ker_map _ P.π.toRingHom (Submonoid.map_powers _ _)).trans <|
    (congrArg _ P.ker_eq).trans (by rw [Ideal.map_span, Set.range_comp])

/-- An equation that lies in the ideal of the others can be dropped. -/
theorem nonempty_of_mem_span (P : CoordinatePresentation A B n (m + 1)) {j : Fin (m + 1)}
    (mem : P.relation j ∈ Ideal.span (.range (P.relation ∘ j.succAbove))) :
    Nonempty (CoordinatePresentation A B n m) := by
  have split : .range P.relation = insert (P.relation j) (Set.range (P.relation ∘ j.succAbove)) :=
    Set.ext (by simp [j.exists_iff_succAbove, eq_comm])
  refine ⟨{ P with relation := _, ker_eq := .trans ?_ (Submodule.span_insert_eq_span mem) }⟩
  rw [P.ker_eq, split]

/-- **Solving an equation for a coordinate**, an implicit function theorem. The open set where
`∂ f j / ∂ x i` is invertible has a presentation with one coordinate and one equation less. -/
theorem nonempty_away (P : CoordinatePresentation A B (n + 1) (m + 1)) (j : Fin (m + 1))
    (i : Fin (n + 1)) :
    Nonempty (CoordinatePresentation A (Localization.Away (P.gradient (P.relation j) i)) n m) := by
  -- Let `f j` replace the coordinate `x i`. The new system `y` has the Jacobian `∂ f j / ∂ x i`, so
  -- it is a system of coordinates on the open set where this is invertible.
  let y := Function.update P.coord i (P.relation j)
  rw [gradient, ← FunctionField.jacobian_update P.etale.partials_apply]
  let Q := P.away (jacobian (partials A P.coord) y)
  -- On the zero set of `f j` the other `x` are coordinates, and the equation `f j` reads `0 = 0`.
  let I := Ideal.span {Q.relation j}
  let χ := Ideal.Quotient.mkₐ A I
  have etale : IsEtaleCoordinates A (χ ∘ (algebraMap _ _ ∘ y) ∘ i.succAbove) :=
    (P.etale.localizationAway_jacobian y).of_surjective Ideal.Quotient.mk_surjective
      i.succAbove_right_injective (Ideal.mk_ker.trans (by simp [I, Q, y]))
  have kills : I ≤ RingHom.ker Q.π := (Ideal.span_singleton_le_iff_mem _).2 (Q.π_relation j)
  let π := Ideal.Quotient.liftₐ I Q.π kills
  have ker_eq : RingHom.ker π = Ideal.span (.range (χ ∘ Q.relation)) := by
    rw [Set.range_comp, ← Ideal.map_span, ← Q.ker_eq]
    exact Ideal.ker_quotient_lift Q.π.toRingHom kills
  have surjective : Function.Surjective π :=
    Ideal.Quotient.lift_surjective_of_surjective I kills Q.surjective
  have zero : χ (Q.relation j) = 0 := Ideal.Quotient.mk_singleton_self _
  exact nonempty_of_mem_span ⟨.of A (Q.Ring ⧸ I), _, etale, π, surjective, _, ker_eq⟩
    (Set.mem_of_eq_of_mem zero (zero_mem _))

/-- Let the equations satisfy a relation `∑ s l * f l = 0`. Where `s j` is invertible, the equation
`f j` can be dropped. -/
theorem nonempty_away_of_sum_eq_zero (P : CoordinatePresentation A B n (m + 1)) {s : _ → P.Ring}
    (zero : ∑ l, s l * P.relation l = 0) (j : Fin (m + 1)) :
    Nonempty (CoordinatePresentation A (Localization.Away (P.π (s j))) n m) := by
  let φ := algebraMap P.Ring (Localization.Away (s j))
  have solved : ∑ l, -φ (s (j.succAbove l)) * φ (P.relation (j.succAbove l)) =
      φ (s j) * φ (P.relation j) := by
    simpa [j.sum_univ_succAbove, neg_eq_iff_add_eq_zero, add_comm] using congr(φ $zero)
  exact (P.away (s j)).nonempty_of_mem_span <|
    (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.Away.algebraMap_isUnit (s j))).1
      (Ideal.mem_span_range_iff_exists_fun.2 ⟨_, solved⟩)

end CoordinatePresentation

end Algebra
