import Lib.Abelian.Points
import Lib.Abelian.Form.TopDegree

/-!
# Maurer–Cartan forms and invariant vector fields

This file constructs the invariant 1-forms and vector fields of an abelian variety `A` of dimension
`g` over a field `K`. For a `K`-algebra `S` and an `S`-module `N`, let `S ⊕ N` be the ring in which
`N` has square zero. A point of `A` over `S ⊕ N` is a tangent vector at its image `P` over `S`.
Translate it to the origin and differentiate along it the `g` étale coordinates there
(`originChart`). This gives the coordinates of the vector, the Maurer–Cartan form (`tangentCoord`).
They are additive, since addition is linear to first order. For the derivative of a point along a
derivation they are its logarithmic derivative (`logDeriv`), which is natural in the ring and the
module (`logDeriv_mapPoints`).

At each point there is exactly one tangent vector with given coordinates `θ`
(`existsUnique_tangentCoord_eq`). On an affine open set this yields the invariant vector fields `Vₗ`
(`invariantVectorFieldOn`), and the derivative of a function `s` along that tangent vector is
`∑ θₗ (Vₗ s)(P)` (`snd_pointValue_eq_sum`, `tangentCoord_eq_iff`).
`Lib.Abelian.Form.InvariantField` builds on this file.
-/

open AlgebraicGeometry TrivSqZeroExt

noncomputable section

variable {K S N : Type} [Field K] [CommRing S] [Algebra K S] [AddCommGroup N] [Module K N]
  [Module S N] [Module Sᵐᵒᵖ N] [IsCentralScalar S N] [IsScalarTower K S N]
  {B M : Type} [CommRing B] [Algebra K B] [AddCommGroup M] [Module K M]
  [Module B M] [Module Bᵐᵒᵖ M] [IsCentralScalar B M] [IsScalarTower K B M]

/-- A homomorphism `B → S ⊕ N` whose first component is the structure map `B → S` is `b ↦ b + ε D b`
for a derivation `D : B → N`. -/
theorem AlgHom.exists_toTrivSqZeroExt_eq [Algebra B S] [IsScalarTower K B S] [Module B N]
    [IsScalarTower B S N] (ψ : B →ₐ[K] TrivSqZeroExt S N)
    (lifts : ∀ b, (ψ b).fst = algebraMap B S b) :
    ∃ D : Derivation K B N, D.toTrivSqZeroExt S = ψ :=
  ⟨.mk' ((sndHom S N).restrictScalars K ∘ₗ ψ.toLinearMap) (by simp [lifts]),
    AlgHom.ext fun b ↦ TrivSqZeroExt.ext (lifts b).symm rfl⟩

/-- The homomorphism `φ ⊕ f : B ⊕ M → S ⊕ N` given by a map `f` that is semilinear over `φ`. -/
@[simps] def TrivSqZeroExt.mapSemilinear (φ : B →ₐ[K] S) (f : M →ₛₗ[(φ : B →+* S)] N) :
    TrivSqZeroExt B M →ₐ[K] TrivSqZeroExt S N where
  toFun z := inl (φ z.fst) + inr (f z.snd)
  map_zero' := by simp
  map_one' := by simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  commutes' _ := by simp [algebraMap_eq_inl']

/-- A homomorphism `B → S` has exactly one lift to `S ⊕ N` whose second component takes given values
on given étale coordinates of `B`. -/
theorem Algebra.IsEtaleCoordinates.existsUnique_lift_trivSqZeroExt {ι : Type} {u : ι → B}
    (hu : IsEtaleCoordinates K u) (φ : B →ₐ[K] S) (θ : ι → N) :
    ∃! ψ : B →ₐ[K] TrivSqZeroExt S N, (fstHom K S N).comp ψ = φ ∧ ∀ i, (ψ (u i)).snd = θ i := by
  -- Let `B` act through `φ`. The lifts are the maps `b ↦ φ b + ε D b` for derivations `D`.
  algebraize [φ.toRingHom]
  let : Module B N := .compHom N (algebraMap B S)
  have : IsScalarTower B S N := .of_compHom ..
  have : IsScalarTower K B N := .to₁₂₄ K B S N
  obtain ⟨D, hD⟩ := hu.exists_derivation θ
  refine ⟨D.toTrivSqZeroExt S, ⟨rfl, hD⟩, fun ψ ⟨lifts, value⟩ ↦ ?_⟩
  obtain ⟨D', rfl⟩ := ψ.exists_toTrivSqZeroExt_eq (AlgHom.congr_fun lifts)
  rw [hu.derivation_ext (D := D') fun i ↦ (value i).trans (hD i).symm]

namespace AbelianVariety

variable {A : AbelianVariety K} {U : A.toOver.left.Opens}
  {Z W : A.points (algebraMap K (TrivSqZeroExt S N))} {P : A.points (algebraMap K S)}

/-- A tangent vector at `P`, a point over `S ⊕ N` above `P`, lies in the open sets that contain
`P`. -/
theorem PointMem.tangent (hP : PointMem P U) (above : A.mapPoints (fstHom K S N) Z = P) :
    PointMem Z U := by
  subst above
  -- Every prime of `S ⊕ N` comes from `S`, since `N` is nilpotent.
  intro (𝔭 : PrimeSpectrum (TrivSqZeroExt S N)) _
  obtain ⟨𝔮, rfl⟩ : 𝔭 ∈ Set.range (PrimeSpectrum.comap (fstHom K S N).toRingHom) := by
    rw [range_comap_of_surjective _ _ fst_surjective]
    exact 𝔭.isPrime.le_of_pow_le (n := 2) ((kerIdeal_sq S N).le.trans bot_le)
  exact hP (Set.mem_univ 𝔮)

/-- The first component of the value of a section at a tangent vector is its value at the base
point. -/
theorem fst_pointValue (hP : PointMem P U) (above : A.mapPoints (fstHom K S N) Z = P) (s) :
    (pointValue Z U s).fst = pointValue P U s :=
  above ▸ (pointValue_mapPoints (hP.tangent above) (fstHom K S N) s).symm

@[simp] theorem mapPoints_fstHom_inlAlgHom (P : A.points (algebraMap K S)) :
    A.mapPoints (fstHom K S N) (A.mapPoints (inlAlgHom K S N) P) = P :=
  (A.mapPoints_mapPoints ..).trans (A.mapPoints_id P)

/-! ### Addition to first order -/

variable (Z) in
/-- The translate to the origin of a tangent vector `Z`, a point over `S ⊕ N`: the difference of `Z`
and its base point, which is its image over `S`. -/
abbrev translateToOrigin := Z - A.mapPoints (inlAlgHom K S N) (A.mapPoints (fstHom K S N) Z)

/-- Addition is linear to first order at the origin: for tangent vectors `Z` and `W` at the origin,
the derivative of a function `s` along their sum in the group `A` is the sum of its derivatives
along `Z` and `W`. -/
theorem snd_pointValue_add (hU : PointMem (0 : A.points (algebraMap K S)) U)
    (hZ : A.mapPoints (fstHom K S N) Z = 0) (hW : A.mapPoints (fstHom K S N) W = 0) (s) :
    (pointValue (Z + W) U s).snd = (pointValue Z U s).snd + (pointValue W U s).snd := by
  -- Linear maps of the module act on tangent vectors. The vector `X = (Z, 0) + (0, W)` over
  -- `S ⊕ (N × N)` has the images `Z`, `W` and `Z + W` under the two projections and their sum.
  let X := A.mapPoints ((map (.inl S N N)).restrictScalars K) Z +
    A.mapPoints ((map (.inr S N N)).restrictScalars K) W
  let image (f : N × N →ₗ[S] N) := A.mapPoints ((map f).restrictScalars K) X
  have expand (f) : image f = A.mapPoints ((map (f ∘ₗ .inl S N N)).restrictScalars K) Z +
      A.mapPoints ((map (f ∘ₗ .inr S N N)).restrictScalars K) W := by
    simp only [image, X, map_add, A.mapPoints_mapPoints, map_comp_map]
    rfl
  -- The identity fixes a vector. The zero map sends it to its base point, here the origin.
  have identity (Y) : A.mapPoints ((AlgHom.id S (TrivSqZeroExt S N)).restrictScalars K) Y = Y :=
    A.mapPoints_id Y
  have zero : (map (0 : N →ₗ[S] N)).restrictScalars K = (inlAlgHom K S N).comp (fstHom K S N) :=
    AlgHom.ext fun x ↦ by ext <;> simp
  obtain ⟨first, second, sum⟩ :
      image (.fst ..) = Z ∧ image (.snd ..) = W ∧ image (.fst .. + .snd ..) = Z + W := by
    simp [expand, LinearMap.add_comp, identity, zero, ← A.mapPoints_mapPoints, hZ, hW]
  -- The derivative of `s` along an image of `X` is the image of its derivative along `X`.
  have over_S (f : N →ₗ[S] N × N) :
      (fstHom K S (N × N)).comp ((map f).restrictScalars K) = fstHom K S N := AlgHom.ext (fst_map f)
  have mem : PointMem X U := hU.tangent (by simp [X, A.mapPoints_mapPoints, over_S, hZ, hW])
  have natural (f) : (pointValue (image f) U s).snd = f (pointValue X U s).snd := by
    simp [image, pointValue_mapPoints mem]
  rw [← sum, ← first, ← second, natural, natural, natural, LinearMap.add_apply]

/-! ### The Maurer–Cartan form -/

variable (A) in
/-- The **Maurer–Cartan form**, in the étale coordinates at the origin: the derivatives of these
coordinates along the translate of a tangent vector to the origin. It is additive in the vector. -/
def tangentCoord : A.points (algebraMap K (TrivSqZeroExt S N)) →+ Fin A.dim → N :=
  .mk' (fun Z j ↦ (pointValue (translateToOrigin Z) _ (A.originChart.coord j)).snd) fun Z W ↦ by
    ext j
    simp only [translateToOrigin, map_add, add_sub_add_comm]
    exact snd_pointValue_add (A.zero_mem_originChart _) (by simp) (by simp) _

variable (A) in
/-- Kolchin's *logarithmic derivative* of a point over `S` along a derivation `δ : S → N`: the
coordinates of its derivative, translated to the origin. It is additive in the point, as `δ x / x`
is on the multiplicative group. -/
def logDeriv (δ : Derivation K S N) : A.points (algebraMap K S) →+ Fin A.dim → N :=
  A.tangentCoord.comp (A.mapPoints (δ.toTrivSqZeroExt S))

theorem tangentCoord_apply (j) :
    A.tangentCoord Z j = (pointValue (translateToOrigin Z) _ (A.originChart.coord j)).snd := rfl

/-- The zero vector at a point has the coordinates zero. -/
@[simp] theorem tangentCoord_mapPoints_inlAlgHom (P : A.points (algebraMap K S)) :
    A.tangentCoord (A.mapPoints (inlAlgHom K S N) P) = 0 := by
  rw [← map_zero (A.tangentCoord (S := S))]
  exact funext fun j ↦ by simp only [tangentCoord_apply, translateToOrigin, map_zero,
    mapPoints_fstHom_inlAlgHom, sub_self]

section Naturality

variable (φ : B →ₐ[K] S) (f : M →ₛₗ[(φ : B →+* S)] N) {D : Derivation K B M}

/-- The coordinates of tangent vectors are natural: if `f : M → N` is semilinear over `φ : B → S`,
then `φ ⊕ f` acts on them by `f`. -/
theorem tangentCoord_mapPoints (Z) :
    A.tangentCoord (A.mapPoints (mapSemilinear φ f) Z) = f ∘ A.tangentCoord Z := by
  -- The map `φ ⊕ f` respects base points, so it commutes with the translation to the origin.
  have image : translateToOrigin (A.mapPoints (mapSemilinear φ f) Z) =
      A.mapPoints (mapSemilinear φ f) (translateToOrigin Z) := by
    simp only [translateToOrigin, map_sub, A.mapPoints_mapPoints]
    exact congrArg (_ - A.mapPoints · Z) (AlgHom.ext (by simp))
  ext l
  rw [tangentCoord_apply, image,
    pointValue_mapPoints ((A.zero_mem_originChart _).tangent (by simp))]
  simp [tangentCoord_apply]

/-- **Logarithmic derivatives are natural.** Let `f : M → N` be semilinear over `φ : B → S`, and let
`δ ∘ φ = f ∘ D`. Then the logarithmic derivative of `φ P` along `δ` is the image under `f` of the
logarithmic derivative of `P` along `D`. -/
theorem logDeriv_mapPoints {δ : Derivation K S N} (commutes : ∀ b, δ (φ b) = f (D b)) (P) :
    A.logDeriv δ (A.mapPoints φ P) = f ∘ A.logDeriv D P := by
  have square : (δ.toTrivSqZeroExt S).comp φ =
      (mapSemilinear φ f).comp (D.toTrivSqZeroExt B) := AlgHom.ext (by simp [commutes])
  simp only [logDeriv, AddMonoidHom.comp_apply, ← A.tangentCoord_mapPoints φ f,
    A.mapPoints_mapPoints, square]

end Naturality

/-- A point that is defined over the constants of a derivation has logarithmic derivative zero along
it. -/
theorem logDeriv_mapPoints_eq_zero (φ : B →ₐ[K] S) {δ : Derivation K S N}
    (constant : ∀ b, δ (φ b) = 0) (P) : A.logDeriv δ (A.mapPoints φ P) = 0 :=
  A.logDeriv_mapPoints φ 0 (D := (0 : Derivation K B B)) constant P

/-- At each point `P` over `S` there is exactly one tangent vector, a point over `S ⊕ N` above `P`,
with given coordinates `θ`. -/
theorem existsUnique_tangentCoord_eq (P : A.points (algebraMap K S)) (θ : Fin A.dim → N) :
    ∃! Z, A.mapPoints (fstHom K S N) Z = P ∧ A.tangentCoord Z = θ := by
  -- A tangent vector at the origin is a lift to `S ⊕ N` of the evaluation there. Exactly one lift
  -- has given derivatives of the étale coordinates.
  have hU := A.originChart.isAffineOpen
  have origin := A.zero_mem_originChart (algebraMap K S)
  obtain ⟨ψ, ⟨lifts, value⟩, unique⟩ :=
    A.originChart.etale.existsUnique_lift_trivSqZeroExt (valueAlgHom origin) θ
  have at_origin : ∃! E, A.mapPoints (fstHom K S N) E = 0 ∧
      ∀ j, (pointValue E _ (A.originChart.coord j)).snd = θ j := by
    refine ⟨A.mapPoints ψ (universalPoint hU), ⟨?_, ?_⟩, fun E ⟨above, moves⟩ ↦ ?_⟩
    · rw [A.mapPoints_mapPoints, lifts, mapPoints_universalPoint]
    · simp [value]
    · have values : valueAlgHom (origin.tangent above) = ψ :=
        unique _ ⟨AlgHom.ext (by simp [fst_pointValue origin above]), by simpa⟩
      rw [← values, mapPoints_universalPoint]
  -- Subtracting `P` takes the vectors at `P` to those at the origin and keeps their coordinates.
  let shift := Equiv.subRight (A.mapPoints (inlAlgHom K S N) P)
  refine (shift.existsUnique_congr fun Z ↦ ?_).2 at_origin
  simp +contextual [shift, sub_eq_zero, funext_iff, tangentCoord_apply, translateToOrigin]

variable (hU : IsAffineOpen U)

/-- Let `U` be an affine open set with coordinate ring `B`. There is a derivation `V : B → B^g`
along which the universal point (the point of `U` over `B` given by the identity) has the unit
matrix as logarithmic derivative. The components of `V` are the invariant vector fields. -/
theorem exists_logDeriv_eq : ∃ V : Derivation K _ (Fin A.dim → Γ(A.toOver.left, U)),
    A.logDeriv V (universalPoint hU) = (Pi.single · 1) := by
  -- The tangent vector `Z` with these coordinates gives values `s ↦ s + ε V s` for a derivation
  -- `V`.
  obtain ⟨Z, ⟨above, moves⟩, -⟩ :=
    A.existsUnique_tangentCoord_eq (universalPoint hU) fun l ↦ Pi.single l (1 : Γ(A.toOver.left, U))
  have mem := pointMem_universalPoint hU
  let values := valueAlgHom (mem.tangent above)
  obtain ⟨V, graph : V.toTrivSqZeroExt _ = values⟩ :=
    values.exists_toTrivSqZeroExt_eq (by simp [values, fst_pointValue mem above])
  -- So `Z` is the derivative of the universal point along `V`.
  have derivative : A.mapPoints (V.toTrivSqZeroExt _) (universalPoint hU) = Z := by
    rw [graph, mapPoints_universalPoint]
  exact ⟨V, (congrArg A.tangentCoord derivative).trans moves⟩

variable (A) in
/-- The `l`-th invariant vector field `Vₗ`, as a derivation of the coordinate ring of an affine open
set. At the origin it is the partial derivative by the `l`-th étale coordinate. -/
def invariantVectorFieldOn (l : Fin A.dim) : Derivation K Γ(A.toOver.left, U) Γ(A.toOver.left, U) :=
  (LinearMap.proj l).compDer (A.exists_logDeriv_eq hU).choose

variable {θ : Fin A.dim → N} (hP : PointMem P U)
  (above : A.mapPoints (fstHom K S N) Z = P)
include hP above

/-- The derivative of a section `s` along a tangent vector at `P` with the coordinates `θ` is
`∑ₗ (Vₗ s)(P) θₗ`. -/
theorem snd_pointValue_eq_sum (s) : (pointValue Z U s).snd =
    ∑ l, pointValue P U (A.invariantVectorFieldOn hU l s) • A.tangentCoord Z l := by
  -- The derivation `V = (Vₗ)ₗ` gives a tangent vector at the universal point. Let `φ` give the
  -- values at `P`, and let `f` take the unit vectors to the `θₗ`. The image of that vector under
  -- `φ ⊕ f` has the base point and the coordinates of `Z`, so it is `Z`.
  let V := (A.exists_logDeriv_eq hU).choose
  have universal : A.tangentCoord (A.mapPoints (V.toTrivSqZeroExt _) (universalPoint hU)) =
    (Pi.single · 1) := (A.exists_logDeriv_eq hU).choose_spec
  let φ := valueAlgHom hP
  let f : (Fin A.dim → _) →ₛₗ[(φ : Γ(A.toOver.left, U) →+* S)] N :=
    { toFun a := ∑ l, φ (a l) • A.tangentCoord Z l
      map_add' := by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by simp [Finset.smul_sum, mul_smul] }
  let j := (mapSemilinear φ f).comp (V.toTrivSqZeroExt _)
  have base : (fstHom K S N).comp j = φ := AlgHom.ext (by simp [j])
  have image : A.mapPoints j (universalPoint hU) = Z := by
    refine (A.existsUnique_tangentCoord_eq P _).unique ⟨?_, ?_⟩ ⟨above, rfl⟩
    · rw [A.mapPoints_mapPoints, base, mapPoints_universalPoint]
    · rw [← A.mapPoints_mapPoints, tangentCoord_mapPoints, universal]
      exact funext (by simp [f, Pi.single_apply])
  calc (pointValue Z U s).snd = f (V s) := by simp [← image, j]
    _ = _ := by simp [f, invariantVectorFieldOn, V, φ]

/-- A tangent vector at a point `P` of an affine open set `U` has the coordinates `θ` if and only if
the derivative along it of every section `s` over `U` is `∑ₗ (Vₗ s)(P) θₗ`. -/
theorem tangentCoord_eq_iff : A.tangentCoord Z = θ ↔
    ∀ s, (pointValue Z U s).snd = ∑ l, pointValue P U (A.invariantVectorFieldOn hU l s) • θ l := by
  refine ⟨fun eq s ↦ by rw [A.snd_pointValue_eq_sum hU hP above, eq], fun derivative ↦ ?_⟩
  -- All sections have the same values at `Z` and at the vector `W` with the coordinates `θ`.
  obtain ⟨W, ⟨W_above, rfl⟩, -⟩ := A.existsUnique_tangentCoord_eq P θ
  refine congrArg _ (points_ext hU (hP.tangent above) (hP.tangent W_above) fun s ↦ ?_)
  ext
  · rw [fst_pointValue hP above, fst_pointValue hP W_above]
  · rw [derivative, A.snd_pointValue_eq_sum hU hP W_above]

end AbelianVariety

end
