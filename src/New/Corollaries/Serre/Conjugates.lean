import Lib.Modular.Galois.CentralCurve
import Lib.Arithmetic.SquareClasses
import Lib.Modular.Galois.FewPoles
import Lib.Valuation.Interpolation

/-!
# Serre uniformity: plan, glossary and the conjugates of a point of small image

This folder deduces Serre uniformity from the `abc` inequality, and this file fixes its standing
objects. The theorem (`hasLargeImage_of_abcBound`, in `Serre.Main`): for an elliptic curve without
CM over a number field `F` and a prime `p` above a bound that depends only on `[F : ℚ]` and on the
constant in `abc`, the Galois image on the `p`-torsion contains `SL₂(𝔽_p)`.
A counterexample gives a curve `P` such that the
Galois matrices from each conjugate to `P` lie in at most `12` hyperplanes of `M₂(𝔽_p)`. For each
hyperplane a modular function with deep zeros shows that `P` is congruent to curves isogenous to its
conjugates only at few primes, measured against a height `H` of `P`. Frobenius elements produce such
congruences, so `k ≤ H / 100` for `k = ⌊p ^ (1 / 8)⌋`. Inertia produces those behind the different,
so `δ = log |D_K| / [K : ℚ] ≤ H / 100` for `K = ℚ(λ P)`. The bad primes divide an integer `M` with
`log M ≤ H / 1000`. So `3 (log M + δ) + k ≤ H / 20`, while `h(λ P)` is at least about `H / 13`;
for large `p` this violates `abc`.

Reading order: `Conjugates`, the head of `Serre.Main`, `Reduction`, `Hyperplanes`, `Intersection`
(why the modular function is wanted); the folder `Abel`, `SupMean`, `HeckeDivisorBounds`,
`LeadingValue` (the function); `Frobenius`, `SmallIsogenyReflection`, `RootDiscriminant`,
`Serre.Main`.

Results of this file: few conjugates have a small isogeny to `P` (`smallIsogenyCount_pow_le`);
`log M` is small (`log_badModulus_le`); and where `M` is a unit, `λ` separates `P` from the other
points with its reduction that are isogenous images of its conjugates on `Y(M)`
(`exists_mem_congruentDifferences`), so that a linear congruence between values of modular functions
bounds a product of differences of `λ` (`dividesProd_of_sum_le`). On a first reading
take `j P` rational: then `P` is central and is its own only conjugate, and `K` has degree at most
`16`.

## Glossary

* point of small image, `SmallImagePoint`: a point `P ∈ ℍ`, standing for the curve `ℂ / (ℤ + ℤ P)`,
  without CM, with `j(P)` algebraic, whose Galois image modulo `p ≥ 5` does not contain `SL₂(𝔽_p)`,
  and which is central (`IsCentral`: no isogeny of square degree leads to a conjugate with another
  `j`).
* `lambdaField`: the field `K = ℚ(λ(P))`, with `λ` the Legendre modular function.
* conjugates, `conjugates`: chosen points `Q ∈ ℍ`, one with `j(Q) = e` for each conjugate `e` of
  `j(P)`. The conjugates of `P` as a point of `Y(N)`, with its level structure, are *level
  conjugates* (`levelConjugate`). A point of `Y(N)` is given by its evaluation `evalAt`.
* Galois matrix, `IsGaloisMatrix` (`Lib.Modular.Galois.Matrix`): the matrix by which an automorphism
  of `ℂ` that carries one curve to another acts on their torsion, up to sign.
* small isogeny, `HasSmallIsogeny`: a cyclic isogeny of degree at most `p ^ 2` from a
  conjugate to `P`. The number of conjugates that have one is `s`.
* bad modulus, `badModulus`: the integer `M`, which is `12 p` times a multiple of the primes at
  which `j(P)` is not integral times the degrees of the small isogenies. Its prime factors are the
  bad primes, and a valuation ring of `ℂ` is good if `M` is a unit in it.
* reference height, `referenceHeight`: `H = h(j(P)) + (1 + log p) ^ 5 + log M`.
* `levelField N`: the field of the point `P` of the modular curve `Y(N)`; for even `N` it contains
  `K`.
* congruent isogeny, `IsCongruentIsogeny`: an isogeny `X` from a conjugate `Q` to a point `R`, the
  congruent image, such that `X` is a Galois matrix from `Q` to `P` modulo `M`, and `R` has the
  reduction of `P` at a valuation ring `O`, but `λ(R) ≠ λ(P)`.
* isogenous image, `IsIsogenousImage d`: a point of `Y(M)` to which an isogeny of degree at most `d`
  takes a level conjugate of `P`.
* congruent differences, `congruentDifferences d O`: the `λ(P) - λ(R)` for the congruent images `R`
  of degree at most `d`.
* `O.DividesProd c Y`: in `O` the number `c` divides a product of distinct members of `Y`.

Defined in later files:

* large image, `HasLargeImage` (`Reduction`): the Galois image on `E[p]` contains `SL₂(𝔽_p)`, and is
  `GL₂(𝔽_p)` if `p` does not divide the discriminant of the field.
* common multiple, `HasCommonMultipleOfHeightLE M Y a` (`Intersection`): one nonzero algebraic
  number of height at most `a` is divisible by the products of distinct members of `Y O`, in all
  rings `O` in which `M` is a unit.
* twisted dual, `HasTwistedDual` (`SmallIsogenyReflection`): the adjugate of `Y` modulo `p` is
  `B Y`, for some `B` of order dividing twelve without the eigenvalue `1`.
* `AbcBound A` (`Serre.Main`): `abc` of slope `3` over all number fields `F`, with error
  `A √[F : ℚ]`.
* scale, `IsScale k` (`Serre.Main`): an integer `k ≤ p ^ (1 / 8)` that is large against `√[K : ℚ]`
  and `s log⁵ p`.
-/

open UpperHalfPlane Matrix Modular NumberField Module Real IntermediateField
open scoped MatrixGroups CongruenceSubgroup Classical

namespace Serre

/-- A *point of small image*: a point `P` of the upper half-plane, standing for the elliptic curve
`ℂ / (ℤ + ℤ P)`, without complex multiplication and with algebraic `j`-invariant, whose Galois image
on the `p`-torsion does not contain `SL₂(𝔽_p)`, and which is central among its conjugates. A
counterexample to Serre uniformity at `p` gives such a point, and the proof bounds `p` for it. -/
structure SmallImagePoint (p : ℕ) [Fact p.Prime] where
  five_le : 5 ≤ p
  /-- The point of the upper half-plane. -/
  P : ℍ
  /-- The lattice `ℤ + ℤ P` has no complex multiplication. -/
  nonCM : NonCM P
  /-- No isogeny of square degree leads from `P` to a conjugate with another `j`-invariant. So a
  conjugate that is isogenous to `P` is determined by its degree modulo squares. Every isogeny class
  without CM and with algebraic `j` has such a point (`NonCM.exists_isCentral`). -/
  isCentral : IsCentral (jInvariant P)
  /-- The `j`-invariant is an algebraic number. -/
  isAlgebraic : IsAlgebraic ℚ (jInvariant P)
  /-- The Galois image on the `p`-torsion over `ℚ(j P)`, with `-1` adjoined, does not contain
  `SL₂(𝔽_p)`. -/
  not_ker_det_le : ¬GeneralLinearGroup.det.ker ≤ galoisImage p P

namespace SmallImagePoint

variable {p : ℕ} [Fact p.Prime] (S : SmallImagePoint p)

/-! ### The conjugates of `P` -/

/-- The *conjugates* of `P`: a finite set of chosen points of the upper half-plane, one for each
image of `j P` under the automorphisms of `ℂ`, with this image as its `j`-invariant. -/
noncomputable def conjugates : Finset ℍ :=
  (S.isAlgebraic.finite_orbit (ℂ ≃+* ℂ)).toFinset.image
    (Function.surjInv jInvariant_surjective)

/-- If a number field `F ⊆ ℂ` contains `j P`, there are at most `[F : ℚ]` conjugates. -/
theorem card_conjugates_le {F : Type} [Field F] [NumberField F] [Algebra F ℂ] {j : F}
    (hj : algebraMap F ℂ j = jInvariant S.P) : S.conjugates.card ≤ finrank ℚ F := by
  -- The image `σ (j P)` is the image of `j` under the restriction of `σ` to `F`.
  grw [conjugates, Finset.card_image_le, ← Embeddings.card F ℂ]
  refine Finset.card_le_card_of_surjOn (s := .univ) (· j) fun y hy ↦ ?_
  obtain ⟨σ, rfl⟩ := (Set.Finite.mem_toFinset _).1 hy
  exact ⟨(σ : ℂ →+* ℂ).comp (algebraMap F ℂ), by simp, by simp [hj]⟩

/-- Every automorphism of `ℂ` carries `j P` to the `j`-invariant of a conjugate. -/
theorem exists_conjugate (σ : ℂ ≃+* ℂ) : ∃ Q : S.conjugates, σ (jInvariant S.P) = jInvariant Q := by
  -- Take the point `Q` chosen for the `j`-invariant `σ (j P)`.
  let Q := Function.surjInv jInvariant_surjective (σ (jInvariant S.P))
  have mem : Q ∈ S.conjugates := Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 ⟨σ, rfl⟩)
  have j_eq : jInvariant Q = σ (jInvariant S.P) := Function.surjInv_eq ..
  exact ⟨⟨Q, mem⟩, j_eq.symm⟩

/-- A conjugate is determined by its `j`-invariant. -/
theorem jInvariant_injOn : Set.InjOn jInvariant (S.conjugates : Set ℍ) := by
  simp +contextual [Set.InjOn, conjugates, Function.surjInv_eq, MulAction.mem_orbit_iff]

variable (Q : S.conjugates)

/-- Some automorphism of `ℂ` carries `j P` to `j Q`. -/
theorem isConjugate : ∃ σ : ℂ ≃+* ℂ, σ (jInvariant S.P) = jInvariant Q := by
  obtain ⟨e, mem, eq⟩ := Finset.mem_image.1 Q.2
  simpa [← eq, Function.surjInv_eq] using! mem

/-- The conjugates have no complex multiplication. -/
theorem nonCM_conjugate : NonCM Q := S.nonCM.conj (S.isConjugate Q).choose_spec

/-- The *generating isogeny* of a conjugate `Q`: a chosen integer matrix of which every isogeny from
`Q` to `P` is an integer multiple. It is the cyclic isogeny if there is an isogeny at all, and
arbitrary otherwise. -/
noncomputable def isogenyGenerator : MatInt :=
  ((S.nonCM_conjugate Q).exists_generatesIsogenies S.P).choose

/-- Every isogeny from `Q` to `P` is an integer multiple of the generating isogeny. -/
theorem generatesIsogenies : GeneratesIsogenies (S.isogenyGenerator Q) Q S.P :=
  ((S.nonCM_conjugate Q).exists_generatesIsogenies _).choose_spec

/-- The conjugate `Q` is *isogenous* to `P`. This is said through the generating isogeny, which is
an isogeny, the cyclic one, if and only if there is any isogeny from `Q` to `P`. -/
abbrev IsIsogenous : Prop := IsIsogeny (S.isogenyGenerator Q) Q S.P

/-! ### Fields of definition

A point of the modular curve `Y(N)` is a pair `(Y, z)` of a matrix `Y` modulo `N`, its *level
structure*, and a point `z` of the upper half-plane. A bare `z` stands for `(1, z)`, and
`(γ Y, γ z)` is the same point as `(Y, z)` for `γ ∈ SL₂(ℤ)`. A modular function `f` over `ℤ` of
level `N` has the value `evalAt Y z f` there. The Galois conjugates of the point `P` of `Y(N)`, the
*level conjugates*, are pairs `(Y, Q)` with `Q` among the `conjugates`. The level is `2`, to bound
the degree of `K`, or the bad modulus `M`. The letter `τ` stands for an embedding of a field in
`ℂ`. -/

section Level

variable (N : ℕ) [NeZero N]

variable {N} in
/-- The evaluation of the modular functions over `ℤ` of level `N` at the point `(Y, z)` of `Y(N)`.
Pairs that give the same point have the same evaluation, so it stands for the point. -/
@[simps]
noncomputable def _root_.Modular.evalAt (Y : MatMod N) (z : ℍ) : arithmeticForms N 0 →* ℂ where
  toFun f := f.1 Y z
  map_one' := rfl
  map_mul' _ _ := rfl

variable {N} in
/-- For `g ∈ SL₂(ℤ)` the pairs `(g Y, g z)` and `(Y, z)` are the same point. -/
theorem _root_.Modular.evalAt_smul (g : SL(2, ℤ)) (Y : MatMod N) (z : ℍ) :
    evalAt (reduce N g * Y) (g • z) = evalAt Y z :=
  MonoidHom.ext fun f ↦ f.2.apply_smul ..

/-- The field of definition of `P` as a point of the modular curve `Y(N)`: it is generated by the
values at `P` of the modular functions over `ℤ` of level `N`. Its embeddings in `ℂ` correspond to
the conjugates of this point. -/
noncomputable def levelField : IntermediateField ℚ ℂ :=
  adjoin ℚ (.range (evalAt (1 : MatMod N) S.P))

/-- The field of the point `P` of `Y(N)` has finite degree, at most `N ^ 4` times the number of
conjugates of `j P`. The factor `N ^ 4` counts the level structures. -/
theorem finrank_levelField_le : FiniteDimensional ℚ (S.levelField N) ∧
    finrank ℚ (S.levelField N) ≤ S.conjugates.card * N ^ 4 := by
  -- An automorphism of `ℂ` carries the values at `P` to the values at a conjugate `Q` with a level
  -- structure `Y`. So the generators of the field have at most as many images as there are pairs.
  let values (x : ℍ × MatMod N) := ⇑(evalAt x.2 x.1)
  let pairs : Finset (ℍ × MatMod N) := S.conjugates ×ˢ .univ
  have mem (σ : ℂ ≃+* ℂ) : σ • values (S.P, 1) ∈ pairs.image values := by
    obtain ⟨Q, hQ⟩ := S.exists_conjugate σ
    obtain ⟨Y, hY⟩ : ∃ Y : MatMod N, IsGaloisMatrix σ S.P Q Y := exists_isGaloisMatrix hQ N
    have moved : σ • values (S.P, 1) = values (Q, Y) := funext fun f ↦ hY f f.2
    rw [moved]
    exact Finset.mem_image_of_mem _ (by simp [pairs])
  obtain ⟨finite, le_card⟩ := finrank_adjoin_le_card_of_forall_smul_mem ℚ mem
  refine ⟨finite, ?_⟩
  calc finrank ℚ (S.levelField N) ≤ (pairs.image values).card := le_card
    _ ≤ pairs.card := Finset.card_image_le
    _ = S.conjugates.card * Nat.card (MatMod N) := by simp [pairs]
    _ = S.conjugates.card * N ^ 4 := by
        rw [card_matrix]
        simp

instance : NumberField (S.levelField N) where
  to_finiteDimensional := (S.finrank_levelField_le N).1

variable {N}

/-- The value at `P` of a modular function over `ℤ` of level `N`, as an element of the field of `P`
on `Y(N)`. -/
noncomputable def value : arithmeticForms N 0 →* S.levelField N :=
  (evalAt 1 S.P).codRestrict _ fun f ↦ subset_adjoin _ _ ⟨f, rfl⟩

/-- The *level conjugate* of `P` under the embedding `τ` of its field: the point of `Y(N)` at which
each `f` has the value `τ (f(P))`. -/
noncomputable abbrev levelConjugate (τ : S.levelField N →ₐ[ℚ] ℂ) : arithmeticForms N 0 →* ℂ :=
  .comp τ S.value

/-- An embedding of the field of `P` on `Y(N)` extends to an automorphism of `ℂ`. It carries this
point to a conjugate `Q` with a level structure `Y`, and the values at `P` to those at `(Y, Q)`. -/
theorem exists_isGaloisMatrix_of_embedding (τ : S.levelField N →ₐ[ℚ] ℂ) :
    ∃ (σ : ℂ ≃+* ℂ) (Q : S.conjugates) (Y : MatMod N),
      IsGaloisMatrix σ S.P Q Y ∧ S.levelConjugate τ = evalAt Y Q := by
  obtain ⟨σ, hσ⟩ := Complex.exists_ringEquiv_apply_eq (algebraMap _ ℂ) τ.toRingHom
  obtain ⟨Q, hQ⟩ := S.exists_conjugate σ
  obtain ⟨Y, hY⟩ := exists_isGaloisMatrix hQ N
  exact ⟨σ, Q, Y, hY, MonoidHom.ext fun f ↦ (hσ _).symm.trans (hY f f.2)⟩

/-- An embedding is the inclusion if and only if it fixes the values at `P`. -/
theorem eq_val_iff {τ : S.levelField N →ₐ[ℚ] ℂ} : τ = val _ ↔ S.levelConjugate τ = evalAt 1 S.P :=
  ⟨congrArg _, fun fixes ↦ adjoin_algHom_ext ℚ (by rintro _ ⟨f, rfl⟩; exact congr($fixes f))⟩

/-- The number field `K = ℚ(λ P)` inside `ℂ`, with `λ` the Legendre modular function. It contains
`j P`, and the `abc` inequality is applied to its generator. -/
noncomputable def lambdaField : IntermediateField ℚ ℂ := ℚ⟮modularLambda S.P⟯

/-- In even level `N` the field of `P` on `Y(N)` contains `K`, since `12 ^ 12 λ` is defined over
`ℤ`. -/
theorem lambdaField_le (even : 2 ∣ N) : S.lambdaField ≤ S.levelField N := by
  obtain ⟨f, hf, f_eq⟩ := exists_apply_eq_mul_modularLambda even
  have mem : f 1 S.P ∈ S.levelField N := (S.value ⟨f, hf⟩).2
  have lam_eq : modularLambda S.P = f 1 S.P / (12 ^ 12 : ℕ) := by simp [f_eq, -Nat.reducePow]
  rw [lambdaField, adjoin_simple_le_iff, lam_eq]
  exact div_mem mem (_root_.natCast_mem ..)

end Level

instance : NumberField S.lambdaField where
  to_finiteDimensional := .of_injective (inclusion (S.lambdaField_le dvd_rfl)).toLinearMap
    (inclusion_injective (S.lambdaField_le dvd_rfl))

/-- The field `K = ℚ(λ P)` has degree at most `16` times the number of conjugates of `j P`. -/
theorem finrank_le : finrank ℚ S.lambdaField ≤ 16 * S.conjugates.card := by
  grw [finrank_le_of_le_right (S.lambdaField_le dvd_rfl), (S.finrank_levelField_le 2).2, mul_comm]
  rfl

/-- The value `λ P` as an element of `K`, which it generates over `ℚ`. -/
noncomputable def lambda : S.lambdaField := AdjoinSimple.gen ℚ _

/-- The inclusion of `K` in `ℂ` sends the generator to `λ P`. -/
theorem map_lambda : algebraMap _ ℂ S.lambda = modularLambda S.P := rfl

/-- The Legendre curve `y² = x (x - 1) (x - λ P)` has the `j`-invariant `j P`. -/
theorem map_legendreJ_lambda : algebraMap _ ℂ (legendreJ S.lambda) = jInvariant S.P := by
  rw [map_legendreJ, S.map_lambda, legendreJ_modularLambda]

/-- The value `λ P` is neither `0` nor `1`. -/
theorem lambda_ne : S.lambda ≠ 0 ∧ S.lambda ≠ 1 := by
  simpa only [sub_ne_zero, ← Subtype.coe_ne_coe] using! modularLambda_ne_zero S.P

/-! ### Conjugates with a small isogeny to `P` -/

/-- The absolute value of the determinant of the generating isogeny. It is the degree of the cyclic
isogeny from `Q` to `P` if these points are isogenous. -/
noncomputable def isogenyDegree : ℕ := (S.isogenyGenerator Q).det.natAbs

/-- The conjugate `Q` has a *small isogeny*: it is isogenous to `P` by a cyclic isogeny of degree at
most `p ^ 2`. The primes of these degrees are counted as bad. The reason for the threshold:
the auxiliary function of `Intersection` has deep zeros at the points isogenous to `Q` in degree up
to `T ≤ √p`. A cyclic isogeny of degree `d` from `Q` to `P` can make `P` a zero too, of order at
most `O(1 + √(T ^ 3 / d))` times the order of the poles, and this is bounded for
`d > p ^ 2 ≥ T ^ 4`. -/
structure HasSmallIsogeny : Prop where
  /-- The generating isogeny is an isogeny, so it is the cyclic isogeny from `Q` to `P`. -/
  isIsogeny : S.IsIsogenous Q
  le_sq : S.isogenyDegree Q ≤ p ^ 2

/-- The number `s` of the conjugates that are isogenous to `P` in degree at most `p ^ 2`. -/
noncomputable def smallIsogenyCount : ℕ := Finset.card {Q | S.HasSmallIsogeny Q}

section Degree

variable {S Q} {Q' : S.conjugates}

/-- If an isogeny of degree `d` leads from the conjugate `Q` to `P`, then so does a cyclic one, and
`d` is a square times its degree. -/
theorem exists_eq_sq_mul_isogenyDegree {d : ℕ}
    (link : IsIsogenousInDegree d (jInvariant Q) (jInvariant S.P)) :
    S.IsIsogenous Q ∧ ∃ k, d = k ^ 2 * S.isogenyDegree Q := by
  obtain ⟨Y, hY, det_Y⟩ := link rfl rfl
  obtain ⟨k, rfl⟩ := S.generatesIsogenies Q Y hY
  exact ⟨(S.generatesIsogenies Q).isIsogeny hY, k.natAbs,
    by simpa [isogenyDegree, Int.natAbs_mul, -zsmul_eq_mul] using congrArg Int.natAbs det_Y.symm⟩

/-- A cyclic isogeny that is singular modulo `p` has degree at least `p`. -/
theorem le_isogenyDegree (isogeny : S.IsIsogenous Q)
    (singular : (reduce p (S.isogenyGenerator Q)).det = 0) : p ≤ S.isogenyDegree Q := by
  rw [det_reduce, ZMod.intCast_zmod_eq_zero_iff_dvd] at singular
  exact Int.natAbs_le_of_dvd_ne_zero singular isogeny.1.ne'

/-- An isogeny of square degree leads from a conjugate to no other, since `P` is central. -/
theorem eq_of_isIsogenousInDegree_sq {a : ℤ}
    (link : IsIsogenousInDegree (a ^ 2) (jInvariant Q) (jInvariant Q')) : Q = Q' := by
  obtain ⟨σ, hσ⟩ := S.isConjugate Q
  obtain ⟨ρ, hρ⟩ := S.isConjugate Q'
  refine Subtype.ext (S.jInvariant_injOn Q.2 Q'.2 ?_)
  rw [← hσ, ← hρ] at link ⊢
  exact (S.isCentral.map_eq_map link).symm

/-- An isogeny between two conjugates has the degree of an isogeny from some conjugate to `P`: apply
an automorphism of `ℂ` that carries its target to `P`. -/
theorem exists_isIsogenousInDegree {d : ℤ}
    (link : IsIsogenousInDegree d (jInvariant Q) (jInvariant Q')) :
    ∃ R : S.conjugates, IsIsogenousInDegree d (jInvariant R) (jInvariant S.P) := by
  obtain ⟨σ, hσ⟩ := S.isConjugate Q
  obtain ⟨ρ, hρ⟩ := S.isConjugate Q'
  obtain ⟨R, hR⟩ := S.exists_conjugate (σ.trans ρ.symm)
  exact ⟨R, by simpa [← hσ, ← hρ, ← hR] using link.map ρ.symm⟩

end Degree

open Finset in
/-- **Few conjugates are isogenous to `P` in small degree.** Let every `d ≤ p ^ 2` have at most `T`
divisors. Then the number `s` of the conjugates that are isogenous to `P` in degree at most `p ^ 2`
has `s ^ 8 ≤ T ^ 32 n`, where `n` is the number of all conjugates. `Serre.Main` has
`T = p ^ (1 / 56)` and `n ≤ p ^ (1 / 4)`, so `s ≤ p ^ (23 / 224)`, a power of `p` below
`p ^ (1 / 8)`. -/
theorem smallIsogenyCount_pow_le {T : ℝ} (hT : ∀ d ≤ p ^ 2, #d.divisors ≤ T) :
    S.smallIsogenyCount ^ 8 ≤ T ^ 32 * #S.conjugates := by
  -- The isogeny degrees form a group modulo squares, of order at most `n`. Most members of such a
  -- group have many prime factors, hence more than `T` divisors. The set `s` holds the conjugates
  -- that are isogenous to `P`.
  let s : Finset S.conjugates := {Q | S.IsIsogenous Q}
  let d := S.isogenyDegree
  have ne_zero (Q) (hQ : Q ∈ s) : d Q ≠ 0 := Int.natAbs_ne_zero.2 ((mem_filter_univ Q).1 hQ).1.ne'
  -- Through `P`, two members of `s` are isogenous in the product of their degrees.
  have link {Q Q'} (hQ : Q ∈ s) (hQ' : Q' ∈ s) :
      IsIsogenousInDegree (d Q * d Q' : ℕ) (jInvariant Q) (jInvariant Q') := by
    rw [mem_filter_univ] at hQ hQ'
    simpa [d, isogenyDegree, abs_of_pos hQ.1, abs_of_pos hQ'.1] using
      hQ.isIsogenousInDegree.trans hQ'.isIsogenousInDegree.symm
  have closed (Q) (hQ : Q ∈ s) (Q') (hQ' : Q' ∈ s) : ∃ R ∈ s, IsSquare (d Q * d Q' * d R) := by
    obtain ⟨R, hR⟩ := exists_isIsogenousInDegree (link hQ hQ')
    obtain ⟨isogeny, k, eq⟩ := exists_eq_sq_mul_isogenyDegree hR
    exact ⟨R, (mem_filter_univ R).2 isogeny, k * d R, by grind⟩
  have distinct (Q) (hQ : Q ∈ s) (Q') (hQ' : Q' ∈ s) : IsSquare (d Q * d Q') → Q = Q' :=
    fun ⟨a, ha⟩ ↦ eq_of_isIsogenousInDegree_sq (a := a) (by simpa [ha, sq] using link hQ hQ')
  calc (S.smallIsogenyCount : ℝ) ^ 8 ≤ T ^ 32 * #s :=
        card_pow_le_of_card_divisors_le (monotone_filter_right _ fun _ _ ↦ (·.isIsogeny)) ne_zero
          closed distinct fun Q hQ ↦ hT _ ((mem_filter_univ Q).1 hQ).le_sq
    _ ≤ _ := by grw [card_le_univ s, Fintype.card_coe]

/-! ### The bad primes and the reference height -/

/-- The *pole modulus*: a chosen nonzero integer that is divisible by every prime below a pole of
`j P`, that is a prime of `K` of potentially multiplicative reduction, and has logarithm
`O([K : ℚ] (h(j P) + log p) / p)`; see `poleModulus_spec`. -/
noncomputable def poleModulus : ℕ :=
  (exists_jInvariant_integral_away_log_le S.map_legendreJ_lambda S.not_ker_det_le).choose

/-- The pole modulus is not zero, `j P` is integral at every valuation ring of `ℂ` in which it is a
unit, and its logarithm is at most `([K : ℚ] / p) (3 h(j P) + 14 log p + 76)`. The factor `1 / p`
comes from the small image. The model is the Tate curve: if the image has order prime to `p`, then
`p` divides the order of each pole of `j P`. In general one number of height `3 h(j P) + O(log p)`
vanishes to order at least `p` at all poles (`Lib.Modular.Galois.FewPoles`). -/
theorem poleModulus_spec : S.poleModulus ≠ 0 ∧
    (∀ O : ValuationSubring ℂ, O.valuation S.poleModulus = 1 → jInvariant S.P ∈ O) ∧
    log S.poleModulus ≤ finrank ℚ S.lambdaField / p *
    (3 * absLogHeight₁ (jInvariant S.P) + (14 * log p + 76)) :=
  (exists_jInvariant_integral_away_log_le S.map_legendreJ_lambda S.not_ker_det_le).choose_spec

/-- The *bad modulus* `M`: the product of `12 p`, a multiple of the primes below the poles of `j P`
(`poleModulus`), and the degrees, up to `p ^ 2`, of the cyclic isogenies from conjugates to
`P`. Its prime factors are the *bad* primes, a valuation ring of `ℂ` is *good* if `M` is a unit in
it, and congruences of points are taken on the modular curve `Y(M)`. -/
noncomputable def badModulus : ℕ :=
  12 * p * S.poleModulus * ∏ Q with S.HasSmallIsogeny Q, S.isogenyDegree Q

instance : NeZero S.badModulus := ⟨by
  simpa [badModulus, S.poleModulus_spec.1, NeZero.ne p, Finset.prod_eq_zero_iff, isogenyDegree]
    using fun _ _ (hQ : S.HasSmallIsogeny _) ↦ hQ.isIsogeny.1.ne'⟩

theorem mul_dvd_badModulus : 12 * p ∣ S.badModulus := (dvd_mul_right ..).mul_right _

theorem two_dvd_badModulus : 2 ∣ S.badModulus := .trans (by omega) S.mul_dvd_badModulus

theorem dvd_badModulus : p ∣ S.badModulus := dvd_of_mul_left_dvd S.mul_dvd_badModulus

/-- Four times the degree of a small isogeny divides the bad modulus. -/
theorem HasSmallIsogeny.dvd_badModulus {S : SmallImagePoint p} {Q} (hQ : S.HasSmallIsogeny Q) :
    4 * S.isogenyDegree Q ∣ S.badModulus :=
  mul_dvd_mul ⟨3 * p * S.poleModulus, by ring⟩ (Finset.dvd_prod_of_mem _ (by simpa))

section Good

variable {O : ValuationSubring ℂ} (unit : O.valuation S.badModulus = 1)
include unit

/-- Where the bad modulus `M` is a unit, so is `6 M`. -/
theorem valuation_six_mul_badModulus : O.valuation (6 * S.badModulus) = 1 := by
  have six_dvd : 6 ∣ S.badModulus := .trans (by omega) S.mul_dvd_badModulus
  simpa [unit] using O.valuation.map_natCast_eq_one_of_dvd six_dvd unit

/-- Where the bad modulus is a unit, so is its divisor `12`. -/
theorem valuation_twelve : O.valuation 12 = 1 :=
  O.valuation.map_natCast_eq_one_of_dvd (dvd_of_mul_right_dvd S.mul_dvd_badModulus) unit

/-- The invariant `j P` is integral where the bad modulus is a unit. -/
theorem jInvariant_mem : jInvariant S.P ∈ O :=
  S.poleModulus_spec.2.1 O
    (O.valuation.map_natCast_eq_one_of_dvd ((dvd_mul_left ..).mul_right _) unit)

/-- The invariants of the conjugates are integral where the bad modulus is a unit. -/
theorem jInvariant_conjugate_mem : jInvariant Q ∈ O := by
  obtain ⟨σ, hσ⟩ := S.isConjugate Q
  exact hσ ▸ S.jInvariant_mem (O := O.comap σ)
    ((O.valuation_comap_eq_one_iff _).2 (by simpa))

end Good

/-- The *reference height* `H = h(j P) + (1 + log p) ^ 5 + log M`, with `h` the absolute logarithmic
height and `M` the bad modulus. The heights of the auxiliary numbers are bounded by multiples of
`H`: the term `log M` pays for their denominators at the bad primes, and `(1 + log p) ^ 5` for the
size of the auxiliary function at the complex places. -/
noncomputable def referenceHeight : ℝ :=
  absLogHeight₁ (jInvariant S.P) + (1 + log p) ^ 5 + log S.badModulus

theorem referenceHeight_nonneg : 0 ≤ S.referenceHeight := by
  unfold referenceHeight
  positivity [absLogHeight₁_nonneg (jInvariant S.P)]

/-- **The size of the bad modulus.** The product `M` of `12 p`, the pole modulus and the small
isogeny degrees has `log M ≤ 12 (1 + s) (1 + log p) + 79 ([K : ℚ] / p) H`. Here `K = ℚ(λ P)`, `H` is
the reference height, and `s` counts the conjugates isogenous to `P` in degree at most
`p ^ 2`. The constants are crude. -/
theorem log_badModulus_le : log S.badModulus ≤ 12 * (1 + S.smallIsogenyCount) * (1 + log p) +
    finrank ℚ S.lambdaField / p * (79 * S.referenceHeight) := by
  -- Each of the `s` degrees is at most `p ^ 2`. For the poles, `3 h + 14 log p + 76 ≤ 79 H`.
  obtain ⟨pole_ne, -, log_pole_le⟩ := S.poleModulus_spec
  have le : S.badModulus ≤ 12 * p * S.poleModulus * (p ^ 2) ^ S.smallIsogenyCount :=
    Nat.mul_le_mul_left _ <| Finset.prod_le_pow_card _ _ _ fun Q hQ ↦
      (Finset.mem_filter.1 hQ).2.le_sq
  have log_nonneg := log_natCast_nonneg p
  have height_le : 3 * absLogHeight₁ (jInvariant S.P) + (14 * log p + 76) ≤
      79 * S.referenceHeight := by
    grw [referenceHeight, ← le_self_pow₀ (n := 5) (by linarith) (by simp)]
    linarith [absLogHeight₁_nonneg (jInvariant S.P), log_natCast_nonneg S.badModulus]
  set s := S.smallIsogenyCount
  calc log S.badModulus ≤ log (12 * p * S.poleModulus * (p ^ 2) ^ s : ℕ) :=
        log_le_log (mod_cast NeZero.pos _) (mod_cast le)
    _ = log 12 + (1 + 2 * s) * log p + log S.poleModulus := by
        simp [log_mul, pole_ne, NeZero.ne p]
        ring
    _ ≤ _ := by
        -- Here `12 + (1 + 2 s) log p ≤ 12 (1 + s) (1 + log p)`.
        grw [log_pole_le, height_le, log_le_self (x := 12) (by norm_num)]
        nlinarith [s.cast_nonneg (α := ℝ)]

/-! ### Points with the reduction of `P`

Two points of `Y(M)` have the same reduction at a valuation ring `O` of `ℂ` (`IsCongruent`) if all
modular functions over `ℤ` of level `M` take congruent values at them. `Intersection` bounds the
congruences of `P` with the points defined here; `Frobenius` and `RootDiscriminant` produce such
congruences, through the last theorem below. -/

/-- The matrix `X` is a *congruent isogeny* from the conjugate `Q`, and `R = X Q` is a *congruent
image*: in a picture, `Q → R ≡ P`. The point `R` has the same reduction as `P` at the valuation ring
`O`, but another `λ`. Moreover `X` acts on the `M`-torsion, for the bad modulus `M`, as some
automorphism of `ℂ` does that carries `Q` to `P`; this confines `X mod p` to few hyperplanes
(`exists_carriesLine_mem`).

The model is Frobenius. Let `j P` be rational, take `Q = P`, and let `O` lie above a prime `l ∤ M`.
Some isogeny `X` of degree `l` from `P` reduces to the Frobenius morphism. Its target has the
reduction of `P`, and it acts on the `M`-torsion as a Frobenius element of the Galois group does.
For `det X = 1` the point `R` of `Y(M)` is a level conjugate of `P`; inertia gives these. -/
structure IsCongruentIsogeny (O : ValuationSubring ℂ) (X : MatInt) (R : ℍ) : Prop where
  isIsogeny : IsIsogeny X Q R
  /-- With the standard level structures, `R` and `P` are points of `Y(M)` with the same
  reduction. -/
  isCongruent : IsCongruent O S.badModulus (1, R) (1, S.P)
  ne : modularLambda R ≠ modularLambda S.P
  /-- Some automorphism of `ℂ` carries the curve `Q` to `P` and acts on the `M`-torsion by `X`. -/
  exists_isGaloisMatrix : ∃ σ, IsGaloisMatrix σ Q S.P (reduce S.badModulus X)

/-- The *congruent differences* of degree at most `d`: the numbers `λ P - λ R ≠ 0`, where `R` has
the reduction of `P` at `O` and is the image of a conjugate of `P` under an isogeny of degree at
most `d` (`IsCongruentIsogeny`). Their valuations measure how close the `R` are to `P`. -/
noncomputable def congruentDifferences (d : ℕ) (O : ValuationSubring ℂ) : Set ℂ :=
  (modularLambda S.P - modularLambda ·) '' {R | ∃ Q X, S.IsCongruentIsogeny Q O X R ∧ X.det ≤ d}

/-- In the valuation ring `O`, the number `c` *divides a product* of distinct members of `Y`.
`Frobenius` and `RootDiscriminant` show this for primes and for the different, with the congruent
differences for `Y`, and `Intersection` bounds such `c`. -/
def _root_.ValuationSubring.DividesProd (O : ValuationSubring ℂ) (c : ℂ) (Y : Set ℂ) : Prop :=
  ∃ s : Finset ℂ, ↑s ⊆ Y ∧ ∏ y ∈ s, O.valuation y ≤ O.valuation c

/-- The point `x` of `Y(M)`, given by its evaluation (`evalAt`), is an *isogenous image* of degree
at most `d`: it is `(B Y, B Q)` for a level conjugate `(Y, Q)` of `P` and an isogeny `B` of degree
at most `d`. In the applications `B` is `1` or a Hecke matrix of prime degree. -/
inductive IsIsogenousImage (d : ℕ) : (arithmeticForms S.badModulus 0 →* ℂ) → Prop
  | intro {σ} {Q : S.conjugates} {Y B z} (hY : IsGaloisMatrix σ S.P Q Y) (hB : IsIsogeny B Q z)
    (le : B.det ≤ d) : IsIsogenousImage d (evalAt (reduce _ B * Y) z)

/-- The level conjugates are isogenous images, under the identity. -/
theorem isIsogenousImage_levelConjugate {d : ℕ} (hd : 1 ≤ d) (τ) :
    S.IsIsogenousImage d (S.levelConjugate τ) := by
  obtain ⟨σ, Q, Y, hY, conj⟩ := S.exists_isGaloisMatrix_of_embedding τ
  simpa [conj] using IsIsogenousImage.intro hY (.refl _) (by simpa)

variable {S} {O : ValuationSubring ℂ} {d : ℕ} (unit : O.valuation S.badModulus = 1)
include unit

/-- Where the bad modulus is a unit, the values at an isogenous image are integral. -/
theorem IsIsogenousImage.apply_mem {x} (image : S.IsIsogenousImage d x) (f) : x f ∈ O :=
  have ⟨_, isogeny, _⟩ := image
  f.2.apply_mem _ (isogeny.jInvariant_mem (S.jInvariant_conjugate_mem _ unit))

/-- **A congruent point gives a congruent difference.** Let the bad modulus `M` be a unit of `O`.
Let the point `x` of `Y(M)` be the image of a level conjugate of `P` under an isogeny of degree
at most `d`. Suppose that it has the reduction of `P` but is not `P`. Then it can be written
`(1, R)`, and `λ P - λ R` lies in `congruentDifferences d O`; in particular `λ R ≠ λ P`. -/
theorem exists_mem_congruentDifferences {x} (image : S.IsIsogenousImage d x)
    (near : ∀ f, O.valuation (x f - evalAt 1 S.P f) < 1) (ne : x ≠ evalAt 1 S.P) :
    ∃ R, modularLambda S.P - modularLambda R ∈ S.congruentDifferences d O ∧ x = evalAt 1 R := by
  -- Let the point be `(A, z)`, with `A = B Y`. Being congruent to `P`, it has `det A = 1`.
  obtain @⟨σ, Q, Y, B, z, hY, hB, le⟩ := image
  set A := reduce _ B * Y
  replace near : IsCongruent O S.badModulus (A, z) (1, S.P) := fun f hf ↦ near ⟨f, hf⟩
  have det_eq : A.det = 1 := (near.det_eq unit).trans det_one
  -- Lift the inverse of `A` to `g ∈ SL₂(ℤ)`, and take `R = g z`. Then `g B` is inverse to `Y`.
  obtain ⟨g, hg⟩ := exists_coe_eq (⟨A, det_eq⟩ : SL(2, _))⁻¹
  have cancel : reduce _ g * A = 1 := congr($(eq_inv_iff_mul_eq_one.1 hg).1)
  have inverse : Y * reduce _ (g * B) = 1 := by rw [mul_eq_one_comm, map_mul, mul_assoc, cancel]
  have same : evalAt A z = evalAt 1 (g • z) := by rw [← cancel, evalAt_smul]
  have congruent : IsCongruent O S.badModulus (1, g • z) (1, S.P) := cancel ▸ near.smul g
  -- If `λ R = λ P`, then `R = P` on `Y(M)` by rigidity.
  have lambda_ne : modularLambda (g • z) ≠ modularLambda S.P := fun eq ↦ ne <| by
    obtain ⟨γ, hγ, smul_eq⟩ : ∃ γ ∈ Γ(S.badModulus), γ • g • z = S.P :=
      congruent.exists_smul_eq_of_modularLambda_eq S.two_dvd_badModulus
        (S.valuation_six_mul_badModulus unit) (S.jInvariant_mem unit) eq
    rw [same, ← evalAt_smul γ, mem_Gamma_iff_reduce.1 hγ, one_mul, smul_eq]
  have image : S.IsCongruentIsogeny Q O (g * B) (g • z) :=
    { isIsogeny := (isIsogeny_coe_iff.2 rfl).mul hB
      isCongruent := congruent
      ne := lambda_ne
      exists_isGaloisMatrix := ⟨σ.symm, hY.symm inverse⟩ }
  exact ⟨g • z, ⟨_, ⟨Q, g * B, image, by simpa⟩, rfl⟩, same⟩

/-- **Isolating `P` in a linear congruence.** Let the bad modulus `M`, the level at which
congruences are read, be a unit of the valuation ring `O`. Take finitely many points `x i` of
`Y(M)`. Let each be the image of a level conjugate of `P` under an isogeny of degree at most `d`,
and let only the one with the index `i₀` be `P` itself. Suppose that `r` divides `∑ c i * f (x i)`
in `O` for all modular functions `f` over `ℤ`, where `c i₀ ≠ 0`. Then `r / c i₀` divides a product
of distinct members of `congruentDifferences d O`. -/
theorem dividesProd_of_sum_le {ι : Type} [Fintype ι] {x : ι → _}
    (images : ∀ i, S.IsIsogenousImage d (x i)) {i₀ : ι} (eq_iff : ∀ i, i = i₀ ↔ x i = evalAt 1 S.P)
    {c : ι → ℂ} (ne : c i₀ ≠ 0) {r}
    (sum_le : ∀ f, O.valuation (∑ i, c i * x i f) ≤ O.valuation r) :
    O.DividesProd (r / c i₀) (S.congruentDifferences d O) := by
  -- As in Lagrange interpolation, the bound also holds for polynomials over `O` in modular
  -- functions. Take a product with a factor that vanishes at `x`, for each point `x ≠ P`. If `x` is
  -- not congruent to `P`, the factor is `g - g(x)` with `g(P) - g(x)` a unit. Otherwise it is
  -- `λ - λ(x)`, and `λ P - λ(x)` is a congruent difference. Only the term of `P` remains.
  -- The function `f₀ = u λ`, for a unit `u`, is defined over `ℤ`. At the other points with the
  -- reduction of `P` the function `λ P - λ` takes values among the congruent differences.
  have base : x i₀ = evalAt 1 S.P := (eq_iff i₀).1 rfl
  let u : ℂ := 12 ^ 12
  have u_unit : O.valuation u = 1 := by rw [map_pow, S.valuation_twelve unit, one_pow]
  obtain ⟨f₀, f₀_eq⟩ : ∃ f₀ : arithmeticForms S.badModulus 0,
      ∀ τ, evalAt 1 τ f₀ = u * modularLambda τ := by
    simpa using exists_apply_eq_mul_modularLambda S.two_dvd_badModulus
  have covers (i) (ne : i ≠ i₀) (near : ∀ f, O.valuation (x i f - x i₀ f) < 1) :
      ∃ y ∈ S.congruentDifferences d O, x i₀ f₀ - x i f₀ = u * y := by
    obtain ⟨R, mem, same : x i = evalAt 1 R⟩ :=
      exists_mem_congruentDifferences unit (images i) (by rwa [← base]) (mt (eq_iff i).2 ne)
    exact ⟨_, mem, by rw [base, same, f₀_eq, f₀_eq, mul_sub]⟩
  have integral (i f) : O.valuation (x i f) ≤ 1 :=
    O.valuation_le_one ⟨_, (images i).apply_mem unit f⟩
  -- Interpolation isolates the evaluation at `P`. Cancel the unit `u`, and divide by `c i₀`.
  obtain ⟨s, subset, le : O.valuation (c i₀) * ∏ y ∈ s, O.valuation (u * y) ≤ O.valuation r⟩ :=
    O.valuation.exists_map_mul_prod_sub_le integral sum_le i₀ covers
  refine ⟨s, subset, ?_⟩
  rw [map_div₀, le_div_iff₀' (by simpa [zero_lt_iff])]
  simpa [u_unit] using le

end SmallImagePoint

end Serre
