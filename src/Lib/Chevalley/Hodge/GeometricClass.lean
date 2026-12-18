import Lib.Chevalley.Hodge.BigCellComplement

/-!
# The class of `μ` over products of local rings

Let `H` be a minuscule Chevalley lattice: a split semisimple Lie algebra over `ℤ` with a minuscule
cocharacter `μ`. The rings have *large characteristic*: the positive integers up to a bound
depending on `H` are units. Membership in the stabiliser of the conjugacy class of `μ`
(`conjClassStabilizer`) can be tested factor by factor in a product of local rings with infinite
residue fields, by translating into the big cell (`mem_conjClassStabilizer_pi`).
`Lib.Padic.Period.Wach` uses this together with the descent to subrings (`exists_map_eq_smul`).

Reference: Demazure, Grothendieck, SGA 3, Exposé XXIV, Théorème 1.3.
-/

open Matrix GeneralLinearGroup ChevalleyLattice

namespace MinusculeChevalleyLattice

variable {n d : ℕ} {H : MinusculeChevalleyLattice n d} {R S : Type} [CommRing R] [CommRing S]

/-- In large characteristic, an automorphism in the big cell, where the Hasse invariant is a unit,
preserves the class of `μ`: it is a product of two translations and an element of the Levi
subgroup. -/
theorem mem_conjClassStabilizer_of_isUnit (good : H.IsLargeCharacteristic R) {g}
    (hg : g ∈ H.autGroup R) (unit : IsUnit (H.hasseInvariant g.1)) :
    g ∈ H.conjClassStabilizer R := by
  obtain ⟨y, q, lower, rfl⟩ := exists_opposite_translation_mul_eq good hg unit
  obtain ⟨z, m, levi, rfl⟩ := exists_translation_mul_eq good lower
  exact mul_mem H.opposite.translation_mem_classStabilizer
    (mul_mem translation_mem_classStabilizer (gradedAut_le_classStabilizer levi))

/-- Membership in the stabiliser of the class of `μ` descends to the subring `R[1 / τ]`. Let the
ring `R` of large characteristic embed in a ring `B` in which `τ ∈ R` is a unit. Let `Y` be a matrix
over `R` such that the quotient `Y / τ` lies in the stabiliser over `B`. Then `Y / τ` lies in the
stabiliser over each `R`-algebra in which `τ` is a unit. -/
theorem exists_map_eq_smul (good : H.IsLargeCharacteristic R) {B : Type} [CommRing B] {j : R →+* B}
    (injective : Function.Injective j) {τ : R} (unit : IsUnit (j τ)) {U : GL _ B}
    (hU : U ∈ H.conjClassStabilizer B) {Y : Matrix _ _ R} (eq : Y.map j = j τ • U.1)
    {f : R →+* S} (unit' : IsUnit (f τ)) :
    ∃ Z ∈ H.conjClassStabilizer S, Y.map f = f τ • Z.1 := by
  -- The ring `R[1 / τ]` embeds in `B` by a map `J`, and maps to `S` by a map `F`.
  let e := algebraMap R (Localization.Away τ)
  let J : Localization.Away τ →+* B := IsLocalization.Away.lift τ unit
  let F : Localization.Away τ →+* S := IsLocalization.Away.lift τ unit'
  have embeds : Function.Injective J := (IsLocalization.lift_injective_iff _).2 fun x y ↦
    ⟨fun eq ↦ by simpa [J] using congr(J $eq), fun eq ↦ congrArg e (injective eq)⟩
  -- The matrix `W = Y / τ` lies over it, and `J` maps `W` to `U`.
  let W (k l) := IsLocalization.mk' (Localization.Away τ) (Y k l) ⟨τ, Submonoid.mem_powers τ⟩
  have entry (k l) : J (W k l) = U.1 k l := (IsLocalization.lift_mk'_spec ..).2 congr($eq k l)
  -- So `W` is an element `g` of the stabiliser. Take its image under `F`.
  obtain ⟨g, keeps : g ∈ H.conjClassStabilizer _, rfl : g.map J = U⟩ :=
    ((good.map e).mem_map_classStabilizer_iff embeds hU).2 fun k l ↦ ⟨_, entry k l⟩
  have value (k l) : f (Y k l) = f τ * F (g.1 k l) :=
    (IsLocalization.lift_mk'_spec ..).1 (congrArg F (embeds (entry k l)))
  exact ⟨g.map F, map_mem_classStabilizer F keeps, Matrix.ext value⟩

variable {ι : Type} {A : ι → Type} [∀ i, CommRing (A i)] [∀ i, IsLocalRing (A i)]
  [∀ i, Infinite (IsLocalRing.ResidueField (A i))]

/-- Let a product of local rings with infinite residue fields have large characteristic. A matrix
over it lies in the stabiliser of the class of `μ` if each of its components does. -/
theorem mem_conjClassStabilizer_pi (good : H.IsLargeCharacteristic (∀ i, A i)) {g}
    (mem : ∀ i, GeneralLinearGroup.piEquiv A g i ∈ H.conjClassStabilizer (A i)) :
    g ∈ H.conjClassStabilizer (∀ i, A i) := by
  -- The matrix `g` preserves the bracket, as it does so in each factor.
  let π := Pi.evalRingHom A
  have bracket (x i) : (g.1 * H.ad _ x).map (π i) = (H.ad _ (g.1 *ᵥ x) * g.1).map (π i) := by
    rw [Matrix.map_mul, Matrix.map_mul, H.map_ad, H.map_ad, RingHom.comp_mulVec]
    exact (mem i).1 _
  have hg : g ∈ H.autGroup _ := fun x ↦ piRingEquiv.injective (funext (bracket x))
  -- In each factor a translation moves `g` into the big cell. These glue to a translation `t`.
  choose z cell using fun i ↦
    exists_isUnit_hasseInvariant_mul_translation (good.map (π i)) (mem i)
  let t := H.opposite.translation (Function.swap z)
  have unit : IsUnit (H.hasseInvariant (g * t).1) := Pi.isUnit_iff.2 fun i ↦ by
    change IsUnit (π i (H.hasseInvariant _))
    rw [← map_hasseInvariant, ← val_map_apply, map_mul, H.opposite.map_translation good]
    exact cell i
  -- Both `t` and `g t` keep the class of `μ`, hence so does `g`.
  have ht : t ∈ H.conjClassStabilizer _ :=
    H.opposite.translation_mem_classStabilizer
  have hgt : g * t ∈ H.conjClassStabilizer _ :=
    mem_conjClassStabilizer_of_isUnit good (mul_mem hg ht.1) unit
  rwa [mul_mem_cancel_right ht] at hgt

end MinusculeChevalleyLattice
