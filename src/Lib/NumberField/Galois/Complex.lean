import Lib.LinearAlgebra.BaseChange.Basic
import Lib.Hermitian.Adele.ProfiniteInt
import Lib.Field.Automorphism.Complex

/-!
# Galois theory for the automorphisms of `ℂ`

This file carries Galois theory over to the group `Aut(ℂ/k)` of all field automorphisms of `ℂ` that
fix a number field `k`, so that this group can serve in place of the absolute Galois group of `k`.
The fixed field of a subgroup of finite index is a finite extension of `k`, which is Galois if the
subgroup is normal.

The last section defines the cyclotomic character `ProfiniteInt.cyclotomic : Aut ℂ → ℤ̂`, which
gives the action on all roots of unity (`map_eq_pow_cyclotomic`). The file is used wherever `Aut ℂ`
acts: on modular curves and theta functions, and on Galois orbits in Shimura varieties.
-/

open Complex Module

noncomputable section

/-! ### Number fields in `ℂ` -/

/-- Some positive power of an automorphism of `ℂ` fixes a given number field `k ⊆ ℂ` pointwise,
because `Aut(ℂ/k)` has finite index. -/
theorem RingEquiv.exists_pow_mem_fixingSubgroup (g : ℂ ≃+* ℂ) (k : IntermediateField ℚ ℂ)
    [NumberField k] : ∃ n > 0, g ^ n ∈ fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ) := by
  obtain ⟨n, pos, -, fixes⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (k.finrank_eq_index_fixingSubgroup (ℂ ≃+* ℂ) ▸ finrank_pos.ne') g
  exact ⟨n, pos, fixes⟩

/-! ### Subgroups of finite index -/

section FiniteIndex

open IntermediateField

variable {k : Type*} [Field k] [Algebra k ℂ] (H : Subgroup (ℂ ≃ₐ[k] ℂ)) [H.FiniteIndex]

instance : FiniteDimensional k (fixedField H) := finiteDimensional_fixedPoints H

/-- The fixed field of a normal subgroup of finite index of `Aut(ℂ/k)` is Galois over `k`. -/
instance IntermediateField.isGalois_fixedField_of_finiteIndex [H.Normal] :
    IsGalois k (fixedField H) := by
  refine .of_fixedField_eq_bot k _ (eq_bot_iff.2 fun x fixed => ?_)
  obtain ⟨a, ha⟩ :=
    IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv (F := k) (a := x.val) fun σ =>
    congrArg Subtype.val <| fixed
      ⟨MulSemiringAction.toAlgEquiv k (FixedPoints.subalgebra k ℂ H) (σ : Gal(ℂ/k) ⧸ H), trivial⟩
  exact ⟨a, Subtype.ext ha⟩

end FiniteIndex

/-! ### The cyclotomic character -/

namespace ProfiniteInt

variable {N : ℕ} [NeZero N] {ζ : ℂ}

/-- The cyclotomic character `Aut ℂ → ℤ̂`, the product of the `l`-adic cyclotomic characters over
all primes `l`. It satisfies `σ ζ = ζ ^ cyclotomic σ` for every root of unity `ζ`. -/
def cyclotomic : (ℂ ≃+* ℂ) →* ProfiniteInt :=
  MonoidHom.pi fun l : Nat.Primes ↦ (Units.coeHom ℤ_[l]).comp (cyclotomicCharacter ℂ l)

/-- An automorphism `σ` of `ℂ` raises every `N`-th root of unity to the power `cyclotomic σ` modulo
`N`. -/
theorem map_eq_pow_cyclotomic (σ : ℂ ≃+* ℂ) (hζ : ζ ^ N = 1) :
    σ ζ = ζ ^ (reduce N (cyclotomic σ)).val := by
  -- `σ` raises all `N`-th roots of unity to one power `m`. On the `q`-th roots of unity, for
  -- `q ∣ N`, the exponent may be reduced modulo `q`.
  obtain ⟨m, map_eq⟩ : ∃ m : ℕ, ∀ t ∈ rootsOfUnity N ℂ, σ t = t ^ m :=
    ⟨_, fun _ ↦ modularCyclotomicCharacter.spec ℂ (card_rootsOfUnity N) σ⟩
  have spec {q} (dvd : q ∣ N) : ∀ t ∈ rootsOfUnity q ℂ, σ t = t ^ (m : ZMod q).val := fun t ht ↦ by
    rw [map_eq t (rootsOfUnity_le_of_dvd dvd ht), ZMod.val_natCast,
      ← pow_eq_pow_mod m ((mem_rootsOfUnity' q t).1 ht)]
  -- The exponent is unique, so `m` is the `l`-adic character modulo the power of `l` in `N`.
  have congr : reduce N (cyclotomic σ) = reduce N m := reduce_eq_iff_forall.2 fun l ↦ by
    rw [Pi.natCast_apply, map_natCast,
      modularCyclotomicCharacter.unique _ _ σ (spec (Nat.ordProj_dvd N l))]
    exact cyclotomicCharacter.toZModPow _ σ
  rw [congr, map_natCast]
  exact spec dvd_rfl _ (rootsOfUnity.mkOfPowEq ζ hζ).2

/-- For a primitive `N`-th root of unity `ζ`, one has `σ (ζ ^ a) = ζ ^ a'` if and only if
`cyclotomic σ * a ≡ a'` modulo `N`. -/
theorem map_zpow_eq_zpow_iff {σ : ℂ ≃+* ℂ} (hζ : IsPrimitiveRoot ζ N) (a a' : ℤ) :
    σ (ζ ^ a) = ζ ^ a' ↔ reduce N (cyclotomic σ) * a = a' := by
  have ne : ζ ≠ 0 := hζ.ne_zero (NeZero.ne N)
  have quotient : σ (ζ ^ a) / ζ ^ a' = ζ ^ ((reduce N (cyclotomic σ)).val * a - a') := by
    rw [map_zpow₀, map_eq_pow_cyclotomic σ hζ.pow_eq_one, zpow_sub₀ ne, zpow_mul, zpow_natCast]
  rw [← div_eq_one_iff_eq (zpow_ne_zero _ ne), quotient, hζ.zpow_eq_one_iff_dvd]
  simp [← ZMod.intCast_zmod_eq_zero_iff_dvd, sub_eq_zero]

/-- The cyclotomic character of `σ` is `1` modulo `N` if and only if `σ` fixes a given primitive
`N`-th root of unity. -/
theorem reduce_cyclotomic_eq_one_iff {σ : ℂ ≃+* ℂ} (hζ : IsPrimitiveRoot ζ N) :
    reduce N (cyclotomic σ) = 1 ↔ σ ζ = ζ := by
  simpa using (map_zpow_eq_zpow_iff hζ 1 1).symm

/-- The cyclotomic character of complex conjugation is `-1`. -/
theorem cyclotomic_starRingAut : cyclotomic starRingAut = -1 := ext_reduce fun N _ ↦ by
  have hζ := isPrimitiveRoot_exp N (NeZero.ne N)
  simpa [inv_eq_conj (hζ.norm'_eq_one (NeZero.ne N))] using
    map_zpow_eq_zpow_iff (σ := starRingAut) hζ 1 (-1)

theorem isUnit_cyclotomic (σ : ℂ ≃+* ℂ) : IsUnit (cyclotomic σ) :=
  (Group.isUnit σ).map cyclotomic

open Complex Real in
/-- An automorphism of `ℂ` raises finitely many roots of unity `exp (2 π i a)` to one power `t`. -/
theorem exists_map_exp_eq (σ : ℂ ≃+* ℂ) {ι : Type} [Fintype ι] (a : ι → ℚ) :
    ∃ t : ℕ, ∀ i, σ (cexp (2 * π * I * a i)) = cexp (2 * π * I * (t * a i)) := by
  -- Their orders divide the product `N` of the denominators.
  let N := ∏ i, (a i).den
  have : NeZero N := ⟨by positivity⟩
  have order (i) : cexp (2 * π * I * a i) ^ N = 1 :=
    ((isPrimitiveRoot_exp_rat _).pow_eq_one_iff_dvd N).2 (Finset.dvd_prod_of_mem _ (by simp))
  exact ⟨_, fun i => by
    rw [map_eq_pow_cyclotomic σ (order i), ← Complex.exp_nat_mul, mul_left_comm]⟩

/-- If `ζ ^ N = 1` and `cyclotomic σ * a ≡ a'` modulo `N`, then `σ (ζ ^ a) = ζ ^ a'`. -/
theorem map_zpow_of_reduce_cyclotomic_mul_eq (σ : ℂ ≃+* ℂ) (hζ : ζ ^ N = 1) {a a' : ℤ}
    (congr : reduce N (cyclotomic σ) * a = a') : σ (ζ ^ a) = ζ ^ a' := by
  -- Write `ζ` as a power of a primitive root.
  have root := isPrimitiveRoot_exp N (NeZero.ne N)
  obtain ⟨i, -, rfl⟩ := root.eq_pow_of_pow_eq_one hζ
  rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, map_zpow_eq_zpow_iff root]
  simp [← congr, mul_left_comm]

end ProfiniteInt

end
