import Lib.Derivation.Taylor
import Lib.Derivation.Generators
import Lib.Elimination.Alike
import Lib.LinearAlgebra.Integral.SubringGL
import Lib.Padic.Ring.WittVector

/-!
# The rationalization `A ⊗ ℚ` of a ring

This file passes from a commutative ring `A` to `A ⊗ ℚ`, its localization at the nonzero integers.
`IsRationalization A F` says that the `A`-algebra `F` is `A ⊗ ℚ`; an example is `ℚ_p` over `ℤ_p`.
Ring homomorphisms and groups of invertible matrices over `A` extend to `F`
(`RingHom.rationalize`, `Subgroup.mapRat`).

The main result concerns a `p`-adic ring `A`, that is, one that is `p`-torsion free and `p`-adically
complete. Then each element of `F`, multiplied by any large power of `p`, lies in `A`, so that
`F = A[1/p]` (`IsRationalization.eventually_pow_smul_mem_range`). The reason is that the integers
prime to `p` are units of `A`. This clears the denominators of matrices in Dwork's trick
(`Lib.Padic.Dwork`) and for displays and `p`-adic periods (`New.Period`). For a perfect field `k` of
characteristic `p`, the fixed field of Frobenius in `W(k)[1/p]` is `ℚ_p`, since localization is
exact (`WittVector.FractionRing.frobenius_eq_self_iff`).
-/

open Matrix

open scoped nonZeroDivisors

noncomputable section

/-- The `A`-algebra `F` is the rationalization `A ⊗ ℚ` of `A`: the localization of `A` at the
nonzero integers. For a `p`-adic ring this is `A[1/p]`. -/
class IsRationalization (A : Type) [CommRing A] (F : outParam Type) [CommRing F] [Algebra A F]
  [Algebra ℚ F] : Prop extends IsLocalization (Algebra.algebraMapSubmonoid A ℤ⁰) F

/-- The ring `A ⊗ ℚ`, constructed as the localization of `A` at the nonzero integers. -/
abbrev Rationalization (A : Type) [CommRing A] : Type :=
  Localization (Algebra.algebraMapSubmonoid A ℤ⁰)

variable {n p : ℕ} [Fact p.Prime] {A F B E B' E' : Type} [CommRing A] [CommRing F] [Algebra A F]
  [Algebra ℚ F] [CommRing B] [CommRing E] [Algebra B E] [Algebra ℚ E] [CommRing B'] [CommRing E']
  [Algebra B' E'] [Algebra ℚ E']

instance : Algebra ℚ (Rationalization A) := localizationAlgebra ℤ⁰ A

@[default_instance]
instance (priority := low) : IsRationalization A (Rationalization A) := {}

/-- A `ℚ`-algebra is its own rationalization. -/
instance : IsRationalization F F where
  __ := isLocalizedModule_iff_isLocalization.1 (isLocalizedModule_id ℤ⁰ F ℚ)

/-- In a torsion-free ring the nonzero integers are not zero divisors. -/
theorem algebraMapSubmonoid_int_le_nonZeroDivisors [IsAddTorsionFree A] :
    Algebra.algebraMapSubmonoid A ℤ⁰ ≤ A⁰ := by
  rintro _ ⟨m, hm, rfl⟩
  simp [mem_nonZeroDivisors_iff_left, ← zsmul_eq_mul, nonZeroDivisors.ne_zero hm]

variable (p) in
/-- The fraction field of a `p`-adic valuation ring is obtained by inverting `p`. -/
theorem ValuationRing.isRationalization [IsDomain A] [ValuationRing A] [IsPadicRing p A] {K : Type}
    [Field K] [Algebra A K] [Algebra ℚ K] [IsFractionRing A K] : IsRationalization A K := by
  -- Not all powers of `p` divide a nonzero `b`, so `b` divides one of them.
  have divides (b : A) (hb : b ∈ A⁰) : ∃ m ∈ Algebra.algebraMapSubmonoid A ℤ⁰, b ∣ m := by
    obtain ⟨k, dvd⟩ : ∃ k : ℕ, b ∣ p ^ k := by_contra fun none ↦
      nonZeroDivisors.ne_zero hb <| IsHausdorff.eq_zero_of_forall_pow_dvd fun k ↦
        (dvd_total b (p ^ k)).resolve_left (not_exists.1 none k)
    exact ⟨_, ⟨p ^ k, by simp [NeZero.ne p], by simp⟩, dvd⟩
  -- So inverting the nonzero integers inverts all nonzero elements.
  have localization : IsLocalization (Algebra.algebraMapSubmonoid A ℤ⁰) K ↔ IsFractionRing A K :=
    IsLocalization.iff_of_le_of_exists_dvd _ _ algebraMapSubmonoid_int_le_nonZeroDivisors divides
  exact { localization.2 inferInstance with }

instance : IsRationalization ℤ_[p] ℚ_[p] := ValuationRing.isRationalization p

instance {k : Type} [Field k] [CharP k p] [PerfectRing k p] :
    IsRationalization (WittVector p k) (FractionRing (WittVector p k)) :=
  ValuationRing.isRationalization p

/-- An invertible matrix over `A` as a matrix over `A ⊗ ℚ`. -/
abbrev Matrix.GeneralLinearGroup.rationalize [IsRationalization A F] :
    GL (Fin n) A →* GL (Fin n) F :=
  map (algebraMap A F)

variable [IsRationalization A F] [IsRationalization B E] [IsRationalization B' E']

namespace IsRationalization

variable (A) in
/-- A torsion-free ring `A` embeds in `A ⊗ ℚ`. -/
theorem injective [IsAddTorsionFree A] : Function.Injective (algebraMap A F) :=
  IsLocalization.injective F algebraMapSubmonoid_int_le_nonZeroDivisors

variable (p A) in
/-- Let `A` be a `p`-adic ring and `x ∈ A ⊗ ℚ`. Then `p ^ N x` lies in `A` for all large `N`. -/
theorem eventually_pow_smul_mem_range [IsPadicRing p A] (x : F) :
    ∀ᶠ N : ℕ in .atTop, p ^ N • x ∈ (algebraMap A F).range := by
  -- A denominator `m` of `x` divides all high powers of `p`.
  obtain ⟨⟨a, _, m, hm, rfl⟩, clear : x * algebraMap A F m = algebraMap A F a⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid A ℤ⁰) x
  obtain ⟨k, dvd⟩ := IsAdicComplete.exists_intCast_dvd_pow p A (nonZeroDivisors.ne_zero hm)
  filter_upwards [Filter.eventually_ge_atTop k] with N le
  obtain ⟨u, hu⟩ : (m : A) ∣ p ^ N := dvd.trans (pow_dvd_pow _ le)
  -- If `x = a / m` and `p ^ N = m u`, then `p ^ N x = a u`.
  refine ⟨a * u, ?_⟩
  rw [map_mul, ← clear, mul_assoc, ← map_mul, ← hu]
  simp [mul_comm]

variable (p A) in
/-- Let `A` be a `p`-adic ring and `g` an invertible matrix over `A ⊗ ℚ`. For some `N`, both
`p ^ N g` and `p ^ N g⁻¹` have entries in `A`. -/
theorem _root_.Matrix.GeneralLinearGroup.exists_isIntegralUpToPow [IsPadicRing p A]
    (g : GL (Fin n) F) :
    ∃ N : ℕ, g.IsIntegralUpToPow p N A :=
  have integral (M : Matrix _ _ F) : ∀ᶠ N : ℕ in .atTop,
      p ^ N • M ∈ (algebraMap A F).range.matrix :=
    Filter.eventually_all.2 fun _ ↦ Filter.eventually_all.2 fun _ ↦ eventually_pow_smul_mem_range ..
  ((integral _).and (integral _)).exists

end IsRationalization

open IsRationalization

/-! ### Ring maps -/

/-- The extension of a ring map `A → B` to `A ⊗ ℚ → B ⊗ ℚ`. -/
def RingHom.rationalize (f : A →+* B) : F →+* E :=
  IsLocalization.map E f (Algebra.algebraMapSubmonoid_le_comap ℤ⁰ f.toIntAlgHom)

@[simp] theorem RingHom.rationalize_algebraMap (f : A →+* B) (a : A) :
    f.rationalize (algebraMap A F a) = algebraMap B E (f a) := IsLocalization.map_eq _ a

/-- The extension of `f` to `A ⊗ ℚ` is the only ring homomorphism that agrees with `f` on `A`. -/
theorem RingHom.rationalize_eq_of_map_algebraMap {f : A →+* B} {g : F →+* E}
    (eq : ∀ a, g (algebraMap A F a) = algebraMap B E (f a)) : f.rationalize = g :=
  IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid A ℤ⁰) (RingHom.ext (by simp [eq]))

theorem RingHom.rationalize_comp (g : B →+* B') (f : A →+* B) :
    (g.comp f).rationalize = g.rationalize.comp f.rationalize :=
  rationalize_eq_of_map_algebraMap (by simp)

@[simp] theorem RingHom.rationalize_id :
    (RingHom.id A).rationalize = .id F := rationalize_eq_of_map_algebraMap fun _ ↦ rfl

@[simp] theorem RingHom.rationalize_self (f : F →+* E) : f.rationalize = f :=
  rationalize_eq_of_map_algebraMap fun _ ↦ rfl

/-- An injective ring homomorphism stays injective after tensoring with `ℚ`. -/
theorem RingHom.rationalize_injective {f : A →+* B} (hf : Function.Injective f) :
    Function.Injective f.rationalize :=
  IsLocalization.mapₐ_injective_of_injective ℤ⁰ ℚ F E f.toIntAlgHom hf

/-- If the elements of `B` fixed by `φ` are those that come from `A`, then the elements of `B ⊗ ℚ`
fixed by `φ` are those that come from `A ⊗ ℚ`. -/
theorem RingHom.rationalize_eq_self_iff {f : A →+* B} {φ : B →+* B}
    (fixed : ∀ b, φ b = b ↔ b ∈ f.range) {x : E} :
    φ.rationalize x = x ↔ x ∈ (f.rationalize : F →+* E).range := by
  -- The sequence `A → B → B` with maps `f` and `φ - 1` is exact, and localization is exact.
  have exact : Function.Exact f.toIntAlgHom.toLinearMap
      (φ.toIntAlgHom.toLinearMap - .id : B →ₗ[ℤ] B) := fun b ↦ sub_eq_zero.trans (fixed b)
  let ι := (IsScalarTower.toAlgHom ℤ B E).toLinearMap
  have localized : Function.Exact (f.rationalize : F →+* E) fun x : E ↦ φ.rationalize x - x := by
    simpa [ι, IsLocalization.map_eq_toLinearMap_mapₐ ℤ⁰ ℚ] using!
      IsLocalizedModule.map_exact ℤ⁰ (IsScalarTower.toAlgHom ℤ A F).toLinearMap ι ι _ _ exact
  exact sub_eq_zero.symm.trans (localized x)

/-- Let `f : A → B` be a homomorphism of `p`-adic rings that is injective modulo `p`. An element of
`A ⊗ ℚ` lies in `A` if and only if its image lies in `B`. -/
theorem RingHom.IsInjectiveMod.rationalize_mem_range_iff [IsPadicRing p A] [IsPadicRing p B]
    {f : A →+* B} (hf : f.IsInjectiveMod p) {x : F} :
    f.rationalize x ∈ (algebraMap B E).range ↔ x ∈ (algebraMap A F).range := by
  refine ⟨fun ⟨b, eq⟩ ↦ ?_, fun ⟨a, eq⟩ ↦ ⟨f a, by simp [← eq]⟩⟩
  -- Let `f x = b`, and clear the denominator: `p ^ N x = a` lies in `A`.
  obtain ⟨N, a, clear⟩ : ∃ (N : ℕ) (a : A), algebraMap A F a = p ^ N • x :=
    (eventually_pow_smul_mem_range p A x).exists
  have image : f a = p ^ N * b :=
    IsRationalization.injective B (by simpa [eq] using congr(f.rationalize $clear))
  -- As `f` is injective modulo `p`, this gives `b = f c`, and then `x = c`.
  obtain ⟨c, rfl⟩ : b ∈ f.range := hf.mem_range_of_pow_mul_mem ⟨a, image⟩
  exact ⟨c, f.rationalize_injective hf.injective (by simpa using eq)⟩

/-! ### The fraction field of the Witt vectors -/

/-- The case `A = ℤ_p` of `RingHom.rationalize_algebraMap`, with the coercion to `ℚ_p`. -/
@[simp] theorem RingHom.rationalize_padicInt (f : ℤ_[p] →+* B) (z : ℤ_[p]) :
    (f.rationalize : ℚ_[p] →+* E) z = algebraMap B E (f z) := f.rationalize_algebraMap z

namespace WittVector

variable {k : Type} [Field k] [CharP k p] [PerfectRing k p]

variable (p k) in
/-- The inclusion of `ℚ_p` in the fraction field of `W(k)`. -/
abbrev ofPadic : ℚ_[p] →+* FractionRing (WittVector p k) := (ofPadicInt p k).rationalize

/-- For a perfect field `k` of characteristic `p`, an element of the fraction field of `W(k)` is
fixed by Frobenius if and only if it lies in `ℚ_p`. -/
theorem FractionRing.frobenius_eq_self_iff {b : FractionRing (WittVector p k)} :
    (WittVector.frobenius : WittVector p k →+* _).rationalize b = b ↔ b ∈ (ofPadic p k).range :=
  RingHom.rationalize_eq_self_iff fun _ ↦ WittVector.frobenius_eq_self_iff

end WittVector

/-! ### Invertible matrices -/

namespace Matrix.GeneralLinearGroup

theorem map_injective {f : A →+* B} (injective : Function.Injective f) :
    Function.Injective (map (n := Fin n) f) :=
  fun _ _ eq ↦ Units.ext (Matrix.map_injective injective congr(($eq).1))

theorem rationalize_injective [IsAddTorsionFree A] :
    Function.Injective (rationalize : GL (Fin n) A → GL (Fin n) F) :=
  map_injective (injective A)

@[simp] theorem map_rationalize_rationalize (f : A →+* B) (g : GL (Fin n) A) :
    g.rationalize.map f.rationalize = (g.map f).rationalize :=
  Units.ext (Matrix.ext fun _ _ ↦ f.rationalize_algebraMap _)

omit [Algebra A F] [IsRationalization A F] in
@[simp] theorem rationalize_self (g : GL (Fin n) F) : g.rationalize = g := rfl

@[simp] theorem map_rationalize_map_rationalize (f : A →+* B) (g : B →+* B') (b : GL (Fin n) F) :
    (b.map f.rationalize).map g.rationalize = b.map (g.comp f).rationalize := by
  rw [RingHom.rationalize_comp]
  rfl

end Matrix.GeneralLinearGroup

/-! ### Subgroups -/

/-- To lie in the same left coset of `S` is a transitive relation. -/
theorem Subgroup.inv_mul_mem_trans {G : Type} [Group G] {S : Subgroup G} {f g h : G}
    (hg : f⁻¹ * g ∈ S) (hh : g⁻¹ * h ∈ S) : f⁻¹ * h ∈ S := by
  simpa [mul_assoc] using mul_mem hg hh

/-- The image of a subgroup of `GLₙ(A)` in `GLₙ(A ⊗ ℚ)`. -/
def Subgroup.mapRat (S : Subgroup (GL (Fin n) A)) : Subgroup (GL (Fin n) F) :=
  S.map GeneralLinearGroup.rationalize

/-- If a ring homomorphism `f : A → B` maps the matrix group `S` into `S'`, its extension to `A ⊗ ℚ`
maps the image of `S` into the image of `S'`. -/
theorem Subgroup.map_mem_rationalize {S : Subgroup (GL (Fin n) A)} {S' : Subgroup (GL (Fin n) B)}
    {f : A →+* B} (maps : ∀ g ∈ S, g.map f ∈ S') {b : GL (Fin n) F} (hb : b ∈ S.mapRat) :
    b.map f.rationalize ∈ S'.mapRat := by
  obtain ⟨g, hg, rfl⟩ := hb
  exact ⟨_, maps g hg, (g.map_rationalize_rationalize f).symm⟩

/-! ### Quotients and products -/

theorem RingHom.rationalize_surjective {f : A →+* B} (onto : Function.Surjective f) :
    Function.Surjective (f.rationalize : F →+* E) :=
  IsLocalization.mapₐ_surjective_of_surjective ℤ⁰ ℚ F E f.toIntAlgHom onto

/-- Tensoring with `ℚ` commutes with kernels. -/
theorem RingHom.ker_rationalize (f : A →+* B) :
    ker (f.rationalize : F →+* E) = (ker f).map (algebraMap A F) :=
  IsLocalization.ker_map E f (Algebra.algebraMapSubmonoid_map_eq _ f.toIntAlgHom)

namespace Rationalization

variable {ι : Type} (A F : ι → Type) [∀ i, CommRing (A i)] [∀ i, CommRing (F i)]
  [∀ i, Algebra (A i) (F i)] [∀ i, Algebra ℚ (F i)] [∀ i, IsRationalization (A i) (F i)]

/-- The map from `(∏ A i) ⊗ ℚ` to `∏ (A i ⊗ ℚ)`. Its image consists of the families with a common
denominator. -/
abbrev toPi : Rationalization (∀ i, A i) →+* ∀ i, F i :=
  .pi fun i ↦ (Pi.evalRingHom A i).rationalize

variable {A F} in
theorem toPi_injective [∀ i, IsAddTorsionFree (A i)] : Function.Injective (toPi A F) := by
  -- The map extends the embedding of `∏ A i` in the `ℚ`-algebra `∏ F i`.
  have embeds : Function.Injective (algebraMap (∀ i, A i) (∀ i, F i)) := fun a b eq ↦
    funext fun i ↦ IsRationalization.injective (A i) congr($eq i)
  have extension : (algebraMap _ (∀ i, F i)).rationalize = toPi A F :=
    RingHom.rationalize_eq_of_map_algebraMap fun _ ↦ funext fun _ ↦
      RingHom.rationalize_algebraMap ..
  exact extension ▸ RingHom.rationalize_injective embeds

end Rationalization
