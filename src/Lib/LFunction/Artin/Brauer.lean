import Lib.NumberField.Ideal.Kummer
import Lib.LFunction.Artin.Linear
import Lib.Representation.Brauer

/-!
# Brauer's theorem on the meromorphy of Artin L-functions

A finite group `G` acts faithfully on a number field `L`, and `χ` is the character of a
representation of `G`. This file proves that the completed L-function of `χ` continues to a
meromorphic function on `ℂ`, whose zeros and poles are zeros of completed Dedekind zeta functions
(`brauer_meromorphy`). All other zeros and poles of `L(s, χ)` come from Artin's Gamma factor and
the points `0`, `1`. Unlike in the sources, the functional equation is neither proved nor used.

Brauer's induction theorem reduces this to a linear character `ψ`, and a quadratic twist to *even*
ones, which are trivial on all complex conjugations and are treated in `Lib.LFunction.Artin.Linear`.
Let `K` be the fixed field. By weak approximation some `a ∈ K` has at each real place the sign of
`ψ` at the conjugation; let `η` be the character of `K(√a)`. Then `ψ η` is even, and `ψ + ψ η` is
induced from its restriction to the kernel of `η`, unless `η` is trivial. The result is used in
`New.Zeta.Artin.Holomorphy`.

Reference: Brauer, On Artin's L-series with general group characters, 1947; Neukirch, Algebraic
Number Theory, 1999, VII §12; Artin, Zur Theorie der L-Reihen mit allgemeinen Gruppencharakteren,
1930 (Gamma factor).
-/

open Complex Finset IsGaloisGroup MulAction
open scoped ComplexOrder

/-! ### The quadratic twist -/

namespace NumberField

section Twist

open InfinitePlace ComplexEmbedding

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {G : Type}
  [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G K L] (ψ : G →* ℂˣ)

/-- A number field has a nonzero element with prescribed signs at the real places. -/
theorem exists_nonneg_iff_of_isReal (P : InfinitePlace K → Prop) :
    ∃ a : Kˣ, ∀ φ : K →+* ℂ, ComplexEmbedding.IsReal φ → (0 ≤ φ a ↔ P (.mk φ)) := by
  -- By weak approximation take `a` close to `1` where `P` holds, and close to `-1` elsewhere.
  classical
  obtain ⟨a, near⟩ := (denseRange_algebraMap_pi K).exists_dist_lt
    (fun v => .toAbs v.1 (if P v then 1 else -1)) one_pos
  rw [dist_eq_norm, pi_norm_lt_iff one_pos] at near
  have close (φ : K →+* ℂ) : ‖φ ((if P (.mk φ) then 1 else -1) - a)‖ < 1 := near (.mk φ)
  lift a to Kˣ using Ne.isUnit fun zero => by
    simpa [zero, apply_ite] using close (Classical.arbitrary _)
  refine ⟨a, fun φ real => ?_⟩
  specialize close φ
  -- The number `φ a` is real, and at a distance less than `1` from `±1` it has the same sign.
  simp only [← real.coe_embedding_apply, norm_real, zero_le_real, Real.norm_eq_abs] at close ⊢
  grind

/-- There is an `a ≠ 0` in `K` with the signs of the character `ψ`: at a real place of `K` it is
nonnegative if and only if `ψ` is trivial on the stabiliser of a place of `L` above. -/
theorem exists_nonneg_iff_stabilizer_le_ker : ∃ a : Kˣ, ∀ φ : L →+* ℂ,
    ComplexEmbedding.IsReal (φ.comp (algebraMap K L)) →
      (0 ≤ φ (algebraMap K L a) ↔ stabilizer G (InfinitePlace.mk φ) ≤ ψ.ker) := by
  -- The condition is the same for all places above, as their stabilisers are conjugate.
  obtain ⟨a, signs⟩ := exists_nonneg_iff_of_isReal K fun v =>
    ∀ w : InfinitePlace L, w.comap (algebraMap K L) = v → stabilizer G w ≤ ψ.ker
  refine ⟨a, fun φ real => (signs _ real).trans ⟨fun all => all _ rfl, ?_⟩⟩
  intro le w above
  obtain ⟨τ, rfl⟩ := (comap_eq_comap_iff (G := G) (w := .mk φ)).1 above
  rw [stabilizer_smul_eq_stabilizer_map_conj]
  rintro _ ⟨σ, fixes, rfl⟩
  simpa using le fixes

/-- **The quadratic twist.** There is a finite extension `M` of `L`, Galois over `K`, and a
character `η` of `Gal(M/K)` with the values `±1` that agrees with the inflation of `ψ` on all
complex conjugations: their quotient is even. -/
theorem exists_isEvenChar_div :
    ∃ (M : IntermediateField L (AlgebraicClosure L)) (_ : NumberField M) (_ : IsGalois K M)
      (η : Gal(M/K) →* ℂˣ), η ^ 2 = 1 ∧
        IsEvenChar M (ψ.comp (restrictHom Gal(M/K) G K L M) / η) := by
  -- Let `η` be the Kummer character of a square root `t` of a number `a` with the signs of `ψ`.
  obtain ⟨a, signs⟩ := exists_nonneg_iff_stabilizer_le_ker K L ψ
  obtain ⟨t, root⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure L) a) two_pos
  obtain ⟨M, _, _, mem⟩ := exists_isGalois_mem K t
  lift t to M using mem
  replace root : t ^ 2 = algebraMap K M a := Subtype.ext root
  obtain ⟨η, square, -, kernel : ∀ σ, η σ = 1 ↔ σ t = t⟩ :=
    exists_kummerChar root (.neg_one 0 (by simp)) (Classical.arbitrary _)
  set ψ' := ψ.comp (restrictHom Gal(M/K) G K L M)
  refine ⟨M, ‹_›, ‹_›, η, square, fun w σ fixes => ?_⟩
  -- An element `σ ≠ 1` that fixes the place of an embedding `φ` is the conjugation for `φ`.
  obtain ⟨φ, rfl⟩ : ∃ φ, .mk φ = w := ⟨_, w.mk_embedding⟩
  obtain rfl | conjugation := (mem_stabilizer_mk_iff φ σ).1 fixes
  · exact one_mem _
  have sign (χ : Gal(M/K) →* ℂˣ) : χ σ = 1 ∨ χ σ = -1 := by
    rw [← Units.inv_eq_self_iff, ← map_inv, show σ⁻¹ = σ from conjugation.symm.ext conjugation]
  -- Both `ψ' σ` and `η σ` are `1` just when `φ t` is real.
  have same := calc ψ' σ = 1
    _ ↔ stabilizer Gal(M/K) (InfinitePlace.mk φ) ≤ ψ'.ker := by
        simp [← SetLike.coe_subset_coe, conjugation.coe_stabilizer_mk, Set.insert_subset_iff]
    _ ↔ stabilizer G (InfinitePlace.comap (.mk φ) (algebraMap L M)) ≤ ψ.ker := by
        rw [← map_restrictHom_stabilizer K M Gal(M/K), Subgroup.map_le_iff_le_comap]
        rfl
    _ ↔ 0 ≤ φ t ^ 2 := by
        rw [← map_pow, root]
        exact (signs (φ.comp (algebraMap L M)) conjugation.isReal_comp).symm
    _ ↔ φ (σ t) = φ t := by simp [sq_nonneg_iff, conjugation.eq, conj_eq_iff_im]
    _ ↔ η σ = 1 := by rw [kernel, φ.injective.eq_iff]
  suffices ψ' σ = η σ by simpa [div_eq_one]
  grind [sign ψ', sign η]

end Twist

/-! ### All characters -/

variable {L : Type} [Field L] [NumberField L] {G : Type} [Group G] [Fintype G]
  [MulSemiringAction G L] [FaithfulSMul G L]

/-- Let `χ` be an even linear character (trivial on complex conjugations) and `η` one with the
values `±1`. The completed L-function of `χ η` is meromorphic, with zeros and poles among the zeros
of completed Dedekind zeta functions; that is, `χ η` lies in `meromorphicSubgroup`. -/
theorem IsEvenChar.mul_mem_meromorphicSubgroup {χ η : G →* ℂˣ} (even : IsEvenChar L χ)
    (square : η ^ 2 = 1) : (fun σ => ((χ * η) σ : ℂ)) ∈ meromorphicSubgroup L G := by
  -- The restriction of `χ` to the kernel of `η` is even. It induces `χ η` or `χ η + χ`.
  classical
  have induced : ∑ j ∈ range η.ker.index, (fun σ => ((χ * η ^ (j + 1)) σ : ℂ)) ∈
      meromorphicSubgroup L G := by
    rw [χ.sum_mul_pow_eq_inducedClassFun]
    exact inducedClassFun_mem_meromorphicSubgroup
      ((even.comp_subtype η.ker).mem_meromorphicSubgroup :)
  have index : η.ker.index ∣ 2 := by
    rw [Subgroup.index_ker, ← Complex.card_rootsOfUnity 2]
    exact Subgroup.card_dvd_of_le (Set.range_subset_iff.2 fun σ => congr($square σ))
  obtain one | two := (Nat.dvd_prime Nat.prime_two).1 index
  · simpa [one] using induced
  · simpa [two, sum_range_succ, square, -MonoidHom.pow_apply] using
      sub_mem induced even.mem_meromorphicSubgroup

/-- The completed L-function of a linear character is meromorphic, and its zeros and poles are zeros
of completed Dedekind zeta functions. -/
theorem linearChar_mem_meromorphicSubgroup (ψ : G →* ℂˣ) :
    (fun σ => (ψ σ : ℂ)) ∈ meromorphicSubgroup L G := by
  -- The inflation `ψ ∘ r` is `(ψ ∘ r / η) η`, where `ψ ∘ r / η` is even and `η ^ 2 = 1`.
  let K := FixedPoints.subfield G L
  obtain ⟨M, _, _, η, square, even⟩ := exists_isEvenChar_div K L ψ
  let r := restrictHom Gal(M/K) G K L M
  obtain ⟨f, meromorphic, zeros, eq⟩ : (ψ · : G → ℂ) ∘ r ∈ meromorphicSubgroup M _ := by
    simpa only [div_mul_cancel] using! even.mul_mem_meromorphicSubgroup square
  -- Inflation keeps the completed L-function, so the continuation `f` for `ψ ∘ r` serves for `ψ`.
  rw [completedArtinLSeries_comp_restrictHom K M _ ψ.isClassFun] at eq
  exact ⟨f, meromorphic, zeros, eq⟩

/-- **Brauer's theorem on Artin L-functions.** The completed L-function of a finite-dimensional
representation continues to a meromorphic function on `ℂ`, whose zeros and poles are zeros of
completed Dedekind zeta functions. This follows from the linear case by Brauer's induction
theorem. -/
theorem brauer_meromorphy {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) : ρ.character ∈ meromorphicSubgroup L G := by
  refine (AddSubgroup.closure_le _).2 ?_ ρ.brauer_induction
  rintro _ ⟨H, ψ, rfl⟩
  have := Fintype.ofFinite H
  exact inducedClassFun_mem_meromorphicSubgroup (linearChar_mem_meromorphicSubgroup ψ)

end NumberField
