import Lib.CommAlg.Augmentation
import Lib.CommAlg.Submodule.Pow

/-!
# The pencil trick and the growth of products of spaces of functions

This file bounds from below the dimension of the powers of a space of functions. Let `K` be a field
over `k`; products and powers of its finite-dimensional `k`-subspaces are the spans of the products
of their elements. The main result (`pow_mul_finrank_le_of_algebraicIndependent`) says: if `H`
contains `1` and `n` algebraically independent elements, then `dim (W Hⁿ)ˡ ≥ lⁿ dim W` for every `W`
and `l ≥ 1`.

The tool is the pencil trick. For `y` transcendental over `k` and a subspace `U`, the *colon*
`U.colonBy y` consists of the elements of the module `M = k[y] U` that `y` multiplies into `U`. As
`M` is free and `U` maps onto `M / y M`, its dimension is `dim U` minus the dimension of the span of
`U` over `k(y)`, written `Set.finrank` (`finrank_colonBy_add`). Colons are compatible with
products (`mul_colonBy_le`), so the trick applies to each factor of a power. The main result follows
by induction on `n` and on `dim W`. The file is used to count sections in `Lib.BDivisor.Pencil` and
for the degree of a divisor of poles in `Lib.Curve.Divisor.Riemann`.

Reference: H. Chen, Majorations explicites de fonctions de Hilbert-Samuel géométrique et
arithmétique, 2014, Thms 1.2, 5.2; Castelnuovo's pencil trick; Fujita, 1994.
-/

open Module IntermediateField Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin Pointwise

namespace Submodule

/-! ### Extension of scalars -/

section Span
variable {R S A : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring A] [Algebra R S]
  [Algebra R A] [Algebra S A] [IsScalarTower R S A]

variable (S) in
/-- Extension of scalars commutes with products of submodules. -/
theorem span_coe_mul (T T' : Submodule R A) :
    span S (T * T' : Submodule R A) = span S (T : Set A) * span S (T' : Set A) := by
  rw [span_mul_span, ← span_span_of_tower R S (_ * _), ← span_mul_span, span_eq, span_eq]

variable (S) in
/-- Extension of scalars commutes with powers of a submodule. -/
theorem span_coe_pow (T : Submodule R A) (l : ℕ) :
    span S (T ^ l : Submodule R A) = span S (T : Set A) ^ l := by
  rw [span_pow, ← span_span_of_tower R S (_ ^ _), ← span_pow, span_eq]

end Span

/-- Extension of scalars preserves finite generation. -/
instance {R S V : Type*} [Semiring R] [Semiring S] [Module R S] [AddCommMonoid V] [Module R V]
    [Module S V] [IsScalarTower R S V] (U : Submodule R V) [Module.Finite R U] :
    Module.Finite S (span S (U : Set V)) :=
  .of_fg FG.of_finite.span

/-! ### Division by a function -/

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {y : K} {T U : Submodule k K}

/-- The colon of `U` by `y`: the `k`-space of the elements of the module `k[y] U` that `y`
multiplies into `U`. For example, if `U` consists of the polynomials of degree at most `d` in a
transcendental `y`, the colon consists of those of degree less than `d`. It plays the part of the
sections that remain when a member of the pencil of `y` is subtracted from a divisor. -/
def colonBy (U : Submodule k K) (y : K) : Submodule k K :=
  (span (Algebra.adjoin k {y}) (U : Set K)).restrictScalars k ⊓ U.comap (LinearMap.mulLeft k y)

theorem finiteDimensional_colonBy (U : Submodule k K) [FiniteDimensional k U] (hy : y ≠ 0) :
    FiniteDimensional k (U.colonBy y) :=
  .of_injective ((LinearMap.mulLeft k y).restrict (q := U) fun _ ↦ And.right)
    fun _ _ eq ↦ Subtype.ext (mul_left_cancel₀ hy congr($eq))

/-- The colon of a space that contains `1` and `y` contains the constants. -/
theorem one_le_colonBy (one : 1 ∈ U) (mem : y ∈ U) : 1 ≤ U.colonBy y :=
  one_le.2 ⟨subset_span one, by simpa⟩

/-- A multiple of the colon of `U` lies in the colon of the same multiple of `U`. -/
theorem mul_colonBy_le (T U : Submodule k K) : T * U.colonBy y ≤ (T * U).colonBy y :=
  mul_le.2 fun _ hf g ⟨mem, (product : y * g ∈ U)⟩ ↦
    ⟨(span_coe_mul _ T U).ge (mul_mem_mul (subset_span hf) mem),
      by simpa [mul_left_comm] using mul_mem_mul hf product⟩

/-- Let the valuation `v` be trivial on `k` and at most `γ` on `U`. Then `v f` and `v (y f)` are at
most `γ` for each `f` in the colon of `U` by `y`. -/
theorem _root_.Valuation.max_mul_le_of_mem_colonBy {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) [v.IsTrivialOn k] {γ : Γ} {f : K} (hf : f ∈ U.colonBy y)
    (bound : ∀ g ∈ U, v g ≤ γ) : max (v y) 1 * v f ≤ γ := by
  obtain regular | pole := le_total (v y) 1
  · -- If `v y ≤ 1`, the bound passes from `U` to the `k[y]`-module that it generates.
    have polynomial (c : Algebra.adjoin k {y}) : v (algebraMap _ K c) ≤ 1 :=
      (RingHom.id K).apply_mem_of_mem_adjoin (S := v.valuationSubring) c.2
        (Valuation.IsTrivialOn.valuation_algebraMap_le_one v) (by simpa)
    simpa [regular] using v.le_of_mem_span hf.1 polynomial bound
  · -- If `v y ≥ 1`, use that `y f` lies in `U`.
    simpa [pole] using bound _ hf.2

/-- **The pencil trick.** For `y` transcendental over `k`, the dimension of the colon of `U` by `y`
and the dimension of the span of `U` over `k(y)` add up to the dimension of `U`. -/
theorem finrank_colonBy_add (U : Submodule k K) [FiniteDimensional k U] (hy : Transcendental k y) :
    finrank k (U.colonBy y) + (U : Set K).finrank k⟮y⟯ = finrank k U := by
  -- The module `M = k[y] U` is free over `R = k[y]`. Let `R` act on `k` through `y ↦ 0`. The map
  -- `π : M → k ⊗ M` has the kernel `y M` and maps `U` onto; now apply rank and nullity on `U`.
  let R := Algebra.adjoin k {y}
  let e : k[X] ≃ₐ[k] R := algEquivOfTranscendental k y hy
  have e_X : (e X : K) = y := congrArg Subtype.val (algEquivOfTranscendental_apply_X y hy)
  set M := span R (U : Set K)
  have : IsPrincipalIdealRing R := .of_surjective e e.surjective
  let ε : R →ₐ[k] k := (aeval 0).comp e.symm.toAlgHom
  algebraize [ε.toRingHom]
  have ker_ε : RingHom.ker ε = Ideal.span {e X} := Ideal.ext <| e.surjective.forall.2 <| by
    simp [ε, Ideal.mem_span_singleton, map_dvd_iff, X_dvd_iff, coeff_zero_eq_eval_zero]
  let π := (TensorProduct.mk R k M 1).restrictScalars k
  have π_eq_zero (x : M) : π x = 0 ↔ ∃ z ∈ M, y * z = x := by
    have ker_π : (TensorProduct.mk R k M 1).ker = RingHom.ker ε • ⊤ :=
      TensorProduct.ker_mk_one fun c ↦ ⟨_, ε.commutes c⟩
    rw [ker_ε, ideal_span_singleton_smul] at ker_π
    exact (SetLike.ext_iff.1 ker_π x).trans
      (by simp [mem_smul_pointwise_iff_exists, Subtype.ext_iff, Subalgebra.smul_def, e_X])
  -- As `U` spans `M` over `R`, its image spans `k ⊗ M` over `k`.
  let ι : U →ₗ[k] M := U.inclusionSpan R
  have onto : (π ∘ₗ ι).range = ⊤ := by
    have spans : span k (π '' Set.range ι) = ⊤ :=
      (baseChange_span ..).symm.trans (by rw [U.span_range_inclusionSpan R, baseChange_top])
    rwa [← Set.range_comp, ← LinearMap.coe_comp, ← LinearMap.coe_range, span_eq] at spans
  -- Multiplication by `y` is injective, and it maps the colon onto the kernel `U ∩ y M`.
  have kernel : (U.colonBy y).map (LinearMap.mulLeft k y) = (π ∘ₗ ι).ker.map U.subtype := by
    rw [colonBy, ← map_inf_eq_map_inf_comap]
    ext
    simp [π_eq_zero, ι, M, R]
  have nullity : finrank k (U.colonBy y) = finrank k (π ∘ₗ ι).ker := by
    rw [← finrank_map_subtype_eq, ← kernel]
    exact (equivMapOfInjective _ (mul_right_injective₀ hy.ne_zero) _).finrank_eq
  have rank : (U : Set K).finrank k⟮y⟯ = finrank k (π ∘ₗ ι).range := by
    have : Module.Flat R k⟮y⟯ := IsLocalization.flat _ (nonZeroDivisors R)
    rw [Set.finrank, onto, finrank_top, finrank_baseChange, finrank_span_eq_finrank_span R k⟮y⟯]
  rw [rank, nullity, add_comm, LinearMap.finrank_range_add_finrank_ker]

/-! ### The growth of powers -/

instance [FiniteDimensional k T] [FiniteDimensional k U] : FiniteDimensional k ↥(T * U) :=
  .of_fg (.mul .of_finite .of_finite)

instance [FiniteDimensional k T] (l : ℕ) : FiniteDimensional k ↥(T ^ l) :=
  .of_fg (.pow .of_finite l)

/-- The pencil trick (`finrank_colonBy_add`) applied `l` times. Let `y` be transcendental over `k`,
and let `T` lie in the colon of `U` by `y`, that is, `T ⊆ k[y] U` and `y T ⊆ U`. Then `dim Uˡ Z` is
at least `dim Tˡ Z` plus `l` times the dimension of the span of `Tˡ Z` over `k(y)`. -/
theorem finrank_pow_mul_add_le (hy : Transcendental k y) [FiniteDimensional k T]
    [FiniteDimensional k U] (le : T ≤ U.colonBy y) (l : ℕ) (Z : Submodule k K)
    [FiniteDimensional k Z] :
    finrank k ↥(T ^ l * Z) + l * (↑(T ^ l * Z) : Set K).finrank k⟮y⟯ ≤
      finrank k ↥(U ^ l * Z) := by
  -- Replace the factors `T` by `U` one at a time. Each step gains the dimension over `k(y)`.
  induction l generalizing Z with
  | zero => rw [pow_zero, pow_zero, zero_mul, add_zero]
  | succ l ih =>
  let V := T ^ l * (U * Z)
  have := V.finiteDimensional_colonBy hy.ne_zero
  have step : T ^ (l + 1) * Z ≤ V.colonBy y := by
    grw [show V = T ^ l * Z * U by ring, ← mul_colonBy_le, ← le, pow_succ, mul_right_comm]
  have rank_le : (↑(T ^ (l + 1) * Z) : Set K).finrank k⟮y⟯ ≤ (V : Set K).finrank k⟮y⟯ :=
    finrank_mono (span_le.2 fun _ hf ↦ span_subset_span (Algebra.adjoin k {y}) _ _ (step hf).1)
  have rest : finrank k V + l * (V : Set K).finrank k⟮y⟯ ≤ finrank k ↥(U ^ l * (U * Z)) :=
    ih (U * Z)
  grw [finrank_mono step, rank_le, pow_succ, mul_assoc]
  linarith [V.finrank_colonBy_add hy]

/-- **Fujita's bound.** Let `H` and `W` be finite-dimensional subspaces of a field over `k`, and let
`H` contain `1` and `n` algebraically independent elements. Then `dim (W Hⁿ)ˡ ≥ lⁿ dim W` for
`l ≠ 0`. The name refers to Fujita's approximation theorem, which is an asymptotic statement. -/
theorem pow_mul_finrank_le_of_algebraicIndependent {k K : Type} [Field k] [Field K] [Algebra k K]
    {n l : ℕ} (hl : l ≠ 0)
    {z : Fin n → K} (hz : AlgebraicIndependent k z) {H : Submodule k K} [FiniteDimensional k H]
    (one : 1 ∈ H) (mem : ∀ i, z i ∈ H) (W : Submodule k K) [FiniteDimensional k W] :
    l ^ n * finrank k W ≤ finrank k ↥((W * H ^ n) ^ l) := by
  -- Induct on `n` and on the dimension of `W`.
  induction n generalizing k with
  | zero =>
    obtain rfl | ⟨f, hf, ne⟩ := (eq_or_ne W ⊥).imp_right exists_mem_ne_zero_of_ne_bot
    · simp
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 hl.pos
    rw [pow_zero, pow_zero, mul_one, one_mul, pow_succ,
      ← finrank_span_singleton_mul (pow_ne_zero l ne)]
    exact finrank_mono (by grw [(span_singleton_le_iff_mem ..).2 (pow_mem_pow W hf l)])
  | succ n on_member =>
  have hy : Transcendental k (z 0) := hz.transcendental 0
  have tail : AlgebraicIndependent k⟮z 0⟯ (z ∘ Fin.succ) := by
    rw [algebraicIndependent_adjoin_iff, ← Set.image_singleton (f := z)]
    exact (hz.adjoin_of_disjoint (s := {0}) disjoint_compl_right).comp
      (fun i : Fin n ↦ ⟨i.succ, i.succ_ne_zero⟩)
      fun _ _ eq ↦ Fin.succ_injective n congr($eq)
  set y := z 0
  -- As `H` contains `1` and `y`, the colon of `W H` contains `W`. Nothing else about `W H` is used.
  suffices bound : ∀ (U : Submodule k K) [FiniteDimensional k U], W ≤ U.colonBy y →
      l ^ (n + 1) * finrank k W ≤ finrank k ↥((U * H ^ n) ^ l) by
    rw [pow_succ' H, ← mul_assoc]
    exact bound (W * H) (by grw [← mul_colonBy_le, ← one_le_colonBy one (mem 0), mul_one])
  induction eq : finrank k W using Nat.strong_induction_on generalizing W with | _ N ih =>
  subst eq
  intro U _ le
  -- The colon `W'` of `W` by `y` has dimension smaller by the rank `ρ` of `W` over `k(y)`.
  let W' := W.colonBy y
  have := W.finiteDimensional_colonBy hy.ne_zero
  let ρ := (W : Set K).finrank k⟮y⟯
  have split : finrank k W' + ρ = finrank k W := W.finrank_colonBy_add hy
  obtain zero | pos := ρ.eq_zero_or_pos
  · rw [W.eq_bot_iff.2 (span_eq_bot.1 (finrank_eq_zero.1 zero))]
    simp
  -- By the case of `n` functions over `k(y)`, the space `T` has rank at least `lⁿ ρ`.
  let T := (W * H ^ n) ^ l
  have rank : l ^ n * ρ ≤ (T : Set K).finrank k⟮y⟯ := by
    rw [Set.finrank, span_coe_pow, span_coe_mul, span_coe_pow]
    exact on_member tail (subset_span one) (fun i ↦ subset_span (mem _)) _
  -- Apply the induction hypothesis to the pair `W'`, `W`, and the pencil trick to the pair `W`,
  -- `U`.
  calc l ^ (n + 1) * finrank k W = l ^ (n + 1) * finrank k W' + l * (l ^ n * ρ) := by
        rw [← split]; ring
    _ ≤ finrank k T + l * (T : Set K).finrank k⟮y⟯ := by
      grw [ih _ (by omega) W' rfl W le_rfl, rank]
    _ ≤ finrank k ↥((U * H ^ n) ^ l) := by
      rw [show T = W ^ l * (H ^ n) ^ l from mul_pow .., mul_pow U]
      exact finrank_pow_mul_add_le hy le l _

end Submodule
