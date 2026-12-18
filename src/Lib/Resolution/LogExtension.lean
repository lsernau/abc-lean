import Lib.Birational.Canonical
import Lib.Resolution.LocalUniformization
import Lib.Valuation.Derivation.Algebraic

/-!
# Logarithmic frames over a subfield

This file shows that, in transcendence degree `n`, one can test on `n` functions whether a
derivation has regular logarithmic derivatives on a given finite set. Let `E ⊆ K ⊆ L` be fields and
`W` a valuation ring of `L` that contains a field `k` of characteristic zero. A derivation `δ` is
*logarithmic* on `a` if `δ a / a ∈ W`. Let `τ` be `n` elements algebraically independent over `K`,
and `T` a finite set algebraic over `E(τ)`. Then there are `n` elements `y`, algebraically
independent over `K`, such that every `δ` that is logarithmic on `E` and on `y` is logarithmic on
`T` (`exists_algebraicIndependent_logDeriv_mem`). Such a *logarithmic frame* `y` imitates local
coordinates in which the members of `T` are monomials times units. So a derivation that is
logarithmic on a subfield is so on its algebraic closure (`logDeriv_mem_of_isAlgebraic`,
`exists_logarithmic_jacobian_eq`), and a
logarithmic derivation of a subfield extends to one that is logarithmic on `T`
(`exists_extends_logDeriv_mem`); an example is Euler's operator `s d/ds` at a pole of `s`.

For use with lifts of Frobenius (`Lib.Cartier.Period.Logarithmic`), `δ` need not be additive: it
obeys Leibniz's rule along a field homomorphism `φ`, and `δ (a + b) - δ a - δ b` lies in a given
`W`-module `A` for `a, b ∈ W` (`IsDerivationMod`). Logarithmic then means `δ a / φ a ∈ A`. Modulo
`A`, the map `δ` is additive on `W` and the claim is that the `δ t / φ t` vanish.
A step of local uniformisation puts `T` in a set on
which they all vanish once `n` suitable ones do (`IsLogFrame`).

Reference: Temkin, Metrization of differential pluriforms on Berkovich analytic spaces, 2016, Lemma
5.4.3, Theorems 5.5.15(ii) and 5.5.18; Gabber–Ramero, Almost Ring Theory, 2003, Lemma 6.5.12 of the
arXiv version.
-/

open Set IntermediateField Polynomial Size

variable {k E K L : Type} [Field k] [Field E] [Field K] [Field L] [Algebra k L] [Algebra E L]
  [Algebra K L] {W : ValuationSubring L}

namespace FunctionField

variable [CharZero k] (hW : W.IsOver k) (T : Set L) [Finite T]
include hW

/-- **Finitely many logarithmic derivatives can be tested on `n` functions.** Let the `n` functions
`τ` be algebraically independent over `K`, and the members of the finite set `T` algebraic over
`E(τ)`. There are `n` functions `y`, algebraically independent over `K`, with the following
property. Let `δ` obey Leibniz's rule along `φ` and be additive on `W` modulo a `W`-module `A`
(`IsDerivationMod`). If `δ a / φ a ∈ A` for all `a` in `E` and in `y`, then this holds for all
`a ∈ T`. -/
theorem exists_algebraicIndependent_logDeriv_mem [Algebra E K] [IsScalarTower E K L] {ι : Type}
    [Fintype ι] {τ : ι → L} (hτ : AlgebraicIndependent K τ)
    (algebraic : ∀ t ∈ T, IsAlgebraic (Algebra.adjoin E (range τ)) t) :
    ∃ y : ι → L, AlgebraicIndependent K y ∧ ∀ {B : Type} [Field B] {φ : L →+* B} {A δ},
      IsDerivationMod W φ A δ → (∀ a : E, δ (algebraMap E L a) / φ (algebraMap E L a) ∈ A) →
      (∀ i, δ (y i) / φ (y i) ∈ A) → ∀ t ∈ T, δ t / φ t ∈ A := by
  -- At some level `s` the members of `T` and `τ` are small roots. They lie in a set `U` with a
  -- logarithmic frame `y`, so it suffices to test on `y`.
  have := Algebra.charZero_of_charZero k L
  have := (algebraMap K L).charZero
  obtain ⟨C, late⟩ := exists_subset_smallPolyRoots 𝒮 T.toFinite algebraic
  obtain ⟨s, T_small⟩ := late.exists
  obtain ⟨U, ⟨contains : smallPolyRoots (𝒮 s) (algebraMap E L '' C ∪ range τ) ⊆ U, -⟩,
      y, frame : IsLogFrame E W U _ (range y)⟩ :=
    exists_isLogFrame_smallPolyRoots (C := C) (τ := τ) (hW.of_tower ℚ) absorbs_id le_rfl
  -- The classes of the `δ a / φ a` modulo `A` form a logarithmic derivation.
  have controls {B : Type} [Field B] {φ : L →+* B} {A δ} (h : IsDerivationMod W φ A δ)
      (on_E : ∀ a : E, δ (algebraMap E L a) / φ (algebraMap E L a) ∈ A)
      (on_y : ∀ i, δ (y i) / φ (y i) ∈ A) {t} (ht : t ∈ U) : δ t / φ t ∈ A := by
    obtain ⟨_, hξ⟩ := h.exists_isLogDerivationUpTo U _
    simpa using frame hξ (by simpa using on_E) (by simpa using on_y) t ht
  -- A derivation over `K(y)` vanishes on `τ`. So `τ` is algebraic over `K(y)`, and `y` is
  -- independent.
  have dependent (i) : IsAlgebraic (Algebra.adjoin K (range y)) (τ i) := by
    rw [← isAlgebraic_adjoin_iff, Derivation.isAlgebraic_adjoin_iff]
    intro δ kills
    have derivation : IsDerivationMod W (.id L) ⊥ δ := ⟨by simp, by simp, δ.leibniz⟩
    have zero : δ (τ i) / τ i = 0 :=
      controls derivation (by simp [IsScalarTower.algebraMap_apply E K L]) (by simp [kills])
        (contains (by small))
    simpa [hτ.ne_zero] using zero
  exact ⟨y, hτ.of_isAlgebraic_of_card_le dependent le_rfl,
    fun h on_E on_y t ht ↦ controls h on_E on_y (contains (T_small ht))⟩

/-- **Logarithmic derivations stay logarithmic on algebraic functions.** If `D a / a ∈ W` for all
`a` in the subfield `K`, then `D t / t ∈ W` for all `t` algebraic over `K`. -/
theorem logDeriv_mem_of_isAlgebraic {D : Derivation k L L}
    (hD : ∀ a : K, D (algebraMap K L a) / algebraMap K L a ∈ W) {t : L} (ht : IsAlgebraic K t) :
    D t / t ∈ W := by
  -- The set `{t}` is algebraic over `K(τ)` for the empty family `τ`. So its logarithmic frame `y`
  -- is empty, and being logarithmic on `K` is all there is to test.
  obtain ⟨y : Empty → L, -, frame⟩ := exists_algebraicIndependent_logDeriv_mem (E := K) (K := K)
    hW {t} (τ := Empty.elim) algebraicIndependent_empty_type
    (by simpa using ht.extendScalars (algebraMap K _).injective)
  have on_y (i) : D (y i) / y i ∈ W := i.elim
  exact frame (isDerivationMod D) hD on_y t rfl

/-- Let `L / K` be algebraic, let `zᵢ ∈ K`, and let `δⱼ` be as many derivations of `K` with
`δⱼ a / a ∈ W` for all `a ∈ K` (this is `IsTangentAt univ` at `W ∩ K`). Then there are derivations
`Dⱼ` of `L` with `Dⱼ t / t ∈ W` for all `t ∈ L` and the same Jacobian determinant,
`det (Dⱼ zᵢ) = det (δⱼ zᵢ)`: the top form `dz₁ ∧ ⋯ ∧ dzₙ` has the same value on both families. -/
theorem exists_logarithmic_jacobian_eq [Algebra k K] [IsScalarTower k K L] [Algebra.IsAlgebraic K L]
    {σ : Type} [Fintype σ] [DecidableEq σ] {z : σ → K} {δ : σ → Derivation k K K}
    (log : ∀ i, IsTangentAt univ (W.comap (algebraMap K L)) (δ i)) :
    ∃ D : σ → Derivation k L L, (∀ i, IsTangentAt univ W (D i)) ∧
      jacobian D (algebraMap K L ∘ z) = algebraMap K L (jacobian δ z) := by
  -- The extensions of the `δ i` are logarithmic on `K`, hence on the algebraic extension `L`.
  choose D (extension : ∀ i, (D i).Extends (δ i)) using
    fun i ↦ (δ i).exists_extension_algHom (IsScalarTower.toAlgHom k K L)
  have on_K (i a) : D i (algebraMap K L a) / algebraMap K L a ∈ W := by
    simpa [extension i a] using (log i).logDeriv_mem a
  have on_L (i) : IsTangentAt univ W (D i) := fun a _ _ ↦
    logDeriv_mem_of_isAlgebraic hW (on_K i) (Algebra.IsAlgebraic.isAlgebraic a)
  exact ⟨D, on_L, jacobian_hom_comp extension z⟩

/-- **Logarithmic derivations extend.** Let `D` be a derivation of the subfield `K` with
`D a / a ∈ W` for all `a ∈ K`. For each finite set `T` in `L`, some extension `D'` of `D` to `L` has
`D' t / t ∈ W` for all `t ∈ T`. -/
theorem exists_extends_logDeriv_mem [Algebra k K] [IsScalarTower k K L] {D : Derivation k K K}
    (hD : ∀ a, algebraMap K L (D a / a) ∈ W) :
    ∃ D' : Derivation k L L, D'.Extends D ∧ ∀ t ∈ T, D' t / t ∈ W := by
  -- There are independent functions `y`, as many as in a largest independent subset `I` of `T`,
  -- such that a derivation that is logarithmic on `K` and on `y` is so on `T`. Take an
  -- extension of `D` that vanishes on `y`.
  have := Algebra.charZero_of_charZero k K
  obtain ⟨I, independent, algebraic⟩ := exists_algebraicIndependent_restrict K ((↑) : T → L)
  have := Fintype.ofFinite I
  obtain ⟨y, hy, frame⟩ :=
    exists_algebraicIndependent_logDeriv_mem (E := K) hW T independent (algebraic ⟨·, ·⟩)
  obtain ⟨D', extension, kills⟩ := D.exists_extends hy 0
  have on_K (a) : D' (algebraMap K L a) / algebraMap K L a ∈ W := by simpa [extension a] using hD a
  have on_y (i) : D' (y i) / y i ∈ W := by simp [kills]
  exact ⟨D', extension, frame (isDerivationMod D') on_K on_y⟩

/-- **Euler's operator `s d/ds` lifts.** Let `W` be a valuation ring of `L` over `k`, let `s` be
transcendental over `k`, and let `s P′(s) / P(s) ∈ W` for all `P ≠ 0` in `k[X]`, as holds if `s` has
a pole at `W`. For each finite set `T` some derivation `E` of `L` over `k` has `E s = s`, and
`E t / t ∈ W` for all `t ∈ T`. -/
theorem exists_apply_eq_self_logDeriv_mem {s : L} (hs : Transcendental k s)
    (logarithmic : ∀ P : k[X], P ≠ 0 → P.derivative.aeval s * s / P.aeval s ∈ W) :
    ∃ E : Derivation k L L, E s = s ∧ ∀ t ∈ T, E t / t ∈ W := by
  -- The operator `D = x d/dx` of the field `k(s)` is logarithmic on polynomials, hence on
  -- fractions.
  let x := AdjoinSimple.gen k s
  obtain ⟨D, -, euler : D x = x⟩ :=
    (0 : Derivation k k k).exists_extends_apply_eq (s := x) (mt isAlgebraic_iff.1 hs) x
  let O := W.comap (algebraMap k⟮s⟯ L)
  have polynomial (P : k[X]) (ne : P.aeval x ≠ 0) : D (P.aeval x) / P.aeval x ∈ O := by
    simpa [O, x, euler, ← aeval_algebraMap_apply] using logarithmic P (ne_zero_of_map ne)
  have fraction (a) : D a / a ∈ O := by
    obtain ⟨P, Q, rfl⟩ : ∃ P Q : k[X], a = P.aeval x / Q.aeval x := by
      simpa [x, Subtype.ext_iff] using (mem_adjoin_simple_iff k _).1 a.2
    by_cases! zero : P.aeval x = 0 ∨ Q.aeval x = 0
    · simp [div_eq_zero_iff.2 zero]
    · rw [D.logDeriv_div zero.1 zero.2]
      exact sub_mem (polynomial P zero.1) (polynomial Q zero.2)
  obtain ⟨E, extension, log⟩ := exists_extends_logDeriv_mem hW T fraction
  exact ⟨E, by simpa [euler] using! extension x, log⟩

end FunctionField
