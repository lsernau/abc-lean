import Lib.Derivation.Taylor
import Lib.Elimination.Alike
import Lib.Field.Transcendence.Dimension
import Lib.Valuation.Gauss.Norm
import Lib.Valuation.Derivation.LogChainRule
import Lib.Valuation.Derivation.LogDual
import Lib.Valuation.Derivation.Modulo

/-!
# Derivations of an algebraic extension of a valued field

This file bounds a derivation on an algebraic extension of a valued field. Let `L` be a field with a
valuation `|·|`, written multiplicatively, and let `D` be a derivation of `L`. Say that `D` *does
not increase values* on a subfield `K` if `|D a| ≤ |a|` for all `a ∈ K`.

If this holds and `L / K` is separable of degree `d`, then `d! D` maps the valuation ring into
itself (`ValuationSubring.factorial_mul_derivation_mem`). So does `D` if the residue
characteristic is zero or exceeds `d`. This is an analogue for derivations of Hensel's bound on the
different. The classes of the `D a / a` modulo the valuation ring form a logarithmic derivation
(`exists_isLogDerivationUpTo`, also used in `Lib.Resolution.LogExtension`); apply
`Lib.Valuation.Derivation.LogChainRule` at the root `u` of the minimal polynomial.
`Lib.StableReduction.Models.Differential` uses the bound for the derivation `d/dx` on a cover of the
line with coordinate `x`; it is also used in `New.Faltings.Shafarevich.GeneralType.GaloisDescent`.

Reference: Serre, Local Fields, 1979, ch. III, §6 (Hensel's bound on the different); compare Ax,
Zeros of polynomials over local fields, 1970.
-/

open IntermediateField Module Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Logarithmic derivatives modulo `A`.** Let `δ` obey Leibniz's rule along a map of fields `φ`
and be additive on the valuation ring `W` up to errors in a subgroup `A` of `B` that is stable under
`φ W` (`IsDerivationMod`); the model is a derivation, with `φ = id` and `A = W`. Let `ξ a` be the
class of `δ a / φ a` in `B ⧸ A`. Then `B ⧸ A` has a structure of `W`-module with this property
(`IsLogDerivationUpTo`): if `∑ tᵢ = 0`, where each `tᵢ ∈ W` is a common factor `g` times a product
of at most `N` members `a` of `U`, then `∑ᵢ tᵢ • ∑ₐ ξ a = 0`. The set `U` and `N` are arbitrary. -/
theorem FunctionField.IsDerivationMod.exists_isLogDerivationUpTo {W : ValuationSubring L}
    {B : Type*} [Field B] {φ : L →+* B} {A δ} (h : IsDerivationMod W φ A δ) (U : Set L) (N : ℕ) :
    ∃ _ : Module W (B ⧸ A), IsLogDerivationUpTo W U N fun a ↦ (↑(δ a / φ a) : B ⧸ A) := by
  -- Let `W` act through `φ`. Modulo `A` the map `δ` is additive on `W`.
  let := (φ.comp W.subtype).toAlgebra
  let A' : Submodule W B := { A with smul_mem' r := h.mul_mem r r.2 _ }
  let d : W →+ B ⧸ A' := .mk' (fun r ↦ A'.mkQ (δ r)) fun a b ↦
    (Submodule.Quotient.eq _).2 (h.sub_mem a a.2 b b.2)
  let ξ (a) := A'.mkQ (δ a / φ a)
  suffices IsLogDerivationUpTo W U N ξ from ⟨_, this⟩
  -- Logarithmic derivatives add up on products.
  have log (s : Multiset L) : δ s.prod = φ s.prod * (s.map fun a ↦ δ a / φ a).sum := by
    induction s using Multiset.induction with
    | empty => simpa using h.leibniz 1 1
    | cons a s ih =>
      obtain rfl | ne := eq_or_ne a 0
      · simpa using h.leibniz 0 0
      · have : φ a ≠ 0 := (map_ne_zero φ).2 ne
        simp [h.leibniz, ih, field, add_comm]
  -- This gives `d` on each term of a relation, and `d` is additive.
  intro ι _ s g t _ terms sum
  have term (i) : d (t i) = t i • (ξ g + ((s i).map ξ).sum) := by
    have factors : t i = (g ::ₘ s i).prod := by simp [terms]
    calc A'.mkQ (δ (t i))
      _ = t i • A'.mkQ ((g ::ₘ s i).map fun a ↦ δ a / φ a).sum := by
        rw [← map_smul, Algebra.smul_def, factors, log, ← factors]
        rfl
      _ = _ := by simp [ξ, map_multiset_sum, -Submodule.mkQ_apply]
  calc ∑ i, t i • ((s i).map ξ).sum = d (∑ i, t i) - (∑ i, t i) • ξ g := by
        simp [term, Finset.sum_add_distrib, Finset.sum_smul]
    _ = 0 := by simp [sum]

open scoped Nat

open Size FunctionField in
/-- **A bound for wild ramification.** Let `|·|` be the valuation of a valuation ring `O` of `L`,
and let the derivation `D` satisfy `|D a| ≤ |a|` for all `a ∈ K`. If `L / K` is separable of degree
`d`, then `d! D` maps `O` into `O`. -/
theorem ValuationSubring.factorial_mul_derivation_mem [FiniteDimensional K L]
    [Algebra.IsSeparable K L] {k : Type*} [Field k] [Algebra k L] (O : ValuationSubring L)
    (D : Derivation k L L)
    (base : ∀ a : K, O.valuation (D (algebraMap K L a)) ≤ O.valuation (algebraMap K L a))
    {u : L} (hu : u ∈ O) : (finrank K L)! * D u ∈ O := by
  -- Modulo `O` the map `a ↦ D a / a` is a logarithmic derivation that vanishes on `K`. Apply its
  -- chain rule to a polynomial over `K` with a simple root at `u`.
  set d := finrank K L
  -- By Cramer's rule the linear relations among members of the ring `S` of polynomials over `K` are
  -- spanned by those with coefficients in the image `G` of `K`.
  let G := (algebraMap K L).range
  let S := (mapRingHom (algebraMap K L)).range
  have cramer :
      HasSmallLinearRelations (2 ^ (d + 1)) (G : Set L) (smallPolyValues (d + 1) (S : Set L[X])) :=
    (hasSmallLinearRelations_repr (basisMonomials L) le_rfl le_rfl).mono
      (smallPolyValues_subset_subring le_rfl) <|
      (smallPolyValues_subset_subring le_rfl).trans <| Set.range_subset_iff.2 fun P i ↦
        mem_smallPolyValues_self Nat.one_le_two_pow ⟨_, (coeff_map _ i).symm⟩
  -- The classes `ξ a` of the `D a / a` modulo `O` vanish on `G`.
  let ξ (a : L) : L ⧸ O.toAddSubgroup := ↑(D a / a)
  have rests : ∀ a ∈ G, ξ a = 0 := Set.forall_mem_range.2 fun a ↦ by
    simpa [ξ] using O.logDeriv_mem_iff.2 (base a)
  obtain ⟨_, hξ⟩ : ∃ _ : Module O (L ⧸ O.toAddSubgroup),
      IsLogDerivationUpTo O (G ∪ eval u '' S) (d + 2) ξ :=
    (isDerivationMod D).exists_isLogDerivationUpTo ..
  -- The minimal polynomial `F` of `u` has a simple root at `u`.
  let F := (minpoly K u).map (algebraMap K L)
  have root : F.eval u = 0 := by simp [F]
  have slope : F.derivative.eval u ≠ 0 := by
    simpa [F] using
      (Algebra.IsSeparable.isSeparable K u).aeval_derivative_ne_zero (minpoly.aeval K u)
  -- The chain rule compares `A = X` with `Q = F`, two members of `S` of degree at most `d`. As
  -- `F(u) = 0`, the Newton step `F(u) / F'(u)` is the shorter one, and `ξ (F(u)) = 0`.
  have annihilates : (d ! : O) • ξ (X.eval u) = 0 :=
    hξ.factorial_smul_eq_zero cramer rests (Q := F) (closed := by simp [Set.MapsTo, S])
      (hA := ⟨X, map_X _⟩) (A_le := natDegree_X_le.trans finrank_pos)
      (hQ := ⟨_, rfl⟩) (Q_le := by simp [F, d, minpoly.natDegree_le])
      slope (shorter := by simp [root]) (vanishes := by simp [root, ξ])
  -- This says that `d! D u / u` lies in `O`. Multiply by `u`.
  have mem : d ! • (D u / u) ∈ O := by
    rwa [Nat.cast_smul_eq_nsmul, eval_X, ← QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.eq_zero_iff] at annihilates
  simpa [mul_assoc, D.div_self_mul_self] using O.mul_mem _ _ mem hu
