import Lib.Elimination.Tactic
import Lib.Elimination.Specialization.SmallPartner
import Lib.Projective.Hypersurface.Isomorphism
import Lib.Valuation.ZariskiRiemann.Compact

/-!
# Translates of a form with good reduction

This file compares the good reduction of the translates of a form at all valuation rings of a field
at once. Let `F` be a form of degree `d` in `n` variables over a field `K`. A translate of `F` is a
form `F ∘ g` with `g ∈ GL n`, and `F` is smooth over a valuation ring `O` of `K` if it has
coefficients in `O` and defines a smooth hypersurface over `O`. Whether this holds depends only on
which quotients of integer polynomials in the coefficients, of bounded degree and height, lie in `O`
(`DefinesSmoothSystemOver.of_preservesIntegrality`).

There are two consequences. The condition on `O` is closed in the patch topology
(`eventually_not_isSmoothOver`). And if `K` is algebraically closed and some translate of `F` is
smooth over `O`, then so is one by a matrix from a finite set that does not depend on `O`, with
entries algebraic over the coefficients of `F` (`exists_small_isSmoothOver_pullback`). Both serve to
construct logarithmic forms on the moduli of hypersurfaces, in `Hypersurface.LogModuli`.

Reference: A. Robinson, Complete Theories, 1956 (algebraically closed valued fields are model
complete); Kuhlmann–Lombardi–Perdry, arXiv 2202.05512, Thm 3.1.
-/

open MvPolynomial Set Size Topology

namespace Hypersurface

open Form

variable {K : Type} [Field K] {n d : ℕ} {F : Form K n d} {O : ValuationSubring K}

/-- If `F` is not smooth over a valuation ring `O` of `K`, it is not smooth over the valuation rings
near `O` in the patch topology, in which the conditions `a ∈ O` are open and closed. -/
theorem eventually_not_isSmoothOver (singular : ¬ IsSmoothOver O F) :
    ∀ᶠ O' in 𝓝 O, ¬ IsSmoothOver O' F := by
  -- Smoothness depends only on which of the finitely many small roots over the coefficients are
  -- integral, and the rings near `O` contain the same ones.
  have near : ∀ᶠ O' in 𝓝 O, ∀ a ∈ smallPolyRoots (𝒮 (n + d + 60)) (range F), a ∈ O' ↔ a ∈ O :=
    (finite_smallPolyRoots (finite_range F)).eventually_all.2 fun a _ ↦ O.eventually_mem_iff a
  filter_upwards [near] with O' agree smooth
  -- Specialize along the identity of `K`, which is defined everywhere, from `O'` back to `O`.
  exact singular <| smooth.of_specialization (z := .ofRingHom (.id K)) absorbs_id
    𝒮.strictMono.le_apply (small := fun _ α ↦ mem_smallPolyRoots_of_mem (mem_range_self α))
    (defined := subset_univ _) fun a ha ↦ (agree a ha).1

variable (F) in
/-- **Good reduction is attained by a small translate.** Let `K` be algebraically closed. There is a
bound `𝒮 s` such that, whenever some translate of `F` is smooth over a valuation ring, so is a
translate by a matrix whose entries are roots of nonzero integer polynomials in the coefficients of
`F`, with degree and logarithmic height at most this bound (`smallPolyRoots`). -/
theorem exists_small_isSmoothOver_pullback [IsAlgClosed K] : ∃ s, ∀ O (g : GL (Fin n) K),
    IsSmoothOver O (F.pullback g) → ∃ h : GL (Fin n) K,
      (∀ i j, h i j ∈ smallPolyRoots (𝒮 s) (range F)) ∧ IsSmoothOver O (F.pullback h) := by
  -- Take a copy `z` of `g` and `F ∘ g` over the coefficients of `F` that keeps quotients of level
  -- `n + d + 30` integral, the level of a discriminant (`of_preservesIntegrality`). Its entries can
  -- be taken small roots `42` levels higher (`exists_preservesIntegrality_smallPolyRoots`).
  refine ⟨n + d + 30 + 42, fun O g smooth ↦ ?_⟩
  have size : n + d ≤ 𝒮 (n + d) := 𝒮.strictMono.le_apply
  let x : Fin n × Fin n ⊕ Exponent n d → K := Sum.elim g.val.uncurry (F.pullback g)
  -- There are `n²` entries, and at most `𝒮 (n + d + 5)` coefficients of each form.
  have card : (range F).ncard + Fintype.card (Fin n × Fin n ⊕ Exponent n d) ≤ 𝒮 (n + d + 30) := by
    rw [Fintype.card_sum]
    small [card_exponent_le absorbs_id size]
  obtain ⟨z, roots, keeps⟩ : ∃ z, range z ⊆ smallPolyRoots (𝒮 (n + d + 30 + 42)) (range F) ∧
      PreservesIntegrality 𝒮 (n + d + 30) O O (graphOn id (range F) ∪ pairs x z) :=
    exists_preservesIntegrality_smallPolyRoots O absorbs_id (finite_range F) card x
  -- The copy consists of an invertible matrix `h` and of `F ∘ h`, which is smooth like `F ∘ g`.
  let h : Matrix (Fin n) (Fin n) K := .of fun i j ↦ z (.inl (i, j))
  set S := graphOn id (range F) ∪ pairs x z
  have fixed (α) : (F α, F α) ∈ S := .inl ⟨_, mem_range_self α, rfl⟩
  have copied (i) : (x i, z i) ∈ S := .inr (mem_range_self i)
  have alike : SameSmallRelations (𝒮 (n + d + 6)) S :=
    keeps.sameSmallRelations.mono (𝒮.mono (by omega)) le_rfl
  obtain ⟨ne : h.det ≠ 0, eq : F.pullback h = z ∘ .inr⟩ :=
    pullback_eq_of_sameSmallRelations (g := g) (g' := h) size alike fixed
      (fun i j ↦ copied (.inl (i, j))) fun α ↦ copied (.inr α)
  have smooth_copy : IsSmoothOver O (z ∘ .inr) :=
    smooth.of_preservesIntegrality size keeps fun _ α ↦ copied (.inr α)
  exact ⟨.mkOfDetNeZero h ne, fun i j ↦ roots (mem_range_self _), eq ▸ smooth_copy⟩

end Hypersurface
