import Lib.Automorphic.Model
import Lib.Hermitian.Adele.Level
import Lib.Hermitian.Model.Closed
import Lib.Hermitian.SliceConjugation.Stable
import Lib.Automorphic.Jet.GradientPoles
import Lib.Automorphic.Tower.Marking
import Lib.Automorphic.Meromorphic.Modular
import Lib.Automorphic.Series.Separation
import Lib.Derivation.Jacobian

/-!
# Canonical towers: the definition

This file defines the towers of arithmetic quotients that play the part of canonical models of
Shimura varieties.

A datum `D` is a Lie algebra `𝔤` of rank `n` over `ℤ` with a base point in its hermitian symmetric
domain. A *tower* `T` (`CongruenceTower`) is a projective embedding `θ` of an arithmetic quotient,
the *lowest model*, with a relation `Marking τ y y' u`: the automorphism `τ` of `ℂ` over `ℚ(ζ)`
carries the image of `y` to that of `y'` and changes level structures by `u ∈ Aut(𝔤 ⊗ ℤ̂)`,
`u ≡ 1 mod M`. The tower is *canonical* (`CongruenceTower.IsCanonical`) if `θ` consists of forms
over `ℚ̄` that span the cusp forms of one weight `k` for `Γ(M)`, if `HasPrincipalModels` holds, and
if the markings come from automorphisms of the ring of forms of all levels. `CanonicalTower.Small`
adds bounds on the data, `Lib.Automorphic.Tower.Symmetry` begins their Galois theory, and
`New.Period.IntegralModel` studies them over `ℤ`.

## Glossary

* *Ring of forms*: the sums `∑ f_j X ^ j` of cusp forms over `ℚ̄` of weight `k j` and any level,
  with `f_0` a constant.
* *Hecke map*: the action on forms of an element of `G(ℚ)`, the rational automorphisms of `𝔤` that
  preserve the domain, or of its closure `𝒜` in `GL_n(𝔸_f)`.
* *Symmetry*: an automorphism of the ring of forms that fixes `ζ` and permutes the Hecke translates
  of `θ`, with its adelic matrix.
* *Deck group*: the symmetries that fix `θ`, that is, with matrix `≡ 1 mod M`.
* *Joint translations* of two complex points: Hecke maps by which one `ρ ∈ Aut ℂ` moves them.
* *Small tower*: a canonical tower over a quasi-split datum, of very divisible level, whose level,
  lowest model and `ζ` have bounded size.
* *Effective tower*: one number controls the size of the embedding, of `ζ` and of the covers of
  level `2 ^ j`, the points near the boundary and the heights of algebraic points.

Reference: Milne, Canonical models of (mixed) Shimura varieties and automorphic vector bundles,
1990, II Theorem 6.1. The notion here is weaker: there is no reflex field and no reciprocity law.
-/

open Matrix IntermediateField

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n}

namespace CongruenceTower

variable (T : D.CongruenceTower)

/-- The Wronskian charts of the lowest model: affine open sets `θ_(J 0) ≠ 0` with the étale
coordinates `θ_(J i) / θ_(J 0)` (`Model.WronskianChart`). -/
abbrev WronskianChart : Type := T.baseModel.Atlas T.weight

/-- A *canonical tower*: the Galois action on its points and level structures comes from
automorphisms of its ring of modular forms. This imitates the canonical model of a Shimura variety;
the example to have in mind is the tower of modular curves `X(N)`, `M ∣ N`, over `X(M)`. The first
parent provides models over `ℚ̄` of arbitrarily deep level and Hecke maps that detect levels. The
second says that the lowest model is given by forms over `ℚ̄` of weight `k` for the group `Γ(M)`. -/
class IsCanonical : Prop extends D.HasPrincipalModels T.weight,
    isPrincipal : T.baseModel.IsPrincipal T.weight T.M where
  /-- The monomials in `θ` that cut out the boundary are first coordinates of charts. -/
  boundary_eq : ∀ B ∈ T.boundary, ∃ J : T.WronskianChart, {J 0} = B
  /-- `τ` carries `y` to `y'` and level structures by `u` if and only if `u` is the adelic matrix of
  an automorphism `κ` of the ring that fixes `θ` and `ζ` and has `(κ F)(y') = τ (F(y))` for all
  forms `F`, up to scale. -/
  marking_iff {τ y y' u} : T.Marking τ y y' u ↔ ∃ hy hy', ∃ p : isPrincipal.Symmetry T.zeta,
    p.IsMarking τ ⟨y, hy⟩ ⟨y', hy'⟩ ∧ u.1 = p.adelicMatrix

variable {T} in
/-- A point of projective space off the boundary, with its affine coordinates in `P`, lies in one
of the Wronskian charts with its affine coordinates in `P`. -/
theorem IsCanonical.exists_inChart [T.IsCanonical] {v : T.baseModel.κ → ℂ} {P : Set ℂ}
    (off : IsOffZeroLocus T.boundary v P) : ∃ J : T.WronskianChart, InChart v (J 0) P := by
  obtain ⟨B, hB, chart⟩ := off
  obtain ⟨J, rfl⟩ := boundary_eq B hB
  exact ⟨J, chart _ (Finset.mem_singleton_self _)⟩

end CongruenceTower

end HermitianDatum

