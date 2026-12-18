import Lib.MixedDomain.Model.SpecialStructure
import Lib.Optimal.PilaZannier.LargeOrbits
import Lib.Optimal.Complexity.Small
import Lib.Projective.Cone.BoundedEquations
import Lib.NumberField.Discriminant.SmallField
import New.Shimura.CanonicalTower.EffectiveTower

/-!
# Bounded theta towers

The Zilber–Pink conjecture for mixed Shimura varieties is proved in projective models by theta
functions, and its effective form needs bounds for these models; the folder `ThetaModel` supplies
them. This file names the bounds. `Uniformized`, `Moderate` and `DiscGrowth`, in this order, check
what the results on Galois orbits and Ax–Schanuel ask of a model. `CentralQuotient`, which stands
alone, divides by subtori. `Torsion` and then `Effective` bound the equations of special
subvarieties (the main theorem, `mem_cone_conjugates_of_eval_eq_zero`, is in `Effective`), and
`Heisenberg` constructs the models that are used.

Here `M` is a mixed datum. Its domain `X × V_ℝ × W_ℂ` has points `(y, v, s)`: `y` lies in the
hermitian symmetric domain `X`, `v` gives a point of the abelian variety over `y`, and
`exp (2 π i s)` one of the torus. For the upper half plane, `V = ℤ²` and `W = ℤ`, the variety at
neat level is a `𝔾_m`-torsor over a universal elliptic curve. The main result of this file
(`ConstantsLE.exists_isHomogeneous_separating`) is that special subvarieties of bounded complexity
have equations of bounded degree, in a uniform way: one form separates a vector `w` off the boundary
from all those that miss it, which `Effective` applies to the Galois conjugates of one of them. Each
is the image of a weakly special subdomain through a torsion point, to which the degree bound of
`Lib.MixedDomain.Model.Degree` applies. They are few, so one can multiply their equations.

## Glossary

* pure tower (`pureTower`): a projective model of the pure Shimura variety over a number field
  `ℚ(ζ)`, with the Galois action on the tower of its congruence covers.
* theta tower (`ThetaTower`): an embedding `θ` of the quotient of the mixed domain by an arithmetic
  group `Γ`, by products of theta functions and coordinates of a pure tower.
* boundary (`boundary`): the common zeros of certain monomials in the coordinates; there `y` tends
  to a cusp, or a coordinate of the torus to `0` or `∞`.
* bounded tower (`ConstantsLE b`): the one number `b` bounds all constants of the model.
* complexity (`IsSpecialOfComplexityLE`): a bound for the entries of integral vectors that span the
  Lie algebra of a special subvariety; for the subtorus `{(t ^ a, t ^ b)}` of `𝔾_m²`, a bound for
  `|a|` and `|b|` if `a` and `b` are coprime.
* scale (`GrowthScale`): two sequences `σ.dim t ≤ σ t` with `σ t ^ σ.dim t ≤ σ (t + 1)` and
  `2 σ.dim t ≤ σ.dim (t + 1)`, such as
  `2 ^ (t + 1)` and `2 ^ (2 ^ ((t + 1) ^ 2))`. The first bounds ranks and exponents (it is not the
  dimension of a space), the second degrees and heights.
* absorbs: `σ.Absorbs f` says that `x ≤ σ t` implies `f x ≤ σ.dim (t + 1)`. The weaker
  `σ.DimAbsorbs f` asks this only for `x ≤ σ.dim t`; it also holds in scales `(N + 2) ^ σ t` of
  polynomial bounds in a large number `N`.
* small: at most `σ (s + c)` for a numeral `c`, when the data are at most `σ s`. These numerals are
  crude and immaterial. The index `s` is unrelated to the coordinate `s` of a point.
-/

open Matrix Set Size
open scoped Pointwise

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β}

namespace ThetaTower

/-! ### Bounded towers -/

variable (𝒯 : M.ThetaTower)

/-- The theta tower is bounded by `b`: the datum, the number of coordinates of the model, and the
constants of effectivity and reduction theory of the pure tower are at most `b`. It is the standing
hypothesis of the effective statements on the model. It is a theorem for the towers that are used
(`exists_thetaTower_heisenberg_constantsLE` in `Heisenberg`): effective pure towers exist
(`exists_congruenceTower_isSmall`, `CongruenceTower.IsSmall.isEffective`), and reduction theory
follows from effectivity (`constantsLE_of_isEffective` in `Effective`). -/
structure ConstantsLE (b : ℕ) : Prop where
  /-- The pure tower is effective: `b` bounds its equations and a generator `ζ` of its field of
  definition. A point at distance at least `exp (-Y)` from the cusps has a translate of norm at most
  `b (1 + Y) ^ b`; the cover of level `2 ^ j` has degree at most `(2 · 2 ^ j) ^ b`; and a point over
  a number field `k` of degree `d` has height at most `b ((1 + log d) ^ b + log |disc k| / d)`, a
  bound of Szpiro type with the discriminant in place of the conductor (`HasSzpiroBound`). -/
  pure : 𝒯.pureTower.IsEffective b
  /-- Reduction theory: each orbit of the pure group meets the Siegel set with constant `b` of the
  standard basis (the matrix `1`). -/
  siegelSetCovers : M.pure.SiegelSetCovers 𝒯.pureTower.Γ b
  /-- The ranks, the structure constants of `𝔢`, the entries of its action on `V` and the norm of
  the base point are at most `b`. -/
  datum : M.SizeLE b
  /-- The model has at most `b` homogeneous coordinates. -/
  card_le : Fintype.card 𝒯.model.κ ≤ b

variable {𝒯} {b : ℕ} {p : M.Point}

theorem ConstantsLE.mono {b' : ℕ} (bounded : 𝒯.ConstantsLE b) (le : b ≤ b') : 𝒯.ConstantsLE b' where
  pure := bounded.pure.mono le
  siegelSetCovers := bounded.siegelSetCovers.mono le
  datum := bounded.datum.mono le
  card_le := bounded.card_le.trans le

/-- **Reduction theory passes to the mixed domain.** Let `b = σ s` bound the tower (`ConstantsLE`),
which includes reduction theory for the pure group. Then every point has a translate `(y, v, s)`
under `Γ` that is reduced: `y` lies in the Siegel set of size `b` (`HermitianDatum.siegelSet`, an
analogue of the fundamental domain of `SL₂(ℤ)`), and `‖v‖` and all `|Re s_k|` are at most `b`. -/
theorem ConstantsLE.exists_smul_mem_reducedSet {σ : GrowthScale} {s} (bounded : 𝒯.ConstantsLE (σ s))
    (hp : p ∈ M.domain) : ∃ a ∈ 𝒯.Γ, a • p ∈ M.reducedSet (σ s) :=
  ThetaTower.exists_smul_mem_reducedSet (σ.two_le s) (bounded.siegelSetCovers hp)

/-- **A special subdomain of small complexity is a small slice.** Let `X_U` be the set of points
with Hodge cocharacter in `U_ℂ`, for a rational subalgebra `U`; it is nonempty, as it contains `p`.
For `q ∈ X_U` it is the *slice* through `q` in the direction of `U`, the set of points whose
cocharacter differs from that of `q` by an element of `U_ℂ`. The degree of the image of a slice
depends on the numbers listed in `IsSmallSlice`: the datum, the Siegel set, generators of `U`,
`Im q.s` and the pure slice below. Let `σ.dim s` bound the constants of the tower
and `σ s` the entries of integral generators of `U`; `hσ` says `2 ^ σ.dim t ≤ σ.dim (t + 1)`. Then
`X_U` is the slice through a point `q` for which these numbers are at most `σ (s + 25)`. -/
theorem ConstantsLE.exists_isSmallSlice {σ : GrowthScale} {s U} (bounded : 𝒯.ConstantsLE (σ.dim s))
    (hσ : σ.DimAbsorbs (2 ^ ·)) (small : U.SpanSizeLE (σ s)) (hp : p ∈ specialSubdomain U) :
    ∃ q, specialSubdomain U = slice U q ∧ 𝒯.IsSmallSlice U q σ (s + 25) := by
  -- Take a torsion point `q` of `X_U`, at which `Im s = 0`.
  obtain ⟨l, m, hq⟩ := exists_torsionPoint_mem_specialSubdomain hp
  set q := M.torsionPoint p.y l m
  have real : Complex.im ∘ q.s = 0 := by simp [q, torsionPoint, Function.comp_def, ← Pi.zero_def]
  have stable : IsNormalizedBy U q := isNormalizedBy_of_mem_specialSubdomain hq
  -- The pure part of `U` has small generators, hence a small denominator, so its slice is small.
  have den : M.pure.den (purePart U) ≤ σ (s + 20) := bounded.datum.den_purePart_le small
  have discr : M.pure.DiscrLE σ (s + 25) := (bounded.datum.pure.discrLE hσ).mono (by omega)
  have pure : M.pure.IsSmallSlice (purePart U) q.y σ (s + 25) :=
    stable.purePart.isSmallSlice discr (y_mem_realSpan_purePart hq) (den.trans (by small))
  exact ⟨q, (slice_eq_specialSubdomain hq).symm, {
    datum := bounded.datum.mono (by small)
    siegelSetCovers := bounded.siegelSetCovers.mono (by small)
    isNormalizedBy := stable
    spanSizeLE := small.mono (by small)
    norm_im_le := by simp [real]
    pure := pure }⟩

/-- **Special subvarieties of small complexity have equations of small degree.** Let `σ.dim s` bound
the constants of the theta tower, for a scale with `2 ^ σ.dim t ≤ σ.dim (t + 1)`. Let the vector `w`
lie off the boundary, the common zeros of the monomials `∏ j ∈ B, x j`. Consider all special
subvarieties of complexity at most `σ s` whose affine cones miss `w`. One homogeneous polynomial of
degree at most `σ (s + 726)` vanishes on all of them and not at `w`. -/
theorem ConstantsLE.exists_isHomogeneous_separating {σ : GrowthScale} {s}
    (bounded : 𝒯.ConstantsLE (σ.dim s)) (hσ : σ.DimAbsorbs (2 ^ ·)) {w : 𝒯.model.κ → ℂ}
    (off : IsOffZeroLocus 𝒯.boundary w) :
    ∃ k ≤ σ (s + 726), ∃ F : MvPolynomial _ ℂ, F.IsHomogeneous k ∧ F.eval w ≠ 0 ∧
      ∀ S, IsSpecialOfComplexityLE 𝒯.Γ S (σ s) → w ∉ 𝒯.model.cone S → F ∈ 𝒯.model.ideal S := by
  -- These subvarieties form a set `A` with few members.
  let A := {S | IsSpecialOfComplexityLE 𝒯.Γ S (σ s) ∧ w ∉ 𝒯.model.cone S}
  have few : A.encard ≤ σ (s + 10) :=
    (encard_le_encard fun _ => And.left).trans (encard_isSpecialOfComplexityLE_le bounded.datum)
  have := (finite_of_encard_le_coe few).fintype
  have card_le : Fintype.card A ≤ σ (s + 10) := mod_cast (coe_fintypeCard A).trans_le few
  -- Each is the image of a small slice. If `w` satisfied its equations of small degree, it would
  -- lie in the closure of the cone, hence in the cone.
  have equation (S : A) : ∃ k ≤ σ (s + 725), ∃ F : MvPolynomial _ ℂ,
      F.IsHomogeneous k ∧ F ∈ 𝒯.model.ideal S ∧ F.eval w ≠ 0 := by
    obtain ⟨_, ⟨U, ⟨p, hp⟩, small, rfl⟩, notMem⟩ := S
    obtain ⟨q, eq, slice⟩ := bounded.exists_isSmallSlice hσ small hp
    simp only [QuasiProjectiveModel.ideal, eq, cone_orbit slice_subset_domain] at notMem ⊢
    by_contra! vanish
    have system : 𝒯.IsLinearSystem (PolarizedMixedDatum.slice U q) (σ (s + 25)) 𝒯.θ :=
      (isLinearSystem_θ bounded.pure.mem_growthLE).mono (by small [bounded.datum.genus_le])
    have closure := (system.isImmersed_cone slice.isNormalizedBy).isCutOutBy_forms
      (slice.projectsToDegree system) w fun F mem ⟨k, le, hF⟩ => vanish k le F hF mem
    exact notMem (𝒯.mem_cone slice.isNormalizedBy off closure)
  -- Multiply the violated equations.
  choose k le F form mem ne using equation
  have degree : ∑ S, k S ≤ σ (s + 726) := by small [card_le, le]
  have common (S : A) : ∏ S, F S ∈ 𝒯.model.ideal S := Ideal.prod_mem _ (Finset.mem_univ S) (mem S)
  exact ⟨_, degree, ∏ S, F S, .prod _ F k fun S _ => form S,
    by simpa [Finset.prod_eq_zero_iff] using ne, fun S hS notMem => common ⟨S, hS, notMem⟩⟩

end ThetaTower

end PolarizedMixedDatum
