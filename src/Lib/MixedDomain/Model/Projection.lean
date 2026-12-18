import Lib.Optimal.UniformBounds
import Lib.MixedDomain.Model.SpecialStructure

/-!
# Projections of theta models

This file shows that a product of two mixed Shimura varieties projects to its factors compatibly
with special subvarieties, as arguments with graphs and fibre powers need. Let `M`, `M'` be mixed
Shimura data (`PolarizedMixedDatum`). Theta towers `𝒯`, `𝒯'` (`ThetaTower`) embed arithmetic
quotients of their domains in projective space, with special subvarieties `specialStructure`; the
tower `𝒯.prod 𝒯'` does so for the product, by products of coordinates. Write `d p` for the dimension
of the least special subvariety through `p` (`specialDim`).

Each projection `φ` has `d w - d (φ w) ≤ d r - d (φ r)` for all points `w` of the least special
subvariety through `r`, by the dimension formula for morphisms of data
(`specialDim_le_of_mem_conjugate`; `isSquare`, known, for a square). Over a given point `p` only
countably many pairs `(p, q)` have `d (p, q) ≤ d p`, as the Mumford–Tate algebra determines them
(`countable_setOf_specialDim_pair_le`). `New.Mixed.Descent.Arithmetic` and `New.Mixed.Optimal` use
these.

Reference: Barroero, Dill, Distinguished categories and the Zilber-Pink conjecture (arXiv 2021),
Lemma 6.7; Pink, A combination of the conjectures of Mordell-Lang and André-Oort, 2005, Facts 2.6.
-/

open Set

namespace PolarizedMixedDatum.ThetaTower

variable {n n' : ℕ} {α α' β β' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β'] {M : PolarizedMixedDatum n α β}
  {M' : PolarizedMixedDatum n' α' β'} {𝒯 : M.ThetaTower}

/-- Embed the product of two mixed Shimura varieties in projective space by the theta tower
`𝒯.prod 𝒯'`, over the number field `ℚ(ζ)`. Let the automorphism `τ` of `ℂ` fix `ζ`, and let the
image of `z` lie on the conjugate by `τ` of the special subvariety covered by the special subdomain
`X_R` of a rational subalgebra `R`. Then each projection lowers the dimension of the least special
subvariety through `z` (`specialDim`) by at most the dimension of its fibres on `X_R`
(`fibreDim`). -/
theorem specialDim_le_of_mem_conjugate {𝒯' : M'.ThetaTower} {τ : ℂ ≃+* ℂ}
    (fix : τ (𝒯.prod 𝒯').pureTower.ζ = (𝒯.prod 𝒯').pureTower.ζ) {R z}
    (hz : z ∈ (𝒯.prod 𝒯').model.conjugate τ (Zariski.orbit (𝒯.prod 𝒯').Γ (specialSubdomain R))) :
    specialDim z ≤ specialDim (Hom.fst M M' z) + (Hom.fst M M').fibreDim R ∧
      specialDim z ≤ specialDim (Hom.snd M M' z) + (Hom.snd M M').fibreDim R := by
  -- The point is conjugate to a point `w` of `X_R`, and so are its two components.
  obtain ⟨_, ⟨a, ha, w, hw, rfl⟩, same⟩ := hz
  replace same : (𝒯.prod 𝒯').model.IsConjugate τ w z := (isConjugate_smul ha hw.1).trans same
  obtain ⟨fix₁, fix₂⟩ := HermitianDatum.CongruenceTower.map_prodζ_iff.1 fix
  obtain ⟨first, second⟩ := isConjugate_prod_iff.1 same
  rw [specialDim_eq_of_isConjugate fix same, specialDim_eq_of_isConjugate fix₁ first,
    specialDim_eq_of_isConjugate fix₂ second]
  -- A projection lowers the dimension at `w` by that of its fibre on the least special subdomain,
  -- whose algebra lies in `R`.
  constructor <;> grw [← Hom.fibreDim_mono _ (mumfordTateAlgebra_le hw),
    Hom.specialDim_add_fibreDim_mumfordTateAlgebra _ hw.1]

/-- **The square of a mixed Shimura variety**, in the projective model `𝒯.prod 𝒯`, is a square in
the sense of `IsSquare`. Its coordinates are products of those of the factors. Let `d z` be the
dimension of the least special subvariety through `z`. If the one through `(x, y)` contains
`(p, q)`, then `d (p, q) - d p ≤ d (x, y) - d x` and `d (p, q) - d q ≤ d (x, y) - d y`. -/
theorem isSquare : 𝒯.specialStructure.IsSquare (𝒯.prod 𝒯).specialStructure Point.pair where
  pair_mem hp hq := pair_mem_domain_iff.2 ⟨hp, hq⟩
  segre x hx := by
    -- The coordinates of a pair `(p, q)` are proportional to the products `θ_i(p) θ_j(q)` selected
    -- by `c`, and are not all zero.
    obtain ⟨c, segre⟩ := 𝒯.exists_θ_prod_eq 𝒯
    have products {y} (hy : y ∈ M.domain ×ˢ M.domain) := (segre hy.1 hy.2).2 ⟨.rfl, .rfl⟩
    exact ⟨c, (products hx).ne_zero (θ_ne_zero (pair_mem_domain_iff.2 hx)),
      fun y hy ↦ (products hy).mem_span⟩
  dim_hull_le {p q x y} hp hq hx hy mem := by
    -- On the special closure of `(x, y)` a projection `φ` lowers `d` by at most the dimension of
    -- its fibre through `(x, y)`, and at `(x, y)` by exactly this much.
    have hz : p.pair q ∈ (M.prod M).domain := pair_mem_domain_iff.2 ⟨hp, hq⟩
    have hr : x.pair y ∈ (M.prod M).domain := pair_mem_domain_iff.2 ⟨hx, hy⟩
    have drop :=
      specialDim_le_of_mem_conjugate (τ := .refl ℂ) (R := mumfordTateAlgebra (x.pair y)) rfl
      ⟨_, mem, hz, hz, .rfl⟩
    have first := (Hom.fst M M).specialDim_add_fibreDim_mumfordTateAlgebra hr
    have second := (Hom.snd M M).specialDim_add_fibreDim_mumfordTateAlgebra hr
    simp only [Hom.fst_pair, Hom.snd_pair] at drop first second
    rw [dim_hull hp, dim_hull hq, dim_hull hx, dim_hull hy, dim_hull hr, dim_hull hz]
    omega

/-- Countably many points lie over `p` on all special graphs together. Write `d` for the dimension
of the least special subvariety through a point (`specialDim`). A point `(p, q)` of the product that
lies on a special graph over the first factor has `d (p, q) ≤ d p`, and for given `p` only countably
many `q` satisfy this inequality. -/
theorem countable_setOf_specialDim_pair_le {p : M.Point} (hp : p ∈ M.domain) :
    {q ∈ M'.domain | specialDim (p.pair q) ≤ specialDim p}.Countable := by
  -- The Mumford–Tate algebra of `z = (p, q)` determines `q`. For the fibre of the first projection
  -- through `z` in its least special subdomain has dimension zero, so consists of `z` alone.
  refine countable_of_injective_of_countable_image (f := fun q => mumfordTateAlgebra (p.pair q))
    (fun q' hq' q hq (same : mumfordTateAlgebra _ = mumfordTateAlgebra _) => ?_) (to_countable _)
  have mem {q} (hq : q ∈ M'.domain) : p.pair q ∈ specialSubdomain (mumfordTateAlgebra (p.pair q)) :=
    mem_specialSubdomain_mumfordTateAlgebra (pair_mem_domain_iff.2 ⟨hp, hq⟩)
  have dim_eq : (Hom.fst M M').fibreDim (mumfordTateAlgebra (p.pair q)) = 0 := by
    have sum := (Hom.fst M M').specialDim_add_fibreDim_mumfordTateAlgebra (mem hq.1).1
    rw [Hom.fst_pair] at sum
    linarith [hq.2]
  have alone : p.pair q' = p.pair q := (Hom.fibreDim_eq_zero_iff _ (mem hq.1)).1 dim_eq _
    (by simpa [same] using mem hq'.1) (by simp)
  simpa using congrArg (Hom.snd M M') alone

end PolarizedMixedDatum.ThetaTower
