import New.Mixed.Descent.Basic
import Lib.MixedDomain.Model.Projection
import New.Mixed.ThetaModel.Effective

/-!
# Descents in the projective model: conjugates, degree, height and complexity

This file carries bounds between the two ends of a descent from `p` to `q`. That drives the
induction by which `New.Mixed.Optimal` proves Zilber–Pink for mixed Shimura varieties; the descents
in it lower the dimension `d` of the special closure.
The step Large orbits of the overview is an input for the
pure point (`Heights.PeriodBound`); in the fibres, where orbits are not large, descents serve. A
*descent* (`IsDescent`, with an example) is a special correspondence that contracts only directions
in the special closure of `p`. Here it is taken up to Galois conjugation (`DescendsTo`), so that
it passes to conjugates of `p` and `q`. Main results, for small descents:
* degree and height of `p` bound those of `q` (`pointDegreeLE_and_height_le`);
* small special subvarieties through `q` pull back to small ones through `p`
  (`exists_isSpecialOfComplexityLE_of_descendsTo`);
* a reduced point that descends lies on a small weakly special subvariety of positive dimension
  (`exists_isSliceInClosure_of_descends`);
* if `q` descends in turn, with a drop of `d`, then `p` has a small descent to some `q'` with
  `d q' < d q` (`exists_descendsTo_of_descends`).

The idea is that conjugates of small special subvarieties are small and have small equations, which
leave only countably many points over `p`.

## Glossary

The words *special closure*, *slice*, *complexity*, *growth scale* and *small* are explained in
`New.Mixed.Descent.Basic`.

* *theta tower* (`ThetaTower`): theta functions together with an algebraic model of the pure Shimura
  variety; they embed the quotient by the group `Γ` in projective space over `ℚ(ζ)`, with `ζ` an
  algebraic integer. A *coordinate vector* of `p` is a nonzero multiple (`Proportional`) of `𝒯.θ p`.
  `ConstantsLE b` says that the data and arithmetic constants of the tower are at most `b`.
* *conjugate* (`IsConjugate τ p x`): the automorphism `τ` of `ℂ` carries the image of `p` in
  projective space to that of `x`. A *translate* of `p` is a point `a • p` with `a ∈ Γ`.
* *reduced* (`reducedSet`): lying over a Siegel set of `X`, with `v` and `Re s` bounded.
* *small root* over `S` (`smallPolyRoots g S`): a root of a nonzero polynomial that is an integer
  polynomial of degree at most `g` and `ℓ¹`-norm at most `2 ^ g` in the variable and the elements of
  `S`. Its absolute value is not bounded.
* *descends to* `q` with complexity `B` (`DescendsTo`): a descent of complexity at most `B` joins
  the members of a pair conjugate to `(p, q)`. The point *descends* (`Descends`) if moreover
  `d q < d p` and `q` lies on `centralQuotientTower`, the projective model of `M♯`.
-/

open MvPolynomial NumberField Set Size

namespace PolarizedMixedDatum.ThetaTower

variable {n n' : ℕ} {α α' β β' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β'] {M : PolarizedMixedDatum n α β}
  {M' : PolarizedMixedDatum n' α' β'} {𝒯 : M.ThetaTower} {𝒯' : M'.ThetaTower} {σ ρ : GrowthScale}
      {s u : ℕ}
  {p x : M.Point} {q y : M'.Point} {K : IntermediateField ℚ ℂ} {τ : ℂ ≃+* ℂ}
  {R : LieSubalgebra ℚ ((M.prod M').LieAlg ℚ)} {B B' : ℕ}

/-! ### Descents and the dimension of special closures -/

/-- A nonempty special subdomain contains a point whose least special subdomain has the same
dimension. The proof uses an algebraic model `𝒯`. -/
theorem exists_sliceDim_eq_specialDim (𝒯 : M.ThetaTower) {U} (hp : p ∈ specialSubdomain U) :
    ∃ w ∈ specialSubdomain U, sliceDim U = specialDim w := by
  -- The orbit of the subdomain is the special closure of one of its points.
  obtain ⟨_, ⟨a, ha, w, hw, rfl⟩, closure : _ = specialClosure 𝒯.Γ (a • w)⟩ :=
    𝒯.specialStructure.exists_eq_hull ⟨U, ⟨p, hp⟩, rfl⟩
  refine ⟨w, hw, ?_⟩
  rw [← 𝒯.dim_smul_specialSubdomain hp, closure, specialClosure_smul ha,
    dim_specialClosure hw.1]

/-- A point and its translates have special closures of the same dimension. -/
theorem specialDim_smul {a} (ha : a ∈ 𝒯.Γ) (hp : p ∈ M.domain) :
    specialDim (a • p) = specialDim p :=
  specialDim_eq_of_isConjugate rfl (isConjugate_smul ha hp)

variable (𝒯 𝒯') in
/-- The point `p` *descends to* `q` with complexity `B`: the pair `(p, q)` is a Galois conjugate of
a pair `(x, y)` such that some special subdomain `X_R` of the product is a descent from `x` to `y`
(`IsDescent`), and integral vectors with entries at most `B` span `R`. This is like the graph of a
morphism of bounded degree that takes `p` to `q` and contracts only directions in the special
closure of `p`. The dimension of the special closure need not drop. -/
def DescendsTo (p : M.Point) (q : M'.Point) (B : ℕ) : Prop :=
  ∃ R, R.SpanSizeLE B ∧ ∃ x y, IsDescent R x y ∧ p.pair q ∈ (𝒯.prod 𝒯').conjugates {x.pair y}

theorem DescendsTo.mono (h : 𝒯.DescendsTo 𝒯' p q B) (le : B ≤ B') : 𝒯.DescendsTo 𝒯' p q B' :=
  h.imp fun _ => .imp_left (·.mono le)

theorem DescendsTo.mem_domain (h : 𝒯.DescendsTo 𝒯' p q B) : p ∈ M.domain ∧ q ∈ M'.domain :=
  have ⟨_, _, _, _, _, mem⟩ := h
  pair_mem_domain_iff.1 (conjugates_subset_domain mem)

variable (𝒯) in
/-- The point `p` *descends* with complexity `B`: it descends to a point (`DescendsTo`) whose
special closure has smaller dimension. That point lies on the second mixed Shimura variety
`𝒯.centralQuotientTower`, which depends only on `𝒯` and receives all quotients of the first by
subtori of its toric fibres, so that it serves whatever is contracted. A point descends if it lies
on a weakly special subvariety of positive dimension and small complexity inside its special closure
(`exists_descendsTo_of_isSliceInClosure`). The special closure itself may serve: a point on no
proper special subvariety of `𝔾ₘ²` descends, by contracting all of `𝔾ₘ²`. So a point that does not
descend is special, or its special closure has large complexity, like `(2 ^ i, 2 ^ j)` for large
coprime `i`, `j`. -/
def Descends (p : M.Point) (B : ℕ) : Prop :=
  ∃ q, 𝒯.DescendsTo 𝒯.centralQuotientTower p q B ∧ specialDim q < specialDim p

theorem Descends.mono (h : 𝒯.Descends p B) (le : B ≤ B') : 𝒯.Descends p B' :=
  h.imp fun _ => .imp_left (·.mono le)

variable (𝒯 𝒯') in
/-- If the special subdomain of `R` is a descent from `p` to `q` (`IsDescent`) and integral vectors
with entries at most `B` span `R`, then `p` descends to `q` with complexity `B`. -/
theorem _root_.PolarizedMixedDatum.IsDescent.descendsTo (descent : IsDescent R p q)
    (small : R.SpanSizeLE B) : 𝒯.DescendsTo 𝒯' p q B :=
  ⟨R, small, p, q, descent, mem_conjugates rfl descent.mem.1⟩

/-- Descents pass to conjugates under the automorphisms of `ℂ` that fix the fields of both
models. -/
theorem DescendsTo.of_isConjugate (h : 𝒯.DescendsTo 𝒯' p q B)
    (fix : τ 𝒯.pureTower.ζ = 𝒯.pureTower.ζ) (fix' : τ 𝒯'.pureTower.ζ = 𝒯'.pureTower.ζ)
    (hx : 𝒯.model.IsConjugate τ p x) (hy : 𝒯'.model.IsConjugate τ q y) : 𝒯.DescendsTo 𝒯' x y B :=
  have ⟨R, small, _, _, descent, mem⟩ := h
  ⟨R, small, _, _, descent, mem_conjugates_of_isConjugate mem
    (HermitianDatum.CongruenceTower.map_prodζ_iff.2 ⟨fix, fix'⟩)
      (by simp [isConjugate_prod_iff, hx, hy])⟩

/-- Descents pass to translates under `Γ` and `Γ'`. -/
theorem DescendsTo.smul (h : 𝒯.DescendsTo 𝒯' p q B) {a b} (ha : a ∈ 𝒯.Γ) (hb : b ∈ 𝒯'.Γ) :
    𝒯.DescendsTo 𝒯' (a • p) (b • q) B :=
  h.of_isConjugate rfl rfl (isConjugate_smul ha h.mem_domain.1) (isConjugate_smul hb h.mem_domain.2)

/-- The translates under `Γ` of a point that descends descend too. -/
theorem Descends.smul (h : 𝒯.Descends p B) {a} (ha : a ∈ 𝒯.Γ) : 𝒯.Descends (a • p) B :=
  have ⟨q, descent, drops⟩ := h
  ⟨q, by simpa using descent.smul ha (one_mem _),
    drops.trans_eq (specialDim_smul ha descent.mem_domain.1).symm⟩

/-- Let `X_R` be a descent. Only countably many `q` have `(p, q)` on a conjugate of its orbit. -/
theorem _root_.PolarizedMixedDatum.IsDescent.countable_setOf_pair_mem_conjugates
    (descent : IsDescent R x y) (hp : p ∈ M.domain) :
    {q ∈ M'.domain | p.pair q ∈ (𝒯.prod 𝒯').conjugates
      (Zariski.orbit (𝒯.prod 𝒯').Γ (specialSubdomain R))}.Countable := by
  -- The fibres of `X_R` over the first factor are points, so `d (p, q) ≤ d p` for these `q`.
  refine (countable_setOf_specialDim_pair_le hp).mono ?_
  rintro q ⟨hq, τ, fix, mem⟩
  exact ⟨hq, by simpa [descent.graph] using (specialDim_le_of_mem_conjugate fix mem).1⟩

namespace ConstantsLE

/-- **Contracting a small weakly special subvariety.** Let `N` be spanned by integral vectors with
entries at most `σ s`, and let its slice through `p` be weakly special and lie in the least special
subdomain. Let `σ.dim s`, the bound of the scale for exponents, bound the data of `𝒯` and of
`𝒯.centralQuotientTower`, the variety that receives the quotients by subtori (`ConstantsLE`). Then
`p` descends with complexity `σ (s + 230)` to a point of the latter, and the dimension of the
special closure drops by at least the dimension of the slice. The offset is not sharp. -/
theorem exists_descendsTo_of_isSliceInClosure (bounded : 𝒯.ConstantsLE (σ.dim s))
    (target : 𝒯.centralQuotientTower.ConstantsLE (σ.dim s)) {N} (inside : IsSliceInClosure N p)
    (small : N.SpanSizeLE (σ s)) :
    ∃ q, 𝒯.DescendsTo 𝒯.centralQuotientTower p q (σ (s + 230)) ∧
      specialDim q + sliceDim N ≤ specialDim p := by
  -- Divide by `N ∩ W` through `φ`. The slice of the image `N'` meets a transversal `C` in one
  -- point.
  obtain ⟨φ, φ_small, kernel : φ.lie.ker ≤ N, toric : toricPart (N.map φ.lie) = ⊥⟩ :=
    M.exists_sizeLE_hom_ker_eq_toricPart bounded.datum small
  let N' := N.map φ.lie
  have hN' : IsNormalizedBy N' (φ p) := inside.isNormalizedBy.map φ
  have N'_small : N'.SpanSizeLE (σ (s + 21)) :=
    φ_small.spanSizeLE_map (bounded.datum.mono (by small)) (small.mono (by small))
  obtain ⟨C, q, C_small, transversal : slice N' (φ p) ∩ specialSubdomain C = {q}⟩ :=
    hN'.exists_slice_inter_specialSubdomain_eq (target.datum.mono (by small)) N'_small toric
  -- The fibre over `q` is the slice, because the kernel of `φ` lies in `N`.
  have comap_eq : N'.comap φ.lie = N :=
    LieSubalgebra.toSubmodule_injective (Submodule.comap_map_eq_self kernel)
  rw [← comap_eq] at inside ⊢
  have R_small : (φ.projectionGraph N' C).SpanSizeLE (σ (s + 230)) :=
    Hom.spanSizeLE_projectionGraph (s := s + 190) (bounded.datum.mono (by small))
      (target.datum.mono (by small)) (N'_small.mono (by small)) (φ_small.mono (by small))
      (C_small.mono (by small))
  obtain ⟨descent, contracts⟩ := φ.isDescent_projectionGraph hN' transversal inside
  exact ⟨q, descent.descendsTo _ _ R_small, contracts⟩

/-- **Conjugates of small descents are small in Siegel sets.** Let `(p, q)` be conjugate to a pair
that a descent of complexity `σ s` joins (`DescendsTo`), and let both points lie in Siegel sets with
constant `σ s` (`reducedSet`). Then a descent `X_R` joins `p` to `q` themselves (`IsDescent`), with
integer generators of `R` at most `σ (s + 600)`: conjugation and reduction cost `300` levels each.
Here `σ.dim s`, the bound for exponents, bounds the constants of the model of the product. -/
theorem exists_isDescent_of_mem_reducedSet (product : (𝒯.prod 𝒯').ConstantsLE (σ.dim s))
    (descent : 𝒯.DescendsTo 𝒯' p q (σ s)) (reduced : p ∈ M.reducedSet (σ s))
    (reduced' : q ∈ M'.reducedSet (σ s)) :
    ∃ R, R.SpanSizeLE (σ (s + 600)) ∧ IsDescent R p q := by
  -- The pair lies on a conjugate of the orbit `W` of a small descent `X_U` from `x` to `y`. Take
  -- the branch `X_R` through it.
  obtain ⟨U, U_small, x, y, U_descent, τ, fix, _, rfl, same⟩ := descent
  set 𝒰 := 𝒯.prod 𝒯'
  let W := Zariski.orbit 𝒰.Γ (specialSubdomain U)
  have simple : IsSpecialOfComplexityLE 𝒰.Γ (𝒰.model.conjugate τ W) (σ (s + 300)) :=
    product.isSpecialOfComplexityLE_conjugate fix ⟨U, ⟨_, U_descent.mem⟩, U_small, rfl⟩
  obtain ⟨R, R_small, mem : p.pair q ∈ specialSubdomain R,
      orbit : 𝒰.model.conjugate τ W = Zariski.orbit _ (specialSubdomain R)⟩ :=
    simple.exists_small_branch_of_mem_reducedSet (product.datum.mono (by small))
      ⟨_, Zariski.subset_orbit U_descent.mem, same⟩
      (reducedSet_mono (by small) (pair_mem_reducedSet reduced reduced'))
  -- The fibres of the projections `φ`, `ψ` are no larger on `X_R` than on `X_U`. For at a general
  -- point `z` of `X_R` the number `d z - d (φ z)` lies between their dimensions.
  let φ := Hom.fst M M'
  let ψ := Hom.snd M M'
  obtain ⟨z, hz, general : sliceDim R = specialDim z⟩ := 𝒰.exists_sliceDim_eq_specialDim mem
  obtain ⟨φ_U : specialDim z ≤ specialDim (φ z) + φ.fibreDim U,
      ψ_U : specialDim z ≤ specialDim (ψ z) + ψ.fibreDim U⟩ :=
    specialDim_le_of_mem_conjugate fix (orbit.ge (Zariski.subset_orbit hz))
  have φ_R : specialDim (φ z) + φ.fibreDim R ≤ sliceDim R := φ.specialDim_add_fibreDim_le hz
  have ψ_R : specialDim (ψ z) + ψ.fibreDim R ≤ sliceDim R := ψ.specialDim_add_fibreDim_le hz
  have φ_le : φ.fibreDim R ≤ φ.fibreDim U := by omega
  have ψ_le : ψ.fibreDim R ≤ ψ.fibreDim U := by omega
  -- The ends `p` and `q` are conjugates of `x` and `y`, so `d` is the same.
  obtain ⟨fix₁, fix₂⟩ := HermitianDatum.CongruenceTower.map_prodζ_iff.1 fix
  obtain ⟨to_p, to_q⟩ : 𝒯.model.IsConjugate τ x p ∧ 𝒯'.model.IsConjugate τ y q := by
    simpa using isConjugate_prod_iff.1 same
  refine ⟨R, R_small, { mem := mem, graph := ?_, drop := ?_ }⟩
  · exact Nat.le_zero.1 (φ_le.trans_eq U_descent.graph)
  · grw [specialDim_eq_of_isConjugate fix₁ to_p, specialDim_eq_of_isConjugate fix₂ to_q, ψ_le]
    exact U_descent.drop

/-! ### Bounds along a descent

From here on `ρ u` bounds the constants of both towers, in a growth scale `ρ` that absorbs
Ackermann's function `ack 9` (`hρ`), as the equations of special subvarieties require. The results
are stated in a second scale `σ`, in which these constants count as exponents (`hu`). So `σ` may be
the scale `ρ.exp (D + 2)` of the powers `(D + 2) ^ ρ s`, and then all bounds are polynomial in
`D`. -/

variable (hρ : ρ.Absorbs (ack 9)) (bounded : 𝒯.ConstantsLE (ρ u))
  (bounded' : 𝒯'.ConstantsLE (ρ u)) (hu : ρ (u + 2) ≤ σ.dim s)
include hρ bounded bounded' hu

variable (descent : 𝒯.DescendsTo 𝒯' p q (σ s))
include descent

/-- Let `ρ u` bound the constants of both towers, with `ρ (u + 2) ≤ σ.dim s`, and let `p` descend to
`q` with complexity `σ s`, which is up to Galois conjugation (`DescendsTo`). Then there are `a` and
`b` in the arithmetic groups of the two towers and a special subdomain `X_R` of complexity at most
`σ (s + 600)` that is a descent from `a • p` to `b • q` themselves (`IsDescent`). Moreover `b • q`
lies in the Siegel set with constant `σ s` (`reducedSet`). The offset `600` is not sharp. -/
theorem exists_isDescent_smul : ∃ a ∈ 𝒯.Γ, ∃ b ∈ 𝒯'.Γ, b • q ∈ M'.reducedSet (σ s) ∧
    ∃ R, R.SpanSizeLE (σ (s + 600)) ∧ IsDescent R (a • p) (b • q) := by
  -- Translate both points into Siegel sets. The bounds follow from `ρ (u + 2) ≤ σ.dim s`.
  have le : ρ u ≤ σ s := by small
  obtain ⟨a, ha, reduced⟩ := (bounded.mono le).exists_smul_mem_reducedSet descent.mem_domain.1
  obtain ⟨b, hb, reduced'⟩ := (bounded'.mono le).exists_smul_mem_reducedSet descent.mem_domain.2
  -- The constants of the product tower are small too, so the case of reduced points applies.
  have product : (𝒯.prod 𝒯').ConstantsLE (ρ (u + 1)) := bounded.prod hρ bounded'
  have le_dim : ρ (u + 1) ≤ σ.dim s := by small
  exact ⟨a, ha, b, hb, reduced',
    (product.mono le_dim).exists_isDescent_of_mem_reducedSet (descent.smul ha hb) reduced reduced'⟩

/-- **The image of a descent is algebraic over its source.** Let `p` descend to `q` with complexity
`σ s` (`DescendsTo`). Call a number a root of size `g` over a set `D` if it is a root of a nonzero
polynomial `F(X, a₁, a₂, …)` with `aᵢ ∈ D`, where `F` is an integer polynomial of degree at most `g`
and `ℓ¹`-norm at most `2 ^ g` (`smallPolyRoots`). If the entries of a coordinate vector `v` of `p`
are roots of size `σ s` over `D`, for example members of `D`, then the ratios of coordinates of `q`
are roots of size `σ (s + 24)` over `D`. -/
theorem hasRatiosIn_smallPolyRoots_of_descendsTo {v D} (above : Proportional (𝒯.model.coords p) v)
    (entries : ∀ i, v i ∈ smallPolyRoots (σ s) D) :
    HasRatiosIn (smallPolyRoots (σ (s + 24)) D) (𝒯'.θ q) := by
  -- The cone over the conjugates of the graph `W` has small equations over the constants `C`, which
  -- are `v` and the number `ζ` of the product. Its fibre over `p` is countable, so consists of
  -- small roots over `C`.
  set 𝒰 := 𝒯.prod 𝒯'
  let C := insert 𝒰.pureTower.ζ (range v)
  obtain ⟨hp, hq⟩ := descent.mem_domain
  obtain ⟨R, small, _, _, R_descent, τ, fix, _, rfl, same⟩ := descent
  let W := Zariski.orbit 𝒰.Γ (specialSubdomain R)
  have special : IsSpecialOfComplexityLE 𝒰.Γ W (σ s) := ⟨R, ⟨_, R_descent.mem⟩, small, rfl⟩
  have product : 𝒰.ConstantsLE (ρ (u + 1)) := bounded.prod hρ bounded'
  have graph : IsConstructibleOfSize (σ (s + 2)) C (𝒰.model.cone (𝒰.conjugates W)) :=
    (product.isConstructibleOfSize_cone_conjugates hρ special (mem_insert ..)).mono (by small)
  -- The fibre `F` over `p` is countable and contains `q`.
  let F := {q' ∈ M'.domain | p.pair q' ∈ 𝒰.conjugates W}
  have countable : F.Countable := R_descent.countable_setOf_pair_mem_conjugates hp
  have on_F : q ∈ F := ⟨hq, τ, fix, _, Zariski.subset_orbit R_descent.mem, same⟩
  -- The coordinates of a pair are products of those of its two points, and determine both. So the
  -- fibre of the cone over `v` is the cone over `F`.
  obtain ⟨c, segre⟩ := 𝒯.exists_θ_prod_eq 𝒯'
  have fibre : {w | segreProduct v w ∘ c ∈ 𝒰.model.cone (𝒰.conjugates W)} = 𝒯'.model.cone F := by
    refine subset_antisymm ?_ fun w ⟨q', ⟨hq', mem⟩, hw⟩ => ⟨_, mem, (segre hp hq').2 ⟨above, hw⟩⟩
    -- A vector comes from a pair `(p', q')` on a conjugate of `W`, and `(p, q')` has the same
    -- image.
    rintro w ⟨z, hz : z ∈ 𝒰.conjugates W, lies : Proportional (𝒰.θ z) (segreProduct v w ∘ c)⟩
    obtain ⟨p', q', rfl⟩ := z.exists_eq_pair
    obtain ⟨hp', hq'⟩ := pair_mem_domain_iff.1 (conjugates_subset_domain hz)
    have hw : Proportional (𝒯'.θ q') w := ((segre hp' hq').1 lies).2
    have same_image : Proportional (𝒰.θ (p'.pair q')) (𝒰.θ (p.pair q')) :=
      lies.trans ((segre hp hq').2 ⟨above, hw⟩).symm
    have moved : p.pair q' ∈ 𝒰.conjugates W :=
      mem_conjugates_of_mem_cone (pair_mem_domain_iff.2 ⟨hp, hq'⟩) ⟨_, hz, same_image⟩
    exact ⟨q', ⟨hq', moved⟩, hw⟩
  have constructible : IsConstructibleOfSize (σ (s + 5)) C (𝒯'.model.cone F) := by
    rw [← fibre]
    exact graph.preimage_segreProduct (subset_insert ..) c
  have roots : HasRatiosIn (smallPolyRoots (σ (s + 14)) C) (𝒯'.θ q) :=
    constructible.hasRatiosIn_smallPolyRoots_of_countable (toFinite _)
      (bounded'.card_le.trans (by small)) countable ⟨q, on_F, .rfl⟩
  -- The members of `C` are few, and small roots over `D`.
  have few : C.ncard ≤ ρ u + 1 := by grw [ncard_insert_le, ncard_range_le_card, bounded.card_le]
  have constants : C ⊆ smallPolyRoots (σ (s + 14)) D :=
    insert_subset
      (smallPolyRoots_mono (by small) (empty_subset _) product.pure.ζ_mem_smallPolyRoots)
      (range_subset_iff.2 fun i => mem_smallPolyRoots_of_le (entries i) le_self_add)
  exact roots.mono fun _ root =>
    mem_smallPolyRoots_trans (toFinite _) (few.trans (by small)) root constants

/-- **Degree and height along a descent.** Let `p` descend to `q` with complexity `σ s`. If `p` has
degree at most `σ s` over a number field `K` and logarithmic height `H`, then `q` has degree at most
`σ (s + 40)` over `K` and height at most `σ (s + 26) (H + 1)`. -/
theorem pointDegreeLE_and_height_le [NumberField K] (few : 𝒯.model.PointDegreeLE K (σ s) p) :
    𝒯'.model.PointDegreeLE K (σ (s + 40)) q ∧
      𝒯'.model.height q ≤ σ (s + 26) * (𝒯.model.height p + 1) := by
  -- The coordinates of `q`, boundedly many, are small roots over each set that holds those of `p`.
  obtain ⟨i₀, ne⟩ := 𝒯.model.exists_coords_ne_zero descent.mem_domain.1
  obtain ⟨j₀, ne'⟩ := 𝒯'.model.exists_coords_ne_zero descent.mem_domain.2
  have root {D} (mem : ∀ i, 𝒯.θ p i / 𝒯.θ p i₀ ∈ D) (j) :
      𝒯'.θ q j / 𝒯'.θ q j₀ ∈ smallPolyRoots (σ (s + 24)) D :=
    bounded.hasRatiosIn_smallPolyRoots_of_descendsTo hρ bounded' hu descent (.div ne)
      (mem_smallPolyRoots_of_mem <| mem ·) j j₀
  have card : Fintype.card 𝒯'.model.κ ≤ σ.dim (s + 24) := bounded'.card_le.trans (by small)
  -- So `q` has small degree over the field `L` of `p`.
  obtain ⟨L, _, degree_le, mem⟩ := few
  have relative : 𝒯'.model.PointDegreeLE L (σ (s + 25)) q :=
    𝒯'.model.pointDegreeLE_of_mem_smallPolyRoots (.div ne') (root (mem · i₀)) card
  refine ⟨(relative.restrictScalars degree_le).mono (by small), ?_⟩
  -- Small roots over the algebraic ratios of `p` have a height linear in that of `p`.
  simp only [QuasiProjectiveModel.height, absLogHeight_eq_affineAbsLogHeight_div ne,
    absLogHeight_eq_affineAbsLogHeight_div ne']
  exact affineAbsLogHeight_le_of_mem_smallPolyRoots (by small) (root mem_range_self) fun i =>
    (L.isAlgebraic_of_finiteDimensional (mem i i₀)).restrictScalars ℚ

/-- **Special subvarieties pull back.** Let `p` descend to `q` with complexity `σ s`. If `q` lies on
a special subvariety `S'` given by integer generators at most `σ s`, then `p` lies on a special `S`
with generators at most `σ (s + 620)` and `dim S - d p ≤ dim S' - d q`, where `d` is the dimension
of the special closure. Moving the descent to reduced translates costs `600` of these levels. -/
theorem exists_isSpecialOfComplexityLE_of_descendsTo {S'}
    (hS' : IsSpecialOfComplexityLE 𝒯'.Γ S' (σ s)) (mem : q ∈ S') :
    ∃ S, IsSpecialOfComplexityLE 𝒯.Γ S (σ (s + 620)) ∧ p ∈ S ∧
      𝒯.model.dim S + specialDim q ≤ specialDim p + 𝒯'.model.dim S' := by
  -- At reduced translates the branches `R` of the graph and `U` of `S'` are small.
  obtain ⟨hp, hq⟩ := descent.mem_domain
  obtain ⟨a, ha, b, hb, reduced', R, R_small, moved⟩ :=
    bounded.exists_isDescent_smul hρ bounded' hu descent
  obtain ⟨U, U_small : U.SpanSizeLE (σ (s + 300)), on_U : b • q ∈ specialSubdomain U,
      dim_U : sliceDim U ≤ 𝒯'.model.dim S'⟩ :=
    exists_spanSizeLE_of_isConjugate rfl (isConjugate_smul hb hq)
      (bounded'.datum.mono (by small)) hS' mem reduced'
  -- Take the orbit of the pull-back of `U`. It contains `p`.
  have pulled : a • p ∈ specialSubdomain (pullback R U) :=
    mem_specialSubdomain_pullback moved.mem on_U
  have simple : IsSpecialOfComplexityLE 𝒯.Γ _ (σ (s + 620)) := ⟨_, ⟨_, pulled⟩, R_small.pullback
    ((bounded.prod hρ bounded').datum.mono (by small)) (U_small.mono (by small)), rfl⟩
  refine ⟨_, simple, Zariski.mem_orbit_of_smul_mem ha pulled, ?_⟩
  grw [dim_smul_specialSubdomain pulled, ← dim_U, ← specialDim_smul ha hp, ← specialDim_smul hb hq]
  exact moved.sliceDim_pullback_add_le (isNormalizedBy_of_mem_specialSubdomain on_U)

omit bounded' descent in
/-- **A reduced point that descends lies on a small weakly special subvariety.** Let `p` descend
with complexity `σ s` to a point whose special closure has smaller dimension (`Descends`), and let
`p` lie in the Siegel set with constant `σ s`. Then some subalgebra `N` with integer generators at
most `σ (s + 620)` has a slice through `p` of positive dimension that is weakly special and lies in
the least special subdomain (`IsSliceInClosure`). This is the converse of
`exists_descendsTo_of_isSliceInClosure`. -/
theorem exists_isSliceInClosure_of_descends (descends : 𝒯.Descends p (σ s))
    (reduced : p ∈ M.reducedSet (σ s)) :
    ∃ N, IsSliceInClosure N p ∧ N.SpanSizeLE (σ (s + 620)) ∧ 0 < sliceDim N := by
  -- A small branch `R` joins `p` to a reduced translate `b • q` of the image `q`. The slice is the
  -- fibre over `b • q`, the pull-back of this point.
  have target : 𝒯.centralQuotientTower.ConstantsLE (ρ (u + 1)) := bounded.centralQuotientTarget hρ
  have product : (𝒯.prod 𝒯.centralQuotientTower).ConstantsLE (σ.dim s) :=
    ((bounded.mono (by small)).prod hρ target).mono hu
  obtain ⟨q, descent, drops : specialDim q < specialDim p⟩ := descends
  have hq := descent.mem_domain.2
  obtain ⟨b, hb, reduced'⟩ := (target.mono (by small : _ ≤ σ s)).exists_smul_mem_reducedSet hq
  obtain ⟨R, small : R.SpanSizeLE (σ (s + 600)), moved : IsDescent R p (b • q)⟩ :=
    product.exists_isDescent_of_mem_reducedSet (by simpa using descent.smul (one_mem _) hb)
      reduced reduced'
  let N := pullback R ⊥
  obtain ⟨inside : IsSliceInClosure N p,
      large : specialDim p + sliceDim ⊥ ≤ specialDim (b • q) + sliceDim N⟩ :=
    moved.isSliceInClosure_pullback (isSliceInClosure_bot moved.mem_domain.2)
  -- Its dimension is at least `d p - d q > 0`.
  rw [specialDim_smul hb hq] at large
  exact ⟨N, inside, small.pullback (product.datum.mono (by small)) bot_le, by omega⟩

/-- **Two descents in a row.** Let `p` descend to `q`, and let `q` descend further (`Descends`),
both with complexity `σ s`. Then `p` descends with complexity `σ (s + 870)` to a point of the fixed
second variety `𝒯.centralQuotientTower` whose special closure has smaller dimension than that of
`q`. -/
theorem exists_descendsTo_of_descends (descends : 𝒯'.Descends q (σ s)) :
    ∃ q', 𝒯.DescendsTo 𝒯.centralQuotientTower p q' (σ (s + 870)) ∧
      specialDim q' < specialDim q := by
  -- A small branch `R` joins reduced translates `a • p` and `b • q`.
  obtain ⟨a, ha, b, hb, reduced', R, small, first⟩ :=
    bounded.exists_isDescent_smul hρ bounded' hu descent
  -- Pull back the fibre of the second descent through `b • q`, and contract this slice.
  obtain ⟨N, inside, N_small, pos : 0 < sliceDim N⟩ :=
    bounded'.exists_isSliceInClosure_of_descends hρ hu (descends.smul hb) reduced'
  let N' := pullback R N
  have small' : N'.SpanSizeLE (σ (s + 640)) := (small.mono (by small)).pullback
    ((bounded.prod hρ bounded').datum.mono (by small)) N_small
  obtain ⟨inside', large : specialDim (a • p) + sliceDim N ≤ specialDim (b • q) + sliceDim N'⟩ :=
    first.isSliceInClosure_pullback inside
  obtain ⟨q', contracts, dim_le : specialDim q' + sliceDim N' ≤ specialDim (a • p)⟩ :=
    (bounded.mono (by small)).exists_descendsTo_of_isSliceInClosure
      ((bounded.centralQuotientTarget hρ).mono (by small)) inside' small'
  rw [specialDim_smul hb descent.mem_domain.2] at large
  exact ⟨q', by simpa using contracts.smul (inv_mem ha) (one_mem _), by omega⟩

end ConstantsLE

end PolarizedMixedDatum.ThetaTower
