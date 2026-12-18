import Lib.Optimal.UniformBounds
import New.Mixed.Dichotomy.Transcendental
import New.Mixed.Heights.NoDescent

/-!
# Optimal subvarieties of mixed Shimura varieties

This file has the main theorem of `New.Mixed`, which takes the place of step 16 of the overview
(Large orbits) on a mixed Shimura variety `X`: the Zilber–Pink conjecture in Pink's form, with
bounds, for the projective model `𝒯` of `X` by theta functions. Write `d p` for the dimension of the
special closure of a point `p`, and `c D` for the number of elements of a finite set `D` of numbers
less its transcendence degree. A special subvariety has *complexity* `B` if integral vectors with
entries at most `B` span its Lie algebra.

Main result (`exists_isSpecialOfComplexityLE_dim_le`): if `p` is algebraic, with bounded equations,
over `D`, then it lies on a special subvariety `T` of bounded complexity with `dim T ≤ d p + c D`.
On a variety `V` over `ℚ̄` take for `D` a set of `dim V` coordinates of `p`. Then `T ≠ X` if
`d p < codim V`, so such points of `V` lie on finitely many proper special subvarieties, as Pink
conjectured. For torsion points of a curve in `𝔾ₘ²` we have `d p = 0` and `c D = 1`: they lie on
finitely many torsion cosets of dimension at most one. The passage to arbitrary data and arithmetic
groups uses the forms with equations, `hasSmallHulls` and `hasSparseGaps`, from which
`Lib.Optimal.UniformBounds` bounds number, degrees and heights of optimal subvarieties.

The proof is an induction on `d p + c D`. The point lies on an optimal subvariety `Z` of a set with
bounded equations, and a generic point of `Z` may take its place. As `Z` has bounded degree
(`isSmallFamily_of_isOptimal`), this point has a *descent*, a special correspondence like the
quotient of a torus by a subtorus (`IsDescent`) that lowers `d`, unless `Z` is a point
(`Dichotomy.Transcendental`). An optimal point
without a descent has a special closure of bounded complexity (`Heights.NoDescent`). Otherwise apply
induction to the image, on another variety, and pull the special subvariety back.
-/

open Growth IntermediateField QuasiProjectiveModel Set Size

local notation "ℚ̄" => IntermediateField.toSubfield (algebraicClosure ℚ ℂ)

namespace PolarizedMixedDatum.ThetaTower.ConstantsLE

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {𝒯 : M.ThetaTower} {σ : GrowthScale} {s e : ℕ}
  {Y Z : Set M.Point} {p : M.Point} {x : 𝒯.model.κ → ℂ}

/-! ### Varieties with small algebraic coefficients

* Bounds are terms `σ.dim s ≤ σ s` of a growth scale (`GrowthScale`): `σ s` bounds degrees and
  heights, and `σ.dim s` bounds exponents and is not a dimension. The index `s` is called the
  *level*; it is no congruence level. The scale absorbs Ackermann's function `ack 9` (`hσ`):
  `x ≤ σ r` implies `ack 9 x ≤ σ.dim (r + 1)`, as for `σ r = σ.dim r = ack 10 r`. The term `σ s`
  bounds the constants of `𝒯` (`h`). Read `σ (s + c)` as "bounded in terms of `σ s`"; the offsets
  `c` add up the costs of the lemmas used and are not sharp.
* An integer polynomial has *size* `g` if its degree is at most `g` and its `ℓ¹`-norm at most
  `2 ^ g`. A *root of size* `g` over `D` (`smallPolyRoots g D`) is a root of a nonzero polynomial
  `F(X, a₁, a₂, …)` with `F` of size `g` and `aᵢ ∈ D`. A set has *equations of size* `g`
  (`HasEquationsOfSize`) if their degrees are at most `g` and their coefficients are roots of size
  `g` over `∅`. `IsCutOut ℚ̄ g` bounds the degrees only.
* A subvariety `Z` of `Y` is *optimal* (`IsOptimal`) if each larger subvariety of `Y` has a larger
  defect, the codimension in the special closure.
* `pointDim K ξ` is the transcendence degree of `ξ` over `K`, and `HasRatiosIn S (θ p)` says that
  the ratios of the coordinates of `p` lie in `S`.
* `DescendsTo` says that a descent of given complexity joins two points, and `Descends` that one
  lowers `d`. Descents end on `𝒯.centralQuotientTower`, a second mixed Shimura variety that receives
  all quotients of the first by subtori of its toric fibres. -/

section Descent

variable (hσ : σ.Absorbs (ack 9)) (h : 𝒯.ConstantsLE (σ s))
include hσ h

/-- Let `x` be a coordinate vector of the point `p`, and let its entries be roots of polynomials of
degree at most `(m + 2) ^ σ (s + 4)` over `ℚ̄` and at most `σ (s + 4)` algebraically independent
parameters (`IsSmallFamily`).
Then a special correspondence of complexity `(m + 2) ^ σ (s + 200)`, again
polynomial in `m`, takes `p` to an algebraic point of the second variety `𝒯.centralQuotientTower`
and contracts only directions in the special closure of `p` (`DescendsTo`). -/
theorem exists_descendsTo_hasRatiosIn_of_isSmallFamily {m} (hp : p ∈ M.domain)
    (above : Proportional (𝒯.θ p) x)
    (family : IsSmallFamily (σ.exp (m + 2)) (s + 4) (univ : Set ℚ̄) (range x)) :
    ∃ q, 𝒯.DescendsTo 𝒯.centralQuotientTower p q (σ.exp (m + 2) (s + 200)) ∧
      HasRatiosIn ℚ̄ (𝒯.centralQuotientTower.θ q) := by
  -- Let `p` descend to a point `q` that descends no further, in a scale `ρ` of powers of `m + 2`.
  let 𝒯' := 𝒯.centralQuotientTower
  have target : 𝒯'.ConstantsLE (σ (s + 1)) := h.centralQuotientTarget hσ
  obtain ⟨ρ, v, ⟨hv, m_le : m ≤ ρ v, top_le : ρ (v + 1000) ≤ σ.exp (m + 2) (s + 200)⟩,
      q, descent : 𝒯.DescendsTo 𝒯' p q (ρ v), rigid : ¬ 𝒯'.Descends q (ρ (v + 1000))⟩ :=
    h.exists_descendsTo_not_descends hσ m hp
  refine ⟨q, descent.mono (top_le.trans' (by small)), by_contra fun transcendental => rigid ?_⟩
  -- The ratios of the coordinates of `q` are small roots over the small family `x`. So `q` would
  -- descend if one of them were transcendental.
  have root : HasRatiosIn (smallPolyRoots (ρ (v + 24)) (range x)) (𝒯'.θ q) :=
    (h.mono (by small)).hasRatiosIn_smallPolyRoots_of_descendsTo hσ target (hv.trans' (by small))
      descent above fun _ => mem_smallPolyRoots_of_mem (mem_range_self _)
  have entries : IsSmallFamily ρ (v + 24) (univ : Set ℚ̄) (range x) :=
    (family.of_pow (hv.trans' (by small)) m_le).mono (by omega) le_rfl le_rfl
  exact (target.descends_of_isSmallFamily hσ (by small) descent.mem_domain.2 entries root
    transcendental).mono (by small)

variable (hZ : 𝒯.model.IsOptimal 𝒯.specialStructure.Special Y Z)
  (generic : 𝒯.model.IsGenericPoint ℚ̄ Z p x)
include hZ generic

/-- **Optimal subvarieties have small degree.** Let `σ s` bound the constants of `𝒯`, and let `Z` be
an optimal subvariety of a set `Y` cut out in degree `σ s` over `ℚ̄`. Let `x` be a coordinate vector
of a generic point `p` of `Z` over `ℚ̄`. Then its entries, at most `σ.dim (s + 6202)` numbers, are
roots of nonzero polynomials of degree at most `σ (s + 6202)` over `ℚ̄` and at most
`σ.dim (s + 6202)` algebraically independent parameters (`IsSmallFamily`). The heights of the
coefficients are not bounded. The offset adds up the costs of the lemmas used and is not sharp. -/
theorem isSmallFamily_of_isOptimal (hY : 𝒯.model.IsCutOut ℚ̄ (σ s) Y) :
    IsSmallFamily σ (s + 6202) (univ : Set ℚ̄) (range x) := by
  -- Let `m` be the degree of `p` over `E = ℚ̄(t)`, for the transcendence basis `t` among the
  -- entries of `x` that makes it largest. Let `p` descend, with complexity polynomial in `m`, to a
  -- point `q` that descends no further. Then `q` is algebraic, since transcendental points descend,
  -- and the point count (`Counting.Points`) would lower the degree of `p` if `m` were large.
  -- First, `p` is optimal in the section of `Y` by each basis (`linearSection`).
  have hζ : 𝒯.pureTower.ζ ∈ ℚ̄ := 𝒯.pureTower.isIntegral_ζ.tower_top
  have defined := 𝒯.isDefinedOver_specialStructure hζ
  let bases := {c : Fin (𝒯.model.dim Z + 1) → 𝒯.model.κ | AlgebraicIndependent ℚ̄ (x ∘ c)}
  have still (c) (free : c ∈ bases) :
      𝒯.specialStructure.IsOptimalPoint (𝒯.model.linearSection c (x ∘ c) ∩ Y) p :=
    defined.isOptimalPoint_linearSection hY hZ generic free (by simp)
  -- So `p` has a finite degree over the field generated by each basis.
  have finite (c) (free : c ∈ bases) :
      ∃ d, IsLeast {d | 𝒯.model.PointDegreeLE (adjoin ℚ̄ (range (x ∘ c))) d p} d :=
    (defined.extendScalars _).exists_isLeast_pointDegreeLE (hY.linearSection_inter c _)
      (still c free)
  choose! degree least using finite
  obtain ⟨c, free, largest : ∀ c' ∈ bases, degree c' ≤ degree c⟩ :=
    exists_max_image bases degree (toFinite _) generic.exists_algebraicIndependent
  set m := degree c
  let t := x ∘ c
  let E := adjoin ℚ̄ (range t)
  -- The entries of `x` are roots over `t` of degree polynomial in `m`.
  have family : IsSmallFamily (σ.exp (m + 2)) (s + 4) (univ : Set ℚ̄) (range x) := by
    have card : Fintype.card 𝒯.model.κ ≤ (σ.exp (m + 2)).dim s := h.card_le.trans (σ.le_dim_pow s m)
    have roots (i) : x i ∈ smallPolyRoots (σ.exp (m + 2) (s + 4)) (_ '' univ ∪ range t) :=
      mem_smallPolyRoots_of_pointDegreeLE generic.above
        (generic.isSubvariety.dim_lt_card.trans_le card)
        (fun c' free' => (least c' free').1.mono ((largest c' free').trans (σ.le_pow s m))) free i
    exact .of_algebraicIndependent free (by small [card, generic.isSubvariety.dim_lt_card])
      (finite_range x) (by small [card]) (range_subset_iff.2 roots)
  -- So it is enough to bound `m`: if `m ≤ σ (r + 6000)`, the threshold of the point count at the
  -- level `r = s + 200` of the descent, the powers of `m + 2` lie two levels higher (`of_pow`).
  let r := s + 200
  suffices m_le : m ≤ σ (r + 6000) from family.of_pow (by small) m_le
  -- The point `p` descends to an algebraic point `q`, which is therefore defined over `E`.
  obtain ⟨q, descent : 𝒯.DescendsTo 𝒯.centralQuotientTower p q (σ.exp (m + 2) r), algebraic⟩ :=
    h.exists_descendsTo_hasRatiosIn_of_isSmallFamily hσ generic.mem_carrier generic.above family
  -- If `m` were large, the point count would lower it.
  by_contra! large
  have cut : 𝒯.model.IsCutOut E.toSubfield (σ r) (𝒯.model.linearSection c t ∩ Y) :=
    (hY.linearSection_inter c t).mono subset_rfl (σ.strictMono (by omega))
  obtain ⟨d, lt, fewer⟩ : ∃ d < m, 𝒯.model.PointDegreeLE E d p :=
    (h.mono (by small)).exists_lt_pointDegreeLE_of_descendsTo hσ (E.algebraMap_mem ⟨_, hζ⟩) cut
      (still c free) large.le descent (algebraic.mono fun a ha => E.algebraMap_mem ⟨a, ha⟩)
  exact lt.not_ge ((least c free).2 fewer)

/-- **A generic point of an optimal subvariety descends, or has a small special closure.** Let
`σ s`, a term of a fast growing sequence, bound the degrees of the equations of `Y`, and the degrees
and heights of their algebraic coefficients (`HasEquationsOfSize`). Let `p` be a generic point of an
optimal subvariety `Z` of `Y`. Suppose that no special correspondence of complexity
`σ (s + 9000)`, like the quotient of a torus by a subtorus, takes `p` to a point on a special
subvariety of smaller dimension than all those through `p` (`Descends`). Then integral vectors with
entries at most `σ (s + 9000)` span the Lie algebra of the least special subvariety through
`p`. -/
theorem isSpecialOfComplexityLE_of_isGenericPoint (hY : 𝒯.model.HasEquationsOfSize (σ s) Y)
    (rigid : ¬ 𝒯.Descends p (σ (s + 9000))) :
    IsSpecialOfComplexityLE 𝒯.Γ (specialClosure 𝒯.Γ p) (σ (s + 9000)) := by
  let P := 𝒯.model
  have cut : P.IsCutOut ℚ̄ (σ s) Y := hY.mono smallPolyRoots_subset_algebraicClosure le_rfl
  have family := h.isSmallFamily_of_isOptimal hσ hZ generic cut
  -- The ratios of the coordinates of `p` are small roots over `x`. So they are algebraic, because
  -- transcendental points descend.
  have root : HasRatiosIn (smallPolyRoots (σ (s + 6202)) (range x)) (P.coords p) := fun i j => by
    rw [← generic.above.div_eq]
    exact div_mem_smallPolyRoots (mem_smallPolyRoots_of_mem ⟨_, rfl⟩)
      (mem_smallPolyRoots_of_mem ⟨_, rfl⟩)
  have exponent : σ (s + 100) ≤ σ.dim (s + 6202) := by small
  have algebraic : HasRatiosIn ℚ̄ (P.coords p) := by_contra fun moves =>
    rigid <| (h.descends_of_isSmallFamily hσ exponent generic.mem_carrier family root
      moves).mono (σ.mono (by omega))
  -- Hence `p` is an optimal point that does not descend.
  have still : 𝒯.specialStructure.IsOptimalPoint Y p :=
    (𝒯.isDefinedOver_specialStructure 𝒯.pureTower.isIntegral_ζ.tower_top)
      |>.isOptimalPoint_of_hasRatiosIn cut hZ generic algebraic
  exact h.isSpecialOfComplexityLE_of_not_descends hσ hY still rigid

end Descent

/-- **Zilber–Pink in Pink's form, with bounds.** Let the term `σ s` of a fast growing sequence bound
the constants of `𝒯`. Let the ratios of the coordinates of `p` be algebraic over a finite set `D` of
numbers, by integer equations of size `σ s` (`smallPolyRoots`). Write `d p` for the
dimension of the least special subvariety through `p`, and `c D` for the number of elements of `D`
less their transcendence degree (`Finset.corank`). Then `p` lies on a special subvariety `T` with
`dim T ≤ d p + c D` whose Lie algebra is spanned by integral vectors with entries at most
`σ (s + 10 ^ 4 k)`, for any `k > d p + c D`. The factor `k` bounds the length of the induction. -/
theorem exists_isSpecialOfComplexityLE_dim_le (hσ : σ.Absorbs (ack 9))
    (h : 𝒯.ConstantsLE (σ s)) {p k} {D : Finset ℂ} (hp : p ∈ M.domain)
    (root : HasRatiosIn (smallPolyRoots (σ s) D) (𝒯.θ p)) (hk : specialDim p + D.corank < k) :
    ∃ T, IsSpecialOfComplexityLE 𝒯.Γ T (σ (s + 10 ^ 4 * k)) ∧ p ∈ T ∧
      𝒯.model.dim T ≤ specialDim p + D.corank := by
  -- Induct on `k`, for all towers at once. A step replaces `p` by a generic point of an optimal
  -- subvariety through `p`, which does not raise `d + c`, and then by its image under a descent,
  -- which lowers it. A step costs fewer than `10 ^ 4` levels.
  induction k generalizing n α β M 𝒯 s D with
  | zero => omega
  | succ k ih => ?_
  -- The point lies on the special closure of a generic point `p'` of an optimal subvariety `W` of a
  -- small set `Y`. Its vector `x` is a small root over numbers `E` with `d p' + c E ≤ d p + c D`.
  let G := 𝒯.specialStructure
  have absorbs := hσ.id_of_ack
  have defined : G.IsDefinedOver ℚ̄ :=
    𝒯.isDefinedOver_specialStructure 𝒯.pureTower.isIntegral_ζ.tower_top
  obtain ⟨Y, W, p', x, hY, optimal, generic, on_S : p ∈ specialClosure 𝒯.Γ p', E, root',
      no_larger : G.hullDim p' + E.corank ≤ G.hullDim p + D.corank⟩ :=
    G.exists_isOptimal_of_mem_smallPolyRoots absorbs defined h.card_le hp root
  rw [dim_hull hp, dim_hull generic.mem_carrier] at no_larger
  -- If `p'` does not descend, its special closure is small. Take it.
  let r := s + 40 + 9000
  obtain rigid | ⟨q, descent, drop : specialDim q < specialDim p'⟩ := em' (𝒯.Descends p' (σ r))
  · have simple := (h.mono (σ.mono le_self_add)).isSpecialOfComplexityLE_of_isGenericPoint hσ
      optimal generic hY rigid
    refine ⟨_, simple.mono (σ.mono (by omega)), on_S, ?_⟩
    rw [dim_specialClosure generic.mem_carrier]
    omega
  -- Otherwise `p'` descends to a point `q`, again a small root over `E`. Induct for `q`.
  let 𝒯' := 𝒯.centralQuotientTower
  have target : 𝒯'.ConstantsLE (σ (s + 1)) := h.centralQuotientTarget hσ
  have exponent {t} (ht : r ≤ t) : σ (s + 1 + 2) ≤ σ.dim t :=
    σ.le_dim_of_level_le (absorbs _ _ le_rfl) (by omega)
  have root_q : HasRatiosIn (smallPolyRoots (σ (r + 24)) E) (𝒯'.θ q) :=
    (h.mono (by small)).hasRatiosIn_smallPolyRoots_of_descendsTo hσ target (exponent le_rfl)
      descent generic.above fun l => mem_smallPolyRoots_of_le (root' l) (by omega)
  obtain ⟨T', simple', on_T', dim_T' : 𝒯'.model.dim T' ≤ specialDim q + E.corank⟩ :=
    ih (target.mono (σ.mono (by omega))) descent.mem_domain.2 root_q (by omega)
  -- Pull back. A special set through `p'` contains its special closure.
  obtain ⟨T, pulled, on_T,
      dim_T : 𝒯.model.dim T + specialDim q ≤ specialDim p' + 𝒯'.model.dim T'⟩ :=
    (h.mono (by small)).exists_isSpecialOfComplexityLE_of_descendsTo hσ target
      (exponent (by omega)) (descent.mono (σ.mono (by omega))) simple' on_T'
  exact ⟨T, pulled.mono (σ.mono (by omega)), G.hull_subset pulled.isSpecial on_T on_S,
    by omega⟩

/-- **Pink's form with equations** (`HasSmallHulls`). Let `g ≥ g₀` bound the constants of `𝒯`. Let
the ratios of the coordinates of `p` be algebraic over a finite set `D`, by integer equations of
size `g` (`smallPolyRoots`). Then `p` lies on a closed set `T` whose
equations have degree and height at most `ack 10 (10 ^ 19 * (g + 1))`, such that the least special
subvariety through any point of `T` has at most the dimension of that through `p` plus the number of
independent relations in `D`. It is the special subvariety of
`exists_isSpecialOfComplexityLE_dim_le`, or the whole variety. -/
theorem hasSmallHulls {g₀} (h : 𝒯.ConstantsLE g₀) : 𝒯.specialStructure.HasSmallHulls g₀ := by
  intro g hg p D hp root
  replace h := h.mono hg
  -- The whole variety has dimension at most `g`, so it serves if `g ≤ d p + c D`.
  rw [𝒯.dim_hull hp]
  obtain many | few := le_or_gt g (specialDim p + D.corank)
  · refine ⟨M.domain, 𝒯.model.isCutOut_carrier, hp, fun q hq => ?_⟩
    linarith [𝒯.dim_hull hq, h.specialDim_le hq]
  -- Otherwise work in the scale `ρ = ack 10`, at the level `g`.
  let ρ := GrowthScale.ackermann 9 (by norm_num)
  have hρ : ρ.Absorbs (ack 9) := GrowthScale.absorbs_ackermann _
  have le : g ≤ ρ g := ρ.strictMono.le_apply
  obtain ⟨T, simple, mem, dim_T : 𝒯.model.dim T ≤ specialDim p + D.corank⟩ :=
    (h.mono le).exists_isSpecialOfComplexityLE_dim_le hρ hp
      (root.mono (smallPolyRoots_mono le subset_rfl)) few
  -- The set `T` has small equations, and it contains the special closures of its points.
  have small : 𝒯.model.HasEquationsOfSize (ρ (g + 10 ^ 4 * g + 253)) T :=
    (h.mono (le.trans (ρ.mono le_self_add))).hasEquationsOfSize_special hρ simple
  have level_le : g + 10 ^ 4 * g + 253 ≤ 10 ^ 19 * (g + 1) := by omega
  exact ⟨T, small.of_le (ρ.mono level_le), mem,
    fun q hq => (𝒯.specialStructure.hullDim_le simple.isSpecial hq).trans dim_T⟩

/-! ### Arbitrary complex coefficients -/

/-- **Pink's form on powers.** Let `j ≤ σ s`. If `2 ^ e * j` exceeds the number of constants `T`,
the points of gap `j` are sparse from the bound `σ (s + 100 e)` on (`HasSparseGaps`),
by Pink's form on `X ^ 2 ^ e`; for a square of a mixed Shimura
variety `X` is again one, with bounded constants. This is what bounds the optimal subvarieties of a
set `Y` with arbitrary complex coefficients: a long tuple of general points of optimal subvarieties
of `Y` depends on these coefficients only once, so they bring few relations. -/
theorem hasSparseGaps (h : 𝒯.ConstantsLE (σ s)) (hσ : σ.Absorbs (ack 9)) {j} {T : Finset ℂ}
    (hj : j ≤ σ s) (lt : T.card < 2 ^ e * j) :
    𝒯.specialStructure.HasSparseGaps univ j T (σ (s + 100 * e)) := by
  induction e generalizing n α β M 𝒯 s j with
  | zero => exact h.hasSmallHulls.hasSparseGaps h.card_le hj (by simpa using lt)
  | succ e ih =>
    -- The square takes the place of `𝒯`.
    have square : (𝒯.prod 𝒯).ConstantsLE (σ (s + 100)) := (h.prod hσ h).mono (by small)
    rw [show s + 100 * (e + 1) = s + 100 + 100 * e by ring]
    exact isSquare.hasSparseGaps (ih square (by small) (by rwa [← mul_assoc]))

end PolarizedMixedDatum.ThetaTower.ConstantsLE

