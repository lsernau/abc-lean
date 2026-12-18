import Lib.AxSchanuel.Theorem
import Lib.Optimal.Complexity.Small
import Lib.Optimal.PilaZannier.Conjugates

/-!
# Optimal points of a period domain

This file applies the conclusion of the Ax–Schanuel theorem to points that are optimal in the sense
of Zilber–Pink. Let `𝒳` be a period domain in a Lie algebra `𝔤`, let `Q` map it to projective
space, and let `G` be a family of special subvarieties that come from rational subalgebras of `𝔤`,
as on a Shimura variety (`HasSpecialSubdomains`). The *hull* of a point is the least special
subvariety through it. A point `p` of `V` is *optimal* if every subvariety of `V` of positive
dimension through `p` has codimension larger than the dimension of the hull of `p` in each special
subvariety containing it.

A rational subalgebra `U` defines the subdomain `X_U` of the points whose cocharacter lies in `U_ℂ`.
Let `X_U ∋ p` be no larger than the hull of `p`. Let a subvariety `W ∋ p` of `V` lie in the Zariski
closure of a weakly special subdomain through `p` (`LiesOverSlice`), with algebra `N` and at most
`dim W` tangent directions modulo `U`. If `p` is optimal, then `W` is a point, as the sum of `N` and
the part of `U` that normalises it gives a special subvariety in which `W` has small codimension. So
the subdomain has no such direction (`coord_mem_of_liesOverSlice`). Also, if `Q` is an immersion and
`V` is Zariski closed, an optimal point is isolated among the points of `V` whose chart coordinate
lies in a subalgebra `K ⊆ U_ℂ` that holds its cocharacter; these lie in `X_U`
(`eventually_eq_of_coord_mem`). The counts of optimal points in `New.Shimura.ZilberPink` and
`New.Mixed.Counting` use these results.

Reference: Daw, Ren, Applications of the hyperbolic Ax-Schanuel conjecture, 2018, proof of Thm 14.2;
Habegger, Pila, O-minimality and certain atypical intersections, 2016, §9.
-/

open Cocharacter Filter Matrix Module Set Topology

namespace PeriodDomain

variable {𝔤 : LieBasis} {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {X : Set A}
  {𝒳 : PeriodDomain 𝔤 X} {Q : QuasiProjectiveModel A} {G : Q.SpecialStructure} {V : Set A} {p : A}

variable (𝒳 p) in
/-- The complex subalgebra `K` of `𝔤` contains the Hodge cocharacter `μ p` and lies in the complex
span of a rational subalgebra `U` whose subdomain `X_U = {x | μ x ∈ U_ℂ}` has dimension at most
`d`. In use `d` is the dimension of the hull of `p`. The Mumford–Tate algebra of `p` is then an
example, and `K` serves in its place when points are counted. -/
structure CutsOutSubdomain (K : Submodule ℂ (𝔤.ι → ℂ)) (d : ℕ) : Prop where
  /-- The subspace contains the cocharacter of `p`. -/
  mem : 𝒳.μ p ∈ K
  /-- The subspace is closed under the bracket. -/
  isSubalgebra : K.IsSubalgebra
  /-- It lies in a rational subalgebra whose subdomain has dimension at most `d`. -/
  exists_le : ∃ U : Submodule ℚ (𝔤.ι → ℚ),
    U.complexSpan.IsSubalgebra ∧ K ≤ U.complexSpan ∧ 𝒳.sliceDim U ≤ d

variable (𝒳 G) in
/-- The special subvarieties of `G` come from rational subalgebras of `𝔤`, as on a Shimura variety:
the subdomain `X_U = {x ∈ X | μ x ∈ U_ℂ}` of a rational subalgebra `U`, if it holds a point `p`,
lies in a special subvariety of no larger dimension. Here `μ x` is the cocharacter of `x`. -/
def HasSpecialSubdomains : Prop :=
  ∀ (U : Submodule ℚ (𝔤.ι → ℚ)) p, U.complexSpan.IsSubalgebra → p ∈ X → 𝒳.μ p ∈ U.complexSpan →
    ∃ Y, G.Special Y ∧ {x ∈ X | 𝒳.μ x ∈ U.complexSpan} ⊆ Y ∧ Q.dim Y ≤ 𝒳.sliceDim U

namespace HasSpecialSubdomains

-- The point `p` is optimal, and `K` cuts out a subdomain through it no larger than its hull.
variable {𝒳 : PeriodDomain 𝔤 Q.carrier}
  (geometry : 𝒳.HasSpecialSubdomains G) (optimal : G.IsOptimalPoint V p)
  {K} (cuts : 𝒳.CutsOutSubdomain p K (G.hullDim p))
include geometry optimal cuts

/-- **Slices through an optimal point.** Let `p` be an optimal point of `V`: each larger subvariety
of `V` through `p` has a larger codimension in its special closure. Let a subvariety `W ∋ p` of `V`
lie in the Zariski closure of a weakly special subdomain (`slice`) through `p` whose tangent space
has dimension at most `dim W` modulo a subspace `L` (`LiesOverSlice`). Let `L` lie in a subalgebra
`K` that cuts out the least special subvariety through `p` (`CutsOutSubdomain`). Then the chart
centred at `p` (`coord`) takes the slice into `L`. -/
theorem coord_mem_of_liesOverSlice {W N L} (lies : 𝒳.LiesOverSlice Q V W N p L) (le : L ≤ K) {x}
    (hx : x ∈ 𝒳.slice N p) : 𝒳.coord p x ∈ L := by
  -- Let `K ⊆ U_ℂ` with `X_U` no larger than the hull, and let `U'` be the part of `U` that
  -- normalises `N`. It is a rational subalgebra and contains `μ p`, and `N + U'` is a subalgebra.
  obtain ⟨U, hU, le_U : K ≤ U.complexSpan, small : 𝒳.sliceDim U ≤ G.hullDim p⟩ := cuts.exists_le
  have hN := lies.isStable
  obtain ⟨N', normalizer_eq⟩ := LieBasis.exists_complexSpan_eq_normalizer N
  let U' := U.complexSpan ⊓ N.complexSpan.normalizer
  have hU' : U'.IsSubalgebra := hU.inf Submodule.isSubalgebra_normalizer
  have μ_mem : 𝒳.μ p ∈ U' := ⟨le_U cuts.mem, hN.lie_mem⟩
  have span_eq : (N ⊔ U ⊓ N').complexSpan = N.complexSpan ⊔ U' := by
    simp only [U', ← normalizer_eq, Submodule.piBaseChange_sup, Submodule.piBaseChange_inf]
  have sum : (N ⊔ U ⊓ N').complexSpan.IsSubalgebra := by
    rw [span_eq]
    exact hN.isSubalgebra.sup_of_le_normalizer hU' inf_le_right
  -- The special subvariety `Y` of the sum contains the slice, hence `W`.
  have in_sum : 𝒳.μ p ∈ (N ⊔ U ⊓ N').complexSpan := span_eq.ge (Submodule.mem_sup_right μ_mem)
  obtain ⟨Y, special, cover, dim_Y⟩ := geometry _ p sum hN.mem in_sum
  have slice_subset : 𝒳.slice N p ⊆ Y := fun y hy =>
    cover ⟨hy.1, span_eq.ge (by simpa using Submodule.add_mem_sup hy.2 μ_mem)⟩
  have subset : W ⊆ V ∩ Y := subset_inter lies.subset
    (lies.subset_of_slice_subset Y (G.isClosed_of_special special) slice_subset)
  -- Both summands are graded, so the tangent space of the sum lies in `S + M`, the sum of the
  -- tangent spaces of `N` and `U`. A vector of `S` in `L` lies in both.
  set T := tangent (𝒳.μ p)
  set S := N.complexSpan ⊓ T
  let M := U.complexSpan ⊓ T
  have graded : (N.complexSpan ⊔ U') ⊓ T ≤ S ⊔ M := by
    grw [(isShort hN.mem).sup_inf_tangent hN.lie_mem (hU' _ μ_mem), show U' ≤ _ from inf_le_left]
  have kernel : S ⊓ L ≤ S ⊓ M := fun a ⟨ha, in_L⟩ => ⟨ha, le_U (le in_L), ha.2⟩
  have dim_le : Q.dim Y ≤ G.hullDim p + Q.dim W := by
    rw [IsStable.sliceDim_eq ⟨hN.mem, sum, sum _ in_sum⟩, span_eq] at dim_Y
    linarith [Submodule.finrank_mono graded, S.finrank_sup_add_finrank_inf_eq M,
      Submodule.finrank_mono kernel, lies.finrank_le, 𝒳.finrank_le_sliceDim (U := U) hN.mem]
  -- So `W` has small codimension in `Y`. As `p` is optimal, it is a point, and `S` lies in `L`.
  have point : Q.dim W = 0 :=
    optimal.dim_eq_zero Y W special lies.isSubvariety subset lies.mem dim_le
  have inside : S ⊓ L = S :=
    Submodule.eq_of_le_of_finrank_le inf_le_left (by simpa [point] using lies.finrank_le)
  exact (inside.ge ⟨(hN.mem_slice_iff.1 hx).2, coord_mem_tangentSpace hN.mem hx.1⟩).2

/-- **An optimal point is isolated in the part of `V` in its hull, read in a chart.** Let `Q`
immerse the whole domain in projective space (`IsLocalEmbedding`). Let `p` be an optimal point of a
Zariski closed set `V`, and let `K` cut out the least special subvariety through it
(`CutsOutSubdomain`). Near `p`, no other point of `V` has its coordinate (`coord`) in `K`. -/
theorem eventually_eq_of_coord_mem
    (embeds : ChartedSet.IsLocalEmbedding Q.carrier 𝒳.coord Q.coords) (hV : Q.IsClosed V) :
    ∀ᶠ x in 𝓝 p, x ∈ V → 𝒳.coord p x ∈ K → x = p := by
  -- These points lie in `X_U`, for `K ⊆ U_ℂ`. So they lie in a special subvariety `Y` no
  -- larger than the hull of `p`.
  have hp := hV.subset optimal.mem
  obtain ⟨U, hU, le : K ≤ U.complexSpan, small : 𝒳.sliceDim U ≤ G.hullDim p⟩ := cuts.exists_le
  have in_U : 𝒳.μ p ∈ U.complexSpan := le cuts.mem
  obtain ⟨Y, special, cover, dim_Y⟩ := geometry U p hU hp in_U
  have in_Y {x} (hx : x ∈ V) (inside : 𝒳.coord p x ∈ K) : x ∈ V ∩ Y := by
    have sub_mem : 𝒳.μ x - 𝒳.μ p ∈ U.complexSpan :=
      𝒳.sub_mem ⟨hp, hU, hU _ in_U⟩ (hV.subset hx) (le inside)
    exact ⟨hx, cover ⟨hV.subset hx, by simpa using add_mem sub_mem in_U⟩⟩
  -- If other points of `V ∩ Y` accumulate at `p`, so do those of a subvariety `W` of it.
  by_contra! others
  have on_Y : AccPt p (𝓟 (V ∩ Y)) :=
    accPt_iff_frequently.2 <| others.mono fun x ⟨hx, inside, ne⟩ => ⟨ne, in_Y hx inside⟩
  obtain ⟨W, subset, hW : Q.IsSubvariety W, often, -⟩ :=
    Q.isNoetherian.exists_isSubvariety_of_prime (AccPt p <| 𝓟 ·) (by simp [AccPt])
      (by simp [← sup_principal, accPt_sup]) (hV.inter (G.isClosed_of_special special)) on_Y
  -- The analytic set `W` is closed in the domain, so it holds `p`. Then it has dimension zero.
  have mem : p ∈ W := (embeds.isAnalytic hW.isClosed).mem_of_mem_closure hW.isClosed.subset hp
    often.clusterPt.mem_closure
  have point : Q.dim W = 0 := optimal.dim_eq_zero Y W special hW subset mem (by omega)
  -- But near `p` no other point has the projective image of `p`.
  obtain ⟨x, ⟨alone, hx⟩, ne⟩ := accPt_iff_nhds.1 often _ <| eventually_nhdsWithin_iff.1 <|
    (embeds.eventually_eq_of_proportional hp).curry.self_of_nhdsWithin hp
  exact ne (alone (hW.isClosed.subset hx) (hW.proportional_of_dim_eq_zero point mem hx)).symm

end HasSpecialSubdomains

end PeriodDomain
