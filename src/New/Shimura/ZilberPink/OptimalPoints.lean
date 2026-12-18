import Lib.Hermitian.PeriodMap.PeriodDomain
import New.Shimura.ZilberPink.Counting.Incidence
import New.Shimura.ZilberPink.Geometry

/-!
# Few optimal points

This file is the counting half of the Pila–Zannier strategy for a pure Shimura variety; `Main` sets
it against large Galois orbits. The model `P` embeds `Γ \ X` in projective space. The hypothesis `R`
bounds its data by `σ s` (`Model.SizeLE`), a term of a growth scale, and `P.specialGeometry` is the
family of its special subvarieties. The *hull* `⟨y⟩` is the least special subvariety through `y`;
the *complexity* of a special subvariety is the least denominator of the projection onto a
subalgebra that defines it, like the discriminant of a CM point. A point `y ∈ V` is *optimal*
(`IsOptimalPoint`) if each subvariety `Y ⊆ V` of positive dimension through `y` has defect
`dim ⟨Y⟩ - dim Y` larger than `dim ⟨y⟩`, the defect of `y`.

Main result (`hasFewOptimalPoints`): a set cut out in degree `δ` has at most `(δ + 2) ^ a` optimal
points in `Γ \ X` with a hull of complexity at most `2 ^ δ`, where `a` depends only on the size of
the model. Move the points into a Siegel set.
There `V` is a tame limit, the substitute for a definable set
(`Counting.TameOnSiegelSet`), and through each point the kernel of an integral matrix of logarithmic
height `δ ^ O(1)` cuts out a subdomain no larger than the hull (`exists_cutsOutSubdomain`).
`Counting.Incidence` counts the points incident with such a matrix, Pila–Wilkie fashion. Algebraic
curves of matrices do no harm: by Ax–Schanuel a point that moves with the matrix is not optimal.
-/

open Filter Growth Khovanskii Matrix Module Set Topology

namespace HermitianDatum.Model

variable {n : ℕ} {D : HermitianDatum n} {V : Set (Fin n → ℝ)} {y : Fin n → ℝ}
    {σ : GrowthScale} {s t : ℕ}
  (P : D.Model)

/-- In a Siegel set, a special subvariety of low complexity is cut out by a rational subspace of low
height; this turns the count of points with such a hull into a count of integral vectors. Let `τ` be
a growth scale, with its two bounds `τ.dim t ≤ τ t`. Let the rank be at most `τ.dim t`, let `y` lie
in the Siegel set of the standard basis with constant `τ t`, and let `S ∋ y` be special of
complexity at most `τ t`. Then some `U`, spanned by integral vectors with entries at most
`τ (t + 30)`, cuts out a subdomain through `y` that is no larger than `S` (`CutsOutSubdomain`). The
statement records only this bound on the dimension. In the proof `U` is a subalgebra that defines
`S`; for a CM point of the upper half plane it is the torus. -/
theorem exists_cutsOutSubdomain {τ : GrowthScale} (dim_le : n ≤ τ.dim t)
    (hy : y ∈ D.siegelSet 1 (τ t)) {S} (simple : P.specialComplexity.AtMost S (τ t))
    (in_S : y ∈ S) :
    ∃ U : Submodule ℚ (Fin n → ℚ), U.SpanSizeLE (τ (t + 30)) ∧
      D.periodDomain.CutsOutSubdomain y U.complexSpan (P.toQuasiProjectiveModel.dim S) := by
  -- `S` is the image of the subdomain of a subalgebra `U ∋ y` with small generators.
  obtain ⟨U₀, den, subalgebra, -, rfl⟩ := simple
  obtain ⟨U, hU, mem, spanned, eq⟩ := exists_spanSizeLE_orbit_eq dim_le subalgebra den in_S hy
  have dim_eq : P.toQuasiProjectiveModel.dim (Zariski.orbit P.Γ (D.subdomain U₀)) = D.sliceDim U :=
    eq ▸ (P.isSubvariety_and_dim_subdomain hU mem).2
  exact ⟨U, spanned, {
    mem := hodgeCocharacter_mem_complexSpan_iff.2 mem.2
    isSubalgebra := hU.piBaseChange ℂ
    exists_le := ⟨U, hU.piBaseChange ℂ, le_rfl, dim_eq.ge⟩ }⟩

/-- A nonempty subdomain `X ∩ U_ℝ` of a rational subalgebra `U` lies in a special subvariety of the
model of no larger dimension, its image. -/
theorem hasSpecialSubdomains : D.periodDomain.HasSpecialSubdomains P.specialGeometry := by
  intro U y hU hy mem
  replace hU : U.IsSubalgebra := isSubalgebra_complexSpan_iff.1 hU
  have origin : y ∈ D.subdomain U := ⟨hy, hodgeCocharacter_mem_complexSpan_iff.1 mem⟩
  exact ⟨Zariski.orbit P.Γ (D.subdomain U), ⟨U, hU, ⟨y, origin⟩, rfl⟩,
    fun x hx => Zariski.subset_orbit ⟨hx.1, hodgeCocharacter_mem_complexSpan_iff.1 hx.2⟩,
    (P.isSubvariety_and_dim_subdomain hU origin).2.le⟩

variable {P} in
/-- **Few optimal points.** Let the data have size `σ s`. If `V` is cut out by complex polynomials
of degree at most `δ`, its optimal points `y` whose least special subvariety `⟨y⟩` has complexity at
most `2 ^ δ` have at most `(δ + 2) ^ σ (s + 10 ^ 9)` images in projective space. The margin `10 ^ 9`
is far larger than the proof needs. One step of the scale must outgrow the Ackermann function
`ack 4`, as in `Model.SizeLE.isTameOn`. -/
theorem SizeLE.hasFewOptimalPoints (R : P.SizeLE (σ s)) (hσ : σ.Absorbs (ack 4)) :
    P.specialComplexity.HasFewOptimalPoints (σ (s + 10 ^ 9)) := by
  -- Reduction to the Siegel set `𝔉` costs `100` steps of `σ`, and tameness over it `3322` steps.
  -- Count in the scale `τ` of the powers of `X + 2`.
  intro X V hV
  let G := P.specialGeometry
  let 𝔉 := D.siegelSet 1 (σ (s + 100))
  obtain ⟨u, hu⟩ : ∃ u, u = s + 100 + 3322 := ⟨_, rfl⟩
  let τ := σ.exp (X + 2)
  have X_le : X ≤ τ u := le_self_add.trans (σ.add_two_le_pow ..)
  -- The counting theorem applies at the level `u + 30`, with `h` the identity: the scale grows
  -- fast, the cocharacter is linear, the rank is small and `V` has degree `X ≤ τ u`.
  have absorbs : τ.DimAbsorbs (2 ^ ·) := (hσ.dimAbsorbs_pow X).two_pow_of_ack
  have linear : IsPoly ∅ 3 D.periodDomain.μ :=
    (isPoly_linear hodgeCocharacter.toLinearMap).mono (by norm_num)
  have dim : n ≤ τ.dim u :=
    σ.le_size_of_level_le R.sizeLE.dim_le (by omega)
  have tame : IsTameOn (τ.dim u) (τ.dim u) P.θ 𝔉 D.domain := hu ▸ (R.of_le le_self_add).isTameOn hσ
  have last : τ (u + 30 + 60) ≤ τ (s + 10 ^ 9) := τ.mono (by omega)
  -- So it is enough to find, for each `y`, an optimal point of `𝔉` with the same image whose hull a
  -- small subspace cuts out.
  refine (PeriodDomain.imageCount_le_of_cutsOutSubdomain (s := u + 30) P.isModerateEmbedding
    P.hasSpecialSubdomains linear absorbs (by small)
    (tame.mono (by small) (by small) subset_rfl subset_rfl) (hV.mono subset_rfl (by small)) .id
    ?_).trans (mod_cast last)
  -- A translate of `y` lies in `𝔉`; it is optimal, with the same hull.
  rintro y ⟨still, simple⟩
  have hy : y ∈ D.domain := hV.isClosed.subset still.mem
  obtain ⟨γ, hγ, reduced⟩ := R.siegelSetCovers hσ.id_of_ack hy
  have same := P.proportional_act hγ hy
  rw [G.hull_eq_of_proportional hy reduced.1 same] at simple
  have optimal : G.IsOptimalPoint V (γ • y) := still.of_proportional hV.isClosed reduced.1 same
  -- A small subalgebra cuts out this hull.
  have larger : γ • y ∈ D.siegelSet 1 (τ.expSameDim u) :=
    siegelSet_mono (mod_cast (σ.mono (by omega)).trans (τ.expSameDim.dim_le_size u)) reduced
  obtain ⟨U, small, cuts⟩ := P.exists_cutsOutSubdomain (τ := τ.expSameDim) dim larger
    (P.specialComplexity.mono _ (Nat.pow_le_pow_right two_pos X_le) simple) (G.mem_hull reduced.1)
  exact ⟨γ • y, ⟨reduced, optimal, U, small, cuts⟩, same⟩

end HermitianDatum.Model
