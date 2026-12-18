import New.Period.GaloisImage.Frobenius
import Lib.Group.Congruence
import Lib.Hermitian.Slice.Denominator
import New.Period.AlgebraicPoint.Height
import New.Period.Denominator.Main
import New.Shimura.CanonicalTower.Graph
import New.Shimura.CanonicalTower.Small

/-!
# Large Galois orbits

This file proves step 16 of the overview, *large orbits*, on which the Zilber–Pink theorems rest: a
point `y` of a Shimura variety `Γ \ X` over a number field `k` has complexity at most
`([k : ℚ] + 2) ^ c`, where `c` depends only on the size of the quasi-projective model. The main
theorem is `Model.SizeLE.complexity_le`, used in `Shimura.ZilberPink.Main` and for mixed Shimura
varieties.

Here `𝔤` is a Lie algebra on `ℤⁿ`, and a point `y` of `X ⊆ 𝔤_ℝ` acts on `𝔤_ℝ` by `ad y`. The
*denominator* of a rational subspace is the least common denominator of the matrix of the projection
onto it, orthogonal for the Killing form. The Mumford–Tate algebra `mt(y)` cuts out the least
special subdomain `X ∩ mt(y)_ℝ` through `y`. The *complexity* of `y` is the denominator of the
normaliser of `mt(y)`, the largest subalgebra that cuts out the same subdomain; the induction step
below pulls this normaliser back from one point to another. For `𝔰𝔩₂(ℤ)` a CM point of discriminant
`Δ` has complexity `|Δ|` or `|Δ| / 2`.

Idea. Drop the compact rational factors and pass to `𝔤 ⊗ F`, with `F` totally real, which is
quasi-split at all primes and has a *tower*: a model with its congruence covers, like the curves
`X(N)` over `X(M)` (`IsBoundedQuasiSplit`). Move `y` into a Siegel set and induct on `dim mt(y)`. A
*small slice* (`HasSmallSlice`) is a set `X ∩ (y + U_ℝ)`, where `U` is an ideal of `mt(y)` that has
small denominator and is not central; it is a factor of the least special subdomain.
If `y` has a small slice, pass to a point of it with smaller `mt`. If not, `y` has small height by
step 15 (`AlgebraicPoint.Height`), and the *period bound* applies (`Denominator.Main`), an analogue
of the Masser–Wüstholz isogeny theorem.

Bounds are terms of *scales* (`New.Period.Defs`), sequences with `τ s ^ τ.dim s ≤ τ (s + 1)`; so
`s + j` counts `j` polynomial losses. The scale `σ` bounds the constants of `𝔤` and the tower;
`σ s = ack 9 s` serves in the main theorem, whose proof counts in a slower scale such as `ack 8 s`.
*Small* means at most `τ (s + j)` for a numeral `j`, where in use `τ`
is `σ.polySameDim d`, the scale `s ↦ (d + σ.dim 0) ^ σ.dim s ^ s` of polynomials in a bound `d` for
the degree of `y`.
-/

open Matrix Module

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale} {s : ℕ}
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ}

namespace CongruenceTower.IsBoundedQuasiSplit

variable (hT : T.IsBoundedQuasiSplit σ τ s) (hy : T.IsDefinedOver k y)
include hT hy

/-- **Descent along a small slice.** Let `σ s` bound the constants of the quasi-split tower (`hT`).
Let `y` have degree at most `τ s`, lie in the Siegel set with constant `τ s` (`reduced`) and have a
small slice, given by an ideal `U` of denominator at most `τ s` (`moves`). Then some point `x`
of degree at most `τ (s + 171)` has `mt(x) < mt(y)`, and a bound `τ t` for the complexity of `x`,
with `t ≥ s + 171`, gives the bound `τ (t + 47)` for that of `y`. The point `x` is a point of the
slice that a small maximal torus of `U` fixes. For example, if `mt(y) = 𝔰𝔩₂ × 𝔰𝔩₂` on `ℍ²`, the
second factor is such a `U`, of denominator `1`; the slice is `{y₁} × ℍ`, and `x = (y₁, x₂)` with
`x₂` a CM point. The numerals only count polynomial losses. -/
theorem exists_mumfordTateAlgebra_lt (degree_le : finrank ℚ k ≤ τ s)
    (reduced : y ∈ D.siegelSet 1 (τ s)) (moves : D.HasSmallSlice y (τ s)) :
    ∃ x k₁, T.IsDefinedOver k₁ x ∧ finrank ℚ k₁ ≤ τ (s + 171) ∧
      D.mumfordTateAlgebra x < D.mumfordTateAlgebra y ∧
      ∀ t ≥ s + 171, D.complexity x ≤ τ t → D.complexity y ≤ τ (t + 47) := by
  -- Take a point `x` of the slice that is fixed by a small maximal torus `C` of `U`.
  obtain ⟨U, ideal, den, not_le⟩ := moves
  have stable : D.IsNormalisedSubalgebra U y :=
    (isNormalisedSubalgebra_mumfordTateAlgebra hy.mem).of_isIdeal ideal
  have size : D.toLieLattice.SizeLE (τ.dim (s + 39)) := hT.sizeLE_dim.mono (by small)
  have small : U.SpanSizeLE (τ (s + 31)) := stable.spanSizeLE_of_mem_siegelSet_one
    hT.sizeLE_dim.dim_le (siegelSet_mono (by small) reduced) (by small)
  obtain ⟨x, hx : x ∈ D.slice U y, -, C, torus : D.IsTorusAt C x, maximal : D.IsCartanIn U C,
      C_small : C.SpanSizeLE (τ (s + 95))⟩ :=
    stable.exists_isTorusAt size.sizeIn (small.mono (by small))
  -- A small subalgebra `R` of `𝔤 × 𝔤` determines `x` from `y`, so `x` has small degree. It pulls
  -- `N(mt x)` back to `N(mt y)`, so it leads the complexity back.
  let R := pairAlgebra U (U.normalizer ⊓ C.centralizer)
  have hR : D.IsIsolatedInFiber D R y x := torus.isIsolatedInFiber stable hx maximal
  have R_small : (D.prod D).den R ≤ τ (s + 135) :=
    den_pairAlgebra_le (size.mono (by small)) (small.mono (by small)) C_small
  have reduces := (hT.mono (Nat.le_add_right s 34)).siegelSetCovers
  obtain ⟨k₁, -, defined, degree : finrank ℚ k₁ ≤ τ (s + 169) * finrank ℚ k⟩ :=
    hR.exists_isDefinedOver reduces R_small reduces (by small [size.dim_le]) hy hy.ζ_mem
  have drops : D.mumfordTateAlgebra x < D.mumfordTateAlgebra y :=
    mumfordTateAlgebra_lt_of_mem_slice ideal hx torus maximal not_le
  refine ⟨x, k₁, defined, degree.trans (by small), drops, fun t le => ?_⟩
  replace reduces : D.SiegelSetCovers T.Γ (τ t) := reduces.mono (by small)
  exact hR.complexity_le_of_preimage (by small [R_small]) reduces reduces (size.mono (by small))
    (by small [size.dim_le]) (mem_normalizer_mumfordTateAlgebra_iff ideal hx torus maximal hy.mem)

/-- **Large orbits in a quasi-split tower.** Let `σ s` bound the constants of the tower (`hT`),
let `τ s` bound the degree of `y`, and let `dim mt(y) < r`. Then the complexity of `y` is at most
`τ (s + 10 ^ 16 * r)`: each drop of `dim mt` costs a bounded number of polynomial losses. The
numeral is a round number above the losses in the height bound
(`IsEffective.hasSmallSlice_or_degreeHeightLE`) and in the period bound
(`IsBoundedQuasiSplit.complexity_le`). -/
theorem complexity_le_of_finrank_mumfordTateAlgebra_lt {r : ℕ} (degree_le : finrank ℚ k ≤ τ s)
    (lt : finrank ℚ (D.mumfordTateAlgebra y) < r) : D.complexity y ≤ τ (s + 10 ^ 16 * r) := by
  induction r generalizing s y k with
  | zero => omega
  | succ r ih =>
    -- Work at a level `t` above the losses of the dichotomy. We may assume that `y` is reduced.
    obtain ⟨t, ht⟩ : ∃ t, s + 10 ^ 8 + 101 = t := ⟨_, rfl⟩
    have hT' : T.IsBoundedQuasiSplit σ τ t := hT.mono (by omega)
    wlog reduced : y ∈ D.siegelSet 1 (τ t) generalizing y with of_reduced
    · obtain ⟨γ, hγ, reduced⟩ := ht ▸ (hT.mono le_self_add).siegelSetCovers hy.mem
      exact (complexity_act γ).ge.trans <| of_reduced (hy.act ⟨γ, hγ⟩)
        (by rwa [mumfordTateAlgebra_act γ, Subgroup.smul_def, finrank_smul]) reduced
    -- By the dichotomy, `y` has a small slice or small height.
    obtain moves | small := (hT.isEffective.mono (hT.size_le_dim _)).hasSmallSlice_or_degreeHeightLE
      hT.dimAbsorbs_two_pow hy (by small)
    · -- Descend to a point `x` with smaller `mt`, apply the induction to it, and come back.
      obtain ⟨x, k₁, defined, degree₁ : finrank ℚ k₁ ≤ τ (t + 171),
          drops : _ < D.mumfordTateAlgebra y,
          back : ∀ u ≥ t + 171, D.complexity x ≤ τ u → D.complexity y ≤ τ (u + 47)⟩ :=
        hT'.exists_mumfordTateAlgebra_lt hy (τ.le_size_of_level_le degree_le (by omega)) reduced
          (moves.mono (τ.mono (by omega)))
      have at_x : D.complexity x ≤ τ (t + 171 + 10 ^ 16 * r) :=
        ih (hT'.mono le_self_add) defined degree₁
          (by linarith [Submodule.finrank_lt_finrank_of_lt drops])
      exact (back _ le_self_add at_x).trans (τ.mono (by omega))
    · -- At small height the period bound applies.
      replace small : T.DegreeHeightLE k y (τ t) := small.mono (τ.mono (by omega))
      exact (hT'.complexity_le small reduced).trans (τ.mono (by omega))

end CongruenceTower.IsBoundedQuasiSplit

/-- **Large Galois orbits.** Let `θ` be a quasi-projective model of `Γ \ X`, with `Γ` congruent to
`1` modulo `3` (`Model`), and let `y ∈ X`. Let the term `σ s` of a
scale bound its size (`Model.SizeLE`: the datum, the index of `Γ`, the growth of `θ` and the degrees
and heights of the equations). If the number field `k` contains the ratios `θ_i(y) / θ_j(y)`
(`HasRatiosIn`), the complexity of `y` is at most `([k : ℚ] + 2) ^ σ (s + 500)`. So a point of
large complexity has large degree. The hypothesis `hσ` says that `x ≤ σ t` implies
`ack 8 x ≤ σ.dim (t + 1)`, for the Ackermann function `ack`; it leaves room for estimates that are
repeated a number of times depending on the data, like the steps of the induction. The scale
`σ s = ack 9 s` (`GrowthScale.ackermann 8`) has this property and gives the exponent
`ack 9 (s + 500)`. The numeral is not sharp.

Examples, for `𝔰𝔩₂(ℤ)` and its square. A root of a primitive form `a τ² + b τ + c` of discriminant
`Δ < 0` has `mt` spanned by `!![b, 2 c; -2 a, -b]`, and complexity `|Δ|` for odd `b`, `|Δ| / 2` for
even `b`. For two elliptic curves without CM joined by a cyclic isogeny of degree `N`, `mt` is the
graph of a conjugation and the complexity is `2 N`. -/
theorem Model.SizeLE.complexity_le {P : D.Model} (h : P.SizeLE (σ s)) (hσ : σ.Absorbs (ack 8))
    (hy : y ∈ D.domain) [FiniteDimensional ℚ k] (rational : HasRatiosIn k (P.θ y)) :
    D.complexity y ≤ (finrank ℚ k + 2) ^ σ (s + 500) := by
  -- Count in a slower scale `ρ`, from the index `σ s` on. Take a small morphism `α`, whose
  -- kernel fixes the domain, to a quasi-split datum with a tower `T`. All data have size `ρ r`.
  obtain ⟨ρ, hρ : ρ.Absorbs (ack 7), slower : σ.Absorbs ρ⟩ :=
    hσ.exists_absorbed_growthScale_of_ack_succ (by norm_num)
  have start : P.SizeLE (ρ (σ s)) := h.mono ρ.strictMono.le_apply
  obtain ⟨r, hr⟩ : ∃ r, σ s + 1000 + 10 ^ 7 = r := exists_eq'
  obtain ⟨_, D', T, α, tower : T.IsSmall ρ r, hα, den : (D.prod D').den (graphOn ⊤ α) ≤ ρ r,
      kernel : ∀ y ∈ D.domain, α.mulVecLin.ker ≤ D.stabilizer y⟩ :=
    hr ▸ exists_isMorphism_congruenceTower_isSmall start.sizeLE.toSizeLE hρ
  have hP : P.SizeLE (ρ r) := start.of_le (by omega)
  -- In the scale `τ` of the powers of the degree, the image `x` has small degree and complexity.
  let τ := ρ.polySameDim (finrank ℚ k + 2)
  have hT : T.IsBoundedQuasiSplit ρ τ r := ⟨tower, rfl⟩
  let x := α.map ((↑) : ℚ → ℝ) *ᵥ y
  obtain ⟨k', defined, degree⟩ : ∃ k', T.IsDefinedOver k' x ∧
      finrank ℚ k' ≤ ρ (r + 10 ^ 6) * finrank ℚ k :=
    hP.exists_isDefinedOver_finrank_le hT.absorbs_ack_four hT.sizeLE_baseModel
      hT.ζ_mem_smallPolyRoots hα den hy rational
  have degree_le : finrank ℚ k' ≤ τ (r + 10 ^ 7) := τ.le_size_of_level_le
    (degree.trans (τ.mul_le (hT.size_le _) (le_self_add.trans (ρ.le_polySameDim ..)))) (by omega)
  have dim_le : finrank ℚ (D'.mumfordTateAlgebra x) ≤ ρ r :=
    (Submodule.finrank_le _).trans (by simpa using hT.isSmallWithSpecialBasePoint.sizeLE.dim_le)
  -- The induction on `dim mt(x) ≤ ρ r` ends at the level `t`.
  obtain ⟨t, ht⟩ : ∃ t, r + 10 ^ 7 + 10 ^ 16 * (ρ r + 1) = t := exists_eq'
  have image : D'.complexity x ≤ τ t := ht ▸
    (hT.mono le_self_add).complexity_le_of_finrank_mumfordTateAlgebra_lt defined degree_le
      (Nat.lt_succ_of_le dim_le)
  -- The bound comes back to `y` along the graph of `α`, as `τ t` also bounds its denominator, the
  -- Siegel sets that cover the two domains and the sizes of the data.
  have graph : (D.prod D').IsNormalisedSubalgebra (graphOn ⊤ α) (Fin.append y x) :=
    hα.isNormalisedSubalgebra_graphOn hy
  have preimage (a) : a ∈ (D.mumfordTateAlgebra y).normalizer ↔
      ∃ b ∈ (D'.mumfordTateAlgebra x).normalizer, Fin.append a b ∈ graphOn ⊤ α := by
    simp [← hα.comap_normalizer_mumfordTateAlgebra hy (kernel y hy), append_mem_graphOn, x]
  have den_le : (D.prod D').den (graphOn ⊤ α) ≤ τ t := by small [den.trans (hT.size_le r)]
  have reduces : D.SiegelSetCovers P.Γ (τ t) :=
    (hP.siegelSetCovers hρ.id_of_ack).mono (by small [hT.size_le (r + 100)])
  have reduces' : D'.SiegelSetCovers T.Γ (τ t) := hT.siegelSetCovers.mono (by small)
  have size : D.toLieLattice.SizeLE (τ.dim t) :=
    hP.sizeLE.toSizeLE.mono (by small [hT.size_le_dim r])
  have back : D.complexity y ≤ τ (t + 47) := graph.complexity_le_of_preimage den_le reduces
    reduces' size (by small [hT.sizeLE_dim.dim_le]) preimage image
  -- The indices `r` and `t` are bounded by terms of `σ`, and applying `ρ` costs one step of `σ`.
  have r_le : r ≤ σ (s + 100) := hr.ge.trans (by small)
  have ρ_le : ρ r ≤ σ.dim (s + 101) := slower _ _ r_le
  have t_le : t + 47 + 2 ≤ σ (s + 499) := by
    rw [← ht]
    small [ρ_le]
  calc D.complexity y ≤ τ (t + 47) := back
    _ ≤ (finrank ℚ k + 2) ^ ρ (t + 47 + 2) := ρ.polySameDim_le_pow_size le_add_self _
    _ ≤ (finrank ℚ k + 2) ^ σ (s + 500) :=
      Nat.pow_le_pow_right (by omega) ((slower _ _ t_le).trans (σ.dim_le_size _))

end HermitianDatum

