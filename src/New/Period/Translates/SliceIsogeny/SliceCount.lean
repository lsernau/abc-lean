import Lib.AxSchanuel.Theorem
import Lib.Hermitian.PeriodMap.PeriodDomain
import Lib.Hermitian.Thick.SiegelSet
import New.Shimura.ZilberPink.Counting.SemiRational
import New.Shimura.ZilberPink.Counting.TameOnSiegelSet

/-!
# Many Hecke translates in a subvariety lie on one slice

This is the first file of the folder `SliceIsogeny`, which proves the two translates lemma
(`exists_isSliceIsogeny` in `Main`): among the lattices of many Hecke translates of a point, two
differ by a rational automorphism whose displacements generate a Lie algebra that nearly commutes
with given matrices modulo primes. Read it in this order.
`SliceCount`, `SliceIsogeny.Hypersurfaces` and `LeastSlice` prove a zero estimate: a modular form
with zeros of high order at many translates vanishes on a subdomain through them. `Colour` gives
tuples of matrices modulo a prime rare colours, and `DeterminantOnPowers` bounds how rare they can
be. `NearlyCommutes` combines the three parts, and `Main` concludes.

The hermitian domain `𝔛` of the Lie algebra `D` is a subset of `𝔤_ℝ`. A *slice* is a weakly special
subdomain `𝔛 ∩ (p + U_ℝ)`, for a point `p` and a rational subalgebra `U` with `[p, U_ℝ] ⊆ U_ℝ`; an
example is the diagonal of `ℍ × ℍ`, with `U` the diagonal `𝔰𝔩₂`. Let the preimage `B ⊆ 𝔛` of a
Zariski closed set contain Hecke translates `α i y` of denominator `d`, all in one Siegel set. Then
one slice inside `B` contains a proportion `1 / K` of them, with `K` polynomial in `log d`, the
degree of `B` and the constants of the Siegel set, the Lie algebra and the model
(`Model.exists_isShare_mem_slice`). The numerators of the `α i` are integral points. A Pila–Wilkie
count puts many of them on one block, and by the Ax–Lindemann theorem the blocks come from slices.

Reference: Orr, Families of abelian varieties with many isogenous fibres, 2015, §3.
-/

open Complex Filter Khovanskii Matrix Module MvPolynomial Set Topology

namespace HermitianDatum

variable {n s : ℕ} {D : HermitianDatum n} {σ : GrowthScale} {B : Set (Fin n → ℝ)}
  {Λ ι : Type} [Fintype Λ] {I : Finset ι}

/-! Bounds are terms of a growth scale `σ` (`GrowthScale`): `σ s` bounds the data and `σ.dim s` the
exponents, with `σ s ^ σ.dim s ≤ σ (s + 1)`. So read `σ (s + c)` as a polynomial in `σ s` whose
degree depends only on the `σ.dim`. The offsets `c` are not sharp. -/

/-- The Hecke translates `α y` of one point `y` that lie in one Siegel set are the values of one
linear map `ψ` at integral vectors of bounded size, so they can be counted as integral points. Here
the `α` are rational automorphisms of the Lie algebra with the common denominator `d` (`IsHecke`),
and the vectors are their numerators in bases that reduce `y` and `α y`.
The set `siegelSet Q C` consists of the points whose Hodge
form is reduced, up to the constant `C`, in the basis `Q ∈ GL_n(ℤ)`; it imitates a union of a few
translates of the region `|Re z| ≤ C`, `Im z ≥ 1 / C`. If `n ≤ σ.dim s` and `C = σ s`, then the
entries of the vectors are at most `σ (s + 10) d²`. -/
theorem exists_linearMap_apply_eq_ratAct (dim_le : n ≤ σ.dim s) {y} (hy : y ∈ D.domain) (Q d) :
    ∃ ψ : (Fin n × Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ, ∀ {α : GL (Fin n) ℚ},
      D.IsHecke d α → α • y ∈ D.siegelSet Q (σ s) →
        ∃ v : _ → ℤ, ‖v‖ ≤ (σ (s + 10) * d ^ 2 : ℕ) ∧ ψ (Int.cast ∘ v) = α • y := by
  -- Take the numerator `A` of `α` in bases `Q'`, `Q` that reduce `y` and `α y`. The map `ψ` applies
  -- the matrix with the given entries, and then `Q`, to `z`, which is `y / d` in the basis `Q'`.
  obtain ⟨Q', hQ'⟩ := exists_mem_siegelSet dim_le hy
  let z := (d : ℝ)⁻¹ • Q'⁻¹ • y
  refine ⟨(Q.1.map (↑)).mulVecLin ∘ₗ (mulVecBilin ℝ ℝ).flip z ∘ₗ
    (LinearEquiv.curry ℝ ℝ ..).toLinearMap, fun {α} hecke reduced ↦ ?_⟩
  obtain ⟨A, A_eq : A.map (↑) = (d : ℚ) • (Q.toRat⁻¹ * α * Q'.toRat).1, A_le⟩ :=
    hecke.exists_abs_num_le_of_mem_siegelSet (by small) hQ' (siegelSet_mono (by small) reduced) rfl
  have factors : α • y = Q • (Q.toRat⁻¹ * α * Q'.toRat) • Q'⁻¹ • y := by
    simp [← toRat_smul, ← mul_smul, ← mul_assoc]
  have value : Q • (A.map (↑) *ᵥ z) = α • y := by
    rw [factors, map_intCast_eq_smul_map A_eq, smul_mulVec, mulVec_smul,
      smul_inv_smul₀ (mod_cast hecke.pos.ne')]
    rfl
  refine ⟨fun l ↦ A l.1 l.2, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_, value⟩
  exact Int.natAbs_le_iff_abs_cast_le.1 (A_le ..)

namespace Model

variable (P : D.Model)

/-- **Ax–Lindemann for slices.** The classical theorem says that the maximal irreducible algebraic
subsets of the preimage `B` of a subvariety are weakly special, that is, slices `𝔛 ∩ (p + U_ℝ)`.
This is the form that the Pila–Wilkie count asks for at a point `w`: a family of sets, the
*blocks* through `w`, such that each algebraic curve that accumulates at `w` over the counted set
meets one block in an infinite set (`IsConfinedTo`). The counted set is the preimage of `B` under a
linear map `ψ`, with `ψ w = p` in `B`, and each point is its own parameter. The blocks are the
affine spaces `ψ v - p ∈ U_ℝ` for the slices `𝔛 ∩ (p + U_ℝ)` that lie in `B`. So if each
neighbourhood of `w` holds uncountably many points `v` of an algebraic curve with `ψ v ∈ B`, then
infinitely many points of the curve lie in one of these spaces. -/
theorem isConfinedTo_slices (hB : P.toQuasiProjectiveModel.IsClosed B)
    {ψ : (Λ → ℝ) →ₗ[ℝ] Fin n → ℝ} {w} (mem : ψ w ∈ B) :
    IsConfinedTo .id (ψ ⁻¹' B) w
      fun U : {U // D.IsNormalisedSubalgebra U (ψ w) ∧ D.slice U (ψ w) ⊆ B} ↦
        {v | ψ v - ψ w ∈ U.1.realSpan} := by
  -- The point `p` is itself a slice in `B`, that of `U = 0`; its set contains `w`.
  set p := ψ w
  have hp : p ∈ D.domain := hB.subset mem
  have point : D.IsNormalisedSubalgebra ⊥ p ∧ D.slice ⊥ p ⊆ B :=
    ⟨isNormalisedSubalgebra_bot hp, by simpa [slice_bot hp]⟩
  refine { mem := ⟨⟨⊥, point⟩, by simp [p]⟩, infinite := fun C curve many ↦ ?_ }
  -- We need a slice in `B` that holds the images of infinitely many points of the curve `C`.
  -- The grading `-i x` of the point `x = ψ v` is linear in `v`.
  have linear : IsPoly ∅ 1 (D.periodDomain.μ ∘ ψ) :=
    (isPoly_linear ψ).map hodgeCocharacter.toLinearMap
  -- By Ax–Lindemann infinitely many map to a slice whose Zariski closure contains a subvariety `W`
  -- of `B` of at least its dimension.
  obtain ⟨W, U, lies : D.periodDomain.LiesOverSlice P.toQuasiProjectiveModel B W U p ⊥,
      infinite : {v ∈ C | ψ v ∈ D.periodDomain.slice U p}.Infinite⟩ :=
    P.isModerateEmbedding.axLindemann hB curve ψ.continuous_of_finiteDimensional.continuousAt
      linear hp many
  have hU : D.IsNormalisedSubalgebra U p := isNormalisedSubalgebra_periodDomain_iff.1 lies.isStable
  -- The orbit `S` of the slice is a subvariety, so it contains `W`, and equals it by dimension.
  let S := Zariski.orbit P.Γ (D.slice U p)
  obtain ⟨hS : P.toQuasiProjectiveModel.IsSubvariety S,
      dim_S : P.toQuasiProjectiveModel.dim S = D.sliceDim U⟩ :=
    P.isSubvariety_and_dim_orbit_slice hU
  have orbit : D.slice U p ⊆ S := Zariski.subset_orbit
  have in_S : W ⊆ S := lies.subset_of_slice_subset S hS.isClosed (by rwa [slice_periodDomain])
  have dim_le : P.toQuasiProjectiveModel.dim S ≤ P.toQuasiProjectiveModel.dim W := by
    -- The bound of `lies` is modulo the zero space.
    rw [dim_S, hU.sliceDim_eq]
    exact lies.finrank_le.trans_eq (by simp)
  have fills : W = S :=
    P.toQuasiProjectiveModel.isNoetherian.eq_of_dim_le lies.isSubvariety hS in_S dim_le
  have in_B : D.slice U p ⊆ B := orbit.trans (fills.ge.trans lies.subset)
  rw [slice_periodDomain] at infinite
  refine ⟨⟨U, hU, in_B⟩, infinite.mono ?_⟩
  exact fun _ ⟨on_curve, _, on_slice⟩ ↦ ⟨on_slice, on_curve⟩

/-- **Many Hecke translates in a subvariety lie on one slice.** Let `B` be the preimage in the
domain `𝔛` of a Zariski closed set of a projective model. Let it contain a nonempty finite family
`α i y` of translates of one point, all in one Siegel set, by rational automorphisms with a common
denominator `d ≤ 2 ^ σ s`. Then at least the proportion `1 / σ (s + 706)` of them (`IsShare`) lies
on one slice `𝔛 ∩ (p + U_ℝ)` that is contained in `B`.

Here `σ s` bounds the discriminant of the Lie algebra (`disc`), the index of the group (`index`),
the growth of the coordinates `P.θ` (`growth`), the degree of the equations of `B` (`cut`), `log₂ d`
(`d_le`) and the constant of the Siegel set of the basis `Q` (`mem`). The exponents `σ.dim` bound
the dimension `n`. The exponents in the count are iterated exponentials in `n`, and `hσ` lets
`σ.dim` grow that fast: one step of it absorbs `2 ^ ·`. -/
theorem exists_isShare_mem_slice (hσ : σ.DimAbsorbs (2 ^ ·)) (disc : D.DiscrLE σ s)
    (index : P.Γ.index ≤ σ s) (growth : ∀ l, (P.θ · l) ∈ D.growthLE (σ s))
    (cut : P.toQuasiProjectiveModel.IsCutOut univ (σ s) B) (nonempty : I.Nonempty) {d}
    (d_le : d ≤ 2 ^ σ s) {α : ι → GL (Fin n) ℚ} (hecke : ∀ i, D.IsHecke d (α i)) {y : Fin n → ℝ} {Q}
    (mem : ∀ i ∈ I, α i • y ∈ B ∩ D.siegelSet Q (σ s)) :
    ∃ I', IsShare (σ (s + 706)) I' I ∧ ∃ U p, D.IsNormalisedSubalgebra U p ∧
      D.slice U p ⊆ B ∧ ∀ i ∈ I', α i • y ∈ D.slice U p := by
  -- The points are the values of a linear map `ψ` at small integral vectors `v i`.
  have dim : n ≤ σ.dim s := disc.dim_le
  have hB : P.toQuasiProjectiveModel.IsClosed B := cut.isClosed
  -- The point `y` lies in the domain, as one of its translates does.
  have hy : y ∈ D.domain := by
    obtain ⟨i, hi⟩ := nonempty
    simpa using ratAct_mem_domain (hecke i).inv.mem (mem i hi).2.1
  obtain ⟨ψ, numerator⟩ := exists_linearMap_apply_eq_ratAct dim hy Q d
  choose! v bounded value using fun i hi ↦ numerator (hecke i) (mem i hi).2
  let p (i) := ψ (Int.cast ∘ v i)
  replace mem (i) (hi : i ∈ I) : p i ∈ B ∩ D.siegelSet Q (σ s) :=
    mem_of_eq_of_mem (value i hi) (mem i hi)
  -- The coordinates of the model are tame over the Siegel set. This costs 660 steps of the scale.
  have lines : IsTameOn (σ (s + 660)) (σ.dim (s + 660)) P.θ (D.siegelSet Q (σ s)) D.domain :=
    P.isTameOn_siegelSet hσ disc index growth
  -- Imposing the equations of `B` costs 4 more, and passing to the preimage under `ψ` costs 2.
  have tame : IsTameLimit (σ (s + 664)) (σ.dim (s + 660) + 3) (B ∩ D.siegelSet Q (σ s)) B :=
    (cut.mono subset_rfl (by small)).isTameLimit lines
  have preimage : IsTameLimit (σ (s + 666)) (σ.dim (s + 660) + 3 + n * n + 1)
      (ψ ⁻¹' (B ∩ D.siegelSet Q (σ s))) (ψ ⁻¹' B) := by
    -- Project the pairs `(x, a)` with `x = ψ a` to `a`.
    have graph : IsPoly ∅ 1 fun ((x, a) : _ × _) ↦ x - ψ a :=
      isPoly_linear (LinearMap.fst .. - ψ ∘ₗ .snd ..)
    simpa [sub_eq_zero, Set.image] using! tame.image_inter (.snd ..) (graph.mono (σ.one_le _))
  -- In particular the vectors `v i` form a tame limit in `ψ ⁻¹' B`.
  replace preimage : IsTameLimit (σ (s + 666)) (σ.dim (s + 666))
      ((Int.cast ∘ v ·) '' I) (ψ ⁻¹' B) :=
    (preimage.mono le_rfl (by small)).of_subset (forall_mem_image.2 mem) subset_rfl
  -- The parameters that `ψ` maps to a slice through `p i` in `B` are an affine space `S i U`.
  let κ (i) := {U // D.IsNormalisedSubalgebra U (p i) ∧ D.slice U (p i) ⊆ B}
  let S (i) (U : κ i) := {a | ψ a - p i ∈ U.1.realSpan}
  have algebraic (i U) : ∃ F : MvPolynomial _ ℝ, S i U = {a | eval a F = 0} := by
    have affine : IsPoly ∅ 1 fun a ↦ ψ a - p i := (isPoly_linear ψ).sub (IsPolyIn.const _)
    simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using!
      (affine.map U.1.realSpan.mkQ).exists_setOf_eq_zero_eq
  -- By Ax–Lindemann a point moves on curves only along these slices.
  have confined (i) (hi : i ∈ I) : IsConfinedTo .id (ψ ⁻¹' B) (Int.cast ∘ v i) (S i) :=
    P.isConfinedTo_slices hB (mem i hi).1
  -- The level `s + 666` also bounds the size of the `v i` and all dimensions. So the Pila–Wilkie
  -- count applies, for 40 more steps: one slice through some point holds a share.
  replace bounded (i) (hi : i ∈ I) : ‖v i‖ ≤ 2 ^ σ (s + 666) :=
    (bounded i hi).trans (mod_cast by small)
  obtain ⟨I', share : IsShare (σ (s + 706)) I' I,
      common : ∀ i ∈ I', ∃ U, ∀ i' ∈ I', Int.cast ∘ v i' ∈ S i U⟩ :=
    preimage.exists_share_common_zero_of_isConfinedTo (fun _ ↦ rfl) bounded hσ
      (card := by simpa using by small) algebraic confined
  obtain ⟨i, hi⟩ := share.nonempty nonempty
  obtain ⟨U, in_S⟩ := common i hi
  refine ⟨I', share, U, p i, U.2.1, U.2.2, fun i' hi' ↦ ?_⟩
  rw [← value i' (share.subset hi')]
  exact ⟨hB.subset (mem i' (share.subset hi')).1, in_S i' hi'⟩

end Model

end HermitianDatum
