import Lib.Automorphic.Degree.Dimension
import Lib.Automorphic.Wronskian.Division
import Lib.Hermitian.Model.Image
import Lib.Optimal.Projective.CoordinateRing

/-!
# Models are quasi-projective, and weakly special sets are algebraic

This file shows that an arithmetic quotient of a hermitian symmetric domain `X ⊆ ℝⁿ`, embedded in
projective space, is algebraic, and bounds the degrees of relations between its coordinates. A model
(`Model`) is such an embedding of `Γ \ X` by holomorphic functions `θ` of polynomial growth, proper
over a Zariski open neighbourhood of the image. The cone over the image contains each point of its
Zariski closure at which `θ` is semiproper (`Model.mem_coneOver_of_mem_zeroLocus`), so it is locally
closed.

A slice is a weakly special subdomain `X ∩ (y + U ⊗ ℝ)`, for a rational subalgebra `U` normalised by
`y`. On a slice of dimension `e` any `e + 2` linear forms in `θ` satisfy a nonzero homogeneous
equation whose degree is bounded effectively in terms of the index of `Γ`, the growth of `θ` and the
arithmetic data of the slice (`projectsToDegree_cone_slice`). That such equations cut out the
closure of the image is classical and is not proved here.

Counting the polynomials in `θ` by their jets shows that the closure has the dimension of the slice.
The part of a slice away from the cusps is compact modulo the stabiliser, so `θ` is semiproper
on the slice wherever it is semiproper on `X`
(`Model.isSemiproperAt_slice`). An immersed image of full dimension that is closed off a
hypersurface is dense in its Zariski closure. The resulting Zariski topology on `X`
(`Model.toQuasiProjectiveModel`) makes the image of each slice, identified with its orbit under `Γ`,
an irreducible subvariety of the dimension of the slice (`Model.isSubvariety_and_dim_orbit_slice`).
This is used for the monodromy of subvarieties and for optimal subvarieties.

Reference: Baily, Borel, Compactification of arithmetic quotients of bounded symmetric domains,
1966, §10; Milne, Shimura varieties and moduli, 2011, Thm 4.2; for the degrees cf. Daw, Javanpeykar,
Kühne, 2018; for slices Moonen, Linearity properties of Shimura varieties I, 1998, and Gao, Towards
the André-Oort conjecture for mixed Shimura varieties, 2017, Prop. 5.7 (arXiv numbering).
-/

open Matrix MvPolynomial Set

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {U : Submodule ℚ (Fin n → ℚ)} {y : Fin n → ℝ}

namespace Model

variable (P : D.Model) {τ : GrowthScale} {s : ℕ}

/-- On a weakly special subdomain `X ∩ (y + U ⊗ ℝ)` of dimension `e`, any `e + 2` or more linear
forms in the projective coordinates `θ` satisfy a nonzero homogeneous equation of degree
`τ (s + 200)`. Here `τ s`, a term of a fast growing sequence (`GrowthScale`), bounds the index of
`Γ`, the exponent of polynomial growth of `θ`, and the discriminant, denominator and norms listed in
`IsSmallSlice`. -/
theorem projectsToDegree_cone_slice (growth : ∀ i, (P.θ · i) ∈ D.growthLE (τ s))
    (slice : D.IsSmallSlice U y τ s) (index : P.Γ.index ≤ τ s) :
    (vanishingIdeal ℂ (coneOver P.θ (D.slice U y))).ProjectsToDegree (D.sliceDim U + 1)
      (τ (s + 200)) := by
  -- The forms of degree `k` in `θ` span only `O(k ^ e)` dimensions on the slice, since `Γ` changes
  -- `θ` by scalars and so they are determined by their jets at the points of a net `T` modulo `Γ`.
  -- In `e + 2` variables there are about `k ^ (e + 1) / (e + 1)!` monomials of degree `k`.
  obtain ⟨T, card_le : T.card ≤ τ (s + 60) * P.Γ.index, net⟩ :=
    slice.exists_isNet P.Γ
  obtain ⟨chart⟩ := slice.isNormalisedSubalgebra.nonempty_sliceChart
  set e := D.sliceDim U
  -- Jets of order `order * (k + 1)` suffice, by the exponents `τ (s + 70)` of the net and `τ s` of
  -- `θ`. So the dimension is at most `T.card * order ^ e * (k + 1) ^ e`. The monomials outnumber it
  -- once `k ≥ (e + 1)! * T.card * order ^ e`, and `k = τ (s + 200)` is a generous choice.
  let order := τ (s + 70) * (τ s + 1)
  have e_le : e ≤ τ.dim s :=
    (PeriodDomain.sliceDim_le_card.trans_eq (Fintype.card_fin n)).trans slice.discrLE.dim_le
  have large : (e + 1).factorial * (T.card * order ^ e) ≤ τ (s + 200) := by
    grw [card_le]
    small
  have rank_le (k : ℕ) : Module.rank ℂ _ ≤ (T.card * order ^ e * (k + 1) ^ e : ℕ) :=
    net.rank_map_homogeneousSubmodule_le chart
      (growth := fun i => growthLE_le_bounded (sep_subset ..) (growth i))
      (ne := fun x hx => P.ne_zero x hx.1)
      (same := fun γ hγ x hx => P.proportional_act hγ.1 hx.1) k
  exact projectsToDegree_coneOver _ large (rank_le _) fun _ _ zero x hx => congrFun zero ⟨x, hx⟩

/-- Any `e + 2` linear forms in the coordinates of a model are algebraically dependent on the cone
over the image of a slice (a weakly special subdomain) of dimension `e`. -/
theorem exists_projectsToDegree_cone_slice (hU : D.IsNormalisedSubalgebra U y) :
    ∃ k, (vanishingIdeal ℂ (coneOver P.θ (D.slice U y))).ProjectsToDegree
      (D.sliceDim U + 1) k := by
  -- At some step of a scale `τ` the slice, the index and the growth of the coordinates are small.
  let τ := GrowthScale.slowest
  obtain ⟨a, growth⟩ := P.exists_mem_growthLE
  obtain ⟨s, small, index, a_le⟩ := ((hU.eventually_isSmallSlice τ).and
    ((τ.eventually_le P.Γ.index).and (τ.eventually_le a))).exists
  exact ⟨_, P.projectsToDegree_cone_slice (fun i => growthLE_mono (mod_cast a_le) (growth i)) small
    (mod_cast index)⟩

/-- Let `y` normalise the rational subalgebra `U`, with the slice `X ∩ (y + U ⊗ ℝ)`. Suppose that
the points of the image of `X` near `w` come from a compact set (`IsSemiproperAt`). Then the points
of the image of the slice near `w` come from a compact part of the slice. -/
theorem isSemiproperAt_slice (hU : D.IsNormalisedSubalgebra U y) {w}
    (proper : IsSemiproperAt P.θ D.domain w) : IsSemiproperAt P.θ (D.slice U y) w := by
  -- Let the compact set `K` serve for the domain. At some step `s` of a scale the Lie algebra, the
  -- slice and the points of `K` are small.
  obtain ⟨K, subset, compact, near⟩ := proper.exists_isCompact
  obtain ⟨r, norm_le⟩ := compact.isBounded.exists_norm_le
  let σ := GrowthScale.slowest
  obtain ⟨s, size, small, r_le⟩ := ((D.eventually_sizeLE σ).and
    ((hU.eventually_isSmallSlice σ).and (σ.eventually_le r))).exists
  -- A thick point of the slice has a translate whose Hodge norm agrees with that at a point of a
  -- finite net `T` up to the factor `σ (s + 20)`. So these translates lie in a compact part.
  obtain ⟨T, -, -, net⟩ := (small.mono (s.le_add_right 10)).exists_net P.Γ
  obtain ⟨R, T_le⟩ := T.finite_toSet.isBounded.exists_norm_le
  refine ⟨proper.point_ne_zero, D.slice U y ∩ D.domainNormLE (σ (s + 9) * (1 + R) * σ (s + 20)),
    inter_subset_left, (D.isCompact_domainNormLE _).inter_left isClosed_slice,
    near.mono fun v in_K q hq line => ?_⟩
  -- Let `v` be near `w` and a multiple of `θ q`, with `q` in the slice. Then `q` has a translate
  -- in `K`, so is thick: no integral vector is short at it.
  obtain ⟨x, hx, same⟩ : P.θ q ∈ coneOver P.θ K := in_K q hq.1 line
  obtain ⟨γ, -, rfl⟩ := (P.proportional_iff q hq.1 x (subset hx)).1 same.symm
  have thick : D.IsThick (σ (s + 10)) q :=
    isThick_of_norm_act_le size.sizeIn hq.1 γ ((norm_le _ hx).trans r_le)
  obtain ⟨δ, ⟨hδ, keeps⟩, t, ht, close : D.HodgeNormsComparable (σ (s + 20)) (δ • q) t⟩ :=
    net q ⟨hq, thick⟩
  refine ⟨δ • q, ⟨keeps.le (smul_mem_smul_set hq), close.mem, ?_⟩,
    (P.proportional_act hδ hq.1).symm⟩
  grw [close.symm.norm_right_le_mul_one_add_norm_left size.sizeIn, T_le t ht]

/-- A point of the Zariski closure of the cone over a slice lies in this cone if the coordinates are
semiproper at it on the domain. -/
theorem mem_coneOver_slice_of_mem_zeroLocus (hU : D.IsNormalisedSubalgebra U y) {x : P.κ → ℂ}
    (mem : x ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver P.θ (D.slice U y))))
    (at_x : IsSemiproperAt P.θ D.domain x) : x ∈ coneOver P.θ (D.slice U y) := by
  -- The coordinates are semiproper off a hypersurface `F = 0` that misses `θ y`, a point of the
  -- cone.
  obtain ⟨F, ne : eval (P.θ y) F ≠ 0, proper⟩ :=
    P.exists_isSemiproperAt_off_hypersurface _ ⟨y, hU.mem, .rfl⟩
  have off (v) (hv : eval v F ≠ 0) : IsSemiproperAt P.θ (D.slice U y) v :=
    P.isSemiproperAt_slice hU (proper v hv)
  have notMem : F ∉ vanishingIdeal ℂ (coneOver P.θ (D.slice U y)) :=
    fun zero => ne (zero _ ⟨y, self_mem_slice hU.mem, .rfl⟩)
  obtain ⟨_, related⟩ := P.exists_projectsToDegree_cone_slice hU
  exact (P.isImmersed_cone_slice hU).mem_coneOver_of_isSemiproperAt related
    (P.continuousOn_θ.mono (sep_subset ..)) (fun p hp => P.ne_zero p hp.1) off notMem
    (P.isSemiproperAt_slice hU at_x) mem

/-- A point of the Zariski closure of the cone over the image of a model lies in this cone if the
coordinates are semiproper at it, as the domain is a slice. -/
theorem mem_coneOver_of_mem_zeroLocus {x : P.κ → ℂ} :
    x ∈ zeroLocus ℂ (vanishingIdeal ℂ P.cone) → IsSemiproperAt P.θ D.domain x → x ∈ P.cone := by
  simpa only [slice_top] using
    P.mem_coneOver_slice_of_mem_zeroLocus (isNormalisedSubalgebra_top D.base_mem_domain) (x := x)

/-- **Models are quasi-projective.** The domain with the coordinates of a model, as a
quasi-projective model: a set that maps onto a locally closed subset of projective space. This gives
access to the Zariski topology and its dimension theory. -/
@[reducible] noncomputable def toQuasiProjectiveModel : QuasiProjectiveModel (Fin n → ℝ) where
  κ := P.κ
  carrier := D.domain
  coords := P.θ
  ne_zero := P.ne_zero
  locallyClosed x hx := (P.exists_isSemiproperAt_off_hypersurface x hx).imp fun _ => .imp_right
    fun proper v closure off => P.mem_coneOver_of_mem_zeroLocus closure (proper v off)

theorem coneOver_orbit {W : Set (Fin n → ℝ)} (subset : W ⊆ D.domain) :
    coneOver P.θ (Zariski.orbit P.Γ W) = coneOver P.θ W :=
  P.toQuasiProjectiveModel.cone_orbit (fun γ _ _ => act_mem_domain γ) P.proportional_iff
    subset

/-! ### Slices are subvarieties -/

variable (hU : D.IsNormalisedSubalgebra U y)
include hU

/-- **Weakly special sets are subvarieties.** Let `P` be a model of `Γ \ X`, and let the rational
subalgebra `U` be normalised by `y`. Then the union of the `Γ`-translates of the weakly special
subdomain `D.slice U y` is Zariski closed and irreducible, and its dimension is the complex
dimension of that subdomain. -/
theorem isSubvariety_and_dim_orbit_slice :
    P.toQuasiProjectiveModel.IsSubvariety (Zariski.orbit P.Γ (D.slice U y)) ∧
      P.toQuasiProjectiveModel.dim (Zariski.orbit P.Γ (D.slice U y)) = D.sliceDim U := by
  -- The fibres of the model are the orbits. The cone of the slice is closed and immersed, and its
  -- linear forms are related.
  obtain ⟨_, related⟩ := P.exists_projectsToDegree_cone_slice hU
  exact P.toQuasiProjectiveModel.isSubvariety_orbit (fun γ _ _ => act_mem_domain γ)
    P.proportional_iff (sep_subset ..)
    (fun w hw mem => P.mem_coneOver_slice_of_mem_zeroLocus hU hw (P.isSemiproperAt w mem))
    (P.isImmersed_cone_slice hU) related

/-- In a model, the image of a slice is an irreducible subvariety. -/
theorem isSubvariety_orbit_slice :
    P.toQuasiProjectiveModel.IsSubvariety (Zariski.orbit P.Γ (D.slice U y)) :=
  (P.isSubvariety_and_dim_orbit_slice hU).1

/-- In a model, the image of a slice is Zariski closed. -/
theorem isClosed_orbit_slice :
    P.toQuasiProjectiveModel.IsClosed (Zariski.orbit P.Γ (D.slice U y)) :=
  (P.isSubvariety_orbit_slice hU).isClosed

/-- In a model, the image of a slice has the complex dimension of the slice as its dimension. -/
theorem dim_orbit_slice :
    P.toQuasiProjectiveModel.dim (Zariski.orbit P.Γ (D.slice U y)) = D.sliceDim U :=
  (P.isSubvariety_and_dim_orbit_slice hU).2

end Model

end HermitianDatum
