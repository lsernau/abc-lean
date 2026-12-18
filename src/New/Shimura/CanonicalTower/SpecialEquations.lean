import Lib.Definable.Descent
import Lib.Hermitian.SliceConjugation.Stable
import Lib.Optimal.FormModel.Rigidity
import New.Shimura.SmallForms.Model.Existence

/-!
# Equations of special subvarieties

This file bounds the degree and height of special points, and of the equations of special
subvarieties, in a projective embedding of an arithmetic quotient. The examples are `j(τ)` for a
quadratic `τ` of small discriminant, and the modular curve `Φ_N = 0` in `Y(1)²`.
`CanonicalTower.Graph` and `ZilberPink.Main` need these bounds. Here `X = D.domain ⊆ 𝔤_ℝ` is a
hermitian symmetric domain, `θ` an embedding of `Γ \ X`, and `U ⊆ 𝔤` a rational subalgebra. If the
*subdomain* `X ∩ U_ℝ` (`D.subdomain U`) is not empty, its image is a special subvariety. A term
`σ s` of a fast growing sequence (`GrowthScale`) bounds the data of `θ` (`Model.SizeLE`), and
*small* means at most `σ (s + c)`, `c` absolute. A number has *size* `g` (`smallPolyRoots g ∅`) if
it is a root of a nonzero integer polynomial of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`.

**Main result** (`Model.SizeLE.hasEquationsOfSize_orbit`). If the orthogonal projection onto `U`
has a small denominator, small polynomials over `ℚ̄` cut out the image of `X ∩ U_ℝ` in that of `X`.

**Idea.** Call a special point *small* if its norm is and it lies on a rational torus with small
generators; its image then has small algebraic coordinates (`hasSmallRatios_of_special`). The image
of `X ∩ U_ℝ` has small degree. A form of this degree that vanishes at the images of small special
points vanishes on `X ∩ U_ℝ`, and by Cramer's rule it is a combination of small forms.

Reference: special points and subvarieties are defined over Q̄ (Shimura, Deligne); heights of
special points: Pila, Shankar, Tsimerman 2021, Theorem 1.2; degrees: Daw, Javanpeykar, Kühne 2018,
Theorem 1.3.
-/

open Matrix Set Size MvPolynomial

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {σ : GrowthScale} {s : ℕ} {U : Submodule ℚ (Fin n → ℚ)}
  {P : D.Model} {y : Fin n → ℝ}

namespace Model.SizeLE

/-! ### Small special points

`D.recenter y hy` is the datum `D` with `y` as its base point. So
`(D.recenter y hy).IsSmallWithSpecialBasePoint g` says that `g` bounds the Lie algebra, the norm of
`y` and the generators of a rational torus through `y`: the point `y` is special and small, like a
reduced quadratic point of small discriminant in `ℍ`. -/

/-- **Small special points have small images.** Let `σ s` bound all data of the model
(`Model.SizeLE`), where `σ` grows so fast that `ack 4 (σ t) ≤ σ.dim (t + 1)` (`hσ`). Let `y` have
norm at most `σ s` and lie in the real span of a commutative subalgebra that integer vectors with
entries at most `σ s` span. Then the ratios of the homogeneous coordinates `θ y` are algebraic
numbers of *size* (degree and logarithmic height) at most `σ (s + 20000)`. -/
theorem hasSmallRatios_of_special (h : P.SizeLE (σ s)) (hσ : σ.Absorbs (ack 4))
    {hy : y ∈ D.domain} (pointed : (D.recenter y hy).IsSmallWithSpecialBasePoint (σ s)) :
    HasRatiosIn (smallPolyRoots (σ (s + 20000)) ∅) (P.θ y) := by
  -- Make `y` the base point: pull the model back along the identity. It stays small.
  have identity : (D.recenter y hy).IsMorphism D ((1 : GL (Fin n) ℤ).1.map (↑)) :=
    ⟨(isRealAut_coe 1).isHom, fun x hx ↦ by simpa [domain_recenter] using hx⟩
  let P' := P.comap identity
  have θ_eq : P'.θ = P.θ := funext fun x => congrArg P.θ (one_smul ..)
  replace h : P'.SizeLE (σ s) :=
    { sizeLE := pointed.sizeLE
      index_le := (P.index_comap_le ..).trans h.index_le
      card_le := h.card_le
      mem_growthLE i := identity.comp_mem_growthLE (h.mem_growthLE i)
      isSmallConstructible := by
        simpa only [cone, θ_eq, domain_recenter] using! h.isSmallConstructible }
  -- Take a small model `φ` of large weight for the same group. Locally `θ` is a linear projection
  -- of it.
  obtain ⟨k, ⟨large : σ (s + 10) ≤ k, -⟩, models⟩ :=
    (pointed.of_le (s.le_add_right 10)).exists_model_isSmall hσ
  obtain ⟨r, φ, hφ, small : hφ.toModel.IsSmall k σ (s + 10 + 6510)⟩ :=
    models _ le_rfl P'.le_congruenceSubgroup (σ.le_size_of_level_le h.index_le le_self_add)
  let Q := hφ.toModel
  obtain ⟨c, projection : ∀ x ∈ (D.recenter y hy).domain, imageSpan c (φ x) = ℂ ∙ P'.θ x⟩ :=
    h.exists_imageSpan_eq small.toSpansCuspForms large
  -- At the level `t` both cones, the number of coordinates and the values of `φ` at `y` are small.
  let t := s + 19600
  have cone : IsSmallConstructible (σ t) Q.cone :=
    (small.sizeLE_model hσ.id_of_ack).isSmallConstructible.of_le (by omega)
  have cone' : IsSmallConstructible (σ t) P'.cone := h.isSmallConstructible.of_le le_self_add
  have card : Fintype.card P'.κ + Fintype.card Q.κ ≤ σ t := by small [h.card_le, small.card_le]
  have value (i) : φ y i ∈ smallPolyRoots (σ t) ∅ := smallPolyRoots_mono
    (show 2 ^ σ _ ≤ _ by small [hσ.id_of_ack]) subset_rfl (small.base_mem_smallPolyRoots i)
  -- By rigidity the projection keeps the ratios at `y` small, of level `t + 400 = s + 20000`.
  rw [← θ_eq]
  exact P'.hasSmallRatios_of_local_projection Q base_mem_domain hσ.id_of_ack projection cone cone'
    card value

/-! ### Special subvarieties

Standing hypotheses: `U` is a rational subalgebra (`hU`), and the Killing projection onto `U` has
denominator at most `σ s` (`den`). The second sequence `σ.dim ≤ σ` of a scale bounds ranks and
exponents, and `σ.DimAbsorbs (2 ^ ·)` says that `2 ^ σ.dim t ≤ σ.dim (t + 1)` for all `t`. -/

section Subdomain

variable (hU : U.IsSubalgebra) (den : D.den U ≤ σ s)
include hU den

/-- **Special points of bounded complexity are a set of uniqueness.** Let `S = X ∩ U_ℝ` be the
subdomain of `U`, where the Killing projection onto `U` has denominator `≤ σ s`. Let `f` be
holomorphic on `X` and `O((1 + ‖y‖) ^ σ s)`. Suppose `f(y) = 0` whenever `y ∈ S` and some `γ y`,
`γ ∈ Γ`, has norm `≤ σ (s + 151)` and lies on a rational torus with generators of this size. Then
`f = 0` on `S`. The reason is that, away from the cusps, these `y` are more closely spaced in `S`
than the zeros of a nonzero function of this growth can be (`IsSmallSlice.eqOn_zero_of_dense`), as
the quadratic points of discriminant up to a growing bound form an ever finer net in a compact part
of `ℍ`. Here `σ.dim s` bounds the rank, the structure constants and the constant of a Siegel set
whose `Γ`-translates cover `X`. -/
theorem _root_.HermitianDatum.SiegelSetCovers.eqOn_zero_subdomain_of_special {Γ}
    (reduces : D.SiegelSetCovers Γ (σ.dim s)) (size : D.toLieLattice.SizeLE (σ.dim s))
    (hσ : σ.DimAbsorbs (2 ^ ·)) {f} (hf : f ∈ D.growthLE (σ s))
    (zero : ∀ y ∈ D.subdomain U, ∀ γ ∈ Γ, ∀ hy,
      (D.recenter (γ • y) hy).IsSmallWithSpecialBasePoint (σ (s + 151)) → f y = 0) :
    EqOn f 0 (D.subdomain U) := by
  -- A point `x` of `S` normalises `U`, and `S` is the slice `X ∩ (x + U_ℝ)` through it.
  intro x ⟨hx, mem⟩
  replace hU : D.IsNormalisedSubalgebra U x := isNormalisedSubalgebra_of_mem_realSpan hx hU mem
  rw [← slice_eq_subdomain mem] at zero
  -- It is enough to find a zero of `f` near every point `z` of the slice that is thick (no integral
  -- vector is very short at `z`; in `ℍ`, the orbit of `z` stays away from the cusp).
  suffices dense : ∀ z ∈ D.thickPart U x (σ (s + 55)),
      ∃ y ∈ D.slice U x, f y = 0 ∧ D.HodgeNormsComparable (1 + (σ (s + 75) : ℝ)⁻¹) y z from
    (hU.isSmallSlice (size.discrLE hσ) mem (by small)).eqOn_zero_of_dense dense
      (growthLE_mono (by small) hf) (D.self_mem_slice hx)
  intro z ⟨hz, thick⟩
  -- Let `γ z` be reduced. Then `γ z` is small, and so is the algebra `γ U`.
  have dim_le := size.dim_le
  obtain ⟨γ, hγ, reduced⟩ := reduces.mono (show _ ≤ σ (s + 45) by small) hz.1
  have bounded : γ • z ∈ D.domainNormLE (σ (s + 75)) :=
    (thick.act_of_mem_aut γ).mem_domainNormLE_of_mem_siegelSet_one
      (siegelSet_mono (by small) reduced) (by small)
  have stable : D.IsNormalisedSubalgebra U z := hU.of_mem_slice hz
  have small : (γ • U).SpanSizeLE (σ (s + 75)) :=
    stable.spanSizeLE_smul γ (by small) reduced (by small)
  -- A small special point near `γ z` is `γ y` for a point `y` of the slice.
  have z_mem : γ • z ∈ (γ • U).realSpan :=
    smul_mem_realSpan_smul_iff.2 ((slice_eq_subdomain mem).le hz).2
  obtain ⟨y', hy', near, pointed⟩ : ∃ y' ∈ D.slice (γ • U) (γ • z),
      ∃ near : D.HodgeNormsComparable (1 + (σ (s + 75) : ℝ)⁻¹) y' (γ • z),
        (D.recenter y' near.mem).IsSmallWithSpecialBasePoint (σ (s + 131)) :=
    (stable.smul γ).exists_isSmallWithSpecialBasePoint_near
      (size.sizeIn.mono le_self_add) small z_mem
      bounded.2
  obtain ⟨y, hy, rfl⟩ : y' ∈ γ • D.slice U x := by
    rwa [slice_smul γ, slice_eq_of_mem hz] at hy'
  -- So `f y = 0`, and `y` is as near to `z` as `γ y` is to `γ z`.
  exact ⟨y, hy, zero y hy γ hγ _ (pointed.of_le (by omega)),
    (isRealAut_coe γ).hodgeNormsComparable_iff.1 near⟩

variable (h : P.SizeLE (σ s)) (hσ : σ.Absorbs (ack 4))
include h hσ

/-- Let `σ s` bound the model and the denominator of the subalgebra `U`, where one step of `σ`
outgrows Ackermann's function `ack 4`. A homogeneous polynomial of degree at most `σ (s + 210)`
vanishes on the affine cone over the image of `X ∩ U_ℝ` if and only if it vanishes at those vectors
of the cone whose coordinates are algebraic numbers of degree and logarithmic height at most
`σ (s + 21008)`. The first bound is one for the degrees of forms that cut out the closure of the
cone; the second leaves room for the images of small special points. -/
theorem mem_vanishingIdeal_iff_small_vectors (k : ℕ) (hk : k ≤ σ (s + 210))
    (F : MvPolynomial P.κ ℂ) (hF : F.IsHomogeneous k) :
    F ∈ vanishingIdeal ℂ (coneOver P.θ (D.subdomain U)) ↔ F ∈ vanishingIdeal ℂ
      {a ∈ coneOver P.θ (D.subdomain U) | ∀ i, a i ∈ smallPolyRoots (σ (s + 21008)) ∅} := by
  refine ⟨fun zero a ha ↦ zero a ha.1, fun zero ↦ ?_⟩
  -- It is enough to look at the points `y` with a small special translate. Their images are small.
  have growth : (fun y => eval (P.θ y) F) ∈ D.growthLE (σ (s + 211)) :=
    growthLE_mono (show k * _ ≤ _ by small) (hF.eval_mem_graded h.mem_growthLE)
  have reduces : D.SiegelSetCovers P.Γ (σ.dim (s + 211)) :=
    (h.siegelSetCovers hσ.id_of_ack).mono (by small)
  refine hF.mem_vanishingIdeal_coneOver_iff.2 <| reduces.eqOn_zero_subdomain_of_special hU
    (by small) (h.sizeLE.toSizeLE.mono (by small)) hσ.dimAbsorbs.two_pow_of_ack growth
    fun y hy γ hγ _ pointed => ?_
  show eval (P.θ y) F = 0
  have ratios : HasRatiosIn (smallPolyRoots (σ (s + 21008)) ∅) (P.θ (γ • y)) := fun i j =>
    mem_smallPolyRoots_of_le
      ((h.of_le (by omega)).hasSmallRatios_of_special hσ pointed i j) (by omega)
  -- Scale the image of the translate so that one coordinate is `1`. This gives a small vector.
  have same : Proportional (P.θ y) (P.θ (γ • y)) := P.proportional_act hγ hy.1
  obtain ⟨j, ne⟩ := Function.ne_iff.1 (same.ne_zero (P.ne_zero y hy.1))
  have line : Proportional (P.θ y) (P.θ (γ • y) · / P.θ (γ • y) j) := same.trans (.div ne)
  exact (line.eval_eq_zero_iff hF).2 (zero _ ⟨⟨y, hy, line⟩, (ratios · j)⟩)

/-- **Special subvarieties are cut out by equations of bounded degree and height.** Let `σ s` bound
the model `P` of `Γ \ X` and the denominator of the projection onto the rational subalgebra `U`,
where one step of the sequence `σ` outgrows Ackermann's function `ack 4`. If `X ∩ U_ℝ` is not
empty, the special subvariety given by its `Γ`-orbit is cut out by polynomials of degree at most
`σ (s + 10 ^ 5)` whose coefficients are algebraic numbers of that size. -/
theorem hasEquationsOfSize_orbit (nonempty : (D.subdomain U).Nonempty) :
    P.toQuasiProjectiveModel.HasEquationsOfSize (σ (s + 10 ^ 5))
      (Zariski.orbit P.Γ (D.subdomain U)) := by
  -- The subdomain is the slice `X ∩ (x + U_ℝ)` through any of its points `x`.
  obtain ⟨x, hx, mem⟩ := nonempty
  have stable : D.IsNormalisedSubalgebra U x := isNormalisedSubalgebra_of_mem_realSpan hx hU mem
  have slice_eq : D.slice U x = D.subdomain U := slice_eq_subdomain mem
  -- Forms of small degree cut out the Zariski closure of the cone `C` over it.
  let C := coneOver P.θ (D.subdomain U)
  have disc : D.DiscrLE σ (s + 10) := h.discrLE hσ.id_of_ack
  have h' := h.of_le (s.le_add_right 10)
  have forms : (vanishingIdeal ℂ C).IsCutOutBy {F | ∃ k ≤ σ (s + 210), F.IsHomogeneous k} := by
    simpa only [slice_eq] using (P.isImmersed_cone_slice stable).isCutOutBy_forms <|
      P.projectsToDegree_cone_slice h'.mem_growthLE (stable.isSmallSlice disc mem (by small))
        h'.index_le
  -- So do small polynomials, as such a form vanishes on `C` if it does on the small vectors of `C`.
  have cut : (vanishingIdeal ℂ C).IsCutOutBy
      (smallPolysOver (σ (s + 21008)) (smallPolyRoots (σ (s + 21008)) ∅) P.κ) :=
    forms.smallPolysOver (s := s + 21000) (fun _ ↦ And.right)
      (h.mem_vanishingIdeal_iff_small_vectors hU den hσ)
      (by small [h.card_le]) (by small)
  -- The orbit of the subdomain is Zariski closed and has the cone `C`, so these are its equations.
  have closed : P.toQuasiProjectiveModel.IsClosed (Zariski.orbit P.Γ (D.subdomain U)) :=
    slice_eq ▸ P.isClosed_orbit_slice stable
  have ideal_eq :
      P.toQuasiProjectiveModel.ideal (Zariski.orbit P.Γ (D.subdomain U)) = vanishingIdeal ℂ C :=
    congrArg (vanishingIdeal ℂ) (P.coneOver_orbit (sep_subset ..))
  exact (closed.hasEquationsOfSize hσ.id_of_ack (ideal_eq ▸ cut)).of_le (σ.mono (by omega))

end Subdomain

end Model.SizeLE

end HermitianDatum
