import Definitions.Shimura.Model
import Lib.Optimal.FormModel.Quotient
import New.Shimura.ZilberPink.Main
import New.Shimura.ZilberPink.Quotient.Equations

/-!
# Projective models as models by automorphic forms

This file translates the notions of `Definitions.Shimura.Model` for pure Shimura varieties into
those of the proof, so that `Heights` can apply `ZilberPink.Main`. The datum `D` has the domain `X`.
* A form `θ i` of weight `k` is a function of *frames*, bases of eigenspaces of `ad J`; the proof
  takes its values `φ` at one standard frame at each point (`cone_eq_coneOver`, with an example).
* `IsCutOutOverField`, `IsCutOutOfSize` are `IsCutOut`, `IsCutOutOfSize` of the embedding
  (`cutOutOverField_iff`, `cutOutOfSize_iff`), and small generators give `ComplexityAtMost`
  (`complexityAtMost_orbit`).
* `IsModel` corresponds to `GeneratesFormsLocally` with a bound for the size, in both
  directions (`exists_isModel_of_generatesFormsLocally`,
  `IsModel.exists_generatesFormsLocally`).
-/

open MvPolynomial Set

noncomputable section

namespace HermitianDatum

variable {n r : ℕ} {D : HermitianDatum n} {θ : Fin r → D.FrameMatrix → ℂ}
  {Γ Λ : Subgroup D.aut} {σ : GrowthScale} {s t R k : ℕ} {ζ ξ : ℂ} {V : Set (Fin n → ℝ)}

open IntermediateField in
/-- Finitely many complex numbers lie in a field `K` of finite degree, at most some `d`, over a
purely transcendental field `ℚ(t₁, …, t_m)`. -/
theorem _root_.IntermediateField.exists_finitelyGeneratedOfDegree (S : Finset ℂ) :
    ∃ d K, FinitelyGeneratedOfDegree d K ∧ (S : Set ℂ) ⊆ K := by
  -- Adjoin `S` to the field of a transcendence basis `t` among its elements.
  obtain ⟨T, -, independent, algebraic⟩ :=
    exists_finset_algebraicIndependent_card_eq_pointDim (K := ℚ) (Subtype.val : S → ℂ)
  let t := (fun i : T => (i : ℂ)) ∘ T.equivFin.symm
  rw [← T.equivFin.symm.surjective.range_comp] at algebraic
  let K := adjoin (adjoin ℚ (range t)) (S : Set ℂ)
  have finite : FiniteDimensional (adjoin ℚ (range t)) K :=
    finiteDimensional_adjoin fun z hz => (algebraic ⟨z, hz⟩).isIntegral
  exact ⟨_, K.restrictScalars ℚ,
    ⟨_, t, K, independent.comp _ (Equiv.injective _), finite, le_rfl, rfl⟩,
    subset_adjoin _ _⟩

/-- If integral vectors with entries at most `ω` span the subalgebra `U`, then `Γ (X ∩ U_ℝ)` has
complexity at most `ω`. -/
theorem complexityAtMost_orbit {U : Submodule ℚ (Fin n → ℚ)} {ω : ℕ} (hU : U.IsSubalgebra)
    (spanned : U.SpanSizeLE R) (le : R ≤ ω) :
    D.ComplexityAtMost (Γ.map D.aut.subtype) ω (Zariski.orbit Γ (D.subdomain U)) := by
  obtain ⟨A, small, rfl⟩ := spanned.exists_eq_span
  exact ⟨A, fun a ha i ↦ (small a ha i).trans le, hU, Zariski.orbit_eq_setOf Γ⟩

/-! ### Models

Here `Λ` is the group of the model, of level `3` so that it acts freely; `θ` is a family of `r`
forms of weight `k` on frames, and `φ` gives their values at the standard frames (`lifts`). Cusp
forms `φ` *generate locally* (`GeneratesFormsLocally`) if for each point `y`
each cusp form of weight `k j` is `F(φ) / G(φ)`, with `F`, `G` homogeneous, `deg F = deg G + j` and
`G(φ y) ≠ 0`. As cusp forms of large weight separate orbits and tangent vectors, so do the `φ`. So
they embed `Λ \ X`, and `model.toModel` is this embedding as a `Model` of the proof. -/

variable {φ : (Fin n → ℝ) → Fin r → ℂ}
    (lifts : ∀ i, D.frameBundle.IsHomogeneousLift k (φ · i) (θ i))
include lifts

/-- Forms as functions of frames and forms as functions of points give the same affine cone over a
subset `V` of the domain `X ⊆ 𝔤_ℝ`. A frame `B` at `J ∈ X` is a basis of `𝔭⁺`, the eigenspace of
`ad J` for `√-1`. Let the `θ i` be homogeneous of degree `-k` in `det B`, and let `φ(J)` be the
vector of their values at one chosen frame at `J`. Then the multiples of the `θ(B)` by nonzero
numbers, `B` a frame at a point of `V`, are those of the `φ(J)`, `J ∈ V`. So degrees and equations
may be computed from either. For `𝔰𝔩₂` the frames at `τ` are the `c • !![τ, -τ²; 1, -τ]`, `c ≠ 0`.
Conjugation by `γ ∈ SL₂(ℤ)` takes the one with `c = 1` to the one with `c = (γ₂₁ τ + γ₂₂)²` at
`γ τ`; so a form of weight `k` is `f(τ) c ^ (-k)` with `f` modular of classical weight `2 k`. -/
theorem cone_eq_coneOver (hV : V ⊆ D.domain) : D.cone θ V = coneOver φ V := by
  have proportional {J B} (hB : D.frameBundle.IsFrame J B) : Proportional (θ · B) (φ J) :=
    ⟨_, pow_ne_zero k (SubspaceFrameBundle.relativeDet_ne_zero hB),
      SubspaceFrameBundle.eq_smul_of_isHomogeneousLift lifts hB⟩
  ext x
  refine exists_congr fun J => and_congr_right fun mem => ⟨?_, fun hx => ?_⟩
  · rintro ⟨B, hB, hx⟩
    exact (proportional hB).symm.trans hx
  · have hB := D.frameBundle.isFrame_frame (hV mem)
    exact ⟨_, hB, (proportional hB).trans hx⟩

/-- Conditions on the line over a point of `X` define the same set for `θ` and for `φ`. -/
theorem setOf_cone_eq {ι : Type} {𝒢 : Set ι} {p : ι → (Fin r → ℂ) → Prop} :
    {J ∈ D.domain | ∀ P ∈ 𝒢, ∀ x ∈ D.cone θ {J}, p P x} =
      {J ∈ D.domain | ∀ P ∈ 𝒢, ∀ x ∈ coneOver φ {J}, p P x} :=
  sep_ext_iff.2 fun J hJ => by rw [cone_eq_coneOver lifts (singleton_subset_iff.2 hJ)]

variable (model : D.GeneratesFormsLocally Λ k φ)

/-- `V` is cut out in degree at most `δ` over `K` in the coordinates `θ` if and only if it is so
in the projective embedding by `φ`. -/
theorem cutOutOverField_iff {K : IntermediateField ℚ ℂ} {δ : ℕ} :
    D.IsCutOutOverField θ K δ V ↔ model.toModel.toQuasiProjectiveModel.IsCutOut K δ V := by
  simp only [IsCutOutOverField, setOf_cone_eq lifts, ← SetLike.mem_coe (p := K),
    ← degreeLEOver_iff K.zero_mem]
  rfl

/-- `V` is cut out by integer polynomials of degree and coefficients at most `b` in the coordinates
`θ` and one algebraic number if and only if it is so in the projective embedding by `φ`. -/
theorem cutOutOfSize_iff {b : ℕ} :
    D.IsCutOutOfSize θ b V ↔ model.toModel.toQuasiProjectiveModel.IsCutOutOfSize b V := by
  simp only [IsCutOutOfSize, setOf_cone_eq lifts]

/-- **Forms that generate locally give a model.** Let `θ` be at most `σ s` forms of weight
`k ≤ σ s` that generate locally (the hypothesis `model`), and let their cone have equations and
inequations of size `σ s` (degree and logarithmic height). Then `θ` is a projective model for some
algebraic `ξ` with all numbers of size `σ s` in `ℚ(ξ)`: it separates `Λ`-orbits, and the cone has
equations and inequations over `ℤ[ξ]` with degrees and coefficients at most any `R ≥ σ (s + 138)`.
The hypothesis `hσ` says that `σ r ≤ σ.dim (r + 1)` for all `r`, so that
`2 ^ σ r ≤ σ (r + 2)`. -/
theorem exists_isModel_of_generatesFormsLocally (hσ : σ.Absorbs id) (hk : k ≤ σ s)
    (size : model.toModel.toQuasiProjectiveModel.SizeLE (σ s)) (hR : σ (s + 138) ≤ R) :
    ∃ ξ, Size.smallPolyRoots (σ s) ∅ ⊆ (IntermediateField.adjoin ℚ {ξ} : Set ℂ) ∧
      D.IsModel (Λ.map D.aut.subtype) θ R ξ := by
  obtain ⟨ξ, algebraic, generates, equations⟩ := exists_isLocallyClosedOfSize hσ hR size
  have le_R : σ s ≤ R := (σ.mono le_self_add).trans hR
  have forms (i) : D.IsForm (Λ.map D.aut.subtype) k (θ i) :=
    (isForm_iff_mem_boundedForms (lifts i)).2 (model.mem_boundedForms i)
  have cone_eq : D.cone θ D.domain = coneOver φ D.domain :=
    cone_eq_coneOver lifts subset_rfl
  refine ⟨ξ, generates, ?_⟩
  refine {
    card := by simpa using size.card_le.trans le_R
    form := ⟨k, model.pos, hk.trans le_R, forms, ?quotient⟩
    ne := cone_eq ▸ model.toModel.toQuasiProjectiveModel.zero_notMem_cone
    sep := ?sep
    alg := algebraic
    eqn := cone_eq ▸ equations }
  case quotient =>
    -- A form `f` on frames is the lift of a cusp form `g`, which is a quotient near `p`.
    rw [cone_eq]
    rintro j f hf x ⟨p, hp, above⟩
    obtain ⟨g, hg, lifts_g⟩ := exists_mem_boundedForms_of_isForm hf
    obtain ⟨e, F, G, hF, hG, G_ne, eq⟩ := model.exists_mul_eval_eq j g hg p hp
    have at_x : eval x G ≠ 0 := (above.eval_eq_zero_iff hG).not.1 G_ne
    exact ⟨e, F, G, hF, hG, at_x, (lifts_g.forall_mul_eval_eq_iff lifts hF hG).2 eq⟩
  case sep =>
    -- Points with the same cone have proportional coordinates, so lie in one orbit.
    intro J mem J' mem' same
    rw [cone_eq_coneOver lifts (singleton_subset_iff.2 mem),
      cone_eq_coneOver lifts (singleton_subset_iff.2 mem'), coneOver_singleton_eq_iff] at same
    exact exists_mem_image.2 ((model.toModel.proportional_iff J mem J' mem').1 same)

omit lifts model in
/-- **A projective model comes from forms that generate locally**, the converse of
the last theorem. Let `Λ` have finite index and be trivial modulo `3`, so that it acts
freely, and let `θ` be a projective model of `Λ \ X` over `ℤ[ζ]` with the bound `s`. Then the `θ i`
are the lifts to frames of cusp forms `φ` of one weight `k ≤ s`, and near each point every cusp form
of weight a multiple of `k` is a quotient of polynomials in `φ`. Their cone has equations and
inequations of degree and logarithmic height at most the term `σ (s + 23)` of the sequence of bounds
`σ`, which is to have `σ t ≤ σ.dim (t + 1)` for all `t` (`hσ`). -/
theorem IsModel.exists_generatesFormsLocally (hσ : σ.Absorbs id) [Λ.FiniteIndex]
    (projective : D.IsModel (Λ.map D.aut.subtype) θ s ζ)
    (level : Λ ≤ D.congruenceSubgroup 3) :
    ∃ k ≤ s, ∃ φ : (Fin n → ℝ) → Fin r → ℂ,
      (∀ i, D.frameBundle.IsHomogeneousLift k (φ · i) (θ i)) ∧
        ∃ model : D.GeneratesFormsLocally Λ k φ,
          model.toModel.toQuasiProjectiveModel.SizeLE (σ (s + 23)) := by
  obtain ⟨k, pos, hk, forms, quotient⟩ := projective.form
  choose φ mem_boundedForms lifts using fun i => exists_mem_boundedForms_of_isForm (forms i)
  have cone_eq : D.cone θ D.domain = coneOver (fun x i => φ i x) D.domain :=
    cone_eq_coneOver lifts subset_rfl
  refine ⟨k, hk, fun x i => φ i x, lifts, ?model, ?size⟩
  case model =>
    refine {
      finiteIndex := ‹_›
      le_congruenceSubgroup := level
      pos
      mem_boundedForms
      exists_mul_eval_eq j f hf x hx := ?_ }
    -- A cusp form `f` comes from a form `g` on frames, which is locally a quotient.
    obtain ⟨g, hg, lifts_f⟩ := exists_isForm_of_mem_boundedForms hf
    obtain ⟨e, F, G, hF, hG, G_ne, eq⟩ := quotient j g hg (φ · x) (cone_eq.ge ⟨x, hx, .rfl⟩)
    exact ⟨e, F, G, hF, hG, G_ne, (lifts_f.forall_mul_eval_eq_iff lifts hF hG).1 eq⟩
  case size =>
    -- The equations and inequations describe the cone.
    have equations : IsLocallyClosedOfSize s ζ (coneOver (fun x i => φ i x) D.domain) :=
      cone_eq ▸ projective.eqn
    exact IsLocallyClosedOfSize.sizeLE hσ equations projective.alg (by simpa using projective.card)

end HermitianDatum
