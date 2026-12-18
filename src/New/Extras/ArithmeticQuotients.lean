import New.Shimura.CanonicalTower.Existence
import New.Shimura.CanonicalTower.Szpiro

/-!
# The classical theorems on arithmetic quotients

The folders `SmallForms` and `CanonicalTower` of `New.Shimura` prove known theorems with explicit
bounds. This file, a by-product, states them without the bounds, the first two in weak forms.

Let `X` be the hermitian symmetric domain of a datum `D` (a Lie algebra `𝔤` on `ℤⁿ` with a base
point), `G(ℚ)` the automorphisms of `𝔤 ⊗ ℚ` that preserve `X`, and `Γ(L)` the principal congruence
subgroups. A *model* is a locally closed embedding of `Γ \ X` in projective space. The base point is
assumed special (a CM point). One can move it to such a point (cf.
`exists_isSmallWithSpecialBasePoint_recenter`), but this is not carried out here.

* **Models over `ℚ̄`** (Faltings): `exists_model_isDefinedOverAlgebraicNumbers`. Here for
  groups inside `Γ(3)`, without the compactification and without uniqueness. The parts on Hecke
  correspondences and special points are standard additions (Shimura, Deligne).
* **Conjugates of points of the congruence tower** (markings exist):
  `IsFaithful.exists_isPrincipal_forall_isMarking`, a
  weak form of canonical models (Shimura, Deligne, Borovoi, Milne). Here for `𝔤` without compact
  rational factor and quasi-split at all primes, over an unspecified number field, with no reflex
  field and no reciprocity law. The conjugates under all of `Aut ℂ` (Kazhdan; Borovoi, Milne) are
  not treated.
* **Deep levels are of general type** (Tai, Mumford): `exists_level_isOfGeneralType`.

Each follows from its effective form, as any data are bounded by some term of a fast growing
sequence (`GrowthScale`). No other proof uses this file.

Reference: Faltings, Arithmetic varieties and rigidity, 1984, per Peters, Rigidity of spreadings and
fields of definition, 2017, Prop. 2.1; Milne, Canonical models of (mixed) Shimura varieties and
automorphic vector bundles, 1990, II Theorems 4.2, 6.1; Ash, Mumford, Rapoport, Tai, Smooth
compactification of locally symmetric varieties, 1975, and Mumford, Hirzebruch's proportionality
theorem in the non-compact case, 1977, per Brunebarbe, arXiv 1606.03972, Remark 1.4(2).
-/

open Filter FunctionField IntermediateField Set

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut}

variable (D) in
/-- A point is *special* (a CM point) if its Mumford–Tate algebra is commutative. -/
def IsSpecialPoint (y : Fin n → ℝ) : Prop :=
  D.mumfordTateAlgebra y ≤ (D.mumfordTateAlgebra y).centralizer

/-- All late terms of a growing sequence `σ` bound the structure constants, a special base point and
generators of a rational torus through it. -/
theorem IsSpecialPoint.eventually_isSmallWithSpecialBasePoint (special : D.IsSpecialPoint D.base)
    (σ : GrowthScale) : ∀ᶠ s in atTop, D.IsSmallWithSpecialBasePoint (σ s) := by
  obtain ⟨g, size⟩ := D.toLieLattice.exists_sizeLE
  filter_upwards [σ.eventually_le g, (D.mumfordTateAlgebra D.base).eventually_spanSizeLE σ,
    σ.eventually_le ‖D.base‖] with s hg spanned norm_le
  exact ⟨⟨size.mono (mod_cast hg), norm_le⟩, _, spanned, special, mem_realSpan_mumfordTateAlgebra⟩

/-- The image of the model `θ`, its Hecke correspondences and its special points are defined over
`ℚ̄`. A locally closed subvariety is defined over `ℚ̄` if and only if `Aut(ℂ / ℚ̄)` preserves it. -/
structure Model.IsDefinedOverAlgebraicNumbers (P : D.Model) : Prop where
  /-- For `α ∈ G(ℚ)`, `Aut(ℂ / ℚ̄)` preserves the set of the pairs `(θ y, θ (α y))`. For `α = 1`
  this is the image. -/
  hecke : ∀ τ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ, ∀ α ∈ D.rationalGroup, ∀ y ∈ D.domain, ∃ x ∈ D.domain,
    Proportional (P.θ x) (τ ∘ P.θ y) ∧ Proportional (P.θ (α • x)) (τ ∘ P.θ (α • y))
  /-- Special points have algebraic coordinates. -/
  special : ∀ y ∈ D.domain, D.IsSpecialPoint y → HasRatiosIn (algebraicClosure ℚ ℂ) (P.θ y)

/-- **Models over `ℚ̄`** (Faltings). Let the base point be special. For an arithmetic group
`Γ ≤ Γ(3)` the quotient `Γ \ X` has a model over `ℚ̄`. Its Hecke correspondences and special points
are defined over `ℚ̄` too. -/
theorem exists_model_isDefinedOverAlgebraicNumbers [Γ.FiniteIndex]
    (three : Γ ≤ D.congruenceSubgroup 3) (special : D.IsSpecialPoint D.base) :
    ∃ P : D.Model, P.Γ = Γ ∧ P.IsDefinedOverAlgebraicNumbers := by
  -- Take a small model. Further up the scale every Hecke map and every special point is small.
  let σ := GrowthScale.ackermann 4 le_rfl
  have hσ : σ.Absorbs (ack 4) := GrowthScale.absorbs_ackermann le_rfl
  obtain ⟨s, hD, index⟩ := ((special.eventually_isSmallWithSpecialBasePoint σ).and
    (σ.eventually_le Γ.index)).exists
  obtain ⟨k, -, models⟩ := hD.exists_model_isSmall hσ
  obtain ⟨_, θ, hθ, small⟩ := models s le_rfl three (mod_cast index)
  let P := hθ.toModel
  have size : ∀ᶠ t in atTop, P.SizeLE (σ t) :=
    (eventually_ge_atTop _).mono fun _ ↦ (small.sizeLE_model hσ.id_of_ack).of_le
  have algebraic {g a} (ha : a ∈ Size.smallPolyRoots g (∅ : Set ℂ)) : a ∈ algebraicClosure ℚ ℂ :=
    mem_algebraicClosure_iff.2 (Size.isAlgebraic_of_mem_smallPolyRoots_of_isAlgebraic (by simp) ha)
  refine ⟨P, rfl, { hecke τ α hα y hy := ?_, special y hy special i j := ?_ }⟩
  · -- The graph of `α` has small equations, whose coefficients `τ` fixes.
    let d := (D.prod D).den (graphOn ⊤ α.1)
    obtain ⟨t, size, d_le⟩ := (size.and (σ.eventually_le d)).exists
    have den : d ≤ σ (t + 1) := le_trans (mod_cast d_le) (σ.mono t.le_succ)
    exact size.exists_proportional_comp hσ size hα.toIsMorphism den hy (φ := τ)
      fun a ha ↦ τ.commutes ⟨a, algebraic ha⟩
  · -- The ratios of the coordinates of `y` are small numbers.
    have late : ∀ᶠ t in atTop, (D.recenter y hy).IsSmallWithSpecialBasePoint (σ t) :=
      IsSpecialPoint.eventually_isSmallWithSpecialBasePoint special σ
    obtain ⟨t, size, pointed⟩ := (size.and late).exists
    exact algebraic (size.hasSmallRatios_of_special hσ pointed i j)

/-- **Conjugates of points of the congruence tower (markings exist).** Let the base point be
special, and let `𝔤` have no compact rational factor and be quasi-split at all primes. There are a
model of some `Γ(M) \ X` by forms over `ℚ̄` and an algebraic number `ζ` with the following property.
For each `τ ∈ Aut(ℂ / ℚ(ζ))` and `y ∈ X` there are `y' ∈ X` and an automorphism `κ`, which may
depend on `y`, of the ring of forms with `(κ F)(y') = τ (F(y))` up to scale. It fixes `ζ` and the
coordinates `θ`, and permutes the Hecke translates `x θ` as an adelic matrix `u ≡ 1` modulo `M`
permutes the `x` modulo `M` (`IsMarking`). The ring (`formRing`) consists of the forms of all levels
and of weights divisible by `k` with bounded Petersson norm and algebraic values at the rational
translates of the base point. -/
theorem IsFaithful.exists_isPrincipal_forall_isMarking (faithful : D.IsFaithful)
    (split : D.IsQuasiSplitAtAllPrimes) (special : D.IsSpecialPoint D.base) :
    ∃ (P : D.Model) (k M : ℕ) (hP : P.IsPrincipal k M) (ζ : algebraicClosure ℚ ℂ),
      ∀ τ : ℂ ≃+* ℂ, τ ζ = ζ → ∀ y, ∃ y', ∃ p : hP.Symmetry ζ, p.IsMarking τ y y' := by
  obtain ⟨s, hD⟩ :=
    (special.eventually_isSmallWithSpecialBasePoint (.ackermann 7 (by norm_num))).exists
  obtain ⟨T, -, small⟩ :=
    hD.exists_congruenceTower_isSmall (GrowthScale.absorbs_ackermann _) faithful split
  refine ⟨_, _, _, small.isPrincipal, T.zeta, fun τ fixes y ↦ ?_⟩
  obtain ⟨y', u, marking⟩ := T.exists_marking τ fixes y y.2
  obtain ⟨_, hy', p, hp, -⟩ := small.marking_iff.1 marking
  exact ⟨⟨y', hy'⟩, p, hp⟩

/-- **Deep levels are of general type** (Tai, Mumford). Let the base point be special. There is a
level `L` such that for every arithmetic group `Γ ≤ Γ(L)` the quotient `Γ \ X` has a model `θ` whose
function field `ℂ(θ_i / θ_j)` is of general type (log general type with empty boundary). -/
theorem exists_level_isOfGeneralType (special : D.IsSpecialPoint D.base) :
    ∃ L > 0, ∀ Γ ≤ D.congruenceSubgroup L, Γ.FiniteIndex → ∃ P : D.Model, P.Γ = Γ ∧
      IsOfLogGeneralType ℂ (fieldOfRatios ℂ (range fun i ↦ D.meromorphicOfFun (P.θ · i))) ∅ := by
  -- Take a small model with a chart `J` whose first member decays faster than the Wronskians.
  let σ := GrowthScale.ackermann 4 le_rfl
  have hσ : σ.Absorbs (ack 4) := GrowthScale.absorbs_ackermann le_rfl
  obtain ⟨s, hD⟩ := (special.eventually_isSmallWithSpecialBasePoint σ).exists
  refine ⟨3 * σ (s + 2780), mul_pos three_pos (σ.one_le _), fun Γ deep _ ↦ ?_⟩
  obtain ⟨t, le, index⟩ :=
    ((eventually_ge_atTop s).and (σ.eventually_le Γ.index)).exists
  obtain ⟨P, k, ω, J, group, small, fast⟩ :=
    hD.exists_model_isBelowWronskians hσ le deep (mod_cast index)
  -- The field `F` of the `θ_i / θ_(J 0)` is of general type, and it holds all ratios.
  let θ (i) := D.meromorphicOfFun (P.θ · i)
  let F := adjoin ℂ (range (θ · / θ (J 0)))
  have general : IsOfLogGeneralType ℂ F ∅ := ⟨_, small.hasBigPluricanonicalSystem J ℂ fast⟩
  have x_mem : ∀ f ∈ range θ, f / θ (J 0) ∈ F :=
    forall_mem_range.2 fun i ↦ subset_adjoin _ _ ⟨i, rfl⟩
  have field : fieldOfRatios ℂ (range θ) = F :=
    le_antisymm (fieldOfRatios_le_of_div_mem (small.meromorphicOfFun_ne_zero _) x_mem)
      (adjoin_le_iff.2 (range_subset_iff.2 fun i ↦ div_mem_fieldOfRatios ⟨i, rfl⟩ ⟨_, rfl⟩))
  exact ⟨P, group, field ▸ general⟩

end HermitianDatum
