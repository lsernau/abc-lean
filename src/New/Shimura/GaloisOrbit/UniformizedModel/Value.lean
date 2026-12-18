import Lib.Polynomial.Homogeneous.Basic
import New.Shimura.GaloisOrbit.UniformizedModel.Basic
import Lib.Valuation.ZariskiRiemann.Chart
import Lib.Valuation.AbsoluteValue.ValuativeCriteria
import Lib.Field.Automorphism.Complex

/-!
# First properties of uniformised models and their covers

The step "Dichotomy" works with level structures that are given by coordinate functions only; this
file shows that they behave like finite étale covers. Let `M` be a uniformised model
(`UniformizedModel`): a free quotient of a connected space by `Γ`, embedded in projective space off
a boundary, like a modular curve `Y(m)`. A cover `Λ` (`Cover`), like `Y(2 m) → Y(m)`, is given in
the chart `i₀` by finitely many functions `Λ.value i₀ x a` of `x`. The points above `x` have the
coordinates `Λ.value i₀ x (π a)`, where `π` runs through a set of self-maps of the index set, the
*twists*. They are distinct modulo each place prime to `Λ.N` at which `x` reduces off the boundary.

There are two main facts. The twist of a continuous lift to the cover is constant on a connected
space; so lifts are unique (`Cover.eq_value_of_dense`), and each `γ ∈ Γ` acts on the functions by
one twist, like a deck transformation (`Cover.exists_twist_value_smul`). The cover is unramified at
those places: an automorphism of `ℂ` that takes `x` to `x'` below, and the values at `x` to those at
`x'` modulo such a place, takes them exactly to these (`Cover.isConjugate_of_valuation_sub_lt_one`).
The file also defines the Galois group of a point on a cover, and the hypothesis that level `2 ^ j`
comes from covers of small size (`HasLevelCovers`).
-/

open Filter Set Size Topology

namespace UniformizedModel

variable {Pt : Type} [TopologicalSpace Pt] {M : UniformizedModel Pt} {x x' : Pt} {i₀ : M.κ}
  {σ : ℂ ≃+* ℂ} {γ : M.Γ} {b : ℕ}

/-! ### Affine coordinates -/

namespace IsConjugate

variable (h : M.IsConjugate σ x x')
include h

/-- Conjugate points lie in the same charts. -/
theorem θ_ne_zero (ne : M.θ x i₀ ≠ 0) : M.θ x' i₀ ≠ 0 :=
  h.proportional.apply_ne_zero (σ.map_ne_zero_iff.2 ne)

/-- The automorphism takes affine coordinates to affine coordinates. -/
theorem comp_ratio (i₀ : M.κ) : σ ∘ M.ratio i₀ x = M.ratio i₀ x' :=
  funext fun i ↦ (map_div₀ σ ..).trans (h.proportional.div_eq i i₀).symm

/-- A translate of a conjugate is a conjugate. -/
theorem smul (γ : M.Γ) : M.IsConjugate σ x (γ • x') :=
  ⟨h.map_ζ, h.proportional.trans ((M.isUniformization.proportional_iff ..).2 ⟨γ, rfl⟩)⟩

theorem symm : M.IsConjugate σ.symm x' x :=
  ⟨σ.symm_apply_eq.2 h.map_ζ.symm,
    by simpa [Function.comp_def] using (h.proportional.map σ.symm).symm⟩

theorem trans {σ' x''} (h' : M.IsConjugate σ' x' x'') : M.IsConjugate (σ.trans σ') x x'' :=
  ⟨(congrArg σ' h.map_ζ).trans h'.map_ζ, (h.proportional.map σ').trans h'.proportional⟩

end IsConjugate

theorem isConjugate_refl (x : Pt) : M.IsConjugate (.refl ℂ) x x := ⟨rfl, .rfl⟩

/-- The charts are stable under `Γ`. -/
theorem θ_smul_ne_zero (ne : M.θ x i₀ ≠ 0) (γ : M.Γ) : M.θ (γ • x) i₀ ≠ 0 :=
  ((isConjugate_refl x).smul γ).θ_ne_zero ne

theorem ratio_smul (i₀ : M.κ) (γ : M.Γ) (x : Pt) : M.ratio i₀ (γ • x) = M.ratio i₀ x :=
  (((isConjugate_refl x).smul γ).comp_ratio i₀).symm

/-- A point of a chart is conjugate to a second point under `σ` if `σ` fixes `ζ` and takes the
affine coordinates of the first to those of the second. -/
theorem isConjugate_of_map_ratio (ne : M.θ x i₀ ≠ 0) (fixes : σ M.ζ = M.ζ)
    (eq : ∀ i, σ (M.ratio i₀ x i) = M.ratio i₀ x' i) : M.IsConjugate σ x x' :=
  have ratios (i) : σ (M.θ x i) / σ (M.θ x i₀) = M.θ x' i / M.θ x' i₀ :=
    (map_div₀ σ ..).symm.trans (eq i)
  ⟨fixes, .symm (.of_div_eq (σ.map_ne_zero_iff.2 ne) ratios)⟩

/-! ### Values of a cover -/

namespace Cover

variable (Λ : M.Cover)

/-- Two twists that give the same values at one point of a chart are equal. -/
theorem eq_of_value_eq {π π'} (ne : M.θ x i₀ ≠ 0) (mem : π ∈ Λ.twists) (mem' : π' ∈ Λ.twists)
    (eq : ∀ a, Λ.value i₀ x (π a) = Λ.value i₀ x (π' a)) : π = π' :=
  -- They are congruent at the trivial valuation, where every point is off the boundary.
  Λ.separated ne (O := ⊤) (M.isOffZeroLocus x)
    (ValuationSubring.valuation_top_eq_one_iff.2 (NeZero.ne _)) mem mem' (by simp [eq])

section Lifts

variable {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y] {p : Y → Pt}

/-- **The twist of a continuous lift is constant.** Let `p` be a continuous map from a connected
space, and choose above each `p z` a point of the cover, the one with the twist `π z`. Let its
coordinates be continuous at each `y`, in some chart that contains `p y`. Then `π` is constant. -/
theorem twist_eq_of_continuousAt {π : Y → Λ.twists} (hp : Continuous p)
    (lift : ∀ y, ∃ i₀, M.θ (p y) i₀ ≠ 0 ∧ ContinuousAt (fun z ↦ Λ.value i₀ (p z) ∘ (π z).1) y)
    (y y' : Y) : π y = π y' := by
  -- It is enough that `π` is constant near each point `y`.
  refine ((IsLocallyConstant.iff_eventually_eq π).2 fun y ↦ ?_).apply_eq_of_preconnectedSpace y y'
  obtain ⟨i₀, ne, continuous⟩ := lift y
  -- By continuity a twist `ρ` that gives the lift at points arbitrarily near `y` gives it at `y`.
  have near (ρ : Λ.twists) : ∀ᶠ z in 𝓝 y, π z = ρ → ρ = π y :=
    eventually_imp_distrib_right.2 fun often ↦ by
      have twisted : ContinuousAt (fun z ↦ Λ.value i₀ (p z) ∘ ρ.1) y :=
        continuousAt_pi.2 fun _ ↦ (Λ.continuousAt_value ne _).comp hp.continuousAt
      have same := tendsto_nhds_unique_of_frequently_eq twisted continuous
        (often.mono fun _ eq ↦ by rw [eq])
      exact Subtype.ext (Λ.eq_of_value_eq ne ρ.2 (π y).2 (congrFun same))
  exact (eventually_all.2 near).mono fun z serves ↦ serves _ rfl

/-- **Uniqueness of lifts.** Let `p` be a continuous map from a connected space to a chart. Let `f`
be continuous, and list on a dense set the coordinates of points of the cover above `p`. If `f`
gives the untwisted values at one point, it does so everywhere. -/
theorem eq_value_of_dense {f : Y → Λ.Index → ℂ} (hp : Continuous p) (hf : Continuous f)
    (ne : ∀ z, M.θ (p z) i₀ ≠ 0)
    (dense : Dense (⋃ π : Λ.twists, {z | f z = Λ.value i₀ (p z) ∘ π.1}))
    {y} (start : f y = Λ.value i₀ (p y)) (z : Y) : f z = Λ.value i₀ (p z) := by
  -- The dense set is closed, so there is a twist at each point. It is constant, and trivial at `y`.
  have closed (π : Λ.twists) : IsClosed {z | f z = Λ.value i₀ (p z) ∘ π.1} :=
    isClosed_eq hf <| continuous_pi fun a ↦
      continuous_iff_continuousAt.2 fun z ↦ (Λ.continuousAt_value (ne z) _).comp hp.continuousAt
  choose π (twist : ∀ z, f z = Λ.value i₀ (p z) ∘ (π z).1) using
    fun z ↦ mem_iUnion.1 ((isClosed_iUnion_of_finite closed).closure_subset (dense z))
  have constant : π z = π y :=
    Λ.twist_eq_of_continuousAt hp (fun z ↦ ⟨i₀, ne z, funext twist ▸ hf.continuousAt⟩) z y
  have trivial : (π y).1 = id :=
    Λ.eq_of_value_eq (ne y) (π y).2 Λ.id_mem (congrFun ((twist y).symm.trans start))
  rw [twist z, constant, trivial, Function.comp_id]

end Lifts

/-- An element of `Γ` acts on the coordinates of the cover by one twist, a self-map of their index
set that is the same at all points and in all charts. -/
theorem exists_twist_value_smul (γ : M.Γ) :
    ∃ π : Λ.twists, ∀ i₀ x a, Λ.value i₀ (γ • x) a = Λ.value i₀ x (π.1 a) := by
  -- At each point `x` it acts as a twist `π x`. By continuity `π` is constant.
  have acts (x) : ∃ π : Λ.twists, ∀ i₀, Λ.value i₀ (γ • x) = Λ.value i₀ x ∘ π.1 := by
    simpa [funext_iff] using Λ.exists_map_value ((isConjugate_refl x).smul γ).symm
  choose π twist using acts
  have := M.connected
  have constant : ∀ x x', π x = π x' := Λ.twist_eq_of_continuousAt continuous_id' fun x ↦ by
    obtain ⟨i₀, ne⟩ := Function.ne_iff.1 (M.ne_zero x)
    have moved : ContinuousAt (fun y ↦ Λ.value i₀ (γ • y)) x := continuousAt_pi.2 fun a ↦
      (Λ.continuousAt_value (θ_smul_ne_zero ne γ) a).comp (continuous_const_smul γ).continuousAt
    exact ⟨i₀, ne, by simpa only [twist] using moved⟩
  exact ⟨π (Classical.arbitrary Pt), fun i₀ x ↦ constant x _ ▸ congrFun (twist x i₀)⟩

/-- The twist of `γ ∈ Γ`: the self-map `π` of the index set such that the coordinate `a` at `γ x` is
the coordinate `π a` at `x`, for all points `x` (`value_smul`). -/
noncomputable def twist (γ : M.Γ) : Λ.twists := (Λ.exists_twist_value_smul γ).choose

/-- An element of `Γ` acts on the coordinates of the cover by its twist. -/
theorem value_smul (γ : M.Γ) (i₀ x a) :
    Λ.value i₀ (γ • x) a = Λ.value i₀ x ((Λ.twist γ).1 a) :=
  (Λ.exists_twist_value_smul γ).choose_spec i₀ x a

/-- An element of `Γ` lies in the group of the cover if and only if it fixes the values at one point
of a chart. -/
theorem mem_group_iff (ne : M.θ x i₀ ≠ 0) :
    γ ∈ Λ.group ↔ ∀ a, Λ.value i₀ (γ • x) a = Λ.value i₀ x a := by
  refine ⟨fun keeps ↦ keeps i₀ x, fun keeps i y a ↦ ?_⟩
  have trivial : (Λ.twist γ).1 = id :=
    Λ.eq_of_value_eq ne (Λ.twist γ).2 Λ.id_mem (by simpa [value_smul] using keeps)
  simp [value_smul, trivial]

/-- **Covers are unramified.** Let `σ` take `x` to `x'` on the model, and let `O` be a place prime
to `Λ.N` at which `x'` reduces off the boundary. If `σ` takes the values at `x` to the values at
`x'` modulo the maximal ideal of `O`, it does so exactly. -/
theorem isConjugate_of_valuation_sub_lt_one (h : M.IsConjugate σ x x') (ne : M.θ x' i₀ ≠ 0)
    {O : ValuationSubring ℂ} (off : IsOffZeroLocus M.boundary (M.θ x') O)
    (unit : O.valuation (Λ.N : ℕ) = 1)
    (close : ∀ a, O.valuation (σ (Λ.value i₀ x a) - Λ.value i₀ x' a) < 1) :
    Λ.IsConjugate σ x x' := by
  obtain ⟨π, mem, twist⟩ := Λ.exists_map_value h
  obtain rfl : π = id := Λ.separated ne off unit mem Λ.id_mem (by simpa [twist] using close)
  exact ⟨h, twist⟩

/-- For points that are conjugate on the model, conjugacy on the cover can be tested in one chart.
-/
theorem isConjugate_of_map_value (h : M.IsConjugate σ x x') (ne : M.θ x' i₀ ≠ 0)
    (eq : ∀ a, σ (Λ.value i₀ x a) = Λ.value i₀ x' a) : Λ.IsConjugate σ x x' := by
  obtain ⟨π, mem, twist⟩ := Λ.exists_map_value h
  obtain rfl : π = id := Λ.eq_of_value_eq ne mem Λ.id_mem (by simpa [twist] using eq)
  exact ⟨h, twist⟩

variable {Λ}

theorem IsConjugate.symm (h : Λ.IsConjugate σ x x') : Λ.IsConjugate σ.symm x' x :=
  ⟨h.toIsConjugate.symm, fun i₀ a ↦ σ.symm_apply_eq.2 (h.map_value i₀ a).symm⟩

theorem IsConjugate.trans {σ' x''} (h : Λ.IsConjugate σ x x') (h' : Λ.IsConjugate σ' x' x'') :
    Λ.IsConjugate (σ.trans σ') x x'' :=
  ⟨h.toIsConjugate.trans h'.toIsConjugate, by simp [h.map_value, h'.map_value]⟩

/-- Translates of conjugates on the cover are conjugates, as `γ` acts as one twist. -/
theorem IsConjugate.smul (h : Λ.IsConjugate σ x x') (γ : M.Γ) : Λ.IsConjugate σ (γ • x) (γ • x') :=
  ⟨((h.toIsConjugate.smul γ).symm.smul γ).symm, by simp [value_smul, h.map_value]⟩

/-- If `σ` takes `x` to `x'` on the cover, the only twist by which it moves the values is the
identity. -/
theorem IsConjugate.twist_eq_id (h : Λ.IsConjugate σ x x') {π} (mem : π ∈ Λ.twists)
    (twist : ∀ i₀ a, σ (Λ.value i₀ x a) = Λ.value i₀ x' (π a)) : π = id :=
  have ⟨_, ne⟩ := Function.ne_iff.1 (M.ne_zero x')
  Λ.eq_of_value_eq ne mem Λ.id_mem fun _ ↦ (twist ..).symm.trans (h.map_value ..)

/-- Translates under the group of the cover have the same values. -/
theorem isConjugate_refl_smul (mem : γ ∈ Λ.group) (x : Pt) : Λ.IsConjugate (.refl ℂ) x (γ • x) :=
  ⟨(isConjugate_refl x).smul γ, fun i₀ a ↦ (mem i₀ x a).symm⟩

variable (Λ x) in
/-- The Galois group of `x` on the cover, as a subgroup of `Γ`: the `γ` such that an automorphism of
`ℂ` carries the point of the cover given by `x` to the one given by `γ⁻¹ x`. With the inverse, `γ`
acts on the level structures at `x` as the automorphism does. It contains the group of the cover;
for an elliptic curve and level `2 ^ j` it is the preimage in `Γ` of the Galois action on the
`2 ^ j`-torsion. -/
def galoisGroup : Subgroup M.Γ where
  carrier := {γ | ∃ σ, Λ.IsConjugate σ x (γ⁻¹ • x)}
  one_mem' := ⟨_, isConjugate_refl_smul (by simp) x⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ ↦ ⟨_, by simpa [mul_smul] using h'.trans (h.smul _)⟩
  inv_mem' {γ} := fun ⟨_, h⟩ ↦ ⟨_, by simpa using (h.smul γ).symm⟩

variable (Λ x x') in
/-- The `γ` such that `γ⁻¹ x'` is a conjugate of `x` on the cover lie in one coset, `δ⁻¹` times the
Galois group of `x`. -/
theorem exists_mul_mem_galoisGroup :
    ∃ δ, ∀ σ γ, Λ.IsConjugate σ x (γ⁻¹ • x') → δ * γ ∈ Λ.galoisGroup x := by
  by_cases! some : ∃ σ, ∃ δ : M.Γ, Λ.IsConjugate σ x (δ⁻¹ • x')
  · obtain ⟨σ', δ, h'⟩ := some
    refine ⟨δ⁻¹, fun σ γ h ↦ ⟨_, h.trans (σ' := σ'.symm) ?_⟩⟩
    simpa [mul_smul] using h'.symm.smul (γ⁻¹ * δ)
  · exact ⟨1, fun σ γ h ↦ (some σ γ h).elim⟩

end Cover

/-! ### Bounds -/

theorem HasEquationsOfSize.mono {b'} (h : M.HasEquationsOfSize b) (le : b ≤ b') :
    M.HasEquationsOfSize b' where
  card_le := h.card_le.trans le
  ζ_mem_smallPolyRoots := Size.smallPolyRoots_mono le subset_rfl h.ζ_mem_smallPolyRoots
  isSmallConstructible := h.isSmallConstructible.mono le

/-- The size is positive, as a point has a coordinate. -/
theorem HasEquationsOfSize.pos (h : M.HasEquationsOfSize b) : 0 < b :=
  have ⟨i, _⟩ := Function.ne_iff.1 (M.ne_zero M.connected.toNonempty.some)
  (Fintype.card_pos_iff.2 ⟨i⟩).trans_le h.card_le

/-- A pair of points in one chart (`PairChart`; the two points are indexed by `Bool`) has at most
`2 (b + 1)` affine coordinates, the two copies of `ζ` included. -/
theorem HasEquationsOfSize.card_pair_le (h : M.HasEquationsOfSize b) :
    Fintype.card (Bool × Option M.κ) ≤ 2 * (b + 1) := by
  simpa using h.card_le

/-! ### Level covers -/

variable {Level : ∀ (r : ℕ) [NeZero r], (ℂ ≃+* ℂ) → Pt → Pt → Prop}

variable (M Level) in
/-- The model has *level covers* with exponent `b`: for each `j` there is a cover of size at most
`(2 · 2 ^ j) ^ b`, unramified away from a number at most `2 ^ b`, on which conjugate points
satisfy `Level (2 ^ j)`. Here `Level r σ x x'` is any relation, to be read as: `σ` takes `x` to `x'`
and preserves the level structure modulo `r` (for a Shimura variety,
`CongruenceTower.IsConjugateAtLevel`). For elliptic curves the cover is `Y(2 ^ j m) → Y(m)`, and the
relation says that `σ` takes the standard basis of the `2 ^ j`-torsion at `x` to that at `x'`.
Powers of `2` suffice, as the covers serve a `2`-adic argument (`Families.MonodromyCongruence`). -/
def HasLevelCovers (b : ℕ) : Prop := ∀ j : ℕ, ∃ Λ : M.Cover,
  Λ.size ≤ (2 * 2 ^ j) ^ b ∧ (Λ.N : ℕ) ≤ 2 ^ b ∧
    ∀ ⦃σ x x'⦄, Λ.IsConjugate σ x x' → Level (2 ^ j) σ x x'

theorem HasLevelCovers.mono {b b' : ℕ} (h : M.HasLevelCovers Level b) (le : b ≤ b') :
    M.HasLevelCovers Level b' := fun j => by
  grw [← le]
  exact h j

/-- Level covers serve each relation that the given one implies for conjugate points. -/
theorem HasLevelCovers.imp {Level'} (h : M.HasLevelCovers Level b)
    (level : ∀ r [NeZero r] σ x x', M.IsConjugate σ x x' → Level r σ x x' → Level' r σ x x') :
    M.HasLevelCovers Level' b := fun j => (h j).imp fun _ ⟨size, N_le, given⟩ =>
  ⟨size, N_le, fun _ _ _ conjugate => level _ _ _ _ conjugate.1 (given conjugate)⟩

end UniformizedModel

