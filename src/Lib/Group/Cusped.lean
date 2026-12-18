import Lib.Analysis.Integral.Semicontinuous
import Lib.Group.Malcev
import Lib.Group.Translation
import Lib.Topology.ProperCovering

/-!
# Families of Fuchsian groups with a cusp

This file defines the monodromy of a continuous family of Fuchsian groups with a cusp. The
entries of a matrix in `SL(2, ℝ)` are called `a`, `b`, `c`, `d`. A group with a cusp
(`HasWidthOneCusp`) is a subgroup without elliptic elements that contains the translation
`!![1, t; 0, 1]` exactly for the integers `t`. Its elements are translations, up to sign, or have
`|c| ≥ 1`.

Let `Γ y` be a family of such groups that vary continuously and have generators of locally bounded
size (`IsContinuousFamily`). The groups are uniformly discrete, so the pairs `(y, γ)` with `γ ∈ Γ y`
form a covering space of the base `Y`, if it is Hausdorff and locally connected
(`IsContinuousFamily.isCoveringMap`). If `Y` is also simply connected and locally path connected,
the group `Λ` of continuous sections is therefore isomorphic to each member
(`IsContinuousFamily.range_evalSection`, `evalSection_injective`). A group that acts on `Y` and
preserves the family acts on `Λ` (`monodromy`). Its image is residually finite (Malcev, Baumslag),
so the sharp Mordell bound obtains a tower of finite coverings from this.
-/

open Filter Function Matrix Set Topology
open scoped MatrixGroups

/-! ### Translations and positions -/

namespace Matrix.SpecialLinearGroup

@[fun_prop] theorem continuous_translation : Continuous (translation (R := ℝ)) :=
  continuous_induced_rng.2 (show Continuous fun t : ℝ ↦ !![1, t; 0, 1] by fun_prop)

/-- The position `a / c` of a matrix: the image of the cusp `∞`, and `0` if `c = 0`.
Positions are compared through the signs of entries `c` (`inv_mul_mul_apply`). -/
noncomputable def cuspPosition (γ : SL(2, ℝ)) : ℝ := γ 0 0 / γ 1 0

/-- The entry `c` of `δ⁻¹ (translation t)⁻¹ γ` is the product of the nonzero entries `c` of `γ` and
`δ`, times `t` minus the difference of their positions. So signs of entries `c` determine how this
difference compares with `t`. -/
theorem inv_mul_mul_apply {γ δ : SL(2, ℝ)} (hγ : γ 1 0 ≠ 0) (hδ : δ 1 0 ≠ 0) (t : ℝ) :
    (δ⁻¹ * (translation t)⁻¹ * γ) 1 0 = γ 1 0 * δ 1 0 *
    (t - (γ.cuspPosition - δ.cuspPosition)) := by
  simp [cuspPosition, adjugate_fin_two, vecMul, dotProduct, field]
  ring

/-- Conjugation by the translation by `t` does not change the entry `c` and, if `c ≠ 0`, increases
the position by `t`. -/
theorem conj_translation (t : ℝ) (γ : SL(2, ℝ)) :
    (translation t * γ * (translation t)⁻¹) 1 0 = γ 1 0 ∧
    (γ 1 0 ≠ 0 → cuspPosition (translation t * γ * (translation t)⁻¹) = γ.cuspPosition + t) := by
  simp +contextual [cuspPosition, adjugate_fin_two, Matrix.mul_apply, vecMul, dotProduct, field]

end Matrix.SpecialLinearGroup

/-- The matrices that move a point `w` into a closed ball form a compact set, as the action on the
upper half plane is proper. -/
theorem UpperHalfPlane.isCompact_setOf_smul_mem (w z : UpperHalfPlane) (R : ℝ) :
    IsCompact {γ : SL(2, ℝ) | γ • w ∈ Metric.closedBall z R} := by
  simpa using ProperSMul.isCompact_setOfPred_inter_nonempty (G := SL(2, ℝ))
    (isCompact_singleton (x := w)) (isCompact_closedBall z R)

open Matrix.SpecialLinearGroup

namespace Subgroup

/-! ### One group -/

/-- A subgroup of `SL(2, ℝ)` with a cusp of width one at `∞`: it contains `!![1, t; 0, 1]` exactly
for the integers `t`, and it has no elliptic element. If it contains `-1`, the maps `z ↦ z + t` that
it induces are those with `t` an integer; otherwise it may also contain `-!![1, 1 / 2; 0, 1]`. An
example is the group of the matrices in `SL(2, ℤ)` with `c ≡ 0` modulo `4`; `SL(2, ℤ)` itself is
none, as it has elliptic elements. -/
structure HasWidthOneCusp (Γ : Subgroup SL(2, ℝ)) : Prop where
  /-- The translations in the group are those by integers. -/
  translation_mem_iff {t : ℝ} : translation t ∈ Γ ↔ ∃ n : ℤ, t = n
  /-- No element is elliptic, that is, has a negative discriminant `trace ^ 2 - 4`. -/
  not_isElliptic {γ} : γ ∈ Γ → ¬γ.1.IsElliptic

theorem HasWidthOneCusp.translation_mem {Γ : Subgroup SL(2, ℝ)} (h : Γ.HasWidthOneCusp) :
    translation 1 ∈ Γ :=
  h.translation_mem_iff.2 ⟨1, by simp⟩

open AddSubgroup in
open scoped Pointwise in
/-- Let `γ` fix `∞`. If both `Γ` and `γ Γ γ⁻¹` have a cusp of width one, as when `γ ∈ Γ`, then `γ`
is a translation, up to sign. -/
theorem HasWidthOneCusp.eq_translation {Γ : Subgroup SL(2, ℝ)} (h : Γ.HasWidthOneCusp) {γ}
    (h' : (MulAut.conj γ • Γ).HasWidthOneCusp) (zero : γ 1 0 = 0) :
    ∃ b : ℝ, γ = translation b ∨ γ = -translation b := by
  -- Let `a` and `a⁻¹` be the diagonal entries. Conjugation by `γ` stretches translations by
  -- `a ^ 2`.
  obtain ⟨a, b, ha, eq⟩ := γ.fin_two_exists_eq_mk_of_apply_zero_one_eq_zero zero
  have conj (t : ℝ) : (MulAut.conj γ)⁻¹ • translation t = translation (t / a ^ 2) :=
    (inv_mul_translation_mul zero t).trans (by simp [eq, inv_mul_eq_div])
  -- So the translations in `γ Γ γ⁻¹` are those by the multiples of `1`, and those of `a ^ 2`.
  have periods : zmultiples (1 : ℝ) = zmultiples (a ^ 2) := AddSubgroup.ext fun t ↦ by
    simp only [mem_zmultiples_iff, zsmul_eq_mul, mul_one, @eq_comm _ _ t,
      ← div_eq_iff (pow_ne_zero 2 ha)]
    rw [← h'.translation_mem_iff, ← h.translation_mem_iff, ← conj,
      mem_pointwise_smul_iff_inv_smul_mem]
  -- An infinite cyclic group has one generator, up to sign.
  have generator : 1 = a ^ 2 ∨ -1 = a ^ 2 :=
    (zmultiples_eq_zmultiples_iff (mt IsOfFinAddOrder.eq_zero' one_ne_zero)).1 periods
  obtain rfl | rfl : a = 1 ∨ a = -1 :=
    sq_eq_one_iff.1 (generator.resolve_right (by linarith [sq_nonneg a, ·])).symm
  · exact ⟨b, .inl (γ.ext _ (by simp [eq]))⟩
  · exact ⟨-b, .inr (γ.ext _ (by simp [eq]))⟩

open scoped Pointwise in
/-- Let `γ` not fix `∞`. If both `Γ` and `γ Γ γ⁻¹` have a cusp of width one and no elliptic element,
as when `γ ∈ Γ`, then `|c| ≥ 1`, so `γ` moves the horoball `Im z > 1` off itself. The proof gives
`|c| ≥ 2`. -/
theorem HasWidthOneCusp.one_le {Γ : Subgroup SL(2, ℝ)} (h : Γ.HasWidthOneCusp) {γ : SL(2, ℝ)}
    (h' : (MulAut.conj γ • Γ).HasWidthOneCusp) (ne : γ 1 0 ≠ 0) : 1 ≤ |γ 1 0| := by
  -- The product `δ` of the translation and its conjugate by `γ` lies in `Γ` and has the trace
  -- `2 - c ^ 2`. It is elliptic if `0 < c ^ 2 < 4`.
  have mem : γ⁻¹ * translation (1 : ℝ) * γ ∈ Γ := by
    simpa using mem_pointwise_smul_iff_inv_smul_mem.1 h'.translation_mem
  let δ := γ⁻¹ * translation (1 : ℝ) * γ * translation 1
  have discr_eq : δ.1.discr = γ 1 0 ^ 2 * (γ 1 0 ^ 2 - 4) := by
    have trace_eq : δ.1.trace = 2 * γ.1.det - γ 1 0 ^ 2 := by
      simp [δ, trace_fin_two, det_fin_two, adjugate_fin_two, Matrix.mul_apply, vecMul, dotProduct,
        -det_coe]
      ring
    simp [discr_fin_two, trace_eq]
    ring
  have nonneg : 0 ≤ δ.1.discr := not_lt.1 (h.not_isElliptic (mul_mem mem h.translation_mem))
  rw [discr_eq, mul_nonneg_iff_of_pos_left (by positivity)] at nonneg
  exact (one_le_sq_iff_one_le_abs _).1 (by linarith)

open scoped Pointwise in
/-- The groups with a cusp of width one and no elliptic element are uniformly discrete: each matrix
`γ₀` has a neighbourhood in which every such group has at most one element. -/
theorem uniformly_discrete_of_hasWidthOneCusp (γ₀ : SL(2, ℝ)) : ∃ O ∈ 𝓝 γ₀,
    ∀ {Γ : Subgroup SL(2, ℝ)}, Γ.HasWidthOneCusp → ((Γ : Set _) ∩ O).Subsingleton := by
  -- In a group with a cusp, only `1` has entries that differ from those of `1` by less than one.
  have isolated : ∀ᶠ ε in 𝓝 1, ∀ Γ : Subgroup SL(2, ℝ), Γ.HasWidthOneCusp → ε ∈ Γ → ε = 1 := by
    have near (i j) : ∀ᶠ ε : SL(2, ℝ) in 𝓝 1, dist (ε i j) ((1 : SL(2, ℝ)) i j) < 1 :=
      (Continuous.tendsto (by fun_prop) 1).eventually_lt_const (by simp)
    filter_upwards [near 0 0, near 0 1, near 1 0] with ε a_near b_near c_near Γ cusped mem
    have scaling : (MulAut.conj ε • Γ).HasWidthOneCusp := by rwa [conj_smul_eq_self_of_mem mem]
    have c_eq : ε 1 0 = 0 := by_contra fun ne ↦
      (cusped.one_le scaling ne).not_gt (by simpa using c_near)
    obtain ⟨b, (rfl : ε = translation b) | (rfl : ε = -translation b)⟩ :=
      cusped.eq_translation scaling c_eq
    · obtain ⟨n, rfl⟩ := cusped.translation_mem_iff.1 mem
      obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (by rify; simpa using b_near)
      simp
    · -- The entry `a = -1` is too far from `1`.
      norm_num [Real.dist_eq] at a_near
  -- For `γ` and `δ` in a small set `O`, the matrix `γ⁻¹ δ` is that close to `1`.
  have quotient : Tendsto (fun q ↦ q.1⁻¹ * q.2) (𝓝 γ₀ ×ˢ 𝓝 γ₀) (𝓝 1) :=
    inv_mul_cancel γ₀ ▸ tendsto_fst.inv.mul tendsto_snd
  obtain ⟨O, hO, close⟩ := eventually_prod_self_iff'.1 (quotient.eventually isolated)
  exact ⟨O, hO, fun cusped γ hγ δ hδ ↦
    inv_mul_eq_one.1 (close γ hγ.2 δ hδ.2 _ cusped (mul_mem (inv_mem hγ.1) hδ.1))⟩

/-- A group with a cusp of width one and no elliptic element is discrete (Fuchsian). -/
theorem HasWidthOneCusp.isDiscrete {Γ : Subgroup SL(2, ℝ)} (h : Γ.HasWidthOneCusp) :
    IsDiscrete (Γ : Set SL(2, ℝ)) := .of_nhdsWithin fun γ hγ ↦ by
  obtain ⟨O, hO, unique⟩ := uniformly_discrete_of_hasWidthOneCusp γ
  rw [le_pure_iff]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hO] with δ hδ near
  exact unique h ⟨hδ, near⟩ ⟨hγ, mem_of_mem_nhds hO⟩

open UpperHalfPlane in
/-- In a group with a cusp of width one and no elliptic element only finitely many elements move
`√-1` by a distance at most `R`. -/
theorem HasWidthOneCusp.finite {Γ : Subgroup SL(2, ℝ)} (h : Γ.HasWidthOneCusp) (R : ℝ) :
    {γ ∈ Γ | γ • I ∈ Metric.closedBall I R}.Finite :=
  -- A discrete subgroup is closed, so this set is compact and discrete.
  ((isCompact_setOf_smul_mem I I R).inter_left (Γ.isClosed_of_isDiscrete h.isDiscrete)).finite
    (h.isDiscrete.mono inter_subset_left)

/-- A group with a cusp of width one and no elliptic element is countable. -/
theorem HasWidthOneCusp.countable {Γ : Subgroup SL(2, ℝ)} (h : Γ.HasWidthOneCusp) :
    (Γ : Set SL(2, ℝ)).Countable :=
  (countable_iUnion fun n : ℕ ↦ (h.finite n).countable).mono fun _ hγ ↦ by
    simpa [show _ ∈ Γ from hγ] using exists_nat_ge _

/-! ### Limits -/

section Limit

variable {κ : Type*} {Γ : κ → Subgroup SL(2, ℝ)} {Λ : Subgroup SL(2, ℝ)} {l : Filter κ} {R : ℝ}

variable (Γ l) in
/-- The cluster points of the groups `Γ i` along `l`: the matrices each of whose neighbourhoods
meets `Γ i` frequently. -/
def clusterPoints : Set SL(2, ℝ) := {γ | ∃ᶠ q in l ×ˢ 𝓝 γ, q.2 ∈ Γ q.1}

/-- A cluster point is one along some finer ultrafilter. -/
theorem exists_ultrafilter_of_mem_clusterPoints {γ} (hγ : γ ∈ clusterPoints Γ l) :
    ∃ 𝒰 : Ultrafilter κ, ↑𝒰 ≤ l ∧ γ ∈ clusterPoints Γ 𝒰 :=
  have ⟨𝒰, le⟩ := @Ultrafilter.exists_le _ _ (frequently_iff_neBot.1 hγ)
  have ⟨le, mem⟩ := le_inf_iff.1 le
  ⟨𝒰.map Prod.fst, tendsto_fst.mono_left le, (tendsto_map.prodMk
    (tendsto_snd.mono_left le)).frequently (Eventually.frequently (le_principal_iff.1 mem))⟩

/-- A compact set that frequently meets the groups contains a cluster point. -/
theorem exists_mem_clusterPoints {K : Set SL(2, ℝ)} (hK : IsCompact K)
    (meets : ∃ᶠ i in l, ∃ δ ∈ Γ i, δ ∈ K) : ∃ γ ∈ clusterPoints Γ l, γ ∈ K := by
  by_contra! free
  have avoids : ∀ᶠ i in l, ∀ δ ∈ K, δ ∉ Γ i :=
    hK.eventually_forall_mem fun γ hγ ↦ not_frequently.1 (free γ · hγ)
  exact meets (avoids.mono fun _ avoids ⟨δ, mem, hδ⟩ ↦ avoids δ hδ mem)

open UpperHalfPlane in
variable (Λ R) in
/-- The group is generated by its elements that move `√-1` by a hyperbolic distance at most `R`. -/
def IsGeneratedWithin : Prop := Λ ≤ closure {γ ∈ Λ | γ • I ∈ Metric.closedBall I R}

open UpperHalfPlane in
/-- The matrices that move `√-1` by a distance at most `R` form a compact set. So a property that
holds eventually near each matrix holds eventually for all of them. -/
theorem eventually_forall_smul_mem {p : κ × SL(2, ℝ) → Prop} (near : ∀ γ, ∀ᶠ q in l ×ˢ 𝓝 γ, p q)
    (R) : ∀ᶠ i in l, ∀ γ, γ • I ∈ Metric.closedBall I R → p (i, γ) :=
  (isCompact_setOf_smul_mem I I R).eventually_forall_mem (P := curry p) fun γ _ ↦ near γ

end Limit

/-! ### Families -/

variable {Y : Type} [TopologicalSpace Y] {Γ : Y → Subgroup SL(2, ℝ)}

variable (Γ) in
/-- The groups `Γ y` have a cusp of width one and no elliptic element, vary continuously as closed
sets of matrices (Chabauty), and have generators of locally bounded size. -/
structure IsContinuousFamily : Prop where
  hasWidthOneCusp (y) : (Γ y).HasWidthOneCusp
  /-- A limit of elements of the groups `Γ x`, as `x → y`, lies in `Γ y`. -/
  clusterPoints_subset (y) : clusterPoints Γ (𝓝 y) ⊆ Γ y
  /-- Each element of `Γ y` is a limit of elements: its neighbourhoods meet all nearby groups. -/
  eventually_meets {y γ O} : γ ∈ Γ y → O ∈ 𝓝 γ → ∀ᶠ x in 𝓝 y, ∃ δ ∈ Γ x, δ ∈ O
  exists_isGeneratedWithin (y) : ∃ R, ∀ᶠ y' in 𝓝 y, (Γ y').IsGeneratedWithin R

variable (Γ) in
/-- The projection to the base of the space of the pairs `(y, γ)` with `γ ∈ Γ y`. Its fibres are the
members of the family. -/
abbrev familyProj (q : {q : Y × SL(2, ℝ) // q.2 ∈ Γ q.1}) : Y := q.val.1

variable (Γ) in
/-- The group of sections of the family: the continuous maps `s : Y → SL(2, ℝ)` with `s y ∈ Γ y` for
all `y`. -/
def sections : Subgroup C(Y, SL(2, ℝ)) := (pi univ Γ).comap ContinuousMap.coeFnMonoidHom

variable (Γ) in
/-- The value of a section at the point `y`, as a homomorphism. -/
def evalSection (y : Y) : sections Γ →* SL(2, ℝ) := .mk' (·.1 y) fun _ _ ↦ rfl

section Connected

variable [PreconnectedSpace Y] (cusped : ∀ y, (Γ y).HasWidthOneCusp) (y y' : Y)
include cusped

/-- Let every `Γ y` satisfy `HasWidthOneCusp`. Over a connected space the lower left entry of a
section stays positive. -/
theorem lowerLeft_pos_of_pos (s : sections Γ) (pos : 0 < s.1 y 1 0) : 0 < s.1 y' 1 0 := by
  -- The entry is zero or at least one in absolute value, as `s a` normalises `Γ a`. A change of
  -- sign would give the intermediate value `1 / 2`.
  have one_le (a) : s.1 a 1 0 ≠ 0 → 1 ≤ |s.1 a 1 0| :=
    (cusped a).one_le ((conj_smul_eq_self_of_mem (s.2 a trivial)).symm ▸ cusped a)
  have start : 1 ≤ s.1 y 1 0 := abs_of_pos pos ▸ one_le y pos.ne'
  by_contra! nonpos
  obtain ⟨a, half⟩ : ∃ a, s.1 a 1 0 = 1 / 2 :=
    intermediate_value_univ y' y (by fun_prop) ⟨by linarith, by linarith⟩
  exact absurd (one_le a) (by norm_num [half])

/-- Let every `Γ y` satisfy `HasWidthOneCusp`, and let two sections over a connected space have
positive lower left entries. Then the integer part of the difference of their positions
(`cuspPosition`, the image of `∞`) is constant. -/
theorem floor_cuspPosition_sub {s t : sections Γ} (hs : ∀ y, 0 < s.1 y 1 0)
    (ht : ∀ y, 0 < t.1 y 1 0) : ⌊cuspPosition (s.1 y) - cuspPosition (t.1 y)⌋ =
      ⌊cuspPosition (s.1 y') - cuspPosition (t.1 y')⌋ := by
  -- The sign of `c` at `t⁻¹ τ⁻¹ s`, for the translation `τ` by `n`, compares the difference with
  -- `n`.
  refine eq_of_forall_gt_iff fun n ↦ ?_
  let τ : sections Γ :=
    ⟨.const _ (translation n), fun y _ ↦ (cusped y).translation_mem_iff.2 ⟨n, rfl⟩⟩
  have lt_iff (y) : ⌊cuspPosition (s.1 y) - cuspPosition (t.1 y)⌋ < n ↔
      0 < (t⁻¹ * τ⁻¹ * s).1 y 1 0 := by
    change _ ↔ 0 < ((t.1 y)⁻¹ * (translation (n : ℝ))⁻¹ * s.1 y) 1 0
    rw [inv_mul_mul_apply (hs y).ne' (ht y).ne', mul_pos_iff_of_pos_left (mul_pos (hs y) (ht y)),
      sub_pos, Int.floor_lt]
  rw [lt_iff, lt_iff]
  exact ⟨lowerLeft_pos_of_pos cusped _ _ _, lowerLeft_pos_of_pos cusped _ _ _⟩

end Connected

namespace IsContinuousFamily

variable (limit : IsContinuousFamily Γ)
include limit

/-- **Local sections.** Let `Γ` be a continuous family and `γ` a matrix. For all small enough sets
`W` about `y₀` and all matrices `δ` close enough to `γ` the following holds. If `δ ∈ Γ y` for some
`y ∈ W`, then `δ` is the value at `y` of a section over `W`, a continuous choice of elements of the
`Γ x`, `x ∈ W`. Here `q` is `(W, δ)`. -/
theorem eventually_mem_range_evalSection (y₀ : Y) (γ : SL(2, ℝ)) :
    ∀ᶠ q in (𝓝 y₀).smallSets ×ˢ 𝓝 γ,
      ∀ y : q.1, q.2 ∈ Γ y → q.2 ∈ (evalSection (fun x : q.1 ↦ Γ x) y).range := by
  obtain hγ | hγ := (em (γ ∈ Γ y₀)).symm
  · -- If `γ ∉ Γ y₀`, it is no cluster point, so there are no such `δ`.
    obtain ⟨A, hA, O, hO, avoids : A ×ˢ O ⊆ {q | q.2 ∉ Γ q.1}⟩ :=
      mem_prod_iff.1 (not_frequently.1 (mt (limit.clusterPoints_subset y₀ ·) hγ))
    filter_upwards [(eventually_smallSets_subset.2 hA).prod_mk hO] with ⟨W, δ⟩ ⟨small, near⟩ y mem
    exact absurd mem (avoids (mk_mem_prod (small y.2) near))
  -- Otherwise each group `Γ x` with `x ∈ W` has exactly one element `s x` inside a small set `O`.
  obtain ⟨O, hO, unique⟩ := uniformly_discrete_of_hasWidthOneCusp γ
  have meets : ∀ᶠ W in (𝓝 y₀).smallSets, ∀ x ∈ W, ∃ ε ∈ Γ x, O ∈ 𝓝 ε :=
    eventually_smallSets_forall.2 (limit.eventually_meets hγ (eventually_mem_nhds_iff.2 hO))
  filter_upwards [meets.prod_mk hO] with ⟨W, δ⟩ ⟨meets, near⟩ y mem
  choose s s_mem inside using fun x : W ↦ meets x x.2
  have s_eq (x : W) {ε} (mem : ε ∈ Γ x) (near : ε ∈ O) : s x = ε :=
    unique (limit.hasWidthOneCusp x) ⟨s_mem x, mem_of_mem_nhds (inside x)⟩ ⟨mem, near⟩
  -- This choice is continuous, as each `s x` is a limit of elements of the nearby groups.
  have continuous (x : W) : ContinuousAt s x := tendsto_def.2 fun V hV ↦ by
    have nearby : ∀ᶠ x' : W in 𝓝 x, ∃ ε ∈ Γ x', ε ∈ V ∩ O := continuousAt_subtype_val.eventually
      (limit.eventually_meets (s_mem x) (inter_mem hV (inside x)))
    filter_upwards [nearby] with x' ⟨ε, mem, in_V, near⟩
    rwa [mem_preimage, s_eq x' mem near]
  exact ⟨⟨⟨s, continuous_iff_continuousAt.2 continuous⟩, fun x _ ↦ s_mem x⟩, s_eq y mem near⟩

/-- Let `Γ` be a continuous family. Over each small enough set `W` about `y₀`, every element of
every group `Γ y`, `y ∈ W`, is the value at `y` of a section. -/
theorem eventually_le_range_evalSection (y₀ : Y) :
    ∀ᶠ W : Set Y in (𝓝 y₀).smallSets,
      ∀ y : W, Γ y ≤ (evalSection (fun x : W ↦ Γ x) y).range := by
  -- By compactness this holds for the elements that move `√-1` by at most `R`, and they generate.
  obtain ⟨R, generated⟩ := limit.exists_isGeneratedWithin y₀
  filter_upwards [eventually_smallSets_forall.2 generated,
    eventually_forall_smul_mem (limit.eventually_mem_range_evalSection y₀) R]
    with W generated value y
  exact (generated y y.2).trans ((closure_le _).2 fun δ ⟨mem, short⟩ ↦ value δ short y mem)

/-- **Local triviality.** For a continuous family `Γ` over a locally connected Hausdorff base, the
pairs `(y, γ)` with `γ ∈ Γ y` form a covering space of the base. -/
theorem isCoveringMap [T2Space Y] [LocallyConnectedSpace Y] :
    IsCoveringMap (familyProj Γ) := fun y₀ ↦ by
  -- The projection is locally injective, as the groups are uniformly discrete.
  have injective : IsLocallyInjective (familyProj Γ) := isLocallyInjective_iff_nhds.2 fun q ↦ by
    obtain ⟨O, hO, unique⟩ := uniformly_discrete_of_hasWidthOneCusp q.val.2
    refine ⟨_, continuous_subtype_val.snd.continuousAt hO, ?_⟩
    rintro ⟨⟨y, γ⟩, hγ⟩ γ_O ⟨⟨_, δ⟩, hδ⟩ δ_O ⟨⟩
    obtain rfl : γ = δ := unique (limit.hasWidthOneCusp y) ⟨hγ, γ_O⟩ ⟨hδ, δ_O⟩
    rfl
  -- Over a small connected open set `W`, the sheets are the graphs of the sections.
  obtain ⟨W, ⟨isOpen, mem, connected⟩, onto⟩ :=
    (limit.eventually_le_range_evalSection y₀).exists_mem_basis_of_smallSets
      (LocallyConnectedSpace.open_connected_basis y₀)
  have := Subtype.preconnectedSpace connected.2
  refine .of_lifts continuous_subtype_val.fst injective
    isOpen.isOpenEmbedding_subtypeVal ?_ ⟨y₀, mem⟩
  -- It remains to find a graph through each pair `(x, γ)` with `x ∈ W`.
  rintro ⟨⟨_, γ⟩, hγ⟩ x rfl
  obtain ⟨σ, rfl⟩ : ∃ σ : sections fun x : W ↦ Γ x, σ.1 x = γ := onto x hγ
  let graph (x : W) : {q : Y × SL(2, ℝ) // q.2 ∈ Γ q.1} := ⟨(x, σ.1 x), σ.2 x trivial⟩
  exact ⟨⟨graph, by fun_prop⟩, rfl, rfl⟩

variable [T2Space Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]

/-- Two sections of a continuous family over a simply connected, locally path connected Hausdorff
space are equal if they agree at one point. -/
theorem evalSection_injective (y : Y) : Injective (evalSection Γ y) := by
  -- They define two lifts of the identity to the space of pairs.
  rintro ⟨s, hs⟩ ⟨t, ht⟩ (eq : s y = t y)
  have same := limit.isCoveringMap.eq_of_comp_eq
    (g₁ := fun x ↦ ⟨(x, s x), hs x trivial⟩) (g₂ := fun x ↦ ⟨(x, t x), ht x trivial⟩)
    (by fun_prop) (by fun_prop) rfl y (by simp [eq])
  exact Subtype.ext (ContinuousMap.ext fun x ↦ congr(($same x).val.2))

/-- **A continuous family over a simply connected, locally path connected Hausdorff space is
trivial**: each element of a member is the value of a section. -/
theorem range_evalSection (y : Y) : (evalSection Γ y).range = Γ y := by
  -- Lift the identity of the base to a map `F` into the space of pairs, with `F y = (y, γ)`.
  refine le_antisymm (fun _ ⟨s, eq⟩ ↦ eq ▸ s.2 y trivial) fun γ hγ ↦ ?_
  obtain ⟨F, ⟨start, lifts⟩, -⟩ :=
    limit.isCoveringMap.existsUnique_continuousMap_lifts (.id Y) y ⟨(y, γ), hγ⟩ rfl
  have base (x) : (F x).val.1 = x := congrFun lifts x
  -- The second coordinate of `F` is the section.
  let s : C(Y, SL(2, ℝ)) := ⟨fun x ↦ (F x).val.2, F.continuous.subtype_val.snd⟩
  have mem (x) : s x ∈ Γ x := by simpa only [base] using! (F x).2
  exact ⟨⟨s, fun x _ ↦ mem x⟩, show (F y).val.2 = γ by rw [start]⟩

open UpperHalfPlane in
/-- Take a continuous family over a simply connected, locally path connected Hausdorff space. If
`Γ y` is generated by its elements that move `√-1` by at most `R`, then the group of sections is
generated by the sections with such a value at `y`. -/
theorem closure_preimage_evalSection {y : Y} {R : ℝ} (generated : (Γ y).IsGeneratedWithin R) :
    closure (evalSection Γ y ⁻¹' {γ ∈ Γ y | γ • I ∈ Metric.closedBall I R}) = ⊤ := by
  -- Evaluation at `y` is injective with the range `Γ y`, so compare the images.
  have onto := limit.range_evalSection y
  rw [eq_top_iff, ← map_le_map_iff_of_injective (limit.evalSection_injective y),
    ← MonoidHom.range_eq_map, onto, MonoidHom.map_closure, image_preimage_eq_of_subset]
  · exact generated
  · exact fun _ short ↦ onto.ge short.1

/-- For a continuous family over a simply connected, locally path connected Hausdorff space, the
group of automorphisms of the group of continuous sections is countable, and residually finite by
the theorems of Malcev and Baumslag. -/
theorem residuallyFinite_mulAut :
    Group.ResiduallyFinite (MulAut (sections Γ)) ∧ Countable (MulAut (sections Γ)) := by
  -- The sections whose value at `y` moves `√-1` by at most `R` generate, and are finitely many.
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  obtain ⟨R, generated⟩ := limit.exists_isGeneratedWithin y
  have injective := limit.evalSection_injective y
  have : Group.FG (sections Γ) := Group.fg_iff.2
    ⟨_, limit.closure_preimage_evalSection generated.self_of_nhds,
      ((limit.hasWidthOneCusp y).finite R).preimage injective.injOn⟩
  have : Group.ResiduallyFinite (sections Γ) := Group.malcev_residuallyFinite
    (coeMonoidHom.comp (evalSection Γ y)) (Subtype.val_injective.comp injective)
  exact ⟨MulAut.baumslag_residuallyFinite _, MulAut.countable _⟩

end IsContinuousFamily

/-! ### Monodromy -/

variable {H : Type} [Group H] [MulAction H Y] [ContinuousConstSMul H Y]
  (invariant : ∀ (h : H) y, Γ (h • y) = Γ y)

/-- The monodromy of a family that is invariant under a group `H` of homeomorphisms of the base: the
element `h` takes the section `s` to `y ↦ s (h⁻¹ y)`. -/
def monodromy : H →* MulAut (sections Γ) :=
  let : MulDistribMulAction H (sections Γ) :=
    { smul h s := ⟨s.1.comp ⟨(h⁻¹ • ·), by fun_prop⟩, fun y _ ↦ (invariant ..).le (s.2 _ trivial)⟩
      one_smul s := Subtype.ext (ContinuousMap.ext fun _ ↦ congrArg s.1 (by simp))
      mul_smul _ _ s := Subtype.ext (ContinuousMap.ext fun _ ↦ congrArg s.1 (by simp [mul_smul]))
      smul_one _ := rfl
      smul_mul _ _ _ := rfl }
  MulDistribMulAction.toMulAut ..

end Subgroup
