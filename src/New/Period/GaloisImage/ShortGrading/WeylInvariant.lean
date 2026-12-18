import Lib.Chevalley.RootSystem.Subalgebra
import Lib.Representation.Averaging

/-!
# Invariants of a Weyl group that acts on a semisimple Lie algebra

This file finds a nonzero invariant of a Weyl group that acts suitably on a semisimple Lie algebra
`A ≠ 0` over `ℂ`; `CartanCentralizer` uses it to show that a derived algebra is zero. Let `W` be the
Weyl group of a split semisimple Lie algebra over `ℤ` (`ChevalleyLattice`). The *degree* of a root
`α` for a coweight `η` is `⟨α, η⟩`. Let `O` be a nonempty set of coweights that `W` permutes, each
with the degrees `-1, 0, 1` only and nonzero on each component of the root system. An action of `W`
on `A` is *short* for `O` (`IsShortAction`) if it is by automorphisms and, for roots `α`, `β` of
degree one for some `η ∈ O`, `U_α U_β = ⟨α, β^∨⟩ U_α` on the vectors fixed by `s_(α - β)` (on all
vectors if `α - β` is no root), where
`U_α = 1 - s_α`, and for `α ≠ β` only `0` is negated by both `s_α` and `s_β`. Main result
(`IsShortAction.subsingleton_of_invariants_eq_bot`): if a short action has no invariant `≠ 0`,
then `A = 0`.

For `N ⊆ O` let `W_N` be the Weyl group of the roots that vanish on `N`. Add coweights `η` to `N`
until `W_N` is trivial. An invariant `c` of the smaller group lies in the span of the values of a
`W_N`-equivariant map from the coweights to `A`. These commute and have only the weight zero, or
else the sum of the conjugates of a weight vector is an invariant `≠ 0` of `W_N`. So all such `c`
are isotropic for the Killing form, and by averaging they are zero.
-/

open Matrix Submodule LieAlgebra LieModule Representation

noncomputable section

namespace ChevalleyLattice

variable {n : ℕ} {H : ChevalleyLattice n} {A : Type} [LieRing A] [LieAlgebra ℂ A]
  {ρ : Representation ℂ H.weylGroup A} {O N : Set (Fin H.rank → ℤ)} {η : Fin H.rank → ℤ}
  {i j : Fin n} {c v : A} {w : H.weylGroup}

-- Roots are given by indices `i` of basis vectors, and coweights are vectors in `Fin H.rank → ℤ`;
-- the coweight `1` is the sum of the fundamental coweights. Notation: the reflection in a root, the
-- roots that vanish on `N`, their Weyl group `W_N`, those of degree one for `η`, the invariants of
-- a subgroup, the map `U_α = 1 - s_α` on `A`, and the Cartan integer `⟨α, β^∨⟩`.
local notation "𝐬" i:max => reflection H i
local notation "Φ" => vanishingRoots H
local notation "𝐖" N:max => reflectionGroup H (vanishingRoots H N)
local notation "𝐑" => rootsOfDegreeOne H η N
local notation "𝐈" D:max => invariants (MonoidHom.comp ρ (Subgroup.subtype D))
local notation "𝐔" i:max x:max => (1 - ρ (reflection H i) : Module.End ℂ A) x
local notation "⟪" i ", " j "⟫" => degree H (coroot H j) i

instance (D : Subgroup H.weylGroup) : Fintype D := .ofFinite D

variable (ρ O) in
/-- A *short action* for a set `O` of coweights. The Weyl group permutes `O`, whose members are
minuscule and nonzero on each component of the root system, like the conjugates of a Hodge
cocharacter if no factor is compact. It acts on `A` by automorphisms, and any two roots `α`, `β`
with `⟨α, η⟩ = ⟨β, η⟩ = 1`
for some `η ∈ O` satisfy two conditions on the reflections. Both hold for the action on the
complexified coweights, where `U_α = 1 - s_α` maps `κ` to `⟨α, κ⟩ α^∨`. The case in use is the
action on the derived algebra of the centraliser of a Cartan subalgebra in a larger Lie algebra on
which each `ad η` has no integer eigenvalue but `-1, 0, 1`. -/
structure IsShortAction : Prop where
  /-- The Weyl group permutes `O`. -/
  apply_mem : ∀ w : H.weylGroup, ∀ η ∈ O, w η ∈ O
  /-- The roots have the values `-1, 0, 1` on each member of `O`. -/
  subset_minuscule : O ⊆ H.minuscule
  /-- Each member of `O` is nonzero on every simple factor. -/
  compactPart_eq_bot : ∀ η ∈ O, H.compactPart ℂ η = ⊥
  /-- The Weyl group acts by automorphisms. -/
  map_lie : ∀ w x y, ρ w ⁅x, y⁆ = ⁅ρ w x, ρ w y⁆
  /-- `U_α U_β x = ⟨α, β^∨⟩ U_α x` if the reflection in `α - β` fixes `x`, or `α - β` is no root. -/
  apply_apply : ∀ η ∈ O, ∀ {i j x}, H.degree η i = 1 → H.degree η j = 1 →
    (∀ k, H.wt k = H.wt i - H.wt j → ρ (𝐬 k) x = x) → 𝐔 i (𝐔 j x) = ⟪i, j⟫ • 𝐔 i x
  /-- No vector `≠ 0` is negated by both `s_α` and `s_β` if `α ≠ β`: the sign character of the
  dihedral group that they generate does not occur. -/
  eq_zero : ∀ η ∈ O, ∀ {i j x}, i ≠ j → H.degree η i = 1 → H.degree η j = 1 →
    ρ (𝐬 i) x = -x → ρ (𝐬 j) x = -x → x = 0

/-- A reflection acts as an involution. -/
@[simp] theorem reflection_apply_apply (i v) : ρ (𝐬 i) (ρ (𝐬 i) v) = v :=
  ρ.self_inv_apply (𝐬 i) v

variable (ρ) in
/-- A vector fixed by the reflections in a set of roots is fixed by the group that they generate. -/
theorem apply_eq_self_of_mem_reflectionGroup {T} (hw : w ∈ H.reflectionGroup T)
    (fixes : ∀ i ∈ T, H.wt i ≠ 0 → ρ (𝐬 i) v = v) : ρ w v = v :=
  reflection_induction hw (by simp) fun _ _ i hi root ih ↦ by simp [ih, fixes i hi root]

namespace IsShortAction

-- Standing hypotheses: the action is short for `O`, which contains `η` and `N`, and `W_N` has no
-- invariants `≠ 0` in `A`.
variable (act : IsShortAction ρ O) (hη : η ∈ O) (hN : N ⊆ O)
  (free : invariants (ρ.comp (H.reflectionGroup (H.vanishingRoots N)).subtype) = ⊥)
include act hη hN free

/-! ### The values and the weights of an equivariant map -/

section

variable {φ : (Fin H.rank → ℤ) →+ A} {y : (Fin H.rank → ℤ) →+ ℂ}

omit free in
/-- **Linked roots.** Let `O` be the set of coweights of a short action, `η ∈ O` and `N ⊆ O`, and
let `y` be a homomorphism from the coweights to `ℂ`. Let `i`, `j` be roots that vanish on `N`, with
`⟨j, η⟩ = 1` and `y j^∨ ≠ 0`. Then some root `k` that vanishes on `N` has `y k^∨ ≠ 0` and is
*linked* to `i`: some `ν ∈ O` has `⟨i, ν⟩ ≠ 0` and `⟨k, ν⟩ ≠ 0`, so that the relations of a short
action apply to `± i` and `± k`. -/
theorem exists_linked_apply_coroot_ne_zero (hj : j ∈ 𝐑) (ne : y (H.coroot j) ≠ 0) (hi : i ∈ Φ N)
    (root : H.wt i ≠ 0) :
    ∃ ν ∈ O, ∃ k ∈ Φ N, y (H.coroot k) ≠ 0 ∧ H.degree ν i ≠ 0 ∧ H.degree ν k ≠ 0 := by
  obtain moved | still := ne_or_eq (H.degree η i) 0
  · exact ⟨η, hη, j, hj.1, ne, moved, by simp [hj.2]⟩
  -- Let `i` vanish on `η`. Some root `g` is nonzero on `η` and not orthogonal to `i`. If `i`
  -- vanishes on `ν` and `g` does not, then `i` is nonzero on `s_g ν`.
  obtain ⟨g, moves, oblique⟩ :=
    exists_degree_ne_zero (act.compactPart_eq_bot η hη) (coroot_ne_zero root)
  have moved {ν} : H.degree ν i = 0 → H.degree ν g ≠ 0 → H.degree ((𝐬 g) ν) i ≠ 0 :=
    degree_reflection_ne_zero (degree_coroot_ne_zero_symm oblique)
  have mem := act.apply_mem (𝐬 g)
  by_cases hg : g ∈ Φ N
  · -- Take `s_g η`, with `k = g`, or with `k = s_g j` if `y g^∨ = 0`.
    refine ⟨_, mem η hη, ?_⟩
    obtain value | zero := ne_or_eq (y (H.coroot g)) 0
    · exact ⟨g, hg, value, moved still moves, by simpa [degree_reflection_self]⟩
    · exact ⟨𝐬 g • j, fun ν hν ↦ by simp [degree_reflection_smul, hg ν hν, hj.1 ν hν],
        by simpa [reflection_apply, zero, -zsmul_eq_mul], moved still moves, by simp [hj.2]⟩
  · -- Take `k = j`, with `s_g η` if `g ⟂ j`, else with `s_g ν` for a `ν ∈ N` that is nonzero on
    -- `g`.
    obtain ⟨ν, hν, moves'⟩ : ∃ ν ∈ N, H.degree ν g ≠ 0 := by simpa using hg
    obtain perp | joined := eq_or_ne ⟪j, g⟫ 0
    · exact ⟨_, mem η hη, j, hj.1, ne, moved still moves, by simp [degree_reflection, perp, hj.2]⟩
    · exact ⟨_, mem ν (hN hν), j, hj.1, ne, moved (hi ν hν) moves',
        degree_reflection_ne_zero joined (hj.1 ν hν) moves'⟩

variable (equivariant : ∀ w ∈ H.reflectionGroup (H.vanishingRoots N), ∀ κ, ρ w (φ κ) = φ (w κ))
include equivariant

omit hN free in
/-- The values of a `W_N`-equivariant additive map `φ` from the coweights to `A` commute on the
coroots of the roots of `W_N` of degree one for `η`. -/
theorem lie_coroot_eq_zero (hi : i ∈ 𝐑) (hj : j ∈ 𝐑) : ⁅φ (H.coroot i), φ (H.coroot j)⁆ = 0 := by
  -- The bracket is negated by both reflections.
  have negates {k κ} (hk : k ∈ 𝐑) : ρ (𝐬 k) ⁅φ (H.coroot k), φ κ⁆ = -⁅φ (H.coroot k), φ κ⁆ := by
    simp [act.map_lie, equivariant (𝐬 k) (reflection_mem hk.1), reflection_coroot,
      reflection_apply k κ, -zsmul_eq_mul, -lie_skew]
  obtain rfl | ne := eq_or_ne i j
  · simp
  exact act.eq_zero η hη ne hi.2 hj.2 (negates hi) (by rw [← lie_skew, map_neg, negates hj])

variable (eigen : ∀ κ, ⁅φ κ, v⁆ = y κ • v)
include eigen

omit hη hN free in
/-- Let `φ` be `W_N`-equivariant, and let `v` have the weight `y`, that is, `[φ κ, v] = y(κ) v` for
all coweights `κ`. Then `w v` has the weight `y ∘ w⁻¹` for `w ∈ W_N`. -/
theorem lie_apply (hw : w ∈ 𝐖 N) (κ) : ⁅φ κ, ρ w v⁆ = y (w⁻¹ κ) • ρ w v := by
  simp [← map_smul, ← eigen, act.map_lie, equivariant w hw]

omit hN free in
/-- Let `φ` be a `W_N`-equivariant additive map from the coweights to `A`, and let `v ∈ A` have the
weight `y`: `[φ κ, v] = y(κ) v` for all `κ`. Let `i`, `j` be roots of `W_N` that are nonzero on `η`,
such that `sᵢ` fixes `y` and `sⱼ` does not: `y` vanishes on the coroot of `i` but not on that of
`j`. If `sᵢ v = -v`, then `v = 0`. Applied to `v - sᵢ v`, this shows below that a reflection that
fixes `y` fixes `v`. -/
theorem eq_zero_of_reflection_apply_eq_neg (hi : i ∈ Φ N) (hj : j ∈ Φ N)
    (left : H.degree η i ≠ 0) (right : H.degree η j ≠ 0)
    (zero : y (H.coroot i) = 0) (moves : y (H.coroot j) ≠ 0) (neg : ρ (𝐬 i) v = -v) : v = 0 := by
  -- Up to sign, both roots have degree one.
  wlog one : H.degree η i = 1 generalizing i
  · exact this (i := H.oppositeRoot i) (by simpa) (by simpa) (by simpa [coroot_oppositeRoot])
      (by simpa) (by grind [act.subset_minuscule hη i])
  wlog one' : H.degree η j = 1 generalizing j
  · exact this (j := H.oppositeRoot j) (by simpa) (by simpa) (by simpa [coroot_oppositeRoot])
      (by grind [act.subset_minuscule hη j])
  -- Twist the action by the sign character `ε`. Then `D = ⟨sᵢ, sⱼ⟩` has no invariants `≠ 0`.
  obtain ⟨ε, hε⟩ := IsReflectionFamily.exists_monoidHom (H := H) (σ := fun _ ↦ (-1 : ℂ))
    ⟨by simp, by simp⟩
  let π : Representation ℂ H.weylGroup A :=
    ⟨⟨fun w ↦ ε w • ρ w, by simp⟩, by simp [smul_smul, mul_comm]⟩
  have sign {k} (hk : H.degree η k = 1) (u) : π (𝐬 k) u = -ρ (𝐬 k) u := by
    simp [π, hε k (wt_ne_zero_of_degree_eq_one hk)]
  let D := H.reflectionGroup {i, j}
  have le : D ≤ 𝐖 N := reflectionGroup_mono (Set.pair_subset hi hj)
  have none : invariants (π.comp D.subtype) = ⊥ := eq_bot_iff.2 fun u hu ↦ by
    have negates {k} (hk : H.degree η k = 1) (mem : k ∈ ({i, j} : Set _)) : ρ (𝐬 k) u = -u :=
      neg_eq_iff_eq_neg.1 ((sign hk u).symm.trans (hu ⟨_, reflection_mem mem⟩))
    exact act.eq_zero η hη (mt (· ▸ zero) moves) one one' (negates one (by simp))
      (negates one' (by simp))
  -- Tell the weights `y w⁻¹` of the conjugates apart by their values at the coweight `1`. The
  -- stabiliser `{1, sᵢ}` of `y` in `D` fixes `v` in the twisted action.
  have conj (w : D) : ad ℂ A (φ 1) (π w v) = y (w.1⁻¹ 1) • π w v := by
    simp [π, act.lie_apply equivariant eigen (le w.2), smul_comm (y _)]
  have stabiliser (w : D) (same : y (w.1⁻¹ 1) = y 1) : π w v = v := by
    have mem : w.1⁻¹ ∈ H.reflectionGroup {i} := mem_reflectionGroup_singleton
      (wt_ne_zero_of_degree_eq_one one) zero moves (inv_mem w.2) same
    exact apply_eq_self_of_mem_reflectionGroup π (inv_mem_iff.1 mem) (by simp [sign one, neg])
  exact eigenvector_eq_zero_of_invariants_eq_bot none conj stabiliser

/-- **The values of an equivariant map have only the weight zero.** Let the Weyl group `W_N` of the
roots that vanish on `N` have no invariants `≠ 0` in `A`, and let `φ` be a `W_N`-equivariant
additive map from the coweights to `A`. Let `v ∈ A` have the weight `y`, that is,
`[φ κ, v] = y(κ) v` for all `κ`. If `y` is nonzero on the coroot of a root `j` of `W_N` with
`⟨j, η⟩ = 1`, then `v = 0`. -/
theorem eq_zero_of_weight_ne_zero (hj : j ∈ 𝐑) (ne : y (H.coroot j) ≠ 0) : v = 0 := by
  -- A reflection `sᵢ` that fixes `y` fixes `v`: it negates `v - sᵢ v`, which has the weight `y`.
  have fixes (i) (hi : i ∈ Φ N) (root : H.wt i ≠ 0) (zero : y (H.coroot i) = 0) :
      ρ (𝐬 i) v = v := by
    have weight (κ) : ⁅φ κ, 𝐔 i v⁆ = y κ • 𝐔 i v := by
      simp [eigen, act.lie_apply (w := 𝐬 i) equivariant eigen (reflection_mem hi),
        reflection_inv, reflection_apply, zero, smul_sub, -zsmul_eq_mul]
    obtain ⟨ν, hν, k, hk, moves : y (H.coroot k) ≠ 0, left : H.degree ν i ≠ 0,
        right : H.degree ν k ≠ 0⟩ :=
      act.exists_linked_apply_coroot_ne_zero hη hN hj ne hi root
    have vanishes : 𝐔 i v = 0 := act.eq_zero_of_reflection_apply_eq_neg hν equivariant weight hi hk
      left right zero moves (by simp)
    exact (sub_eq_zero.1 vanishes).symm
  -- These reflections generate the stabiliser of `y` (Chevalley). So a conjugate `w v` with the
  -- eigenvalue of `v` for a suitable `φ κ` is `v`.
  obtain ⟨κ, stabiliser⟩ := H.exists_stabilizer_le_of_apply_eq N y
  refine eigenvector_eq_zero_of_invariants_eq_bot (T := ad ℂ A (φ κ)) free
    (fun w ↦ act.lie_apply equivariant eigen w.2 κ) fun w same ↦ ?_
  have keeps (ν) (hν : ν ∈ N) : w.1⁻¹ ν = ν := apply_eq_self_of_mem (inv_mem w.2) hν
  exact apply_eq_self_of_mem_reflectionGroup ρ (inv_mem_iff.1 (stabiliser _ keeps same))
    fun i hi root ↦ fixes i hi.1 root hi.2

end

/-! ### Invariants -/

section

variable (fixed : ∀ g ∈ H.reflectionGroup (H.vanishingRoots (insert η N)), ρ g c = c)
include fixed

omit hN free in
/-- Let `c ∈ A` be an invariant of `W_(N ∪ {η})`. For `w ∈ W_N` and a root `α` of `W_N` with
`⟨α, η⟩ = 1` one has `w c - s_α w c = ⟨α, w η⟩ (c - s_α c)`, as for `c = η` in the coweights. -/
theorem sub_reflection_apply_eq_degree_smul (hw : w ∈ 𝐖 N) :
    ∀ j ∈ 𝐑, 𝐔 j (ρ w c) = H.degree (w η) j • 𝐔 j c := by
  refine reflection_induction_insert (act.subset_minuscule hη) hw (fun g hg ↦ ?_)
    fun w _ i hi ih j hj ↦ ?_
  · simp +contextual [fixed g hg, apply_eq_self_of_mem hg (.inl rfl)]
  -- The difference of two roots of degree one has degree zero.
  have product : 𝐔 j (𝐔 i c) = ⟪j, i⟫ • 𝐔 j c :=
    act.apply_apply η hη hj.2 hi.2 fun k eq ↦ fixed _ <| reflection_mem fun ν hν ↦ by
      grind [degree_eq, sub_dotProduct]
  calc 𝐔 j (ρ (𝐬 i * w) c) = 𝐔 j (ρ w c - 𝐔 i (ρ w c)) := by simp
    _ = (H.degree (w η) j - H.degree (w η) i * ⟪j, i⟫) • 𝐔 j c := by
      rw [map_sub, ih j hj, ih i hi, map_zsmul, product, smul_smul, sub_smul]
    _ = _ := by simp [degree_reflection, mul_comm]

omit hN in
/-- Let `W_N` have no invariants `≠ 0`, and let `c` be an invariant of `W_(N ∪ {η})`. Then `c` lies
in an image of the reflection representation: there is a `W_N`-equivariant additive map `φ` from the
coweights to `A` such that `c` and all values of `φ` are linear combinations of the `φ α^∨`, where
`α` runs over the roots of `W_N` with `⟨α, η⟩ = 1`. These vectors commute (`lie_coroot_eq_zero`). -/
theorem exists_equivariant_subset_span : ∃ φ : (Fin H.rank → ℤ) →+ A,
    (∀ w ∈ 𝐖 N, ∀ κ, ρ w (φ κ) = φ (w κ)) ∧
    insert c (Set.range φ) ⊆ span ℂ ((φ <| H.coroot ·) '' 𝐑) := by
  -- Take `φ κ = ∑ (κ, w η) w c` over `w ∈ W_N`, with the Killing form `( , )` on the coweights.
  let φ : (Fin H.rank → ℤ) →+ A := ∑ w : 𝐖 N,
    ((H.form.flip (w.1 η)).smulRight (ρ w c)).toAddMonoidHom
  have φ_apply (κ) : φ κ = ∑ w : 𝐖 N, H.form κ (w.1 η) • ρ w c := by simp [φ]
  have equivariant (w) (hw : w ∈ 𝐖 N) (κ) : ρ w (φ κ) = φ (w κ) := by
    rw [φ_apply, φ_apply, ← Equiv.sum_comp (.mulLeft ⟨w, hw⟩) fun u : 𝐖 N ↦ H.form (w κ) _ • _]
    simp [form_map_map w]
  refine ⟨φ, equivariant, ?_⟩
  set T := span ℂ ((φ <| H.coroot ·) '' 𝐑)
  -- For `α` of degree one let `κ = ∑ ⟨α, w η⟩ w η`. It is not zero, as `⟨α, κ⟩ = ∑ ⟨α, w η⟩²`, and
  -- `(κ, κ) U_α c = U_α φ κ = ⟨α, κ⟩ φ α^∨`.
  have mem (j) (hj : j ∈ 𝐑) : 𝐔 j c ∈ T := by
    let κ := ∑ w : 𝐖 N, H.degree (w.1 η) j • w.1 η
    have degree_κ : H.degree κ j = ∑ w : 𝐖 N, H.degree (w.1 η) j ^ 2 := by
      simp [κ, sq, -zsmul_eq_mul]
    have pos : 0 < H.degree κ j :=
      degree_κ ▸ Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨1, by simp [hj.2]⟩
    have ne : κ ≠ 0 := fun zero ↦ by simp [zero] at pos
    -- Use `U_α w c = ⟨α, w η⟩ U_α c` in each term.
    have multiple (ν) : (H.form ν κ : ℂ) • 𝐔 j c = 𝐔 j (φ ν) := by
      simp only [κ, φ_apply, map_sum, map_zsmul, Int.cast_smul_eq_zsmul, Finset.sum_smul,
        smul_smul, smul_eq_mul, mul_comm,
        fun w : 𝐖 N ↦ act.sub_reflection_apply_eq_degree_smul hη fixed w.2 j hj]
    have value : 𝐔 j (φ κ) = H.degree κ j • φ (H.coroot j) := by
      simp [equivariant (𝐬 j) (reflection_mem hj.1), reflection_apply, -zsmul_eq_mul]
    rw [← T.smul_mem_iff (s := (H.form κ κ : ℂ)) (mod_cast (form_self_pos ne).ne'), multiple, value]
    exact zsmul_mem (subset_span (Set.mem_image_of_mem _ hj)) _
  -- So `T` contains each `U_α w c = ⟨α, w η⟩ U_α c`, and their sums `c - w c`. By averaging it
  -- contains `c`, and then each `w c`.
  have near (w : 𝐖 N) : c - ρ w c ∈ T := by
    refine reflection_induction_insert (act.subset_minuscule hη) w.2 (fun g hg ↦ ?_)
      fun w hw j hj ih ↦ ?_
    · simp [fixed g hg]
    · have step : 𝐔 j (ρ w c) ∈ T :=
        act.sub_reflection_apply_eq_degree_smul hη fixed hw j hj ▸ zsmul_mem (mem j hj) _
      simpa using add_mem ih step
  have self : c ∈ T := mem_of_sub_apply_mem (free.trans_le bot_le) near
  refine Set.insert_subset self (Set.range_subset_iff.2 fun κ ↦ φ_apply κ ▸ ?_)
  exact sum_mem fun w _ ↦ zsmul_mem ((sub_mem_iff_right _ self).1 (near w)) _

variable [FiniteDimensional ℂ A] in
/-- Let `A` have finite dimension, and let `W_N` have no invariants `≠ 0`. An invariant of
`W_(N ∪ {η})` is isotropic for the Killing form of `A`. -/
theorem killingForm_eq_zero : killingForm ℂ A c c = 0 := by
  -- The `φ α^∨` span a commutative subalgebra `𝔞 ∋ c`. Its weights on `A` vanish on them.
  obtain ⟨φ, equivariant, subset⟩ := act.exists_equivariant_subset_span hη free fixed
  let 𝔞 := LieSubalgebra.lieSpan ℂ A ((φ <| H.coroot ·) '' 𝐑)
  have : IsLieAbelian 𝔞 := LieSubalgebra.isLieAbelian_lieSpan_iff.2 <|
    Set.forall_mem_image.2 fun _ hi ↦ Set.forall_mem_image.2 fun _ ↦
      act.lie_coroot_eq_zero hη equivariant hi
  have mem {x} (hx : x ∈ insert c (Set.range φ)) : x ∈ 𝔞 :=
    LieSubalgebra.submodule_span_le_lieSpan (subset hx)
  let ψ : (Fin H.rank → ℤ) →+ 𝔞 := φ.codRestrict _ fun κ ↦ mem (by simp)
  have zero (ω : Weight ℂ 𝔞 A) {j} (hj : j ∈ 𝐑) : ω (ψ (H.coroot j)) = 0 := by
    obtain ⟨v, nonzero, eigen⟩ := exists_forall_lie_eq_smul ℂ 𝔞 A ω
    exact by_contra fun ne ↦ nonzero <| act.eq_zero_of_weight_ne_zero hη hN free
      (y := ω.toLinear.toAddMonoidHom.comp ψ) equivariant (fun κ ↦ eigen (ψ κ)) hj ne
  -- The Killing form on `𝔞` is a sum of products of weights. So `c` is orthogonal to the `φ α^∨`,
  -- and to their span.
  have perp {j} (hj : j ∈ 𝐑) : killingForm ℂ A c (φ (H.coroot j)) = 0 :=
    (traceForm_eq_sum_finrank_nsmul_mul ℂ 𝔞 A ⟨c, mem (by simp)⟩ (ψ _)).trans (by simp [zero _ hj])
  have le : span ℂ ((φ <| H.coroot ·) '' 𝐑) ≤ (killingForm ℂ A c).ker :=
    span_le.2 (Set.forall_mem_image.2 fun _ ↦ perp)
  exact le (subset (Set.mem_insert ..))

end

variable [FiniteDimensional ℂ A] [IsKilling ℂ A]

/-- Let `A` be semisimple of finite dimension. If `W_N` has no invariants `≠ 0`, then neither has
its subgroup `W_(N ∪ {η})`. -/
theorem invariants_insert_eq_bot : 𝐈 (𝐖 (insert η N)) = ⊥ := by
  -- The invariants are isotropic, and hence orthogonal to each other.
  set G := 𝐖 (insert η N)
  refine eq_bot_iff.2 fun c hc ↦ ?_
  have perp : 𝐈 G ≤ (killingForm ℂ A c).ker := fun z hz ↦ by
    have isotropic {c} (hc : c ∈ 𝐈 G) := act.killingForm_eq_zero hη hN free (hc ⟨·, ·⟩)
    simpa [isotropic hc, isotropic hz, traceForm_comm ℂ A A z c] using isotropic (add_mem hc hz)
  -- The invariant `c` is also orthogonal to each `x - w x`. By averaging it is orthogonal to all.
  have isometry (x) (w : G) : killingForm ℂ A c (ρ w x) = killingForm ℂ A c x := by
    nth_rw 1 [← show ρ w c = c from hc w]
    exact killingForm_of_equiv_apply
      (.ofBijective ⟨ρ w, act.map_lie w _ _⟩ (ρ.apply_bijective w)) c x
  exact (IsKilling.ker_killingForm_eq_bot ℂ A).le <| LinearMap.ext fun x ↦
    mem_of_sub_apply_mem perp (by simp [isometry])

omit hN free in
/-- **An action without invariants forces `A = 0`.** Let `A` be semisimple of finite dimension, with
a short action (`IsShortAction`) for a set `O` of coweights that has a member `η`. If the Weyl group
has no invariants `≠ 0`, then `A = 0`. -/
theorem subsingleton_of_invariants_eq_bot (free : ρ.invariants = ⊥) : Subsingleton A := by
  -- Add the coweights one by one: no `W_N` with a finite `N ⊆ O` has invariants `≠ 0`.
  have none (N) (finite : N.Finite) (hN : N ⊆ O) : 𝐈 (𝐖 N) = ⊥ := by
    induction N, finite using Set.Finite.induction_on with
    | empty =>
      exact eq_bot_iff.2 fun v hv ↦ free.le fun w ↦
        hv ⟨w, by simpa [vanishingRoots] using mem_reflectionGroup_univ w⟩
    | insert _ _ ih =>
      rw [Set.insert_subset_iff] at hN
      exact act.invariants_insert_eq_bot hN.1 hN.2 (ih hN.2)
  -- No root vanishes on the orbit of `η`, so its group is trivial.
  have orbit := none _ (Set.finite_range _) (Set.range_subset_iff.2 (act.apply_mem · η hη))
  refine subsingleton_of_forall_eq 0 fun v ↦ orbit.le fun w ↦
    apply_eq_self_of_mem_reflectionGroup ρ w.2 fun i hi root ↦ ?_
  obtain ⟨u, moved⟩ := exists_degree_apply_ne_zero (act.compactPart_eq_bot η hη) root
  exact absurd (hi _ ⟨u, rfl⟩) moved

end IsShortAction

end ChevalleyLattice
