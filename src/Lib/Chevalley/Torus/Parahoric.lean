import Lib.Chevalley.Building.MinusculeStep
import Lib.Chevalley.Group.CocharacterConjugacy
import Lib.Chevalley.Torus.Rational
import Lib.Chevalley.Witt.QuasiSplit

/-!
# Hyperspecial vertices next to a point of the building

This file finds, next to a Galois-fixed point of the Bruhat–Tits building, a hyperspecial vertex
that a twisted Frobenius moves by one step at most. Here `G` is the adjoint group of a split
semisimple Lie algebra `H`, `T` its split torus, `O` the valuation ring of a large `p`-adic place
`v` of `ℂ`, `W ⊆ O` the Witt vectors with Frobenius `σ`, and `K = W[1/p]`. A frame is an invertible
matrix `θ`, with Galois cocycle `θ⁻¹ γ(θ)`; its columns span an `O`-lattice, a point of the
building if `θ ∈ G(ℂ)`.

If inertia fixes this point and acts tamely on `θ T θ⁻¹`, the point lies in an apartment over `K`
(`tame_descent`). The lattices of the vertices next to it agree with its lattice up to a factor `p`.
So in the frame of such a vertex a Frobenius-linear map that fixes the point has entries of absolute
value at most `p ^ 2`. Lang's theorem in the reductive part of the stabiliser gives a vertex (think
of one in an alcove that the map preserves) for which the entries are less than `p ^ 2`
(`lang_stabilizer`, `exists_matrixNorm_sigmaConj_lt`): the map takes the lattice `L` of the vertex
into `L / p`. A given cocharacter `η` is preserved throughout, by working in its centraliser.
`Lib.Chevalley.Torus.NormElement` and `StableLattice` use this.

Reference: Prasad, Galois-fixed points in the Bruhat-Tits building of a reductive group, 2001, after
Rousseau 1977; Bruhat, Tits, Groupes réductifs I, 1972, II, 1984, 5.2.6; Iwahori, Matsumoto 1965.
-/

open Matrix IsLocalRing

noncomputable section

namespace ChevalleyLattice

variable {n : ℕ} {H : ChevalleyLattice n} {ν η ρ : Fin H.rank → ℤ} {e : ℤ}

/-! ### The star of the origin in the standard apartment -/

variable (H ν η e) in
/-- The point `ν / e` of the standard apartment, moved slightly in the direction `η`, lies in the
closed star of the origin. This star is the union of the closed alcoves that contain the origin: the
set where no root exceeds `1`. -/
def IsInStar : Prop := ∀ i, H.degree ν i < e ∨ H.degree ν i = e ∧ H.degree η i ≤ 0

/-- At a point of the star of the origin every root has absolute value at most `1`. -/
theorem IsInStar.abs_degree_le (hν : H.IsInStar ν η e) (i : Fin n) : |H.degree ν i| ≤ e := by
  grind [hν i, hν (H.oppositeRoot i)]

/-- Every point `ν / e` of the apartment has a translate `ν / e - r` by a cocharacter `r` that lies
in the star of the origin, where no root exceeds `1`, and stays there when it moves slightly in a
given direction `η` (`IsInStar`). -/
theorem exists_isInStar (pos : 0 < e) (ν η : Fin H.rank → ℤ) : ∃ r, H.IsInStar (ν - e • r) η e := by
  -- Take a shortest translate `y`, and among these one for which `y + η` is shortest.
  let norm (y) := (H.form y y).natAbs
  let size (r) := toLex (norm (ν - e • r), norm (ν - e • r + η))
  obtain ⟨r, least⟩ : ∃ r, ∀ r', ¬size r' < size r := ⟨_, Function.not_lt_argmin size⟩
  refine ⟨r, fun i ↦ by_contra fun outside ↦ least (r + H.coroot i) ?_⟩
  -- Let the root `α` violate the condition. The translation by `-e α^∨` shortens the vectors on
  -- which `α` exceeds `e`, and keeps the length of those on which it equals `e`.
  set y := ν - e • r
  have root : H.wt i ≠ 0 := wt_ne_zero_of_degree_ne_zero (ν := y) (by omega)
  have shorter {x} (lt : e < H.degree x i) : norm (x - e • H.coroot i) < norm x :=
    Int.natAbs_lt_natAbs_of_nonneg_of_lt (form_self_nonneg _) <| by
      linarith [H.form_sub_smul_coroot x e i,
        mul_pos (mul_pos pos (sub_pos.2 lt)) (form_coroot_pos root)]
  rw [Prod.Lex.toLex_lt_toLex, smul_add, ← sub_sub, sub_add_eq_add_sub]
  obtain lt | ⟨eq, moves⟩ : e < H.degree y i ∨ H.degree y i = e ∧ 0 < H.degree η i := by omega
  · exact .inl (shorter lt)
  · have same : norm (y - e • H.coroot i) = norm y := by grind [form_sub_smul_coroot]
    exact .inr ⟨same, shorter (by rwa [map_add, Pi.add_apply, eq, lt_add_iff_pos_right])⟩

/-- **What preserves an alcove does not lead from wall to opposite wall.** Let the point `ν / e`,
moved slightly in the direction `η`, lie in the star of the origin. The walls through it belong to
the roots that vanish on `η` and are integers on `ν / e`. Let the automorphism `s` centralise `η`
and act on the cocharacters of the torus by `w`. If none of these roots separates `ν` from `w ν`,
then no entry of `s` leads from the highest degree `e` to the lowest degree `-e`. -/
theorem IsInStar.apply_eq_zero (hν : H.IsInStar ν η e) (pos : 0 < e) {R : Type} [CommRing R]
    {s : GL (Fin n) R} {w} (induces : H.Induces s w) (levi : s ∈ H.levi R η)
    (side : H.SameSide ν (w ν) (H.wt ⁻¹' ↑(AddSubgroup.perp ν (.zmultiples e) ⊓ .perp η))) {i j}
    (low : H.degree ν i = -e) (high : H.degree ν j = e) : s.1 i j = 0 := by
  -- Otherwise the degree of `η` is the same at `i` and `j`, so it is zero, and the root opposite to
  -- `i` has a wall. But this root is positive on `ν` and negative on `w ν`.
  by_contra ne
  have same : H.degree η i = H.degree η j := (mem_gradedAut_perp_iff.1 levi).2 i j ne
  have zero : H.degree η i = 0 := by grind [hν j, hν (H.oppositeRoot i)]
  have image : H.degree (w ν) i = e := (induces.degree_eq_of_apply_ne_zero ne ν).trans high
  have wall : H.wt i ∈ AddSubgroup.perp ν (.zmultiples e) ⊓ .perp η :=
    ⟨⟨-1, by simpa using! low.symm⟩, zero⟩
  have nonpos : H.degree (w ν) i ≤ 0 := by
    simpa using side (H.oppositeRoot i) (by simpa using neg_mem wall) (by simpa [low])
  linarith

variable {p ε : ℕ} [Fact p.Prime] {v : PadicPlace p} {J : Subgroup v.inertia} {π : ℂˣ}
  {θ : GL (Fin n) ℂ} {g : GL (Fin n) v.WittField}

/-! ### Frames over `K` and over `ℂ` -/

variable (H v) in
/-- The integral points of the Levi subgroup of `η`: the elements of `G(O)` that centralise the
cocharacter `η`, as complex matrices. -/
abbrev integralLevi (η : Fin H.rank → ℤ) : Subgroup (GL (Fin n) ℂ) :=
  H.integralGroup v.ring ⊓ H.levi ℂ η

/-- For large `p`, the group `M(O)` is the image of the points over the ring `O` of the identity
component that centralise `η`. -/
theorem integralLevi_eq_mapRat (lt : H.characteristicBound < p) :
    H.integralLevi v η = (H.identityComponent v.ring ⊓ H.levi v.ring η).mapRat := by
  refine le_antisymm (fun g hg ↦ ?_) fun _ ⟨c, hc, eq⟩ ↦
    eq ▸ ⟨map_subtype_mem_integralGroup hc.1, map_mem_gradedAut _ hc.2⟩
  obtain ⟨c, hc, rfl⟩ := (isLargeCharacteristic_of_lt v.ring lt).integralGroup_eq_map.le hg.1
  exact ⟨c, ⟨hc, (map_mem_gradedAut_iff v.ring.subtype_injective).1 hg.2⟩, rfl⟩

/-- A matrix over `K` lies in `G(O)` if and only if it lies in `G(W)`. -/
theorem toComplexGL_mem_integralGroup_iff :
    v.toComplexGL g ∈ H.integralGroup v.ring ↔ g ∈ H.integralGroup v.wittIntegers :=
  and_congr_left' toComplexGL_mem_identityComponent_iff

/-- If `π ^ ε = p`, then `ν(p) = (ε ν)(π)`. -/
theorem toComplexGL_cocharacterAtPrime (hπ : (π : ℂ) ^ ε = p) (ν : Fin H.rank → ℤ) :
    v.toComplexGL (H.cocharacterAtPrime p ν) = H.cocharacter ((ε : ℤ) • ν) π := by
  rw [map_cocharacter, cocharacter_smul]
  exact congrArg _ (Units.ext (by simp [hπ]))

/-- A complex matrix that inertia fixes is a matrix over `K`. -/
theorem exists_toComplexGL_eq (fixed : ∀ γ : v.inertia, θ.map γ.1.toRingHom = θ) :
    ∃ g, v.toComplexGL g = θ :=
  GeneralLinearGroup.exists_map_eq_of_forall_mem_range v.ofWittField fun i j ↦
    v.mem_range_ofWittField fun γ ↦ congr($(fixed γ).1 i j)

/-- The decomposition group of the place preserves `G(O)`. -/
theorem map_mem_integralGroup {γ} (hγ : γ ∈ v.decompositionGroup)
    (hθ : θ ∈ H.integralGroup v.ring) :
    θ.map γ.toRingHom ∈ H.integralGroup v.ring :=
  map_mem_integralGroup_of_forall (fun a ↦ (hγ a).trans_le) hθ

/-- If two frames `θ` and `θ'` differ by a point of the torus and their entries have the same
absolute values, then they span the same lattice. -/
theorem inv_mul_mem_integralGroup_of_abs_eq (lt : H.characteristicBound < p) {θ'}
    (torus : θ⁻¹ * θ' ∈ H.torus ℂ) (same : ∀ i j, v.abs (θ'.1 i j) = v.abs (θ.1 i j)) :
    θ⁻¹ * θ' ∈ H.integralGroup v.ring := by
  obtain ⟨t, rfl⟩ := mul_left_surjective θ θ'
  rw [inv_mul_cancel_left] at torus ⊢
  obtain ⟨d, eq⟩ := H.isLargeCharacteristic_of_charZero.exists_eq_diagonal_of_mem_torus torus
  obtain ⟨σ, ne⟩ := θ.exists_perm_ne_zero
  -- Compare the absolute values at a nonzero entry of the column `i`.
  exact (mem_integralGroup_iff_abs lt torus).2 fun i ↦ by simpa [eq, ne] using same (σ i) i

/-- Multiplying a frame on the left by a matrix over `K` does not change its cocycle on inertia. -/
theorem cocycle_inv_mul (γ : v.inertia) : ((v.toComplexGL g)⁻¹ * θ).cocycle γ = θ.cocycle γ := by
  simp [GeneralLinearGroup.cocycle, γ.2.map_toComplexGL, mul_assoc, -RingEquiv.toRingHom_eq_coe]

/-- Let the cocycle `θ⁻¹ γ(θ)` be an automorphism. It centralises `η` if and only if `γ` fixes the
vector `θ η`. -/
theorem cocycle_mem_levi_iff {γ} (aut : θ.cocycle γ ∈ H.autGroup ℂ) :
    θ.cocycle γ ∈ H.levi ℂ η ↔ γ • θ.1 *ᵥ H.coweight ℂ η = θ.1 *ᵥ H.coweight ℂ η := by
  rw [θ.smul_mulVec, show γ • H.coweight ℂ η = _ from comp_coweight γ.toRingHom η,
    (mulVec_injective_of_isUnit θ.isUnit).eq_iff, mem_levi_iff, and_iff_right aut]

/-- **Conjugacy of cocharacters descends.** A conjugate `θ η θ⁻¹` of a cocharacter `η` that is
defined over `K = W[1/p]`, the fixed field of inertia, is conjugate to `η` already under `G(K)`.
Precisely, let `θ ∈ G(ℂ)`, and let the cocycle `θ⁻¹ γ(θ)` lie in the Levi subgroup `M` of `η`, its
centraliser, for every `γ` in inertia. Then `θ ∈ G(K) M`. -/
theorem exists_inv_mul_mem_levi_of_cocycle_mem (hθ : θ ∈ H.identityComponent ℂ)
    (levi : ∀ γ : v.inertia, θ.cocycle γ ∈ H.levi ℂ η) :
    ∃ g ∈ H.identityComponent v.WittField, (v.toComplexGL g)⁻¹ * θ ∈ H.levi ℂ η := by
  -- Inertia fixes `θ η`, so this is a vector `x` over `K`.
  choose x eq using fun i ↦ v.mem_range_ofWittField fun γ ↦
    congrFun ((cocycle_mem_levi_iff (levi γ).1).1 (levi γ)) i
  replace eq : v.ofWittField ∘ x = θ.1 *ᵥ H.coweight ℂ η := funext eq
  -- If `x = b ν` with `b` over `K`, then `b⁻¹ θ` takes `η` to `ν`.
  have takes {b ν} (conjugate : b.1 *ᵥ H.coweight _ ν = x) :
      ((v.toComplexGL b)⁻¹ * θ).1 *ᵥ H.coweight ℂ η = H.coweight ℂ ν := by
    rw [Units.val_mul, ← mulVec_mulVec, GeneralLinearGroup.inv_mulVec_eq_iff, ← eq, ← conjugate,
      comp_mulVec_coweight]
  have inner {b} (hb : b ∈ H.identityComponent _) :
      (v.toComplexGL b)⁻¹ * θ ∈ H.identityComponent ℂ :=
    mul_mem (inv_mem (map_mem_identityComponent _ hb)) hθ
  -- As `x` is a grading, there are such `b` and `ν`. Some `w` in the Weyl group takes `η` to `ν`
  -- too.
  have graded : H.IsGradingElement x := by
    rw [← H.isGradingElement_comp_iff v.ofWittField, eq]
    exact hθ.1.frame.isGradingElement_coweight η
  obtain ⟨b, hb, ν, conjugate⟩ := exists_mulVec_coweight_eq graded
  replace hb := H.elementaryGroup_le_identityComponent hb
  have good {R : Type} [Field R] [CharZero R] := H.isLargeCharacteristic_of_charZero (R := R)
  have filtration : H.MapsFiltration η ν ((v.toComplexGL b)⁻¹ * θ) := fun i j lt ↦
    (mulVec_coweight_eq_iff_apply_eq_zero (inner hb).1).1 (takes conjugate) i j lt.ne
  obtain ⟨w, rfl : w η = ν⟩ := filtration.exists_mem_weylGroup good (inner hb)
  -- For a lift `s` of `w` to `G(K)` we get `x = b s η`.
  obtain ⟨s, hs, induces : H.Induces s w⟩ := good.exists_induces_weylGroup (R := v.WittField) w
  have mem := mul_mem hb (H.elementaryGroup_le_identityComponent hs)
  refine ⟨b * s, mem, mem_levi_iff.2 ⟨(inner mem).1, takes ?_⟩⟩
  rwa [Units.val_mul, ← mulVec_mulVec, induces.mulVec_coweight good]

/-! ### Descent -/

/-- Let `p` be large, and `M` the centraliser of `η`. Every point `t` of the torus lies in
`r(p) ν(π) M(O)`, for cocharacters `r` and `ν` and a number `π` with `π ^ ε = p`, such that no root
exceeds `1` on `ν / ε`, even after a small move in the direction `η` (`IsInStar`). -/
theorem exists_isInStar_of_mem_torus (lt : H.characteristicBound < p) (η : Fin H.rank → ℤ) {t}
    (ht : t ∈ H.torus ℂ) : ∃ (ε : ℕ) (π : ℂˣ), (π : ℂ) ^ ε = p ∧ ∃ ν, H.IsInStar ν η ε ∧
      ∃ r, (v.toComplexGL (H.cocharacterAtPrime p r) * H.cocharacter ν π)⁻¹ * t ∈
        H.integralLevi v η := by
  -- The absolute values of the eigenvalues of `t` are powers of that of a root `π` of `p`.
  obtain ⟨ε, π, hπ, discrete⟩ := v.exists_forall_abs_eq_zpow (apply_ne_zero_of_mem_torus ht)
  obtain ⟨ν, order : (H.cocharacter ν π)⁻¹ * t ∈ H.integralGroup v.ring⟩ :=
    (isLargeCharacteristic_of_lt v.ring lt).exists_inv_cocharacter_mul_mem ht fun i _ ↦
      (discrete i).imp fun _ eq ↦ by rwa [← map_zpow₀, v.ring_valuation_eq_iff, map_zpow₀]
  -- Move a multiple of `ε` from `ν` into the rational factor.
  obtain ⟨r, star : H.IsInStar (ν - (ε : ℤ) • r) η ε⟩ :=
    H.exists_isInStar (e := ε) (mod_cast PadicPlace.pos_of_pow_eq_prime hπ) ν η
  refine ⟨ε, π, hπ, _, star, r, ?_⟩
  have torus := mul_mem (inv_mem (cocharacter_mem_torus (ν := ν) π)) ht
  rw [toComplexGL_cocharacterAtPrime hπ, ← cocharacter_add, add_sub_cancel]
  exact ⟨order, gradedAut_mono bot_le torus⟩

section Descent

-- A subgroup `J` of inertia, of index prime to `p`, fixes the line of each column of `θ`.
variable (tame : ¬p ∣ J.index) (split : ∀ γ ∈ J, θ.cocycle γ ∈ H.torus ℂ)
include tame split

omit tame in
/-- Let `L` be the lattice spanned by the columns of `θ` over the valuation ring `O` of `v`, and
`𝔤_Ψ` a sum of weight spaces. Let `θ⁻¹ γ(θ)` lie in the torus for all `γ` in a subgroup `J` of
inertia. If `L` meets `x + 𝔤_Ψ`, for a vector `x` over `K = W[1/p]`, then it does so in a vector
that `J` fixes. -/
theorem exists_smul_eq_of_cocycle_mem_torus {Ψ x z} (hz : z ∈ v.ring.preimageLattice θ⁻¹.1)
    (meets : z - v.ofWittField ∘ x ∈ H.weightSpace ℂ Ψ) : ∃ z ∈ v.ring.preimageLattice θ⁻¹.1,
      z - v.ofWittField ∘ x ∈ H.weightSpace ℂ Ψ ∧ ∀ γ : J, γ.1 • z = z := by
  -- In the frame `θ`, the subspace `𝔤_Ψ` has an integral echelon basis. Let the coordinates `c` of
  -- the vector vanish at the pivots.
  let U := (H.weightSpace ℂ Ψ).comap θ.1.mulVecLin
  obtain ⟨E, entry_mem⟩ := v.ring.exists_echelonBasis_integral U
  obtain ⟨c, rfl⟩ := mulVec_surjective_iff_isUnit.2 θ.isUnit z
  wlog vanishes : ∀ s, c (E.pivot s) = 0 generalizing c
  · refine this (c - ∑ s, c (E.pivot s) • E.row s) ?_ ?_ (by simp [E.row_pivot])
    · intro i
      simpa [-coe_units_inv] using
        sub_mem (hz i) (sum_mem fun s _ ↦ mul_mem (hz (E.pivot s)) (entry_mem s i))
    · rw [mulVec_sub, sub_right_comm]
      exact sub_mem meets (E.sum_smul_mem _)
  -- The coordinates `d` of a conjugate under `J` vanish there too, so they are equal to `c`.
  refine ⟨_, hz, meets, fun γ ↦ ?_⟩
  let d := (θ.cocycle γ).1 *ᵥ γ.1 • c
  have conjugate : γ.1 • θ.1 *ᵥ c = θ.1 *ᵥ d := θ.smul_mulVec γ c
  obtain ⟨a, diagonal⟩ :=
    H.isLargeCharacteristic_of_charZero.exists_eq_diagonal_of_mem_torus (split γ γ.2)
  have zero (s) : (d - c) (E.pivot s) = 0 := by simp [d, diagonal, mulVec_diagonal, vanishes]
  have difference : d - c ∈ U := fun i hi ↦ by
    simp [mulVec_sub, ← conjugate, sub_eq_zero.1 (meets i hi), v.smul_ofWittField]
  rw [conjugate, sub_eq_zero.1 (E.eq_zero_of_pivot difference zero)]

/-- Let `L` be the `O`-lattice spanned by the columns of `θ`, and `𝔤_Ψ` a sum of weight spaces. Let
`θ⁻¹ γ(θ)` lie in `GLₙ(O)` for all `γ` in inertia, so that inertia preserves `L`, and in the torus
for `γ` in a subgroup `J` of index prime to `p` (the section's hypotheses `split` and `tame`). If
`L` meets `x + 𝔤_Ψ`, for a vector `x` over `K`, then it does so in a vector over `K`. -/
theorem exists_mem_weightSpace_of_tame
    (stable : ∀ γ : v.inertia, θ.cocycle γ ∈ v.ring.generalLinear _) {Ψ x z}
    (hz : z ∈ v.ring.preimageLattice θ⁻¹.1)
    (meets : z - v.ofWittField ∘ x ∈ H.weightSpace ℂ Ψ) :
    ∃ y, v.ofWittField ∘ y ∈ v.ring.preimageLattice θ⁻¹.1 ∧ y - x ∈ H.weightSpace _ Ψ := by
  -- Take a vector `z` that `J` fixes, and the mean of its conjugates, which lie in `L`.
  obtain ⟨z, hz, meets, fixed⟩ := exists_smul_eq_of_cocycle_mem_torus split hz meets
  have conjugate (γ : v.inertia) : γ • z ∈ v.ring.preimageLattice θ⁻¹.1 := fun i ↦ by
    rw [← θ.mulVec_inv_mulVec z, Subgroup.smul_def, θ.smul_mulVec, θ.inv_mulVec_mulVec]
    exact mulVec_apply_mem (stable γ).1 (fun j ↦ (v.abs_inertia_smul γ _).trans_le (hz j)) i
  have ne : J.index ≠ 0 := fun zero ↦ tame (by simp [zero])
  have := J.fintypeOfIndexNeZero ne
  let mean := (J.index : ℂ)⁻¹ • ∑ q : v.inertia ⧸ J, q.out • z
  have mem : mean ∈ v.ring.preimageLattice θ⁻¹.1 := (v.ring.preimageLattice _).smul_mem
    ⟨_, (v.inv_natCast_mem_iff ne).2 tame⟩ (sum_mem fun q _ ↦ conjugate _)
  -- Its coordinates are traces divided by an integer, so it is a vector `y` over `K`.
  have rational (i) : mean i ∈ v.ofWittField.fieldRange := by
    simpa [mean] using mul_mem (inv_mem (natCast_mem _ J.index))
      (v.sum_out_smul_mem fun γ ↦ congrFun (fixed γ) i)
  choose y eq using rational
  refine ⟨y, (funext eq).symm.subst mem, fun i hi ↦ v.ofWittField.injective ?_⟩
  -- Outside `Ψ` the coordinates of `z` are those of `x`, which inertia fixes.
  simp [eq, mean, sub_eq_zero.1 (meets i hi), v.smul_ofWittField, J.index_eq_card]

/-- **Tame descent**: a point of the building that inertia fixes, acting tamely, lies in an
apartment over `K`. Let `p` be large, `θ ∈ G(ℂ)`, and `M` the centraliser of the cocharacter `η`.
Let `θ⁻¹ γ(θ)` lie in `M(O)` for all `γ` in inertia, and in the torus for `γ` in a subgroup `J` of
index prime to `p`. Then `θ ∈ g t M(O)` for a matrix `g` over `K` and a point `t` of the torus. -/
theorem tame_descent (lt : H.characteristicBound < p) (hθ : θ ∈ H.identityComponent ℂ)
    (stable : ∀ γ : v.inertia, θ.cocycle γ ∈ H.integralLevi v η) :
    ∃ g, ∃ t ∈ H.torus ℂ, θ⁻¹ * v.toComplexGL g * t ∈ H.integralLevi v η := by
  -- A frame over `K` brings `θ` into `M`, without changing the cocycle.
  wlog levi : θ ∈ H.levi ℂ η generalizing θ
  · obtain ⟨g₀, hg₀, levi⟩ := exists_inv_mul_mem_levi_of_cocycle_mem hθ fun γ ↦ (stable γ).2
    obtain ⟨g, t, ht, mem⟩ := this (θ := (v.toComplexGL g₀)⁻¹ * θ)
      (by simpa only [cocycle_inv_mul]) (mul_mem (inv_mem (map_mem_identityComponent _ hg₀)) hθ)
      (by simpa only [cocycle_inv_mul]) levi
    exact ⟨g₀ * g, t, ht, by simpa [mul_assoc] using mem⟩
  -- The lattice meets `h + 𝔲`, where `h` is the sum of the fundamental coweights and `𝔲` is the
  -- nilradical of a Borel subalgebra of `M`.
  have hO := isLargeCharacteristic_of_lt v.ring lt
  let K := v.WittField
  let h := H.coweight K 1
  let L := v.ring.preimageLattice θ⁻¹.1
  obtain ⟨x, hx, point : H.coweight ℂ 1 + x ∈ L⟩ := hO.exists_mulVec_coweight_add_mem (inv_mem levi)
  -- It does so in a point `y` over `K` too, which is a conjugate `g h` with `g` unipotent over `K`.
  obtain ⟨y, mem : v.ofWittField ∘ y ∈ L, hy : y - h ∈ H.nilradical K 1 (.perp η)⟩ :=
    exists_mem_weightSpace_of_tame tame split (fun γ ↦ (stable γ).1.2) point
      (by rwa [comp_coweight, add_sub_cancel_left])
  obtain ⟨g, hg, rfl⟩ : ∃ g ∈ H.unipotentRadical K 1 (.perp η), g.1 *ᵥ h = y := by
    simpa [h] using H.isLargeCharacteristic_of_charZero.exists_mulVec_coweight_one_eq hy
  -- So `θ⁻¹ g` takes `h` to an integral vector. Such an element lies in `G(O) T`.
  replace mem : ∀ i, ((θ⁻¹ * v.toComplexGL g).1 *ᵥ H.coweight ℂ 1) i ∈ v.ring := by
    rwa [Units.val_mul, ← mulVec_mulVec, ← comp_mulVec_coweight]
  have ⟨inner, central⟩ : θ⁻¹ * v.toComplexGL g ∈ H.identityComponent ℂ ⊓ H.levi ℂ η :=
    mul_mem (inv_mem ⟨hθ, levi⟩) (map_mem_inf _ (unipotentRadical_le_inf hg))
  obtain ⟨t, ht, integral⟩ := hO.exists_mul_mem_integralGroup inner mem
  exact ⟨g, t, ht, integral, mul_mem central (gradedAut_mono bot_le ht)⟩

end Descent

/-! ### The stabiliser in `G(K)` of the lattice of `a = ν(π)` -/

section Stabiliser

variable {a : GL (Fin n) ℂ} (a_eq : H.cocharacter ν π = a)
include a_eq

/-- Conjugation by `a = ν(π)` multiplies the entries of a matrix by powers of `π`. -/
theorem conj_apply (i j) :
    (a * θ * a⁻¹).1 i j = π ^ (H.degree ν i - H.degree ν j) * θ.1 i j := by
  rw [← a_eq, cocharacter_mul_mul_inv_apply, Units.val_zpow_eq_zpow_val]

variable (hπ : (π : ℂ) ^ ε = p)
include hπ

/-- Let `a = ν(π)` with `π ^ ε = p`, and let `y` be an automorphism over `K` that preserves the
degrees for `ν` modulo `ε`. Then `j = a y a⁻¹` is a matrix over `K`, and `σ(j) = a σ(y) a⁻¹`. For
`y` over `W` these `j` fix the lattice of `a`; they lift the reductive quotient of its
stabiliser. -/
theorem exists_toComplexGL_eq_conj {y}
    (hy : y ∈ H.gradedAut v.WittField (.perp ν (.zmultiples ε))) :
    ∃ j, v.toComplexGL j = a * v.toComplexGL y * a⁻¹ ∧
      v.toComplexGL (v.frobeniusGL j) = a * v.toComplexGL (v.frobeniusGL y) * a⁻¹ := by
  -- The entries are those of `y` times powers of `p`, which each automorphism `γ` of `ℂ` fixes.
  have conjugate (γ : ℂ →+* ℂ) :
      (a * v.toComplexGL y * a⁻¹).map γ = a * (v.toComplexGL y).map γ * a⁻¹ := by
    ext i j
    rw [GeneralLinearGroup.map_apply, conj_apply a_eq, conj_apply a_eq]
    by_cases wall : H.wt i - H.wt j ∈ AddSubgroup.perp ν (.zmultiples ε)
    · obtain ⟨m, eq⟩ := Int.mem_zmultiples_iff.1 (wt_sub_wt_mem_perp.1 wall)
      simp [eq, _root_.zpow_mul, hπ]
    · simp [hy.2 i j wall]
  obtain ⟨j, eq⟩ := exists_toComplexGL_eq fun γ : v.inertia ↦
    (conjugate _).trans (by rw [γ.2.map_toComplexGL, Function.iterate_zero_apply])
  obtain ⟨φ, hφ⟩ := v.exists_isFrobenius
  exact ⟨j, eq, by simpa only [← eq, hφ.map_toComplexGL] using! conjugate φ.toRingHom⟩

/-- Let `a = ν(π)` with `π ^ ε = p`, and let `g = a c a⁻¹` be a matrix over `K`, with `c` an
automorphism over `O`. Then the reduction of `c` preserves the degrees for `ν` modulo `ε`. Indeed
the valuations of the elements of `K` are powers of that of `π ^ ε`. -/
theorem map_residue_mem_gradedAut {c : GL (Fin n) v.ring} (hc : c ∈ H.autGroup v.ring)
    (eq : v.toComplexGL g = a * c.rationalize * a⁻¹) :
    c.map (residue _) ∈ H.gradedAut _ (.perp ν (.zmultiples ε)) := by
  -- Let the entry `(i, j)` of `c` be a unit.
  refine ⟨hc.map _, fun i j ↦ not_imp_comm.1 fun ne ↦ ?_⟩
  have unit : v.abs (c.1 i j) = 1 := v.residue_ne_zero_iff_abs_eq_one.1 ne
  have entry : v.ofWittField (g.1 i j) = π ^ (H.degree ν i - H.degree ν j) * c.1 i j :=
    congr(($eq).1 i j).trans (conj_apply a_eq i j)
  have size : v.abs (v.ofWittField (g.1 i j)) = v.abs π ^ (H.degree ν i - H.degree ν j) := by
    simp [entry, unit]
  -- Inertia fixes the entry, so its absolute value is some `|p| ^ r = |π| ^ (ε r)`.
  obtain ⟨r, order⟩ := v.exists_abs_eq_zpow (v.smul_ofWittField · (g.1 i j)) fun zero ↦ by
    simpa [zero, zpow_ne_zero] using size.symm
  rw [size, ← hπ, map_pow, ← zpow_natCast, ← _root_.zpow_mul] at order
  rw [wt_sub_wt_mem_perp, (v.strictAnti_abs_zpow hπ).injective order]
  exact ⟨r, mul_comm ..⟩

/-- Let `a = ν(π)` with `π ^ ε = p`, let the degrees for `ν` lie between `-ε` and `ε`, and let
`c ∈ GLₙ(O)`. If no entry of the reduction of `c` leads from the degree `ε` to the degree `-ε`, the
entries of `a c a⁻¹` have absolute value less than `p ^ 2`. -/
theorem matrixNorm_conj_lt (hν : ∀ i, |H.degree ν i| ≤ ε) {c : GL (Fin n) v.ring}
    (corner : ∀ i j, H.degree ν i = -ε → H.degree ν j = ε → residue _ (c.1 i j) = 0) :
    v.abs.matrixNorm (a * c.rationalize * a⁻¹).1 < p ^ 2 := by
  obtain ⟨pos, lt_one⟩ := v.abs_mem_Ioo_of_pow_eq_prime hπ
  have square : (p : ℝ) ^ 2 = v.abs π ^ (-ε - ε : ℤ) := by
    simp [zpow_sub₀ pos.ne', ← map_pow, hπ, v.isPadic_abs.apply_prime, sq]
  rw [square, v.matrixNorm_lt_iff (zpow_pos pos _)]
  intro i j
  rw [conj_apply a_eq, map_mul, map_zpow₀]
  obtain extreme | inside : H.degree ν i = -ε ∧ H.degree ν j = ε ∨
      -ε - ε < H.degree ν i - H.degree ν j := by grind [hν i, hν j]
  · rw [extreme.1, extreme.2]
    exact mul_lt_of_lt_one_right (zpow_pos pos _)
      (v.residue_eq_zero_iff_abs_lt_one.1 (corner i j extreme.1 extreme.2))
  · exact (mul_le_of_le_one_right (zpow_pos pos _).le (c.1 i j).2).trans_lt
      (zpow_lt_zpow_right_of_lt_one₀ pos lt_one inside)

/-- **A consequence of Lang's theorem for the stabiliser of a point.** Let `p` be large, let
`π ^ ε = p`, and let no root exceed `1` on `ν / ε`, even after a small move in the direction `η`
(`IsInStar`). Let `g ∈ G(K)` centralise `η` and fix the lattice spanned by the columns of
`a = ν(π)`. Then the entries of `j⁻¹ g σ(j)` are less than `p ^ 2` for some `j ∈ G(K)` that also
centralises `η` and fixes this lattice. -/
theorem lang_stabilizer (lt : H.characteristicBound < p) (hν : H.IsInStar ν η ε)
    (hg : v.inFrame a g ∈ H.integralLevi v η) : ∃ j, v.inFrame a j ∈ H.integralLevi v η ∧
      v.abs.matrixNorm (v.toComplexGL (j⁻¹ * g * v.frobeniusGL j)).1 < p ^ 2 := by
  -- The matrix `c` of `g` in the frame `a` has a reduction that preserves the weights modulo the
  -- roots `Λ` of the walls through the point. Lift it to some `k` over `W`.
  let Λ := AddSubgroup.perp ν (.zmultiples ε) ⊓ .perp η
  obtain ⟨c, hc, c_eq : c.rationalize = v.inFrame a g⟩ := (integralLevi_eq_mapRat lt).le hg
  have g_eq : v.toComplexGL g = a * c.rationalize * a⁻¹ := by
    simp [c_eq, mul_assoc]
  have levi : c.map (residue _) ∈ H.levi _ η := map_mem_gradedAut _ hc.2
  have graded : c.map (residue _) ∈ H.gradedAut _ Λ :=
    gradedAut_inf.ge ⟨map_residue_mem_gradedAut a_eq hπ hc.1.1 g_eq, levi⟩
  obtain ⟨k, ⟨-, hk : k ∈ H.gradedAut _ Λ⟩,
      lifts : (k.map v.ofWitt).map (residue _) = c.map (residue _)⟩ :=
    (isLargeCharacteristic_of_lt v.Witt lt).exists_map_eq v.residue_comp_ofWitt_surjective
      ⟨map_mem_identityComponent _ hc.1, graded⟩
  -- By Lang's theorem some `s = y⁻¹ k σ(y)` induces a map `w` such that no wall through the point
  -- separates `ν` from `w ν`. Let `j = a y a⁻¹`.
  obtain ⟨y, hy, w, induces, side : H.SameSide ν (w ν) (H.wt ⁻¹' Λ)⟩ :=
    (isLargeCharacteristic_of_lt v.Witt lt).exists_frobenius_conj_preserving_chamber ν hk
  set y' := y.map WittVector.frobenius
  set s := y⁻¹ * (k * y') with s_eq
  change H.Induces s w at induces
  have hs : s ∈ H.gradedAut _ Λ := mul_mem (inv_mem hy.2) (mul_mem hk (map_mem_gradedAut _ hy.2))
  obtain ⟨j, j_eq, twist⟩ : ∃ j, v.toComplexGL j = a * v.toComplexGL y.rationalize * a⁻¹ ∧
      v.toComplexGL (v.frobeniusGL j) = a * v.toComplexGL (v.frobeniusGL y.rationalize) * a⁻¹ :=
    exists_toComplexGL_eq_conj a_eq hπ (map_mem_gradedAut _ (gradedAut_mono inf_le_left hy.2))
  have integral : v.toComplexGL y.rationalize ∈ H.integralLevi v η :=
    (integralLevi_eq_mapRat lt).ge
      ⟨y.map v.ofWitt, map_mem_inf _ ⟨hy.1, gradedAut_mono inf_le_right hy.2⟩, by simp⟩
  refine ⟨j, by simpa [j_eq, mul_assoc] using integral, ?_⟩
  -- In the frame `a` the matrix of `j⁻¹ g σ(j)` is `c' = y⁻¹ c σ(y)`, which has the reduction of
  -- `s`.
  let c' := (y.map v.ofWitt)⁻¹ * c * y'.map v.ofWitt
  have matrix : v.toComplexGL (j⁻¹ * g * v.frobeniusGL j) = a * c'.rationalize * a⁻¹ := by
    rw [map_mul, map_mul, map_inv, j_eq, g_eq, twist]
    simp [c', y', mul_assoc]
  have reduction : c'.map (residue _) = (s.map v.ofWitt).map (residue _) := by
    simp only [c', s_eq, map_mul, map_inv, lifts, mul_assoc]
  -- No entry of `s`, hence of the reduction of `c'`, leads from the degree `ε` to the degree `-ε`.
  have corner (i i') (low : H.degree ν i = -ε) (high : H.degree ν i' = ε) :
      residue _ (c'.1 i i') = 0 := by
    have zero : s.1 i i' = 0 := hν.apply_eq_zero (mod_cast PadicPlace.pos_of_pow_eq_prime hπ)
      induces (gradedAut_mono inf_le_right hs) side low high
    simpa [zero] using congr(($reduction).1 i i')
  rw [matrix]
  exact matrixNorm_conj_lt a_eq hπ hν.abs_degree_le corner

end Stabiliser

/-- **A map that fixes a point of the building almost fixes a vertex next to it.** The point is the
`O`-lattice spanned by the columns of `θ ∈ G(ℂ)`, and the map is `g ↦ y σ(g)`, for a matrix `y` over
`K`. The prime `p` is large, and `M` is the centraliser of `η`. For some matrix `g` over `K` the
entries of `g⁻¹ y σ(g)` have absolute value less than `p ^ 2`, and both `g` and `σ(g)` are next to
the point: `p` clears the denominators of `θ⁻¹ g`, of `θ⁻¹ σ(g)` and of their inverses. Moreover
`θ⁻¹ σ(g)` lies in `M`. The hypotheses are:
* `y` fixes the point: `θ⁻¹ y θ ∈ M(O)`;
* Galois fixes it: `θ⁻¹ γ(θ) ∈ M(O)` for each `γ` in the decomposition group;
* tameness: `θ⁻¹ γ(θ)` lies in the torus for `γ` in a subgroup `J` of inertia of index prime to
  `p`. -/
theorem exists_matrixNorm_sigmaConj_lt (lt : H.characteristicBound < p)
    (hθ : θ ∈ H.identityComponent ℂ) (tame : ¬p ∣ J.index)
    (split : ∀ γ ∈ J, θ.cocycle γ ∈ H.torus ℂ)
    (stable : ∀ γ ∈ v.decompositionGroup, θ.cocycle γ ∈ H.integralLevi v η)
    {y : GL (Fin n) v.WittField} (hy : v.inFrame θ y ∈ H.integralLevi v η) :
    ∃ g, v.abs.matrixNorm (v.toComplexGL (g⁻¹ * y * v.frobeniusGL g)).1 < p ^ 2 ∧
      v.abs.IsBoundedWithInverse p (θ⁻¹ * v.toComplexGL g) ∧
      v.abs.IsBoundedWithInverse p (θ⁻¹ * v.toComplexGL (v.frobeniusGL g)) ∧
      θ⁻¹ * v.toComplexGL (v.frobeniusGL g) ∈ H.identityComponent ℂ ⊓ H.levi ℂ η := by
  -- By tame descent `θ ∈ x a M(O)`, with `x` over `K` and `a = ν(π)` in the star.
  obtain ⟨g, t, ht, descent : θ⁻¹ * v.toComplexGL g * t ∈ H.integralLevi v η⟩ :=
    tame_descent tame split lt hθ fun γ ↦ stable γ γ.2.abs_map
  obtain ⟨ε, π, hπ, ν, hν, r, order⟩ := exists_isInStar_of_mem_torus (v := v) lt η ht
  let x := g * H.cocharacterAtPrime p r
  let a := H.cocharacter ν π
  have ha : a ∈ H.torus ℂ := cocharacter_mem_torus π
  let κ (x) := θ⁻¹ * v.toComplexGL x * a
  have hx : κ x ∈ H.integralLevi v η := by
    simpa [κ, x, mul_assoc, -Subgroup.mem_inf] using mul_mem descent (inv_mem order)
  -- A Frobenius element `φ` fixes the points `θ` and `a`. So `σ` preserves the set of such `x`.
  obtain ⟨φ, hφ⟩ := v.exists_isFrobenius
  have torus : a.cocycle φ ∈ H.torus ℂ := mul_mem (inv_mem ha) (map_mem_gradedAut _ ha)
  have fixed : a.cocycle φ ∈ H.integralLevi v η :=
    ⟨inv_mul_mem_integralGroup_of_abs_eq lt torus fun _ _ ↦ hφ.abs_map _,
      gradedAut_mono bot_le torus⟩
  have twist {x} (hx : κ x ∈ H.integralLevi v η) : κ (v.frobeniusGL x) ∈ H.integralLevi v η := by
    have image : (κ x).map φ.toRingHom ∈ H.integralLevi v η :=
      ⟨map_mem_integralGroup hφ.abs_map hx.1, map_mem_gradedAut _ hx.2⟩
    simpa [κ, hφ.map_toComplexGL, mul_assoc, -RingEquiv.toRingHom_eq_coe, -Subgroup.mem_inf] using
      mul_mem (mul_mem (stable φ hφ.abs_map) image) (inv_mem fixed)
  -- Hence `x⁻¹ y σ(x)` fixes the point `a`, and Lang's theorem gives the frame `x j`.
  have mem : v.inFrame a (x⁻¹ * y * v.frobeniusGL x) ∈ H.integralLevi v η := by
    simpa [κ, mul_assoc, -Subgroup.mem_inf] using mul_mem (mul_mem (inv_mem hx) hy) (twist hx)
  obtain ⟨j, hj : v.inFrame a j ∈ H.integralLevi v η, step⟩ := lang_stabilizer rfl hπ lt hν mem
  have near : κ (x * j) ∈ H.integralLevi v η := by
    simpa [κ, mul_assoc, -Subgroup.mem_inf] using mul_mem hx hj
  -- All these frames are next to `θ`, as `a` lies in the star.
  have next {x} (hx : κ x ∈ H.integralLevi v η) :
      v.abs.IsBoundedWithInverse p (θ⁻¹ * v.toComplexGL x) ∧
        θ⁻¹ * v.toComplexGL x ∈ H.identityComponent ℂ ⊓ H.levi ℂ η := by
    have near : v.abs.IsBoundedWithInverse p (κ x * a⁻¹) := by
      simpa only [hπ, v.isPadic_abs.apply_prime, inv_inv, one_mul] using
        (v.isBoundedWithInverse_one_iff.2 hx.1.2).mul
          (isBoundedWithInverse_cocharacter (v.mem_of_pow_eq_prime hπ) hν.abs_degree_le).inv
    rw [show θ⁻¹ * v.toComplexGL x = κ x * a⁻¹ by simp [κ]]
    exact ⟨near, mul_mem ⟨hx.1.1, hx.2⟩ (torus_le_inf (inv_mem ha))⟩
  exact ⟨x * j, by simpa [mul_assoc] using step, (next near).1, next (twist near)⟩

end ChevalleyLattice
