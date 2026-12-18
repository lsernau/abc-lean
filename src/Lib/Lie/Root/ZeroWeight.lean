import Lib.Chevalley.RootSystem.ReflectionGroup
import Lib.Lie.Root.Frame

/-!
# The Weyl group acts on the derived algebra of the zero weight space

This file lets the Weyl group of a semisimple subalgebra `𝔰` of a complex Lie algebra `𝔤` act on the
derived algebra of the zero weight space of `𝔤`. Here `𝔤` is `ℂⁿ` with the integer structure
constants `L`, and `F` is a frame of `𝔰`: a Chevalley basis, which fixes a Cartan subalgebra and
root vectors. The zero weight space `J` is the centraliser in `𝔤` of this Cartan subalgebra. We
write `e`, `f` for the vectors of a root and of its negative, and `U = ad f ad e` (`casimirTerm`).
An *inner automorphism* of `𝔰` is a product of automorphisms `exp (ad y)` of `𝔤` with `y ∈ 𝔰` and
`ad y` nilpotent.

Suppose that `(ad e)²` vanishes on `J` for all roots (the hypothesis `small`), as it does if twice a
root is never a weight of `𝔤`. Then the Weyl group acts by Lie algebra automorphisms on
`[E ∩ J, E ∩ J]`, for each subalgebra `E` that `𝔰` normalises, and the reflection in a root acts as
`1 - U` (`Frame.exists_representation`). Indeed Tits' lift
`exp (ad e) exp (-ad f) exp (ad e)` of the reflection acts on `J` as `1 - U`, and these maps satisfy
the relations among the reflections that present the Weyl group. The action is used in
`New.Period.GaloisImage.ShortGrading.CartanCentralizer` to show that `E ∩ J` is commutative under
further hypotheses. The file opens with the fact that a nonzero module on which all coweights have
integer eigenvalues meets `J` (`Frame.exists_mem_centralizer`).
-/

open Matrix ChevalleyLattice Submodule

noncomputable section

namespace LieLattice.Frame

variable {n m : ℕ} {L : LieLattice n} {𝔰 : Submodule ℂ (Fin n → ℂ)} {F : L.Frame ℂ 𝔰 m}
  {i j : Fin m} {x z : Fin n → ℂ} {g : GL (Fin n) ℂ}

-- The zero weight space, the vectors of a root and of its negative, and a coweight as a vector.
local notation "𝐉" => centralizer (cartan F)
local notation "𝐞" => Matrix.col (φ F)
local notation "𝐟" i:max => Matrix.col (φ F) (oppositeRoot (H F) i)
local notation "𝐡" => coweight F

/-! ### Vectors of weight zero -/

/-- The centraliser `J` of the Cartan subalgebra is the zero weight space. -/
theorem mem_centralizer_cartan_iff : z ∈ 𝐉 ↔ ∀ η, z ∈ L.degreePart (𝐡 η) 0 :=
  ⟨fun hz η ↦ mem_degreePart_zero.2 (mem_centralizer_iff.1 hz _ (coweight_mem_cartan η)),
    fun zero ↦ F.cartan_le_of_coroot (V := L.kerAd z) fun _ ↦
      mem_kerAd_comm.1 (mem_degreePart_zero.1 (zero _))⟩

section

variable (F) {S : Submodule ℂ (Fin n → ℂ)} (stable : 𝔰 ≤ S.normalizer)
include stable

/-- If an `𝔰`-submodule `S` of `𝔤` has a weight `β` in the root lattice, written in the basis of
simple roots, then some nonzero vector of `S` has weight zero. -/
theorem exists_mem_centralizer_of_weight {β} (hx : x ∈ S) (ne : x ≠ 0)
    (weight : ∀ ν, x ∈ L.degreePart (𝐡 ν) (β ⬝ᵥ ν)) : ∃ z ∈ S ⊓ 𝐉, z ≠ 0 := by
  -- Remove the simple roots from `β` one by one.
  induction β using (measure fun β : Fin F.H.rank → ℤ ↦ ∑ a, (β a).natAbs).wf.induction
    generalizing x
    with | _ β ih
  obtain rfl | β_ne := eq_or_ne β 0
  · exact ⟨x, ⟨hx, mem_centralizer_cartan_iff.2 (by simpa using weight)⟩, ne⟩
  -- Take the root `j = ∓ α` that shortens `β` and whose coroot is negative on it.
  obtain ⟨a, acute⟩ := F.H.exists_mul_dotProduct_coroot_pos β_ne
  obtain ⟨j, root, negative⟩ :
      ∃ j, F.H.wt j = Pi.single a (-(β a).sign) ∧ β ⬝ᵥ F.H.coroot j < 0 := by
    obtain ⟨pos, pos'⟩ | ⟨neg, neg'⟩ := mul_pos_iff.1 acute
    · exact ⟨F.H.oppositeRoot (F.H.simpleRoot a),
        by simp [Int.sign_eq_one_of_pos pos, Pi.single_neg], by simpa [F.H.coroot_oppositeRoot]⟩
    · exact ⟨_, by simp [Int.sign_eq_neg_one_of_neg neg], neg'⟩
  have a_ne : β a ≠ 0 := left_ne_zero_of_mul acute.ne'
  have shorter : ∑ b, ((F.H.wt j + β) b).natAbs < ∑ b, (β b).natAbs := by
    simp only [root, Pi.add_apply]
    exact Finset.sum_lt_sum (by grind) ⟨a, by grind⟩
  -- By `𝔰𝔩₂`-theory its root vector does not commute with `x`.
  have moves : ⁅F.φ.col j, x⁆ ≠ 0 := fun zero ↦
    ne ((F.isNeutral_coroot (by simp [root, a_ne])).eq_zero_of_neg zero (weight _) negative)
  exact ih _ shorter (stable (F.col_mem_range j) x hx) moves fun ν ↦
    lie_mem_degrees F.col_mem_degreePart (weight ν) (by simp [ChevalleyLattice.degree])

/-- **Modules of the adjoint group have the weight zero.** If all coweights of `𝔰` act with integer
eigenvalues on a nonzero `𝔰`-submodule `S` of `𝔤`, then some nonzero vector of `S` has weight
zero. -/
theorem exists_mem_centralizer (ne : S ≠ ⊥) (integral : ∀ ν, S ≤ L.degrees (𝐡 ν) .univ) :
    ∃ z ∈ S ⊓ 𝐉, z ≠ 0 := by
  -- By Lie's theorem the Cartan subalgebra `𝔠` has a common eigenvector `x ∈ S`, of weight `χ`.
  have cartan := F.isCartanIn
  have closed : F.cartan.IsSubalgebra := fun a ha b hb ↦ cartan.lie_eq_zero ha hb ▸ zero_mem _
  let 𝔠 := closed.toLieSubalgebra
  let S' : LieSubmodule ℂ 𝔠 (Fin n → ℂ) :=
    { S with lie_mem := fun {t x} hx ↦ stable (cartan.le t.2) x hx }
  have : IsLieAbelian 𝔠 := ⟨fun s t ↦ Subtype.ext (cartan.lie_eq_zero s.2 t.2)⟩
  have : Nontrivial S' := Submodule.nontrivial_iff_ne_bot.2 ne
  obtain ⟨χ, _⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable ℂ 𝔠 S'
  obtain ⟨⟨⟨x, hx⟩, weight⟩, x_ne⟩ := exists_ne (0 : LieModule.weightSpace S' χ)
  replace x_ne : x ≠ 0 := by simpa [Subtype.ext_iff] using x_ne
  let h := F.coweight.codRestrict 𝔠 F.coweight_mem_cartan
  have eigen (ν) : ⁅F.coweight ν, x⁆ = χ (h ν) • x :=
    congrArg Subtype.val ((LieModule.mem_weightSpace _ _).1 weight (h ν))
  -- The values `β a` of `χ` at the fundamental coweights are integers, so `x` has the weight `β`.
  have integer (a) : ∃ k : ℤ, χ (h (Pi.single a 1)) = k :=
    exists_eq_intCast_of_mem_degrees (integral _ hx) x_ne (eigen _)
  choose β value using integer
  refine F.exists_mem_centralizer_of_weight (β := β) stable hx x_ne fun ν ↦ mem_degreePart.2 ?_
  have expand : h ν = ∑ a, ν a • h (Pi.single a 1) := by
    simp only [← map_zsmul, ← map_sum, ← pi_eq_sum_univ' ν]
  simp [eigen, expand, value, dotProduct, mul_comm]

end

/-! ### The Casimir terms -/

variable (F i) in
/-- The Casimir term of a root: the map `U = ad f ad e` on `𝔤`, for the vectors `e`, `f` of the root
and of its negative. It is, up to a factor, a term of the Casimir operator of `𝔰`. On the Cartan
subalgebra, `1 - U` is the reflection in the root. -/
def casimirTerm : Module.End ℂ (Fin n → ℂ) := LieAlgebra.ad ℂ _ (𝐟 i) * LieAlgebra.ad ℂ _ (𝐞 i)

local notation "𝐔" => casimirTerm F

theorem casimirTerm_apply : 𝐔 i z = ⁅𝐟 i, ⁅𝐞 i, z⁆⁆ := rfl

/-- On the coweights, `1 - U` is the reflection in the root. -/
theorem sub_casimirTerm_coweight (η) : 𝐡 η - 𝐔 i (𝐡 η) = 𝐡 (F.H.reflection i η) := by
  rw [casimirTerm_apply, ← lie_skew (𝐞 i), coweight_lie_col, lie_neg, lie_smul, ← smul_neg,
    lie_skew]
  simp [reflection_apply, col_lie_opposite, Int.cast_smul_eq_zsmul, -zsmul_eq_mul]

/-- A vector of `𝔰` on which each coweight acts by the weight `β` is a combination of the basis
vectors of weight `β`. -/
theorem mem_of_weight {β} {V : Submodule ℂ (Fin n → ℂ)} (mem : x ∈ 𝔰)
    (weight : ∀ η, x ∈ L.degreePart (𝐡 η) (β ⬝ᵥ η)) (basis : ∀ i, F.H.wt i = β → 𝐞 i ∈ V) :
    x ∈ V := by
  obtain ⟨a, rfl : F.φ *ᵥ a = x⟩ := F.range_eq.ge mem
  -- A basis vector that occurs in `x` has the degree `⟨β, η⟩` for all `η`, so the weight `β`.
  refine mulVec_mem_of_col_mem fun i ne ↦ basis i (dotProduct_eq _ _ fun η ↦ ?_)
  exact by_contra (ne <| mulVec_mem_degrees_iff.1 (weight η) i ·)

/-- If `x` has the eigenvalue `d` under the coroot `[e, f]`, and `[e, x] = 0`, then
`[e, [f, x]] = d x`. -/
theorem col_lie_opposite_lie {d} (hx : x ∈ L.degreePart (𝐡 (F.H.coroot i)) d)
    (kills : ⁅𝐞 i, x⁆ = 0) :
    ⁅𝐞 i, ⁅𝐟 i, x⁆⁆ = (d : ℂ) • x := by
  simp [leibniz_lie (𝐞 i), col_lie_opposite, kills, mem_degreePart.1 hx]

section

variable {w : F.H.weylGroup} (hg : g ∈ L.elementaryGroup 𝔰)
  (induces : ∀ η, g.1 *ᵥ F.coweight η = F.coweight (w η)) (root : F.H.wt j ≠ 0)
include hg induces root

/-- An inner automorphism `g` of `𝔰` that acts on the coweights as the element `w` of the Weyl group
sends the vector of a root `j` to a multiple of the vector of the root `w • j`. -/
theorem exists_smul_col_eq_mulVec : ∃ a : ℂ, a • 𝐞 (w • j) = g.1 *ᵥ 𝐞 j := by
  have mem : g.1 *ᵥ 𝐞 j ∈ 𝔰 :=
    mulVec_mem_of_mem_elementaryGroup F.isSemisimpleSubalgebra.ad_mem hg _ (col_mem_range j)
  have weight (η) : g.1 *ᵥ 𝐞 j ∈ L.degreePart (𝐡 (w η)) (F.H.degree (w η) (w • j)) := by
    rw [← induces, degree_apply_smul]
    exact (elementaryGroup_le_autGroup hg).mulVec_mem_degrees col_mem_degreePart
  have line (i) (eq : F.H.wt i = F.H.wt (w • j)) : 𝐞 i ∈ ℂ ∙ 𝐞 (w • j) := by
    simp [F.H.eq_of_wt_eq _ i eq.symm (by simpa)]
  exact mem_span_singleton.1 (mem_of_weight mem (w.1.surjective.forall.2 weight) line)

/-- An inner automorphism `g` of `𝔰` that acts on the coweights as the element `w` of the Weyl group
conjugates the map `ad f ad e` of a root `j` to that of the root `w • j`. -/
theorem mulVec_casimirTerm_of_induces : g.1 *ᵥ 𝐔 j z = 𝐔 (w • j) (g.1 *ᵥ z) := by
  -- It multiplies the root vectors by numbers `a`, `b`, and `b a = 1` as `[e, f]` is the coroot.
  have hom := (elementaryGroup_le_autGroup hg).mulVec_lie
  obtain ⟨a, ha⟩ := exists_smul_col_eq_mulVec hg induces root
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b • 𝐟 (w • j) = g.1 *ᵥ 𝐟 j :=
    smul_oppositeRoot w j ▸ exists_smul_col_eq_mulVec hg induces (by simpa)
  have bracket : (b * a) • 𝐡 (F.H.coroot (w • j)) = (1 : ℂ) • 𝐡 (F.H.coroot (w • j)) := by
    simpa [← ha, ← hb, col_lie_opposite, induces, smul_smul] using (hom (𝐞 j) (𝐟 j)).symm
  have one : b * a = 1 := smul_left_injective ℂ
    ((map_ne_zero_iff _ F.coweight_injective).2 (coroot_ne_zero (by simpa))) bracket
  rw [casimirTerm_apply, hom, hom, ← ha, ← hb, smul_lie, smul_lie, lie_smul, smul_smul, one,
    one_smul, casimirTerm_apply]

end

variable (small : ∀ i, F.H.wt i ≠ 0 → ∀ z ∈ F.cartan.centralizer, ⁅F.φ.col i, ⁅F.φ.col i, z⁆⁆ = 0)

section

variable (hz : z ∈ F.cartan.centralizer)
include hz

/-- For `z ∈ J` the vector `[e, z]` has the weight of `e`: each coweight acts on both by the same
integer. -/
theorem col_lie_mem (i η) : ⁅𝐞 i, z⁆ ∈ L.degreePart (𝐡 η) (F.H.degree η i) :=
  lie_mem_degrees col_mem_degreePart (mem_centralizer_cartan_iff.1 hz η)

/-- On `J` the maps `ad e` and `ad f` commute, as the coroot `[e, f]` acts as zero. -/
theorem casimirTerm_eq : 𝐔 i z = ⁅𝐞 i, ⁅𝐟 i, z⁆⁆ := by
  simp [casimirTerm_apply, leibniz_lie (𝐞 i), col_lie_opposite,
    mem_centralizer_iff.1 hz _ (coweight_mem_cartan _)]

/-- A basis vector of weight zero lies in the Cartan subalgebra, so it commutes with `J`. -/
theorem col_lie_eq_zero_of_wt (zero : F.H.wt i = 0) : ⁅𝐞 i, z⁆ = 0 :=
  mem_centralizer_iff.1 hz _ (col_mem_cartan_iff.2 zero)

/-- The map `U = ad f ad e` sends `J` into itself. -/
theorem casimirTerm_mem (i) : 𝐔 i z ∈ 𝐉 :=
  mem_centralizer_cartan_iff.2 fun η ↦ lie_mem_degrees col_mem_degreePart (col_lie_mem hz i η)

include small in
/-- If `(ad e)²` vanishes on `J` for all roots, then `ad e ad f ad e = 2 ad e` on `J`. -/
theorem col_lie_casimirTerm (i) : ⁅𝐞 i, 𝐔 i z⁆ = (2 : ℂ) • ⁅𝐞 i, z⁆ := by
  obtain zero | root := eq_or_ne (F.H.wt i) 0
  · simp [casimirTerm_apply, col_lie_eq_zero_of_wt hz zero]
  · simpa [degree_coroot_self root] using!
      col_lie_opposite_lie (col_lie_mem hz i _) (small i root z hz)

end

include small

/-- **Tits' lift of a reflection.** Let `(ad e)²` vanish on the zero weight space `J` for all root
vectors `e`. Then the map `1 - ad f ad e` of a root agrees on `J` with an inner automorphism of `𝔰`;
the proof takes `exp (ad e) exp (-ad f) exp (ad e)`. If the index `i` has weight zero, the map is
the identity on `J`. -/
theorem exists_mulVec_eq_sub_casimirTerm (i) :
    ∃ g ∈ L.elementaryGroup 𝔰, ∀ z ∈ 𝐉, g.1 *ᵥ z = z - 𝐔 i z := by
  obtain zero | root := eq_or_ne (F.H.wt i) 0
  · exact ⟨1, one_mem _, fun z hz ↦ by
      simp [casimirTerm_apply, col_lie_eq_zero_of_wt hz zero]⟩
  refine ⟨L.expAdUnit (𝐞 i) * L.expAdUnit (-𝐟 i) * L.expAdUnit (𝐞 i),
    by apply_rules [mul_mem, expAdUnit_mem_elementaryGroup, neg_mem, col_mem_range], fun z hz ↦ ?_⟩
  have nilpotent {k} (root : F.H.wt k ≠ 0) : L.ad ℂ (𝐞 k) ^ n = 0 :=
    (F.isNeutral_coroot root).ad_pow_eq_zero
  -- Every root vector `e` has `(ad e)² z = 0` and `[e, U z] = 2 [e, z]`. So has `f`, with the same
  -- `U`, since `ad e` and `ad f` commute on `J`.
  have opposite : F.H.wt (F.H.oppositeRoot i) ≠ 0 := by simpa
  have same : 𝐔 (F.H.oppositeRoot i) z = 𝐔 i z := by
    rw [casimirTerm_eq hz, oppositeRoot_involutive, casimirTerm_apply]
  have raise : ⁅𝐞 i, 𝐔 i z⁆ = (2 : ℂ) • ⁅𝐞 i, z⁆ := col_lie_casimirTerm small hz i
  have lower : ⁅𝐟 i, 𝐔 i z⁆ = (2 : ℂ) • ⁅𝐟 i, z⁆ := same ▸ col_lie_casimirTerm small hz _
  exact expAdUnit_mul_mul_mulVec (by simp [Nat.factorial_ne_zero]) (by simp) (nilpotent root)
    (nilpotent opposite) rfl
    (top := small i root z hz) raise (bottom := small _ opposite z hz) lower

/-- **The Weyl group acts on the derived algebra of the zero weight space.** Let `J` be the
centraliser of the Cartan subalgebra, let `(ad e)²` vanish on `J` for all roots, and let `𝔰`
normalise the subalgebra `E`. Then the Weyl group has a representation on `K = [E ∩ J, E ∩ J]` that
preserves the bracket, in which the reflection in a root with the vectors `e`, `f` acts as
`1 - ad f ad e`. -/
theorem exists_representation {E : Submodule ℂ (Fin n → ℂ)} (hE : E.IsSubalgebra)
    (normal : 𝔰 ≤ E.normalizer) {K : LieSubalgebra ℂ (Fin n → ℂ)}
    (eq : K.toSubmodule = ⁅E ⊓ 𝐉, E ⊓ 𝐉⁆) :
    ∃ ρ : Representation ℂ F.H.weylGroup K, (∀ w x y, ρ w ⁅x, y⁆ = ⁅ρ w x, ρ w y⁆) ∧
      ∀ i z, (1 - ρ (F.H.reflection i)) z = 𝐔 i z.1 := by
  -- The lifts `g i` map `E ∩ J` and `K` into themselves. Let `σ i` be their restrictions to `K`.
  choose g hg acts using exists_mulVec_eq_sub_casimirTerm small
  have hom (i) := (elementaryGroup_le_autGroup (hg i)).mulVec_lie
  have mem (z : K) : z.1 ∈ 𝐉 := (lie_le_iff.2 (hE.inf isSubalgebra_centralizer) (eq.le z.2)).2
  have keeps (i) {z} (hz : z ∈ E ⊓ 𝐉) : (g i).1 *ᵥ z ∈ E ⊓ 𝐉 :=
    ⟨mulVec_mem_of_mem_elementaryGroup normal (hg i) z hz.1,
      acts i z hz.2 ▸ sub_mem hz.2 (casimirTerm_mem hz.2 i)⟩
  have maps (i) : K.toSubmodule ≤ K.toSubmodule.comap (g i).1.mulVecLin :=
    eq ▸ lie_le_iff.2 fun a ha b hb ↦ by simpa [hom] using lie_mem_lie (keeps i ha) (keeps i hb)
  let σ (i) : Module.End ℂ K := (g i).1.mulVecLin.restrict (maps i)
  have coe (i z) : σ i z = z.1 - 𝐔 i z.1 := acts i _ (mem z)
  -- They satisfy the relations of the reflections: `U² = 2 U`, and `g i` permutes the maps `U`.
  have involution (i) : σ i * σ i = 1 := LinearMap.ext fun z ↦ Subtype.ext <| by
    simp [coe, casimirTerm_apply (z := 𝐔 i _), col_lie_casimirTerm small (mem z),
      ← casimirTerm_apply, two_smul]
  have conj (i) {j} (root : F.H.wt j ≠ 0) : σ (F.H.reflection i • j) * σ i = σ i * σ j := by
    have induces (η) : (g i).1 *ᵥ 𝐡 η = 𝐡 (F.H.reflection i η) := by
      rw [acts i _ (isCartanIn.le_centralizer (coweight_mem_cartan η)), sub_casimirTerm_coweight]
    exact LinearMap.ext fun z ↦ Subtype.ext <|
      calc _ = (g i).1 *ᵥ z.1 - 𝐔 (F.H.reflection i • j) ((g i).1 *ᵥ z.1) := coe _ (σ i z)
        _ = (g i).1 *ᵥ (σ j z).1 := by
          rw [coe, mulVec_sub, mulVec_casimirTerm_of_induces (hg i) induces root]
  -- So they define an action, by products of automorphisms.
  obtain ⟨ρ, lifts⟩ := IsReflectionFamily.exists_monoidHom ⟨involution, conj⟩
  refine ⟨ρ, fun w x y ↦ ?_, fun i z ↦ ?_⟩
  · refine reflection_induction (mem_reflectionGroup_univ w) (by simp) fun w _ i _ root ih ↦ ?_
    simp only [map_mul, mul_apply_eq_comp, ih, lifts i root]
    exact Subtype.ext (hom ..)
  · obtain zero | root := eq_or_ne (F.H.wt i) 0
    · simp [reflection_eq_one zero, casimirTerm_apply, col_lie_eq_zero_of_wt (mem z) zero]
    · simp [lifts i root, coe]

end LieLattice.Frame
