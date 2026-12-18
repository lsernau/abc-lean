import New.Period.Display.DeRhamPrime.Defs

/-!
# The component at `p` on the compact and on the noncompact factors

Let `T` be the tower of congruence covers of a Shimura variety with the Lie algebra `𝔤`, and `p` a
large prime of good reduction at which `𝔤` splits (`DeRhamPrime`). The *compact factors* of
`𝔤 ⊗ ℚ_p` are the simple factors on which the Hodge cocharacter `μ` vanishes, and `𝔤'` is the sum of
the others. An automorphism of the tower, a *symmetry*, acts on `𝔤 ⊗ ℚ_p` by its component at `p`.
This keeps the conjugacy class of `μ`, so it restricts to `𝔤'` (`hodgeComponent`).

The de Rham bundle sees only `𝔤'`, so the symmetries that serve as `p`-power isogenies are asked to
be integral on the compact factors (`isogenyGroup`). For them a power of `p` that clears the
denominators on `𝔤'` clears them on `𝔤` (`isIntegralUpToPow_of_hodgeComponent`), and they are
transitive on the images of the standard lattice of `𝔤' ⊗ ℚ_p` under the automorphisms that keep the
class of `μ` (`exists_mul_hodgeComponent_mem`). Read by `Display.Points` and the folder
`Crystalline`.
-/

open Matrix LieLattice MinusculeChevalleyLattice AbsoluteValue Subgroup

noncomputable section

namespace HermitianDatum.CongruenceTower.DeRhamPrime

variable {n m : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} [T.GoodReduction v] {e : T.DeRhamPrime v m}
  {ψ : T.Symmetry} {g : e.conjClassStabilizer ℚ_[p]}

local notation "ι" => algebraMap ℤ_[p] ℚ_[p]
local notation "𝐊" => Subring.generalLinear (Fin m) (PadicInt.subring p)
local notation "E" => Matrix.map (proj e) ι
local notation "S" => Matrix.map (incl e) ι

/-! ### Restriction to the noncompact factors -/

variable (e) in
/-- The projection onto the noncompact factors, read over `ℚ_p`. -/
theorem isHodgeProjection_padic :
    e.IsHodgeProjection e.hodge (e.coweight ℚ_[p] e.μ) E S := by
  simpa only [ChevalleyLattice.comp_coweight] using (isHodgeProjection_map_iff
    (FaithfulSMul.algebraMap_injective _ ℚ_[p])).2 e.isHodgeProjection

variable (e) in
/-- The restriction to the noncompact factors of the automorphisms that keep the class of `μ`. -/
abbrev restrict : e.conjClassStabilizer ℚ_[p] →* GL (Fin m) ℚ_[p] :=
  e.isHodgeProjection_padic.restrict e.compactPart_hodge

/-- The restriction of an element of `G(ℤ_p)` to the noncompact factors is integral. -/
theorem restrict_mem_padicIntegralGroup (hg : g.1 ∈ e.padicIntegralGroup p) :
    e.restrict g ∈ e.hodge.padicIntegralGroup p := by
  -- It keeps the class of `μ`, and its entries are those of the product `E g S` of integral
  -- matrices.
  refine (e.isLargeCharacteristic_hodge.mem_padicIntegralGroup_iff
    (e.isHodgeProjection_padic.restrict_mem_conjClassStabilizer _ g)).2 ?_
  rw [IsHodgeProjection.coe_restrict]
  exact mul_apply_mem (mul_apply_mem (fun _ _ ↦ ⟨_, rfl⟩)
    ((e.isLargeCharacteristic.mem_padicIntegralGroup_iff g.2).1 hg)) fun _ _ ↦ ⟨_, rfl⟩

/-- The restriction of `μ(p)⁻¹` to the noncompact factors is `μ(p)⁻¹` again. -/
theorem restrict_stepDown :
    e.restrict ⟨e.stepDown p, e.cocharacter_mem_classStabilizer⟩ = e.hodge.stepDown p :=
  e.isHodgeProjection_padic.restrict_eq_cocharacter _ _ rfl

variable (e) in
/-- The matrices that are integral on the compact factors: the products of an element of `G(ℤ_p)`
and a matrix that fixes the compact factors. -/
abbrev integralOnCompact : Subgroup (GL (Fin n) ℚ_[p]) :=
  e.padicIntegralGroup p ⊔ e.fixingCompact ℚ_[p]

/-- A matrix in `G(ℤ_p) μ(p)` is integral on the compact factors, as `μ(p)` fixes them. -/
theorem mem_integralOnCompact_of_mul_stepDown_mem {a}
    (mem : a * e.stepDown p ∈ e.padicIntegralGroup p) : a ∈ e.integralOnCompact :=
  (mul_mem_cancel_right (mem_sup_right cocharacter_mem_fixingCompact)).1 (mem_sup_left mem)

section

variable (hg : g.1 ∈ e.integralOnCompact)
include hg

/-- Let `g` be integral on the compact factors. If `q` clears the denominators of its restriction to
the noncompact factors, it clears those of `g`. -/
theorem smul_mem_of_restrict {q : ℕ} (mem : q • (e.restrict g).1 ∈ (ι).range.matrix) :
    q • g.1.1 ∈ (ι).range.matrix := by
  -- The first group normalises the second, so `g = k a` with `k` integral and `a` fixing the
  -- compact factors, which are the image of `1 - S E`.
  have h := e.isHodgeProjection_padic
  have normal : e.padicIntegralGroup p ≤ normalizer (e.fixingCompact ℚ_[p]) :=
    padicIntegralGroup_le_conjClassStabilizer.trans (le_normalizer_iff.2 conj_mem_fixingCompact)
  obtain ⟨_, ⟨k, -, rfl⟩, a, fixes, eq : k.map ι * a = g⟩ :=
    (coe_mul_of_left_le_normalizer_right _ _ normal).le hg
  have split : g.1.1 = S * (e.restrict g).1 * E + k.1.map ι * (1 - S * E) := by
    rw [h.mul_restrict, ← h.mul_one_sub e.compactPart_hodge fixes, ← eq]
    simp [mul_sub, Matrix.mul_assoc]
  -- The matrices `S`, `E`, `k` and `q • restrict g` are integral.
  have integral {a b} (A : Matrix (Fin a) (Fin b) ℤ_[p]) (i j) : A.map ι i j ∈ (ι).range := ⟨_, rfl⟩
  rw [split, smul_add, ← Matrix.smul_mul, ← Matrix.mul_smul]
  refine add_mem ?_ (nsmul_mem (mul_mem (integral _) (sub_mem (one_mem _) ?_)) q)
  · exact mul_apply_mem (T := (ι).range) (mul_apply_mem (integral _) mem) (integral _)
  · exact mul_apply_mem (T := (ι).range) (integral _) (integral _)

/-- An automorphism that is integral on the compact factors is integral if its restriction to the
noncompact factors lies in `GL(ℤ_p)`. -/
theorem mem_padicIntegralGroup_of_restrict (mem : e.restrict g ∈ 𝐊) :
    g.1 ∈ e.padicIntegralGroup p := by
  have entries : (e.restrict g).1 ∈ (ι).range.matrix := fun i j ↦ ⟨⟨_, mem.1 i j⟩, rfl⟩
  rw [e.isLargeCharacteristic.mem_padicIntegralGroup_iff g.2]
  simpa using! smul_mem_of_restrict hg (q := 1) (by simpa)

end

/-! ### Symmetries -/

variable (e) in
/-- The component at `p` of a symmetry of the tower (a Hecke map times a deck map), restricted to
the noncompact factors `e.hodge`, which carry the Hodge cocharacter. -/
def hodgeComponent : T.Symmetry →* GL (Fin m) ℚ_[p] :=
  e.restrict.comp (e.localComponent.codRestrict _ e.localComponent_mem_conjClassStabilizer)

theorem hodgeComponent_eq :
    e.hodgeComponent ψ = e.restrict ⟨_, e.localComponent_mem_conjClassStabilizer ψ⟩ := rfl

variable (ψ) in
/-- The component on the noncompact factors keeps the class of `μ`. -/
theorem hodgeComponent_mem_conjClassStabilizer :
    e.hodgeComponent ψ ∈ e.hodge.conjClassStabilizer ℚ_[p] :=
  e.isHodgeProjection_padic.restrict_mem_conjClassStabilizer e.compactPart_hodge _

/-- A symmetry that is integral at `p` is integral on the noncompact factors. -/
theorem hodgeComponent_mem_padicIntegralGroup (hψ : ψ ∈ T.integralGroup p) :
    e.hodgeComponent ψ ∈ e.hodge.padicIntegralGroup p :=
  restrict_mem_padicIntegralGroup (e.localComponent_mem_padicIntegralGroup_iff.2 hψ)

variable (e) in
/-- The symmetries whose component at `p` is integral on the compact factors.
The de Rham bundle involves only the other factors, so bounds on an isogeny need this condition. -/
def isogenyGroup : Subgroup T.Symmetry := e.integralOnCompact.comap e.localComponent

/-- A symmetry that is integral at `p` lies in the isogeny group. -/
theorem integralGroup_le_isogenyGroup : T.integralGroup p ≤ e.isogenyGroup := fun _ hψ ↦
  mem_sup_left (e.localComponent_mem_padicIntegralGroup_iff.2 hψ)

/-- Let `a` be an automorphism of the noncompact factors `𝔤' ⊗ ℚ_p` that keeps the class of `μ`.
Then for some `ψ ∈ isogenyGroup`, with the component `ψ'` on these factors, `a ψ'` is defined over
`ℤ_p` (`padicIntegralGroup`) and centralises `μ` (`levi`). So `ψ'` and `a⁻¹` take the standard
lattice to the same lattice: the isogeny group is transitive on its images. -/
theorem exists_mul_hodgeComponent_mem {a} (ha : a ∈ e.hodge.conjClassStabilizer ℚ_[p]) :
    ∃ ψ ∈ e.isogenyGroup,
      a * e.hodgeComponent ψ ∈ e.hodge.padicIntegralLevi p := by
  -- Extend `a` to `g` by the identity and approximate the inverse of `g` by a component.
  obtain ⟨g, rfl, fixes : g.1 ∈ e.fixingCompact ℚ_[p]⟩ :=
    e.isHodgeProjection_padic.exists_restrict_eq e.compactPart_hodge ha
  obtain ⟨ψ, -, mem : g.1 * e.localComponent ψ ∈ e.padicIntegralLevi p⟩ :=
    e.exists_inv_mul_localComponent_mem_levi (inv_mem g.2)
  refine ⟨ψ, ?_, ?_⟩
  · -- Both `g` and `g ψ` are integral on the compact factors, so `ψ` is.
    exact (e.integralOnCompact.mul_mem_cancel_left (mem_sup_right fixes)).1 (mem_sup_left mem.1)
  · -- The product is the restriction of `g ψ`.
    rw [hodgeComponent_eq, ← map_mul]
    exact ⟨restrict_mem_padicIntegralGroup mem.1,
      (e.isHodgeProjection_padic.restrict_mem_levi_iff ..).2 mem.2⟩

variable (hψ : ψ ∈ e.isogenyGroup)
include hψ

/-- Let `ψ` lie in the isogeny group. If `p ^ N` clears the denominators of its component on the
noncompact factors (`hodgeComponent`) and of the inverse of this matrix, then it clears those of the
whole component at `p` and of its inverse. -/
theorem isIntegralUpToPow_of_hodgeComponent {N}
    (den : (e.hodgeComponent ψ).IsIntegralUpToPow p N ℤ_[p]) :
    (ψ.component p).IsIntegralUpToPow p N ℤ_[p] := by
  -- In the split basis the compact block is integral, and `p ^ N` clears the other block.
  have whole : (e.localComponent ψ).IsIntegralUpToPow p N ℤ_[p] := by
    simp only [GeneralLinearGroup.IsIntegralUpToPow, ← map_inv] at den ⊢
    exact ⟨smul_mem_of_restrict (g := ⟨_, _⟩) hψ den.1,
      smul_mem_of_restrict (g := ⟨_, _⟩) (e.isogenyGroup.inv_mem hψ) den.2⟩
  -- The split basis is integral, so the change of basis adds no denominator.
  have frame : e.splitIso.rationalize.IsIntegralUpToPow p 0 ℤ_[p] :=
    GeneralLinearGroup.isIntegralUpToPow_rationalize
  simpa [SplitFrame.localComponent_apply, mul_assoc] using (frame.inv.mul whole).mul frame

/-- A symmetry in the isogeny group (`isogenyGroup`) is integral at `p` if its component on the
noncompact factors lies in `GL(ℤ_p)`. -/
theorem mem_integralGroup_of_hodgeComponent (mem : e.hodgeComponent ψ ∈ 𝐊) :
    ψ ∈ T.integralGroup p :=
  e.localComponent_mem_padicIntegralGroup_iff.1
    (mem_padicIntegralGroup_of_restrict (g := ⟨_, _⟩) hψ mem)

end HermitianDatum.CongruenceTower.DeRhamPrime
