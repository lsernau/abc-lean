import Lib.Chevalley.Group.CocharacterConjugacy
import Lib.Chevalley.Hodge.Faithful

/-!
# The structure group of a short grading

This file gives a criterion for a linear automorphism of the tangent space of a flag variety to
come from the Levi subgroup. Let `𝔤` be a split semisimple Lie algebra over a field of
characteristic zero, graded as `𝔤₋₁ + 𝔤₀ + 𝔤₁` by a minuscule cocharacter `μ`
(`MinusculeChevalleyLattice`). The Levi subgroup, of the automorphisms that preserve the grading,
acts on the tangent space `𝔤₋₁` as its structure group. We call `𝔤₀` the *even* part and `[μ, 𝔤] =
𝔤₋₁ + 𝔤₁` the *odd* part. A *graded isometry* is a linear automorphism of `𝔤` that preserves the
grading and the Killing form.

Main result (`exists_mem_levi_of_normalizes`): if `μ` vanishes on no simple factor, a graded
isometry that normalises the action of `𝔤₀` on the odd part agrees on `𝔤₋₁` with an element of the
Levi subgroup. The idea is that this action and the Killing form determine the brackets of odd
vectors. Moreover each linear automorphism of `𝔤₋₁` extends to a graded isometry, by duality on `𝔤₁`
(`exists_mem_gradedIsometryGroup`). Away from small primes, the extension is integral on the odd
part if the automorphism and its inverse are integral (`exists_map_eq_mul_ad`).
`New.Period.Crystalline.Extension` uses these results over `ℚ_p`.

Reference: Tanaka, On the equivalence problems associated with a certain class of homogeneous
spaces, 1965 (see Ochiai, Geometry associated with semisimple flat homogeneous spaces, 1970, §1);
Kobayashi–Nagano, 1964.
-/

open Matrix LieLattice ChevalleyLattice

namespace MinusculeChevalleyLattice

variable {n d : ℕ} {H : MinusculeChevalleyLattice n d} {R F : Type} [CommRing R] [Field F]
  (good : H.IsLargeCharacteristic R)

local notation "μ" => coweight (toChevalleyLattice H) F (MinusculeChevalleyLattice.μ H)
local notation "D" => ad (toLieLattice (toChevalleyLattice H)) F μ

variable (H) in
/-- Each vector is the sum of an odd vector `[μ, y]` and an even vector `w`. -/
theorem exists_eq_lie_add (x : Fin n → F) : ∃ y w, ⁅μ, w⁆ = 0 ∧ x = ⁅μ, y⁆ + w :=
  ⟨⁅μ, x⁆, x - ⁅μ, ⁅μ, x⁆⁆, by simp [lie_lie_lie_coweight], by simp⟩

variable [CharZero F]

/-- Let the invertible matrix `g` fix `μ`, satisfy `g [w, x] = [g w, g x]` for all `w` in `𝔤₀` and
all `x`, and preserve the Killing form on the odd part `[μ, 𝔤]`. Then `g` lies in the Levi subgroup;
in particular it preserves all brackets. -/
theorem mem_levi_of_mulVec_lie_eq {g : GL (Fin n) F} (fixes : g.1 *ᵥ μ = μ)
    (hom : ∀ {w}, ⁅μ, w⁆ = 0 → ∀ x, g.1 *ᵥ ⁅w, x⁆ = ⁅g.1 *ᵥ w, g.1 *ᵥ x⁆)
    (isometry : ∀ x y, (g.1 *ᵥ ⁅μ, x⁆) ⬝ᵥ H.killing F *ᵥ g.1 *ᵥ ⁅μ, y⁆ =
      ⁅μ, x⁆ ⬝ᵥ H.killing F *ᵥ ⁅μ, y⁆) : g ∈ H.levi F H.μ := by
  -- On `𝔤₀` the Killing form is a trace of conjugate operators.
  have graded (x) : g.1 *ᵥ ⁅μ, x⁆ = ⁅μ, g.1 *ᵥ x⁆ := by rw [hom (lie_self μ), fixes]
  have trace {u w} (hu : ⁅μ, u⁆ = 0) (hw : ⁅μ, w⁆ = 0) :
      (g.1 *ᵥ u) ⬝ᵥ H.killing F *ᵥ g.1 *ᵥ w = u ⬝ᵥ H.killing F *ᵥ w := by
    have conj {w} (hw : ⁅μ, w⁆ = 0) : SemiconjBy g.1 (H.ad F w) (H.ad F (g.1 *ᵥ w)) :=
      ext_iff_mulVec.2 (by simp [← mulVec_mulVec, hom hw])
    simp only [dotProduct_killing_mulVec_eq_trace]
    exact ((conj hu).mul_right (conj hw)).trace_eq g.isUnit
  -- The bracket of two odd vectors is even, so it is determined by its products with even vectors.
  have odd (x y) : g.1 *ᵥ ⁅⁅μ, x⁆, ⁅μ, y⁆⁆ = ⁅g.1 *ᵥ ⁅μ, x⁆, g.1 *ᵥ ⁅μ, y⁆⁆ := by
    refine eq_of_forall_killing_eq (H.isKilling.isUnit_killing F) <|
      (mulVec_surjective_iff_isUnit.2 g.isUnit).forall.2 fun z ↦ ?_
    -- Pair both sides, which are even, with `g ([μ, z] + w)`. The odd summand contributes zero.
    obtain ⟨z, w, hw, rfl⟩ := H.exists_eq_lie_add z
    have pairing {u} (hu : ⁅μ, u⁆ = 0) :
        (g.1 *ᵥ (⁅μ, z⁆ + w)) ⬝ᵥ H.killing F *ᵥ u = (g.1 *ᵥ w) ⬝ᵥ H.killing F *ᵥ u := by
      simp [mulVec_add, graded, lie_dotProduct_killing, hu, -mulVec_mulVec]
    have swap : ⁅w, ⁅μ, x⁆⁆ = ⁅μ, ⁅w, x⁆⁆ := by simp [leibniz_lie μ w, hw]
    rw [pairing (by rw [← graded, lie_lie_lie_eq_zero, mulVec_zero]),
      pairing (by rw [graded, graded, lie_lie_lie_eq_zero])]
    calc (g.1 *ᵥ w) ⬝ᵥ H.killing F *ᵥ g.1 *ᵥ ⁅⁅μ, x⁆, ⁅μ, y⁆⁆
        = ⁅w, ⁅μ, x⁆⁆ ⬝ᵥ H.killing F *ᵥ ⁅μ, y⁆ := by
          rw [trace hw (lie_lie_lie_eq_zero x y), killing_assoc]
      _ = (g.1 *ᵥ ⁅w, ⁅μ, x⁆⁆) ⬝ᵥ H.killing F *ᵥ g.1 *ᵥ ⁅μ, y⁆ := by rw [swap, isometry]
      _ = (g.1 *ᵥ w) ⬝ᵥ H.killing F *ᵥ ⁅g.1 *ᵥ ⁅μ, x⁆, g.1 *ᵥ ⁅μ, y⁆⁆ := by
          rw [hom hw, killing_assoc]
  -- Split both vectors into odd and even parts.
  refine mem_levi_iff.2 ⟨isHom_iff_mulVec.2 fun x y ↦ ?_, fixes⟩
  obtain ⟨x, u, hu, rfl⟩ := H.exists_eq_lie_add x
  obtain ⟨y, w, hw, rfl⟩ := H.exists_eq_lie_add y
  have mixed : g.1 *ᵥ ⁅⁅μ, x⁆, w⁆ = ⁅g.1 *ᵥ ⁅μ, x⁆, g.1 *ᵥ w⁆ := by
    rw [← lie_skew, mulVec_neg, hom hw, lie_skew]
  simp only [add_lie, lie_add (_ : Fin n → F) ⁅μ, y⁆, mulVec_add, hom hu, odd, mixed, lie_add]

variable (H F) in
/-- The group of graded isometries: the invertible matrices that commute with `ad μ` and preserve
the Killing form. They need not preserve the bracket. In characteristic zero the group is
`GL(𝔤₋₁) × O(𝔤₀)`; it serves to extend linear automorphisms of `𝔤₋₁` to `𝔤`. -/
def gradedIsometryGroup : Subgroup (GL (Fin n) F) where
  carrier := {A | Commute D A ∧ A.1ᵀ * H.killing F * A.1 = H.killing F}
  mul_mem' {A A'} hA hA' := ⟨hA.1.mul_right hA'.1, by
    simpa [mul_assoc] using congr(A'.1ᵀ * $(hA.2) * A'.1).trans hA'.2⟩
  one_mem' := by simp
  inv_mem' {A} hA := ⟨hA.1.units_inv_right, by
    simpa [← mul_assoc, ← transpose_mul, -coe_units_inv] using congr(A⁻¹.1ᵀ * $(hA.2) * A⁻¹.1).symm⟩

theorem levi_le_gradedIsometryGroup : H.levi F H.μ ≤ H.gradedIsometryGroup F := fun g hg ↦
  ⟨by simpa only [(mem_levi_iff.1 hg).2] using! (hg.1 μ).symm,
    hg.1.transpose_mul_killing_mul g.isUnit⟩

/-- Each linear automorphism `a` of the tangent space `𝔤₋₁` extends to a graded isometry: `a` is its
tangent block, the square submatrix on the roots of degree `-1`. -/
theorem exists_mem_gradedIsometryGroup {a : Matrix (Fin d) (Fin d) F} (unit : IsUnit a) :
    ∃ A ∈ H.gradedIsometryGroup F, H.tangentBlock A.1 = a := by
  -- The columns of `S` are the basis of `𝔤₋₁`, and those of `B⁻¹ S` are the dual basis of `𝔤₁`.
  have := unit.invertible
  have := (H.isKilling.isUnit_killing F).invertible
  set B := H.killing F
  let S : Matrix (Fin n) (Fin d) F := submatrix 1 id H.tangentRoot
  have block (M : Matrix (Fin n) (Fin n) F) : Sᵀ * M * S = H.tangentBlock M :=
    Matrix.ext (by simp [S, Matrix.mul_apply, Matrix.one_apply])
  have basis : Sᵀ * S = 1 := by simpa using (block 1).trans tangentBlock_one
  have lower : D * S = -S := Matrix.ext fun i j ↦ by
    by_cases eq : i = H.tangentRoot j <;> simp [S, ad_coweight, Matrix.one_apply, eq]
  have lower' : Sᵀ * D = -Sᵀ := by simpa [ad_coweight] using congr($lowerᵀ)
  -- As `B` and `B⁻¹` anticommute with `ad μ`, both subspaces are isotropic.
  have skew : D * B = -(B * D) := by simpa [ad_coweight] using H.transpose_ad_mul_killing μ
  have skew' : D * B⁻¹ = -(B⁻¹ * D) := by
    simpa [mul_assoc, neg_eq_iff_eq_neg] using congr(B⁻¹ * $skew * B⁻¹).symm
  have isotropic {C : Matrix (Fin n) (Fin n) F} (skew : D * C = -(C * D)) {k}
      (X : Matrix (Fin d) (Fin k) F) : Sᵀ * (C * (S * X)) = 0 := by
    have zero : H.tangentBlock C = 0 := Matrix.ext fun i j ↦ by
      simpa [ad_coweight, neg_eq_self] using congrFun₂ skew (H.tangentRoot i) (H.tangentRoot j)
    simp [← Matrix.mul_assoc, block, zero]
  -- Let `A` be `a` on `𝔤₋₁`, the identity on `𝔤₀`, and the inverse transpose of `a` on `𝔤₁`. Its
  -- properties follow by multiplying out.
  let A := 1 + S * (a - 1) * Sᵀ + B⁻¹ * S * (aᵀ⁻¹ - 1) * Sᵀ * B
  have isometry : Aᵀ * B * A = B := by
    simp [A, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      transpose_nonsing_inv, show Bᵀ = B from H.isSymm_killing, isotropic, skew, skew',
      ← Matrix.mul_assoc Sᵀ S, basis]
    abel
  have graded : D * A = A * D := by
    simp [A, mul_add, add_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D, ← Matrix.mul_assoc Sᵀ D,
      lower, lower', skew', neg_eq_iff_eq_neg.1 skew.symm]
  have unit : IsUnit A := isUnit_of_mul_isUnit_right (isometry ▸ isUnit_of_invertible B)
  refine ⟨unit.unit, ⟨graded, isometry⟩, ?_⟩
  simp [← block, A, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, isotropic skew',
    ← Matrix.mul_assoc Sᵀ S, basis]

include good in
/-- Let `R` have large characteristic (every positive integer up to `characteristicBound` is a
unit), and let `f : R → F` be a ring homomorphism. If the block on `𝔤₋₁` of a graded isometry `A`
comes from `GL_d(R)`, then `A` is integral on the odd part `𝔤₋₁ + 𝔤₁`, the image of `D = ad μ`: the
matrix `A D` comes from a matrix over `R`. -/
theorem exists_map_eq_mul_ad (f : R →+* F) {A} (hA : A ∈ H.gradedIsometryGroup F)
    {u : GL (Fin d) R} (block : H.tangentBlock A.1 = u.1.map f) :
    ∃ Y : Matrix _ _ R, Y.map f = A.1 * D := by
  -- The rows and columns of degree `-1` of `A` and `A⁻¹` have entries from `u`, `u⁻¹` or zero.
  have tangent {C} (hC : C ∈ H.gradedIsometryGroup F) {v : Matrix _ _ R}
      (block : H.tangentBlock C.1 = v.map f) {i j}
      (minus : H.degree H.μ i = -1 ∨ H.degree H.μ j = -1) : C i j ∈ f.range := by
    by_cases same : H.degree H.μ i = H.degree H.μ j
    · obtain ⟨⟨a, rfl⟩, b, rfl⟩ : i ∈ Set.range H.tangentRoot ∧ j ∈ Set.range H.tangentRoot := by
        grind [mem_range_tangentRoot]
      exact ⟨v a b, congrFun₂ block.symm a b⟩
    · simp [apply_eq_zero_of_degree_ne hC.1 same]
  have product : H.tangentBlock (A.1 * A⁻¹.1) = H.tangentBlock A.1 * H.tangentBlock A⁻¹.1 :=
    tangentBlock_mul_left (fun i j lt ↦ apply_eq_zero_of_degree_ne hA.1 lt.ne) _
  have inverse : u⁻¹.1.map f = H.tangentBlock A⁻¹.1 :=
    (u.map f).inv_eq_of_mul_eq_one_right (by simpa [block, -coe_units_inv] using! product.symm)
  -- As `A` is the adjoint of `A⁻¹` for the Killing form, each column of degree `1` of `A` is a
  -- combination of these rows of `A⁻¹`.
  have adjoint : A.1 = (H.killing R)⁻¹.map f * (A⁻¹.1ᵀ * (H.killing R).map f) :=
    (good.inv_eq_adjoint f (inv_mem hA).2).trans (mul_assoc ..)
  have dual (i) {j} (one : H.degree H.μ j = 1) : A i j ∈ f.range := by
    simp only [congrFun₂ adjoint i j, Matrix.mul_apply, map_apply, transpose_apply]
    refine sum_mem fun r _ ↦ mul_mem (f.mem_range_self _) (sum_mem fun k _ ↦ ?_)
    obtain minus | pos : H.degree H.μ k = -1 ∨ 0 < H.degree H.μ k + H.degree H.μ j := by
      grind [H.degree_cases k]
    · exact mul_mem (tangent (inv_mem hA) inverse.symm (.inl minus)) (f.mem_range_self _)
    · simp [killing_eq_zero_of_pos pos]
  have entries (i j) : (A.1 * D) i j ∈ f.range := by
    obtain minus | zero | one := H.degree_cases j
    · simpa [ad_coweight, minus] using tangent hA block (.inr minus)
    · simp [ad_coweight, zero]
    · simpa [ad_coweight, one] using dual i one
  choose Y hY using entries
  exact ⟨of Y, Matrix.ext hY⟩

/-- Suppose that `μ` vanishes on no simple factor, and put `D = ad μ`, whose image is the odd part.
Let the graded isometry `A` conjugate `ad w`, on the odd part, to some `ad w'`, for each `w` in
`𝔤₀`. Then `A` agrees on `𝔤₋₁` with an element of the Levi subgroup. -/
theorem exists_mem_levi_of_normalizes (noncompact : H.compactPart F H.μ = ⊥) {A}
    (hA : A ∈ H.gradedIsometryGroup F)
    (normalizes : ∀ w, ⁅μ, w⁆ = 0 → ∃ w', H.ad F w' * (A.1 * D) = A.1 * D * H.ad F w) :
    ∃ g ∈ H.levi F H.μ, H.tangentBlock g.1 = H.tangentBlock A.1 := by
  have faithful (z) (zero : H.ad F z * D = 0) : z = 0 :=
    noncompact.le (mem_compactPart_iff_ad_mul.2 zero)
  -- Let `B = A D`. A vector is determined by its action on the image of `B`, the odd part.
  set B := A.1 * D with hB
  have ext {z z'} (eq : H.ad F z * B = H.ad F z' * B) : z = z' := by
    have zero : H.ad F (z - z') * D * A = 0 := by
      rw [mul_assoc, hA.1, map_sub, sub_mul, eq, sub_self]
    exact sub_eq_zero.1 (faithful _ (A.mul_left_eq_zero.1 zero))
  -- A left inverse `r` of this action gives a linear map `Φ` with `Φ w = w'` for even `w`.
  obtain ⟨r, hr⟩ := (LinearMap.mulRight F B ∘ₗ H.ad F).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 fun _ _ ↦ ext)
  let Φ := (r ∘ₗ .mulLeft F B ∘ₗ H.ad F).toMatrix'
  have conj {w} (hw : ⁅μ, w⁆ = 0) : SemiconjBy B (H.ad F w) (H.ad F (Φ *ᵥ w)) := by
    obtain ⟨w', eq⟩ := normalizes w hw
    have value : Φ *ᵥ w = w' := by simpa [Φ, ← eq] using congr($hr w')
    exact value ▸ eq.symm
  -- Let `G` be `A` on the odd part, the image of the projector `D D`, and `Φ` on `𝔤₀`.
  obtain ⟨G, odd, even⟩ : ∃ G, G * D = B ∧ ∀ {w}, ⁅μ, w⁆ = 0 →
      SemiconjBy B (H.ad F w) (H.ad F (G *ᵥ w)) := by
    have cube : D * (D * D) = D :=
      ext_iff_mulVec.2 (by simp [← mulVec_mulVec, lie_lie_lie_coweight])
    refine ⟨B * D + Φ * (1 - D * D), by simp [hB, add_mul, sub_mul, mul_assoc, cube], fun hw ↦ ?_⟩
    simpa [add_mulVec, sub_mulVec, ← mulVec_mulVec, hw] using conj hw
  -- It preserves the brackets of an even `w` with odd vectors `D y` and with even vectors `u`.
  have hom {w} (hw : ⁅μ, w⁆ = 0) (x) : G *ᵥ ⁅w, x⁆ = ⁅G *ᵥ w, G *ᵥ x⁆ := by
    obtain ⟨y, u, hu, rfl⟩ := H.exists_eq_lie_add x
    have left : G * H.ad F w * D = H.ad F (G *ᵥ w) * G * D := by
      rw [mul_assoc, ← commute_ad_of_lie_eq_zero hw, ← mul_assoc, mul_assoc _ G, odd, even hw]
    have right : G *ᵥ ⁅w, u⁆ = ⁅G *ᵥ w, G *ᵥ u⁆ := by
      have bracket : SemiconjBy B (H.ad F ⁅w, u⁆) (H.ad F ⁅G *ᵥ w, G *ᵥ u⁆) := by
        simpa only [ad_lie] using
          ((even hw).mul_right (even hu)).sub_right ((even hu).mul_right (even hw))
      exact ext ((even (by simp [leibniz_lie μ, hw, hu])).eq.symm.trans bracket)
    simpa [mulVec_add, ← mulVec_mulVec, right] using congr($left *ᵥ y)
  -- It fixes `μ` and is injective.
  have fixes : G *ᵥ μ = μ := ext (by rw [← even (lie_self μ), hB, ← mul_assoc, hA.1])
  have image (x) : G *ᵥ ⁅μ, x⁆ = A.1 *ᵥ ⁅μ, x⁆ := by simp only [← ad_mulVec, mulVec_mulVec, odd, hB]
  have injective (x) (zero : G *ᵥ x = 0) : x = 0 := by
    have hx : ⁅μ, x⁆ = 0 :=
      mulVec_injective_of_isUnit A.isUnit (by simp [← image, hom (lie_self μ), zero])
    have action : A * (H.ad F x * D) = 0 := by
      rw [← commute_ad_of_lie_eq_zero hx, ← mul_assoc, ← hB, even hx, zero, map_zero, zero_mul]
    exact faithful x (A.mul_right_eq_zero.1 action)
  obtain ⟨g, rfl⟩ :=
    mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero G.mulVecLin).2 injective)
  -- On the odd part it is the isometry `A`. So it lies in the Levi subgroup and agrees with `A`
  -- on `𝔤₋₁`.
  refine ⟨g, mem_levi_of_mulVec_lie_eq fixes hom fun x y ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · simp only [image, ← dotProduct_transpose_mul_mul_mulVec _ A.1, hA.2]
  · simpa [hB, ad_coweight] using congr($odd (H.tangentRoot i) (H.tangentRoot j))

end MinusculeChevalleyLattice
