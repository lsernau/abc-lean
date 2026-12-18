import Lib.Chevalley.Group.Normalizer

/-!
# The Weyl group: lifts, and the action on roots and chambers

This file lifts the Weyl group of a subsystem of roots to the Chevalley group, and deduces that it
is finite and transitive on the Weyl chambers. Here `H` is a split semisimple Lie algebra over `ℤ`
of dimension `n` and rank `l` with a Chevalley basis, and `𝔤 = Rⁿ` is its base change to a ring `R`.
The subsystem consists of the roots in a subgroup `Λ` of the root lattice, and its Weyl group acts
on the cocharacters `ℤˡ`. The ring `R` has *large characteristic* if all positive integers up to a
bound depending on `H` are units in it. An automorphism of `𝔤` *induces* `w` if it normalises the
maximal torus and acts on its cocharacters by `w` (`Induces`).

In large characteristic, the product `exp x exp (-y) exp x` for the `sl₂`-triple of a root induces
the reflection in that root, so a product of such exponentials induces any given element of the Weyl
group (`IsLargeCharacteristic.exists_induces_of_mem_reflectionGroup`). Hence the Weyl group acts on
the roots (`w • i`), has order at most `n!` (`card_weylGroup_le`) and preserves the Killing form,
for which the coroot `α^∨` is then dual to `α` (`two_mul_form_coroot`). It moves any cocharacter
into a closed chamber with a given one (`exists_mem_reflectionGroup_sameSide`), as the reflection in
a wall that separates the two brings them closer. So two cocharacters that no wall separates lie in
the closure of one chamber (`SameSide.exists_isRegular`). The file is used in
`Lib.Chevalley.RootSystem.Coroot`.

Reference: Steinberg, Lectures on Chevalley Groups, 1967; Humphreys, Introduction to Lie Algebras
and Representation Theory, 1972, Thm 10.3; Bourbaki, Lie Groups and Lie Algebras, VI §1.5, VIII
§2.2.
-/

open Matrix

/-- **Tits' lift of a reflection.** Let `2` and `(2 n)!` be units in `R`, and let the `n`-th powers
of `ad e` and `ad f` vanish. Let their squares kill `z`, and let both act on `u = ⁅f, ⁅e, z⁆⁆` as
on `2 z`. For an `sl₂`-triple this holds if `z` has weight zero in a sum of trivial and adjoint
modules. Then `exp e exp (-f) exp e` maps `z` to `z - u`. -/
theorem LieLattice.expAdUnit_mul_mul_mulVec {n : ℕ} {L : LieLattice n} {R : Type} [CommRing R]
    {e f z u : Fin n → R} (unit : IsUnit ((2 * n).factorial : R)) (two : IsUnit (2 : R))
    (he : L.ad R e ^ n = 0) (hf : L.ad R f ^ n = 0) (eq : ⁅f, ⁅e, z⁆⁆ = u)
    (top : ⁅e, ⁅e, z⁆⁆ = 0) (raise : ⁅e, u⁆ = (2 : R) • ⁅e, z⁆)
    (bottom : ⁅f, ⁅f, z⁆⁆ = 0) (lower : ⁅f, u⁆ = (2 : R) • ⁅f, z⁆) :
    (L.expAdUnit e * L.expAdUnit (-f) * L.expAdUnit e).1 *ᵥ z = z - u := by
  -- The series break off, and the factors take `z` to `z + e z`, `z + e z - u` and `z - u`.
  have first : (L.expAdUnit e).1 *ᵥ z = z + ⁅e, z⁆ := by
    simp [expAdUnit_mulVec_of_cube unit he, top]
  have second : (L.expAdUnit (-f)).1 *ᵥ (z + ⁅e, z⁆) = z + ⁅e, z⁆ - u := by
    have nilpotent : L.ad R (-f) ^ n = 0 := by simp [neg_pow (L.ad R f), hf]
    simp [expAdUnit_mulVec_of_cube unit nilpotent, bottom, eq, lower, smul_smul,
      Ring.inverse_mul_cancel _ two, -lie_skew]
    abel
  have third : (L.expAdUnit e).1 *ᵥ (z + ⁅e, z⁆ - u) = z - u := by
    simp [expAdUnit_mulVec_of_cube unit he, top, raise, two_smul, -lie_skew]
    abel
  simp only [Units.val_mul, ← mulVec_mulVec, first, second, third]

namespace ChevalleyLattice

variable {n : ℕ} {H : ChevalleyLattice n} {R : Type} [CommRing R]
  {Λ : AddSubgroup (Fin H.rank → ℤ)} {i : Fin n}

/-! ### Lifts -/

namespace IsLargeCharacteristic

variable (hR : H.IsLargeCharacteristic R)
include hR

/-- In large characteristic, an automorphism that acts on the Cartan subalgebra as the reflection in
a root induces that reflection. -/
theorem induces_reflection_of_mulVec_coweight {g} (hg : g ∈ H.autGroup R)
    (reflects : ∀ ν, g.1 *ᵥ H.coweight R ν = H.coweight R (H.reflection i ν)) :
    H.Induces g (H.reflection i) := by
  refine ⟨hg, hR.degree_eq_of_mulVec_coweight hg (H.reflection i) reflects fun b a ↦ ?_⟩
  -- The entries of the reflection are small, as those of the roots and the Cartan integers are.
  rw [LinearEquiv.coe_coe, ← degree_simpleRoot (ν := H.reflection i _), degree_reflection]
  zify
  grw [abs_sub, abs_mul, abs_degree_coroot_le_three]
  simp only [degree_eq, dotProduct_single, mul_one]
  nlinarith [H.abs_wt_lt_dim i b, H.abs_wt_lt_dim (H.simpleRoot a) b]

/-- **The lift `w_α(a)` of a reflection.** Let `x = a e_α` and `y = b e_{-α}` for a root `α`, where
`a b = 1`. In large characteristic, `exp x exp (-y) exp x` induces the reflection in `α`. -/
theorem induces_reflection (root : H.wt i ≠ 0) {a b : R} (inverse : a * b = 1) :
    H.Induces (H.expAdUnit (Pi.single i a) * H.expAdUnit (-Pi.single (H.oppositeRoot i) b) *
      H.expAdUnit (Pi.single i a)) (H.reflection i) := by
  refine hR.induces_reflection_of_mulVec_coweight
    (by apply_rules [mul_mem, H.expAdUnit_mem_autGroup]) fun ν ↦ ?_
  -- The coweights act on `x` and `y` by `α` and `-α`, and the bracket of `x` and `y` is the coroot.
  set h := H.coweight R
  have scale (k) (c : R) : Pi.single k c = c • (Pi.single k 1 : Fin n → R) := by
    simp [← Pi.single_smul]
  have eigen (μ k c) : ⁅Pi.single k c, h μ⁆ = -(H.degree μ k : R) • Pi.single k c := by
    rw [← lie_skew, coweight_lie_single μ k c, neg_smul]
  have bracket : ⁅Pi.single (H.oppositeRoot i) b, Pi.single i a⁆ = -h (H.coroot i) := by
    rw [← lie_skew, scale, scale _ b, smul_lie, lie_smul, smul_smul, inverse, one_smul,
      single_lie_opposite]
  have nilpotent {k} (root : H.wt k ≠ 0) (c) : H.ad R (Pi.single k c) ^ n = 0 :=
    ad_pow_eq_zero_of_mem_nilradical (single_mem_nilradical (ν := H.coroot k) (Λ := ⊤) trivial
      (by simp [degree_coroot_self root]) c)
  -- So `u = ⁅y, ⁅x, ν⁆⁆` is `⟨α, ν⟩ α^∨`. As `⟨α, α^∨⟩ = 2`, both `x` and `y` act on it as on
  -- `2 ν`.
  let u := (H.degree ν i : R) • h (H.coroot i)
  have u_eq : ⁅Pi.single (H.oppositeRoot i) b, ⁅Pi.single i a, h ν⁆⁆ = u := by
    simp [u, eigen, bracket]
  have twice (k c) : ⁅Pi.single k c, ⁅Pi.single k c, h ν⁆⁆ = 0 := by simp [eigen]
  have double (k) (hk : k = i ∨ k = H.oppositeRoot i) (c) :
      ⁅Pi.single k c, u⁆ = (2 : R) • ⁅Pi.single k c, h ν⁆ := by
    obtain rfl | rfl := hk <;> simp [u, eigen, degree_coroot_self root, smul_comm (2 : R)]
  calc _ = h ν - u := H.expAdUnit_mul_mul_mulVec hR.isUnit_factorial_two_mul hR.isUnit_two
        (nilpotent root a) (nilpotent (by simpa) b) u_eq
        (twice ..) (double _ (.inl rfl) a) (twice ..) (double _ (.inr rfl) b)
    _ = _ := by simp [u, reflection_apply, Int.cast_smul_eq_zsmul, -zsmul_eq_mul]

end IsLargeCharacteristic

/-- **Lifts of the Weyl group.** In large characteristic, every element of the Weyl group of the
roots in `Λ` is induced by an element of the group generated by the `exp (ad y)`, where `ad y` is
nilpotent and `y` lies in the sum of the weight spaces with weights in `Λ`. -/
theorem IsLargeCharacteristic.exists_induces_of_mem_reflectionGroup
    (hR : H.IsLargeCharacteristic R) {w} (hw : w ∈ H.reflectionGroup (H.wt ⁻¹' Λ)) :
    ∃ g ∈ H.elementaryGroup (H.weightSpace R Λ), H.Induces g w := by
  refine reflection_induction hw ⟨1, one_mem _, induces_one_iff.2 (one_mem _)⟩ ?_
  rintro w - i (mem : H.wt i ∈ Λ) root ⟨g, hg, induces⟩
  -- Multiply the lift `g` of `w` by the lift of the reflection in the root `α`, a product of
  -- exponentials of root vectors for `α` and `-α`.
  have opposite : H.wt (H.oppositeRoot i) ∈ Λ := by simpa
  refine ⟨_, mul_mem ?_ hg, (hR.induces_reflection root (mul_one 1)).mul induces⟩
  apply_rules [mul_mem, H.expAdUnit_mem_elementaryGroup, neg_mem, single_mem_weightSpace]

/-- In large characteristic, every element of the Weyl group is induced by an elementary
automorphism. -/
theorem IsLargeCharacteristic.exists_induces_weylGroup (hR : H.IsLargeCharacteristic R)
    (w : H.weylGroup) : ∃ g ∈ H.elementaryGroup (⊤ : Submodule R _), H.Induces g w := by
  simpa using hR.exists_induces_of_mem_reflectionGroup (Λ := ⊤) (mem_reflectionGroup_univ w)

/-! ### The action on the roots -/

/-- An element `w` of the Weyl group carries the root `i` to exactly one root `k`: the one that
takes the same value on `w ν` as `i` takes on `ν`, for all coweights `ν`. If `i` has weight zero,
all indices of weight zero have this property, and we single out `k = i`. -/
theorem existsUnique_degree_apply_eq (w : H.weylGroup) (i : Fin n) :
    ∃! k, (∀ ν, H.degree (w ν) k = H.degree ν i) ∧ (H.wt i = 0 → k = i) := by
  obtain zero | root := eq_or_ne (H.wt i) 0
  · exact ⟨i, by simp [degree, zero], fun _ spec ↦ spec.2 zero⟩
  -- Lift `w` to an automorphism over `ℚ`, and take a nonzero entry of its column `i`.
  obtain ⟨g, -, induces⟩ :=
    H.isLargeCharacteristic_of_charZero.exists_induces_weylGroup (R := ℚ) w
  obtain ⟨σ, ne⟩ := g.exists_perm_ne_zero
  have carries := induces.degree_eq_of_apply_ne_zero (ne i)
  refine ⟨σ i, ⟨carries, root.elim⟩, fun k ⟨eq, _⟩ ↦ ?_⟩
  -- Any other solution `k` is a root with the same values on all coweights.
  have same : H.wt k = H.wt (σ i) :=
    dotProduct_eq _ _ (w.1.surjective.forall.2 fun ν ↦ (eq ν).trans (carries ν).symm)
  exact H.eq_of_wt_eq _ _ same
    (wt_ne_zero_of_degree_ne_zero (ν := w (H.coroot i)) (by simp [eq, degree_coroot_self root]))

/-- The Weyl group permutes the roots: `w • i` is the index of the root that takes the same value on
`w ν` as the root `i` takes on `ν`. The indices of weight zero are fixed. -/
noncomputable instance : SMul H.weylGroup (Fin n) :=
  ⟨fun w i ↦ (existsUnique_degree_apply_eq w i).choose⟩

theorem smul_eq_iff {w : H.weylGroup} {k} :
    w • i = k ↔ (∀ ν, H.degree (w ν) k = H.degree ν i) ∧ (H.wt i = 0 → k = i) :=
  (existsUnique_degree_apply_eq w i).choose_eq_iff

/-- The Weyl group preserves the pairing of roots with coweights. -/
@[simp] theorem degree_apply_smul (w : H.weylGroup) (ν i) :
    H.degree (w ν) (w • i) = H.degree ν i :=
  (smul_eq_iff.1 rfl).1 ν

/-- The Weyl group takes roots to roots. -/
@[simp] theorem wt_smul_eq_zero {w : H.weylGroup} : H.wt (w • i) = 0 ↔ H.wt i = 0 := by
  rw [← dotProduct_eq_zero_iff, ← dotProduct_eq_zero_iff, w.1.surjective.forall]
  exact forall_congr' fun ν ↦ (degree_apply_smul w ν i).congr_left

theorem smul_of_wt_eq_zero (w : H.weylGroup) (zero : H.wt i = 0) : w • i = i :=
  (smul_eq_iff.1 rfl).2 zero

noncomputable instance : MulAction H.weylGroup (Fin n) where
  one_smul _ := smul_eq_iff.2 (by simp)
  mul_smul _ _ _ := smul_eq_iff.2 (by simp +contextual [smul_of_wt_eq_zero])

theorem degree_apply (w : H.weylGroup) (ν i) : H.degree (w ν) i = H.degree ν (w⁻¹ • i) := by
  rw [← degree_apply_smul w ν, smul_inv_smul]

/-- An element of the Weyl group is determined by its permutation of the roots. -/
instance : FaithfulSMul H.weylGroup (Fin n) where
  eq_of_smul_eq_smul {u w} eq := Subtype.ext <| LinearEquiv.ext fun ν ↦
    H.degree_injective <| funext fun i ↦ by
      rw [degree_apply u, ← degree_apply_smul w, ← eq, smul_inv_smul]

instance : Finite H.weylGroup := .of_injective _ (MulAction.toPerm_injective (β := Fin n))

/-- The Weyl group has order at most `n!`, where `n` is the dimension of the Lie algebra. -/
theorem card_weylGroup_le : Nat.card H.weylGroup ≤ n.factorial := by
  simpa [Fintype.card_perm] using
    Nat.card_le_card_of_injective _ (MulAction.toPerm_injective (α := H.weylGroup) (β := Fin n))

/-! ### The Killing form on the coweights -/

/-- The Weyl group preserves the Killing form on the coweights, as it permutes the weights. -/
theorem form_map_map (w : H.weylGroup) (ν μ : Fin H.rank → ℤ) :
    H.form (w ν) (w μ) = H.form ν μ := by
  simp only [form_apply, degree_apply]
  exact Equiv.sum_comp (MulAction.toPerm w⁻¹) fun i ↦ H.degree ν i * H.degree μ i

/-- The coroot is dual to the root for the Killing form: `2 (α^∨, ν) = (α^∨, α^∨) ⟨α, ν⟩` for every
coweight `ν`. -/
theorem two_mul_form_coroot (i : Fin n) (ν : Fin H.rank → ℤ) :
    2 * H.form (H.coroot i) ν = H.form (H.coroot i) (H.coroot i) * H.degree ν i :=
  two_mul_coroot_of_invariant form_map_map i ν

/-- A coweight makes an acute angle with a coroot if and only if the root is positive on it. -/
theorem form_coroot_pos_iff {ν} : 0 < H.form (H.coroot i) ν ↔ 0 < H.degree ν i := by
  obtain zero | root := eq_or_ne (H.wt i) 0
  · simp [coroot_eq_zero zero, degree, zero]
  rw [← mul_pos_iff_of_pos_left two_pos, two_mul_form_coroot,
    mul_pos_iff_of_pos_left (form_coroot_pos root)]

/-- The two Cartan integers of roots `α` and `β` satisfy
`(α^∨, α^∨) ⟨α, β^∨⟩ = (β^∨, β^∨) ⟨β, α^∨⟩`. -/
theorem form_mul_degree_coroot_comm (i k : Fin n) :
    H.form (H.coroot i) (H.coroot i) * H.degree (H.coroot k) i =
      H.form (H.coroot k) (H.coroot k) * H.degree (H.coroot i) k := by
  rw [← two_mul_form_coroot, ← two_mul_form_coroot, form_comm]

/-! ### The action on the chambers -/

/-- The reflection in a wall that separates `ν` from `μ` increases the product of `ν` with `μ` for
the Killing form. As it preserves the norm of `ν`, it brings `ν` nearer to `μ`. -/
theorem form_lt_form_reflection {ν μ} (pos : 0 < H.degree μ i) (neg : H.degree ν i < 0) :
    H.form ν μ < H.form (H.reflection i ν) μ := by
  simpa [reflection_apply, lt_sub_iff_add_lt, -zsmul_eq_mul] using
    mul_neg_of_neg_of_pos neg (form_coroot_pos_iff.2 pos)

/-- **Reflection groups are transitive on their chambers.** Let `T` be a set of roots, by default
all. For any cocharacters `ν` and `μ`, some conjugate `w ν` under the reflections in `T` is
separated from `μ` by no wall: the roots in `T` that are positive on `μ` are nonnegative on
`w ν`. -/
theorem exists_mem_reflectionGroup_sameSide (ν μ : Fin H.rank → ℤ) (T : Set (Fin n) := .univ) :
    ∃ w ∈ H.reflectionGroup T, H.SameSide μ (w ν) T := by
  -- Take `w ν` nearest to `μ`. The reflection in a root that separates them would bring it nearer.
  obtain ⟨⟨w, hw⟩, nearest⟩ := Finite.exists_max fun w : H.reflectionGroup T ↦ H.form (w.1 ν) μ
  refine ⟨w, hw, fun i mem pos ↦ not_lt.1 fun neg ↦ ?_⟩
  exact (form_lt_form_reflection pos neg).not_ge (nearest ⟨_, mul_mem (reflection_mem mem) hw⟩)

/-- The conjugates of the sum `1` of the fundamental coweights are regular. -/
theorem isRegular_apply_one (w : H.weylGroup) : H.IsRegular (w 1) :=
  fun i root ↦ degree_apply w 1 i ▸ isRegular_one _ (by simpa)

/-- Every cocharacter `ν` lies in the closed chamber of some regular `ρ`. (The proof takes a Weyl
conjugate of `1`.) -/
theorem exists_isRegular_sameSide (ν : Fin H.rank → ℤ) : ∃ ρ, H.IsRegular ρ ∧ H.SameSide ρ ν := by
  obtain ⟨w, -, side : H.SameSide ν (w 1)⟩ := H.exists_mem_reflectionGroup_sameSide 1 ν
  exact ⟨w 1, isRegular_apply_one w, side.symm⟩

/-- Two cocharacters that no wall separates lie in the closed chamber of one regular `ρ`. -/
theorem SameSide.exists_isRegular {ν μ} (side : H.SameSide ν μ) :
    ∃ ρ, H.IsRegular ρ ∧ H.SameSide ρ ν ∧ H.SameSide ρ μ := by
  -- Take a chamber for `ν + μ`, which is positive on the roots that are positive on `ν` or on `μ`.
  obtain ⟨ρ, hρ, sum : H.SameSide ρ (ν + μ)⟩ := H.exists_isRegular_sameSide (ν + μ)
  have add (i) : H.degree (ν + μ) i = H.degree ν i + H.degree μ i := by simp
  exact ⟨ρ, hρ, .symm fun i mem pos ↦ sum.symm i mem (by linarith [add i, side i mem pos]),
    .symm fun i mem pos ↦ sum.symm i mem (by linarith [add i, side.symm i mem pos])⟩

end ChevalleyLattice
