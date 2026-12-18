import Lib.Chevalley.RootSystem.Coroot
import Lib.Lie.Lattice.StructureConstants

/-!
# Levi subgroups and the maximal torus

This file describes the Levi subgroups and the maximal torus of a Chevalley group, as groups of
automorphisms of the Lie algebra `𝔤 = Rⁿ` with Chevalley basis `H`, of rank `l`. The *degree* of a
basis vector is the pairing of its weight with a cocharacter `ν`. The ring `R` has *large
characteristic* if the integers from `1` to a bound depending on `H` are units of it.

The parabolic subgroups of `ν` and `-ν` meet in the Levi subgroup, the automorphisms that preserve
the degree (`parabolic_inf_parabolic_neg`). These groups are taken among all automorphisms of `𝔤`,
so they can contain diagram automorphisms. In large characteristic the torus consists of the points
`torusPoint u`, where `u ∈ (Rˣ)^l` gives the values of the simple roots
(`IsLargeCharacteristic.mem_torus_iff`). The reason is that the root vectors of the simple roots and
their negatives generate `𝔤` (`IsLargeCharacteristic.eq_top_of_simple_mem`). The identity component
(`Group.Component`) and the building build on this.

Reference: Steinberg, Lectures on Chevalley Groups, 1967; Humphreys, Introduction to Lie Algebras
and Representation Theory, 1972.
-/

open Matrix

namespace ChevalleyLattice

variable {n : ℕ} {H : ChevalleyLattice n} {R : Type} [CommRing R] {i j : Fin n}
  {ν : Fin H.rank → ℤ} {g : GL (Fin n) R}

/-! ### Opposite parabolic subgroups -/

/-- Two weights differ by a weight orthogonal to `ν` modulo `A` if and only if their degrees for `ν`
are congruent modulo `A`. -/
theorem wt_sub_wt_mem_perp {A} :
    H.wt i - H.wt j ∈ AddSubgroup.perp ν A ↔ H.degree ν i - H.degree ν j ∈ A := by
  simp [AddSubgroup.perp, degree]

/-- An automorphism preserves weights modulo `Λ ∩ Λ'` if and only if it preserves them modulo `Λ`
and modulo `Λ'`. -/
theorem gradedAut_inf {Λ Λ'} : H.gradedAut R (Λ ⊓ Λ') = H.gradedAut R Λ ⊓ H.gradedAut R Λ' :=
  le_antisymm (le_inf (gradedAut_mono inf_le_left) (gradedAut_mono inf_le_right))
    fun _ ⟨hg, hg'⟩ ↦ ⟨hg.1, fun i j out ↦ (not_and_or.1 out).elim (hg.2 i j) (hg'.2 i j)⟩

/-- The Levi subgroup of `ν` consists of the automorphisms that preserve the degree for `ν`. -/
theorem mem_gradedAut_perp_iff : g ∈ H.levi R ν ↔
    g ∈ H.autGroup R ∧ ∀ i j, g.1 i j ≠ 0 → H.degree ν i = H.degree ν j :=
  and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    not_imp_comm.trans (imp_congr_right fun _ ↦ wt_sub_wt_mem_perp.trans sub_eq_zero)

/-- Let `g` normalise the torus and act on the cocharacters by `w`. Then `g` lies in the Levi
subgroup of `ν` if and only if `w` fixes `ν`. -/
theorem Induces.mem_gradedAut_iff_apply_eq [Nontrivial R] {w} (hg : H.Induces g w) :
    g ∈ H.levi R ν ↔ w ν = ν := by
  constructor
  · -- The map `w` permutes the weights, and keeps their degrees for `ν`.
    refine fun levi ↦ H.degree_injective (funext fun i ↦ ?_)
    obtain ⟨σ, perm⟩ := hg.exists_perm levi
    have same : H.degree ν i = H.degree ν (σ i) :=
      sub_eq_zero.1 (wt_sub_wt_mem_perp.1 (perm i).1)
    rw [(perm i).2, same]
  · -- A nonzero entry `(i, j)` joins equal degrees, of `i` for `w ν = ν` and of `j` for `ν`.
    refine fun fixed ↦ mem_gradedAut_perp_iff.2 ⟨hg.mem, fun i j ne ↦ ?_⟩
    rw [← hg.degree_eq_of_apply_ne_zero ne ν, fixed]

/-- The parabolic subgroups of `ν` and `-ν` meet in the Levi subgroup of `ν`. -/
theorem parabolic_inf_parabolic_neg :
    H.parabolic R ν ⊓ H.parabolic R (-ν) = H.levi R ν := by
  ext g
  change (g ∈ H.autGroup R ∧ H.MapsFiltration ν ν g) ∧
    g ∈ H.autGroup R ∧ H.MapsFiltration (-ν) (-ν) g ↔ _
  grind [mem_gradedAut_perp_iff, degree_neg, Ideal.mem_bot]

theorem levi_le_parabolic : H.levi R ν ≤ H.parabolic R ν :=
  parabolic_inf_parabolic_neg.ge.trans inf_le_left

theorem levi_le_parabolic_neg : H.levi R ν ≤ H.parabolic R (-ν) :=
  parabolic_inf_parabolic_neg.ge.trans inf_le_right

/-! ### The action on the coweight -/

/-- The values of the cocharacter `ν` commute with its Levi subgroup. -/
theorem commute_cocharacter_of_mem_gradedAut (levi : g ∈ H.levi R ν) (t : Rˣ) :
    Commute (H.cocharacter ν t) g := by
  ext i j
  rw [cocharacter_mul_apply, mul_cocharacter_apply]
  -- The entry vanishes, or the two degrees agree.
  by_cases zero : g.1 i j = 0
  · simp [zero]
  · rw [(mem_gradedAut_perp_iff.1 levi).2 i j zero, mul_comm]

/-- Over a field of characteristic zero, an automorphism `g` maps the coweight `ν` to the coweight
`μ` if and only if it maps the part of each degree for `ν` to the part of that degree for `μ`. -/
theorem mulVec_coweight_eq_iff_apply_eq_zero {K : Type} [Field K] [CharZero K] {g : GL (Fin n) K}
    {μ} (hg : g ∈ H.autGroup K) : g.1 *ᵥ H.coweight K ν = H.coweight K μ ↔
      ∀ i j, H.degree μ i ≠ H.degree ν j → g.1 i j = 0 := by
  simp [H.isLargeCharacteristic_of_charZero.mulVec_coweight_eq_iff hg, or_iff_not_imp_left]

/-- Over a field of characteristic zero the Levi subgroup of `ν` is the stabiliser of `ν` in the Lie
algebra. -/
theorem mem_levi_iff {K : Type} [Field K] [CharZero K] {g : GL (Fin n) K} :
    g ∈ H.levi K ν ↔ g ∈ H.autGroup K ∧ g.1 *ᵥ H.coweight K ν = H.coweight K ν :=
  mem_gradedAut_perp_iff.trans <| and_congr_right fun hg ↦ by
    simp only [mulVec_coweight_eq_iff_apply_eq_zero hg, not_imp_comm]

/-- In large characteristic, an automorphism `g` that normalises the maximal torus and induces `w`
on its cocharacters maps the coweight `ν`, as a vector of the Lie algebra, to `w ν`. -/
theorem Induces.mulVec_coweight {w} (hg : H.Induces g w) (hR : H.IsLargeCharacteristic R)
    (ν : Fin H.rank → ℤ) : g.1 *ᵥ H.coweight R ν = H.coweight R (w ν) := by
  refine (hR.mulVec_coweight_eq_iff hg.mem).2 fun i j ↦ ?_
  simpa [mul_comm] using congr($(hg.mul_diagonal ν Int.cast) i j).symm

/-! ### Cocharacters with degrees `0` and `± 1` -/

/-- Let `ν` and `μ` be minuscule (all degrees are `0` or `± 1`), in large characteristic. Say that
the entry `(i, j)` of the automorphism `g` lowers the degree by `d`, the degree of `j` for `ν` minus
that of `i` for `μ`. If `a` divides the entries with `d > 0`, then `a ^ d` divides each of them. -/
theorem IsLargeCharacteristic.pow_dvd_of_minuscule (hR : H.IsLargeCharacteristic R) {μ}
    (hν : ν ∈ H.minuscule) (hμ : μ ∈ H.minuscule) {a : R} (hg : g ∈ H.autGroup R)
    (dvd : H.MapsFiltration ν μ g (.span {a})) (i j : Fin n) :
    a ^ (H.degree ν j - H.degree μ i).toNat ∣ g.1 i j := by
  simp only [MapsFiltration, Ideal.mem_span_singleton] at dvd
  obtain le | one | ⟨hi, hj⟩ : H.degree ν j - H.degree μ i ≤ 0 ∨ H.degree ν j - H.degree μ i = 1 ∨
      H.degree μ i = -1 ∧ H.degree ν j = 1 := by grind [hμ i, hν j]
  · simp [Int.toNat_of_nonpos le]
  · simpa [one] using dvd i j (by omega)
  -- We have `g ad ν - ad μ g = A g`, where `A = ad (g ν - μ)` lowers the degree by at most one. So
  -- `a` divides the row `i` of `A g`, hence of `A`; and the entry `(i, j)` of `A g` is `2 g i j`.
  let A := H.ad R (g.1 *ᵥ H.coweight R ν - H.coweight R μ)
  have commutator (k) : (A * g.1) i k = (H.degree ν k - H.degree μ i : ℤ) * g.1 i k := by
    simp [A, sub_mul, ← hg _, ad_coweight, mul_comm (g.1 i k)]
  have row (m : Fin n) : a ∣ A i m := by
    rw [← g.mul_inv_cancel_right A, Matrix.mul_apply]
    refine Finset.dvd_sum fun k _ ↦ .mul_right ?_ _
    rw [commutator]
    obtain least | lt : H.degree ν k = -1 ∨ H.degree μ i < H.degree ν k := by grind [hν k]
    · simp [least, hi]
    · exact (dvd i k lt).mul_left _
  have product : a * a ∣ (A * g.1) i j := by
    rw [Matrix.mul_apply]
    refine Finset.dvd_sum fun m _ ↦ ?_
    obtain lt | ge := lt_or_ge (H.degree μ m) (H.degree ν j)
    · exact mul_dvd_mul (row m) (dvd m j lt)
    · simp [show A i m = 0 from ad_apply_eq_zero_of_degree (ν := μ) fun k _ ↦ by grind [hμ k]]
  simpa [commutator, hi, hj, sq, one_add_one_eq_two, hR.isUnit_two.dvd_mul_left]
    using product

/-! ### Generators of the Lie algebra -/

/-- In large characteristic the coroots span the Cartan subalgebra. -/
theorem IsLargeCharacteristic.weightSpace_zero_eq_span (hR : H.IsLargeCharacteristic R) :
    H.weightSpace R {0} = Submodule.span R (Set.range fun i ↦ H.coweight R (H.coroot i)) := by
  refine le_antisymm (weightSpace_le_of_single_mem fun i zero ↦ ?_) (Submodule.span_le.2 ?_)
  · -- A unit multiple of each fundamental coweight is an integral combination of coroots.
    obtain ⟨a, rfl⟩ := (H.wt_eq_zero_iff i).1 zero
    obtain ⟨r, -, eq⟩ := H.exists_nsmul_eq_sum_coroot (M := H.characteristicBound)
      (by grind [characteristicBound])
    rw [← Submodule.smul_mem_iff_of_isUnit _ hR, Nat.cast_smul_eq_nsmul, single_ω, ← map_nsmul, eq]
    simp only [map_sum, map_zsmul]
    exact sum_mem fun k _ ↦ zsmul_mem (Submodule.subset_span (Set.mem_range_self k)) _
  · simp [Set.range_subset_iff, coweight_mem_weightSpace_zero]

variable {M : Submodule R (Fin n → R)}

/-- In large characteristic, a subalgebra that contains the vectors of two roots contains the vector
of their sum, if this is a root. -/
theorem IsLargeCharacteristic.single_mem_of_wt_eq_add (hR : H.IsLargeCharacteristic R)
    (hM : M.IsSubalgebra) {k} (hi : H.wt i ≠ 0) (hj : H.wt j ≠ 0) (hk : H.wt k ≠ 0)
    (sum : H.wt i = H.wt j + H.wt k) (left : Pi.single j 1 ∈ M) (right : Pi.single k 1 ∈ M) :
    Pi.single i 1 ∈ M := by
  -- The bracket of the two is a multiple of the third, by `± 1`, `± 2` or `± 3`.
  have bracket : ⁅(Pi.single j 1 : _ → R), Pi.single k 1⁆ = (H.c j i k : R) • Pi.single i 1 := by
    have weight := H.single_lie_single_mem R j k
    rw [← sum] at weight
    simpa [LieLattice.ad_single, ← ad_mulVec] using eq_smul_single_of_mem_weightSpace hi weight
  have ⟨pos, le⟩ := H.natAbs_c_mem j k i hj hk hi sum
  have unit : IsUnit (H.c j i k : R) :=
    hR.isUnit_intCast (Int.natAbs_pos.1 pos) (by grind [characteristicBound, i.pos])
  rw [← M.smul_mem_iff_of_isUnit unit, ← bracket]
  exact hM _ left _ right

/-- In large characteristic the root vectors of the simple roots and their negatives generate the
Lie algebra. -/
theorem IsLargeCharacteristic.eq_top_of_simple_mem (hR : H.IsLargeCharacteristic R)
    (hM : M.IsSubalgebra) (simple : ∀ a,
      Pi.single (H.simpleRoot a) 1 ∈ M ∧ Pi.single (H.oppositeRoot (H.simpleRoot a)) 1 ∈ M) :
    M = ⊤ := by
  -- Induct on the height. A root is `± α` for a simple root `α`, or the sum of `± α` and a lower
  -- root.
  have root_mem {i} (root : H.wt i ≠ 0) : Pi.single i 1 ∈ M := by
    induction i using (measure fun i ↦ (H.degree 1 i).natAbs).wf.induction with | _ i lower
    obtain ⟨j, height, a, s, hs, sum⟩ := exists_wt_eq_simple_add root
    obtain ⟨base, root_s⟩ : Pi.single s 1 ∈ M ∧ H.wt s ≠ 0 := by
      obtain rfl | rfl := hs <;> simp [simple]
    obtain zero | root_j := eq_or_ne (H.wt j) 0
    · rwa [H.eq_of_wt_eq i s (by simp [sum, zero]) root]
    · exact hR.single_mem_of_wt_eq_add hM root root_s root_j sum base (lower j height.ge root_j)
  -- The coroots are brackets of opposite root vectors.
  have cartan : H.weightSpace R {0} ≤ M := by
    rw [hR.weightSpace_zero_eq_span, Submodule.span_le, Set.range_subset_iff]
    intro k
    obtain zero | root := eq_or_ne (H.wt k) 0
    · simp [coroot_eq_zero zero]
    · exact single_lie_opposite R k ▸ hM _ (root_mem root) _ (root_mem (by simpa))
  refine (M.eq_top_iff_forall_basis_mem (Pi.basisFun R _)).2 fun i ↦ ?_
  rw [Pi.basisFun_apply]
  exact (ne_or_eq (H.wt i) 0).elim root_mem fun zero ↦ cartan (single_mem_weightSpace zero 1)

/-! ### The torus -/

/-- In large characteristic the torus fixes the Cartan subalgebra pointwise. -/
theorem IsLargeCharacteristic.mulVec_eq_self_of_mem_torus (hR : H.IsLargeCharacteristic R)
    {t : GL (Fin n) R} (ht : t ∈ H.torus R) {h : Fin n → R} (hh : h ∈ H.weightSpace R {0}) :
    t.1 *ᵥ h = h := by
  refine (hR.mulVec_eq_iff_of_mem_cartan ht.1 hh hh).2 fun i j ↦ ?_
  by_cases eq : H.wt i = H.wt j
  · simp [ad_eq_diagonal hh, eq]
  · simp [apply_eq_zero_of_mem_torus ht eq]

/-- **The torus is split.** In large characteristic, the automorphisms that preserve every weight
space are exactly the `torusPoint u`, for `u` in `(Rˣ)^l`. -/
theorem IsLargeCharacteristic.mem_torus_iff (hR : H.IsLargeCharacteristic R) {t : GL (Fin n) R} :
    t ∈ H.torus R ↔ ∃ u, t = H.torusPoint u := by
  refine ⟨fun ht ↦ ?_, fun ⟨u, eq⟩ ↦ eq ▸ torusPoint_mem⟩
  -- The root vectors are eigenvectors of `t`. Opposite ones have inverse eigenvalues, as `t` fixes
  -- their bracket, the coroot.
  have eigen {i} (root : H.wt i ≠ 0) : t.1 *ᵥ Pi.single i 1 = t.1 i i • Pi.single i 1 := by
    simpa using eq_smul_single_of_mem_weightSpace root (x := t.1.col i)
      fun _ ↦ apply_eq_zero_of_mem_torus ht
  have inverse {i} (root : H.wt i ≠ 0) : t.1 i i *
      t.1 (H.oppositeRoot i) (H.oppositeRoot i) = 1 := by
    set c := t.1 i i * t.1 (H.oppositeRoot i) (H.oppositeRoot i)
    let h := H.coweight R (H.coroot i)
    have fixed : c • h = h := by
      have image := ht.1.mulVec_lie (Pi.single i 1) (Pi.single (H.oppositeRoot i) 1)
      rwa [eigen root, eigen (by simpa), smul_lie, lie_smul, smul_smul, single_lie_opposite,
        hR.mulVec_eq_self_of_mem_torus ht (coweight_mem_weightSpace_zero _), eq_comm] at image
    have value : c * 2 = 2 := by
      simpa [h, ad_coweight, degree_coroot_self root] using congr(H.ad R $fixed i i)
    exact hR.isUnit_two.mul_eq_right.1 value
  -- So `t` agrees with some `torusPoint u` on the generators, hence everywhere.
  let u (a) : Rˣ := .mkOfMulEqOne _ _ (inverse (i := H.simpleRoot a) (by simp))
  let M := t.1.toLin'.eqLocus (H.torusPoint u).1.toLin'
  have subalgebra : M.IsSubalgebra := fun x hx y hy ↦ by
    simpa [M, ht.1.mulVec_lie, torusPoint_mem.1.mulVec_lie] using congr(⁅$hx, $hy⁆)
  have top : M = ⊤ := hR.eq_top_of_simple_mem subalgebra fun a ↦ by
    simp [M, ↓eigen, val_torusPoint, u, Pi.single_apply, ← Pi.single_smul, Units.mkOfMulEqOne,
      -Units.coe_prod]
  exact ⟨u, Units.ext (toLin'.injective (LinearMap.eqLocus_eq_top.1 top))⟩

/-- In large characteristic the torus is commutative. -/
theorem IsLargeCharacteristic.commute_of_mem_torus (hR : H.IsLargeCharacteristic R)
    {s t : GL (Fin n) R} (hs : s ∈ H.torus R) (ht : t ∈ H.torus R) : Commute s t := by
  obtain ⟨u, rfl⟩ := hR.mem_torus_iff.1 hs
  obtain ⟨u', rfl⟩ := hR.mem_torus_iff.1 ht
  exact (Commute.all u u').map _

/-- In large characteristic an element of the torus is a diagonal matrix of units. -/
theorem IsLargeCharacteristic.exists_eq_diagonal_of_mem_torus (hR : H.IsLargeCharacteristic R)
    {t : GL (Fin n) R} (ht : t ∈ H.torus R) :
    ∃ d : Fin n → Rˣ, t.1 = diagonal fun i ↦ ↑(d i) :=
  (hR.mem_torus_iff.1 ht).elim fun u eq ↦ ⟨_, eq ▸ val_torusPoint u⟩

/-! ### Integral automorphisms -/

/-- Let `f : A → B` be injective and let `A` have large characteristic. An automorphism of `𝔤` over
`B` with entries in the image of `f` comes from an automorphism over `A`. -/
theorem IsLargeCharacteristic.exists_mem_autGroup_map_eq {A B : Type} [CommRing A] [CommRing B]
    (hA : H.IsLargeCharacteristic A)
    {f : A →+* B} (injective : Function.Injective f) {u : GL (Fin n) B} (hu : u ∈ H.autGroup B)
    (mem : ∀ i j, u.1 i j ∈ f.range) : ∃ g ∈ H.autGroup A, g.map f = u := by
  -- `u` is an isomorphism from the table to itself, whose Killing form has unit determinant.
  have lie : u • (H.table A).map f = (H.table A).map f := by
    rwa [LieLattice.map_table, LieLattice.smul_table_eq_iff]
  obtain ⟨g, rfl⟩ :=
    StructureConstants.exists_map_eq injective lie (by simpa using hA.isUnit_killing) mem
  exact ⟨g, .of_map hu injective, rfl⟩

end ChevalleyLattice
