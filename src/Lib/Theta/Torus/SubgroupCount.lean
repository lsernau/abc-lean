import Lib.Theta.LineBundle.Lefschetz

/-!
# Counting the points of a finite subgroup by theta functions

This file bounds the number of points of a finite subgroup `Γ` of a complex torus that is its own
closure for theta functions of a type `E` (`boundedDegreeZariskiClosure`), a Riemann form whose
theta functions have no common zero (`IsAmpleFamily`). The group `Γ` is the kernel of an integer
matrix `B` of size `m`, so it has `|det B|` points.

If a theta function of type `E` vanishes at all nonzero points of `Γ` and not at the origin, its
translates by `Γ`, each times a suitable factor, are independent theta functions of type `2 E`. So
the order of `Γ` is at most the dimension of the space of these, which is `O(√|det E|)`.
But such a function `f` is found only in some large multiple
`K E`. So pass to the group of the `x` with `2 ^ k x ∈ Γ`, which has `2 ^ (m k)` times as many
points. Let `h`, of type `2 ^ (m + 1) E`, vanish at the points outside `Γ` whose doubles lie in `Γ`.
Then `f(x) ∏ h(2 ^ i x)`, over `i < k`, serves for the larger group. Its type is
`(K + O(4 ^ k)) E`, where `K` is negligible for large `k` (Bézout's inequality,
`natAbs_det_sq_le_of_boundedDegreeZariskiClosure_le`).
The result is used in `Lib.Theta.Torus.ZeroEstimate`.

Reference: Bézout's bound for finite subgroups, a step of the zero estimate.
-/

open Matrix AddSubgroup

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E B : Matrix κ κ ℤ}
  {G H : AddSubgroup (κ → ℝ)}

namespace Heisenberg

variable {α : Type} {θ : (κ → ℝ) → α → ℂ} (ample : IsAmpleFamily j E θ)
include ample

/-- **Counting cosets.** Let `E` be the type of an ample family, and let `G` and `H` be groups of
points. If a theta function of type `E` vanishes on `G \ H` and not at the origin, then
`[G : G ∩ H]² ≤ |det (2 E)|`. -/
theorem relIndex_sq_le_of_eq_zero_on_diff {f} (hf : f ∈ thetaFunctions j E) (ne : f 0 ≠ 0)
    (zero : ∀ x ∈ G, x ∉ H → f x = 0) : H.relIndex G ^ 2 ≤ (2 • E).det.natAbs := by
  -- Take a point `x p` in each coset. The translate of `f` by `x p`, times a factor, is a function
  -- `F p` of type `2 E`. It vanishes at all of them except `x p`, so the `F p` are independent.
  let x (p : G ⧸ H.addSubgroupOf G) : κ → ℝ := p.out
  choose F mem F_ne F_zero using fun p =>
    ample.exists_vanishing_on_translate hf (a := x p) (y := x p) (by simpa)
  have others {p q} (distinct : p ≠ q) : F q (x p) = 0 :=
    F_zero q _ <| zero _ (sub_mem p.out.2 q.out.2) fun same => distinct <| by
      rw [← p.out_eq', ← q.out_eq', QuotientAddGroup.eq_iff_sub_mem]
      exact same
  have independent : LinearIndependent ℂ fun p => (⟨F p, mem p⟩ : thetaFunctions j (2 • E)) :=
    .of_pairwise_dual_eq_zero_one _ (fun p => (F p (x p))⁻¹ • .proj (x p) ∘ₗ Submodule.subtype _)
      (fun p q distinct => by simp [others distinct]) fun p => by simp [F_ne]
  exact (ample.isRiemannForm.nsmul two_ne_zero).card_sq_le_natAbs_det independent

/-- Let `E` be the type of an ample family, and let the group `H` be the set of common zeros of
some sections with Chern class `E` (`boundedDegreeZariskiClosure`), of finite index `n` in `G`. Then
some theta function of type `2 n E` vanishes on `G \ H` and not at the origin. -/
theorem exists_eq_zero_on_diff (closed : boundedDegreeZariskiClosure j E H ≤ H) {n : ℕ}
    (index : H.relIndex G = n)
    (n_ne : n ≠ 0) : ∃ f ∈ thetaFunctions j (n • 2 • E), f 0 ≠ 0 ∧ ∀ x ∈ G, x ∉ H → f x = 0 := by
  -- Multiply one function for each coset `a + H`. For `H` itself there is no condition but at `0`.
  have coset (p : G ⧸ H.addSubgroupOf G) :
      ∃ f ∈ thetaFunctions j (2 • E), f 0 ≠ 0 ∧ ∀ x : G, p = ↑x → ↑x ∉ H → f x = 0 := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective p
    simp only [QuotientAddGroup.eq_iff_sub_mem, mem_addSubgroupOf, AddSubgroup.coe_sub]
    by_cases mem : ↑a ∈ H
    · obtain ⟨f, hf, ne⟩ := (ample.pow two_ne_zero).exists_apply_ne_zero 0
      exact ⟨f, hf, ne, fun x hx notMem => (notMem (by simpa using sub_mem mem hx)).elim⟩
    · -- Some `f` vanishes on `H` and not at `a`. Take `f(a + x) f(a - x)`.
      obtain ⟨χ, f, hf, zero, ne⟩ :
          ∃ χ, ∃ f ∈ thetaFunctions j E χ, (∀ x ∈ H, f x = 0) ∧ f a ≠ 0 := by
        by_contra! vanish
        exact mem (closed vanish)
      have square := add_mul_sub_mem_thetaFunctions ample.isRiemannForm.transpose_eq hf hf a
      exact ⟨_, div_self' χ ▸ square, by simpa, fun x hx _ => by simp [zero _ hx]⟩
  choose f mem ne zero using coset
  have := fintypeOfIndexNeZero (index.trans_ne n_ne)
  refine ⟨∏ p, f p, ?_, by simpa [Finset.prod_eq_zero_iff] using ne, fun x hx notMem => ?_⟩
  · simpa [← index, relIndex, index_eq_card, -nsmul_eq_mul] using
      SetLike.prod_mem_graded (thetaFunctions j) (fun _ => 2 • E) f (F := .univ) fun p _ => mem p
  · simpa [Finset.prod_eq_zero_iff] using ⟨_, zero _ ⟨x, hx⟩ rfl notMem⟩

/-- **Bézout's inequality.** Let the theta functions of type (Chern class) `E`, a polarisation, have
no common zero (`IsAmpleFamily`). Let a finite subgroup of the torus `ℝ^m / ℤ^m` be given as the
kernel of a nonsingular integer matrix `B`, so that its order is `|det B|`. If it is the set of
common zeros of some sections of line bundles of type `E` (`boundedDegreeZariskiClosure`), then its
order is at most `√(|det E|)`, up to a factor that depends only on `m`. -/
theorem natAbs_det_sq_le_of_boundedDegreeZariskiClosure_le (det_ne : B.det ≠ 0)
    (closed : boundedDegreeZariskiClosure j E B.torusKer ≤ B.torusKer) :
    B.det.natAbs ^ 2 ≤ (2 ^ (Fintype.card κ + 3)) ^ Fintype.card κ * E.det.natAbs := by
  -- Let `Γ` be the kernel. The points `x` with `n x ∈ Γ` form a group with `n ^ m` times as many
  -- points.
  set m := Fintype.card κ
  set Γ := B.torusKer
  have order (n : ℕ) : (intVectors κ).relIndex (n • B).torusKer = n ^ m * B.det.natAbs := by
    rw [relIndex_torusKer, natAbs_det_nsmul]
  have index : Γ.relIndex (2 • B).torusKer = 2 ^ m := by
    have product := relIndex_mul_relIndex (intVectors κ) Γ (2 • B).torusKer
      (fun _ => mulVec_mem_intVectors _) fun x hx => mem_torusKer_nsmul.2 (nsmul_mem hx 2)
    rw [order, relIndex_torusKer, mul_comm] at product
    exact mul_right_cancel₀ (by positivity) product
  -- Let `f` vanish at the nonzero points of `Γ`, with some type `2 K E`, and let `h` vanish at the
  -- points outside `Γ` whose doubles lie in `Γ`.
  let K := B.det.natAbs
  obtain ⟨f, hf, f_ne, f_zero⟩ :=
    exists_eq_zero_on_diff ample (boundedDegreeZariskiClosure_intVectors_le ample)
    B.relIndex_torusKer (by positivity)
  obtain ⟨h, hh, h_ne, h_zero⟩ := exists_eq_zero_on_diff ample closed index (by positivity)
  -- Then `f(x) h(x) h(2 x) ⋯ h(2 ^ (k - 1) x)` vanishes at the nonzero points with `2 ^ k x ∈ Γ`.
  have product (k : ℕ) : ∃ n ≤ 4 ^ k * 2 ^ m, ∃ F ∈ thetaFunctions j ((n + K) • 2 • E),
      F 0 ≠ 0 ∧ ∀ x, 2 ^ k • x ∈ Γ → x ∉ intVectors κ → F x = 0 := by
    induction k with
    | zero => exact ⟨0, by simp, f, by rwa [zero_add], f_ne, by simpa only [pow_zero, one_smul]⟩
    | succ k ih =>
      obtain ⟨n, n_le, F, hF, F_ne, F_zero⟩ := ih
      refine ⟨4 ^ k * 2 ^ m + n, ?_, (fun x => h (2 ^ k • x)) * F, ?_, by simp [h_ne, F_ne],
        fun x hx notMem => ?_⟩
      · rw [pow_succ', mul_assoc]
        lia
      · simpa only [add_smul, add_assoc, mul_smul, pow_right_comm 2 k, mul_one] using!
          mul_mem_thetaFunctions (comp_nsmul_mem_thetaFunctions hh (2 ^ k)) hF
      · by_cases mem : 2 ^ k • x ∈ Γ
        · exact mul_eq_zero_of_right _ (F_zero x mem notMem)
        · exact mul_eq_zero_of_left
            (h_zero _ (by rwa [mem_torusKer_nsmul, smul_smul, ← pow_succ']) mem) _
  -- Count the points for `k = K`, where `K` is negligible against `4 ^ K`.
  obtain ⟨n, n_le, F, hF, F_ne, F_zero⟩ := product K
  have K_le : K ≤ 4 ^ K * 2 ^ m :=
    (Nat.lt_pow_self (by norm_num)).le.trans (Nat.le_mul_of_pos_right _ (by positivity))
  refine le_of_mul_le_mul_left (a := (4 ^ K) ^ m) ?_ (by positivity)
  calc (4 ^ K) ^ m * B.det.natAbs ^ 2 = (intVectors κ).relIndex (2 ^ K • B).torusKer ^ 2 := by
        rw [order, mul_pow, pow_right_comm _ m, pow_right_comm 2 K]
        norm_num
    _ ≤ _ := relIndex_sq_le_of_eq_zero_on_diff ((ample.pow two_ne_zero).pow (by positivity))
        hF F_ne fun x hx => F_zero x (mem_torusKer_nsmul.1 hx)
    _ ≤ (2 * (4 ^ K * 2 ^ m + 4 ^ K * 2 ^ m) * 2) ^ m * E.det.natAbs := by
        rw [smul_smul, smul_smul, natAbs_det_nsmul]
        gcongr
    _ = _ := by ring

end Heisenberg
