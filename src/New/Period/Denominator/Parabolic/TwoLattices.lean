import Lib.Lie.Norm.Grading
import Lib.Lie.Norm.TraceForm
import Lib.Lie.Padic.Exponential

/-!
# Automorphisms that keep two lattices

This file has two local estimates for the last step of the period bound (`ModulusBound`). Here
`𝔤 = ℂⁿ` is a Lie algebra with integer structure constants, `v` a nonarchimedean absolute value and
`𝒪` its valuation ring. A *grading* `h` has `ad h` diagonalisable with integer eigenvalues, the
*degrees*; here they are `-1, 0, 1`. The map `c ^ h` is `c ^ k` in degree `k`. To *keep the lattice*
`t 𝒪ⁿ` is to keep the norm `‖t⁻¹ x‖`. *Bounded* means at most a power of a number `b`, which is `1`
at almost all places.

The first estimate says that a congruence `a ≡ 1` cancels the denominator of `h` in `a ^ h`
(`matrixNorm_gradingCocharacter_le`). For the second, let `V ≤ W` be semisimple subalgebras such
that `h` acts on `W` as some `a ∈ V`. Let the automorphism `g` keep `V`, `W`, the lattice `c ^ h 𝒪ⁿ`
and the part in `V` of `𝒪ⁿ`. Let `b` bound `‖h‖`, the projection onto `W`, and the inverses of the
Killing discriminant and of the small integers (`HasGoodReductionUpTo`). Then `g` is bounded on `W`
(`matrixNorm_mul_proj_le`). For small `c` the map `g` shrinks a vector whose degrees it raises. As
it keeps the norm on `V`, it lies in the big cell: some bounded `r ∈ V` differs from `a` in degree
`-1`, and `g r` differs from `a` in degree `1`. An eigenvector of `r` in `W` of degree `j` has
degrees `≤ j` for `h`, and its image has degrees `≥ j`; so `g` is bounded on it. In use
`g = c ^ h u c ^ (-h)` with `u` in the Galois image, `V = 𝔢` and `W = 𝔟 ρ`.
-/

open Matrix Submodule AbsoluteValue

namespace LieLattice

variable {n d : ℕ} {L : LieLattice n} {V W : Submodule ℂ (Fin n → ℂ)} {h k x : Fin n → ℂ}
  {a c : ℂˣ} {v : AbsoluteValue ℂ ℝ} [Fact (IsNonarchimedean v)] {b : ℝ} {i j : ℤ}
  {g : GL (Fin n) ℂ}

/-- **A congruence cancels a denominator.** Let the grading `h` have the degrees `-1, 0, 1`. Let the
Killing discriminant and the integers up to `2 d` be units up to `b` (`HasGoodReductionUpTo`). If
`a` is a unit and `b` bounds `(a - 1) h`, then `a ^ h` has norm at most `b ^ 3`, however large `h`
is. -/
theorem IsBoundedGrading.matrixNorm_gradingCocharacter_le (short : L.IsBoundedGrading 1 h)
    (hL : L.HasGoodReductionUpTo v d b) (unit : v a = 1)
    (le : v (a - 1) * v.supNorm h ≤ b) : v.matrixNorm (L.gradingCocharacter h a).1 ≤ b ^ 3 := by
  -- It is a polynomial in `N = (a - 1) ad h`.
  let N := L.ad ℂ ((a.1 - 1) • h)
  have eq : (L.gradingCocharacter h a).1 - 1 = (2⁻¹ * a.1⁻¹) • (N * N + (a.1 + 1) • N) :=
    short.matrix_ext fun k hk x hx ↦ by
      simp only [N, sub_mulVec, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, ad_mulVec,
        gradingCocharacter_mulVec short hx, smul_lie, lie_smul, mem_degreePart.1 hx]
      obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by grind
      all_goals
        match_scalars
        field
  have one_le := hL.one_le_bound
  have two : v 2⁻¹ ≤ b := by simpa using hL.inv_abs_intCast_le two_ne_zero (by grind [hL.dim_lt])
  have sum : v (a + 1) ≤ 1 := ((Fact.out : IsNonarchimedean v) _ _).trans (by simp [unit])
  have N_le : v.matrixNorm N ≤ b := by grw [matrixNorm_ad_le, supNorm_smul, le]
  have quadratic : v.matrixNorm (N * N + (a.1 + 1) • N) ≤ b * b :=
    matrixNorm_add_le_max.trans <| max_le (matrixNorm_mul_le_mul N_le N_le)
      (by grw [matrixNorm_smul, sum, N_le, one_le]; exact matrixNorm_nonneg)
  refine matrixNorm_le_of_sub_one_le ?_ (one_le_pow₀ one_le)
  grw [eq, matrixNorm_smul, map_mul, two, map_inv₀, unit, inv_one, mul_one, quadratic, pow_three]
  exact matrixNorm_nonneg

/-! ### Two gradings with opposite filtrations -/

namespace IsSemisimpleSubalgebra

omit [Fact (IsNonarchimedean v)]

variable (hV : L.IsSemisimpleSubalgebra V) (normal : h ∈ V.normalizer)
include hV normal

/-! Let `𝔤` be semisimple (`IsKilling`), and let the gradings `h` and `k` have the degrees
`-1, 0, 1` and normalise `V`. Their filtrations are *opposite* on `V`: for `i + j = 1` no vector of
`V` but zero has degrees `≥ i` for `h` and `≥ j` for `k`. The simplest example is `k = -h`. -/

variable (hL : L.IsKilling) (normal' : k ∈ V.normalizer) (short : L.IsBoundedGrading 1 h)
  (short' : L.IsBoundedGrading 1 k)
  (opposite : ∀ i j, i + j = 1 → Disjoint V (L.degreeGE h i ⊓ L.degreeGE k j))
include hL normal' short short' opposite

/-- Opposite filtrations span: for `i + j = 1` each vector of `V` is the sum of a vector of `V` with
degrees `≥ i` for `h` and one with degrees `≥ j` for `k`. -/
theorem le_degreeGE_sup_degreeGE (i j : ℤ) (sum : i + j = 1) :
    V ≤ V ⊓ L.degreeGE h i ⊔ V ⊓ L.degreeGE k j := fun x hx ↦ by
  -- By duality the two parts of `𝔤` and the complement of `V` span `𝔤`: a vector `w` orthogonal to
  -- them lies in `V` and has degrees `≥ j` for `h` and `≥ i` for `k`.
  have perp := killingPerp_killingPerp (hL.isUnit_killing ℂ)
  have all : x ∈ L.degreeGE h i ⊔ L.degreeGE k j ⊔ L.killingPerp V := by
    refine (perp _).le (mem_killingPerp.2 fun w hw ↦ ?_)
    have both := killingPerp_antitone le_sup_left hw
    obtain rfl : w = 0 := (opposite j i (by omega)).le_bot
      ⟨(perp V).le (killingPerp_antitone le_sup_right hw),
        (short.killingPerp_degrees hL).le (killingPerp_antitone le_sup_left both),
        (short'.killingPerp_degrees hL).le (killingPerp_antitone le_sup_right both)⟩
    exact zero_dotProduct _
  -- Project to `V`.
  obtain ⟨_, ⟨p, hp, q, hq, rfl⟩, r, hr, rfl⟩ := by simpa only [mem_sup] using all
  rw [← hV.nondegenerate.orthogonalProj_eq_self_iff.2 hx, mulVec_add, mulVec_add,
    hV.nondegenerate.orthogonalProj_eq_zero_iff.2 hr, add_zero]
  exact add_mem_sup (proj_mem_degrees normal hp) (proj_mem_degrees normal' hq)

/-- Let the filtrations of `h` and `k` be opposite on `V`, and let `a` be the projection of `h` to
`V`. For some `r ∈ V` the vector `r - a` has degrees `≥ 1` for `h`, and for each integer `i` the map
`ad r` is multiplication by `i` on the vectors of `V` with degrees `≥ i` for `h` and `≥ j = -i` for
`k`. -/
theorem exists_lie_eq_smul : ∃ r ∈ V, r - L.proj V *ᵥ h ∈ L.degreeGE h 1 ∧ ∀ i j : ℤ, i + j = 0 →
    ∀ x ∈ V, x ∈ L.degreeGE h i → x ∈ L.degreeGE k j → ⁅r, x⁆ = (i : ℂ) • x := by
  -- Split the projection as `y + r`, where `r` has degrees `≥ 0` for `k`.
  obtain ⟨y, hy, r, hr, eq : y + r = L.proj V *ᵥ h⟩ := mem_sup.1
    (hV.le_degreeGE_sup_degreeGE normal hL normal' short short' opposite 1 0 rfl
      (orthogonalProj_mem h))
  refine ⟨r, hr.1, by simpa [← eq] using hy.2, fun i j sum x hx ge ge' ↦ sub_eq_zero.1 ?_⟩
  -- Then `⁅r, x⁆ - i x` has degrees `> i` for `h` and `≥ -i` for `k`.
  have higher : ⁅r, x⁆ - (i : ℂ) • x ∈ L.degreeGE h (i + 1) := by
    rw [eq_sub_of_add_eq' eq, sub_lie,
      ← lie_eq_of_sub_mem_centralizer (hV.sub_proj_mem_centralizer normal) hx, sub_right_comm]
    exact sub_mem (lie_sub_smul_mem_degrees ge i) (lie_mem_degrees hy.2 ge)
  exact (opposite (i + 1) j (by omega)).le_bot
    ⟨sub_mem (hV.ad_mem r hr.1 x hx) (smul_mem _ _ hx), higher,
      sub_mem (lie_mem_degrees hr.2 ge') (smul_mem _ _ ge')⟩

/-- **Opposite gradings agree up to sign and terms of positive degree.** Let `a` and `a'` be the
projections of `h` and `k` to `V`. For some `r ∈ V` the vector `r - a` has degrees `≥ 1` for `h`,
and `-r - a'` has degrees `≥ 1` for `k`. Classically (this is not proved here) `r` grades `V`,
and its degree `0` is the Levi subalgebra in which the two opposite parabolic subalgebras meet. -/
theorem exists_sub_proj_mem_and_neg_sub_proj_mem :
    ∃ r ∈ V, r - L.proj V *ᵥ h ∈ L.degreeGE h 1 ∧ -r - L.proj V *ᵥ k ∈ L.degreeGE k 1 := by
  obtain ⟨r, hr, near, acts⟩ := hV.exists_lie_eq_smul normal hL normal' short short' opposite
  obtain ⟨r', hr', near', acts'⟩ := hV.exists_lie_eq_smul normal' hL normal short' short
    fun j i sum ↦ (opposite i j (by omega)).mono_right (inf_comm ..).le
  -- If the vector `r + r'` of `V` centralises `V`, it is zero.
  suffices central : r + r' ∈ V.centralizer by
    obtain rfl : r' = -r :=
      eq_neg_of_add_eq_zero_right (hV.eq_zero_of_mem_centralizer (add_mem hr hr') central)
    exact ⟨r, hr, near, near'⟩
  -- It acts by `i + j = 0` on the vectors with degrees `≥ i` for `h` and `≥ j` for `k`.
  have kills (i j) (sum : i + j = 0) {p} (mem : p ∈ V) (ge : p ∈ L.degreeGE h i)
      (ge' : p ∈ L.degreeGE k j) : ⁅r + r', p⁆ = 0 := by
    rw [add_lie, acts i j sum p mem ge ge', acts' j i (by omega) p mem ge' ge, ← add_smul,
      ← Int.cast_add, sum, Int.cast_zero, zero_smul]
  -- Each vector of `V` is a sum `p + m + q` of such vectors, for `i = 1, 0, -1`.
  have spans := hV.le_degreeGE_sup_degreeGE normal hL normal' short short' opposite
  intro x hx
  obtain ⟨p, hp, _, rest, rfl⟩ := mem_sup.1 (spans 1 0 rfl hx)
  obtain ⟨m, hm, q, hq, rfl⟩ := mem_sup.1 (spans 0 1 rfl rest.1)
  have ge : m ∈ L.degreeGE k 0 := (add_mem_cancel_right (mem_degrees_of_subset hq.2)).1 rest.2
  simp [-add_lie, kills 1 (-1) rfl hp.1 hp.2 (short'.mem_degrees p), kills 0 0 rfl hm.1 hm.2 ge,
    kills (-1) 1 rfl hq.1 (short.mem_degrees q) hq.2]

end IsSemisimpleSubalgebra

/-! ### Maps that keep the lattice of a grading

From here on the Killing discriminant and the integers up to `2 d` are units up to `b` (`good`), `h`
has the degrees `-1, 0, 1`, and its norm is at most `b`. -/

namespace HasGoodReductionUpTo

variable (good : L.HasGoodReductionUpTo v d b) (short : L.IsBoundedGrading 1 h)
  (h_le : v.supNorm h ≤ b)
include good short h_le

/-- **Raising the degree shrinks the norm.** Let `t = c ^ h` with `|c| ≤ 1`, and let `b` bound `‖h‖`
and the inverses of the Killing discriminant and of the small integers. Let `x` have degrees `≤ -j`
and `z` degrees `≥ i` for `h`. If `‖t⁻¹ z‖ ≤ ‖t⁻¹ x‖`, then `‖z‖ ≤ b ^ 8 |c| ^ (i + j) ‖x‖`. -/
theorem supNorm_le_of_mem_degreeGE (c_le : v c ≤ 1) (hx : x ∈ L.degreeGE (-h) j) {z}
    (hz : z ∈ L.degreeGE h i)
    (le : v.supNorm ((L.gradingCocharacter h c)⁻¹.1 *ᵥ z) ≤
      v.supNorm ((L.gradingCocharacter h c)⁻¹.1 *ᵥ x)) :
    v.supNorm z ≤ b ^ 8 * v c ^ (i + j) * v.supNorm x := by
  -- The map `t⁻¹` multiplies norms by about `|c| ^ j` at most on `x`, and `t` by
  -- `|c| ^ i` on `t⁻¹ z`.
  let t := L.gradingCocharacter h c
  have one_le := good.one_le_bound
  have lower : v.supNorm (t⁻¹.1 *ᵥ x) ≤ b ^ 4 * (v c ^ j * v.supNorm x) := by
    simpa [t, gradingCocharacter_neg short] using good.supNorm_gradingCocharacter_le
      (supNorm_neg.trans_le h_le) short.neg good.dim_lt.pos c_le hx
  have higher : t⁻¹.1 *ᵥ z ∈ L.degreeGE h i :=
    mulVec_mem_degrees (short.commute_gradingCocharacter (.refl _)).units_inv_right.symm hz
  calc _ ≤ b ^ 4 * (v c ^ i * v.supNorm (t⁻¹.1 *ᵥ z)) := by
        simpa only [t, GeneralLinearGroup.mulVec_inv_mulVec] using!
          good.supNorm_gradingCocharacter_le h_le short good.dim_lt.pos c_le higher
    _ ≤ _ := by
        grw [le, lower]
        exact le_of_eq (by simp [zpow_add₀, field])

/-! The hypotheses of the main result, that `g` is bounded on an algebra `W ⊇ V`. The automorphism
`g` preserves the norm `‖t⁻¹ x‖` of the lattice `t 𝒪ⁿ`, `t = c ^ h` (`twisted`). It maps the
semisimple algebra `V` to itself (`keeps`) and preserves the norm `‖x‖` of the lattice `𝒪ⁿ` on it
(`same`). -/

variable (twisted : ∀ x, v.supNorm ((L.gradingCocharacter h c)⁻¹.1 *ᵥ g.1 *ᵥ x) =
    v.supNorm ((L.gradingCocharacter h c)⁻¹.1 *ᵥ x))
  (aut : g ∈ L.autGroup ℂ) (hV : L.IsSemisimpleSubalgebra V)
  (keeps : Commute g.1 (L.proj V)) (same : ∀ x ∈ V, v.supNorm (g.1 *ᵥ x) = v.supNorm x)
include twisted aut hV keeps same

/-- **The big cell.** Let `g` keep the lattice `c ^ h 𝒪ⁿ` and the norm on `V`. Let `h` normalise
`V`, let `a` be its projection onto `V`, and let `|c| < 1 / b ^ 8`, where `b` bounds `‖h‖` and the
inverses of the Killing discriminant and of the small integers. Then for some `r ∈ V` with
`‖r‖ ≤ ‖a‖` the vector `a - r` has the degree `-1` for `h`, and `g r - a` has the degree `1`. For
`𝔰𝔩₂`: `g` is an upper triangular matrix times an integral lower unipotent one. -/
theorem exists_mulVec_sub_proj_mem (normal : h ∈ V.normalizer) (small : b ^ 8 * v c < 1) :
    let a := L.proj V *ᵥ h
    ∃ r ∈ V, a - r ∈ L.degreeGE (-h) 1 ∧ g.1 *ᵥ r - a ∈ L.degreeGE h 1 ∧
      v.supNorm r ≤ v.supNorm a := by
  -- The filtrations of `h' = g⁻¹ h` and `-h` are opposite on `V`: `‖x‖ ≤ b ^ 8 |c| ‖x‖` forces
  -- `x = 0`.
  intro a
  let h' := g⁻¹.1 *ᵥ h
  have one_le := good.one_le_bound
  have c_le : v c ≤ 1 := (le_mul_of_one_le_left (v.nonneg c) (one_le_pow₀ one_le)).trans small.le
  have moves {S x} (hx : x ∈ L.degrees h' S) : g.1 *ᵥ x ∈ L.degrees h S := by
    simpa [h'] using IsHom.mulVec_mem_degrees aut hx
  have opposite (i j) (sum : i + j = 1) : Disjoint V (L.degreeGE h' i ⊓ L.degreeGE (-h) j) :=
    disjoint_def.2 fun x hx ⟨ge, ge'⟩ ↦ by_contra fun ne ↦
      (mul_lt_of_lt_one_left (v.supNorm_pos ne) small).not_ge <| by
        simpa [same x hx, sum] using
          good.supNorm_le_of_mem_degreeGE short h_le c_le ge' (moves ge) (twisted x).le
  -- Let `r` be their common grading.
  have back (x) : x ∈ V → g⁻¹.1 *ᵥ x ∈ V :=
    hV.nondegenerate.mulVec_mem_of_commute keeps.units_inv_left
  have normal' : h' ∈ V.normalizer := mulVec_mem_transporter (inv_mem aut) back back h normal
  obtain ⟨r, hr, upper, lower⟩ := hV.exists_sub_proj_mem_and_neg_sub_proj_mem normal'
    good.isKilling (neg_mem normal) (short.map (inv_mem aut)) short.neg opposite
  replace lower : a - r ∈ L.degreeGE (-h) 1 := by simpa [mulVec_neg, neg_add_eq_sub] using lower
  replace upper : g.1 *ᵥ r - a ∈ L.degreeGE h 1 := by
    simpa [mulVec_sub, h', ← mul_assoc, keeps.eq, -coe_units_inv] using moves upper
  refine ⟨r, hr, lower, upper, le_of_not_gt fun large ↦ ?_⟩
  -- Let `r` be larger than `a`. Both have degrees `≤ 0`. In the lattice of `t = c ^ h` the vector
  -- `y = g r - a` of positive degrees is no larger than one of them. So it is smaller than `r`.
  set y := g.1 *ᵥ r - a
  let t := L.gradingCocharacter h c
  have ha : a ∈ L.degreeGE (-h) 0 :=
    mem_degrees_neg (proj_mem_degrees normal self_mem_degreePart_zero).2
  have hr' : r ∈ L.degreeGE (-h) 0 := (sub_mem_iff_right _ ha).1 (mem_degrees_of_subset lower)
  have y_le : v.supNorm y ≤ b ^ 8 * v c * v.supNorm r := by
    obtain le | le : v.supNorm (t⁻¹.1 *ᵥ y) ≤ v.supNorm (t⁻¹.1 *ᵥ r) ∨
        v.supNorm (t⁻¹.1 *ᵥ y) ≤ v.supNorm (t⁻¹.1 *ᵥ a) := by
      grw [← le_max_iff, mulVec_sub, supNorm_sub_le_max, twisted]
    · simpa using good.supNorm_le_of_mem_degreeGE short h_le c_le hr' upper le
    · grw [good.supNorm_le_of_mem_degreeGE short h_le c_le ha upper le, large, add_zero, zpow_one]
  have y_lt : v.supNorm y < v.supNorm r :=
    y_le.trans_lt (mul_lt_of_lt_one_left (supNorm_nonneg.trans_lt large) small)
  -- But `g r = a + y` has the norm of `r`.
  have r_le : v.supNorm r ≤ max (v.supNorm a) (v.supNorm y) := by
    grw [← supNorm_add_le_max, add_sub_cancel, same r hr]
  exact (max_lt large y_lt).not_ge r_le

/-- **A lattice that is kept in `V` is nearly kept in `W`.** Let `h` have the degrees `-1, 0, 1`.
Let the automorphism `g` keep the lattice `c ^ h 𝒪ⁿ`, the semisimple algebra `V` and the norm on
`V`. Let it also keep the semisimple algebra `W ⊇ V`, on which `h` acts as its projection to `V`.
Let `b` bound `‖h‖`, the norm of the projection `π` onto `W`, and the inverses of the Killing
discriminant and of the integers up to `2 d` (`HasGoodReductionUpTo`). Then `‖g π‖ ≤ b ^ 25`; the
exponent collects the losses in the proof. -/
theorem matrixNorm_mul_proj_le (hW : L.IsSemisimpleSubalgebra W) (le : V ≤ W)
    (keeps' : Commute g.1 (L.proj W)) (bounded : v.matrixNorm (L.proj W) ≤ b)
    (acts : h - L.proj V *ᵥ h ∈ W.centralizer) : v.matrixNorm (g.1 * L.proj W) ≤ b ^ 25 := by
  -- Nothing changes if `h, c` are replaced by `-h, c⁻¹`.
  wlog c_le : v c ≤ 1 generalizing h c
  · exact this (c := c⁻¹) short.neg (supNorm_neg.trans_le h_le)
      (by simpa only [gradingCocharacter_neg short, map_inv, inv_inv] using twisted)
      (by simpa only [mulVec_neg, neg_sub'] using neg_mem acts)
      (by simpa using inv_le_one_of_one_le₀ (le_of_not_ge c_le))
  have one_le := good.one_le_bound
  obtain large | small := le_or_gt 1 (b ^ 8 * v c)
  · -- If `c` is nearly a unit, use that all degrees lie between `-1` and `1`.
    have inv_le : (v c)⁻¹ ≤ b ^ 8 := (inv_le_iff_one_le_mul₀ (v.pos c.ne_zero)).2 large
    have g_le : v.matrixNorm g.1 ≤ b ^ 8 * (v c)⁻¹ ^ 2 :=
      matrixNorm_le_of_forall_supNorm_mulVec_le (by positivity) fun x ↦ by
        simpa using! good.supNorm_le_of_mem_degreeGE (i := -1) (j := -1) short h_le c_le
          (short.neg.mem_degrees x) (short.mem_degrees _) (twisted x).le
    grw [matrixNorm_mul_le_mul g_le bounded, inv_le, ← pow_mul, ← pow_add, ← pow_succ]
  -- Otherwise let `r = a - w` and `g r = a + y`, with `w` of degree `-1` (`hw`) and `y` of degree
  -- `1` (`hy`). The grading `-h + w` is bounded.
  let a := L.proj V *ᵥ h
  have a_mem : a ∈ V := orthogonalProj_mem h
  have normal : h ∈ V.normalizer :=
    mem_transporter_of_sub_mem_centralizer acts le (hV.ad_mem a a_mem)
  obtain ⟨r, hr, hw, hy, r_le : _ ≤ v.supNorm a⟩ :=
    good.exists_mulVec_sub_proj_mem short h_le twisted aut hV keeps same normal small
  set w := a - r
  set y := g.1 *ᵥ r - a
  have graded : L.IsBoundedGrading 1 (-h + w) := short.neg.add hw
  have sum_le : v.supNorm (-h + w) ≤ b ^ 2 := by
    grw [supNorm_add_le_max, supNorm_neg, supNorm_sub_le_max, r_le, max_self,
      ← hW.orthogonalProj_eq_of_sub_mem_centralizer (le a_mem) acts,
      supNorm_mulVec_le_of_le bounded,
      h_le, ← sq, max_eq_right (le_self_pow₀ one_le two_ne_zero)]
  -- So it is enough to bound `g z` for `z = π x` with `x`, and so `z`, of one degree `j` for
  -- `-h + w`.
  suffices ∀ j, ∀ x ∈ L.degreePart (-h + w) j,
      v.supNorm ((g.1 * L.proj W) *ᵥ x) ≤ b ^ 9 * v.supNorm x by
    calc _ ≤ (b ^ 2) ^ 4 * b ^ 9 :=
          (good.mono (le_self_pow₀ one_le two_ne_zero)).matrixNorm_le_of_homogeneous sum_le graded
            good.dim_lt.pos (by positivity) fun j _ ↦ this j
      _ ≤ _ := by grw [← pow_mul, ← pow_add, show 2 * 4 + 9 ≤ 25 by simp]
  intro j x hx
  set z := L.proj W *ᵥ x
  -- On `W` the grading `-h + w` acts as `-r`, and `h + y` acts as `g r`.
  have as_neg : -h + w - -r ∈ W.centralizer := by
    simpa [w, neg_add_eq_sub, sub_add_eq_add_sub] using neg_mem acts
  have as_image : h + y - g.1 *ᵥ r ∈ W.centralizer := by
    simpa [y, add_sub_assoc, ← sub_eq_add_neg] using acts
  obtain ⟨mem, degree⟩ : z ∈ W ⊓ L.degreePart (-h + w) j := proj_mem_degrees
    (mem_transporter_of_sub_mem_centralizer as_neg le_rfl (hW.ad_mem _ (le (neg_mem hr)))) hx
  -- The vector `g z` has the degree `-j` for `h + y`. Neither `w` nor `y` changes the filtration.
  have degree' : g.1 *ᵥ z ∈ L.degreePart (h + y) (-j) := by
    have eigen : ⁅r, z⁆ = -((j : ℂ) • z) := by
      simp [← mem_degreePart.1 degree, lie_eq_of_sub_mem_centralizer as_neg mem, -add_lie]
    rw [mem_degreePart]
    calc ⁅h + y, g.1 *ᵥ z⁆ = g.1 *ᵥ ⁅r, z⁆ := by
          rw [IsHom.mulVec_lie aut, lie_eq_of_sub_mem_centralizer as_image
            (hW.nondegenerate.mulVec_mem_of_commute keeps' mem)]
      _ = _ := by simp [eigen, mulVec_neg, mulVec_smul]
  calc _ ≤ b ^ 8 * v.supNorm z := by
        simpa [z] using good.supNorm_le_of_mem_degreeGE short h_le c_le
          ((short.neg.degreeGE_add hw j).le (mem_degrees_of_subset degree))
          ((short.degreeGE_add hy (-j)).le (mem_degrees_of_subset degree')) (twisted z).le
    _ ≤ _ := by grw [supNorm_mulVec_le_of_le bounded, ← mul_assoc, ← pow_succ]

end HasGoodReductionUpTo

end LieLattice
