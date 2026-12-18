import Lib.Chevalley.RootSystem.Coroot

/-!
# Cartan integers and the Dynkin diagram

This file proves basic facts on the Cartan integers `⟨β, α^∨⟩` of a root system. The roots are those
of `H`, a split semisimple Lie algebra over `ℤ` of dimension `n` and rank `l` with a Chevalley
basis. The `i`-th basis vector has the weight `H.wt i`, a root or zero written in the simple roots,
and the coroot `H.coroot i`. The value of this weight on a coweight `ν` is `H.degree ν i`, and the
*norm* of `ν` is `H.form ν ν` for the Killing form.

If `α ≠ β` are roots and `α` is at least as long as `β`, then `⟨β, α^∨⟩ ≤ 1`
(`degree_coroot_le_one`). The Cartan matrix has nonzero determinant (`det_cartanMatrix_ne_zero`).
The Weyl group permutes the coroots as it permutes the roots (`coroot_smul`). All three follow
from the positive definiteness of the Killing form. They are used, among other places, in
`Lib.Chevalley.RootSystem.Irreducible`, `Lib.Chevalley.RootSystem.Minuscule` and
`Lib.Chevalley.RootSystem.ReflectionGroup`.
-/

open Matrix

namespace ChevalleyLattice

variable {n : ℕ} {H : ChevalleyLattice n} {i k : Fin n} {ν μ : Fin H.rank → ℤ}

/-! ### Cartan integers -/

theorem form_add_self (ν μ : Fin H.rank → ℤ) :
    H.form (ν + μ) (ν + μ) = H.form ν ν + 2 * H.form ν μ + H.form μ μ := by
  simp only [map_add, LinearMap.add_apply, H.form_comm μ ν]
  ring

theorem form_sub_self (ν μ : Fin H.rank → ℤ) :
    H.form (ν - μ) (ν - μ) = H.form ν ν - 2 * H.form ν μ + H.form μ μ := by
  simpa [sub_eq_add_neg] using H.form_add_self ν (-μ)

/-- The norm along the line through `ν` in the direction `α^∨`. It is that of `ν` only at `ν` and at
its reflection in `α`, and smaller between them. -/
theorem form_sub_smul_coroot (ν) (a : ℤ) (i) : H.form (ν - a • H.coroot i) (ν - a • H.coroot i) =
    H.form ν ν - a * (H.degree ν i - a) * H.form (H.coroot i) (H.coroot i) := by
  simp only [form_sub_self ν, map_smul, LinearMap.smul_apply, smul_eq_mul, H.form_comm ν]
  linear_combination -a * H.two_mul_form_coroot i ν

/-- A coweight is orthogonal to a coroot if and only if the root vanishes on it. -/
theorem form_coroot_eq_zero_iff : H.form (H.coroot i) ν = 0 ↔ H.degree ν i = 0 := by
  -- The two sides are positive together, and negative together.
  have pos : 0 < H.form (H.coroot i) ν ↔ 0 < H.degree ν i := form_coroot_pos_iff
  have neg : H.form (H.coroot i) ν < 0 ↔ H.degree ν i < 0 := by
    simpa using form_coroot_pos_iff (i := i) (ν := -ν)
  omega

/-- If the Cartan integer `⟨β, α^∨⟩` is not zero, neither is `⟨α, β^∨⟩`. -/
theorem degree_coroot_ne_zero_symm (ne : H.degree (H.coroot i) k ≠ 0) :
    H.degree (H.coroot k) i ≠ 0 := by
  rwa [Ne, ← form_coroot_eq_zero_iff, form_comm, form_coroot_eq_zero_iff]

/-- Let `α` and `β` be the weights of distinct basis vectors `i` and `k`. If the norm of `α^∨` is at
most that of `β^∨` (for roots: `α` is at least as long as `β`), then `⟨β, α^∨⟩ ≤ 1`. -/
theorem degree_coroot_le_one (ne : k ≠ i)
    (le : H.form (H.coroot i) (H.coroot i) ≤ H.form (H.coroot k) (H.coroot k)) :
    H.degree (H.coroot i) k ≤ 1 := by
  -- Otherwise the difference of the coroots has norm at most zero, so the coroots are equal.
  by_contra! large
  have root : H.wt k ≠ 0 := wt_ne_zero_of_degree_ne_zero (one_pos.trans large).ne'
  have pos : 0 < H.form (H.coroot k) (H.coroot k) := form_coroot_pos root
  have same : H.coroot k = H.coroot i := H.eq_of_form_sub_self_nonpos <| by
    rw [form_sub_self, two_mul_form_coroot]
    nlinarith [mul_le_mul_of_nonneg_left large.le pos.le]
  -- The coroot determines the root.
  have degree_eq (ν) : H.degree ν k = H.degree ν i := mul_left_cancel₀ pos.ne' <| by
    rw [← two_mul_form_coroot, same, two_mul_form_coroot]
  exact ne (H.eq_of_wt_eq k i (dotProduct_eq _ _ degree_eq) root)

/-! ### The Dynkin diagram -/

/-- No two coefficients of a root in the basis of simple roots have opposite signs. -/
theorem mul_wt_nonneg (i a b) : 0 ≤ H.wt i a * H.wt i b :=
  mul_nonneg_iff.2 ((H.nonneg_or_nonpos i).imp (fun le ↦ ⟨le a, le b⟩) fun le ↦ ⟨le a, le b⟩)

/-- The Cartan integer of two distinct simple roots is at most zero. -/
theorem coroot_simpleRoot_nonpos {a b} (ne : a ≠ b) : H.coroot (H.simpleRoot a) b ≤ 0 := by
  -- Otherwise their difference would be a root with coefficients of opposite signs.
  by_contra! acute
  obtain ⟨k, sum⟩ :=
    H.exists_wt_eq_add_of_degree_coroot_pos (i := H.simpleRoot a) (k := H.simpleRoot b) (by simpa)
  simpa [← sub_eq_of_eq_add' sum, ne, ne.symm] using H.mul_wt_nonneg k a b

/-- Let `β = ∑ βₐ αₐ` be a nonzero element of the root lattice, written in the simple roots `αₐ`.
Then `βₐ ⟨β, αₐ^∨⟩ > 0` for some `a`: one of the terms `βₐ αₐ` makes an acute angle with `β`. -/
theorem exists_mul_dotProduct_coroot_pos {β : Fin H.rank → ℤ} (ne : β ≠ 0) :
    ∃ a, 0 < β a * β ⬝ᵥ H.coroot (H.simpleRoot a) := by
  -- The combination `t` of the simple coroots is dual to a multiple of `β`.
  by_contra! obtuse
  obtain ⟨r, small, dual⟩ := H.exists_mul_form_coroot_eq le_rfl
  have pos := (9 * n).factorial_pos
  let t := ∑ a, (β a * r (H.simpleRoot a)) • H.coroot (H.simpleRoot a)
  replace dual (ν) : H.form t ν = (9 * n).factorial * β ⬝ᵥ ν := by
    simp [t, mul_assoc, dual, dotProduct, Finset.mul_sum, mul_left_comm (β _), -zsmul_eq_mul]
  -- So `t ≠ 0` and `β` is positive on `t`.
  have t_ne : t ≠ 0 := fun zero ↦ ne (by simpa [zero, pos.ne'] using dual β)
  have nonpos : β ⬝ᵥ t ≤ 0 := by
    simp only [t, dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_right_comm _ (r _)]
    exact Finset.sum_nonpos fun a _ ↦ mul_nonpos_of_nonpos_of_nonneg (obtuse a) (small _).1
  nlinarith [dual t, H.form_self_pos t_ne]

/-- The Cartan matrix, whose columns are the simple coroots written in the fundamental coweights,
has nonzero determinant. -/
theorem det_cartanMatrix_ne_zero : (of fun a b ↦ H.coroot (H.simpleRoot b) a).det ≠ 0 := by
  intro zero
  obtain ⟨β, ne, relation⟩ := exists_vecMul_eq_zero_iff.2 zero
  obtain ⟨a, pos⟩ := H.exists_mul_dotProduct_coroot_pos ne
  exact right_ne_zero_of_mul pos.ne' (congrFun relation a)

/-! ### The action of the Weyl group on roots and coroots -/

theorem smul_oppositeRoot (w : H.weylGroup) (i : Fin n) :
    w • H.oppositeRoot i = H.oppositeRoot (w • i) :=
  smul_eq_iff.2 ⟨by simp, fun zero ↦ by rw [smul_of_wt_eq_zero w (by simpa using zero)]⟩

/-- The reflection of the root `β` in the root `α` is `β - ⟨β, α^∨⟩ α`. -/
theorem degree_reflection_smul (i k : Fin n) (ν : Fin H.rank → ℤ) :
    H.degree ν (H.reflection i • k) = H.degree ν k - H.degree (H.coroot i) k * H.degree ν i := by
  rw [← degree_reflection, degree_apply, reflection_inv]

/-- The Weyl group permutes the coroots as it permutes the roots. -/
@[simp] theorem coroot_smul (w : H.weylGroup) (i : Fin n) :
    H.coroot (w • i) = w (H.coroot i) := by
  by_cases root : H.wt i = 0
  · simp [coroot_eq_zero, root]
  -- Both sides `x` and `y` are dual to the root `w • i`, which is two on them. So `(x, y)` is the
  -- norm of each, and `x - y` has norm zero.
  set x := H.coroot (w • i)
  set y := w (H.coroot i)
  have dual : ∀ ν, 2 * H.form y ν = H.form y y * H.degree ν (w • i) :=
    w.1.surjective.forall.2 fun ν ↦ by simp [y, form_map_map, two_mul_form_coroot]
  have left : H.form x y = H.form x x := by
    simpa [y, degree_coroot_self root, mul_comm] using H.two_mul_form_coroot (w • i) y
  have right : H.form y x = H.form y y := by
    simpa [x, degree_coroot_self, root, mul_comm] using dual x
  exact H.eq_of_form_sub_self_nonpos (by simp [left, right])

/-- If `ν` is minuscule and `⟨α, ν⟩ = 1`, then `|⟨β, ν⟩ - ⟨β, α^∨⟩| ≤ 1` for every root `β`. -/
theorem abs_degree_sub_degree_coroot_le_one (hν : ν ∈ H.minuscule) (one : H.degree ν i = 1)
    (k : Fin n) :
    |H.degree ν k - H.degree (H.coroot i) k| ≤ 1 := by
  simpa only [degree_reflection, one, mul_one] using apply_mem_minuscule (H.reflection i) hν k

end ChevalleyLattice
