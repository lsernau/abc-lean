import Lib.LinearAlgebra.Determinant.Cramer
import New.Vojta.TangentLifting.Defs

/-!
# Moving spaces, and relations between moving polynomials

This file shows when multilinear relations between polynomials may be differentiated with bounds at
a place, for the one-variable step of the tangent lifting theorem. Let `w` be a place of a number
field `F` and `c ∈ F`. A dual number `s + ε s′ ∈ F[ε]` has the *position* `s` and the *velocity*
`s′`. A set of them is *slow* with the bound `r` if, whenever `a ∈ F` brings all positions to
absolute value at most one, the multiples by `a + ε c ord(a) a` (`withLogDeriv`; `ord = 0` at
infinity) have velocities at most `r` (`IsSlow`).

What is needed. A relation `∑ τ I p I = 0` between products `p I` of polynomials at rest becomes
`ε G` when the coefficients move, and `G(y)` must be small. This can fail: for `X` and `X + ε t′`,
both divided by `y`, the difference is `ε t′ / y`. It is governed by how fast the span of the
products and their coordinates in it move, that is, by Plücker coordinates; here the minor of `X`
and `X + t` is `± t`, and `t = 0` is slow only if `t′ = 0`. A linear form `u` that is evaluation at
`y` modulo `ε` sends `ε G` to `ε G(y)`, so `G(y)` is small if the `u (p I)` have small `ε`-parts
(`HasSlowEvaluation`). One cannot simply evaluate at a point `y + ε y′`, as a good `y′` is what
`OneVariable` has to find. A linear form has a free parameter for each power of `X`, and linear
algebra provides it.

Main result (`IsSlow.exists_isSlow_vecMul`): if the maximal minors of a matrix over `F[ε]` of full
rank modulo `ε` form a slow set, then each vector of its row space modulo `ε` lifts to one whose
entries form a slow set, by Cramer's rule at the largest minor.
Apply this to the matrix of coefficients of the
products of given polynomials (`coeffMatrix`): evaluation at a point can be changed, by a multiple
of `ε`, to a linear form that is slow on the products (`exists_dual_isSlow`), and then to one that
gives products of bounded factors small velocities (`exists_dual_abs_snd_prod_le`). `ScalingFactors`
proves this property (`HasSlowEvaluation`) and `OneVariable` assumes it;
`Foliation.SecondFundamentalForm` uses the main result. The exponent `w.arch` is `1` at infinite
places and `0` at primes.
-/

open NumberField TrivSqZeroExt DualNumber Set Polynomial Matrix Function

namespace Vojta.TangentLift

variable {F m J ι κ : Type} [Field F] [NumberField F] {w : Place F} {c : F} {r : ℝ}

/-- **Scaling by the largest member.** Let a finite slow family `Z` (`IsSlow`) have a member that is
not zero modulo `ε`. Then some member (in the proof, the largest) has a position `γ ≠ 0` such that
the multiples of all members by `b + ε c ord(b) b`, for `b = a / γ` with `|a| ≤ 1`, have velocities
(`ε`-parts) at most `r`. -/
theorem IsSlow.exists_abs_snd_div_mul_le [Finite J] {Z : J → F[ε]} (slow : IsSlow w c r (range Z))
    {j₁} (ne : (Z j₁).fst ≠ 0) : ∃ p, (Z p).fst ≠ 0 ∧
      ∀ a, w.abs a ≤ 1 → ∀ j, w.abs (withLogDeriv w c (a / (Z p).fst) * Z j).snd ≤ r := by
  obtain ⟨p, ne, largest⟩ :=
    exists_ne_zero_forall_map_le w.abs (c := fun j ↦ (Z j).fst) (ne_iff.2 ⟨j₁, ne⟩)
  refine ⟨p, ne, fun a a_le j ↦ slow _ (forall_mem_range.2 fun i ↦ ?_) _ ⟨j, rfl⟩⟩
  grw [map_mul, largest, ← map_mul, div_mul_cancel₀ _ ne, a_le]

/-- **Moving spaces.** Let `C` be a matrix over `F[ε]` with `#m` rows whose maximal minors are not
all zero modulo `ε` and form a slow set with the bound `r` (`IsSlow`). Then each vector `y C` of the
row space modulo `ε` lifts to a slow vector of the row space: the coefficients `y` lift to `u` over
`F[ε]` such that the entries of `u C` form a slow set, with the bound `r` at a prime and `#m r` at
infinity. -/
theorem IsSlow.exists_isSlow_vecMul [Fintype m] [DecidableEq m] [Finite J] {C : Matrix m J F[ε]}
    (slow : IsSlow w c r (range C.maximalMinor)) {p₁ : m → J} (ne : (C.maximalMinor p₁).fst ≠ 0)
    (y : m → F) : ∃ u : m → F[ε], (∀ l, (u l).fst = y l) ∧
      IsSlow w c (Fintype.card m ^ w.arch * r) (range (u ᵥ* C)) := by
  -- Let the columns `p` have the largest minor `Δ`, and let `x` be the entries of `y C` there.
  obtain ⟨p, ne, ratio⟩ := slow.exists_abs_snd_div_mul_le ne
  set Δ := (C.maximalMinor p).fst
  let A := C.submatrix id p
  let x := (inl ∘ y) ᵥ* A
  -- By Cramer's rule `y C` combines minors with the coefficients `x / Δ`. Lift these to `F[ε]` by
  -- `withLogDeriv`.
  let u := (fun l ↦ withLogDeriv w c ((x l).fst / Δ)) ᵥ* A.adjugate
  have position (l) : (u l).fst = y l :=
    calc _ = ((x ᵥ* A.adjugate) l).fst / Δ := by
          simp [u, vecMul, dotProduct, fst_sum, Finset.sum_div, div_mul_eq_mul_div]
      _ = _ := by simp [x, mul_adjugate, vecMul_smul, show A.det.fst = Δ from rfl, ne]
  have cramer (j) :
      (u ᵥ* C) j = ∑ l, withLogDeriv w c ((x l).fst / Δ) * C.maximalMinor (update p l j) := by
    simp_rw [← adjugate_submatrix_mul_apply_eq_maximalMinor, u, vecMul_vecMul]
    rfl
  -- If `a` brings the vector to size at most one, then the minors are scaled by the `a x l / Δ`,
  -- with `|a x l| ≤ 1`.
  refine ⟨u, position, ?_⟩
  rintro a bounded _ ⟨j, rfl⟩
  have integral (l) : w.abs (a * (x l).fst) ≤ 1 := by
    simpa [x, A, vecMul, dotProduct, fst_sum, position] using bounded _ ⟨p l, rfl⟩
  simp_rw [cramer, Finset.mul_sum, snd_sum, ← mul_assoc, ← map_mul, ← mul_div_assoc]
  exact w.abs.sum_le_card_pow_arch_mul (slow.nonneg ⟨p, rfl⟩) fun l _ ↦ ratio _ (integral l) _

/-! ### Relations between moving polynomials -/

/-- The matrix with `D + 1` rows whose columns list the coefficients, up to the degree `D`, of the
polynomials `x j` and of the monomials `η X ^ i`, `i ≤ D`. For `x j` of degree at most `D`, the row
vector of the powers of `z` times this matrix lists the values of these polynomials at `z`. The
monomials give full rank if `η` is a unit, and their values are bounded if `η` is small. Example:
for `A = X` and `Q = X ^ 2 - s` the products are `1`, `A`, `Q`, `A Q`, and `D = 3`. The columns `Q`,
`A`, `η X ^ 2`, `η X ^ 3` have the minor `-s η ^ 2`, and every nonzero maximal minor is
`± s ^ a η ^ b`. So the velocities of the minors are governed by those of `s` and `η`. -/
noncomputable def coeffMatrix {R : Type} [CommRing R] (D : ℕ) (x : J → R[X]) (η : R) :
    Matrix (Fin (D + 1)) (J ⊕ Fin (D + 1)) R :=
  fromCols (of fun i j ↦ (x j).coeff i) (diagonal fun _ ↦ η)

/-- **Evaluation lifts to a linear form with slow values.** Let the `x j` be finitely many
polynomials over `F[ε]` of degree at most `D`, one of them `1`. Add the monomials `X ^ i`, `i ≤ D`,
scaled by `η + ε c ord(η) η` (`withLogDeriv`). For each `η ∈ F` let the maximal minors of the matrix
of coefficients (`coeffMatrix`) form a slow set with the bound `r` (`IsSlow`). Then for each `z`
some `F[ε]`-linear form `u` on `F[ε][X]` agrees modulo `ε` with evaluation at `z`, and the `u (x j)`
form a slow set, with the bound `r` at a prime and `(D + 1) r` at infinity. This is the theorem on
moving spaces for the vector of values at `z`; it is used with the products of given polynomials as
the `x j`. -/
theorem exists_dual_isSlow [Finite J] {x : J → F[ε][X]} {D : ℕ}
    (degree : ∀ j, (x j).natDegree ≤ D) (one : 1 ∈ range x)
    (slow : ∀ η, IsSlow w c r (range (coeffMatrix D x (withLogDeriv w c η)).maximalMinor))
    (z : F[ε]) :
    ∃ u : Module.Dual F[ε] F[ε][X], (∀ P, (u P).fst = (P.eval z).fst) ∧
      IsSlow w c ((D + 1 : ℕ) ^ w.arch * r) (range (u ∘ x)) := by
  -- Modulo `ε` the values of the columns of the matrix `C` at `z` form the vector `y C`, for the
  -- powers `y` of `z`. It lifts to a slow vector `y' C`. Let `1 / η` be the largest power.
  let y (l : Fin (D + 1)) := z.fst ^ l.val
  obtain ⟨l₀, ne, largest⟩ :=
    exists_ne_zero_forall_map_le w.abs (c := y) (ne_iff.2 ⟨0, by simp [y]⟩)
  let η := withLogDeriv w c (y l₀)⁻¹
  let C := coeffMatrix D x η
  -- The columns `.inl j` belong to the `x j`. The columns `.inr l` form `η` times the unit matrix.
  have left (v j) : (v ᵥ* C) (.inl j) = ∑ l, v l * (x j).coeff l := rfl
  have right (v l) : (v ᵥ* C) (.inr l) = v l * η := by simp [C, coeffMatrix, mul_comm]
  have full : (C.maximalMinor .inr).fst ≠ 0 := by
    have diagonal : C.maximalMinor .inr = ∏ _ : Fin (D + 1), η := det_diagonal
    simp [diagonal, η, ne]
  obtain ⟨y', position, moves⟩ := (slow _).exists_isSlow_vecMul full y
  -- Let `u` be evaluation with the `y' l` in place of the powers of `z`.
  let u := leval z + ∑ l, (y' l - z ^ l.val) • lcoeff F[ε] l
  have agree (P) : (u P).fst = (P.eval z).fst := by simp [u, fst_sum, position, y]
  have entry (j) : u (x j) = (y' ᵥ* C) (.inl j) := by
    have expand : (x j).eval z = ∑ l : Fin (D + 1), z ^ l.val * (x j).coeff l := by
      simp [eval_eq_sum_range' (Nat.lt_succ_of_le (degree j)), Finset.sum_range, mul_comm]
    simp [u, left, expand, sub_mul]
  -- Let `a` bring the `u (x j)` to size at most one. As one of them is `1` modulo `ε`, `|a| ≤ 1`,
  -- so `a` does the same for the other entries of `y' C`, which are `y l / y l₀` modulo `ε`.
  refine ⟨u, agree, ?_⟩
  rintro a bounded _ ⟨j, rfl⟩
  obtain ⟨j₁, one⟩ := one
  have a_le : w.abs a ≤ 1 := by simpa [agree, one] using bounded _ ⟨j₁, rfl⟩
  have integral : ∀ j, w.abs (a * ((y' ᵥ* C) j).fst) ≤ 1
    | .inl j => by simpa [entry] using bounded _ ⟨j, rfl⟩
    | .inr l => by
      have ratio : ((y' ᵥ* C) (.inr l)).fst = y l * (y l₀)⁻¹ := by simp [right, η, position]
      grw [ratio, map_mul, a_le, one_mul, map_mul, largest l, map_inv₀, mul_inv_le_one]
  simpa [entry] using moves a (forall_mem_range.2 integral) _ ⟨.inl j, rfl⟩

/-- **Products of bounded factors have small `ε`-parts.** Let the `x k` be finitely many polynomials
over `F[ε]`. Let a linear form `u` agree modulo `ε` with evaluation at `z`, and let its values on
all products of distinct `x k` form a slow set with the bound `r` (`IsSlow`). Let the `x k` with
`k ∈ K` have values of absolute value at most `M ≥ 1` at `z` modulo `ε`; the others may be large.
Then some linear form agrees modulo `ε` with evaluation at `z`, and its values on all products of
distinct `x k`, `k ∈ K`, times any `a + ε c ord(a) a` with `|a| ≤ 1`, have `ε`-parts at most
`M ^ #K r`. Slowness bounds `ε`-parts only relative to the largest product; this gives the absolute
bound required in `HasSlowEvaluation`. -/
theorem exists_dual_abs_snd_prod_le [Finite κ] {x : κ → F[ε][X]} {z : F[ε]}
    {u : Module.Dual F[ε] F[ε][X]} (position : ∀ P, (u P).fst = (P.eval z).fst)
    (slow : IsSlow w c r (range fun I : Finset κ ↦ u (I.prod x)))
    {K : Finset κ} {M : ℝ} (hM : 1 ≤ M) (values : ∀ k ∈ K, w.abs ((x k).eval z).fst ≤ M) :
    ∃ u' : Module.Dual F[ε] F[ε][X], (∀ P, (u' P).fst = (P.eval z).fst) ∧ ∀ I ⊆ K,
      ∀ a, w.abs a ≤ 1 → w.abs (u' (withLogDeriv w c a • I.prod x)).snd ≤ M ^ K.card * r := by
  -- Let the product over `L` have the largest value `γ`. Divided by it, all have small velocities.
  classical
  let v (I : Finset κ) := ((I.prod x).eval z).fst
  obtain ⟨L, ne, ratio⟩ := slow.exists_abs_snd_div_mul_le (j₁ := ∅) (by simp [position])
  rw [position] at ne ratio
  set γ := v L
  -- Let `H` be `1 / γ` times the factors in `L` outside `K`. Multiplied by `H`, the products in
  -- question are among these.
  let H := withLogDeriv w c γ⁻¹ • (L \ K).prod x
  have velocity (I) (hI : I ⊆ K) (a) (ha : w.abs a ≤ 1) :
      w.abs (u (H * withLogDeriv w c a • I.prod x)).snd ≤ r := by
    simpa [H, Finset.prod_union (Finset.sdiff_disjoint.mono_right hI), div_eq_mul_inv, mul_assoc]
      using ratio a ha (L \ K ∪ I)
  -- The value of `H` is the inverse of the product over `L ∩ K`, whose factors are at most `M`.
  have inverse : v (L ∩ K) * (H.eval z).fst = 1 := by
    simp only [H, v, eval_smul, smul_eq_mul, fst_mul, fst_withLogDeriv]
    rw [mul_left_comm, ← fst_mul, ← eval_mul, Finset.prod_inter_mul_prod_sdiff, inv_mul_cancel₀ ne]
  have inside : w.abs (v (L ∩ K)) ≤ M ^ K.card := by
    simp only [v, eval_prod, fst_prod, map_prod]
    grw [← Finset.card_le_card L.inter_subset_right, ← Finset.prod_const]
    gcongr with k hk
    exact values k (L.inter_subset_right hk)
  -- So take the form `P ↦ u (H P) / H(z)`.
  refine ⟨v (L ∩ K) • u ∘ₗ .mulLeft _ H, fun P ↦ ?_, fun I hI a ha ↦ ?_⟩
  · simp [position, ← mul_assoc, inverse]
  · simpa using mul_le_mul inside (velocity I hI a ha) (w.abs.nonneg _) (by positivity)

variable (w c r) in
/-- The polynomials `P i` over `F[ε]` have a *slow evaluation* at `y ∈ F` with the bound `r`:
evaluation at `y` can be changed, by a multiple of `ε`, so that products of the `P i` have small
`ε`-parts. Precisely, let any numbers `a i` bring the values `P i (y)` modulo `ε` to absolute value
at most one, and scale `P i` by `ã = a + ε c ord(a) a` for `a = a i`. Then some linear form `u`
agrees modulo `ε` with evaluation at `y`, and its values on all products of distinct scaled `P i`
have `ε`-parts at most `r`. As `u` is evaluation on multiples of `ε`, a multilinear relation between
the `P i` that holds modulo `ε` may be differentiated at `y` with an error bounded by a multiple of
`r` (`isSlow_of_newtonStep_le`). Example: let `x ^ 2 = s ≠ 0`, `y = x`, `Q = X ^ 2 - s - ε s′` and
`ord 2 = 0`. Let `u` vanish on the multiples of `Q`, with `u 1 = 1` and `u X = x̃`. Scale `X` and
`∂Q = 2 X` by `1 / x̃` and `1 / (2 x̃)`. The value of `u` on their product has the `ε`-part
`s′ / s - c ord(s)`. -/
def HasSlowEvaluation (y : F) (P : ι → F[ε][X]) : Prop :=
  ∀ a : ι → F, (∀ i, w.abs (a i * ((P i).eval (inl y)).fst) ≤ 1) →
    ∃ u : Module.Dual F[ε] F[ε][X], (∀ Q, (u Q).fst = (Q.eval (inl y)).fst) ∧
      ∀ I : Finset ι, w.abs (u (∏ i ∈ I, withLogDeriv w c (a i) • P i)).snd ≤ r

/-- A positive factor `L` before the bound `r` may be raised, as `r ≥ 0` by the empty product. -/
theorem HasSlowEvaluation.mul_le {y : F} {P : ι → F[ε][X]} {L L' : ℝ}
    (h : HasSlowEvaluation w c (L * r) y P) (pos : 0 < L) (le : L ≤ L') :
    HasSlowEvaluation w c (L' * r) y P := by
  intro a integral
  obtain ⟨u, agree, velocity⟩ := h a integral
  have hr : 0 ≤ r := nonneg_of_mul_nonneg_right ((w.abs.nonneg _).trans (velocity ∅)) pos
  exact ⟨u, agree, fun I ↦ by grw [velocity, le]⟩

/-- Subfamilies inherit a slow evaluation: scale the other members by zero. -/
theorem HasSlowEvaluation.comp {y : F} {P : ι → F[ε][X]} (h : HasSlowEvaluation w c r y P)
    (l : κ ↪ ι) : HasSlowEvaluation w c r y (P ∘ l) := by
  intro a integral
  obtain ⟨u, agree, le⟩ := h (extend l a 0) fun i ↦ by
    obtain ⟨k, rfl⟩ | outside := em (∃ k, l k = i)
    · simpa [l.injective.extend_apply] using integral k
    · simp [outside]
  exact ⟨u, agree, fun I ↦ by simpa [l.injective.extend_apply] using le (I.map l)⟩

end Vojta.TangentLift
