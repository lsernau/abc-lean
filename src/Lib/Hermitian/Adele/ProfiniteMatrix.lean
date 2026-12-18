import Lib.Hermitian.Adele.ProfiniteInt
import Lib.LinearAlgebra.Denominator.Projector
import Lib.LinearAlgebra.Spectrum.MinimalDegree
import Lib.LinearAlgebra.Integral.IntegerMatrix
import Lib.LinearAlgebra.Congruence.Minkowski

/-!
# Matrices over the profinite integers

This file collects the facts on matrices over `ℤ̂` that are needed for level structures and adelic
groups. The reduction of a matrix `u` modulo `N` is written `u.map (reduce N)`.

By compactness, a family of matrices indexed by the positive integers has a cluster point as the
index becomes more divisible (`exists_clusterPt_map_reduce`).
-/

open Matrix

noncomputable section

namespace ProfiniteInt

variable {κ κ' : Type} {N N' : ℕ} [NeZero N] [NeZero N']

/-! ### Congruences -/

/-- Matrices that are congruent modulo every `N` are equal. -/
theorem ext_map_reduce {u v : Matrix κ κ' ProfiniteInt}
    (congr : ∀ (N : ℕ) [NeZero N], u.map (reduce N) = v.map (reduce N)) : u = v :=
  Matrix.ext fun i j ↦ ext_reduce fun N _ ↦ congrFun₂ (congr N) i j

/-- Matrices congruent modulo `N'` are congruent modulo every divisor of `N'`. -/
theorem map_reduce_eq_of_dvd (dvd : N ∣ N') {u v : Matrix κ κ' ProfiniteInt}
    (congr : u.map (reduce N') = v.map (reduce N')) : u.map (reduce N) = v.map (reduce N) := by
  ext i j
  simpa only [Matrix.map_apply, castHom_reduce] using congr(ZMod.castHom dvd (ZMod N) ($congr i j))

/-- A matrix that is `1` modulo `N'` is `1` modulo every divisor of `N'`. -/
theorem map_reduce_eq_one_of_dvd [DecidableEq κ] (dvd : N ∣ N') {u : Matrix κ κ ProfiniteInt}
    (congr : u.map (reduce N') = 1) : u.map (reduce N) = 1 := by
  simpa using map_reduce_eq_of_dvd (u := u) (v := 1) dvd (by simpa using congr)

/-- Matrices are congruent modulo `N` if and only if they differ by a multiple of `N`. -/
theorem map_reduce_eq_iff {u v : Matrix κ κ' ProfiniteInt} :
    u.map (reduce N) = v.map (reduce N) ↔ ∃ w : Matrix κ κ' ProfiniteInt, u = v + N • w := by
  simp only [← Matrix.ext_iff, Matrix.map_apply, reduce_eq_iff_exists_add, Classical.skolem]
  rfl

variable (N) in
/-- A matrix over `ℤ̂` is congruent to `1` modulo `N` if and only if it has the form `1 + N w`. -/
theorem map_reduce_eq_one_iff [DecidableEq κ] {u : Matrix κ κ ProfiniteInt} :
    u.map (reduce N) = 1 ↔ ∃ w : Matrix κ κ ProfiniteInt, u = 1 + N • w := by
  simpa using map_reduce_eq_iff (N := N) (u := u) (v := 1)

/-- If `u` is invertible and `v ≡ u` modulo `N`, then `u⁻¹ v ≡ 1` modulo `N`. -/
theorem map_reduce_inv_mul [Fintype κ] [DecidableEq κ]
    {u v : Matrix κ κ ProfiniteInt} (unit : IsUnit u)
    (congr : v.map (reduce N) = u.map (reduce N)) : (u⁻¹ * v).map (reduce N) = 1 := by
  rw [Matrix.map_mul, congr, ← Matrix.map_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det u).1 unit)]
  simp

section Vectors

variable [Fintype κ]

omit [NeZero N] in
/-- Matrices modulo `N` are equal if and only if they act alike on integer vectors. -/
theorem _root_.ZMod.ext_iff_mulVec_intCast {U V : Matrix κ' κ (ZMod N)} :
    U = V ↔ ∀ y : κ → ℤ, U *ᵥ (↑) ∘ y = V *ᵥ (↑) ∘ y :=
  ext_iff_mulVec.trans ZMod.intCast_surjective.comp_left.forall

variable (N) in
/-- The congruence `U y ≡ y'` modulo `N`, for a matrix `U` over `ℤ̂` and integer vectors `y`, `y'`.
It says that `U`, acting on `(ℚ / ℤ) ^ κ`, takes the torsion point `y / N` to `y' / N`. -/
abbrev MulVecModEq (U : Matrix κ' κ ProfiniteInt) (y : κ → ℤ) (y' : κ' → ℤ) : Prop :=
  U.map (reduce N) *ᵥ (↑) ∘ y = (↑) ∘ y'

variable {U : Matrix κ' κ ProfiniteInt} {x y : κ → ℤ} {x' y' : κ' → ℤ}

variable (N U y) in
/-- The vector `U y` is congruent modulo `N` to an integer vector. -/
theorem exists_mulVecModEq : ∃ y', MulVecModEq N U y y' :=
  (ZMod.intCast_surjective.comp_left _).imp fun _ ↦ .symm

/-- If `U` is invertible, every integer vector is congruent modulo `N` to some `U y` with `y`
integral. -/
theorem exists_mulVecModEq_of_isUnit [DecidableEq κ] {U : Matrix κ κ ProfiniteInt}
    (unit : IsUnit U) (N : ℕ) [NeZero N] (y' : κ → ℤ) : ∃ y, MulVecModEq N U y y' :=
  ZMod.intCast_surjective.comp_left.exists.1
    (mulVec_surjective_iff_isUnit.2 (unit.map (reduce N).mapMatrix) _)

variable (N y) in
/-- On integer vectors an integer matrix acts modulo `N` as it does over `ℤ`. -/
theorem mulVecModEq_map_intCast (A : Matrix κ' κ ℤ) : MulVecModEq N (A.map (↑)) y (A *ᵥ y) := by
  ext i
  simp [mulVec, dotProduct]

namespace MulVecModEq

/-- A congruence `U y ≡ y'` modulo `N'` holds modulo every divisor of `N'`. -/
theorem of_dvd (dvd : N ∣ N') (congr : MulVecModEq N' U y y') : MulVecModEq N U y y' := by
  ext i
  simpa [Matrix.mulVec, dotProduct, castHom_reduce, -ZMod.castHom_apply] using
    congr(ZMod.castHom dvd (ZMod N) ($congr i))

/-- A congruence `U y ≡ y'` modulo `N` can be refined to any multiple `N'` of `N`, by changing `y'`
within its class modulo `N`. -/
theorem exists_of_dvd (dvd : N ∣ N') (congr : MulVecModEq N U y y') :
    ∃ z, MulVecModEq N' U y z ∧ ((↑) ∘ y' : _ → ZMod N) = (↑) ∘ z :=
  (exists_mulVecModEq N' U y).imp fun _ finer ↦ ⟨finer, congr.symm.trans (finer.of_dvd dvd)⟩

theorem add (hx : MulVecModEq N U x x') (hy : MulVecModEq N U y y') :
    MulVecModEq N U (x + y) (x' + y') := by
  simpa [funext_iff, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib] using
    congr($hx + $hy)

theorem nsmul (hx : MulVecModEq N U x x') (n : ℕ) : MulVecModEq N U (n • x) (n • x') := by
  simpa [funext_iff, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm] using congr(n • $hx)

/-- Let `U y ≡ y'` modulo `N`. Then `V U y ≡ z` if and only if `V y' ≡ z`. -/
theorem mul_iff [Fintype κ'] {μ : Type} {V : Matrix μ κ' ProfiniteInt} {z : μ → ℤ}
    (congr : MulVecModEq N U y y') : MulVecModEq N (V * U) y z ↔ MulVecModEq N V y' z := by
  rw [MulVecModEq, Matrix.map_mul, ← mulVec_mulVec, congr]

end MulVecModEq

/-- Let `U`, `V` be matrices over `ℤ̂` and `A`, `A'` over `ℤ`. Then `V A = A' U` if and only if, for
all `N` and all integer vectors `y`, `y'`, the congruence `U y ≡ y'` modulo `N` implies
`V (A y) ≡ A' y'` modulo `N`. -/
theorem mul_eq_mul_iff_forall_mulVecModEq {μ μ' : Type} [Fintype μ] [Fintype κ']
    {V : Matrix μ' μ ProfiniteInt} {A : Matrix μ κ ℤ} {A' : Matrix μ' κ' ℤ} :
    V * A.map ((↑) : ℤ → ProfiniteInt) = A'.map ((↑) : ℤ → ProfiniteInt) * U ↔
      ∀ (N : ℕ) [NeZero N] y y', MulVecModEq N U y y' → MulVecModEq N V (A *ᵥ y) (A' *ᵥ y') := by
  refine ⟨fun comm N _ y y' congr ↦ ?_,
    fun image ↦ ext_map_reduce fun N _ ↦ ZMod.ext_iff_mulVec_intCast.2 fun y ↦ ?_⟩
  · -- Modulo `N` we have `V (A y) = (V A) y = (A' U) y = A' (U y) = A' y'`.
    rw [← (mulVecModEq_map_intCast ..).mul_iff, comm, congr.mul_iff]
    exact mulVecModEq_map_intCast ..
  · -- Choose `y' ≡ U y`. Then `(V A) y` and `(A' U) y` are both `A' y'` modulo `N`.
    obtain ⟨y', lifts⟩ := exists_mulVecModEq N U y
    simpa only [Matrix.map_mul, ← mulVec_mulVec, lifts, mulVecModEq_map_intCast] using!
      image N y y' lifts

end Vectors

/-! ### Compactness -/

instance : CompactSpace (Matrix κ κ' ProfiniteInt) := inferInstanceAs (CompactSpace (κ → κ' → _))

/-- For a family of matrices `u N` over `ℤ̂` there is a matrix `v` such that every `N` has a
multiple `N'` with `u N' ≡ v` modulo `N`. So congruence conditions that get stronger as `N` gets
more divisible, and can each be met, have a common solution. -/
theorem exists_clusterPt_map_reduce [Finite κ] [Finite κ'] (u : ℕ+ → Matrix κ κ' ProfiniteInt) :
    ∃ v : Matrix κ κ' ProfiniteInt, ∀ (N : ℕ) [NeZero N],
      ∃ N' : ℕ+, N ∣ N' ∧ (u N').map (reduce N) = v.map (reduce N) := by
  obtain ⟨v, cluster⟩ : ∃ v, MapClusterPt v .atTop fun n : ℕ ↦ u ⟨n.factorial, n.factorial_pos⟩ :=
    exists_clusterPt_of_compactSpace _
  refine ⟨v, fun N _ ↦ ?_⟩
  have near : ∀ᶠ w in nhds v, w.map (reduce N) = v.map (reduce N) :=
    (continuous_id.matrix_map (continuous_reduce N)).continuousAt.eventually
      (p := (· = v.map (reduce N))) (by simp)
  obtain ⟨n, le, congr⟩ := (cluster.frequently near).forall_exists_of_atTop N
  exact ⟨⟨n.factorial, n.factorial_pos⟩, Nat.dvd_factorial (NeZero.pos N) le, congr⟩

end ProfiniteInt

end
