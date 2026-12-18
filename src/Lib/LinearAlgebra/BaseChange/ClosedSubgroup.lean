import Lib.GeometryOfNumbers.Transference
import Lib.LinearAlgebra.BaseChange.RealSpan
import Lib.LinearAlgebra.Denominator.Basic
import Lib.LinearAlgebra.Integral.IntegerMatrix

/-!
# Closed subgroups of a real torus

This file describes the closed subgroups of the torus `ℝ^ι / ℤ^ι`, for a finite set `ι`. They are
represented by their preimages, the closed subgroups `H` of `ℝ^ι` that contain `ℤ^ι`.

Every such `H` is the kernel of a homomorphism onto another torus: there is an integer matrix `ψ`,
surjective over `ℝ`, such that `H` consists of the `x` with `ψ x` an integer vector
(`AddSubgroup.exists_eq_torusKer`). The rows of `ψ` are a basis of the characters of the torus that
are trivial on `H`; by Kronecker's approximation theorem their common kernel is no larger than `H`.
The files on theta functions and complex tori (`Lib.Theta`, `Lib.Abelian`) use these notions.

Reference: Bourbaki, General Topology (Topologie générale), ch. VII, §1.
-/

open Matrix

variable {ι κ μ : Type} [Fintype ι] {x : ι → ℝ}

/-! ### Integer vectors -/

variable (κ) in
/-- The lattice `ℤ^κ`, as an additive subgroup of `ℝ^κ`. -/
abbrev intVectors : AddSubgroup (κ → ℝ) := ((Int.castAddHom ℝ).compLeft κ).range

/-- A real vector is an integer vector if and only if all its entries are integers. -/
theorem mem_intVectors_iff {y : κ → ℝ} : y ∈ intVectors κ ↔ ∀ k, ∃ n : ℤ, n = y k := by
  simp [funext_iff, Classical.skolem]

/-- An integer matrix maps integer vectors to integer vectors. -/
theorem mulVec_mem_intVectors (φ : Matrix κ ι ℤ) (hx : x ∈ intVectors ι) :
    φ.map (↑) *ᵥ x ∈ intVectors κ := by
  obtain ⟨l, rfl⟩ := hx
  exact ⟨φ *ᵥ l, intCast_comp_mulVec ..⟩

/-- The real vectors that the integer matrix `φ` maps to integer vectors. This is the preimage in
`ℝ^ι` of the kernel of the homomorphism `ℝ^ι / ℤ^ι → ℝ^κ / ℤ^κ` induced by `φ`. -/
abbrev Matrix.torusKer (φ : Matrix κ ι ℤ) : AddSubgroup (ι → ℝ) :=
  (intVectors κ).comap (φ.map (↑)).mulVecLin.toAddMonoidHom

/-- The kernel of `n φ` consists of the vectors `x` with `n x` in the kernel of `φ`. -/
theorem Matrix.mem_torusKer_nsmul {φ : Matrix κ ι ℤ} {n : ℕ} :
    x ∈ (n • φ).torusKer ↔ n • x ∈ φ.torusKer := by
  simp [Matrix.map_smul ((↑) : ℤ → ℝ) n (by simp), -nsmul_eq_mul]

/-- The kernel of `χ φ` consists of the vectors `x` with `φ x` in the kernel of `χ`. -/
theorem Matrix.mem_torusKer_mul [Fintype κ] {χ : Matrix μ κ ℤ} {φ : Matrix κ ι ℤ} :
    x ∈ (χ * φ).torusKer ↔ φ.map (↑) *ᵥ x ∈ χ.torusKer := by
  simp [map_mul_intCast]

/-- The kernel of `φ` lies in the kernel of `χ φ`. -/
theorem Matrix.torusKer_le_torusKer_mul [Fintype κ] (χ : Matrix μ κ ℤ) (φ : Matrix κ ι ℤ) :
    φ.torusKer ≤ (χ * φ).torusKer :=
  fun _ hx ↦ mem_torusKer_mul.2 (mulVec_mem_intVectors χ hx)

/-- A real matrix that maps integer vectors to integer vectors has integer entries. -/
theorem exists_intCast_eq_of_mulVec_mem_intVectors {A : Matrix κ ι ℝ}
    (mem : ∀ l ∈ intVectors ι, A *ᵥ l ∈ intVectors κ) :
    ∃ ρ : Matrix κ ι ℤ, ρ.map (↑) = A :=
  exists_map_eq_of_mulVec_comp (Int.castRingHom ℝ) fun a ↦ mem _ ⟨a, rfl⟩

/-- An integer matrix that annihilates all `m`-torsion points of the real torus is divisible by
`m`. -/
theorem Matrix.exists_eq_nsmul {X : Matrix κ ι ℤ} {m : ℕ} [NeZero m]
    (kills : ∀ a : ι → ℤ, (a · / m : ι → ℝ) ∈ X.torusKer) : ∃ Y, X = m • Y := by
  -- The real matrix `X / m` maps integer vectors to integer vectors, so it has integer entries.
  obtain ⟨Y, eq⟩ : ∃ Y : Matrix κ ι ℤ, Y.map (↑) = (m : ℝ)⁻¹ • X.map ((↑) : ℤ → ℝ) := by
    refine exists_intCast_eq_of_mulVec_mem_intVectors ?_
    rintro _ ⟨a, rfl⟩
    simpa [smul_mulVec, ← mulVec_smul, div_eq_inv_mul] using! kills a
  have real : X.map ((↑) : ℤ → ℝ) = (m • Y).map (↑) := by
    simp [Matrix.map_smul, eq, ← Nat.cast_smul_eq_nsmul ℝ, NeZero.ne]
  exact ⟨Y, map_injective Int.cast_injective real⟩

/-- If all real multiples of `x` are integer vectors, then `x = 0`: a line is uncountable, and the
lattice is countable. -/
theorem eq_zero_of_forall_smul_mem_intVectors (mem : ∀ t : ℝ, t • x ∈ intVectors ι) : x = 0 := by
  by_contra ne
  have countable : {t : ℝ | t • x ∈ intVectors ι}.Countable :=
    (Set.countable_range _).preimage (smul_left_injective ℝ ne)
  exact Set.not_countable_univ (countable.mono fun t _ ↦ mem t)

/-- A real matrix that maps all vectors to integer vectors is zero. -/
theorem Matrix.eq_zero_of_forall_mulVec_mem_intVectors [Fintype κ] {A : Matrix κ ι ℝ}
    (mem : ∀ x, A *ᵥ x ∈ intVectors κ) : A = 0 := by
  classical
  refine ext_iff_mulVec.2 fun x ↦ (eq_zero_of_forall_smul_mem_intVectors fun t ↦ ?_).trans
    (zero_mulVec x).symm
  simpa only [mulVec_smul] using mem (t • x)

/-- A group in which the integer vectors have finite index contains no line. -/
theorem eq_zero_of_relIndex_intVectors_ne_zero {H : AddSubgroup (ι → ℝ)}
    (finite : (intVectors ι).relIndex H ≠ 0) (mem : ∀ t : ℝ, t • x ∈ H) : x = 0 := by
  -- The index `n` takes the group into the lattice, so all multiples of `n x` are integer vectors.
  refine (nsmul_eq_zero_iff_right finite).1 (eq_zero_of_forall_smul_mem_intVectors fun t ↦ ?_)
  rw [smul_comm]
  exact (intVectors ι).nsmul_relIndex_mem (mem t)

open AddSubgroup in
/-- **The degree of an isogeny is its determinant.** The kernel of a square integer matrix `B` on
the real torus has `|det B|` points; it is infinite, and the index `0` by convention, if
`det B = 0`. -/
theorem Matrix.relIndex_torusKer [DecidableEq ι] (B : Matrix ι ι ℤ) :
    (intVectors ι).relIndex B.torusKer = B.det.natAbs := by
  by_cases det_eq : B.det = 0
  · -- The kernel holds a line.
    obtain ⟨w, w_ne, zero⟩ : ∃ w ≠ 0, B.map ((↑) : ℤ → ℝ) *ᵥ w = 0 :=
      exists_mulVec_eq_zero_iff.2 (by simp [← Int.cast_det, det_eq])
    rw [det_eq, Int.natAbs_zero]
    by_contra finite
    exact w_ne (eq_zero_of_relIndex_intVectors_ne_zero finite (by simp [zero]))
  -- Otherwise the bijection `B` carries the two groups to `B ℤ^ι` and `ℤ^ι`.
  obtain ⟨injective, onto⟩ := bijective_mulVec_map_intCast det_eq
  let f := (B.map ((↑) : ℤ → ℝ)).mulVecLin.toAddMonoidHom
  have image : ((intVectors ι).map f).comap ((Int.castAddHom ℝ).compLeft ι) =
      B.mulVecLin.range.toAddSubgroup := by
    ext l
    simp [f, AddMonoidHom.compLeft, ← intCast_comp_mulVec, Int.cast_injective.comp_left.eq_iff]
  rw [← relIndex_map_map_of_injective (f := f) _ _ injective, map_comap_eq_self_of_surjective onto,
    ← index_comap, image]
  exact natCard_quotient_range_mulVecLin det_eq

/-! ### Closed subgroups -/

/-- **A closed subgroup of a torus is the kernel of a homomorphism onto a torus.** A closed subgroup
`H` of `ℝ^ι` that contains `ℤ^ι` is `ψ.torusKer` for an integer matrix `ψ` whose rows are
independent over `ℝ`, so that it is surjective. -/
theorem AddSubgroup.exists_eq_torusKer {H : AddSubgroup (ι → ℝ)}
    (closed : IsClosed (H : Set (ι → ℝ))) (lattice : intVectors ι ≤ H) :
    ∃ (m : ℕ) (ψ : Matrix (Fin m) ι ℤ),
      LinearIndependent ℝ (ψ.map ((↑) : ℤ → ℝ)).row ∧ H = ψ.torusKer := by
  -- The rows of `ψ` are a basis of the group `Λ` of the integer vectors whose dot products with all
  -- elements of `H` are integers.
  classical
  let dual (y : ι → ℝ) := (zmultiples (1 : ℝ)).toIntSubmodule.comap (Fintype.linearCombination ℤ y)
  have mem_dual {y c} : c ∈ dual y ↔ (↑) ∘ c ⬝ᵥ y ∈ zmultiples (1 : ℝ) := by
    simp [dual, Fintype.linearCombination_apply, dotProduct, ← SetLike.mem_coe]
  let Λ := ⨅ x : H, dual x
  let b := Module.finBasis ℤ Λ
  let ψ := of (Λ.subtype ∘ b)
  have independent : LinearIndependent ℝ fun k ↦ algebraMap ℤ ℝ ∘ (Λ.subtype ∘ b) k :=
    linearIndependent_algebraMap_comp_iff.2 (b.linearIndependent.map' _ Λ.ker_subtype)
  have mem_iff (y) : y ∈ ψ.torusKer ↔ Λ ≤ dual y :=
    calc y ∈ ψ.torusKer ↔ ∀ k, ψ k ∈ dual y := mem_intVectors_iff.trans <| by
          simp [mem_dual, mem_zmultiples_iff, mulVec, dotProduct]
      _ ↔ Λ ≤ dual y := by
          rw [← Submodule.comap_subtype_eq_top, Submodule.eq_top_iff_forall_basis_mem b]
          rfl
  refine ⟨_, ψ, independent, le_antisymm
    (fun x hx ↦ (mem_iff x).2 (iInf_le_of_le ⟨x, hx⟩ le_rfl)) fun y hy ↦ ?_⟩
  -- The members of `Λ` have integer dot products with `y`. By Kronecker's theorem `y` is
  -- arbitrarily close to `H`.
  have integer : Λ ≤ dual y := (mem_iff y).1 hy
  exact closed.closure_subset <| mem_closure_of_intCast_mem (lattice ⟨·, rfl⟩) fun l hl ↦
    mem_dual.1 (integer (by simpa [Λ, mem_dual] using hl))
