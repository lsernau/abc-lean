import Lib.GeometricField.PlaceSum
import Lib.NormedLattice.Wedge
import Lib.Valuation.AbsoluteValue.Real
import Lib.LinearAlgebra.Subspace.EchelonBasis
import Lib.Valuation.Extension.Finite
import Lib.Valuation.AbsoluteValue.NormedAlgClosed

/-!
# Adelic vector spaces over the algebraic closure of `k(t)`

This file defines the analogue of a vector bundle on a curve, and of its degree, over the algebraic
closure `Ω` of `k(t)`, with `k` algebraically closed. The *places* of `Ω` are its nontrivial
nonarchimedean absolute values that are trivial on `k`. They play the role of the points of all
finite covers of the line at once. Degrees of functions of the place (`PlaceSystem.degree`) are
normalised so that `log⁺ |t|` has degree one.

A bundle is replaced by a subspace `E` of a vector space `W` over `Ω` with a norm `ν v` at each
place; an example is `Ω ^ r` with the maximum norms. It is called *adelic* (`IsAdelic`) under a
condition that replaces local triviality: for each `x ≠ 0` and place `v`, one linear form `φ` has
`|φ| ≤ ν w` on `E`, with equality at `x`, for all places `w` near `v`. Here *near* means that
finitely many given elements of absolute value at most one at `v` have the same property at `w`.

The *degree* of `E` is that of the function `-log ‖e₁ ∧ ⋯ ∧ eᵣ‖`. A triangular change turns a basis
`e` into one that is orthonormal near a given place (`IsAdelic.exists_eventually_wedgeNorm_eq`). So
this function of the place has a degree, and any basis `e` serves
(`IsAdelic.hasDegree_log_wedgeNorm`). Orthonormal bases adapted to a subspace `U` also bound
determinants on `E / U` from below, by a function of degree at least `deg E - deg U`
(`IsAdelic.exists_exp_le_abs_det`). `Lib.GeometricField.Minkowski` compares the degree with short
vectors, and `Lib.CurveFamily.HodgeBundle` treats Hodge bundles.

Reference: Roy, Thunder, An absolute Siegel's lemma, J. reine angew. Math. 476, 1996, p. 6; Amoroso,
Masser, Zannier 2024, (1.3); Gaudron 2008 for adelic degrees.
-/

open Module Filter Matrix Real Submodule NormedLattice

noncomputable section

namespace GeometricField

variable {k : Type} [Field k] {W : Type*} [AddCommGroup W] [Module (Ω k) W]
  (ν : Place k → W → ℝ) (E : Submodule (Ω k) W)

variable {E} in
/-- The norm of `e₁ ∧ ⋯ ∧ eᵣ` at the place `v`, the *volume* of the basis `e` of `E`: the infimum of
`∏ ν v (e' i)` over the bases `e'` obtained from `e` by a matrix of determinant one
(`wedgeNorm`). -/
@[simp] abbrev basisWedgeNorm {ι : Type} [Fintype ι] [DecidableEq ι] (e : Basis ι (Ω k) E)
    (v : Place k) : ℝ :=
  wedgeNorm (Ω k) (ν v) (e ·)

/-- The degree of a vector space `E` over `Ω = k(t)^alg` with a norm `ν v` at each place, as for a
vector bundle on a curve: the degree, normalised so that `t` has height one, of `-log` of the volume
of a basis. -/
def degree [Module.Finite (Ω k) E] : ℝ :=
  (places k).degree fun v ↦ -log (basisWedgeNorm ν (finBasis (Ω k) E) v)

/-- The norms `ν v`, one for each place, make `E` an adelic space, the analogue of a vector bundle:
near each place, one linear form of norm at most one attains the norm of a given vector. The
simplest example is `Ω ^ r` with the maximum norms, where a coordinate is such a form. -/
structure IsAdelic : Prop where
  nonneg (v : Place k) (x : W) : 0 ≤ ν v x
  /-- Each `ν v` is homogeneous for the absolute value at `v`. -/
  smul (v : Place k) {x : W} (c : Ω k) : ν v (c • x) = v.abs c * ν v x
  /-- For each `x ≠ 0` there is a linear form `φ`, nonzero at `x`, such that at all places
  `w` near `v` one has `|φ| ≤ ν w` on `E`, with equality at `x`. The places near `v` (`Place.near`)
  are those at which finitely many given elements of the valuation ring of `v` are integral. -/
  exists_form (v : Place k) : ∀ x ∈ E, x ≠ 0 → ∃ φ : Dual (Ω k) W, φ x ≠ 0 ∧
    ∀ᶠ w in v.near, ν w x = w.abs (φ x) ∧ ∀ y ∈ E, w.abs (φ y) ≤ ν w y

variable {ν E} {U : Submodule (Ω k) W} {r : ℕ}
  {ι : Type} [Fintype ι] [DecidableEq ι]

variable (ν) in
/-- The zero space has degree zero. -/
theorem degree_bot [IsAlgClosed k] : degree ν ⊥ = 0 := by
  -- The empty wedge product has norm one, and the function `log |1| = 0` has degree zero.
  have : IsEmpty (Fin (finrank (Ω k) (⊥ : Submodule (Ω k) W))) := by simp
  simpa [degree, wedgeNorm] using ((places k).hasDegree_log 1).degree_eq

namespace IsAdelic

variable (hν : IsAdelic ν E)
include hν

/-- A subspace of an adelic space is adelic. -/
theorem mono (le : U ≤ E) : IsAdelic ν U where
  nonneg := hν.nonneg
  smul := hν.smul
  exists_form v x hx x_ne :=
    have ⟨φ, ne, near⟩ := hν.exists_form v x (le hx) x_ne
    ⟨φ, ne, near.mono fun _ ↦ .imp_right fun bounded y hy ↦ bounded y (le hy)⟩

variable (e : Basis ι (Ω k) E)

open scoped Matrix.Module in
/-- A change of basis multiplies the norm of the wedge product by the size of its determinant. -/
theorem wedgeNorm_eq_mul (z : Basis ι (Ω k) E) (v : Place k) :
    basisWedgeNorm ν e v = v.abs (z.det e) * basisWedgeNorm ν z v := by
  have ne : (z.toMatrix e)ᵀ.det ≠ 0 := by simpa [z.det_apply] using (z.isUnit_det e).ne_zero
  have expand : (e · : ι → W) = (z.toMatrix e)ᵀ • (z · : ι → W) := by
    ext i
    simp [← z.sum_toMatrix_smul_self e i, -Basis.sum_toMatrix_smul_self]
  simp only [basisWedgeNorm, expand, wedgeNorm_smul (hν.smul v) ne, det_transpose, z.det_apply]

/-- **Hadamard's inequality.** The determinant of vectors `x i` in a basis, times the volume of the
basis, is at most the product of their norms. -/
theorem abs_det_mul_wedgeNorm_le (x : ι → E) (v : Place k) :
    v.abs (e.det x) * basisWedgeNorm ν e v ≤ ∏ i, ν v (x i) := by
  obtain zero | ne := eq_or_ne (e.det x) 0
  · simpa [zero] using Finset.prod_nonneg fun _ _ ↦ hν.nonneg v _
  -- Otherwise the vectors are a basis, and the left side is its volume.
  obtain ⟨independent, spans⟩ := e.is_basis_iff_det.2 ne.isUnit
  simpa using (hν.wedgeNorm_eq_mul (.mk independent spans.ge) e v).ge.trans
    (wedgeNorm_le_prod (hν.nonneg v))

include e in
/-- **Orthonormal bases.** Let an adelic space have a basis indexed by `ι`, number the indices by
`σ`, let each subspace `V i` have codimension at most `σ i`, and let `v` be a place. Some basis `z`
with `z i ∈ V i` is orthonormal at all places near `v`: its members have norm one, and so has their
wedge product. -/
theorem exists_eventually_orthonormal_mem {n : ℕ} (σ : ι ≃ Fin n) {V : ι → Submodule (Ω k) E}
    (codim : ∀ i, finrank (Ω k) E ≤ finrank (Ω k) (V i) + σ i) (v : Place k) :
    ∃ z : Basis ι (Ω k) E, (∀ i, z i ∈ V i) ∧
      ∀ᶠ w in v.near, (∀ i, ν w (z i) = 1) ∧ basisWedgeNorm ν z w = 1 := by
  -- Let the form `ξ y` attain the norm of `y`. Take vectors `u i ∈ V i` such that `ξ (u j)`
  -- vanishes at the earlier `u i`.
  have := e.finiteDimensional_of_finite
  choose! ξ attains near using hν.exists_form v
  obtain ⟨u, hu⟩ :
      ∃ u : ι → E, ∀ i, u i ≠ 0 ∧ u i ∈ V i ∧ ∀ j, σ i < σ j → ξ (u j) (u i) = 0 :=
    have ⟨u, hu⟩ := exists_ne_zero_apply_eq_zero (U := V ∘ σ.symm)
      (fun i ↦ by simpa [finrank_eq_card_basis (e.reindex σ)] using codim (σ.symm i))
      fun y ↦ (ξ y).domRestrict E
    ⟨u ∘ σ, by simpa [σ.surjective.forall] using hu⟩
  choose u_ne mem earlier using hu
  have ne (i) : ξ (u i) (u i) ≠ 0 := attains _ (u i).2 (by simp [u_ne])
  -- Divide by `ξ (u i) (u i)`. The forms then have a triangular matrix with ones on the diagonal,
  -- so the vectors are a basis.
  let x (i) := (ξ (u i) (u i))⁻¹ • u i
  have one : (of fun i j ↦ ξ (u j) (x i)).det = 1 := by
    rw [← det_submatrix_equiv_self σ.symm,
      det_of_isLowerTriangular _ fun i j (lt : i < j) ↦ by simp [x, earlier, lt]]
    simp [x, ne]
  have independent : LinearIndependent (Ω k) x :=
    .of_comp (.pi fun j ↦ (ξ (u j)).domRestrict E)
      (linearIndependent_rows_of_det_ne_zero (one.trans_ne one_ne_zero))
  obtain ⟨z, z_eq⟩ : ∃ z : Basis ι (Ω k) E, z = x :=
    ⟨_, coe_basisOfLinearIndependentOfCardEqFinrank' x independent (finrank_eq_card_basis e).symm⟩
  refine ⟨z, fun i ↦ z_eq ▸ (V i).smul_mem _ (mem i), ?_⟩
  simp only [basisWedgeNorm, z_eq]
  filter_upwards [eventually_all.2 fun i ↦ near _ (u i).2 (by simp [u_ne])] with w norming
  -- The vectors have norm one, and the forms are bounded by the norm. So the wedge product has norm
  -- one.
  have norm_eq (i) : ν w (x i) = 1 := by simp [x, hν.smul, (norming i).1, ne]
  have bounded (a : ι → Ω k) (j) :
      w.abs (∑ i, a i * ξ (u j) (x i)) ≤ ν w (∑ i, a i • x i) := by
    simpa using (norming j).2 _ (E.sum_smul_mem a fun i _ ↦ (x i).2)
  exact ⟨norm_eq,
    wedgeNorm_eq_one w.isNonarchimedean (hν.nonneg w) (fun i ↦ (norm_eq i).le) one bounded⟩

include e in
/-- Some basis is orthonormal at `v`. -/
theorem exists_orthonormal (v : Place k) :
    ∃ z : Basis ι (Ω k) E, (∀ i, ν v (z i) = 1) ∧ basisWedgeNorm ν z v = 1 :=
  have ⟨z, _, near⟩ :=
    hν.exists_eventually_orthonormal_mem e (Fintype.equivFin ι) (V := fun _ ↦ ⊤) (by simp) v
  ⟨z, v.of_near near⟩

/-- **Local coordinates.** Let `e` be a basis of an adelic space and `v` a place. There is a
triangular matrix `c` such that, at all places `w` near `v`, the volume of `e` is `|det c|_w`, and a
vector with the coordinates `y` has norm at most `C` if all entries of `c y` have size at most
`C`. -/
theorem exists_eventually_wedgeNorm_eq (e : Basis (Fin r) (Ω k) E) (v : Place k) :
    ∃ c : Matrix (Fin r) (Fin r) (Ω k),
      ∀ᶠ w in v.near, c.IsUpperTriangular ∧ basisWedgeNorm ν e w = w.abs c.det ∧
        ∀ x : E, ∀ C ≥ 0, (∀ j, w.abs ((c *ᵥ e.repr x) j) ≤ C) → ν w x ≤ C := by
  -- Take an orthonormal basis `z` with `z i` in the span of the `e j` with `j ≤ i`, which has
  -- codimension `r - 1 - i`. Let `c y` list the coordinates in `z`.
  have codim (i : Fin r) :
      finrank (Ω k) E ≤ finrank (Ω k) (span (Ω k) (e '' Set.Iic i)) + Fin.revPerm i := by
    rw [Set.image_eq_range, finrank_span_eq_card (e.linearIndependent.linearIndepOn _)]
    simp [finrank_eq_card_basis e]
  obtain ⟨z, mem, near⟩ := hν.exists_eventually_orthonormal_mem e Fin.revPerm codim v
  have upper : (e.toMatrix z).IsUpperTriangular := fun j i (lt : i < j) ↦
    Finsupp.notMem_support_iff.1 fun ne ↦ lt.not_ge (e.mem_span_image.1 (mem i) ne)
  have := e.invertibleToMatrix z
  have inverse : (z.toMatrix e).IsUpperTriangular :=
    inv_eq_right_inv (e.toMatrix_mul_toMatrix_flip z) ▸ blockTriangular_inv_of_blockTriangular upper
  refine ⟨z.toMatrix e, near.mono fun w ⟨unit, volume⟩ ↦ ⟨inverse,
    by rw [hν.wedgeNorm_eq_mul e z, volume, mul_one, z.det_apply], fun x C nonneg le ↦ ?_⟩⟩
  rw [e.toMatrix_mulVec_repr z] at le
  -- Apply the ultrametric inequality to a form `φ` that attains the norm of `x`.
  obtain rfl | ne := eq_or_ne x 0
  · simpa using (hν.smul w (x := 0) 0).trans_le (by simpa)
  obtain ⟨φ, -, form⟩ := hν.exists_form w x x.2 (by simpa)
  obtain ⟨attains, bounded⟩ := w.of_near form
  calc ν w x = w.abs (φ (∑ j, z.repr x j • z j : E)) := by rw [attains, z.sum_repr]
    _ = w.abs (∑ j, z.repr x j * φ (z j)) := by simp [-Basis.sum_repr]
    _ ≤ C := w.isNonarchimedean.abs_sum_le_of_forall_le nonneg fun j _ ↦ by
      grw [map_mul, bounded _ (z j).2, unit, mul_one, le]

/-- In an adelic space the wedge product of a basis has a positive norm at every place. -/
theorem wedgeNorm_pos (v : Place k) : 0 < basisWedgeNorm ν e v := by
  obtain ⟨z, -, volume⟩ := hν.exists_orthonormal e v
  simp [hν.wedgeNorm_eq_mul e z, volume, (z.isUnit_det e).ne_zero]

variable [IsAlgClosed k] [Module.Finite (Ω k) E]

/-- For any basis `e` of an adelic space, the logarithm of the norm of the wedge product of `e` is a
function of the place whose degree is minus that of the space (`PlaceSystem.HasDegree`). -/
theorem hasDegree_log_wedgeNorm :
    (places k).HasDegree (fun v ↦ log (basisWedgeNorm ν e v)) (-degree ν E) := by
  -- Let `b` be the basis that defines the degree. Its volume is locally the size of a determinant,
  -- so the logarithm has a degree `a`.
  let b := finBasis (Ω k) E
  obtain ⟨a, wedge⟩ : ∃ a, (places k).HasDegree (fun v ↦ log (basisWedgeNorm ν b v)) a :=
    exists_hasDegree_log_of_near fun v ↦
      have ⟨c, near⟩ := hν.exists_eventually_wedgeNorm_eq b v
      ⟨c.det, near.mono fun _ ⟨_, eq, _⟩ ↦ eq⟩
  have degree_eq : degree ν E = -a := wedge.neg.degree_eq
  -- Number `e` like `b`. The change of basis adds the logarithm of its determinant, of degree zero.
  let σ := b.indexEquiv e
  let f := e.reindex σ.symm
  have log_eq (v : Place k) :
      log (basisWedgeNorm ν e v) = log (v.abs (b.det f)) + log (basisWedgeNorm ν b v) := by
    rw [← log_mul (v.abs.ne_zero (b.isUnit_det f).ne_zero) (hν.wedgeNorm_pos b v).ne',
      ← hν.wedgeNorm_eq_mul f b, basisWedgeNorm, ← wedgeNorm_comp_equiv σ]
    simp [f, Function.comp_def]
  exact (((places k).hasDegree_log _).add wedge).congr log_eq (by simp [degree_eq])

/-- **Determinants on a quotient.** Let `U` be the kernel of a map `ℓ` from `E`, the analogue of a
vector bundle (`IsAdelic`), onto `Ω ^ r`. Some function `χ` of the places, read as a divisor, has
degree at least `deg E - deg U` (`PlaceSystem.DegreeGE`), which classically is the degree of
`E / U`, and the following property. At each place, any subspaces `V i` of codimension at most `i`
contain vectors `z i` of norm one with `log |det (ℓ z)| ≥ χ`. So local upper bounds for such
determinants bound the degree of the quotient. -/
theorem exists_exp_le_abs_det {ℓ : E →ₗ[Ω k] Fin r → Ω k} (onto : Function.Surjective ℓ) :
    ∃ χ, (places k).DegreeGE χ (degree ν E - degree ν (ℓ.ker.map E.subtype)) ∧
      ∀ v (V : Fin r → Submodule (Ω k) E), (∀ i, finrank (Ω k) E ≤ finrank (Ω k) (V i) + i) →
        ∃ z : Fin r → E, (∀ i, z i ∈ V i ∧ ν v (z i) = 1) ∧
          exp (χ v) ≤ v.abs (of (ℓ ∘ z)).det := by
  -- Extend a basis `u` of `U` to a basis `e` of `E` whose last coordinates are `ℓ`.
  let kernel := finBasis (Ω k) ℓ.ker
  let u := kernel.map (E.equivSubtypeMap ℓ.ker)
  let quotient : Basis _ (Ω k) (E ⧸ ℓ.ker) := .ofEquivFun (ℓ.quotKerEquivOfSurjective onto)
  let e := kernel.sumQuot quotient
  -- Let `exp χ` be the quotient of their volumes.
  have sub := hν.mono (E.map_subtype_le ℓ.ker)
  let χ (v) := log (basisWedgeNorm ν u v) - log (basisWedgeNorm ν e v)
  have sum := (sub.hasDegree_log_wedgeNorm u).lower.add (hν.hasDegree_log_wedgeNorm e).upper
  refine ⟨χ, sum.mono (fun _ ↦ by linarith) (by linarith), fun v V codim ↦ ?_⟩
  -- The kernel has codimension `r`, so it continues the list of the `V i`. Let `z` be orthonormal
  -- at `v`, with its first members in `U` and its last in the `V i`.
  let σ : Fin (finrank (Ω k) ℓ.ker) ⊕ Fin r ≃ Fin _ := (Equiv.sumComm ..).trans finSumFinEquiv
  have listed (s) : finrank (Ω k) E ≤ finrank (Ω k) ↥(Sum.elim (fun _ ↦ ℓ.ker) V s) + σ s := by
    rcases s with j | i
    · -- The index `j` of `u` has the position `r + j`.
      change finrank (Ω k) E ≤ finrank (Ω k) ℓ.ker + (r + j)
      simp [finrank_eq_card_basis e]
    · -- The index `i` keeps its position.
      exact codim i
  obtain ⟨z, mem, near⟩ := hν.exists_eventually_orthonormal_mem e σ listed v
  obtain ⟨unit, volume⟩ := v.of_near near
  refine ⟨z ∘ .inr, fun i ↦ ⟨mem (.inr i), unit _⟩, ?_⟩
  -- Its matrix is block triangular. The diagonal blocks are the matrix of the first members `x` and
  -- that of `ℓ` on the last ones. Let `a` and `b` be the sizes of their determinants.
  let x (i) : ℓ.ker := ⟨z (.inl i), mem (.inl i)⟩
  have blocks : e.toMatrix z =
      fromBlocks (kernel.toMatrix x) (e.toMatrix z).toBlocks₁₂ 0 (of (ℓ ∘ z ∘ .inr))ᵀ := by
    have first (i) : z (.inl i) = x i := rfl
    ext (i | i) (j | j) <;>
      simp [Basis.toMatrix_apply, toBlocks₁₂, e, quotient, first, Function.swap]
  let a := v.abs (kernel.det x)
  set b := v.abs (of (ℓ ∘ z ∘ .inr)).det
  have product : a * b * basisWedgeNorm ν e v = 1 := by
    rwa [hν.wedgeNorm_eq_mul z e, e.det_apply, blocks, det_fromBlocks_zero₂₁, det_transpose,
      map_mul] at volume
  have hadamard : a * basisWedgeNorm ν u v ≤ 1 := by
    simpa [u, x, unit, Function.comp_def] using
      sub.abs_det_mul_wedgeNorm_le u (E.equivSubtypeMap ℓ.ker ∘ x) v
  have pos := hν.wedgeNorm_pos e v
  rw [exp_sub, exp_log (sub.wedgeNorm_pos u v), exp_log pos, div_le_iff₀ pos]
  calc basisWedgeNorm ν u v = a * basisWedgeNorm ν u v * (b * basisWedgeNorm ν e v) := by
        linear_combination -basisWedgeNorm ν u v * product
    _ ≤ b * basisWedgeNorm ν e v := by grw [hadamard, one_mul]

end IsAdelic

end GeometricField
