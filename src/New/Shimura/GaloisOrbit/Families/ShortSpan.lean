import New.Shimura.GaloisOrbit.Families.NearlySuperharmonic
import Lib.Hermitian.HodgeSystem.NearlyHodge
import Lib.LinearAlgebra.BlockMatrix.TensorPower
import Lib.LinearAlgebra.PositiveForm.WeaklyReduced

/-!
# Short vectors generate the span of their orbits, up to a bounded multiple

This file proves an effective relative, for lattices, of the theorem of the fixed part;
`SmallMonodromy` uses it to bound generators of monodromy algebras. Let `Y / G` be a finite cover of
the complement of `Δ = 0` in `ℂⁿ`, with universal covering `Y` (`UniversalCover`). Let `G` act on
`ℤ^κ` with a stable sublattice `Λ`, and let `H y` be invariant positive forms close to a Hodge
metric on holomorphic discs (`IsNearlyHodgeMetric`). Bounds are values of a `GrowthScale`:
one step of the index allows a power. A point is *low* if its *exhaustion* `2 + ‖ξ‖ + |Δ(ξ)|⁻¹` is
bounded; there `H y` is comparable to `|a v|²` for an integral matrix `a`, a *frame*. Main result,
`IsNearlyHodgeMetric.exists_smul_mem_span_shortVectors`: if the orbits of the short vectors at a low
point generate `Λ`, then a bounded multiple of `Λ` lies in the span of somewhat longer vectors of
`Λ` there.

Take a sublattice that has small covolume at some low point, and whose rank is as large as possible.
Wherever its covolume is small it spans the short vectors, as one more would give a larger rank, and
these generate a multiple of it, by Cramer's rule in a frame. As `γ` carries short vectors at `y` to
short vectors at `γ y`, it preserves the span, and so the covolume everywhere, if this is small at
both points. A negative power of the covolume is nearly superharmonic, so it cannot fall far
(`NearlySuperharmonic`). Hence the sublattice has small covolume, and spans the short vectors, at
all low points. So it spans `Λ`, and Cramer's rule gives the generators.
-/

open Matrix Metric Module Real Set Submodule

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {m : ℕ} {B : Matrix (Fin m) κ ℤ}

/-! ### Short vectors and Plücker vectors -/

namespace Matrix

omit [Fintype κ] [DecidableEq κ] in
/-- An integral vector with a nonzero multiple in the real span of the rows of `B` lies in that
span. -/
theorem mem_rowSaturation_of_nsmul_mem {v} {n : ℕ} (ne : n ≠ 0) (mem : n • v ∈ B.rowSaturation) :
    v ∈ B.rowSaturation := by
  rwa [rowSaturation, mem_comap, map_nsmul, restrictScalars_mem, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_mem_iff _ (mod_cast ne)] at mem

variable {Q : Matrix κ κ ℝ} {a : Matrix κ κ ℤ} {C : ℝ} {D : ℕ} {Λ : Submodule ℤ (κ → ℤ)}

/-- The *short vectors*: the vectors of the sublattice `Λ` of `ℤ^κ` whose squared length for the
form `Q` is at most `ρ`. -/
def shortVectors (Q : Matrix κ κ ℝ) (ρ : ℝ) (Λ : Submodule ℤ (κ → ℤ)) : Set (κ → ℤ) :=
  {v ∈ Λ | (↑) ∘ v ⬝ᵥ Q *ᵥ (↑) ∘ v ≤ ρ}

/-- The form `gramCols 1 a` is `|a v|²`. -/
theorem dotProduct_gramCols_one_mulVec (a : Matrix κ κ ℤ) (v : κ → ℤ) :
    (↑) ∘ v ⬝ᵥ gramCols 1 a *ᵥ (↑) ∘ v = ∑ i, ((a *ᵥ v) i : ℝ) ^ 2 := by
  rw [gramCols, dotProduct_transpose_mul_mul_mulVec, ← intCast_comp_mulVec]
  simp [dotProduct, sq]

/-- **An inequality of Hadamard type.** Adding a row `v` to `m` rows multiplies the length of the
Plücker vector by at most `m + 1` times the length of `v`. -/
theorem PosDef.pluckerNormSq_cons_le (pos : Q.PosDef) (v : κ → ℤ) :
    Q.pluckerNormSq (of (vecCons v B.row)) ≤
      (m + 1) ^ 2 * ((↑) ∘ v ⬝ᵥ Q *ᵥ (↑) ∘ v * Q.pluckerNormSq B) := by
  -- Let `w j u P` be the tensor product of `u` and `P`, with `u` in the place `j`. Its length is
  -- the product of their lengths.
  let w (j : Fin (m + 1)) (u : κ → ℝ) (P : (Fin m → κ) → ℝ) (I : Fin (m + 1) → κ) :=
    u (I j) * P (I ∘ j.succAbove)
  have dot (j u P u' P') : w j u P ⬝ᵥ w j u' P' = u ⬝ᵥ u' * P ⬝ᵥ P' := by
    simp [w, dotProduct, ← (Fin.insertNthEquiv _ j).sum_comp, Fintype.sum_prod_type,
      Finset.sum_mul_sum, mul_mul_mul_comm]
  have acts (j u P) : Q.tensorPower _ *ᵥ w j u P = w j (Q *ᵥ u) (Q.tensorPower _ *ᵥ P) := by
    ext I
    simpa [w, mulVec, dotProduct, piKronecker, Fin.prod_univ_succAbove _ j] using
      dot j (Q (I j)) (Q.tensorPower _ (I ∘ j.succAbove)) u P
  -- By Laplace expansion the Plücker vector is an alternating sum of `m + 1` such products.
  have laplace : ((of (vecCons v B.row)).map (↑)).maximalMinor =
      ∑ j : Fin (m + 1), (-1 : ℝ) ^ j.1 • w j ((↑) ∘ v) (B.map (↑)).maximalMinor := by
    ext I
    rw [maximalMinor, det_succ_row_zero]
    simp [w, mul_assoc]
    rfl
  rw [pluckerNormSq, laplace]
  refine ((pos.tensorPower _).posSemidef.dotProduct_mulVec_sum_smul_le (T := 1)
    (fun j ↦ by rw [acts, dot]) (by simp)).trans_eq ?_
  simp [pluckerNormSq]

variable (frame : IsComparable C Q (gramCols 1 a))
include frame

/-- Let `Q(v, v)` and `|a v|²` agree up to the factor `C`; we call `a` a *frame* for `Q`. A short
vector has small entries in a frame. -/
theorem IsComparable.abs_mulVec_le {ρ v} (short : v ∈ Q.shortVectors ρ Λ) (i) :
    (|(a *ᵥ v) i| : ℝ) ≤ C * ρ := by
  have := frame.nonneg
  calc _ ≤ ((a *ᵥ v) i : ℝ) ^ 2 := Int.abs_cast_le_sq _
    _ ≤ ∑ j, ((a *ᵥ v) j : ℝ) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ((a *ᵥ v) j : ℝ)) (Finset.mem_univ i)
    _ ≤ C * ρ := by grw [← dotProduct_gramCols_one_mulVec, (frame.le _).2, short.2]

omit [DecidableEq κ] frame in
/-- **Cramer's rule.** Let `B P` be a square matrix. Its determinant multiplies each integral vector
in the real span of the rows of `B` (`rowSaturation`) into the lattice of the rows of
`adj (B P) B`. -/
theorem det_smul_mem_span_adjugate_mul (P : Matrix κ (Fin m) ℤ) {v} (hv : v ∈ B.rowSaturation) :
    (B * P).det • v ∈ span ℤ (range ((B * P).adjugate * B).row) := by
  -- The coefficients are the entries of `v P`. Indeed the matrix `T = P adj (B P) B` multiplies
  -- each row of `B` by the determinant, and so each real combination `v = c B` of the rows.
  let T := P * ((B * P).adjugate * B)
  suffices v ᵥ* T = (B * P).det • v from
    (range_vecMulLinear _).le ⟨v ᵥ* P, (vecMul_vecMul ..).trans this⟩
  have multiplies : B * T = (B * P).det • B := by
    simp only [T, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul, Matrix.one_mul]
  obtain ⟨c, eq : c ᵥ* B.map (↑) = (↑) ∘ v⟩ := (range_vecMulLinear _).ge (mem_rowSaturation.1 hv)
  apply (Int.cast_injective (α := ℝ)).comp_left
  calc (↑) ∘ (v ᵥ* T) = (↑) ∘ v ᵥ* T.map (↑) := funext ((Int.castRingHom ℝ).map_vecMul T v)
    _ = c ᵥ* (B * T).map (↑) := by rw [← eq, vecMul_vecMul, map_mul_intCast B]
    _ = (↑) ∘ ((B * P).det • v) := by
      rw [multiplies, Matrix.map_smul _ _ (by simp), vecMul_smul, eq]
      simp [funext_iff]

/-- **Small covolume gives short generators.** Let `Q(v, v)` and `|a v|²` agree up to the factor
`C`, with `a` integral. Let the Plücker vector of a family `B` of `m` vectors of `Λ` have squared
length `P > 0` with `C ^ (m + 1) P ≤ D`. There is `1 ≤ n ≤ D` such that for each integral vector `v`
in the real span of `B`, `n v` is an integral combination of vectors of `Λ` of squared length at
most `D`. -/
theorem IsComparable.exists_smul_mem_span_shortVectors (mem : range B.row ⊆ Λ)
    (pos : 0 < Q.pluckerNormSq B) (le : C ^ (m + 1) * Q.pluckerNormSq B ≤ D) :
    ∃ n ∈ Icc 1 D, ∀ v ∈ B.rowSaturation, n • v ∈ span ℤ (Q.shortVectors D Λ) := by
  -- Take for `n` the sum of the squares of the minors in the frame. It is `P` up to the factor
  -- `C ^ m`, so it is positive and small.
  have one_le := frame.one_le
  let minor := (B * aᵀ).maximalMinor
  obtain ⟨n, n_eq⟩ := Int.eq_ofNat_of_zero_le (a := ∑ I, minor I ^ 2) (by positivity)
  have n_cast : (n : ℝ) = ∑ I, (minor I : ℝ) ^ 2 := mod_cast n_eq.symm
  obtain ⟨le_n, n_le⟩ : Q.pluckerNormSq B ≤ C ^ m * n ∧ n ≤ C ^ m * Q.pluckerNormSq B := by
    simpa only [n_cast, minor, ← pluckerNormSq_one, pluckerNormSq_mul] using!
      (frame.tensorPower m).le _
  have small : C * n ≤ D := by grw [n_le, ← le, pow_succ', mul_assoc]
  have n_pos : 0 < n := Nat.pos_of_ne_zero fun zero ↦ by simpa [zero] using pos.trans_le le_n
  have bound : (n : ℝ) ≤ D := (le_mul_of_one_le_left n.cast_nonneg one_le).trans small
  -- Multiply `B` by the adjugate of the matrix of a minor. The new rows lie in the lattice, and in
  -- the frame their entries are minors, so they are short.
  let V (I) := ((B * aᵀ).submatrix id I).adjugate * B
  have short (I j) : (V I).row j ∈ Q.shortVectors D Λ := by
    have entry (i) : (a *ᵥ (V I).row j) i = (B * aᵀ).maximalMinor (Function.update I j i) := by
      rw [← adjugate_submatrix_mul_apply_eq_maximalMinor, ← Matrix.mul_assoc, ← vecMul_transpose]
      rfl
    refine ⟨span_le.2 mem ((range_vecMulLinear B).le ⟨_, rfl⟩), ?_⟩
    grw [(frame.le _).1, dotProduct_gramCols_one_mulVec, ← small, n_cast]
    gcongr C * ?_
    exact Finset.sum_le_sum_of_injOn _ (Function.update_injective I j).injOn (by simp)
      (by simp [entry, minor]) fun _ _ _ ↦ sq_nonneg _
  -- By Cramer's rule each minor multiplies `v` into the lattice of these rows, and so does `n`.
  refine ⟨n, ⟨n_pos, mod_cast bound⟩, fun v hv ↦ ?_⟩
  have cramer (I) : minor I • v ∈ span ℤ (Q.shortVectors D Λ) := span_mono
    (range_subset_iff.2 (short I)) (det_smul_mem_span_adjugate_mul (aᵀ.submatrix id I) hv)
  rw [← natCast_zsmul, ← n_eq, Finset.sum_smul]
  exact sum_mem fun I _ ↦ by simpa only [sq, mul_smul] using smul_mem _ (minor I) (cramer I)

end Matrix

/-! ### Lattices with a nearly Hodge metric

Bounds are terms of a fast growing sequence `σ` (`GrowthScale`). The metric `H` on the covering
space is controlled along the discs over the region `2 + ‖ξ‖ + |Δ(ξ)|⁻¹ ≤ 2 ^ σ t` of the base, with
frames of factor `σ r`; the bound `32` and the error `1 / σ (t + 10)` are those of the metric on
matrices in `SmallMonodromy`. The number `σ s` bounds the degree and the logarithm of the `ℓ¹`-norm
of the integral polynomial `Δ`, and the degree of `Y / G` over the base. The exponent `σ.dim s`
bounds the dimension of the base. -/

namespace IsNearlyHodgeMetric

open UniversalCover

variable {p : UniversalCover ι} {G : Subgroup (deck p)}
  {τ : G →* Matrix κ κ ℤ} {H : p.Y → Matrix κ κ ℝ} {σ : GrowthScale} {s t r : ℕ} {q x : p.Y}
  (metric : IsNearlyHodgeMetric 32 (σ (t + 10)) (σ r) τ H (p.IsDiscBelow (σ t)) ⊤)
  [G.FiniteIndex] {Λ : Submodule ℤ (κ → ℤ)}
  (bounded : p.discr ∈ Size.smallPolysOver (σ s) ∅ ι) (base_le : Fintype.card ι ≤ σ.dim s)
  (degree_le : G.index ≤ σ s)
include metric bounded base_le degree_le

/-- **A covolume cannot grow much.** Let `H` be a family of forms on the covering `p` of the
complement of `Δ = 0` that is close to a Hodge metric on discs (`IsNearlyHodgeMetric`). Let the rows
of `B` be `m` independent vectors of `ℤ^κ`, and `D y` the squared length of their Plücker vector for
`H y`, which is `m!` times the squared covolume. Put `E = 2 + ‖ξ‖ + |Δ(ξ)|⁻¹`; bounds are terms of
the fast growing sequence `σ`. Suppose that `γ ∈ G` preserves `D` whenever `D ≤ ρ` at two points `y`
and `γ y` of the region `E ≤ 2 ^ σ (s + 68)`. If `D` is less than `ρ` by the factor `σ (t + 2)` at
one point of the smaller region `E ≤ 2 ^ σ s`, then `D ≤ ρ` at all its points. The offset `68`
leaves room for Liouville's theorem, which applies to a power `D ^ (-1 / e)` with
`e = 2 ^ (2 m + 5)` (`hm`). -/
theorem pluckerNormSq_le (ht : s + 68 ≤ t) (hm : 2 * m + 5 ≤ t)
    (hx : p x ∈ p.sublevelSet (σ s)) (hq : p q ∈ p.sublevelSet (σ s))
    (ne : (B.map ((↑) : ℤ → ℝ)).maximalMinor ≠ 0) {ρ : ℝ} :
    let D (y) := (H y).pluckerNormSq B
    (∀ (γ : G) y, p y ∈ p.sublevelSet (σ (s + 68)) → D y ≤ ρ → D (γ • y) ≤ ρ →
      ∀ z, D (γ • z) = D z) →
    σ (t + 2) * D x ≤ ρ → D q ≤ ρ := by
  -- Put `T = σ (s + 68)` and `g = φ ∘ D` with `φ v = (ρ / v) ^ (1 / e) / T`. Then `g ≥ T` at `x`,
  -- and `D ≤ ρ` wherever `g ≥ 1 / T`.
  intro D preserves start
  have D_pos (y) : 0 < D y := pluckerNormSq_pos (metric.posDef y) ne
  have ρ_pos : 0 < ρ := start.trans_lt' (mul_pos (σ.cast_pos _) (D_pos x))
  let e := 4 ^ m * 32
  have e_le : e ≤ σ.dim t := σ.le_dim_of_le_two_pow (k := 2 * m + 5) (by simp [e, pow_add, pow_mul])
    (by omega)
  let T := σ (s + 68)
  have T_pos : (0 : ℝ) < T := σ.cast_pos _
  have T_le : T ≤ σ t := σ.mono (by omega)
  let φ (v : ℝ) := (T : ℝ)⁻¹ * ρ ^ (e : ℝ)⁻¹ * v ^ (-(e : ℝ)⁻¹)
  have le_iff {y a} (ha : 0 ≤ a) : a ≤ φ (D y) ↔ (T * a) ^ e * D y ≤ ρ := by
    -- Multiply by `T`, raise to the power `e` and multiply by `D y`.
    have := D_pos y
    simp (disch := positivity) only [φ, mul_assoc, le_inv_mul_iff₀, rpow_neg, ← div_eq_mul_inv,
      ← div_rpow, le_rpow_inv_iff_of_pos, rpow_natCast, le_div_iff₀]
  have large : T ≤ φ (D x) := by
    have := D_pos x
    grw [le_iff T_pos.le, ← start, T_le]
    gcongr
    small
  have short {y} (le : (T : ℝ)⁻¹ ≤ φ (D y)) : D y ≤ ρ := by
    simpa [T_pos.ne'] using (le_iff (by positivity)).1 le
  -- The function `g` is nearly superharmonic and continuous, so Liouville's theorem applies.
  have superharmonic : p.IsNearlySuperharmonicBelow T (φ ∘ D) := fun c hc ↦
    have hodge : IsNearlyHodge 32 (σ (t + 10)) (H ∘ c) :=
      (metric.disc c ⟨hc.1, hc.2.mono_right (sublevelSet_mono (by omega))⟩).1
    hodge.isNearlySuperharmonic_tensorPower ne (by positivity) inv_mul_le_one
      (inv_anti₀ T_pos (mod_cast σ.mono (by omega))) (by positivity)
  have continuous : Continuous (φ ∘ D) := by
    refine .const_mul (.rpow_const ?_ fun _ ↦ .inl (D_pos ..).ne') _
    have := metric.continuous
    simp only [D, pluckerNormSq, piKronecker, dotProduct, mulVec, of_apply]
    fun_prop
  have invariant (γ : G) (y) (low : p y ∈ p.sublevelSet T) (le : (T : ℝ)⁻¹ ≤ φ (D y))
      (le' : (T : ℝ)⁻¹ ≤ φ (D (γ • y))) (z) : φ (D (γ • z)) = φ (D z) :=
    congrArg φ (preserves γ y low (short le) (short le') z)
  have nonneg (y) : 0 ≤ φ (D y) := by
    have := D_pos y
    positivity
  exact short <| inv_le_of_isNearlySuperharmonic (g := φ ∘ D) bounded base_le degree_le
    nonneg continuous superharmonic invariant hx hq large

/-- **If the orbits of short vectors generate a lattice, short vectors generate it up to a small
multiple.** Let the monodromy `τ` on `ℤ^κ` preserve a family `H` of forms that is close to a Hodge
metric on discs (`IsNearlyHodgeMetric`), on the covering `p` of the complement of `Δ = 0`. Fix a
point `q` at which `2 + ‖ξ‖ + |Δ(ξ)|⁻¹ ≤ 2 ^ σ s` (`hq`). Let `Λ` be the lattice generated by the
monodromy translates of vectors `u i` of squared length at most `σ r` at `q`. Here `σ` is a fast
growing sequence of bounds. Let `n` exceed the rank of `ℤ^κ`, let `H` be controlled on the region of
index `t`, with `s + 68 n ≤ t ≤ r`, and put `C = σ (r + 20 n)`. Then there is `1 ≤ D ≤ C` such that,
for each integral `v` in `ℚ Λ`, the vector `D v` is an integral combination of vectors of `Λ` of
squared length at most `C` at `q`. The proof looks at sublattices of each rank below `n`; each unit
of rank raises by `68` the index of the region where `H` must be controlled (`ht`), and by `20` that
of the bound on the covolume. -/
theorem exists_smul_mem_span_shortVectors {n : ℕ} (card : Fintype.card κ < n)
    (ht : s + 68 * n ≤ t) (hr : t ≤ r) (hq : p q ∈ p.sublevelSet (σ s)) {I : Type} {u : I → κ → ℤ}
    (short : ∀ i, (↑) ∘ u i ⬝ᵥ H q *ᵥ (↑) ∘ u i ≤ σ r)
    (generated : Λ = span ℤ {τ γ *ᵥ u i | (γ) (i)}) :
    let C := σ (r + 20 * n)
    ∃ D ∈ Icc 1 C, ∀ v, ∀ c ≠ 0, c • v ∈ Λ → D • v ∈ span ℤ ((H q).shortVectors C Λ) := by
  -- Call `m` independent vectors of `Λ` small if they have small covolume at a low point; both
  -- bounds grow with `m`. Take a small family `B` of the largest rank.
  let Low (m y) := p y ∈ p.sublevelSet (σ (s + 68 * m))
  have base (m) : Low m q := sublevelSet_mono le_self_add hq
  have smul (γ : G) {m y} (low : Low m y) : Low m (γ • y) := mem_of_eq_of_mem (p.apply_smul γ y) low
  let Small (m) := ∃ B : Matrix (Fin m) κ ℤ, LinearIndependent ℝ (B.map ((↑) : ℤ → ℝ)).row ∧
    range B.row ⊆ Λ ∧ ∃ o, Low m o ∧ (H o).pluckerNormSq B ≤ σ (r + 20 * m)
  have empty : Small 0 := ⟨0, linearIndependent_empty_type, by simp, q, hq,
    by simpa [pluckerNormSq, maximalMinor, piKronecker_zero, dotProduct] using σ.one_le r⟩
  classical
  obtain ⟨m, greatest⟩ : ∃ m, Nat.findGreatest Small n = m := exists_eq'
  obtain ⟨B, independent, mem, o, ho, covolume⟩ : Small m :=
    greatest ▸ Nat.findGreatest_spec n.zero_le empty
  have m_lt : m < n := card.trans_le' (by simpa using independent.fintype_card_le_finrank)
  have maximal : ¬Small (m + 1) := Nat.findGreatest_is_greatest (by omega) m_lt
  have dim_le : m ≤ σ.dim r := σ.le_dim_of_le_add_two (by omega)
  have ne := maximalMinor_ne_zero_iff.2 independent
  let D (y) := (H y).pluckerNormSq B
  have D_pos (y) : 0 < D y := pluckerNormSq_pos (metric.posDef y) ne
  -- Let `V` be the lattice of the integral vectors in the real span of `B`. Where `D` is at most
  -- `ρ`, it contains every short vector `v`. Otherwise `v` and `B` would form a small family, by
  -- Hadamard's inequality.
  let V := B.rowSaturation
  let ρ : ℝ := σ (r + 20 * m + 3)
  have contains {y} (low : Low (m + 1) y) (le : D y ≤ ρ) :
      (H y).shortVectors (σ (r + 20 * m + 10)) Λ ⊆ V := by
    refine fun v short ↦ by_contra fun outside ↦ ?_
    have hadamard : (H y).pluckerNormSq (of (vecCons v B.row)) ≤ σ (r + 20 * m + 20) := by
      have := D_pos y
      grw [(metric.posDef y).pluckerNormSq_cons_le, short.2, show (H y).pluckerNormSq B ≤ ρ from le]
      small
    exact maximal ⟨of (vecCons v B.row),
      linearIndependent_finSucc.2 ⟨independent, mt mem_rowSaturation.2 outside⟩,
      Fin.range_cons .. ▸ insert_subset short.1 mem, y, low, hadamard⟩
  -- There short vectors also generate a small multiple of `V`, by Cramer's rule.
  have cramer {y w} (low : Low (m + 1) y) (le : D y ≤ ρ) (hw : r + 20 * m + 10 ≤ w) :
      ∃ d ∈ Icc 1 (σ w), ∀ v ∈ V, d • v ∈ span ℤ ((H y).shortVectors (σ w) Λ) := by
    obtain ⟨-, a, -, frame⟩ := metric.disc _ (.const (sublevelSet_mono (by omega) low))
    refine frame.exists_smul_mem_span_shortVectors mem (D_pos y) ?_
    grw [show (H y).pluckerNormSq B ≤ ρ from le, ← σ.mono hw]
    small
  -- The monodromy permutes the generators, so it preserves `Λ`.
  have orbit (γ i) : τ γ *ᵥ u i ∈ Λ := generated.ge (subset_span ⟨γ, i, rfl⟩)
  have stable (δ) : Λ ≤ Λ.comap (τ δ).mulVecLin := by
    refine generated.trans_le (span_le.2 ?_)
    rintro _ ⟨γ, i, rfl⟩
    simpa using orbit (δ * γ) i
  -- The isometry `τ γ` carries short vectors at `y` to short vectors at `γ y`. So if `D` is small
  -- at both points, then `τ γ` maps a multiple of `V` into `V`, hence `V` itself, and `γ`
  -- preserves `D`.
  have carries (γ : G) {y c} :
      MapsTo (τ γ).mulVec ((H y).shortVectors c Λ) ((H (γ • y)).shortVectors c Λ) := by
    refine fun v short ↦ ⟨stable γ short.1, short.2.trans_eq' ?_⟩
    rw [intCast_comp_mulVec, ← dotProduct_transpose_mul_mul_mulVec, ← gramCols, metric.invariant]
  have preserves (γ : G) (y) (low : Low (m + 1) y) (le : D y ≤ ρ) (le' : D (γ • y) ≤ ρ) (z) :
      D (γ • z) = D z := by
    obtain ⟨d, ⟨pos, -⟩, multiple⟩ := cramer low le le_rfl
    have image : span ℤ ((H y).shortVectors _ Λ) ≤ V.comap (τ γ).mulVecLin :=
      span_le.2 ((carries γ).mono_right (contains (smul γ low) le'))
    have keeps {v} (hv : v ∈ V) : τ γ *ᵥ v ∈ V := mem_rowSaturation_of_nsmul_mem (n := d) (by omega)
      (by simpa only [mem_comap, map_nsmul] using! image (multiple v hv))
    have rows (i) : (B * (τ γ)ᵀ).row i ∈ V :=
      mem_of_eq_of_mem (vecMul_transpose ..) (keeps (subset_span ⟨i, rfl⟩))
    have same : (H (γ • z)).pluckerNormSq (B * (τ γ)ᵀ) = D (γ • z) :=
      pluckerNormSq_mul_of_mem_rowSaturation _ ne rows
    rw [← same, pluckerNormSq_mul, metric.invariant]
  -- As `D o` is far below `ρ`, `D` is small at all low points, among them the `γ q`. There
  -- `τ γ (u i)` is short, so it lies in `V`. These vectors generate `Λ`.
  have margin : σ (t + 2) * D o ≤ ρ := by
    grw [show D o ≤ _ from covolume, σ.mono (show t + 2 ≤ r + 20 * m + 2 by omega)]
    small
  have D_le {y} (low : Low m y) : D y ≤ ρ := metric.pluckerNormSq_le (s := s + 68 * m)
    (bounded := by small [bounded]) (base_le := by small) (degree_le := by small) (ht := by omega)
    (hm := by omega) ho low ne preserves margin
  have Λ_le : Λ ≤ V := by
    refine generated.trans_le (span_le.2 ?_)
    rintro _ ⟨γ, i, rfl⟩
    exact contains (smul γ (base _)) (D_le (smul γ (base _)))
      (carries γ ⟨by simpa using orbit 1 i, (short i).trans (by small)⟩)
  -- So `V` holds the integral vectors of `ℚ Λ`, and Cramer's rule at `q` gives the generators.
  obtain ⟨d, hd, generates⟩ := cramer (w := r + 20 * n) (base _) (D_le (base _)) (by omega)
  exact ⟨d, hd, fun v c ne multiple ↦
    generates v (mem_rowSaturation_of_nsmul_mem ne (Λ_le multiple))⟩

end IsNearlyHodgeMetric
