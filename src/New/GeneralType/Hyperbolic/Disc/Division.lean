import Lib.LinearAlgebra.PositiveForm.GramSchmidt
import New.GeneralType.Hyperbolic.Disc.Functional

/-!
# Division of vector fields along a disc by powers of the coordinate

This file prepares the two estimates for the disc functional (`Disc.FrameChange`, `Disc.Variation`)
in the proof that hyperbolic varieties are of logarithmic general type. Let `C` be a
`LogVectorFieldModel` of dimension `n`, with generating vector fields of degree `e`. A *field* is a
row `c` of coefficients in them. Its *components* `c ᵥ* components y` are the coordinates of its
vector at `y / y 0` in the `∂/∂ξ_j`; at `y` they are `y 0 ^ e` times these. The generators are
redundant: for `y` on the cone a
*relation* `v ᵥ* C.relation y` is a field with the components zero. Let `f` be `d n` holomorphic
fields along a disc `X` with a fixed centre `x`, and `J` the determinant of the Taylor coefficients
of order below `d` of their components (`jets`). A *frame* is a matrix of `n` fields.

Main result (`exists_splitsInto`): the fields `f` split into `d` holomorphic frames `c l`. A
constant unitary matrix makes the components of the group `l < d` of `n` fields vanish to the order
`l`. The frame `c l` is this group divided by `z ^ l`, after adding relations
(`IsDiscThrough.exists_pow_smul_eq`). The frames have the same mean squared length as `f` on the
circle up to relations, and `|J|` is the modulus of the product of their determinants at the centre.
Bounds for `X` bound the frames. `Disc.Variation` moves the disc along the `c l`, and
`Disc.FrameChange` improves them.
-/

open SeveralVariables Filter Topology Metric Matrix

namespace Hyperbolic.LogVectorFieldModel

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n d : ℕ} {ξ : Fin n → K}
  {M : EtaleModel k ξ} {C : LogVectorFieldModel M} {x : M.Point} {X : ℂ → C.AmbientSpace}

/-- Let the rows of `R` be the relations at `y`, combinations of the generating fields whose vector
is zero. Multiplying a field by a power of `1 - R` adds a relation to it. -/
theorem exists_vecMul_pow_eq_add_relation (γ y) (l : ℕ) :
    ∃ u, γ ᵥ* (1 - C.relation y) ^ l = γ + u ᵥ* C.relation y := by
  use -γ ᵥ* ∑ i ∈ .range l, (1 - C.relation y) ^ i
  rw [eq_add_of_sub_eq' (geom_sum_mul (1 - C.relation y) l).symm]
  simp [vecMul_add, vecMul_neg, neg_vecMul]

/-- Along a disc `X` let `z ^ l c = γ (1 - R) ^ l`, where `R` is the matrix of the relations. Then
near `z = 0` the components of `γ` are `z ^ l` times those of `c`. -/
theorem eventually_vecMul_components_eq {c γ : ℂ → C.FieldCoeffs} {l : ℕ} (hX : C.IsDiscThrough x X)
    (eq : ∀ z, z ^ l • c z = γ z ᵥ* (1 - C.relation (X z)) ^ l) : ∀ᶠ z in 𝓝 0,
      γ z ᵥ* C.components (X z) = z ^ l • c z ᵥ* C.components (X z) := by
  filter_upwards [closedBall_mem_nhds 0 one_pos] with z hz
  obtain ⟨u, hu⟩ := exists_vecMul_pow_eq_add_relation (γ z) (X z) l
  simp [← smul_vecMul, eq, hu, add_vecMul, relation_mul_components (hX.mem z hz).1]

/-- **Division by `z ^ l`.** Let `γ` be a holomorphic field (a row of coefficients in the generating
vector fields) whose vector along a disc `X` vanishes to the order `l` at the centre.
Then `γ` is `z ^ l` times a holomorphic field `c`, up to relations, the fields with vector zero.
Namely `z ^ l c = γ (1 - R) ^ l`, where `R` is the matrix of the relations. At the centre, where
`X₀ = 1`, the matrix `1 - R` takes a field to the combination of the `∂/∂ξ_j` with the same vector.
For example, along the disc `ξ = z` in `ℙ¹` the generating field `ξ ∂/∂ξ` has constant coefficients,
but up to a relation it is `z` times the generating field `∂/∂ξ`. -/
theorem IsDiscThrough.exists_pow_smul_eq (hX : C.IsDiscThrough x X) {γ}
    (hγ : AnalyticOnNhd ℂ γ (closedBall 0 1)) {l : ℕ}
    (order : ∀ j, ∀ m < l, taylorCoeff (fun z ↦ (γ z ᵥ* C.components (X z)) j) m = 0) :
    ∃ c, AnalyticOnNhd ℂ c (closedBall 0 1) ∧
      ∀ z, z ^ l • c z = γ z ᵥ* (1 - C.relation (X z)) ^ l := by
  induction l with
  | zero => exact ⟨_, hγ, by simp⟩
  | succ l ih =>
    obtain ⟨c, hc, eq⟩ := ih fun j m lt ↦ order j m (by omega)
    -- The quotient `c` by `z ^ l` has the components zero at the centre, so `G = c (1 - R)`, which
    -- is there the combination of the `∂/∂ξ_j` with these components, vanishes. Divide it by `z`.
    have zero : c 0 ᵥ* C.components (X 0) = 0 := funext fun j ↦ by
      have leading := taylorCoeff_pow_mul (hX.analyticAt_components hc j)
        ((eventually_vecMul_components_eq hX eq).mono fun _ ↦ (congrFun · j)) le_rfl
      simpa [order j l l.lt_succ_self] using leading.symm
    let G (z) := c z ᵥ* (1 - C.relation (X z))
    have centre : G 0 = c 0 ᵥ* C.components (X 0) ᵥ* C.frame .inl := by
      simp [G, relation, components, affine, hX.center]
    have hG : AnalyticOnNhd ℂ G (closedBall 0 1) := fun z hz ↦ by
      simpa [G, vecMul_sub] using (hc z hz).fun_sub ((hX.analyticOnNhd z hz).relation (hc z hz))
    refine ⟨_, hG.dslope 0, fun z ↦ ?_⟩
    have quotient : z • dslope G 0 z = G z := by simpa [centre, zero] using sub_smul_dslope G 0 z
    rw [pow_succ, mul_smul, quotient, pow_succ _ l, ← vecMul_vecMul, ← eq, smul_vecMul]

namespace FieldsOnDisc

variable (f : C.FieldsOnDisc (Fin n × Fin d))

/-- The `d n` vector fields `f` along the disc `X` *split* into the `d` holomorphic frames `c l`,
each a matrix of `n` fields: after a constant unitary change `U` of the `f`, the frame `c l` is the
group `l` of `n` fields divided by `z ^ l`, up to relations, the fields whose vector is zero. The
model is `f (i, l) = z ^ l • c l i`. Precisely, `z ^ l c l i` is the row `(i, l)` of `U f` times
`(1 - R) ^ l`, where `R` is the matrix of the relations, as in
`IsDiscThrough.exists_pow_smul_eq`. -/
def SplitsInto (X : ℂ → C.AmbientSpace) (c : Fin d → C.FieldsOnDisc (Fin n)) : Prop :=
  ∃ U ∈ unitaryGroup (Fin n × Fin d) ℂ, ∀ (l : Fin d) i z,
    z ^ l.val • c l z i = (U * f z) (i, l) ᵥ* (1 - C.relation (X z)) ^ l.val

/-- A constant change of the fields multiplies their jets by the same matrix. -/
theorem jetMatrix_mul (hX : C.IsDiscThrough x X) (U) :
    (jetMatrix d fun z ↦ U * f z * C.components (X z)) = U * f.jets X :=
  jetMatrix_eq_mul (.of_forall fun _ ↦ Matrix.mul_assoc ..)
    fun a ↦ hX.analyticAt_components (f.analyticOnNhd a)

/-- **Fields split into frames.** Along each disc `X` through `x` there are a constant unitary
matrix `U` and `d` holomorphic frames `c l` such that `z ^ l c l` is the group `l` of rows of `U f`,
up to relations (`SplitsInto`). -/
theorem exists_splitsInto (hX : C.IsDiscThrough x X) : ∃ c, f.SplitsInto X c := by
  -- A unitary matrix `U` makes the components of the rows `(i, l)` vanish to the order `l`. Divide
  -- these rows by `z ^ l`.
  obtain ⟨U, hU, triangular⟩ := (f.jets X).exists_blockTriangular_mul Prod.snd
  rw [← f.jetMatrix_mul hX] at triangular
  have order (l : Fin d) (i j) :
      ∀ m < l.val, taylorCoeff (fun z ↦ ((U * f z) (i, l) ᵥ* C.components (X z)) j) m = 0 :=
    fun m lt ↦ triangular (i := (i, l)) (j := (j, ⟨m, lt.trans l.isLt⟩)) lt
  choose row hc eq using fun l i ↦ hX.exists_pow_smul_eq (γ := fun z ↦ (U * f z) (i, l))
    (fun z hz ↦ analyticAt_const.vecMul (f.analyticOnNhd · z hz)) (order l i)
  exact ⟨fun l ↦ ⟨fun z ↦ of (row l · z), hc l⟩, U, hU, eq⟩

variable {f} {c : Fin d → C.FieldsOnDisc (Fin n)}

namespace SplitsInto

variable (hc : f.SplitsInto X c)
include hc

/-- The determinant `J` of the Taylor coefficients of `f` is, up to a factor of modulus `1`, the
product of the determinants of the frames at the centre. -/
theorem norm_det_jets (hX : C.IsDiscThrough x X) :
    ‖(f.jets X).det‖ = ∏ l, ‖(c l 0 * C.components (X 0)).det‖ := by
  obtain ⟨U, hU, eq⟩ := hc
  calc _ = ‖(jetMatrix d fun z ↦ U * f z * C.components (X z)).det‖ := by
        rw [f.jetMatrix_mul hX, det_mul, norm_mul,
          CStarRing.norm_of_mem_unitary (det_of_mem_unitary hU), one_mul]
    _ = _ := by
        rw [← norm_prod, det_jetMatrix_eq_prod (σ := fun l z ↦ c l z * C.components (X z))
          fun l i ↦ hX.analyticAt_components ((c l).analyticOnNhd i)]
        simp only [eventually_all]
        exact fun i l ↦ eventually_vecMul_components_eq hX (eq l i)

/-- If `J ≠ 0`, then each frame is a basis of the tangent space at the centre. -/
theorem det_ne_zero (hX : f.IsAdmissible x X) (l) : (c l 0 * C.components (X 0)).det ≠ 0 :=
  fun zero ↦ hX.det_jets_ne_zero <| by
    rw [← norm_eq_zero, hc.norm_det_jets hX.toIsDiscThrough,
      Finset.prod_eq_zero (Finset.mem_univ l) (by simp [zero])]

/-- If `J ≠ 0`, then `log |J|²` is the sum of the `log |det (c l)|²` at the centre. -/
theorem sum_log_eq (hX : f.IsAdmissible x X) :
    ∑ l, 2 * Real.log ‖(c l 0 * C.components (X 0)).det‖ = 2 * Real.log ‖(f.jets X).det‖ := by
  rw [hc.norm_det_jets hX.toIsDiscThrough, Real.log_prod (by simp [hc.det_ne_zero hX]),
    Finset.mul_sum]

/-- Let `f` split into `d > 0` frames `c l`, let `z` lie on the unit circle, and let `R` be the
matrix of the relations at `X z`. There are matrices `u l` such that, for every metric `b`, the mean
over `l` of the prices of the frames `c l z + u l * R` is the price of `f z`. For the metric
`e^φ |c q⁻¹|²` (`VectorFieldMetric`) the `price` of fields of mean squared length `e^φ ℓ` is
`φ + ℓ - 1`. The rows of `u l * R` are relations, so on the cone they keep the vectors. -/
theorem exists_sum_price_eq (hd : 0 < d) (z : Circle) :
    ∃ u : Fin d → C.Frame, ∀ b : C.VectorFieldMetric,
      ∑ l, b.price (X z) (c l z + u l * C.relation (X z)) = d * b.price (X z) (f z) := by
  -- On the circle `c l` is a group of rows of `U f`, up to relations and a factor of modulus `1`.
  obtain ⟨U, hU, eq⟩ := hc
  set R := C.relation (X z)
  have expand (l : Fin d) (i) : ∃ u, (z ^ l.val : ℂ) • c l z i = (U * f z) (i, l) + u ᵥ* R :=
    eq l i z ▸ exists_vecMul_pow_eq_add_relation ..
  choose u hu using expand
  -- Subtract the relation `u l i R`, divided by `z ^ l`.
  let v (l : Fin d) := -(z ^ l.val : ℂ)⁻¹ • of (u l)
  have group (i) (l : Fin d) : (U * f z) (i, l) = (z ^ l.val : ℂ) • (c l z + v l * R) i := by
    have row : (c l z + v l * R) i = c l z i - (z ^ l.val : ℂ)⁻¹ • u l i ᵥ* R := by
      rw [Matrix.smul_mul, neg_smul, ← sub_eq_add_neg]
      rfl
    rw [row, smul_sub, smul_inv_smul₀ (by simp), hu, add_sub_cancel_right]
  -- The weights `|z ^ l|² / d` are `1 / d`, and `U` keeps the length.
  refine ⟨v, fun b ↦ ?_⟩
  calc ∑ l, b.price (X z) (c l z + v l * R) = d * b.price (X z) (U * f z) := by
        rw [b.price_eq_sum group (by simp [hd.ne'])]
        simp [← Finset.mul_sum, hd.ne']
    _ = d * b.price (X z) (f z) := by
        simp only [VectorFieldMetric.price, Matrix.mul_assoc, sum_normSq_unitary_mul hU]

end SplitsInto

/-- Let the `d n` fields `f` split into the `d` frames `c l` along an admissible disc `X`
(`IsAdmissible`; it gives `d > 0` and puts `X z` on the cone). Let `b` be a metric on the fields
whose matrix is invertible (`hb`), so that all fields have finite length. Let `Q` be the Levi form
of its weight, and `ρ = b.curvature` the largest value of `Q` on fields of length at most `1`. If
at a point `z` of the circle the `price` of `f z`, an upper bound for the logarithm of the mean
squared length of its rows, is at most `s`, then the mean of `Q` on the `d n` fields
`e^{-s/2} c l z i` is at most `ρ`. -/
theorem SplitsInto.sum_leviForm_le [NeZero n] (hc : f.SplitsInto X c)
    (hX : f.IsAdmissible x X) {b : C.VectorFieldMetric} (hb : IsUnit b.basis) {z : Circle} {s : ℝ}
    (price_le : b.price (X z) (f z) ≤ s) : ∑ l, ∑ i,
      C.leviForm b.weight (X z) ((-s / 2 : ℂ).exp • c l z i) ≤ d * n * b.curvature (X z) := by
  -- After adding relations, the frames have the same total squared length as `f`.
  obtain ⟨u, sum⟩ := hc.exists_sum_price_eq hX.d_pos z
  set y := X z
  let g (l) := c l z + u l * C.relation y
  have mem : y ∈ C.cone := hX.mem_cone z
  have nonneg : 0 ≤ b.curvature y := b.curvature_nonneg
  -- The inequality `a + 1 ≤ e^a` bounds the total squared length.
  have short := calc ∑ l, ∑ i, normSq ((g l * b.basis⁻¹) i)
    _ = n * (∑ l, b.price y (g l) + d * (1 - b.weight y)) := by
        simp [Finset.sum_add_distrib, ← Finset.sum_div]
        field [NeZero.ne]
    _ ≤ n * (d * Real.exp (s - b.weight y)) := by
        grw [sum, price_le, ← Real.add_one_le_exp, ← mul_add, add_sub, add_sub_right_comm]
  -- Relations do not change the Levi form.
  calc _ = Real.exp (-s) * ∑ l, ∑ i, C.leviForm b.weight y (c l z i) := by
        simp [leviForm, leviFormDiag_smul_right, Complex.norm_exp, sq, ← Real.exp_add,
          Finset.mul_sum]
    _ ≤ Real.exp (-s) * (b.curvature y * Real.exp (b.weight y) *
          ∑ l, ∑ i, normSq ((g l * b.basis⁻¹) i)) := by
        gcongr
        simp only [Finset.mul_sum]
        gcongr with l _ i
        exact (leviForm_add_relation b.isMetricWeight mem _ _).ge.trans (b.leviForm_le hb mem.1 _)
    _ ≤ _ := by
        grw [short, Real.exp_sub, Real.exp_neg]
        exact le_of_eq (by field)

variable (f) in
/-- **The frames are bounded.** Let the disc `X` have its boundary in a compact set `Q`. Then the
coefficients of the frames into which `f` splits along `X` have a norm at most `B` on the unit
circle, where `B` depends only on `f` and `Q`. -/
theorem exists_norm_le_of_splitsInto {Q} (hQ : IsCompact Q) : ∃ B, ∀ {X c}, f.SplitsInto X c →
    ∀ z : Circle, X z ∈ Q → ∀ (l : Fin d) i, ‖c l z i‖ ≤ B := by
  -- On the circle the field `c l z i` has the norm of `u f(z) (1 - R) ^ l`, with a row `u` of `U`
  -- and the relations `R` at `y = X z`. The largest of these norms over `l` is a continuous
  -- function `F` of `(z, u, y)`, which ranges over a compact set.
  let F (z : Circle) (u y) := ‖fun l : Fin d ↦ u ᵥ* f z ᵥ* (1 - C.relation y) ^ l.val‖
  have hR : Continuous (1 - C.relation ·) := by fun_prop [relation]
  have hF : Continuous ↿F := continuous_norm.comp <| continuous_pi fun l : Fin d ↦
    (continuous_snd.fst.matrix_vecMul f.continuous.fst').matrix_vecMul (hR.snd'.snd'.pow l)
  obtain ⟨B, le_B⟩ : BddAbove (↿F '' .univ ×ˢ closedBall 0 1 ×ˢ Q) :=
    (isCompact_univ.prod <| (isCompact_closedBall ..).prod hQ).bddAbove_image hF.continuousOn
  refine ⟨B, fun {X c} hc z mem l i ↦ ?_⟩
  obtain ⟨U, hU, eq⟩ := hc
  have hu : U (i, l) ∈ closedBall 0 1 := by
    simp [pi_norm_le_iff_of_nonneg, entry_norm_bound_of_unitary hU]
  calc _ = ‖(z ^ l.val : ℂ) • c l z i‖ := by simp [norm_smul]
    _ ≤ F z (U (i, l)) (X z) := (congrArg _ (eq l i z)).trans_le (norm_le_pi_norm _ l)
    _ ≤ B := le_B ⟨(_, _, _), ⟨trivial, hu, mem⟩, rfl⟩

end FieldsOnDisc

end Hyperbolic.LogVectorFieldModel
