import Lib.Growth.Ackermann
import Lib.LinearAlgebra.Rank.Factorization
import Lib.Hermitian.SpecialPoint.Basic
import Lib.Hermitian.Slice.Denominator
import Lib.Hermitian.BoundedDomain.Holomorphic
import Lib.Elimination.Root.Bound

/-!
# Points fixed by a maximal torus, and special points

This file constructs special (CM) points of a hermitian symmetric domain, with effective bounds. The
domain lies in `𝔤_ℝ` for a Lie algebra `𝔤` over `ℤ`; the pair is the datum `D`. Let `y` be a point
and `U` a rational subalgebra normalised by `y`. Its *slice* is the part of the domain in `y + U_ℝ`,
a weakly special subdomain.

The domain has a point of bounded norm (`exists_mem_domainNormLE`), namely one of least Euclidean
norm. Some point `x` of the slice is fixed by a maximal torus of `U` with bounded generators
(`IsNormalisedSubalgebra.exists_isTorusAt`). Round a large multiple of a point of bounded norm to an
integer vector `c` whose projection to `U` is regular. The Killing product with `c` has a maximum
`x` on the slice, so the projection commutes with `x`; take its centraliser in `U`. If `y ∈ U_ℝ`,
then `x` is special and can be taken close to `y`
(`IsNormalisedSubalgebra.exists_isSmallWithSpecialBasePoint_near`). Such points are the base points
of canonical towers and in the study of Galois images. Bounds are terms of two rapidly increasing
sequences `σ.dim s ≤ σ s` (`GrowthScale`): if the rank of `𝔤` is at most `σ.dim s`, and the other
data at most `σ s`, the result is at most `σ (s + c)` for an absolute `c`.

Reference: Milne, Shimura varieties and moduli, 2011, Proposition 8.1 (after Mumford, 1969, p. 348);
Deligne, Travaux de Shimura, 1971, 5.1 (Milne, Introduction to Shimura varieties, 2017, Lemma 13.3).
-/

open Matrix Submodule

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {U : Submodule ℚ (Fin n → ℚ)} {o y : Fin n → ℝ}
  {σ : GrowthScale} {s : ℕ}

/-- **A point of small norm.** Let `σ.dim s ≤ σ s` be the terms of two fast growing sequences with
`σ s ^ σ.dim s ≤ σ (s + 1)` (`GrowthScale`). If the rank is at most `σ.dim s` and the structure
constants are at most `σ s`, then the domain has a point whose coordinates are at most `σ (s + 9)`
in absolute value. -/
theorem exists_mem_domainNormLE (size : D.SizeIn σ s) :
    (D.domainNormLE (σ (s + 9))).Nonempty := by
  -- Take a point `y` of least Euclidean norm on the domain. The flow of `ad w` preserves the
  -- domain, so the derivative of `y ⬝ᵥ y` in the direction `⁅w, y⁆` vanishes.
  obtain ⟨y, hy, critical⟩ : ∃ y ∈ D.domain, ∀ w, ⁅w, y⁆ ⬝ᵥ y = 0 := by
    simpa using D.exists_lie_dotProduct_eq_zero .one
  -- So the dual vector `v` of `y` for the Killing form `B` has `B([y, v], [y, v]) = 0`. Its squared
  -- Hodge norm is then `-B(v, v)`, a quadratic form in `y` with small entries.
  have perfect := D.isKilling.isUnit_killing ℝ
  have entry_le : ∀ i j, |(D.killing ℝ)⁻¹ i j| ≤ σ (s + 6) := size.abs_inv_killing_le
  let v := (D.killing ℝ)⁻¹ *ᵥ y
  have dual : D.killing ℝ *ᵥ v = y := by
    simp [v, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 perfect)]
  have null : ⁅y, v⁆ ⬝ᵥ D.killing ℝ *ᵥ ⁅y, v⁆ = 0 := by
    rw [← D.killing_assoc, dual, critical]
  have v_le := calc D.hodgeNormSq y v
    _ = y ⬝ᵥ (-(D.killing ℝ)⁻¹) *ᵥ y := by
      rw [D.hodgeNormSq_eq_two_mul_sub, null, dual]
      simp [v, neg_mulVec, dotProduct_comm]
    _ ≤ (n * ‖y‖) ^ 2 * σ (s + 6) := by
      simpa only [Fintype.card_fin] using dotProduct_mulVec_self_le (by simpa) (norm_le_pi_norm y)
    _ ≤ (n * ‖y‖ * σ (s + 6)) ^ 2 := by
      grw [mul_pow (n * ‖y‖), ← le_self_pow₀ (σ.one_le_cast _) two_ne_zero]
  -- Apply the Cauchy–Schwarz inequality to `B(v, y) = y ⬝ᵥ y`, and cancel `‖y‖`.
  have square := calc ‖y‖ ^ 2
    _ ≤ |v ⬝ᵥ D.killing ℝ *ᵥ y| := by
      grw [D.killing_comm, dual, pi_norm_sq_le_dotProduct, ← le_abs_self]
    _ ≤ n * ‖y‖ * σ (s + 6) * n := by
      grw [abs_killing_le_mul hy hy (by positivity) v_le, neg_killing_self_le hy]
    _ ≤ ‖y‖ * σ (s + 9) := by
      grw [← show (n * σ (s + 6) * n : ℝ) ≤ σ (s + 9) by small [size.rank_le]]
      exact le_of_eq (by ring)
  exact ⟨y, hy, by nlinarith [σ.cast_pos (s + 9)]⟩

namespace IsNormalisedSubalgebra

variable (hU : D.IsNormalisedSubalgebra U y)
include hU

/-- **The projection of a vector near a large multiple of a point commutes with a point of the
slice**, the part of the domain in `y + U_ℝ`. Let `a` differ from `q o`, for a point `o` of the
domain, by a vector of Hodge norm at most `r` at `o`, where `q` is much larger than `r K²`. Then the
projection of `a` to `U_ℝ` commutes with a point `z` of the slice. If `o` is `y` itself, the Hodge
norms at `z` and `y` agree up to the factor `1 + 1 / K`. -/
theorem exists_mem_slice_lie_proj_eq_zero (ho : o ∈ D.domain) {a : Fin n → ℝ} {q r K : ℝ}
    (hK : 1 ≤ K) (hr : 0 < r) (large : r * (4 * n * K ^ 2 + 2) ≤ q)
    (near : D.hodgeNormSq o (q • o - a) ≤ r ^ 2) :
    ∃ z ∈ D.slice U y, (o = y → D.HodgeNormsComparable (1 + K⁻¹) z y) ∧
      ⁅z, D.proj U.realSpan *ᵥ a⁆ = 0 := by
  -- Let `B(a, ·)` be largest on the slice at `z`.
  have gap : 4 * n * r * K ^ 2 < q - r := by linarith
  have pos : 0 < q - r := gap.trans_le' (by positivity)
  obtain ⟨z, hz, chain, critical⟩ := exists_killing_lie_eq_zero ho hr.le pos near isClosed_slice
    (fun _ ↦ And.left) (self_mem_slice (U := U) hU.mem)
  refine ⟨z, hz, ?close, ?commute⟩
  case commute =>
    -- Then `[z, a]` is orthogonal to `U_ℝ`, and the projection commutes with `ad z`.
    have real := hU.nondegenerateOn_killing_realSpan
    have at_z := hU.of_mem_slice hz
    have perp (b) (hb : b ∈ U.realSpan) : b ⬝ᵥ D.killing ℝ *ᵥ ⁅z, a⁆ = 0 := critical b fun t ↦
      (slice_eq_of_mem hz).le (at_z.innerAut_mulVec_mem_slice (U.realSpan.smul_mem t hb))
    rw [← D.orthogonalProj_ad_comm at_z.ad_mem]
    exact real.orthogonalProj_eq_zero_iff.2 (mem_perp.2 perp)
  case close =>
    -- If `o = y`, then `(q + r) B(y, y) ≤ (q - r) B(y, z)` bounds the distance.
    rintro rfl
    have rank : -(o ⬝ᵥ D.killing ℝ *ᵥ o) ≤ n := neg_killing_self_le ho
    have drop : o ⬝ᵥ D.killing ℝ *ᵥ o - o ⬝ᵥ D.killing ℝ *ᵥ z ≤ 2 * n * r / (q - r) := by
      rw [le_div_iff₀ pos]
      linarith [mul_le_mul_of_nonneg_left rank hr.le]
    refine (hodgeNormsComparable_of_killing_le hz.1 ho (by bound) ?_).symm
    calc _ ≤ 2 * n * r / (q - r) * (1 + 1) := by grw [drop, inv_le_one_of_one_le₀ hK]
      _ = 4 * n * r * K ^ 2 / (q - r) * K⁻¹ ^ 2 := by field
      _ ≤ _ := by grw [(div_le_one pos).2 gap.le, one_mul, add_sub_cancel_left]

/-- **A point of `y + U_ℝ` is fixed by a maximal torus of bounded size.** Let `U` be a subalgebra
normalised by `y` and spanned by integer vectors with entries at most `σ s`. Let the rank of `𝔤` be
at most `σ.dim s` and its structure constants at most `σ s`. Then some point `x` of the domain in
`y + U_ℝ` is fixed by a torus `C` that is a Cartan subalgebra of `U` and has generators with entries
at most `σ (s + 56)`. If `y` has norm at most `σ s`, the Hodge norms at `x` and `y` agree up to the
factor `1 + 1 / σ s`. Here `σ` is a fast growing sequence (`GrowthScale`), and the offset `56` is
generous. -/
theorem exists_isTorusAt (size : D.SizeIn σ s) (small : U.SpanSizeLE (σ s)) :
    ∃ x ∈ D.slice U y, (‖y‖ ≤ σ s → D.HodgeNormsComparable (1 + (σ s : ℝ)⁻¹) x y) ∧
      ∃ C, D.IsTorusAt C x ∧ D.IsCartanIn U C ∧ C.SpanSizeLE (σ (s + 56)) := by
  -- Take a point `o` of small norm, and `o = y` if `y` has small norm.
  obtain ⟨o, ho, eq⟩ : ∃ o ∈ D.domainNormLE (σ (s + 9)), ‖y‖ ≤ σ s → o = y := by
    by_cases norm_le : ‖y‖ ≤ σ s
    · exact ⟨y, ⟨hU.mem, by small⟩, fun _ ↦ rfl⟩
    · exact (exists_mem_domainNormLE size).imp fun o ho ↦ ⟨ho, (absurd · norm_le)⟩
  -- The columns of the numerator `B` of the projection onto `U` span `U`. Round a large multiple of
  -- `o` to an integer vector `c` such that `B c` has the largest degree in `U`.
  have dim_le := size.rank_le
  let B := (D.proj U).num
  let q : ℝ := σ (s + 30)
  obtain ⟨c, largest, c_near : ‖q • o - Int.cast ∘ c‖ ≤ n ^ 2 + 1⟩ :=
    D.exists_isMaxOn_mulVec_near (B.map (↑)) (q • o)
  have range := hU.nondegenerateOn_killing.range_num_orthogonalProj
  rw [range, ← intCast_comp_mulVec] at largest
  -- The Hodge norm at `o` is near the standard norm, so the rounding error is short, and `B c`
  -- commutes with a point `x` of the slice.
  have near := calc D.hodgeNormSq o (q • o - (↑) ∘ c)
    _ ≤ σ (s + 19) * n * ‖q • o - Int.cast ∘ c‖ ^ 2 := by
      simpa using
        (isShortBasis_one_of_mem_domainNormLE (size.mono le_self_add) ho).hodgeNormSq_act_le _
    _ ≤ σ (s + 25) := by
      grw [c_near]
      small
    _ ≤ σ (s + 25) ^ 2 := le_self_pow₀ (σ.one_le_cast _) two_ne_zero
  obtain ⟨x, hx, x_near, commute⟩ := hU.exists_mem_slice_lie_proj_eq_zero ho.1 (σ.one_le_cast s)
    (σ.cast_pos _) (by simp only [q]; small) near
  have fixes : (↑) ∘ (B *ᵥ c) ∈ D.stabilizer x := mem_stabilizer_iff.2 <| by
    show ⁅x, ((↑) ∘ (B *ᵥ c) : Fin n → ℝ)⁆ = 0
    rw [intCast_comp_mulVec, map_num_proj, smul_mulVec, lie_smul, commute, smul_zero]
  have regular : D.IsRegularIn U ((↑) ∘ (B *ᵥ c)) :=
    ⟨range.le ⟨_, (intCast_comp_mulVec B c).symm⟩, largest,
      isSemisimple_ad_of_mem_stabilizer hx.1 fixes⟩
  obtain ⟨torus, cartan⟩ := regular.isTorusAt hx.1 fixes
  -- The torus is the centraliser of `B c` in `U`. As `B` and `c` are small, it is cut out by small
  -- linear equations, so has small generators.
  have B_le : ∀ i j, (B i j).natAbs ≤ σ (s + 13) :=
    (D.den_le_and_num_proj_le_of_spanSizeLE size small).2
  have c_le (i) := calc (|c i| : ℝ)
    _ ≤ ‖(Int.cast ∘ c : Fin n → ℝ)‖ := norm_le_pi_norm (Int.cast ∘ c : Fin n → ℝ) i
    _ ≤ σ (s + 30) * σ (s + 9) + (n ^ 2 + 1 : ℝ) := by
      grw [norm_le_norm_add_norm_sub (q • o), c_near, norm_smul, ho.2, Real.norm_natCast]
    _ ≤ σ (s + 35) := by small
  have a_le (i) : ((B *ᵥ c) i).natAbs ≤ σ (s + 40) := by small
  have Z_small : (ℚ ∙ ((↑) ∘ (B *ᵥ c) : Fin n → ℚ)).centralizer.SpanSizeLE (σ (s + 50)) :=
    D.spanSizeLE_transporter (size.mono le_self_add)
      (spanSizeLE_span_singleton a_le) spanSizeLE_bot
  exact ⟨x, hx, x_near ∘ eq, _, torus, cartan, (small.mono (by small)).inf Z_small (by small)⟩

/-- **There is a special point of bounded size close to a given point.** Let `U` be a subalgebra
spanned by integer vectors with entries at most `σ s`, let `y ∈ U_ℝ` be a point of the domain of
norm at most `σ s`, and let `𝔤` have rank at most `σ.dim s` and structure constants at most `σ s`.
Then the domain has a point `x ∈ U_ℝ` such that the Hodge norms at `x` and `y` agree up to the
factor `1 + 1 / σ s`, and `x` lies in the real span of a commutative rational subalgebra. The norm
of `x` and the entries of integer generators of that subalgebra are at most `σ (s + 56)`. -/
theorem exists_isSmallWithSpecialBasePoint_near (size : D.SizeIn σ s)
    (small : U.SpanSizeLE (σ s)) (mem : y ∈ U.realSpan) (norm_le : ‖y‖ ≤ σ s) :
    ∃ x ∈ D.slice U y, ∃ near : D.HodgeNormsComparable (1 + (σ s : ℝ)⁻¹) x y,
      (D.recenter x near.mem).IsSmallWithSpecialBasePoint (σ (s + 56)) := by
  -- Take a point `x` of the slice near `y` that is fixed by a small maximal torus `C` of `U`.
  obtain ⟨x, hx, near_of_le, C, torus, maximal, spanned⟩ := hU.exists_isTorusAt size small
  have near : D.HodgeNormsComparable (1 + (σ s : ℝ)⁻¹) x y := near_of_le norm_le
  have x_le : ‖x‖ ≤ σ (s + 56) := by
    grw [near.symm.norm_right_le_mul_one_add_norm_left size, σ.inv_le_one]
    small
  -- It lies in `y + U_ℝ = U_ℝ`, hence in `C_ℝ`, as `C` is its own centraliser in `U`.
  have x_mem : x ∈ C.realSpan := torus.mem_realSpan maximal (by simpa using add_mem hx.2 mem)
  exact ⟨x, hx, near,
    { sizeLE := ⟨size.toSizeLE.mono (by small), x_le⟩
      exists_torus := ⟨C, spanned, torus.le_centralizer, x_mem⟩ }⟩

/-- Some point of the domain in `y + U_ℝ` is fixed by a Cartan subalgebra of `U`. -/
theorem exists_mem_slice_isTorusAt :
    ∃ x ∈ D.slice U y, ∃ C, D.IsTorusAt C x ∧ D.IsCartanIn U C := by
  -- Some term `σ s` of a fast growing sequence bounds `𝔤` and generators of `U`.
  let σ := Size.𝒮
  obtain ⟨s, size, small : U.SpanSizeLE (σ s)⟩ :=
    ((D.eventually_sizeLE σ).and (U.eventually_spanSizeLE σ)).exists
  obtain ⟨x, hx, -, C, torus, maximal, -⟩ := hU.exists_isTorusAt size.sizeIn small
  exact ⟨x, hx, C, torus, maximal⟩

end IsNormalisedSubalgebra

/-- **A small special point.** Let the rank and the structure constants be at most `σ s`, on a scale
with `σ t ≤ σ.dim (t + 1)` for all `t`. Then the domain has a point of norm at most `σ (s + 200)` in
the real span of a commutative rational subalgebra with generators of size at most `σ (s + 200)`. -/
theorem exists_isSmallWithSpecialBasePoint_recenter (hσ : σ.Absorbs id)
    (size : D.toLieLattice.SizeLE (σ s)) :
    ∃ y hy, (D.recenter y hy).IsSmallWithSpecialBasePoint (σ (s + 200)) := by
  replace size : D.SizeIn σ (s + 1) := size.sizeIn_succ hσ
  obtain ⟨z, hz, norm_le⟩ := exists_mem_domainNormLE size
  obtain ⟨y, -, near, pointed⟩ :=
    (isNormalisedSubalgebra_top hz).exists_isSmallWithSpecialBasePoint_near (size.mono le_self_add)
    Submodule.spanSizeLE_top (by simp) norm_le
  exact ⟨y, near.mem, pointed.of_le (by omega)⟩

end HermitianDatum
