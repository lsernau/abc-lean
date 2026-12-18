import Lib.Theta.Torus.Endomorphism

/-!
# Endomorphisms congruent to antilinear maps factor through a proper subtorus

This file is the linear algebra of the induction step in `CMTorsion.Antilinear`; the plan of the
folder and its glossary are in `CMTorsion.Main`. Let `X = ℝ^{2g} / ℤ^{2g}` be a principally
polarised torus with complex structure `J`. An integer matrix `z` is an *endomorphism* if
`J z = z J` (`IsComplexTorusHom J J z`), and an *antilinear map* if `-J z = z J` (`IsComplexTorusHom
J (-J) z`).

A ring `C` of integer matrices has *trace denominator* `N` (`HasTraceDenominator`) if the *average*
of each integer matrix, `N` times its projection onto the span of `C` for the form `tr (x y)`, lies
in `C`. For the scalars `C = ℤ` the projection is `x ↦ tr x / 2 g`, so `N = 2 g` serves and the
average of `x` is `tr x`. If `C` is a commutant, the discriminant of its trace form serves, unless
it is zero.

**Main result** (`IsAveragingRing.exists_isProjection`). Let `C ⊇ End X` have trace denominator
`N`, and let `z ↦ J z J` keep its real span. Let `C` commute with `u` and `J u` for some real matrix
`u ≠ 0` (`IsAveragingRing`). Let the endomorphism `φ` be congruent modulo `n` to an antilinear map.
Then there is a subtorus `X₀ ≠ X`, with orthogonal projection `q / N` for the polarisation, such
that `N² φ ≡ q φ q` modulo `n`.

**Idea.** By averaging, `N φ` is congruent to an antilinear `z ∈ C`. Let the image of `z`
generate `X₀` under `C`, so that `q z = N z`. As `u z = J z J u = -u z`, the matrix `u` kills `X₀`,
and `X₀ ≠ X`. The Rosati adjoint `φ† ∈ C` keeps `X₀`, so `q φ† q = N φ† q`, and `q φ q = N q φ` by
taking adjoints. Hence `N² φ ≡ N z = q z ≡ N q φ = q φ q`.
-/

open Matrix Submodule

variable {κ μ : Type} [Fintype κ] [Fintype μ] {j : Matrix κ κ ℝ} {j' : Matrix μ μ ℝ} {N n : ℕ}

variable (j n) in
/-- The integer matrix `φ` is an endomorphism of the torus with complex structure `j`, and
`φ = s + n x` for integer matrices `s` and `x`, where `s` anticommutes with `j` (an antilinear map).
For example, `n` times any endomorphism is congruent to `s = 0`. As `tr s = 0`, the integer `a` on
an elliptic curve can be such a `φ` only if `n ∣ 2 a`. Such `φ` arise from `n`-torsion points on
which a Galois action commutes with complex conjugation. -/
def IsAntilinearMod (φ : Matrix κ κ ℤ) : Prop :=
  IsComplexTorusHom j j φ ∧ ∃ s x, IsComplexTorusHom j (-j) s ∧ φ = s + n • x

/-- If `φ` is antilinear modulo `n` on one torus, and `a`, `b` are homomorphisms to and from a
second torus, then `a φ b` is antilinear modulo `n` on the second. -/
theorem IsAntilinearMod.mul_mul {φ a b} (hφ : IsAntilinearMod j n φ) (ha : IsComplexTorusHom j j' a)
    (hb : IsComplexTorusHom j' j b) : IsAntilinearMod j' n (a * φ * b) := by
  obtain ⟨hom, s, x, hs, rfl⟩ := hφ
  exact ⟨(ha.mul hom).mul hb, a * s * b, a * x * b, (ha.neg_complexStructure.mul hs).mul hb,
    by simp [Matrix.mul_add, Matrix.add_mul, -nsmul_eq_mul]⟩

/-- Let the ring `C` of integer matrices have trace denominator `N` and keep the rational subspace
`K`. If a projection `π` onto `K` lies in the rational span of `C`, then `N π` is an integer
matrix. -/
theorem Matrix.HasTraceDenominator.exists_intCast_eq_smul_projection [DecidableEq κ]
    {C : Subring (Matrix κ κ ℤ)} (h : HasTraceDenominator C N) {K : Submodule ℚ (κ → ℚ)}
    (keeps : ∀ w ∈ C, ∀ x ∈ K, w.map (↑) *ᵥ x ∈ K) {π} (π_mem : π ∈ spanOver ℤ ℚ C)
    (onto : ∀ x, π *ᵥ x ∈ K) (π_fixes : ∀ x ∈ K, π *ᵥ x = x) :
    ∃ q : Matrix κ κ ℤ, q.map (↑) = (N : ℚ) • π := by
  let c : ℤ → ℚ := (↑)
  -- An integral projection `P` onto `K` has the same traces against `C`. So its average `q` is
  -- `N π`.
  obtain ⟨P, P_mem : ∀ x, P.map c *ᵥ x ∈ K, fixes : ∀ x ∈ K, P.map c *ᵥ x = x⟩ :=
    K.exists_projection_of_isDedekindDomain ℤ
  have left : P.map c * π = π := ext_iff_mulVec.2 fun x ↦ by simpa using fixes _ (onto x)
  have right (w) (hw : w ∈ C) : π * (w.map c * P.map c) = w.map c * P.map c :=
    ext_iff_mulVec.2 fun x ↦ by simpa using π_fixes _ (keeps w hw _ (P_mem x))
  obtain ⟨q, q_mem, trace_eq⟩ := h.exists_projection P
  refine ⟨q, h.eq_of_trace_mul_eq (subset_span ⟨q, q_mem, rfl⟩)
    (smul_mem _ _ π_mem) fun w hw ↦ ?_⟩
  calc (q.map c * w.map c).trace = N * (P.map c * w.map c).trace :=
        trace_mul_eq_of_mem_span trace_eq (subset_span ⟨w, hw, rfl⟩)
    _ = N * (π * w.map c * P.map c).trace := by rw [mul_assoc, right w hw, trace_mul_comm]
    _ = ((N : ℚ) • π * w.map c).trace := by simp [trace_mul_cycle π, left]

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι}
  {C : Subring (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)}

local notation "J" => complexStructure τ

/-- An integer matrix is antilinear if and only if `z ↦ J z J` fixes it. -/
theorem isComplexTorusHom_neg_iff {z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} :
    IsComplexTorusHom J (-J) z ↔ J * z.map (↑) * J = z.map (↑) :=
  ⟨fun hz : -J * _ = _ ↦ by simp [mul_assoc, ← hz, ← mul_assoc J J, complexStructure_mul_self],
    fun hz ↦ by simpa [IsComplexTorusHom, ← mul_assoc, complexStructure_mul_self] using
      congr(-J * $hz).symm⟩

variable (τ C N) in
/-- A ring `C ⊇ End τ` of integer matrices, with trace denominator `N`, over which antilinear maps
average to antilinear maps with a common left kernel. In `CMTorsion.Antilinear` either `C = End τ`
and `u = 1`, or `C` is the commutant of the monodromy quotients of a Galois degeneration and
`u = J - J'` for a second complex structure `J'`. -/
structure IsAveragingRing : Prop extends HasTraceDenominator C N where
  le : τ.endomorphismRing ≤ C
  /-- The map `z ↦ J z J`, which fixes the antilinear maps, keeps the real span. -/
  stable : ∀ z ∈ C, J * z.map (↑) * J ∈ spanOver ℤ ℝ C
  /-- The ring commutes with `u` and `J u` for some `u ≠ 0`. Then `u z = J z J u = -u z` is zero
  for antilinear `z ∈ C`. -/
  exists_commute : ∃ u ≠ (0 : Matrix _ _ ℝ), ∀ w ∈ C,
    Commute u (w.map (↑)) ∧ Commute (J * u) (w.map (↑))

namespace IsAveragingRing

variable (h : τ.IsAveragingRing N C)
include h

/-- **Averaging.** If `φ` is antilinear modulo `n`, then `N φ` is congruent modulo `n` to an
antilinear element of `C`. -/
theorem exists_nsmul_eq_add {φ} (hφ : IsAntilinearMod J n φ) :
    ∃ z ∈ C, IsComplexTorusHom J (-J) z ∧ ∃ y, N • φ = z + n • y := by
  -- Let `φ = s + n x`, and `y` the average of `x`. Then `z = N φ - n y` is that of `s`.
  obtain ⟨hom, s, x, hs, rfl⟩ := hφ
  obtain ⟨y, y_mem, trace_eq⟩ := h.exists_projection x
  let z := N • (s + n • x) - n • y
  have z_mem : z ∈ C := sub_mem (nsmul_mem (h.le hom) N) (nsmul_mem y_mem n)
  refine ⟨z, z_mem, isComplexTorusHom_neg_iff.2 ?_, y, (sub_add_cancel ..).symm⟩
  let S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := s.map (↑)
  let Z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := z.map (↑)
  have average {W : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hW : W ∈ spanOver ℤ ℝ C) :
      (Z * W).trace = N * (S * W).trace :=
        trace_mul_eq_of_mem_span (c := N) (hw := hW) fun w hw ↦ by
    simp [z, sub_mul, add_mul, trace_eq w hw, mul_left_comm, -nsmul_eq_mul]
  -- As `J S J = S`, the element `J Z J` of the real span has the same traces as `Z`.
  have turn (u w : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
      (J * u * J * w).trace = (u * (J * w * J)).trace := by
    simp only [mul_assoc, trace_mul_comm J (u * _)]
  refine h.eq_of_trace_mul_eq (h.stable z z_mem) (subset_span ⟨z, z_mem, rfl⟩) fun w hw ↦ ?_
  let W : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := w.map (↑)
  calc (J * Z * J * W).trace = N * (J * S * J * W).trace := by
        rw [turn, turn, average (h.stable w hw)]
    _ = (Z * W).trace := by
        rw [isComplexTorusHom_neg_iff.1 hs, average (W := W) (subset_span ⟨w, hw, rfl⟩)]

/-- **The denominator of the projection onto a subtorus.** Let `K` be a rational subspace whose real
span is stable under `J`, so that it defines a subtorus. Let `K` be stable under an averaging ring
`C` (`IsAveragingRing`) with trace denominator `N`; so `C ⊇ End τ`, and `N` times the projection
onto the span of `C`, for the form `tr (x y)`, maps integer matrices into `C`. Then `N` times the
orthogonal projection onto the subtorus is an endomorphism `q`, and an integer matrix `a` has
`q a = N a` if and only if its image lies in `K`. -/
theorem exists_isProjection_of_invariant_subtorus {K : Submodule ℚ (ι ⊕ ι → ℚ)}
    (keeps : ∀ w ∈ C, ∀ x ∈ K, w.map (↑) *ᵥ x ∈ K)
    (complex : ∀ x ∈ K.realSpan, J *ᵥ x ∈ K.realSpan) :
    ∃ q, τ.IsProjection q N ∧ ∀ a : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ, q * a = N • a ↔
      ∀ x, a.map (↑) *ᵥ x ∈ K := by
  -- The numerator of the orthogonal projection `π` is an endomorphism, so it lies in `C`, and `π`
  -- lies in the rational span of `C`.
  let c : ℤ → ℚ := (↑)
  have hK : (Matrix.J ι ℚ).NondegenerateOn K := nondegenerateOn_J complex
  let π := (Matrix.J ι ℚ).orthogonalProj K
  have hom : IsComplexTorusHom J J π.num :=
    (isProjection_of_map_eq_smul_orthogonalProj complex π.den_ne_zero.pos (map_num_eq_smul π)).hom
  have π_mem : π ∈ spanOver ℤ ℚ C :=
    (smul_mem_iff _ (mod_cast π.den_ne_zero)).1 (subset_span ⟨π.num, h.le hom, map_num_eq_smul π⟩)
  -- So `q = N π` is integral, hence a projection of level `N`, and `π` fixes exactly `K`.
  obtain ⟨q, eq : q.map c = (N : ℚ) • π⟩ := h.exists_intCast_eq_smul_projection keeps π_mem
    orthogonalProj_mem fun _ ↦ hK.orthogonalProj_eq_self_iff.2
  refine ⟨q, isProjection_of_map_eq_smul_orthogonalProj complex h.pos eq, fun a ↦ ?_⟩
  calc q * a = N • a ↔ π * a.map c = a.map c := by
        rw [← (map_injective (Int.cast_injective (α := ℚ))).eq_iff, map_mul_intCast,
          map_intCast_nsmul_eq_smul, eq, smul_mul_assoc, smul_right_inj (mod_cast h.pos.ne')]
    _ ↔ ∀ x, a.map c *ᵥ x ∈ K := by
        simp only [ext_iff_mulVec, ← mulVec_mulVec, π, hK.orthogonalProj_eq_self_iff]

/-- An antilinear element `z` of an averaging ring `C` (`IsAveragingRing`) maps into a proper
subtorus that `C` keeps, given by a rational subspace `K` whose real span is stable under `J`. -/
theorem exists_invariant_subtorus_ne_top {z} (hz : z ∈ C)
    (antilinear : IsComplexTorusHom J (-J) z) :
    ∃ K ≠ (⊤ : Submodule ℚ (ι ⊕ ι → ℚ)), (∀ w ∈ C, ∀ x ∈ K, w.map (↑) *ᵥ x ∈ K) ∧
      (∀ x ∈ K.realSpan, J *ᵥ x ∈ K.realSpan) ∧ ∀ x, z.map (↑) *ᵥ x ∈ K := by
  -- Let `K` be spanned by the images of the `w z`, with `w` in `C`. The ring keeps it.
  let K : Submodule ℚ (ι ⊕ ι → ℚ) := ⨆ w ∈ C, ((w * z).map (↑)).mulVecLin.range
  have range_le {w} (hw : w ∈ C) : ((w * z).map (↑)).mulVecLin.range ≤ K :=
    le_iSup₂_of_le w hw le_rfl
  have keeps (v) (hv : v ∈ C) : K ≤ K.comap (v.map (↑)).mulVecLin :=
    iSup₂_le fun w hw ↦ Set.range_subset_iff.2 fun x ↦
      range_le (mul_mem hv hw) ⟨x, by simp [map_mul_intCast, mul_assoc]⟩
  -- The real vectors `w z x` generate the real span of `K`, as base change keeps sums and images.
  let Z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := z.map (↑)
  have Z_eq : J * Z * J = Z := isComplexTorusHom_neg_iff.1 antilinear
  have real_le {W : Submodule ℝ (ι ⊕ ι → ℝ)} :
      K.realSpan ≤ W ↔ ∀ w ∈ C, ∀ x, w.map (↑) *ᵥ Z *ᵥ x ∈ W := by
    simp only [K, gc_piBaseChange.l_iSup, iSup_le_iff, piBaseChange_range]
    simp [Z, LinearMap.range_le_iff_comap, eq_top_iff', map_mul_intCast]
  -- By linearity it holds `v z x` for `v` in the real span of `C`.
  have span_mem {v} (hv : v ∈ spanOver ℤ ℝ C) (x) : v *ᵥ Z *ᵥ x ∈ K.realSpan :=
    (span_le (p := K.realSpan.comap ((mulVecBilin ℝ ℝ).flip (Z *ᵥ x)))).2
      (Set.forall_mem_image.2 fun w hw ↦ real_le.1 le_rfl w hw x) hv
  -- It is a subtorus, as `J w z = (J w J) z J` and `J w J` lies in the real span of `C`.
  have complex : K.realSpan ≤ K.realSpan.comap (J).mulVecLin := real_le.2 fun w hw x ↦ by
    let W : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := w.map (↑)
    have turned : (J * W * J) *ᵥ Z *ᵥ J *ᵥ x ∈ K.realSpan := span_mem (h.stable w hw) _
    have regroup : (J * W * J) *ᵥ Z *ᵥ J *ᵥ x = J *ᵥ W *ᵥ (J * Z * J) *ᵥ x := by
      simp only [← mulVec_mulVec]
    rwa [regroup, Z_eq] at turned
  -- The matrix `u ≠ 0` kills it, as `u z = J z J u = -u z`. So it is not everything.
  obtain ⟨u, u_ne, commute⟩ := h.exists_commute
  have eq_neg : u * Z = -(u * Z) :=
    calc u * Z = J * Z * J * u := by rw [Z_eq, (commute z hz).1]
      _ = J * (J * u * Z) := by simp only [Z, (commute z hz).2.eq, mul_assoc]
      _ = -(u * Z) := by simp [← mul_assoc, complexStructure_mul_self]
  have kills : u * Z = 0 := ext fun i j ↦ self_eq_neg.1 (congrFun₂ eq_neg i j)
  have killed : K.realSpan ≤ u.mulVecLin.ker := real_le.2 fun w hw x ↦ by
    simp [(commute w hw).1.left_comm, kills]
  have ne_top : K ≠ ⊤ := fun all ↦ u_ne <| by
    simpa [all, ext_iff_mulVec, eq_top_iff'] using killed
  exact ⟨K, ne_top, keeps, complex, fun x ↦ range_le C.one_mem ⟨x, by simp⟩⟩

/-- **Endomorphisms congruent to antilinear maps factor through a proper subtorus.** Let `τ` have an
averaging ring with trace denominator `N`, and let `φ ∈ End τ` be congruent modulo `n` to an integer
matrix that anticommutes with `J`. Then there is a proper subtorus, with orthogonal projection
`q / N`, such that `N² φ ≡ q φ q` modulo `n`. So modulo `n` the map `N² φ` passes through the
subtorus, which allows induction on the dimension. On a product `E × E'` of elliptic curves that are
not isogenous, with `End E' = ℤ`, `N = 2` and `q = (2, 0)` serve: if `φ = (φ₁, a)` is antilinear
modulo `n`, then `n ∣ 2 a`, and `4 φ - q φ q = (0, 4 a)`. -/
theorem exists_isProjection {φ} (hφ : IsAntilinearMod J n φ) :
    ∃ q ≠ N • 1, τ.IsProjection q N ∧ ∃ y, N ^ 2 • φ = q * φ * q + n • y := by
  -- The average `z` maps into a proper subtorus `K` that `C` keeps. Let `q / N` project onto it.
  obtain ⟨z, hz, antilinear, y, eq : N • φ = z + n • y⟩ := h.exists_nsmul_eq_add hφ
  obtain ⟨K, ne_top, keeps, complex, z_mem⟩ := h.exists_invariant_subtorus_ne_top hz antilinear
  obtain ⟨q, hq, fixes : ∀ b : Matrix _ _ ℤ, q * b = N • b ↔ ∀ x, b.map Int.cast *ᵥ x ∈ K⟩ :=
    h.exists_isProjection_of_invariant_subtorus keeps complex
  refine ⟨q, fun q_eq ↦ ne_top ?_, hq, N • y - q * y, ?_⟩
  · -- If `q = N`, then the identity maps to `K`.
    simpa [eq_top_iff'] using (fixes 1).1 (by rw [q_eq, mul_one])
  -- Like `z`, the matrix `φ† q` maps to `K`; take adjoints.
  have q_z : q * z = N • z := (fixes z).2 z_mem
  have q_adjoint : q * (φ† * q) = N • (φ† * q) :=
    (fixes _).2 fun x ↦ by
    rw [map_mul_intCast, ← mulVec_mulVec]
    exact keeps _ (h.le hφ.1.symplecticAdjoint) _ ((fixes q).1 hq.mul_self x)
  have q_φ : q * φ * q = q * N • φ := by
    simpa only [symplecticAdjoint_mul, map_nsmul, symplecticAdjoint_symplecticAdjoint, hq.adjoint,
      mul_smul_comm] using congr($q_adjoint†)
  calc N ^ 2 • φ = q * z + N • n • y := by rw [sq, mul_smul, eq, smul_add, q_z]
    _ = q * (z + n • y) + n • (N • y - q * y) := by
        rw [mul_add, mul_smul_comm]
        module
    _ = _ := by rw [q_φ, eq]

end IsAveragingRing

end SiegelSpace
