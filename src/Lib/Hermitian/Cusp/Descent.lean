import Lib.Convex.Caratheodory
import Lib.Hermitian.Cusp.Reduction
import Lib.Hermitian.Cusp.Family

/-!
# Descent from the cusps to the thick part

This file generalises the fact that a point high in a cusp of the upper half plane is `x + i t`,
with `x` away from the cusps. Here `D` is a Lie algebra `𝔤` on `ℤⁿ` with a hermitian symmetric
domain in `𝔤_ℝ`. Each point of the domain defines a Euclidean norm on `𝔤_ℝ`, its Hodge norm. The
point is thick if the nonzero integral vectors have norms above a given bound.

The main result (`IsSmallSlice.exists_cuspPosition_of_isThick`) writes every point as
`y = exp (i ∑ t_j ad N_j) · x`, with `x` thick, `t_j ≥ 0` and commuting nilpotent `N_j ∈ 𝔤`. If `y`
normalises a rational subalgebra `U`, then `∑ t_j N_j` can be taken in `U ⊗ ℝ`, and `x` in the slice
of `y`, the domain's intersection with `y + U ⊗ ℝ`. The result is effective: if a term `σ s` of a
fast growing sequence bounds the data of the slice (`IsSmallSlice`), then nonzero integral vectors
have squared norm at least `1 / σ (s + 30)` at `x`. It is used in reduction theory and to bound
automorphic forms.

If `y` is not thick, its successive minima have a large gap, and the vectors below the gap span the
top eigenspace of some `ad H`. Moving `y` by `2 ^ (-ad H / 2)` doubles their norms and at most
halves the others. This is repeated until the point is thick. The `H` of the steps commute, so
`y = a x` with `a` in a split torus (`IsFoot`), and bases that reduce `y` are short at `x`
(`Lib.Hermitian.Cusp.Reduction`).

Reference: Grayson, *Reduction theory using semistability II*, Comment. Math. Helv. 61 (1986),
§§3-4.
-/

open Matrix Complex Module Submodule

noncomputable section

/-- A real number lies in the convex hull of the integers that differ from it by at most one. -/
theorem Real.mem_convexHull_intCast (c : ℝ) : c ∈ convexHull ℝ ((↑) '' {a : ℤ | |a - c| ≤ 1}) := by
  refine segment_subset_convexHull ?floor ?ceil
    (Icc_subset_segment ⟨Int.floor_le _, Int.le_ceil _⟩)
  case floor => exact ⟨_, by grind [Int.floor_le c, Int.lt_floor_add_one c], rfl⟩
  case ceil => exact ⟨_, by grind [Int.le_ceil c, Int.ceil_lt_add_one c], rfl⟩

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {σ : GrowthScale} {s C : ℕ} {x y u : Fin n → ℝ}
  {κ b L Z : ℝ} {U : Submodule ℚ (Fin n → ℚ)} {V : Submodule ℝ (Fin n → ℝ)}

/-! ### Small slices and cusp positions -/

/-- The rational matrices `M j` are *marks* of the slice of `U` through `y`. They commute with `U`,
and their denominators and squared operator norms are at most `X`. One of them is the projection
onto `U`, and their real span holds `ad c` for some `c ∈ y + U ⊗ ℝ`. The vector `c` tells this slice
from the parallel ones, but parallel slices may have the same marks. -/
structure IsMarkedSlice (D : HermitianDatum n) (U : Submodule ℚ (Fin n → ℚ)) (y : Fin n → ℝ)
    (M : Option (Fin n) → Matrix (Fin n) (Fin n) ℚ) (X : ℕ) : Prop
    extends D.IsNormalisedSubalgebra U y where
  /-- The marks commute with `ad U`. -/
  le_commutant : ∀ j, U ≤ D.commutant (M j)
  /-- The denominators are at most `X`. -/
  den_le : ∀ j, (M j).den ≤ X
  /-- The squared operator norms for the Hodge form at `y` are at most `X`. -/
  norm_le : ∀ j v, D.hodgeNormSq y ((M j).map (↑) *ᵥ v) ≤ X * D.hodgeNormSq y v
  /-- The first mark is the orthogonal projection onto `U` for the Killing form. -/
  proj_eq : M none = D.proj U
  /-- Modulo `ad U`, the matrix `ad y` is a real combination of the marks. -/
  exists_ad_mem : ∃ c, y - c ∈ U.realSpan ∧ D.ad ℝ c ∈ spanOver ℚ ℝ (Set.range M)

/-- If `y ∈ U ⊗ ℝ`, the projection onto `U` alone marks the slice. -/
theorem IsNormalisedSubalgebra.isMarkedSlice (hU : D.IsNormalisedSubalgebra U y)
    (mem : y ∈ U.realSpan) : D.IsMarkedSlice U y (fun _ ↦ D.proj U) (D.den U) where
  __ := hU
  le_commutant _ := hU.le_commutant_proj
  den_le _ := le_rfl
  norm_le _ v := (hU.sharesOrthogonalComplement.form_orthogonalProj_le v).trans
    (le_mul_of_one_le_left (hodgeNormSq_nonneg hU.mem v) (mod_cast den_pos _))
  proj_eq := rfl
  exists_ad_mem := ⟨0, by simpa, by simp⟩

theorem IsMarkedSlice.mono {M X X'} (hM : D.IsMarkedSlice U y M X) (le : X ≤ X') :
    D.IsMarkedSlice U y M X' :=
  { hM with
    den_le j := (hM.den_le j).trans le
    norm_le j v := by grw [hM.norm_le, le]; exact hodgeNormSq_nonneg hM.mem v }

/-- Marks at `y` are marks at each point of the slice, since they commute with the automorphisms
`exp (ad b)`, `b ∈ U ⊗ ℝ`, that move `y` there. -/
theorem IsMarkedSlice.of_mem_slice {M X} (hM : D.IsMarkedSlice U y M X) (hx : x ∈ D.slice U y) :
    D.IsMarkedSlice U x M X :=
  { hM.1.of_mem_slice hx, hM with
    norm_le j v := by
      obtain ⟨b, ⟨hb, -⟩, rfl⟩ := hM.mem_slice_iff_exists_innerAut.1 hx
      have aut := D.isAutomorphism_innerAut b
      have commute : Commute (D.innerAut ℝ b) ((M j).map (↑)) := .exp_left <|
        D.mem_piBaseChange_commutant.1 (Submodule.piBaseChange_mono (hM.le_commutant j) hb)
      obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.2 aut.isUnit v
      rw [mulVec_mulVec, ← commute.eq, ← mulVec_mulVec, aut.hodgeNormSq_mulVec,
        aut.hodgeNormSq_mulVec]
      exact hM.norm_le j v
    exists_ad_mem := hM.exists_ad_mem.imp fun _ ↦ .imp_left fun mem ↦ by
      simpa using add_mem hx.2 mem }

/-- Let `y` normalise the rational subalgebra `U`. The slice, the part of the domain in `y + U ⊗ ℝ`,
has marks (`IsMarkedSlice`), rational matrices that commute with `U`: the projection onto `U` and
the `ad w`, for generators `w` of the centraliser of `U`. -/
theorem IsNormalisedSubalgebra.exists_isMarkedSlice (hU : D.IsNormalisedSubalgebra U y) :
    ∃ M X, D.IsMarkedSlice U y M X := by
  obtain ⟨B, range_eq⟩ := exists_range_mulVecLin_eq U.centralizer
  let M (j : Option (Fin n)) := j.elim (D.proj U) fun j ↦ D.ad ℚ (B.col j)
  have central (j) : B.col j ∈ U.centralizer := range_eq.le ⟨_, mulVec_single_one B j⟩
  have commute : ∀ j, U ≤ D.commutant (M j) := Option.forall.2 ⟨hU.le_commutant_proj, fun j a ha ↦
    D.mem_commutant.2 (D.commute_ad_of_lie_eq_zero (U.mem_centralizer_iff.1 (central j) a ha))⟩
  -- Some `c = y - u` with `u ∈ U ⊗ ℝ` centralises `U`, so is a combination of the `w`.
  obtain ⟨u, hu, hc⟩ := hU.exists_sub_mem_centralizer
  obtain ⟨z, eq : B.map (algebraMap ℚ ℝ) *ᵥ z = y - u⟩ :=
    (piBaseChange_range ℝ B).le (by rwa [range_eq])
  have spans : D.ad ℝ (y - u) ∈ spanOver ℚ ℝ (Set.range M) := by
    rw [← eq, LieLattice.ad_mulVec_eq_sum_smul_ad_col]
    exact sum_mem fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨some j, rfl⟩, D.map_ad ..⟩)
  -- Each matrix has a finite norm `C`. Let `X` bound these and the denominators.
  have hQ := posDef_hodgeForm hU.mem
  have bounded (A : Matrix _ _ ℝ) : ∃ C, ∀ v, D.hodgeNormSq y (A *ᵥ v) ≤ C * D.hodgeNormSq y v :=
    ⟨_, fun v ↦ (dotProduct_transpose_mul_mul_mulVec ..).ge.trans
      (hQ.dotProduct_mulVec_le_trace_mul (hQ.posSemidef.conjTranspose_mul_mul_same A) v)⟩
  choose C norm_le using bounded
  obtain ⟨X, le⟩ := Finite.exists_le fun j ↦ max (M j).den ⌈C ((M j).map (↑))⌉₊
  simp only [max_le_iff, Nat.ceil_le, forall_and] at le
  exact ⟨M, X, { hU with
    le_commutant := commute
    den_le := le.1
    norm_le j v := by grw [norm_le, le.2]; exact hodgeNormSq_nonneg hU.mem v
    proj_eq := rfl
    exists_ad_mem := ⟨y - u, by simpa, spans⟩ }⟩

/-- The slice of `y`, the domain's intersection with `y + U ⊗ ℝ`, has small arithmetic data: the
discriminant of `𝔤` and the size of some marks are at most `σ s`. -/
structure IsSmallSlice (D : HermitianDatum n) (U : Submodule ℚ (Fin n → ℚ)) (y : Fin n → ℝ)
    (σ : GrowthScale) (s : ℕ) : Prop where
  /-- The power `3 ^ n` of the rank is at most `σ.dim s`, and the discriminant at most `σ s`. -/
  discrLE : D.DiscrLE σ s
  /-- `U` is a subalgebra normalised by `y`, and the slice has marks of size at most `σ s`. -/
  exists_isMarkedSlice : ∃ M, D.IsMarkedSlice U y M (σ s)

/-- If `y` lies in `U ⊗ ℝ`, the bounds on the rank, the discriminant and the denominator of `U`
suffice for the slice to be small. -/
theorem IsNormalisedSubalgebra.isSmallSlice (hU : D.IsNormalisedSubalgebra U y)
    (disc : D.DiscrLE σ s) (mem : y ∈ U.realSpan) (den_le : D.den U ≤ σ s) :
    D.IsSmallSlice U y σ s :=
  ⟨disc, _, (hU.isMarkedSlice mem).mono den_le⟩

/-- If the rank and the discriminant are small, the whole domain is a small slice through each of
its points. -/
theorem isSmallSlice_top (disc : D.DiscrLE σ s) (hy : y ∈ D.domain) : D.IsSmallSlice ⊤ y σ s :=
  (isNormalisedSubalgebra_top hy).isSmallSlice disc (by simp) (by simp [den_top, σ.one_le])

/-- Every slice is small at all large levels. -/
theorem IsNormalisedSubalgebra.eventually_isSmallSlice (hU : D.IsNormalisedSubalgebra U y)
    (τ : GrowthScale) : ∀ᶠ s in .atTop, D.IsSmallSlice U y τ s := by
  obtain ⟨M, X, hM⟩ := hU.exists_isMarkedSlice
  filter_upwards [D.eventually_discrLE τ, τ.eventually_le X] with s disc X_le
  exact ⟨disc, M, hM.mono (mod_cast X_le)⟩

namespace IsSmallSlice

variable (hU : D.IsSmallSlice U y σ s)
include hU

theorem isNormalisedSubalgebra : D.IsNormalisedSubalgebra U y :=
  hU.exists_isMarkedSlice.elim fun _ hM ↦ hM.1

theorem mono {t : ℕ} (le : s ≤ t) : D.IsSmallSlice U y σ t :=
  ⟨hU.discrLE.mono le, hU.exists_isMarkedSlice.imp fun _ hM ↦ hM.mono (σ.mono le)⟩

/-- A slice that is small through `y` is small through each of its points, at the same level. -/
theorem of_mem_slice (hx : x ∈ D.slice U y) : D.IsSmallSlice U x σ s :=
  ⟨hU.discrLE, hU.exists_isMarkedSlice.imp fun _ hM ↦ hM.of_mem_slice hx⟩

end IsSmallSlice

/-- A cusp with an expression `y = exp (i ∑ t_j ad N_j) · x`, where `x` is a thick point, the `t_j`
are nonnegative, and the generators `N_j` are short at `x`. On the upper half plane it
writes a point high above the real axis as `x + i t`, with `x` in the thick part. -/
structure CuspPosition (D : HermitianDatum n) (y : Fin n → ℝ) (b : ℕ) extends D.Cusp where
  /-- The thick point. -/
  x : Fin n → ℝ
  /-- The depths `t_j`, which measure how far `y` lies towards the cusp. -/
  depth : Fin m → ℝ
  /-- Nonzero integral vectors have squared Hodge norm at least `1 / b` at `x`. -/
  isThick : D.IsThick b x
  /-- The Hodge norm of `∑ r_j N_j` at `x` is at most the largest `|r_j|`. -/
  hodgeNormSq_sum_le : ∀ r : Fin m → ℝ, D.hodgeNormSq x (toCusp.combination r) ≤ ‖r‖ ^ 2
  /-- The depths are nonnegative. -/
  depth_nonneg : ∀ j, 0 ≤ depth j
  /-- `y = exp (i ∑ depth_j ad N_j) · x`. -/
  isTranslate : D.IsTranslate (toCusp.translation fun j => I * depth j) x y

/-- If the direction `∑ t_j N_j` of the translation lies in `U ⊗ ℝ`, the thick point lies in the
slice of `y`. -/
theorem CuspPosition.mem_slice {b} (c : D.CuspPosition y b) (hU : D.IsNormalisedSubalgebra U y)
    (mem : c.combination c.depth ∈ U.realSpan) : c.x ∈ D.slice U y :=
  hU.mem_slice_of_imaginaryTranslation mem
    (by simpa only [c.translation_I_mul] using c.isTranslate)

/-! ### The short subspace and the gap in the lengths -/

variable (D C y Z V) in
/-- `V` is spanned by integral vectors of squared length at most `C ^ 3 ^ dim V / Z` at `y`. In use,
`1 / Z` is a lower bound for the squared lengths of the nonzero integral vectors. -/
private def IsThin : Prop :=
  V.IsSpannedBy (· ∈ D.shortVectors y ((C ^ 3 ^ finrank ℝ V : ℕ) / Z))

variable (D C y Z) in
/-- The short subspace at `y`, the largest thin subspace. It points to the cusp near which `y`
lies. -/
private def shortSubspace : Submodule ℝ (Fin n → ℝ) := sSup {V | D.IsThin C y Z V}

/-- A thin subspace stays thin along the descent, in which the bound `1 / Z` grows as fast as any
squared length. -/
private theorem IsThin.of_hodgeNormsComparable (thin : D.IsThin C y (κ ^ 2 * L) V)
    (near : D.HodgeNormsComparable κ x y) : D.IsThin C x L V :=
  thin.mono fun _ => .imp_right fun short => (near.le _).trans
    (by grw [short, mul_div_assoc', mul_div_mul_left _ _ (pow_pos near.pos 2).ne'])

/-- The short subspace is thin, as the factor grows with the dimension. -/
private theorem isThin_shortSubspace (hC : 1 ≤ C) (pos : 0 < Z) :
    D.IsThin C y Z (D.shortSubspace C y Z) := by
  -- The generators of a thin subspace `W` are among those that are allowed for the largest one.
  refine sSup_le fun W thin => le_trans thin (span_mono fun v ⟨mem, short⟩ => ?_)
  have le : W ≤ D.shortSubspace C y Z := le_sSup thin
  refine ⟨le mem, shortVectors_mono ?_ short⟩
  grw [finrank_mono le]

variable (D y) in
/-- **A gap in the lengths of integral vectors.** Let `C ≥ 1` and `Z > 0`. There is a factor `c`
between `C` and `C ^ 3 ^ n` such that the short subspace at `y` (`shortSubspace`) lies in the span
of the integral vectors of squared Hodge norm at most `c / Z`, and contains the span of those up to
`c³ / Z`. -/
private theorem exists_gap (hC : 1 ≤ C) (pos : 0 < Z) : ∃ c ∈ Set.Icc C (C ^ 3 ^ n),
    D.shortSubspace C y Z ≤ span ℝ (D.shortVectors y (c / Z)) ∧
      span ℝ (D.shortVectors y (c ^ 3 / Z)) ≤ D.shortSubspace C y Z := by
  -- Take for `c` the factor that the definition allows for the short subspace `V` itself.
  set V := D.shortSubspace C y Z
  set c := C ^ 3 ^ finrank ℝ V with hc
  have short : V ≤ span ℝ (D.shortVectors y (c / Z)) :=
    (isThin_shortSubspace hC pos).trans (span_mono fun _ => And.right)
  refine ⟨c, ⟨Nat.le_self_pow (by positivity) _, by grw [hc, V.finrank_le, finrank_fin_fun]⟩,
    short, ?_⟩
  -- The span `S` of the vectors below `c³ / Z` contains `V`. One more dimension cubes the factor,
  -- so a larger `S` would itself satisfy the condition for which `V` is the largest subspace.
  set S := span ℝ (D.shortVectors y (c ^ 3 / Z))
  have le : V ≤ S := short.trans <| span_mono <|
    shortVectors_mono (by grw [← Nat.cast_pow, ← Nat.le_self_pow three_ne_zero])
  obtain eq | lt := le.eq_or_lt
  · exact eq.ge
  have cube_le : c ^ 3 ≤ C ^ 3 ^ finrank ℝ S := by
    grw [hc, ← pow_mul, ← pow_succ, Order.add_one_le_of_lt (finrank_lt_finrank_of_lt lt)]
  exact le_sSup (IsSpannedBy.span (shortVectors_mono (by grw [← cube_le, Nat.cast_pow c])))

/-- Let nonzero integral vectors have squared Hodge norm at least `1 / Z` at `y`, where
`Z ≥ σ (s + 30)`. Let the rank and the discriminant of the Killing form be small (`DiscrLE`). Then
the span of the integral vectors below the gap (`shortSubspace`) is the part of degree two for a
polydisc at `y`. -/
private theorem IsThick.exists_topPart_eq_shortSubspace (thick : D.IsThick Z y)
    (disc : D.DiscrLE σ s) (large : σ (s + 30) ≤ Z) :
    ∃ P : D.Polydisc y, P.topPart = D.shortSubspace (σ (s + 4)) y Z := by
  -- The short subspace `V` is an abelian inner ideal, that is `[V, V] = 0` and `[V, [V, 𝔤]] ⊆ V`.
  -- The bounds multiply under brackets. Brackets of generators are shorter than any nonzero
  -- integral vector, so they vanish. Double brackets with a basis of the lattice lie below the gap.
  have lie {a b v w} (hv : v ∈ span ℝ (D.shortVectors y a)) (hw : w ∈ span ℝ (D.shortVectors y b)) :
      ⁅v, w⁆ ∈ span ℝ (D.shortVectors y (a * b)) :=
    lie_mem_of_mem_span hv hw fun _ hv _ hw => subset_span (lie_mem_shortVectors thick.mem hv hw)
  have pos := thick.pos
  obtain ⟨c, hc, short, gap⟩ := D.exists_gap y (σ.one_le (s + 4)) pos
  have c_le : c ≤ σ (s + 5) := hc.2.trans (by small [disc.pow_le])
  have lt : c * c < Z := by linarith [show (c * c + 1 : ℝ) ≤ σ (s + 30) by small]
  refine exists_topPart_eq thick.mem (fun v hv w hw => ?abelian) fun v hv w hw a => ?inner
  case abelian =>
    have zero : span ℝ (D.shortVectors y (c / Z * (c / Z))) = ⊥ :=
      span_eq_bot.2 fun _ => thick.eq_zero_of_mem_shortVectors (by field_simp; linarith)
    exact zero.le (lie (short hv) (short hw))
  case inner =>
    have ha : a ∈ span ℝ (D.shortVectors y (σ (s + 4) * Z)) :=
      (thick.span_shortVectors_eq_top disc).ge trivial
    have le : c / Z * (c / Z * (σ (s + 4) * Z)) ≤ c ^ 3 / Z := by
      grw [hc.1]
      exact le_of_eq (by field)
    have bracket : ⁅v, ⁅w, a⁆⁆ ∈ span ℝ (D.shortVectors y (c ^ 3 / Z)) :=
      span_mono (shortVectors_mono le) (lie (short hv) (lie (short hw) ha))
    exact gap bracket

/-- Let the rational matrices `M j` have denominators and squared operator norms at most `X`
(`IsMarkedSlice`), where `X³ ≤ C`. Then each real combination `T` of them keeps the span of the
shortest integral vectors (`shortSubspace`). -/
private theorem IsMarkedSlice.mulVec_mem_shortSubspace {M X} (hM : D.IsMarkedSlice U y M X)
    (hC : 1 ≤ C) (cube_le : X ^ 3 ≤ C) (pos : 0 < Z) (T) (hT : T ∈ spanOver ℚ ℝ (Set.range M)) (v)
    (hv : v ∈ D.shortSubspace C y Z) : T *ᵥ v ∈ D.shortSubspace C y Z := by
  -- By bilinearity take `T = M j`, of denominator `d`, and a generator `w`. Then `d T w` is an
  -- integral vector of squared length at most `d² X · c / Z ≤ c³ / Z`.
  obtain ⟨c, hc, short, gap⟩ := D.exists_gap y hC pos
  set V := D.shortSubspace C y Z
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span V _ _ (mulVecBilin ℝ ℝ) ?_ T v hT (short hv)
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩ w hw
  have le : (M j).den ^ 2 * X ≤ c ^ 2 := by
    grw [hM.den_le j, ← pow_succ, cube_le, hc.1, ← Nat.le_self_pow two_ne_zero]
  have below : (M j).den ^ 2 * (X * (c / Z)) ≤ c ^ 3 / Z := by
    grw [← mul_assoc, mul_div_assoc', pow_succ _ 2, ← Nat.cast_pow,
      ← Nat.cast_mul, le, Nat.cast_pow]
  have multiple : ((M j).den : ℝ) • (M j).map (↑) *ᵥ w ∈ V := gap <| subset_span <|
    shortVectors_mono below (den_smul_mulVec_mem_shortVectors (hM.norm_le j) hw)
  exact (V.smul_mem_iff (mod_cast (M j).den_ne_zero)).1 multiple

/-! ### Rounding -/

/-- Let `V` be spanned by integral vectors of squared length at most `b`. Each `u ∈ V` lies in the
convex hull of the integral vectors of `V` at a squared distance of at most `n² b`. -/
private theorem mem_convexHull_of_isSpannedBy (hx : x ∈ D.domain) (nonneg : 0 ≤ b)
    (short : V.IsSpannedBy (· ∈ D.shortVectors x b)) (hu : u ∈ V) : u ∈ convexHull ℝ
      {w ∈ V | (∃ a : Fin n → ℤ, (↑) ∘ a = w) ∧ D.hodgeNormSq x (w - u) ≤ n ^ 2 * b} := by
  -- Write `u = B c`, where `B` has at most `n` short integral columns. The vector `c` lies in the
  -- convex hull of the integral vectors `a` near it. Apply `B`.
  obtain ⟨m, m_le, B, hB, rfl, -⟩ := short.exists_matrix_range_eq
  obtain ⟨c, rfl⟩ := hu
  let box : Set (Fin m → ℝ) := Set.univ.pi fun i => (↑) '' {a : ℤ | |a - c i| ≤ 1}
  have hull : c ∈ convexHull ℝ box := mem_convexHull_pi fun i _ => (c i).mem_convexHull_intCast
  refine convexHull_mono ?_ ((LinearMap.image_convexHull _ box).le ⟨c, hull, rfl⟩)
  rintro _ ⟨_, rounded, rfl⟩
  choose a close eq using Set.mem_univ_pi.1 rounded
  obtain rfl : Int.cast ∘ a = _ := funext eq
  refine ⟨⟨_, rfl⟩, ⟨B *ᵥ a, intCast_comp_mulVec ..⟩, ?_⟩
  calc _ = D.hodgeNormSq x (B.map (↑) *ᵥ ((↑) ∘ a - c)) := by simp [mulVec_sub]
    _ ≤ (m * 1) ^ 2 * b := by
      simpa only [mulVec_eq_sum _ (B.map _), op_smul_eq_smul, Fintype.card_fin] using!
        (posDef_hodgeForm hx).posSemidef.dotProduct_mulVec_sum_smul_le hB close
    _ ≤ _ := by grw [mul_one, m_le, Fintype.card_fin]

/-- **Rounding to integral vectors.** Let `e` be the sum of the vectors of a polydisc at `x` whose
part `V` of degree two is spanned by integral vectors of squared length at most `b > 0`. Then `e` is
a nonnegative combination of integral vectors of `V` that have squared length at most `2 (n + 1)³ b`
and a nonnegative Killing product with each point of the domain. -/
private theorem Polydisc.unit_mem_hull (P : D.Polydisc x) (pos : 0 < b)
    (short : P.topPart.IsSpannedBy (· ∈ D.shortVectors x b)) : P.unit ∈ PointedCone.hull ℝ
      (P.topPart ∩ D.shortVectors x (2 * (n + 1) ^ 3 * b) ∩ D.nonnegCone) := by
  -- The vector `u = r e / 2` lies in the convex hull of the integral vectors `w` in the ball of
  -- radius `r` about it. These are short and nonnegative.
  obtain ⟨r, r_pos, r_sq⟩ : ∃ r > 0, r ^ 2 = (n + 1) ^ 2 * b :=
    ⟨_, by positivity, Real.sq_sqrt (by positivity)⟩
  let u := (r / 2) • P.unit
  have hu : u ∈ P.topPart := smul_mem _ _ P.unit_mem_topPart
  refine (PointedCone.smul_mem_iff _ (half_pos r_pos)).1 <| convexHull_min ?_
    (PointedCone.convex _) (mem_convexHull_of_isSpannedBy P.mem pos.le short hu)
  intro w ⟨w_mem, integral, near⟩
  replace near : D.hodgeNormSq x (w - u) ≤ r ^ 2 := by grw [near, r_sq, ← lt_add_one (n : ℝ)]
  have w_le := calc D.hodgeNormSq x w
    _ ≤ 2 * (D.hodgeNormSq x (w - u) + D.hodgeNormSq x u) := by
      simpa only [sub_add_cancel] using!
        (posDef_hodgeForm P.mem).posSemidef.add_dotProduct_mulVec_add_le (w - u) u
    _ ≤ 2 * (r ^ 2 + (r / 2) ^ 2 * (4 * n)) := by
      grw [near, hodgeNormSq_smul_eq, P.hodgeNormSq_unit_le]
    _ = 2 * (n + 1) ^ 3 * b := by linear_combination 2 * (n + 1) * r_sq
  have cone : w ∈ D.nonnegCone := by
    simpa [u] using P.add_smul_mem_nonnegCone (sub_mem w_mem hu) r_pos.le near
  exact PointedCone.subset_hull ⟨⟨w_mem, integral, w_le⟩, cone⟩

/-! ### The halving step -/

/-- **Doubling the shortest vectors.** Let nonzero integral vectors have squared Hodge norm at least
`1 / (4 L)` at `y`, and let those up to `4 / L` have degree two for the grading `H` of a polydisc at
`y`. Then at the point `2 ^ (-ad H / 2) y` all have squared norm at least `1 / L`. -/
private theorem IsThick.at_half (thick : D.IsThick (2 ^ 2 * L) y) (one_le : 1 ≤ L)
    (P : D.Polydisc y) (shortest : D.shortVectors y (2 ^ 2 / L) ⊆ P.topPart) :
    D.IsThick L (P.halving *ᵥ y) := by
  -- The vectors below `4 / L` become twice as long. The others are long, and are at most halved.
  have near := P.isTranslate_half.2
  refine ⟨near.mem_right, one_le, fun a ne => ?_⟩
  obtain short | long := le_total (D.hodgeNormSq y ((↑) ∘ a)) (2 ^ 2 / L)
  · rw [P.hodgeNormSq_halving_mulVec (shortest ⟨⟨a, rfl⟩, short⟩), mul_left_comm, ← mul_assoc]
    exact thick.le a ne
  · rw [div_le_iff₀ (one_pos.trans_le one_le)] at long
    nlinarith [near.le ((↑) ∘ a)]

/-- Let `e = ∑ e j` be the sum of the vectors of a polydisc at `y`, and let `V` be its part of
degree two. Let `y` normalise the rational subalgebra `U`, and let the real span of the matrices
`M j` hold the projection onto `U` and `ad p` for some `p ∈ y + U ⊗ ℝ` (`IsMarkedSlice`; the bound
`X` plays no part). If all matrices of this span keep `V`, then `e ∈ U ⊗ ℝ`. -/
private theorem IsMarkedSlice.unit_mem_realSpan {M X} (hM : D.IsMarkedSlice U y M X)
    (P : D.Polydisc y)
    (keeps : ∀ T ∈ spanOver ℚ ℝ (Set.range M), ∀ v ∈ P.topPart, T *ᵥ v ∈ P.topPart) :
    P.unit ∈ U.realSpan := by
  -- The projection `π` onto `U` keeps `V`, so `v = e - π e` lies in `V`. It is orthogonal to `U`
  -- for the Killing form `B` and the Hodge form `Q`.
  set e := P.unit
  have he : e ∈ P.topPart := P.unit_mem_topPart
  have regular := hM.nondegenerateOn_killing_realSpan
  let π := D.proj U.realSpan
  have π_mem : π ∈ spanOver ℚ ℝ (Set.range M) :=
    Submodule.subset_span ⟨_, ⟨none, hM.proj_eq⟩, D.map_proj U ℝ⟩
  let v := e - π *ᵥ e
  have hv : v ∈ P.topPart := sub_mem he (keeps π π_mem e he)
  have perp_B : v ∈ (D.killing ℝ).perp U.realSpan := regular.sub_orthogonalProj_mem e
  have perp_Q : v ∈ (D.hodgeForm y).perp U.realSpan :=
    hM.sharesOrthogonalComplement.perp_le (by rwa [← Rat.coe_castHom, D.map_killing])
  -- Its length is zero: `[e, [e, y]] = -e`, while `e` commutes with `[e, p] ∈ V`.
  obtain ⟨p, congruent, ad_mem⟩ := hM.exists_ad_mem
  have kills : ⁅e, ⁅e, p⁆⁆ = 0 :=
    P.isBoundedGrading.lie_eq_zero he (Submodule.lie_mem_comm.1 (keeps _ ad_mem e he))
  have length := calc v ⬝ᵥ D.hodgeForm y *ᵥ v
    _ = e ⬝ᵥ D.hodgeForm y *ᵥ v := by
      rw [sub_dotProduct, mem_perp.1 perp_Q _ (orthogonalProj_mem e), sub_zero]
    _ = ⁅e, ⁅e, y - p⁆⁆ ⬝ᵥ D.killing ℝ *ᵥ D.cartanInvolution y *ᵥ v := by
      simp [kills, e, P.combination_lie_lie, LieLattice.hodgeForm, neg_mulVec]
    _ = (y - p) ⬝ᵥ D.killing ℝ *ᵥ (2 : ℝ) • v := by
      simp only [D.lie_dotProduct_killing, neg_neg, e, P.unit_lie_lie_cartanInvolution hv]
    _ = 0 := mem_perp.1 (smul_mem _ _ perp_B) _ congruent
  exact regular.orthogonalProj_eq_self_iff.1
    (sub_eq_zero.1 (eq_zero_of_hodgeNormSq_eq_zero hM.mem length)).symm

/-! ### The descent, step by step -/

variable {j : ℕ} {Q : Fin j → D.Polydisc x}

variable (Q) in
/-- The vector `∑ 2 ^ k e_k`, where `e_k` is the unit (the sum of the vectors) of the polydisc `Q k`
at `x`. The imaginary translation by it takes a foot `x` back to `y` (`IsFoot`). -/
private def direction : Fin n → ℝ := ∑ k, (2 : ℝ) ^ k.1 • (Q k).unit

variable (C y L U Q) in
/-- `x` is a foot of `y` after `j` steps of the descent: `y = a x` for the element
`a = ∏ 2 ^ (ad H_k / 2)` of a split torus, as in Borel's Siegel sets. Each step is given by a
polydisc `Q k` at `x`, with the vector `e_k` and the grading `H_k = [2 e_k, x]`; they are numbered
from `x`. On the upper half plane, if no `e_k` is zero, they are all equal, and `x = i` and
`y = 2 ^ j i` in the coordinate of the polydisc. -/
private structure IsFoot : Prop where
  /-- Nonzero integral vectors have squared length at least `1 / L` at `x`. -/
  isThick : D.IsThick L x
  /-- Each step changes the Hodge norms by at most the factor two. -/
  hodgeNormsComparable : D.HodgeNormsComparable (2 ^ j) x y
  /-- The gradings commute. -/
  commute : ∀ k l, ⁅(Q k).grading, (Q l).grading⁆ = 0
  /-- Their parts of degree two are spanned by short integral vectors. -/
  isThin : ∀ k, D.IsThin C x L (Q k).topPart
  /-- `y = ∏ 2 ^ (ad H_k / 2) x`. -/
  eq : D.innerAut ℝ ((Real.log 2 / 2) • ∑ k, (Q k).grading) *ᵥ x = y
  /-- `y = exp (i ad A) x` for `A = ∑ 2 ^ k e_k`. -/
  isTranslate : D.IsTranslate (D.imaginaryTranslation (direction Q)) x y
  /-- The direction `A` lies in `U ⊗ ℝ`. -/
  mem : direction Q ∈ U.realSpan

/-- **One step of the descent.** Let `y = ∏ 2 ^ (ad H_k / 2) x` for the gradings `H_k` of `j`
polydiscs `Q k` at `x`, where nonzero integral vectors have squared length at least `1 / (4 L)`
(`IsFoot`) and `L ≥ 1`. Let the span of the shortest ones (`shortSubspace`, with `C ≥ 16`) be the
part of degree two for the grading `H` of a polydisc `P` whose unit lies in `U ⊗ ℝ`. Then the same
holds at `2 ^ (-ad H / 2) x`, for `j + 1` polydiscs `R k` and the bound `1 / L`. -/
private theorem IsFoot.exists_isFoot_succ (foot : IsFoot C y (2 ^ 2 * L) U Q) (hC : 16 ≤ C)
    (one_le : 1 ≤ L) {P : D.Polydisc x} (top : P.topPart = D.shortSubspace C x (2 ^ 2 * L))
    (mem : P.unit ∈ U.realSpan) :
    ∃ R : Fin (j + 1) → D.Polydisc (P.halving *ᵥ x), IsFoot C y L U R := by
  -- Add `P` to the list. All vectors lie in the short subspace, so have the degree two for `P`.
  -- Hence the step halves them and keeps the gradings.
  let Q' : Fin (j + 1) → D.Polydisc x := Fin.cons P Q
  have thin (k) : D.IsThin C x (2 ^ 2 * L) (Q' k).topPart :=
    k.cases (top.symm.subst (isThin_shortSubspace (by omega) foot.isThick.pos)) foot.isThin
  have short (k) : (Q' k).unit ∈ P.topPart :=
    top.ge (mem_sSup_of_mem (thin k) (Q' k).unit_mem_topPart)
  have commute (k) : ⁅P.grading, (Q' k).grading⁆ = 0 := P.grading_lie_grading (short k)
  choose R vector grading using fun k => P.exists_polydisc_halving (short k)
  have sum_eq : direction R = direction Q + (2⁻¹ : ℝ) • P.unit := by
    simp [direction, vector, Q', Fin.sum_univ_succ, pow_succ, smul_smul, add_comm]
  obtain ⟨back, near⟩ := P.isTranslate_half
  -- The integral vectors below `4 / L = 16 / (4 L)` span a thin subspace.
  have shortest : D.shortVectors x (2 ^ 2 / L) ⊆ P.topPart := by
    refine top ▸ span_le.1 (le_sSup (IsSpannedBy.span (shortVectors_mono ?_)))
    grw [← Nat.le_self_pow (by positivity), ← hC]
    exact le_of_eq (by ring)
  refine ⟨R, {
    isThick := foot.isThick.at_half one_le P shortest
    hodgeNormsComparable := pow_succ' (2 : ℝ) j ▸ near.symm.trans foot.hodgeNormsComparable
    commute k l := by
      rw [grading, grading]
      exact k.cases (commute l) fun k => l.cases (lie_eq_zero_comm.1 (commute _)) (foot.commute k)
    isThin k := by
      simpa only [Polydisc.topPart, grading] using (thin k).of_hodgeNormsComparable near.symm
    eq := ?torus
    isTranslate := ?translation
    mem := sum_eq ▸ add_mem foot.mem (smul_mem _ _ mem) }⟩
  case torus =>
    -- The new factor `2 ^ (ad H / 2)` undoes the step.
    let c := Real.log 2 / 2
    have undo : ⁅c • ∑ k, (Q' k).grading, -c • P.grading⁆ = 0 := by
      simp [sum_lie, lie_eq_zero_comm.1 (commute _)]
    calc _ = D.innerAut ℝ (c • ∑ k, (Q' k).grading + -c • P.grading) *ᵥ x := by
          simp only [grading, mulVec_mulVec, D.innerAut_add_of_commute undo, c]
      _ = y := by simpa [Q', Fin.sum_univ_succ] using foot.eq
  case translation =>
    -- The new translation is the old one plus `e / 2`. Vectors of degree two commute.
    have abelian : ⁅direction Q, (2⁻¹ : ℝ) • P.unit⁆ = 0 := P.isBoundedGrading.lie_eq_zero
      (sum_smul_mem _ _ fun k _ => short k.succ) (smul_mem _ _ (short 0))
    rw [sum_eq, imaginaryTranslation_add abelian]
    exact back.trans foot.isTranslate

/-- **The descent.** Let `y` normalise the rational subalgebra `U`, and let the term `σ s` of a fast
growing sequence bound their data (`IsSmallSlice`). Let nonzero integral vectors have squared length
at least `1 / (4 ^ j L)` at `y`, where `L ≥ σ (s + 30)`. Then `y = ∏ 2 ^ (ad H_k / 2) x` for `j`
commuting gradings `H_k` and a point `x` where this length is at least `1 / L` (`IsFoot`). -/
private theorem IsSmallSlice.exists_isFoot (bound : D.IsSmallSlice U y σ s) (j : ℕ)
    (large : σ (s + 30) ≤ L) (thick : D.IsThick ((2 ^ 2) ^ j * L) y) :
    ∃ (x : Fin n → ℝ) (Q : Fin j → D.Polydisc x), IsFoot (σ (s + 4)) y L U Q := by
  induction j generalizing L with
  | zero =>
    exact ⟨y, nofun, {
      isThick := by simpa using thick
      hodgeNormsComparable := .refl thick.mem
      commute := nofun, isThin := nofun, mem := sum_mem nofun
      eq := by simp [D.innerAut_zero]
      isTranslate := by simpa [LieLattice.innerAut, direction] using isTranslate_one thick.mem }⟩
  | succ j ih =>
    -- Take a foot `x` after `j` steps. It lies in the slice.
    have one_le : 1 ≤ L := (σ.one_le_cast _).trans large
    have larger : σ (s + 30) ≤ 2 ^ 2 * L := by linarith
    obtain ⟨x, Q, foot⟩ := ih larger (by rwa [← mul_assoc, ← pow_succ])
    have hx : x ∈ D.slice U y :=
      bound.isNormalisedSubalgebra.mem_slice_of_imaginaryTranslation foot.mem foot.isTranslate
    obtain ⟨disc, M, hM⟩ := bound.of_mem_slice hx
    -- Its short subspace is the part of degree two for a polydisc, whose unit lies in `U`.
    obtain ⟨P, top⟩ := foot.isThick.exists_topPart_eq_shortSubspace disc larger
    have mem : P.unit ∈ U.realSpan :=
      hM.unit_mem_realSpan P
        (top ▸ hM.mulVec_mem_shortSubspace (σ.one_le _) (by small) foot.isThick.pos)
    exact ⟨_, foot.exists_isFoot_succ (by small) one_le top mem⟩

namespace IsFoot

variable (foot : IsFoot (σ (s + 4)) y (σ (s + 30)) U Q) (disc : D.DiscrLE σ s)
include foot disc

/-- At a foot the parts of degree two are spanned by integral vectors of squared length at most
`σ (s + 5) / σ (s + 30)`, since the scale allows the exponent `3 ^ n`. -/
private theorem isSpannedBy (k) :
    (Q k).topPart.IsSpannedBy (· ∈ D.shortVectors x (σ (s + 5) / σ (s + 30))) :=
  have le : 3 ^ finrank ℝ (Q k).topPart ≤ σ.dim s :=
    (Nat.pow_le_pow_right three_pos (by simpa using (Q k).topPart.finrank_le)).trans disc.pow_le
  (foot.isThin k).mono (shortVectors_mono (by gcongr; small))

/-- Let `x` be a foot of `y` (`IsFoot`) with `C = σ (s + 4)` and `L = σ (s + 30)`, and let rank and
discriminant be small (`DiscrLE`). If `y` lies in the Siegel set of a basis `P` with the constant
`σ (s + 60)`, then in this basis the Hodge form at `x` is the standard form up to the factor
`σ (s + 71)`. -/
private theorem isShortBasis {P} (hy : y ∈ D.siegelSet P (σ (s + 60))) :
    D.IsShortBasis P x (σ (s + 71)) := by
  -- The thin parts of degree two have integral generators of norm at most one.
  have le_one : (σ (s + 5) / σ (s + 30) : ℝ) ≤ 1 := div_le_one_of_le₀ (by small) (by positivity)
  have short (k) : (Q k).topPart.IsSpannedBy (· ∈ D.shortVectors x 1) :=
    (foot.isSpannedBy disc k).mono (shortVectors_mono le_one)
  -- As `y = exp (t ∑ ad H_k) x` with `t ≥ 0` and commuting `H_k`, a basis that reduces `y` is short
  -- at `x`. From the level `s + 30` of `x`, the offsets `30` and `41` give `s + 60` and `s + 71`.
  exact foot.isThick.isShortBasis_of_mem_siegelSet (disc.mono le_self_add) (short := short)
    (commute := foot.commute) (ht := by positivity) (eq := foot.eq) hy

/-- Let `x` be a foot of `y` (`IsFoot`) with `C = σ (s + 4)` and `L = σ (s + 30)`, and let rank and
discriminant be small (`DiscrLE`). Then `y = exp (i ∑ t_j ad N_j) · x` with `t_j ≥ 0` and commuting
integral vectors `N_j` such that `∑ r_j N_j` has Hodge norm at most `max |r_j|` at `x`
(`CuspPosition`), and `∑ t_j N_j ∈ U ⊗ ℝ`. -/
private theorem exists_cuspPosition :
    ∃ c : D.CuspPosition y (σ (s + 30)), c.x = x ∧ c.combination c.depth ∈ U.realSpan := by
  -- The short subspace of `x` is the part of degree two for a polydisc `P`. It holds those of all
  -- steps.
  have dim_le := disc.dim_le
  have pos := foot.isThick.pos
  obtain ⟨P, top⟩ := foot.isThick.exists_topPart_eq_shortSubspace disc le_rfl
  have le (k) : (Q k).topPart ≤ P.topPart := top ▸ le_sSup (foot.isThin k)
  -- Round each `e k`. By Carathéodory's theorem the direction is a combination of independent short
  -- vectors `a i`. They form a cusp.
  let b : ℝ := σ (s + 5) / σ (s + 30)
  let S : Set _ := P.topPart ∩ D.shortVectors x (2 * (n + 1) ^ 3 * b) ∩ D.nonnegCone
  have rounded (k) : (Q k).unit ∈ PointedCone.hull ℝ S :=
    span_mono (Set.inter_subset_inter_left _ (Set.inter_subset_inter_left _ (le k))) <|
      (Q k).unit_mem_hull (div_pos (σ.cast_pos _) pos) (foot.isSpannedBy disc k)
  have cone : direction Q ∈ PointedCone.hull ℝ S :=
    sum_mem fun k _ => PointedCone.smul_mem _ (by positivity) (rounded k)
  obtain ⟨m, v, t, hv, independent : LinearIndependent ℝ v, ht : ∀ i, 0 ≤ t i,
      sum_eq : ∑ i, t i • v i = direction Q⟩ :=
    PointedCone.exists_linearIndependent_of_mem_hull cone
  simp only [S, shortVectors, Set.mem_inter_iff, Set.mem_ofPred, forall_and] at hv
  obtain ⟨⟨degree, integral, a_le⟩, nonneg⟩ := hv
  choose a eq using integral
  obtain rfl : (fun i => (↑) ∘ a i) = v := funext eq
  let c : D.Cusp :=
    { m
      N := a
      mem_nonnegCone := nonneg
      exists_grading := ⟨_, P.isBoundedGrading, degree⟩
      linearIndependent := independent }
  replace sum_eq : direction Q = c.combination t := sum_eq.symm
  -- There are at most `n` of them, and `σ (s + 30)` is large, so their combinations are short.
  have sum_le (r : Fin c.m → ℝ) : D.hodgeNormSq x (c.combination r) ≤ ‖r‖ ^ 2 := calc
    _ ≤ (Fintype.card (Fin c.m) * ‖r‖) ^ 2 * (2 * (n + 1) ^ 3 * b) :=
      (posDef_hodgeForm foot.isThick.mem).posSemidef.dotProduct_mulVec_sum_smul_le a_le
        (norm_le_pi_norm r)
    _ = c.m ^ 2 * (2 * (n + 1) ^ 3 * σ (s + 5)) / σ (s + 30) * ‖r‖ ^ 2 := by simp [b, field]
    _ ≤ _ := by grw [c.card_le, (div_le_one pos).2 (by small), one_mul]
  have translate : D.IsTranslate (c.translation fun i => I * t i) x y := by
    simpa only [c.translation_I_mul, sum_eq] using foot.isTranslate
  exact ⟨{ c with
    x
    depth := t
    isThick := foot.isThick
    hodgeNormSq_sum_le := sum_le
    depth_nonneg := ht
    isTranslate := translate }, rfl, by simpa only [sum_eq] using foot.mem⟩

end IsFoot

/-- **Descent to the thick part.** Let `y` normalise the rational subalgebra `U`, let the term `σ s`
of a fast growing sequence bound their data (`IsSmallSlice`), and let nonzero integral vectors have
squared length at least `1 / κ` at `y`. Then `y = exp (i ∑ t_j ad N_j) · x` for commuting integral
nilpotent `N_j` and `t_j ≥ 0` (`CuspPosition`), with squared lengths at least `1 / σ (s + 30)` at
`x`. The direction `∑ t_j N_j` lies in `U ⊗ ℝ`, and the Hodge norms at `x` and `y` agree up to
`2 κ`. In a basis in which `y` is weakly reduced with constant `σ (s + 60)` (`siegelSet`), the Hodge
form at `x` is the standard form up to the factor `σ (s + 71)` (`IsShortBasis`). The offsets are
generous. -/
theorem IsSmallSlice.exists_cuspPosition_of_isThick (bound : D.IsSmallSlice U y σ s)
    (thick : D.IsThick κ y) : ∃ c : D.CuspPosition y (σ (s + 30)),
      c.combination c.depth ∈ U.realSpan ∧ D.HodgeNormsComparable (2 * κ) c.x y ∧
      ∀ P, y ∈ D.siegelSet P (σ (s + 60)) → D.IsShortBasis P c.x (σ (s + 71)) := by
  -- If `2 ^ i ≤ κ < 2 ^ (i + 1)`, take `i + 1` steps, each of which costs a factor two.
  obtain ⟨i, le, lt⟩ : ∃ i : ℕ, 2 ^ i ≤ κ ∧ κ < 2 ^ (i + 1) :=
    exists_nat_pow_near thick.one_le one_lt_two
  have start : κ ≤ (2 ^ 2) ^ (i + 1) * σ (s + 30) := by
    grw [lt, ← σ.one_le_cast, mul_one, ← le_self_pow₀ one_le_two two_ne_zero]
  obtain ⟨x, Q, foot⟩ := bound.exists_isFoot (i + 1) le_rfl (thick.mono start)
  have cost : (2 : ℝ) ^ (i + 1) ≤ 2 * κ := by grw [pow_succ', le]
  obtain ⟨c, rfl, mem⟩ := foot.exists_cuspPosition bound.discrLE
  exact ⟨c, mem, foot.hodgeNormsComparable.mono cost, fun _ => foot.isShortBasis bound.discrLE⟩

/-- At each point the Hodge norms of the nonzero integral vectors are bounded below. -/
theorem exists_isThick (hy : y ∈ D.domain) : ∃ κ, D.IsThick κ y := by
  -- The Hodge form is positive definite, so it is at least some `μ > 0` on these vectors.
  obtain ⟨μ, pos, le : ∀ a ≠ 0, μ ≤ D.hodgeNormSq y (Int.cast ∘ a)⟩ :=
    (posDef_hodgeForm hy).exists_pos_le_dotProduct_intCast
  refine ⟨max 1 μ⁻¹, hy, le_max_left .., fun a ne => ?_⟩
  grw [← le a ne, ← le_max_right, inv_mul_cancel₀ pos.ne']

/-- **Thick–thin decomposition.** Let rank and discriminant be small (`DiscrLE`). Every point
`y` of the domain is `exp (i ∑ t_j ad N_j) · x` as in `CuspPosition`, where nonzero integral vectors
have squared length at least `1 / σ (s + 30)` at `x`. Every basis in which `y` is reduced with
constant `σ (s + 60)` is short at `x` with bound `σ (s + 71)`. -/
theorem exists_cuspPosition (disc : D.DiscrLE σ s) (hy : y ∈ D.domain) :
    ∃ c : D.CuspPosition y (σ (s + 30)),
      ∀ P, y ∈ D.siegelSet P (σ (s + 60)) → D.IsShortBasis P c.x (σ (s + 71)) :=
  have ⟨_, thick⟩ := exists_isThick hy
  have ⟨c, _, _, short⟩ := (isSmallSlice_top disc hy).exists_cuspPosition_of_isThick thick
  ⟨c, short⟩

end HermitianDatum

