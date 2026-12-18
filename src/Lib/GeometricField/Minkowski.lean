import Lib.GeometricField.Degree
import Lib.GeometricField.LinearForms

/-!
# Successive minima and the absolute Minkowski theorem

This file proves Minkowski's second theorem over `Ω k = k(t)^alg`, for `k` algebraically closed of
characteristic `p`, where it is an equality. Let `E` be a finite-dimensional adelic space
(`IsAdelic`): a vector space over `Ω k` with a norm `ν v` at each place, the analogue of a vector
bundle. A vector has *length* at most `q` if its norm is at most `max 1 |t| ^ q` at every place, and
the `j`-th *successive minimum* is the infimum of the `q` for which such vectors span more than `j`
dimensions.

The minima add up to minus the degree (`IsAdelic.sum_successiveMinimum`). Hadamard's inequality for
a basis whose lengths are nearly the minima is the lower bound. For the upper bound take a basis
whose `j`-th coordinate vanishes on the vectors shorter than the `j`-th minimum, make it orthogonal
at each place by a triangular matrix, and apply Minkowski's linear forms theorem. Used in
`Lib.CurveFamily`.

Reference: Roy, Thunder, An absolute Siegel's lemma, J. reine angew. Math. 476, 1996, Thm 2.2;
Amoroso, Masser, Zannier, On functional successive minima, 2024, (1.2).
-/

open Filter Module Real Submodule NormedLattice
open Set hiding finrank_mono

/-- **The greedy algorithm.** If the set `G j` spans more than `j` dimensions for `j < r`, then some
vectors `y j ∈ G j` are linearly independent. -/
theorem exists_linearIndependent_of_lt_finrank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {r : ℕ} {G : Fin r → Set V} (lt : ∀ j : Fin r, j < (G j).finrank K) :
    ∃ y : Fin r → V, LinearIndependent K y ∧ ∀ j, y j ∈ G j := by
  induction r with
  | zero => exact ⟨0, linearIndependent_empty_type, nofun⟩
  | succ r ih =>
    obtain ⟨y, independent, mem⟩ := ih fun j ↦ lt j.castSucc
    have larger : (range y).finrank K < (G (.last r)).finrank K :=
      (finrank_range_le_card y).trans_lt (by simpa using lt (.last r))
    have := Module.Finite.span_of_finite K (finite_range y)
    obtain ⟨z, hz, new⟩ := not_subset.1 fun sub ↦ larger.not_ge (finrank_mono (span_le.2 sub))
    exact ⟨Fin.snoc y z, independent.finSnoc new, Fin.lastCases (by simpa) (by simpa)⟩

namespace GeometricField

variable {k : Type} [Field k] {W : Type*} [AddCommGroup W] [Module (Ω k) W]
  (ν : Place k → W → ℝ) (E : Submodule (Ω k) W) {q q' : ℝ} {j : ℕ}

/-- The vectors of `E` of length at most `q`: their norm is at most `max 1 |t| ^ q` at every place.
For a vector bundle these are the sections with poles bounded by `q` times those of `t`. -/
def shortVectors (q : ℝ) : Set W := {x ∈ E | ∀ v, ν v x ≤ exp (q * (places k).infinity v)}

/-- The `j`-th successive minimum, counted from zero: the infimum of the `q` such that the vectors
of length at most `q` span more than `j` dimensions. For a sum of line bundles these are the
negatives of their degrees, in increasing order. -/
noncomputable def successiveMinimum (j : ℕ) : ℝ := sInf {q | j < (shortVectors ν E q).finrank (Ω k)}

variable {ν E}

theorem span_shortVectors_le : span (Ω k) (shortVectors ν E q) ≤ E := span_le.2 fun _ ↦ And.left

@[gcongr] theorem shortVectors_mono (le : q ≤ q') : shortVectors ν E q ⊆ shortVectors ν E q' := by
  rintro x ⟨mem, short⟩
  refine ⟨mem, fun v ↦ (short v).trans ?_⟩
  gcongr
  exact (places k).infinity_nonneg v

variable [Module.Finite (Ω k) E]

instance : Module.Finite (Ω k) (span (Ω k) (shortVectors ν E q)) :=
  finiteDimensional_of_le span_shortVectors_le

local notation "r" => finrank (Ω k) E
local notation "N" q:arg => Set.finrank (Ω k) (shortVectors ν E q)
local notation "μ" => successiveMinimum ν E

/-- If the vectors of length `q j` span more than `j` dimensions, then some basis has members of the
lengths `q j`. -/
theorem exists_basis_mem_shortVectors {q : Fin r → ℝ} (lt : ∀ j : Fin r, j < N (q j)) :
    ∃ e : Basis (Fin r) (Ω k) E, ∀ j, (e j : W) ∈ shortVectors ν E (q j) := by
  obtain ⟨y, independent, short⟩ := exists_linearIndependent_of_lt_finrank lt
  lift y to Fin r → E using fun j ↦ (short j).1
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' y (.of_comp E.subtype independent) (by simp),
    by simpa⟩

namespace IsAdelic

variable [IsAlgClosed k] (hν : IsAdelic ν E)
include hν

/-- For large `q` the vectors of length at most `q` span the whole space. -/
theorem eventually_le_span : ∀ᶠ q in atTop, E ≤ span (Ω k) (shortVectors ν E q) := by
  -- The logarithmic norm of a vector `y` has a degree `a`, so a multiple of `y` has length `q > a`.
  have member (y) (hy : y ∈ E) : ∀ᶠ q in atTop, y ∈ span (Ω k) (shortVectors ν E q) := by
    obtain rfl | y_ne := eq_or_ne y 0
    · simp
    obtain ⟨a, degree⟩ : ∃ a, (places k).HasDegree (fun v ↦ log (ν v y)) a :=
      exists_hasDegree_log_of_near fun v ↦
        have ⟨φ, _, form⟩ := hν.exists_form v y hy y_ne
        ⟨φ y, form.mono fun _ ↦ And.left⟩
    filter_upwards [eventually_gt_atTop a] with q lt
    obtain ⟨c, ne, le : ∀ v, _ → log (ν v y) ≤ log (v.abs c) + q * (places k).infinity v⟩ :=
      degree.upper q lt
    have short (v : Place k) : ν v (c⁻¹ • y) ≤ exp (q * (places k).infinity v) := calc
      _ = v.abs c⁻¹ * ν v y := hν.smul v c⁻¹
      _ ≤ v.abs c⁻¹ * exp (log (v.abs c) + q * (places k).infinity v) := by
        grw [le_exp_log (ν v y), le v trivial]
      _ = _ := by simp [exp_add, exp_log (v.abs.pos ne), ne]
    exact (smul_mem_iff _ (inv_ne_zero ne)).1 (subset_span ⟨E.smul_mem _ hy, short⟩)
  -- Apply this to finitely many generators.
  obtain ⟨S, spans⟩ : E.FG := Module.Finite.iff_fg.1 ‹_›
  filter_upwards [S.eventually_all.2 fun y hy ↦ member y (spans.le (subset_span hy))] with q mem
    using spans.ge.trans (span_le.2 mem)

/-- **The coordinates of short vectors are low.** Let `e` be a basis of an adelic space of degree
`d`, with members of the lengths `q i`. There is a function `χ ≥ 0` of the place, of degree at most
`d + ∑ q i`, such that `exp χ` bounds the `l`-th coordinate of each vector of length `q l`. -/
theorem exists_degreeLE_abs_coordinate_le {n : ℕ} (e : Basis (Fin n) (Ω k) E) {q : Fin n → ℝ}
    (short : ∀ i, (e i : W) ∈ shortVectors ν E (q i)) :
    ∃ χ, (places k).DegreeLE χ (degree ν E + ∑ i, q i) ∧ (∀ v, 0 ≤ χ v) ∧
      ∀ l (y : E), ↑y ∈ shortVectors ν E (q l) → ∀ v, v.abs (e.repr y l) ≤ exp (χ v) := by
  -- By Hadamard's inequality the determinant of vectors `x i` of the lengths `q i` is at most
  -- `max 1 |t| ^ ∑ q i` over the volume of `e`.
  let χ (v) := -log (basisWedgeNorm ν e v) + (∑ i, q i) * (places k).infinity v
  have det_le (v) (x : Fin n → E) (hx : ∀ i, ↑(x i) ∈ shortVectors ν E (q i)) :
      v.abs (e.det x) ≤ exp (χ v) := by
    have pos := hν.wedgeNorm_pos e v
    rw [exp_add, exp_neg, exp_log pos, le_inv_mul_iff₀' pos]
    calc _ ≤ ∏ i, ν v (x i) := hν.abs_det_mul_wedgeNorm_le e x v
      _ ≤ ∏ i, exp (q i * (places k).infinity v) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hν.nonneg v _) fun i _ ↦ (hx i).2 v
      _ = exp ((∑ i, q i) * (places k).infinity v) := by rw [Finset.sum_mul, exp_sum]
  refine ⟨χ, ?_, fun v ↦ ?_, fun l y mem v ↦ ?_⟩
  · simpa using! (hν.hasDegree_log_wedgeNorm e).lower.add ((places k).degreeLE_log_add 1 _)
  · simpa [e.det_self] using det_le v e short
  -- Put `y` in the place of `e l`. By Cramer's rule the determinant is the `l`-th coordinate.
  have cramer : e.det (Function.update e l y) = e.repr y l := by
    simp [e.det_apply, e.toMatrix_update, ← Matrix.cramer_apply]
  refine cramer ▸ det_le v _ fun i ↦ ?_
  obtain rfl | ne := eq_or_ne i l <;> simp [*]

/-- If the vectors of length `q j` span more than `j` dimensions, then the sum of the `q j` is at
least minus the degree. -/
theorem neg_degree_le_sum {q : Fin r → ℝ} (lt : ∀ j : Fin r, j < N (q j)) :
    -degree ν E ≤ ∑ j, q j := by
  -- Some basis has the lengths `q j`. It gives a function `χ ≥ 0` of degree at most `d + ∑ q j`.
  obtain ⟨e, short⟩ := exists_basis_mem_shortVectors lt
  obtain ⟨χ, degree, nonneg, -⟩ := hν.exists_degreeLE_abs_coordinate_le e short
  linarith [degree.nonneg fun v _ ↦ nonneg v]

/-- If the vectors of length `q` span more than `j` dimensions, the `j`-th minimum is at most
`q`. -/
theorem successiveMinimum_le (lt : j < N q) : μ j ≤ q := by
  -- Such `s` are bounded below, by Hadamard's inequality for the lengths `M, …, s, …, M`, where the
  -- vectors of length `M` span `E`.
  obtain ⟨M, spans⟩ := hν.eventually_le_span.exists
  lift j to Fin r using lt.trans_le (finrank_mono span_shortVectors_le)
  refine csInf_le ⟨-degree ν E - ∑ _ ∈ .univ \ {j}, M, fun s (hs : j < N s) ↦ ?_⟩ lt
  have hadamard : -degree ν E ≤ ∑ i, Function.update (fun _ ↦ M) j s i := by
    refine hν.neg_degree_le_sum fun i ↦ ?_
    obtain rfl | ne := eq_or_ne i j
    · simpa
    · simpa [ne] using! i.2.trans_le (finrank_mono spans)
  rwa [Finset.sum_update_of_mem (Finset.mem_univ j), ← sub_le_iff_le_add] at hadamard

/-- The vectors of a length above the `j`-th minimum span more than `j` dimensions. -/
theorem lt_finrank (hj : j < r) (lt : μ j < q) : j < N q := by
  obtain ⟨M, spans⟩ := hν.eventually_le_span.exists
  obtain ⟨q', large : j < N q', lt'⟩ :=
    exists_lt_of_csInf_lt ⟨M, hj.trans_le (finrank_mono spans)⟩ lt
  exact large.trans_le (finrank_mono (span_mono (shortVectors_mono lt'.le)))

/-- The successive minima increase with the index, and on passing to a subspace, which has fewer
short vectors. -/
theorem successiveMinimum_mono {U : Submodule (Ω k) W} [Module.Finite (Ω k) U] (le : U ≤ E) {i : ℕ}
    (hi : i ≤ j) (hj : j < finrank (Ω k) U) : μ i ≤ successiveMinimum ν U j :=
  le_of_forall_gt_imp_ge_of_dense fun q lt ↦ hν.successiveMinimum_le <| calc
    i < (shortVectors ν U q).finrank (Ω k) := hi.trans_lt ((hν.mono le).lt_finrank hj lt)
    _ ≤ N q := finrank_mono (span_mono fun _ ↦ .imp_left (le ·))

variable (p : ℕ) [Fact p.Prime] [CharP k p]
include p

open Matrix in
/-- **Minkowski's theorem for a flag**, for `k` algebraically closed of characteristic `p`. Let `e`
be a basis of the adelic space `E`, and let `q 0 ≤ q 1 ≤ ⋯` have a sum above minus the degree of `E`
(`degree`). Then for some `i` a vector of length at most `q i` (`shortVectors`) has a nonzero `i`-th
coordinate. The proof finds it in the span of the `e j` with `j ≤ i`; these spans are the flag. -/
theorem exists_repr_ne_zero (e : Basis (Fin r) (Ω k) E) {q : Fin r → ℝ} (mono : Monotone q)
    (lt : -degree ν E < ∑ j, q j) : ∃ i x, e.repr x i ≠ 0 ∧ ↑x ∈ shortVectors ν E (q i) := by
  -- Near each place a triangular matrix gives local coordinates, and its determinant measures the
  -- volume of `e`. By the linear forms theorem some `x ≠ 0` has small local coordinates at all
  -- places. Let its `i`-th coordinate in `e` be the last nonzero one.
  obtain ⟨y, y_ne, small⟩ := exists_forall_abs_mulVec_le p (hν.exists_eventually_wedgeNorm_eq e)
    (fun ⟨upper, volume, _⟩ ↦ ⟨upper, volume.symm.trans (exp_log (hν.wedgeNorm_pos e _)).symm⟩)
    (hν.hasDegree_log_wedgeNorm e).upper (by simpa)
  obtain ⟨x, rfl⟩ := e.equivFun.surjective y
  obtain ⟨i, top, last⟩ : ∃ i, e.repr x i ≠ 0 ∧ ∀ l, e.repr x l ≠ 0 → l ≤ i :=
    (Function.support (e.repr x)).exists_max_image id (toFinite _) (by simpa using y_ne)
  refine ⟨i, x, top, x.2, fun v ↦ ?_⟩
  -- At `v` it suffices to bound the local coordinates `M x`. The `j`-th vanishes if `j > i`.
  obtain ⟨M, ⟨upper, -, coordinates⟩,
      small : ∀ j, v.abs ((M *ᵥ e.repr x) j) ≤ exp (q j * (places k).infinity v)⟩ := small v
  refine coordinates x _ (exp_nonneg _) fun j ↦ ?_
  obtain j_le | lt := le_or_gt j i
  · grw [small j, mono j_le]
    exact (places k).infinity_nonneg v
  · have vanish (l) : M j l * e.repr x l = 0 := by
      simpa using or_iff_not_imp_right.2 fun hl ↦ upper ((last l hl).trans_lt lt)
    simp [mulVec, dotProduct, vanish, exp_nonneg]

/-- The converse of Hadamard's inequality, in characteristic `p`. Let `q 0 ≤ q 1 ≤ ⋯`. If the
vectors of length `q j` span at most `j` dimensions, then the sum of the `q j` is at most minus the
degree. -/
theorem sum_le_neg_degree {q : Fin r → ℝ} (mono : Monotone q) (le : ∀ j : Fin r, N (q j) ≤ j) :
    ∑ j, q j ≤ -degree ν E := by
  -- Pick independent forms in the annihilators of the spans `U j`, the smallest first. They are the
  -- coordinates in a basis `e`.
  let U (j) := (span (Ω k) (shortVectors ν E (q j))).comap E.subtype
  have few (j) : finrank (Ω k) (U j) ≤ j :=
    (comapSubtypeEquivOfLe span_shortVectors_le).finrank_eq.trans_le (le j)
  have many (j : Fin r) :
      j < Set.finrank (Ω k) ((U j.rev).dualAnnihilator : Set (Dual (Ω k) E)) := by
    rw [Set.finrank, span_eq]
    grind [Subspace.finrank_add_finrank_dualAnnihilator_eq (U j.rev)]
  obtain ⟨w, independent, kills⟩ := exists_linearIndependent_of_lt_finrank many
  let forms : Basis (Fin r) (Ω k) (Dual (Ω k) E) :=
    basisOfLinearIndependentOfCardEqFinrank' _ (independent.comp _ Fin.rev_injective) (by simp)
  let e := forms.dualBasis.map (evalEquiv (Ω k) E).symm
  have zero (j) (x : E) (hx : ↑x ∈ shortVectors ν E (q j)) : e.repr x j = 0 := calc
    _ = w j.rev x := by simp [e, forms]
    _ = 0 := (mem_dualAnnihilator _).1 (kills _) x (subset_span (by rwa [j.rev_rev]))
  by_contra! lt
  obtain ⟨i, x, ne, short⟩ := hν.exists_repr_ne_zero p e mono lt
  exact ne (zero i x short)

/-- **Absolute Minkowski theorem**, for `k` algebraically closed of characteristic `p`. The
successive minima of an adelic space add up to minus its degree. -/
theorem sum_successiveMinimum : ∑ j ∈ .range r, μ j = -degree ν E := by
  -- The vectors of length `μ j + δ` span more than `j` dimensions, those of length `μ j - δ` do
  -- not.
  have lower (δ) (hδ : 0 < δ) : -degree ν E ≤ ∑ j : Fin r, (μ j + δ) :=
    hν.neg_degree_le_sum fun j ↦ hν.lt_finrank j.2 (by simpa)
  have upper (δ) (hδ : 0 < δ) : ∑ j : Fin r, (μ j - δ) ≤ -degree ν E :=
    hν.sum_le_neg_degree p
      (fun _ j le ↦ sub_le_sub_right (hν.successiveMinimum_mono le_rfl le j.2) δ)
      fun j ↦ le_of_not_gt fun lt ↦ (hν.successiveMinimum_le lt).not_gt (sub_lt_self _ hδ)
  rw [Finset.sum_range]
  apply le_antisymm
  · simpa using le_apply_zero fun δ hδ ↦ sub_nonneg.2 (upper δ hδ)
  · simpa using le_apply_zero lower

/-- **Minima bound the degree of a subspace**, for `k` algebraically closed of characteristic `p`.
For a subspace `U` of the adelic space `E`, the degree of `U` is at most the degree of `E` plus the
sum of the successive minima of `E` without the first `dim U` of them. -/
theorem degree_le_degree_add_sum {U : Submodule (Ω k) W} [Module.Finite (Ω k) U] (le : U ≤ E) :
    degree ν U ≤ degree ν E + ∑ j ∈ .Ico (finrank (Ω k) U) r, μ j := by
  -- The subspace has larger minima.
  have first : ∑ j ∈ .range (finrank (Ω k) U), μ j ≤ -degree ν U := by
    rw [← (hν.mono le).sum_successiveMinimum p]
    exact Finset.sum_le_sum fun j hj ↦ hν.successiveMinimum_mono le le_rfl (Finset.mem_range.1 hj)
  -- Subtract this from the sum of all minima, which is `-deg E`.
  rw [Finset.sum_Ico_eq_sub _ (finrank_mono le), hν.sum_successiveMinimum p]
  linarith

end IsAdelic

end GeometricField
