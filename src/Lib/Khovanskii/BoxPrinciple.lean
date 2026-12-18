import Lib.LinearAlgebra.Integral.IntegerMatrix
import Lib.LinearAlgebra.Subspace.EchelonBasis
import Lib.LinearAlgebra.Small.EntryBound
import Lib.Polynomial.Multivariate.TaylorMatrix

/-!
# Integral vectors near a subspace satisfy a linear relation

This file proves the Diophantine step of the method of Bombieri and Pila: integral points that are
well approximated lie on a hypersurface of small degree. The points are vectors `y a`, indexed
by a finite set `P`, and distances are taken in the maximum norm. If the `y a` have integer
coordinates of absolute value at most `U`, and their distance from a subspace of at most half the
dimension is small against `1 / U`, then they lie in a rational hyperplane
(`NearSubspace.exists_dotProduct_eq_zero`). By Auerbach's lemma they are nearly bounded combinations
of few among them, on which a small integer linear form vanishes by Siegel's lemma. Its other values
are small integers, so zero. For vectors of monomials this gives a polynomial relation
(`NearSubspace.exists_eval_eq_zero`). The file begins with shares: a share `1 / K` of a finite set
is a subset with at least that proportion of its elements (`IsShare`). Both notions serve the point
counting in `New.Shimura.ZilberPink.Counting`, and shares also that in `Lib.Khovanskii.LimitSet`.

Reference: Binyamini, Novikov, Zak, Wilkie's conjecture for Pfaffian structures, 2022, proof of
Proposition 23 (Wilkie's form of the method of Bombieri and Pila, by Siegel's lemma).
-/

open Module

namespace Khovanskii

variable {A B μ : Type} {K K' : ℕ} {P P' P'' : Finset A}

/-! ### Shares -/

/-- `P'` is a share `1 / K` of the finite set `P`: a subset with at least the proportion `1 / K` of
its elements, such as the pigeonhole principle gives for `K` boxes. -/
structure IsShare (K : ℕ) (P' P : Finset A) : Prop where
  subset : P' ⊆ P
  card_le : P.card ≤ K * P'.card

/-- A share `1 / K'` of a share `1 / K` is a share `1 / (K K')`. -/
theorem IsShare.trans (h' : IsShare K' P'' P') (h : IsShare K P' P) : IsShare (K * K') P'' P :=
  ⟨h'.subset.trans h.subset, by grw [h.card_le, h'.card_le, mul_assoc]⟩

theorem IsShare.mono (h : IsShare K P' P) (le : K ≤ K') : IsShare K' P' P :=
  ⟨h.subset, by grw [h.card_le, le]⟩

theorem IsShare.nonempty (h : IsShare K P' P) (hP : P.Nonempty) : P'.Nonempty := by
  contrapose! hP
  simpa [hP] using h.card_le

/-- Half of the elements of a finite set have a given property, or half of them do not. -/
theorem exists_isShare_two_forall_or_forall_not (P : Finset A) (r : A → Prop) :
    ∃ P', IsShare 2 P' P ∧ ((∀ a ∈ P', r a) ∨ ∀ a ∈ P', ¬r a) := by
  classical
  have total : {a ∈ P | r a}.card + {a ∈ P | ¬r a}.card = P.card :=
    Finset.card_filter_add_card_filter_not _
  by_cases most : P.card ≤ 2 * {a ∈ P | r a}.card
  · exact ⟨{a ∈ P | r a}, ⟨P.filter_subset _, most⟩, .inl (by simp)⟩
  · exact ⟨{a ∈ P | ¬r a}, ⟨P.filter_subset _, by omega⟩, .inr (by simp)⟩

/-- The pigeonhole principle: if each element of a nonempty finite set `P` is related to a member of
a set `Q` of at most `K` labels, then at least the proportion `1 / K` of its elements are related to
one and the same label. -/
theorem exists_share_common_label_of_cover {Q : Set B} {r : A → B → Prop}
    (cover : ∀ a ∈ P, ∃ b ∈ Q, r a b) (hP : P.Nonempty) (card : Q.encard ≤ K) :
    ∃ b ∈ Q, ∃ P', IsShare K P' P ∧ ∀ a ∈ P', r a b := by
  classical
  lift Q to Finset B using Set.finite_of_encard_le_coe card
  obtain ⟨b₀, hb₀, -⟩ := cover _ hP.choose_spec
  -- The sets `S b` of elements with the label `b` cover `P`. Take the largest.
  let S (b) := {a ∈ P | r a b}
  obtain ⟨b, hb, largest⟩ := Q.exists_max_image (fun b => (S b).card) ⟨b₀, hb₀⟩
  have subset : P ⊆ Q.biUnion S := fun a ha => by simpa [S, ha] using cover a ha
  refine ⟨b, hb, S b, ⟨P.filter_subset _, ?_⟩, by simp [S]⟩
  grw [subset, Finset.card_biUnion_le_card_mul _ _ _ largest]
  gcongr
  simpa using card

/-! ### Vectors near a subspace -/

/-- The vectors `y a` with `a ∈ P` lie within distance `ε`, in the maximum norm, of one linear
subspace of dimension at most `r`. -/
def NearSubspace [Fintype μ] (r : ℕ) (ε : ℝ) (y : A → μ → ℝ) (P : Finset A) : Prop :=
  ∃ U : Submodule ℝ (μ → ℝ), finrank ℝ U ≤ r ∧ ∀ a ∈ P, ∃ u ∈ U, ‖y a - u‖ ≤ ε

/-- Let the vectors `y a` lie within `ε` of a subspace of dimension at most `r`, and let `j i`, for
`i` in `ι`, be selections of coordinates. Suppose that each `y' a` is within `ε'` of a combination
`∑ b i • (y a ∘ j i)` with `∑ |b i| ≤ C`, where `b` may depend on `a`. Then the `y' a` lie within
`ε' + C ε` of a subspace of dimension at most `|ι| r`. -/
theorem NearSubspace.of_norm_sub_sum_le [Fintype μ] {ι ν : Type} [Fintype ι] [Fintype ν] {r : ℕ}
    {ε ε' C : ℝ} {y : A → μ → ℝ} {y' : A → ν → ℝ} (near : NearSubspace r ε y P) (j : ι → ν → μ)
    (close : ∀ a ∈ P, ∃ b : ι → ℝ, ∑ i, |b i| ≤ C ∧ ‖y' a - ∑ i, b i • y a ∘ j i‖ ≤ ε') :
    NearSubspace (Fintype.card ι * r) (ε' + C * ε) y' P := by
  obtain ⟨U, dim, near⟩ := near
  let L : (ι → U) →ₗ[ℝ] ν → ℝ := ∑ i, LinearMap.funLeft ℝ ℝ (j i) ∘ₗ U.subtype ∘ₗ LinearMap.proj i
  refine ⟨LinearMap.range L, ?_, fun a ha => ?_⟩
  · grw [L.finrank_range_le, ← dim]
    simp [finrank_pi_fintype]
  obtain ⟨u, hu, norm_le⟩ := near a ha
  obtain ⟨b, sum_le, close⟩ := close a ha
  refine ⟨L fun i => b i • ⟨u, hu⟩, LinearMap.mem_range_self L _, ?_⟩
  calc _ = ‖y' a - ∑ i, b i • y a ∘ j i + ∑ i, b i • (y a - u) ∘ j i‖ := by
        congr
        ext
        simp [L, mul_sub]
    _ ≤ ε' + ∑ i, |b i| * ‖y a - u‖ := norm_add_le_of_le close <| norm_sum_le_of_le _ fun i _ => by
        grw [norm_smul, pi_norm_comp_le, Real.norm_eq_abs]
    _ ≤ ε' + C * ε := by
        grw [← Finset.sum_mul, norm_le, sum_le]
        exact (norm_nonneg _).trans norm_le

/-- Vectors near a subspace stay near a subspace if only some coordinates are kept. -/
theorem NearSubspace.comp [Fintype μ] {ν : Type} [Fintype ν] {r : ℕ} {ε : ℝ} {y : A → μ → ℝ}
    (near : NearSubspace r ε y P) (j : ν → μ) : NearSubspace r ε (y · ∘ j) P := by
  simpa using near.of_norm_sub_sum_le (C := 1) (ε' := 0) (fun _ : Unit => j) fun _ _ => ⟨1, by simp⟩

/-- Vectors within `ε` of a subspace of dimension at most `r` are within `(d + 1) ε` of the span of
some `d ≤ r` among them. -/
theorem NearSubspace.exists_subfamily [Fintype μ] {r : ℕ} {ε : ℝ} {y : A → μ → ℝ}
    (near : NearSubspace r ε y P) : ∃ d ≤ r, ∃ p : Fin d → P, ∀ a : P,
      ∃ b : Fin d → ℝ, ‖y a - ∑ j, b j • y (p j)‖ ≤ (d + 1) * ε := by
  -- By Auerbach's lemma the nearby points `u a` of the subspace are combinations of a basis
  -- `u (p j)` of their span, with coefficients at most one.
  obtain ⟨V, dim, near⟩ := near
  choose u mem close using fun a : P => near a a.2
  obtain ⟨d, c, p, independent, best⟩ :=
    exists_linearIndependent_coeff_le_one (NormedField.toAbsoluteValue ℝ) u
  have inside : LinearIndependent ℝ fun j => (⟨u (p j), mem _⟩ : V) :=
    .of_comp V.subtype independent
  refine ⟨d, by simpa using inside.fintype_card_le_finrank.trans dim, p,
    fun a => ⟨(c · a), ?_⟩⟩
  have coeff_le (j) : ‖c j a‖ ≤ 1 := (best a).1 j
  have combination : ∑ j, c j a • u (p j) = u a := (best a).2.symm
  calc _ = ‖y a - u a - ∑ j, c j a • (y (p j) - u (p j))‖ := by simp [smul_sub, combination]
    _ ≤ ε + ∑ _j, ε := norm_sub_le_of_le (close a) <| norm_sum_le_of_le _ fun j _ => by
        grw [norm_smul, coeff_le, one_mul, close]
    _ = _ := by simp [add_mul, add_comm]

/-- **Integral vectors near a small subspace lie in a hyperplane.** Let vectors of `ℝⁿ`, with
`n ≥ 1`, have integer coordinates of absolute value at most `U`, with `U ≥ 1`, and lie within `ε` of
a subspace of dimension at most `n / 2`. If `n³ U ε < 1`, then a nonzero linear form with integer
coefficients vanishes on all of them. -/
theorem NearSubspace.exists_dotProduct_eq_zero [Fintype μ] [Nonempty μ] {r : ℕ} {ε U : ℝ}
    {z : A → μ → ℤ} (near : NearSubspace r ε (fun a => Int.cast ∘ z a) P)
    (hr : 2 * r ≤ Fintype.card μ) (hU : 1 ≤ U) (bounded : ∀ a ∈ P, ‖z a‖ ≤ U)
    (small : ε * (Fintype.card μ ^ 3 * U) < 1) : ∃ c ≠ 0, ∀ a ∈ P, z a ⬝ᵥ c = 0 := by
  -- The vectors are near the span of a few among them, on which a small integral form `c` vanishes.
  set n := Fintype.card μ
  let y (a) : μ → ℝ := Int.cast ∘ z a
  obtain ⟨d, d_le, p, near⟩ := near.exists_subfamily
  obtain ⟨c, ne, zero, c_le : ‖c‖ ≤ n * U⟩ :=
    Int.exists_dotProduct_eq_zero_norm_le (by omega) hU fun j => bounded _ (p j).2
  have integer (a) : (↑) ∘ c ⬝ᵥ y a = (z a ⬝ᵥ c : ℤ) := by simp [dotProduct, y, mul_comm]
  have vanish (j) : (↑) ∘ c ⬝ᵥ y (p j) = 0 := (integer _).trans (mod_cast zero j)
  -- At the other vectors its value is an integer below one.
  refine ⟨c, ne, fun a ha => ?_⟩
  obtain ⟨b, close⟩ := near ⟨a, ha⟩
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans close) (by positivity)
  have lt := calc |((z a ⬝ᵥ c : ℤ) : ℝ)|
    _ = |(↑) ∘ c ⬝ᵥ (y a - ∑ j, b j • y (p j))| := by simp [← integer, dotProduct_sum, vanish]
    _ ≤ n * (n * U * ((d + 1) * ε)) := Matrix.abs_dotProduct_le_card_mul
        (fun i => (norm_le_pi_norm c i).trans c_le) fun i => (norm_le_pi_norm _ i).trans close
    _ ≤ n * (n * U * (n * ε)) := by
        gcongr
        exact mod_cast (by grind [Fintype.card_pos] : d + 1 ≤ n)
    _ < 1 := by linarith
  exact Int.abs_lt_one_iff.1 (mod_cast lt)

/-! ### Integral points on a hypersurface -/

variable {R : Type} {n k : ℕ} {T : ℝ}

/-- The vector of the monomials in the coordinates of `v` with all exponents below `k`. A linear
form in it is a polynomial in `v`. -/
def monomials [CommMonoid R] (k : ℕ) (v : Fin n → R) (β : Fin n → Fin k) : R :=
  ∏ i, v i ^ (β i : ℕ)

/-- If the `n ≥ 1` integer coordinates of `v` have absolute value at most `T`, with `T > 1`, then
the monomials with exponents below `k` have absolute value less than `T ^ (n k)`. -/
theorem norm_monomials_lt [NeZero n] {v : Fin n → ℤ} (hv : ‖v‖ ≤ T) (hT : 1 < T) (β) :
    ‖monomials k v β‖ < T ^ (n * k) :=
  calc _ = ∏ i, ‖v i‖ ^ (β i : ℕ) := by simp [monomials]
    _ ≤ ∏ i, T ^ (β i : ℕ) := by
        gcongr with i
        exact (norm_le_pi_norm v i).trans hv
    _ < ∏ _i : Fin n, T ^ k := Finset.prod_lt_prod_of_nonempty₀ (fun _ _ => by positivity)
        (fun i _ => pow_lt_pow_right₀ hT (β i).2) Finset.univ_nonempty
    _ = T ^ (n * k) := by simp [pow_mul']

open MvPolynomial in
/-- Let points `w a` of `ℤⁿ`, `n ≥ 1`, have coordinates of absolute value at most `T`, with `T > 1`.
Let their vectors of monomials with exponents below `k` lie within `ε` of a subspace of dimension at
most `kⁿ / 2`, where `k ^ (3 n) T ^ (n k) ε < 1`. Then the points lie on a hypersurface of degree at
most `n k`. -/
theorem NearSubspace.exists_eval_eq_zero [NeZero n] [NeZero k] {r : ℕ} {ε : ℝ} {w : A → Fin n → ℤ}
    (near : NearSubspace r ε (fun a => Int.cast ∘ monomials k (w a)) P) (hr : 2 * r ≤ k ^ n)
    (hT : 1 < T) (bounded : ∀ a ∈ P, ‖w a‖ ≤ T)
    (small : ε * ((k ^ n) ^ 3 * T ^ (n * k)) < 1) :
    ∃ G ≠ (0 : MvPolynomial (Fin n) ℝ), G.totalDegree ≤ n * k ∧
      ∀ a ∈ P, eval (Int.cast ∘ w a) G = 0 := by
  -- The vectors of monomials lie in a hyperplane. Its coefficients `c` are those of `G`.
  have norm_le (a) (ha : a ∈ P) : ‖monomials k (w a)‖ ≤ T ^ (n * k) :=
    (pi_norm_le_iff_of_nonempty _).2 fun β => (norm_monomials_lt (bounded a ha) hT β).le
  obtain ⟨c, hc, relation⟩ : ∃ c ≠ 0, ∀ a ∈ P, monomials k (w a) ⬝ᵥ c = 0 :=
    near.exists_dotProduct_eq_zero (by simpa) (one_le_pow₀ hT.le) norm_le (by simpa using small)
  refine ⟨∑ β, monomial (boxExponent β) (c β), fun eq_zero => hc (funext fun β => ?_), ?_, ?_⟩
  · simpa [coeff_sum, coeff_monomial] using congr(($eq_zero).coeff (boxExponent β))
  · refine totalDegree_finsetSum_le fun β _ => (totalDegree_monomial_le _ _).trans ?_
    simpa [Finsupp.sum_fintype] using Finset.univ.sum_le_card_nsmul _ _ fun i _ => (β i).2.le
  · simpa [eval_monomial, dotProduct, monomials, mul_comm, ← Int.cast_inj (α := ℝ)] using relation

end Khovanskii
