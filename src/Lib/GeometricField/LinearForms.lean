import Lib.GeometricField.PlaceSum

/-!
# Minkowski's linear forms theorem over `k(t)^alg` in characteristic `p`

This file finds a nonzero vector over `Ω k = k(t)^alg` at which given linear forms, one system at
each place, have prescribed bounds. Here `k` is algebraically closed of characteristic `p`, and a
*place* is a nontrivial absolute value of `Ω k` that is trivial on `k`. The forms are the rows of
an invertible triangular matrix `M`, and one matrix serves at all places near a given one. If
`log |det M|`, regarded as a divisor, has degree below `∑ s j`, then some `y ≠ 0` has
`|(M y) j| ≤ (max 1 |t|) ^ s j` at all places (`exists_forall_abs_mulVec_le`).

By compactness the matrices are defined over a finite extension of `k(t)`, a *level*. On its curve,
Riemann's inequality solves the problem up to an error that depends on the genus. Solving it for the
`m`-th powers, with `m` a large power of `p`, and taking `m`-th roots divides the error by `m`. It
gives the absolute Minkowski theorem (`Lib.GeometricField.Minkowski`). As classes in `H¹(𝒪)` die on
finite covers, approximation up to integral vectors holds without an exceptional place
(`exists_forall_abs_sub_le_one`); `New.Curves.CanonicalClass.FunctionField.PairingDegrees` uses it,
and also that some combination of functions has the largest poles (`exists_forall_abs_le_abs_sum`).

Reference: Hurlburt, Thunder, Hermite's constant for function fields, Canad. J. Math. 64, 2012, Thm
1.1 (on a curve, finite constant field); Mahler, An analogue to Minkowski's geometry of numbers in a
field of series, Ann. Math. 42, 1941; Roy, Thunder, 1996, Thm 2.2 (absolute form); Yuan, Zhang,
Relative Noether inequality on fibered surfaces, 2014, §3.2 (iteration of Frobenius);
Hochster, Huneke, Infinite integral extensions and big Cohen–Macaulay algebras, Ann. Math. 135, 1992
(the equational lemma, by which cohomology dies on covers).
-/

open Curve Divisor Filter Matrix Module Real Set

variable {k : Type} [Field k] [IsAlgClosed k] {r : ℕ}

/-- **Minkowski's linear forms theorem on a curve** of genus `g` with the function field `K`. Let
`γ` be an upper triangular matrix of repartitions (adeles) whose diagonal entries have no poles, and
let the divisors `D j` satisfy `∑ (deg (D j) - g) > 0`. Then there is a vector `y ≠ 0` over `K`
such that `D j` bounds the poles of `(γ y) j` for each `j`. -/
theorem Curve.exists_sum_smul_mem_boundedRepartitions {K : Type*} [Field K] [Algebra k K]
    [IsFunctionField k K] {γ : Matrix (Fin r) (Fin r) (repartitions k K)}
    (upper : γ.IsUpperTriangular) (diagonal : ∀ j, γ j j ∈ boundedRepartitions 0)
    {D : Fin r → Divisor k K} (lt : r * genus k K < ∑ j, (D j).deg) :
    ∃ y ≠ (0 : Fin r → K), ∀ j, ∑ i, y i • γ j i ∈ (D j).boundedRepartitions := by
  -- Take `G` so large that it exceeds the `D j` and bounds the poles of all entries. Let `y i` vary
  -- in `L(E i)`, where `E i = (r - i) G`.
  have row (j) : ∀ᶠ G in atTop, D j ≤ G ∧ ∀ i, γ j i ∈ G.boundedRepartitions :=
    (eventually_ge_atTop _).and (eventually_all.2 fun i ↦ eventually_mem_boundedRepartitions _)
  obtain ⟨G, nonneg, large⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 row)).exists
  let E (i : Fin r) := (r - i) • G
  have le (j) : D j ≤ E j := (large j).1.trans (le_self_nsmul nonneg (by omega))
  -- Then `E j` bounds the poles of `(γ y) j`, which involves only the `y i` with `i ≥ j`.
  have term (i j) (f : (E i).sections) : (f : K) • γ j i ∈ (E j).boundedRepartitions := by
    obtain lt | rfl | lt := lt_trichotomy i j
    · simp [upper lt]
    · simpa using smul_mem_boundedRepartitions f.2 (diagonal i)
    · have step : E i + G ≤ E j := by
        grw [← succ_nsmul, nsmul_le_nsmul_left nonneg (by omega : _ ≤ r - j)]
      exact boundedRepartitions_mono step (smul_mem_boundedRepartitions f.2 ((large j).2 i))
  -- Its polar part modulo `D j` has to vanish. These are fewer conditions than there are unknowns.
  let form (j) : (∀ i, (E i).sections) →ₗ[k] repartitions k K :=
    ∑ i, ((E i).sections.subtype ∘ₗ .proj i).smulRight (γ j i)
  have value (j y) : form j y = ∑ i, (y i : K) • γ j i := by simp [form]
  let φ : (∀ i, (E i).sections) →ₗ[k] ∀ j, polarParts (D j) (E j) := .pi fun j ↦
    .codRestrict _ (Submodule.mkQ _ ∘ₗ form j) fun y ↦
      Submodule.mem_map_of_mem (value j y ▸ sum_mem fun i _ ↦ term i j (y i))
  have count := calc (∑ j, finrank k (polarParts (D j) (E j)) : ℤ)
    _ = ∑ j, (E j - D j).deg := by simp only [finrank_polarParts (le _)]
    _ < ∑ j, ((E j).deg + 1 - genus k K) := by
      simp [Finset.sum_add_distrib]
      omega
    _ ≤ ∑ j, ((E j).ell : ℤ) := by grw [deg_add_one_sub_genus_le_ell]
  obtain ⟨y, killed : φ y = 0, ne⟩ := φ.ker.exists_mem_ne_zero_of_ne_bot <|
    φ.ker_ne_bot_of_finrank_lt (by simpa only [finrank_pi_fintype] using! mod_cast count)
  exact ⟨(y ·), by simpa [funext_iff] using ne,
    fun j ↦ value j y ▸ (Submodule.Quotient.mk_eq_zero _).1 congr($killed j)⟩

omit [IsAlgClosed k] in
/-- A family of functions, one for each point, that takes finitely many values is a repartition. -/
theorem Curve.mem_repartitions {K α : Type*} [Field K] [Algebra k K] [IsFunctionField k K]
    {c : Place k K → α} (finite : (range c).Finite) (f : α → K) : (f <| c ·) ∈ repartitions k K :=
  (finite.eventually_all.2 fun a _ ↦ eventually_valuation_le_one k (f a)).mono
    fun P regular ↦ regular _ ⟨P, rfl⟩

/-- **Minkowski's linear forms theorem over `k(t)^alg`** in characteristic `p`. The relation
`Admissible M v` says which matrices `M` of linear forms may be used at the place `v`. Suppose that
for each place one matrix is admissible on a Zariski neighbourhood of it (`Place.near`). Let the
matrices admissible at `v` be upper triangular with `|det M| = exp (φ v)`, and let `φ` have degree
at most `a < ∑ s j` (`PlaceSystem.DegreeLE`). Then there is a vector `y ≠ 0` such that at each place
some admissible `M` has `|(M y) j| ≤ (max 1 |t|) ^ s j` for all `j`. The bound is written as an
exponential, since `(places k).infinity v = log⁺ |t|`. -/
theorem GeometricField.exists_forall_abs_mulVec_le (p : ℕ) [Fact p.Prime] [CharP k p]
    {Admissible : Matrix (Fin r) (Fin r) (Ω k) → Place k → Prop}
    (locally : ∀ v : Place k, ∃ M, ∀ᶠ w in v.near, Admissible M w) {φ : Place k → ℝ}
    (shape : ∀ {M v}, Admissible M v → M.IsUpperTriangular ∧ v.abs M.det = exp (φ v))
    {s : Fin r → ℝ} {a : ℝ} (degree : (places k).DegreeLE φ a) (lt : a < ∑ j, s j) :
    ∃ y ≠ 0, ∀ v, ∃ M, Admissible M v ∧
      ∀ j, v.abs ((M *ᵥ y) j) ≤ exp (s j * (places k).infinity v) := by
  -- Riemann's inequality solves the problem on a curve up to a bounded loss in the degree, which
  -- is negligible for the `p ^ l`-th powers of the data. Then take `p ^ l`-th roots.
  -- By compactness finitely many matrices serve, one `c P` for each point `P` of a level `N`. The
  -- determinant is the product of the diagonal entries.
  obtain ⟨N, c, finite, serves : ∀ v : Place k, Admissible (of fun j i ↦ c (v.under N) (j, i)) v⟩ :=
    exists_forall_under_of_eventually_near (q := fun z ↦ Admissible (of z.curry))
      fun v ↦ (locally v).elim fun M near ↦ ⟨Function.uncurry M, near⟩
  have upper : ∀ P, ∀ {j i}, i < j → c P (j, i) = 0 :=
    (Place.under_surjective N).forall.2 fun v _ _ lt ↦ Subtype.ext ((shape (serves v)).1 lt)
  have product (v : Place k) : ∏ j, v.abs (c (v.under N) (j, j)) = exp (φ v) := by
    simpa [det_of_isUpperTriangular (shape (serves v)).1] using (shape (serves v)).2
  have ne : ∀ P j, c P (j, j) ≠ 0 := (Place.under_surjective N).forall.2 fun v ↦ by
    simpa [Finset.prod_eq_zero_iff] using (product v).trans_ne (exp_ne_zero _)
  -- The pole orders of these entries form divisors `e j`, and `φ` is the local height of their sum.
  choose e (height : ∀ j (v : Place k), v.localHeight N (e j) = log (v.abs (c (v.under N) (j, j))))
    using fun j ↦ N.exists_localHeight_eq_log finite (· (j, j))
  obtain rfl : φ = (·.localHeight N (∑ j, e j)) := funext fun v ↦ by
    simpa [log_prod, ne, height] using congr(log $(product v)).symm
  -- So `a` is at least the degree of `∑ e j` over that of the cover, and the divisors
  -- `B j = s j (t)_∞ - e j` have a sum of positive degree.
  have le : (∑ j, e j).degree / N.infinity.degree ≤ a := (N.hasDegree _).lower.le degree
  let B (j) := s j • N.infinity - e j
  have pos : 0 < ∑ j, (B j).degree := by
    simpa [B, Finsupp.degree_smul, div_lt_iff₀ N.degree_infinity_pos, Finset.sum_mul] using
      le.trans_lt lt
  -- For a large `m = p ^ l` round the `m B j` down to divisors `D j` that pay for the genus.
  obtain ⟨l, D, count : r * genus k N.1 < ∑ j, (D j).deg, D_le⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt).eventually
      (eventually_exists_divisor_le_mul pos _)).exists
  set m := p ^ l
  -- Divide each row by its diagonal entry, and solve the problem on the curve for the `m`-th
  -- powers `γ` of the entries.
  let γ : Matrix _ _ (repartitions k N.1) :=
    of fun j i ↦ ⟨_, mem_repartitions finite fun z ↦ (z (j, i) / z (j, j)) ^ m⟩
  have triangular : γ.IsUpperTriangular := fun j i (lt : i < j) ↦
    Subtype.ext (by simp [γ, funext_iff, upper _ lt, NeZero.ne m])
  have diagonal (j) : γ j j ∈ boundedRepartitions 0 := fun P ↦ by simp [γ, ne]
  -- This gives `y ≠ 0` such that each `∑ i, y i • γ j i` has its poles bounded by `D j`.
  obtain ⟨y, y_ne, small⟩ := exists_sum_smul_mem_boundedRepartitions triangular diagonal count
  -- The `m`-th roots of the `y i` are the solution, as the `m`-th power is additive.
  let root := (iterateFrobeniusEquiv (Ω k) p l).symm
  have root_pow (z) : root z ^ m = z := root.symm_apply_apply z
  refine ⟨(root <| y ·), by simpa [funext_iff] using y_ne, fun v ↦ ⟨_, serves v, fun j ↦ ?_⟩⟩
  set P := v.under N
  have power : (∑ i, c P (j, i) * root (y i)) ^ m = (∑ i, y i • γ j i).1 P * c P (j, j) ^ m := by
    simp [m, γ, sum_pow_char_pow, mul_pow, div_pow, root_pow, Finset.sum_mul, mul_assoc, ne,
      mul_comm _ (y _ : Ω k)]
  -- The poles of the two factors are bounded by `D j ≤ m B j` and by `m e j`.
  refine le_of_pow_le_pow_left₀ (NeZero.ne m) (exp_nonneg _) ?_
  calc v.abs (∑ i, c P (j, i) * root (y i)) ^ m
    _ ≤ exp (v.localHeight N ((m : ℝ) • B j)) * exp (v.localHeight N (e j)) ^ m := by
      grw [← map_pow, power, map_mul, map_pow, height, ← le_exp_log,
        v.abs_le_exp_localHeight (small j P) ((m : ℝ) • B j) (D_le j P)]
    _ = exp (s j * (places k).infinity v) ^ m := by
      simp [← exp_nat_mul, ← exp_add, ← mul_add, B, v.localHeight_infinity]

omit [IsAlgClosed k] in
/-- If a nonconstant polynomial over `k` has an integral value at `z`, then `z` is integral. -/
theorem GeometricField.Place.abs_le_one_of_abs_aeval_le_one (v : Place k) {φ : Polynomial k}
    (hφ : φ.natDegree ≠ 0) {z : Ω k} (le : v.abs (φ.aeval z) ≤ 1) : v.abs z ≤ 1 := by
  refine le_of_not_gt fun pole : 1 < v.valuation z ↦
    le.not_gt (show 1 < v.valuation (φ.aeval z) from ?_)
  rw [φ.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X z pole (by aesop)]
  exact one_lt_pow₀ pole hφ

/-- **Approximation up to integral vectors over `k(t)^alg`** in characteristic `p`, a form of strong
approximation without an exceptional place. The relation `Admissible z v` says which vectors `z` are
targets at the place `v`. Suppose that for each place one vector is admissible on a Zariski
neighbourhood of it (`Place.near`). Then there is a vector `g` that at each place differs from an
admissible one by an integral vector. -/
theorem GeometricField.exists_forall_abs_sub_le_one (p : ℕ) [Fact p.Prime] [CharP k p] {I : Type*}
    [Finite I] {Admissible : (I → Ω k) → Place k → Prop}
    (locally : ∀ v : Place k, ∃ z, ∀ᶠ w in v.near, Admissible z w) :
    ∃ g : I → Ω k, ∀ v, ∃ z, Admissible z v ∧ ∀ a, v.abs (g a - z a) ≤ 1 := by
  -- By compactness finitely many vectors serve, one `c P` for each point `P` of a level `N`. Each
  -- coordinate has a class in `H¹(𝒪)`, and this class dies on a cover.
  obtain ⟨N, c, finite, serves⟩ := exists_forall_under_of_eventually_near locally
  suffices ∀ a, ∃ g, ∀ v : Place k, v.abs (g - c (v.under N) a) ≤ 1 by
    choose g close using this
    exact ⟨g, fun v ↦ ⟨_, serves v, (close · v)⟩⟩
  intro a
  -- As `H¹(𝒪)` has finite dimension, a nonconstant additive polynomial `φ` kills the class: all
  -- `φ (c P a)` are close to one function `f`.
  let α (i : ℕ) : repartitions k N.1 := ⟨_, mem_repartitions finite (· a ^ p ^ i)⟩
  obtain ⟨s, e, relation, i, hi, ne⟩ := not_linearIndependent_iff.1
    (Module.Finite.not_linearIndependent_of_infinite (R := k) ((approximable 0).mkQ ∘ α))
  obtain ⟨f, close⟩ := (mem_approximable (D := 0) (α := ∑ i ∈ s, e i • α i)).1
    ((Submodule.Quotient.mk_eq_zero _).1 (by simpa [← Submodule.mkQ_apply] using relation))
  let φ : Polynomial k := ∑ i ∈ s, .monomial (p ^ i) (e i)
  have nonconstant : φ.natDegree ≠ 0 := by
    have coeff : φ.coeff (p ^ i) ≠ 0 := by
      simpa [φ, Finsupp.single_apply, Nat.pow_right_inj (Fact.out : p.Prime).one_lt, hi]
    exact ((NeZero.pos _).trans_le (Polynomial.le_natDegree_of_ne_zero coeff)).ne'
  -- Solve `φ g = f`. Then `φ (g - c P a)` is integral, and so is `g - c P a`.
  obtain ⟨g, root⟩ : ∃ g : Ω k, φ.aeval g = f := by
    simpa using IsAlgClosed.eval_surjective (p := φ.map (algebraMap k (Ω k))) (by simpa) f
  refine ⟨g, fun v ↦ v.abs_le_one_of_abs_aeval_le_one nonconstant ?_⟩
  have additive : φ.aeval (g - c (v.under N) a) = ↑(f - (∑ i ∈ s, e i • α i).1 (v.under N)) := by
    simp [← root, φ, α, sub_pow_char_pow, smul_sub, ← Algebra.smul_def]
  rw [additive, v.abs_le_one_iff]
  exact close _

/-- **Some linear combination has the largest poles.** For finitely many vectors `s j` over
`k(t)^alg` there are constants `h b ∈ k` such that `|s j a| ≤ max 1 |∑ h b * s j b|` at each place,
for all `j` and `a`. -/
theorem GeometricField.exists_forall_abs_le_abs_sum {I J : Type*} [Fintype I] [Finite J]
    (s : J → I → Ω k) :
    ∃ h : I → k, ∀ (v : Place k) j a, v.abs (s j a) ≤ max 1 (v.abs (∑ b, h b • s j b)) := by
  -- On a level that contains the entries `c j a`, take a combination general at their zeros and
  -- poles `Z`.
  classical
  obtain ⟨N, Z, mem, off⟩ := exists_level_forall_log_abs_eq_zero (finite_range s.uncurry)
  let c (j a) : N.1 := ⟨s j a, mem _ ⟨(j, a), rfl⟩⟩
  obtain ⟨h, large⟩ : ∃ h : I → k, ∀ P ∈ Z, ∀ j a, P.1 (c j a) ≤ P.1 (∑ b, h b • c j b) := by
    simpa [Fintype.linearCombination_apply, Pi.single_apply] using
      Valuation.exists_forall_le_map (ι := Z × J × I) (fun (P, _) ↦ P.1.1)
        (fun (_, j, _) ↦ Fintype.linearCombination k (c j)) fun (_, _, a) ↦ Pi.single a 1
  refine ⟨h, fun v j a ↦ ?_⟩
  by_cases above : v.under N ∈ Z
  · exact le_max_of_le_right (by simpa using (v.abs_le_abs_iff N _ _).2 (large _ above j a))
  · exact le_max_of_le_left ((log_nonpos_iff (v.abs.nonneg _)).1 (off v above _ ⟨(j, a), rfl⟩).le)
