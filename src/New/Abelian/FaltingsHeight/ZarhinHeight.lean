import Lib.Abelian.Galois.TorsionField
import Lib.Theta.HeightComparison.Theta
import New.Abelian.FaltingsHeight.IsogenyDegrees
import Lib.Abelian.Period.Endomorphisms
import Lib.Abelian.Galois.Zarhin
import Lib.Abelian.Height.TinyHeightTorsion

/-!
# The Faltings height is bounded by the height of theta nulls

This file passes from theta nulls to the Faltings height, by one side of the known comparison of the
two heights, in a weaker form. Let `A` be an abelian variety of dimension `g` over a number field
`K ⊂ ℂ`, and `W = (A^∨)⁴ × A⁴` its Zarhin model, a principally polarised torus isogenous to `A⁸`.
For `n ∈ ℕ` let `h` be the height of the theta nulls of `W` of level `M = largeThetaLevel (8 g + n)`
(`zarhinLevel`); a higher level buys a smaller error. Then the Faltings height of `A` over
`L = K(A[2 M²])` is at most `((2 + 3 / (n + 1)) h + C) / 8`, where `C` depends on `g`, `n` and
`[K : ℚ]` only; `Main` uses this. The Lang–Silverman conjecture needs the height over `K` itself,
which may be larger. If `L = K' k` for number fields `K' ⊇ K` and `k`, the descent to `K'` costs
`g log |disc k|` (`faltingsHeightLE_absLogHeight_thetaNull`); `LangSilverman.Main` takes `K' = K`.

The standing hypothesis is that `W` is defined over a field of small degree
(`HasDefinitionFieldOfSmallDegree`); the field `L` serves (`hasDefinitionFieldOfSmallDegree`).

Theta nulls have weight `1 / 2`, so `2 h` stands for the Faltings height of `W`. The torus `W`, its
theta coordinates and its isogenies onto powers of `A` are defined over `L`
(`IsogenyToPower.IsDefinedOver`). So eight times the Faltings height of `A` is at most
`(2 + 2 / (n + 1)) h + (log Q) / 2 + C`, for any integer combination `Q ≠ 0` of degrees of isogenies
`W → A⁸` (`faltingsHeightLE_of_isDefinedOver`, in `Lib.Theta.HeightComparison.Theta`). By the
endomorphism estimate of Masser and Wüstholz (`endomorphism_estimate`) and
`IsogenyDegrees`, some `Q` is at most `([K : ℚ] + h + 2) ^ c` with `c = c(g, n)`; so
`log Q ≤ h / (n + 1) + C`. The words are in the glossary of `Main`.

Reference: Pazuki, Theta height and Faltings height, 2012, Cor. 1.3 (after Bost, David); Zarhin's
trick; Faltings, Endlichkeitssätze für abelsche Varietäten über Zahlkörpern, 1983, Lemma 5.
-/

open ComplexTorus FunctionField Matrix Module NumberField SiegelSpace

variable {K : Type} [Field K] [NumberField K] [i : Algebra K ℂ] {σ : GrowthScale} {s n : ℕ}
  {G : Subgroup (ℂ ≃+* ℂ)}

omit [NumberField K] i in
/-- The level `M = largeThetaLevel (8 g + n)` of the theta functions used on the Zarhin model of
`A`, for `g = dim A`; the type `Fin 4 × A.PeriodIndex` has `8 g` elements. It is large enough for
the theta nulls to immerse Siegel space, and a larger `n` buys a smaller error in the comparison of
heights. The Lang–Silverman conjecture takes the default `n = 0`. -/
noncomputable abbrev AbelianVariety.zarhinLevel (A : AbelianVariety K) (n : ℕ := 0) : ℕ :=
  largeThetaLevel (Fintype.card (Fin 4 × A.PeriodIndex) + n)

omit [NumberField K] in
/-- The group `Aut(ℂ/L)` of the torsion field `L = K(A[2 M²])`, where `M = A.zarhinLevel n`.
It fixes the Zarhin model with its level structure of level `2 M²`
(`fixingSubgroup_torsionField_le`). -/
noncomputable abbrev AbelianVariety.modelGroup (A : AbelianVariety K) (n : ℕ := 0) :
    Subgroup (ℂ ≃+* ℂ) :=
  fixingSubgroup _ ((A.torsionField (2 * A.zarhinLevel n ^ 2)).restrictScalars ℚ : Set ℂ)

/-- **The Zarhin model is defined over a field of small degree.** Let `A / K` have dimension `g`,
and let `M = A.zarhinLevel n`. The automorphisms of `ℂ` that fix `K(A[2 M²])` (`modelGroup`) fix
`W = (A^∨)⁴ × A⁴` with its level-`32` structure, and their index in `Aut ℂ`, the degree of this
field, is at most `[K : ℚ]` times a constant that depends on `g` and `n`. The bound is recorded in
a growth scale, two increasing sequences `σ.dim s ≤ σ s` that bound exponents and sizes: if
`[K : ℚ] ≤ σ s` and `g + n ≤ σ.dim s`, the index is at most `σ (s + 20)`. By `hσ` the sequence
`σ.dim` grows as fast as Ackermann's function `ack 5`, which bounds `M`. -/
theorem AbelianVariety.FiniteMorphismToProj.hasDefinitionFieldOfSmallDegree
    {A : AbelianVariety K} (f : A.FiniteMorphismToProj)
    (hσ : σ.DimAbsorbs (ack 5)) (data_le : A.dim + n ≤ σ.dim s) (degree_le : finrank ℚ K ≤ σ s) :
    f.zarhinModel.periodMatrix.HasDefinitionFieldOfSmallDegree (A.modelGroup n) σ (s + 20) := by
  -- The index is the degree `[L : ℚ] = [K : ℚ] [L : K]`, and `[L : K] ≤ (2 M²) ^ (4 g²)`. First
  -- bound `g`, `8 g + n` and `M` by terms of `σ.dim`.
  have two_pow : σ.DimAbsorbs (2 ^ ·) := hσ.two_pow_of_ack
  have dim_le : A.dim ≤ σ.dim s := le_self_add.trans data_le
  let c := Fintype.card (Fin 4 × A.PeriodIndex)
  let M := A.zarhinLevel n
  have card_le : c + n ≤ σ.dim (s + 6) := calc
    c + n ≤ 8 * (A.dim + n) := by simp +arith [c]
    _ ≤ σ.dim (s + 6) := by small
  have M_le : M ≤ σ.dim (s + 12) := hσ.largeThetaLevel_le card_le
  let L := A.torsionField (2 * M ^ 2)
  have := Free.of_divisionRing K L
  have finrank_le : finrank ℚ L ≤ σ (s + 20) := calc
    finrank ℚ L = finrank ℚ K * finrank K L := (finrank_mul_finrank ℚ K L).symm
    _ ≤ finrank ℚ K * (2 * M ^ 2) ^ (4 * A.dim ^ 2) := by
      grw [(A.finrank_torsionField_mem_Icc _).2]
    -- Each sum, product or power of the bounded terms costs a fixed number of indices of the scale.
    _ ≤ σ (s + 20) := by small
  have four_dvd : 4 ∣ M := four_dvd_largeThetaLevel _
  exact
    { le := f.fixingSubgroup_torsionField_le.trans
        (levelStabilizer_anti (thirtyTwo_dvd_two_mul_sq four_dvd))
      dimAbsorbs := hσ
      card_le_dim := by small [le_self_add.trans card_le]
      index_mem := by
        rw [← IntermediateField.finrank_eq_index_fixingSubgroup]
        exact ⟨finrank_pos, finrank_le⟩ }

omit [NumberField K] in
/-- Let `W = (A^∨)⁴ × A⁴` be the Zarhin model of an abelian variety `A`, let `m` be the rank of its
lattice, and let `N` be a trace denominator of `End W` (`HasTraceDenominator`). Then `(N m!) ^ m` is
an integer combination of degrees of isogenies `W → A⁸`. -/
theorem ZarhinModel.pow_mem_span_degree {A : AbelianVariety K} {E}
    (Z : ZarhinModel A.periodMap.complexStructure E) {N : ℕ}
    (denominator : HasTraceDenominator Z.periodMatrix.endomorphismRing N) :
    letI m := Fintype.card (Fin 4 × A.PeriodIndex ⊕ Fin 4 × A.PeriodIndex)
    (((N * m.factorial) ^ m : ℕ) : ℤ) ∈ Ideal.span (.range
      fun ψ : Z.periodMatrix.IsogenyToPower (Fin 4 ⊕ Fin 4) A i ↦ (ψ.degree : ℤ)) := by
  -- Homomorphisms `W → A⁸` are integer matrices `b`. First show the claim for their determinants.
  let j := A.periodMap.complexStructure
  let IsHom (b) := IsComplexTorusHom Z.periodMatrix.complexStructure (zarhinBlocks j j) b
  -- The lattice of `A⁸` is spanned by images: the basis vector `eₗ` of the factor `c` is the image
  -- of `incl eₗ` under the projection `W → A` followed by the inclusion `ι : A → A⁸`.
  have onto (k) : ∃ q v, IsHom q ∧ q *ᵥ v = Pi.single k 1 := by
    obtain ⟨⟨c, l⟩, rfl⟩ := (Equiv.sumProdDistrib ..).surjective k
    let ι := zarhinInclusion A.PeriodIndex c
    refine ⟨ι * Z.proj, Z.incl *ᵥ Pi.single l 1,
      .mul (zarhinBlocks_mul_zarhinInclusion j c) Z.isComplexTorusHom_proj, ?_⟩
    calc (ι * Z.proj) *ᵥ Z.incl *ᵥ Pi.single l 1 = ι *ᵥ Pi.single l 1 := by
          rw [mulVec_mulVec, Matrix.mul_assoc, Z.proj_mul_incl, Matrix.mul_one]
      _ = _ := funext (by simp [ι, zarhinInclusion, one_eq_pi_single, Pi.single_comm])
  -- The adjugate of the isogeny `A⁸ → W` is an isogeny `W → A⁸`.
  have isogenous : ∃ b, IsHom b ∧ b.det ≠ 0 := by
    have det_ne := Z.det_isogeny_ne_zero
    exact ⟨Z.isogeny.adjugate,
      Z.isComplexTorusHom_isogeny.adjugate det_ne, by simp [det_adjugate, det_ne]⟩
  refine Ideal.span_le.2 ?_ (denominator.pow_mem_span_det .rfl onto isogenous)
  -- It remains to see that `|det b|` is a degree. The components `W → A` of `b` are its blocks of
  -- rows.
  rintro _ ⟨b, ⟨hb, ne⟩, rfl⟩
  let block (a) : Matrix A.PeriodIndex _ ℤ := b.submatrix (Equiv.sumProdDistrib _ _ _ ⟨a, ·⟩) id
  have block_eq (a) : (zarhinInclusion A.PeriodIndex a)ᵀ * b = block a := by
    ext
    simp [block, zarhinInclusion, Matrix.mul_apply, Matrix.one_apply]
  have index : Nat.card (A.mapToPower i block).ker = b.det.natAbs :=
    A.card_ker_mapToPower (.sumProdDistrib ..) b
  let ψ : Z.periodMatrix.IsogenyToPower _ A i := {
    b := block
    finite := index.trans_ne (by simpa)
    isComplexTorusHom a := by
      simpa only [block_eq, ite_self] using
        (isComplexTorusHom_transpose_zarhinInclusion j j a).mul hb
    dim_eq := by
      simp
      omega }
  have degree_eq : (ψ.degree : ℤ) = |b.det| := (congrArg _ index).trans b.det.natCast_natAbs
  exact abs_mem_iff.1 (Ideal.subset_span ⟨ψ, degree_eq⟩)

omit [NumberField K] in
/-- **The degrees of the isogenies `W → A⁸` have a small gcd**; this bounds the loss of Faltings
height from `W` to `A`. Let `A` be an abelian variety, and let `W = (A^∨)⁴ × A⁴` be its Zarhin model
(`Z`) for a Riemann form `E`. Let `h` be the height of the theta nulls of level four of `W`, let
`σ s` bound the degree of a field of definition (`HasDefinitionFieldOfSmallDegree`), and let `n ≤
σ.dim s`, for a growth scale: increasing bounds `σ s` for sizes and `σ.dim s` for exponents.
Then some integer combination `Q > 0` of degrees of isogenies `W → A⁸` has
`log Q ≤ h / (n + 1) + σ (s + 90)`. -/
theorem ZarhinModel.exists_mem_span_degree {A : AbelianVariety K} {E}
    (Z : ZarhinModel A.periodMap.complexStructure E)
    (model : Z.periodMatrix.HasDefinitionFieldOfSmallDegree G σ s) (n_le : n ≤ σ.dim s) :
    ∃ Q : ℕ, Q ≠ 0 ∧
      Real.log Q ≤ absLogHeight (Z.periodMatrix.thetaNull 4) / (n + 1) + σ (s + 90) ∧
      (Q : ℤ) ∈ Ideal.span (.range
        fun ψ : Z.periodMatrix.IsogenyToPower (Fin 4 ⊕ Fin 4) A i ↦ (ψ.degree : ℤ)) := by
  -- The number `B ≈ h` bounds the height and the degree. The terms of the scale `ρ` start above
  -- `B` and are polynomials in `B`; it has the same dimensions as `σ`.
  set h := absLogHeight (Z.periodMatrix.thetaNull 4)
  let B := ⌈h⌉₊ + σ s
  let ρ := σ.polySameDim B
  have B_le : B ≤ ρ s := σ.le_polySameDim B s
  have height_le : h ≤ ρ s := Nat.ceil_le.1 (le_self_add.trans B_le)
  have index : (Z.periodMatrix.levelStabilizer 32).index ∈ Set.Icc 1 (ρ s) :=
    Subgroup.index_mem_Icc_of_le model.le
      (Set.Icc_subset_Icc_right (le_add_self.trans B_le) model.index_mem)
  -- By the endomorphism estimate one of these terms bounds a trace denominator `N` of `End W`.
  obtain ⟨N, N_le : N ≤ ρ (s + 70), denominator⟩ :=
    endomorphism_estimate (σ := ρ) Z.isReduced model.dimAbsorbs.two_pow_of_ack
      model.card_le_dim index height_le
  -- Take `Q = (N m!) ^ m`, for the rank `m` of `W`. A product or a power with an exponent below
  -- `ρ.dim` costs one index of `ρ`, so `Q` is polynomial in `B`.
  let m := Fintype.card (Fin 4 × A.PeriodIndex ⊕ Fin 4 × A.PeriodIndex)
  let Q := (N * m.factorial) ^ m
  have m_le : m ≤ ρ.dim (s + 1) :=
    Fintype.card_sum.trans_le (σ.add_le_dim model.card_le_dim model.card_le_dim)
  have factorial_le : m.factorial ≤ ρ (s + 2) := ρ.factorial_le m_le
  let c := σ (s + 74)
  have Q_le : Q ≤ B ^ c := calc
    Q ≤ ρ (s + 72) := by small [N_le, factorial_le, m_le]
    _ ≤ B ^ c := σ.polySameDim_le_pow_size (le_add_left (σ.two_le _)) _
  refine ⟨Q, by positivity [denominator.pos], ?_, Z.pow_mem_span_degree denominator⟩
  -- So its logarithm, at most `c log B` with `B ≤ h + 1 + σ s`, is negligible against `h`.
  have error_le : (1 + σ s + (n + 1) * c ^ 2 : ℝ) ≤ σ (s + 90) := by small
  calc Real.log Q ≤ c * Real.log B := by
        grw [Real.log_natCast_le_log_natCast Q_le, Nat.cast_pow, Real.log_pow]
    _ ≤ B / (n + 1) + (n + 1) * c ^ 2 :=
        Real.mul_log_le_div_add B.cast_nonneg c.cast_nonneg (by positivity)
    _ ≤ (h + (1 + σ s)) / (n + 1) + (n + 1) * c ^ 2 := by
        grw [Nat.cast_add, Nat.ceil_lt_add_one (absLogHeight_nonneg _), add_assoc]
    _ ≤ h / (n + 1) + σ (s + 90) := by
        grw [add_div, div_le_self (a := 1 + _) (by positivity) (by simp), add_assoc, error_le]

omit [NumberField K] in
/-- For `4 ∣ M`, every isogeny `ψ` from the Zarhin model `W` of `A` onto a power of `A` is defined
over `K(A[2 M²])`, together with `W` and its theta coordinates of level `M`. -/
theorem AbelianVariety.FiniteMorphismToProj.isDefinedOver_torsionField
    {A : AbelianVariety K} (f : A.FiniteMorphismToProj) {M : ℕ} [NeZero M] (dvd : 4 ∣ M)
    {α : Type} [Fintype α] (ψ : f.zarhinModel.periodMatrix.IsogenyToPower α A i) :
    ψ.IsDefinedOver (A.torsionField (2 * M ^ 2)) M := by
  -- The Galois action on `A` induces one on the torsion of `W` (a marking), trivial modulo `2 M²`.
  -- So conjugate points of `W` have conjugate theta coordinates, and conjugate images under each
  -- component of `ψ`.
  intro γ
  let W := f.zarhinModel.periodMatrix
  let γ₀ : ℂ ≃+* ℂ := γ.toRingEquiv
  obtain ⟨v, marking : IsMarking γ₀ W W v, restricts, level⟩ :=
    f.exists_isMarking (γ.restrictScalars K)
  have congr : v.map (ProfiniteInt.reduce (2 * M ^ 2)) = 1 := level _ γ.commutes
  -- By rigidity it commutes with the endomorphism `incl ∘ b r` of `W`. Restrict this to `A`.
  have low := ProfiniteInt.map_reduce_eq_one_of_dvd (thirtyTwo_dvd_two_mul_sq dvd) congr
  have images (r) ⦃y y'⦄ (conj : IsConjugatePoint γ₀ W W v y y') :
      γ.restrictScalars K • ψ.image y r = ψ.image y' r := by
    let φ := f.zarhinModel.incl * ψ.b r
    have moved : IsConjugatePoint γ₀ W W v (φ.map (↑) *ᵥ y) (φ.map (↑) *ᵥ y') :=
      conj.mulVec_of_reduce_eq_one marking marking low low
        (f.zarhinModel.isComplexTorusHom_incl.mul (ψ.isComplexTorusHom r))
    rw [map_mul_intCast, ← mulVec_mulVec, ← mulVec_mulVec] at moved
    exact (restricts ..).1 moved
  -- Points with conjugate theta coordinates are conjugate under `v`, so have conjugate images.
  exact ψ.isConjugate_of_isMarking marking (marking.isConjugatePoint_iff_proportional dvd congr)
    images

/-- **The Faltings height is bounded by the theta height.** Let `A / K` have dimension `g`, and let
`h` be the height of the theta nulls of level `M = A.zarhinLevel n` of its Zarhin model
`(A^∨)⁴ × A⁴`. Let `L = K(A[2 M²])` be generated over `K' ⊇ K` by a number field `k`.
Then the Faltings height of `A` over `K'`,
computed with a regular top form `m`, is at most `((2 + 3 / (n + 1)) h + C) / 8 + g log |disc k|`.
For `K' = L` and `k = ℚ` the last term is zero. The constant `C = σ (s + 130)` depends only on a
growth scale `σ` and an index `s` such that `σ s` bounds the degree of a field of definition of the
Zarhin model (`HasDefinitionFieldOfSmallDegree`) and `n ≤ σ.dim s`. It can be taken polynomial in
`[K : ℚ]`, for fixed `g` and `n`. -/
theorem AbelianVariety.FiniteMorphismToProj.faltingsHeightLE_absLogHeight_thetaNull
    {A : AbelianVariety K} (f : A.FiniteMorphismToProj)
    (model : f.zarhinModel.periodMatrix.HasDefinitionFieldOfSmallDegree G σ s) (n_le : n ≤ σ.dim s)
    {L : IntermediateField K ℂ} (hL : L = A.torsionField (2 * A.zarhinLevel n ^ 2))
    {K' k : Type} [Field K'] [NumberField K'] [Field k] [NumberField k] [Algebra K K']
    [Algebra K' L] [Algebra k L] [IsScalarTower K K' L]
    (generates : IntermediateField.adjoin K' (Set.range (algebraMap k L)) = ⊤)
    {m : TopFormModel K A.functionField A.dim} (hm : m.Regular) :
    FaltingsHeightLE m (algebraMap K K')
      (((2 + 3 / (n + 1 : ℝ)) *
        absLogHeight (f.zarhinModel.periodMatrix.thetaNull (A.zarhinLevel n)) + σ (s + 130)) / 8 +
        A.dim * Real.log |(discr k : ℝ)|) := by
  -- Up to the discriminant, eight times the Faltings height is at most about `2 h + (log Q) / 2`,
  -- where `Q` is a combination of degrees of isogenies `W → A⁸`. Choose `Q` so that `log Q` is a
  -- small fraction of `h`.
  subst hL
  let M := A.zarhinLevel n
  have four_dvd : 4 ∣ M := four_dvd_largeThetaLevel _
  set h := absLogHeight (f.zarhinModel.periodMatrix.thetaNull M)
  obtain ⟨Q, Q_ne, log_le, mem_span⟩ := f.zarhinModel.exists_mem_span_degree model n_le
  replace log_le : Real.log Q ≤ h / (n + 1) + σ (s + 90) := by
    grw [log_le, absLogHeight_thetaNull_four_le (f.hasAlgebraicModuli.hasRatiosIn M) four_dvd]
  -- These isogenies are defined over `L`, so the comparison of the two heights applies.
  let C := ack 5 (ack 5 (M + 190))
  let H := (2 + 2 / (n + 1 : ℝ)) * h + 3 * C + Real.log Q / 2
  have bound : FaltingsHeightLE m (algebraMap K K')
      (H / (8 : ℕ) + A.dim * Real.log |(discr k : ℝ)|) :=
    faltingsHeightLE_of_isDefinedOver f.hasAlgebraicModuli dvd_rfl f.fieldOfModuli_le
      (f.isDefinedOver_torsionField four_dvd) Q_ne mem_span generates hm
  -- The term `log Q` takes the third `h / (n + 1)`, and the constants fit into `σ (s + 130)`.
  have M_le : M ≤ σ.dim (s + 7) :=
    model.dimAbsorbs.largeThetaLevel_le (σ.add_le_dim model.card_le_dim n_le)
  have C_le : C ≤ σ.dim (s + 22) := model.dimAbsorbs _ _ (model.dimAbsorbs (s + 20) _ (by small))
  have error_le : (3 * C + σ (s + 90) : ℝ) ≤ σ (s + 130) := by small [C_le]
  have total_le : H ≤ (2 + 3 / (n + 1 : ℝ)) * h + σ (s + 130) := by
    linear_combination log_le + error_le + Real.log_natCast_nonneg Q / 2
  exact bound.mono (by grw [total_le, Nat.cast_ofNat])
