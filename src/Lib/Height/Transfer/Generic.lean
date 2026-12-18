import Lib.BDivisor.EffectiveDuality
import Lib.Elimination.Coordinates.Shadow

/-!
# The transfer theorem: from degrees on curves to heights at a point

This file turns an inequality between the degrees of two divisors on the curves of a variety into an
inequality of heights at an algebraic point `y` of it, with an effective constant. The variety has
equations of bounded degree and height, and all functions up to a much larger bound are defined at
the point (`IsGenericAtLevel`). Bounds are the values `𝒮 s = ack 5 s` of a fixed fast-growing
sequence (`Size.𝒮`). Two tuples `S` and `T` of rational functions of bounded degree and height
define maps to projective space, and `[S]`, `[T]` are the pull-backs of a hyperplane.

Suppose that `S` and `T` each have an entry `1`, and that `[T] - [S]` has degree at most zero on
every curve through the generic point.
Then `h(T(y)) ≤ h(S(y)) + 2 h(1, y) + C` (`absLogHeight_le_of_isNonnegOnMovableCurves`). By an
effective duality between curves and divisors, a bounded multiple of `[S] - [T]`, slightly enlarged,
has a section. It need not be defined at `y`, but some nonzero number behaves like its value there
up to a small loss. This number and the product formula compare the heights
(`absLogHeight_le_of_sections_ne_bot`). The theorem is used in `EtaleModel` and `Places` of this
folder.

Reference: Ben Yaacov, Hrushovski, Globally valued function fields: existential closure, 2022, Thm
2.1 and Cor. 2.3.
-/

open Set Submodule Size NumberField Real FunctionField CartierBDivisor

namespace Size

variable {ι κ μ k L : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Field k] [CharZero k] [Field L]
  [Algebra k L] {𝔠 : Finset k} {s : ℕ} {X : AffineModel k L ι 𝔠}
  {z : Specialization L k} {S : κ → L} {T : μ → L} {H : ℝ}

/-- The arithmetic half of the transfer theorem: **an effective divisor has nearly nonnegative
height at a general point**. A function has *level* `s` if it is a root of a nonzero polynomial of
degree and logarithmic height at most `𝒮 s`, a term of the fast-growing sequence, in a transcendence
basis and in constants `𝔠`, whose values have height at most `H ≥ 1`. Let the coordinates and the
nonzero tuples `S` and `T` have level `s`, and let all functions of level `t ≥ s + 800` be defined
at the algebraic point `z`. If `[S] - [T]` has a nonzero section, of any size, then
`h(T(z)) ≤ h(S(z)) + 𝒮 (s + 600) H` for the absolute heights of projective points. -/
theorem absLogHeight_le_of_sections_ne_bot [Algebra.IsAlgebraic ℚ k] (one_le : 1 ≤ H)
    (low : ∀ c ∈ algebraMap k L '' 𝔠, absLogHeight₁ (z c) ≤ H) {t : ℕ}
    (tame : X.IsGenericAtLevel 𝒮 s t z) (level : s + 800 ≤ t)
    (hS : ∀ i, S i ∈ X.smallFunctions 𝒮 s) (hT : ∀ j, T j ∈ X.smallFunctions 𝒮 s) (S_ne : S ≠ 0)
    (T_ne : T ≠ 0) (ne_bot : (hyperplaneDivisor k S - hyperplaneDivisor k T).sections ≠ ⊥) :
    absLogHeight (z ∘ T) ≤ absLogHeight (z ∘ S) + 𝒮 (s + 600) * H := by
  -- Let `f` be the section. At each valuation ring each `f * T j` is at most some `S i`.
  obtain ⟨f, hf, ne⟩ := exists_mem_ne_zero_of_ne_bot ne_bot
  rw [mem_sections_sub_hyperplaneDivisor T_ne] at hf
  have regular (O : ValuationSubring L) (hO : O.IsOver k) (j) :
      ∃ i, O.valuation (f * T j) ≤ O.valuation (S i) :=
    (isValuativelyDominated_of_mem_sections S_ne (hf j) O hO).imp fun _ ↦ (O.valuation_le_iff ..).2
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 T_ne
  -- Read the point over the number field `E` of the values of the functions of level `t`.
  have := (X.finite_smallFunctions (σ := 𝒮) (s := t)).to_subtype
  obtain ⟨E, _, y, eq⟩ := exists_numberField_map_eq_of_isIntegral
    fun g : X.smallFunctions 𝒮 t ↦ Algebra.IsIntegral.isIntegral (R := ℚ) (z g)
  obtain ⟨z', same, defined⟩ := z.exists_map_eq (algebraMap E k)
  replace tame : X.IsGenericAtLevel 𝒮 s t z' :=
    { tame with
      generic g hg := defined g (tame.generic hg) ⟨_, (congrFun eq ⟨g, hg⟩).symm⟩ }
  replace low (c) (hc : c ∈ algebraMap k L '' 𝔠) : absLogHeight₁ (z' c) ≤ H := by
    grw [← low c hc, ← same c (tame.generic.subset (.inl hc)), absLogHeight₁_map]
  suffices absLogHeight (z' ∘ T) ≤ absLogHeight (z' ∘ S) + 𝒮 (s + 600) * H by
    simpa only [Function.comp_def, ← same _ (tame.mem_domain (hS _)),
      ← same _ (tame.mem_domain (hT _)), absLogHeight_map] using this
  -- There `f` has a value `c ≠ 0`, up to a loss `ε` of small average. So `c T(z)` is bounded by
  -- `S(z)`.
  obtain ⟨c, c_ne, ε, ⟨finite, -, ε_le : placeAverage ε ≤ 𝒮 (s + 600) * H⟩, rings⟩ :=
    tame.exists_abs_mul_le one_le (image_subset_iff.2 low) absorbs_ack level ne fun O hO ↦
      (regular O hO j₀).elim fun i le ↦ ⟨_, hT j₀, _, hS i, hj₀, le⟩
  let N (w : Place E) := log (⨆ i, w.abs (z' (S i)))
  have local_le (w : Place E) (j) : w.abs (c * z' (T j)) ≤ exp (N w + ε w) := by
    obtain ⟨V, hV, value_le⟩ := rings w
    obtain ⟨i, le⟩ := regular V hV.isOver j
    have value : w.abs (c * z' (T j)) ≤ exp (ε w) * w.abs (z' (S i)) :=
      value_le _ (hT j) _ (hS i) le
    grw [value, exp_add, ← le_exp_log, ← Finite.le_ciSup _ i, mul_comm]
  have value_ne : (fun j ↦ c * z' (T j)) ≠ 0 :=
    Function.ne_iff.2 ⟨j₀, mul_ne_zero c_ne (tame.map_ne_zero (hT j₀) hj₀)⟩
  calc absLogHeight (z' ∘ T)
    _ = absLogHeight fun j ↦ c * z' (T j) := (absLogHeight_const_mul _ c_ne).symm
    _ ≤ placeAverage fun w ↦ N w + ε w := absLogHeight_le_placeAverage value_ne local_le
    _ ≤ _ := by
      grw [placeAverage_add, ε_le, absLogHeight_eq_placeAverage]
      rfl

variable (S_one : 1 ∈ range S) (T_one : 1 ∈ range T)
  (curves : (hyperplaneDivisor k S - hyperplaneDivisor k T).IsNonnegOnMovableCurves)
  (hS : ∀ i, S i ∈ X.smallFunctions 𝒮 s)
include S_one T_one curves hS

/-- The geometric half of the transfer theorem. Let `S` and `T` each have an entry `1`. Let `S`
have at most `𝒮 (s + 6)` entries, among them the coordinates `X.x` of the variety. Let `T` have at
most the degree of `S`, as a map to projective space, on each curve through the generic point.
Then `e (R + 2) [S] - e R [T]` has a nonzero section, where `[S]`, `[T]` are hyperplane divisors.
Here `𝒮 s` bounds the number of coordinates and constants (`hX`) and the degrees and heights of
equations of `S` (`hS`), and `e = 𝒮 (s + 130)`
exceeds the bound that effective duality asks. The number `R = 𝒮 (s + 50)` is large against the
size of the equations of `S`, so the extra `2 e [S]` adds little. -/
theorem sections_ne_bot_of_isNonnegOnMovableCurves (hX : X.IsSmallModel 𝒮 s)
    (card : Fintype.card κ ≤ 𝒮 (s + 6)) (coords : range X.x ⊆ range S) :
    ((𝒮 (s + 130) * (𝒮 (s + 50) + 2)) • hyperplaneDivisor k S -
      (𝒮 (s + 130) * 𝒮 (s + 50)) • hyperplaneDivisor k T).sections ≠ ⊥ := by
  -- The generators `S` are roots of small polynomials over the free coordinates, so the multiples
  -- of their poles have few sections, and the degree is small. Apply effective duality.
  have absorbs := absorbs_id
  have dim_le : X.n ≤ 𝒮.dim s := by simpa using hX.card_fin_le
  have : HasDimension k L X.n := X.basis.hasDimension X.fg
  have generates : IntermediateField.adjoin k (range S) = ⊤ :=
    eq_top_mono (IntermediateField.adjoin.mono _ _ _ coords) X.adjoin_x
  have small (i) :
      S i ∈ smallPolyRoots (𝒮 (s + 10)) (algebraMap k L '' univ ∪ range X.parameters) :=
    smallPolyRoots_mono (by small) (by grind) (hS i)
  have growth (m : ℕ) : (m • poleDivisor k S).ell ≤ 𝒮 (s + 26) * (m + 1) ^ X.n := by
    obtain ⟨_, le⟩ :=
      finrank_polesLE_le_of_mem_smallPolyRoots generates (by small) small X.basis.1 m
    grw [ell, Submodule.finrank_mono sections_le_polesLE, le, Fintype.card_fin]
  have degree : (poleDivisor k S).volume + (X.n + 2) ≤ 𝒮 (s + 40) := by
    grw [volume_le_factorial_mul growth]
    norm_cast
    small
  -- As `S` and `T` have an entry `1`, their hyperplane divisors are their divisors of poles.
  have same {β : Type} [Fintype β] {p : β → L} (one : 1 ∈ range p) :
      hyperplaneDivisor k p = poleDivisor k p :=
    hyperplaneDivisor_congr (by rw [Option.range_elim, insert_eq_of_mem one])
  rw [same S_one, same T_one] at curves ⊢
  exact effective_duality generates curves degree (Nat.lt_of_add_one_le (by small))

/-- **The transfer theorem: a comparison of degrees on curves gives a comparison of heights.** Let
`S` and `T` be tuples of functions on a variety, each with an entry `1`, that solve equations of
degree and logarithmic height at most `𝒮 s` over a transcendence basis and constants with values of
height at most `H ≥ 1`. Let the coordinates of the variety solve such equations too, and number at
most `𝒮 s` together with the constants. Let `T` have at most the degree of `S`, as a map to
projective space, on each curve through the generic point. Let all functions with the bound
`𝒮 (s + 1000)` be defined at the algebraic point `z`, with coordinates `y`. Then
`h(T(z)) ≤ h(S(z)) + 2 h(1, y) + 𝒮 (s + 771) H`. The shift `771` is not sharp. -/
theorem absLogHeight_le_of_isNonnegOnMovableCurves [Algebra.IsAlgebraic ℚ k]
    (hT : ∀ j, T j ∈ X.smallFunctions 𝒮 s) (one_le : 1 ≤ H)
    (low : ∀ c ∈ algebraMap k L '' 𝔠, absLogHeight₁ (z c) ≤ H)
    (tame : X.IsGenericAtLevel 𝒮 s (s + 1000) z) :
    absLogHeight (z ∘ T) ≤
      absLogHeight (z ∘ S) + 2 * affineAbsLogHeight (z ∘ X.x) + 𝒮 (s + 771) * H := by
  -- Let `v` list the set `U` of entries of `S` and `X.x`. It is short, as small functions are few.
  have absorbs := absorbs_id
  let U := range S ∪ range X.x
  have U_small : U ⊆ X.smallFunctions 𝒮 s :=
    union_subset (range_subset_iff.2 hS) (range_subset_iff.2 tame.x_mem)
  have : Fintype U := (X.finite_smallFunctions.subset U_small).fintype
  have card : Fintype.card U ≤ 𝒮 (s + 6) := by simpa using tame.ncard_le absorbs U_small
  let v : U → L := (↑)
  have small (a) : v a ∈ X.smallFunctions 𝒮 s := U_small a.2
  let a₁ : U := ⟨1, .inl S_one⟩
  obtain ⟨i₀, S_eq⟩ := id S_one
  obtain ⟨j₀, T_eq⟩ := id T_one
  -- As `[S] ≤ [v]`, a section compares the powers of `T` and of `v`, whose value we call `u`.
  set e := 𝒮 (s + 130)
  set R := 𝒮 (s + 50)
  set y := z ∘ X.x
  let u := z ∘ v
  have S_le : hyperplaneDivisor k S ≤ hyperplaneDivisor k v :=
    (hyperplaneDivisor_le_iff (Function.ne_iff.2 ⟨i₀, by simp [S_eq]⟩)).2 fun i ↦
      mem_sections_hyperplaneDivisor (x := v) ⟨_, .inl (mem_range_self i)⟩
  have ne_bot : (hyperplaneDivisor k (v ^ (e * (R + 2))) -
      hyperplaneDivisor k (T ^ (e * R))).sections ≠ ⊥ := by
    rw [hyperplaneDivisor_pow, hyperplaneDivisor_pow]
    exact sections_ne_bot_of_isNonnegOnMovableCurves ⟨a₁, rfl⟩ T_one
      (curves.mono (sub_le_sub_right S_le _)) small tame.toIsSmallModel card
      (subset_union_right.trans_eq Subtype.range_coe.symm)
  have powers : absLogHeight (z ∘ (T ^ (e * R))) ≤
      absLogHeight (z ∘ (v ^ (e * (R + 2)))) + 𝒮 (s + 770) * H :=
    absLogHeight_le_of_sections_ne_bot one_le low (tame.mono (s.le_add_right 170)) (by omega)
      (hS := by simpa only [Pi.pow_apply] using by small) (hT := by simpa using by small)
      (Function.ne_iff.2 ⟨a₁, by simp [v, a₁]⟩) (Function.ne_iff.2 ⟨j₀, by simp [T_eq]⟩) ne_bot
  simp only [Function.comp_def, Pi.pow_apply, tame.map_pow (small _), tame.map_pow (hT _),
    absLogHeight_pow] at powers
  -- As `S` has an entry one, each entry of `u` is one of `z ∘ S` times one of `(1, y)`.
  have u_le := calc absLogHeight u
    _ ≤ absLogHeight fun p : κ × Option ι ↦ z (S p.1) * p.2.elim 1 y := by
      refine absLogHeight_le_of_range_subset ?_
      rintro ⟨_, ⟨i, rfl⟩ | ⟨l, rfl⟩⟩
      · exact .inr ⟨(i, none), by simp [u, v]⟩
      · exact .inr ⟨(i₀, some l), by simp [u, v, y, S_eq]⟩
    _ ≤ absLogHeight (z ∘ S) + affineAbsLogHeight y :=
      (absLogHeight_mul_le ..).trans (add_le_add (absLogHeight_comp_le _ (z ∘ S))
        (absLogHeight_comp_le Prod.snd (Option.elim · 1 y)))
  -- The height of `u` is also at most `R / 2` times `h(1, y) + H`.
  have nonneg := affineAbsLogHeight_nonneg y
  have share : 2 * absLogHeight u ≤ R * (affineAbsLogHeight y + H) := by
    grw [absLogHeight_le_affineAbsLogHeight, affineAbsLogHeight_le_sum,
      ← show 2 * 𝒮 (s + 11) ≤ R by small, Nat.cast_mul, mul_assoc, Nat.cast_ofNat]
    gcongr
    refine sum_absLogHeight₁_le_mul_of_mem_smallPolyRoots absorbs (by small)
      (tame.generic.val_mem_smallPolyRoots <| small ·) (by linarith) ?_
    rintro _ ⟨_, constant | ⟨l, rfl⟩, rfl⟩
    · grw [low _ constant, ← nonneg, zero_add]
    · exact (absLogHeight₁_le_affineAbsLogHeight y _).trans (by linarith)
  -- Add these bounds and cancel `e R ≥ 1`.
  have le_exponent : (1 : ℝ) ≤ e * R := mod_cast one_le_mul (𝒮.one_le _) (𝒮.one_le _)
  have constant : (𝒮 (s + 770) + 1 : ℝ) ≤ 𝒮 (s + 771) := mod_cast 𝒮.strictMono (by omega)
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le le_exponent)
  calc e * R * absLogHeight (z ∘ T)
    _ ≤ e * R * absLogHeight u + e * (2 * absLogHeight u) + 1 * (𝒮 (s + 770) * H) := by
      simpa [add_mul, mul_add, mul_assoc] using! powers
    _ ≤ e * R * (absLogHeight (z ∘ S) + affineAbsLogHeight y) +
      e * (R * (affineAbsLogHeight y + H)) +
        e * R * (𝒮 (s + 770) * H) := by gcongr
    _ = e * R * (absLogHeight (z ∘ S) + 2 * affineAbsLogHeight y + (𝒮 (s + 770) + 1) * H) := by ring
    _ ≤ _ := by grw [constant]

end Size
