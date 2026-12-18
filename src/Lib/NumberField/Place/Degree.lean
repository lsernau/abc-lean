import Lib.NumberField.Prime.CoprimeIntegers
import Lib.NumberField.Place.AbsoluteValue
import Lib.Field.Automorphism.Complex
import Lib.Valuation.AbsoluteValue.Degree
import Lib.Valuation.AbsoluteValue.Real

/-!
# The Arakelov degree of a function of the places

This file turns local bounds into height bounds without fixing a number field. Let `Ω` be a field,
in practice `ℂ` or the algebraic numbers. Its places are the absolute values induced by the
embeddings in `ℂ` and the `p`-adic ones (`IsPlace`). A real function `F` of the place
has *degree at most `a`* (`arithmeticPlaces.DegreeLE`) if for every `b > a` there is `c ≠ 0` in `Ω`
with `F ≤ log |c|` at the finite places and `F ≤ log |c| + b` at the infinite ones. The rules for
such bounds are in `Lib.Valuation.AbsoluteValue.Degree`.

For `Ω` algebraically closed, Minkowski's theorem shows that a finitely supported function of the
places of a number field has degree at most its average, with the weights of the product formula
(`degreeLE_placeAverage`). So the height of a point `x` with algebraic ratios `x i / x j` is
the degree of `log max |x i|` (`hasDegree_log_iSup`).
Conversely, let `F ≥ 0` have degree at most `a` on `ℂ`. The norm of `c`
carries the bound down to a number field, so a finitely
supported function of its places that lies below `F` has average at most `a`
(`DegreeLE.placeAverage_le`). For `F = 0` this is the product formula `0 ≤ a`. It follows that a
point `y ≠ 0` with `log |y i| ≤ F` at all places has height at most the degree of `F`
(`DegreeLE.absLogHeight_le`). This is used for canonical heights on complex tori, for comparisons of
heights and to measure exceptional sets of places (`OutsideFewPlaces`).

Reference: Lang, Fundamentals of Diophantine Geometry, 1983, ch. 10; Bombieri, Gubler, Heights in
Diophantine Geometry, 2006, chs. 1-2.
-/

open NumberField Module Real IsDedekindDomain

/-- If a finitely supported function `f` of the places has positive average, then there are `n ≥ 1`
and `x ≠ 0` with `log |x|_v ≤ n * f v` at every place `v`. This is a form of Minkowski's theorem. -/
theorem NumberField.exists_abs_le_exp_mul {K : Type*} [Field K] [NumberField K] {f : Place K → ℝ}
    (pos : 0 < placeAverage f) (hf : f.HasFiniteSupport := by fun_prop) :
    ∃ n > (0 : ℕ), ∃ x ≠ (0 : K), ∀ v, v.abs x ≤ exp (n * f v) := by
  -- The constant in Minkowski's theorem depends only on the field and on the support `T`.
  let T := Function.support fun v ↦ f (.finite v)
  obtain ⟨n, n_pos, large⟩ :
      ∃ n > (0 : ℕ), truncatedCount T + logDegreeRootDiscr K ≤ n * placeAverage f :=
    ((Filter.eventually_gt_atTop 0).and
      ((tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually_ge_atTop _)).exists
  exact ⟨n, n_pos, exists_ne_zero_abs_le_of_truncatedCount_le (T := T)
    (Place.hasFiniteSupport_iff_comp_finite.1 hf)
    (by simp +contextual [T]) (by simpa using large)⟩

/-- If the images of a complex number `z` under all automorphisms of `ℂ` are bounded, then `z` is
algebraic, since a transcendental number `z` is conjugate to every `z + n`. -/
theorem isAlgebraic_of_forall_norm_le {z : ℂ} {R : ℝ} (le : ∀ φ : ℂ ≃+* ℂ, ‖φ z‖ ≤ R) :
    IsAlgebraic ℚ z := by
  by_contra transcendental
  obtain ⟨n, large⟩ := exists_nat_gt (R + ‖z‖)
  obtain ⟨φ, moves : φ z = z + n⟩ :=
    Transcendental.exists_algEquiv_apply_eq_add transcendental (isAlgebraic_natCast n)
  refine large.not_ge ?_
  calc (n : ℝ) = ‖φ z - z‖ := by simp [moves]
    _ ≤ R + ‖z‖ := norm_sub_le_of_le (le φ) le_rfl

namespace AbsoluteValue

variable {Ω : Type} [Field Ω] {w : AbsoluteValue Ω ℝ} {k : Type*} [Field k]
    [NumberField k] [Algebra k Ω]

/-! ### Archimedean absolute values -/

/-- The restriction of an absolute value to a subfield is archimedean if and only if it is. -/
theorem arch_comp {K : Type*} [Field K] (φ : K →+* Ω) : (w.comp φ.injective).arch = w.arch := by
  unfold arch
  congr 1
  simp [isNonarchimedean_iff_forall_natCast_le_one]

@[simp] theorem arch_place (σ : Ω →+* ℂ) : (place σ).arch = 1 := arch_eq_one (by simp [map_ofNat])

/-- The conjugates over `k` of an absolute value above the place `v` lie above `v`. -/
theorem LiesOver.comp {v : Place k} (below : w.LiesOver v.abs) (g : Gal(Ω/k)) :
    (w.comp (g : Ω →+* Ω).injective).LiesOver v.abs :=
  ⟨ext fun x ↦ (congrArg w (g.commutes x)).trans (below.apply x)⟩

/-- An absolute value that extends the place `v` is archimedean if and only if `v` is infinite. -/
theorem LiesOver.arch_eq {v : Place k} (below : w.LiesOver v.abs) : w.arch = v.arch :=
  (arch_comp (algebraMap k Ω)).symm.trans (congrArg arch below.under_eq)

/-! ### Places -/

/-- The places of a field: the absolute values induced by the embeddings in `ℂ`, and the `p`-adic
ones. On the algebraic numbers they are all the extensions of the usual real and `p`-adic absolute
values of `ℚ`. -/
inductive IsPlace : AbsoluteValue Ω ℝ → Prop
  | infinite (σ : Ω →+* ℂ) : IsPlace (place σ)
  | finite {w : AbsoluteValue Ω ℝ} {p : ℕ} (padic : w.IsPadic p) : IsPlace w

variable (k) in
/-- A complex embedding lies above the infinite place of its restriction. -/
theorem liesOver_place (σ : Ω →+* ℂ) :
    (place σ).LiesOver (Place.infinite (.mk (σ.comp (algebraMap k Ω)))).abs := ⟨rfl⟩

variable (k) in
/-- A place of `Ω` restricts to a place of every number field `k` inside `Ω`. -/
theorem IsPlace.exists_liesOver (hw : w.IsPlace) : ∃ v : Place k, w.LiesOver v.abs := by
  obtain σ | padic := hw
  · exact ⟨_, liesOver_place k σ⟩
  · exact (padic.exists_liesOver k).imp' _ fun _ ↦ And.right

/-- A place above the place `v` of `k` comes from a complex embedding that induces `v`, or else `v`
is finite. -/
theorem IsPlace.exists_eq_place_or_finite (hw : w.IsPlace) {v : Place k}
    (below : w.LiesOver v.abs) :
    (∃ σ : Ω →+* ℂ, w = place σ ∧ v = .infinite (.mk (σ.comp (algebraMap k Ω)))) ∨
      ∃ l, v = .finite l := by
  obtain σ | padic := hw
  · exact .inl ⟨σ, rfl, below.unique (liesOver_place k σ)⟩
  · obtain ⟨l, -, below'⟩ := padic.exists_liesOver k
    exact .inr ⟨l, below.unique below'⟩

variable (Ω) in
/-- If `Ω` embeds in `ℂ`, every place of a number field inside `Ω` extends to a place of `Ω`. -/
theorem _root_.NumberField.Place.exists_isPlace [Nonempty (Ω →+* ℂ)] (v : Place k) :
    ∃ w : AbsoluteValue Ω ℝ, w.IsPlace ∧ w.LiesOver v.abs := by
  obtain ⟨_, φ, rfl⟩ | l := v
  · -- Correct an embedding `ι` of `Ω` by an automorphism of `ℂ`, so that it extends `φ`.
    obtain ⟨ι⟩ := ‹Nonempty (Ω →+* ℂ)›
    obtain ⟨σ, rfl⟩ : ∃ σ : ℂ ≃+* ℂ, σ.toRingHom.comp (ι.comp (algebraMap k Ω)) = φ :=
      Complex.surjective_comp _ φ
    exact ⟨_, .infinite (σ.toRingHom.comp ι), liesOver_place k _⟩
  · -- The valuation of `l` extends to `Ω`.
    obtain ⟨V, comap_eq⟩ := FunctionField.exists_valuation_comap_eq Ω l.realValuation
    have below : V.toAbsoluteValue.LiesOver (Place.finite l).abs :=
      ⟨ext fun x ↦ congr(($comap_eq x : ℝ))⟩
    exact ⟨_, .finite below.isPadic, below⟩

/-- **Conjugacy of places.** Let `Ω` be an algebraic closure of the number field `k`. Two places of
`Ω` above the same place of `k` are conjugate over `k`. -/
theorem IsPlace.exists_algEquiv_apply_eq [Algebra.IsAlgebraic k Ω] [IsAlgClosed Ω]
    {w' : AbsoluteValue Ω ℝ} (hw : w.IsPlace) (hw' : w'.IsPlace) {v : Place k}
    (below : w.LiesOver v.abs) (below' : w'.LiesOver v.abs) :
    ∃ γ : Gal(Ω/k), ∀ a, w (γ a) = w' a := by
  obtain ⟨σ, rfl, rfl⟩ | ⟨l, rfl⟩ := hw.exists_eq_place_or_finite below
  · -- Both places come from complex embeddings, which induce the same place of `k`.
    obtain ⟨σ', rfl, same⟩ | ⟨_, ⟨⟩⟩ := hw'.exists_eq_place_or_finite below'
    have : IsAlgClosure k Ω := ⟨‹_›, ‹_›⟩
    obtain ⟨γ, conj⟩ : ∃ γ : Gal(Ω/k), γ • InfinitePlace.mk σ = .mk σ' :=
      InfinitePlace.exists_smul_eq_of_comap_eq (Place.infinite.inj same)
    exact ⟨γ.symm, fun a ↦ congr($conj a)⟩
  · obtain ⟨γ, conj⟩ := below'.isPadic.exists_algHom_apply_eq k below.isPadic
      fun a ↦ (below'.apply a).trans (below.apply a).symm
    exact ⟨.ofBijective γ (Algebra.IsAlgebraic.algHom_bijective γ), conj⟩

/-- The absolute value of a place of a number field is induced by a complex embedding or is
`p`-adic. -/
theorem _root_.NumberField.Place.isPlace_abs [NumberField Ω] : ∀ v : Place Ω, v.abs.IsPlace
  | .infinite v => v.mk_embedding ▸ .infinite v.embedding
  | .finite l => .finite (Place.isPadic_abs_finite l)

/-- The restriction of a place along an embedding of fields is a place. -/
theorem IsPlace.comp {K : Type} [Field K] (hw : w.IsPlace) (φ : K →+* Ω) :
    (w.comp φ.injective).IsPlace := by
  obtain σ | padic := hw
  · exact .infinite (σ.comp φ)
  · exact .finite (padic.comp φ)

/-! ### The degree -/

/-- The complex and `p`-adic places of `Ω`. The divisor at infinity is `1` at the complex ones. So
a function `F` of these places has degree at most `a` (`arithmeticPlaces.DegreeLE F a`) if for each
`b > a` there is `c ≠ 0` such that `F` is at most `log |c|` at the finite places and at most
`log |c| + b` at the infinite ones. This imitates the degree of an Arakelov divisor. For
`F = log max |y i|` it says that the `y i / c` are algebraic integers whose conjugates have absolute
value at most `exp b`. -/
noncomputable abbrev arithmeticPlaces : PlaceSystem Ω (AbsoluteValue Ω ℝ) where
  IsPlace := IsPlace
  abs w := w
  infinity w := w.arch
  infinity_nonneg _ := Nat.cast_nonneg _

variable {F G : AbsoluteValue Ω ℝ → ℝ} {a b : ℝ}

/-- The function that is `a` at the infinite places and `0` at the finite ones has degree at most
`a`. -/
theorem degreeLE_mul_arch (a : ℝ) :
    arithmeticPlaces.DegreeLE (fun w : AbsoluteValue Ω ℝ ↦ a * w.arch) a := by
  simpa using arithmeticPlaces.degreeLE_log_add (1 : Ω) a

/-- The function `log |c|`, the analogue of a principal divisor, has degree at most `0`. -/
theorem degreeLE_log (c : Ω) : arithmeticPlaces.DegreeLE (fun w ↦ log (w c)) 0 := by
  simpa using arithmeticPlaces.degreeLE_log_add c 0

/-- A bound for the degree pulls back along an embedding of fields. For example, it is preserved
when the places are permuted by an automorphism of `ℂ`. -/
theorem _root_.PlaceSystem.DegreeLE.comp {Ω' H : Type} [Field Ω'] [FunLike H Ω Ω']
    [RingHomClass H Ω Ω'] (hF : arithmeticPlaces.DegreeLE F a) (φ : H) :
    arithmeticPlaces.DegreeLE (fun w ↦ F (w.comp (φ : Ω →+* Ω').injective)) a := by
  intro b lt
  obtain ⟨c, ne, le⟩ := hF b lt
  refine ⟨φ c, by simpa, fun w (hw : w.IsPlace) ↦ ?_⟩
  simpa [arch_comp] using le _ (hw.comp (φ : Ω →+* Ω'))

/-! ### Averages bound degrees -/

section Average

variable [IsAlgClosed Ω]

/-- **The degree is at most the average.** Let `f` be a finitely supported function of the places of
a number field `k`. If `F w ≤ f v` whenever `w` extends `v`, then `F` has degree at most the average
of `f`. -/
theorem degreeLE_placeAverage {f : Place k → ℝ}
    (le : ∀ v w, w.IsPlace → w.LiesOver v.abs → F w ≤ f v)
    (hf : f.HasFiniteSupport := by fun_prop) : arithmeticPlaces.DegreeLE F (placeAverage f) := by
  -- If `b` exceeds the average, a multiple of `b ∞ - f` has a section `x` in `k`.
  refine .of_forall_exists_log_le_mul fun b lt ↦ ?_
  have pos : 0 < placeAverage fun v ↦ b * v.arch - f v := by
    rw [placeAverage_sub]
    simpa
  obtain ⟨n, n_pos, x, ne, x_le : ∀ v, v.abs x ≤ exp (n * (b * v.arch - f v))⟩ :=
    exists_abs_le_exp_mul pos
  refine ⟨n, n_pos, algebraMap k Ω x, fun w (hw : w.IsPlace) ↦ ?_⟩
  obtain ⟨v, below⟩ := hw.exists_liesOver k
  show log (w _) ≤ n * (b * w.arch - F w)
  grw [le v w hw below, below.apply, below.arch_eq, log_le_iff_le_exp (v.abs.pos ne), x_le]

/-- If `F w ≥ f v` whenever `w` extends `v`, then `F` has degree at least the average of `f`. -/
theorem degreeGE_placeAverage {f : Place k → ℝ}
    (le : ∀ v w, w.IsPlace → w.LiesOver v.abs → f v ≤ F w)
    (hf : f.HasFiniteSupport := by fun_prop) :
    arithmeticPlaces.DegreeGE F (placeAverage f) := by
  simpa using degreeLE_placeAverage (f := (-f ·)) fun v w hw below ↦
    neg_le_neg (le v w hw below)

/-- If `F w = f v` whenever `w` extends `v`, then the degree of `F` is exactly the average of
`f`. -/
theorem hasDegree_placeAverage {f : Place k → ℝ} (eq : ∀ ⦃v w⦄, w.LiesOver v.abs → F w = f v)
    (hf : f.HasFiniteSupport := by fun_prop) :
    arithmeticPlaces.HasDegree F (placeAverage f) where
  upper := degreeLE_placeAverage fun _ _ _ below ↦ (eq below).le
  lower := degreeGE_placeAverage fun _ _ _ below ↦ (eq below).ge

variable (Ω) in
/-- A finitely supported function `f` of the places of a number field extends to a function of the
places of `Ω`, constant above each place, whose degree is exactly the average of `f`. -/
theorem exists_hasDegree_placeAverage (f : Place k → ℝ)
    (hf : f.HasFiniteSupport := by fun_prop) : ∃ F : AbsoluteValue Ω ℝ → ℝ,
      arithmeticPlaces.HasDegree F (placeAverage f) ∧
        ∀ ⦃v w⦄, w.LiesOver v.abs → F w = f v :=
  let F (w : AbsoluteValue Ω ℝ) := Function.extend Place.abs f 0 (w.under k)
  have eq ⦃v : Place k⦄ ⦃w : AbsoluteValue Ω ℝ⦄ (below : w.LiesOver v.abs) : F w = f v :=
    (congrArg _ below.under_eq).trans (Place.abs_injective.extend_apply ..)
  ⟨F, hasDegree_placeAverage eq, eq⟩

variable [CharZero Ω]

/-- **The height is a degree.** For a vector `x` with algebraic ratios, the degree of the function
`log max |x i|` is exactly the height of `x`. -/
theorem hasDegree_log_iSup {κ : Type} [Finite κ] {x : κ → Ω}
    (algebraic : ∀ i j, IsIntegral ℚ (x i / x j)) :
    arithmeticPlaces.HasDegree (fun w ↦ log (⨆ i, w (x i))) (absLogHeight x) := by
  -- Write `x = c y` with `y` over a number field. The factor adds `log |c|`, of degree zero.
  obtain ⟨L, _, c, hc, y, rfl⟩ := exists_numberField_eq_mul_coe algebraic
  have average : arithmeticPlaces.HasDegree
      (fun w : AbsoluteValue Ω ℝ ↦ log (⨆ i, w (y i))) (absLogHeight y) := by
    rw [absLogHeight_eq_placeAverage]
    exact hasDegree_placeAverage fun v w below ↦
      congrArg log (iSup_congr fun i ↦ below.apply (y i))
  rw [absLogHeight_const_mul _ hc, absLogHeight_coe]
  obtain rfl | ne := eq_or_ne y 0
  · simpa using average
  · exact ((PlaceSystem.hasDegree_log _ c).add average).congr
      (log_iSup_mul · hc (by simpa [funext_iff] using ne)) (by simp)

/-- For an algebraic number `a`, the degree of the function `log⁺ |a|` is exactly the height of
`a`. -/
theorem hasDegree_posLog {a : Ω} (ha : IsAlgebraic ℚ a) :
    arithmeticPlaces.HasDegree (fun w ↦ log⁺ (w a)) (absLogHeight₁ a) := by
  obtain ⟨L, _, y, eq⟩ := exists_numberField_map_eq_of_isIntegral fun _ : Unit ↦ ha.isIntegral
  rw [congrFun eq (), absLogHeight₁_coe, absLogHeight₁_eq_placeAverage]
  exact hasDegree_placeAverage fun v w below ↦ congrArg log⁺ (below.apply _)

/-- For an algebraic number `a` the function `|log |a||`, the logarithm of `max (|a|, 1 / |a|)`, has
degree at most twice the height of `a`. -/
theorem degreeLE_abs_log {a : Ω} (ha : IsAlgebraic ℚ a) :
    arithmeticPlaces.DegreeLE (fun w ↦ |log (w a)|) (2 * absLogHeight₁ a) := by
  simpa [abs_log_eq_posLog_add_posLog_inv, two_mul] using
    ((hasDegree_posLog ha).add (hasDegree_posLog ha.inv)).upper

/-- For a natural number `N` the function `|log |N||` has degree at most `2 log N`. -/
theorem degreeLE_abs_log_natCast (N : ℕ) :
    arithmeticPlaces.DegreeLE (fun w : AbsoluteValue Ω ℝ ↦ |log (w N)|) (2 * log N) :=
  absLogHeight₁_natCast (K := Ω) N ▸ degreeLE_abs_log (isAlgebraic_natCast N)

end Average

end AbsoluteValue

/-! ### Degrees bound averages -/

namespace PlaceSystem.DegreeLE

open AbsoluteValue MulAction MulSemiringAction

variable {a b : ℝ}

section Orbit

variable {w : AbsoluteValue ℂ ℝ} {F : AbsoluteValue ℂ ℝ → ℝ} (k : Type*) [Field k] [NumberField k]
  [Algebra k ℂ] (hF : arithmeticPlaces.DegreeLE F a) (Γ : Type) [Group Γ] [MulSemiringAction Γ ℂ]
  [Algebra.IsInvariant k ℂ Γ]
include hF

/-- Let the function `F` of the places of `ℂ` have degree at most `a < b`
(`arithmeticPlaces.DegreeLE`), and be bounded below at the conjugates of the usual absolute value.
Then `F ≤ log |c|` at the finite places and `F ≤ log |c| + b` at the infinite ones, for an algebraic
number `c ≠ 0`. -/
theorem exists_isAlgebraic_le_log_add (lt : a < b) {t₀ : ℝ}
    (lower : ∀ σ : ℂ ≃+* ℂ, t₀ ≤ F (place (σ : ℂ →+* ℂ))) :
    ∃ c ≠ 0, IsAlgebraic ℚ c ∧ ∀ w, w.IsPlace → F w ≤ log (w c) + b * w.arch := by
  -- The conjugates of `1 / c` are bounded.
  obtain ⟨c, ne, F_le⟩ := hF b lt
  have bounded (σ : ℂ ≃+* ℂ) : ‖σ c⁻¹‖ ≤ exp (b - t₀) :=
    le_exp_of_log_le (by simpa [le_sub_iff_add_le] using (lower σ).trans (F_le _ (.infinite _)))
  exact ⟨c, ne, IsAlgebraic.inv_iff.1 (isAlgebraic_of_forall_norm_le bounded), F_le⟩

variable (nonneg : 0 ≤ F)
include nonneg

variable {k} in
/-- **The average is at most the degree.** Let the group `Γ` act on `ℂ` with invariants in the
number field `k`, let the function `F ≥ 0` of the places of `ℂ` have degree at most `a`
(`arithmeticPlaces.DegreeLE`), and let `f` be a finitely supported function of the places of `k`.
If each place `v` with `f v > 0` lies below a place on whose orbit `F ≥ f v`,
then the average of `f`, with the weights of the product formula, is at most `a`. -/
theorem placeAverage_le {f : Place k → ℝ} (le : ∀ v, 0 < f v →
    ∃ w : AbsoluteValue ℂ ℝ, w.IsPlace ∧ w.LiesOver v.abs ∧
      ∀ g : Γ, f v ≤ F (w.comp (toRingHom Γ ℂ g).injective))
    (hf : f.HasFiniteSupport := by fun_prop) : placeAverage f ≤ a := by
  -- If `f v ≤ 0`, any place above `v` has the property.
  replace le (v) : ∃ w : AbsoluteValue ℂ ℝ, w.IsPlace ∧ w.LiesOver v.abs ∧
      ∀ g : Γ, f v ≤ F (w.comp (toRingHom Γ ℂ g).injective) := by
    refine (lt_or_ge 0 (f v)).elim (le v) fun nonpos ↦ ?_
    obtain ⟨w, hw, below⟩ := v.exists_isPlace ℂ
    exact ⟨w, hw, below, fun _ ↦ nonpos.trans (nonneg _)⟩
  -- For `b > a` let `F ≤ log |c| + b`, where `c` is algebraic and so has a finite orbit.
  refine le_of_forall_gt_imp_ge_of_dense fun b lt ↦ ?_
  obtain ⟨c, ne, algebraic, F_le⟩ := hF.exists_isAlgebraic_le_log_add lt fun _ ↦ nonneg _
  have := (algebraic.finite_orbit Γ).fintype
  have := (nonempty_orbit (M := Γ) c).to_subtype
  -- The group permutes the `n` members of the orbit, so their product `x` lies in `k`.
  let n := Fintype.card (orbit Γ c)
  have fixed (γ : Γ) : γ • ∏ y : orbit Γ c, y.1 = ∏ y : orbit Γ c, y.1 :=
    Finset.smul_prod'.trans (Equiv.prod_comp (toPerm γ) Subtype.val)
  obtain ⟨x, x_eq⟩ := Algebra.IsInvariant.isInvariant (A := k) _ fixed
  -- We show `f ≤ log |x| / n + b`, which has average `b` by the product formula.
  suffices ∀ v, f v ≤ (n : ℝ)⁻¹ * log (v.abs x) + b * v.arch by
    grw [placeAverage_mono this hf (by fun_prop), placeAverage_add]
    simp
  intro v
  obtain ⟨w, hw, below, f_le⟩ := le v
  -- Each member `y = g • c` of the orbit has `f v ≤ log |y| + b` at `w`. Take the mean.
  have member (y : orbit Γ c) : w y ≠ 0 ∧ f v - b * v.arch ≤ log (w y) := by
    obtain ⟨_, g, rfl⟩ := y
    simpa [smul_eq_zero_iff_eq, ne, arch_comp, below.arch_eq] using
      (f_le g).trans (F_le _ (hw.comp _))
  rw [← sub_le_iff_le_add, le_inv_mul_iff₀ (by positivity), ← nsmul_eq_mul]
  calc n • (f v - b * v.arch) ≤ ∑ y : orbit Γ c, log (w y) :=
        Finset.card_nsmul_le_sum _ _ _ fun y _ ↦ (member y).2
    _ = log (v.abs x) := by
        rw [← below.apply x, x_eq, w.map_prod, log_prod fun y _ ↦ (member y).1]

/-- **Liouville's inequality.** Let the group `Γ` act on `ℂ` with invariants in the number field
`k`, and let the function `F ≥ 0` of the places have degree at most `a`
(`arithmeticPlaces.DegreeLE`). If `F ≥ t` on the orbit of one place, then `t ≤ [k : ℚ] a`. -/
theorem liouville_inequality (hw : w.IsPlace) {t : ℝ}
    (le : ∀ g : Γ, t ≤ F (w.comp (toRingHom Γ ℂ g).injective)) : t ≤ finrank ℚ k * a := by
  -- Take the function that is `max t 0` at the place `v` below `w`, and zero elsewhere.
  classical
  obtain ⟨v, below⟩ := hw.exists_liesOver k
  let f : Place k → ℝ := Pi.single v (max t 0)
  have finite : f.HasFiniteSupport := (Set.finite_singleton v).subset Pi.support_single_subset
  have average : placeAverage f ≤ a := hF.placeAverage_le Γ nonneg fun u pos ↦ by
    obtain rfl : u = v := by_contra fun ne ↦ by simp [f, ne] at pos
    exact ⟨w, hw, below, fun g ↦ by simpa [f] using ⟨le g, nonneg _⟩⟩
  have f_nonneg : 0 ≤ f := Pi.single_nonneg.2 (le_max_right ..)
  grw [← average, ← le_finrank_mul_placeAverage f_nonneg v]
  simp [f]

end Orbit

/-! ### Degrees bound heights -/

variable {Ω : Type} [Field Ω] [Nonempty (Ω →+* ℂ)]

/-- If `Ω` embeds in `ℂ`, its complex and `p`-adic places satisfy the product formula: `a ≥ 0`
whenever the zero function has degree at most `a`. Indeed `a` then bounds the average of the zero
function on the places of `ℚ`. -/
instance : (arithmeticPlaces (Ω := Ω)).HasProductFormula where
  nonneg zero := by
    obtain ⟨ι⟩ := ‹Nonempty (Ω →+* ℂ)›
    simpa using (zero.comp ι).placeAverage_le Gal(ℂ/ℚ) le_rfl (f := fun _ : Place ℚ ↦ 0) (by simp)

variable [CharZero Ω] {F : AbsoluteValue Ω ℝ → ℝ} (hF : arithmeticPlaces.DegreeLE F a) {κ : Type}
  {y : κ → Ω} (le : ∀ w, w.IsPlace → ∀ i, w (y i) ≤ exp (F w))
include hF le

/-- Let `Ω` embed in `ℂ`, and let `y` be a vector over `Ω` with `log |y i| ≤ F` at all places, where
the function `F` of the places has degree at most some number `a`. Then the ratios `y i / y j` are
algebraic. -/
theorem isAlgebraic_div (i j : κ) : IsAlgebraic ℚ (y i / y j) := by
  -- Let `F ≤ log |c| + b` at the complex places. The `y i / c` have bounded conjugates.
  obtain ⟨c, ne, F_le⟩ := hF _ (lt_add_one a)
  obtain ⟨ι⟩ := ‹Nonempty (Ω →+* ℂ)›
  have bounded (i) (σ : Ω →+* ℂ) : ‖σ (y i / c)‖ ≤ exp (a + 1) := by
    simpa [div_le_iff₀', exp_add, exp_log, ne] using
      (le _ (.infinite σ) i).trans (exp_le_exp.2 (F_le _ (.infinite σ)))
  have algebraic (i) : IsAlgebraic ℚ (y i / c) :=
    (isAlgebraic_algHom_iff ι.toRatAlgHom ι.injective).1
      (isAlgebraic_of_forall_norm_le fun σ ↦ bounded i (.comp σ ι))
  simpa [div_eq_mul_inv, mul_assoc, ne] using (algebraic i).mul (algebraic j).inv

/-- **Heights from local bounds.** Let `Ω` be algebraically closed and embed in `ℂ`. If `F` has
degree at most `a` and `y ≠ 0` satisfies `log |y i| ≤ F` at all places, then the projective point
`y` has height at most `a`. -/
theorem absLogHeight_le [IsAlgClosed Ω] [Finite κ] (ne : y ≠ 0) : absLogHeight y ≤ a := by
  -- The height is the degree of `log max |y i|`, which is at most `F`.
  refine (hasDegree_log_iSup fun i j ↦ (hF.isAlgebraic_div le i j).isIntegral).lower.le
    (hF.of_le fun w hw ↦ ?_)
  exact (log_le_iff_le_exp (w.iSup_apply_pos ne)).2 (Real.iSup_le (le w hw) (exp_nonneg _))

end PlaceSystem.DegreeLE
