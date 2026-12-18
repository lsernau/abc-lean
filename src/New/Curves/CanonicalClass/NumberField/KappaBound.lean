import Lib.Elimination.Derivation.SmallRelations
import Lib.Height.Transfer.Places
import Lib.Field.Adjoin
import New.Curves.CanonicalClass.NumberField.BelowKappa
import New.Curves.CanonicalClass.Frame.Existence
import New.Curves.CanonicalClass.NumberField.LocalBound

/-!
# The canonical class inequality over a number field, for substitutes of `ω²`

This is the main file of `NumberField`: it carries the canonical class inequality from `ℂ(t)`
(`FunctionField.KappaBound`) to a number field `F`, and `Main` applies it to stable models. Write a
curve of genus `g ≥ 2` over `F` as a cover of the line, defined over `F` (`IsDefinedOver`), whose
numbers `b i` are *moduli*, invariants like `j` (`Cover.Exists`). **Main result**
(`canonical_class_inequality_of_isSmall`): for each `ε > 0` there is `A`, depending only on `ε` and
on bounds for `g + [F : ℚ]` and for the sizes of the cover (`IsSmall`) and of the equations of the
moduli, which `Cover.Exists` bounds in terms of `g`, with
  `a ≤ (1 + ε) M + ε A`, where `M = ((2 g - 2) log |D_F| + ∑ τ_l log N l) / [F : ℚ]`
is the *main term* (`kappaBound`) and `τ_l` is a weight of the nodes at `l` (`reductionWeight`). The
theorem holds for each real `a` *below `κ`* (`NumberField.BelowKappa`) at a level that is high
enough for `ε`. One is `d₂ - d₁`, which stands for `ω²` (it is not Arakelov's intersection number),
with degrees averaged over the places and `L^(2/n)` norms at infinity
(`isBelowKappa_detDegree_sub`).

Idea: on a *Freiman copy*, a family over `ℂ(t)` with the same small equations, `κ = ω²` is at most a
sum of local Kodaira–Spencer bounds formed from `db/dt`. Over `F̄` arithmetic derivations imitate
`db/dt`, and their local bounds add up to at most the main term, apart from errors at infinity and
at small primes. The height transfer theorem joins the two, up to a small part of the heights of the
`b i` (`IsBelowKappa.le_kappaBound_add`). A share of these heights is itself below `κ`, so they are
linear in the main term (`absLogHeight₁_le`), and the error is small.
-/

open Module Set Curve NumberField Size AbsoluteValue GeometricField IntermediateField
open Real (log exp)
open scoped Real
open NodalModel (reductionWeight)

namespace CanonicalClass

variable {F : Type} [Field F] [NumberField F] {C₀ : SmoothCurve F}

variable (C₀) in
/-- The main term `((2 g - 2) log |D_F| + ∑ τ_l log N l) / [F : ℚ]` of the bound for `ω²`. Here
`τ_l` is the invariant `reductionWeight` of the nodes at `l`, which is zero at the good primes. It
imitates the number `(2 g - 2) (2 q - 2 + s)` of a family with `s` singular fibres over a base of
genus `q`. -/
noncomputable def kappaBound : ℝ :=
  (2 * C₀.genus - 2) * log (rootDiscr F) + primeAverage (reductionWeight C₀)

/-- **The main term bounds the average of the local terms.** The terms
`(2 g - 2) (log p - (log p) / e) + τ_l (log p) / e` of the primes `l ∣ p`, of ramification index
`e`, are nonnegative, almost all zero, and their average is at most the main term. -/
theorem isEffectiveOfDegreeLE_kappaTerm (hg : 2 ≤ C₀.genus) :
    IsEffectiveOfDegreeLE (kappaBound C₀) (kappaTerm C₀) := by
  -- Add the weights of the nodes to `2 g - 2` times the terms of Dedekind's bound.
  have dedekind := isEffectiveOfDegreeLE_valueGroupStep_under_sub F ℚ
  have nodes : IsEffectiveOfDegreeLE (primeAverage (reductionWeight C₀))
      (Place.divisorSize (reductionWeight C₀)) :=
    ⟨Place.hasFiniteSupport_divisorSize (hasFiniteSupport_reductionWeight hg),
      Place.divisorSize_nonneg (reductionWeight_nonneg hg), placeAverage_divisorSize.le⟩
  have nonneg : (0 : ℝ) ≤ 2 * C₀.genus - 2 := two_mul_sub_two_nonneg hg
  exact ((dedekind.const_mul nonneg).add nodes).mono (by simp [kappaBound])

/-- The main term is nonnegative, as its local terms are. -/
theorem kappaBound_nonneg (hg : 2 ≤ C₀.genus) : 0 ≤ kappaBound C₀ :=
  have ⟨_, nonneg, le⟩ := isEffectiveOfDegreeLE_kappaTerm hg
  (placeAverage_nonneg nonneg).trans le

namespace BranchedCover

variable {k K τ : Type} [Field k] [Field K] [Algebra F k] [Algebra k K]
  {N : ℕ} {C : BranchedCover k K N C₀.genus} {s : ℕ}

/-! ### The local terms

Places of `k = F̄` are called `w`, and places of the field of a copy `v`. Sizes of formulas are
terms `𝒮 s` of a fast growing sequence (glossary in `Cover.Defs`). In
`C.IsCloseFreimanCopy C' s t ε G w v` the set `G` pairs the constants of `C` with those of `C'`, the
formulas have size `𝒮 s`, and fractions of size `𝒮 t` have the same absolute values at `w` and `v`
up to `exp ε`. `arithmeticPlaces.DegreeLE β a` says that the *degree* of `β`, its average over the
places `w`, is at most `a`.

The cover is defined over `F` (`IsDefinedOver`): `x` comes from the curve over `F`, and `Gal(k/F)`
permutes the `b i`. Further, `w.LiesOver l.abs` says that `w` extends the absolute value of the
place `l` of `F`. The number `w.arch` is `1` if `w` is archimedean and `0` otherwise, and the type
`τ` indexes the vectors `u a`. -/

variable [Algebra C₀.field K] [IsAlgClosure F k] [IsAlgClosed k] [CharZero k] [IsFunctionField k K]
  (rational : C.IsDefinedOver F C₀.field)
include rational

/-- **The term of a place of `F` bounds the local term of `ω²` on a nearby family.** Let the cover
`C` over `k = F̄` come from the curve `C₀` over `F` (`rational`), let `w` be a place of `k` above
the place `l` of `F`, and `v` a place of `Ω = ℂ(t)^alg`. Let `C'` over `Ω` be given by the formulas
of `C`, of size `𝒮 s` for the fast growing sequence `𝒮`, in the constants that `G ⊆ k × Ω` pairs
with those of `C`; fractions of size `𝒮 (s + 1300)` have the same absolute values at `w` and `v` up
to the factor `exp ε` (`IsCloseFreimanCopy`). Let the vectors `u a`, `a : τ`, imitate `db/dt`, with
slopes `(u a i - u a j) / (b i - b j)` at most `exp Λ` at infinity (`IsSmallVelocityFamily`), where
`Λ ≥ 0`, and let `G` pair `u a i` with `u' a i`. Then the contribution of `v` to the bound for `ω²`
of `C'` formed from the `u' a` (`localTerm`) is at most the contribution of `l` to the bound for
`C₀` (`kappaTerm`) plus `𝒮 (s + 30) ε`, and plus `𝒮 (s + 30) Λ` if `w` is archimedean. The numerals
are not sharp. Only above a prime `p > 𝒮 s` is the term of `l` used (`localTerm_le_kappaTerm`).
Above a smaller prime the slopes are at most `p ≤ exp ε`, and at infinity at most `exp Λ`, so the
errors alone pay. -/
theorem IsCloseFreimanCopy.localTerm_le_kappaTerm_add [Finite τ] {K' : Type} [Field K']
    [Algebra Ω K'] [IsFunctionField Ω K'] {C' : BranchedCover Ω K' N C₀.genus} {G ε w}
    {v : GeometricField.Place} (close : C.IsCloseFreimanCopy C' s (s + 1300) ε G w v.abs)
    (hw : w.IsPlace) {l : NumberField.Place F}
    (below : w.LiesOver l.abs) {u : τ → Fin (N + 2) → k} {u' : τ → Fin (N + 2) → Ω} {Λ : ℝ}
    (frame : IsSmallVelocityFamily Λ C.b u) (hΛ : 0 ≤ Λ) (pair : ∀ a i, (u a i, u' a i) ∈ G) :
    C'.localTerm u' v.abs ≤ kappaTerm C₀ l + 𝒮 (s + 30) * (ε + Λ * w.arch) := by
  -- It is enough that the slopes are at most `exp γ`, `γ = ε + Λ w.arch`. For then they are at most
  -- `exp (ε + γ)` on the copy, and this gives a local bound with the term `4 χ (ε + γ) ≤ 8 χ γ`.
  have ε_pos := close.pos
  set χ : ℝ := 2 * C₀.genus - 2
  have hχ : 0 ≤ χ := two_mul_sub_two_nonneg C.two_le
  set γ := ε + Λ * w.arch
  have ε_le : ε ≤ γ := le_add_of_nonneg_right (by positivity)
  have of_slope_le (le : ∀ a q, w (slope C.b (u a) q) ≤ exp γ) :
      C'.localTerm u' v.abs ≤ kappaTerm C₀ l + 𝒮 (s + 30) * γ := by
    have on_copy (a q) : v.abs (slope C'.b (u' a) q) ≤ exp (ε + γ) := by
      grw [close.le ((close.sameFraction_slope (pair a) q).of_le (by omega)), le, ← Real.exp_add]
    have nonneg : 0 ≤ ε + γ := by linarith
    obtain ⟨B, eq : B.term = χ * (3 * (ε + γ) + (ε + γ))⟩ :=
      exists_localKodairaSpencerBound_of_slope_le
        (mem_rankOneErrors v.isNonarchimedean nonneg on_copy) nonneg v.isNonarchimedean
        (v.abs_natCast C'.tame.out) on_copy
    calc _ ≤ 0 + 8 * χ * γ := by
          grw [localTerm_le B, eq, ε_le]
          exact le_of_eq (by ring)
      _ ≤ _ := by
        gcongr
        · exact (isEffectiveOfDegreeLE_kappaTerm C.two_le).nonneg l
        · grw [show χ ≤ 2 * C₀.genus from sub_le_self _ zero_le_two]
          small [close.genus_le]
  obtain ⟨σ, rfl, rfl⟩ | ⟨l, rfl⟩ := hw.exists_eq_place_or_finite below
  · -- At infinity the slopes are at most `exp Λ`.
    exact of_slope_le fun a q ↦ (frame.infinite σ a q).trans (by simp [γ, ε_pos.le])
  have padic : w.IsPadic l.p := below.isPadic
  obtain small | large := le_or_gt l.p (𝒮 s)
  · -- If `p` is small, `|p| = 1 / p` is close to one, so the slopes are at most `p ≤ exp ε`.
    refine of_slope_le fun a q ↦ ((frame.finite padic).slope_le a q).trans ?_
    simpa [γ, padic.apply_prime, below.arch_eq] using
      (close.natCast_le (m := l.p) (by small)).2
  -- Otherwise `p` exceeds two and the degree of the cover. bounds pass to the copy.
  have two : w 2 = 1 := padic.apply_two_eq_one_of_ne_two ((𝒮.two_le s).trans_lt large).ne'
  have tame : w (finrank k⟮C.x⟯ K).factorial = 1 := padic.apply_natCast_eq_one_iff.2
    (padic.prime.dvd_factorial.not.2 (close.finrank_le.trans_lt large).not_ge)
  obtain ⟨M, stable⟩ := C'.exists_isStable v.isNonarchimedean (v.abs_natCast C'.tame.out)
  have le_term (B : C.LocalKodairaSpencerBound u w) :
      C'.localTerm u' v.abs - 𝒮 (s + 30) * ε ≤ B.term := by
    obtain ⟨B', -, le : B'.term ≤ B.term + 𝒮 (s + 30) * ε⟩ :=
      close.exists_localKodairaSpencerBound pair stable B
    grw [sub_le_iff_le_add, localTerm_le B', le]
  -- Hence so do the infima, and the local term of `C` is at most the term of `l`.
  have : Nonempty (C.LocalKodairaSpencerBound u w) :=
    nonempty_localKodairaSpencerBound below.isNonarchimedean tame
  have passes : C'.localTerm u' v.abs - 𝒮 (s + 30) * ε ≤ C.localTerm u w := le_ciInf le_term
  simpa [γ, below.arch_eq] using
    passes.trans (localTerm_le_kappaTerm frame below rational two tame)

/-! ### The transfer

The scale `𝒮` grows at least like a tower of exponentials. Shifts of the index, such as `s + 100`,
only count steps of elimination. A bound like `𝒮 (𝒮 (s + 1430)) ≤ H` is the constant above which the
height transfer theorem applies. An error like `H / 𝒮 s` gives the `ε` of the head: the hypotheses
on the cover at level `s` persist at higher levels, where `Main` again has its numbers below `κ`, so
`1 / 𝒮 s` can be made small, at the price of a larger constant. -/

variable (small : C.IsSmall s) (hs : C₀.genus + finrank ℚ F ≤ 𝒮 s)
include small hs

/-- **The canonical class inequality, up to the heights of the branch values.** Let `C` be defined
over `F` (`IsDefinedOver`). Let `𝒮 s` bound
`g + [F : ℚ]` and the degrees and logarithmic heights of the polynomials that give `C` in terms of
the `b i` (`IsSmall`). Let `H ≥ 𝒮 (𝒮 (s + 1430))` bound the heights `h(b i)`. Let `a` be an average
of local terms that are at most, up to the errors allowed in `IsBelowKappa`, the local terms of
`κ = ω²` on each family over `ℂ(t)` with the same equations. Then `a` exceeds the main term
`((2 g - 2) log |D_F| + ∑ τ_l log N l) / [F : ℚ]` (`kappaBound`; `τ_l` is the weight
`reductionWeight` of the nodes at the prime `l`) by at most `H / 𝒮 (s + 135)`. -/
theorem IsBelowKappa.le_kappaBound_add {a H : ℝ} (ha : C.IsBelowKappa s a)
    (large : 𝒮 (𝒮 (s + 1430)) ≤ H) (low : ∀ i, absLogHeight₁ (C.b i) ≤ H) :
    a ≤ kappaBound C₀ + H / 𝒮 (s + 135) := by
  -- Both `a` and the main term are degrees of local terms. Transfer their difference to a family
  -- over `ℂ(t)`, where both sides are compared with `κ`. The offsets of `s` are those of the
  -- lemmas used: `139` for the degree of `ℚ(b)`, `179` for the velocities, `1400` for the transfer.
  -- As `Gal(k/F)` permutes the `b i`, the field `ℚ(b)` has small degree. Take a small velocity
  -- family `u` whose `Λ` is a small part of `H`, the unit of all errors.
  have : Algebra.IsAlgebraic ℚ k := .trans ℚ F k
  have one_le : 1 ≤ H := (𝒮.one_le_cast _).trans large
  have nonneg : 0 ≤ H := zero_le_one.trans one_le
  have card := small.card_branch
  have level : s + 179 ≤ 𝒮 (s + 1430) := 𝒮.strictMono.le_apply.trans' (by omega)
  have degree_le := calc finrank ℚ (adjoin ℚ (range C.b))
    _ ≤ finrank ℚ F * (N + 2) ^ (N + 2) := by
        simpa using finrank_adjoin_range_le_mul_pow_self ℚ rational.galois_stable
    _ ≤ 𝒮 (s + 139) := by small [absorbs_id, le_add_self.trans hs, card]
  let Λ := H / 𝒮 (s + 139)
  obtain ⟨u, tangent : relationTangentSpace (𝒮 (s + 179)) C.b ≤ .span k (range u),
      frame : IsSmallVelocityFamily Λ C.b u,
      height_u : ∀ j i, absLogHeight₁ (u j i) ≤ 𝒮 (s + 179) * H⟩ :=
    exists_isSmallVelocityFamily (s := s + 139) (card := by small) degree_le
      (large.trans' (mod_cast 𝒮.mono level)) low
  -- Let `α` be the local terms of `a`, and `β` those of the main term. Let `η` be the loss at
  -- infinity and by log-distances.
  obtain ⟨α, hα : arithmeticPlaces.DegreeGE α a, below⟩ := ha
  -- The `β w` is `kappaTerm C₀ l` for the place `l` of `F` below `w` (`β_eq`).
  obtain ⟨finite, -, average_le⟩ := isEffectiveOfDegreeLE_kappaTerm C.two_le
  obtain ⟨β, hβ, β_eq⟩ := exists_hasDegree_placeAverage k (kappaTerm C₀)
  replace hβ : arithmeticPlaces.DegreeLE β (kappaBound C₀) := hβ.upper.trans_le average_le
  let η (w : AbsoluteValue k ℝ) := 𝒮 (s + 130) * Λ * w.arch + C.logDistanceSum w / 𝒮 (s + 139)
  -- The differences `b i - b j` have heights of the order of `H`.
  have distances : arithmeticPlaces.DegreeLE C.logDistanceSum (𝒮 (s + 22) * H) :=
    degreeLE_sum_abs_log (t := s + 10) (by small) (S := range C.b)
      (fun _ ↦ sub_mem_smallPolyRoots (mem_smallPolyRoots_of_mem ⟨_, rfl⟩)
        (mem_smallPolyRoots_of_mem ⟨_, rfl⟩))
      one_le (forall_mem_range.2 low)
  have hη : arithmeticPlaces.DegreeLE η (𝒮 (s + 130) * Λ + 𝒮 (s + 22) * Λ) := by
    simpa only [mul_div_assoc] using
      (degreeLE_mul_arch _).add (distances.div_const (𝒮 (s + 139)))
  -- It suffices that `α - β - η` has small degree, for its degree is at least `a` minus the bounds
  -- for `β` and `η`.
  suffices transfer : arithmeticPlaces.DegreeLE (fun w ↦ α w - β w - η w) Λ by
    calc a ≤ kappaBound C₀ + (𝒮 (s + 130) + 𝒮 (s + 22) + 1) * Λ := by
          linear_combination ((hα.sub hβ).sub hη).le transfer
      _ ≤ kappaBound C₀ + H / 𝒮 (s + 135) := by
        grw [𝒮.mul_div_le (a := s + 135) nonneg (by small) (by omega)]
  -- Apply the transfer theorem between places to `y = (b, u)`, of heights at most `𝒮 (s + 179) H`.
  let y := Sum.elim C.b u.uncurry
  have few : Fintype.card (Fin (N + 2) ⊕ Fin (N + 2) × Fin (N + 2)) ≤ 𝒮 (s + 100) := by small
  have le_mul : H ≤ 𝒮 (s + 179) * H := le_mul_of_one_le_left nonneg (𝒮.one_le_cast _)
  have low_y : ∀ j, absLogHeight₁ (y j) ≤ 𝒮 (s + 179) * H
    | .inl i => (low i).trans le_mul
    | .inr q => height_u q.1 q.2
  have le_Λ := calc 𝒮 (s + 179) * H / 𝒮 (s + 1400)
    _ ≤ H / 𝒮 (s + 179) := by grw [mul_div_assoc, 𝒮.mul_div_le nonneg le_rfl (by omega)]
    _ ≤ Λ := div_le_div_of_nonneg_left nonneg (𝒮.cast_pos _) (by small)
  refine (arakelovDegreeLE_of_degreeLE (by small) (large.trans le_mul) low_y ?_).trans_le le_Λ
  -- It asks, for numbers `y' = (b', u')` over `ℂ(t)` with the same equations, for a function of
  -- degree at most zero that lies nearly above `α - β - η` at close places.
  intro y' (alike : SameSmallRelationsAt 𝒮 (pairs y y') (s + 1400))
  show ∃ χ, (places ℂ).DegreeLE χ 0 ∧ ∀ w, w.IsPlace → ∀ v ε,
    IsClose (s + 1400) ε (pairs y y') w v.abs → α w - β w - η w ≤ χ v + 𝒮 (s + 1400) * ε
  -- The `y'` carry a copy `C'` of `C`, as the `b i` are among the `y j`.
  obtain ⟨E, mem, model⟩ := small.model
  obtain ⟨K', _, _, _, C', copy : IsFreimanCopy (s + 100) (s + 1400) (pairs y y') C C'⟩ :=
    C.exists_isFreimanCopy ⟨E, smallPolysOver_mono (by small) subset_rfl mem, model⟩ (by simp [y])
      alike ((ncard_range_le_card _).trans few)
  -- The `u' j` span the tangent space at `b'`, which contains `db'/dt`.
  let u' (j i) := y' (.inr (j, i))
  have pair (j i) : (u j i, u' j i) ∈ pairs y y' := ⟨.inr (j, i), rfl⟩
  have tangent' : relationTangentSpace (𝒮 (s + 179)) C'.b ≤ .span Ω (range u') :=
    (alike.of_le (by omega)).relationTangentSpace_le_span tangent
      (by small) (by small) copy.b_mem pair
  have velocity : derivation ℂ gen ∘ C'.b ∈ Submodule.span Ω (range u') :=
    tangent' ((derivation ℂ gen).comp_mem_relationTangentSpace (by simp) C'.b)
  -- So the local term `φ` of the `u' j` has degree at least `κ`. By assumption
  -- some `ψ` nearly above `α` at close places (`le_ψ`) has degree at most `κ`.
  let φ (v : GeometricField.Place) := C'.localTerm u' v.abs
  have hφ : (places ℂ).DegreeGE φ (kappaDegree C'.x) := degreeGE_localTerm velocity
  obtain ⟨ψ, hψ : (places ℂ).DegreeLE ψ (kappaDegree C'.x), le_ψ⟩ := below copy
  have difference : (places ℂ).DegreeLE (fun v ↦ ψ v - φ v) 0 := by simpa using hψ.sub hφ
  -- Take `χ = ψ - φ`. At close places `φ` lies nearly below `β`, and `ψ` nearly above `α`.
  refine ⟨fun v ↦ ψ v - φ v, difference, fun w hw v ε close ↦ ?_⟩
  replace close : C.IsCloseFreimanCopy C' (s + 100) (s + 1400) ε _ w v.abs := { copy, close with }
  obtain ⟨l, above⟩ := hw.exists_liesOver F
  have upper : φ v ≤ β w + 𝒮 (s + 130) * (ε + Λ * w.arch) := by
    rw [β_eq above]
    exact close.localTerm_le_kappaTerm_add rational hw above frame (by positivity) pair
  have lower : α w ≤ ψ v + 𝒮 (s + 900) * ε + C.logDistanceSum w / 𝒮 (s + 139) := le_ψ hw close
  calc α w - β w - η w
    _ ≤ ψ v - φ v + (𝒮 (s + 130) + 𝒮 (s + 900)) * ε := by linear_combination upper + lower
    _ ≤ ψ v - φ v + 𝒮 (s + 1400) * ε := by
      gcongr
      · exact close.pos.le
      · small

/-! ### Covers that are branched over moduli -/

variable (moduli : range C.b ⊆ moduliOfSize k C.x (𝒮 s))
include moduli

/-- **The moduli have height linear in the main term** (Parshin's remark). Let `𝒮 s` bound
`g + [F : ℚ]` and the size of the formulas that give the curve in terms of its numbers `b i`. Let
these be invariants of the curve, like `j`, with equations of the same size (`moduli`). Then the
absolute logarithmic height of each `b i` is at most `2 m M + A`, for `m = 𝒮 (s + 20)`, the main
term `M = kappaBound C₀` and `A = 𝒮 (𝒮 (s + 1430))`. For let `h` be the largest height. On families
`h / m ≤ ω²`, so `h / m ≤ M + ε (A + h)` for a number `ε` with `m ε ≤ 1 / 2`
(`IsBelowKappa.le_kappaBound_add`). -/
theorem absLogHeight₁_le (i) :
    absLogHeight₁ (C.b i) ≤ 2 * 𝒮 (s + 20) * kappaBound C₀ + 𝒮 (𝒮 (s + 1430)) := by
  -- Let `h` be the largest height. Apply the inequality to a share `h / m`, with `H = A + h`.
  have : Algebra.IsAlgebraic ℚ k := .trans ℚ F k
  obtain ⟨j, largest⟩ := Finite.exists_max fun i ↦ absLogHeight₁ (C.b i)
  set h := absLogHeight₁ (C.b j)
  set A : ℝ := ↑(𝒮 (𝒮 (s + 1430)))
  have h_nonneg : 0 ≤ h := absLogHeight₁_nonneg _
  let m : ℝ := 𝒮 (s + 20)
  have below : C.IsBelowKappa s (h / m) :=
    isBelowKappa_absLogHeight₁ (le_self_add.trans hs) (moduli ⟨j, rfl⟩)
  have share : h / m ≤ kappaBound C₀ + (A + h) / 𝒮 (s + 135) :=
    below.le_kappaBound_add rational small hs (large := by linarith)
      (low := fun i ↦ (largest i).trans (le_add_of_nonneg_left (by positivity)))
  -- The share absorbs the error.
  have half := calc m * ((A + h) / 𝒮 (s + 135))
    _ ≤ (A + h) / m := 𝒮.mul_div_le (by positivity) le_rfl (by omega)
    _ ≤ (A + h) / 2 := by grw [← show 2 ≤ m from Nat.ofNat_le_cast.2 (𝒮.two_le _)]
  rw [div_le_iff₀' (𝒮.cast_pos _)] at share
  linarith [largest i]

/-- **The canonical class inequality.** Let `C` be defined over `F` (`IsDefinedOver`). Let `𝒮 s`
bound `g + [F : ℚ]` and the size of the formulas of `C` over the `b i` (`IsSmall`), which are
invariants of the curve (`moduli`). Let `a`, in use `d₂ - d₁`, be place by place nearly at most
`κ = ω²` of each family over `ℂ(t)` with the same small equations (`IsBelowKappa`). Then
`a ≤ M + (M + 𝒮 (𝒮 (s + 1430))) / n` for the main term
`M = ((2 g - 2) log |D_F| + ∑ τ_l log N l) / [F : ℚ]` and each `n` with `0 < n ≤ 𝒮 s`. -/
theorem canonical_class_inequality_of_isSmall {a : ℝ} (ha : C.IsBelowKappa s a)
    {n : ℕ} (pos : 0 < n) (le : n ≤ 𝒮 s) :
    a ≤ kappaBound C₀ + (kappaBound C₀ + 𝒮 (𝒮 (s + 1430))) / n := by
  -- The heights of the `b i` are at most `H = c M + A ≤ c (M + A)`, and `c n ≤ 𝒮 (s + 135)`.
  have nonneg := kappaBound_nonneg C.two_le
  let c : ℝ := 2 * 𝒮 (s + 20)
  let A : ℝ := 𝒮 (𝒮 (s + 1430))
  have one_le : 1 ≤ c := by linarith [𝒮.one_le_cast (s + 20)]
  have room : c * n ≤ 𝒮 (s + 135) := by small [le]
  calc a ≤ kappaBound C₀ + (c * kappaBound C₀ + A) / 𝒮 (s + 135) :=
        ha.le_kappaBound_add rational small hs (le_add_of_nonneg_left (by positivity))
          (absLogHeight₁_le rational small hs moduli)
    _ ≤ kappaBound C₀ + (c * kappaBound C₀ + c * A) / (c * n) := by
      gcongr
      exact le_mul_of_one_le_left (by positivity) one_le
    _ = _ := by rw [← mul_add, mul_div_mul_left _ _ (by positivity)]

end BranchedCover

end CanonicalClass
