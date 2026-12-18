import Lib.Elimination.Derivation.Tangent
import Lib.NumberField.Adelic.Quotient
import Lib.NumberField.Place.TorusLocalHeight

/-!
# The logarithmic tangent norm, and a guide to the folder

This folder is the short tangent theorem (U), step 9 of the overview; it is proved from the Witt
vanishing theorem (step 8). A number field has no derivations, and the theorem gives a substitute.
Let `x` be a point over a number field with heights at most a large `J`, and `ε > 0`. Then any `j`
given coordinates lie on a hypersurface of bounded degree and height at most `ε J / R`, for any `R`
chosen after the degree (`J` is large against it and against the degree and discriminant of the
field), or `x` has `j` independent vectors,
tangent to its small relations, that like derivations on a curve have only simple logarithmic
poles at the primes, and whose log sizes at infinity add up to at most `ε J`. For `x = (a, 1 - a)`
and `j = 1` this gives abc (see `Main`).
The proof is a transcendence argument: an auxiliary polynomial
in Witt coordinates imitates a power of the volume form, its order of vanishing is raised step by
step unless such vectors exist; elimination and one more family of charts give the relation. The
theorem is
`hasBoundedHeightRelation_or_hasShortFamily` in `Main`, whose head outlines the proof. Read `Defs`;
then, in characteristic `p`, `Jet.Taylor`, `Jet.Schwarz`, `Jet.Elimination`, `Parameters`, `Atlas`,
`AuxiliaryPolynomial`, `Extrapolation` (with the first definition of `Hypersurface`); then, over the
number field, `Congruence`, `Box`, `ChartAtPlace`, `Hypersurface`, `Minima`, `Main`.
`OffHypersurfaces` restates the theorem for later steps.

This file says what *short* means (`IsShort`, `HasShortFamily`) and needs only the first entry of
the glossary. Let `k` be a number field (`F` in the other files), `x ∈ k ^ ι`, and write a tangent
vector `u` at `x` as `ξ = u / x`. A derivation `δ` that preserves a discrete valuation ring has
`δ x / x = (ord x) δ π / π + (an integer)` for a uniformiser `π`. So the unit ball of
`logTangentNorm x` at a prime consists of the `c • ord x + η` with `η` integral and `ord c ≥ -1`
(`logTangentNorm_le_iff`); at infinity the norm is the maximum norm. As the poles lie on one line, a
determinant of such vectors has at most a simple pole: this is the source of the truncated counting
function in abc and in Vojta's inequality. The absolute values `w.abs` extend the usual ones of `ℚ`,
averages over places (`placeAverage`) have the weights of the product formula, `w.ord = 0` at
infinity, and `w.valueGroupStep` is `-log |π|` at a prime and `0` at infinity. The norm is also used
in `TangentLifting`, `RootVelocity` and `Foliation`.

## Glossary of the folder, in reading order

* log tangent vector (`Defs`): a tangent vector `u` at `x`, read as `u / x`. It is short of log
  length `L` (`IsShort`) if `u / x` has norm at most `1` at primes and `exp L` at infinity. The
  `u / x` with `u` tangent to the small relations of `x` form `logTangentSpace`.
* jet polynomial (`JetRing`; `Jet`): a polynomial in the coordinates `0, …, m` of Witt vectors over
  a field of characteristic `p`. The coordinate `j` has degree `p ^ j` and plays the part of a
  `j`-th derivative; degrees and orders of vanishing are counted in units of `p ^ m`.
* frame (`Jet.Taylor`): in this folder, a square matrix `Y` whose columns are a basis of tangent
  vectors.
* parameters (`ShortTangentParameters`; `Parameters` has the table): integers that bound dimensions,
  degrees and exponents.
* letters: the bound for heights is `J = B ℓ` in `Main`, `W` from `Congruence` to `Minima` and
  `a h` in `OffHypersurfaces`; the short vectors have total length `ℓ`, there `h / a`. Here `H` is
  mostly the size of the equations `f`, while in `WittVanishing` it bounds heights. The letters `g`
  and `σ` are fixed anew in each file.
* `X = (y, x)` (`Atlas`): the point with one added coordinate `y i` for each equation `f i` of `x`.
  The proof works at `z = (0, x)`, which lies on the graph `y = f(x)`. The shear (`graphShear`, in
  `Jet.Schwarz`) is `(y, x) ↦ (y + f(x), x)`.
* monomial chart (`MonomialChart`; `Atlas`): a substitution `X = c + U ^ e w` with centre `c = 0` or
  `(f(x), 0)`, scale `U` (one number `u` shared by all charts, or `1`), bounded integer exponents
  `e` and new coordinates `w`. Charts and atlases in this folder are those of the Witt vanishing
  theorem (`WittVanishing.Atlas`): polynomials with a common denominator `λ`, the multiplier, and
  not open sets of a scheme.
* tangent atlas (`tangentAtlas`): all monomial charts, on triples of a point, a number `u` and a
  frame.
* auxiliary polynomial (`AuxiliaryPolynomial`; `IsAuxiliary` at each centre): a nonzero jet
  polynomial of degree at most `M` in each vector whose poles in `U` are at most about those of
  `(∏ dX l) ^ M` in every chart with centre `0`.
* vanishing chain, decay (`Extrapolation`): the Witt vector point with valuations that the Witt
  vanishing theorem gives; an element decays if it is tiny at these valuations (`decayGE`). A jet
  point (`JetPoint`) is a chain of the tangent atlas with an auxiliary polynomial.
* standing data, `q` (`Congruence`): `f(x) = 0`, total height small against `W`
  (`IsZeroOfBoundedHeight`); an integer modulus with `log q` of the order of `W`, such that small
  vectors with `df(δ) ≡ 0` (`IsTangentModulo`) are tangent.
* box (`tangentBox`; `Box`): an adelic parallelepiped of pairs of a number `a`, the value for
  `δU / U`, and a tangent vector `δ` at `z`. Along its members `U` and `w` have integral
  derivatives. Poles of `δ / z` are allowed at the polar places (`polarPlaces`), the primes where
  the point has zeros or poles of bounded total order.
* surplus (`Minima`, as in `WittVanishing`): the excess of the average of `log |λ|` over the bound
  `ChartFamily.γ` (`HasLargeMultipliers`). The Witt vanishing theorem needs a large surplus. A basis
  of large minima (`LargeMinimaBasis`) provides it.
* relations: `HasBoundedHeightRelation D H t` asks for a polynomial over the field of degree at most
  `D` with coefficients of height at most `H`. `HasSmallRelation g S t` asks for an integer
  polynomial of degree at most `g` and `ℓ¹`-norm at most `2 ^ g` in `t` and constants from `S`. For
  `S` the numbers of height at most `H`, the first gives the second
  (`TangentVectors.OffHypersurfaces`).
-/

open NumberField IsDedekindDomain Real Module Function

namespace LogTangent

variable {k ι κ : Type*} [Field k] [NumberField k] [Fintype ι] [Fintype κ]

/-! ### The norm -/

variable {x ξ : ι → k} {w : Place k} {ρ : ℝ}

open Classical in
/-- The adelic norm on logarithmic coordinates `ξ = u / x` of tangent vectors at `x`. Its unit ball
at a prime `w` is the lattice `𝓞_w ^ ι + π⁻¹ 𝓞_w • e` for `e = (ord (x l))_l`
(`logTangentNorm_le_iff`); where all `x l` are units or zero, and at infinite places, `e = 0` and it
is the maximum norm. For `x = (π, π ^ 2)` and `w ∤ 2` the ball is given by `ξ₁, ξ₂ ∈ π⁻¹ 𝓞_w` and
`2 ξ₁ - ξ₂ ∈ 𝓞_w`. For `x = (π, π ^ p)` and `w ∣ p` it is `π⁻¹ 𝓞_w × 𝓞_w`, as `p / π` is integral.

The value of an `AdelicNorm` at `ξ` is the largest `|form ξ|_w * exp (-side)` over a list of linear
forms. Here the forms are the coordinates `ξ l` and the minors `e m ξ l - e l ξ m`. A minor kills
`e`, so has the bound `1`. The coordinate `ξ l` can have a pole only if the integer `e l` is a unit
at `w`; then its bound is `|π|⁻¹`, else `1`. Conversely, the minors with such an `e l` say that
`ξ - (ξ l / e l) • e` is integral. -/
noncomputable def logTangentNorm (x : ι → k) : AdelicNorm k (ι → k) (ι ⊕ ι × ι) where
  forms w := .pi (Sum.elim .proj fun q ↦ w.ord (x q.2) • .proj q.1 - w.ord (x q.1) • .proj q.2)
  side w := Sum.elim (fun l ↦ if w.abs (w.ord (x l)) = 1 then w.valueGroupStep else 0) 0
  injective w ξ η eq := funext fun l ↦ congrFun eq (.inl l)
  finite_range := Filter.Eventually.finite_range (b := .pi (Sum.elim .proj fun _ ↦ 0)) <|
    (Place.hasFiniteSupport_ord x).subset fun w ↦ mt (by simp +contextual [funext_iff])
  hasFiniteSupport_side :=
    (Place.hasFiniteSupport_ord x).subset fun w ↦ mt (by simp +contextual [funext_iff])
  side_mem w := by simp [ite_mem]

/-- **The norm as a distance from simple poles.** The vector `ξ` has norm at most `ρ`
at `w` if and only if all coordinates of `ξ - c • ord x` have absolute value at most `ρ` for some
`c` with `|c| ≤ |π|⁻¹ ρ`. Here `valueGroupStep` is `-log |π|` at a prime and `0` at infinity. -/
theorem logTangentNorm_le_iff : logTangentNorm x w ξ ≤ ρ ↔
    ∃ c : k, w.abs c ≤ exp w.valueGroupStep * ρ ∧ ∀ l, w.abs (ξ l - c * w.ord (x l)) ≤ ρ := by
  -- Both sides fail for `ρ < 0`.
  obtain neg | hρ := lt_or_ge ρ 0
  · exact iff_of_false (neg.trans_le (apply_nonneg ..)).not_ge fun ⟨c, le, _⟩ ↦ by
      linarith [w.abs.nonneg c, mul_neg_of_pos_of_neg (exp_pos w.valueGroupStep) neg]
  -- Write out the box: bounds for the coordinates and for the minors with `e = ord x`.
  set e : ι → k := fun l ↦ w.ord (x l)
  have box : logTangentNorm x w ξ ≤ ρ ↔
    (∀ l, w.abs (ξ l) ≤ exp (if w.abs (e l) = 1 then w.valueGroupStep else 0) * ρ) ∧
      ∀ l m, w.abs (e m * ξ l - e l * ξ m) ≤ ρ := by
    simp [AdelicNorm.le_iff _ hρ, logTangentNorm, e]
  refine box.trans ⟨fun ⟨le, parallel⟩ ↦ ?_, fun ⟨c, pole_le, le⟩ ↦ ?_⟩
  · -- Read the pole off at a coordinate of unit order, if there is one.
    by_cases! unit : ∃ j, w.abs (e j) = 1
    · obtain ⟨j, unit⟩ := unit
      have ne : e j ≠ 0 := fun zero ↦ by simp [zero] at unit
      have rest (l) : ξ l - ξ j / e j * e l = (e j * ξ l - e l * ξ j) / e j := by field
      refine ⟨ξ j / e j, by simpa [unit] using le j, fun l ↦ ?_⟩
      rw [rest, map_div₀, unit, div_one]
      exact parallel l j
    · -- Otherwise all coordinates are at most `ρ`, and `c = 0` serves.
      exact ⟨0, by simpa using by positivity, by simpa [unit] using le⟩
  -- Conversely let `ξ` be within `ρ` of the pole `c • e`. At infinity `e` vanishes.
  obtain v | v := w
  · simpa [e, Place.ord, hρ] using le
  have add_le := Place.isNonarchimedean_abs_finite v
  have le_one (l) : (Place.finite v).abs (e l) ≤ 1 := by
    simpa using (Place.finite v).abs.intCast_le_pow_arch _
  refine ⟨fun l ↦ ?_, fun l m ↦ ?_⟩
  · -- The coordinate `ξ l` is the sum of `ξ l - c e l` and `c e l`.
    have sum_le : (Place.finite v).abs (ξ l) ≤ max ρ
      ((Place.finite v).abs (e l) * exp (Place.finite v).valueGroupStep * ρ) := by
      grw [← sub_add_cancel (ξ l) (c * e l), add_le _ _, le, map_mul, pole_le, ← mul_rotate]
    split_ifs with unit
    · -- If `e l` is a unit, both terms are at most `|π|⁻¹ ρ`.
      simpa [unit, le_mul_of_one_le_left, hρ, Place.valueGroupStep_nonneg] using sum_le
    · -- If not, `|e l| ≤ |π|` cancels the pole, and both terms are at most `ρ`.
      grw [sum_le, Place.abs_le_exp_neg_valueGroupStep _ ((le_one l).lt_of_ne unit)]
      simp [← exp_add]
  · -- The pole drops out of the minors.
    have term_le (l m) : (Place.finite v).abs (e m * (ξ l - c * e l)) ≤ ρ := by
      grw [map_mul, le_one, le, one_mul]
    rw [show e m * ξ l - e l * ξ m = e m * (ξ l - c * e l) - e l * (ξ m - c * e m) by ring]
    exact add_le.abs_sub_le (term_le l m) (term_le m l)

/-! ### Bounds by the norm and for the norm -/

/-- The norm is at most the maximum norm: a bound `ρ ≥ 0` for all coordinates bounds it. -/
theorem logTangentNorm_le_of_forall_le (hξ : ∀ l, w.abs (ξ l) ≤ ρ) (hρ : 0 ≤ ρ := by positivity) :
    logTangentNorm x w ξ ≤ ρ :=
  logTangentNorm_le_iff.2 ⟨0, by simpa using by positivity, by simpa⟩

/-- If `x l` has order zero at `w`, then `|ξ l|` is at most the norm of `ξ`. -/
theorem abs_le_logTangentNorm {l : ι} (hl : w.ord (x l) = 0) :
    w.abs (ξ l) ≤ logTangentNorm x w ξ := by
  obtain ⟨c, -, near⟩ := logTangentNorm_le_iff.1 (le_refl (logTangentNorm x w ξ))
  simpa [hl] using near l

/-- If `x l` and `x m` have the same absolute value at a prime, then `|ξ l - ξ m|` is at most the
norm of `ξ`: the poles cancel in the difference. -/
theorem abs_sub_le_logTangentNorm {v : HeightOneSpectrum (𝓞 k)} {l m : ι}
    (eq : (Place.finite v).abs (x l) = (Place.finite v).abs (x m)) :
    (Place.finite v).abs (ξ l - ξ m) ≤ logTangentNorm x (.finite v) ξ := by
  have ord_eq : (Place.finite v).ord (x l) = (Place.finite v).ord (x m) := by
    simpa [Place.log_abs_finite, (Place.valueGroupStep_finite_pos v).ne'] using! congrArg log eq
  obtain ⟨c, -, near⟩ := logTangentNorm_le_iff.1 (le_refl (logTangentNorm x (.finite v) ξ))
  simpa [ord_eq] using (Place.isNonarchimedean_abs_finite v).abs_sub_le (near l) (near m)

/-- Forgetting coordinates does not raise the norm. -/
theorem logTangentNorm_comp_le (j : κ → ι) :
    logTangentNorm (x ∘ j) w (ξ ∘ j) ≤ logTangentNorm x w ξ := by
  obtain ⟨c, pole_le, near⟩ := logTangentNorm_le_iff.1 (le_refl (logTangentNorm x w ξ))
  exact logTangentNorm_le_iff.2 ⟨c, pole_le, fun l ↦ near (j l)⟩

/-- Each coordinate is at most `|π|⁻¹` times the norm: vectors of the lattice have at most simple
poles. -/
theorem abs_le_exp_valueGroupStep_mul_logTangentNorm (l : ι) :
    w.abs (ξ l) ≤ exp w.valueGroupStep * logTangentNorm x w ξ := by
  have side_le : (logTangentNorm x).side w (.inl l) ≤ w.valueGroupStep := by
    simp [logTangentNorm, apply_ite (· ≤ w.valueGroupStep), w.valueGroupStep_nonneg]
  grw [← side_le]
  exact (logTangentNorm x).abs_forms_le (.inl l)

/-- `|ξ l| ≤ exp |log |x l||` times the norm: the pole of `ξ l` is simple and occurs only at a zero
or pole of `x l`. -/
theorem abs_le_exp_abs_log_mul_logTangentNorm (l : ι) :
    w.abs (ξ l) ≤ exp |log (w.abs (x l))| * logTangentNorm x w ξ := by
  obtain step_le | lt := le_or_gt w.valueGroupStep |log (w.abs (x l))|
  · grw [abs_le_exp_valueGroupStep_mul_logTangentNorm (x := x), step_le]
  -- Below a step, `x l` has no zero or pole.
  have order_zero : w.ord (x l) = 0 := by
    simpa using Place.natAbs_ord_lt_of_abs_log_lt (n := 1) (by simpa)
  grw [abs_le_logTangentNorm order_zero, ← one_le_exp (abs_nonneg _), one_mul]

/-- `|ξ l| ≤ exp (∑ m, |log |x m||)` times the norm, a bound that does not depend on `l`. -/
theorem abs_le_exp_torusLocalHeight_mul (l : ι) :
    w.abs (ξ l) ≤ exp (torusLocalHeight x w) * logTangentNorm x w ξ := by
  grw [abs_le_exp_abs_log_mul_logTangentNorm (x := x), abs_log_le_torusLocalHeight]

/-- If `|x l| ≤ 1`, then `|x l ξ l|` is at most the norm: a zero of `x l` cancels the pole of `ξ l`.
-/
theorem abs_mul_le_logTangentNorm {l : ι} (hx : w.abs (x l) ≤ 1) :
    w.abs (x l * ξ l) ≤ logTangentNorm x w ξ := by
  have le_one : w.abs (x l) * exp |log (w.abs (x l))| ≤ 1 := by
    simpa using w.abs_mul_mul_exp_abs_log_div_le (a := 1) (by simp) hx
  grw [map_mul, abs_le_exp_abs_log_mul_logTangentNorm (ξ := ξ), ← mul_assoc, le_one, one_mul]

/-- The logarithms of the operator norms of the linear form `ξ ↦ ξ l` average at most `2 h(x l)`.
(`IsFormOfHeightLE` bounds a linear form on average; `IsShort` bounds a vector at each place.) -/
theorem isFormOfHeightLE_proj (x : ι → k) (l : ι) :
    (logTangentNorm x).IsFormOfHeightLE ⊤ (2 * absLogHeight₁ (x l)) (.proj l) :=
  ⟨_, by fun_prop, (placeAverage_abs_log_abs _).le,
    fun _ _ _ ↦ abs_le_exp_abs_log_mul_logTangentNorm l⟩

/-- The height of a subspace for the maximum norm, that of its Plücker coordinates, exceeds its
height for the logarithmic tangent norm (`AdelicNorm.height`, a substitute for the log covolume of
the unit ball) by at most `n (2 ∑ h(x l) + n)`, `n = card ι`. -/
theorem height_supNorm_le (T : Submodule k (ι → k)) :
    (AdelicNorm.supNorm k ι).height T ≤ (logTangentNorm x).height T +
      Fintype.card ι * (2 * ∑ l, absLogHeight₁ (x l) + Fintype.card ι) := by
  -- Compare the heights along the identity map, which the local heights `μ` of `x` bound.
  set N := logTangentNorm x
  set N' := AdelicNorm.supNorm k ι
  set s := 2 * ∑ l, absLogHeight₁ (x l)
  let μ := torusLocalHeight x
  have hμ : IsEffectiveOfDegreeLE s μ := isEffectiveOfDegreeLE_torusLocalHeight x
  have bounded (w ξ) : N' w ξ ≤ exp (μ w) * N w ξ :=
    (AdelicNorm.supNorm_apply_le_iff w).2 abs_le_exp_torusLocalHeight_mul
  -- Apply the slope inequality to `0 ≤ T` in a space of dimension `n`. Both heights of `0` vanish.
  simpa using N.height_sub_le_of_bounded N' (a := .id) (p := .id) (U := ⊥) (H := T) hμ bot_le
    le_rfl fun w ξ ↦ ⟨0, rfl, by simpa using bounded w ξ⟩

/-! ### Short vectors -/

/-- The tangent vector `u` at `x` is short of log length `L`: `u / x` lies in the unit ball of
`logTangentNorm x` at every prime and has maximum norm at most `exp L` at every infinite place.
Nothing is asked of `u l` where `x l = 0`, since then `u l / x l = 0`. -/
abbrev IsShort (x : ι → k) (L : ℝ) (u : ι → k) : Prop := (logTangentNorm x).IsShort L (u / x)

variable {T T' : Submodule k (ι → k)} {L L' : ℝ}

variable (κ x T L) in
/-- The space `T` of tangent vectors at `x` contains short vectors `u s`, indexed by the finite type
`κ`, whose log lengths add up to at most `L` and whose quotients `u s / x` are linearly independent.
This bounds the product of the first `card κ` successive minima of `T / x` by `exp L`. If `T` is the
whole space, `κ = ι` and no `x l` is zero, the vectors `x l • e l` along the axes are an example,
with `L = 0`; the content lies in spaces `T` cut out by relations, as at `(t, 1 - t)`. Log lengths,
and `L`, may be negative. -/
def HasShortFamily : Prop :=
  ∃ (u : κ → ι → k) (ℓ : κ → ℝ), LinearIndependent k (u · / x) ∧
    (∀ s, u s ∈ T ∧ IsShort x (ℓ s) (u s)) ∧ ∑ s, ℓ s ≤ L

/-- A short family remains one for a larger bound and a larger space. -/
theorem HasShortFamily.mono (h : HasShortFamily κ x T L) (le : L ≤ L') (hT : T ≤ T' := by rfl) :
    HasShortFamily κ x T' L' :=
  have ⟨u, ℓ, independent, short, sum_le⟩ := h
  ⟨u, ℓ, independent, fun s ↦ (short s).imp_left (@hT _), sum_le.trans le⟩

/-- If `T` has a short family of `n` vectors, then `T / x` has a subspace of dimension `n` and
height at most `L + n ^ 2` for the norm `logTangentNorm x`. The proof applies Hadamard's inequality
to the span of the `u s / x`. -/
theorem HasShortFamily.exists_finrank_eq_height_le (h : HasShortFamily κ x T L) :
    ∃ U ≤ T.map (.mulLeft k x⁻¹), finrank k U = Fintype.card κ ∧
      (logTangentNorm x).height U ≤ L + Fintype.card κ ^ 2 := by
  obtain ⟨u, _, independent, short, sum_le⟩ := h
  have mem (s) : u s / x ∈ T.map (.mulLeft k x⁻¹) := ⟨u s, (short s).1, inv_mul_eq_div ..⟩
  refine ⟨_, Submodule.span_le.2 (Set.range_subset_iff.2 mem), finrank_span_eq_card independent, ?_⟩
  grw [AdelicNorm.height_le_sum independent fun s ↦ (short s).2, sum_le]

/-! ### Log tangent spaces -/

variable {F σ : Type} [Field F] [Fintype σ] {g g' : ℕ} {x : σ → F} {S S' : Set F}

variable (g x) in
/-- The log tangent space `T / x`: the vectors `u / x` for `u` in the tangent space `T` at `x` to
its relations of size `g` over the constants `S` (`relationTangentSpace`). It is the space that
`logTangentNorm x` measures. For `x = (t, 1 - t)` with the one relation `x₁ + x₂ = 1` it is the line
through `(1 / t, 1 / (t - 1))`. -/
noncomputable abbrev logTangentSpace (S : Set F := ∅) : Submodule F (σ → F) :=
  (Size.relationTangentSpace g x S).map (.mulLeft F x⁻¹)

/-- More relations leave fewer log tangent vectors. -/
theorem logTangentSpace_anti (le : g' ≤ g) (subset : S' ⊆ S) :
    logTangentSpace g x S ≤ logTangentSpace g' x S' :=
  Submodule.map_mono (Size.relationTangentSpace_anti le subset)

end LogTangent
