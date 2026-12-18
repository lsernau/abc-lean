import New.Zeta.HeightUpperBound.Tree.Clip
import New.Zeta.HeightUpperBound.Tree.Step
import New.Zeta.HeightUpperBound.Tree.FourLines
import New.Zeta.HeightUpperBound.Tree.Instability

/-!
# The tree of steps, and what one step misses

The folder `Tree` builds the points of known height from which the upper bound for heights in step
7, Castelnuovo–Severi for primes, is cut out (`HeightUpperBound.Main`); this head has its plan and
words. Weights and the parameter `μ` are measured in the unit `ϖ`.

*What the folder delivers.* Fix growing weights `r ≤ 1 / 2` for `n` steps, and put
`Ψ μ = ∑ T (r / μ) / 2`, where `T` is a chain of tents with peaks at the odd numbers. Let `p` be the
weight `μ` on the digits `j < Ψ μ`. There is a point `x`, the *tree*, of a uniform vector with `m`
coordinates of size about `Q ^ R` such that, up to small errors:
* `x ≤ 𝓘` (`tree_le_one` in `StepHeight`), and the mass `⟪x, 𝓘⟫` is at most `m ∑ r log 2 / 2`, the
  mass of `p` (`Mass`);
* the height is at most `m R ϖ log Q ∑ r² log 2 / 2`, the main term for `p` (`StepHeight`);
* below the level `Ψ` the tree misses nothing of the weight `μ` (`FillsLevel`).

So `x` is near the digit point `ζ_p` (`Rigidity`).

*The construction.* A *step* of weight `r` places `r` times the information points `𝓘` of
`X, X + Y, X - Y, Y`, plus halves of a given point read on `X, Y, X, Y`, at `0, 1, -1, ∞ ∈ ℙ¹`,
takes the fibre at `√-1` of the Harder–Narasimhan filtration and subtracts `2 r 𝓘` (`Step`). The
fibre weighs a digit of `X + √-1 Y` that none of the data singles out, since the digits at `μ` of
the `X + s Y` form a destabilising subbundle if `r / μ` is near `1`, and a pull-back of it
destabilises near the other odd numbers (`OddPullback`). A digit that has the
weight `μ` gains no more: for `r ≥ μ / 2` its halves turn the weights `r, r, r, r` into
`r + μ / 2, r - μ / 2, r - μ / 2, r + μ / 2` at `0, 1, -1, ∞` plus multiples of the plane, and these
are semistable (the *wall*, `Wall`). A *clip* after each step cuts the result off below `𝓘` and
divides the modulus by the prime `Q`. This keeps errors from carries bounded and removes the mass
that steps create besides the digits.

*What a step misses* (`missed_step_le`). Test with `a` on `X + √-1 Y` and `c` on `Y`, where
`a₀ ≥ c₀ ≥ a₁ ≥ ⋯` live on the first `n` digits and a short range of `μ`, and let the old point miss
`M a` and `M c` of the weight `μ`. Then the step misses at most `(1 - T) M a + (1 + T) M c`, up to
an error; if `T = 0`, only `a = c` is allowed. For `a = c` this is `2 M a`, what was missed on `X`
and on `Y`: no digit loses. For `T = 1`, as at `μ = r`, it is `2 M c`: if the old point is full on
the digits `j < h`, the step is full on `j < h + 1` of `X + √-1 Y` and on `j < h` of `Y`. Two such
steps from zero leave `2, 1, 1, 0` full digits on the four leaves. In general the missed mass moves
along the digits like a random walk of drift `T / 2`. The walk runs in sheared coordinates
(`stepCoords`), with a separate count at each leaf. But the counts spread by `O(√n)` only, which is
negligible, and the digit point of a profile that is equal on all leaves does not change under
`GL(𝓞 L)` (`digitFamily_const_comp`). So the result concerns the plain integer vector
(`FillsLevel`).

*Reading order.* Construction: `FamilyFibre`, `Step`, `Clip`, `IsTree` below. Lower bound:
`Instability` (tents, level), `OddPullback` (test bundles), `Wall` (semistability), `FourLines`
(digit points), the second half of this file, `FillsLevel`. Upper bounds: `Mass`, `StepHeight`.

## Glossary

The words of `HeightUpperBound.Main` (family, mass, chart) and the constants `Q, n, R, ϖ` of
`Parameters` are used, and these.
* *lies below* (`LeAlong f x y δ`): `x (E + f D) ∔ y D` is within `δ` of `x E ∔ y D` for independent
  uniform `E`, `D`; so `y D` knows enough of `D` to absorb the shift of `x`.
* *line* (`linearForm`; `line s` in `FourLines` is `X + s Y`): one of the linear forms
  `X, X + Y, X - Y, Y` on pairs of vectors, not a line subbundle. The local notation `line v` below
  and the lines of `Wall` are points of the cone that record such a form. In comments `X` and `Y`
  may be vectors; in the code `X` is the cone.
* *leaf*: an index of a coordinate of the tree; each step doubles their number.
* *missed* (`missed`): `⟪a, ω⟫ - ⟪ζ_ω(U) ∔ y D, ζ_a(U + D)⟫` for the roof `ω` and an independent
  uniform `U`; for functions, `∫ a (ω - y)₊`. The shift by `U` lets different moduli be compared.
-/

open Function Set MeasureTheory Discrete CatZeroCone NumberField ModP ParabolicBundle
  FiltrationCone
open ModP.DigitProfile
open Fintype (card)
open SplittingHoms (intCoordinates)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace HeightUpperBound

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {ι Δ : Type} [Fintype ι]
  [DecidableEq ι] {t : ℕ}

/-! ### The tree -/

variable {S : HeightBoundParameters L} {r : ℕ → ℝ≥0}

section Pairs

variable {κ : Type} (g : (κ → 𝓞 L) ≃ₗ[𝓞 L] κ → 𝓞 L)

/-- The linear map `(X, Y) ↦ (g X, g Y)` on pairs of vectors. -/
abbrev onBoth : (κ ⊕ κ → 𝓞 L) ≃ₗ[𝓞 L] κ ⊕ κ → 𝓞 L :=
  .sumArrowLequivProdArrow .. ≪≫ₗ g.prodCongr g ≪≫ₗ .symm (.sumArrowLequivProdArrow ..)

/-- Embed the integer pairs `Z` in `𝓞 L` and apply `g` to both vectors. A linear form among `X`,
`X ± Y`, `Y` of the result is a function of the same form of `Z`. -/
theorem factorsThrough_linearForm [Finite κ] (Z : Δ → κ ⊕ κ → ℤ) (v) :
    (linearForm v ∘ onBoth g ∘ intCoordinates L _ ∘ Z).FactorsThrough (linearForm v ∘ Z) := by
  let h := g.toAddMonoidHom.comp (intCoordinates L κ).hom.toAddMonoidHom
  have form_eq : ∀ v, linearForm v ∘ onBoth g ∘ intCoordinates L _ ∘ Z = h ∘ linearForm v ∘ Z
    | none | some 0 => rfl
    | some 1 => funext fun d => (h.map_add (linearForm (some 0) (Z d)) (linearForm none (Z d))).symm
    | some 2 => funext fun d => (h.map_sub (linearForm (some 0) (Z d)) (linearForm none (Z d))).symm
  exact form_eq v ▸ .comp_left .rfl h

end Pairs

variable (S r) in
/-- The candidate points of small height: a *tree* of `t` steps is a family obtained from zero by
`t` Harder–Narasimhan steps. The step `s` has the weight `r s` and passes from vectors to pairs
`(X, Y)`, so the coordinates are the leaves of binary trees. After each step the modulus is divided
by `Q` (`clipped`, with an example): the new value at `A` is the projection of `x D ∔ 𝓘(D - A)`, for
an independent uniform `D`, to the points that depend on `A` alone. The result lies nearly below the
information point `𝓘(A)` in the order of families. Two steps lead from zero on `κ` modulo
`Q ^ (l + 2)` to `κ ⊕ κ` modulo `Q ^ (l + 1)` and to `(κ ⊕ κ) ⊕ (κ ⊕ κ)` modulo `Q ^ l`. -/
inductive HeightBoundParameters.IsTree : ℕ → ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {l : ℕ},
    CenteredFamily X (κ → ZMod (S.Q ^ l)) → Prop
  | zero {κ} [Fintype κ] [DecidableEq κ] {l} : IsTree 0 (κ := κ) (l := l) 0
  | succ {t κ} [Fintype κ] [DecidableEq κ] {l x} : IsTree t (κ := κ) (l := l + 1) x →
      IsTree (t + 1) (clipped (S.step (r t) x) (S.Q ^ l))

variable (X S r t) in
/-- For each modulus there are trees of `t` steps with any multiple of `2 ^ t` coordinates. -/
theorem HeightBoundParameters.exists_isTree (l K : ℕ) : ∃ (κ : Type) (_ : Fintype κ)
    (_ : DecidableEq κ) (x : CenteredFamily X (κ → ZMod (S.Q ^ l))),
      card κ = 2 ^ t * K ∧ S.IsTree r t x := by
  induction t generalizing l with
  | zero => exact ⟨Fin K, inferInstance, inferInstance, 0, by simp, .zero⟩
  | succ t ih =>
    obtain ⟨κ, _, _, x, card_eq, tree⟩ := ih (l + 1)
    exact ⟨_, _, _, _, by grind [Fintype.card_sum], tree.succ⟩

variable {q : ℕ} [NeZero q]

variable (S) in
/-- The change of coordinates `(X, Y) ↦ (g X + I g Y, g Y)`, where `I = √-1`. A step evaluates a
filtration on `ℙ¹` at `I`; so if a family is tested in the coordinates `g`, its step is tested in
these (`missed_step_le`). -/
abbrev HeightBoundParameters.stepCoords (g : (ι → 𝓞 L) ≃ₗ[𝓞 L] ι → 𝓞 L) :
    (ι ⊕ ι → 𝓞 L) ≃ₗ[𝓞 L] ι ⊕ ι → 𝓞 L :=
  onBoth g ≪≫ₗ taylorCoordsAt S.I

/-! ### What one step misses

Take `μ` as the unit, so that a step has the weight `x = r / μ`, and let `e` be the odd number
with `|x - e| < 1 / 2`; if there is none, then `T = 0` and `e = x + 1 / 2` (`exists_trade`).
The test bundle for `e` (`le_inner_fibre`) counts the weight of a line up
to `e`. A *trade* regroups the data around `e`: the lines get the weights `max x e` at `0, ∞` and
`min x e` at `± 1`. If `x < e`, add `e - x` times both `X` and `Y` at `0` and at `∞`, which shifts
the fibre by a known multiple of `𝓘`: now `X` has the weight `e` at `0`, and `e - x` times `Y` is
left over there. If `x > e`, the weight `x - e` of the lines at `± 1` is left over. In `ℝ≥0` the
differences are cut off at zero, so both cases are one. A leftover line and the vector on which the
old point is read determine the pair, so this share of the old point is tested with `a`. The shares
sum to `2 |x - e| = 1 - T`. The rest of the four halves, `1 + T`, is tested with `c` only. The wall
enters through the uniform `U` in `missed`: the same data on `U`, with a full old point, have a
known fibre (`fibre_traded`). -/

/-- The linear form `Y, X + Y, X - Y, X` for the marked point `v = 0, 1, -1, ∞`, given by its index
for `linearForm` (`some 0, some 1, some 2, none` stand for `0, 1, -1, ∞` and for `X, X ± Y, Y`). A
step evaluates the given family at `v` on the vector `partner v`, which is `X, Y, X, Y`; that vector
and this form determine the pair `(X, Y)`. -/
abbrev partnerComplement (v : Option (Fin 3)) : Option (Fin 3) :=
  v.elim (some 0) ![none, some 1, some 2]

variable {k x e : ℝ≥0}

omit [DecidableEq ι] in
/-- **Regrouping the weights of a step** (the *trade* of its weight `x` for a weight `e`, later the
nearest odd number). Let `n v` be families on pairs `(X, Y)` with `n 0 = n₁ (X)` and `n ∞ = n₁ (Y)`.
Let `y` be a family on vectors and `y' = onPartner y v` its value at `X, Y, X, Y` for
`v = 0, 1, -1, ∞`; `onAxes a b v` is `a` at `0, ∞` and `b` at `± 1`. At `0`, with `p = e - x`,
`(max x e) n 0 ∔ (p n ∞ ∔ ½ y') = x n 0 ∔ ½ y' ∔ p (n 0 ∔ n ∞)`, and likewise at `∞`; at `± 1`,
`(min x e) n v ∔ ((x - e) n v ∔ ½ y') = x n v ∔ ½ y'`. The differences are cut off at zero. The sum
`∔` is not associative, so this needs a proof. -/
theorem traded_eq {n : Option (Fin 3) → CenteredFamily X (ι ⊕ ι → ZMod q)} {n₁}
    (axes : ∀ v, n (partner v) = onPartner n₁ v) (y v) :
    onAxes (max x e) (min x e) v • n v ∔
        (onAxes (e - x) (x - e) v • n (partnerComplement v) ∔ (2⁻¹ : ℝ≥0) • onPartner y v) =
      x • n v ∔ (2⁻¹ : ℝ≥0) • onPartner y v ∔ onAxes (e - x) 0 v • (n (some 0) ∔ n none) := by
  rw [← add_tsub_eq_max]
  set p := e - x
  -- On pairs of independent variables sums add componentwise.
  have raised : (x + p) • n₁.prod 0 ∔ (p • .prod 0 n₁ ∔ (2⁻¹ : ℝ≥0) • y.prod 0) =
      x • n₁.prod 0 ∔ (2⁻¹ : ℝ≥0) • y.prod 0 ∔ p • (.prod 0 n₁ ∔ n₁.prod 0) := by
    simp [CenteredFamily.smul_prod, CenteredFamily.prod_add_prod, coneAdd_comm (_ • n₁),
      coneAdd_smul_coneAdd_smul]
  -- Pull this back along two lines that are coordinates of the pair.
  have on_axis (v w) (both : Bijective fun Z : ι ⊕ ι → ZMod q =>
      (linearForm (partner v) Z, linearForm (partner w) Z)) :
      (x + p) • n (partner v) ∔ (p • n (partner w) ∔ (2⁻¹ : ℝ≥0) • onPartner y v) =
        x • n (partner v) ∔ (2⁻¹ : ℝ≥0) • onPartner y v ∔ p • (n (partner w) ∔ n (partner v)) := by
    simpa [axes, CenteredFamily.prod, CenteredFamily.comap_comap] using!
      congr(CenteredFamily.comap $raised _ (.of_bijective both))
  fin_cases v
  · -- At `∞` the coordinates are `(Y, X)`.
    exact on_axis none (some 0) (bijective_linearForms 0)
  · -- At `0` they are `(X, Y)`.
    rw [coneAdd_comm (n (some 0))]
    exact on_axis (some 0) none (Prod.swap_bijective.comp (bijective_linearForms 0))
  -- At `± 1` two multiples of `n v` are added to `½ y` one after the other.
  all_goals simp [coneAdd_comm (_ • n _), coneAdd_smul_coneAdd_smul, tsub_add_min]

namespace HeightBoundParameters

variable (g : (ι → 𝓞 L) ≃ₗ[𝓞 L] ι → 𝓞 L) (y : CenteredFamily X (ι → ZMod q))

-- The roof `ω = μ / ϖ`; an independent uniform pair `U` and the pair `V` on which the step lives,
-- both in the coordinates `g`; the digit point `ζ v` of the line `v` of `U`; the point
-- `line v = ζ v ∔ k 𝓘(line v of V)`; the given family `old v` beside a digit point of `U`; and the
-- weights regrouped as in `traded_eq`.
local notation "ω" => roof S
local notation "U" => onBoth g ∘ cubePoint S (ι ⊕ ι) 8
local notation "V" => onBoth g ∘ intCoordinates L _ ∘ leastResidue (q := q)
local notation "ζ" v:max => digitFamily X (fun _ => ω) (linearForm v ∘ U)
local notation "line" v:max =>
  CenteredFamily.prod (ζ v) (k • infoComp X (linearForm v ∘ leastResidue (κ := ι ⊕ ι) (q := q)))
local notation "old" v:max => CenteredFamily.prod (ζ (partner v)) (onPartner y v)
local notation "traded" => fun v => onAxes (max x e) (min x e) v • line v ∔
  (onAxes (e - x) (x - e) v • line (partnerComplement v) ∔ (2⁻¹ : ℝ≥0) • old v)

omit [DecidableEq ι] in
variable (S X) in
/-- The pair `U` has uniform digits in the box of the roof. -/
theorem hasIsometricDigits_onBoth : HasIsometricDigits X S.roofBox U :=
  (S.hasIsometricDigits_cubePoint _ 8 X).linearEquiv_comp _

/-- **The value of the regrouped weights.** Let `U`, `V` be independent uniform pairs, `V` mod `q`
and `U` the shift in `missed`. The weights `traded` are those of `traded_eq` for the sums of a digit
point of `U`, with the weights `ω = μ / ϖ` (`roof`), and a point on `V`: `k 𝓘` for the lines, `y`
for the old point. With `θ = 2 max x e`, the fibre at `√-1` of their Harder–Narasimhan filtration
is the sum of `(θ + 1) ζ_ω(U)` and of the step of `y` of weight `x k` plus `θ k 𝓘`, read on `V`. -/
theorem fibre_traded : S.fibre traded =
    .prod ((2 * max x e + 1) • digitFamily X (fun _ => ω) U)
      (S.step (x * k) y ∔ (2 * max x e * k) • 1) := by
  have chart := S.hasIsometricDigits_onBoth X g
  let f (v) := k • infoComp X (linearForm v ∘ leastResidue (κ := ι ⊕ ι) (q := q))
  -- The fibre is the sum of the fibres on `U` (semistable, `fibre_eq`) and on `V`. On both factors
  -- the lines `0` and `∞` come from one family, and their sum is known.
  have on_U (v) :
      ζ (partner v) = onPartner (digitFamily X (fun _ => ω) (g ∘ S.cubePoint ι 8)) v := by
    rw [onPartner, digitFamily_comap]
    fin_cases v <;> rfl
  have on_V (v) : f (partner v) = onPartner (k • 1) v := by
    -- A vector of residues and its least representative carry the same information.
    rw [onPartner, CenteredFamily.comap_smul, one_comap,
      ← infoComp_comp_of_injective (LatticeBox.boxRep_injective (Pi.basisFun ℤ ι) q)]
    fin_cases v <;> rfl
  have sum_U : ζ (some 0) ∔ ζ none = digitFamily X (fun _ => ω) U := by
    rw [chart.digitFamily_linearForm_coneAdd (fun _ => S.isSupportedIn_roof)
      (Option.some_ne_none 0), Sum.elim_lam_const_lam_const]
  have both := bijective_linearForms (κ := ι) (R := ZMod q) 0
  -- `k 𝓘(Y) ∔ k 𝓘(X) = k 𝓘(Y, X)`, and `(Y, X)` determines the pair.
  have sum_V := calc f (some 0) ∔ f none
    _ = .comap (.prod (k • 1) (k • 1)) _ (.of_bijective both) := by
        simp only [CenteredFamily.prod, CenteredFamily.comap_add, CenteredFamily.comap_comap]
        exact (coneAdd_comm ..).trans congr($(on_V none) ∔ $(on_V (some 0)))
    _ = k • 1 := by
        rw [CenteredFamily.prod_smul_one, CenteredFamily.comap_smul,
          CenteredFamily.comap_one _ both]
  let p := e - x
  let c := onAxes p 0
  have total : ∑ v, c v = 2 * p := by simp [c, Fin.sum_univ_three, two_mul]
  simp only [CenteredFamily.smul_prod, CenteredFamily.prod_add_prod, S.fibre_prod]
  -- Undo the regrouping on each factor.
  congr 1
  · -- On `U` the weights are semistable, of slope `2 x + 1 + 2 p`.
    calc _ = S.fibre fun v =>
            x • ζ v ∔ (2⁻¹ : ℝ≥0) • ζ (partner v) ∔ c v • (ζ (some 0) ∔ ζ none) := by
          simp only [on_U, traded_eq (n := fun v => ζ v) on_U, c, p]
      _ = (2 * max x e + 1) • digitFamily X (fun _ => ω) U := by
          rw [sum_U, fibre_eq chart, total, add_right_comm, ← mul_add, add_tsub_eq_max]
  · -- On `V` they are those of the step of weight `x k`, shifted by multiples of `𝓘`.
    calc _ = S.fibre fun v => x • f v ∔ (2⁻¹ : ℝ≥0) • onPartner y v ∔ (c v * k) • 1 := by
          simp only [mul_smul, ← sum_V, ← traded_eq on_V, c, p, f]
      _ = S.step (x * k) y ∔ (2 * (x * k)) • 1 ∔ (2 * p * k) • 1 := by
          simp only [f, smul_smul]
          rw [S.fibre_coneAdd_smul_one, S.fibre_markedPointFamily, ← Finset.sum_mul, total]
      _ = _ := by
          rw [coneAdd_smul_coneAdd_smul, ← mul_assoc, ← add_mul, ← mul_add, add_tsub_eq_max]

-- The products `B b = ⟪b, ω⟫`, the part `M b` of them that `y` misses, and the pair `W = U + V`.
local notation "B" b:max => profileInner b fun _ => ω
local notation "M" b:max => missed S b y g
local notation "W" => U ∘ Prod.fst + V ∘ Prod.snd

/-- The family `old v` and the digit point of the vector `partner v` of `W` depend on one vector of
`U` and one of `V`, so their product is the one in the definition of `missed`. -/
theorem inner_old (v b) : ⟪old v, digitFamily X b (linearForm (partner v) ∘ W)⟫ = B b - M b := by
  have balanced {R : Type} [AddCommGroup R] := isBalanced_linearForm (κ := ι) (R := R) (partner v)
  rw [missed, missedMass, sub_sub_cancel,
    ← CenteredFamily.inner_comap _ _ _ (balanced.prodMap balanced)]
  simp only [CenteredFamily.prod, CenteredFamily.comap_add, CenteredFamily.comap_comap,
    digitFamily_comap]
  fin_cases v <;> rfl

variable {a c : ι → DigitProfile} (ha : ∀ i, (a i).IsSupportedIn S.roofBox)
  (low : ∀ i j μ, a i j μ ≠ 0 → S.roof j μ ≤ k)
include ha

-- The digit point of `a` on `X + s Y` and `c` on `Y`, for `(X, Y) = W`.
local notation "z" s:max => digitFamily X (Sum.elim a c) (taylorCoordsAt s ∘ W)

/-- Let `c ≤ a` live in the box of the roof `ω`. Let `z s` be the digit point of `a` on `X + s Y`,
`c` on `Y` (on `Y`, `X` for `s = ∞`), where `(X, Y) = U + V`. Let `old v` be the sum of `ζ_ω` on
the vector `partner v` of `U` and of `y` on that of `V`. Then `⟪old v, z s⟫` is at least
`B c - M c`, where `B c = ⟪c, ω⟫` and `M c` is the part of it that `y` misses (`missed`). -/
theorem le_inner_old (c_le : c ≤ a) (v s) : B c - M c ≤ ⟪old v, z s⟫ := by
  have chart := (S.hasIsometricDigits_onBoth X g).add V
  have hc (i) := (ha i).of_le (c_le i)
  -- Read any second line `w` with the zero family; the two lines determine the pair.
  obtain ⟨w, ne⟩ := exists_ne (partner v)
  calc _ = ⟪0, digitFamily X c (linearForm w ∘ W)⟫ +
          ⟪old v, digitFamily X c (linearForm (partner v) ∘ W)⟫ := by simp [← inner_old g y v]
    _ ≤ ⟪0 ∔ old v, digitFamily X (Sum.elim c c) (taylorCoordsAt s ∘ W)⟫ :=
        chart.inner_add_inner_le_taylorCoordsAt hc ne ..
    _ ≤ _ := by
        -- Raise the profile on `X + s Y` from `c` to `a`.
        rw [zero_coneAdd]
        exact (chart.linearEquiv_comp _).inner_digitFamily_mono (Sum.rec ha hc)
          (by simpa using c_le) _

omit ha in
/-- The point `line v` absorbs the line `v` of `W = U + V` in the roof, cut off at `k`. -/
theorem absorbsDigits_line (v) : AbsorbsDigits (ω ⊓ k • 1) (linearForm v ∘ W) (line v) := by
  have chart := S.hasIsometricDigits_onBoth X g
  have on_U : AbsorbsDigits (ω ⊓ k • 1) (linearForm v ∘ U) (ζ v) :=
    chart.linearForm_comp.absorbsDigits S.isSupportedIn_roof fun _ _ => min_le_left ..
  simpa only [map_comp_add] using! on_U.prod
    (absorbsDigits_infoComp (fun _ _ => min_le_right ..) (factorsThrough_linearForm g _ v))

include low

/-- **Beside a second line the old point is tested with the larger profile**, as two lines determine
the pair. Let `c ≤ a` live in the box of the roof `ω = μ / ϖ`, where `ω ≤ k`. Let `line w` be the
sum of `ζ_ω` on the linear form `w` of `U` and `k 𝓘` on that of `V`, and let `w` differ from the
vector `partner v` that `old v` reads. Then `B c + (B a - M a) ≤ ⟪line w ∔ old v, z s⟫`, with
`old v`, `z s`, `B b = ⟪b, ω⟫` and the missed part `M b` as in `le_inner_old`. -/
theorem le_inner_line_coneAdd_old (c_le : c ≤ a) {w} (v s) (ne : w ≠ partner v) :
    B c + (B a - M a) ≤ ⟪line w ∔ old v, z s⟫ := by
  have chart := S.hasIsometricDigits_onBoth X g
  have hω := S.isSupportedIn_roof
  -- Let `P b` be the product with the digit point of `a` and `b`; the claim is about `P c`. The two
  -- lines of `U` add up to `ζ_ω(U)`. So `B a + B b - P b` is a missed mass `N b`; it grows with
  -- `b`.
  let T := taylorCoordsAt (κ := ι) s
  let P (b) := ⟪line w ∔ old v, digitFamily X (Sum.elim a b) (T ∘ W)⟫
  let y' := k • infoComp X (linearForm w ∘ leastResidue) ∔ onPartner y v
  let N (b) := missedMass ω (Sum.elim a b) (T ∘ U) (T ∘ V) y'
  have lines : line w ∔ old v = .prod (digitFamily X (fun _ => ω) U) y' := by
    rw [CenteredFamily.prod_add_prod, chart.digitFamily_linearForm_coneAdd (fun _ => hω) ne,
      Sum.elim_lam_const_lam_const]
  have unseen (b) : N b = B a + B b - P b := by
    simp [N, P, lines, missedMass_comp, profileInner]
  have lowered : N c ≤ N a :=
    (chart.linearEquiv_comp T).missedMass_mono (Sum.rec ha ha) hω (by simpa using c_le)
  -- With `a` on both vectors, the line misses nothing and the old point misses `M a`.
  have on_line := calc B a
    _ = profileInner a fun _ => ω ⊓ k • 1 := (profileInner_roof_inf low le_rfl).symm
    _ ≤ ⟪line w, digitFamily X a (linearForm w ∘ W)⟫ :=
        (chart.add V).linearForm_comp.profileInner_le_inner ha (absorbsDigits_line g w)
  have both := calc B a + (B a - M a)
    _ ≤ ⟪line w, digitFamily X a (linearForm w ∘ W)⟫ +
          ⟪old v, digitFamily X a (linearForm (partner v) ∘ W)⟫ := by grw [inner_old, ← on_line]
    _ ≤ P a := (chart.add V).inner_add_inner_le_taylorCoordsAt ha ne ..
  have equal_weights : N a ≤ M a := by linarith [unseen a]
  calc B c + (B a - M a) ≤ B c + (B a - N c) := by grw [lowered, equal_weights]
    _ = P c := by linarith [unseen c]

variable (interlaced : ∀ i, Interlaced (a i) (c i))
include interlaced

/-- **What the regrouped weights miss.** Let `a j ≥ c j ≥ a (j + 1)` (`Interlaced`) live in the box
of the roof `ω = μ / ϖ`, where `ω ≤ k`. Trade the weight `x` for `e` (`traded_eq`), which is odd
unless `a = c`; let `T = 1 - 2 |x - e| ≥ 0` and `θ = 2 max x e`. Tested with `a` on `X + √-1 Y` and
`c` on `Y`, for `(X, Y)` the pair `V` shifted by the independent `U` (`missedMass`), the step of `y`
of weight `x k` plus `θ k 𝓘` misses at most `(1 - T) M a + (1 + T) M c` of the weight `(θ + 1) ω`,
where `M b` is what `y` misses of `ω` when tested with `b` (`missed`). -/
theorem missedMass_traded_le {T : ℝ≥0} (sum_eq : 2 * |(x : ℝ) - e| + T = 1)
    {m : ℕ} (odd : a ≠ c → e = 2 * m + 1) :
    missedMass ((2 * max x e + 1) • ω) (Sum.elim a c) (taylorCoordsAt S.I ∘ U)
      (taylorCoordsAt S.I ∘ V) (S.step (x * k) y ∔ (2 * max x e * k) • 1) ≤
        (1 - T) * M a + (1 + T) * M c := by
  -- The test is the destabilising subbundle with the fibres `z s`. The product in the missed mass
  -- is that of `z √-1` with the fibre of the traded weights.
  suffices (2 * max x e + 1 : ℝ≥0) * (B a + B c) - ((1 - T) * M a + (1 + T) * M c) ≤
      ⟪z S.I, S.fibre traded⟫ by
    rwa [missedMass_comp, ← Pi.smul_def, digitFamily_smul, ← fibre_traded g y,
      profileInner_smul_right, sub_le_comm, inner_comm,
      show B (Sum.elim a c) = B a + B c from Fintype.sum_sum_type _]
  have c_le (i) := (interlaced i).le
  -- The weights `p`, `p'` left over at `0, ∞` and at `± 1` fill the gap between `x` and `e`.
  set p := e - x
  set p' := x - e
  have gap : max x e = min x e + p' + p := by
    rw [add_comm _ p', tsub_add_min, add_tsub_eq_max]
  rify at gap
  replace sum_eq : (2 * (p' + p) + T : ℝ) = 1 := by
    linarith [max_sub_min_eq_abs' (x : ℝ) e]
  -- Of the half of `old v`, the part `τ v` is added to a line and the part `σ v` stays alone.
  let τ := onAxes p p'
  let σ (v) := onAxes p' p v + T / 2
  have half (v) : τ v + σ v = 2⁻¹ := by
    rify
    fin_cases v <;> simp [τ, σ] <;> linarith
  -- The first part sees `B c + (B a - M a)` of `z s` and the second `B c - M c`; the sum is `β v`.
  let β (v) : ℝ := τ v * (B c + (B a - M a)) + σ v * (B c - M c)
  have sees (v) (s : 𝓞 L) := calc β v
    _ ≤ ⟪z s, τ v • (line (partnerComplement v) ∔ old v)⟫ + ⟪z s, σ v • old v⟫ := by
        simp only [CatZeroCone.inner_smul_left, inner_comm (z s)]
        grw [← le_inner_line_coneAdd_old g y ha low c_le v s (by decide +revert),
          ← le_inner_old g y ha c_le]
    _ ≤ ⟪z s, τ v • line (partnerComplement v) ∔ (2⁻¹ : ℝ≥0) • old v⟫ := by
        grw [inner_add_inner_le, smul_coneAdd, coneAdd_smul_coneAdd_smul, half]
  -- The test bundle for `e = 2 m + 1` sees `w v B c + β v` at `v`, where `w v` is the weight of the
  -- line, and gains a multiple of `B a - B c` (`le_inner_fibre`).
  let w := onAxes (max x e) (min x e)
  calc _ = ∑ v, (w v * B c + β v) + (2 * min x e + 1) * (B a - B c) := by
        -- The sums are `∑ w = 2 max x e + 2 min x e`, `∑ τ = 1 - T` and `∑ σ = 1 + T`.
        simp [w, β, τ, σ, Fin.sum_univ_three, gap, eq_sub_of_add_eq' sum_eq]
        ring
    _ = ∑ v, (w v * B c + β v) + (∑ v, min (w v) (2 * m + 1) - (4 * m + 1)) * (B a - B c) := by
        -- Cut at the odd number `e`, the weights are `e` at `0, ∞` and `min x e` at `± 1`.
        obtain rfl | ne := eq_or_ne a c
        · simp
        · simp [w, Fin.sum_univ_three, odd ne, -mul_eq_mul_right_iff]
          ring
    _ ≤ ⟪z S.I, S.fibre traded⟫ := le_inner_fibre ((S.hasIsometricDigits_onBoth X g).add V) ha low
          interlaced m w (absorbsDigits_line g) sees

omit low in
/-- **What one step misses.** Let `a j ≥ c j ≥ a (j + 1)` live in the box of the roof `ω`, where
`ω ≤ k ≤ (1 + ε) ω`, and let `a = c` if `T = tent x` vanishes. Write `M` for what `y` misses of `ω`
(`missed`). The step of weight `x k`, clipped and tested with `a` on `g X + I g Y` and `c` on `g Y`,
misses at most `(1 - T) M a + (1 + T) M c`, plus the share `(2 x + 1) ε` of all that is tested. -/
theorem missed_step_le {ε : ℝ≥0}
    (near : ∀ i j μ, a i j μ ≠ 0 → k ∈ Icc (ω j μ) ((1 + ε) * ω j μ))
    (stable : tent x = 0 → a = c) (q' : ℕ) [NeZero q'] :
    S.missed (Sum.elim a c) (clipped (S.step (x * k) y) q') (S.stepCoords g) ≤
      (1 - tent x) * M a + (1 + tent x) * M c + (2 * x + 1) * (ε * B (Sum.elim a c)) := by
  -- Trade the weights. Let `y'` be the step, and `N v y` what `y` misses of the weight `v`.
  set b := Sum.elim a c
  obtain ⟨m, e, sum_eq, odd⟩ := exists_trade x
  let T := taylorCoordsAt (κ := ι) (.some S.I)
  have chart := (S.hasIsometricDigits_onBoth X g).linearEquiv_comp T
  have hb : ∀ i, (b i).IsSupportedIn _ := Sum.rec ha fun i => (ha i).of_le (interlaced i).le
  let θ := 2 * max x e
  let y' := S.step (x * k) y
  let N (v y) := missedMass (X := X) v b (T ∘ U) (T ∘ V) y
  have tested : N ((θ + 1) • ω) (y' ∔ (θ * k) • 1) ≤ (1 - tent x) * M a + (1 + tent x) * M c :=
    missedMass_traded_le g y ha (near · · · · |>.1) interlaced sum_eq (odd ∘ mt stable)
  have θ_le : (θ : ℝ) ≤ 2 * x + 1 := by
    -- As `2 |x - e| ≤ 1`, both `x` and `e` are at most `x + 1 / 2`.
    rify [θ]
    grind [(tent x).coe_nonneg]
  -- Undo the clip, then add `θ k 𝓘` to the step and `θ ω` to the weight.
  calc _ ≤ N ω y' := missed_clipped_le hb (S.stepCoords g)
    _ ≤ N ((θ + 1) • ω) (y' ∔ (θ * k) • 1) + θ * (ε * B b) :=
        chart.missedMass_le_add_smul_one hb S.isSupportedIn_roof <| Sum.rec near fun i j μ ne =>
          near i j μ (ne_bot_of_le_ne_bot ne ((interlaced i).le j μ))
    _ ≤ _ := by
        grw [tested, θ_le]
        exact mul_nonneg ε.2 (profileInner_nonneg ..)

end HeightBoundParameters

end HeightUpperBound
