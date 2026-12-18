import Lib.NumberField.Place.Degree
import Lib.NumberField.Place.LocalError
import New.Curves.CanonicalClass.NodeValue.Scheme
import New.Curves.CanonicalClass.NumberField.ReductionWeight
import New.Curves.CanonicalClass.Frame.Defs
import New.Curves.CanonicalClass.Cover.Basic
import New.Curves.CanonicalClass.LogTangent

/-!
# Local Kodaira–Spencer bounds above a prime

This file computes what one prime contributes to the upper bound for `ω²` of a curve of genus
`g ≥ 2` over a number field `F`; `NumberField.KappaBound` adds up the contributions. Write the curve
as a cover of the line, defined over `F`, with branch values in a Galois stable set of `b i ∈ F̄`
(`IsDefinedOver`); fix a place `v` above a prime `l ∣ p` with uniformiser `π`, and put
`step = -log |π|`. Let the `u a` be a small velocity family (`IsSmallVelocityFamily`): Galois
equivariant log tangent vectors at `b` whose slopes have size at most `p` and the rank-one error
`δ = 0`, like simple poles. Let their Kodaira–Spencer classes be at most `exp β` on each integral
quadratic differential, or `exp (β + r)` times its value near one of some nodes `X Y = π ^ m`, with
`r = α step`, `0 < α ≤ 1`. This is a *local Kodaira–Spencer bound*, or *local bound*
(`LocalKodairaSpencerBound`), with the term `(2 g - 2) β + 3 r ∑ α / m`.

**Main result** (`localTerm_le_kappaTerm`): if `p` exceeds two and the degree of the cover, the
infimum of the terms of all local bounds is at most `(2 g - 2) (log p - step) + τ_l step`
(`kappaTerm`), where `τ_l` is the weight `reductionWeight`. Idea: `p` times a class is defined over
`F` and has size at most one on integral forms. On those that vanish at the nodes of the special
fibre it has size below one, so `π` divides it. Take `β = log p - r`; the best `α` gives the formula
for `τ_l`.
-/

open AlgebraicGeometry IntermediateField IsLocalRing Module Set Curve NumberField IsDedekindDomain
  Size
open Real (log exp)
open NodalModel (IsModel fibreWeight reductionWeight)

namespace CanonicalClass

variable {F : Type} [Field F] [NumberField F] {C₀ : SmoothCurve F}

variable (C₀) in
/-- The term of a place of `F` in the bound for `ω²`. At a prime `l ∣ p` of ramification index `e`,
with `step = (log p) / e`, it is `(2 g - 2) (log p - step) + τ_l step`, where `τ_l` is the weight
`reductionWeight` of the nodes. It is zero at infinity and at the unramified primes of good
reduction. -/
noncomputable def kappaTerm (v : NumberField.Place F) : ℝ :=
  (2 * C₀.genus - 2) * ((v.under ℚ).valueGroupStep - v.valueGroupStep) +
    v.divisorSize (reductionWeight C₀)

namespace BranchedCover

/-! Below, `C₀` is the curve over `F`, of genus `g`, `C` its presentation as a cover over `k = F̄`,
by a map `x` that is defined over `F` and with a Galois stable set of `b i` (`rational`), and `f` a
nodal model at `l`, with the generic fibre `i`. The type `τ` indexes the vectors `u a`; it is not
the weight `τ_l`. A geometric node `q : Node f _` has the thickness `q.1.2`. -/

variable {k K τ : Type} [Field k] [Field K] [Algebra F k] [Algebra k K] [Algebra C₀.field K]
  [IsAlgClosure F k] [IsAlgClosed k] [CharZero k] [IsFunctionField k K]
  {N : ℕ} {C : BranchedCover k K N C₀.genus} {u : τ → Fin (N + 2) → k} {Λ : ℝ}
      {l : HeightOneSpectrum (𝓞 F)}
  {v : AbsoluteValue k ℝ} (frame : IsSmallVelocityFamily Λ C.b u)
  (hv : v.LiesOver (Place.finite l).abs)
  (rational : C.IsDefinedOver F C₀.field) {𝒳 : Scheme.{0}} {i : C₀.X ⟶ 𝒳}
  {f : 𝒳 ⟶ Spec (.of l.valuationRing)}
include frame hv rational

variable (two : v 2 = 1) (tame : v (finrank k⟮C.x⟯ K).factorial = 1) (model : IsModel C₀ f i)
include two tame model

/-- **The Kodaira–Spencer pairings are small away from the nodes.** Let the cover be defined over
`F`, let `|2| = |(deg x)!| = 1`, and let `f` be a nodal model at `l ∣ p` with uniformiser `π`. There
is a stable model `M` at `v` whose nodes come from distinct geometric nodes `X Y = π ^ m` of `f`,
each with a pair of points of depth `m step / 2` (`IsDeepPair`), such that, for each integral
quadratic differential `η`, `|⟨u a, η⟩| ≤ p |π|`, or `|⟨u a, η⟩| ≤ p |η (Q)|` for a point `Q` of one
of the pairs. The proof takes the points `X = Y = ±π ^ (m / 2)` in the middle of the annulus above
the node; the statement keeps only their depths. The last three arguments of `BoundedByDeepPairs`
are the logarithms of `p |π|` and of `p`, and these depths. The nodes and their thicknesses come
from `f`, which is defined over `F`. Depths and values are read on `M`, as local bounds require. -/
theorem exists_boundedByDeepPairs : ∃ (M : Model (v.valuationSubring hv.isNonarchimedean) K)
    (y : M.nodes → Node f (maximalIdeal _)), M.IsStable ∅ ∧ y.Injective ∧
      M.BoundedByDeepPairs C.x (branchPairing C.x C.b ∘ u)
        (log l.p - (Place.finite l).valueGroupStep) (log l.p)
        fun q ↦ (y q).1.2 * (Place.finite l).valueGroupStep / 2 := by
  -- Apply the criterion `CanonicalClass.exists_boundedByDeepPairs` to the pairings times `p`.
  have nonarch := hv.isNonarchimedean
  have pos : (0 : ℝ) < l.p := mod_cast l.prime_p.pos
  let w (a) := (l.p : k) • u a
  let ξ (a) := branchPairing C.x C.b (w a)
  -- These are integral and rational, and small on the forms that vanish at the nodes.
  have pole := frame.finite hv.isPadic
  have slope_le (a q) : v (slope C.b (w a) q) ≤ 1 := by
    simpa [w, hv.isPadic.apply_prime, inv_mul_le_one₀ pos] using pole.slope_le a q
  have integral (a η) (hη : η ∈ canonicalBall (v.valuationSubring nonarch) C.x 2) : v (ξ a η) ≤ 1 :=
    C.isBranchSet.abs_branchPairing_le_of_slope_le nonarch tame hη (slope_le a)
  have fixed (a) (φ : C₀.field) (γ : Gal(k/F)) :
      γ (ξ a (algebraMap _ K φ)) = ξ a (algebraMap _ K φ) := by
    simp [ξ, w, rational.map_branchPairing γ (frame.equivariant γ · · · a)]
  have strict (a η) (hη : η ∈ canonicalBall (v.valuationSubring nonarch) C.x 2)
      (simple : HasNoPoleOfOrder (v.valuationSubring nonarch) C.x 2 η) : v (ξ a η) < 1 := by
    refine C.isBranchSet.abs_branchPairing_lt nonarch tame hη simple (slope_le a) ?_
    simpa [w, ← mul_sub, hv.isPadic.apply_prime, inv_mul_lt_one₀ pos] using
      pole.slope_sub_lt a
  -- By the criterion each `|ξ a η|` is at most `|π|`, or at most the size of `η` at a place of a
  -- deep pair above a node.
  set step := (Place.finite l).valueGroupStep
  obtain ⟨M, y, hM, injective, Q, pairs, gain⟩ : ∃ (M : Model (v.valuationSubring nonarch) K)
      (y : M.nodes → Node f (maximalIdeal _)), M.IsStable ∅ ∧ y.Injective ∧
        M.BoundedByDeepPairs C.x ξ (-step) 0 fun q ↦ (y q).1.2 * step / 2 := by
    obtain ⟨x, hx, x_eq⟩ := C.exists_transcendental rational.isConstantExtension rational.x_mem
    rw [← x_eq] at integral strict ⊢
    exact CanonicalClass.exists_boundedByDeepPairs
      rational.isConstantExtension hv hx two C.two_le_genus model integral fixed strict
  -- For the pairings themselves both bounds are multiplied by `p`.
  refine ⟨M, y, hM, injective, Q, pairs, fun a η hη ↦ ?_⟩
  have rescale : v (branchPairing C.x C.b (u a) η) = exp (log l.p) * v (ξ a η) := by
    simp [ξ, w, hv.isPadic.apply_prime, Real.exp_log pos, pos.ne']
  obtain (small : v (ξ a η) ≤ exp (-step)) | ⟨j, s, le⟩ := gain a η hη
  · exact .inl (by grw [Function.comp_apply, rescale, small, ← Real.exp_add, sub_eq_add_neg])
  · exact .inr ⟨j, s, by grw [Function.comp_apply, rescale, le, Real.exp_zero, one_mul]⟩

/-- The bounds that one nodal model gives for the infimum of the terms of the local bounds
(`localTerm`). Let `|2| = |(deg x)!| = 1` and `step = (log p) / e`, and let the model at `l` have
geometric nodes of thicknesses `m`. For `0 < α ≤ 1` a factor `|π| ^ α` in the bound for the
Kodaira–Spencer pairings lowers the term `(2 g - 2) log p` by `(2 g - 2) α step` and adds
`3 α² step / m` for each node. -/
theorem localTerm_le_of_isModel {α : ℝ} (hα : α ∈ Ioc 0 1) :
    C.localTerm u v ≤ (2 * C₀.genus - 2) * (log l.p - α * (Place.finite l).valueGroupStep) +
      3 * α ^ 2 * (Place.finite l).valueGroupStep *
        ∑ᶠ q : Node f (maximalIdeal _), (1 / q.1.2 : ℝ) := by
  -- Take the pole `r = α step` at the nodes `q` of the stable model, of thickness at least
  -- `m (y q) / α` times `r`. The rank-one error is zero.
  have step_pos := Place.valueGroupStep_finite_pos l
  set step := (Place.finite l).valueGroupStep
  let m (y : Node f (maximalIdeal _)) : ℝ := y.1.2
  have r_le : α * step ≤ step := mul_le_of_le_one_left step_pos.le hα.2
  have step_le : step ≤ log l.p :=
    (Place.valueGroupStep_le_valueGroupStep_under ℚ _).trans_eq (Place.valueGroupStep_under_rat l)
  obtain ⟨M, y, stable, injective, bounded⟩ :=
    exists_boundedByDeepPairs frame hv rational two tame model
  let := M.finite_nodes.fintype
  have thickness (y) : m y / α * (α * step) = m y * step := by field [hα.1.ne']
  let B : C.LocalKodairaSpencerBound u v :=
    { δ := 0, β := log l.p - α * step, r := α * step, J := M.nodes
      m q := m (y q) / α
      nonarch := hv.isNonarchimedean, M, stable
      rank_one := (frame.finite hv.isPadic).rank_one
      β_nonneg := sub_nonneg.2 (r_le.trans step_le)
      r_nonneg := mul_nonneg hα.1.le step_pos.le
      one_le q :=
        (one_le_div hα.1).2 (hα.2.trans (Nat.one_le_cast.2 (pos_of_isThick (y q).isThick)))
      few := by grind [stable.ncard_nodes_le, fintypeCard_eq_ncard, C.genus_eq]
      bounded := bounded.mono (by linarith) (by linarith) fun y _ ↦ by rw [thickness] }
  -- The terms of these nodes add up to at most the sum over all nodes.
  have := @Fintype.ofFinite _ (model.finite_node_at (maximalIdeal _))
  have sum_le : ∑ q, 1 / m (y q) ≤ ∑ᶠ y, 1 / m y := by
    classical
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_le_sum_of_injOn y injective.injOn (by simp) (by simp) fun _ _ _ ↦ by positivity
  have term_eq : B.term = (2 * C₀.genus - 2) * (log l.p - α * step) +
      3 * α ^ 2 * step * ∑ q, 1 / m (y q) := by
    simp only [LocalKodairaSpencerBound.term, B, Finset.mul_sum, mul_zero, zero_add]
    congr 2 with q
    field
  grw [localTerm_le B, term_eq, sum_le]

omit model in
/-- **The local bound above a prime.** Let `v` extend the absolute value of `l ∣ p`, with
`step = (log p) / e`. Let the cover be defined over `F` (`rational`). Let `p` be odd and the cover
tame at `v`, that is `|2| = |(deg x)!| = 1`. Each estimate `B` for the poles of the Kodaira–Spencer
classes of the family `u` (`LocalKodairaSpencerBound`) gives a term `B.term` of the bound for `ω²`.
The infimum of these terms (`localTerm`) is at most `(2 g - 2) (log p - step) + τ_l step`, where
`τ_l` is the weight `reductionWeight` of the nodes at `l`. -/
theorem localTerm_le_kappaTerm : C.localTerm u v ≤ kappaTerm C₀ (.finite l) := by
  -- The weight `τ` is an infimum. Prove the bound with each of its numbers `b` in place of `τ`.
  have step_pos := Place.valueGroupStep_finite_pos l
  rw [kappaTerm, Place.valueGroupStep_under_rat, Place.divisorSize, ← sub_le_iff_le_add',
    ← div_le_iff₀ step_pos]
  refine le_csInf (insert_nonempty ..) fun b hb ↦ (div_le_iff₀ step_pos).2 ?_
  set step := (Place.finite l).valueGroupStep
  show C.localTerm u v - (2 * C₀.genus - 2) * (log l.p - step) ≤ b * step
  obtain rfl | ⟨_, f, _, model, rfl⟩ := hb
  · -- For `b = 2 g - 2` take the local bound that slopes of size `p` give.
    have pole := frame.finite hv.isPadic
    obtain ⟨B, eq : B.term = (2 * C₀.genus - 2) * (3 * 0 + log l.p)⟩ :=
      exists_localKodairaSpencerBound_of_slope_le pole.rank_one (Real.log_natCast_nonneg _)
        hv.isNonarchimedean tame fun a q ↦ (pole.slope_le a q).trans (Real.le_exp_log _)
    linear_combination localTerm_le B + eq
  · -- The other `b` are `(2 g - 2) (1 - α) + 3 α² ∑ 1 / m` for a nodal model and the best `α`.
    set s : ℝ := ∑ᶠ q : Node f (maximalIdeal _), 1 / q.1.2
    obtain ⟨α, hα, eq : (2 * C₀.genus - 2) * (1 - α) + 3 * α ^ 2 * s = fibreWeight C₀.genus s⟩ :=
      (isLeast_fibreWeight C.two_le s).1
    have le : C.localTerm u v ≤ (2 * C₀.genus - 2) * (log l.p - α * step) + 3 * α ^ 2 * step * s :=
      localTerm_le_of_isModel frame hv rational two tame model hα
    linear_combination le + step * eq

end CanonicalClass.BranchedCover
