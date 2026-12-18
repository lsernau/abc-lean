import Lib.Elimination.Coordinates.Sizing
import Lib.Elimination.Derivation.Tangent
import Lib.Field.Transcendence.DifferentialField
import New.GeneralType.BigPairs.LogTensorBound
import Lib.Resolution.SmallFrames

/-!
# Logarithmic forms and tensors can be chosen of bounded degree and height

This file supplies the hypothesis of the height bounds of `BigPairs.LogTensorBound`: forms and
tensors with logarithmic poles are spanned by *small* ones, of bounded degree and height. Let
`K / k` be a function field of characteristic zero with coordinates `X`, `Δ` a boundary, `τ` small
independent functions and `dτ = dτ₁ ∧ ⋯ ∧ dτ_r`. At each ring of `Δ` let some small function have a
pole (`HasPolesAlong`). Then `τ` is algebraic over the ratios of small log tensors
(`IsAlgebraicOverTensorRatios`)
* if it is so over the ratios of all forms `g (dτ)^m` with logarithmic poles along `Δ`, for a small
  `m` (`IsSmallModel.isAlgebraicOverTensorRatios_of_formRatios`), as on a big pair;
* or if a tensor `θ ⊗ (dτ)² ≠ 0` with a small number of arguments and its multiples by the `τ i`
  have logarithmic poles (`IsSmallModel.isAlgebraicOverTensorRatios_of_hasViehwegZuoSheaf`), as on
  the base of a family of varieties.

So a form of any height costs nothing in the bounds. The key
(`IsSmallModel.mem_span_smallLogTensors`) is that a vector bundle with small local trivialisations
has a small basis of global sections (`IsSmallModel.mem_span_of_forall_mem_span` in
`Lib.Elimination.Coordinates.Sizing`). Here the trivialisations are the fields `u ∂/∂u` of small
local coordinates `u`. The two results above test poles at prime divisors only, and take `u` from
local uniformisation. For invariant forms on groups, `IsSmallModel.subset_adjoin_tensorRatios`
tests at all valuation rings and needs no uniformisation. The last argument of `tensorRatios` counts
the arguments of `θ`; `0` means forms.
-/

open Set Size Matrix IntermediateField

namespace FunctionField.AffineModel

variable {k K ρ ν : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype ρ] [DecidableEq ρ]
  {𝔠 : Finset k} [Finite ν] {X : AffineModel k K ν 𝔠} {σ : GrowthScale} {s m q : ℕ}
  {Δ : Set (ValuationSubring K)} {τ : ρ → K} {O : ValuationSubring K}

/-! ### Best frames

Tangency says that a vector field "has no pole" without a smooth model. A field `δ` is *tangent* to
`Δ` at a valuation ring `O` (`IsTangentAt`) if `δ b / b ∈ O` for the units `b` of `O`, and for all
`b` if `O ∈ Δ`. For example, at `t = 0` on `k(t)` the field `d/dt` is tangent if this point is not
in `Δ`; otherwise it is not, but `t d/dt` is, and `dt / t` has the value `1` on it. A field is
*tangent on small functions* if this holds for the `b` of level `s + 20`.

A ring `O` is *far* from `Δ` if no ring of `Δ` contains all its members of level `s`. A small frame
(`IsSmallLogFrame`) imitates local coordinates at `O`, which are units if `O` is far from `Δ`.

A form or tensor can be asked to have values in `O` in three ways. Each of the last two implies the
first.
* At each `O`, on the fields of some small frame: the *regular* tensors (`regularTensors`).
* At each `O`, on all fields that are tangent on small functions: the hypothesis of
  `subset_adjoin_tensorRatios`. The fields of the best frame below are of this kind.
* At each prime divisor `O`, on all tangent fields. This is the meaning of *logarithmic poles along*
  `Δ` in `pluriforms`, `IsAlgebraicOverFormRatios` and `HasViehwegZuoSheaf`, which the last section
  assumes. The frame comes from `exists_isSmallLogFrame_mem_of_isDivisorial`, and needs the
  hypothesis `proper`. -/

variable (X σ s Δ O) in
/-- **Local coordinates without resolution of singularities.** At every valuation ring `O` there is
a transcendence basis `u` of bounded degree and height (`IsSmallLogFrame`) whose vector fields
`δ = u ∂/∂u` are tangent to `Δ` at `O` on small functions: `δ b / b ∈ O` for each `b` of level
`s + 20` (an equation of size `σ (s + 20)`) that is a unit of `O`, and for each `b` of that level
if `O ∈ Δ` (`IsTangentAt`). The `20` levels are a margin above the level `s` of the data. The proof
takes the *best frame*, the one whose volume form has the largest pole at `O`. -/
theorem exists_isSmallLogFrame_isTangentAt : ∃ u, X.IsSmallLogFrame σ s Δ O u ∧
    ∀ l, IsTangentAt Δ O (logPartials k u l) (X.smallFunctions σ (s + 20)) := by
  -- Choose the frame in the set `T` of small functions that are units if `O ∉ Δ`. The *best frame*
  -- is the basis in `T` for which `dlog u₁ ∧ ⋯ ∧ dlog uₙ` has the largest pole at `O`; by Cramer's
  -- rule its fields are logarithmic on all of `T`. There is a basis in `T`, since a derivation that
  -- kills `T` kills the parameters.
  let T := {a ∈ X.smallFunctions σ (s + 20) | O ∉ Δ → O.valuation a = 1}
  have determines (δ : Derivation k K K) (kills : ∀ b ∈ T, δ b = 0) (i) :
      δ (X.x (X.basisIndex i)) = 0 := by
    -- If `a ∈ O`, then `a` or `1 + a` is a unit. Each parameter or its inverse lies in `O`, and
    -- the parameters have every level.
    have zero {a} (ha : a ∈ X.smallFunctions σ (s + 2)) (mem : a ∈ O) : δ a = 0 := by
      obtain ⟨_, rfl | rfl, unit⟩ := O.exists_valuation_add_eq_one mem <;>
        simpa using kills _ ⟨by small, fun _ ↦ unit⟩
    have small {r} : X.x (X.basisIndex i) ∈ X.smallFunctions σ r :=
      mem_smallPolyRoots_of_mem (.inr ⟨i, rfl⟩)
    obtain mem | mem := O.mem_or_inv_mem (X.x (X.basisIndex i))
    · exact zero small mem
    · simpa [zero (inv_mem_smallPolyRoots small) mem] using δ.leibniz_inv (X.x (X.basisIndex i))⁻¹
  -- So `T` contains a transcendence basis whose fields are logarithmic at `O` on all of `T`.
  obtain ⟨u, mem : ∀ l, u l ∈ T, basis, log : ∀ l, ∀ b ∈ T, logPartials k u l b / b ∈ O⟩ :=
    X.basis.exists_forall_logPartials_div_mem (X.finite_smallFunctions.sep _) determines O
  -- A ring that is far from `Δ` is not in `Δ`, so there the coordinates are units.
  have frame : X.IsSmallLogFrame σ s Δ O u :=
    ⟨basis, fun l ↦ smallFunctions_mono (by omega) (mem l).1,
      fun far l ↦ (mem l).2 (far O inter_subset_right)⟩
  exact ⟨u, frame, fun l b hb unit ↦ log l b ⟨hb, unit⟩⟩

/-! ### Small log tensors span -/

namespace IsSmallModel

-- Standing hypotheses: `X` has level `s` (`hX`); `σ` grows like towers of exponentials or faster
-- (`hσ`); the `τ i` have level `s` (`hτ`) and are algebraically independent (`free`).
variable (hX : X.IsSmallModel σ s) (hσ : σ.Absorbs (ack 4))
  (hτ : range τ ⊆ X.smallFunctions σ s) (free : AlgebraicIndependent k τ)
include hX hσ hτ free

/-- **Regular tensors have bounded poles.** Let `θ` have `q` arguments, with `m, q ≤ σ s`, and let
`θ ⊗ (dτ)^m` have values in each valuation ring on the fields of some small frame
(`regularTensors`). Then at each ring `O` over `k` the entries of `θ` are `O`-linear combinations of
functions of degree and height at most `σ (s + 1320)`. The `1320` pays for the frame, of level
`s + 1100`, its Jacobian matrix, and the inverse of a tensor power. -/
theorem apply_mem_span_of_mem_regularTensors (hm : m ≤ σ s) (hq : q ≤ σ s) {θ : (Fin q → ρ) → K}
    (regular : θ ∈ X.regularTensors σ s m Δ τ) (hO : O.IsOver k) (I) :
    θ I ∈ Submodule.span O (X.smallFunctions σ (s + 1320)) := by
  -- Let `dτ` not vanish on the fields `j` of the frame `u` at `O`. The values of `θ ⊗ (dτ)^m` on
  -- these fields are the entries of `θ N` for an invertible matrix `N`, and `θ = (θ N) N⁻¹`.
  obtain ⟨u, frame, integral⟩ := regular O hO
  obtain ⟨j, ne⟩ : ∃ j, jacobian (logPartials k u ∘ j) τ ≠ 0 :=
    frame.basis.exists_jacobian_ne_zero free
  let N := of fun I J ↦ twistedPower m q (Derivation.jacobian (logPartials k u) τ) j I (j ∘ J)
  have det_ne : N.det ≠ 0 := det_twistedPower_ne_zero q ne
  have values (J) : (θ ᵥ* N) J ∈ O := integral j (j ∘ J)
  have small (I J) : N I J ∈ X.smallFunctions σ (s + 1280) :=
    hX.twistedPower_mem_smallFunctions hτ free frame hσ.id_of_ack hm hq ..
  have inverse : ∀ J I, N⁻¹ J I ∈ X.smallFunctions σ (s + 1320) :=
    inv_apply_mem_smallPolyRoots (by small [hσ.id_of_ack, hX.card_le_of_algebraicIndependent free])
      fun I J ↦ smallFunctions_mono (by omega) (small I J)
  rw [show θ = θ ᵥ* N ᵥ* N⁻¹ by simp [N.mul_nonsing_inv det_ne.isUnit]]
  exact sum_mem fun J _ ↦
    Submodule.smul_mem _ (⟨_, values J⟩ : O) (Submodule.subset_span (inverse J I))

/-- **Regular tensors are spanned by small ones with no more poles.** Let `θ` be a multilinear form
in the `dτ i` with `q` arguments, and let `m` and `q` be at most `σ s`. Let `θ ⊗ (dτ)^m` have values
in each valuation ring on the fields of some small frame (`regularTensors`). Then `θ` is a
`k`-linear combination of small log tensors `ψ` (`smallLogTensors`) such that, for each function `a`
of level `s`, if `a θ` is regular then `a ψ` is a small tensor. -/
theorem mem_span_smallLogTensors (hm : m ≤ σ s) (hq : q ≤ σ s) {θ : (Fin q → ρ) → K}
    (regular : θ ∈ X.regularTensors σ s m Δ τ) :
    θ ∈ Submodule.span k {ψ ∈ X.smallLogTensors σ s m Δ τ | ∀ a ∈ X.smallFunctions σ s,
      a • θ ∈ X.regularTensors σ s m Δ τ → a • ψ ∈ X.smallLogTensors σ s m Δ τ} := by
  -- The poles of `θ` are bounded. So `θ` is a combination of small `ψ` whose poles at each `O` are
  -- bounded by those of `θ` at a twin of `O`, a ring with the same small members (`passes`).
  have few : Fintype.card (Fin q → ρ) ≤ σ (s + 1290) := by
    small [hσ.id_of_ack, hX.card_le_of_algebraicIndependent free]
  refine Submodule.span_mono ?_ ((hX.mono le_self_add).mem_span_of_forall_mem_span hσ few
    fun O ↦ hX.apply_mem_span_of_mem_regularTensors hσ hτ free hm hq regular)
  rintro ψ ⟨ψ_small : ∀ I, ψ I ∈ X.smallFunctions σ (s + 1530), passes⟩
  suffices multiples : ∀ a ∈ X.smallFunctions σ s,
      a • θ ∈ X.regularTensors σ s m Δ τ → a • ψ ∈ X.smallLogTensors σ s m Δ τ from
    ⟨by simpa using multiples 1 one_mem_smallPolyRoots (by simpa), multiples⟩
  intro a ha multiple
  have entries (I) : a * ψ I ∈ X.smallFunctions σ (s + 1540) := by small
  refine ⟨entries, fun O hO ↦ ?_⟩
  -- The frame `u` that serves `a θ` at the twin `V` of `O` serves `a ψ` at `O`.
  let T := X.smallFunctions σ (s + 1290)
  obtain ⟨V, hV, twin : T ∩ V = T ∩ O,
    tests : ∀ v : _ → K, (∀ I, v I ∈ T) → θ ⬝ᵥ v ∈ V → ψ ⬝ᵥ v ∈ O⟩ := passes O hO
  obtain ⟨u, frame, integral⟩ := multiple V hV
  refine ⟨u, frame.of_inter_eq twin, fun j γ ↦ ?_⟩
  -- A tensor is evaluated on the fields `j`, `γ` of `u` by pairing it with a small vector `v`.
  let v (I) := twistedPower m q (Derivation.jacobian (logPartials k u) τ) j I γ
  have small (I) : (a • v) I ∈ T := mul_mem_smallPolyRoots (smallFunctions_mono le_self_add ha)
    (hX.twistedPower_mem_smallFunctions hτ free frame hσ.id_of_ack hm hq j I γ)
  have value : (a • θ) ⬝ᵥ v ∈ V := integral j γ
  show (a • ψ) ⬝ᵥ v ∈ O
  rw [smul_dotProduct, ← dotProduct_smul] at value ⊢
  exact tests (a • v) small value

/-- **Ratios of regular forms are generated by ratios of small forms.** Let `m ≤ σ s`, and let the
forms `g (dτ)^m` for `g ∈ U` be regular, as tensors with no arguments. Then their ratios lie in the
field generated by the ratios of forms of bounded degree and height (`tensorRatios`), whose values
the height bounds control. -/
theorem fieldOfRatios_le_adjoin_tensorRatios (hm : m ≤ σ s) {U : Set K}
    (regular : ∀ g ∈ U, (fun _ ↦ g) ∈ X.regularTensors (q := 0) σ s m Δ τ) :
    fieldOfRatios k U ≤ adjoin k (X.tensorRatios σ s Δ τ 0) := by
  -- A form is a tensor with one entry. The small forms span, so they give all ratios.
  let forms := X.smallLogTensors (q := 0) σ s m Δ τ
  have spanned : U ⊆ Submodule.span k ((· default) '' forms) := fun g hg ↦
    Submodule.apply_mem_span_image_of_mem_span (LinearMap.proj default) <|
      Submodule.span_mono (sep_subset ..)
        (hX.mem_span_smallLogTensors hσ hτ free hm zero_le (regular g hg))
  grw [fieldOfRatios_mono spanned, fieldOfRatios_span]
  -- Two small forms `ψ` and `θ ≠ 0` are proportional.
  refine fieldOfRatios_le ?_
  rintro _ ⟨ψ, hψ, rfl⟩ _ ⟨θ, hθ, rfl⟩
  obtain zero | ne := eq_or_ne (θ default) 0
  · simp [zero]
  have multiple : (ψ default / θ default) • θ = ψ :=
    funext (Unique.forall_iff.2 (div_mul_cancel₀ _ ne))
  exact subset_adjoin k _ ⟨zero_le, m, hm, θ, hθ, Function.ne_iff.2 ⟨_, ne⟩, by rwa [multiple]⟩

/-! ### Forms that are integral on tangent fields -/

/-- **Ratios of forms that are integral on tangent fields** are generated by ratios of small forms.
Let `g ≠ 0` and `m ≤ σ s`; the degree and height of `g` and `U` are arbitrary. At each valuation
ring over `k`, let the form `g (dτ)^m` and its multiples by the functions `U` be integral on the
vector fields that pass the test of tangency to `Δ` on all functions of size `σ (s + 20)`, the size
of local coordinates. Invariant forms on abelian varieties and tori are such. Then `U` lies in the
field generated by the ratios of forms of bounded degree and height (`tensorRatios`). -/
theorem subset_adjoin_tensorRatios (hm : m ≤ σ s) {g : K} (ne : g ≠ 0) {U : Set K}
    (regular : ∀ O : ValuationSubring K, O.IsOver k → ∀ δ : ρ → Derivation k K K,
      (∀ l, IsTangentAt Δ O (δ l) (X.smallFunctions σ (s + 20))) →
        ∀ a ∈ insert 1 U, g * jacobian δ τ ^ m * a ∈ O) :
    U ⊆ adjoin k (X.tensorRatios σ s Δ τ 0) := by
  -- A member of `U` is the ratio of two of the forms `g a (dτ)^m`, where `a` is `1` or in `U`.
  have ratios : adjoin k U ≤ fieldOfRatios k ((g * ·) '' insert 1 U) :=
    adjoin_le_fieldOfRatios ne fun _ ↦ mem_image_of_mem _
  refine adjoin_le_iff.1 <| ratios.trans <|
    hX.fieldOfRatios_le_adjoin_tensorRatios hσ hτ free hm (forall_mem_image.2 fun a ha O hO ↦ ?_)
  -- It remains to see that the form `g a (dτ)^m` is regular at `O`. The fields of the best frame
  -- are tangent at `O` on small functions, and a tensor with no arguments has this one value.
  obtain ⟨u, frame, fields⟩ := X.exists_isSmallLogFrame_isTangentAt σ s Δ O
  have value (j) : g * jacobian (logPartials k u ∘ j) τ ^ m * a ∈ O :=
    regular O hO _ (fields <| j ·) a ha
  exact ⟨u, frame, by
    simpa [vecMul, dotProduct, twistedPower, piKronecker, mul_right_comm g] using! value⟩

/-! ### Forms and tensors with logarithmic poles -/

-- The boundary is not the whole variety, in an effective sense: at each ring of `Δ` some function
-- of level `s` has a pole (`proper`).
variable (proper : HasPolesAlong (X.smallFunctions σ s) Δ)
include proper

omit hτ free in
/-- **Tensors with logarithmic poles are regular.** If at each prime divisor `V` the tensor
`θ ⊗ (dτ)^m` has values in `V` on the fields tangent to `Δ`, then at each valuation ring it has
values in this ring on the fields of some small frame. -/
theorem mem_regularTensors_of_isDivisorial {θ : (Fin q → ρ) → K}
    (log : ∀ V, IsDivisorial k V → ∀ η : Fin q → Derivation k K K, (∀ r, IsTangentAt Δ V (η r)) →
      ∑ I, θ I * ∏ r, η r (τ (I r)) ∈ formsAt k Δ V τ m) :
    θ ∈ X.regularTensors σ s m Δ τ := fun _ hO ↦
  -- By local uniformisation regularity is tested at prime divisors.
  have ⟨u, frame, tests⟩ := hX.exists_isSmallLogFrame_mem_of_isDivisorial hσ hO proper
  ⟨u, frame, fun j γ ↦ tests _ fun V hV tangent ↦ by
    rw [twistedPower, vecMul_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    exact log V hV _ (tangent <| γ ·) _ (tangent <| j ·)⟩

/-- For `m ≤ σ s` the ratios of the forms `g (dτ)^m` with logarithmic poles along the boundary `Δ`
are rational functions of ratios of small forms. -/
theorem fieldOfRatios_pluriforms_le (hm : m ≤ σ s) :
    fieldOfRatios k (pluriforms k τ m Δ : Set K) ≤ adjoin k (X.tensorRatios σ s Δ τ 0) :=
  hX.fieldOfRatios_le_adjoin_tensorRatios hσ hτ free hm fun _ hg ↦
    hX.mem_regularTensors_of_isDivisorial hσ proper fun V hV _ _ ↦ by simpa using hg V hV

omit hτ free in
/-- **A nonconstant ratio of forms gives one of small forms.** Let `m ≤ σ s`, and let a function `a`
that is transcendental over `k` be algebraic over the ratios of the `m`-canonical forms with
logarithmic poles along `Δ`. Then some ratio of small forms is not algebraic over `k`. -/
theorem not_tensorRatios_subset_algebraicClosure (hm : m ≤ σ s) {a : K}
    (algebraic : IsAlgebraic (fieldOfRatios k (pluriforms k X.parameters m Δ : Set K)) a)
    (moves : Transcendental k a) :
    ¬ X.tensorRatios σ s Δ X.parameters 0 ⊆ algebraicClosure k K := fun constant ↦ by
  -- Otherwise the ratios of all forms are algebraic over `k`, and so is `a`.
  have all_constant :
      fieldOfRatios k (pluriforms k X.parameters m Δ : Set K) ≤ algebraicClosure k K :=
    (hX.fieldOfRatios_pluriforms_le hσ (fun _ ↦ mem_smallPolyRoots_of_mem ∘ .inr) X.basis.1 proper
      hm).trans (adjoin_le_iff.2 constant)
  exact moves.algebraicClosure (algebraic.tower_top_of_subalgebra_le all_constant)

/-- **Logarithmic pluricanonical forms can be replaced by small ones.** Let `m ≤ σ s`, and let `τ`
be algebraic over the ratios `g / g'` of the forms `g (dτ)^m` with logarithmic poles along the
boundary `Δ` (`IsAlgebraicOverFormRatios`). Then the small forms suffice
(`IsAlgebraicOverTensorRatios`, the hypothesis of the log tensor bound), if no ring of `Δ` contains
all functions of level `s` (`proper`). -/
theorem isAlgebraicOverTensorRatios_of_formRatios (moduli : IsAlgebraicOverFormRatios k m Δ τ)
    (hm : m ≤ σ s) :
    X.IsAlgebraicOverTensorRatios σ s Δ τ :=
  ⟨hτ, free, 0, fun i ↦ (moduli i).tower_top_of_subalgebra_le
    (hX.fieldOfRatios_pluriforms_le hσ hτ free proper hm)⟩

/-- **One logarithmic tensor makes `τ` algebraic over ratios of small tensors**, as in families of
varieties with moduli `τ`. Let `X` and the independent functions `τ` have level `s` (equations of
size `σ s`), let `σ` absorb `ack 4`, and let no ring of the boundary `Δ` contain all functions of
level `s`; these are the standing hypotheses. Let `θ ≠ 0` be a multilinear form in the `dτ i` with
`q ≤ σ s` arguments, such that `θ ⊗ (dτ)²` and its multiples by the `τ i` have logarithmic poles
along `Δ` (`HasViehwegZuoSheaf`, which fixes the power `2`). Then each `τ i` is algebraic over the
ratios of small tensors (`IsAlgebraicOverTensorRatios`, the hypothesis of the log tensor bound). -/
theorem isAlgebraicOverTensorRatios_of_hasViehwegZuoSheaf (tensor : HasViehwegZuoSheaf k Δ τ q)
    (hq : q ≤ σ s) : X.IsAlgebraicOverTensorRatios σ s Δ τ := by
  -- The tensor `θ` and its multiples are regular. As `θ ≠ 0`, some `ψ ≠ 0` is a small tensor
  -- together with its multiples by the `τ i`. So each `τ i` is a ratio, of `τ i • ψ` and `ψ`.
  obtain ⟨θ, θ_ne, log⟩ := tensor
  have regular (a) (ha : a ∈ insert 1 (range τ)) : a • θ ∈ X.regularTensors σ s 2 Δ τ :=
    hX.mem_regularTensors_of_isDivisorial hσ proper
      (by simpa [Finset.mul_sum, mul_assoc] using log a ha)
  obtain ⟨ψ, ⟨small, multiple⟩, ψ_ne : ψ ≠ 0⟩ := Submodule.exists_apply_ne_zero_of_mem_span
    (hX.mem_span_smallLogTensors hσ hτ free (σ.two_le s) hq (by simpa using regular 1 (.inl rfl)))
    .id θ_ne
  have ratio (i) : τ i ∈ X.tensorRatios σ s Δ τ q :=
    ⟨hq, 2, σ.two_le s, ψ, small, ψ_ne, multiple _ (hτ ⟨i, rfl⟩) (regular _ (by simp))⟩
  exact ⟨hτ, free, q, fun i ↦ isAlgebraic_adjoin_of_mem k (ratio i)⟩

end IsSmallModel

end FunctionField.AffineModel
