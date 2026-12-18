import Lib.Elimination.Arithmetic.Height
import New.Vojta.Derivations.MinimalPolynomial

/-!
# Arithmetic derivations

This is the main file of the folder, step 11 of the overview (arithmetic derivations theorem). A
number field has no nonzero derivation. This file gives substitutes `v b`, and step 12 applies the
product formula to the determinants `det (v b l / x l)` to get Vojta's inequality. Let `F / k` be
number fields and `x` a point over `F`, such that each `x l` is a root over `n` coordinates `x ∘ e`
of an integer polynomial of *size* `B` (degree at most `B`, `ℓ¹`-norm at most `2 ^ B`). There are
`n` vectors `v b`, whose entries `v b l` imitate derivatives of the `x l`, with
`∑ ∂P/∂x_l (x) v b l = 0` for the integer relations `P(x) = 0` of size `B`, independent on `x ∘ e`
if these have no relation of a much larger size. The `v b l / x l` have poles no deeper than
`1 / π_𝔮` for a uniformiser `π_𝔮` of `k`, and at infinity are small against `J`, a bound for the
heights of `x ∘ e` that must also be large against `E` (below), `log [k : ℚ]` and the log root
discriminant of `k` (`exists_arithmeticDerivations`). The `v b` obey the rules for sums and products
only where these are relations of `x` of size `B`, such as `x l + x m = x r`; they are not the
`p`-derivations of Buium. The constant `E` of the theorem is any integer from
`inequalityConstant a B` on, where `a ≥ n + [F : k]` and `x` has at most `B + a` entries. The
lengths are at most `J / (B + a) ^ 2`, so a small share `ε J` is had by raising `B`. For
`x = (t, 1 - t)` the theorem gives a substitute for the `t'` of Mason's proof.

Why a subfield: the short basis theorem over `F` (`relationTangentSpace_le_span_isShort`) already
gives short vectors at `x`, but only for heights above `E δ_F`, with `E` huge and `δ_F` the log root
discriminant, while Vojta's inequality wants `δ_F` with coefficient one. So apply it over `k`, at
the coefficients of the minimal polynomials of the `x l` (`MinimalPolynomial`), and move the roots
with them (`isShortOver_arithmeticDerivation`). Then the threshold involves the discriminant of `k`
only, though `E` still depends on `[F : k]`. Among the short vectors choose `n` whose values at
`x ∘ e` span those of all; they give the `v b`. This is why step 10 is needed. The coefficients have
a tangent space of dimension up to `n [F : k]`, and the short tangent theorem bounds only the sum of
the lengths of a basis. The determinant at `x` uses `n` of these vectors, which could be long while
others have very negative length; so each must be short. At a prime `w` of `F` the bounds lose the
factor `|π_w / π_𝔮|_w`, whose logarithm has mean at most the difference of the log root
discriminants of `F` and `k`. Step 12 (`Inequality.LogJacobianBound`) writes `k₀` for `k`; Vojta's
conjecture takes `k = ℚ` in bounded degree (`Theorems.vojta`) and `k = F` in all degrees. Read
`Constant` (the constant `E`), `MinimalPolynomial`, then this file.
-/

open MvPolynomial NumberField Real Module LogTangent Size Growth Set
open GrowthScale (slowest)
open scoped Nat

namespace Vojta

open Abc.Relative

variable (k : Type) {F ι τ : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Fintype ι]
  [Fintype τ] {E : ℕ} {x : ι → F} {e : τ → ι} {J : ℝ}

/-- Let `𝓈` be a growth scale (`GrowthScale`), `0 < a`, `B + a ≤ 𝓈 a`, `d ≤ 𝓈.dim a` and
`J ≥ 2 ^ 𝓈 (a + 23)`. Then `J / 𝓈 (a + 22) + velocityLoss d ≤ J / (B + a) ^ 2`. The first term is
the log length of the short vectors at the derivative minors (`derivativeMinorTuple`), the second
its growth when numbers of degree `d` move with them (`isShortOver_arithmeticDerivation`). The
bound `2 ^ 𝓈 (a + 23)` for `velocityLoss d * 𝓈 (a + 22)` keeps the second term below the first. -/
theorem div_add_velocityLoss_le {𝓈 : GrowthScale} {a B d : ℕ} (level : B + a ≤ 𝓈 a) (pos : 0 < a)
    (degree : d ≤ 𝓈.dim a) (le_J : 2 ^ 𝓈 (a + 23) ≤ J) :
    J / 𝓈 (a + 22) + velocityLoss d ≤ J / (B + a) ^ 2 :=
  have nonneg : 0 ≤ J := le_J.trans' (by positivity)
  have mul_le : velocityLoss d * 𝓈 (a + 22) ≤ 2 ^ 𝓈 (a + 23) := by
    unfold velocityLoss
    small [derivativeMinorBound_le degree]
  have loss_le : velocityLoss d ≤ J / 𝓈 (a + 22) :=
    (le_div_iff₀ (𝓈.cast_pos _)).2 (le_J.trans' (mod_cast mul_le))
  calc J / 𝓈 (a + 22) + velocityLoss d
    _ ≤ 2 * (J / 𝓈 (a + 22)) := by grw [loss_le, two_mul]
    _ ≤ J / 𝓈 (a + 1) := 𝓈.mul_div_le nonneg (by small) (by omega)
    _ ≤ J / (B + a) ^ 2 := by
      gcongr
      exact mod_cast by small

/-! ### The derivations

`WittVanishing.HasSmallInterpolants k` is the arithmetic input of the Witt vanishing theorem, on
which the existence of short log tangent vectors rests; it holds for every number field. -/

variable [WittVanishing.HasSmallInterpolants k]

variable {k} in
/-- **Short vectors at the coefficients move the roots in all directions.** Let `𝓈` be a growth
scale and `#τ + [F : k] ≤ a`. Let `x` have at most `𝓈 a` coordinates, roots of equations of size
`𝓈 a` over coordinates `x ∘ e` of height at most `J ≥ 1`. Let `E ≥ 2 ^ 2 ^ 2 ^ 𝓈 (400 (a + 1) ^ 2)`,
the index being a crude count of the operations used, and let `J` be at least `E` times the error
term `degreeDiscrError k E` of the degree and discriminant of `k`. At `z = derivativeMinorTuple k x`
take the vectors tangent to the relations of size `slowest (𝓈 (a + 22))` and of log length at most
`J / 𝓈 (a + 22)` (`IsShort`). The values at `x ∘ e` of their derivations span over `F` a space that
contains the vectors tangent to the relations of size `E`. -/
theorem relationTangentSpace_le_span_image_isShort {𝓈 : GrowthScale} {a : ℕ}
    (roots : ∀ l, x l ∈ smallPolyRoots (𝓈 a) (range (x ∘ e)))
    (dim_le : Fintype.card τ + finrank k F ≤ a) (card : Fintype.card ι ≤ 𝓈 a)
    (le_E : tower 3 (𝓈 (400 * (a + 1) ^ 2)) ≤ E) (one_le : 1 ≤ J)
    (height_le : ∀ i, absLogHeight₁ (x (e i)) ≤ J) (hJ : E * degreeDiscrError k E ≤ J) :
    let z := derivativeMinorTuple k x
    relationTangentSpace E (x ∘ e) ≤ .span F ((arithmeticDerivationTuple x · ∘ e) ''
      {u ∈ relationTangentSpace (slowest (𝓈 (a + 22))) z | IsShort z (J / 𝓈 (a + 22)) u}) := by
  -- The data of `z` are bounded by `𝓈 s`, and its tangent space has dimension at most `N`.
  intro z
  set s := a + 22
  let N := Fintype.card τ * finrank k F
  have degree : finrank k F ≤ 𝓈.dim a := GrowthScale.le_dim_of_le_add_two (by omega)
  have rank : finrank k (relationTangentSpace (slowest (𝓈 s)) z) ≤ N :=
    finrank_relationTangentSpace_derivativeMinorTuple_le card degree roots
  have height_z (i) : absLogHeight₁ (z i) ≤ 𝓈 s * J := absLogHeight₁_derivativeMinorTuple_le
    degree roots (𝓈.strictMono.le_apply.trans' (by omega)) one_le height_le i
  have card_z : Fintype.card (ι × genericDerivativeMinors (finrank k F)) ≤ 𝓈 s := by
    small [card_derivativeMinorTuple_le card degree]
  -- The short basis theorem needs the size `E₁`, and the way back to `x ∘ e` the size `E₂ ≤ E`.
  let t := s + 300 * (N + 1)
  let E₁ := tower 3 (𝓈 t)
  let E₂ := tower 3 (𝓈 (t + 15 * Fintype.card τ + 2))
  have index_le : t + 15 * Fintype.card τ + 2 ≤ 400 * (a + 1) ^ 2 := by
    unfold t N s
    grw [show Fintype.card τ ≤ a by omega, show finrank k F ≤ a by omega]
    lia
  have E₂_le : E₂ ≤ E := (tower_mono le_rfl (𝓈.mono index_le)).trans le_E
  have E₁_le : E₁ ≤ E := (tower_mono le_rfl (𝓈.mono (by omega))).trans E₂_le
  set A := {u ∈ relationTangentSpace (slowest (𝓈 s)) z | IsShort z (J / 𝓈 s) u}
  have large : relationTangentSpace E₁ z ≤ .span k A :=
    relationTangentSpace_le_span_isShort rank card_z height_z (hg := le_rfl) (hE := le_rfl)
      ((mul_degreeDiscrError_mono E₁_le E₁_le).trans hJ)
  exact relationTangentSpace_le_span_arithmeticDerivation card degree (le := by omega) E₂_le large

/-- **Arithmetic derivations theorem.** Write `T_g(y)` for the vectors tangent at `y` to its integer
relations of size `g` (`relationTangentSpace`). Let each `x l` be a root of an equation of size `B`
over the `n = #τ` coordinates `x ∘ e`, which have heights at most `J`. Let `n + [F : k] ≤ a`,
`#ι ≤ B + a`, `E ≥ inequalityConstant a B`, and let `J` be at least `E` times
`degreeDiscrError k E = (1 + log [k : ℚ]) ^ E + log |D_k| / [k : ℚ]`. There are vectors `v b`,
`b : τ`, whose entries `v b l` imitate derivatives of the `x l`, with four properties.

1. The span of the `v b ∘ e` contains `T_E(x ∘ e)`. If `x ∘ e` has no relation of size `E`, this
  space is all of `F ^ n`, so the matrix `v b (e i)` is invertible.
2. Chain rule: `v b ∈ T_B(x)`.
3. The `v b` are short over `k` (`IsShortOver`). At infinity
  `|v b l / x l| ≤ exp (J / (B + a) ^ 2)`, so the `n ≤ a` lengths sum to at most `J / (B + a)`.
  Let `w` be a prime of `F` above `𝔮`, with uniformisers `π_w` and `π_𝔮` and the absolute value that
  extends that of `ℚ`. Then `|v b l / x l - ρ ord_w (x l)|_w ≤ |π_w / π_𝔮|_w` for all `l`, for a
  number `ρ`, the value for `dπ_w / π_w` (the *pole* of `TangentLifting.Defs`), with
  `|ρ|_w ≤ |1 / π_𝔮|_w`. For `k = F` this is a simple pole along the vector of orders. For
  `y = √π_𝔮` at an odd prime and `π_𝔮' = 1`, `y' / y = 1 / (2 π_𝔮)` and `y' / (1 + y)` has the size
  of `π_w / π_𝔮`. Finally, modulo integral vectors all `v b / x` are multiples of one vector, so
  their determinant has the pole only once.
4. Equivariance: if `k`-embeddings `ϕ`, `ψ` of `F` in a field have `ϕ (x l) = ψ (x m)`, then
  `ϕ (v b l) = ψ (v b m)`. Step 12 uses this to keep the vectors in inertia fields when it bounds
  the pole by a uniformiser of a field between `k` and `F`. -/
theorem exists_arithmeticDerivations {a B : ℕ}
    (small : ∀ l, x l ∈ smallPolyRoots B (range (x ∘ e)))
    (dim_le : Fintype.card τ + finrank k F ≤ a)
    (card_le : Fintype.card ι ≤ B + a) (hE : inequalityConstant a B ≤ E)
    (height_le : ∀ i, absLogHeight₁ (x (e i)) ≤ J) (hJ : E * degreeDiscrError k E ≤ J) :
    ∃ v : τ → ι → F, relationTangentSpace E (x ∘ e) ≤ .span F (range fun b ↦ v b ∘ e) ∧
      (∀ b, v b ∈ relationTangentSpace B x) ∧ IsShortOver k (fun _ ↦ J / (B + a) ^ 2) x v ∧
      ∀ {L : Type} [Field L] [Algebra k L] (ϕ ψ : F →ₐ[k] L) b l m,
        ϕ (x l) = ψ (x m) → ϕ (v b l) = ψ (v b m) := by
  -- Move `x` along `#τ` of the short vectors at the tuple `z` of derivative minors. For a
  -- fast-growing sequence `𝓈` the data of `x` are bounded by `𝓈 a`, those of `z` by `𝓈 s`.
  obtain ⟨𝓈, level : B + a ≤ 𝓈 a, le_E : tower 3 (𝓈 (400 * (a + 1) ^ 2)) ≤ E⟩ :=
    exists_growthScale_of_inequalityConstant_le hE
  let s := a + 22
  have card : Fintype.card ι ≤ 𝓈 a := card_le.trans level
  have degree : finrank k F ≤ 𝓈.dim a := GrowthScale.le_dim_of_le_add_two (by omega)
  have le_J : tower 1 (𝓈 (s + 1)) ≤ J := by
    have index_le : a + 23 ≤ 400 * (a + 1) ^ 2 := by nlinarith only [a.zero_le]
    have le : tower 1 (𝓈 (s + 1)) ≤ E := (tower_mono (by omega) (𝓈.mono index_le)).trans le_E
    grw [le, ← hJ, ← one_le_degreeDiscrError, mul_one]
  -- The values `ψ u` at `x ∘ e` of the derivations along the short vectors `A` span `T_E(x ∘ e)`.
  let z := derivativeMinorTuple k x
  let ℓ := J / 𝓈 s
  let A := {u ∈ relationTangentSpace (slowest (𝓈 s)) z | IsShort z ℓ u}
  let δ := arithmeticDerivationTuple (k := k) x
  let ψ (u) := δ u ∘ e
  have spans : relationTangentSpace E (x ∘ e) ≤ .span F (ψ '' A) :=
    relationTangentSpace_le_span_image_isShort (smallPolyRoots_mono (by omega) le_rfl <| small ·)
      dim_le card le_E (le_J.trans' (mod_cast Nat.one_le_two_pow)) height_le hJ
  -- These values lie in `F ^ τ`, so those of `#τ` vectors `u b` of `A` span all the others.
  have zero_mem : 0 ∈ A := ⟨zero_mem _, fun w ↦ by simp [div_eq_mul_inv, exp_nonneg]⟩
  obtain ⟨u, mem : ∀ b, u b ∈ A, enough : Submodule.span F (ψ '' A) ≤ .span F (range (ψ ∘ u))⟩ :=
    Submodule.exists_span_image_le zero_mem ψ
  have tangent (b) : u b ∈ relationTangentSpace (slowest (𝓈 s)) z := (mem b).1
  have short (b) : IsShort z ℓ (u b) := (mem b).2
  refine ⟨δ ∘ u, spans.trans enough, fun b ↦ ?chain_rule, ?short, fun _ _ b _ _ ↦ ?equivariant⟩
  case chain_rule =>
    have B_le : B ≤ 𝓈 (a + 19) := (le_of_add_le_left level).trans (𝓈.mono le_self_add)
    exact arithmeticDerivation_mem_relationTangentSpace card degree B_le (tangent b)
  case equivariant => exact map_arithmeticDerivationTuple_eq (slowest.two_le _) (tangent b)
  case short =>
    -- When the roots `x l` move with their minors, the length `ℓ` grows by `velocityLoss`. (The
    -- lemma allows translates `x l - j l`, and here `j = 0`.)
    have velocities : IsShortOver k (fun _ ↦ ℓ + velocityLoss (finrank k F)) x (δ ∘ u) := by
      simpa using! isShortOver_arithmeticDerivation le_rfl (e := .mk) (hz := fun _ ↦ rfl) (j := 0)
        (relationTangentSpace_anti (derivativeMinorBound_le_slowest degree) le_rfl <| tangent ·)
        short
    have pos : 0 < a := by grind [finrank_pos (R := k) (M := F)]
    have length_le : ℓ + velocityLoss (finrank k F) ≤ J / (B + a) ^ 2 :=
      div_add_velocityLoss_le level pos degree (mod_cast le_J)
    exact velocities.mono fun _ ↦ length_le

end Vojta
