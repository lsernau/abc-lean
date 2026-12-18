import Lib.Elimination.Tactic
import Lib.Growth.Exponential
import New.Vojta.RootVelocity.Main
import New.Vojta.Derivations.Constant
import New.Vojta.ShortBasis.Main

/-!
# Differentiating algebraic numbers through their minimal polynomials

This file prepares the arithmetic derivations theorem (`Derivations.Main`, step 11 of the overview).
Let `F / k` be number fields, `x` a point over `F` and `x ∘ e` some `n` of its coordinates.
Derivatives are chosen over `k`, so that they commute with conjugation and the error terms involve
only `k`. If the coefficients of `X ^ 2 - 2 b X + c` have derivatives, a root `β = b + √d`,
`d = b ^ 2 - c`, has `β' = (2 b' β - c') / (2 √d) = b' + (d' / d) √d / 2`. Close roots make the
first form large; the second is good if `d' / d` is. So the tuple `z` (`derivativeMinorTuple`) lists
the coefficients of the minimal polynomials of the `x l` and also some minors built from their
derivatives, which take the part of `d`. A vector `u` at `z` gives the vector `δ u` at `x` of the
`β'` times a fixed integer (`arithmeticDerivationTuple`). Let `T_g(y)` be the tangent space at `y`
of the integer relations of *size* `g`: degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. Let `x` be
algebraic over `x ∘ e` by equations of size `B`, and `B ≪ g ≪ E' ≪ E`.

* A tangent vector at some coordinates of `(z, x)` extends, and moves `x` as roots
  (`exists_elim_rootVelocity_comp_eq`). The next facts rest on this.
* `δ` takes `T_g(z)` into `T_B(x)` (`arithmeticDerivation_mem_relationTangentSpace`).
* `dim T_g(z) ≤ n [F : k]` (`finrank_relationTangentSpace_derivativeMinorTuple_le`). So by the short
  basis theorem `T_E'(z)` lies in the span of the short vectors of `T_g(z)`.
* If vectors `u` span `T_E'(z)`, the `δ u ∘ e` span `T_E(x ∘ e)` or more
  (`relationTangentSpace_le_span_arithmeticDerivation`).
-/

open Set NumberField Module Size Growth Abc.Relative
open GrowthScale (slowest)
open scoped Nat

namespace Vojta

variable (k : Type) {F ι τ : Type} [Field k] [Field F] [Algebra k F] (x : ι → F)

/-- The derivative minors (`derivativeMinor`) of all coordinates of `x`, as one point over `k`. The
entry `(l, P)` is the value of the integer polynomial `P` at the coefficients of the minimal
polynomial `μ` of `x l`. Here `P` runs over `genericDerivativeMinors [F : k]`: the coefficients
themselves and sums of minors, built from `μ`, `X` or `X - 1` and their derivatives, that
generalise the discriminant. Bounds for the ratios `y' / y` at these entries `y` bound those at
`x l` and `x l - 1`; only the file `RelativeAbc` needs the second. -/
noncomputable def derivativeMinorTuple (i : ι × genericDerivativeMinors (finrank k F)) : k :=
  derivativeMinor k (x i.1) i.2

variable {k} in
/-- The derivatives `δ u` of all coordinates of `x` along a vector `u` at the tuple of their
derivative minors: each `x l` moves with its own minors (`arithmeticDerivation`). -/
noncomputable def arithmeticDerivationTuple :
    (ι × genericDerivativeMinors (finrank k F) → k) →ₗ[k] ι → F :=
  .pi fun l ↦ arithmeticDerivation (x l) ∘ₗ .funLeft k k (.mk l)

variable {k x} {e : τ → ι} {𝓈 : GrowthScale} {s : ℕ} {J : ℝ}

/-- Arithmetic derivations are Galois equivariant. Let `u` be tangent to the relations of size
`g > 1` of the tuple of derivative minors. If two `k`-embeddings of `F` give `x l` and `x m` the
same image, they give their derivatives along `u` the same image. -/
theorem map_arithmeticDerivationTuple_eq [Fintype ι] {g : ℕ} (hg : 1 < g) {u}
    (hu : u ∈ relationTangentSpace g (derivativeMinorTuple k x)) {L : Type} [Field L] [Algebra k L]
    {ϕ ψ : F →ₐ[k] L} {l m} (eq : ϕ (x l) = ψ (x m)) :
    ϕ (arithmeticDerivationTuple x u l) = ψ (arithmeticDerivationTuple x u m) := by
  -- Conjugate numbers have the same minimal polynomial `μ`, hence the same derivative minors.
  have same : minpoly k (x l) = minpoly k (x m) := by
    rw [← minpoly.algHom_eq ϕ ϕ.injective, eq, minpoly.algHom_eq ψ ψ.injective]
  have minors (P) : derivativeMinorTuple k x (l, P) = derivativeMinorTuple k x (m, P) := by
    simp [derivativeMinorTuple, derivativeMinor, same]
  -- By the chain rule equal coordinates have equal entries in `u`.
  have alike (P) : u (l, P) = u (m, P) := by
    simpa using apply_eq_derivAlong hu id (X_mem_smallPolysOver (m, P)) hg (by simp [minors])
  -- The derivative of `a` is an integer times `-(∑ uᵢ aⁱ) / μ'(a)`, with `uᵢ` and `μ` over `k`.
  simp [arithmeticDerivationTuple, arithmeticDerivation, rootVelocity,
    ← Polynomial.aeval_algHom_apply, eq, same, alike]

/-! ### Growth scales

Bounds are terms of a fast-growing sequence `𝓈 0, 𝓈 1, …` (`GrowthScale`), with smaller terms
`𝓈.dim s` that may serve as exponents. Raising the index `s` by one pays for one algebraic
operation, which explains the numerals in `𝓈 (s + 22)` and the like. A second such sequence,
`slowest n = 2 ^ 2 ^ (n ^ 2 + n)`, bounds sizes of equations; its indices are the
*levels*. It is applied to terms of `𝓈`, as extending a tangent vector from `z` costs `15` levels
for each of up to `𝓈 (s + 8)` coordinates. So `g = slowest (𝓈 (s + 22))`. -/

/-- The bound for the number and size of the derivative minors in degree `d` costs seven terms of
the scale. -/
theorem derivativeMinorBound_le {d : ℕ} (hd : d ≤ 𝓈.dim s) :
    derivativeMinorBound d ≤ 𝓈 (s + 7) := by
  rw [derivativeMinorBound, pow_mul]
  exact 𝓈.pow_le_size_succ_of_le_dim (by small) (by small)

/-- If `d ≤ 𝓈.dim s`, then the bound for the derivative minors in degree `d` is at most
`g = slowest (𝓈 (s + 22))`. So a vector in `T_g(z)` keeps the relations that express them by the
coefficients of the minimal polynomials. -/
theorem derivativeMinorBound_le_slowest {d : ℕ} (hd : d ≤ 𝓈.dim s) :
    derivativeMinorBound d ≤ slowest (𝓈 (s + 22)) :=
  (derivativeMinorBound_le hd).trans <| (𝓈.mono (by omega)).trans slowest.strictMono.le_apply

variable [NumberField k] [NumberField F] [Fintype ι] [Fintype τ]

/-! ### The tuple of derivative minors at a point with small equations

The point `x` has at most `𝓈 s` coordinates, and `[F : k] ≤ 𝓈.dim s`. -/

section

variable (card : Fintype.card ι ≤ 𝓈 s) (degree : finrank k F ≤ 𝓈.dim s)
include degree

omit [Fintype ι] in
/-- Let `[F : k] ≤ 𝓈.dim s`, and let the `x l` be roots of equations of size `𝓈 s`
(`smallPolyRoots`) over at most `𝓈 s` coordinates `x ∘ e` of absolute logarithmic height at most
`J ≥ 1`. Then their derivative minors have height at most `𝓈 (s + 22) J`. The index is generous; it
is the one in the size `slowest (𝓈 (s + 22))`, so that one term of `𝓈` serves for both. -/
theorem absLogHeight₁_derivativeMinorTuple_le
    (small : ∀ l, x l ∈ smallPolyRoots (𝓈 s) (range (x ∘ e)))
    (card_τ : Fintype.card τ ≤ 𝓈 s) (one_le : 1 ≤ J) (height_le : ∀ i, absLogHeight₁ (x (e i)) ≤ J)
    (i) : absLogHeight₁ (derivativeMinorTuple k x i) ≤ 𝓈 (s + 22) * J := by
  -- Bound the height of the root `x i.1` by its equation. The minor is a polynomial of size
  -- `𝓈 (s + 7)` in the coefficients of its minimal polynomial.
  have le_mul (t) : J ≤ 𝓈 t * J := le_mul_of_one_le_left (by positivity) (𝓈.one_le_cast t)
  have root_le : absLogHeight₁ (x i.1) ≤ 𝓈 (s + 3) * J :=
    absLogHeight₁_le_mul_of_mem_smallPolyRoots_range (y := x ∘ e) (by small) one_le card_τ
      fun i ↦ (height_le i).trans (le_mul s)
  have size : derivativeMinorBound (finrank k F) ≤ 𝓈 (s + 7) := derivativeMinorBound_le degree
  calc absLogHeight₁ (derivativeMinor k (x i.1) i.2)
    _ ≤ 𝓈 (s + 7) * (2 * finrank k F + 1 : ℕ) * (𝓈 (s + 3) * J) :=
      absLogHeight₁_derivativeMinor_le le_rfl size (one_le.trans (le_mul _)) root_le _
    _ ≤ 𝓈 (s + 22) * J := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by small) (by positivity)

include card

omit [NumberField k] [NumberField F] in
/-- The tuple of derivative minors has at most `𝓈 (s + 8)` coordinates. -/
theorem card_derivativeMinorTuple_le :
    Fintype.card (ι × genericDerivativeMinors (finrank k F)) ≤ 𝓈 (s + 8) := by
  small [card_genericDerivativeMinors_le.trans (derivativeMinorBound_le degree)]

/-- **Tangent vectors extend to the coefficients and the roots.** Let `z` be the tuple of derivative
minors and `σ` a second growth scale at a level `r` with `𝓈 (s + 19) ≤ σ.dim r`; the left side
bounds the number of coordinates of `(z, x)`. Let `w` be tangent at the coordinates `j` of `(z, x)`
to the relations of size `g ≥ σ (r + 15 #τ + 2)`, `15` levels for each coordinate of `w`. Then `w`
is part of a vector `(v, v')`, with `v` at `z` and `v'` at `x` tangent to the relations of size
`σ r`, and `v' l` the derivative of `x l` as a root of its minimal polynomial (`rootVelocity`). -/
theorem exists_elim_rootVelocity_comp_eq {σ : GrowthScale} {r g : ℕ} (le : 𝓈 (s + 19) ≤ σ.dim r)
    (hg : σ (r + 15 * Fintype.card τ + 2) ≤ g) (j : τ → _ ⊕ ι) {w}
    (hw : w ∈ relationTangentSpace g (Sum.elim (algebraMap k F ∘ derivativeMinorTuple k x) x ∘ j)) :
    ∃ v ∈ relationTangentSpace (σ r) (algebraMap k F ∘ derivativeMinorTuple k x),
      ∃ v' ∈ relationTangentSpace (σ r) x,
        (fun l ↦ rootVelocity k (x l) (v ∘ .mk l)) = v' ∧ Sum.elim v v' ∘ j = w := by
  -- Extend `w` to a vector `v` at `(z, x)`, which has few coordinates.
  have count : Fintype.card (ι × genericDerivativeMinors (finrank k F) ⊕ ι) ≤ 𝓈 (s + 19) := by
    rw [Fintype.card_sum]
    small [card_derivativeMinorTuple_le card degree]
  obtain ⟨v, hv, extends_w : v ∘ j = w⟩ :=
    relationTangentSpace_comp_le_map_funLeft (count.trans le) hg hw
  -- It keeps the minimal polynomials of the `x l`, relations of size `1 + 2 [F : k]`.
  have size : 1 + 2 * finrank k F ≤ σ r := by
    grw [← σ.dim_le_size r, ← le]
    small
  have velocity (l) : rootVelocity k (x l) (v ∘ .inl ∘ .mk l) = v (.inr l) :=
    rootVelocity_comp le_rfl size hv (l := .inr l) (e := .inl ∘ .mk l) rfl
  exact ⟨_, comp_mem_relationTangentSpace hv .inl, _, comp_mem_relationTangentSpace hv .inr,
    funext velocity, by rwa [Sum.elim_comp_inl_inr]⟩

/-- **Arithmetic derivations obey the chain rule** for small relations. Let `x` have at most `𝓈 s`
coordinates and `[F : k] ≤ 𝓈.dim s`. If `u` is tangent at the tuple `z` of derivative minors to the
integer relations of size `g = slowest (𝓈 (s + 22))`, where `slowest n = 2 ^ 2 ^ (n ^ 2 + n)`, then
the values of its derivation at the `x l` form a vector tangent at `x` to those of size
`B ≤ 𝓈 (s + 19)`. The step from `19` to `22` pays for extending `u` from `z` to `(z, x)`. -/
theorem arithmeticDerivation_mem_relationTangentSpace {B : ℕ} (hB : B ≤ 𝓈 (s + 19)) {u}
    (hu : u ∈ relationTangentSpace (slowest (𝓈 (s + 22))) (derivativeMinorTuple k x)) :
    arithmeticDerivationTuple x u ∈ relationTangentSpace B x := by
  -- Extend `u` from `z` to `(z, x)`, at the cost of `15` levels for each coordinate of `z`.
  let r := 𝓈 (s + 19)
  have levels : r + 15 * Fintype.card (ι × genericDerivativeMinors (finrank k F)) + 2 ≤
      𝓈 (s + 22) := by small [card_derivativeMinorTuple_le card degree]
  obtain ⟨v, -, v', tangent : v' ∈ relationTangentSpace (slowest r) x, velocity,
      rfl : v = algebraMap k F ∘ u⟩ :=
    exists_elim_rootVelocity_comp_eq card degree (slowest.le_dim_of_le_add_two le_self_add)
      (slowest.mono levels) .inl ((map_mem_relationTangentSpace (algebraMap k F)).2 hu)
  -- The derivation is an integer multiple of the velocity `v'` of the roots, which is tangent.
  have multiple : arithmeticDerivationTuple x u =
      ((finrank k F)! ^ 2 : F) • v' := velocity ▸ rfl
  exact multiple ▸ Submodule.smul_mem _ _
    (relationTangentSpace_anti (hB.trans slowest.strictMono.le_apply) le_rfl tangent)

/-- **The tangent space at the coefficients has small dimension.** Let `x` have at most `𝓈 s`
coordinates, and `[F : k] ≤ 𝓈.dim s`. Let each `x l` be a root of an equation of size `𝓈 s` (degree
at most `𝓈 s`, `ℓ¹`-norm at most `2 ^ 𝓈 s`) over the `n` coordinates `x ∘ e`.
Take the vectors at the coefficients of their minimal polynomials (`derivativeMinorTuple`)
that are tangent to the integer relations of size `g = slowest (𝓈 (s + 22))`, the size from which on
the roots obey the chain rule (`arithmeticDerivation_mem_relationTangentSpace`). They form a space
of dimension at most `n [F : k]`, a bound free of the number of coefficients. -/
theorem finrank_relationTangentSpace_derivativeMinorTuple_le
    (small : ∀ l, x l ∈ smallPolyRoots (𝓈 s) (range (x ∘ e))) :
    finrank k (relationTangentSpace (slowest (𝓈 (s + 22))) (derivativeMinorTuple k x)) ≤
      Fintype.card τ * finrank k F := by
  -- The values `ψ u` of a derivation at `x ∘ e` determine `u`: if they vanish, then by its small
  -- equation each `x l` has derivative zero, and then so have its derivative minors.
  let T := relationTangentSpace (slowest (𝓈 (s + 22))) (derivativeMinorTuple k x)
  let ψ := .funLeft k F e ∘ₗ arithmeticDerivationTuple x ∘ₗ T.subtype
  have injective : Function.Injective ψ := (injective_iff_map_eq_zero _).2 fun u zero ↦ by
    have rests : arithmeticDerivationTuple x u.1 = 0 :=
      injOn_funLeft_relationTangentSpace (by simpa using small)
        (arithmeticDerivation_mem_relationTangentSpace card degree (by small) u.2) (zero_mem _) zero
    ext ⟨l, P⟩
    exact congrFun (eq_zero_of_arithmeticDerivation_eq_zero (x := x l)
      (relationTangentSpace_anti (derivativeMinorBound_le_slowest degree) le_rfl
        (comp_mem_relationTangentSpace u.2 (.mk l))) (congrFun rests l)) P
  simpa [finrank_pi_fintype] using ψ.finrank_le_finrank_of_injective injective

/-- **Tangent vectors at the roots come from tangent vectors at the coefficients.** Let `x` have at
most `𝓈 s` coordinates, of which `e : τ → ι` picks some, and `[F : k] ≤ 𝓈.dim s`. Write `T_g(y)`
for the vectors tangent at `y` to the integer relations of size `g` (degree at most `g`, `ℓ¹`-norm
at most `2 ^ g`), and `z` for `derivativeMinorTuple k x`. If the span of `A` over `k` contains
`T_E'(z)`, for `E' = 2 ^ 2 ^ 2 ^ 𝓈 t` and an index `t ≥ s + 19`, then the values at `x ∘ e` of the
derivations of the `u ∈ A` span over `F` a space that contains `T_E(x ∘ e)`, for
`E ≥ 2 ^ 2 ^ 2 ^ 𝓈 (t + 15 #τ + 2)`. For a vector at `x ∘ e` extends to `(z, x)`, and its part at
`z` solves linear equations over `k`, so it is an `F`-combination of vectors over `k`. -/
theorem relationTangentSpace_le_span_arithmeticDerivation {t E : ℕ} (le : s + 19 ≤ t)
    (hE : tower 3 (𝓈 (t + 15 * Fintype.card τ + 2)) ≤ E) {A}
    (spans : relationTangentSpace (tower 3 (𝓈 t)) (derivativeMinorTuple k x) ≤ .span k A) :
    relationTangentSpace E (x ∘ e) ≤
      .span F ((arithmeticDerivationTuple x · ∘ e) '' A) := by
  -- The velocity `V v` of `x ∘ e` along a vector `v` at `z` is linear over `F`.
  set z := derivativeMinorTuple k x
  set E' := tower 3 (𝓈 t)
  let V := LinearMap.pi fun i ↦
    rootVelocity (d := finrank k F) k (x (e i)) ∘ₗ .funLeft F F (Prod.mk (e i))
  -- On vectors over `k` the derivation is `M V` by definition.
  let M : F := (finrank k F)! ^ 2
  have M_ne : M ≠ 0 := by simp [M, Nat.factorial_ne_zero]
  have derivation (u) : arithmeticDerivationTuple x u ∘ e = (M • V) (algebraMap k F ∘ u) := rfl
  calc relationTangentSpace E (x ∘ e)
    -- Extend `w` to `(z, x)`, with the scale `tower 3 ∘ 𝓈`: it is `V v` for a tangent vector `v`.
    _ ≤ (relationTangentSpace E' (algebraMap k F ∘ z)).map V := fun w hw ↦ by
      obtain ⟨v, hv, _, -, rfl, velocity⟩ := exists_elim_rootVelocity_comp_eq card degree
        (σ := ((𝓈.exp 2).exp 2).exp 2) ((𝓈.mono le).trans (le_tower 2 _)) hE (.inr ∘ e) hw
      exact ⟨v, hv, velocity⟩
    -- The tangent space over `F` is spanned by that over `k`, hence by `A`.
    _ = ((relationTangentSpace E' z).piBaseChange F).map V :=
      congrArg _ relationTangentSpace_algebraMap
    _ ≤ (Submodule.span F ((algebraMap k F ∘ ·) '' A)).map V := by
      grw [Submodule.piBaseChange_mono spans, Submodule.piBaseChange_span]
    -- The nonzero multiple `M V` has the same images.
    _ = .span F ((arithmeticDerivationTuple x · ∘ e) '' A) := by
      simp only [derivation]
      rw [← Submodule.map_smul V _ M M_ne, Submodule.map_span, image_image]

end

/-- A fast-growing sequence of bounds fits below the constant of Vojta's inequality: if `E` is at
least `inequalityConstant a B`, then some sequence `𝓈` (`GrowthScale`) has `B + a ≤ 𝓈 a` and
`2 ^ 2 ^ 2 ^ 𝓈 t ≤ E` for `t = 400 (a + 1) ^ 2`. One term of `𝓈` pays for one algebraic operation,
and `t` is a crude count of the operations that construct arithmetic derivations. -/
theorem exists_growthScale_of_inequalityConstant_le {a B E : ℕ} (hE : inequalityConstant a B ≤ E) :
    ∃ 𝓈 : GrowthScale, B + a ≤ 𝓈 a ∧ tower 3 (𝓈 (400 * (a + 1) ^ 2)) ≤ E := by
  refine ⟨_, GrowthScale.slowest.le_polySameDim (B + a) _, (tower_mono le_rfl ?_).trans hE⟩
  rw [pow_mul _ 2 2]
  exact GrowthScale.slowest_polySameDim_le_pow (by lia)

end Vojta

