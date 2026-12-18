import Lib.Birational.Canonical
import Lib.Cartier.Period.Acyclic
import Lib.Cartier.Period.Complex
import Lib.Cartier.Period.Lift

/-!
# The Frobenius cocycle

This file pulls back a top form by local lifts of Frobenius modulo `p²`, and finds primitives of
cocycles with *bounded poles*: poles of order bounded independently of `p`. Here
`k ⊆ K ⊆ L` have characteristic zero, `R` reduces `L` modulo almost all primes `p`, and `z₁, …, zₙ`
is a transcendence basis of `L / K`. A lift of Frobenius is a map `a ↦ a^p + p δa`. On each chart
(an open set of valuation rings with coordinates of `L / K`) a given lift on `K` is extended to `L`
so that `δ` vanishes on the coordinates. The pullbacks of `dz` by these local lifts, divided by
`pⁿ`, give a Čech–de Rham cocycle (`Reduction.frobeniusCocycle`).

The cocycle is closed. If `ρ₁ dx₁ ∧ ⋯ ∧ ρₙ dxₙ = J dz` with regular `ρⱼ xⱼ`, and the `ρⱼ^p δxⱼ` have
bounded poles, then by the chain rule so has `J^p` times the cocycle
(`frob_mul_frobeniusCocycle_mem`). Put `φ = f^((p-1)/m)`. By Tate's acyclicity argument a closed
cochain `γ` such that `φ γ` has bounded poles has a primitive with the same property
(`exists_totalDifferential_eq`); here cochains have a global part, a form for the empty list of
charts. `Lib.Cartier.Period.Primitive` combines the two facts.

Reference: Deligne, Illusie, Relèvements modulo p² et décomposition du complexe de de Rham, 1987,
proof of Thm 2.1 and 4.1.
-/

open Filter FunctionField Set Cech

/-! ### Charts -/

namespace FunctionField

variable {K L : Type} [Field K] [Field L] [Algebra K L] {n : ℕ}

variable (K L n) in
/-- A chart of `L / K`: an open set of valuation rings together with a transcendence basis of
`L / K`. Charts are the members of the covers below. The coordinates are not required to be regular
on the open set. -/
structure RelativeChart where
  /-- The finitely many functions that cut out the open set. -/
  domain : Finset L
  /-- The coordinates. -/
  {coord : Fin n → L}
  /-- The coordinates are a transcendence basis. -/
  basis : IsTranscendenceBasis K coord

end FunctionField

namespace Cartier.Reduction

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  [Algebra K L] [IsScalarTower k K L] {R : Reduction k L}
  {ι : Type} {n m : ℕ}
  {z : Fin n → L} (hz : IsTranscendenceBasis K z) {f : L}

variable (R) in
/-- The class `φ` of `f^((p - 1) / m)`, with `f ≠ 0`, has the logarithmic derivative
`δφ / φ = -δf / (m f)`, for each derivation `δ` extended to the ultraproduct. -/
theorem extend_powPredDiv (hm : 0 < m) (hf : f ≠ 0) (δ : Derivation K L L) :
    R.extend δ (R.powPredDiv m f) = -(δ f / f / m) • R.powPredDiv m f := by
  -- Differentiate `f ^ p = f φ ^ m`.
  set φ := R.powPredDiv m f
  have φ_ne : φ ≠ 0 := powPredDiv_ne_zero hf
  have derivative : R.extend δ (f • φ ^ m) = 0 := by
    rw [← R.frob_eq_smul_powPredDiv_pow hm, extend_frob]
  -- By Leibniz's rule `m f φ ^ (m - 1) δφ + φ ^ m δf = 0`. Divide by `m f φ ^ (m - 1)`.
  simp [Algebra.smul_def, Derivation.leibniz_pow, pow_sub₀ φ φ_ne hm] at derivative ⊢
  linear_combination (norm := field [hm.ne', (map_ne_zero _).2 hf])
    φ / (m * algebraMap L _ f * φ ^ m) * derivative

variable (R) in
/-- **Leibniz rule** for the class `φ` of `f^((p - 1) / m)`, with `f ≠ 0`: a derivation `δ`,
extended to the ultraproduct, has `φ δy = δ(φ y) + (δf / (m f)) φ y`. -/
theorem powPredDiv_mul_extend (hm : 0 < m) (hf : f ≠ 0) (δ : Derivation K L L) (y) :
    R.powPredDiv m f * R.extend δ y =
      R.extend δ (R.powPredDiv m f * y) + (δ f / f / m) • (R.powPredDiv m f * y) := by
  simp [R.extend_powPredDiv hm hf, mul_comm y]

/-! ### The cocycle -/

variable (R K z) in
/-- The partial derivatives of `L / K` for the coordinates `z`, extended to the ultraproduct, as
derivations over the field `R.constants K` on which all derivations of `L / K` vanish. -/
noncomputable def frame (i : Fin n) : Derivation (R.constants K) R.Ultraproduct R.Ultraproduct :=
  (R.extend (partials K z i)).extendScalars _ fun a ↦ a.2 _

@[simp] theorem frame_apply (i : Fin n) (x : R.Ultraproduct) :
    R.frame K z i x = R.extend (partials K z i) x := rfl

section Cocycle

variable [CharZero K]

variable (z) in
/-- The pullback of `da` by the local lifts `a ↦ a^p + p δᵢa` of `β` on the charts `i`, divided by
`p`. It is a Čech–de Rham cochain of total degree one, with the `1`-forms `d(δᵢa) + a^(p-1) da` and
the functions `δᵢa - δⱼa`. -/
noncomputable def frobeniusPullback (β : R.FrobeniusLift K) (a : L) :
    OneCochain R.Ultraproduct (RelativeChart K L n) n :=
  oneCochain (R.frame K z) ((β.onChart ·.basis a), (partials K z · a • R.pow (· - 1) a))

variable (z) in
/-- The Frobenius cocycle of Deligne and Illusie: the pullback of `dz₁ ∧ ⋯ ∧ dzₙ` by local lifts of
Frobenius, divided by `pⁿ`, as the cup product of the pullbacks of the `dzⱼ`. Each of the `n`
factors has its own lift `β r` and the factors are alternated, so that it is affine in each lift
and on one chart equal lifts give `n!` times the pullback. -/
noncomputable def frobeniusCocycle (β : Fin n → R.FrobeniusLift K) :
    Cochain R.Ultraproduct (RelativeChart K L n) n :=
  alternatingProduct fun r j ↦ frobeniusPullback z (β r) (z j)

section Coordinates

include hz

/-- The extended partial derivatives commute. -/
theorem isCommuting_frame : Derivation.IsCommuting (R.frame K z) :=
  fun i j ↦ R.extend_comm _ (hz.isCommuting_partials i j)

/-- **Chain rule.** The pullback of `da` is the sum of the pullbacks of the `dzₘ`, with coefficients
`(∂a/∂zₘ)^p`. -/
theorem frobeniusPullback_eq_sum (β : R.FrobeniusLift K) (a : L) :
    frobeniusPullback z β a = ∑ m, R.frob (partials K z m a) • frobeniusPullback z β (z m) := by
  -- The pullback `P` is a derivation along Frobenius that vanishes on `K`.
  set P := frobeniusPullback z β
  have add (a b) : P (a + b) = P a + P b := by
    -- Each lift gains the carry, and `a^(p-1) da` loses the differential of the carry.
    ext <;> simp [P, frobeniusPullback, oneCochain, PDerivation.apply_add, extend_carry] <;> ring
  have mul (a b) : P (a * b) = R.frob a • P b + R.frob b • P a := by
    -- The product rule holds for the lifts, and for `a^(p-1) da` since `a^p = a a^(p-1)`.
    ext <;> simp [P, frobeniusPullback, oneCochain, PDerivation.apply_mul] <;>
      simp [Algebra.smul_def (R := L), R.frob_eq_smul_pow] <;> ring
  have const (a : K) : P (algebraMap K L a) = 0 := by
    -- On `K` the lifts agree with `β`, whose values are constant.
    ext <;> simp [P, frobeniusPullback, oneCochain,
      mem_constants_of_mem_internalRing subset_rfl (β.apply_mem a) _]
  exact hz.apply_eq_sum_map_smul R.frob add mul const a

variable {β : Fin n → R.FrobeniusLift K}

/-- The Frobenius cocycle is closed. -/
theorem totalDifferential_frobeniusCocycle :
    totalDifferential (R.frame K z) (frobeniusCocycle z β) = 0 := by
  -- The form `a^(p-1) da` is closed, since `d(a^(p-1))` is a multiple of `da`.
  refine totalDifferential_alternatingProduct (isCommuting_frame hz) _ fun _ c s t ↦ ?_
  have power (δ : Derivation K L L) :
      R.extend δ (R.pow (· - 1) (z c)) = -(δ (z c) / z c) • R.pow (· - 1) (z c) := by
    simpa [powPredDiv] using R.extend_powPredDiv one_pos (hz.1.ne_zero c) δ
  simp [Algebra.smul_def, power, hz.isCommuting_partials s t _]
  ring

/-- **The cocycle in other coordinates.** Write `ρ₁ dx₁ ∧ ⋯ ∧ ρₙ dxₙ = J dz`. Then `J^p` times the
cocycle is the alternating product of the pullbacks of the `ρⱼ dxⱼ`. -/
theorem frob_smul_frobeniusCocycle (x ρ : Fin n → L) :
    R.frob (jacobian (partials K z) x * ∏ j, ρ j) • frobeniusCocycle z β =
      alternatingProduct fun s j ↦ R.frob (ρ j) • frobeniusPullback z (β s) (x j) := by
  -- By the chain rule, a matrix with determinant `J^p` changes the pullbacks of the `dzₘ` into
  -- these.
  have chain (s j) : R.frob (ρ j) • frobeniusPullback z (β s) (x j) =
      ∑ m, R.frob (ρ j * partials K z m (x j)) • frobeniusPullback z (β s) (z m) := by
    simp only [frobeniusPullback_eq_sum hz (β s) (x j), Finset.smul_sum, smul_smul, map_mul]
  rw [funext₂ chain, mul_comm, jacobian, ← Matrix.det_mul_column, RingHom.map_det]
  exact (alternatingProduct_sum_smul _).symm

/-- **The coefficients of the cocycle.** Write `ρ₁ dx₁ ∧ ⋯ ∧ ρₙ dxₙ = J dz`, with `ρⱼ xⱼ ∈ S`. Let
the `ρⱼ^p δxⱼ` have bounded poles on `S`, for the local lifts `δ` on the charts of the list `l`.
Then so has `J^p` times each coefficient (indexed by `ξ`) of the value of the cocycle on `l`. -/
theorem frob_mul_frobeniusCocycle_mem {x ρ : Fin n → L} {S : Set L} (regular : ∀ j, ρ j * x j ∈ S)
    {l : List (RelativeChart K L n)}
    (mem : ∀ i ∈ l, ∀ s j, R.frob (ρ j) * (β s).onChart i.basis (x j) ∈ R.boundedPoleRing S) (ξ) :
    R.frob (jacobian (partials K z) x * ∏ j, ρ j) * frobeniusCocycle z β l ξ ∈
      R.boundedPoleRing S := by
  -- The element is a coefficient of the alternating product of the pullbacks of the `ρⱼ dxⱼ`. With
  -- `λᵢ = ρ^p δᵢx` and `α = (ρ x)^(p-1) ρ dx`, such a pullback is `(dλᵢ + α, λᵢ - λᵢ')`.
  let B := R.boundedPoleRing S
  let lift (s j) (i : RelativeChart K L n) := R.frob (ρ j) * (β s).onChart i.basis (x j)
  let α (j t) := (ρ j * partials K z t (x j)) • R.pow (· - 1) (ρ j * x j)
  have pullback (s j) : R.frob (ρ j) • frobeniusPullback z (β s) (x j) =
      oneCochain (R.frame K z) (lift s j, α j) := by
    simp only [α, map_mul (R.pow _), ← smul_mul_smul_comm, ← frob_eq_smul_pow]
    ext <;> simp [lift, frobeniusPullback, oneCochain, mul_add, mul_sub]
  have α_mem (j t) : α j t ∈ B := B.smul_mem (mem_boundedPoleRing_of_mem_internalRing
    (pow_mem_internalRing (regular j) (Nat.sub_le · 1))) _
  show (R.frob _ • frobeniusCocycle z β) l ξ ∈ B.toSubring
  rw [frob_smul_frobeniusCocycle hz, funext₂ pullback]
  exact alternatingProduct_apply_mem
    (fun s j i hi t ↦ add_mem (extend_mem_boundedPoleRing _ (mem i hi s j)) (α_mem j t))
    (fun s j i hi i' hi' ↦ sub_mem (mem i hi s j) (mem i' hi' s j)) ξ

/-- The Cartier operator `Φ` for coordinates `t` of `K` and `z` of `L / K` kills the forms that are
exact on the fibre, also after multiplication by a polynomial `r` of degree `O(p)` in members of
`K`. -/
theorem cartier_mul_eq_zero_of_mem_exactTopForms [CharZero k] [Fintype ι] [DecidableEq ι]
    {t : ι → K} (ht : IsTranscendenceBasis k t) {r y}
    (hr : r ∈ R.internalRingOf K) (hy : y ∈ exactTopForms (R.frame K z)) :
    R.cartier (Sum.elim (algebraMap K L ∘ t) z) (r * y) = 0 := by
  -- The factor is constant on the fibre, so the product is exact.
  have exact : r * y ∈ exactTopForms (R.frame K z) :=
    Submodule.smul_mem _ ⟨r, mem_constants_of_mem_internalRing subset_rfl hr⟩ hy
  -- The kernel of `Φ` is a group that contains each `∂y/∂zⱼ`, hence all exact forms.
  have kills (j y) : R.cartier (Sum.elim (algebraMap K L ∘ t) z) (R.frame K z j y) = 0 :=
    cartier_extend (ht.sumElim_algebraMap hz) (i := .inr j) (by simp [hz.1.partials_apply]) y
  generalize r * y = x at exact
  induction exact using Submodule.iSup_induction' with
  | mem j _ derivative => exact derivative.elim fun y eq ↦ eq ▸ kills j y
  | zero => simp
  | add => simp [*]

end Coordinates

variable (R K m z f) in
/-- The *exact coefficients*: those `a ∈ L` for which the form `(a / φ) dz`, where
`φ = f^((p - 1) / m)`, is exact modulo almost all `p`. They form a vector space over the algebraic
closure of `K` in `L`. -/
def exactCoeffs : Submodule (algebraicClosure K L) L where
  carrier := {a | a • (R.powPredDiv m f)⁻¹ ∈ exactTopForms (R.frame K z)}
  add_mem' ha hb := by simpa only [mem_ofPred_eq, add_smul] using add_mem ha hb
  zero_mem' := by simp
  smul_mem' u a ha := by
    -- Derivations over `K` vanish on a function `u` that is algebraic over `K`.
    have constant (δ : Derivation K L L) : R.extend δ (algebraMap L _ u.1) = 0 := by
      simp [δ.apply_eq_zero_of_mem_algebraicClosure u.2]
    simpa [IntermediateField.smul_def, mul_smul, Algebra.smul_def u.1] using
      (exactTopForms (R.frame K z)).smul_mem ⟨_, constant⟩ ha

/-- **Exact forms have exact coefficients.** In the ultraproduct of the reductions modulo the primes
`p` put `φ = f^((p - 1) / m)`. If `φ y` is a polynomial of degree `O(p)` in members of `K` with
coefficients in `L`, then `φ ∂y/∂zᵢ` is one with exact coefficients (`exactCoeffs`). -/
theorem powPredDiv_mul_extend_mem (hm : 0 < m) (hf : f ≠ 0) (i) {y}
    (hy : R.powPredDiv m f * y ∈ R.boundedPoleRing (range (algebraMap K L))) :
    R.powPredDiv m f * R.extend (partials K z i) y ∈
      R.internalSpan (R.exactCoeffs K m z f) (range (algebraMap K L)) := by
  -- By the Leibniz rule, `φ (a / φ)' = a' + v a` is an exact coefficient.
  set φ := R.powPredDiv m f
  have φ_ne : φ ≠ 0 := powPredDiv_ne_zero hf
  have derivative (a : L) : R.extend (partials K z i) (a • φ⁻¹) =
      (partials K z i a + partials K z i f / f / m * a) • φ⁻¹ := by
    simp [φ, Algebra.smul_def, Derivation.leibniz_inv, R.extend_powPredDiv hm hf]
    field
  have exact (a : L) : partials K z i a + partials K z i f / f / m * a ∈ R.exactCoeffs K m z f :=
    mem_of_eq_of_mem (s := exactTopForms (R.frame K z)) (derivative a).symm
      (apply_mem_exactTopForms (R.frame K z) i _)
  -- The variables come from `K`, so only the coefficients are differentiated.
  rw [R.powPredDiv_mul_extend hm hf]
  exact extend_add_smul_mem_internalSpan (by simp) (fun a _ ↦ exact a)
    (mem_boundedPoleRing_iff.1 hy)

end Cocycle

/-! ### Cochains with bounded poles -/

section Cover

variable (R) in
/-- The Čech–de Rham cochains with bounded poles after multiplication by `φ`, on the open set `S`
and for a set `𝒢` of charts. On a list of charts in `𝒢` with the domains `B₁, …, B_q`, `φ` times
each coefficient of the value has bounded poles on `S ∪ B₁ ∪ ⋯ ∪ B_q`, which stands for the
intersection of these open sets. Other lists carry no condition. -/
noncomputable def boundedPoleCochains (φ : R.Ultraproduct) (S : Set L)
    (𝒢 : Set (RelativeChart K L n)) :
    AddSubgroup (Cochain R.Ultraproduct (RelativeChart K L n) n) where
  carrier :=
    {γ | ∀ l, (∀ i ∈ l, i ∈ 𝒢) → ∀ w, φ * γ l w ∈ R.boundedPoleRing (S ∪ ⋃ i ∈ l, i.domain)}
  add_mem' mem mem' l hl w := by simpa [mul_add] using add_mem (mem l hl w) (mem' l hl w)
  zero_mem' := by simp
  neg_mem' mem l hl w := by simpa using mem l hl w

variable {φ : R.Ultraproduct} {S S' : Set L} {𝒢 𝒢' : Set (RelativeChart K L n)}
  {γ : Cochain R.Ultraproduct (RelativeChart K L n) n}

omit [Algebra k K] [IsScalarTower k K L] in
/-- A cochain with bounded poles still has them on a smaller open set and for fewer charts. -/
theorem mem_boundedPoleCochains_of_subset (hγ : γ ∈ R.boundedPoleCochains φ S 𝒢)
    (hS : S ⊆ S') (h𝒢 : 𝒢' ⊆ 𝒢) : γ ∈ R.boundedPoleCochains φ S' 𝒢' :=
  fun l hl w ↦ boundedPoleRing_le_of_subset (union_subset_union_left _ hS)
    (hγ l (fun i hi ↦ h𝒢 (hl i hi)) w)

omit [Algebra k K] [IsScalarTower k K L] in
/-- A cochain with bounded poles on the part of `S` where `g` is a unit is the sum of cochains with
bounded poles where `g` and where `g⁻¹` is regular. -/
theorem boundedPoleCochains_insert_insert_inv_le (hφ : φ ≠ 0) {g : L} (hg : g ≠ 0) :
    R.boundedPoleCochains φ (insert g (insert g⁻¹ S)) 𝒢 ≤
      R.boundedPoleCochains φ (insert g S) 𝒢 ⊔ R.boundedPoleCochains φ (insert g⁻¹ S) 𝒢 := by
  -- Split off a part `u l w` from each coefficient of `φ γ`. The first summand is `u / φ`.
  intro γ hγ
  choose! u pos neg using fun l hl w ↦ exists_sub_mem_internalSpan hg
    (by simpa only [insert_union, mem_boundedPoleRing_iff] using hγ l hl w)
  simp only [← mem_boundedPoleRing_iff, ← insert_union] at pos neg
  exact AddSubgroup.mem_sup.2 ⟨φ⁻¹ • u, by simpa [boundedPoleCochains, hφ], γ - φ⁻¹ • u,
    by simpa [boundedPoleCochains, hφ, mul_sub], add_sub_cancel ..⟩

variable (hm : 0 < m) (hf : f ≠ 0) (hγ : γ ∈ R.boundedPoleCochains (R.powPredDiv m f) S 𝒢)
include hm hf hγ

/-- Put `φ = f^((p - 1) / m)`. If `φ γ` has bounded poles, so has `φ Dγ`. -/
theorem totalDifferential_mem_boundedPoleCochains :
    totalDifferential (R.frame K z) γ ∈ R.boundedPoleCochains (R.powPredDiv m f) S 𝒢 := by
  -- By the Leibniz rule, derivatives preserve the group `N` of the `y` with `φ y` in `B`.
  intro l hl w
  set φ := R.powPredDiv m f
  set F := R.frame K z
  set B := R.boundedPoleRing (S ∪ ⋃ i ∈ l, i.domain)
  let N := B.toSubring.toAddSubgroup.comap (.mulLeft φ)
  have derivative (i y) (hy : φ * y ∈ B) : φ * R.extend (partials K z i) y ∈ B := by
    rw [R.powPredDiv_mul_extend hm hf]
    exact add_mem (extend_mem_boundedPoleRing _ hy) (B.smul_mem hy _)
  -- The value of `Dγ` on `l` is built from the values of `γ` on parts of `l`.
  have values (l') (le : l' ⊆ l) (w) : γ l' w ∈ N :=
    boundedPoleRing_le_of_subset (by grind [mem_iUnion]) (hγ l' (fun i hi ↦ hl i (le hi)) w)
  have differentials (l') (le : l' ⊆ l) : extDeriv F (γ l') w ∈ N :=
    extDeriv_mem F (fun i w ↦ derivative i _ (values l' le w)) w
  show totalDifferential F γ l ∈ N.comap (Pi.evalAddMonoidHom _ w)
  exact coboundary_mem fun l' le ↦ ⟨differentials l' le, fun _ ↦ values l' le w⟩

variable [CharZero k] [CharZero K] (cover : IsCover k S RelativeChart.domain 𝒢)
  (closed : totalDifferential (R.frame K z) γ = 0)
include hz cover closed

/-- **Vanishing theorem**, by Tate's argument. Put `φ = f^((p - 1) / m)`. On a cover of `S`, a
closed cochain `γ` such that `φ γ` has bounded poles has a primitive `b` such that `φ b` has bounded
poles. The Čech complex is the augmented one: `b` has a global part, its value on the empty list. -/
theorem exists_totalDifferential_eq : ∃ b ∈ R.boundedPoleCochains (R.powPredDiv m f) S 𝒢,
    totalDifferential (R.frame K z) b = γ := by
  -- Let `C T` be the complex of the cochains on the open set `T`.
  set φ := R.powPredDiv m f
  let d := (totalDifferential (ι := RelativeChart K L n) (R.frame K z)).toAddMonoidHom
  let C (T) := R.boundedPoleCochains φ T 𝒢
  have square (δ) : d (d δ) = 0 := totalDifferential_totalDifferential (isCommuting_frame hz) δ
  have stable (T δ) : δ ∈ C T → d δ ∈ C T := totalDifferential_mem_boundedPoleCochains hm hf
  have mono : Monotone C := fun _ _ le _ mem ↦ mem_boundedPoleCochains_of_subset mem le subset_rfl
  -- On a Laurent cover cochains glue and split. So exactness passes from the two parts and their
  -- overlap to the whole.
  have passes (T g) (ne : g ≠ 0) (pos : IsExactOn d (C (insert g T)))
      (neg : IsExactOn d (C (insert g⁻¹ T))) (both : IsExactOn d (C (insert g (insert g⁻¹ T)))) :
      IsExactOn d (C T) := by
    have glue : C T = C (insert g T) ⊓ C (insert g⁻¹ T) := by
      refine (le_inf (mono (by simp)) (mono (by simp))).antisymm fun δ mem l hl w ↦ ?_
      exact mem_boundedPoleRing_of_insert_of_insert_inv ne
        (by simpa [insert_union] using mem.1 l hl w) (by simpa [insert_union] using mem.2 l hl w)
    have split : C (insert g (insert g⁻¹ T)) = C (insert g T) ⊔ C (insert g⁻¹ T) :=
      (boundedPoleCochains_insert_insert_inv_le (powPredDiv_ne_zero hf) ne).antisymm
        (sup_le (mono (by simp [insert_comm g])) (mono (by simp)))
    rw [split] at both
    rw [glue]
    exact .inf square (stable _) (stable _) pos neg both
  -- Inside the chart `i`, putting `i` in front gives a primitive.
  have near (i) (hi : i ∈ 𝒢) (T) (le : (i.domain : Set L) ⊆ Algebra.adjoin k T) :
      IsExactOn d (C T) := by
    intro δ ⟨mem, closed⟩
    have primitive (l) : d (fun l ↦ δ (i :: l)) l = δ l :=
      (sub_eq_zero.1 (congrFun closed (i :: l))).symm
    refine ⟨_, fun l hl w ↦ ?_, funext primitive⟩
    set U := T ∪ ⋃ j ∈ l, j.domain
    have front : φ * δ (i :: l) w ∈ R.boundedPoleRing (i.domain ∪ U) := by
      simpa [U, union_left_comm] using mem (i :: l) (by simpa [hi] using hl) w
    exact boundedPoleRing_mono
      (union_subset (le.trans (Algebra.adjoin_mono subset_union_left)) Algebra.subset_adjoin) front
  exact cover.laurent_induction passes near ⟨hγ, closed⟩

end Cover

end Cartier.Reduction
