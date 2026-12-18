import Lib.Cartier.WeakPositivity
import Lib.Pluricanonical.Moduli.Small
import Lib.Pluricanonical.Kuenneth
import Lib.Projective.Invariants.Bracket

/-!
# An effective fibre power theorem

This file proves that the moduli of a variety of general type with many marked points carry a
regular pluricanonical form with many zeros, and bounds the number of points needed.

Let `R / K` be the function field, in characteristic zero and with `K` algebraically closed in `R`,
of a variety mapped birationally to projective space by its `m`-canonical forms, with moduli `τ` and
coordinates `z` (`HasModuli`). Take independent generic points of it, indexed by `I`.
Their *cross-ratios*, the quotients `[e'] [f'] / [e] [f]` of products of two determinants formed
from the same `2 r` points, the values of `z` at them and the `τ` generate a field `N` over `ℚ`
(`pointedModuli`). If the `τ` are independent, they and the values of `z` are coordinates on `N`,
which permutations of the points permute. All bounds are terms of one rapidly growing sequence `σ`:
the variety is bounded by `σ s`, and derived quantities by later terms.

The theorem (`HasModuli.fibre_power_theorem`): if the `τ` are independent and there are enough
points, a nonzero regular
`|I|! m`-canonical form on `N` vanishes on the poles of each coordinate, and to high order on the
poles of the moduli. Split the points into a long tuple `g` and many tuples of `2 r`. By weak
positivity, forms with bounded poles along those of the coordinates that belong to `g` span all
forms on the power of the other points. Alternation gives a product of determinants. Rearranging a
short tuple multiplies it by a cross-ratio, so it vanishes on their poles. The coordinates of `g`
are algebraic over the cross-ratios of `g`, so up to a denominator they have no other poles. In the
product of such forms over all permutations of `I` the zeros outweigh the poles. It follows that the
fibre power dominates a variety of general type (`HasModuli.fibre_power_dominates_generalType`).
This is the form in the literature, except that independent moduli are given, the target is taken
over `ℚ` and the number of points is bounded. The file is used in
`Lib.Pluricanonical.Moduli.Theorem` and
`New.GeneralType.UniformBounds.ModuliHeight`.

Reference: Abramovich, A high fibered power of a family of varieties of general type dominates a
variety of general type, alg-geom/9604024, Thm 0.1; for curves, the correlation theorem of Caporaso,
Harris, Mazur, Uniformity of rational points, 1997; Viehweg, Zuo, Base spaces of non-isotrivial
families of smooth minimal models, 2002, arXiv math/0103122, Prop. 3.9.
-/

open IntermediateField Set FunctionField Matrix Function Uniform Equiv Size
open scoped Nat

variable {K R L E N I Γ Λ κ : Type} [Field K] [Field R] [Field L] [Field E] [Field N]
  [Algebra K R] [Algebra K L] [Algebra K E] [Algebra E L] [IsScalarTower K E L] [Fintype Γ]
  [Fintype κ] [DecidableEq κ] {σ : GrowthScale} {s n m r : ℕ} {ξ : Fin r → R}
  {z : Fin n → R}

/-- A product over all translates of a tuple does not depend on the tuple. So for `n` tuples `e l`
it is the `n`-th power of the product for one tuple `e₀`. -/
theorem Equiv.Perm.prod_prod_smul_embedding [Fintype I] [DecidableEq I] [Finite Λ] {M : Type}
    [CommMonoid M] (P : (Λ ↪ I) → M) (e : Γ → Λ ↪ I) (e₀ : Λ ↪ I) :
    ∏ ρ : Perm I, ∏ l, P (ρ • e l) = (∏ ρ : Perm I, P (ρ • e₀)) ^ Fintype.card Γ := by
  have same (l) : ∏ ρ : Perm I, P (ρ • e l) = ∏ ρ : Perm I, P (ρ • e₀) := by
    obtain ⟨π, eq⟩ := Perm.exists_smul_eq_embedding e₀ (e l)
    simpa only [← eq, Equiv.coe_mulRight, mul_smul] using
      Equiv.prod_comp (.mulRight π) (P <| · • e₀)
  simp [Finset.prod_comm (s := .univ (α := Perm I)), same]

section Average

variable {k : Type} [Field k] [Algebra k N] {v : κ → N} {c : ℕ}

/-- **Zeros outweigh poles on average.** This is the last step of the fibre power theorem. Here
`w (e, π)` stands for the cross-ratio named by a list `e` of `2 r` points of `I` and a rearrangement
`π` of it; only `w (e, 1) = 1` is used. Fix a tuple `g` of points and lists `e l`, more than `c`
times as many as `g` has cross-ratios. For each permutation `ρ` of `I` let `q ρ` be an `m`-canonical
form. Suppose that its product with any one cross-ratio from each translated list `ρ • e l` has at
most `c` times the poles of the cross-ratios of `ρ • g`. Then the product of the `q ρ` is
regular. -/
theorem FunctionField.prod_mem_pluriforms_of_forall_perm [Fintype I] [DecidableEq I] [Fintype Λ]
    [DecidableEq Λ] {w : CrossRatioIndex I r → N}
    (one : ∀ e, w (e, 1) = 1) {g : Λ ↪ I} {e : Γ → Fin 2 × Fin r ↪ I}
    (many : Fintype.card (CrossRatioIndex Λ r) * c < Fintype.card Γ) {q : Perm I → N}
    (forms : ∀ (ρ : Perm I) (π : Γ → Perm (Fin 2 × Fin r)),
      q ρ * ∏ l, w (ρ • e l, π l) ∈ twistedPluriforms k v m c (w ∘ .map (ρ • g))) :
    ∏ ρ, q ρ ∈ pluriforms k v (Fintype.card (Perm I) * m) := by
  -- At a divisor `O` let `P e ≥ 1` be the largest value of a `w` of the list `e`.
  intro O hO δ tangent
  let ν := O.valuation
  choose π (largest : ∀ e π', ν (w (e, π')) ≤ ν (w (e, π e))) using
    fun e ↦ Finite.exists_max fun π ↦ ν (w (e, π))
  let P (e) := ν (w (e, π e))
  have one_le (e) : 1 ≤ P e := by simpa [one] using largest e 1
  -- The form `q ρ` has zeros from the lists `ρ • e l`, and poles from the lists inside `ρ • g`.
  let Q (ρ : Perm I) := ∏ u : CrossRatioIndex Λ r, P (ρ • u.1.trans g)
  have bound (ρ : Perm I) : ν (q ρ * jacobian δ v ^ m) * ∏ l, P (ρ • e l) ≤ Q ρ ^ c := by
    let y := (q ρ * ∏ l, w (ρ • e l, π (ρ • e l))) * jacobian δ v ^ m
    have poles : ∀ β ∈ O, (∀ u, β * w (.map (ρ • g) u) ∈ O) → β ^ c * y ∈ O := fun β hβ cancels ↦
      mem_of_eq_of_mem (mul_assoc ..).symm (forms ρ _ O hO β hβ cancels δ tangent)
    have le (u : CrossRatioIndex Λ r) : ν (w (u.map (ρ • g))) ≤ Q ρ := calc
      _ ≤ P (ρ • u.1.trans g) := largest (ρ • u.1.trans g) u.2
      _ ≤ Q ρ := Finset.single_le_prod (fun _ _ ↦ one_le _) (Finset.mem_univ u)
    calc _ = ν y := by simp [y, P, mul_right_comm]
      _ ≤ Q ρ ^ c := valuation_le_pow_of_poles_le ν (by simpa [ν] using poles)
        (Finset.one_le_prod fun _ _ ↦ one_le _) le
  -- Multiply over all `ρ`. The product `A` of `P` over the translates is the same for all lists.
  obtain ⟨l₀⟩ : Nonempty Γ := Fintype.card_pos_iff.1 many.pos
  let A := ∏ ρ : Perm I, P (ρ • e l₀)
  have A_ge : 1 ≤ A := Finset.one_le_prod fun _ _ ↦ one_le _
  refine O.mem_of_valuation_le_one _ <|
    (mul_le_iff_le_one_left (pow_pos (one_pos.trans_le A_ge) (Fintype.card Γ))).1 ?_
  calc ν ((∏ ρ, q ρ) * jacobian δ v ^ (Fintype.card (Perm I) * m)) * A ^ Fintype.card Γ
    _ = ∏ ρ, ν (q ρ * jacobian δ v ^ m) * ∏ l, P (ρ • e l) := by
      simp [Finset.prod_mul_distrib, Perm.prod_prod_smul_embedding P e (e l₀), A, pow_mul']
    _ ≤ ∏ ρ, Q ρ ^ c := Finset.prod_le_prod fun ρ _ ↦ bound ρ
    _ = A ^ (Fintype.card (CrossRatioIndex Λ r) * c) := by
      rw [Finset.prod_pow, Perm.prod_prod_smul_embedding P _ (e l₀), pow_mul]
    _ ≤ A ^ Fintype.card Γ := pow_le_pow_right₀ A_ge many.le

end Average

/-! ### The fibre power theorem -/

namespace Shafarevich

variable {p : ℕ} {τ : Fin p → K} {ε : I → R →ₐ[K] L}

/-- **Splitting the points** for the fibre power theorem. Let the bounds `σ s` grow so fast that
each is absorbed at the next level (`hσ`), and let `0 < r ≤ σ s`. At least `σ (s + 200)` points
split into lists of `2 r` points and a tuple of between `σ (s + 10)` and `σ (s + 20)` points, with
more than `σ (s + 100)` lists for each cross-ratio of the tuple. The first two bounds are those of
`HasModuli.exists_mul_prod_mem_of_poles_le`; the third makes the zeros outweigh the poles. -/
theorem exists_equiv_lists_sum_tuple [Fintype I] (hσ : σ.Absorbs id) (r_pos : 0 < r)
    (r_le : r ≤ σ s) (many : σ (s + 200) ≤ Fintype.card I) :
    ∃ A J, σ (s + 10) ≤ A ∧ A ≤ σ (s + 20) ∧
      Fintype.card (CrossRatioIndex (Fin A) r) * σ (s + 100) < J ∧
      Nonempty (Fin J × Fin 2 × Fin r ⊕ Fin A ≃ I) := by
  -- Set `σ (s + 10)` points aside and divide the number of the others by `2 r` with remainder.
  have pos : 0 < 2 * r := by omega
  let rest := Fintype.card I - σ (s + 10)
  let A := σ (s + 10) + rest % (2 * r)
  let C := Fintype.card (CrossRatioIndex (Fin A) r)
  have short : A ≤ σ (s + 20) := (add_le_add_right (rest.mod_lt pos).le _).trans (by small)
  have C_le : C ≤ σ (s + 50) := card_crossRatioIndex_le.trans (by simpa using by small)
  have room : (C * σ (s + 100) + 1) * (2 * r) + σ (s + 10) ≤ Fintype.card I :=
    many.trans' (by small)
  have count : rest / (2 * r) * (2 * r) + A = Fintype.card I := by
    grind [rest.mod_add_div' (2 * r)]
  exact ⟨A, _, le_self_add, short, (Nat.le_div_iff_mul_le pos).2 (Nat.le_sub_of_add_le room),
    Fintype.card_eq.1 (by simpa using count)⟩

variable [CharZero L]

variable (ξ τ z ε) in
/-- The field of the moduli of the variety with the marked points `ε i`. It is generated by their
cross-ratios, the values of the coordinates `z` at them, and the moduli `τ` of the variety. -/
noncomputable abbrev pointedModuli : IntermediateField ℚ L :=
  adjoin ℚ (range (crossRatio (ε · ∘ ξ)) ∪ fibrePowerParameters (range τ) z ε)

variable (ξ τ z ε) in
/-- The coordinates of a tuple `g` of marked points: the values at these points of the coordinates
`z` of the variety, and its moduli `τ`. They are taken in the field of the moduli of the marked
variety. When the other points vary, they are the coordinates of the base. -/
noncomputable abbrev tupleCoordinates (g : Λ → I) (l : Λ × Fin n ⊕ Fin p) :
    pointedModuli ξ z τ ε :=
  ⟨Sum.elim (uncurry fun a ↦ ε (g a) ∘ z) (algebraMap K L ∘ τ) l,
    subset_adjoin ℚ _ (.inr (by cases l <;> simp [uncurry]))⟩

-- The coordinates `𝐭 g` of a tuple `g`, those `𝐯` of all points, and the cross-ratios `𝐰`.
local notation "𝐭" => tupleCoordinates ξ z τ ε
local notation "𝐯" => tupleCoordinates ξ z τ ε (@id I)
local notation "𝐰" => fun u ↦
  (Subtype.mk _ (subset_adjoin ℚ _ <| Or.inl (mem_range_self u)) : pointedModuli ξ z τ ε)

/-- In `L` the coordinates `𝐯` are the moduli `τ` and the values of `z` at the points. -/
theorem image_range_tupleCoordinates :
    algebraMap _ L '' range 𝐯 = fibrePowerParameters (range τ) z ε := by
  rw [← range_comp, fibrePowerParameters, ← range_comp, union_comm, ← Sum.elim_range]
  rfl

/-- **Symmetry**, needed to alternate forms over the points. Mark points `ε i` on the variety of
`R / K`. Let `N` be the field generated by their cross-ratios, the values of the coordinates `z` at
them and the constants `τ` (`pointedModuli`); let these values and the `τ` be a transcendence basis
`𝐯` of `N`. Split the points into a tuple `g` and the others `f`. Let the homomorphism `α` fix the
points `g` and permute the points `f` by `π`. Then it preserves the `m`-canonical forms on `N`
whose poles are at most `c` times the polar divisor of the coordinates `𝐭 g` of `g`. -/
theorem map_mem_twistedPluriforms_tupleCoordinates [Fintype I] [DecidableEq I]
    (basis : IsTranscendenceBasis ℚ 𝐯) {A : Type} {f : A → I} {g : Λ → I}
    (split : Bijective (Sum.elim f g)) (α : L →ₐ[K] L) {π : Perm A}
    (moves : ∀ i a, α (ε (f i) a) = ε (f (π i)) a)
    (fixes : ∀ l a, α (ε (g l) a) = ε (g l) a) {c a} (ha : a ∈ twistedPluriforms ℚ 𝐯 m c (𝐭 g)) :
    α a ∈ (twistedPluriforms ℚ 𝐯 m c (𝐭 g)).map (val _).toLinearMap := by
  -- So `α` permutes all points, by `ρ`.
  let points := Equiv.ofBijective _ split
  let ρ := points.permCongr (π.sumCongr 1)
  have moves_all (i a) : α (ε i a) = ε (ρ i) a := by
    obtain ⟨l | l, rfl⟩ := points.surjective i
    · simpa [ρ] using! moves l a
    · simpa [ρ] using! fixes l a
  -- It maps the finite set `S` of generators into itself, hence onto itself. So it restricts to an
  -- automorphism `β` of `N`.
  let S := range (crossRatio (ε · ∘ ξ)) ∪ fibrePowerParameters (range τ) z ε
  have into : MapsTo α S S := by
    rintro _ (⟨u, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨⟨i, c⟩, rfl⟩)
    · exact .inl ⟨_, (map_crossRatio α ρ.toEmbedding (by simp [moves_all]) u).symm⟩
    · exact .inr (.inl ⟨a, ha, (α.commutes a).symm⟩)
    · exact .inr (.inr ⟨(ρ i, c), (moves_all ..).symm⟩)
  have onto : α '' S = S :=
    (((toFinite S).injOn_iff_bijOn_of_mapsTo into).1 α.injective.injOn).image_eq
  let α₀ := α.toRingHom.toRatAlgHom
  have image : (adjoin ℚ S).map α₀ = adjoin ℚ S := (adjoin_map ..).trans (congrArg _ onto)
  let β : adjoin ℚ S ≃ₐ[ℚ] adjoin ℚ S := (equivMap _ α₀).trans (equivOfEq image)
  -- This permutes the coordinates and fixes those of `g`.
  have permutes : β ∘ 𝐯 = 𝐯 ∘ Equiv.sumCongr (ρ.prodCongr 1) 1 := funext fun l ↦
    Subtype.ext (show α (𝐯 l) = _ by cases l <;> simp [moves_all, uncurry])
  have fixed : β ∘ 𝐭 g = 𝐭 g := funext fun l ↦
    Subtype.ext (show α (𝐭 g l) = _ by cases l <;> simp [fixes, uncurry])
  have form : β a ∈ twistedPluriforms ℚ (β ∘ 𝐯) m c (β ∘ 𝐭 g) :=
    map_mem_twistedPluriforms inferInstance basis β ha
  rw [fixed, permutes, twistedPluriforms_comp_equiv] at form
  exact ⟨β a, form, rfl⟩

omit [Fintype Γ] in
/-- Split the points into a tuple `g` and the others `f`. The coordinates of `g`, followed by the
values of `z` at the points `f`, are all the coordinates `𝐯` in another order. -/
theorem exists_sumElim_tupleCoordinates_eq {f : Γ → I} {g : Λ → I}
    (split : Bijective (Sum.elim f g)) :
    ∃ order : _ ≃ _, Sum.elim (𝐭 g) (𝐯 ∘ .inl ∘ Prod.map f id) = 𝐯 ∘ order := by
  -- Join the values at the points `g` and `f` to the values at all points, and keep the moduli.
  let points : Γ × Fin n ⊕ Λ × Fin n ≃ I × Fin n :=
    (sumProdDistrib ..).symm.trans ((Equiv.ofBijective _ split).prodCongr (.refl _))
  let regroup : (Λ × Fin n ⊕ Fin p) ⊕ Γ × Fin n ≃ (Γ × Fin n ⊕ Λ × Fin n) ⊕ Fin p :=
    (sumComm ..).trans (sumAssoc ..).symm
  refine ⟨regroup.trans (points.sumCongr (.refl _)), funext ?_⟩
  -- On each of the three blocks both sides are the same value by definition.
  rintro ((_ | _) | _) <;> rfl

namespace HasModuli

variable [CharZero K] {b : Finset K} (h : HasModuli σ s m b ξ (range τ) z)
include h

omit [CharZero K] in
/-- For independent generic points `ε`, the field `pointedModuli` is generated by roots of equations
of degree and logarithmic height at most `σ t` over its coordinates `𝐯`, for any `t ≥ s`, since the
cross-ratios are such roots. -/
theorem adjoin_smallPolyRoots_tupleCoordinates (free : IsFreeFamily K ε) {t : ℕ} (le : s ≤ t) :
    adjoin ℚ (smallPolyRoots (σ t) (range 𝐯)) = ⊤ := by
  refine eq_top_mono (adjoin.mono _ _ _ fun a ha ↦ ?_) (adjoin_preimage_val_eq_top ℚ _)
  rw [← map_mem_smallPolyRoots_iff (algebraMap _ L).injective, image_range_tupleCoordinates]
  obtain ratio | coordinate := ha
  · exact mem_smallPolyRoots_of_le (h.crossRatio_subset free ratio) le
  · exact mem_smallPolyRoots_of_mem coordinate

/-- **Coordinates on the space of marked varieties.** Let the moduli `τ` of the variety be
algebraically independent. For independent generic points `ε`, the values of `z` at the points and
the `τ` are a transcendence basis `𝐯` of the field `pointedModuli` over `ℚ`. -/
theorem isTranscendenceBasis_tupleCoordinates (free : IsFreeFamily K ε)
    (independent : AlgebraicIndependent ℚ τ) : IsTranscendenceBasis ℚ 𝐯 := by
  -- They are independent, as the points are free over `K`, and roots over them generate.
  have independent_v : AlgebraicIndependent ℚ 𝐯 :=
    .of_comp (val _) (independent.sumElim_comp (free h.fibre))
  exact isTranscendenceBasis_of_mem_smallPolyRoots (g := σ s) (S := ∅) independent_v
    (h.adjoin_smallPolyRoots_tupleCoordinates free le_rfl) (by simp)

omit [CharZero K] in
/-- Conversely, the coordinates of a tuple `g` of at least `σ s` independent generic points have
equations of degree and logarithmic height at most `σ s` over the cross-ratios of `g`. -/
theorem tupleCoordinates_mem_smallPolyRoots (free : IsFreeFamily K ε) [Fintype Λ] (g : Λ ↪ I)
    (long : σ s ≤ Fintype.card Λ) (l) :
    𝐭 g l ∈ smallPolyRoots (σ s) (range (𝐰 ∘ .map g)) := by
  -- In `L` this is part of the definition of moduli.
  have parameter : ↑(𝐭 g l) ∈ fibrePowerParameters (range τ) z (ε ∘ g) := by
    cases l <;> simp [uncurry]
  rw [← map_mem_smallPolyRoots_iff (algebraMap _ L).injective, ← range_comp]
  simpa only [comp_def, IntermediateField.algebraMap_apply] using!
    h.parameters_subset (free.comp g.injective) long parameter

variable [CharZero E] [IsIntegrallyClosedIn K R] [Fintype I] [DecidableEq I]
  (hε : IsFibrePower E ε) (independent : AlgebraicIndependent ℚ τ)
include hε independent

section Split

variable [Fintype Λ] {g : Λ ↪ I}

open Submodule in
/-- **Weak positivity on the space of marked varieties.** Let `N` be the field of the moduli of the
marked variety, with the coordinates `𝐯`, the `τ` being independent. Split the points into
a tuple `g` of at least `2 r` points
and the others `f`. Let the field `F` contain the points `g`, and let `L / F` be the function field
of the power of the variety with the factors `f`. Let `H` be the polar divisor of the coordinates of
`g` (`tupleCoordinates`), and `c` their number. Then the sections `T` of `m (K + (c + 2) H)` on `N`
span the regular `m`-canonical forms of `L / F`: forms on the fibre extend with few poles. -/
theorem span_twistedPluriforms_tupleCoordinates (long : 2 * r ≤ Fintype.card Λ) [DecidableEq Γ]
    {f : Γ → I} (split : Bijective (Sum.elim f g)) {F : IntermediateField E L}
    (mem_F : ∀ l a, ε (g l) a ∈ F) (power : IsFibrePower F (ε ∘ f)) :
    let T := twistedPluriforms ℚ 𝐯 m ((Fintype.card (Λ × Fin n ⊕ Fin p) + 2) * m) (𝐭 g)
    span F (T.map (val _).toLinearMap) = pluriforms F (uncurry ((ε ∘ f) · ∘ z)) m := by
  -- The coordinates `𝐯` consist of those of `g`, called `t`, and those of the other points, called
  -- `y`, in another order.
  classical
  intro T
  set t := 𝐭 g
  let y := 𝐯 ∘ .inl ∘ Prod.map f id
  obtain ⟨order, eq⟩ : ∃ order : _ ≃ _, Sum.elim t y = 𝐯 ∘ order :=
    exists_sumElim_tupleCoordinates_eq split
  -- View `N` as fibred over the field `W` of the `t`. By weak positivity the sections span the
  -- forms of `N / W`.
  let N := pointedModuli ξ z τ ε
  let W := adjoin ℚ (range t)
  have reordered : IsTranscendenceBasis ℚ (Sum.elim t y) := eq ▸
    (h.isTranscendenceBasis_tupleCoordinates hε.2.restrictScalars independent).comp_equiv order
  obtain ⟨ht, hy : IsTranscendenceBasis W y⟩ := reordered.adjoin_of_sumElim
  have fg : Algebra.EssFiniteType ℚ N := inferInstance
  have positivity : span W (twistedPluriforms ℚ (Sum.elim t y) m _ t) = pluriforms W y m :=
    span_twistedPluriforms_eq ht fg hy h.pos
  replace positivity : span W T = pluriforms W y m := by
    rwa [eq, twistedPluriforms_comp_equiv] at positivity
  -- Make `F` an extension of `W`.
  have base : ∀ l, ↑(t l) ∈ F
    | .inl q => mem_F q.1 _
    | .inr i => (algebraMap K F _).2
  have inside : W ≤ (F.restrictScalars ℚ).comap N.val := adjoin_le_iff.2 (range_subset_iff.2 base)
  let : Algebra W F := ((algebraMap W L).codRestrict F (inside ·.2)).toAlgebra
  have : IsScalarTower W F L := .of_algebraMap_eq fun _ ↦ rfl
  -- By Cramer's rule the cross-ratios generate `L` over `F`. They lie in the image `j` of `N`.
  have cramer :
      invariantField F (ε · ∘ ξ) = ⊤ := h.invariantField_eq_top hε.2.restrictScalars g long
    (fun _ _ ↦ ⟨⟨_, mem_F _ _⟩, rfl⟩) f power.adjoin_eq_top
  let j := IsScalarTower.toAlgHom W N L
  have top : adjoin F (range j) = ⊤ :=
    eq_top_mono (adjoin.mono _ _ _ (range_subset_iff.2 fun u ↦ ⟨𝐰 u, rfl⟩)) cramer
  -- So `L / F` is a base change of `N / W`, as `y` gives coordinates on both.
  have := FinTrdeg.of_isTranscendenceBasis hy
  have model : IsFieldBaseChange F j := .of_trdeg_le top <|
    hy.cardinalMk_eq_trdeg.ge.trans (power.isTranscendenceBasis h.fibre).cardinalMk_eq_trdeg.le
  -- The forms of a base change are spanned by those of `N / W`, hence by `T`.
  calc span F (j '' T) = span F (j '' pluriforms W y m) := by rw [← positivity, span_image_span]
    _ = pluriforms F (j ∘ y) m := (pluriforms_baseChange fg.tower_top hy model).symm

variable {d : Γ → Fin 2 × Fin r ↪ I} (split : Bijective (Sum.elim (uncurry (d · ·)) g))
include split

open Submodule in
/-- **Viehweg's trick**: a form that keeps its bound on poles when it is multiplied by many
cross-ratios. Take independent generic points of the `m`-canonical image, and let `N` be the field
of the moduli of the marked variety, with the coordinates `𝐯` and the cross-ratios `𝐰`; the moduli
`τ` are algebraically independent over `ℚ`. Split the points into lists `d γ` of `2 r` points and a
tuple `g` of at least `2 r` points. Let `H` be the polar divisor of the coordinates of `g`
(`tupleCoordinates`), and `c` their number. There is an `m`-canonical form `q ≠ 0` on `N` whose
product with any one cross-ratio of each list, named by a rearrangement `π γ` of the list, is a
section of `m (K + (c + 2) H)`. -/
theorem exists_mul_prod_mem_twistedPluriforms (long : 2 * r ≤ Fintype.card Λ) :
    ∃ q ≠ 0, ∀ π : Γ → Perm (Fin 2 × Fin r), q * ∏ γ, 𝐰 (d γ, π γ) ∈ twistedPluriforms ℚ 𝐯 m
      ((Fintype.card (Λ × Fin n ⊕ Fin p) + 2) * m) (𝐭 g) := by
  -- Over the field `F` of the points `g`, the field `L` is the power of the other points `f`.
  classical
  set f := uncurry (d · ·)
  let F := adjoin E (⋃ l, range (ε (g l)))
  have mem_F (l a) : ε (g l) a ∈ F := subset_adjoin E _ (mem_iUnion_of_mem l ⟨a, rfl⟩)
  have power : IsFibrePower F (ε ∘ f) := hε.tower_top (fieldRange_val F) split
  -- The sections `T` span the forms of `L / F`, as do the products of copies `P` of a basis `ω`.
  set T₀ := twistedPluriforms ℚ 𝐯 m ((Fintype.card (Λ × Fin n ⊕ Fin p) + 2) * m) (𝐭 g)
  let T := (T₀.map (val _).toLinearMap).toAddSubgroup
  obtain ⟨ω, linear, hω, same⟩ := h.exists_span_eq_and_crossRatio_eq h.fibre ε
  set P := (ε · ∘ ω)
  have general : InGeneralPosition P := hε.2.restrictScalars.inGeneralPosition linear
  have spans : span F T = span F (range fun c : _ → Fin r ↦ ∏ i, P (f i) (c i)) :=
    (h.span_twistedPluriforms_tupleCoordinates hε independent long split mem_F power).trans
      (power.pluriforms_eq_span h.fg h.fibre hω)
  -- The permutations `α` of the points `f` fix `g`, so they preserve `T`.
  choose α (hα : ∀ (π : Perm _) i a, α π (ε (f i) a) = ε (f (π i)) a) using
    fun π : Perm _ ↦ power.exists_algHom (power.2.comp π.injective)
  have stable (π) : ∀ a ∈ T, α π a ∈ T := by
    rintro _ ⟨a, ha, rfl⟩
    exact map_mem_twistedPluriforms_tupleCoordinates
      (h.isTranscendenceBasis_tupleCoordinates hε.2.restrictScalars independent) split
      ((α π).restrictScalars K) (hα π) (fun l a ↦ (α π).commutes ⟨_, mem_F l a⟩) ha
  -- Alternate: up to one factor `a`, the product of the determinants of all blocks lies in `T`,
  -- for every arrangement of the points `f`.
  let e := prodAssoc Γ (Fin 2) (Fin r)
  obtain ⟨a, a_ne, mem⟩ : ∃ a ≠ (0 : F), ∀ π : Perm _, a • blockProduct (P ∘ f) (π ∘ e) ∈ T :=
    exists_smul_blockProduct_mem (p := P ∘ f) α (fun π i _ ↦ hα π i _) stable spans e
  -- Rearrange each list `d γ` by its own `π γ`, and group the blocks by lists. This gives forms
  -- `Φ π`.
  have grouped (π : Γ → Perm _) :
      blockProduct (P ∘ f) (prodCongrRight π ∘ e) = ∏ γ, blockProduct P (d γ ∘ π γ) :=
    Fintype.prod_prod_type _
  choose Φ (form : ∀ π, Φ π ∈ T₀)
    (hΦ : ∀ π, Φ π = (a : L) * ∏ γ, blockProduct P (d γ ∘ π γ)) using
    fun π ↦ grouped π ▸ mem (prodCongrRight π)
  -- Hence `Φ π` is the product of `Φ 1 ≠ 0` with one cross-ratio of each list.
  have list_ne (γ) : blockProduct P (d γ) ≠ 0 := general.blockProduct_ne_zero (d γ).injective
  have rearranged (γ) (π : Perm _) :
      blockProduct P (d γ ∘ π) = blockProduct P (d γ) * crossRatio (ε · ∘ ξ) (d γ, π) := by
    rw [same, crossRatio, mul_div_cancel₀ _ (list_ne γ)]
  have Φ_one : Φ 1 = (a : L) * ∏ γ, blockProduct P (d γ) := hΦ 1
  have ratio (π) : Φ π = Φ 1 * ∏ γ, 𝐰 (d γ, π γ) := Subtype.ext <| calc
    (Φ π : L) = a * ∏ γ, blockProduct P (d γ) * crossRatio (ε · ∘ ξ) (d γ, π γ) := by
      simp only [hΦ π, rearranged]
    _ = _ := by simp [Φ_one, Finset.prod_mul_distrib, mul_assoc]
  have Φ_ne : Φ 1 ≠ 0 := Subtype.coe_ne_coe.1 <| by
    simp [Φ_one, a_ne, Finset.prod_eq_zero_iff, list_ne]
  exact ⟨Φ 1, Φ_ne, fun π ↦ ratio π ▸ form π⟩

/-- **A form with poles along the cross-ratios of few points and zeros along those of many.** Split
independent generic points into lists `d γ` of `2 r` points and a tuple `g` of between `σ (s + 10)`
and `σ (s + 20)` points. Here `σ` is a fast increasing sequence, and `σ s` bounds `m` and the
degrees and logarithmic heights of the equations for the moduli `τ`, which are algebraically
independent over `ℚ`. There is an `m`-canonical form `q ≠ 0`, on the field of the moduli of the
marked variety, with this property. Multiply it by one cross-ratio of each list and by a function
`y` whose poles are at most `σ (s + 10)` times those of the coordinates of `g` (`tupleCoordinates`).
Then the poles of the product are at most `σ (s + 100)` times those of the cross-ratios of `g`. So
zeros and poles are both measured by cross-ratios, and can be compared. The offsets only leave room
for the estimates. -/
theorem exists_mul_prod_mem_of_poles_le (hσ : σ.Absorbs id)
    (long : σ (s + 10) ≤ Fintype.card Λ) (short : Fintype.card Λ ≤ σ (s + 20)) :
    ∃ q ≠ 0, ∀ y ∈ polesLE ℚ (𝐭 g) (σ (s + 10)), ∀ π : Γ → Perm (Fin 2 × Fin r),
      q * y * ∏ γ, 𝐰 (d γ, π γ) ∈ twistedPluriforms ℚ 𝐯 m (σ (s + 100)) (𝐰 ∘ .map g) := by
  -- The `c` coordinates `t` of `g` are small over its cross-ratios `w'`, so they have a denominator
  -- `a`.
  let t := 𝐭 g
  let c := Fintype.card (Λ × Fin n ⊕ Fin p)
  let w' := 𝐰 ∘ .map g
  have root (l) : t l ∈ smallPolyRoots (σ s) (range w') :=
    h.tupleCoordinates_mem_smallPolyRoots hε.2.restrictScalars g (long.trans' (by small)) l
  obtain ⟨a, -, a_ne, poles : a ∈ polesLE ℚ w' (c * σ s),
      multiples : ∀ l, a * t l ∈ polesLE ℚ w' (c * σ s)⟩ :=
    exists_mul_mem_polesLE_of_mem_smallPolyRoots (A := ℚ) (S := ∅) (d := c * σ s)
      (fun l ↦ by simpa using root l) le_rfl
  -- Multiply the form `q` with poles along `t` by a power of `a`.
  obtain ⟨q, q_ne, form : ∀ π : Γ → Perm (Fin 2 × Fin r), q * ∏ γ, 𝐰 (d γ, π γ) ∈
      twistedPluriforms ℚ 𝐯 m ((c + 2) * m) t⟩ :=
    h.exists_mul_prod_mem_twistedPluriforms hε independent split
      (long.trans' (by small [h.r_le]))
  let l := σ (s + 10) + (c + 2) * m
  refine ⟨a ^ l * q, by simp [a_ne, q_ne], fun y hy π ↦ ?_⟩
  -- The factor `y` raises the poles to `l` times those of `t`, and `a ^ l` moves them to `w'`.
  set W := ∏ γ, 𝐰 (d γ, π γ)
  have along_t : y * (q * W) ∈ twistedPluriforms ℚ 𝐯 m l t := mul_mem_twistedPluriforms hy (form π)
  have along_w' : a ^ l * (y * (q * W)) ∈ twistedPluriforms ℚ 𝐯 m (c * σ s * l) w' :=
    pow_mul_mem_twistedPluriforms poles multiples along_t
  -- Here `c = |Λ| n + p`, with `|Λ| ≤ σ (s + 20)`, `n, m ≤ σ s` and `p ≤ σ (s + 7)`. Each sum or
  -- product of such bounds is absorbed at the next level.
  have c_le : c ≤ σ (s + 30) := by
    simpa [c] using by small [h.le_of_injective hσ independent.injective, h.n_le]
  have order : c * σ s * l ≤ σ (s + 100) := by small [l, h.m_le]
  convert twistedPluriforms_mono order along_w' using 1
  ring

end Split

variable (hσ : σ.Absorbs id)
include hσ

/-- **Fibre power theorem.** Mark many independent generic points on a geometrically irreducible
variety of general type with independent moduli `τ`. The field `N` of the moduli has a
regular pluricanonical form that
vanishes on the poles of its coordinates `𝐯`. Bounds are terms of a fast increasing sequence `σ`.
Let `σ s` bound `m` and the degrees and logarithmic heights of the equations for the moduli,
and let there be at least `σ (s + 200)` points (a crude count). Put `l = |I|! m`. Then some
`l`-canonical form `q ≠ 0` is regular, also after multiplication by a coordinate, or by `c ^ l` for
any function `c` whose poles are at most `σ (s + 8)` times those of the moduli `𝐯 ∘ inr` of the
unmarked variety. -/
theorem fibre_power_theorem (many : σ (s + 200) ≤ Fintype.card I) :
    let l := (Fintype.card I)! * m
    ∃ q ≠ 0, (∀ a ∈ insert 1 (range 𝐯), q * a ∈ pluriforms ℚ 𝐯 l) ∧
      ∀ c ∈ polesLE ℚ (𝐯 ∘ .inr) (σ (s + 8)), q * c ^ l ∈ pluriforms ℚ 𝐯 l := by
  -- Split the points into `J` lists `d γ` of `2 r` and a tuple `g` of length `A`.
  obtain ⟨A, J, long, short, many_lists, ⟨split⟩⟩ :=
    exists_equiv_lists_sum_tuple hσ (h.one_mem.elim fun a _ ↦ a.pos) h.r_le many
  let d (γ) := (Embedding.sectR γ _).trans (Embedding.inl.trans split.toEmbedding)
  let g := Embedding.inr.trans split.toEmbedding
  -- Each translate of the splitting has a form `q ρ`. Let `t ρ` be the coordinates of `ρ • g`.
  let t (ρ : Perm I) := 𝐭 ⇑(ρ • g)
  have translate (ρ : Perm I) : Bijective (Sum.elim (uncurry ((ρ • d) · ·)) ⇑(ρ • g)) := by
    convert (split.trans ρ).bijective
    ext (_ | _) <;> rfl
  choose q q_ne (forms : ∀ ρ : Perm I, ∀ y ∈ polesLE ℚ (t ρ) (σ (s + 10)),
      ∀ π : Fin J → Perm _, q ρ * y * ∏ γ, 𝐰 (ρ • d γ, π γ) ∈
        twistedPluriforms ℚ 𝐯 m (σ (s + 100)) (𝐰 ∘ .map (ρ • g))) using
    fun ρ ↦ h.exists_mul_prod_mem_of_poles_le hε independent (translate ρ) hσ
      (by simpa) (by simpa)
  have one (o) : 𝐰 (o, 1) = 1 := Subtype.ext <| by
    simpa [crossRatio] using (hε.2.restrictScalars.inGeneralPosition
      h.linearIndependent).blockProduct_ne_zero o.injective
  -- Multiply the `q ρ`: there are so many lists that the zeros outweigh the poles. Each `q ρ` may
  -- carry a factor `y ρ` with poles along `t ρ`.
  have regular (y : Perm I → _) (hy : ∀ ρ, y ρ ∈ polesLE ℚ (t ρ) (σ (s + 10))) :
      (∏ ρ, q ρ) * ∏ ρ, y ρ ∈ pluriforms ℚ 𝐯 (Fintype.card (Perm I) * m) :=
    Finset.prod_mul_distrib (f := q) ▸ prod_mem_pluriforms_of_forall_perm one
      (by simpa only [Fintype.card_fin] using many_lists)
      fun ρ ↦ forms ρ _ (hy ρ)
  refine ⟨∏ ρ, q ρ, by simp [Finset.prod_eq_zero_iff, q_ne], fun a ha ↦ ?_, fun c hc ↦ ?_⟩
  · -- Every coordinate belongs to some translate `ρ • g`. Give it to that `q ρ` alone.
    obtain ⟨ρ, poles⟩ : ∃ ρ : Perm I, a ∈ polesLE ℚ (t ρ) 1 := by
      obtain rfl | ⟨⟨i, j⟩ | l, rfl⟩ := ha
      · exact ⟨1, one_mem_polesLE⟩
      · let o : Fin A := ⟨0, (σ.one_le _).trans long⟩
        have moved : t (swap (g o) i) (.inl (o, j)) = 𝐯 (.inl (i, j)) := by simp [t]
        exact ⟨swap (g o) i, moved ▸ self_mem_polesLE _⟩
      · exact ⟨1, self_mem_polesLE (x := t 1) (.inr l)⟩
    have factor (ρ') : Pi.mulSingle (M := fun _ ↦ _) ρ a ρ' ∈ polesLE ℚ (t ρ') (σ (s + 10)) := by
      obtain rfl | ne := eq_or_ne ρ' ρ
      · simpa using polesLE_mono (σ.one_le _) poles
      · simpa [ne] using one_mem_polesLE
    simpa [Fintype.card_perm] using regular _ factor
  · -- The moduli belong to all translates. Give `c ^ m` to each `q ρ`.
    have order : m • σ (s + 8) ≤ σ (s + 10) := by simpa using by small [h.m_le]
    have poles : c ^ m ∈ polesLE ℚ (𝐯 ∘ .inr) (σ (s + 10)) :=
      polesLE_mono order (SetLike.pow_mem_graded m hc)
    simpa [Fintype.card_perm, pow_mul'] using
      regular (fun _ ↦ c ^ m) fun ρ ↦ polesLE_comp_le (x := t ρ) .inr poles

/-- **Fibre power theorem, birational form** (correlation), with bounds: a high fibre power
dominates a variety of general type. Let `ξ` be the generic point of the birational `m`-canonical
image of a geometrically irreducible variety with independent moduli `τ`, and let `m` and the
degrees and logarithmic heights of their equations be at most `σ s`. Take at least `σ (s + 200)`
independent copies `ε i ∘ ξ`. Then the `|I|! m`-canonical map of the field of their moduli over `ℚ`
is generically finite. -/
theorem fibre_power_dominates_generalType (many : σ (s + 200) ≤ Fintype.card I) :
    HasBigPluricanonicalSystem ℚ (pointedModuli ξ z τ ε) ((Fintype.card I)! * m) := by
  -- Take coordinates `𝐯` among the generators.
  have basis : IsTranscendenceBasis ℚ 𝐯 :=
    h.isTranscendenceBasis_tupleCoordinates hε.2.restrictScalars independent
  -- By the fibre power theorem some `q (d𝐯)^l ≠ 0` and its multiples by the `𝐯 i` are regular.
  obtain ⟨q, q_ne, zeros, -⟩ := h.fibre_power_theorem hε independent hσ many
  exact .of_mul_mem inferInstance basis q_ne basis zeros

end HasModuli

end Shafarevich
