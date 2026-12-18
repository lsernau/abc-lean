import Lib.LinearAlgebra.Subspace.Chain
import New.Vojta.Foliation.SecondFundamentalForm
import New.Vojta.Foliation.FoliatedPoint

/-!
# Leaves that carry no form of low height are algebraic

This file is the case of the induction in `Foliation.Main` (for step 10 of the overview)
complementary to `Foliation.Darboux`. It is an arithmetic analogue of the algebraicity criteria for
foliations of Bost and of Bogomolov and McQuillan. Let `W` be a foliation of rank `r` at a generic
point `t` (`IsFoliation`), with a frame `G`; the bounds `𝓈 s`, `A` and `J` are as in
`Foliation.GenericPoint`, and `η = J / 𝓈 s > 0` is a small share of `J`. Numbers `g`
measure a tangent vector `u` by the norm `‖u‖` of `dg(u) / g`. A form on the image of `W` has
*height* at most `η` if its log operator norms average at
most `η`. On a line `k u` a nonzero form has as height the average of `-log ‖u‖`, so height above
`η` means that `u` is small: it is positivity of `W`. *First integrals* are numbers with derivative
zero along `W`.

Main result (`hasRelationOverFirstIntegrals`): let `r ≤ 𝓈.dim s` and `𝓈 (s + 40) ≤ A`. If no nonzero
form has height at most `4 η`, for each small algebraic family `g` with the bound `𝓈 (s + 30)`
(`HasNoShortForm`), then any `r + 1` small algebraic numbers with the bound `𝓈 s` satisfy an
equation of bounded size over first integrals. As with Wronskians, functions are linearly dependent
over first integrals when their derivatives along the leaf span a proper subspace. Take the tuple
`Ψ` of many monomials in the `r + 1` numbers. Its *osculating spaces* `M j`, spanned by the
derivatives of order less than `j`, grow by their second fundamental form:
`M (j + 1) = M j + II(W, M j)` for `j > 0`. By transference (`AdelicNorm.mem_span_isShort`) `W` is
spanned by vectors `u` of norm at most `1` at primes and `exp (-3 η)` at infinity. By
`Foliation.SecondFundamentalForm`, which loses `η`, the maps `II(u, ·)` then contract, so each
further derivative of `Ψ` has height smaller by `2 η` modulo the earlier ones. As heights of
subspaces are nonnegative, the span of the derivatives has bounded dimension. This is Bost's slope
method, for the filtration by the number of derivatives. Besides that of forms, the heights are
those of tuples (`absLogHeight`), of subspaces (`AdelicNorm.height`, by Plücker coordinates) and of
vectors modulo a subspace (`MeanLogDistLE`, the average over the places of the log distance in the
sup norm).
-/

open NumberField Set LogTangent Module Submodule Matrix Real
open AdelicNorm (supNorm)

namespace Foliation

variable {k : Type} [Field k] [NumberField k] {ν : Type} [Fintype ν]

/-! ### Osculating spaces -/

namespace DegreeHeightScale.GenericPoint

variable {Λ : DegreeHeightScale k} {U : Type} [Fintype U] {P : Λ.GenericPoint U}
  {𝓈 : GrowthScale} {j n s : ℕ} {W : Submodule k (U → k)} {G : W.EchelonBasis}
  {Ψ : ν → k} {ℓ ℓ' : List (Fin (finrank k W))}

variable (P G Ψ) in
/-- The derivative of the tuple `Ψ` along the vectors of a frame `G` of the leaf with indices in a
list, one after another; the last entry of the list acts first. -/
noncomputable def iteratedDeriv : List (Fin (finrank k W)) → ν → k
  | [] => Ψ
  | a :: ℓ => P.deriv (G.row a) ∘ iteratedDeriv ℓ

variable (P G Ψ j) in
/-- The `j`-th osculating space: the span of the iterated derivatives of `Ψ` along the leaf with
fewer than `j` differentiations, as for the map from the leaf to projective space that `Ψ` defines.
-/
noncomputable abbrev osculatingSpace : Submodule k (ν → k) :=
  span k (P.iteratedDeriv G Ψ '' {ℓ | ℓ.length < j})

omit [Fintype ν] in
theorem osculatingSpace_zero : P.osculatingSpace 0 G Ψ = ⊥ := by simp

omit [Fintype ν] in
theorem osculatingSpace_mono : Monotone (P.osculatingSpace · G Ψ) :=
  fun _ _ le ↦ span_mono (image_mono fun _ hℓ ↦ hℓ.trans_le le)

/-! ### Leaves with no form of low height -/

variable (P) in
/-- No nonzero form on `W` has height at most `σ`, whichever numbers `g` with the bound `a` measure
the vectors. (*Short* in the name means this bound on average, `IsFormOfHeightLE`, and not the bound
`IsShort` at each place.) Precisely, let `g` be at most `a` numbers, small algebraic of complexity
`a` and of height at most `a J`. Then a linear form of height at most `σ` on the image of `W` under
`u ↦ dg(u) / g` vanishes there. So all quotient lines of `W` have degree above `σ`; for `σ > 0` and
the tangent space `W` of a leaf this imitates ampleness of the tangent bundle of a foliation. -/
def _root_.Foliation.HasNoShortForm (W : Submodule k (U → k)) (a : ℕ) (σ : ℝ) : Prop :=
  ∀ ⦃κ : Type⦄ [Fintype κ] ⦃g : κ → k⦄ ⦃φ⦄, P.IsSmallAlgebraicFamily a g →
    (logTangentNorm g).IsFormOfHeightLE (W.map (P.dlog g)) σ φ → W.map (P.dlog g) ≤ φ.ker

section Positive

/-! All counts and complexities below are at most `𝓈 (s + 40)`, within the room at the point (`hA`).
-/

variable (hA : 𝓈 (s + 40) ≤ P.room)
include hA

/-- **Positivity makes the second fundamental form small.** Let an echelon basis of `M` be a small
algebraic family, in at most `𝓈 (s + 16)` coordinates, and let `η = J / 𝓈 s`, a small share of the
unit of height `J`. If no nonzero form on the leaf has height at most `4 η`, then the tangent space
of the leaf is spanned by vectors `u` for which `II(u, ·) : M → k ^ ν / M` has norm at most `1` at
each prime and `exp (-2 η)` at each infinite place. -/
theorem isSpannedBy_secondFundamentalForm_le
    (positive : HasNoShortForm P W (𝓈 (s + 30)) (4 * (Λ.J / 𝓈 s)))
    (count : Fintype.card ν ≤ 𝓈 (s + 16)) {M : Submodule k (ν → k)} (E : M.EchelonBasis)
    (entries : P.IsSmallAlgebraicFamily (𝓈 (s + 16)) (Function.uncurry E.row)) :
    W.IsSpannedBy fun u ↦ ∀ w, ∀ x ∈ M, ∃ z ∈ M,
      supNorm k ν w (P.secondFundamentalForm E u x + z) ≤
        exp (w.arch * -(2 * (Λ.J / 𝓈 s))) * supNorm k ν w x := by
  -- Take the numbers `g` that bound the form, with the loss `η = J / 𝓈 s`.
  obtain ⟨κ, _, g, family, bounded⟩ := exists_supNorm_secondFundamentalForm_add_le count
    (le_trans (by small) hA) E entries
  -- By transference vectors of length `-3 η` for `g` span the leaf. This loses an error term of `k`
  -- for each linear form that defines the norm, in all at most `η`.
  have loss : (Fintype.card (κ ⊕ κ × κ) + 1) * logDegreeRootDiscr k ≤ Λ.J / 𝓈 s :=
    mod_cast P.mul_logDegreeRootDiscr_le_J_div hA (by small [family.card_le])
  have spans : W.IsSpannedBy fun u ↦
      (logTangentNorm g).IsShort (-(3 * (Λ.J / 𝓈 s))) (P.dlog g u) := fun u hu ↦
    (logTangentNorm g).mem_span_isShort (P.dlog g) hu
      (fun φ short ↦ positive family short (mem_map_of_mem hu)) (by linarith only [loss])
  refine spans.mono fun u short w x hx ↦ ?_
  obtain ⟨z, hz, le⟩ := bounded u w x hx
  refine ⟨z, hz, le.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  grw [dlogNorm, short w, Λ.J_div_le (𝓈.mono (s.le_add_right 16)), ← exp_add]
  exact exp_le_exp.2 (by linarith)

/-! From here on `W` is a foliation (`hW`), and `Ψ` is a small algebraic family with the bound
`a = 𝓈 (s + 13)` (`hΨ`) that is differentiated at most `a` times. -/

variable (hW : IsFoliation P W) (hΨ : P.IsSmallAlgebraicFamily (𝓈 (s + 13)) Ψ)
include hW hΨ

/-- Let the entries of `Ψ` be small algebraic of complexity `a = 𝓈 (s + 13)` (`hΨ`; the complexity
bounds the size of the equation over `t`, see `smallAlgebraic`). Then its derivatives of order at
most `a` along the frame `G` have complexity `𝓈 (s + 14)`: each differentiation raises the
complexity by one, and `2 a ≤ 𝓈 (s + 14)`. -/
theorem isSmallAlgebraic_iteratedDeriv (hℓ : ℓ.length ≤ 𝓈 (s + 13)) :
    P.IsSmallAlgebraic (𝓈 (s + 14)) (P.iteratedDeriv G Ψ ℓ) := by
  suffices sized : P.IsSmallAlgebraic (𝓈 (s + 13) + ℓ.length) (P.iteratedDeriv G Ψ ℓ) from
    sized.mono
  induction ℓ with
  | nil => exact hΨ.isSmallAlgebraic
  | cons b ℓ ih =>
    replace hℓ := Nat.le_of_succ_le hℓ
    have room : 𝓈 (s + 13) + ℓ.length ≤ P.room := le_trans (by small) hA
    exact isSmallAlgebraic_deriv (ih hℓ)
      ((hW.isSmallAlgebraic G b).mono (le_add_right (by small))) room

/-- The differentiations may be permuted, since the frame commutes. -/
theorem iteratedDeriv_eq_of_perm (perm : ℓ.Perm ℓ') (hℓ : ℓ.length ≤ 𝓈 (s + 13)) :
    P.iteratedDeriv G Ψ ℓ = P.iteratedDeriv G Ψ ℓ' := by
  induction perm with
  | nil => rfl
  | cons b _ ih => exact congrArg (P.deriv (G.row b) ∘ ·) (ih (Nat.le_of_succ_le hℓ))
  | trans first _ ih ih' => exact (ih hℓ).trans (ih' (first.length_eq ▸ hℓ))
  | swap b c ℓ =>
    have small : P.IsSmallAlgebraic (𝓈 (s + 14)) (P.iteratedDeriv G Ψ ℓ) :=
      isSmallAlgebraic_iteratedDeriv hA hW hΨ (by grind)
    have commutator :=
      deriv_bracket small.mono (hW.isSmallAlgebraic G c).mono (hW.isSmallAlgebraic G b).mono
    rwa [hW.commute, map_zero, Pi.zero_comp, eq_comm, sub_eq_zero] at commutator

/-- The `j`-th osculating space has dimension at most `j ^ r`, for the rank `r = dim W`. -/
theorem finrank_osculatingSpace_le (hj : j ≤ 𝓈 (s + 13)) :
    finrank k (P.osculatingSpace j G Ψ) ≤ j ^ finrank k W := by
  -- A derivative depends only on the multiplicities in its list, which are less than `j`.
  let count (ℓ : {ℓ : List (Fin (finrank k W)) // ℓ.length < j}) (a) : Fin j :=
    ⟨ℓ.1.count a, List.count_le_length.trans_lt ℓ.2⟩
  obtain ⟨x, hx⟩ : ∃ x : _ → ν → k, (P.iteratedDeriv G Ψ ·.1) = x ∘ count :=
    (Function.factorsThrough_iff _).1 fun ℓ _ eq ↦ iteratedDeriv_eq_of_perm hA hW hΨ
      (List.perm_iff_count.2 fun a ↦ congr(($eq a).1)) (ℓ.2.le.trans hj)
  have subset : P.iteratedDeriv G Ψ '' {ℓ | ℓ.length < j} ⊆ range x :=
    image_subset_iff.2 fun ℓ hℓ ↦ ⟨_, (congrFun hx ⟨ℓ, hℓ⟩).symm⟩
  calc _ ≤ finrank k (span k (range x)) := Submodule.finrank_mono (span_mono subset)
    _ ≤ _ := by simpa using! finrank_range_le_card (R := k) x

/-- **The osculating spaces grow by the second fundamental form.** Write `M i` for them, `W` for the
tangent space of the leaf, and `II` for the form of `M j ∋ Ψ`, whose echelon basis is small
algebraic. For `i ≤ j` the spaces `II(W, M i)` and `M (i + 1)` agree modulo `M j`. -/
theorem osculatingSpace_sup_map₂ (hj : j ≤ 𝓈 (s + 13)) (mem : Ψ ∈ P.osculatingSpace j G Ψ)
    (E : (P.osculatingSpace j G Ψ).EchelonBasis)
    (entries : P.IsSmallAlgebraicFamily (𝓈 (s + 16)) (Function.uncurry E.row)) {i} (hi : i ≤ j) :
    P.osculatingSpace j G Ψ ⊔
        map₂ (P.secondFundamentalForm E) W (P.osculatingSpace i G Ψ) =
      P.osculatingSpace j G Ψ ⊔ P.osculatingSpace (i + 1) G Ψ := by
  let M (l) := P.osculatingSpace l G Ψ
  let D (ℓ) := P.iteratedDeriv G Ψ ℓ
  let II := P.secondFundamentalForm E
  -- On the frame and the generators of `M i` the form agrees with the derivative modulo `M j`.
  have agrees (a ℓ) (hℓ : ℓ.length < i) : D (a :: ℓ) - II (G.row a) (D ℓ) ∈ M j :=
    deriv_sub_secondFundamentalForm_mem E ((finrank_le_card _).trans (by small [hΨ.card_le]))
      (fun b α ↦ entries.isSmallAlgebraic.mono (by small) (b, α))
      (subset_span ⟨ℓ, hℓ.trans_le hi, rfl⟩)
      (isSmallAlgebraic_iteratedDeriv hA hW hΨ (by omega)).mono
  -- The space `II(W, M i)` is spanned by the `II (G a) (D ℓ) ≡ D (a :: ℓ)`.
  have form_le : map₂ II W (M i) ≤ M j ⊔ M (i + 1) := by
    refine (map₂_le_map₂_left G.span_eq.ge).trans ?_
    rw [map₂_span_span, span_le, image2_subset_iff]
    rintro _ ⟨a, rfl⟩ _ ⟨ℓ, hℓ, rfl⟩
    have next : D (a :: ℓ) ∈ M (i + 1) := subset_span ⟨a :: ℓ, Nat.succ_lt_succ hℓ, rfl⟩
    exact (sub_mem_iff_right _ (mem_sup_right next)).1 (mem_sup_left (agrees a ℓ hℓ))
  -- The space `M (i + 1)` is spanned by `Ψ` and the `D (a :: ℓ)`.
  have next_le : M (i + 1) ≤ M j ⊔ map₂ II W (M i) := by
    rw [span_le]
    rintro _ ⟨_ | ⟨a, ℓ⟩, hℓ, rfl⟩
    · exact mem_sup_left mem
    · replace hℓ : ℓ.length < i := Nat.lt_of_succ_lt_succ hℓ
      have form : II (G.row a) (D ℓ) ∈ map₂ II W (M i) :=
        apply_mem_map₂ _ (G.mem a) (subset_span ⟨ℓ, hℓ, rfl⟩)
      exact (sub_mem_iff_left _ (mem_sup_right form)).1 (mem_sup_left (agrees a ℓ hℓ))
  exact le_antisymm (sup_le le_sup_left form_le) (sup_le le_sup_left next_le)

/-! Fix an integer `n < a` (`hn`); soon `n η` will bound the height of `Ψ`. -/

variable (hn : n + 1 ≤ 𝓈 (s + 13))
include hn

section Generators

/-! For `l < j` let `M (l + 1)` be spanned by vectors of mean log distance at most `(n - 2 l) η`
from `M l` (`small`). -/

variable (small : ∀ l < j, (P.osculatingSpace (l + 1) G Ψ).IsSpannedBy
  ((supNorm k ν).MeanLogDistLE (P.osculatingSpace l G Ψ) ((n - 2 * l) * (Λ.J / 𝓈 s))))
include small

omit hW hn in
/-- **The slope inequality for osculating spaces.** If the steps up to `M j` have generators as in
`small`, each dimension that `M j` adds to `M i` adds at most `(n + 1 - 2 i) η` to the height. The
extra `η ≥ #ν` pays for the error in adjoining a vector to a subspace. -/
theorem height_osculatingSpace_le {i} (le : i ≤ j) :
    (supNorm k ν).height (P.osculatingSpace j G Ψ) ≤
      (supNorm k ν).height (P.osculatingSpace i G Ψ) +
      (finrank k (P.osculatingSpace j G Ψ) - finrank k (P.osculatingSpace i G Ψ)) *
        ((n + 1 - 2 * i) * (Λ.J / 𝓈 s)) := by
  have J_pos := Λ.J_pos
  have few : Fintype.card ν ≤ Λ.J / 𝓈 s := le_J_div hA (by small [hΨ.card_le])
  refine (supNorm k ν).height_le_of_filtration osculatingSpace_mono le small fun l hl ↦ ?_
  grw [hl.le, finrank_pi, few]
  exact le_of_eq (by ring)

omit hW hn in
/-- Starting from `M 0 = 0`, each dimension of `M j` adds at most `(n + 1) η` to the height. -/
theorem height_osculatingSpace_le_finrank_mul : (supNorm k ν).height (P.osculatingSpace j G Ψ) ≤
    finrank k (P.osculatingSpace j G Ψ) * ((n + 1) * (Λ.J / 𝓈 s)) := by
  grw [height_osculatingSpace_le hA hΨ small j.zero_le, osculatingSpace_zero]
  simp

/-- **An osculating space with low generators has a small echelon basis.** Let `j ≤ 𝓈 (s + 13)`,
`n < 𝓈 (s + 13)` and `η = J / 𝓈 s`. For `l < j` let the osculating space `M (l + 1)` be spanned by
vectors of height at most `(n - 2 l) η` modulo `M l` (`small`, in terms of `MeanLogDistLE`). Then
the entries of some echelon basis of `M j` are at most `b = 𝓈 (s + 16)` numbers, small algebraic of
complexity `b` and of height at most `b J` (`IsSmallAlgebraicFamily`). -/
theorem exists_echelonBasis_osculatingSpace (hj : j ≤ 𝓈 (s + 13)) :
    ∃ E : (P.osculatingSpace j G Ψ).EchelonBasis,
      P.IsSmallAlgebraicFamily (𝓈 (s + 16)) (Function.uncurry E.row) := by
  obtain ⟨E⟩ := (P.osculatingSpace j G Ψ).nonempty_echelonBasis
  -- Bound the Plücker height of `M j` by `𝓈 (s + 14) * J`: each dimension adds at most
  -- `(n + 1) η ≤ (n + 1) J`.
  have J_pos := Λ.J_pos
  let d := finrank k (P.osculatingSpace j G Ψ)
  have d_le : d ≤ 𝓈 (s + 13) := (finrank_le_card _).trans hΨ.card_le
  have low := calc (supNorm k ν).height (P.osculatingSpace j G Ψ)
    _ ≤ d * (n + 1) * (Λ.J / 𝓈 s) :=
        (height_osculatingSpace_le_finrank_mul hA hΨ small).trans_eq (mul_assoc ..).symm
    _ ≤ 𝓈 (s + 14) * Λ.J := by
        gcongr
        · exact mod_cast 𝓈.mul_le d_le hn
        · exact div_le_self J_pos.le (𝓈.one_le_cast s)
  -- The space is spanned by derivatives of `Ψ`, which are small algebraic.
  have algebraic : (P.osculatingSpace j G Ψ).IsSpannedBy (P.IsSmallAlgebraic (𝓈 (s + 14))) :=
    .span (forall_mem_image.2 fun ℓ hℓ ↦ isSmallAlgebraic_iteratedDeriv hA hW hΨ (by grind))
  exact ⟨E, isSmallAlgebraicFamily_echelonBasis (by small [hΨ.card_le])
    (le_trans (by small) hA) algebraic low E⟩

end Generators

/-! From here on `Ψ` has height at most `n η` (`height`), and no nonzero form on the leaf has height
at most `4 η` (`positive`). -/

variable (height : absLogHeight Ψ ≤ n * (Λ.J / 𝓈 s))
  (positive : HasNoShortForm P W (𝓈 (s + 30)) (4 * (Λ.J / 𝓈 s)))
include height positive

/-- **The heights of higher derivatives decrease linearly.** Let `η = J / 𝓈 s`, a small share of the
unit of height `J`. Let `Ψ` have height at most `n η` for an integer `n < 𝓈 (s + 13)`, and let no
nonzero form on the leaf have height at most `4 η` (`HasNoShortForm`). Then for `j ≤ 𝓈 (s + 13)` the
osculating space `M (j + 1)` is spanned by vectors whose log distance from `M j` averages at most
`(n - 2 j) η` over the places (`MeanLogDistLE`): each differentiation gains `2 η`. -/
theorem isSpannedBy_osculatingSpace (hj : j ≤ 𝓈 (s + 13)) :
    (P.osculatingSpace (j + 1) G Ψ).IsSpannedBy
      ((supNorm k ν).MeanLogDistLE (P.osculatingSpace j G Ψ) ((n - 2 * j) * (Λ.J / 𝓈 s))) := by
  let M (i : ℕ) := P.osculatingSpace i G Ψ
  induction j using Nat.case_strong_induction_on with
  | zero =>
    -- The first space is spanned by `Ψ`.
    refine .span fun x hx ↦ ?_
    obtain rfl : x = Ψ := by simpa [iteratedDeriv] using hx
    simpa using AdelicNorm.meanLogDistLE_absLogHeight.mono height
  | succ j ih =>
    -- By the earlier steps `M (j + 1)` has a small echelon basis. Its second fundamental form `II`
    -- maps `M (j + 1) / M j` onto `M (j + 2) / M (j + 1)`.
    obtain ⟨E, entries⟩ := exists_echelonBasis_osculatingSpace hA hW hΨ hn
      (fun l hl ↦ ih l (by omega) (by omega)) hj
    let II := P.secondFundamentalForm E
    have grows {i} (hi : i ≤ j + 1) :
        M (j + 1) ⊔ map₂ II W (M i) = M (j + 1) ⊔ M (i + 1) :=
      osculatingSpace_sup_map₂ hA hW hΨ hj (subset_span ⟨[], j.succ_pos, rfl⟩) E entries hi
    have kills : map₂ II W (M j) ≤ M (j + 1) :=
      sup_eq_left.1 ((grows j.le_succ).trans (sup_idem _))
    have next : M (j + 1) ⊔ map₂ II W (M (j + 1)) = P.osculatingSpace (j + 2) G Ψ :=
      (grows le_rfl).trans (sup_eq_right.2 (osculatingSpace_mono (Nat.le_succ _)))
    -- The form contracts along generators of the leaf, so it lowers the heights by `2 η`.
    have lower := (supNorm k ν).isSpannedBy_sup_map₂ (osculatingSpace_mono j.le_succ) kills
      (isSpannedBy_secondFundamentalForm_le hA positive (by small [hΨ.card_le]) E entries)
      (ih j le_rfl (by omega))
    rw [← next]
    exact lower.mono fun _ near ↦ near.mono (by grind)

/-- **The osculating spaces have bounded dimension.** Let the vector `Ψ` have height at most `n η`
(`height`), where `η = J / 𝓈 s`. Then its osculating spaces of the orders `j ≤ 𝓈 (s + 13)` have
dimension at most `2 (n + 1) ^ r`, for the rank `r` of the foliation. -/
theorem finrank_osculatingSpace_le_two_mul (hj : j ≤ 𝓈 (s + 13)) :
    finrank k (P.osculatingSpace j G Ψ) ≤ 2 * (n + 1) ^ finrank k W := by
  -- At most `m ^ r` dimensions come before the index `m = n + 1`, and each adds at most `m η` to
  -- the height. Each later one lowers it by `m η`. As heights are nonnegative, these are no more.
  let M (j) := P.osculatingSpace j G Ψ
  let a := 𝓈 (s + 13)
  let m := n + 1
  set η := Λ.J / 𝓈 s
  have η_pos : 0 < η := Λ.J_div_pos
  let h (j) := (supNorm k ν).height (M j)
  let d (j) : ℝ := finrank k (M j)
  have small (l) (hl : l < a) :
      (M (l + 1)).IsSpannedBy ((supNorm k ν).MeanLogDistLE (M l) ((n - 2 * l) * η)) :=
    isSpannedBy_osculatingSpace hA hW hΨ hn height positive hl.le
  have early : h m ≤ d m * (m * η) := by
    simpa only [m, Nat.cast_succ] using
      height_osculatingSpace_le_finrank_mul hA hΨ fun l hl ↦ small l (hl.trans_le hn)
  have total : 0 ≤ (2 * d m - d a) * (m * η) :=
    calc 0 ≤ h a := AdelicNorm.height_supNorm_nonneg _
      _ ≤ h m + (d a - d m) * ((m - 2 * m) * η) := by
        simpa only [m, Nat.cast_succ] using height_osculatingSpace_le hA hΨ small hn
      _ ≤ _ := by linarith only [early]
  have half : (finrank k (M a) : ℝ) ≤ 2 * finrank k (M m) :=
    sub_nonneg.1 (nonneg_of_mul_nonneg_left total (by positivity))
  calc finrank k (M j) ≤ finrank k (M a) := Submodule.finrank_mono (osculatingSpace_mono hj)
    _ ≤ 2 * finrank k (M m) := mod_cast half
    _ ≤ _ := Nat.mul_le_mul_left 2 (finrank_osculatingSpace_le hA hW hΨ hn)

/-- **A linear relation over first integrals.** Let `η = J / 𝓈 s`, a small share of the unit of
height `J`. If `Ψ` has height at most `n η` and more than `2 (n + 1) ^ r` entries, one entry is a
linear combination of others with coefficients `y` whose derivatives along the leaf are zero. These
are at most `b = 𝓈 (s + 16)` numbers of height at most `b J`, small algebraic over the generic
point of complexity `b`. For `Ψ` a list of monomials this is an algebraic equation of the leaf. -/
theorem exists_eq_sum_firstIntegrals (long : 2 * (n + 1) ^ finrank k W < Fintype.card ν) :
    ∃ (m : ℕ) (I : Fin m → ν) (y : Fin m → k), P.IsSmallAlgebraicFamily (𝓈 (s + 16)) y ∧
      (∀ u ∈ W, P.deriv u ∘ y = 0) ∧ ∃ α ∉ range I, Ψ α = ∑ b, Ψ (I b) * y b := by
  -- The osculating spaces of a frame `G` stall at a subspace `M`, whose echelon basis `E` is small
  -- algebraic.
  obtain ⟨G⟩ := W.nonempty_echelonBasis
  obtain ⟨j, hj, stalls⟩ :=
    exists_succ_le_of_monotone (osculatingSpace_mono (P := P) (G := G) (Ψ := Ψ))
  replace hj : j ≤ 𝓈 (s + 13) := by grw [hj, finrank_pi, hΨ.card_le]
  obtain ⟨E, entries⟩ := exists_echelonBasis_osculatingSpace hA hW hΨ hn
    (fun l hl ↦ isSpannedBy_osculatingSpace hA hW hΨ hn height positive (by omega)) hj
  -- It contains `Ψ`, and its second fundamental form maps it into itself. So `E` is constant along
  -- the leaf.
  have Ψ_mem : Ψ ∈ P.osculatingSpace j G Ψ := stalls (subset_span ⟨[], j.succ_pos, rfl⟩)
  have stable : map₂ _ W _ ≤ P.osculatingSpace j G Ψ := sup_eq_left.1 <|
    (osculatingSpace_sup_map₂ hA hW hΨ hj Ψ_mem E entries le_rfl).trans (sup_eq_left.2 stalls)
  have constant (u) (hu : u ∈ W) (a) : P.deriv u ∘ E.row a = 0 :=
    deriv_echelonBasis_eq_zero E (map₂_le.1 stable u hu) a
  -- As `M` is a proper subspace, some column `α` is no pivot. It gives the relation.
  have few : finrank k (P.osculatingSpace j G Ψ) < Fintype.card ν := by
    grw [finrank_osculatingSpace_le_two_mul hA hW hΨ hn height positive hj, long]
  obtain ⟨α, outside⟩ : ∃ α, α ∉ range E.pivot := not_forall.1 fun surjective ↦
    few.not_ge (by simpa using Fintype.card_le_of_surjective E.pivot surjective)
  exact ⟨_, E.pivot, (E.row · α), entries.comp (·, α) (by small [hΨ.card_le]),
    fun u hu ↦ funext fun a ↦ congrFun (constant u hu a) α, α, outside,
    by simpa using congrFun (E.eq_sum Ψ Ψ_mem) α⟩

end Positive

/-! ### Algebraic leaves -/

omit [NumberField k] in
open MvPolynomial Size in
/-- If a monomial in `x` with exponents less than `δ` is a linear combination of at most `𝓈 s` other
such monomials with coefficients `y`, and `#ν δ ≤ 𝓈 s`, then `x` is a zero of a nonzero polynomial
of size `𝓈 (s + 3)` over `y`. -/
theorem hasSmallRelation_of_prod_pow_eq_sum {δ m : ℕ} {x : ν → k} {y : Fin m → k} {α : ν → Fin δ}
    {I : Fin m → ν → Fin δ} (outside : α ∉ range I) (card_le : m ≤ 𝓈 s)
    (degree_le : Fintype.card ν * δ ≤ 𝓈 s)
    (relation : ∏ o, x o ^ (α o : ℕ) = ∑ b, (∏ o, x o ^ (I b o : ℕ)) * y b) :
    HasSmallRelation (𝓈 (s + 3)) (range y) x := by
  -- The difference of the two sides is a small polynomial, with the coefficient one at `α`.
  classical
  let μ (α : ν → Fin δ) : MvPolynomial ν k := ∏ o, X o ^ (α o : ℕ)
  have μ_mem (α) : μ α ∈ smallPolysOver (𝓈 s) (range y) ν :=
    smallPolyValues_mono degree_le subset_union_right
      (prod_pow_mem_smallPolyValues mem_range_self fun o ↦ (α o).2.le)
  let e : ν →₀ ℕ := Finsupp.equivFunOnFinite.symm (α ·)
  have coeff_μ (β) : (μ β).coeff e = if β = α then 1 else 0 := by
    simp [μ, e, coeff_prod_X_pow, Finsupp.ext_iff, funext_iff, Fin.ext_iff, eq_comm]
  refine ⟨μ α - ∑ b, C (y b) * μ (I b), by small, fun zero ↦ ?_, by simp [μ, relation, mul_comm]⟩
  simpa [coeff_μ, not_exists.1 outside] using congr(($zero).coeff e)

variable (P) in
/-- The numbers `x` are algebraically dependent on the leaves with tangent space `W`, with the bound
`a`: they are a zero of a nonzero polynomial of size `a` (degree and `log₂` of the `ℓ¹`-norm) over
first integrals `y`, that is, numbers with `dy = 0` on `W`. The `y` and `x` are together at most `a`
numbers, small algebraic of complexity `a` and of height at most `a J`. For the lines through the
origin of the plane, `(t₁, t₂)` is a zero of `X₂ - y X₁` with `y = t₂ / t₁`. -/
def _root_.Foliation.HasRelationOverFirstIntegrals (W : Submodule k (U → k)) (a : ℕ) (x : ν → k) :
    Prop :=
  ∃ (m : ℕ) (y : Fin m → k), P.IsSmallAlgebraicFamily a (Sum.elim y x) ∧
    (∀ u ∈ W, P.deriv u ∘ y = 0) ∧ Size.HasSmallRelation a (range y) x

/-- **Algebraicity criterion.** Let `W` be a foliation at the generic point `P`, whose room (bound
for counts and complexities) is at least `𝓈 (s + 40)`. Let no nonzero linear form on the leaf have
height at most `4 J / 𝓈 s`, whichever numbers with the bound `𝓈 (s + 30)` measure the vectors
(`HasNoShortForm`). Let the rank be `r ≤ 𝓈.dim s`, so that `𝓈 s ^ r ≤ 𝓈 (s + 1)`.
Then any `r + 1` numbers `x` with the bound `𝓈 s` (`Option (Fin r)` has `r + 1` elements) are a zero
of a nonzero polynomial over first integrals, with the bound `𝓈 (s + 19)`
(`HasRelationOverFirstIntegrals`). -/
theorem _root_.Foliation.IsFoliation.hasRelationOverFirstIntegrals (hW : IsFoliation P W)
    (hA : 𝓈 (s + 40) ≤ P.room)
    (positive : HasNoShortForm P W (𝓈 (s + 30)) (4 * (Λ.J / 𝓈 s)))
    (hr : finrank k W ≤ 𝓈.dim s) {x : Option (Fin (finrank k W)) → k}
    (hx : P.IsSmallAlgebraicFamily (𝓈 s) x) :
    HasRelationOverFirstIntegrals P W (𝓈 (s + 19)) x := by
  -- Let `Ψ` list the `δ ^ (r + 1)` monomials in these numbers with exponents less than `δ`. They
  -- are small algebraic, and so many that they are linearly dependent over first integrals.
  let r := finrank k W
  let δ := 𝓈 (s + 8)
  have δ_le : δ ≤ 𝓈 (s + 8) := le_rfl
  let Ψ (α : Option (Fin r) → Fin δ) := ∏ o, x o ^ (α o : ℕ)
  have Ψ_mem (α) : Ψ α ∈ Size.smallPolyValues ((r + 1) * δ) (range x) := by
    simpa [Ψ] using Size.prod_pow_mem_smallPolyValues mem_range_self fun o ↦ (α o).2.le
  have base : P.IsSmallAlgebraicFamily (𝓈 (s + 10)) x := hx.mono
  have hΨ : P.IsSmallAlgebraicFamily (𝓈 (s + 13)) Ψ :=
    base.of_mem_smallPolyValues (by small)
      fun α ↦ Size.smallPolyValues_mono (by small) subset_rfl (Ψ_mem α)
  -- Each of the `r + 1` factors has height at most `δ 𝓈 s J`, so `Ψ` has height at most `c δ η`.
  let c := (r + 1) * 𝓈 s ^ 2
  have c_le : c + 1 ≤ 𝓈 (s + 3) := by
    unfold c
    small
  have height : absLogHeight Ψ ≤ (c * δ : ℕ) * (Λ.J / 𝓈 s) := by
    grw [absLogHeight_prod_pow_le _ fun (α : _ → Fin δ) o ↦ (α o).2.le, hx.height_le]
    simp [c, field]
  -- This is only linear in `δ`, so there are enough monomials.
  have δ_pos : 0 < δ := 𝓈.one_le _
  have linear : c * δ + 1 ≤ (c + 1) * δ := by lia
  have long := calc 2 * (c * δ + 1) ^ r
    _ ≤ 2 * (c + 1) ^ r * δ ^ r := by grw [linear, mul_pow, mul_assoc]
    _ < 𝓈 (s + 8) * δ ^ r := by
        gcongr
        exact Nat.lt_of_add_one_le (by small)
    _ = δ ^ (r + 1) := (pow_succ' δ r).symm
  obtain ⟨m, I, y, family, integral, α, outside, relation : Ψ α = ∑ b, Ψ (I b) * y b⟩ :=
    exists_eq_sum_firstIntegrals hA hW hΨ (linear.trans (by small)) height positive
      (by simpa using long)
  exact ⟨m, y, family.sumElim hx, integral, hasSmallRelation_of_prod_pow_eq_sum outside
    (by simpa using family.card_le) (by simpa using by small) relation⟩

end DegreeHeightScale.GenericPoint

end Foliation
