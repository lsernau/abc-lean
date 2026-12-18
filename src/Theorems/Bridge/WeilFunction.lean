import Lib.Scheme.SmoothProper.Presentation
import Lib.Scheme.SmoothProper.Weil

/-!
# Weil functions exist, and their heights agree up to a bounded function

Let `V` be a smooth proper variety over a number field, with a finite affine atlas. At a place `w`
the *bounded part* of a chart consists of its points whose coordinates are at most
`max |M|_w |M|_w⁻¹`, for an integer `M > 0`. The bounded parts for one `M` cover all points at all
places, and two local equations of a divisor have a bounded ratio where two bounded parts meet
(`Lib.Scheme.SmoothProper.Weil`). So `-log |f|_w`, for the equation `f` on a chart whose bounded
part contains the point, is a Weil function (`exists_isWeilFunction`). For the same reason the
heights given by two Weil functions differ by at most a constant off the divisor
(`exists_abs_height_sub_height_le`).
-/

open Set Filter Module NumberField Real
open SmoothProperVariety

namespace Theorems.Bridge

variable {k : Type} [Field k] [NumberField k] {V : SmoothProperVariety k}

/-- Every divisor has a Weil function. -/
theorem exists_isWeilFunction (D : V.Divisor) : ∃ l, D.IsWeilFunction l := by
  -- At `P` and `w` use the equation on a chart whose bounded part contains `P`.
  obtain ⟨q, s, 𝒜, f, -, equation⟩ := exists_atlas_isEquationOn ![D]
  obtain ⟨M, cover⟩ := exists_mem_boundedPart 𝒜.coordinates 𝒜.covers
  choose chart bounded using cover
  let l : V.LocalHeight := fun F _ _ _ P w ↦
    let j := chart ⟨P, w⟩
    (-log (w.norm (P.specialization (f 0 j))))
  refine ⟨l, isWeilFunction_iff.2 fun y ↦ ?_⟩
  obtain ⟨i, hi⟩ := 𝒜.covers y
  refine ⟨𝒜.U i, f 0 i, s, 𝒜.t i, hi, equation 0 i, 𝒜.coordinates i, fun N ↦ ?_⟩
  -- On a bounded part of the chart `i` the equation on each chart `j` is close to the one there.
  have ratio (j) := isMBoundedOn_logAbs_sub
    (𝒜.coordinates i) (𝒜.coordinates j) (equation 0 i) (equation 0 j) N M
  refine .of_cover ratio fun x hx ↦ ⟨chart x, ⟨hx, bounded x⟩, ?_⟩
  simp [LocalHeight.normalised, l, Place.norm_eq_abs_pow, neg_div, x.w.localDegree_pos.ne',
    neg_add_eq_sub]

variable {D : V.Divisor} {l l' : V.LocalHeight}

/-- At a point off the divisor, a Weil function, divided by the local degrees, vanishes at almost
all places. -/
theorem hasFiniteSupport_normalised (hl : D.IsWeilFunction l) {F : Type} [Field F] [NumberField F]
    [Algebra k F] {P : V.Point F} (hP : P.pt ∉ D.support) :
    Function.HasFiniteSupport (l.normalised P) := by
  obtain ⟨q, s, 𝒜, f, -, equation⟩ := exists_atlas_isEquationOn ![D]
  obtain ⟨n, modulus⟩ := (eventually_hasModulus hl (equation 0) 1).exists
  exact modulus.hasFiniteSupport_normalised hP

/-- At a point off the divisor, a Weil function vanishes at almost all places. -/
theorem hasFiniteSupport_weilFunction (hl : D.IsWeilFunction l) {F : Type} [Field F] [NumberField F]
    [Algebra k F] {P : V.Point F} (hP : P.pt ∉ D.support) : Function.HasFiniteSupport (l F P) :=
  (hasFiniteSupport_normalised hl hP).subset fun w hw ↦
    right_ne_zero_of_mul ((l.apply_eq_mul_normalised P w).symm.trans_ne hw)

/-- At a point off the divisor, the proximity function plus the truncated counting function is at
most the height: the height is the same sum without truncation. -/
theorem proximity_add_truncatedCount_le (hl : D.IsWeilFunction l) {F : Type} [Field F]
    [NumberField F] [Algebra k F] {P : V.Point F} (hP : P.pt ∉ D.support) (S : Finset (Place k)) :
    l.proximity P S + l.truncatedCount P S ≤ l.height P := by
  classical
  have finite := hasFiniteSupport_weilFunction hl hP
  have above : Function.HasFiniteSupport fun w ↦ ∑ᶠ _ : w.under k ∈ S, l F P w :=
    finite.subset fun w ↦ mt fun zero ↦ by simp [zero]
  have outside : Function.HasFiniteSupport fun w ↦ ∑ᶠ _ : w.under k ∉ S, min (l F P w) w.logNorm :=
    finite.subset fun w ↦ mt fun zero ↦ by simp [zero, w.logNorm_nonneg]
  rw [LocalHeight.proximity, LocalHeight.truncatedCount, LocalHeight.height, ← add_div,
    ← finsum_add_distrib above outside]
  gcongr
  refine finsum_le_finsum (above.add outside) finite fun w ↦ ?_
  by_cases mem : w.under k ∈ S <;> simp [mem]

/-- Two functions on the places that differ by at most `|log |N|_w|` at each place `w` have averages
that differ by at most `2 log N`. -/
theorem abs_placeAverage_sub_le {F : Type} [Field F] [NumberField F] {a b : Place F → ℝ} {N : ℕ}
    (finite : b.HasFiniteSupport) (close : ∀ w, |a w - b w| ≤ |log (w.abs N)|) :
    |placeAverage a - placeAverage b| ≤ 2 * log N := by
  have finite_sub : Function.HasFiniteSupport fun w ↦ a w - b w :=
    Set.Finite.subset (Place.hasFiniteSupport_log_abs (N : F)) fun w ↦
      mt fun zero ↦ by simpa [zero] using close w
  have : a.HasFiniteSupport := by simpa [Pi.add_def] using finite_sub.add finite
  rw [← placeAverage_sub, ← Place.placeAverage_abs_log_abs_natCast (F := F), abs_le,
    ← placeAverage_neg]
  exact ⟨placeAverage_mono fun w ↦ (abs_le.1 (close w)).1,
    placeAverage_mono fun w ↦ (abs_le.1 (close w)).2⟩

/-- Off the divisor, the heights given by two Weil functions differ by at most a constant. -/
theorem exists_abs_height_sub_height_le (hl : D.IsWeilFunction l) (hl' : D.IsWeilFunction l') :
    ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F),
      P.pt ∉ D.support → |l.height P - l'.height P| ≤ C := by
  -- On the bounded parts, which cover, both are close to `-log |f|` for the local equation `f`.
  obtain ⟨q, s, 𝒜, f, -, equation⟩ := exists_atlas_isEquationOn ![D]
  obtain ⟨M, cover⟩ := exists_mem_boundedPart 𝒜.coordinates 𝒜.covers
  have near {l} (hl : D.IsWeilFunction l) (i) :=
    isMBoundedOn_normalised_add_logAbs hl (𝒜.coordinates i) (equation 0 i) M
  obtain ⟨N, close⟩ : IsMBoundedOn D univ fun x ↦ l.normalised x.P x.w - l'.normalised x.P x.w :=
    .of_cover (fun i ↦ (near hl i).sub (near hl' i))
      fun x _ ↦ (cover x).imp fun i hi ↦ ⟨⟨hi, hi⟩, by simp⟩
  refine ⟨2 * log N, fun F _ _ _ P hP ↦ ?_⟩
  rw [l.height_eq_placeAverage, l'.height_eq_placeAverage]
  exact abs_placeAverage_sub_le (hasFiniteSupport_normalised hl' hP) (close ⟨P, ·⟩ trivial hP)

end Theorems.Bridge
