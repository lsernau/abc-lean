import Lib.Scheme.LimitPoint
import Lib.NumberField.Place.Limit
import Lib.Scheme.SmoothProper.LocalHeight

/-!
# Weil functions are close to local equations on every chart

This file shows that a Weil function can be compared with the equations of its divisor on any given
atlas, although its definition asks for this only on some chart around each point.

Let `V` be a smooth proper variety over a number field `k`. At a place `w` the *bounded part* of an
affine chart (`boundedPart`) consists of its points whose coordinates are at most
`max |M|_w |M|_w⁻¹`, for an integer `M > 0`. Since `V` is proper, the bounded parts of the charts of
a cover contain, for one `M`, all points at all places (`exists_mem_boundedPart`). Since `V` is
separated, two local equations of a divisor have a bounded ratio where two bounded parts meet
(`isMBoundedOn_logAbs_sub`). Both facts follow by compactness: a sequence of points has a
limit with values in an ultraproduct, which reduces to a point of `V` (`exists_limit`). So a Weil
function is close to `-log |f|_w` on the bounded part of any chart with an equation `f`
(`isMBoundedOn_normalised_add_logAbs`). The form for an atlas (`eventually_hasModulus`) is used in
`New.Vojta.Inequality.Scheme.Constants`.

Reference: Lang, Fundamentals of Diophantine Geometry, 1983, ch. 10; Bombieri, Gubler, Heights in
Diophantine Geometry, 2006.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing Set Filter NumberField Real FunctionField

namespace SmoothProperVariety

variable {k : Type} [Field k] {V : SmoothProperVariety k} {s s' : ℕ} {U U' : V.X.affineOpens}
  {t : Fin s → V.K} {t' : Fin s' → V.K} {D : V.Divisor}

/-- Let `q` be a point of an affine chart with values in a field `L`, and `y` the centre of a
valuation ring `W` of `L`, that is, the reduction of `q` modulo `W`. If the coordinates of `q` lie
in `W`, then `y` lies in the chart. -/
theorem mem_of_isCentre (ht : IsCoordinates U t) {L : Type} [Field L] {q : Spec (.of L) ⟶ V.X}
    (hq : q (closedPoint L) ∈ U.1) {W y} (centre : IsCentre q W y)
    (mem : ∀ j, evalAt q (t j) ∈ W) : y ∈ U.1 := by
  -- Evaluation at `q` is a homomorphism `φ` on `k[t]`. It takes the constants and `t` into `W`.
  let A := Algebra.adjoin k (range t)
  let φ : A →+* L :=
    (isRingHomOn_evalAt q).toRingHom.comp (A.val.toRingHom.codRestrict _ fun a ↦ (ht a).2 a.2 _ hq)
  have value_mem (a : A) : evalAt q a ∈ W := by
    refine φ.apply_mem_of_mem_adjoin (Algebra.adjoin_adjoin_coe_preimage.ge trivial)
      (fun c ↦ centre.evalAt_mem ((localRing y).algebraMap_mem c)) ?_
    rintro ⟨_, _⟩ ⟨j, rfl⟩
    exact mem j
  -- A section `a` over `U` is a member of `k[t]`, so its value lies in `W`.
  have := V.toBase.isSeparated_source
  refine centre.mem_of_sectionValue_mem U.2 (le_preimage_iff_closedPoint_mem.2 hq) fun a ↦ ?_
  rw [← evalAt_germ hq]
  exact value_mem ⟨_, (ht _).1 fun _ hx ↦ by exact germ_mem_localRing hx a⟩

variable [NumberField k]

local notation "𝒰" => hyperfilter ℕ

open Ultrafilter.Ultraproduct in
/-- **Sequences of points have limit points.** A sequence of algebraic points with places has a
limit `y` along a free ultrafilter: each neighbourhood of `y` contains almost all terms, the
functions regular at `y` are bounded by `max |n!|_w |n!|_w⁻¹` at almost all terms `x n`, and `y`
lies in each chart with a bounded part that contains the sequence. The factorials serve as bounds
that every positive integer divides from some `n` on. -/
theorem exists_limit (x : ℕ → PointAtPlace V) :
    ∃ y : V.X, (∀ U : V.X.Opens, y ∈ U → ∀ᶠ n in 𝒰, (x n).P.pt ∈ U) ∧
      (∀ a ∈ localRing y, ∀ᶠ n in 𝒰,
        (x n).w.abs ((x n).P.specialization a) ≤ exp |log ((x n).w.abs n.factorial)|) ∧
      ∀ {U s M} {t : Fin s → V.K}, IsCoordinates U t →
        (∀ n, x n ∈ boundedPart U t M) → y ∈ U.1 := by
  -- The sequence is a point `q` with values in the ultraproduct of the fields.
  choose p pt_eq value_eq using fun n ↦ (x n).P.exists_evalAt_eq
  let q := limitPoint 𝒰 p
  have mem_iff {U : V.X.Opens} : q (closedPoint _) ∈ U ↔ ∀ᶠ n in 𝒰, (x n).P.pt ∈ U := by
    simpa only [pt_eq] using limitPoint_mem_iff (p := p)
  have value (a) : evalAt q a = (𝒰).classOf fun n ↦ (x n).P.specialization a := by
    simpa only [value_eq] using! evalAt_limitPoint (p := p) a
  -- The bounded sequences form a valuation ring `W ⊇ ℚ`. By properness `q` has a reduction `y`.
  obtain ⟨W, _, bounded_iff, le_factorial⟩ :=
    exists_valuationSubring_of_isPlace fun n ↦ (x n).w.isPlace_abs
  obtain ⟨y, centre⟩ := V.exists_isCentre q W.ratCast_mem
  refine ⟨y, fun U hU ↦ mem_iff.1 (centre.specializes.mem_open U.isOpen hU), fun a ha ↦ ?_,
    fun ht bounded ↦ ?_⟩
  · exact le_factorial _ (value a ▸ centre.evalAt_mem ha)
  have hq := mem_iff.2 (.of_forall fun n ↦ (bounded n).1)
  refine mem_of_isCentre ht hq centre fun j ↦ ?_
  rw [value, bounded_iff]
  exact ⟨_, .of_forall fun n ↦ (bounded n).2 j⟩

/-- **A proper variety is bounded at all places.** Let the charts `U i` cover `V`. For some `M`,
every algebraic point lies, at every place, in the bounded part of one of them. -/
theorem exists_mem_boundedPart {ι : Type*} {U : ι → V.X.affineOpens} {s : ι → ℕ}
    {t : ∀ i, Fin (s i) → V.K} (ht : ∀ i, IsCoordinates (U i) (t i))
    (covers : ∀ x, ∃ i, x ∈ (U i).1) :
    ∃ M, ∀ x, ∃ i, x ∈ boundedPart (U i) (t i) M := by
  -- Otherwise the bound `n!` fails at a term `x n`. A chart around their limit serves almost all.
  by_contra! fails
  choose x outside using fun n ↦ fails (factorial n)
  obtain ⟨y, near, bounded, -⟩ := exists_limit x
  obtain ⟨i, hi⟩ := covers y
  obtain ⟨n, mem, abs_le⟩ := ((near _ hi).and
    (eventually_all.2 fun j ↦ bounded _ ((ht i).apply_mem_localRing hi j))).exists
  exact outside n i ⟨mem, abs_le⟩

/-- **Two equations of a divisor have a bounded ratio.** Let `f` and `g` be equations of `D` on two
charts. Where bounded parts of the charts meet, `log |f(P)|_w - log |g(P)|_w` is `M_k`-bounded: off
`D` it is at most `|log |B|_w|` in absolute value, for one integer `B` (`IsMBoundedOn`). -/
theorem isMBoundedOn_logAbs_sub (ht : IsCoordinates U t) (ht' : IsCoordinates U' t')
    {f g : V.K} (hf : D.IsEquationOn U f) (hg : D.IsEquationOn U' g) (M N : ℕ+) :
    IsMBoundedOn D (boundedPart U t M ∩ boundedPart U' t' N) (logAbs f - logAbs g) := by
  -- Otherwise the bound `n!` fails at a term `x n`. Their limit `y` lies in both charts, so `f / g`
  -- is a unit at `y`, and both it and its inverse are bounded by `n!` at almost all `x n`.
  unfold IsMBoundedOn
  by_contra! fails
  choose x hx hD lt using fun n ↦ fails (factorial n)
  obtain ⟨hU, hU'⟩ := forall_and.1 hx
  obtain ⟨y, -, bounded, mem⟩ := exists_limit x
  have ratio : IsUnitIn (localRing y) (f / g) :=
    (hf.isUnitIn_div (mem ht hU)).div_trans (hg.isUnitIn_div (mem ht' hU')).div_symm
  obtain ⟨n, ratio_le, inv_le⟩ := ((bounded _ ratio.mem).and (bounded _ ratio.inv_mem)).exists
  have unit_f := hf.isUnitIn (hU n).1 (hD n)
  have unit_g := hg.isUnitIn (hU' n).1 (hD n)
  refine (lt n).not_ge ?_
  simpa [(x n).P.specialization.map_div unit_f.mem unit_g.mem unit_g.inv_mem, log_div,
    Point.specialization_ne_zero unit_f, Point.specialization_ne_zero unit_g] using!
    (x n).P.specialization.abs_log_abs_le (unit_f.div unit_g) ratio_le inv_le

/-- **A Weil function is close to `-log |f|` on the bounded parts of any chart.** Let `l` be a Weil
function of the divisor `D`, divided by the local degree, and let `f` be an equation of `D` on a
chart. Then `l + log |f|` is `M_k`-bounded (`IsMBoundedOn`) on each bounded part of the chart. -/
theorem isMBoundedOn_normalised_add_logAbs {l : V.LocalHeight} {f : V.K} (hl : D.IsWeilFunction l)
    (ht : IsCoordinates U t) (hf : D.IsEquationOn U f) (M : ℕ+) :
    IsMBoundedOn D (boundedPart U t M) fun x ↦ l.normalised x.P x.w + logAbs f x := by
  -- The Weil function comes with a chart `W y` and an equation `v y` at each point `y`. Finitely
  -- many charts `W (y j)` cover `V`, and so do their bounded parts for some `B`. There the Weil
  -- function is close to `-log |v (y j)|`, which is close to `-log |f|`.
  choose W v _ t' mem hv ht' close using isWeilFunction_iff.1 hl
  obtain ⟨_, y, covers⟩ := exists_fin_cover mem
  obtain ⟨B, bounded⟩ := exists_mem_boundedPart (fun j ↦ ht' (y j)) covers
  have ratio (j) := isMBoundedOn_logAbs_sub (ht' (y j)) ht (hv (y j)) hf B M
  refine .of_cover (fun j ↦ (close (y j) B).sub (ratio j)) fun x hx ↦ ?_
  obtain ⟨j, hj⟩ := bounded x
  exact ⟨j, ⟨hj, hj, hx⟩, by simp [add_sub_assoc]⟩

/-- All large factorials are moduli (`HasModulus`) of a Weil function: they bound its distance from
the equations `f i` of the divisor on the bounded parts of the charts of an atlas. -/
theorem eventually_hasModulus {q : ℕ} {𝒜 : V.Atlas q s} {l : V.LocalHeight}
    {f : Fin (q + 1) → V.K} (hl : D.IsWeilFunction l) (hf : ∀ i, D.IsEquationOn (𝒜.U i) (f i))
    (M : ℕ+) : ∀ᶠ n in atTop, 𝒜.HasModulus D f l M (factorial n) :=
  (eventually_all.2 fun i ↦
    (isMBoundedOn_normalised_add_logAbs hl (𝒜.coordinates i) (hf i) M).eventually).mono
      fun _ ↦ hasModulus_iff.2

end SmoothProperVariety
