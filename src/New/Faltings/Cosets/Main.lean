import New.Faltings.Cosets.Coset
import New.Faltings.Cosets.OffCosets
import Lib.Height.Roots

/-!
# The effective Faltings theorems

This is the main file of the folder. Faltings' theorem says that the rational points of a subvariety
of an abelian variety over a number field `F` lie on finitely many cosets inside it. Here related
height bounds are explicit. They hold in commutative groups `G ⊆ ℙ^r`, such as abelian varieties and
tori, whose cotangent spaces are spanned by invariant forms with logarithmic poles
(`GroupWithLogForms`). Subgroups consist of points over an algebraic closure of `F`, heights are
relative, `ack` is Ackermann's function, and `N` is `∑ log N v` over the primes `v` at which the
given point reduces into the boundary (`boundaryCount`; there are none on an abelian variety).

* `exists_infinite_or_logHeight_le`: an `F`-point of a subvariety lies on a coset of an infinite
  subgroup inside it, or its height is linear in `N`, the heights of the equations and
  `log |disc F|`.
* `exists_coset_of_bounded_complexity`: for data of bounded degree and height over a subfield of
  bounded degree, every `F`-point lies on a coset of a subgroup with small equations, through a
  point of bounded degree over `F` whose height is linear in `N` and `log |disc F|`.

The point is generic, up to equations of bounded size, on a small variety `Y` in the subvariety. If
it lies on no infinite coset and `Y` is not a point, wedges of invariant forms have a nonconstant
ratio on `Y`, and induction on the dimension (`BigPairs.DimensionInduction`) gives the first bound
(`OffCosets`). For the second, `Y` is fibred in cosets over a base to which the log tensor bound
applies (`Coset`). These files measure degrees and heights on a growth scale, a fast growing
sequence of bounds `σ s` where each step raises the level `s` by a constant; this file compares the
scale with a row of `ack`. It is read by `Theorems.GroupsWithLogForms` and `Theorems.Faltings`.
The glossary and the definitions `CutsOutSubvariety` and `boundaryPrimes` are in the first part of
`UenoForms`; read that first.
-/

open MvPolynomial NumberField Real Set Size LogTangent Module Height FunctionField

namespace Faltings

/-- **Small roots have bounded degree and height.** Here `𝒮 s = ack 5 s` (`Size.𝒮`). Let at
most `𝒮.dim s` elements `y l` of `E` be roots of nonzero polynomials of degree and logarithmic
height at most `𝒮 s` in numbers of absolute height at most `H ≥ 1` in the number field `F`. They lie
in a number field `F'` with `[F' : F] ≤ 𝒮 (s + 1)`, and the height of `y` relative to `F'` is at
most `[F : ℚ] 𝒮 (s + 12) H`. -/
theorem exists_intermediateField_of_mem_smallPolyRoots {F E κ : Type} [Field F] [NumberField F]
    [Field E] [CharZero E] [Algebra F E] [Algebra.IsAlgebraic F E] [Fintype κ] {s : ℕ}
    (card_le : Fintype.card κ ≤ 𝒮.dim s) {H : ℝ} (hH : 1 ≤ H) {y : κ → E}
    (small : ∀ l, y l ∈ smallPolyRoots (𝒮 s) (algebraMap F E '' numbersOfHeightLE F H)) :
    ∃ (F' : IntermediateField F E) (_ : NumberField F') (y' : κ → F'), (fun l ↦ (y' l : E)) = y ∧
      finrank F F' ≤ 𝒮 (s + 1) ∧ logHeight y' ≤ finrank ℚ F * (𝒮 (s + 12) * H) := by
  let F' := IntermediateField.adjoin F (range y)
  obtain ⟨finite, degree_le⟩ := finrank_adjoin_range_le (image_subset_range ..) card_le small
  have : NumberField F' := .of_module_finite F F'
  let y' (l : κ) : F' := ⟨y l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  refine ⟨F', this, y', rfl, degree_le, ?_⟩
  have : Algebra.IsAlgebraic ℚ E := .trans ℚ F E
  have low := calc absLogHeight y' = absLogHeight y := (absLogHeight_map (algebraMap F' E) y').symm
    _ ≤ ∑ l, absLogHeight₁ (y l) :=
      (absLogHeight_le_affineAbsLogHeight y).trans (affineAbsLogHeight_le_sum y)
    _ ≤ 𝒮 (s + 11) * H := sum_absLogHeight₁_le_mul_of_mem_smallPolyRoots absorbs_id (by small)
      small hH (by simp [absLogHeight₁_map])
  calc logHeight y' = finrank ℚ F * (finrank F F' * absLogHeight y') := by
        rw [← finrank_mul_absLogHeight, ← finrank_mul_finrank ℚ F F', Nat.cast_mul, mul_assoc]
    _ ≤ _ := by grw [low, degree_le, 𝒮.mul_mul_le (r := s + 12) (by positivity) (by omega)]

namespace GroupWithLogForms

variable {k F E ι : Type} [Field k] [Field F] [NumberField F] [Field E] {r g : ℕ}

/-- The boundary count is `∑ log N v` over the boundary primes, so `[F : ℚ]` times their truncated
count. -/
theorem boundaryCount_eq [Algebra k F] (G : GroupWithLogForms k r) (z : Fin (r + 1) → F) :
    G.boundaryCount z = finrank ℚ F * truncatedCount (G.boundaryPrimes z) := by
  rw [finrank_mul_truncatedCount]
  simp [boundaryPrimes, boundaryRings, valuationSubring_mem_commonZeroValuations]
  rfl

variable [Algebra F E] [IsAlgClosure F E]

/-- **The height bound off the infinite cosets**, for a subvariety `V` of a group `G ⊆ ℙ^r` with
invariant forms. Let `g` bound the degrees of its equations `e` and their number plus `r`, and let
`H ≥ 0` bound the heights of their coefficients. Let a point of `V` have coordinates `y` in `F`.
Either it lies on a coset of an infinite subgroup inside the subvariety, or
`h_F(y) ≤ a(g) (N + H) + a(g + [F : ℚ]) (1 + log |disc F|)` with `a(g) = ack 8 (g + 5)`, where `N`
sums `log N v` over the boundary primes of `y`. The size of the group law does not enter, nor that
of the forms: logarithmic forms of any size are combinations of small ones. -/
theorem CutsOutSubvariety.exists_infinite_or_logHeight_le [Fintype ι] {G : GroupWithLogForms F r}
    {e : ι → MvPolynomial (Fin (r + 1)) F} {V : Set (G.Point E)} (cuts : G.CutsOutSubvariety e V)
    (card : Fintype.card ι + r ≤ g) (deg : ∀ i, (e i).totalDegree ≤ g) {H : ℝ} (hH : 0 ≤ H)
    (coeff_le : ∀ i m, logHeight₁ ((e i).coeff m) ≤ H) {y : Fin (r + 1) → F} {P : G.Point E}
    (hP : (G.proj P).HasCoordinates (algebraMap F E ∘ y)) (mem : P ∈ V) :
    (∃ B : AddSubgroup (G.Point E), Infinite B ∧ ∀ b ∈ B, P + b ∈ V) ∨
      logHeight y ≤ ack 8 (g + 5) * (G.boundaryCount y + H) +
        ack 8 (g + finrank ℚ F + 5) * (1 + log |(discr F : ℝ)|) := by
  -- Take a scale that absorbs `ack 6` and lies below the row `8` at levels linear in `g`.
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed F
  obtain ⟨σ, hσ, le_ack⟩ := GrowthScale.exists_absorbs_le_ack 6 8
  have room (d) : σ (g + 40 + d + 20) ≤ ack 8 (g + d + 5) := le_ack (by omega)
  -- The coefficients of the equations have absolute height at most `h`.
  let h := H / finrank ℚ F
  have nonneg : 0 ≤ h := by positivity
  have low (i a) : absLogHeight₁ ((e i).coeff a) ≤ h := by
    rw [le_div_iff₀' (Nat.cast_pos.2 finrank_pos), finrank_mul_absLogHeight₁]
    exact coeff_le i a
  -- Off the infinite cosets the absolute height is bounded.
  refine or_iff_not_imp_left.2 fun off ↦ ?_
  let N := truncatedCount (G.boundaryPrimes y)
  have height_le : absLogHeight y ≤ σ (g + 40) * (N + h + degreeDiscrError F (σ (g + 40))) :=
    cuts.absLogHeight_le mem off hσ card deg nonneg low hP
  -- Pass to the relative height.
  calc logHeight y = finrank ℚ F * absLogHeight y := (finrank_mul_absLogHeight y).symm
    _ ≤ ack 8 (g + 5) * (finrank ℚ F * (N + h)) +
          ack 8 (g + finrank ℚ F + 5) * (1 + log |(discr F : ℝ)|) :=
        hσ.id_of_ack.finrank_mul_le_of_le_degreeDiscrError (add_nonneg truncatedCount_nonneg nonneg)
          height_le ((σ.mono (by omega)).trans (room 0)) (room _)
    _ = _ := by
        rw [boundaryCount_eq, mul_add (finrank ℚ F : ℝ),
          mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]

/-- **Each rational point lies on a coset of bounded complexity.** Take a commutative group in `ℙ^r`
over a number field `k`, with closed invariant logarithmic forms that span its cotangent spaces, and
a subvariety `V`. Let `g` bound `r`, `[k : ℚ]`, and the degrees and the absolute heights of the
coefficients of the equations of `V`, of the forms and of the subtraction laws. Let
`a(g) = ack 6 (g + 5)`. Then each point `P` of `V` over a number field `F ⊇ k` lies on a coset
`Q + H` inside `V`, where the subgroup `H`, which may be trivial, has equations of size `a(g)`. The
point `Q` is defined over a field `F'` with `[F' : F] ≤ a(g)`, and its height relative to `F'` is at
most `a(g) N + a(g + [F : ℚ]) (1 + log |disc F|)`, where `N` sums `log N v` over the boundary primes
of `P`. -/
theorem CutsOutSubvariety.exists_coset_of_bounded_complexity [NumberField k] [Algebra k F]
    [Algebra k E] [IsScalarTower k F E] {G : GroupWithLogForms k r}
    {e : ι → MvPolynomial (Fin (r + 1)) k} {V : Set (G.Point E)} (cuts : G.CutsOutSubvariety e V)
    (closed : G.HasClosedForms) (finrank_le : finrank ℚ k ≤ g) (r_le : r ≤ g)
    (equations : ∀ i, (e i).totalDegree ≤ g ∧ ∀ m, absLogHeight₁ ((e i).coeff m) ≤ g)
    (laws : ∀ j l, (G.law j l).totalDegree ≤ g ∧ ∀ m, absLogHeight₁ ((G.law j l).coeff m) ≤ g)
    (forms : ∀ a b l, (G.formCoeff a b l).totalDegree ≤ g ∧
      ∀ m, absLogHeight₁ ((G.formCoeff a b l).coeff m) ≤ g)
    {z : Fin (r + 1) → F} {P : G.Point E} (hP : (G.proj P).HasCoordinates (algebraMap F E ∘ z))
    (mem : P ∈ V) :
    ∃ (H : AddSubgroup (G.Point E)) (Q : G.Point E) (F' : IntermediateField F E)
      (_ : NumberField F') (y : Fin (r + 1) → F'), G.IsSubgroupOfSize (ack 6 (g + 5)) H ∧
      (G.proj Q).HasCoordinates (algebraMap F' E ∘ y) ∧ P - Q ∈ H ∧ (∀ b ∈ H, Q + b ∈ V) ∧
      finrank F F' ≤ ack 6 (g + 5) ∧ logHeight y ≤ ack 6 (g + 5) * G.boundaryCount z +
        ack 6 (g + finrank ℚ F + 5) * (1 + log |(discr F : ℝ)|) := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed F
  have : Algebra.IsAlgebraic k E := .trans k F E
  -- On the scale `𝒮 = ack 5` the data have the level `g + 10`, as numbers of bounded degree and
  -- height are small roots.
  have small {τ : Type} [Fintype τ] {p : MvPolynomial τ k} (card : Fintype.card τ ≤ 2 * (g + 1))
      (hp : p.totalDegree ≤ g ∧ ∀ m, absLogHeight₁ (p.coeff m) ≤ g) :
      p ∈ smallPolysOver (𝒮 (g + 8 + 2)) (smallPolyRoots (𝒮 (g + 8 + 2)) ∅) τ :=
    have g_le : g ≤ 𝒮 (g + 8) := by small
    mem_smallPolysOver_of_coeff (card.trans (by small)) (hp.1.trans g_le) fun m ↦
      mem_smallPolyValues_of_mem <| mem_smallPolyRoots_empty_of_absLogHeight₁_le
        (finrank_le.trans g_le) ((hp.2 m).trans (mod_cast g_le))
  -- The coset has the level `u`. The height of its point costs `13` more levels, and comparing the
  -- error terms costs `d + 20`, where `d = [F : ℚ]`. The row `6` has room for all of these, as two
  -- applications of the row `5` cost two of its steps.
  let u := 𝒮 (g + 10 + 20)
  have room (d) : 𝒮 (u + 13 + d + 20) ≤ ack 6 (g + d + 5) :=
    calc 𝒮 (u + 13 + d + 20) = 𝒮 (u + (13 + d + 20)) := by simp only [add_assoc]
      _ ≤ ack 6 (g + d + 5) := Growth.ack_ack_add_le_ack_succ (by omega)
  have le_ack {s} (le : s ≤ u + 13) : 𝒮 s ≤ ack 6 (g + 5) := (𝒮.mono (by omega)).trans (room 0)
  -- So `P` lies in a coset of a small group `H`, through a point `Q` that is small over numbers
  -- whose height is linear in the boundary count `N`.
  let N := truncatedCount (G.boundaryPrimes z)
  let η := degreeDiscrError F (𝒮 u)
  obtain ⟨H, Q, y, sub_mem, inside, sized, has, roots : ∀ l,
      y l ∈ smallPolyRoots (𝒮 u) (algebraMap F E '' numbersOfHeightLE F (𝒮 u * (N + η)))⟩ :=
    cuts.exists_isSubgroupOfSize_coset closed (g := g + 10) (by omega)
      (fun i ↦ small (by simpa using by omega) (equations i))
      (fun j l ↦ small (by simpa using by omega) (laws j l))
      (fun a b l ↦ small (by simpa using by omega) (forms a b l)) hP mem le_rfl (le_ack le_self_add)
  -- The coordinates of `Q` generate a field `F'` of small degree, and are low.
  have one_le : 1 ≤ N + η :=
    le_add_of_nonneg_of_le truncatedCount_nonneg (one_le_degreeDiscrError ..)
  have few : Fintype.card (Fin (r + 1)) ≤ 𝒮.dim u := by small [show r + 1 ≤ u by small]
  obtain ⟨F', _, y', rfl, degree_le : finrank F F' ≤ 𝒮 (u + 1), low⟩ :=
    exists_intermediateField_of_mem_smallPolyRoots few
      (one_le_mul_of_one_le_of_one_le (𝒮.one_le_cast _) one_le) roots
  refine ⟨H, Q, F', inferInstance, y', sized, has, sub_mem, inside,
    degree_le.trans (le_ack (by omega)), ?_⟩
  rw [boundaryCount_eq]
  -- The factor `𝒮 (u + 12) 𝒮 u` of `N + η` is at most `𝒮 (u + 13)`.
  have height_le := calc (𝒮 (u + 12) * (𝒮 u * (N + η)) : ℝ)
    _ ≤ 𝒮 (u + 13) * (N + η) := 𝒮.mul_mul_le (by positivity) (by omega)
    _ ≤ 𝒮 (u + 13) * (N + degreeDiscrError F (𝒮 (u + 13))) :=
      mul_add_degreeDiscrError_mono truncatedCount_nonneg le_rfl (𝒮.mono le_self_add)
  -- Multiply by the degree `d`. The first term pays for `d N`, and the second for the error term.
  exact low.trans <| absorbs_id.finrank_mul_le_of_le_degreeDiscrError truncatedCount_nonneg
    height_le (le_ack le_rfl) (room (finrank ℚ F))

end GroupWithLogForms

end Faltings
