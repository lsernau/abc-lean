import New.Period.ToralLift.SelfIsogeny
import New.Period.Display.DeRhamPrime.Existence
import New.Period.AlgebraicPoint.Coordinates

/-!
# Good reduction of a point of bounded degree and height

An abelian variety over a number field has good reduction at almost all primes, and at a prime of
degree one its reduction is defined over `𝔽_p`. This file proves a form of this for an algebraic
point `y` of a Shimura variety `Γ \ X`, as needed for toral lifts: at the places over `p` where an
auxiliary finite set of algebraic numbers, of bounded degree and height, lies in `ℤ_p`. It
defines `HasReductionAt`, the hypothesis of `ToralLift.Main`; `DeRhamPrime.Defs` has the plan of the
folder.

Let `T` be a canonical projective model of `Γ \ X` and its congruence covers by modular forms.
Assume that the Lie algebra is quasi-split at every prime and that level, equations and field of
definition of `T` have size at most `C` (`IsSmall`). Consider the numbers that are algebraic over
the coordinates of `y` with an equation of degree and height bounded in terms of `C`. At a place
over `p` where these numbers lie in `ℤ_p`, the point `y` lifts a point over `𝔽_p`, and its Frobenius
acts on level structures away from `p` as a Frobenius element fixing `y` does (`hasReductionAt`).
Indeed they solve the equations for good reduction of `T` and for a standard basis of the de Rham
bundle at `y`. Their number is bounded in terms of `C`, and their degrees and heights are polynomial
in those of `y`. This gives the main result (`IsBoundedQuasiSplit.exists_forall_hasReductionAt`,
with a second scale that bounds `y`), from which `GaloisImage.Frobenius` finds such places over
small primes.

Reference: Bakker, Shankar, Tsimerman, Integral canonical models of exceptional Shimura varieties,
2024, Thm 1.3 (integral models); points over number fields are integral off finitely many primes
(routine).
-/

open Matrix Size

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale} {s : ℕ}
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ}

variable (T) in
/-- Good reduction of `y` at the place `v`, with Frobenius `u ∈ Aut(𝔤 ⊗ 𝔸_f)`: the model and
its flat bundle have good reduction (`DeRhamPrime`), and `y` is a lift of a point over `𝔽_p` on
whose level structure Frobenius acts by the prime-to-`p` part of `u`. It imitates an abelian variety
with good reduction at a prime of degree one, and is the hypothesis of `ToralLift.Main`. -/
structure HasReductionAt {p : ℕ} [Fact p.Prime] (v : PadicPlace p) (y : Fin n → ℝ) (u : T.K) :
    Prop where
  /-- Some automorphism of `ℂ` fixes `y` and acts on its level structures by `u`. -/
  mem_galoisImage : u ∈ T.galoisImage ⊥ y
  /-- All ratios `θ_i / θ_j` of the coordinates of `y` lie in `ℤ_p`. -/
  hasRatiosIn : HasRatiosIn v.padicInt (T.baseModel.θ y)
  /-- The point over `𝔽_p` below `y`, at a large split prime of good reduction. -/
  exists_primeFieldPoint : ∃ (_ : T.IsCanonical) (_ : T.GoodReduction v) (m : ℕ)
    (R : T.DeRhamPrime v m) (mem : y ∈ D.domain), Nonempty (R.PrimeFieldPoint ⟨y, mem⟩ u)

/-- A prime of good reduction in this sense is large, hence odd. -/
theorem HasReductionAt.ne {p : ℕ} [Fact p.Prime] {v : PadicPlace p} {u}
    (reduces : T.HasReductionAt v y u) : 2 ≠ p :=
  have ⟨_, _, _, e, _⟩ := reduces.exists_primeFieldPoint
  e.ne_two.symm

/-- Let the tower be canonical, quasi-split and of size at most `σ s` (`IsSmall`). Let `v` be
a place over `p` at which the roots of the polynomials of size `σ (s + 10 ^ 9)` over a set `C` that
contains the affine coordinates of `y` lie in `ℤ_p`, and let a Frobenius element
`φ` at `v` fix `y` and act on its level structures by `u`. Then `y` reduces at `v` to a point over
`𝔽_p` with Frobenius `u` away from `p`. Here a polynomial has size `g` if its degree is at most `g`
and its integer coefficients have absolute sum at most `2 ^ g`. The offset is not sharp. -/
theorem IsSmall.hasReductionAt (hT : T.IsSmall σ s) {p : ℕ} [Fact p.Prime] {v : PadicPlace p}
    {φ u C} (ratios : HasRatiosIn C (T.baseModel.θ y))
    (padic : smallPolyRoots (σ (s + 10 ^ 9)) C ⊆ v.padicInt)
    (frobenius : v.IsFrobeniusPow 1 φ) (marking : T.Marking φ y y u) :
    T.HasReductionAt v y u := by
  have := hT.toIsCanonical
  have mem : y ∈ D.domain := (T.mem_of_marking marking).1
  -- The prime is a de Rham prime `e`, and the point is split.
  have splits : v.SplitsSmallPolynomials (σ (s + 10 ^ 9)) :=
    (smallPolyRoots_mono le_rfl (Set.empty_subset _)).trans padic
  obtain ⟨r, m, ⟨e : T.DeRhamPrime v m⟩⟩ := hT.exists_deRhamPrime splits
  obtain ⟨E, S, frame⟩ := e.exists_hodgeFrame ⟨y, mem⟩
  have isSplitAt : T.IsSplitAt v e.hodge ⟨y, mem⟩ :=
    hT.isSplitAt frame ratios fun _ root ↦ padic (mem_smallPolyRoots_of_le root (by omega))
  -- A split point lifts a point over `𝔽_p`.
  exact
    { mem_galoisImage := marking.mem_galoisImage
      hasRatiosIn := isSplitAt.hasRatiosIn
      exists_primeFieldPoint := ⟨inferInstance, r, m, e, mem,
        e.nonempty_primeFieldPoint frobenius marking isSplitAt⟩ }

open IntermediateField in
/-- **Reduction at split places.** Let the tower be canonical and quasi-split, with constants at
most `σ s` (`IsBoundedQuasiSplit`). Let `y` have degree and height at most `τ s`, and put
`r = s + 10 ^ 9 + 11`. There is a set `S` of at most `τ.dim r` roots of integer polynomials of size
`τ r` that generates a field of definition of `y` and has this property. Let `S` lie in `ℤ_p` at the
place `v`, and let a Frobenius element `φ` at `v` fix `y` and act on its level structures by `u`.
Then `y` reduces at `v` to a point over `𝔽_p` with Frobenius `u` away from `p`. -/
theorem IsBoundedQuasiSplit.exists_forall_hasReductionAt (hT : T.IsBoundedQuasiSplit σ τ s)
    (hy : T.DegreeHeightLE k y (τ s)) :
    ∃ S : Finset ℂ, S.card ≤ τ.dim (s + 10 ^ 9 + 11) ∧
      (S : Set ℂ) ⊆ smallPolyRoots (τ (s + 10 ^ 9 + 11)) ∅ ∧ T.IsDefinedOver (adjoin ℚ S) y ∧
      ∀ {p} [Fact p.Prime] {v : PadicPlace p} {φ u}, (∀ a ∈ S, a ∈ v.padicInt) →
        v.IsFrobeniusPow 1 φ → T.Marking φ y y u → T.HasReductionAt v y u := by
  -- Take for `S` the roots of size `σ t` over the coordinates `C` of `y`, where `t = s + 10 ^ 9` is
  -- the level that `hasReductionAt` needs. The coordinates are few and small, hence so is `S`.
  obtain ⟨t, ht⟩ : ∃ t, s + 10 ^ 9 = t := exists_eq'
  rw [ht]
  let C : Set ℂ := Set.range fun i : _ × _ ↦ T.baseModel.θ y i.1 / T.baseModel.θ y i.2
  have ratios : HasRatiosIn C (T.baseModel.θ y) := fun i j ↦ ⟨(i, j), rfl⟩
  have few_C : C.ncard ≤ τ.dim t := by
    refine τ.le_dim_of_level_le (hT.le_dim_succ (t := s + 10) ?_) (by omega)
    simp only [C]
    small [hT.isSmall_baseModel.card_le]
  have small_C : C ⊆ smallPolyRoots (τ (t + 1)) ∅ := Set.range_subset_iff.2 fun i ↦
    mem_smallPolyRoots_of_le (hy.hasRatiosIn_smallPolyRoots i.1 i.2) (by omega)
  obtain ⟨finite, count⟩ : (smallPolyRoots (σ t) C).Finite ∧
      (smallPolyRoots (σ t) C).ncard ≤ 2 ^ σ (t + 4) :=
    ncard_smallPolyRoots_le C.toFinite (by rwa [← hT.dim_eq])
  obtain ⟨S, S_eq : S = smallPolyRoots (σ t) C⟩ := finite.exists_finset_coe
  -- A size of the scale `σ` is a dimension of the faster scale `τ`.
  have few : S.card ≤ τ.dim (t + 11) := calc
    _ ≤ 2 ^ σ (t + 4) := by rwa [← Set.ncard_coe_finset, S_eq]
    _ ≤ τ.dim (t + 11) := by small [hT.dimAbsorbs_two_pow, hT.size_le_dim (t + 4)]
  -- Small roots over few small numbers are small, ten levels higher.
  have size : (S : Set ℂ) ⊆ smallPolyRoots (τ (t + 11)) ∅ := fun a ha ↦
    have over_C : a ∈ smallPolyRoots (τ (t + 1)) C :=
      smallPolyRoots_mono (hT.size_le t) subset_rfl (S_eq.le ha)
    mem_smallPolyRoots_trans C.toFinite (by small) over_C small_C
  -- The number field `ℚ(S)` contains `ζ`, a small root, and the coordinates.
  have ζ_mem : T.ζ ∈ (S : Set ℂ) :=
    S_eq.ge (smallPolyRoots_mono (σ.mono (by omega)) (Set.empty_subset _) hT.ζ_mem_smallPolyRoots)
  obtain ⟨numberField, -⟩ := exists_finrank_adjoin_le_and_discr_le few size
  have defined : T.IsDefinedOver (adjoin ℚ S) y :=
    { mem := hy.mem
      finiteDimensional := numberField.to_finiteDimensional
      ζ_mem := subset_adjoin _ _ ζ_mem
      hasRatiosIn i j := subset_adjoin _ _ (S_eq.ge (mem_smallPolyRoots_of_mem (ratios i j))) }
  refine ⟨S, few, size, defined, fun {p _ v _ _} padic ↦ ?_⟩
  have roots : smallPolyRoots (σ t) C ⊆ v.padicInt := S_eq.ge.trans padic
  exact hT.hasReductionAt ratios (by rwa [ht])

end HermitianDatum.CongruenceTower

