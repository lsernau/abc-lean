import Lib.BDivisor.Galois
import Lib.Elimination.Root.Bound
import New.Curves.SharpMordell.PointedCurve.AttainedRadius

/-!
# The ψ-divisor of the least radius, and the locus of bad reduction

This file constructs the *ψ-divisor*, the cotangent line at the centre, which `Positive` compares
with the log canonical class. Let `x` be the normal form of a pointed curve over a field `K ⊇ k` of
characteristic zero, `2 g + n ≥ 2` (see the glossary in `PointedCurve.Defs`). A *radius*
(`IsRadius`) is a number `a` such that the uniformiser `a t` has an integral Weierstrass form.
`IsBelowRadii` says that `a` is at most every radius over every extension, and `IsLeastRadiusAt`
that both hold. For `y² = x³ + π⁴` at a prime `π ∤ 6`, the number `1` is a radius, `π` is below all
radii, and the least radius `π ^ (2 / 3)` lies in an extension. `IsPsiDivisor x ψ` says that
`ψ = log |a|` for the least radius `a` at every real valuation of `K / k`.

**Result** (`IsModuliPoint.exists_isPsiDivisor`): this function is a *b-divisor*, a rational
combination of functions `log max |yᵢ|`, that is, a `ℚ`-Cartier divisor on some model. Indeed by
`AttainedRadius` the least radius is the least `max |bᵢ|`, in the pole orders from `2 g` on, over
the vectors `b` of roots of the
coordinates of forms that have bounded degree and height over `x` (`smallFormRoots`). These are
finitely many, so over the algebraic closure `ψ` is a minimum of hyperplane divisors. It is
Galois-invariant and descends to `K`. Also, bad reduction occurs only at the poles of finitely many
elements of `K` (`IsModuliPoint.exists_finset_hasPolesAlong`).
-/

open Finset FunctionField CartierBDivisor Size
open scoped NNReal

namespace PointedCurve

variable {g n : ℕ} {k K L : Type} [Field k] [Field K] [Algebra k K] [Field L]

/-- The b-divisor `ψ` is the *ψ-divisor* of the point `x`: the logarithm of its least radius at each
real valuation of `K / k`. It measures how far the normal form is from a minimal Weierstrass
equation, like the factor `u` in `a_i = u ^ i * a_i'` for an elliptic curve. -/
structure IsPsiDivisor (x : WeierstrassCoord g n → K) (ψ : CartierBDivisor k K) : Prop where
  /-- The vector `x` is the normal form of a pointed curve. -/
  isModuliPoint : IsModuliPoint x
  /-- At a valuation `v` of an algebraically closed extension that restricts to `w`, there is a
  least radius, of size `exp (ψ w)`. -/
  exists_eq_exp {L : Type} [Field L] [IsAlgClosed L] {ρ : K →+* L} {v : Valuation L ℝ≥0}
    {w : RealValuation k K} (hw : v.comap ρ = w.1) :
    ∃ a, IsLeastRadiusAt (ρ ∘ x) v.valuationSubring a ∧ v a = Real.exp (ψ w)

variable {x : WeierstrassCoord g n → K} {ψ : CartierBDivisor k K} {ρ : K →+* L}
    {v : Valuation L ℝ≥0}
  {w : RealValuation k K} {a : L}

/-- Let `exp ψ` be the least radius and `v` a valuation above `w`. A lower bound `a` for the radii
above `v` has `v a ≤ exp (ψ w)`. The field of `v` need not be algebraically closed. -/
theorem IsPsiDivisor.le_exp (R : IsPsiDivisor x ψ) (hw : v.comap ρ = w.1)
    (below : IsBelowRadii (ρ ∘ x) v.valuationSubring a) : v a ≤ Real.exp (ψ w) := by
  -- Extend `v` to the algebraic closure, and compare with a least radius `b` there.
  obtain ⟨v, rfl⟩ := exists_valuation_comap_eq (AlgebraicClosure L) v
  obtain ⟨b, least, size⟩ := R.exists_eq_exp (v := v) (ρ := (algebraMap L _).comp ρ) hw
  rw [← size]
  exact v.isEquiv_valuation_valuationSubring.le_iff_le.2
    (below _ (algebraMap L _) v.valuationSubring rfl b least.isRadius)

/-- Let `exp ψ` be the least radius. A least radius `a` at a valuation `v` above `w`, in any field,
has `v a = exp (ψ w)`. -/
theorem IsPsiDivisor.eq_exp (R : IsPsiDivisor x ψ) (hw : v.comap ρ = w.1)
    (least : IsLeastRadiusAt (ρ ∘ x) v.valuationSubring a) : v a = Real.exp (ψ w) := by
  -- Extend `v` to the algebraic closure. There two least radii have the same size.
  let ι := algebraMap L (AlgebraicClosure L)
  obtain ⟨v, rfl⟩ := exists_valuation_comap_eq (AlgebraicClosure L) v
  obtain ⟨b, least', size⟩ := R.exists_eq_exp (v := v) (ρ := ι.comp ρ) hw
  have same : v (ι a) = v b :=
    v.isEquiv_valuation_valuationSubring.eq_iff.2 ((least.map (ρ := ι)).valuation_eq least')
  rw [← size, ← same, Valuation.comap_apply]

/-- Let `exp ψ` be the least radius. If `x` has good reduction at a valuation `v` above `w`, in any
field, then `ψ w = 0`. -/
theorem IsPsiDivisor.eq_zero_of_isGoodAt (R : IsPsiDivisor x ψ) (hw : v.comap ρ = w.1)
    (good : IsGoodAt (ρ ∘ x) v.valuationSubring) : ψ w = 0 := by
  let ι := algebraMap L (AlgebraicClosure L)
  obtain ⟨v, rfl⟩ := exists_valuation_comap_eq (AlgebraicClosure L) v
  simpa using (R.eq_exp (ρ := ι.comp ρ) hw (good.map (ρ := ι)).isLeastRadiusAt_one).symm

variable (k) in
/-- Let `x` be the normal form of a pointed curve (`IsModuliPoint`) over an algebraically closed
field `K`. Then the logarithm of the least size of a radius of `x`, a factor that makes a
Weierstrass form and its values at the marks integral, is a b-divisor (`IsPsiDivisor`). -/
theorem IsModuliPoint.exists_isPsiDivisor_of_isAlgClosed [IsAlgClosed K] (hx : IsModuliPoint x) :
    ∃ ψ : CartierBDivisor k K, IsPsiDivisor x ψ := by
  -- The small roots of forms, in the pole orders from `2 g` on, are finitely many nonzero vectors.
  -- Take the least of their hyperplane divisors. The level `g + n + 1000` is that of
  -- `AttainedRadius`.
  let S := smallFormRoots x (g + n + 1000)
  let size (b : WeierstrassCoord g n → K) := hyperplaneDivisor k fun p : High g n ↦ b p
  have finite : S.Finite :=
    (Set.Finite.pi' fun _ ↦ finite_smallPolyRoots (Set.finite_range _)).subset fun _ ↦ (·.2)
  have nonempty : finite.toFinset.Nonempty :=
    finite.toFinset_nonempty.2 (smallFormRoots_nonempty le_rfl .of_isAlgClosed hx)
  let ψ := finite.toFinset.inf' nonempty size
  refine ⟨ψ, hx, fun {L _ _ ρ v w} hw ↦ ?_⟩
  -- At `w` the size of a vector is that of its largest entry, which is a radius.
  have entry (b) (hb : b ∈ S) : ∃ p : High g n,
      IsRadius x w.1.valuationSubring (b p) ∧ w.1 (b p) = Real.exp (size b w) := by
    obtain ⟨p, radius, largest⟩ := exists_isRadius_of_mem_formRoots w.1 hb.1
    refine ⟨p, radius, ?_⟩
    rw [hyperplaneDivisor_apply_of_forall_le largest,
      Real.exp_log (by simpa [pos_iff_ne_zero] using radius.ne_zero)]
  -- The minimum at `w` is attained by some `b ∈ S`. Take its largest entry `b p`.
  obtain ⟨b, hb, eq⟩ : ∃ b ∈ finite.toFinset, ψ w = size b w := by
    rw [apply_inf'_eq_inf'_comp _ (fun D : CartierBDivisor k K ↦ D w) fun _ _ ↦ inf_apply w]
    exact exists_mem_eq_inf' _ _
  obtain ⟨p, radius, size_eq : w.1 (b p) = Real.exp (ψ w)⟩ := eq ▸ entry b (by simpa using hb)
  -- It is below all radii, as it is at most the largest entry `c q` of each `c ∈ S`.
  have below : IsBelowRadii x w.1.valuationSubring (b p) := by
    refine isBelowRadii_of_forall_valuation_le le_rfl .of_isAlgClosed fun c hc ↦ ?_
    obtain ⟨q, -, size_c⟩ := entry c hc
    have le : (w.1 (b p) : ℝ) ≤ w.1 (c q) := by
      grw [size_eq, size_c, le_def.1 (inf'_le size (finite.mem_toFinset.2 hc)) w]
    exact ⟨q, w.1.isEquiv_valuation_valuationSubring.le_iff_le.1 le⟩
  -- So it is a least radius, also at `v`.
  rw [← hw] at radius below size_eq
  exact ⟨ρ (b p), .map ⟨radius, below⟩, size_eq⟩

variable (k) in
/-- **The least radius is a b-divisor.** Let `x` be the normal form of a pointed curve over a field
`K` of characteristic zero. At each valuation take the least factor `a` that makes the equations of
a form and its values at the marks integral (`IsRadius`). Then `log |a|` is a b-divisor, a rational
combination of hyperplane divisors. -/
theorem IsModuliPoint.exists_isPsiDivisor [CharZero K] (hx : IsModuliPoint x) :
    ∃ ψ : CartierBDivisor k K, IsPsiDivisor x ψ := by
  -- The least radius `X` over the algebraic closure `E` is Galois-invariant, so it descends.
  let E := AlgebraicClosure K
  obtain ⟨X, R⟩ := (hx.map (algebraMap K E)).exists_isPsiDivisor_of_isAlgClosed k
  have invariant (τ : Gal(E/K)) (v : RealValuation k E) :
      X v = X (v.comap (τ.toAlgHom.restrictScalars k)) := by
    -- As `τ` fixes `x`, both sides are the logarithm of the size of a least radius at `v`.
    have fixed : (τ : E →+* E) ∘ algebraMap K E ∘ x = algebraMap K E ∘ x :=
      funext fun p ↦ τ.commutes (x p)
    obtain ⟨a, least, size⟩ :=
      R.exists_eq_exp (ρ := τ) (v := v.1) (w := v.comap (τ.toAlgHom.restrictScalars k)) rfl
    rw [fixed] at least
    exact Real.exp_injective ((R.eq_exp (ρ := .id E) rfl least).symm.trans size)
  obtain ⟨ψ, rfl⟩ := exists_pullback_eq_of_invariant k invariant
  refine ⟨ψ, hx, fun {L _ _ ρ v w} hw ↦ ?_⟩
  -- Embed `E` in `L`, and restrict `v` to `E`.
  obtain ⟨φ, rfl⟩ : ∃ φ : E →+* L, φ.comp (algebraMap K E) = ρ :=
    let := ρ.toAlgebra
    ⟨_, (IsAlgClosed.lift : E →ₐ[K] L).comp_algebraMap⟩
  have over_k : (v.comap φ).IsTrivialOn k := ⟨fun a ↦ by simpa [← hw] using! w.2.eq_one a⟩
  obtain rfl : RealValuation.comap ⟨_, over_k⟩ (IsScalarTower.toAlgHom k K E) = w := Subtype.ext hw
  exact R.exists_eq_exp (w := ⟨_, over_k⟩) rfl

/-! ### Bad reduction -/

/-- **Good reduction spreads out.** There is a finite set `S ⊆ K` with this property. If a subring
`A` contains `S`, then the coordinates of the normal form `x` lie in `A`, and each specialisation of
`A` to a valuation ring takes `x` to a vector with good reduction there (`IsGoodAt`). -/
theorem IsModuliPoint.exists_finset_isGoodAt (hx : IsModuliPoint x) :
    ∃ S : Finset K, ∀ A : Subring K, ↑S ⊆ (A : Set K) →
      ∃ y : WeierstrassCoord g n → A, (↑) ∘ y = x ∧
      ∀ {F : Type} [Field F] (w : A →+* F) (U : ValuationSubring F), (∀ a, w a ∈ U) →
        IsGoodAt (w ∘ y) U := by
  -- Take the finitely many small roots over the coordinates, at a large level `s`.
  let s := g + n + 1000
  obtain ⟨S, hS⟩ : ∃ S : Finset K, ↑S = smallPolyRoots (𝒮 (s + 1)) (.range x) :=
    (finite_smallPolyRoots (Set.finite_range x)).exists_finset_coe
  refine ⟨S, fun A contains ↦ ?_⟩
  rw [hS] at contains
  lift x to WeierstrassCoord g n → A using fun p ↦ contains
    (mem_smallPolyRoots_of_mem ⟨p, rfl⟩) with y
  refine ⟨y, rfl, fun w U finite ↦ ?_⟩
  -- In `A` the small polynomials in `y` are zero or units, so `w` is finite on their quotients.
  have unit : ∀ a ∈ smallPolyValues (𝒮 s) (.range y), a ≠ 0 → IsUnit a :=
    Subring.isUnit_of_smallPolyRoots_subset (by rwa [← Set.range_comp'])
  have near : PreservesIntegrality 𝒮 s ⊤ U (pairs ((↑) ∘ y : _ → K) (w ∘ y)) :=
    preservesIntegrality_pairs A.subtype w y absorbs_id (fun a _ _ ↦ finite a) unit
  -- Hence the good reduction at the trivial valuation of `K` passes to `U`.
  exact isGoodAt_of_preservesIntegrality le_rfl hx.isGoodAt_top near

/-- **The bad locus is bounded.** There is a finite set `S ⊆ K` such that each valuation ring at
which the normal form `x` does not have good reduction omits an element of `S` (`HasPolesAlong`). -/
theorem IsModuliPoint.exists_finset_hasPolesAlong (hx : IsModuliPoint x) :
    ∃ S : Finset K, HasPolesAlong ↑S {O | IsGoodAt x O}ᶜ :=
  hx.exists_finset_isGoodAt.imp fun S spreads O contains bad ↦ by
    obtain ⟨y, rfl, good⟩ := spreads O.toSubring contains
    exact bad (good O.toSubring.subtype O (·.2))

end PointedCurve
