import Lib.Birational.Canonical
import Lib.Curve.Divisor.Riemann
import Lib.Valuation.Gauss.ValuationRing

/-!
# Logarithmic vector fields on a field of rational functions

This file extends vector fields from a variety to its product with a line, with control of their
poles. Let `k ⊆ K ⊆ L` be fields of characteristic zero and `s ∈ L` transcendental over `K`. A
vector field is a `k`-derivation `θ`. It is *logarithmic* on a function `x` at a valuation ring `U`
if `θ x / x ∈ U`, as `s ∂/∂s` is on every nonzero `x ∈ K(s)` at `s = 0`.

The main results give `n + 1` vector fields on `L` that are logarithmic at a given valuation ring
`U` of `L`. In the first case `U` is a place of `K(s)` over `K`; the fields are logarithmic on its
units, and their Jacobian on a transcendence basis of `K / k` and `s` is `s`
(`exists_logarithmic_derivations_at_place`). In the second `U` has the Gauss valuation over `K` for
the variable `s` (`IsGaussFamily`), and `n` given vector fields on `K` are tangent to a boundary
(`IsTangentAt`), tested on a subfield `Y`. The new fields are tangent to its preimage, tested on
`Y(s)`, and their Jacobian on `n` functions and a monomial `w = a * s ^ m` with `a ∈ K` is `m * w`
times the original Jacobian (`exists_logarithmic_derivations_at_gauss`). The idea is to extend the
given vector fields so that they annihilate `s`, and to add `s ∂/∂s`. Both results are applied to
cones over a variety, in `Lib.Birational.Effective.Cone` and
`New.Curves.SharpMordell.PointedCurve.HeightBound.Cone`.
-/

open Polynomial IntermediateField Set

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k L] [Algebra K L]
  {U : ValuationSubring L}

namespace FunctionField

theorem _root_.RatFunc.isTranscendenceBasis_X :
    IsTranscendenceBasis K fun _ : Unit ↦ (RatFunc.X : RatFunc K) :=
  (Curve.isSeparating_X K).isTranscendenceBasis

theorem _root_.RatFunc.trdeg_le_one : Algebra.trdeg K (RatFunc K) ≤ 1 := by
  simp [RatFunc.isTranscendenceBasis_X.trdeg_eq_fintypeCard]

/-- A rational function whose pole at each place `U` of `K(X) / K` is at most `N` times that of `X`
is a polynomial of degree at most `N`. -/
theorem exists_natDegree_le_of_pole_le {g : RatFunc K} {N : ℕ}
    (hg : ∀ U, IsDivisorial K U → ∀ γ ∈ U, γ * RatFunc.X ∈ U → γ ^ N * g ∈ U) :
    ∃ P : K[X], P.natDegree ≤ N ∧ algebraMap K[X] (RatFunc K) P = g := by
  -- The bound holds at each valuation ring `U` over `K`: it is the whole field or a place.
  have poles : g ∈ polesLE K (fun _ : Unit ↦ RatFunc.X) N := by
    intro U hU γ hγ cancels
    obtain rfl | ne_top := eq_or_ne U ⊤
    · trivial
    · exact hg U (.of_curve K hU ne_top RatFunc.trdeg_le_one) γ hγ (cancels ())
  -- So `g` is a polynomial in one variable, indexed by `Unit`; rename the variable to `X`.
  obtain ⟨P, degree : P.totalDegree ≤ N, rfl⟩ := exists_aeval_eq_of_mem_polesLE
    RatFunc.isTranscendenceBasis_X.1 (by simp [RatFunc.adjoin_X]) poles
  refine ⟨P.aeval fun _ ↦ X, ?_, P.comp_aeval_apply _ (IsScalarTower.toAlgHom K K[X] (RatFunc K))⟩
  simpa using P.aeval_natDegree_le degree _ fun _ ↦ natDegree_X_le

variable {s : L} {a : K}

/-- A nonzero multiple of a transcendental element is transcendental. -/
theorem transcendental_algebraMap_mul (hs : Transcendental K s) (ha : a ≠ 0) :
    Transcendental K (algebraMap K L a * s) :=
  fun algebraic ↦ hs <| by simpa [ha] using (isAlgebraic_algebraMap (A := L) a⁻¹).mul algebraic

/-- Let `L = K(s)` with `s` transcendental, in characteristic zero, and let `U` be a place of
`L / K`. Let the derivation `θ` map `K` into `U`, and let `θ s / s ∈ U`. Then `θ` is tangent at
`U` to the boundary formed by the zero and the pole of `s`. -/
theorem isTangentAt_of_adjoin_eq_top [CharZero K] (hs : Transcendental K s) (top : K⟮s⟯ = ⊤)
    (hU : IsDivisorial K U) {θ : Derivation k L L}
    (regular : ∀ c, θ (algebraMap K L c) ∈ U) (log : θ s / s ∈ U) :
    IsTangentAt {V | V.valuation s ≠ 1} U θ := by
  -- One of the generators `s` and `1 / s` lies in `U`, say `s`.
  wlog mem : s ∈ U generalizing s with inverse
  · have on_inv : θ s⁻¹ / s⁻¹ ∈ U := by rwa [θ.logDeriv_inv, neg_mem_iff]
    simpa using inverse (mt IsAlgebraic.inv_iff.1 hs) (by rwa [adjoin_simple_inv]) on_inv
      ((U.mem_or_inv_mem s).resolve_left mem)
  -- The local ring `R` of `A = K[s]` at `U` has the coordinate `s`, so it is normal.
  let A := Algebra.adjoin K (range fun _ : Unit ↦ s)
  let R := localAt A U
  have : IsFractionRing A L := A.isFractionRing_of_adjoin_eq_top top (by simp [A])
  have coordinate : IsLocalCoordinates R fun _ : Unit ↦ s :=
    ⟨algebraicIndependent_unique_type_iff.2 hs, fun i ↦ subset_localAt_adjoin (mem_range_self i),
      span_range_eq_top_of_eq_localAt rfl⟩
  have : IsIntegrallyClosed R := coordinate.isIntegrallyClosed
  -- On a curve a normal local ring is the valuation ring that dominates it.
  have dominates : Dominates U R := dominates_localAt ((adjoin_subset_iff hU.isOver).2 (by simpa))
  have eq : R = hU.isOver.toSubalgebra := SetLike.ext' <|
    dominates.coe_eq_of_trdeg_le_one (by simp [coordinate.basis.trdeg_eq_fintypeCard])
  -- So `s` is a coordinate on the discrete valuation ring `U`, and `θ` is logarithmic on it.
  have : Algebra.EssFiniteType K L := .of_adjoin_eq_top (finite_singleton s) top
  have : IsDiscreteValuationRing U := hU.isDiscreteValuationRing
  rw [eq] at coordinate
  -- If `s` is a unit at `U`, then `U` is off the boundary by definition.
  exact coordinate.isTangentAt (off := fun unit ↦ not_not_intro (unit ())) regular fun _ ↦ log

variable [Algebra k K] [IsScalarTower k K L]

/-- Let `s ∈ L` be transcendental over `K`, and `L / K` of transcendence degree at most one. A
divisorial valuation ring `O` of `K / k` (`IsDivisorial`) is the restriction of a divisorial
valuation ring `U` of `L / k` with the Gauss valuation on `K[s]`: the value of a polynomial in `s`
is the largest value of a coefficient (`IsGaussFamily`). -/
theorem exists_isDivisorial_isGaussFamily (hs : Transcendental K s) (line : Algebra.trdeg K L ≤ 1)
    {O : ValuationSubring K} (hO : IsDivisorial k O) :
    ∃ U : ValuationSubring L, U.LiesOver O ∧ IsDivisorial k U ∧
      U.valuation.IsGaussFamily K fun _ : Unit ↦ s := by
  obtain ⟨U, rfl, gauss⟩ :=
    O.exists_isGaussFamily (T := fun _ : Unit ↦ s) (algebraicIndependent_unique_type_iff.2 hs)
  -- If `O` is a place of `K / F`, then `s` has a transcendental residue on the surface `L / F`.
  obtain ⟨F, constants, curve⟩ := hO.exists_curve
  have surface : Algebra.trdeg F L ≤ Fintype.card Unit + 1 := by
    grw [← trdeg_add_eq F K, curve, line, Fintype.card_unit, Nat.cast_one]
  have ne_top : U ≠ ⊤ := fun top ↦ hO.ne_top (top ▸ rfl)
  have divisor : IsDivisorial F U :=
    isDivisorial_of_isGaussFamily constants ne_top (gauss.restrictScalars F) surface
  exact ⟨U, rfl, divisor.restrictScalars, gauss⟩

variable [CharZero k] {σ : Type} [Fintype σ] [DecidableEq σ]

/-- **Extension of derivations by a variable.** In characteristic zero, let `s ∈ L` be
transcendental over the subfield `K`. Extend `n` derivations `δ l` of `K` to `L` so that they
annihilate `s`, and add `s ∂/∂s`, which annihilates `K`. On `n` elements `z j ∈ K` and one more
element `w ∈ L` these `n + 1` derivations have the Jacobian determinant
`det (δ l (z j)) * s ∂w/∂s`. -/
theorem exists_jacobian_sumElim_eq (z : σ → K) (δ : σ → Derivation k K K)
    (hs : Transcendental K s) : ∃ θ : σ ⊕ Unit → Derivation k L L,
    (∀ i c, θ i (algebraMap K L c) = algebraMap K L (Sum.elim δ 0 i c)) ∧
    (∀ i, θ i s = i.elim (fun _ ↦ 0) fun _ ↦ s) ∧
    ∀ w, jacobian θ (Sum.elim (algebraMap K L ∘ z) fun _ ↦ w) =
      θ (.inr ()) w * algebraMap K L (jacobian δ z) := by
  have : CharZero K := Algebra.charZero_of_charZero k K
  choose θ extension scales using fun i : σ ⊕ Unit ↦
    (Sum.elim δ 0 i).exists_extends_apply_eq hs (i.elim (fun _ ↦ 0) fun _ ↦ s)
  refine ⟨θ, extension, scales, fun w ↦ ?_⟩
  -- The matrix is block triangular, since `s ∂/∂s` annihilates `z`.
  rw [jacobian_sumElim_of_apply_eq_zero (by simp [extension _ _]),
    ← jacobian_hom_comp (D := δ) fun l ↦ extension (.inl l)]
  simp [jacobian, mul_comm, Function.comp_def]

/-- **Logarithmic vector fields at a point of the line.** In characteristic zero, let `z` be a
transcendence basis of `K / k`, and let `U` be a place of `L = K(s)` over `K`. Then there are
derivations `θ i` (in the proof `∂/∂zᵢ` and `s ∂/∂s`) that have the Jacobian `s` on `(z, s)` and are
tangent at `U` to the boundary formed by the zero and the pole of `s`. -/
theorem exists_logarithmic_derivations_at_place (hs : Transcendental K s) (top : K⟮s⟯ = ⊤)
    {z : σ → K} (hz : IsTranscendenceBasis k z) (hU : IsDivisorial K U) :
    ∃ θ : σ ⊕ Unit → Derivation k L L, jacobian θ (Sum.elim (algebraMap K L ∘ z) fun _ ↦ s) = s ∧
      ∀ i, IsTangentAt {V | V.valuation s ≠ 1} U (θ i) := by
  -- Extend the `∂/∂zᵢ` and add `s ∂/∂s`. These fields preserve `K` and are logarithmic on `s`.
  have : CharZero K := Algebra.charZero_of_charZero k K
  obtain ⟨θ, extension, scales, value⟩ := exists_jacobian_sumElim_eq z (partials k z) hs
  refine ⟨θ, by simp [value, scales, hz.jacobian_self], fun i ↦ ?_⟩
  have on_s : θ i s / s ∈ U := U.logDeriv_mem_iff.2 (by cases i <;> simp [scales])
  have regular (c) : θ i (algebraMap K L c) ∈ U := extension i c ▸ hU.isOver _
  exact isTangentAt_of_adjoin_eq_top hs top hU regular on_s

/-- **Logarithmic vector fields at a Gauss point.** In characteristic zero, let `U` have the Gauss
valuation over `K` for the variable `s`. Let `n` derivations `δ l` of `K` be tangent at `U ∩ K` to a
boundary `Δ` on a subfield `Y`: the quotient `δ l c / c` lies in `U` for the units `c ∈ Y` of `U`,
and for all `c ∈ Y` if `U ∩ K ∈ Δ`. Then, for any `n` functions `z` in `K`, there are `n + 1`
derivations of `L` that are in this sense tangent at `U` to the preimage of `Δ`, on the field
`Y(s)`. On `z` and a monomial `w = a * s ^ m` with `a ∈ K` their Jacobian is
`m * w * det (δ l (z j))`. -/
theorem exists_logarithmic_derivations_at_gauss
    (gauss : U.valuation.IsGaussFamily K fun _ : Unit ↦ s) (Y : Type) [Field Y]
    [Algebra Y K] [Algebra Y L] [IsScalarTower Y K L] (z : σ → K) {δ : σ → Derivation k K K}
    {Δ : Set (ValuationSubring K)}
    (tangent : ∀ l, IsTangentAt Δ (U.comap (algebraMap K L)) (δ l) (range (algebraMap Y K))) :
    ∃ θ : σ ⊕ Unit → Derivation k L L,
      (∀ (a : K) (m : ℤ),
        jacobian θ (Sum.elim (algebraMap K L ∘ z) fun _ ↦ algebraMap K L a * s ^ m) =
          m * (algebraMap K L a * s ^ m) * algebraMap K L (jacobian δ z)) ∧
      ∀ i, IsTangentAt {V | V.comap (algebraMap K L) ∈ Δ} U (θ i) Y⟮s⟯ := by
  -- Extend the `δ l` so that they annihilate `s`, and add `s ∂/∂s`, which multiplies `w` by `m`.
  have unit : U.valuation s = 1 := gauss.valuation_eq_one ()
  have ne : s ≠ 0 := fun zero ↦ by simp [zero] at unit
  obtain ⟨θ, extension, scales, value⟩ :=
    exists_jacobian_sumElim_eq z δ (gauss.algebraicIndependent.transcendental ())
  have euler (a) (m : ℤ) :
      θ (.inr ()) (algebraMap K L a * s ^ m) = m * (algebraMap K L a * s ^ m) := by
    simp [extension, scales, Derivation.leibniz_zpow, zpow_sub_one₀ ne, ne, mul_left_comm]
  refine ⟨θ, fun a m ↦ by rw [value, euler], fun i x hx x_unit ↦ U.logDeriv_mem_iff.2 ?_⟩
  -- To see that `θ i` does not increase the value of `x ∈ Y(s)`, it suffices to look at `s` and at
  -- the constants `c ∈ Y` that have the value one or the value of `x`.
  rw [← range_const (ι := Unit)] at hx
  have on_variable : U.valuation (θ i s) ≤ 1 := by cases i <;> simp [scales, unit]
  refine (gauss.restrictScalars Y).derivation_le (fun _ ↦ on_variable) hx fun c hc ↦ ?_
  rw [IsScalarTower.algebraMap_apply Y K L] at hc ⊢
  obtain l | _ := i
  · -- The field extends `δ l`. Off the boundary `c` is a unit, as `x` is.
    have log : δ l (algebraMap Y K c) / algebraMap Y K c ∈ U.comap (algebraMap K L) :=
      tangent l _ ⟨c, rfl⟩ fun off ↦ by simpa [U.valuation_comap_eq_one_iff, x_unit off] using hc
    exact U.logDeriv_mem_iff.1 (by simpa [extension] using log)
  · -- The last field annihilates `c`.
    simp [extension]

end FunctionField
