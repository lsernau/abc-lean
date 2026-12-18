import Lib.Projective.ZariskiMain
import Lib.StableReduction.Models.Cover

/-!
# Local rings of a model

This file describes the local rings of a normal model of a curve over a valuation ring. Here `L / K`
is a function field of one variable and `W` a valuation ring of `K`, of any rank. The Gauss points
of `f ∈ L` are the extensions to `L` of the Gauss valuation of `K(f)`. A model `M` is the
normalisation of `ℙ¹_W` in `L` along some `f`; the components of its special fibre are the Gauss
points of `f`. A valuation ring `U` of `L` over `W` (that is, `U ∩ K = W`) has a centre on `M`, with
local ring `M.localRing U`.

The tools are going down (`exists_place_valuation_lt_one`) and Zariski's main theorem
(`subset_or_exists_isGauss`), stated for valuation rings. The local ring is normal, that is,
integrally closed in `L`, and dominated by `U`, and `U'` has the same centre as `U` if it dominates
`M.localRing U` (`localRing_eq_of_dominates`). If `M` is the normalisation along `f ∈ U`, it is the
least normal `W`-algebra that contains `f` and is dominated by `U`
(`IsNormalizationAlong.localRing_le`). If `K` is algebraically closed, it lies in each normal
`W`-algebra that `U` dominates, unless a component through the centre dominates that algebra too
(`localRing_le_or_exists_dominates`). `Models.Hartogs` uses this to describe the closed points of a
model.

Reference: Temkin, Stable modification of relative curves, 2010, §4.2, Lemma 4.2.2, Prop. 4.2.3.
-/

open IsLocalRing Module FunctionField IntermediateField Polynomial

noncomputable section

/-- **Going down** for valuation rings. Let `R` be a normal domain in a field `L`, and let the
valuation ring `U` of `L` contain the integral closure `A` of `R`. If the prime element `r` of `R`
lies in the maximal ideal of `U`, then some valuation ring `T` whose maximal ideal meets `R` in
`(r)` contains the localisation of `A` at the centre of `U`. -/
theorem FunctionField.exists_localAt_integralClosure_subset {R L : Type*} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field L] [Algebra R L] [FaithfulSMul R L] {U : ValuationSubring L}
    (hU : (integralClosure R L : Set L) ⊆ U) {r : R} (prime : Prime r)
    (small : U.valuation (algebraMap R L r) < 1) : ∃ T : ValuationSubring L,
      (localAt (integralClosure R L) U : Set L) ⊆ T ∧
        ∀ a, T.valuation (algebraMap R L a) < 1 ↔ r ∣ a := by
  have := (Ideal.span_singleton_prime prime.ne_zero).2 prime
  have below : Ideal.span {r} ≤ (centre _ U hU).under R := by simpa [mem_centre]
  obtain ⟨P, le, _, above⟩ := Ideal.exists_ideal_le_liesOver_of_le (centre _ U hU) below
  obtain ⟨T, hT, rfl⟩ := exists_eq_centre P
  exact ⟨T, localAt_subset_of_centre_le hU hT le,
    by simp [← Ideal.mem_span_singleton, above.over, mem_centre]⟩

/-- Let the valuation ring `U` dominate the local ring `B`, and let the valuation ring `U'` contain
`B`. Then for some valuation ring `T` of the residue field of `U'`, the composite of `U'` with `T`
(the elements of `U'` with residue in `T`) also dominates `B`. -/
theorem FunctionField.Dominates.exists_composite {A L : Type*} [CommRing A] [Field L] [Algebra A L]
    {U U' : ValuationSubring L} {B : Subalgebra A L} (hB : Dominates U B)
    (subset : (B : Set L) ⊆ U') :
    ∃ T : ValuationSubring (IsLocalRing.ResidueField U'), Dominates (U'.place.composite T) B := by
  have := hB.isLocalRing
  obtain ⟨T, mem, small⟩ := U'.exists_composite_valuation_lt_one B.val.toRingHom (subset ·.2)
  exact ⟨T, hB.of_valuation_lt_one (fun a ha ↦ mem ⟨a, ha⟩)
    fun a ha lt ↦ small ⟨a, ha⟩ (hB.mem_maximalIdeal_iff.2 lt)⟩

namespace Curve

variable {K L : Type*} [Field K] {W : ValuationSubring K} [Field L] [Algebra K L]
  {U U' : ValuationSubring L}

/-! ### Going down and Zariski's main theorem -/

/-- Let the nonconstant function `t` lie in the maximal ideal of a valuation ring `U` over `W`. Then
`t` vanishes at some place whose valuation ring contains the local ring at `U` of the integral
closure of `W[t]`. -/
theorem exists_place_valuation_lt_one [IsFunctionField K L] {t : L} (ht : Transcendental K t)
    (hU : U.LiesOver W) (small : U.valuation t < 1) :
    ∃ Q : Place K L, (localAt (integralOver W {t}) U : Set L) ⊆ Q.ring ∧
      Q.ring.valuation t < 1 := by
  -- Go down to a ring `T` with the centre `(t)` on the polynomial ring `W[t]`.
  let e := algEquivOfTranscendental W t (ht.restrictScalars Subtype.val_injective)
  have : IsIntegrallyClosed (Algebra.adjoin W {t}) := .of_equiv e.toRingEquiv
  obtain ⟨T, through : (localAt (integralOver W {t}) U : Set L) ⊆ T,
      centre : ∀ r : Algebra.adjoin W {t}, T.valuation r < 1 ↔ e X ∣ r⟩ :=
    exists_localAt_integralClosure_subset (hU.integralOver_subset (U.nonunits_subset small))
      ((MulEquiv.prime_iff e).2 prime_X) (by simpa [e])
  have small_iff (p : W[X]) : T.valuation (aeval t p) < 1 ↔ p.coeff 0 = 0 := by
    rw [← X_dvd_iff, ← map_dvd_iff e, ← centre]
    simp [e]
  have zero : T.valuation t < 1 := by simpa using small_iff X
  -- The nonzero constants are units of `T`, so it is the ring of a place.
  have constants (c : K) : algebraMap K L c ∈ T := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective W c
    have le : T.valuation (algebraMap W L a) ≤ T.valuation (algebraMap W L b) := calc
      _ ≤ 1 := T.valuation_le_one ⟨_, through (algebraMap_mem _ a)⟩
      _ ≤ _ := by simpa [nonZeroDivisors.ne_zero hb] using small_iff (C b)
    rw [map_div₀]
    exact T.div_mem_of_valuation_le le
  obtain ⟨Q, rfl⟩ := (eq_top_or_exists_ring_eq T constants).resolve_left
    (ne_top_of_valuation_lt_one ht.ne_zero zero)
  exact ⟨Q, through, zero⟩

/-- If `U` lies over `W` and dominates a `W`-algebra `B`, then each valuation ring that dominates
`B` lies over `W`. -/
theorem _root_.ValuationSubring.LiesOver.of_dominates {B : Subalgebra W L} (hU : U.LiesOver W)
    (hB : Dominates U B) (hU' : Dominates U' B) : U'.LiesOver W :=
  (hB.comap_eq hU' fun c hc ↦ B.algebraMap_mem ⟨c, hU.le hc⟩).trans hU

/-- **Zariski's main theorem** for curves over `W`. Let the valuation ring `U` over `W` contain the
finite set `s` and dominate a `W`-algebra `B` that is integrally closed in `L`. Then `s ⊆ B`, or a
Gauss point `V` of some `g ∈ s` dominates `B` and contains `s`. Geometrically, `V` is a curve on the
spectrum of `W[s]` that maps to the point `B`. -/
theorem subset_or_exists_isGauss (hU : U.LiesOver W) {s : Set L} (finite : s.Finite)
    (subset : s ⊆ U) {B : Subalgebra W L} [IsIntegrallyClosedIn B L] (hB : Dominates U B) :
    s ⊆ B ∨
      ∃ V : ConstantReduction W L, Dominates V.ring B ∧ s ⊆ V.ring ∧ ∃ g ∈ s, V.IsGauss g := by
  have constants (c : K) (hc : algebraMap K L c ∈ U) : algebraMap K L c ∈ B :=
    B.algebraMap_mem ⟨c, hU.le hc⟩
  refine (subset_or_exists_isGaussFamily constants hB finite subset).imp_right
    fun ⟨U', dominates, contains, g, hg, gauss⟩ ↦ ?_
  -- The ring `U'` lies over `W`, as it dominates `B`. So it is a Gauss point of `g`.
  exact ⟨⟨U', hU.of_dominates hB dominates, g, gauss⟩, dominates, contains, g, hg,
    ConstantReduction.isGauss_iff_isGaussFamily.2 gauss⟩

namespace Model

variable {M : Model W L} {f x : L} {b : Branch W L} {V : ConstantReduction W L}

/-! ### Functions that are regular at a point -/

/-- The local rings of a model are integrally closed in `L`. -/
instance : IsIntegrallyClosedIn (M.localRing U) L :=
  inferInstanceAs (IsIntegrallyClosedIn (localAt (integralOver ..) U) L)

/-- A valuation ring over `W` dominates the local ring of `M` at its centre. -/
theorem dominates_localRing (hU : U.LiesOver W) : Dominates U (M.localRing U) :=
  dominates_localAt (U.integralOver_subset hU.algebraMap_mem Set.inter_subset_left)

/-- A valuation ring over `W` contains the local ring of `M` at its centre. -/
theorem localRing_subset (hU : U.LiesOver W) : (M.localRing U : Set L) ⊆ U :=
  (dominates_localRing hU).subset

/-- A morphism `M → ℙ¹_W` (its Gauss points are components) that lies in `U` is regular at the
centre of `U`. -/
theorem mem_localRing_of_mem_morphisms (hf : f ∈ M.morphisms) (hfU : f ∈ U) : f ∈ M.localRing U :=
  le_localAt _ U (subset_integralOver ⟨hfU, hf⟩)

/-- If `U'` contains the local ring at the centre of `U`, so does the local ring at its centre. -/
theorem localRing_le_of_subset (subset : (M.localRing U : Set L) ⊆ U') :
    M.localRing U ≤ M.localRing U' :=
  -- The generators for `U` lie in `U'`, so they are among those for `U'`.
  have generators : ↑U ∩ M.morphisms ⊆ M.localRing U' := fun _ ⟨mem, hg⟩ ↦
    mem_localRing_of_mem_morphisms hg (subset (mem_localRing_of_mem_morphisms hg mem))
  calc M.localRing U ≤ localAt (M.localRing U) U' := le_localAt ..
    _ = localAt (integralOver ..) U' := localAt_localAt subset
    _ ≤ M.localRing U' := localAt_le_localAt (integralOver_le generators)

/-- The valuation ring of a branch `b` (a Gauss point with a place of its residue field) contains
`M.point b`, the local ring of `M` at the closed point under `b`. -/
theorem point_subset_ring (b : Branch W L) : (M.point b : Set L) ⊆ b.ring :=
  localRing_subset b.liesOver

/-- A function regular at the closed point under `b` is a unit of its local ring if and only if it
is a unit of the valuation ring of `b`. -/
theorem isUnitIn_point_iff (hx : x ∈ M.point b) : IsUnitIn (M.point b) x ↔ b.ring.valuation x = 1 :=
  (dominates_localRing b.liesOver).isUnitIn_iff_valuation_eq_one hx

/-- A function that is regular at the closed point under `b` is integral at the Gauss point of
`b`. -/
theorem point_subset_component (b : Branch W L) : (M.point b : Set L) ⊆ b.1.ring :=
  (point_subset_ring b).trans b.ring_le_component_ring

/-- The reduction of a function that is regular at the closed point under `b` has no pole at `b`. -/
theorem redValuation_le_one_of_mem_point (hx : x ∈ M.point b) : b.redValuation x ≤ 1 :=
  (b.mem_ring_iff.1 (point_subset_ring b hx)).2

/-- A function that is regular at a closed point is integral on every component through that
point. -/
theorem mem_ring_of_mem_point {p : Subalgebra W L} (hb : b ∈ M.branchesAt p) (hx : x ∈ p) :
    x ∈ b.1.ring :=
  point_subset_component b (hb.2.ge hx)

/-- A finite morphism `f : M → ℙ¹_W` is regular at the centre of each valuation ring that
contains it. -/
theorem IsNormalizationAlong.mem_localRing (hf : M.IsNormalizationAlong f) (finite : f ∈ U) :
    f ∈ M.localRing U :=
  mem_localRing_of_mem_morphisms (fun _ ↦ hf.mem_components_iff.2) finite

variable (M U) in
/-- The model is the normalisation along a function that is regular at a given point. -/
theorem exists_mem_isNormalizationAlong : ∃ f ∈ M.localRing U, M.IsNormalizationAlong f :=
  have ⟨f, hf⟩ := M.exists_isNormalizationAlong
  (U.mem_or_inv_mem f).elim (⟨f, hf.mem_localRing ·, hf⟩) (⟨f⁻¹, hf.inv.mem_localRing ·, hf.inv⟩)

/-! ### Centres -/

variable [IsFunctionField K L]

/-- Let `M` be the normalisation along `f`. A `W`-algebra that is integrally closed in `L`, contains
`f` and is dominated by `U` contains the local ring of `M` at the centre of `U`. -/
theorem IsNormalizationAlong.localRing_le (hf : M.IsNormalizationAlong f) (hU : U.LiesOver W)
    {B : Subalgebra W L} [IsIntegrallyClosedIn B L] (hB : Dominates U B) (mem : f ∈ B) :
    M.localRing U ≤ B := by
  -- A component that dominates `B` is equal to it. So by Zariski's main theorem `B` holds each
  -- morphism `g ∈ U`.
  have generators : ↑U ∩ M.morphisms ⊆ B := fun g ⟨inside, hg⟩ ↦ by
    obtain subset | ⟨V, dominates, -, g, rfl, gauss : V.IsGauss g⟩ :=
      subset_or_exists_isGauss (s := {g}) hU (by simp) (by simpa) hB
    · exact subset rfl
    · exact ((hf.mem_components_iff.1 (hg V gauss)).coe_eq_ring dominates mem).ge gauss.mem_ring
  exact hB.localAt_le (integralOver_le generators)

/-- A valuation ring that dominates the local ring of `M` at the centre of a valuation ring over `W`
lies over `W` and has its centre there. -/
theorem localRing_eq_of_dominates (hU : U.LiesOver W) (hU' : Dominates U' (M.localRing U)) :
    U'.LiesOver W ∧ M.localRing U' = M.localRing U := by
  obtain ⟨f, mem, hf⟩ := M.exists_mem_isNormalizationAlong U
  have above : U'.LiesOver W := hU.of_dominates (dominates_localRing hU) hU'
  exact ⟨above, (hf.localRing_le above hU' mem).antisymm (localRing_le_of_subset hU'.subset)⟩

/-- Let `U` lie over `W`. If `U'` contains the local ring of `M` at the centre of `U`, then some
valuation ring inside `U'` lies over `W` and has the same centre as `U`. -/
theorem exists_le_localRing_eq (hU : U.LiesOver W) (subset : (M.localRing U : Set L) ⊆ U') :
    ∃ T ≤ U', T.LiesOver W ∧ M.localRing T = M.localRing U :=
  have ⟨A, dominates⟩ := (dominates_localRing hU).exists_composite subset
  ⟨_, U'.place.composite_le A, localRing_eq_of_dominates hU dominates⟩

/-- A component that dominates a local ring of `M` is equal to it. -/
theorem coe_localRing_eq (hV : V ∈ M.components)
    (dominates : Dominates V.ring (M.localRing U)) : (M.localRing U : Set L) = V.ring :=
  have ⟨_, mem, hf⟩ := M.exists_mem_isNormalizationAlong U
  (hf.mem_components_iff.1 hV).coe_eq_ring dominates mem

variable [IsAlgClosed K]

/-- For algebraically closed `K`, closed points are closed: if the ring of the branch `b` contains
the local ring of the point under `c`, then `b` and `c` lie over the same point. -/
theorem point_eq_of_subset {c : Branch W L} (subset : (M.point c : Set L) ⊆ b.ring) :
    M.point c = M.point b := by
  -- Some ring over `W` inside that of `b` has the centre of `c`. It is the ring of `b`.
  obtain ⟨T, le, isOver, centre⟩ := exists_le_localRing_eq c.liesOver subset
  rwa [b.eq_ring_of_le le isOver, eq_comm] at centre

variable (M) in
/-- For algebraically closed `K`, poles can be moved away from finitely many closed points: the
model is the normalisation along a function that is regular at the points under finitely many given
branches. -/
theorem exists_isNormalizationAlong_mem_point {N : Set (Branch W L)} (finite : N.Finite) :
    ∃ g, M.IsNormalizationAlong g ∧ ∀ b ∈ N, g ∈ M.point b := by
  -- Take `g = 1 / (f - a)`, where the residue of `a` differs from the values of `f`. Then `f - a`
  -- vanishes on no branch.
  obtain ⟨f, hf⟩ := M.exists_isNormalizationAlong
  obtain ⟨r, off⟩ := (finite.image (·.value f)).exists_notMem
  obtain ⟨a, rfl⟩ := residue_surjective r
  have hg : M.IsNormalizationAlong (f - algebraMap W L a)⁻¹ := (hf.sub_algebraMap a).inv
  refine ⟨_, hg, fun b hb ↦ hg.mem_localRing (by_contra fun pole ↦ ?_)⟩
  have zero : b.ring.valuation (f - algebraMap W L a) < 1 :=
    b.ring.mem_nonunits_iff_or.2 (.inr pole)
  have regular : f ∈ b.ring := b.liesOver.mem_of_valuation_sub_lt_one zero
  exact off ⟨b, hb, ((b.valuation_sub_lt_one_iff regular a).1 zero).symm⟩

/-! ### Zariski's main theorem on a model -/

/-- For algebraically closed `K`, the constant reduction `V` is a Gauss point of `x` if and only if
`x` is integral at `V` and its reduction has a pole at some branch of `V`. -/
theorem _root_.Curve.ConstantReduction.isGauss_iff_exists_notMem :
    V.IsGauss x ↔ x ∈ V.ring ∧ ∃ P, x ∉ Branch.ring ⟨V, P⟩ := by
  refine (and_iff_right_of_imp (·.mem_ring)).symm.trans (and_congr_right fun hx ↦ ?_)
  simp [ConstantReduction.IsGauss, Transcendental, isAlgebraic_iff_valuation_le_one,
    Branch.mem_ring_iff, hx]

/-- For algebraically closed `K`, if the reduction of a unit of `V` has no pole, it has no zero
either. -/
theorem _root_.Curve.ConstantReduction.inv_mem_branch {σ : L} (unit : V.ring.valuation σ = 1)
    (no_pole : ∀ P, σ ∈ Branch.ring ⟨V, P⟩) (P) : σ⁻¹ ∈ Branch.ring ⟨V, P⟩ := by
  -- `V` is not a Gauss point of `σ`, hence not of `1 / σ`.
  have constant : ¬V.IsGauss σ⁻¹ := by simp [V.isGauss_inv, V.isGauss_iff_exists_notMem, no_pole]
  obtain ⟨-, -, inv_mem⟩ := V.ring.valuation_eq_one_iff_isUnitIn.1 unit
  exact by_contra fun pole ↦ constant (V.isGauss_iff_exists_notMem.2 ⟨inv_mem, P, pole⟩)

/-- For algebraically closed `K`, if a Gauss point is not a component, a function regular at its
centre has no pole on any of its branches. -/
theorem localRing_subset_branch (hV : V ∉ M.components) (P) :
    (M.localRing V.ring : Set L) ⊆ Branch.ring ⟨V, P⟩ := by
  -- A generator with a pole on a branch would have `V` among its Gauss points.
  have integral (P) : (integralOver W (V.ring ∩ M.morphisms) : Set L) ⊆ Branch.ring ⟨V, P⟩ :=
    ValuationSubring.integralOver_subset _ (Branch.liesOver _).algebraMap_mem fun g ⟨mem, hg⟩ ↦
      by_contra fun pole ↦ hV (hg V (V.isGauss_iff_exists_notMem.2 ⟨mem, P, pole⟩))
  exact localAt_subset (integral P) fun σ hσ unit ↦ V.inv_mem_branch unit (integral · hσ) P

/-- For algebraically closed `K`, if the constant reduction `V` is not a component of `M`, a
function regular at the centre of `V` does not have transcendental residue at `V`. -/
theorem not_isGauss_of_mem_localRing (hV : V ∉ M.components) (hx : x ∈ M.localRing V.ring) :
    ¬V.IsGauss x := fun gauss ↦
  have ⟨_, P, pole⟩ := V.isGauss_iff_exists_notMem.1 gauss
  pole (localRing_subset_branch hV P hx)

variable (M) in
/-- **Zariski's main theorem** on a model, for algebraically closed `K`. Let the valuation ring `U`
over `W` dominate a `W`-algebra `B` that is integrally closed in `L`. Then `B` contains the local
ring of `M` at the centre of `U`, or some component of `M` through this centre dominates `B`. -/
theorem localRing_le_or_exists_dominates (hU : U.LiesOver W) {B : Subalgebra W L}
    [IsIntegrallyClosedIn B L] (hB : Dominates U B) : M.localRing U ≤ B ∨
      ∃ V ∈ M.components, (M.localRing U : Set L) ⊆ V.ring ∧ Dominates V.ring B := by
  -- Let `M` be the normalisation along `f ∈ U`, and `A` the integral closure of `W[f]`.
  obtain ⟨f, f_regular, hf⟩ := M.exists_mem_isNormalizationAlong U
  have finite : f ∈ U := localRing_subset hU f_regular
  let A := integralOver W {f}
  have le : M.localRing U ≤ localAt A U := hf.localRing_le hU
    (dominates_localAt (hU.integralOver_subset finite)) (le_localAt A U (subset_integralOver rfl))
  -- A component `V` that misses the centre contains `A`. So some `σ V ∈ A` is a unit of `U` and
  -- vanishes along `V`.
  let far := {V | V ∈ M.components ∧ ¬(M.localRing U : Set L) ⊆ V.ring}
  have test (V) (hV : V ∈ far) : ∃ σ ∈ A, U.valuation σ = 1 ∧ σ⁻¹ ∉ V.ring := by
    have integral : (A : Set L) ⊆ V.ring :=
      V.liesOver.integralOver_subset (hf.mem_components_iff.1 hV.1).mem_ring
    by_contra! inv_mem
    exact hV.2 (.trans le (localAt_subset integral inv_mem))
  choose! σ σ_mem unit pole using test
  -- Let `s` consist of `f` and the `1 / σ V`. If `B` contains `f`, it contains the local ring.
  let s := insert f ((σ ·)⁻¹ '' far)
  have inside : s ⊆ U := Set.insert_subset finite <|
    Set.forall_mem_image.2 fun V hV ↦ U.mem_of_valuation_le_one _ (by simp [unit V hV])
  obtain subset | ⟨V, dominates, near : s ⊆ V.ring, g, hg, gauss : V.IsGauss g⟩ :=
    subset_or_exists_isGauss hU (((M.components.finite_toSet.sep _).image _).insert f) inside hB
  · exact .inl (hf.localRing_le hU hB (subset (.inl rfl)))
  -- A Gauss point of a member that contains `s` is a component, since otherwise `A` reduces to
  -- constants.
  have hV : V ∈ M.components := by
    obtain rfl | ⟨V', hV', rfl⟩ := hg
    · exact hf.mem_components_iff.2 gauss
    · have regular : A ≤ M.localRing V.ring :=
        integralOver_le (by simp [hf.mem_localRing (near (.inl rfl))])
      by_contra notMem
      exact not_isGauss_of_mem_localRing notMem (regular (σ_mem V' hV')) (V.isGauss_inv.1 gauss)
  -- It passes through the centre, as no `σ` vanishes along it.
  have notMem : V ∉ far := fun mem ↦ pole V mem (near (.inr ⟨V, mem, rfl⟩))
  exact .inr ⟨V, hV, by_contra (notMem ⟨hV, ·⟩), dominates⟩

end Model

end Curve
