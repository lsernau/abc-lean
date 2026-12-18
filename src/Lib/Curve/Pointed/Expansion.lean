import Lib.Curve.Extension.BaseChange
import Lib.Curve.Weierstrass.Disc
import Definitions.Curve.DiscHeight

/-!
# Pointed curves as rings of Laurent series

This file passes between curves with a rational point and subrings of `F⸨X⸩`, for a field `F` of
characteristic zero. If `j` is a Laurent expansion at a place `x` of a function field over `F`, then
`regularOff j` is the ring of the expansions of the functions regular off `x`.

Let `A` be this ring, and let `χ i : A → Ω` be `n` distinct points in an algebraically closed
field, the *marks*. Extending the constants to `Ω` gives a curve with `n` marked places
(`IsRingOf`). Its *normal form* (`HasNormalForm`) is a system of equations that generalises
`y² = x³ + a x + b`, and the coefficients lie in each field over `F` that contains the values of
the `χ i` (`HasNormalForm.mem_of_forall_mem`). The height bounds in `New.Curves.SharpMordell` are
proved in terms of these coefficients.

Reference: Krichever's dictionary, as in Mumford, 1978, §2; Segal and Wilson, Loop groups and
equations of KdV type, 1985, §6; Polishchuk, Moduli of curves, Gröbner bases, and the Krichever map,
2017, Theorem D.
-/

open DiscHeight Curve Function LaurentSeries Module PointedCurve
open scoped LaurentSeries

noncomputable section

namespace SharpMordell

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra F Ω]
    {A : Subalgebra F F⸨X⸩} {g n : ℕ}

section Zeros

variable {A : Type} [CommRing A] [Algebra F A] {I : Ideal A} {χ : Fin n → A →ₐ[F] E}

/-! ### Full families of zeros -/

/-- The ideal `I` has finite codimension `n`, and the homomorphisms `χ i : A → E` are `n` distinct
zeros of it. We call this a *full family of zeros*; it imitates the list of the roots of a separable
polynomial in a splitting field. -/
@[mk_iff]
structure AreZeros (I : Ideal A) (χ : Fin n → A →ₐ[F] E) : Prop where
  finite : Module.Finite F (A ⧸ I)
  finrank_eq : finrank F (A ⧸ I) = n
  /-- The points are distinct. -/
  injective : Injective χ
  /-- Each point vanishes on the ideal. -/
  vanish (i : Fin n) : ∀ f ∈ I, χ i f = 0

/-- An ideal has at most as many distinct zeros as its codimension, since a finite algebra has at
most as many points as its dimension. -/
theorem le_finrank_of_injective [Module.Finite F (A ⧸ I)] (injective : Injective χ)
    (vanish : ∀ i, ∀ f ∈ I, χ i f = 0) : n ≤ finrank F (A ⧸ I) := by
  have distinct : Injective fun i ↦ Ideal.Quotient.liftₐ I (χ i) (vanish i) :=
    fun i l eq ↦ injective (AlgHom.ext fun a ↦ congr($eq (Ideal.Quotient.mk I a)))
  simpa using (Nat.card_le_card_of_injective _ distinct).trans (card_algHom_le_finrank ..)

/-- Being a full family of zeros does not depend on the field in which the values are taken. -/
theorem areZeros_comp_iff {L : Type} [Field L] [Algebra F L] (ρ : E →ₐ[F] L) :
    AreZeros I (fun i ↦ ρ.comp (χ i)) ↔ AreZeros I χ := by
  have cancel : Injective (ρ.comp : (A →ₐ[F] E) → _) := fun _ _ ↦ (AlgHom.cancel_left ρ.injective).1
  simp [areZeros_iff, ← cancel.of_comp_iff χ, comp_def]

namespace AreZeros

variable (zeros : AreZeros I χ)
include zeros

/-- A full family of zeros of `I` contains every `E`-point of `A` that vanishes on `I`: otherwise
there would be `n + 1` zeros. -/
theorem mem_range_of_forall_eq_zero {ψ : A →ₐ[F] E} (vanish : ∀ f ∈ I, ψ f = 0) :
    ψ ∈ Set.range χ := by
  by_contra new
  have := zeros.finite
  have more : n + 1 ≤ finrank F (A ⧸ I) := le_finrank_of_injective (χ := Fin.cons ψ χ)
    (Fin.cons_injective_iff.2 ⟨new, zeros.injective⟩) (Fin.cons vanish zeros.vanish)
  simp [zeros.finrank_eq] at more

/-- Let the `χ i` be the `n` distinct zeros of an ideal of codimension `n`. All their values lie in
one finite extension `M` of `F` of degree at most `n ^ n`. -/
theorem exists_finrank_le_pow : ∃ M : IntermediateField F E,
    FiniteDimensional F M ∧ finrank F M ≤ n ^ n ∧ ∀ i a, χ i a ∈ M := by
  -- The values at one zero form a field `V i`, the image of `A ⧸ I`. Take the compositum.
  have := zeros.finite
  let ψ (i) := Ideal.Quotient.liftₐ I (χ i) (zeros.vanish i)
  have finite (i) : Module.Finite F (ψ i).range :=
    inferInstanceAs (Module.Finite F (ψ i).toLinearMap.range)
  let V (i) := Algebra.IsAlgebraic.toIntermediateField (ψ i).range
  have : ∀ i, FiniteDimensional F (V i) := finite
  have degree (i) : finrank F (V i) ≤ n :=
    (ψ i).toLinearMap.finrank_range_le.trans zeros.finrank_eq.le
  exact ⟨⨆ i, V i, inferInstance, by simpa using IntermediateField.finrank_iSup_le_pow degree,
    fun i a ↦ le_iSup V i ⟨Ideal.Quotient.mk I a, rfl⟩⟩

end AreZeros

end Zeros

/-! ### The ring -/

section Ring

variable {K : Type} [Field K] [Algebra F K] [IsFunctionField F K] {x : Place F K} {t : K}
  {j : K →ₐ[F] F⸨X⸩}

/-- Let `j` send each function to its Laurent series at the place `x` in the parameter `t`. The ring
`regularOff j` consists of the series of the functions that are regular at all places other than
`x`. -/
theorem regularOff_eq_map (hj : x.IsExpansionAlong t j) :
    regularOff j = x.affineRing.map j := by
  -- The valuation rings that contain a function with a pole at `x` are `K` and the rings of the
  -- other places.
  have regular_iff (f : K) : (∀ V : ValuationSubring K, V.IsOver F →
      (∃ y ∈ V, (j y).order < 0) → f ∈ V) ↔ f ∈ x.affineRing := by
    simp only [hj.order_map, ← x.one_lt_valuation_iff]
    constructor
    · intro hf P hPx
      obtain ⟨y, regular, pole⟩ :=
        IsConcreteLE.not_le_iff_exists.1 (mt Place.eq_of_ring_le hPx)
      exact hf P.ring P.algebraMap_mem_ring ⟨y, regular, not_le.1 pole⟩
    · rintro hf V constants ⟨y, hyV, pole⟩
      obtain rfl | ⟨P, rfl⟩ := eq_top_or_exists_ring_eq V constants
      · trivial
      · exact hf P fun eq ↦ pole.not_ge (eq ▸ hyV)
  simp only [regularOff, regular_iff, SetLike.setOfPred_mem_eq]
  rw [← AlgHom.map_adjoin, Algebra.adjoin_eq]

/-- An expansion `j` at `x` as an isomorphism from the ring of the functions regular off `x` onto
the ring `regularOff j` of their Laurent series. -/
def regularOffEquiv (hj : x.IsExpansionAlong t j) : x.affineRing ≃ₐ[F] regularOff j :=
  (x.affineRing.equivMapOfInjective j j.injective).trans
    (Subalgebra.equivOfEq _ _ (regularOff_eq_map hj).symm)

@[simp]
theorem coe_regularOffEquiv (hj : x.IsExpansionAlong t j) (a : x.affineRing) :
    (regularOffEquiv hj a : F⸨X⸩) = j a := rfl

@[simp]
theorem apply_regularOffEquiv_symm (hj : x.IsExpansionAlong t j) (a : regularOff j) :
    j ((regularOffEquiv hj).symm a) = a :=
  congr($((regularOffEquiv hj).apply_symm_apply a).1)

end Ring

/-! ### The curve over an algebraically closed field -/

variable {L : Type} [Field L] [Algebra Ω L] {χ : Fin n → A →ₐ[F] Ω} {D : Pointed Ω L n} {t : L}
  {ι : L →ₐ[Ω] Ω⸨X⸩} {e : A →+* L}

/-- The map `κ` behaves like a substitution `X ↦ μ X + ⋯` in the series of `A`: it preserves orders
and multiplies the leading coefficient of a series of order `m` by `μ ^ m`. This is how
discs (`IsDivisorDisc`) describe a change of the parameter. -/
def IsSubstitution (κ : A →ₐ[F] E⸨X⸩) (μ : E) : Prop := ∀ a : A,
  (κ a).order = a.1.order ∧ (κ a).leadingCoeff = μ ^ a.1.order * algebraMap F E a.1.leadingCoeff

/-- **A substitution extends to an expansion.** Let `j` send the functions of `K / F` to their
Laurent series at the place `x`, with `j s = X + ⋯`, and let the rational place `x'` of `L / Ω`
arise from `x` by an extension `φ` of the constants. Let `κ` act like `X ↦ μ X + ⋯`, with `μ ≠ 0`,
on the ring `regularOff j` of the series of the functions regular off `x`, and let `ε : E → Ω` be an
embedding. Then there is an expansion `ι` at `x'` with `ι (φ s / ε μ) = X + ⋯` that sends `φ a` to
the series `κ (j a)` with its coefficients moved by `ε`. -/
theorem IsSubstitution.exists_isExpansionAlong [CharZero F] [IsFunctionField Ω L] {K : Type}
    [Field K] [Algebra F K] [IsFunctionField F K] {x : Place F K} {x' : Place Ω L}
    {φ s j} (pullback : x.IsExtension x' (algebraMap F Ω) φ) (hx' : x'.deg = 1)
    (hj : x.IsExpansionAlong s j) {κ : regularOff j →ₐ[F] E⸨X⸩} {μ : E} (hμ : μ ≠ 0)
    (subst : IsSubstitution κ μ) (ε : E →ₐ[F] Ω) :
    ∃ ι, x'.IsExpansionAlong ((ε μ)⁻¹ • φ s) ι ∧
      ∀ a, ι (φ ((regularOffEquiv hj).symm a)) = mapRingHom ε (κ a) := by
  -- The leading terms show that `κ` is injective. So `κ`, with the coefficients moved to `Ω`,
  -- extends to an embedding `σ` of `K`.
  let π := regularOffEquiv hj
  let ρ := (mapRingHom (ε : E →+* Ω)).comp (κ.comp π.toAlgHom).toRingHom
  have injective : Injective κ := (injective_iff_map_eq_zero κ).2 fun a zero ↦ by
    have leading : 0 = μ ^ a.1.order * algebraMap F E a.1.leadingCoeff := by
      simpa only [zero, HahnSeries.leadingCoeff_zero] using (subst a).2
    simpa [zpow_ne_zero, hμ] using leading
  obtain ⟨σ, σ_eq⟩ : ∃ σ : K →+* Ω⸨X⸩, ∀ a : x.affineRing, σ a = mapRingHom ε (κ (π a)) :=
    ⟨_, IsFractionRing.lift_algebraMap (g := ρ)
      ((mapRingHom_injective ε.injective).comp (injective.comp π.injective))⟩
  have constants (c : F) : σ (algebraMap F K c) = algebraMap Ω _ (algebraMap F Ω c) := by
    simpa [IsScalarTower.algebraMap_apply F E E⸨X⸩, mapRingHom_algebraMap]
      using σ_eq (algebraMap F _ c)
  -- A function `s ^ (-k) + ⋯` goes to `(μ X) ^ (-k) + ⋯`.
  have series {k a} (ha : x.IsMonic s k a) : (σ a).StartsWith (-k) ((ε μ)⁻¹ ^ k) := by
    have pole : (j a).order = -k ∧ (j a).leadingCoeff = 1 :=
      (startsWith_iff_order_eq one_ne_zero).1 (hj.isMonic_iff.1 ha).2
    have start : (κ (π ⟨a, ha.regular⟩)).StartsWith (-k) (μ⁻¹ ^ k) :=
      (startsWith_iff_order_eq (by simp [hμ])).2 (by simpa [π, pole] using subst (π ⟨a, _⟩))
    simpa [← σ_eq] using start.map (ε : E →+* Ω)
  -- The series of two monic functions `y`, `f` solve their equation, so they are expansions on `L`.
  obtain ⟨q, k, y, f, c, pair⟩ := Place.exists_isWeierstrassPair hj.deg_eq_one hj.ord_eq
  have pair' : x'.IsWeierstrassPair (φ s) (φ y) (φ f) (algebraMap F Ω ∘ c) :=
    ⟨hx', pair.pos_fst, pair.pos_snd, pair.coprime, pullback.isMonic pair.isMonic_fst,
      pullback.isMonic pair.isMonic_snd, pair.isRoot.map pullback.commutes⟩
  obtain ⟨ι, along, generators : ι (φ y) = σ y ∧ ι (φ f) = σ f⟩ :=
    pair'.exists_isExpansionAlong_smul (by simp [hμ]) (series pair.isMonic_fst)
      (series pair.isMonic_snd) (pair.isRoot.map constants)
  -- The subfield where `ι ∘ φ` and `σ` agree holds the constants and `y`, `f`, which generate `K`.
  have on_constants (c : F) : ι (φ (algebraMap F K c)) = σ (algebraMap F K c) := by
    simp [pullback.commutes, constants]
  have agree (a : K) : ι (φ a) = σ a :=
    IntermediateField.map_mem_of_adjoin_eq_top pair.isMonicPlaneModel.adjoin_eq_top (.id K)
      (S := (ι.toRingHom.comp φ).eqLocusField σ) on_constants (by simpa using generators) a
  exact ⟨ι, along, fun a ↦ by simp [agree, σ_eq, π]⟩

variable (χ D t ι e) in
/-- The ring `A ⊆ F⸨X⸩` is an `F`-form of the affine ring of the pointed curve `D` over `Ω`, the
ring of the functions regular off the centre (the distinguished place) of `D`. Here `ι` is an
expansion at the centre with `ι t = X + ⋯`, the map `e` sends a series of `A` to the function with
this expansion, and the `χ i` are the evaluations at the marked places. The `e a` span the affine
ring over `Ω` (`IsRingOf.span_range_eq`). -/
structure IsRingOf : Prop extends D.centre.IsExpansionAlong t ι where
  /-- The functions have poles only at the centre. -/
  regular (a : A) : e a ∈ D.centre.affineRing
  /-- The expansion of `e a` is the series `a`. -/
  series (a : A) : ι (e a) = mapRingHom (algebraMap F Ω) a
  /-- The point `χ i` is the evaluation at the `i`-th mark. -/
  value (i : Fin n) (a : A) : (D.marked i).value (e a) = χ i a
  /-- For each pole order `k` at the centre, some function `e a` is `t ^ (-k) + ⋯` there. -/
  exists_isMonic : ∀ k ∈ D.centre.poleOrders, ∃ a, D.centre.IsMonic t k (e a)
  /-- A substitution `X ↦ μ X + ⋯`, read in `Ω` through an embedding `ε`, is the expansion in some
  parameter `t / μ + ⋯`. This holds as `D` arises from the fraction field of `A` by extension of the
  constants. -/
  exists_isExpansionAlong {E : Type} [Field E] [Algebra F E] {κ : A →ₐ[F] E⸨X⸩} {μ : E} (hμ : μ ≠ 0)
    (subst : IsSubstitution κ μ) (ε : E →ₐ[F] Ω) :
    ∃ ι', D.centre.IsExpansionAlong ((ε μ)⁻¹ • t) ι' ∧ ∀ a, ι' (e a) = mapRingHom ε (κ a)

variable (χ) in
/-- The vector `x` consists of the coordinates of a normal Weierstrass form of the curve with the
affine ring `A`, the tangent vector `d / dX` at infinity and the marked points `χ i`. A Weierstrass
form is a choice of functions `X ^ (-k) + ⋯` for the pole orders `0 < k ≤ baseOrder g` at infinity;
its coordinates are the coefficients of the equations between these functions and their values at
the marked points.
The normal form (`IsNormalForm`) plays the part of the short equation `y² = x³ + a x + b`. The
witness `C` is a pointed curve over `Ω` with the coordinates `x`, of whose affine ring `A` is an
`F`-form. -/
def HasNormalForm (x : WeierstrassCoord g n → Ω) : Prop :=
  ∃ (C : CurveOf x) (ι : _) (e : _), IsRingOf χ C.D C.t ι e

/-- Let `D` be a curve over `Ω` with a centre and `n` marked places. Let its function field arise
from `K / F` by an extension `φ` of the constants, with the centre above the place `x`. Let `j` be a
Laurent expansion at `x` with `j s = X + ⋯`. Let `χ i` send the series `j a` to the value of `φ a`
at the `i`-th marked place. Then some expansion `ι` at the centre along `φ s` and some map `e` make
`regularOff j` an `F`-form of the ring of the functions regular off the centre (`IsRingOf`). In the
proof `ι` extends `j`, and `e (j a) = φ a`. -/
theorem exists_isRingOf [CharZero F] [IsFunctionField Ω L] {K : Type} [Field K] [Algebra F K]
    [IsFunctionField F K] {x : Place F K} {φ s j}
    (pullback : x.IsExtension D.centre (algebraMap F Ω) φ) (hj : x.IsExpansionAlong s j)
    {χ : Fin n → regularOff j →ₐ[F] Ω}
    (value : ∀ i a, (D.marked i).value (φ ((regularOffEquiv hj).symm a)) = χ i a) :
    ∃ ι e, IsRingOf χ D (φ s) ι e := by
  -- A member of the ring is the series `π a` of a function `a` on `K`. Let `e` send it to `φ a`.
  have := Algebra.charZero_of_charZero F Ω
  let π := regularOffEquiv hj
  let e : regularOff j →+* L := φ.comp ((Subalgebra.val _).comp π.symm.toAlgHom).toRingHom
  -- The inclusion of the ring is a substitution with `μ = 1`. It gives `ι`.
  obtain ⟨ι, along, series : ∀ a, ι (e a) = mapRingHom (algebraMap F Ω) a⟩ :=
    IsSubstitution.exists_isExpansionAlong pullback D.deg_centre hj (κ := Subalgebra.val _)
      one_ne_zero (by simp [IsSubstitution]) (Algebra.ofId F Ω)
  have hι : D.centre.IsExpansionAlong (φ s) ι := by simpa using along
  have regular (a) : e a ∈ D.centre.affineRing := pullback.regular _ (π.symm a).2
  have exists_isMonic (k) (hk : k ∈ D.centre.poleOrders) : ∃ a, D.centre.IsMonic (φ s) k (e a) := by
    obtain ⟨a, monic⟩ : ∃ a : x.affineRing, D.centre.IsMonic (φ s) k (φ a) :=
      pullback.exists_isMonic hj.deg_eq_one D.deg_centre hj.ord_eq hk
    exact ⟨π a, by simpa [e]⟩
  exact ⟨ι, e,
    { hι with
      regular, series, value, exists_isMonic
      exists_isExpansionAlong := IsSubstitution.exists_isExpansionAlong pullback D.deg_centre hj }⟩

namespace IsRingOf

variable (ring : IsRingOf χ D t ι e)
include ring

theorem algebraMap_eq (c : F) : e (algebraMap F A c) = algebraMap Ω L (algebraMap F Ω c) :=
  ι.injective (by simp [ring.series, mapRingHom_algebraMap])

/-- A set that contains all `e a` contains a function `t ^ (-k) + ⋯` without other poles for each
pole order `k`. -/
theorem exists_isMonic_mem {S : Set L} (mem : ∀ a, e a ∈ S) :
    ∀ k ∈ D.centre.poleOrders, ∃ a ∈ S, D.centre.IsMonic t k a :=
  fun k hk ↦ (ring.exists_isMonic k hk).elim fun a monic ↦ ⟨_, mem a, monic⟩

section Over

variable {M : IntermediateField F Ω} (values : ∀ i a, χ i a ∈ M)
include values

/-- If the values of the `χ i` lie in `M`, then each function `e a` has its Laurent coefficients and
its values at the marks in `M`. -/
theorem mem_functionsOver (a : A) : e a ∈ D.functionsOver M ι :=
  ⟨ring.regular a, fun _ ↦ ring.series a ▸ M.algebraMap_mem _,
    fun i ↦ ring.value i a ▸ values i a⟩

variable [IsFunctionField Ω L]

/-- Let `M` be a field between `F` and `Ω` that contains the values of the `χ i`. The `e a` span
over `M` the ring of the functions regular off the centre whose Laurent coefficients and values at
the marks lie in `M`, since they include monic functions of all pole orders. -/
theorem span_range_eq : Submodule.span M (Set.range e) = (D.functionsOver M ι).toSubmodule :=
  ring.eq_of_isMonic (Submodule.span_le.2 (Set.range_subset_iff.2 (ring.mem_functionsOver values)))
    (fun _ ha ↦ ha.1) (fun _ ha m ↦ ⟨⟨_, ha.2.1 m⟩, rfl⟩)
    (ring.exists_isMonic_mem fun a ↦ Submodule.subset_span ⟨a, rfl⟩)

end Over

end IsRingOf

/-- The coordinates of a normal Weierstrass form lie in each field `M` over `F` that contains the
values of the marked points `χ i`. -/
theorem HasNormalForm.mem_of_forall_mem [CharZero F]
    {x : WeierstrassCoord g n → Ω} (point : HasNormalForm χ x) {M : IntermediateField F Ω}
    (values : ∀ i a, χ i a ∈ M) (p : WeierstrassCoord g n) : x p ∈ M := by
  obtain ⟨C, ι, e, ring⟩ := point
  -- Monic functions of all pole orders are defined over `M`, and so then is the normal form.
  have := Algebra.charZero_of_charZero F Ω
  exact C.isNormalForm.coord_mem ring.toIsExpansionAlong
    (ring.exists_isMonic_mem (ring.mem_functionsOver values)) (SubfieldClass.ratCast_mem M) p

end SharpMordell
