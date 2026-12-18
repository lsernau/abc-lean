import Lib.Curve.Weierstrass.Normal
import Lib.StableReduction.Stability.LogCanonical

/-!
# Integral Weierstrass equations and residue discs

This file shows that a pointed curve has integral Weierstrass equations if and only if its base
point reduces to a smooth point of a model, apart from the marked points and with a given tangent.

Let `L / K` be a function field of genus `g`, with `K` algebraically closed and `W` a valuation ring
of `K`. Fix a place (the centre), a uniformiser `t` there and `n` other places (the marks). A
Weierstrass form is a list of functions `f k = t ^ (-k) + ⋯` with no other pole (monic functions),
with equations `(f k) ^ q + ⋯ = (f q) ^ k` for one fixed `q`. The places that reduce to one smooth
point of a model over `W` form a residue disc, like `|t| < 1` on the line. It is a tangent disc
(`IsTangentDisc`) if it contains the centre but no mark and has a coordinate `t + ⋯`.

Let `2 g + n ≥ 2`, and let the characteristic be zero or exceed `q ^ 2` (`IsOfGenus`).
A tangent disc exists if and only if, in some form, the equations of the `f k` with `k ≥ 2 g` and
their values at the marks are integral (`IsWeierstrassForm.exists_isTangentDisc`,
`IsTangentDisc.exists_isWeierstrassForm`). In the proof the model is the normalisation of the
`f q`-line, and the coordinate is a quotient of powers of two `f k`. The valuation of the component
that carries the disc is its Gauss point, and the disc depends on no other component.
`Lib.Curve.Weierstrass.Good` derives a criterion for good reduction from this.
-/

open IsLocalRing LaurentSeries PointedCurve Weierstrass WithZero
open scoped LaurentSeries

noncomputable section

namespace Curve

variable {K L : Type*} [Field K] [IsAlgClosed K] {W : ValuationSubring K} [Field L] [Algebra K L]
    [IsFunctionField K L]
  {g k n q : ℕ} {D : Pointed K L n} {x : Place K L} {a t u y : L} {M : Model W L}
  {c : Branch W L}
  {ι : L →ₐ[K] K⸨X⸩}

/-- Let `t` and `u` be uniformisers at `x`. Then `u = μ t + ⋯` if and only if `du / dt` has the
value `μ` at `x`. -/
theorem Place.isTangent_smul_iff {μ : K} (ht : x.ord t = 1) (hu : x.ord u = 1) :
    x.IsTangent (μ • t) u ↔ x ∈ fibre K (derivation K t u) μ := by
  -- The function `t (du / dt) / u` has the value `ord u = 1`. Multiply it by `u / t`.
  have log : x ∈ fibre K (t * derivation K t u / u) 1 := by
    simpa [hu] using x.mul_derivation_div_mem_fibre ht u
  have slope {a : K} (h : x.IsTangent (a • t) u) : x ∈ fibre K (derivation K t u) a := by
    have eq : a • (t * derivation K t u / u * (u / a • t)) = derivation K t u := by
      simp only [← smul_mul_assoc, ← smul_div_assoc]
      field [h.ne_zero, h.symm.ne_zero]
    simpa [eq] using smul_mem_fibre (mul_mem_fibre log h) a
  -- Conversely `u = a t + ⋯` for some `a`, which is then the value.
  obtain ⟨a, -, tangent⟩ := exists_isTangent_smul x.deg_eq_one ht hu
  exact ⟨slope, fun h ↦ by rwa [fibre.unique h (slope tangent)]⟩

omit [IsAlgClosed K] [IsFunctionField K L] in
/-- Let `y` and `a` solve a Weierstrass equation with coefficients in `W`. If `y` is integral at a
Gauss point, so is `a`. -/
theorem Place.IsWeierstrassPair.mem_ring {e : Term q k → K} (pair : x.IsWeierstrassPair t y a e)
    {V : ConstantReduction W L} (integral : ∀ p, e p ∈ W) (hy : y ∈ V.ring) : a ∈ V.ring :=
  pair.isRoot.mem_valuationSubring pair.pos_fst (V.liesOver.algebraMap_mem ⟨_, integral ·⟩) hy

namespace Model.IsResidueDisc

variable (h : c.1.model.IsResidueDisc c u x)
include h

/-- Let the `m`-fold differential `φ (dy) ^ m` have no pole on a residue disc, and norm at most one
at its Gauss point. Then it is a regular multiple of `(du) ^ m`, where `u` is the coordinate. -/
theorem mul_derivation_pow_mem {m : ℕ} {φ : L}
    (regular : ∀ P, c.1.model.sp P = c.1.model.point c → P.1 φ ≤ .exp (m * P.ordForm (diff K y)))
    (integral : c.1.norm φ * c.1.formNorm (diff K y) ^ m ≤ 1) :
    φ * derivation K u y ^ m ∈ c.1.model.point c :=
  -- The form `du` generates the dualising sheaf.
  (h.isDualisingGeneratorAt (T := ∅) (by simp)).mul_formRatio_pow_mem c.liesOver
    (by simp [integral]) (by simpa [sp_eq_point_iff] using! regular)

/-- Let the Gauss point `V` lie inside a residue disc: it contains the local ring of its point, and
is not the Gauss point of the disc. Then a non-zero differential without poles on the disc has a
smaller norm at `V` than at the Gauss point of the disc. -/
theorem formNorm_lt {V : ConstantReduction W L}
    (inside : (c.1.model.point c : Set L) ⊆ V.ring) (ne : V ≠ c.1) {η : Ω[L⁄K]} (hη : η ≠ 0)
    (regular : ∀ P, c.1.model.sp P = c.1.model.point c → 0 ≤ P.ordForm η) :
    V.formNorm η < c.1.formNorm η := by
  -- Write `η = w r du` with a constant `w` and a function `r` of norm one. On the disc `du` has no
  -- zero and `η` no pole, so `r` is regular.
  obtain ⟨φ, rfl⟩ := exists_smul_eq_of_ne_zero h.diff_ne_zero η
  obtain ⟨w, r, unit, rfl⟩ := c.1.exists_eq_smul φ
  have w_ne : w ≠ 0 := fun zero ↦ by simp [zero] at hη
  have mem : r ∈ c.1.model.point c := h.mem_point unit.mem fun P hP ↦ by
    simpa [P.ordForm_smul_nonneg_iff h.diff_ne_zero, h.ordForm_diff hP,
      P.ordForm_const_smul, w_ne] using! regular P hP
  -- The centre of `V` is a closed point at which `u` is regular. So `u` reduces to a constant, and
  -- `du` is small.
  have small : V.formNorm (diff K u) < 1 := V.formNorm_diff_lt_one (inside h.mem)
    (not_isGauss_of_mem_localRing (by simpa) (localRing_le_of_subset inside h.mem))
  calc V.formNorm ((w • r) • diff K u)
      ≤ W.valuation w * V.formNorm (diff K u) := by
        grw [V.formNorm_smul, V.norm_smul, V.norm_le_one_iff.2 (inside mem), mul_one]
    _ < W.valuation w := mul_lt_of_lt_one_right (by simpa [zero_lt_iff]) small
    _ = c.1.formNorm ((w • r) • diff K u) := by
        -- At the Gauss point of the disc both `r` and `du` have norm one.
        simp [c.1.formNorm_smul, c.1.norm_smul, -smul_assoc, c.1.norm_eq_one_iff.2 unit,
          (c.isSeparating_red h.simple).formNorm_diff]

end Model.IsResidueDisc

namespace Pointed

variable {f : ℕ → L} {z : WeierstrassCoord g n → K}

variable (D t u c) in
/-- A tangent disc of `t` at the branch `c`, a Gauss point with a place of its residue field: on the
model of this Gauss point the places that specialise to `c` form a residue disc around the centre of
`D`, with a coordinate `u = t + ⋯` and without marks. The values of `u` fill the maximal ideal of
`W`, so the disc has radius one as measured by `t`. On the projective line with the coordinate `t`
the example is `|t| < 1`, if it contains no mark. -/
structure IsTangentDisc : Prop extends c.1.model.IsResidueDisc c u D.centre where
  /-- The coordinate is `u = t + ⋯` at the centre. -/
  isTangent : D.centre.IsTangent t u
  /-- No mark lies in the disc. -/
  sp_ne (i : Fin n) : c.1.model.sp (D.marked i) ≠ c.1.model.point c

/-- On any model a residue disc around the centre, with a coordinate `t + ⋯` and without marks, is a
tangent disc. -/
theorem _root_.Curve.Model.IsResidueDisc.isTangentDisc (h : M.IsResidueDisc c u D.centre)
    (tangent : D.centre.IsTangent t u) (off : ∀ i, M.sp (D.marked i) ≠ M.point c) :
    D.IsTangentDisc t u c :=
  ⟨h.model, tangent, fun i ↦ mt h.sp_model_iff.1 (off i)⟩

/-- For a unit `μ` of `W`, a tangent disc of `t` with the coordinate `u` is a tangent disc of `μ t`
with the coordinate `μ u`. -/
theorem IsTangentDisc.smul (h : D.IsTangentDisc t u c) {μ : K} (unit : W.valuation μ = 1) :
    D.IsTangentDisc (μ • t) (μ • u) c :=
  have ne := W.ne_zero_of_valuation_eq_one unit
  -- Neither the norm nor the orders change.
  have disc : c.1.model.IsResidueDisc c (μ • u) D.centre :=
    { h with
      isUnitIn_of_mem := by
        simpa [h.branchesAt_eq, ← c.1.norm_eq_one_iff, c.1.norm_smul, unit] using h.isUnitIn
      divAt_eq := by
        simpa [Model.divAt, Finsupp.ext_iff, Finsupp.filter_apply, Place.ord_smul _ ne]
          using h.divAt_eq }
  ⟨disc, h.isTangent.smul ne, h.sp_ne⟩

open Model in
/-- **Discs from equations.** Let `y = t ^ (-q) + ⋯` and `a = t ^ (-k) + ⋯` have no pole off the
base point (the centre) of a pointed curve, with `q`, `k` coprime and positive. Let the coefficients
`e` of their Weierstrass equation and the values of `y` at the other given points (the marks) lie in
the valuation ring `W`. Then the centre lies in a residue disc over `W` that contains no mark and
has a coordinate `u = t + ⋯` (`IsTangentDisc`), and `y` is integral at the Gauss point of this
disc. -/
theorem exists_isTangentDisc {e : Term q k → K} (pair : D.centre.IsWeierstrassPair t y a e)
    (integral : ∀ p, e p ∈ W) (value_mem : ∀ l, (D.marked l).value y ∈ W) :
    ∃ (c : Branch W L) (u : _), D.IsTangentDisc t u c ∧ y ∈ c.1.ring := by
  -- Some quotient `u = a ^ i / y ^ j` is tangent to `t`.
  have ⟨_, hq, hk, coprime, hy, ha, root⟩ := pair
  obtain ⟨i, j, bezout⟩ := coprime.exists_mul_eq_mul_add_one hq hk
  let u := a ^ i / y ^ j
  have tangent : D.centre.IsTangent t u := pair.isTangent_div bezout
  -- Let the centre specialise to the point of the branch `b`. As `y` has a pole at the centre, it
  -- lies in no valuation ring `U` that is centred at this point.
  obtain ⟨M, hM⟩ := exists_model_isNormalizationAlong W (hy.transcendental hq)
  obtain ⟨b, hb, point_eq⟩ := M.exists_point_eq_sp D.centre
  have notMem {U} (centre : M.localRing U = M.point b) : y ∉ U := fun mem ↦
    (hy.one_lt_valuation hq).not_ge
      (sp_eq_point_iff.1 point_eq.symm (centre.le (hM.mem_localRing mem)))
  -- So the leading terms cancel there. Both facts pass along the monotone map of value groups to a
  -- larger ring `T`. If `T` contains `y`, then `y` is a unit of it, and so are `a` and `u`.
  have unit {U T : ValuationSubring L} (hU : U.LiesOver W) (centre : M.localRing U = M.point b)
      (le : U ≤ T) (mem : y ∈ T) : IsUnitIn T u := by
    have pole : 1 < U.valuation y := not_le.1 (mt (U.valuation_le_one_iff y).1 (notMem centre))
    have cancel : U.valuation a ^ q = U.valuation y ^ k := root.valuation_pow_eq
      (fun p ↦ U.valuation_le_one ⟨_, hU.algebraMap_mem ⟨_, integral p⟩⟩) pole
    have y_unit : T.valuation y = 1 := (T.valuation_le_one ⟨y, mem⟩).antisymm
      (by simpa using U.monotone_mapOfLE T le pole.le)
    have a_unit : T.valuation a = 1 := by
      simpa [y_unit, hq.ne'] using congr(U.mapOfLE T le $cancel)
    simp [← T.valuation_eq_one_iff_isUnitIn, u, a_unit, y_unit]
  -- This applies to the components through the point, and to the places above it but the centre.
  have gauss {V} (hV : V ∈ M.components) : V.IsGauss y := hM.mem_components_iff.1 hV
  have vertical (c) (hc : c ∈ M.branchesAt (M.point b)) : IsUnitIn c.1.ring u :=
    unit c.liesOver hc.2 c.ring_le_component_ring (gauss hc.1).mem_ring
  have horizontal : M.divAt (M.point b) u = .single D.centre 1 := Finsupp.ext fun P ↦ by
    obtain rfl | ne := eq_or_ne P D.centre
    · simp [divAt_apply point_eq.symm, tangent.ord_eq, pair.ord_eq]
    simpa [divAt, Finsupp.filter_apply, ne] using! fun hP ↦ P.ord_eq_zero_of_isUnitIn
      (unit P.liesOver_compositeRing hP P.compositeRing_le (hy.regular P ne))
  have disc : M.IsResidueDisc b u D.centre := ⟨hb, vertical, horizontal⟩
  -- At the marks `y` has values in `W`, so they lie outside the disc.
  have sp_ne (l) (same : M.sp (D.marked l) = M.point b) : False :=
    notMem same ((D.marked l).mem_compositeRing_iff.2 ⟨hy.regular _ (D.marked_ne l), value_mem l⟩)
  exact ⟨b, u, disc.isTangentDisc tangent sp_ne, (gauss hb).mem_ring⟩

/-- Let a Weierstrass form have all coordinates of the `f k` with `k ≥ 2 g` in `W`. Then there is a
tangent disc, at whose Gauss point the base function `f (baseOrder g)` is integral. -/
theorem IsWeierstrassForm.exists_isTangentDisc (h : D.IsWeierstrassForm t f z)
    (integral : ∀ p : High g n, z p ∈ W) :
    ∃ (c : Branch W L) (u : _), D.IsTangentDisc t u c ∧ f (baseOrder g) ∈ c.1.ring :=
  Pointed.exists_isTangentDisc (h.pair 0) (integral <| spaceCoeff 0 ·)
    fun i ↦ (h.value_eq_spaceValue 0 i).substr (integral _)

namespace IsTangentDisc

variable (h : D.IsTangentDisc t u c)
include h

/-- In the expansion on a tangent disc of `t`, the uniformiser `t` is `X + ⋯`. -/
theorem isExpansionAlong : D.centre.IsExpansionAlong t h.expansion :=
  (Place.isExpansionAlong_expansion ..).of_isTangent h.isTangent.symm

/-- A function that has no pole off the centre and is integral at the Gauss point of a tangent disc
is regular at the point to which a mark specialises, as this point lies outside the disc. -/
theorem mem_sp_marked (regular : a ∈ D.centre.affineRing) (integral : a ∈ c.1.ring) (i) :
    a ∈ c.1.model.sp (D.marked i) := by
  obtain ⟨P, eq⟩ := c.1.exists_sp_eq (D.marked i)
  exact eq.ge (h.mem_point_of_ne regular integral fun same ↦ h.sp_ne i (by rw [eq, same]))

/-- Such a function has its Laurent coefficients in the coordinate `u` and its values at the marks
in `W`. -/
theorem mem_functionsOver (regular : a ∈ D.centre.affineRing) (integral : a ∈ c.1.ring) :
    a ∈ D.functionsOver W h.expansion :=
  ⟨regular, h.coeff_expansion_mem (fun P ne _ ↦ regular P ne) integral,
    fun i ↦ Model.value_mem_of_mem_sp (h.mem_sp_marked regular integral i)⟩

/-- Let the base function of a Weierstrass form and the member `f k` be integral at the Gauss point
of a tangent disc. Then the coordinates that belong to `f k` lie in `W`. -/
theorem coord_mem (form : D.IsWeierstrassForm t f z) (base : f (baseOrder g) ∈ c.1.ring)
    (p : WeierstrassCoord g n) (mem : f p.poleOrder ∈ c.1.ring) : z p ∈ W :=
  form.coord_mem h.isExpansionAlong (h.mem_functionsOver form.monic_base.regular base) p
    fun pole ↦ h.mem_functionsOver (form.monic _ p.poleOrder_mem pole).regular mem

/-- Each `k ≥ 2 g` is the order of a monic function that is integral at the Gauss point of a given
tangent disc. -/
theorem exists_isMonic (hk : 2 * genus K L ≤ k) : ∃ a ∈ c.1.ring, D.centre.IsMonic t k a :=
  have ⟨a, integral, monic⟩ := h.toIsResidueDisc.exists_isMonic hk
  ⟨a, integral, monic.of_isTangent h.isTangent.symm⟩

/-- **Equations from discs.** Let `2 g + n ≥ 2`, and let the characteristic be zero or exceed
`baseOrder g ^ 2` (`IsOfGenus`). If there is a tangent disc, then in some Weierstrass form each
function `f k` with `k ≥ 2 g` has its values at the marks, and the coefficients of its equation over
the base function `f (baseOrder g)`, in `W`. -/
theorem exists_isWeierstrassForm (curve : D.IsOfGenus g) :
    ∃ (f : _) (z : WeierstrassCoord g n → K), D.IsWeierstrassForm t f z ∧
      ∀ p : High g n, z p ∈ W := by
  -- For each `k ≥ 2 g` take a monic function `a k` of order `k`, integral at the Gauss point.
  choose! a integral monic using fun k (hk : 2 * g ≤ k) ↦ h.exists_isMonic (curve.genus_eq ▸ hk)
  -- Some form `f` has these functions as members.
  obtain ⟨f, z, form, same : ∀ k, D.centre.IsMonic t k (a k) → f k = a k⟩ :=
    curve.exists_isWeierstrassForm h.isExpansionAlong.ord_eq a
  have mem {k} (hk : 2 * g ≤ k) : f k ∈ c.1.ring := by
    rw [same k (monic k hk)]
    exact integral k hk
  have base : f (baseOrder g) ∈ c.1.ring := mem (by grind [lt_baseOrder g])
  exact ⟨f, z, form, fun p ↦ h.coord_mem form base p (mem p.2)⟩

omit h in
/-- **The maximum principle for differentials.** Over the valuation ring `W` let the base
point `D.centre` lie in a residue disc with the coordinate `u = μ t + ⋯` that contains none of the
places `D.marked i`. Let the `m`-fold differential `φ (dt) ^ m` have no pole off these places, and
norm at most one at the Gauss point of the disc. Then the value of `φ` at the base point is `μ ^ m`
times a member of `W`. -/
theorem exists_value_eq_pow_mul {μ : K} (h : D.IsTangentDisc (μ • t) u c) {m : ℕ} {φ : L}
    (regular : ∀ Q ∉ Set.range D.marked, Q.1 φ ≤ .exp (m * Q.ordForm (diff K t)))
    (integral : c.1.norm φ * c.1.formNorm (diff K t) ^ m ≤ 1) :
    ∃ w ∈ W, D.centre.value φ = μ ^ m * w := by
  -- The coefficient `r` of `(du) ^ m` is regular on the model, so its value at the centre lies in
  -- `W`.
  have ht : D.centre.ord t = 1 := by
    simpa [Place.ord_smul _ (left_ne_zero_of_smul h.isTangent.ne_zero)] using
      h.isExpansionAlong.ord_eq
  let r := φ * derivation K u t ^ m
  have mem : r ∈ c.1.model.point c :=
    h.mul_derivation_pow_mem (fun P hP ↦ regular P fun ⟨i, eq⟩ ↦ h.sp_ne i (eq ▸ hP)) integral
  have finite : r ∈ D.centre.ring := Model.sp_eq_point_iff.1 h.sp_eq mem
  have value_mem : D.centre.value r ∈ W := Model.value_mem_of_mem_sp (h.sp_eq.ge mem)
  -- We have `φ = r (du / dt) ^ m`, and `du / dt` has the value `μ`.
  have slope : D.centre ∈ fibre K (derivation K t u) μ :=
    (Place.isTangent_smul_iff ht h.ord_eq_one).1 h.isTangent
  have coeff_eq : φ = r * derivation K t u ^ m := by
    rw [mul_assoc, ← mul_pow, ← apply_eq_derivation_mul_apply h.diff_ne_zero,
      derivation_self (D.centre.diff_ne_zero_of_ord_eq_one ht), one_pow, mul_one]
  refine ⟨D.centre.value r, value_mem, fibre.value_eq ?_⟩
  rw [coeff_eq, mul_comm r]
  exact mul_mem_fibre (pow_mem_fibre slope m) (D.centre.mem_fibre_value D.deg_centre finite)

/-! ### Reduction to the Gauss point -/

/-- Let the base point `D.centre` lie in a residue disc with the coordinate `u = t + ⋯`, above the
place `c.2` of the component `c.1` of the special fibre. Let `a = t ^ (-k) + ⋯` have no other pole
(`IsMonic`) and be integral along `c.1`. Then its reduction is `ū ^ (-k) + ⋯` at `c.2` and has no
other pole on the component. -/
theorem isMonic_red (ha : D.centre.IsMonic t k a) (integral : a ∈ c.1.ring) :
    c.2.IsMonic (c.1.red u) k (c.1.red a) := by
  -- The other places `P` lie over other points of the model, where `a` is regular.
  have regular : c.1.red a ∈ c.2.affineRing :=
    fun P ne ↦ Model.redValuation_le_one_of_mem_point (h.mem_point_of_ne ha.regular integral ne)
  exact (c.2.isExpansionAlong_expansion ..).isMonic_iff.2
    ⟨regular, h.startsWith_redExpansion (ha.of_isTangent h.isTangent) integral⟩

end IsTangentDisc

end Pointed

end Curve
