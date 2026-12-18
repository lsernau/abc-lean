import Lib.Curve.Weierstrass.Disc
import Lib.LinearAlgebra.Determinant.Bounds
import Lib.LinearAlgebra.Determinant.Pivoting

/-!
# Regular differentials bound denominators

This file bounds the denominators of the Weierstrass coefficients of a pointed curve by a
determinant of regular differentials. Let `L / K` be a function field of genus `g` over an
algebraically closed field, with a place `x`, the *centre*, a uniformiser `t` there, and further
places, the *marks*. A *pole order* is the order of the pole at `x` of a function without other
poles; the `g` other natural numbers are the *gaps*. Let `W` be a valuation ring of `K`, and let `x`
specialise to a smooth point, on a component `V` of the special fibre, of a model over `W`. The
places with this specialisation form a disc; let it have a coordinate `u = t + ⋯` and no mark.

A *denominator* is `β ≠ 0` in `W` such that for each pole order `j > 0` some `e = t ^ (-j) + ⋯`
without other poles has `β e` integral at `V`. If `W` contains `ℚ`, the equations in
normal form, like `y² = x³ + a x + b`, between such functions for `t / β` have coefficients in `W`
(`coord_mem_of_isNormalForm`). Main result, `isDenominator_det`: for a basis of the regular
differentials that is integral at `V`, the determinant of the coefficients of `u ^ (s - 1) du` at
the gaps `s` is a denominator if it is not zero, by Cramer's rule and Serre duality. Used in
`New.Curves.SharpMordell.PointedCurve.Hodge`.
-/

open Finset LaurentSeries Matrix Module PointedCurve WithZero
open scoped LaurentSeries

noncomputable section

namespace Curve

variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [IsFunctionField K L]
  {t u y : L} {ι : L →ₐ[K] K⸨X⸩} {g n j : ℕ}

/-! ### Differentials and gaps -/

namespace Place

variable {x : Place K L}

/-- There are finitely many gaps (natural numbers that are not pole orders). -/
instance : Fintype ↥x.poleOrdersᶜ :=
  (Set.finite_of_encard_eq_coe (encard_compl_poleOrders x.deg_eq_one)).fintype

variable (x) in
/-- A place of a function field of genus `g` has `g` gaps. -/
theorem card_gaps : Fintype.card ↥x.poleOrdersᶜ = genus K L :=
  mod_cast (Set.coe_fintypeCard _).trans (encard_compl_poleOrders x.deg_eq_one)

variable (x) in
/-- The sum of the gaps is at most `2 g²`. -/
theorem sum_gaps_le : ∑ s : ↥x.poleOrdersᶜ, s.1 ≤ 2 * genus K L ^ 2 := by
  have le (s : ↥x.poleOrdersᶜ) : s ≤ 2 * genus K L :=
    le_of_not_ge (mt (mem_poleOrders_of_le x.deg_eq_one) s.2)
  grw [univ.sum_le_card_nsmul _ _ fun s _ ↦ le s, card_univ, card_gaps, smul_eq_mul]
  lia

variable (x ι y) in
/-- Take a regular differential `φ i dy` for each gap `i` at `x`. The *determinant at the gaps* is
that of the matrix whose entry `(i, s)` is the coefficient of `X ^ (s - 1) dX` in the expansion `ι`
of `φ i dy` (`formCoeff`). It is an alternating form in the differentials. If the gaps are
`1, …, g`, it is, up to factorials, their Wronskian at `x`. -/
def gapDet : pluricanonical K y 1 [⋀^↥x.poleOrdersᶜ]→ₗ[K] K :=
  detRowAlternating.compLinearMap
    (.pi fun s ↦ formCoeff ι s ∘ₗ (Submodule.subtype _).smulRight (diff K y))

/-- **The gap criterion.** Let `t` be a uniformiser at `x`. For each gap `j` at `x` there is a
regular differential `φ dt` with `φ = t ^ (j - 1) + ⋯`. -/
theorem exists_startsWith_of_notMem (ht : x.ord t = 1) (gap : j ∉ x.poleOrders) :
    ∃ φ : pluricanonical K t 1, StartsWith (x.expansion x.deg_eq_one ht φ) (j - 1) 1 := by
  -- Otherwise no differential starts at the index `j - 1`. So for the trivial valuation `v` an
  -- earlier coefficient dominates, and there is a function `t ^ (-j) + ⋯` without other poles.
  classical
  by_contra! none
  have hι := isExpansionAlong_expansion x.deg_eq_one ht
  set ι := x.expansion x.deg_eq_one ht
  let v : Valuation K ℤᵐ⁰ := 1
  have earlier (φ : pluricanonical K t 1) :
      ∃ n < (j - 1 : ℤ), v ((ι φ).coeff (j - 1)) ≤ v ((ι φ).coeff n) := by
    obtain zero | ne := eq_or_ne ((ι φ).coeff (j - 1)) 0
    · exact ⟨j - 2, by omega, by simp [zero]⟩
    have φ_ne : ι φ ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero ne
    have other (eq : (ι φ).order = j - 1) : False :=
      (exists_startsWith_smul φ_ne eq).elim fun c ↦ none (c • φ)
    exact ⟨(ι φ).order, (HahnSeries.order_le_of_coeff_ne_zero ne).lt_of_ne other,
      by simp [v, Valuation.one_apply_def, ne, φ_ne, -map_eq_zero]⟩
  -- The regular differentials are the `φ dt`, and `t` has the series `X`.
  have dt := x.diff_ne_zero_of_ord_eq_one ht
  obtain ⟨f, regular, monic, -⟩ := hι.exists_startsWith_and_coeff_le v le_rfl (k := j)
    (by simpa [← map_sections_divForm dt, ι, expansion_self, pluricanonical] using earlier)
  exact gap (hι.isMonic_iff.2 ⟨regular, monic⟩).mem_poleOrders

/-- **Scaling of the determinant at the gaps.** Let `t` be a uniformiser at `x`, and let `w` be the
sum of the gaps. The regular differentials have a basis `b i dt` such that for every expansion in a
parameter `a t + ⋯` the determinant at the gaps (`gapDet`) is `a ^ (-w)` times the determinant in
the basis `b`. -/
theorem exists_basis_gapDet_eq (ht : x.ord t = 1) :
    ∃ b : Basis ↥x.poleOrdersᶜ K (pluricanonical K t 1), ∀ {a : K} {ι},
      x.IsExpansionAlong (a • t) ι → x.gapDet t ι = a⁻¹ ^ (∑ s : ↥x.poleOrdersᶜ, s.1) • b.det := by
  -- Take forms that start at the gaps. Their matrix is triangular.
  have hκ := isExpansionAlong_expansion x.deg_eq_one ht
  choose φ start using fun s : ↥x.poleOrdersᶜ ↦ exists_startsWith_of_notMem ht s.2
  have det_eq {a : K} {ι} (hι : x.IsExpansionAlong (a • t) ι) :
      x.gapDet t ι φ = a⁻¹ ^ ∑ s : ↥x.poleOrdersᶜ, s.1 := by
    have ne : a ≠ 0 := fun zero ↦ by simpa [zero] using hι.ord_eq
    have first (i) : StartsWith (expandForm ι ((φ i).1 • diff K t)) (i - 1) (a⁻¹ ^ i.1) := by
      simpa [zpow_sub₀, ne, -derivative_apply] using
        (hκ.startsWith_smul hι (start i)).mul (hκ.startsWith_smul hι hκ.startsWith).derivative
    let A := of fun i s : ↥x.poleOrdersᶜ ↦ formCoeff ι s ((φ i).1 • diff K t)
    have triangular : A.IsUpperTriangular := fun i s lt ↦ (first i).eq_zero _ (by simpa using lt)
    rw [← prod_pow_eq_pow_sum]
    exact (det_of_isUpperTriangular triangular).trans (prod_congr rfl fun i _ ↦ (first i).coeff_eq)
  -- They are a basis, as an alternating form does not vanish on them.
  have independent : LinearIndependent K φ := by_contra fun dependent ↦ by
    simpa [AlternatingMap.map_linearDependent _ φ dependent] using
      det_eq (a := 1) (by simpa using hκ)
  have rank := finrank_pluricanonical_one (x.diff_ne_zero_of_ord_eq_one ht)
  let b := basisOfLinearIndependentOfCardEqFinrank' φ independent (x.card_gaps.trans rank.symm)
  exact ⟨b, fun {a ι} hι ↦ by simpa [b, det_eq hι] using (x.gapDet t ι).eq_smul_basis_det b⟩

end Place

/-! ### Denominators on a disc -/

namespace Pointed

variable {D : Pointed K L n} {x : WeierstrassCoord g n → K} {W : ValuationSubring K}
  {c : Branch W L} {β : K}

variable (D t c β) in
/-- Let `D` be a pointed curve, `t` a uniformiser at its centre, and `V = c.1` a component of a
special fibre, given by a valuation ring of `L` above `W` (a Gauss point). A nonzero `β ∈ W` is a
*denominator* if for each pole order `j > 0` at the centre some function `e = t ^ (-j) + ⋯` with no
other pole has `β e` integral at `V`. It tells how far `t` has to be rescaled to make the
Weierstrass equations integral, as in the passage from `(a, b)` to `(β⁴ a, β⁶ b)` for an elliptic
curve. -/
structure IsDenominator : Prop where
  /-- The constant lies in the valuation ring `W`. -/
  mem : β ∈ W
  /-- Zero would clear all denominators and say nothing. -/
  ne_zero : β ≠ 0
  /-- For each pole order `j > 0` some function `e = t ^ (-j) + ⋯` with no other pole has `β e` in
  the valuation ring of `V`. -/
  exists_isMonic : ∀ j ∈ D.centre.poleOrders, 0 < j → ∃ e, D.centre.IsMonic t j e ∧ β • e ∈ c.1.ring

namespace IsTangentDisc

variable (disc : D.IsTangentDisc t u c)
include disc

local notation "ι" => disc.expansion

/-- Let the differential `φ dy` have no pole, and norm at most one at the Gauss point `c.1`, the
component of the special fibre to which the disc specialises. Then the coefficients `formCoeff` of
its Laurent expansion `ι` in the coordinate `u` of the disc lie in the valuation ring `W`. -/
theorem formCoeff_mem {φ : pluricanonical K y 1}
    (integral : c.1.norm φ * c.1.formNorm (diff K y) ≤ 1) (m : ℕ) :
    formCoeff ι m (φ.1 • diff K y) ∈ W := by
  -- Write `φ dy = r du`. The series is that of `r`, which is regular at the point under the disc.
  let r := φ * derivation K u y ^ 1
  have series : formCoeff ι m (φ.1 • diff K y) = (ι r).coeff (m - 1) := by
    simp [formCoeff, ← map_derivation_mul_derivative ι y disc.diff_ne_zero,
      Place.expansion_self, r]
  have mem : r ∈ c.1.model.point c :=
    disc.mul_derivation_pow_mem (fun P _ ↦ by simpa using φ.2 P) (by simpa)
  rw [series]
  exact disc.coeff_expansion_mem (fun _ _ hP ↦ Model.sp_eq_point_iff.1 hP mem)
    (Model.point_subset_component _ mem) _

/-- **The determinant at the gaps is a denominator.** Let the base point of the curve be the centre
of a residue disc with the coordinate `u = t + ⋯` and without marks, above a smooth point of the
component `V = c.1` of a model over the valuation ring `W`.
Let `dy ≠ 0`, and take a basis `z i dy` of the regular
differentials, indexed by the gaps at the centre, of norm at most one at `V`. Let `β ≠ 0` be the
determinant of their coefficients of `u ^ (s - 1) du` at the gaps `s`. Then `β` lies in `W`, and for
each pole order `j > 0` some function `e = t ^ (-j) + ⋯` with no other pole has `β e` integral at
`V`. -/
theorem isDenominator_det (dy : diff K y ≠ 0)
    (z : Basis ↥D.centre.poleOrdersᶜ K (pluricanonical K y 1))
    (integral : ∀ i, c.1.norm (z i) * c.1.formNorm (diff K y) ≤ 1)
    (ne : D.centre.gapDet y ι z ≠ 0) : D.IsDenominator t c (D.centre.gapDet y ι z) := by
  -- The coefficient of `X ^ (m - 1) dX` is a linear form `η m`, with values in `W` on the basis.
  have hι := disc.isExpansionAlong
  let η (m) := formCoeff ι m ∘ₗ (pluricanonical K y 1).subtype.smulRight (diff K y)
  have mem (i m) : η m (z i) ∈ W := disc.formCoeff_mem (integral i) m
  let A := of fun i s : ↥D.centre.poleOrdersᶜ ↦ η s (z i)
  change A.det ≠ 0 at ne
  change D.IsDenominator t c A.det
  have det_mem : A.det ∈ W := det_mem_of_forall_mem fun i _ ↦ mem i _
  refine ⟨det_mem, ne, fun j hj _ ↦ ?_⟩
  -- By Cramer's rule `β η j` is a combination over `W` of the `η s` at the gaps `s`.
  let v (i) := η j (z i)
  have cramer_mem (s) : A.cramer v s ∈ W := det_mem_of_forall_mem fun i _ ↦
    updateCol_apply (M := A) ▸ ite_mem.2 ⟨fun _ ↦ mem i _, fun _ ↦ mem i _⟩
  have relation : A.det • η j = ∑ s, A.cramer v s • η s := z.ext fun i ↦ by
    simpa [mul_comm (A.cramer v _), -mulVec_cramer] using! (congrFun (A.mulVec_cramer v) i).symm
  -- By duality there is a function `a = β X ^ (-j) + ⋯` without other poles, whose polar part has
  -- its coefficients among those of the relation. It is integral by the maximum principle.
  obtain ⟨a, regular, start, polar⟩ := hι.exists_startsWith_of_mul_eq_sum
    (d := A.det) (r := A.cramer v) (not_not.2 hj) (fun _ gap _ ↦ gap)
    (by simpa [η, ← map_sections_divForm dy, pluricanonical] using LinearMap.congr_fun relation)
  have subset : {0, A.det} ∪ Set.range (-A.cramer v) ⊆ W := by
    simp [Set.insert_subset_iff, Set.range_subset_iff, det_mem, cramer_mem]
  have integral : a ∈ c.1.ring :=
    disc.mem_ring_of_mem_affineRing_of_coeff_mem regular fun m hm ↦ subset (polar m hm)
  refine ⟨A.det⁻¹ • a, hι.isMonic_iff.2 ⟨Subalgebra.smul_mem _ regular _, ?_⟩, by simpa [ne]⟩
  simpa [algHom_smul, ne] using start.smul A.det⁻¹

/-- In genus at most one, `1` is a denominator: for each pole order `j > 0` some function
`t ^ (-j) + ⋯` with no other pole is integral at the Gauss point `c.1`. -/
theorem isDenominator_one (small : genus K L ≤ 1) : D.IsDenominator t c 1 := by
  -- All positive pole orders are at least twice the genus.
  refine ⟨one_mem W, one_ne_zero, fun j hj pos ↦ ?_⟩
  have high : 2 * genus K L ≤ j := by
    grind [Place.genus_eq_zero_of_one_mem_poleOrders D.deg_centre]
  simpa [and_comm] using disc.exists_isMonic high

/-- **A denominator makes the Weierstrass coefficients integral.** Let `β` be a denominator
(`IsDenominator`). Take functions `f k = (t / β) ^ (-k) + ⋯` with no pole off the centre whose
equations are in normal form (`IsNormalForm`), like `y² = x³ + a x + b`, and let `x` list the
coefficients of the equations and the values at the marks. Then all entries of `x` lie in `W`, if
`W` contains the rational numbers. -/
theorem coord_mem_of_isNormalForm [CharZero K] (hβ : D.IsDenominator t c β)
    (rat_mem : ∀ r : ℚ, (r : K) ∈ W) (normal : D.IsNormalForm (β⁻¹ • t) x) :
    ∀ q, x q ∈ W := by
  -- In the parameter `u / β` the functions `β ^ j e` are monic and integral. So the normal form is
  -- defined over `W`.
  have ne := hβ.ne_zero
  let κ := (rescale (.mk0 β ne)).comp ι
  have hκ : D.centre.IsExpansionAlong (β⁻¹ • t) κ :=
    disc.isExpansionAlong.rescale_comp (.mk0 β ne)
  suffices ∀ j ∈ D.centre.poleOrders, ∃ a ∈ D.functionsOver W κ, D.centre.IsMonic (β⁻¹ • t) j a from
    normal.coord_mem hκ this rat_mem
  rintro (_ | j) hj
  · exact ⟨1, one_mem _, Place.isMonic_one hκ.ord_eq⟩
  obtain ⟨e, monic, mem⟩ := hβ.exists_isMonic _ hj j.succ_pos
  have integral : β • e ∈ D.functionsOver W ι :=
    disc.mem_functionsOver (Subalgebra.smul_mem _ monic.regular β) mem
  let b : W := ⟨β, hβ.mem⟩
  let a := β ^ (j + 1) • e
  have scaled : D.centre.IsMonic (β⁻¹ • t) (j + 1) a := monic.smul ne
  have values : ∀ i, (D.marked i).value a ∈ W := by
    simpa only [a, pow_succ, mul_smul] using! (Subalgebra.smul_mem _ integral (b ^ j)).2.2
  suffices ∀ m, (κ a).coeff m ∈ W from ⟨a, ⟨scaled.regular, this, values⟩, scaled⟩
  -- The series of `a` starts with `X ^ (-(j + 1))`. At `i + 1` places behind this term, the
  -- coefficient is `β ^ i` times that of `β e` in `u`.
  intro m
  have pole : StartsWith (κ a) (-(j + 1 : ℕ)) 1 := (hκ.isMonic_iff.1 scaled).2
  obtain lt | rfl | gt := lt_trichotomy m (-(j + 1 : ℕ))
  · simp only [pole.eq_zero m lt, zero_mem]
  · simp only [pole.coeff_eq, one_mem]
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = i - j := ⟨(m + j).toNat, by omega⟩
  have weight : (κ a).coeff (i - j) = β ^ i * (ι (β • e)).coeff (i - j) := by
    simp [a, κ, algHom_smul, zpow_sub₀, ne]
    field
  exact weight ▸ mul_mem (pow_mem hβ.mem i) (integral.2.1 (i - j))

end IsTangentDisc

end Pointed

end Curve
