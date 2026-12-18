import Lib.Elimination.Integral.Dominates
import New.Period.Translates.AuxiliaryForms.BorderedInterpolation
import New.Period.Translates.AuxiliaryForms.Coordinates

/-!
# From heights of values to integrality and growth of forms

The determinant in the period bound is evaluated at a point `y`, while the heights of its entries
are first known on the Hecke orbit of the base point `x₀`, a CM point. This file, used in `Jets`,
passes from one to the other. The projective coordinates `Θ_i` are forms of weight `k` for a group
`Γ = T.baseModel.Γ`, and satisfy `HasDominatedCoordinates`. Weight `k j` is *degree* `j`.
`Θ` *dominates* `F` in degree `j` at the cost `e` if `|F| ≤ |Θ| ^ j` at all valuations, so that `F`
is integral over `ℤ[Θ]`, and under every map to `ℂ`
`|F| ≤ 2 ^ e |Θ| ^ j` (`IntegrallyDominates`; `IntegrallyDominatesUpToDenominator` allows one common
factor); this bounds `F(y)` by the height of `y`.

Fix a chart `J` (`Model.Atlas`). Its first coordinate `Θ_b` is a *boundary form*, like a power of
`Δ`, and it is étale off the zeros of `Θ_b`. Forms `φ` of degree `j` have *height* `e` if `Θ / Θ_b`
dominates the `φ / Θ_b ^ j`, up to such a factor, at the cost `e`, in a degree linear in `j`
(`HasHeightLE`). The *nodes* are the points `β x₀` of the orbit at which `Θ_b ≠ 0`.

Main result (`hasHeightLE_of_values`): let the `φ` have a degree below `e`, and degree and level at
most `2 ^ τ t`, for a term `τ t` of the growth scale. If the translates `φ ∣ γ`, for `γ` in
`Γ`, have values of logarithmic height `e` at the nodes, then the `φ` have the height
`e τ (t + 800)`, linear in `e`. Idea: divide by powers of `Θ_b`. The symmetric functions of the
translates are forms for `Γ`, so they become polynomials in the `Θ_i / Θ_b`. By
`BorderedInterpolation` a polynomial with small values at enough small points is dominated. This
bounds the roots too.
-/

open Matrix Module Pointwise Size

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {e : ℕ} {τ : GrowthScale} {t : ℕ}
  {J : T.baseModel.Atlas T.weight}

namespace CongruenceTower

local notation "Θ" => holomorphicComponent D (Model.θ (CongruenceTower.baseModel T))

/-- The weight of the coordinates `Θ_i`. -/
local notation "k" => CongruenceTower.weight T

/-- The boundary form of the chart, as a meromorphic function. -/
local notation "Θ₀" => toMeromorphic (Θ (J 0))

variable (T J) in
/-- The forms `φ i` of degree `j` have *height* at most `e` on the chart `J`, whose first coordinate
is `Θ_b`: up to a common denominator with conjugates at most `2 ^ e`, the functions
`φ i / Θ_b ^ j` are integral over `ℤ[z]`, for
`z = Θ / Θ_b`, and at most `2 ^ e` times a power of `|z|`. The level is at most `2 ^ X`. For a
polynomial in `Θ` this imitates the logarithmic height of its coefficients. -/
structure HasHeightLE {ι : Type} (j X e : ℕ) (φ : ι → D.holomorphic) : Prop where
  /-- The `φ i` are forms of weight `k j` and of one level at most `2 ^ X`. -/
  hasLogLevelLE : D.HasLogLevelLE (k * j) X φ
  ne_zero : Θ₀ ≠ 0
  /-- The `φ i / Θ_b ^ j`, times one algebraic integer, are at most `2 ^ e |z| ^ ((j + 1) X)` at all
  places. -/
  dominates : IntegrallyDominatesUpToDenominator e ((j + 1) * X)
    (fun i => toMeromorphic (Θ i) / Θ₀)
    fun i => toMeromorphic (φ i) / Θ₀ ^ j

namespace HasHeightLE

variable {ι : Type} {j j' X X' e' : ℕ} {φ ψ : ι → D.holomorphic} (h : T.HasHeightLE J j X e φ)
include h

theorem mono (hX : X ≤ X') (le : e ≤ e') : T.HasHeightLE J j X' e' φ :=
  { h with
    hasLogLevelLE := h.hasLogLevelLE.mono hX
    dominates := (h.dominates.mono le).mono_degree ⟨_, div_self h.ne_zero⟩ (by grw [hX]) }

/-- In products degrees and heights add. -/
theorem mul (h' : T.HasHeightLE J j' X' e' ψ) :
    T.HasHeightLE J (j + j') (X + X') (e + e') (φ * ψ) :=
  { h with
    hasLogLevelLE := mul_add k j j' ▸ h.hasLogLevelLE.mul h'.hasLogLevelLE
    dominates := by
      simpa [pow_add, mul_div_mul_comm] using!
        (h.dominates.mul h'.dominates).mono_degree ⟨_, div_self h.ne_zero⟩ (by lia) }

end HasHeightLE

namespace HasDominatedCoordinates

variable {j d : ℕ} (h : T.HasDominatedCoordinates τ t) {ι : Type}
include h

/-!
### Functions on a chart

A form `F` of degree `j` gives the function `F / Θ_b ^ j` in the ring `A.ring` of the chart, whose
coordinates are the `z_i = Θ_i / Θ_b` (`IsChartOfLevel`).
-/

section Nodes

variable {Λ : Subgroup D.aut} (A : IsChartOfLevel J Λ)

/-- A bound for the Hilbert function: on a domain of dimension `N`, the homogeneous polynomials of
degree `d` in the `z_i = Θ_i / Θ_b` have dimension at most `τ (t + 85) (d + 1) ^ N`. Here `τ t`
bounds the data, and the offset counts the steps of the scale in the dimension bound for forms. -/
theorem finrank_span_pow_le (d : ℕ) :
    finrank ℂ (Submodule.span ℂ (.range A.coord) ^ d :) ≤ τ (t + 85) * (d + 1) ^ D.dim := by
  -- Multiplication by `Θ_b ^ d` embeds them in the space `V` of forms for the group of the model.
  have := h.finiteIndex
  let V := D.formSpace T.baseModel.Γ (k * d)
  let g := LinearMap.mulLeft ℂ (Θ₀ ^ d) ∘ₗ A.ring.val.toLinearMap
  have injective : Function.Injective g :=
    (mul_right_injective₀ (pow_ne_zero d A.ne_zero)).comp Subtype.val_injective
  rw [(Submodule.equivMapOfInjective g injective _).finrank_eq]
  calc _ ≤ finrank ℂ (V.map (IsScalarTower.toAlgHom ℂ _ D.Meromorphic).toLinearMap) :=
        Submodule.finrank_mono (Submodule.map_le_iff_le_comap.2 fun _ => A.exists_eq_pow_mul)
    _ ≤ finrank ℂ V := Submodule.finrank_map_le ..
    _ ≤ τ (t + 80) * τ t * (k * d + 1) ^ D.dim := by
      grw [finrank_formSpace_le h.discrLE, h.index_le]
    _ ≤ τ (t + 80) * τ t * (k + 1) ^ D.dim * (d + 1) ^ D.dim := by
      grw [show k * d + 1 ≤ (k + 1) * (d + 1) by lia, mul_pow, ← mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (by small [h.weight_le, h.dim_domain_le])

/-- **The nodes determine the polynomials in `z`.** No nonzero polynomial of degree
`d ≤ 2 ^ τ (t + 10)` in the `z_i` vanishes at all nodes `β x₀` with `β` of denominator at most
`2 ^ τ (t + 720)`. -/
theorem eq_zero_of_forall_evalAt (le : d ≤ 2 ^ τ (t + 10)) {f}
    (mem : f ∈ Submodule.span ℂ (.range A.coord) ^ d)
    (zero : ∀ β (hβ : β ∈ D.autDenLE (2 ^ τ (t + 720))) ne,
      A.evalAt (y := hβ.1.onDomain D.basePoint) ne f = 0) : f = 0 := by
  -- Write `f = F / Θ_b ^ d`. The weight `k d + k` is small in the scale of the `2 ^ τ t`, so the
  -- points `β x₀` detect it. Hence the nodes, where `Θ_b ≠ 0`, detect the weight `k d` of `F`.
  obtain ⟨F, ⟨G, form, values⟩, eq⟩ := A.exists_eq_pow_mul mem
  have base : D.HasSmallSpecialBasePoint τ.expSameDim (t + 20) :=
    h.toHasSmallSpecialBasePoint.of_le (τ.dim_mono le_self_add) (show _ ≤ 2 ^ τ _ by small)
  have := h.finiteIndex
  have detects :
      D.DetectsForms (D.automorphicForms _ (k * d + k)) _ (D.autDenLE (2 ^ τ (t + 720))) :=
    base.detectsForms h.dimAbsorbs (show _ ≤ 2 ^ τ _ by small [h.index_le])
      (show _ ≤ 2 ^ τ _ by small [h.weight_le])
  have cusp := h.mem_automorphicForms (J 0)
  have vanishes : D.restrict G = 0 := by
    refine detects.sep_ne_zero cusp (h.restrict_ne_zero _) G form fun β ⟨hβ, ne⟩ ↦ ?_
    let y := hβ.1.onDomain D.basePoint
    have node : (Θ (J 0)).1 y ≠ 0 :=
      (toHolomorphic_apply cusp.1.1 y).trans_ne fun zero ↦ ne (slash_eq_zero zero)
    refine slash_eq_zero ((congrFun values y).trans ?_)
    rw [← A.pow_mul_evalAt node eq.symm, zero β hβ, mul_zero]
  obtain rfl : F = 0 := Subtype.ext (values ▸ vanishes)
  simpa [A.ne_zero] using eq.symm

/-- Let the forms `F i` of degree `j` have values `(F i ∣ β)(x₀)` of logarithmic height at most `e`,
where `β` has a denominator at most `2 ^ τ t`. If `β x₀` is a node, the values of the functions
`F i / Θ_b ^ j` there have logarithmic height at most `e + j τ (t + 15)`. -/
theorem hasSmallDenominator_evalAt {β} (hβ : β ∈ D.autDenLE (2 ^ τ t)) (ne)
    {F : ι → D.holomorphic} {f : ι → A.ring} (eq : ∀ i, Θ₀ ^ j * f i = toMeromorphic (F i))
    (values : HasSmallDenominator e fun i => evalAtPoint D.basePoint
      (hβ.1.slashHom (k * j) (F i))) :
    HasSmallDenominator (e + j * τ (t + 15))
      (A.evalAt (y := hβ.1.onDomain D.basePoint) ne ∘ f) := by
  -- They are the given values over the `j`-th power of `(Θ_b ∣ β)(x₀)`.
  have value (i) : evalAtPoint D.basePoint (hβ.1.slashHom (k * j) (F i)) =
      evalAtPoint D.basePoint (hβ.1.slashHom k (Θ (J 0))) ^ j * A.evalAt ne (f i) := by
    simp [hβ.1.slashHom_apply, ← A.pow_mul_evalAt ne (eq i), div_pow, pow_mul, mul_div_right_comm]
  simp only [value] at values
  exact .of_smul values (pow_ne_zero j (mt hβ.1.slashHom_apply_eq_zero_iff.1 ne))
    (((h.hasSmallDenominator hβ).pow j).comp fun _ => J 0)

/-- The coordinates of a node `β x₀`, for `β` of denominator at most `2 ^ τ t`, have logarithmic
height at most `τ (t + 20)`. -/
theorem hasSmallDenominator_evalAt_coord {β} (hβ : β ∈ D.autDenLE (2 ^ τ t)) (ne) :
    HasSmallDenominator (τ (t + 20)) (A.evalAt (y := hβ.1.onDomain D.basePoint) ne ∘ A.coord) :=
  (h.hasSmallDenominator_evalAt A hβ ne (j := 1) (F := Θ)
    (by simpa using! fun _ => mul_div_cancel₀ _ A.ne_zero)
    (by simpa using h.hasSmallDenominator hβ)).mono (by small)

end Nodes

variable {M : ℕ} (hM : M ∈ Set.Ioc 0 (2 ^ τ t))
  (A : IsChartOfLevel J (D.congruenceSubgroup M))

include hM in
/-- **Polynomials with small values are bounded by the coordinates**, since their values at the
nodes determine them. This is the case to which the main theorem is reduced. Work in the ring of a
level `M ≤ 2 ^ τ t`. Let `f i` be polynomials of degree `d` in `z`, with `d < e` and
`d ≤ 2 ^ τ t`. Let their values have a common denominator and numerators with conjugates at most
`2 ^ e` at each node `β x₀` with `β` of denominator at most `2 ^ τ (t + 720)`. Then the `f i`, times
one algebraic integer, are integral over `ℤ[z]` and at most
`2 ^ (e τ (t + 750)) |z| ^ (d τ (t + 5))`. -/
theorem integrallyDominatesUpToDenominator_of_mem_span_pow (lt : d < e) (le : d ≤ 2 ^ τ t)
    {f : ι → A.ring} (mem : ∀ i, f i ∈ Submodule.span ℂ (.range A.coord) ^ d)
    (values : ∀ β (hβ : β ∈ D.autDenLE (2 ^ τ (t + 720))) ne,
      HasSmallDenominator e (A.evalAt (y := hβ.1.onDomain D.basePoint) ne ∘ f)) :
    IntegrallyDominatesUpToDenominator (e * τ (t + 750)) (d * τ (t + 5)) A.coord f := by
  -- The nodes have small coordinates.
  let Y := {β : D.autDenLE (2 ^ τ (t + 720)) // (Θ (J 0)).1 (β.2.1.onDomain D.basePoint) ≠ 0}
  have points (β : Y) : HasSmallDenominator (τ (t + 740)) (A.evalAt β.2 ∘ A.coord) :=
    (h.mono le_self_add).hasSmallDenominator_evalAt_coord A β.1.2 β.2
  -- The partial derivatives `δ` in the chart, times an integer `w`, obey Bernstein's inequality. So
  -- the Taylor coefficients `δ ^ α x / α!` of monomials are small, and border the determinant.
  have N_le := h.dim_domain_le
  obtain ⟨w, smallRing⟩ := h.exists_isSmallAffineRing le_rfl hM (g := τ (t + 105)) (by small) A
  have size : d * τ (t + 5) + 1 ≤ 2 ^ τ (t + 105) := by small
  let := Algebra.compHom A.ring (algebraMap ℚ ℂ)
  let taylor := A.isCommuting_partialDeriv.taylorHom (.id ℂ _)
  have coefficients (α : _ →₀ ℕ) (hα : α.degree ≤ D.dim * d) :
      IntegrallyDominatesUpToDenominator (α.degree * τ (t + 740)) (d * τ (t + 5)) A.coord
        fun x : ↥(Set.range A.coord ^ ((D.dim + 1) * d)) => (taylor x).coeff α := by
    have degree : (D.dim + 1) * d + α.degree * (τ t + 1) ≤ d * τ (t + 5) := by
      grw [hα, ← show D.dim + 1 + D.dim * (τ t + 1) ≤ τ (t + 5) by small]
      lia
    have bernstein : IntegrallyDominatesUpToDenominator (0 + α.degree * (3 * τ (t + 105) + 4))
        ((D.dim + 1) * d + α.degree * τ t) A.coord
        fun x : ↥(Set.range A.coord ^ ((D.dim + 1) * d)) => (taylor x).coeff α :=
      smallRing.integrallyDominatesUpToDenominator_coeff_taylor
        (.of_integrallyDominates fun x => .of_mem_pow x.2)
        A.isCommuting_partialDeriv (degree.trans_lt size)
    refine (bernstein.mono_degree smallRing.one_mem (by lia)).mono ?_
    grw [zero_add, show 3 * τ (t + 105) + 4 ≤ τ (t + 740) by small]
  -- The expansion takes the étale coordinates `t_j` to `t_j + X_j`, and its constant term at `r` is
  -- `r`: it is the expansion at the generic point.
  have etale (j) : taylor (A.coord (J j.succ)) = .C (A.coord (J j.succ)) + .X j :=
    A.isCommuting_partialDeriv.taylor_eq_C_add_X _ (A.partialDeriv_coord · j)
  have constant (r) : (taylor r).constantCoeff = r := Derivation.constantCoeff_taylor ..
  -- The variety has small degree, and the nodes determine polynomials. Interpolate, with all data
  -- bounded by `τ (t + 740)`.
  have hilbert (j) : finrank ℂ (Submodule.span ℂ (.range A.coord) ^ j :) ≤
      τ (t + 740) * (j + 1) ^ D.dim :=
    (h.mono (t.le_add_right 655)).finrank_span_pow_le A j
  have detects (r) (mem : r ∈ Submodule.span ℂ (.range A.coord) ^ ((D.dim + 1) * d))
      (zero : ∀ β : Y, A.evalAt β.2 r = 0) : r = 0 :=
    h.eq_zero_of_forall_evalAt A (by small) mem fun β hβ ne => zero ⟨⟨β, hβ⟩, ne⟩
  simpa only [constant] using
    integrallyDominatesUpToDenominator_of_values (s := t + 740) (Fintype.card_fin D.dim)
      smallRing.one_mem etale coefficients (by small) (by small) hilbert points detects lt mem
      fun β : Y => values β.1 β.1.2 β.2

omit h in
/-- **Symmetric functions of translates are polynomials.** Let `φ` be a form of degree `j` for a
group `Λ'`, let `S` represent its `m` classes in the group of the model, and let the functions
`f x` on the chart come from the translates `φ ∣ x`. For each elementary symmetric function `s_p` of
the `f x`, the power `s_p ^ ⌊m / p⌋` is a polynomial of degree `m (2 j + 1)` in `z`. -/
theorem esymm_pow_mem_span_pow {Λ' : Subgroup D.aut} {S : Finset T.baseModel.Γ}
    (hS : Subgroup.IsComplement (Λ'.subgroupOf T.baseModel.Γ).carrier S) {φ}
    (form : φ ∈ D.formSpace Λ' (k * j)) {f : S → A.ring}
    (eq : ∀ x, Θ₀ ^ j * f x = toMeromorphic ((isRealAut_coe x.1.1).slashHom (k * j) φ)) (m p) :
    (Finset.univ.val.map f).esymm p ^ (m / p) ∈
      Submodule.span ℂ (.range A.coord) ^ (m * (2 * j + 1)) := by
  -- The function `s_p` comes from a form of degree `j p` for the group of the model.
  set V := Submodule.span ℂ (.range A.coord)
  have symmetric : (Finset.univ.val.map f).esymm p ∈ V ^ (2 * (j * p) + 1) := by
    refine A.mem_span_pow (mul_assoc k j p ▸ esymm_slashHom_mem_formSpace hS form p) ?_
    simp only [Finset.esymm_map_val, map_sum, map_prod, ← eq]
    push_cast [Finset.mul_sum]
    exact Finset.sum_congr rfl fun I hI => by
      simp [Finset.prod_mul_distrib, pow_mul, Finset.mem_powersetCard_univ.1 hI]
  have degree : (2 * (j * p) + 1) * (m / p) ≤ m * (2 * j + 1) := by
    nlinarith [m.div_mul_le_self p, m.div_le_self p]
  have one_le : 1 ≤ V := Submodule.one_le.2 (Submodule.subset_span ⟨_, A.coord_zero⟩)
  grw [← pow_le_pow_right' one_le degree, pow_mul]
  exact Submodule.pow_mem_pow _ symmetric _

/-- **Forms with small values have a small height**, the main theorem, for forms of any level. Let
`φ i` be forms of weight `k j`, with `j < e` and `j ≤ 2 ^ τ t`, and of one level at most `2 ^ τ t`.
Let their translates by the group `Γ` of the model have values of logarithmic height at most `e` at
each node `β x₀` with `β` of denominator at most `2 ^ τ (t + 730)`. Then the `φ i` have height at
most `e τ (t + 800)`. The offsets only count steps of the growth scale `τ`; what matters is that the
height is linear in `e`. The hypothesis `j < e` lets `e` absorb the costs that are linear in the
degree. -/
theorem hasHeightLE_of_values {φ : ι → D.holomorphic} (lt : j < e)
    (level : D.HasLogLevelLE (k * j) (τ t) φ)
    (values : ∀ β (hβ : β ∈ D.autDenLE (2 ^ τ (t + 730))),
      (Θ (J 0)).1 (hβ.1.onDomain D.basePoint) ≠ 0 →
      HasSmallDenominator e fun p : ι × T.baseModel.Γ => evalAtPoint D.basePoint
        (hβ.1.slashHom (k * j) ((isRealAut_coe p.2.1).slashHom (k * j) (φ p.1))))
    (hj : j ≤ 2 ^ τ t) : T.HasHeightLE J j (τ (t + 20)) (e * τ (t + 800)) φ := by
  refine ⟨level.mono (by small), h.toIsAutomorphic.meromorphicOfFun_ne_zero _, ?_⟩
  -- Take representatives `S` of the `m` classes of `Γ` modulo the group of the `φ i`, of level `M`.
  obtain ⟨M, hM, forms⟩ := level
  have := D.finiteIndex_congruenceSubgroup hM.1
  obtain ⟨S, hS, one_mem, card_eq⟩ :=
    (D.congruenceSubgroup M).exists_transversal T.baseModel.Γ
  set m := Fintype.card S
  have card_le : m ≤ 2 ^ τ (t + 4) := by
    grw [show m = _ from Fintype.card_coe S, card_eq, Subgroup.relIndex_le_index,
      index_congruenceSubgroup_le_pow hM.1]
    small [hM.2, h.discrLE.dim_le]
  let one : S := ⟨1, one_mem⟩
  have pos : 0 < m := Fintype.card_pos_iff.2 ⟨one⟩
  -- The translates `φ i ∣ x` give functions `f i x` on the chart. Let `u (i, p) = s_p ^ ⌊m / p⌋`
  -- for their symmetric functions `s_p`. These are integer polynomials of degree `m` in the
  -- `f i x`.
  have A := h.isChartOfLevel_mul J M
  choose f eq using fun i (x : S) => A.exists_pow_mul_eq <| formSpace_anti
    (congruenceSubgroup_anti (dvd_mul_left ..)) (slashHom_coe_mem_formSpace (forms i) x.1.1)
  let v (i) := Finset.univ.val.map (f i)
  have card (i) : (v i).card = m := Multiset.card_map ..
  let u : ι × ℕ → A.ring := fun (i, p) => (v i).esymm p ^ (m / p)
  have integral : ∀ q, IsIntegralOfGrowth (m * τ (t + 4)) m f.uncurry (u q) := fun (i, p) =>
    have symmetric : IntegrallyDominates (p * τ (t + 4)) p f.uncurry ((v i).esymm p) := by
      simpa using IntegrallyDominates.esymm ((card i).trans_le card_le)
        (Multiset.forall_mem_map_iff.2 fun x _ => .self f.uncurry (i, x)) p
    (symmetric.pow _).isIntegralOfGrowth.mono (by grw [← mul_assoc, m.div_mul_le_self])
      (m.div_mul_le_self p)
  -- So they are small at the nodes.
  set E := e * τ (t + 750) with hE
  have small_values (β) (hβ : β ∈ D.autDenLE (2 ^ τ (t + 730))) (ne) :
      HasSmallDenominator (m * E) (A.evalAt (y := hβ.1.onDomain D.basePoint) ne ∘ u) := by
    obtain ⟨q, q_ne, small, members⟩ :
        HasSmallDenominator (e + j * τ (t + 745)) (A.evalAt ne ∘ f.uncurry) :=
      (h.mono le_self_add).hasSmallDenominator_evalAt A hβ ne (fun q => eq q.1 q.2)
        ((values β hβ ne).comp fun q : ι × S => (q.1, q.2))
    have cost : m * τ (t + 4) + m * (e + j * τ (t + 745)) ≤ m * E := by
      grw [← mul_add, hE, lt, Nat.le_mul_of_pos_left (τ (t + 4)) lt.pos,
        ← show τ (t + 4) + (1 + τ (t + 745)) ≤ τ (t + 750) by small, mul_add e, mul_one_add]
    exact ((IntegrallyDominatesUpToDenominator.of_integrallyDominates
      integral).hasSmallDenominator _
      ⟨q, q_ne, small, Option.rec (by simpa) members⟩).mono cost
  -- They are polynomials in `z`. Interpolate, and pass to the roots, among them the `f i 1`.
  set d := (2 * j + 1) * τ (t + 15) with hd
  have interpolated :
      IntegrallyDominatesUpToDenominator (m * (E * τ (t + 760))) (m * d) A.coord u := by
    have degree_lt : m * (2 * j + 1) < m * E := by
      grw [hE, ← show 3 ≤ τ (t + 750) by small]
      gcongr
      omega
    have polynomial (q) : u q ∈ Submodule.span ℂ (.range A.coord) ^ (m * (2 * j + 1)) :=
      esymm_pow_mem_span_pow A hS (forms _) (eq _) ..
    simpa only [hd, mul_assoc] using
      (h.mono (t.le_add_right 10)).integrallyDominatesUpToDenominator_of_mem_span_pow
        ⟨mul_pos T.M.pos hM.1, by small [h.level_le, hM.2]⟩ A degree_lt (by small) polynomial
        small_values
  have roots : IntegrallyDominatesUpToDenominator (2 * (E * τ (t + 760)) + 1)
      (2 * d) A.coord (f · one) :=
    .of_esymm_pow ⟨_, A.coord_zero⟩ pos card
      (fun _ => Multiset.mem_map_of_mem _ (Finset.mem_univ _)) interpolated
  -- The degree is linear in `j`, and the cost in `e`.
  have degree : 2 * d ≤ (j + 1) * τ (t + 20) := by
    grw [hd, ← show 4 * τ (t + 15) ≤ τ (t + 20) by small]
    lia
  have cost : 2 * (E * τ (t + 760)) + 1 ≤ e * τ (t + 800) :=
    calc _ ≤ e * (2 * (τ (t + 750) * τ (t + 760)) + 1) := by lia
      _ ≤ _ := Nat.mul_le_mul_left e (by small)
  rw [← A.integrallyDominatesUpToDenominator_iff fun i => by simpa [one] using eq i one]
  exact (roots.mono cost).mono_degree ⟨_, A.coord_zero⟩ degree

/-- **Small values on the Hecke orbit give a small height.** Let the `F i` be forms of weight
`0 < k j ≤ m ≤ 2 ^ τ t` and of level at most `2 ^ τ t`, whose values `(F i ∣ β)(x₀)` for the Hecke
maps `β` of one denominator at most `2 ^ Y` have logarithmic height at most `m (τ t + Y)`, for all
`Y` (`HasSmallHeckeValues`). Then on each chart they have height at most `m τ (t + 810)`, linear in
`m` (`HasHeightLE`, with `X = τ (t + 20)`). The later terms of `τ` stand for powers of `τ t`. -/
theorem hasHeightLE_of_hasSmallHeckeValues {F : ι → D.holomorphic} {m}
    (hF : D.HasSmallHeckeValues (k * j) F m (τ t)) :
    T.HasHeightLE J j (τ (t + 20)) (m * τ (t + 810)) F := by
  -- The rate `m` bounds the degree.
  obtain ⟨pos, weight_le⟩ := hF.weight_mem
  have j_le : j ≤ m := (Nat.le_mul_of_pos_left j h.pos).trans weight_le
  have lt : j < m * (τ t + τ (t + 730)) :=
    j_le.trans_lt (lt_mul_right (pos.trans_le weight_le) (Nat.add_le_add (τ.one_le _) (τ.one_le _)))
  -- The translates by the group of the model have small values on the orbit too.
  have translates := (hF.comp Prod.fst).slashHom_coe fun p : ι × T.baseModel.Γ => p.2
  have height := h.hasHeightLE_of_values (J := J) lt hF.hasLogLevelLE
    (fun _ hβ _ => translates.hasSmallDenominator_slashHom hβ) (j_le.trans hF.le_two_pow)
  exact height.mono le_rfl ((mul_assoc ..).trans_le (Nat.mul_le_mul_left m (by small)))

end HasDominatedCoordinates

end CongruenceTower

end HermitianDatum


