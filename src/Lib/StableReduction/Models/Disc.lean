import Lib.Curve.Divisor.PolarPart
import Lib.StableReduction.Models.ResidueDisc

/-!
# Laurent expansions on a residue disc

This file computes the norm of a function along a component of a model from a Laurent expansion.
`L / K` is a function field in one variable, `K` is algebraically closed, and `M` is a normal model
of `L / K` over a valuation ring `W` of `K`. The places that specialise to the smooth point `b` of
the special fibre form a residue disc (`IsResidueDisc`) with coordinate `u` and centre `Q`, the zero
of `u`.

For a function that is integral along the component and has no pole on the disc off `Q`, expansion
in `u` commutes with reduction, by repeated division by `u`
(`IsResidueDisc.exists_residue_eq_coeff_redExpansion`). So, after scaling, the norm, the valuation
along the component, is the largest absolute value of a coefficient
(`IsResidueDisc.exists_le_deg_valuation_coeff_eq_norm`). A differential has degree `2 g - 2`; hence
for each `k ≥ 2 g` some function `u ^ (-k) + ⋯` has no pole off `Q` and is integral along the
component (`IsResidueDisc.exists_isMonic`). Its reduction has a pole of the same form
(`IsResidueDisc.startsWith_redExpansion`). `Models.Contraction` uses this.

Reference: Bosch, Lütkebohmert, Stable reduction and uniformization of abelian varieties I, 1985,
Prop. 2.2.
-/

open IsLocalRing LaurentSeries WithZero
open scoped LaurentSeries

noncomputable section

namespace Curve.Model

variable {K L : Type*} [Field K] [IsAlgClosed K] {W : ValuationSubring K} [Field L] [Algebra K L]
  [IsFunctionField K L] {M : Model W L} {b : Branch W L} {Q : Place K L} {f u : L} {k : ℕ}

/-- A function whose reduction has a simple zero on a branch reduces to a separating element on the
component. -/
theorem _root_.Curve.Branch.isSeparating_red (simple : b.ord u = 1) :
    IsSeparating (ResidueField W) (b.1.red u) :=
  isSeparating_iff_diff_ne_zero.2 (b.2.diff_ne_zero_of_ord_eq_one simple)

namespace IsResidueDisc

variable (h : M.IsResidueDisc b u Q)

/-- The Laurent expansion of a function at the centre `Q` of a residue disc, in the coordinate
`u`. -/
abbrev expansion : L →ₐ[K] K⸨X⸩ := Q.expansion Q.deg_eq_one h.ord_eq_one

/-- The Laurent expansion of a function on the component at the branch `b`, in the reduction of the
coordinate `u` of a residue disc. -/
abbrev redExpansion : b.1.Residue →ₐ[ResidueField W] (ResidueField W)⸨X⸩ :=
  b.2.expansion b.2.deg_eq_one h.simple

include h

/-- **Expansions commute with reduction.** If `f` is integral along the component of `b` and regular
on the disc off its centre, then each coefficient of its expansion lies in `W` and reduces to the
corresponding coefficient of the expansion of the reduction of `f`. -/
theorem exists_residue_eq_coeff_redExpansion
    (regular : ∀ P ≠ Q, M.sp P = M.point b → f ∈ P.ring) (integral : f ∈ b.1.ring) (m : ℤ) :
    ∃ c : W, c = (h.expansion f).coeff m ∧ residue W c = (h.redExpansion (b.1.red f)).coeff m := by
  -- The claim is that the pair `a f m` of coefficients lies in the image `Γ` of `W`.
  let a (g m) := ((h.expansion g).coeff m, (h.redExpansion (b.1.red g)).coeff m)
  let Γ := (algebraMap W (K × ResidueField W)).range
  suffices a f m ∈ Γ by simpa [a, Γ, Prod.ext_iff]
  have vertical {g} (hg : g ∈ M.point b) : g ∈ b.1.ring := point_subset_component b hg
  have shift {g} (hg : g ∈ b.1.ring) (k m : ℤ) : a (u ^ k * g) m = a g (m - k) := by
    have power : u ^ k ∈ b.1.ring := (h.isUnitIn.zpow k).mem
    have self : h.redExpansion (b.1.red u) = .single 1 1 := Place.expansion_self ..
    simp [a, b.1.red.map_mul power hg, b.1.red_zpow h.isUnitIn, self, Place.expansion_self,
      ← RatFunc.single_zpow, HahnSeries.coeff_single_mul]
  -- For a regular function `w + u g` division lowers the index until it is negative.
  have reduces (m : ℤ) : ∀ g ∈ M.point b, a g m ∈ Γ := by
    induction m using Int.strongRec (m := 0) with
    | lt m lt =>
      intro g hg
      have generic : (h.expansion g).coeff m = 0 :=
        (Q.isExpansionAlong_expansion ..).coeff_eq_zero_of_neg (sp_eq_point_iff.1 h.sp_eq hg) lt
      have special : (h.redExpansion (b.1.red g)).coeff m = 0 :=
        (b.2.isExpansionAlong_expansion ..).coeff_eq_zero_of_neg
          (redValuation_le_one_of_mem_point hg) lt
      simpa only [a, generic, special] using! Γ.zero_mem
    | ge m _ ih =>
      intro _ mem
      obtain ⟨w, g, hg, rfl⟩ := h.exists_eq_algebraMap_add_coord_mul mem
      have split : a (algebraMap W L w + u * g) m =
          algebraMap W _ (if m = 0 then w else 0) + a (u ^ (1 : ℤ) * g) m := by
        simp only [a, b.1.red.map_add (vertical (algebraMap_mem _ w)) (vertical (mul_mem h.mem hg)),
          b.1.red_algebraMap, map_add, AlgHom.commutes]
        split_ifs with zero <;>
          simp [zero, IsScalarTower.algebraMap_apply W K L, algebraMap_eq_hahnSeriesC]
      rw [split, shift (vertical hg)]
      exact add_mem (RingHom.mem_range_self ..) (ih _ (sub_one_lt m) g hg)
  -- If `f` has a pole of order `k`, then `u ^ k f` is regular, with the same coefficients up to a
  -- shift.
  let k := poles K f Q
  have cleared : u ^ k * f ∈ M.point b :=
    h.zpow_mul_mem_point integral regular (mem_sections_poles f Q)
  simpa only [shift integral, add_sub_cancel_right] using reduces (m + k) _ cleared

/-- If `f` is integral along the component of `b` and regular on the disc off its centre, then the
coefficients of its expansion lie in `W`. -/
theorem coeff_expansion_mem (regular : ∀ P ≠ Q, M.sp P = M.point b → f ∈ P.ring)
    (integral : f ∈ b.1.ring) (m : ℤ) : (h.expansion f).coeff m ∈ W :=
  have ⟨c, eq, _⟩ := h.exists_residue_eq_coeff_redExpansion regular integral m
  eq ▸ c.2

/-- **The largest coefficient.** Let the poles of `f` off the centre `Q` be bounded by a divisor `D`
that is zero on the disc. Then some coefficient of the expansion of `f` at `Q`, of index at most
`deg D`, has as absolute value the norm of `f` along the component of `b`, and no coefficient is
larger. -/
theorem exists_le_deg_valuation_coeff_eq_norm {D : Divisor K L}
    (misses : ∀ P, M.sp P = M.point b → D P = 0)
    (bounded : ∀ P ≠ Q, P.1 f ≤ exp (D P)) :
    ∃ n ≤ D.deg, W.valuation ((h.expansion f).coeff n) = b.1.norm f ∧
      ∀ m, W.valuation ((h.expansion f).coeff m) ≤ b.1.norm f := by
  -- Write `f = c g` with `g` of norm one. The coefficients `a m` of `g` lie in `W`, and the one
  -- whose index is the order of the reduction of `g` is a unit.
  classical
  obtain ⟨c, g, unit, rfl⟩ := b.1.exists_eq_smul f
  obtain rfl | c_ne := eq_or_ne c 0
  · exact ⟨D.deg, le_rfl, by simp, by simp⟩
  replace bounded (P) (ne : P ≠ Q) : P.1 g ≤ exp (D P) := by
    simpa [P.valuation_smul c_ne] using bounded P ne
  choose a coeff_eq red_eq using h.exists_residue_eq_coeff_redExpansion
    (fun P ne hP ↦ by simpa [misses P hP] using! bounded P ne) unit.mem
  have leading : W.valuation (a (b.ord g)) = 1 := by
    rw [← W.valuation_eq_one_iff, ← residue_ne_zero_iff_isUnit, red_eq, Branch.ord,
      ← (b.2.isExpansionAlong_expansion b.2.deg_eq_one h.simple).order_map]
    simpa using b.1.red_ne_zero_iff.2 unit
  have size (m) :
      W.valuation ((h.expansion (c • g)).coeff m) = b.1.norm (c • g) * W.valuation (a m) := by
    simp [coeff_eq, algHom_smul, b.1.norm_smul, b.1.norm_eq_one_iff.2 unit]
  -- This order is the degree of the part of `div g` in the disc, which is at most `div g + D`.
  have part : M.divAt (M.point b) g ≤ div K g + D := fun P ↦ by
    by_cases hP : M.sp P = M.point b
    · simp [divAt, hP, misses P hP]
    · simpa [divAt, hP, P.valuation_le_exp_iff unit.ne_zero, neg_le_iff_add_nonneg]
        using bounded P (h.ne_of_sp_ne hP)
  have index : b.ord g ≤ D.deg := by
    simpa [deg_divAt_of_notMem_nodes h.mem_components h.smooth unit] using Divisor.deg_mono part
  exact ⟨b.ord g, index, by rw [size, leading, mul_one],
    fun m ↦ by grw [size, W.valuation_le_one, mul_one]⟩

/-- A function that is regular at all places other than the centre is integral along the component
of `b` if its coefficients of index at most zero lie in `W`. -/
theorem mem_ring_of_mem_affineRing_of_coeff_mem (regular : f ∈ Q.affineRing)
    (polar : ∀ m ≤ 0, (h.expansion f).coeff m ∈ W) : f ∈ b.1.ring :=
  have ⟨n, le, eq, _⟩ := h.exists_le_deg_valuation_coeff_eq_norm (D := 0) (by simp) regular
  b.1.norm_le_one_iff.1 (eq.ge.trans (W.valuation_le_one ⟨_, polar n le⟩))

/-- **Monic functions.** Take a residue disc over the branch `b`, with the coordinate `u` and the
centre `Q`. For each `k ≥ 2 g` some function is integral along the component of `b`, has the
expansion `u ^ (-k) + ⋯` at `Q`, and has no other pole. -/
theorem exists_isMonic (hk : 2 * genus K L ≤ k) : ∃ f ∈ b.1.ring, Q.IsMonic u k f := by
  -- Use the gap criterion with bounds. It asks that in each regular differential `φ du` an
  -- earlier coefficient dominates that of index `k - 1`.
  have du : diff K u ≠ 0 := h.diff_ne_zero
  have earlier (φ) (regular : φ ∈ (divForm (diff K u)).sections) : ∃ n < (k - 1 : ℤ),
      W.valuation ((h.expansion φ).coeff (k - 1)) ≤ W.valuation ((h.expansion φ).coeff n) := by
    -- The largest coefficient has an index at most `deg du = 2 g - 2`.
    obtain ⟨n, le, eq, largest⟩ := h.exists_le_deg_valuation_coeff_eq_norm (D := divForm (diff K u))
      (by simpa using fun _ ↦ h.ordForm_diff) fun P _ ↦ regular P
    rw [deg_divForm du] at le
    exact ⟨n, by omega, (largest _).trans eq.ge⟩
  obtain ⟨f, regular, monic, polar_le⟩ : ∃ f ∈ Q.affineRing, StartsWith (h.expansion f) (-k) 1 ∧
      ∀ m ≤ 0, W.valuation ((h.expansion f).coeff m) ≤ 1 :=
    (Q.isExpansionAlong_expansion ..).exists_startsWith_and_coeff_le W.valuation le_rfl
      (earlier := by simpa [← map_sections_divForm du, Place.expansion_self] using earlier)
  -- The polar part lies in `W`, so `f` is integral.
  have polar_mem (m) (hm : m ≤ 0) : (h.expansion f).coeff m ∈ W :=
    W.mem_of_valuation_le_one _ (polar_le m hm)
  exact ⟨f, h.mem_ring_of_mem_affineRing_of_coeff_mem regular polar_mem,
    (Q.isExpansionAlong_expansion ..).isMonic_iff.2 ⟨regular, monic⟩⟩

/-- If a function `u ^ (-k) + ⋯` without other poles is integral along the component of `b`, then
its reduction has an expansion of the same form in the reduction of the coordinate `u`. -/
theorem startsWith_redExpansion (monic : Q.IsMonic u k f) (integral : f ∈ b.1.ring) :
    StartsWith (h.redExpansion (b.1.red f)) (-k) 1 := by
  -- The Laurent coefficients `w m` of `f` lie in `W` and reduce to those of its reduction.
  choose w generic special using
    h.exists_residue_eq_coeff_redExpansion (fun P ne _ ↦ monic.regular P ne) integral
  obtain ⟨-, start⟩ :=
    (Q.isExpansionAlong_expansion Q.deg_eq_one h.ord_eq_one).isMonic_iff.1 monic
  refine ⟨le_orderTop_iff.2 fun m lt ↦ ?_, ?_⟩
  · rw [← special, show w m = 0 by simpa [← generic] using start.eq_zero m lt, map_zero]
  · rw [← special, show w (-k) = 1 by simpa [← generic] using start.coeff_eq, map_one]

end IsResidueDisc

end Curve.Model
