import Lib.Automorphic.BailyBorel.EtaleLocus
import Lib.Automorphic.FormRing.Generation
import Lib.Derivation.Covariant
import Lib.Derivation.HomogeneousOrder
import Lib.Derivation.Taylor
import Lib.Polynomial.Derivative.Directional
import Lib.PowerSeries.Adic
import Lib.Hermitian.Model.Image
import Lib.Automorphic.FormRing.TowerCone
import Lib.Automorphic.Wronskian.Division

/-!
# Orders of vanishing on a hermitian domain

This file defines the order of vanishing of a holomorphic function at a point `y` of a hermitian
symmetric domain: `D.vanishingIdeal y j` is the `j`-th power of the ideal of the functions that
vanish at `y`. By Hadamard's lemma each of these is a combination of the coordinates of a
Harish-Chandra chart, centred at `y`. So to any order a function is a polynomial in the coordinates
(`Chart.exists_taylor_sub_mem_vanishingIdeal`). Hence, as for polynomials, the `j`-th power consists
of the functions whose Taylor series has no terms of degree less than `j`
(`Chart.vanishingIdeal_eq_comap`), that is, whose derivatives of order less than `j` vanish at `y`.

Composition with a morphism does not lower the order
(`IsMorphism.pullback_mem_vanishingIdeal`), and the translate `F ∣ g` has the same order at `y` as
`F` has at `g y` (`IsRealAut.slashHom_mem_vanishingIdeal`). A function of order at least `j` is
`O(‖x - y‖ ^ j)` near `y` (`vanishesToOrder_of_mem_vanishingIdeal`). These facts are used for
conditions on jets (`New.Period.JetConditions`) and in the determinant method
(`New.Period.Translates.Determinant`).
-/

open Matrix Derivation Asymptotics Topology

namespace HermitianDatum

variable {n n' : ℕ} {D : HermitianDatum n} {F : D.holomorphic} {y : D.domain} {j k : ℕ}

variable (D y) in
/-- The ideal of the holomorphic functions that vanish at `y` to order at least `j`: the `j`-th
power of the ideal of those that vanish at `y`. -/
noncomputable abbrev vanishingIdeal (j : ℕ) : Ideal D.holomorphic :=
  RingHom.ker (evalAtPoint y) ^ j

open SeveralVariables in
/-- **Hadamard's lemma**: `F - F(y)` is a combination of the coordinates centred at `y`, with
holomorphic coefficients. -/
theorem Chart.exists_sum_mul_eq_sub (c : D.Chart) (y : D.domain) (F : D.holomorphic) :
    ∃ G : _ → D.holomorphic, ∑ p, G p * (c.coordinate p - algebraMap ℂ _ (c.coord y p)) =
      F - algebraMap ℂ _ (F.1 y) := by
  -- The coefficients are the means of the derivatives of `F` over the segments from `y`.
  obtain ⟨f, hf, eq⟩ := exists_isHolomorphic_apply_eq F
  have hadamard (x : D.domain) :
      f y + ∑ p, c.secantJet f y x (.succ p) * (c.coord x p - c.coord y p) = f x := by
    simpa [dotProduct, Fin.sum_univ_succ, secantJet] using c.secantJet_dotProduct hf y.2 x.2
  have holomorphic (p) : D.IsHolomorphic (c.secantJet f y · (.succ p)) :=
    ⟨fun hβ => c.analyticOnNhd_secantJet hf (isHolomorphicMap_const y.2) hβ p⟩
  refine ⟨fun p => ⟨_, restrict_mem_holomorphic.2 (holomorphic p)⟩, ?_⟩
  ext x
  simpa [coordinate, restrict, eq] using eq_sub_of_add_eq' (hadamard x)

open MvPolynomial in
/-- **Taylor's formula** at the point `y`: a holomorphic function `F` differs from a polynomial of
total degree at most `m` in the coordinates by a function that vanishes at `y` to order at least
`m + 1`. -/
theorem Chart.exists_taylor_sub_mem_vanishingIdeal (c : D.Chart) (y : D.domain) (F : D.holomorphic)
    (m : ℕ) : ∃ P : MvPolynomial (Fin D.dim) ℂ, P.totalDegree ≤ m ∧
      F - P.aeval c.coordinate ∈ D.vanishingIdeal y (m + 1) := by
  induction m generalizing F with
  | zero => exact ⟨C (F.1 y), by simp, by simp⟩
  | succ m ih =>
    -- By Hadamard's lemma `F = F(y) + ∑ G_p t_p`, where `t = z - z(y)`. Expand the `G_p`.
    let t (p) := c.coordinate p - algebraMap ℂ _ (c.coord y p)
    obtain ⟨G, hadamard : ∑ p, G p * t p = _⟩ := c.exists_sum_mul_eq_sub y F
    choose P degree remainder using fun p ↦ ih (G p)
    refine ⟨C (F.1 y) + ∑ p, P p * (X p - C (c.coord y p)), ?_, ?_⟩
    · refine (totalDegree_add ..).trans (max_le (by simp) (totalDegree_finsetSum_le fun p _ ↦ ?_))
      grw [totalDegree_mul, totalDegree_sub_C_le, totalDegree_X, degree]
    · have sum : ∑ p, (G p - (P p).aeval c.coordinate) * t p ∈ D.vanishingIdeal y (m + 1 + 1) :=
        sum_mem fun p _ ↦ Ideal.mul_mem_mul (remainder p) (by simp [t, coordinate])
      simpa [sub_mul, hadamard, sub_sub] using sum

open MvPowerSeries in
/-- A function vanishes at `y` to order at least `j` if and only if its Taylor series at `y` in the
chart `c` lies in the `j`-th power of the ideal of the variables. -/
theorem Chart.vanishingIdeal_eq_comap (c : D.Chart) (y : D.domain) : D.vanishingIdeal y j =
    (idealOfVars _ ℂ ^ j).comap (c.isCommuting_derivation.taylorHom (evalAtPoint y)) := by
  -- The Taylor series `T` is a ring homomorphism, so it does not lower the order.
  let T := c.isCommuting_derivation.taylorHom (evalAtPoint y)
  have keeps {F} (hF : F ∈ D.vanishingIdeal y j) : T F ∈ idealOfVars _ ℂ ^ j :=
    Ideal.map_mem_pow (f := T.toRingHom) (fun _ ↦ by simp [T, constantCoeff_taylor]) hF
  refine Ideal.ext fun F ↦ ⟨keeps, fun hF ↦ ?_⟩
  -- For the converse, Taylor's formula replaces `F` by a polynomial `P` in the coordinates.
  obtain ⟨P, -, remainder⟩ := c.exists_taylor_sub_mem_vanishingIdeal y F j
  replace remainder := Ideal.pow_le_pow_right j.le_succ remainder
  have coordinate (q) : T (c.coordinate q) = C (c.coord y q) + X q :=
    c.isCommuting_derivation.taylor_eq_C_add_X _ (by simp [c.derivation_coordinate, eq_comm])
  have series (P : MvPolynomial _ ℂ) : T (P.aeval c.coordinate) = P.taylor (c.coord y) := by
    rw [MvPolynomial.comp_aeval_apply, funext coordinate, aeval_C_add_X]
  have multiplicity : P ∈ RingHom.ker (MvPolynomial.eval (c.coord y)) ^ j := by
    simpa [P.mem_ker_eval_pow_iff, series, mem_idealOfVars_pow_iff] using
      sub_mem (hF : T F ∈ _) (keeps remainder)
  have point : RingHom.ker (MvPolynomial.eval (c.coord y)) ≤
      (RingHom.ker (evalAtPoint y)).comap (MvPolynomial.aeval c.coordinate).toRingHom :=
    fun _ zero ↦ (MvPolynomial.comp_aeval_apply ..).trans zero
  simpa using add_mem remainder (Ideal.map_mem_pow point multiplicity)

open MvPowerSeries in
/-- If a function and all its iterated partial derivatives of order at most `j` in the chart `c`
vanish at `y`, then it vanishes at `y` to order at least `j + 1`. Here `differentialSquare` keeps
the elements of an ideal whose first derivatives also lie in it; it is applied `j` times to the
ideal of the functions that vanish at `y`. -/
theorem Chart.iterate_differentialSquare_le_vanishingIdeal (c : D.Chart) :
    (differentialSquare (.range c.derivation))^[j] (RingHom.ker (evalAtPoint y)) ≤
      D.vanishingIdeal y (j + 1) := by
  induction j with
  | zero => exact (pow_one _).ge
  | succ j ih =>
    -- The series of `F` has no constant term, and its derivatives are the series of the `∂ F`.
    rw [Function.iterate_succ_apply']
    intro F ⟨mem, derivatives⟩
    have value : evalAtPoint y F = 0 := Ideal.pow_le_self j.succ_ne_zero (ih mem)
    have order (q) : c.derivation q F ∈ D.vanishingIdeal y (j + 1) := ih (derivatives _ ⟨q, rfl⟩)
    rw [c.vanishingIdeal_eq_comap] at order ⊢
    rw [Ideal.mem_comap, mem_idealOfVars_pow_succ_iff_pderiv_mem]
    simpa [constantCoeff_taylor, c.isCommuting_derivation.pderiv_taylor] using ⟨value, order⟩

open MvPowerSeries in
/-- A function vanishes at `y` to order at least `j` if and only if its partial derivatives `∂ ^ a`
in the chart `c` vanish at `y` for all multi-indices `a` of degree less than `j`. -/
theorem Chart.mem_vanishingIdeal_iff (c : D.Chart) : F ∈ D.vanishingIdeal y j ↔
    ∀ a, a.degree < j → evalAtPoint y (multiIterate c.derivation a F) = 0 := by
  -- The Taylor coefficients are these values divided by factorials.
  rw [c.vanishingIdeal_eq_comap, Ideal.mem_comap, mem_idealOfVars_pow_iff]
  simp [coeff_taylor, Nat.factorial_ne_zero, Finset.prod_eq_zero_iff]

/-- If `F` vanishes to order at least `j` at `α y`, then `F ∘ α` vanishes to order at least `j` at
`y`. -/
theorem IsMorphism.pullback_mem_vanishingIdeal {D' : HermitianDatum n'}
    {α : Matrix (Fin n') (Fin n) ℝ} (hα : D.IsMorphism D' α)
    {F : D'.holomorphic} {x : D'.domain} (eq : α *ᵥ y = x) (hF : F ∈ D'.vanishingIdeal x j) :
    hα.pullback F ∈ D.vanishingIdeal y j := by
  obtain rfl : hα.onDomain y = x := Subtype.ext eq
  exact Ideal.map_mem_pow (f := hα.pullback.toRingHom) (fun _ zero => zero) hF

/-- The translate `F ∣ g`, in any weight, vanishes to order at least `j` at `y` if and only if `F`
does so at `g y`. -/
theorem IsRealAut.slashHom_mem_vanishingIdeal {g : Matrix (Fin n) (Fin n) ℝ} (hg : D.IsRealAut g) :
    hg.slashHom k F ∈ D.vanishingIdeal y j ↔ F ∈ D.vanishingIdeal (hg.onDomain y) j := by
  -- A translate is a multiple of a pullback, and `F` is a translate of its translate.
  have keeps {g F} {x y : D.domain} (hg : D.IsRealAut g) (eq : g *ᵥ y = x)
      (hF : F ∈ D.vanishingIdeal x j) :
      hg.slashHom k F ∈ D.vanishingIdeal y j :=
    Ideal.mul_mem_left _ _ (hg.pullback_mem_vanishingIdeal eq hF)
  refine ⟨fun order => ?_, keeps hg rfl⟩
  simpa [slashHom_slashHom, hg.mul_inv_cancel] using
    keeps (y := hg.onDomain y) hg.inv (by simp [hg.inv_mul_cancel]) order

/-- Let the holomorphic function `F` vanish at `y` to order at least `j`, and let `f` extend `F`
from the domain to the real Lie algebra that contains it. Then `f` is `O(‖x - y‖ ^ j)` as `x` tends
to `y` in the domain, for the norm of the Lie algebra. -/
theorem vanishesToOrder_of_mem_vanishingIdeal {f} (hF : F ∈ D.vanishingIdeal y j)
    (values : D.restrict f = F) : VanishesToOrder f y.1 j (𝓝[D.domain] y.1) := by
  -- A holomorphic function is differentiable, so it is bounded near `y`, and is `O(‖x - y‖)` if it
  -- is zero at `y`. Multiply these bounds.
  have linear (G : D.holomorphic) : (G.1 · - G.1 y) =O[𝓝 y] fun x ↦ ‖x.1 - y.1‖ := by
    obtain ⟨g, hg, eq⟩ := exists_isHolomorphic_apply_eq G
    simpa [nhdsWithin_eq_map_subtype_coe y.2, Function.comp_def, eq] using
      (hg.differentiableOn y y.2).isBigO_sub.norm_right
  suffices order : F.1 =O[𝓝 y] fun x ↦ ‖x.1 - y.1‖ ^ j by
    rw [← values] at order
    rwa [VanishesToOrder, nhdsWithin_eq_map_subtype_coe y.2, isBigO_map]
  clear values
  -- `F` is a sum of products of one function and `j` functions that are zero at `y`.
  induction hF using Submodule.pow_induction_on_left' with
  | algebraMap G => simpa using (G.2.continuous.tendsto y).isBigO_one ℝ
  | add _ _ _ _ _ left right => exact left.add right
  | mem_mul H zero _ _ _ order =>
    simpa [show H.1 y = 0 from zero, pow_succ'] using! (linear H).mul order

end HermitianDatum
