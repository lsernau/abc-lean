import Lib.Berkovich.Curve
import Lib.Curve.LowGenus.Fermat
import Lib.Curve.VectorField.Basic
import Lib.StableReduction.Models.Degree
import New.Corollaries.FourTerm.FermatSeptic.Fontaine
import Lib.Valuation.Derivation.Coordinates

/-!
# Two derivatives on a curve of genus at most one over a 2-adic field

This file collects all that the later files use about a curve of genus at most one on `∑ xᵢ⁷ = 0`
with no constant ratio `xᵢ / xⱼ` (`CurveWithTwoDerivatives`); `FermatSeptic.Main` shows that no
curve has these properties. Let `K` be `ℚ̄` with a 2-adic norm, `F` the function field and `L` its
algebraic closure. A *point* `v` is a `K`-embedding of `L` into a complete, algebraically closed,
ultrametric field `Ω` that has the norms of `K` and an element `z` at which polynomials over `K`
take their Gauss norm (`HasGaussPoint`). For `F = K(s)` and `v s = z`, the functions with
`|v g| ≤ 1` form the Gauss valuation ring, a *Gauss point* of `s`, whose residue field is that of
the reduced line. A place such as `s = 0` is no point. Main result
(`nonempty_curveWithTwoDerivatives`):

1. `F` has a vector field `D ≠ 0` without poles.
2. The derivative from Fontaine's ring (`T` in the file `Fontaine` and below) gives at each `v` a
   function `δ` on `Ω` (`IsArithmeticDeriv`).
3. An expression linear in `δ log` that vanishes when `D` is put for `δ`, such as the area `η` of
   `D x` and `δ x`, is an analytic function on the curve without poles where its coefficients have
   none. Precisely, on a set `A` of points on which a nonconstant function is bounded, a relation
   `∑ αᵢ D gᵢ / gᵢ = 0` of four terms with bounded `αᵢ` holds for `δ` up to a uniform limit of
   bounded elements of `L` (`analyticOn`). It is enough to test this in each local ring of the ring
   of bounded functions, which contains the ring of a place. Take `μ` such that `δ - μ D` kills a
   uniformiser. Modulo such limits `δ - μ D` is a derivation; it kills the constants, which are
   algebraic numbers, and so is zero.
4. The reduction does not map onto the Fermat curve: each nonconstant `ξ` is a unit at some point
   where `a + ξ⁷ + υ⁷ ≡ 0` has no solution with `a ∈ K`, `|a| = 1` and `υ ∈ F`. Indeed some Gauss
   point of `ξ` has a residue field of genus at most one, and the Fermat curve has genus 15.
   `PlaneNonzero` uses this.
-/

open Berkovich Curve Filter FunctionField IsUltrametricDist TwoAdic
open NormedField (unitBall)

noncomputable section

namespace FermatSeptic

section Solution

open scoped algebraMap

variable {K Ω F : Type*} [NontriviallyNormedField K] [NormedField Ω] [NormedAlgebra K Ω] [Field F]
  [Algebra K F] [IsUltrametricDist Ω]

/-- The algebraic closure of the function field. -/
local notation "L" => AlgebraicClosure F

/-- The algebraic closure of a function field has transcendence degree one, as the results on points
of a curve (`Berkovich.Point`) ask. -/
instance [IsFunctionField K F] : Fact (Algebra.trdeg K L = 1) :=
  ⟨(Algebra.trdeg_eq_of_isAlgebraic _ F _).trans (IsFunctionField.trdeg_eq K F)⟩

/-- The function `ξ` *avoids the Fermat curve* at the point `v`: it is a unit at `v`, and
`a + ξ⁷ + υ⁷ ≡ 0` modulo the maximal ideal at `v` has no solution with a constant unit `a` and
`υ` in `F`. So the residue of `ξ` is not a coordinate of a point of a Fermat curve of degree
seven over the residue field of `F`. The example is a Gauss point of `ξ` with residue field
of characteristic two and genus at most one (`exists_avoidsFermatCurve`). Such a point excludes that
the plane coefficients `Eₖ` are small against the forms `Hₖ` (file `PlaneNonzero`). -/
structure AvoidsFermatCurve (ξ : F) (v : Point K Ω L) : Prop where
  /-- `ξ` is a unit at `v`. -/
  norm_eq : ‖v ξ‖ = 1
  /-- No sum `a + ξ⁷ + υ⁷` with `|a| = 1` and `υ` in `F` lies in the maximal ideal at `v`. -/
  one_le : ∀ a : K, ‖a‖ = 1 → ∀ υ : F, 1 ≤ ‖v (algebraMap K F a + ξ ^ 7 + υ ^ 7 : F)‖

variable (K Ω F) in
/-- A *curve with two derivatives*: a curve on the surface `∑ xᵢ⁷ = 0`, with the function field
`F`, along which no ratio of coordinates is constant, with a regular vector field `D` and an
arithmetic derivative `δ` at each point `v : L → Ω` of the algebraic closure `L` of `F`.
Only `D` is a derivation; `δ` is additive up to errors. The two play the parts of the first and
second derivative in a Wronskian argument, after Ahlfors and Schwarz: locally `δ` is a multiple of
`D` plus something bounded, so the area that `D x` and `δ x` span has no poles. A curve of genus at
most one gives such a structure (`nonempty_curveWithTwoDerivatives`), and for `K`, `Ω` and `F` as
in the head of this file none exists
(`nonempty_constantPlane`, `ConstantPlane.false`). -/
structure CurveWithTwoDerivatives where
  /-- The homogeneous coordinates of the generic point of the curve. -/
  x : Fin 4 → F
  /-- The curve lies on the surface. -/
  sum_pow : ∑ i, x i ^ 7 = 0
  /-- The regular vector field. -/
  D : Derivation K F F
  /-- No ratio of two different coordinates is constant along `D`. -/
  deriv_div_ne_zero : ∀ i j, i ≠ j → D (x i / x j) ≠ 0
  /-- Regularity of `D`: if `g` is bounded on a set of points, so is `D g`. -/
  deriv_mem_boundedRing : ∀ A : Set (Point K Ω L), ∀ g : F, ↑g ∈ boundedRing A →
    ↑(D g) ∈ boundedRing A
  /-- The arithmetic derivative at each point, as a function on `Ω`. -/
  δ : Point K Ω L → Ω → Ω
  /-- The error in the sum rule for `δ` is, up to smaller terms, a square root. -/
  isArithmeticDeriv : ∀ v, IsArithmeticDeriv (δ v)
  /-- Let some nonconstant function `z` be bounded on the set `A` of points. A linear relation among
  four `D g / g` with bounded coefficients holds for the `δ g / g` up to a uniform limit of bounded
  elements of `L` on `A` (`analyticOn`). -/
  sum_mem_analyticOn : ∀ A z, D z ≠ 0 → ↑z ∈ boundedRing A → ∀ α g : Fin 4 → F,
    (∀ i, ↑(α i) ∈ boundedRing A) → ∑ i, α i * (D (g i) / g i) = 0 →
      (fun v ↦ ∑ i, v (α i) * (δ v (v (g i)) / v (g i))) ∈ analyticOn A
  /-- Each function that is not constant along `D` avoids the Fermat curve at some point. -/
  exists_avoidsFermatCurve : ∀ ⦃ξ⦄, D ξ ≠ 0 → ∃ v : Point K Ω L, AvoidsFermatCurve ξ v

end Solution

variable {K F Ω : Type} [NontriviallyNormedField K] [NormedField Ω] [NormedAlgebra K Ω] [CharZero K]
  [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] [Field F] [Algebra K F] [IsFunctionField K F]

/-- The algebraic closure of the function field. -/
local notation "L" => AlgebraicClosure F

/-! ### The residue fields -/

section Residue

open IsLocalRing
open scoped algebraMap

omit [CharZero K] [Algebra.IsAlgebraic ℚ K]

variable [IsUltrametricDist K] {ξ : F}

/-- Let `|2| < 1` and let `V` be a Gauss point of `ξ` (the residue of `ξ` is transcendental) whose
residue field has genus at most one. Then no sum `a + ξ⁷ + υ⁷` with a constant unit `a` lies in the
maximal ideal of `V`. -/
theorem one_le_valuation_fermat [Fact (‖(2 : K)‖ < 1)] {V : ConstantReduction (unitBall K) F}
    (genus_le : V.genus ≤ 1) (gauss : V.IsGauss ξ) {a : unitBall K} (unit : ‖a.1‖ = 1) (υ : F) :
    1 ≤ V.ring.valuation (algebraMap _ F a + ξ ^ 7 + υ ^ 7) := by
  -- Otherwise the residues of `ξ` and `υ` form a nonconstant point of a Fermat curve. Its degree
  -- seven is prime to the residue characteristic two.
  by_contra! small
  lift ξ to V.ring using gauss.mem_ring
  have seventh : υ ^ 7 ∈ V.ring := (add_mem_cancel_left (algebraMap _ V.ring a + ξ ^ 7).2).1
    (V.ring.mem_of_valuation_le_one _ small.le)
  lift υ to V.ring using (V.ring.pow_mem_iff (by simp)).1 seventh
  have sum_eq : residue _ (algebraMap _ V.ring a + ξ ^ 7 + υ ^ 7) = 0 :=
    (residue_eq_zero_iff _).2 ((V.ring.valuation_lt_one_iff _).2 small)
  have on_curve : V.red ξ ^ 7 + V.red υ ^ 7 = algebraMap _ _ (-residue _ a) := by
    simpa [V.red_of_mem, eq_neg_iff_add_eq_zero, add_rotate] using! sum_eq
  have ne : -residue _ a ≠ 0 := neg_ne_zero.2 ((NormedField.residue_ne_zero_iff a).2 unit)
  exact gauss (isAlgebraic_of_fermat genus_le (by norm_num) (by grind) ne on_curve)

/-- If `|2| < 1`, a nonconstant function `ξ` on a curve of genus at most one avoids the Fermat curve
at some point: it is a unit there, and `|a + ξ⁷ + υ⁷| ≥ 1` for all `|a| = 1` and all `υ` in `F`. -/
theorem exists_avoidsFermatCurve [CharZero K] [IsUltrametricDist Ω] [IsAlgClosed Ω]
    [HasGaussPoint K Ω] [two_lt : Fact (‖(2 : Ω)‖ < 1)] (genus_le : genus K F ≤ 1)
    (hξ : Transcendental K ξ) :
    ∃ v : Point K Ω L, AvoidsFermatCurve ξ v := by
  -- Some Gauss point `V` of `ξ` has genus at most one. Take a point `v` with the ring of `V`.
  obtain ⟨M, cut⟩ := exists_model_isNormalizationAlong (unitBall K) hξ
  obtain ⟨V, hV, low⟩ : ∃ V ∈ M.components, (V.genus - 1 : ℤ) ≤ 0 :=
    Finset.exists_le_of_sum_le M.components_nonempty (M.sum_genus_sub_one_le.trans (by simpa))
  replace low : V.genus ≤ 1 := by omega
  have gauss : V.IsGauss ξ := cut.mem_components_iff.1 hV
  obtain ⟨v, ring_eq⟩ : ∃ v : Point K Ω L, v.ring F = V.ring := exists_ring_eq V
  have one_le {g : F} (le : 1 ≤ V.ring.valuation g) : 1 ≤ ‖v g‖ := by
    rwa [← not_lt, ← Point.valuation_lt_one_iff, ring_eq, not_lt]
  have norm_eq : ‖v ξ‖ = 1 :=
    le_antisymm (ring_eq.ge gauss.mem_ring) (one_le (gauss.isUnitIn.valuation_eq_one subset_rfl).ge)
  have : Fact (‖(2 : K)‖ < 1) := ⟨by simpa [← norm_algebraMap' Ω, map_ofNat] using two_lt.out⟩
  exact ⟨v, norm_eq, fun a unit υ ↦
    one_le (one_le_valuation_fermat low gauss (a := ⟨a, unit.le⟩) unit υ)⟩

end Residue

/-! ### The arithmetic derivative modulo a vector field -/

section Place

/-- On a curve over `ℚ̄` an approximate derivation is a multiple of any nonzero vector field, in
logarithmic form. Let
`δ` act on sequences `x = (x₀, √x₀, …)` in `L` (`x₀ = head x`) as a derivation modulo a module `M`
over a subring `B` of `L` that contains the ring of a place `P` of `F`, and let `D ≠ 0` be a
derivation of `F`. Then for some `μ` one has `δ x / x₀ ≡ μ D x₀ / x₀` modulo `M` whenever `x₀` lies
in `F`. -/
theorem exists_logDeriv_smodEq {W S : Type*} [AddCommGroup W] [Module L W] [SetLike S L]
    [SubringClass S L] {δ : Perfection L 2 → W} {B : S} {M : Submodule B W}
    (hδ : IsDerivationModulo δ M) {P : Place K F} (bounded : ∀ g : P.ring, algebraMap F L g ∈ B)
    {D : Derivation K F F} (hD : D ≠ 0) :
    ∃ μ : W, ∀ g x, head x = algebraMap F L g →
      (head x)⁻¹ • δ x ≡ algebraMap F L (D g / g) • μ [SMOD M] := by
  -- Let `u` be a uniformiser at `P`.
  set ι := algebraMap F L
  let u : P.ring := ⟨P.uniformizer, P.uniformizer_mem_ring⟩
  have ord_u : P.ord u = 1 := P.ord_uniformizer
  have u_ne : u.1 ≠ 0 := P.uniformizer_ne_zero
  have deriv_ne : D u ≠ 0 := fun zero ↦ by
    obtain ⟨a, constant⟩ := mem_range_of_derivation_eq_zero hD zero
    simp [← constant] at ord_u
  -- Extend `D` to `L`, and choose `μ` so that `d = δ - μ D` vanishes on roots `r` of `u`. It has
  -- the same errors as `δ`.
  obtain ⟨D', extends_D⟩ : ∃ D' : Derivation K L L, ∀ g, D' (ι g) = ι (D g) :=
    D.exists_extension_algHom (IsScalarTower.toAlgHom K F L)
  obtain ⟨r, hr⟩ := head_surjective (ι u)
  let μ := (ι (D u))⁻¹ • δ r
  let d (x) := δ x - D' (head x) • μ
  have kills : d r = 0 := by simp [d, μ, hr, extends_D, deriv_ne]
  have hd : IsDerivationModulo d M := by
    refine ⟨fun x y ↦ ?_, fun w x y hx hy sum ↦ ?_⟩
    · simp only [d, hδ.leibniz, map_mul, D'.leibniz]
      module
    · convert hδ.error_mem hx hy sum using 1
      simp only [d, sum, map_add]
      module
  -- Modulo `M` we have a derivation `d'`. It vanishes on the constants, which are algebraic
  -- numbers, and on `u`, whose differential generates. So it vanishes on the ring of `P`.
  have vanish (a : P.ring) {x} (hx : head x = ι a) : d x ∈ M := by
    obtain ⟨d', hd'⟩ := hd.exists_derivation
    let φ : P.ring →+* B := (ι.comp P.ring.subtype).codRestrict _ bounded
    have kills_u : d' (φ u) = 0 := by rw [hd' _ r hr, kills, map_zero]
    have kills_const (c : K) : d' (φ (algebraMap K _ c)) = 0 :=
      d'.apply_ringHom_eq_zero (φ.comp (algebraMap K _)) c
    have zero : d' (φ a) ∈ (⊥ : AddSubgroup _) :=
      d'.map_mem_of_span_eq_top (P.span_D_eq_top ord_u) φ (by simp) kills_const (fun _ ↦ kills_u) a
    simpa [hd' (φ a) x hx] using zero
  -- So `d x / x₀` lies in `M` if `x₀` is a unit, and a factor `r` does not change it.
  have shift (x) : (head (r * x))⁻¹ • d (r * x) = (head x)⁻¹ • d x := by
    simp [hd.leibniz r, kills, hr, smul_smul, u_ne]
  refine ⟨μ, fun g x hx ↦ SModEq.sub_mem.2 ?_⟩
  obtain rfl | hg := eq_or_ne g 0
  · simp [hx]
  suffices (head x)⁻¹ • d x ∈ M by
    simpa [d, hx, extends_D, smul_sub, smul_smul, div_eq_inv_mul] using this
  induction ord : P.ord g using Int.induction_on generalizing g x with
  | zero =>
    have inv : (head x)⁻¹ ∈ B := by
      simpa [hx] using bounded ⟨g⁻¹, P.valuation_le_one_iff.2 (by simp [ord])⟩
    exact M.smul_mem ⟨_, inv⟩ (vanish ⟨g, P.valuation_le_one_iff.2 ord.ge⟩ hx)
  | succ n ih =>
    obtain ⟨x, rfl⟩ : r ∣ x := (isUnit_of_head_ne_zero (by simp [hr, u_ne])).dvd
    rw [shift]
    exact ih _ x (by simp [← hx, hr, u_ne]) (div_ne_zero hg u_ne)
      (by simp [P.1.ord_div hg u_ne, ord, ord_u])
  | pred n ih =>
    rw [← shift]
    exact ih _ _ (by simp [hx, hr]) (mul_ne_zero u_ne hg)
      (by simp [P.1.ord_mul u_ne hg, ord, ord_u])

/-- On an affine curve over `ℚ̄` an approximate derivation keeps the relations among logarithmic
derivatives.
Let the `K`-subalgebra `B ⊆ L` be integrally closed in `L` and contain a nonconstant function `z`,
let `δ` be a derivation modulo a module `M` over `B`, and let `D ≠ 0` be a derivation of `F`. If
`∑ αᵢ D gᵢ / gᵢ = 0` with `αᵢ, gᵢ ∈ F` and `αᵢ ∈ B`, then `∑ αᵢ δ xᵢ / gᵢ ∈ M` for systems of roots
`xᵢ = (gᵢ, √gᵢ, …)`. -/
theorem sum_logDeriv_mem {W : Type*} [AddCommGroup W] [Module L W] {δ : Perfection L 2 → W}
    {B : Subalgebra K L} [IsIntegrallyClosedIn B L] {M : Submodule B W}
    (hδ : IsDerivationModulo δ M) {z : L} (mem : z ∈ B) (hz : Transcendental K z)
    {D : Derivation K F F} (hD : D ≠ 0) {ι : Type*} [Fintype ι] {α g : ι → F}
    (hα : ∀ i, algebraMap F L (α i) ∈ B) (relation : ∑ i, α i * (D (g i) / g i) = 0)
    {x : ι → Perfection L 2} (hx : ∀ i, head (x i) = algebraMap F L (g i)) :
    ∑ i, algebraMap F L (α i) • (head (x i))⁻¹ • δ (x i) ∈ M := by
  -- Test this over the local ring of `B` at a valuation ring `U`.
  refine mem_of_forall_mem_span_localAt fun U above ↦ ?_
  have locally : IsDerivationModulo δ (Submodule.span (localAt B U) (M : Set W)) :=
    hδ.of_fraction Submodule.subset_span fun _ ⟨s, hs, unit, cleared⟩ ↦
      ⟨s, hs, isUnitIn_localAt_of_valuation_eq_one (le_localAt B U hs) unit, cleared⟩
  -- On a normal curve this local ring is `U`. So it contains the ring of a place `P`.
  have dim : Algebra.trdeg K L = 1 := Fact.out
  have eq : (localAt B U : Set L) = U :=
    (dominates_localAt above).coe_eq_of_transcendental dim.le (le_localAt B U mem) hz
  have constants : U.IsOver K := fun a ↦ above (algebraMap_mem B a)
  obtain ⟨P, le⟩ := exists_place_ring_le_valuationSubring _ (constants.comap F)
  obtain ⟨μ, hμ⟩ := exists_logDeriv_smodEq locally (fun g : P.ring ↦ eq.ge (le g.2)) hD
  -- Modulo this span each `δ xᵢ / gᵢ` is `μ D gᵢ / gᵢ`. The sum of these is zero by the relation.
  have close : ∑ i, algebraMap F L (α i) • (head (x i))⁻¹ • δ (x i) ≡
      ∑ i, algebraMap F L (α i) • algebraMap F L (D (g i) / g i) • μ
      [SMOD Submodule.span (localAt B U) (M : Set W)] :=
    .sum fun i _ ↦ (hμ _ _ (hx i)).smul (⟨_, le_localAt B U (hα i)⟩ : localAt B U)
  have zero : ∑ i, algebraMap F L (α i) • algebraMap F L (D (g i) / g i) • μ = 0 := by
    simp only [smul_smul, ← map_mul, ← Finset.sum_smul, ← map_sum, relation, map_zero, zero_smul]
  rwa [zero, SModEq.zero] at close

variable [IsUltrametricDist Ω] {A : Set (Point K Ω (AlgebraicClosure F))}

omit [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] [IsFunctionField K F] in
/-- On a curve the errors of the sum rule are limits of functions. Let `A` be a set of points and
`t = (2, √2, …)` in `L`. At each point `v` let `T v` obey Leibniz's rule and the sum rule up to
errors in the unit ball of `Ω` (`IsDerivationModulo`), and take the value of `t` to one, as
the derivative of `exists_isDerivationModulo` does. For a sequence `x = (x₀, √x₀, …)` in `L`
let `d x` be the map `v ↦ T v (v x)`. Then `d` is a derivation modulo `analyticOn A`, a module over
the ring of the functions bounded on `A`: for such functions the errors are uniform limits of such
functions. -/
theorem isDerivationModulo_analyticOn [two_lt : Fact (‖(2 : Ω)‖ < 1)] {t : Perfection L 2}
    {T : Point K Ω L → Perfection Ω 2 → Ω}
    (δ : ∀ v, IsDerivationModulo (T v) (1 : Submodule (unitBall Ω) Ω)) (ht : head t = 2)
    (one : ∀ v, T v (mapPerfection v t) = 1) :
    IsDerivationModulo (fun x v ↦ T v (mapPerfection v x)) (analyticOn A).toSubmodule := by
  -- For integral functions the errors are within `|2|ᵏ` of integral functions, for each `k`.
  have : CharZero L := Algebra.charZero_of_charZero K L
  set d := fun x (v : Point K Ω L) ↦ T v (mapPerfection v x)
  let N (k : ℕ) := nearIntegralRing A (‖(2 : Ω)‖₊ ^ k)
  have precise (k) : IsDerivationModulo d (N k) := by
    induction k with
    | zero =>
      -- At each point the error is a number `c` of norm at most one.
      refine ⟨fun x y ↦ funext fun v ↦ by simp [d, (δ v).leibniz],
        fun w x y hx hy sum ↦ ⟨0, fun v hv ↦ ?_⟩⟩
      obtain ⟨⟨c, le : ‖c‖ ≤ 1⟩, eq⟩ : ∃ c : unitBall Ω, c = (d w - d x - d y) v :=
        Submodule.mem_one.1 <| (δ v).error_mem (mem_integralRing.1 hx v hv)
          (mem_integralRing.1 hy v hv) (by simp [sum])
      rw [← eq]
      simpa
    | succ k ih =>
      -- By the sum rule the error is `e d t + 2 ω`, where `d t = 1` and `ω` is within `|2|ᵏ` of
      -- some `g`. So it is within `|2|ᵏ⁺¹` of `e + 2 g`.
      refine ⟨ih.leibniz, fun w x y hx hy sum ↦ ?_⟩
      obtain ⟨e, -, -, ω, ⟨g, near⟩, eq : d w - d x - d y = e • d t + 2 • ω⟩ :=
        ih.exists_sub_sub_eq ht hx hy sum
      refine eq ▸ ⟨e + 2 • g, fun v hv ↦ ?_⟩
      calc ‖v (e + 2 • g) - (v e * d t v + 2 • ω v)‖
          = ‖(2 : Ω)‖ * ‖v g - ω v‖ := by simp [d, one, ← mul_sub, map_ofNat]
        _ ≤ _ := by grw [near v hv, pow_succ', NNReal.coe_mul, coe_nnNorm]
  -- So they lie in all `N k`, and are uniform limits of integral functions.
  have all : IsDerivationModulo d (⨅ k : ℕ, N k) := ⟨(precise 0).leibniz,
    fun w x y hx hy sum ↦ (Submodule.mem_iInf N).2 (precise · |>.error_mem hx hy sum)⟩
  have limit (ε) (mem : ε ∈ ⨅ k : ℕ, N k) : ε ∈ analyticOn A := mem_analyticOn.2 fun r pos ↦ by
    obtain ⟨k, lt⟩ : ∃ k : ℕ, ‖(2 : Ω)‖ ^ k < r := exists_pow_lt_of_lt_one pos two_lt.out
    obtain ⟨g, near⟩ := (Submodule.mem_iInf N).1 mem k
    exact ⟨g, mem_boundedRing.2 ⟨1, mem_integralRing.1 g.2⟩, fun v hv ↦ (near v hv).trans_lt lt⟩
  -- A bounded function is an integral one divided by a small constant `c⁻¹`.
  have fraction (a) (ha : a ∈ boundedRing A) :
      ∃ s ∈ integralRing A, IsUnitIn (boundedRing A) s ∧ s * a ∈ integralRing A := by
    obtain ⟨c, large, y, hy, rfl⟩ := exists_smul_eq_of_bounded ha
    have ne : c ≠ 0 := norm_pos_iff.1 (one_pos.trans large)
    exact ⟨algebraMap K L c⁻¹, mem_integralRing.2 (by simp [inv_le_one_of_one_le₀ large.le]),
      by simp [IsUnitIn, ne, ← map_inv₀], by simpa [Algebra.smul_def, ne]⟩
  exact all.of_fraction limit fraction

end Place

/-! ### Curves of genus at most one -/

open scoped algebraMap in
/-- **Existence of the two derivatives.** Let `K` be algebraically closed and algebraic over `ℚ`,
`|2| < 1`, and let `F / K` be a function field of genus at most one with a solution of `∑ xᵢ⁷ = 0`
in which no ratio `xᵢ / xⱼ`, `i ≠ j`, is constant. Let the points have their values in a complete,
algebraically closed, ultrametric field `Ω` over `K` with a Gauss point. Then there is a curve on
this surface with a vector field `D` without poles and, at each point, a 2-adic derivative `δ` such
that `δ log` keeps the four-term relations among the `D log` up to limits of bounded functions
(`CurveWithTwoDerivatives`). This reduces the theorem on such curves to
`nonempty_constantPlane` and `ConstantPlane.false`. -/
theorem nonempty_curveWithTwoDerivatives [IsUltrametricDist K] [IsAlgClosed Ω] [IsUltrametricDist Ω]
    [CompleteSpace Ω] [Fact (‖(2 : Ω)‖ < 1)] [HasGaussPoint K Ω] (genus_le : genus K F ≤ 1)
    {x : Fin 4 → F} (sum_eq : ∑ i, x i ^ 7 = 0)
    (ne : ∀ i j, i ≠ j → ∀ a, algebraMap K F a ≠ x i / x j) :
    Nonempty (CurveWithTwoDerivatives K Ω F) := by
  -- Take a regular vector field `D`.
  obtain ⟨D, hD, regular⟩ :
      ∃ D : Derivation K F F, D ≠ 0 ∧ ∀ P : Place K F, Set.MapsTo D P.ring P.ring :=
    exists_regular_derivation_of_genus_le_one genus_le
  have : CharZero Ω := Algebra.charZero_of_charZero K Ω
  -- Choose systems of roots `r g` in `L`, and at each point `v` an arithmetic derivative `T v` for
  -- the value of `r 2`.
  obtain ⟨r, hr⟩ : ∃ r : L → Perfection L 2, ∀ g, head (r g) = g := head_surjective.hasRightInverse
  have two (v : Point K Ω L) : head (mapPerfection v (r 2)) = 2 := by simp [hr, map_ofNat]
  choose T hT one using fun v ↦ exists_isDerivationModulo (two v)
  -- Choose roots `ρ v a` of each `a` in `Ω`, taking the value of `r g` if `a = v g`.
  have roots (v : Point K Ω L) (a : Ω) :
      ∃ x, head x = a ∧ ∀ g, v g = a → x = mapPerfection v (r g) := by
    obtain ⟨g, rfl⟩ | notMem := em (∃ g, v g = a)
    · exact ⟨mapPerfection v (r g), by simp [hr], fun _ eq ↦ by rw [v.injective eq]⟩
    · simpa [not_exists.1 notMem] using head_surjective a
  choose ρ hρ ρ_eq using roots
  have transcendental {ξ} (hξ : D ξ ≠ 0) : Transcendental K ξ :=
    IsAlgClosed.transcendental_iff_notMem_range.2 fun ⟨a, eq⟩ ↦ hξ (by simp [← eq])
  refine ⟨{
    x, D
    sum_pow := sum_eq
    deriv_div_ne_zero i j hij zero := (mem_range_of_derivation_eq_zero hD zero).elim (ne i j hij)
    deriv_mem_boundedRing A g bounded := ?_
    δ v a := T v (ρ v a)
    isArithmeticDeriv v := (hT v).isArithmeticDeriv (two v) (one v) (hρ v)
    sum_mem_analyticOn A z hz bounded α g hα relation := ?_
    exists_avoidsFermatCurve ξ hξ := exists_avoidsFermatCurve genus_le (transcendental hξ) }⟩
  · -- The ring of bounded functions is normal, so it is the intersection of the valuation rings
    -- `U` over it. Each meets `F` in the ring of a place, or in `F`.
    have normal : IsIntegrallyClosedIn (boundedRing A) L := inferInstance
    refine Subring.isIntegrallyClosedIn_iff.1 normal
      (isIntegral_iff_forall_mem_valuationSubring.2 fun U above ↦ ?_)
    have constants : U.IsOver K := fun a ↦ above (algebraMap K _ a)
    obtain eq | ⟨P, eq⟩ := eq_top_or_exists_ring_eq _ (constants.comap F)
    · exact eq.ge trivial
    · exact eq.le (regular P (eq.ge (above ⟨_, bounded⟩)))
  · -- Take the roots `r g` of `g`, whose image at `v` is `ρ v (v g)`.
    have free : Transcendental K (algebraMap F L z) :=
      (transcendental_algebraMap_iff (algebraMap F L).injective).2 (transcendental hz)
    convert! sum_logDeriv_mem (isDerivationModulo_analyticOn hT (hr 2) one) bounded free hD hα
      relation fun _ ↦ hr _ using 2 with v
    simp [ρ_eq v _ _ rfl, hr, div_eq_inv_mul]

end FermatSeptic
