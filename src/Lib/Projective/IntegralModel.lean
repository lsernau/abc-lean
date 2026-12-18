import Lib.Elimination.Derivation.Tangent
import Lib.Elimination.Root.Family
import Lib.LinearAlgebra.Integral.Projection
import Lib.Projective.Smooth.Discriminant
import Lib.Projective.Smooth.FunctionField
import Lib.NumberField.Ideal.LatticeBasis

/-!
# Smooth integral equations outside a finite set of primes

This file turns good reduction at each prime into one smooth system of integral equations. Let an
`n`-dimensional variety over a number field `K`, with generic point `x : Fin N → R`, have good
reduction outside `S` in coordinates that depend on the prime (`HasSmoothReduction`). Then some
generators `ξ` of its function field are a common zero of forms of one bounded degree that are
integral and satisfy the Jacobian criterion outside a finite set `S'` (`exists_integralModel`). This
gives only a birational model: it does not say that `ξ` is `x` in new coordinates, or that the forms
cut out the variety. The logarithmic conductor `cond S' = 1 + ∑ log N(v) + log |disc K|` is at most
`cond S` times a polynomial in `[K : ℚ]`.

At each prime outside `S` the integral equations of a bounded degree are smooth in some coordinates
(`Lib.Elimination.Ideal.Saturation`). Coordinates that serve at one prime serve at almost all. The
local coordinates at the others define a lattice, which becomes free after inverting some more
primes. Bounds come from a *scale* `σ`, a fast-growing sequence of integers `σ s`. The result is
used in `New.Faltings.Shafarevich.GeneralType.SmallModel`.

Reference: Javanpeykar–Loughran, Complete intersections: moduli, Torelli, and good reduction, 2017,
Lemma 4.8(2).
-/

open MvPolynomial NumberField IsDedekindDomain FunctionField Matrix Matrix.Module Module
open ProjectiveIdeal

namespace FunctionField

variable {K R : Type} [Field K] [Field R] [Algebra K R] {N n d D : ℕ} {x : Fin N → R}

/-! ### Integral equations -/

section Rows

variable {κ : Type} {y : κ → Form K N D} {O : ValuationSubring K}
  (smooth : DefinesSmoothSystemOver (n + 1) O y)
  (zero : ∀ i, aeval x (y i).poly = 0)
include smooth zero

/-- Let `x` be a zero of forms of degree `D` that are integral over a valuation ring `O` and satisfy
the Jacobian criterion there. Then so does the set of all equations of `x` over `O` of degree at
most `D`. -/
theorem _root_.FunctionField.DefinesSmoothSystemOver.isSmoothSystem_vanishingForms :
    IsSmoothSystem (n + 1) (vanishingForms O D x) := by
  refine smooth.smooth.mono (Set.range_subset_iff.2 fun i ↦ ⟨⟨D, le_rfl, ?_⟩, ?_⟩)
  · exact Form.isHomogeneous_poly _
  · rw [← aeval_map_algebraMap K, Form.map_poly]
    exact zero i

/-- Let the affine coordinates `x`, one of which is `1`, generate a field of transcendence degree at
least `n` and be a zero of the forms `y i`. If these forms are integral over a
valuation ring `O` and satisfy the Jacobian criterion in dimension `n` there, then `x` is a smooth
model over `O`. -/
theorem _root_.FunctionField.DefinesSmoothSystemOver.isSmoothModel
    (one : 1 ∈ Set.range x) (top : IntermediateField.adjoin K (Set.range x) = ⊤)
    (le_trdeg : n ≤ Algebra.trdeg K R) : IsSmoothModel O n x :=
  isSmoothModel_of_isSmoothSystem (smooth.isSmoothSystem_vanishingForms zero)
    (by rintro rfl; simp at one) (.of_one_mem one top) le_trdeg

end Rows

variable (K) in
/-- **One finite system of equations tests smoothness at all primes.** There are forms `y α` of
degree `D` over `K`, one for each monomial, that vanish at `x`, with this property at every prime
`v`: if the set of all `v`-integral equations of degree at most `D` satisfies the Jacobian criterion
(tangent spaces of dimension at most `t`), then the forms are `v`-integral and satisfy it too. -/
theorem exists_forall_definesSmoothSystemOver [NumberField K] (t D : ℕ) (x : Fin N → R) :
    ∃ y : Exponent N D → Form K N D, (∀ α, aeval x (y α).poly = 0) ∧
      ∀ v : HeightOneSpectrum (𝓞 K),
        IsSmoothSystem t (vanishingForms v.valuationRing D x) →
          DefinesSmoothSystemOver t v.valuationRing y := by
  -- The equations over `K` are the image `U` of an integral projection `p`. Its columns generate
  -- the integral equations at every prime.
  let U := LinearMap.ker ((aeval x).toLinearMap ∘ₗ Form.poly (A := K) (d := D))
  obtain ⟨p, mem : ∀ c, p.map (algebraMap _ K) *ᵥ c ∈ U, fixes : ∀ c ∈ U,
      p.map (algebraMap _ K) *ᵥ c = c⟩ :=
    U.exists_projection_of_isDedekindDomain (𝓞 K)
  let y (α) : Form K N D := fun β ↦ algebraMap _ K (p β α)
  refine ⟨y, fun α ↦ by simpa using! mem (Pi.single α 1), fun v smooth ↦ ?_⟩
  set O := v.valuationRing
  have integral (α β) : y α β ∈ O := v.valuation_le_one _
  let row (α) : Form O N D := fun β ↦ ⟨y α β, integral α β⟩
  -- The projection fixes the coefficients `c` of an equation, so `c` is a combination of the rows.
  have generate (c : Form O N D) (root : aeval x c.poly = 0) :
      c.poly ∈ Ideal.span (Set.range fun α ↦ (row α).poly) := by
    rw [← aeval_map_algebraMap K, Form.map_poly] at root
    have expand : ∑ α, c α • row α = c := funext fun β ↦ Subtype.ext <| by
      simpa [row, y, mulVec, dotProduct, mul_comm] using congrFun (fixes _ root) β
    exact Ideal.mem_span_range_iff_exists_fun.2
      ⟨(C <| c ·), by simp only [C_mul', ← map_smul, ← map_sum, expand]⟩
  refine ⟨integral, smooth.of_X_pow_mul_mem_span ?_⟩
  -- A power of each variable raises an equation to the degree `D`.
  rintro f ⟨⟨j, le, form⟩, root⟩ l
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' le
  obtain ⟨c, raised⟩ : ∃ c : Form O N (e + j), c.poly = X l ^ e * f :=
    ⟨_, Form.poly_ofPoly ((isHomogeneous_X_pow l e).mul form)⟩
  exact ⟨e, by simpa only [raised] using! generate c (by simp [raised, root])⟩

open Set Size Function in
/-- **Coordinates on a smooth variety are boundedly algebraic over `n` independent ones.** Let the
forms `y i` of degree `d` satisfy the Jacobian criterion for dimension `n`.
Let `x` be a common zero with a coordinate `1` and with `x ∘ T` algebraically
independent over `K`, of characteristic zero. Then each `x l` is a root of a nonzero polynomial over
`ℤ[y, x ∘ T]` of degree and logarithmic height at most `σ (s + 15)` (`smallPolyRoots`). Here `σ` is
a fast-growing sequence (`GrowthScale`) with `N + d ≤ σ s`, and `hσ` says that `σ t ≤ σ.dim (t + 1)`
for all `t`. -/
theorem mem_smallPolyRoots_of_definesSmoothSystem [CharZero K] {κ : Type} {y : κ → Form K N d}
    (smooth : DefinesSmoothSystem (n + 1) y)
    (zero : ∀ i, aeval x (y i).poly = 0) (one : 1 ∈ range x) {σ : GrowthScale}
    (hσ : σ.Absorbs id) {s : ℕ} (size : N + d ≤ σ s)
    {T : Fin n → Fin N} (free : AlgebraicIndependent K (x ∘ T)) (l : Fin N) :
    x l ∈ smallPolyRoots (σ (s + 15)) (algebraMap K R '' range (uncurry y) ∪ range (x ∘ T)) := by
  -- By Sard's lemma the `n + 1` coordinates `e` have a relation if the tangent space `V` of the
  -- relations of bounded size at `x` has dimension at most `n`.
  have : CharZero R := Algebra.charZero_of_charZero K R
  let e (o : Option (Fin n)) := o.elim l T
  refine HasSmallRelation.mem_smallPolyRoots (z := x ∘ e) ?_ free
  let V := relationTangentSpace (σ (s + 2)) x (algebraMap K R '' range (uncurry y))
  suffices finrank R V ≤ n from
    hasSmallRelation_of_finrank_lt (by small) (by simpa [Nat.lt_succ_iff])
  -- Now `V` lies in the tangent space `W` of the affine piece `x b = 1`, which has dimension at
  -- most `n`.
  obtain ⟨b, one⟩ := one
  let forms := range fun i ↦ (y i).poly
  let W := zariskiTangentSpace forms x ⊓ LinearMap.ker (.proj b)
  have small : forms ⊆ smallPolysOver (σ (s + 2)) (range (uncurry y)) (Fin N) :=
    range_subset_iff.2 fun i ↦ Form.poly_mem_smallPolysOver size fun α ↦ ⟨(i, α), rfl⟩
  have tangent : V ≤ W := fun v keeps ↦
    ⟨fun f hf ↦ mem_relationTangentSpace_image.1 keeps f (small hf),
      apply_eq_zero_of_mem_smallPolyValues keeps (σ.one_le _) (one ▸ one_mem_smallPolyValues)⟩
  have le : finrank R W ≤ n :=
    smooth.finrank_inf_ker_le
      (range_subset_iff.2 fun i ↦ ⟨⟨d, le_rfl, Form.isHomogeneous_poly _⟩, zero i⟩) one
  exact (Submodule.finrank_mono tangent).trans le

/-! ### One system of coordinates for almost all primes -/

/-- Suppose that a power of each variable multiplies each member of `I` into the ideal of the forms
of degree at most `d` that vanish at `x`. Then the same holds after a linear change of coordinates
`g`, for the moved ideal and the moved point `g⁻¹ x`. -/
theorem map_le_saturation {I : Ideal (MvPolynomial (Fin N) K)}
    (saturated : I ≤ saturation (Ideal.span (vanishingForms K d x))) (g : GL (Fin N) K) :
    I.map (aeval (R := K) g.val.toMvPolynomial) ≤
      saturation (Ideal.span (vanishingForms K d (g⁻¹ • x))) := by
  -- The substitution `φ` maps equations of `x` to those of `g⁻¹ x`.
  let φ := aeval (R := K) g.val.toMvPolynomial
  have inverse (h) : φ (aeval g⁻¹.val.toMvPolynomial h) = h := by
    simp [φ, bind₁_bind₁, ← Matrix.toMvPolynomial_mul]
  set J := Ideal.span (vanishingForms K d x)
  have moves : J ≤ (Ideal.span (vanishingForms K d (g⁻¹ • x))).comap φ :=
    Ideal.span_le.2 fun _ equation ↦ Ideal.subset_span (mapsTo_vanishingForms_inv_smul g equation)
  -- The variable `X l` is the image of a linear form. A power of it multiplies `f` into `J`, since
  -- this holds for all variables.
  refine Ideal.map_le_iff_le_comap.2 fun f mem l ↦ ?_
  obtain ⟨e, multiple⟩ : g⁻¹.val.toMvPolynomial l ∈ (J.colon {f}).radical :=
    sum_mem fun i _ ↦ C_mul_X_eq_monomial (R := K) ▸
      Ideal.mul_mem_left _ _ (by simpa [Ideal.mem_radical_iff] using saturated mem i)
  have image : φ (g⁻¹.val.toMvPolynomial l) = X l := by simpa only [aeval_X] using inverse (X l)
  exact ⟨e, by simpa [← image, φ] using moves (Submodule.mem_colon_singleton.1 multiple)⟩

/-- **A degree bound for the equations of the flat closure.** Let `f` have coefficients in a
discrete valuation ring `O` and lie, over the field of fractions, in the ideal generated by the
forms of degree at most `d` that vanish at `x`. Then `f` lies in the ideal generated by those of
degree at most `D` over `O`, if `D` is at least `ack (3 N + 8) (N + d + 2)`, a value of Ackermann's
function that is independent of `O`. -/
theorem mem_span_vanishingForms_of_map_mem {O : ValuationSubring K} [IsDiscreteValuationRing O]
    (large : ack (3 * N + 8) (N + d + 2) ≤ D) {f : MvPolynomial (Fin N) O}
    (mem : map (algebraMap O K) f ∈ Ideal.span (vanishingForms K d x)) :
    f ∈ Ideal.span (vanishingForms O D x) := by
  -- Let `Q` be the ideal of the equations over `O` of degree at most `d`. An equation over `K` is a
  -- constant multiple of one over `O`.
  let Q := Ideal.span (vanishingForms O d x)
  have generates : Ideal.span (vanishingForms K d x) ≤ Q.map (map (algebraMap O K)) := by
    refine Ideal.span_le.2 fun g hg ↦ ?_
    obtain ⟨c, g, -, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero g
    obtain rfl | ne := eq_or_ne c 0
    · simp
    obtain ⟨⟨e, le, form⟩, root⟩ := (C_mul_mem_vanishingForms_iff ne).1 hg
    have equation : g ∈ Q := Ideal.subset_span
      ⟨⟨e, le, form.of_map O.subtype_injective⟩, by rwa [aeval_map_algebraMap] at root⟩
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ equation)
  -- Hence a constant `a` multiplies `f` into `Q`, and it cancels in degree `D`.
  obtain ⟨a, regular, multiple⟩ := exists_C_mul_mem (nonZeroDivisors O) (generates mem)
  exact mem_span_vanishingForms_of_C_mul_mem large (nonZeroDivisors.ne_zero regular) multiple

/-- **Integral equations for a birational model.** Let the ideal `I` in `N` variables define a
smooth variety of dimension `n`, cut out in degree `d`, with generic point `x` and good reduction
outside `S`. Let `D` be at least `ack (3 N + 8) (N + d + 2)`. The function field is generated by
affine coordinates `ξ`, one of which is `1`, that are a common zero of forms `y i` of degree `D`
over `K`. Outside a finite set `S'` of primes these forms are integral and satisfy
the Jacobian criterion. The logarithmic conductors satisfy
`cond S' ≤ ([K : ℚ] + 2) ^ σ (N + 9) * cond S` for a given fast-growing sequence `σ`
(`GrowthScale`). -/
theorem exists_integralModel [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}
    {σ : GrowthScale} {I : Ideal (MvPolynomial (Fin N) K)} (hI : IsSmoothVariety n d I)
    (hx : IsGenericZero I x) (good : ∀ v ∉ S, HasSmoothReduction n I v)
    (large : ack (3 * N + 8) (N + d + 2) ≤ D) :
    ∃ (y : Exponent N D → Form K N D) (S' : Finset (HeightOneSpectrum (𝓞 K)))
      (ξ : Fin N → R), 1 ∈ Set.range ξ ∧ IntermediateField.adjoin K (Set.range ξ) = ⊤ ∧
      (∀ i, aeval ξ (y i).poly = 0) ∧
      cond S' ≤ σ.exp (finrank ℚ K + 2) (N + 9) * cond S ∧
      ∀ v ∉ S', DefinesSmoothSystemOver (n + 1) v.valuationRing y := by
  -- Coordinates serve at a prime if the integral equations of degree at most `D` are smooth.
  let Serves (v : HeightOneSpectrum (𝓞 K)) (g : GL (Fin N) K) :=
    IsSmoothSystem (n + 1) (vanishingForms v.valuationRing D (g⁻¹ • x))
  -- At a prime outside `S` the integral members `f` of a moved ideal are a smooth system. Up to
  -- powers of each variable they lie in the ideal of the equations of degree at most `d` over `K`,
  -- hence in that of the integral equations of degree at most `D`.
  have exists_serves (v) (hv : v ∉ S) : ∃ g, Serves v g := by
    obtain ⟨g, smooth⟩ := good v hv
    refine ⟨g, (isSmoothSystem_of_hasTangentDimension smooth).of_X_pow_mul_mem_span fun f hf l ↦ ?_⟩
    obtain ⟨e, mem⟩ := map_le_saturation (le_saturation_span_vanishingForms hI hx) g hf l
    exact ⟨e, mem_span_vanishingForms_of_map_mem large (by simpa using! mem)⟩
  -- These coordinates serve at almost all primes, as finitely many equations `y g` test this.
  choose y zero rows using fun g : GL (Fin N) K ↦
    exists_forall_definesSmoothSystemOver K (n + 1) D (g⁻¹ • x)
  have spreads (v g) (smooth : Serves v g) : ∀ᶠ w in Filter.cofinite, Serves w g :=
    (rows g v smooth).isSmooth.eventually_definesSmoothSystemOver.mono
      fun w ↦ (·.isSmoothSystem_vanishingForms (zero g))
  -- Integral changes of coordinates preserve smoothness. So the local coordinates can be glued.
  have stable (v g) (smooth : Serves v g) (h : GL (Fin N) v.valuationRing) :
      Serves v (g * h.map v.valuationRing.subtype) := by
    simp only [Serves, _root_.mul_inv_rev, mul_smul]
    exact smooth.vanishingForms_smul h⁻¹
  obtain ⟨γ, T, cond_T : cond T ≤ σ.exp (finrank ℚ K + 2) (N + 9) * cond S, serves⟩ :=
    exists_gluing_cond_le exists_serves spreads stable
  -- The glued coordinates `ξ` span the old ones, so their ratios generate. Divide by some
  -- `ξ b ≠ 0`.
  let ξ := γ⁻¹ • x
  have span (i) : x i ∈ Submodule.span K (Set.range ξ) := by
    rw [← congrFun (smul_inv_smul γ x) i]
    exact sum_mem fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have birational : IsBirationalSystem K (Set.range ξ) :=
    (isBirationalSystem_range_iff.2 hx.2).of_subset_span (Set.range_subset_iff.2 span)
  obtain ⟨b, hb : ξ b ≠ 0⟩ := Function.ne_iff.1 <|
    (smul_ne_zero_iff_ne γ⁻¹).2 (ne_zero_of_mem_iff_aeval_eq_zero hI hx.1)
  have equation (i) : aeval (ξ · / ξ b) (y γ i).poly = 0 := by
    rw [(Form.isHomogeneous_poly _).aeval_div, zero, zero_div]
  exact ⟨y γ, T, _, ⟨b, div_self hb⟩, birational.adjoin_div_eq_top hb, equation, cond_T,
    fun v hv ↦ rows γ v (serves v hv)⟩

end FunctionField
