import Lib.Curve.CanonicalNorm.Model
import Lib.GeometricField.Degree
import Lib.StableReduction.Stability.Existence

/-!
# The Hodge bundles of a family of curves

This file defines the degrees of the Hodge bundles of a family of curves over a base curve, using
only the generic fibre. Let `Ω` be the algebraic closure of `k(t)`, `k = k̄`, and `F / Ω` a function
field with a nonconstant function `x` whose degree is less than the characteristic if that is
positive (`IsTame`). The regular `n`-canonical
forms `φ (dx)ⁿ` are represented by their coefficients `φ`. At each place of `Ω` (a nontrivial
absolute value that is trivial on `k`) they have a canonical norm, whose unit ball consists of the
sections of `ωⁿ` on a nodal model.

The main result is that these norms form an adelic space, the analogue of a vector bundle: on a
Zariski neighbourhood of each place, the norm of a given form is attained by one linear form of norm
at most one (`isAdelic_canonicalNorms`). Indeed, at the place itself it is attained by a multiple of
the value at a point of the curve, and to lie in the unit ball is an open condition on the place.
The degree of this space is the Hodge degree `dₙ` (`hodgeDegree`). `Lib.CurveFamily.Mumford.Formula`
(`k = ℂ`) and `Lib.CurveFamily.Slope` (characteristic `p`) compare them.

Reference: Mumford, Stability of projective varieties, Enseign. Math. 1977, Def. 5.9 (the bundles
`λₙ`); Temkin, Metrization of differential pluriforms on Berkovich analytic spaces, 2016 (the norm).
-/

open IsLocalRing GeometricField IntermediateField Module Real NormedLattice Set

noncomputable section

namespace GeometricField.Place

variable (v : Place)

instance : CharZero (ResidueField v.ring) :=
  v.ring.charZero_residueField_of_ratCast_mem fun q ↦ by simpa using v.abs_algebraMap_le_one q

end GeometricField.Place

namespace Curve

variable {k : Type} [Field k] {F : Type*} [Field F] [Algebra (Ω k) F] (x : F)
  [IsFunctionField (Ω k) F]

variable (k) in
/-- The Hodge degree `dₙ`: the degree of the direct image of the `n`-th power of the relative
dualising sheaf `ω`, normalised so that `t` has height one. It is the degree of `-log` of the
canonical norm of the wedge product of a basis of the regular `n`-canonical forms. -/
def hodgeDegree (n : ℕ) : ℝ := degree (canonicalNorm ·.abs x n) (pluricanonical (Ω k) x n)

/-- The degree `λ = d₁` of the Hodge bundle, the direct image of the relative dualising sheaf. -/
def lambdaDegree [Algebra Ω F] [IsFunctionField Ω F] : ℝ := hodgeDegree ℂ x 1

/-- The self-intersection `κ` of the relative dualising sheaf, defined here as the difference
`d₂ - d₁` of Hodge degrees. The two agree if the genus is at least two. -/
def kappaDegree [Algebra Ω F] [IsFunctionField Ω F] : ℝ := hodgeDegree ℂ x 2 - hodgeDegree ℂ x 1

variable {x} {n : ℕ} [IsTame (Ω k) x] (hx : Transcendental (Ω k) x)
include hx

local notation "K" => Ω k

/-- **The unit ball is an open condition.** A form of canonical norm at most one at the place `v`
has norm at most one at all places in a Zariski neighbourhood of `v` (`Place.near`). -/
theorem eventually_mem_canonicalBall {v : GeometricField.Place k} {φ : F}
    (hφ : φ ∈ canonicalBall v.ring x n) : ∀ᶠ w in v.near, φ ∈ canonicalBall w.ring x n := by
  -- The cover is tame, so there is a semistable model. On it the form is a logarithmic section.
  obtain ⟨M, hM⟩ := exists_isSemistable (W := v.ring) hx
    (v.abs.valuation_eq_one_iff.2 (v.abs_natCast (NeZero.ne _))) ∅
  have near : ∀ᶠ w in v.near, IsLogSection w.ring ∅ (diff K x) n φ :=
    (hM.eventually_isLogSection (by simpa using hφ.1) fun V _ ↦ hφ.2 V).comap _
  exact near.mono fun w log ↦ ⟨hφ.1, log.norm_le_one w.ring Subtype.property⟩

/-- **The norm is attained by a linear form.** Write `‖ψ‖` for the canonical norm of `ψ (dx)ⁿ`. For
a regular `φ (dx)ⁿ ≠ 0` and a place `v` there is a linear functional `ξ` with `ξ φ ≠ 0` and
`‖φ‖ ≤ |ξ φ|` at `v`, such that `|ξ ψ| ≤ ‖ψ‖` for all regular `ψ (dx)ⁿ` at all places in a Zariski
neighbourhood of `v`. -/
theorem exists_canonicalNorm_le_abs_linearForm (v : GeometricField.Place k) {φ : F}
    (hφ : φ ∈ pluricanonical K x n) (ne : φ ≠ 0) :
    ∃ ξ : F →ₗ[K] K, ξ φ ≠ 0 ∧ canonicalNorm v.abs x n φ ≤ v.abs (ξ φ) ∧
      ∀ᶠ w in v.near, ∀ ψ ∈ pluricanonical K x n, w.abs (ξ ψ) ≤ canonicalNorm w.abs x n ψ := by
  -- Factorials are units, so the size `A` of `φ` at some Gauss point `V` bounds the norm at `v`.
  obtain ⟨V, largest⟩ := exists_forall_size_le hx v.isNonarchimedean hφ
  set A := (V.size x n φ : ℝ)
  have pos : 0 < A := V.size_pos hx.diff_ne_zero ne
  have norm_le : canonicalNorm v.abs x n φ ≤ A :=
    canonicalNorm_le pos.le fun _ ↦ by simpa [v.abs_natCast, NeZero.ne] using largest
  -- Let `ξ` be the value at a place `Q` that is general for `V`, times the `n`-th power of the
  -- distance to the nearest branch value.
  obtain ⟨s, b, hb : IsBranchSet x b, -⟩ := exists_isBranchSet hx
  obtain ⟨z, off : z ∉ range b, Q, above : Q ∈ fibre K x z,
      general : ∀ i, A ≤ v.abs (Q.value φ) * v.abs (z - b i) ^ n⟩ :=
    V.exists_place_size_le_weighted_value hx b n φ
  obtain ⟨i, nearest⟩ := Finite.exists_min fun i ↦ v.abs (z - b i)
  let ξ := (z - b i) ^ n • Q.value
  have value (w : GeometricField.Place k) (ψ) :
      w.abs (ξ ψ) = w.abs (Q.value ψ) * w.abs (z - b i) ^ n := by
    simp [ξ, mul_comm]
  have attained : A ≤ v.abs (ξ φ) := (general i).trans_eq (value v φ).symm
  refine ⟨ξ, v.abs.pos_iff.1 (pos.trans_le attained), norm_le.trans attained, ?_⟩
  -- Near `v` the same branch value is the nearest, so the norm bounds `ξ`.
  have stays : ∀ᶠ w in v.near, ∀ j, w.abs (z - b i) ≤ w.abs (z - b j) :=
    Filter.eventually_all.2 fun j ↦ v.eventually_abs_le (nearest j)
  filter_upwards [stays] with w hw ψ hψ
  have values : WeightedValuesLE w.abs x b n ψ (canonicalNorm w.abs x n ψ) := by
    simpa [w.abs_natCast, NeZero.ne] using
      hb.weightedValuesLE_canonicalNorm w.isNonarchimedean hψ (by simp) (R := 1) (by simp)
  exact (value w ψ).trans_le (values.le_of_nearest off above hw)

/-- **The Hodge bundles.** The regular `n`-canonical forms with their canonical norms are an adelic
space: for each form `φ ≠ 0` and place `v` there is a linear form `ξ` such that, at all places near
`v`, `|ξ ψ| ≤ ‖ψ‖` for all `ψ`, with equality for `ψ = φ`. -/
theorem isAdelic_canonicalNorms : IsAdelic (canonicalNorm ·.abs x n) (pluricanonical K x n) where
  nonneg _ _ := canonicalNorm_nonneg
  smul _ := canonicalNorm_smul
  exists_form v φ hφ ne := by
    -- Let `ξ` attain the norm of `φ` at `v`. Then `φ / ξ φ` lies in the unit ball, also near `v`.
    obtain ⟨ξ, ξ_ne, attained, bounded⟩ := exists_canonicalNorm_le_abs_linearForm hx v hφ ne
    have ball (w : GeometricField.Place k) :
        (ξ φ)⁻¹ • φ ∈ canonicalBall w.ring x n ↔ canonicalNorm w.abs x n φ ≤ w.abs (ξ φ) := by
      simp [mem_canonicalBall_iff hx, Submodule.smul_mem, hφ, canonicalNorm_smul,
        inv_mul_le_one₀ (w.abs.pos ξ_ne)]
    refine ⟨ξ, ξ_ne, ?_⟩
    filter_upwards [eventually_mem_canonicalBall hx ((ball v).2 attained), bounded]
      with w mem bounded
    exact ⟨((ball w).1 mem).antisymm (bounded φ hφ), bounded⟩

/-- The logarithmic volume of any basis of the regular `n`-canonical forms has the degree `-dₙ`. -/
theorem IsPluricanonicalBasis.hasDegree_log_wedgeNorm [IsAlgClosed k] {r : ℕ} {e : Fin r → F}
    (he : IsPluricanonicalBasis K x n e) : (places k).HasDegree
      (fun v ↦ log (wedgeNorm K (canonicalNorm v.abs x n) e)) (-hodgeDegree k x n) := by
  simpa using! (isAdelic_canonicalNorms hx).hasDegree_log_wedgeNorm
    ((Basis.span he.linearIndependent).map (.ofEq _ _ he.span_eq))

end Curve
