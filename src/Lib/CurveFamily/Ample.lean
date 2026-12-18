import Lib.Curve.Determined.Moduli
import Lib.CurveFamily.CartierNef

/-!
# The Hodge bundle bounds the moduli in characteristic `p`

This file bounds the moduli of a family of curves by the degree of some `f_* ωⁿ`,
in terms of norms on the generic fibre. Let `F` be a function field of genus at least two
over `k(t)^alg`, where `k = k̄` has characteristic `p`, with a nonconstant function `x` of degree
less than `p`. A regular form `φ (dx)ⁿ` has *weight* `n`. It has *length* `q` if its canonical norm
is at most `max 1 |t| ^ q` at all places (`shortForms`). A *modulus* is a number that is algebraic,
of bounded degree and height, over the coefficients of all plane projections of the tricanonical
curve (`moduliOfSize`), like a `j`-invariant.

Short forms span in each weight `n ≥ 2`. In bases of short forms,
Cramer's rule and Hadamard's inequality
bound the coordinates of products of forms by the degree of `f_* ωⁿ`, hence the coefficients of
their relations. This bounds the height of a modulus (`height_le_mul_hodgeDegree`). Used in
`New.Curves.CanonicalClass.FunctionField.KappaBound`.

Reference: Kollár, Projectivity of complete moduli, J. Differential Geom. 32 (1990), Lemma 3.9, Thm
4.3; Szpiro, Sur le théorème de rigidité de Parsin et Arakelov, Astérisque 64, 1979, Thm 1;
Arakelov, Families of algebraic curves with fixed degeneracies, 1971; Viehweg, 1983.
-/

open GeometricField IntermediateField Module NormedLattice Real Submodule Set Size

/-- **The height of a root.** Let `χ ≥ 0` be a function of the places of degree at most `h`, and
call a number low if `exp χ` bounds it at each place. Let `c` be a root of a nonzero polynomial
of size `g` over the low numbers (`smallPolyRoots`); in particular its coefficients are integer
polynomials of degree at most `g` in low numbers. Then `c` has height at most `g h`. -/
theorem GeometricField.height_le_of_mem_smallPolyRoots {k : Type} [Field k] [IsAlgClosed k]
    {χ : Place k → ℝ} {h : ℝ} (degree : (places k).DegreeLE χ h) (nonneg : ∀ v, 0 ≤ χ v)
    {g : ℕ} {c : Ω k} (hc : c ∈ smallPolyRoots g {t | ∀ v : Place k, v.abs t ≤ exp (χ v)}) :
    height c ≤ g * h := by
  -- The leading coefficient `a` and `a c` are at most `exp (g χ)`, and `log |a|` has degree zero.
  obtain ⟨P, ne, root, -, coeff_mem⟩ := exists_polynomial_of_mem_smallPolyRoots hc
  let a := P.leadingCoeff
  have local_le (v : Place k) : log⁺ (v.abs c) ≤ g * χ v - log (v.abs a) := by
    have coeff_le (i) : v.abs (P.coeff i) ≤ exp (χ v) ^ g := by
      simpa [AbsoluteValue.arch, v.isNonarchimedean] using
        abs_le_of_mem_smallPolyValues v.abs (one_le_exp (nonneg v)) (fun _ low ↦ by exact low v)
          (coeff_mem i)
    have product : v.abs a * max 1 (v.abs c) ≤ exp (χ v) ^ g := by
      rw [mul_max_of_nonneg _ _ (v.abs.nonneg a), mul_one]
      exact max_le (coeff_le _) (v.valuation.map_leadingCoeff_mul_root_le (φ := .id _)
        (M := ⟨_, by positivity⟩) coeff_le root)
    have pos : 0 < v.abs a := v.abs.pos (Polynomial.leadingCoeff_ne_zero.2 ne)
    rwa [le_sub_iff_add_le', posLog_eq_log_max_one (v.abs.nonneg c),
      ← log_mul pos.ne' (by positivity), log_le_iff_le_exp (by positivity), exp_nat_mul]
  exact (hasDegree_height c).lower.le
    (((degree.const_mul g).sub_log a).of_le fun v _ ↦ local_le v)

namespace Curve

open scoped Pointwise

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra (Ω k) F]
  [IsFunctionField (Ω k) F] {x : F} [IsTame (Ω k) x]
  (hx : Transcendental (Ω k) x)
include hx

local notation "K" => Ω k
local notation "E" => pluricanonical K x
local notation "B" => shortForms k x

/-- **A Hodge degree bounds the moduli.** Let `c` be an invariant of the curve, like `j`: it has an
equation of degree at most `g` and `ℓ¹`-norm at most `2 ^ g` over the coefficients of the plane
projections of the tricanonical curve in any basis (`moduliOfSize`); the letter `g` is this bound,
not the genus. Let the genus be at least two, let `d` be `12` times the genus, and let the
characteristic `p` exceed the degree of
the function `x` in which forms are written. Then the height of `c`, the degree of `log⁺ |c|` on the
places of `k(t)^alg`, is at most `g (e + 2)` times the degree of `H⁰(ω ^ (3 d))` with its canonical
norms (`hodgeDegree`). Here `e = 2 (d + 1)⁴` comes from Cramer's rule, and the `2` from substituting
polynomials of degree `e` in an equation (`smallPolyRoots_smallPolyValues_subset`). -/
theorem height_le_mul_hodgeDegree (p : ℕ) [Fact p.Prime] [CharP k p] (hg : 2 ≤ genus K F)
    {g d : ℕ} (hd : d = 12 * genus K F) {c : K} (hc : c ∈ moduliOfSize K x g) :
    height c ≤ (g * (2 * (d + 1) ^ 4 + 2) : ℕ) * hodgeDegree k x (3 * d) := by
  -- In each weight `m ≥ 2` there are bases of any length `q > 0`.
  have exists_basis (m) (hm : 2 ≤ m) (q) (hq : 0 < q) :
      ∃ e : Basis (Fin (finrank K (E m))) K (E m), ∀ i, (e i : F) ∈ B m q :=
    exists_basis_mem_shortVectors fun j ↦
      j.2.trans_le (Submodule.finrank_mono (le_span_shortForms hx p hg hm hq))
  set n := 3 * d
  set e := 2 * (d + 1) ^ 4
  suffices approximate : ∀ q > 0,
      height c ≤ (g * (e + 2) : ℕ) * (hodgeDegree k x n + finrank K (E n) * (d * q)) by
    simpa using le_apply_zero approximate
  -- Take a basis `φ` of length `q` in weight `3`, and `ψ` of length `d q` in weight `3 d`. The
  -- products of `d` members of `φ` have coordinates in the set `T` of the numbers below `exp χ`.
  intro q hq
  obtain ⟨φ, φ_short⟩ := exists_basis 3 (by simp) q hq
  obtain ⟨ψ, ψ_short⟩ := exists_basis n (by omega) (d * q) (by rw [hd]; positivity)
  obtain ⟨χ, degree, nonneg, coordinate_le⟩ :=
    (isAdelic_canonicalNorms hx).exists_degreeLE_abs_coordinate_le ψ ψ_short
  let T := {t | ∀ v, v.abs t ≤ exp (χ v)}
  have products : range (φ · : _ → F) ^ d ⊆ B n (d * q) :=
    (pow_subset_pow_left (range_subset_iff.2 φ_short)).trans (pow_subset_shortForms hx d)
  have coordinates (f) (mem : f ∈ B n (d * q)) :
      f ∈ (E n).subtype '' {z | ∀ l, ψ.repr z l ∈ smallPolyValues ((d + 1) ^ 2) T} :=
    ⟨⟨f, mem.1⟩, fun l ↦ mem_smallPolyValues_self (by bound) (coordinate_le l _ mem), rfl⟩
  -- By Cramer's rule their linear relations have coefficients of degree `e` in `T`. So do some
  -- plane projections, and `c` is a root over `T`.
  have cramer : HasSmallLinearRelations ((d + 1) ^ 2) (smallPolyValues e T) (B n (d * q)) :=
    ((hasSmallLinearRelations_repr ψ le_rfl (by lia)).image (E n).injective_subtype).mono le_rfl
      coordinates
  have projection : HasPlaneProjectionsOver x (smallPolyValues e T) :=
    φ.isPluricanonicalBasis.hasPlaneProjectionsOver hx.diff_ne_zero hg hd
      (cramer.mono le_rfl products)
  have root : c ∈ smallPolyRoots (g * (e + 2)) T :=
    smallPolyRoots_smallPolyValues_subset (hc projection)
  simpa using! height_le_of_mem_smallPolyRoots degree nonneg root

end Curve
