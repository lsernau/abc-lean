import Lib.Cartier.Degree
import Lib.Curve.CanonicalNorm.Basic
import Lib.Curve.Differential.Cartier
import Lib.Curve.Residue.Repartition
import Lib.Modular.Expansions.LaurentSeries

/-!
# The Cartier operator on a curve

This file extends the Cartier operator of a curve to pluricanonical forms and proves Tango's
theorem. Let `F` be a function field in one variable of genus `g` over an algebraically closed field
`k` of characteristic `p`, and `dx ≠ 0`. The operator sends `φ = ∑ aᵢ^p xⁱ`, `i < p`, to
`C φ = a_(p-1)`, and the form `φ (dx)^(n p + 1)` to `C φ (dx)^(n + 1)`. A form is represented by its
coefficient `φ`; the exponent of `dx` is its weight.

Katz's formula (`katz_formula`, in `Lib.Curve.Differential.Cartier`) expresses the `p`-th power
of the image through any vector field, in any weight. For `d/dx` it bounds
the image at Gauss points. For `d/du`, where `u` is a uniformiser, it shows that `C` takes regular
forms to regular forms, and for `u d/du` that it takes residues to their `p`-th roots. So `C` is the
transpose of Frobenius under Serre duality (`residuePairing_eq_pow`).

By Tango's theorem, Frobenius is injective on `H¹(-D)` if `p deg D > 2 g - 2` (`tango_frobenius`).
So for `g ≥ 2` and `n > 0` the images of the regular forms of weight `n p + 1` span those of weight
`n + 1` (`span_image_cartierOperator`). The results are used for the nefness of the direct
images of the powers of the dualising sheaf (`Lib.CurveFamily.CartierNef`) and in
`New.Curves.CanonicalClass`.

Reference: Cartier, *Questions de rationalité des diviseurs en géométrie algébrique*, 1958, ch. 2,
§6, (29); Cartier, 1957, (5), (6); for residues, Serre, *Sur la topologie des variétés algébriques
en caractéristique p*, 1958, Prop. 9; Tango, Nagoya Math. J. 48, 1972, Thm 15 (i), where the sharp
bound `n(X) ≤ (2 g - 2) / p` (Lemma 10) stands in place of `(2 g - 2) / p`.
-/

open Cartier Submodule WithZero

namespace Curve

open Repartition

variable {k F : Type} [Field k] [Field F] [Algebra k F] {p n : ℕ} {x φ : F}
  [IsAlgClosed k] [IsFunctionField k F]

variable [Fact p.Prime] [CharP F p] (hx : diff k x ≠ 0)
include hx

local notation "C" => cartierOperator p fun _ : Unit ↦ x

/-! ### Regular and integral forms -/

/-- The Cartier operator `C` keeps forms regular: if `φ (dx)^(n p + 1)` is regular, so is its image
`C φ (dx)^(n + 1)`. -/
theorem cartierOperator_mem_pluricanonical (hφ : φ ∈ pluricanonical k x (n * p + 1)) :
    C φ ∈ pluricanonical k x (n + 1) := by
  -- At a place with the uniformiser `u` take Katz's formula for `D = d/du`. It keeps the local
  -- ring, and `D ^ p = 0`.
  rw [mem_pluricanonical_iff_valuation_le_one hx] at hφ ⊢
  intro P
  have du := P.diff_uniformizer_ne_zero
  let D := derivation k P.uniformizer
  let g := φ * D x ^ (n * p + 1)
  have keeps : Set.MapsTo D P.ring P.ring := fun _ ↦ P.valuation_derivation_le_one P.ord_uniformizer
  have katz : (C φ * D x ^ (n + 1)) ^ p = 0 * g - D^[p - 1] g :=
    katz_formula hx du (by simp [D, derivation_self du, Derivation.iterate_char_eq_zero]) rfl
  rw [← pow_le_one_iff (NeZero.ne p), ← map_pow, katz, zero_mul, zero_sub]
  exact neg_mem (keeps.iterate _ (hφ P))

/-- At a Gauss point `V` (an extension of the valuation ring `W` to `F` with transcendental residue
field), the `p`-th power of `|C φ| |dx|^(n + 1)` is at most `|φ| |dx|^(n p + 1)`. -/
theorem norm_cartierOperator_pow_le {W : ValuationSubring k} (V : ConstantReduction W F) :
    (V.norm (C φ) * V.formNorm (diff k x) ^ (n + 1)) ^ p ≤
      V.norm φ * V.formNorm (diff k x) ^ (n * p + 1) := by
  have weight : (n + 1) * p = p - 1 + (n * p + 1) := by grind [(Fact.out : p.Prime).pos]
  set r := V.formNorm (diff k x)
  calc _ = V.norm ((derivation k x)^[p - 1] φ) * r ^ (p - 1) * r ^ (n * p + 1) := by
        rw [mul_pow, ← map_pow, cartierOperator_pow hx, V.norm.map_neg, ← pow_mul, weight, pow_add,
          mul_assoc]
    _ ≤ _ := by grw [V.norm_iterate_derivation_mul_le hx]

/-- If `φ (dx)^(p + 1)` is an integral form over the valuation ring `W`, then so is its image
`C φ (dx)²`. -/
theorem cartierOperator_mem_canonicalBall {W : ValuationSubring k}
    (hφ : φ ∈ canonicalBall W x (p + 1)) : C φ ∈ canonicalBall W x 2 := by
  -- Use the last two lemmas with `n = 1`.
  have weight : φ ∈ canonicalBall W x (1 * p + 1) := by rwa [one_mul]
  refine ⟨cartierOperator_mem_pluricanonical hx weight.1, fun V ↦ ?_⟩
  grw [← pow_le_one_iff (NeZero.ne p), norm_cartierOperator_pow_le hx V, weight.2 V]

/-! ### The transpose of Frobenius -/

variable (p) in
/-- At every place the residue of `φ dx` is the `p`-th power of the residue of `C φ dx`. -/
theorem res_eq_res_cartierOperator_pow (φ : F) (P : Place k F) :
    P.res (φ • diff k x) = P.res (C φ • diff k x) ^ p := by
  -- Let `u` be a uniformiser and `D = u d/du`. The residue of `f dx` is the constant term of
  -- `f D x` in the Laurent expansion with `u ↦ X`. Take constant terms in Katz's formula for `D`.
  have : CharP k p := (Algebra.charP_iff k F p).2 ‹_›
  let u := P.uniformizer
  have du := P.diff_uniformizer_ne_zero
  let D := u • derivation k u
  obtain ⟨j, j_u, hj⟩ := P.exists_isExpansionAlong P.deg_eq_one P.ord_uniformizer
  have expand (g) : j (D g) = LaurentSeries.derivative k (j g) * HahnSeries.single 1 1 := by
    simp [D, u, j_u, ← map_derivation_mul_derivative j g du, mul_comm]
  have residue (f) : P.res (f • diff k x) = (j (f * D x)).coeff 0 := by
    simp [P.res_eq_coeff hj, expand, ← mul_assoc, HahnSeries.coeff_mul_single]
  -- As `D` fixes `u`, we have `D ^ p = D`.
  have fixed : D u = u := by simp [D, u, derivation_self du]
  have katz : (C φ * D x) ^ p = φ * D x - D^[p - 1] (φ * D x) := by
    simpa using katz_formula hx (n := 0) (c := 1) du
      (by rw [Function.iterate_fixed fixed, fixed, one_mul]) rfl
  -- As `p ≥ 2`, the last term of Katz's formula is some `X f'`, which has no constant term.
  have exact (g) : (j (D^[p - 1] g)).coeff 0 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Fact.out : p.Prime).two_le
    simp [Function.iterate_succ_apply', -Function.iterate_succ, expand, HahnSeries.coeff_mul_single]
  calc P.res (φ • diff k x) = (j (C φ * D x) ^ p).coeff 0 := by
        rw [← map_pow, katz, map_sub, HahnSeries.coeff_sub, exact, sub_zero, residue]
    _ = P.res (C φ • diff k x) ^ p := by
        simp [residue, LaurentSeries.pow_char_eq, LaurentSeries.coeff_substXPow_eq_ite,
          frobenius_def, -map_mul]

variable (p) in
/-- **The Cartier operator is the transpose of Frobenius.** If the repartition `β` is the `p`-th
power of `α`, then the pairing of `β` with `φ` is the `p`-th power of that of `α` with `C φ`. -/
theorem residuePairing_eq_pow (φ : F) {α β : repartitions k F} (power : ∀ P, β.1 P = α.1 P ^ p) :
    residuePairing x β φ = residuePairing x α (C φ) ^ p := by
  have : CharP k p := (Algebra.charP_iff k F p).2 ‹_›
  have at_place (P : Place k F) :
      P.res ((φ * β.1 P) • diff k x) = P.res ((C φ * α.1 P) • diff k x) ^ p := by
    rw [power, mul_comm, res_eq_res_cartierOperator_pow p hx, cartierOperator_pow_mul, mul_comm]
  simpa [residuePairing, residueSum_apply, at_place, frobenius_def] using
    ((frobenius k p).toAddMonoidHom.map_finsum_of_injective (frobenius_inj k p) _).symm

/-- The sum of the residues of `φ dx` above the values `b i` of `x`, weighted by the `w i ^ p`, is
the `p`-th power of the sum of the residues of `C φ dx` there, weighted by the `w i`. -/
theorem branchPairing_pow [CharP k p] {σ : Type} [Fintype σ] (b w : σ → k) :
    branchPairing x b (w ^ p) φ = branchPairing x b w (C φ) ^ p := by
  -- The indicator of a fibre is its own `p`-th power.
  have above (c : k) : fibreResidue x c φ = fibreResidue x c (C φ) ^ p :=
    residuePairing_eq_pow p hx φ (by simp [NeZero.ne p])
  simp [branchPairing_eq_sum, sum_pow_char, mul_pow, above]

omit [Fact p.Prime] in
/-- If the pole of `s` at `P` has order at most `p a`, then so has that of `ds`. -/
theorem Place.valuation_derivation_le_of_le_exp_char_mul (P : Place k F) {s : F} {a : ℤ}
    (hs : P.1 s ≤ exp (p * a)) : P.1 (derivation k x s) ≤ exp (P.ordForm (diff k x) + p * a) := by
  -- Write `s` as a `p`-th power, which has derivative zero, times a regular function.
  obtain ⟨w, hw : P.1 w = exp a⟩ := P.2.1 _
  obtain ⟨r, rfl⟩ := (pow_ne_zero p (P.ne_zero_of_valuation_eq hw)).isUnit.dvd (a := s)
  have regular : P.1 r ≤ 1 := by simpa [hw, ← exp_nsmul] using hs
  simpa [hw, ← exp_nsmul, exp_add, mul_comm] using P.valuation_derivation_le_exp_ordForm hx regular

omit hx in
/-- **Tango's theorem**: if `p deg D > 2 g - 2`, then Frobenius `H¹(-D) → H¹(-p D)` is injective.
That is, if the `p`-th power `β` of the repartition `α` has class zero in `H¹(-p D)`, then `α` has
class zero in `H¹(-D)`. -/
theorem tango_frobenius {D : Divisor k F} (large : 2 * genus k F - 2 < p * D.deg)
    {α β : repartitions k F} (power : ∀ P, β.1 P = α.1 P ^ p) (hβ : β ∈ (-(p • D)).approximable) :
    α ∈ (-D).approximable := by
  -- Let the function `h` approximate `β`. The form `dh` vanishes on `p D`, so it is zero by its
  -- degree; test it as `(dh / dx) dx`. A `p`-th root `g` of `h` approximates `α`.
  obtain ⟨x, separating⟩ := IsFunctionField.exists_isSeparating (k := k) (K := F)
  have hx := separating.diff_ne_zero
  obtain ⟨h, close⟩ : ∃ h, ∀ P : Place k F, P.1 (h - α.1 P ^ p) ≤ exp (p * -D P) := by
    simpa [Divisor.mem_approximable, power] using hβ
  have vanishes : derivation k x h ∈ (divForm (diff k x) - p • D).sections := fun P ↦ by
    simpa [sub_eq_add_neg] using P.valuation_derivation_le_of_le_exp_char_mul hx (close P)
  have zero : derivation k x h = 0 :=
    (Divisor.sections_eq_bot_of_deg_neg (by simpa [deg_divForm hx])).le vanishes
  obtain ⟨g, rfl⟩ := exists_pow_eq_of_diff_eq_zero p ((derivation_eq_zero_iff hx).1 zero)
  refine Divisor.mem_approximable.2 ⟨g, fun P ↦ le_of_pow_le_pow_left₀ (NeZero.ne p) zero_le ?_⟩
  simpa [← sub_pow_char, ← exp_nsmul] using close P

variable (p) in
/-- **Tango's theorem, dual form.** Let the genus be at least two and `n > 0`. If `S` spans the
regular forms of weight `n p + 1`, then its image under the Cartier operator spans those of weight
`n + 1`. -/
theorem span_image_cartierOperator (hg : 2 ≤ genus k F) (pos : 0 < n) {S : Set F}
    (spans : span k S = pluricanonical k x (n * p + 1)) :
    span k (C '' S) = pluricanonical k x (n + 1) := by
  have regular : span k (C '' S) ≤ pluricanonical k x (n + 1) :=
    span_le.2 (Set.forall_mem_image.2 fun φ hφ ↦
      cartierOperator_mem_pluricanonical hx (spans.le (subset_span hφ)))
  have := finiteDimensional_of_le regular
  -- Let the repartition `α` kill the image; we show that it kills each `η` of weight `n + 1`.
  refine regular.antisymm fun η hη ↦ mem_of_forall_residuePairing_eq_zero hx fun α kills ↦ ?_
  -- Its `p`-th power kills `S`, so by duality it has class zero.
  let β : repartitions k F :=
    ⟨α.1 ^ p, Filter.Eventually.mono (f := .cofinite) α.2 fun P le ↦ P.ring.pow_mem le p⟩
  have zero : span k S ≤ (residuePairing x β).ker := span_le.2 fun φ hφ ↦ by
    have power : residuePairing x β φ = residuePairing x α (C φ) ^ p :=
      residuePairing_eq_pow p hx φ fun _ ↦ rfl
    simp [power, kills _ (subset_span ⟨φ, hφ, rfl⟩), NeZero.ne p]
  let K := divForm (diff k x)
  have frobenius : β ∈ (-(p • n • K)).approximable := by
    convert (forall_residuePairing_eq_zero_iff hx).1 (spans.ge.trans zero) using 2
    module
  -- By Tango's theorem for `D = n K`, so has `α`.
  have large : 2 * genus k F - 2 < p * (n • K).deg := by
    have weight : (2 : ℤ) ≤ p * n := by nlinarith [(Fact.out : p.Prime).two_le]
    rw [deg_nsmul_divForm hx]
    nlinarith only [weight, hg]
  refine (forall_residuePairing_eq_zero_iff hx).2 ?_ η hη
  simpa using tango_frobenius large (fun _ ↦ rfl) frobenius

end Curve
