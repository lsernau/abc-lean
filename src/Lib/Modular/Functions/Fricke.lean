import Lib.Modular.Hecke.Isogeny
import Lib.NumberField.Galois.RootsOfUnity

/-!
# The values of `℘` at torsion points

This file constructs the basic modular forms of level `N`: the values `℘ₐ(τ)`, divided by
`(2 π) ^ 2`, of the Weierstrass function of `ℤ + ℤ τ` at the `N`-torsion points `(a₀ - a₁ τ) / N`
(`torsionValue`). They have weight two and are permuted by `SL(2, ℤ)` (`torsionValue_smul`), and
they give the abscissae of the `N`-torsion points of an elliptic curve over `ℂ`
(`exists_isTorsionBasis`).

Summing `℘` over the horizontal rows `z + m τ + ℤ` shows that `℘ₐ = Gₐ - G₀` for the Eisenstein
series `Gₐ` of weight two (`hasQExpansion_torsionValue`). By Lipschitz's formula the coefficients of
`Gₐ` in `q_N = exp (2 π i τ / N)` are divisor sums of powers of `ζ_N = exp (2 π i / N)`; the
constant term, the row on the real axis, is a finite Fourier transform of the Bernoulli polynomial
`B₂`. So the coefficients lie in `(6 N)⁻² ℤ[ζ_N]`, and `ζ_N ↦ ζ_N ^ s` sends the series of
`(a₀, a₁)` to that of `(s a₀, a₁)`. `Lib.Modular.Forms.Arithmetic` deduces that `(6 N) ^ 2 ℘ₐ` is a
form over `ℤ`.

Reference: Shimura, Introduction to the Arithmetic Theory of Automorphic Functions, 1971, ch. 6;
Lang, Elliptic Functions, 1973, ch. 4, 6.
-/

open UpperHalfPlane ModularForm Matrix Real PeriodPair Function.Periodic
open ProfiniteInt (cyclotomic)
open ZMod (stdAddChar)
open scoped MatrixGroups LaurentSeries

namespace Modular

/-- The value `℘ₐ(τ) = ℘((a₀ - a₁ τ) / N) / (2 π) ^ 2` of the Weierstrass function of `ℤ + ℤ τ` at
an `N`-torsion point, a modular form of weight two and level `N`. The index `a = 0` gives the zero
function, and so does `N = 0`. -/
noncomputable def torsionValue (N : ℕ) (a : Fin 2 → ZMod N) (τ : ℍ) : ℂ :=
  ℘[periodPair τ] (latticePoint τ (fun i => (a i).val) / N) / (2 * π) ^ 2

@[simp] theorem torsionValue_zero {N : ℕ} (τ : ℍ) : torsionValue N 0 τ = 0 := by simp [torsionValue]

variable {N : ℕ} [NeZero N] {a b : Fin 2 → ZMod N} {v : Fin 2 → ℤ} {τ : ℍ} {M M' : MatMod N}

/-- The point `(v₀ - v₁ τ) / N` lies in `ℤ + ℤ τ` if and only if `v ≡ 0` modulo `N`. -/
theorem latticePoint_div_mem_iff :
    latticePoint τ v / N ∈ (periodPair τ).lattice ↔ (Int.cast ∘ v : Fin 2 → ZMod N) = 0 := by
  simp only [mem_periodPair_lattice, eq_div_iff (NeZero.ne (N : ℂ)), ← nsmul_eq_mul', ← map_nsmul,
    (latticePoint_injective τ).eq_iff]
  simp [funext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, Dvd.dvd, Classical.skolem,
    eq_comm (b := v _), -Fin.forall_fin_two]

/-- The value may be computed from any integer lift of the index. -/
theorem torsionValue_intCast (v : Fin 2 → ℤ) (τ : ℍ) : torsionValue N (Int.cast ∘ v) τ =
    ℘[periodPair τ] (latticePoint τ v / N) / (2 * π) ^ 2 := by
  rw [torsionValue, weierstrassP_eq_of_sub_mem]
  rw [← sub_div, ← map_sub, latticePoint_div_mem_iff]
  ext
  simp

/-- The transformation law of weight two: `℘_(g a)(g τ) = (c τ + d) ^ 2 ℘ₐ(τ)` for `g` in
`SL(2, ℤ)`. -/
theorem torsionValue_smul (g : SL(2, ℤ)) (a : Fin 2 → ZMod N) (τ : ℍ) :
    torsionValue N (reduce N g *ᵥ a) (g • τ) = denom g τ ^ 2 * torsionValue N a τ := by
  -- The automorphy factor carries the lattice of `g τ` onto that of `τ`.
  have homothety (v) : latticePoint τ v = denom g τ * latticePoint (g • τ) (g *ᵥ v) := by
    rw [ModularGroup.denom_apply, (isIsogeny_coe_iff.2 rfl).denom_mul_latticePoint,
      mulVec_mulVec, adjugate_mul, g.det_coe, one_smul, one_mulVec]
  have onto (z) : denom g τ * z ∈ (periodPair τ).lattice ↔ z ∈ (periodPair (g • τ)).lattice := by
    simp only [mem_periodPair_lattice, homothety, mul_right_inj' (denom_ne_zero g τ)]
    exact ((MulAction.surjective g).exists (p := (latticePoint _ · = z))).symm
  obtain ⟨v, rfl⟩ : ∃ v : Fin 2 → ℤ, Int.cast ∘ v = a := ZMod.intCast_surjective.comp_left a
  rw [reduce_mulVec, torsionValue_intCast, torsionValue_intCast, homothety, mul_div_assoc,
    weierstrassP_mul (denom_ne_zero g τ) onto]
  field [denom_ne_zero g τ]

/-! ### The values as abscissae -/

section Abscissae

open WeierstrassCurve Affine.Point Classical

/-- The homomorphism `e` is an isomorphism from `(ℤ / N) ^ 2` onto the `N`-torsion of the abelian
group `A`: a full level `N` structure. -/
def _root_.WeierstrassCurve.IsTorsionBasis {A : Type*} [AddCommGroup A]
    (e : (Fin 2 → ZMod N) →+ A) : Prop :=
  Function.Injective e ∧ ∀ T, N • T = 0 → T ∈ e.range

/-- **The torsion of a curve over `ℂ`.** Let `W` come from the curve of `τ` by a change of variables
with the scaling `u`. Then there is an isomorphism `e` from `(ℤ / N) ^ 2` onto its `N`-torsion such
that `e a` has the abscissa `℘ₐ(τ) / u ^ 2 - b₂ / 12` for every `a ≠ 0`. -/
theorem exists_isTorsionBasis {W : WeierstrassCurve ℂ} [W.IsElliptic] {C : VariableChange ℂ}
    (hC : C • weierstrassCurve τ = W) (N : ℕ) [NeZero N] :
    ∃ e : (Fin 2 → ZMod N) →+ W.toAffine.Point, IsTorsionBasis e ∧
      ∀ a ≠ 0, ∃ y hxy, e a = .some (torsionValue N a τ / C.u.1 ^ 2 - W.b₂ / 12) y hxy := by
  -- The uniformisation `φ` has the kernel `ℤ + ℤ τ`. So `v ↦ φ ((v₀ - v₁ τ) / N)` has the same
  -- kernel as the reduction `r` modulo `N`, and factors through it.
  obtain ⟨φ, onto, ker, abscissa⟩ := exists_uniformisation hC
  let r := (Int.castAddHom (ZMod N)).compLeft (Fin 2)
  have r_onto : Function.Surjective r := ZMod.intCast_surjective.comp_left
  have zero_iff (v) : φ (latticePoint τ v / N) = 0 ↔ r v = 0 :=
    (ker _).trans latticePoint_div_mem_iff
  let e := r.liftOfSurjective r_onto ⟨.mk' (fun v => φ (latticePoint τ v / N))
    (by simp only [map_add, add_div, implies_true]), fun v => (zero_iff v).2⟩
  have e_eq (v) : e (r v) = φ (latticePoint τ v / N) := r.liftOfRightInverse_comp_apply ..
  refine ⟨e, ⟨?injective, fun T torsion => ?onto⟩, r_onto.forall.2 fun v hv => ?abscissa⟩
  case injective =>
    simp only [injective_iff_map_eq_zero', r_onto.forall, e_eq, zero_iff, forall_const]
  case onto =>
    obtain ⟨w, rfl⟩ := onto T
    obtain ⟨v, rfl⟩ : ∃ v, latticePoint τ v / N = w := by
      simpa only [← map_nsmul, ker, mem_periodPair_lattice, div_eq_iff (NeZero.ne (N : ℂ)),
        nsmul_eq_mul'] using torsion
    exact ⟨r v, e_eq v⟩
  case abscissa =>
    rw [e_eq, show r v = Int.cast ∘ v from rfl, torsionValue_intCast, div_div, ← mul_pow]
    exact abscissa _ (latticePoint_div_mem_iff.not.2 hv)

/-- The function `℘` takes the same value at two nonzero torsion points if and only if they are
equal up to sign. -/
theorem torsionValue_eq_iff (ha : a ≠ 0) (hb : b ≠ 0) :
    torsionValue N a τ = torsionValue N b τ ↔ a = b ∨ a = -b := by
  -- They are the abscissae of the points `e a` and `e b` of a curve, and two points have the same
  -- abscissa if and only if they are equal up to sign.
  obtain ⟨e, ⟨injective, -⟩, abscissa⟩ := exists_isTorsionBasis (one_smul _ (weierstrassCurve τ)) N
  choose y hy point using abscissa
  simp only [← injective.eq_iff, map_neg, point a ha, point b hb, ← X_eq_iff]
  simp

end Abscissae

/-! ### Matrices up to sign -/

/-- Two homomorphisms that agree up to sign at each point agree up to sign, since no group is the
union of two proper subgroups. -/
theorem _root_.AddMonoidHom.eq_or_eq_neg {A B : Type*} [AddGroup A] [AddCommGroup B] {f g : A →+ B}
    (sign : ∀ a, f a = g a ∨ f a = -g a) : (∀ a, f a = g a) ∨ ∀ a, f a = -g a := by
  have cover : ((⊤ : AddSubgroup A) : Set A) ⊆ f.eqLocus g ∪ f.eqLocus (-g) := fun a _ => sign a
  exact (AddSubgroupClass.subset_union.1 cover).imp (fun h _ => h trivial) fun h _ => h trivial

omit [NeZero N] in
/-- If `M` and `M'` have the same kernel on `(ℤ / N) ^ 2` and `M a = ± M' a` for every `a` outside
it, then `M = ± M'`. -/
theorem eq_or_eq_neg_of_mulVec (zero_iff : ∀ a, M *ᵥ a = 0 ↔ M' *ᵥ a = 0)
    (h : ∀ a, M *ᵥ a ≠ 0 → M' *ᵥ a ≠ 0 → M *ᵥ a = M' *ᵥ a ∨ M *ᵥ a = -(M' *ᵥ a)) :
    M = M' ∨ M = -M' := by
  have sign (a) : M *ᵥ a = M' *ᵥ a ∨ M *ᵥ a = -(M' *ᵥ a) := by
    by_cases zero : M *ᵥ a = 0
    · simp [zero, (zero_iff a).1 zero]
    · exact h a zero ((zero_iff a).not.1 zero)
  simp only [ext_iff_mulVec, neg_mulVec]
  exact AddMonoidHom.eq_or_eq_neg (f := M.mulVecLin.toAddMonoidHom)
    (g := M'.mulVecLin.toAddMonoidHom) sign

/-! ### The rows of `℘` -/

/-- A series over the integers of the class `t` modulo `N` is a series over the `v + N j`, for any
representative `v` of `t`. -/
theorem _root_.HasSum.comp_of_intCast_eq {f : ℤ → ℂ} {s : ℂ} {t : ZMod N}
    (h : HasSum (fun n : ℤ => if n = t then f n else 0) s) (v : ℤ) (hv : v = t) :
    HasSum (fun j : ℤ => f (v + N * j)) s := by
  subst hv
  rw [← (Equiv.addLeft v).hasSum_iff] at h
  simpa [Function.comp_def, ZMod.intCast_zmod_eq_zero_iff_dvd, hasSum_ite_dvd_iff, NeZero.ne]
    using h

/-- The row `∑ₙ (z + n)⁻²` of a lattice sum, divided by `(2 π) ^ 2`. A term `1 / 0` counts as `0`,
as it does in the definition of `℘`. -/
noncomputable def rowSum (z : ℂ) : ℂ := (∑' n : ℤ, 1 / (z + n) ^ 2) / (2 * π) ^ 2

theorem summable_row (z : ℂ) : Summable fun n : ℤ => 1 / (z + n) ^ 2 := by
  simpa using EisensteinSeries.linear_right_summable z 1 le_rfl

theorem rowSum_neg (z : ℂ) : rowSum (-z) = rowSum z := by
  rw [rowSum, ← tsum_comp_neg]
  simp only [Int.cast_neg, ← neg_add, neg_sq, rowSum]

/-- The series for `℘(z) / (2 π) ^ 2` summed by rows: the `m`-th term is the sum over `z + m τ + ℤ`
minus the sum over `m τ + ℤ`. -/
theorem hasSum_rowSum_weierstrassP (τ : ℍ) (z : ℂ) :
    HasSum (fun m : ℤ => rowSum (z + m * τ) - rowSum (m * τ))
      (℘[periodPair τ] z / (2 * π) ^ 2) := by
  -- Write `℘(z) = ℘(-z)` as a sum over the lattice points `m τ + n` and sum over `n` first.
  have double : HasSum (fun x : ℤ × ℤ => 1 / (z + x.1 * τ + x.2) ^ 2 - 1 / (x.1 * τ + x.2 : ℂ) ^ 2)
      (℘[periodPair τ] (-z)) := by
    let e := (periodPair τ).latticeEquivProd.symm.toEquiv
    refine (e.hasSum_iff.2 ((periodPair τ).hasSum_weierstrassP (-z))).congr_fun fun x => ?_
    simp [e, coe_latticeEquivProd_symm]
    ring
  have rows := double.prod_fiberwise fun m =>
    (summable_row (z + m * τ)).hasSum.sub (summable_row (m * τ)).hasSum
  simpa only [rowSum, sub_div, weierstrassP_neg] using rows.div_const ((2 * π : ℂ) ^ 2)

/-- **Lipschitz's formula** for the exponent two. For `r > 0` the row through `(t + r τ) / N` is the
sum of `-k ζ_N ^ (t k) q_N ^ (r k)` over `k > 0`. -/
theorem hasSum_rowSum (t : ℤ) (r : ℕ+) (τ : ℍ) :
    HasSum (fun k : ℕ+ => -k * stdAddChar (t * k : ZMod N) * qParam N τ ^ (r * k : ℕ))
      (rowSum ((t + r * τ) / N)) := by
  -- Mathlib has the formula in `exp (2 π i z) = ζ_N ^ t q_N ^ r`.
  let z : ℍ := ⟨(t + r * τ) / N, by simp [τ.im_pos, NeZero.pos]⟩
  have upper : HasSum (fun k : ℕ+ => -(k * qParam 1 z ^ (k : ℕ))) (rowSum z) := by
    rw [rowSum, EisensteinSeries.qExpansion_identity_pnat (k := 1) le_rfl z]
    simpa [qParam, mul_pow, neg_div] using (summable_pnat_iff_summable_nat.2
      (hasSum_coe_mul_geometric_of_norm_lt_one (norm_qParam_lt_one 1 z)).summable).hasSum.neg
  have power (k : ℕ) : qParam 1 z ^ k = stdAddChar (t * k : ZMod N) * qParam N τ ^ (r * k) := by
    rw [← Int.cast_natCast (R := ZMod N), ← Int.cast_mul, ZMod.stdAddChar_coe]
    simp only [qParam, ← Complex.exp_nat_mul, ← Complex.exp_add, z]
    push_cast
    ring_nf
  simpa only [power, mul_assoc, neg_mul] using upper

/-- The rows on the real axis are the finite Fourier transform of the Bernoulli polynomial
`B₂(x) = x ^ 2 - x + 1 / 6`: the row through `t / N` is the sum of `(N / 2) B₂(k / N) ζ_N ^ (-t k)`
over `0 ≤ k < N`. -/
theorem rowSum_val_div (t : ZMod N) : rowSum (t.val / N) =
    ∑ k : ZMod N, N / 2 * (bernoulliFun 2 (k.val / N) : ℂ) * stdAddChar (-(t * k)) := by
  -- Take the Fourier series of `B₂` at the points `k / N`.
  have bernoulli (k : ZMod N) :
      HasSum (fun n : ℤ => N / (2 * π * n) ^ 2 * stdAddChar (n * k : ZMod N))
        (N / 2 * (bernoulliFun 2 (k.val / N) : ℂ)) := by
    have series := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun le_rfl (x := k.val / N)
      ⟨by positivity, div_le_one_of_le₀ (mod_cast k.val_lt.le) N.cast_nonneg⟩
    have character (n : ℤ) : fourier n (ZMod.toAddCircle k) = stdAddChar (n * k : ZMod N) := by
      rw [fourier_apply, ← map_zsmul, zsmul_eq_mul]
      rfl
    simp only [← ZMod.toAddCircle_apply, character, mul_pow, Complex.I_sq] at series
    convert series.mul_left (N / (2 * π) ^ 2 : ℂ) using 1
    · exact funext fun n => by ring
    · simp [field, -bernoulliFun_two]
  -- By the orthogonality of characters, only the terms with `n = t + N j` remain in the transform.
  have orthogonal (n : ℤ) : ∑ k, stdAddChar (n * k : ZMod N) * stdAddChar (-(t * k)) =
      if n = t then (N : ℂ) else 0 := by
    simp only [← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← sub_mul, mul_comm (n - t),
      sum_stdAddChar, sub_eq_zero]
  have transform : HasSum (fun n : ℤ => if n = t then N / (2 * π * n : ℂ) ^ 2 * N else 0)
      (∑ k : ZMod N, N / 2 * (bernoulliFun 2 (k.val / N) : ℂ) * stdAddChar (-(t * k))) := by
    simpa only [mul_assoc _ (stdAddChar _), ← Finset.mul_sum, orthogonal, mul_ite, mul_zero] using
      hasSum_sum (s := .univ) fun k _ => (bernoulli k).mul_right (stdAddChar (-(t * k)))
  rw [← (transform.comp_of_intCast_eq t.val (by simp)).tsum_eq, rowSum, ← tsum_div_const]
  exact tsum_congr fun j => by push_cast; field [NeZero.ne (N : ℂ)]

/-! ### The expansion at a torsion point -/

/-- The twisted divisor sum `-∑ k ζ_N ^ (t k)`, over the factorisations `n = r k` with `r ≡ b`
modulo `N`; for `N = 1` it is `-σ₁(n)`. It is the coefficient of `q_N ^ n` in the sum of the rows
through the `(t + r τ) / N` with `r > 0` and `r ≡ b`. -/
noncomputable def twistedSigma (t b : ZMod N) (n : ℕ) : ℂ :=
  ∑ x ∈ n.divisorsAntidiagonal, if x.1 = b then -x.2 * stdAddChar (t * x.2 : ZMod N) else 0

/-- The sum of the rows through the `(t + r τ) / N` with `r > 0` and `r ≡ b` modulo `N` converges,
and it equals the power series in `q_N` with the coefficients `twistedSigma t b`. -/
theorem exists_hasSum_twistedSigma (t : ℤ) (b : ZMod N) (τ : ℍ) : ∃ s,
    HasSum (fun r : ℕ+ => if r = b then rowSum ((t + r * τ) / N) else 0) s ∧
    HasSum (fun n : ℕ+ => twistedSigma t b n * qParam N τ ^ (n : ℕ)) s := by
  -- Lipschitz's formula gives a double series, which is then summed by the value of `r k`.
  let term (x : ℕ+ × ℕ+) :=
    if x.1 = b then -x.2 * stdAddChar (t * x.2 : ZMod N) * qParam N τ ^ (x.1 * x.2 : ℕ) else 0
  obtain ⟨s, double⟩ : Summable term :=
    (summable_prod_mul_pow 1 ((norm_norm _).trans_lt (norm_qParam_lt_one N τ))).of_norm_bounded
      fun x => by by_cases h : x.1 = b <;> simp [term, h]
  refine ⟨s, double.prod_fiberwise fun r => ?_,
    (sigmaAntidiagonalEquivProd.hasSum_iff.2 double).sigma fun n => ?_⟩
  · -- The terms with a given `r` add up to a row.
    by_cases h : r = b <;> simp only [term, h, reduceIte, hasSum_rowSum, hasSum_zero]
  · -- The terms with `r k = n` add up to a divisor sum times `q_N ^ n`.
    rw [twistedSigma, Finset.sum_mul, ← Finset.sum_coe_sort]
    convert hasSum_fintype _ with x
    simp [term, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors,
      (Nat.mem_divisorsAntidiagonal.1 x.2).1]

/-- The coefficient of `q_N ^ n` in the Eisenstein series `Gₐ` of weight two, which is the sum of
the rows through `(a₀ + r τ) / N` with `r ≡ -a₁` modulo `N`. The constant term is the row on the
real axis, if there is one. The other two terms come from the rows above and below the axis. -/
noncomputable def eisensteinCoeff (a : Fin 2 → ZMod N) (n : ℕ) : ℂ :=
  if n = 0 then (if a 1 = 0 then rowSum ((a 0).val / N) else 0)
  else twistedSigma (a 0) (-a 1) n + twistedSigma (-a 0) (a 1) n

/-- **The expansion of the Eisenstein series `Gₐ` of weight two.** The sum over `m` of
`rowSum ((a₀ - a₁ τ) / N + m τ)` converges, and it equals the power series in `q_N` with the
coefficients `eisensteinCoeff a`. -/
theorem exists_hasSum_eisensteinCoeff (a : Fin 2 → ZMod N) (τ : ℍ) : ∃ s,
    HasSum (fun m : ℤ => rowSum (latticePoint τ (fun i => (a i).val) / N + m * τ)) s ∧
    HasSum (fun n : ℕ => eisensteinCoeff a n * qParam N τ ^ n) s := by
  -- These are the points `(a₀ + r τ) / N` with `r ≡ -a₁`. Reflect those with `r < 0`.
  let row (r : ℤ) := if r = -a 1 then rowSum (((a 0).val + r * τ) / N) else 0
  obtain ⟨s, above, powers⟩ := exists_hasSum_twistedSigma (a 0).val (-a 1) τ
  obtain ⟨s', below, powers'⟩ := exists_hasSum_twistedSigma (-(a 0).val) (a 1) τ
  replace above : HasSum (fun r : ℕ+ => row r) s := by simpa [row] using above
  replace below : HasSum (fun r : ℕ+ => row (-r)) s' := below.congr_fun fun r => by
    rw [← rowSum_neg]
    simp [row, ← neg_div, add_comm]
  have rows : HasSum row (s + row 0 + s') := .of_add_one_of_neg_add_one
    (hasSum_pnat_iff_hasSum_succ (f := (row ·)).1 above)
    (hasSum_pnat_iff_hasSum_succ (f := (row <| -·)).1 below)
  refine ⟨s + row 0 + s', ?_, ?_⟩
  · -- Put `r = -a₁ + N m`.
    convert rows.comp_of_intCast_eq (-(a 1).val) (by simp) using 3
    push_cast [latticePoint_apply]
    field [NeZero.ne (N : ℂ)]
  · -- The row on the real axis is the constant term.
    have constant : row 0 = eisensteinCoeff a 0 * qParam N τ ^ 0 := by
      simp [eisensteinCoeff, row, -ZMod.natCast_val]
    rw [add_right_comm, constant]
    exact hasSum_pnat_iff.1 (by simpa [eisensteinCoeff, add_mul] using powers.add powers')

/-- **The expansion of `℘` at a torsion point**: `℘ₐ = Gₐ - G₀` as power series in `q_N`. -/
theorem hasQExpansion_torsionValue (a : Fin 2 → ZMod N) : HasQExpansion N (torsionValue N a)
    (.ofPowerSeries ℤ ℂ (.mk (eisensteinCoeff a - eisensteinCoeff (N := N) 0))) := by
  refine hasQExpansion_ofPowerSeries_iff.2 fun τ => ?_
  obtain ⟨s, rows, powers⟩ := exists_hasSum_eisensteinCoeff a τ
  obtain ⟨s₀, rows₀, powers₀⟩ := exists_hasSum_eisensteinCoeff (N := N) 0 τ
  have value : torsionValue N a τ = s - s₀ :=
    (hasSum_rowSum_weierstrassP τ _).unique (rows.sub (by simpa using rows₀))
  simpa [value, sub_mul] using powers.sub powers₀

/-! ### Arithmetic of the coefficients -/

/-- The coefficients `eisensteinCoeff a n` lie in `(6 N)⁻² ℤ[ζ_N]`. The denominator comes from the
constant term. -/
theorem mul_eisensteinCoeff_mem_cyclotomicIntegers (a : Fin 2 → ZMod N) (n : ℕ) :
    (6 * N) ^ 2 * eisensteinCoeff a n ∈ cyclotomicIntegers N := by
  set R := cyclotomicIntegers N
  unfold eisensteinCoeff
  split_ifs
  · -- The row on the real axis is a combination of roots of unity with rational coefficients.
    have integer (k : ZMod N) : (6 * N) ^ 2 * (N / 2 * (bernoulliFun 2 (k.val / N) : ℂ)) =
        (3 * N * (6 * k.val ^ 2 - 6 * k.val * N + N ^ 2) : ℤ) := by
      push_cast [bernoulliFun_two]
      field [NeZero.ne (N : ℂ)]
    rw [rowSum_val_div, Finset.mul_sum]
    refine sum_mem fun k _ => ?_
    rw [← mul_assoc, integer]
    exact mul_mem (intCast_mem R _) (stdAddChar_mem_cyclotomicIntegers _)
  · simp
  · -- A divisor sum is a combination of roots of unity with integer coefficients.
    have mem (t b : ZMod N) : twistedSigma t b n ∈ R :=
      sum_mem (by simp [ite_mem, mul_mem, R, stdAddChar_mem_cyclotomicIntegers])
    exact mul_mem (mod_cast natCast_mem R ((6 * N) ^ 2)) (add_mem (mem _ _) (mem _ _))

variable (N) in
/-- The matrix `diag(s, 1)`, where `s` is the cyclotomic character of `σ` modulo `N`, so that
`σ ζ_N = ζ_N ^ s`. Through it the automorphism `σ` of `ℂ`, applied to the coefficients of
`q`-expansions, permutes the `N`-torsion points. -/
noncomputable abbrev cyclotomicMatrix (σ : ℂ ≃+* ℂ) : MatMod N :=
  !![(cyclotomic σ).reduce N, 0; 0, 1]

/-- If `σ ζ_N = ζ_N ^ s`, then `σ` sends the coefficients of `(a₀, a₁)` to those of `(s a₀, a₁)`. -/
theorem map_eisensteinCoeff (σ : ℂ ≃+* ℂ) (a : Fin 2 → ZMod N) (n : ℕ) :
    σ (eisensteinCoeff a n) = eisensteinCoeff (cyclotomicMatrix N σ *ᵥ a) n := by
  -- In each term `σ` replaces the root of unity `ζ_N ^ t` by `ζ_N ^ (s t)`.
  let s := (cyclotomic σ).reduce N
  have real_row (t : ZMod N) : σ (rowSum (t.val / N)) = rowSum ((s * t).val / N) := by
    simp [rowSum_val_div, bernoulliFun_two, map_stdAddChar, mul_assoc, map_ofNat, s,
      -ZMod.natCast_val]
  have divisor_sum (t b) : σ (twistedSigma t b n) = twistedSigma (s * t) b n := by
    simp [twistedSigma, apply_ite σ, map_stdAddChar, mul_assoc, s]
  -- The image of `a` is `(s a₀, a₁)`; match the three terms of `eisensteinCoeff`.
  simp [eisensteinCoeff, apply_ite σ, real_row, divisor_sum, s, vecHead, vecTail,
    -ZMod.natCast_val]

end Modular
