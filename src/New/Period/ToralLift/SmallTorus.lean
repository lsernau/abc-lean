import Lib.Chevalley.Torus.Density
import Lib.LinearAlgebra.Subspace.Avoidance
import Lib.Valuation.Gauss.Norm

/-!
# A maximal torus near the standard lattice

This file finds regular vectors whose centraliser is a maximal torus near the standard lattice.
`CommonTorus` puts a self-isogeny and the Frobenius of a point modulo `p` into such a torus,
`RationalLift` lifts the point along it, and nearness makes the degree of the isogeny to the lift
small. `H` is a split semisimple Lie algebra over `ℤ` of dimension `n`, with adjoint group `G` and
standard torus `T`; `p` is large, and `v` identifies `ℂ` with `ℂ_p`. A *frame* `ϱ ∈ G(ℂ)` gives the
torus `ϱ T ϱ⁻¹`. It is *near* the lattice if `ϱ` and `ϱ⁻¹` have small denominators
(`IsBoundedWithInverse`). In `SL₂` the torus with eigenvectors `(1, 0)`, `(1, p ^ N)` is not near.

* `exists_mulVec_eq_of_one_le_abs_discriminant`: if the product of the roots at a vector `a` is
  `p`-adically large, the centraliser of `a` has a frame with at most a power of the denominator of
  `a`.
* `isDiagonalizable_and_exists_regular`: a point of `G(ℚ_p)` whose eigenvalue `1` is semisimple
  fixes such a vector, the projection of an integer vector. So it lies in a torus.
-/

open Matrix

variable {n p : ℕ} [Fact p.Prime] {H : ChevalleyLattice n} {v : PadicPlace p} {ϱ : GL (Fin n) ℂ}

/-! ### Three `p`-adic lemmas -/

open MvPolynomial IsLocalRing in
/-- A polynomial of total degree `< p` is at least as large `p`-adically at some point with
coordinates among `0, …, p` as at a given integral point. -/
theorem PadicPlace.exists_abs_eval_le {P : MvPolynomial (Fin n) ℂ}
    (degree : P.totalDegree < p) {y : Fin n → ℂ}
    (hy : ∀ i, y i ∈ v.ring) : ∃ t ≤ (p : Fin n → ℕ), v.abs (eval y P) ≤
      v.abs (eval (Nat.cast ∘ t) P) := by
  -- `P` attains its Gauss norm off a hypersurface `R = 0` of degree less than `p` over the residue
  -- field, and that hypersurface misses some point `t` over `𝔽_p`.
  obtain ⟨R, ne, degree_le, large⟩ := v.ring.maximum_principle P
  have distinct : Set.InjOn (Nat.cast : ℕ → v.Residue) (Set.Iic P.totalDegree) :=
    (CharP.natCast_injOn_Iio v.Residue p).mono (Set.Iic_subset_Iio.2 degree)
  obtain ⟨t, le, off⟩ := exists_eval_add_natCast_ne_zero ne degree_le distinct 0
  have coeff_le : ∀ m, v.ring.valuation (P.coeff m) ≤ v.ring.valuation (eval (Nat.cast ∘ t) P) :=
    large (Nat.cast ∘ t) (by simpa [Function.comp_def] using off)
  exact ⟨t, fun i ↦ (le i).trans degree.le, ring_valuation_le_iff.1 <|
    v.ring.valuation.map_aeval_le (R := ℂ) coeff_le fun i ↦ v.ring.valuation_le_one ⟨_, hy i⟩⟩

open Filter Topology in
/-- Finitely many polynomials that are `p`-adically small at `1` are small at infinitely many points
at once. -/
theorem PadicPlace.frequently_abs_eval_lt_one {ι} {S : Set ι} (finite : S.Finite)
    {Q : ι → Polynomial ℂ} (small : ∀ i, v.abs ((Q i).eval 1) < 1) :
    ∃ᶠ s in cofinite, ∀ i ∈ S, v.abs ((Q i).eval s) < 1 := by
  -- Read in `ℂ_p`, they are small on a neighbourhood of `1`, which is infinite.
  have near : ∀ᶠ s in 𝓝 (v 1), ∀ i ∈ S, ‖(Q i).eval₂ v.toRingHom s‖ < 1 :=
    (eventually_all_finite finite).2 fun i _ ↦
      ((Q i).continuous_eval₂ _).norm.continuousAt.eventually_lt_const (by simpa using! small i)
  simpa [frequently_cofinite_iff_infinite, -RingEquiv.toRingHom_eq_coe] using!
    (infinite_of_mem_nhds _ near).preimage (f := v.toRingHom) (by simp)

/-- A root of unity that is closer to `1` than `|p|`, at a place over `p`, is `1`. -/
theorem PadicPlace.eq_one_of_pow_eq_one {ζ : ℂ} {r : ℕ} (pos : 0 < r) (root : ζ ^ r = 1)
    (close : v.abs (ζ - 1) < (p : ℝ)⁻¹) : ζ = 1 := by
  -- Write `ζ = exp y`. Then `r y` is the logarithm of `1`.
  obtain ⟨y, hy, eq⟩ := Padic.exists_exp_eq (p := p) (g := v ζ)
    (by simpa [abs_apply] using close)
  have multiple : r • y = 0 := ((Padic.hasPadicLog_exp hy).pow r).unique
    (by simpa [eq, ← map_pow, root] using HasPadicLog.one)
  obtain rfl : y = 0 := by simpa [pos.ne'] using multiple
  simpa using eq.symm

namespace ChevalleyLattice

/-!
### Vectors of large discriminant

The *discriminant* `H.discriminant x` is a coefficient of the characteristic polynomial of `ad x`.
It is a polynomial in `x` that on the Cartan subalgebra `𝔥` is, up to sign, the product of the
roots. Where it is `p`-adically large, the centraliser of an integral `x` is a torus near the
lattice. Below, `H.coweight ℂ 1` is the sum of the fundamental coweights, a regular vector of `𝔥`,
and `H.nilradical ℂ 1 ⊤` is the span of the positive root vectors.
-/

/-- A point of the torus `ϱ T ϱ⁻¹` is diagonal in the basis `ϱ`. -/
theorem exists_eq_conjDiagonal {g} (mem : ϱ⁻¹ * g * ϱ ∈ H.torus ℂ) :
    ∃ d, g.1 = conjDiagonal ϱ d := by
  obtain ⟨d, eq⟩ := H.isLargeCharacteristic_of_charZero.exists_eq_diagonal_of_mem_torus mem
  exact ⟨(d ·), by simp [conjDiagonal_apply, ← eq, mul_assoc]⟩

variable (lt : H.characteristicBound < p)
include lt

open Polynomial in
/-- Let `p` exceed the characteristic bound of `H`, let `ϱ` be an automorphism of `H` over `ℂ`, `g`
a point of the torus `ϱ T ϱ⁻¹` and `f` a polynomial with `f(1) = 1`. For some vector `z` with
coordinates among `0, …, p`, the discriminant of `f(g) z` has absolute value at least `1` at `v`. -/
theorem exists_one_le_abs_discriminant_of_mem_torus (hϱ : ϱ ∈ H.autGroup ℂ) {g}
    (mem : ϱ⁻¹ * g * ϱ ∈ H.torus ℂ) {f : ℂ[X]} (one : f.eval 1 = 1) :
    ∃ z ≤ (p : Fin n → ℕ), 1 ≤ v.abs (H.discriminant (f.aeval g.1 *ᵥ Nat.cast ∘ z)) := by
  -- The map `A = f(g)` fixes `ϱ h` and is diagonal in the basis `ϱ`, with entries `χ`. So it takes
  -- an integral `y = ϱ (h + x)` to `ϱ (h + χ x)`, which is a conjugate `ϱ r h`. The discriminant
  -- of `h` is a unit.
  obtain ⟨x, hx, integral⟩ := (isLargeCharacteristic_of_lt v.ring lt).exists_mulVec_coweight_add_mem
    (mem_gradedAut_top hϱ)
  set h := H.coweight ℂ 1
  set y := ϱ.1 *ᵥ (h + x)
  set A := f.aeval g.1
  obtain ⟨d, eq⟩ := exists_eq_conjDiagonal mem
  let χ := f.aeval d
  have fixes : g.1 *ᵥ ϱ.1 *ᵥ h = (1 : ℂ) • ϱ.1 *ᵥ h := by
    simpa [mul_assoc] using congrArg ϱ.1.mulVec <| H.isLargeCharacteristic_of_charZero
      |>.mulVec_eq_self_of_mem_torus mem (coweight_mem_weightSpace_zero 1)
  have image : A *ᵥ y = ϱ.1 *ᵥ (h + χ * x) := by
    simp only [A, y, mulVec_add]
    rw [aeval_mulVec_eq_eval_smul fixes, one, one_smul, eq, f.aeval_algHom_apply,
      conjDiagonal_mulVec_mulVec]
  obtain ⟨r, hr, moves : r.1 *ᵥ h = h + χ * x⟩ :=
    H.isLargeCharacteristic_of_charZero.exists_mulVec_coweight_one_eq (x := χ * x)
      fun i hi ↦ mul_eq_zero_of_right _ (hx i hi)
  have unit : v.abs (H.discriminant h) = 1 := by
    unfold h
    rw [← comp_coweight v.ring.subtype, ← map_discriminant]
    exact AbsoluteValue.isUnit_iff_eq_one.1
      (isLargeCharacteristic_of_lt v.ring lt).isUnit_discriminant_coweight_one
  have value : v.abs (H.discriminant (A *ᵥ y)) = 1 := by
    rw [image, ← moves, discriminant_mulVec hϱ,
      discriminant_mulVec (unipotentRadical_le_gradedAut hr).1, unit]
  -- It is a polynomial `P` of degree `n - H.rank < p` in the vector, so as large at an integer
  -- vector.
  let φ := toLin'.toLinearMap ∘ₗ H.ad ℂ ∘ₗ A.mulVecLin
  let b := Pi.basisFun ℂ (Fin n)
  let P := (φ.polyCharpoly b).coeff H.rank
  have eval (y) : P.eval y = H.discriminant (A *ᵥ y) :=
    (φ.polyCharpoly_coeff_eval b y H.rank).trans congr($(charpoly_toLin' _).coeff H.rank)
  have degree : P.totalDegree < p :=
    (φ.polyCharpoly_coeff_isHomogeneous b H.rank (n - H.rank)
      (by simp [H.rank_le_dim])).totalDegree_le.trans_lt
      (by unfold characteristicBound at lt; omega)
  simpa only [eval, value] using v.exists_abs_eval_le degree integral

/-- **A vector of large discriminant has a centraliser near the lattice.** Let `p` be large, let
`p ^ e` clear the denominators of `a`, and let the discriminant of `a` have absolute value at least
`1` at `v`. Then `a = ϱ h`, for some regular `h ∈ 𝔥` and some `ϱ ∈ G(ℂ)` such that
`p ^ (n² e)` clears the denominators of `ϱ` and `ϱ⁻¹`. -/
theorem exists_mulVec_eq_of_one_le_abs_discriminant {a} {e : ℕ}
    (small : v.abs.supNorm a ≤ p ^ e) (large : 1 ≤ v.abs (H.discriminant a)) :
    ∃ ϱ ∈ H.identityComponent ℂ, ∃ h, H.kerAd h ≤ H.weightSpace ℂ {0} ∧ ϱ.1 *ᵥ h = a ∧
      v.abs.IsBoundedWithInverse (p ^ (n * (e * n))) ϱ := by
  -- Let `a = ϱ h`. The image of the coweight `1` under `ϱ` measures the distance of the torus from
  -- the lattice. It is `P y`, for an integral `y` and the projection `P` onto the kernel `ϱ 𝔥` of
  -- `ad a`.
  obtain ⟨ϱ, hϱ, h, regular, rfl⟩ :=
    exists_mulVec_eq_of_discriminant_ne_zero (v.abs.pos_iff.1 (one_pos.trans_le large))
  have cartan := regular (lie_self h)
  let α := (H.ad ℂ h).diag
  have root_iff (i) : α i = 0 ↔ H.wt i = 0 := ad_apply_eq_zero_iff regular
  let P := (conjDiagonal ϱ α).eigenProj 0
  obtain ⟨x, hx, integral⟩ := (isLargeCharacteristic_of_lt v.ring lt).exists_mulVec_coweight_add_mem
    (mem_gradedAut_top hϱ.1)
  set y := ϱ.1 *ᵥ (H.coweight ℂ 1 + x)
  have y_le : v.abs.supNorm y ≤ 1 := (v.abs.supNorm_le_iff zero_le_one).2 integral
  have image : P *ᵥ y = ϱ.1 *ᵥ H.coweight ℂ 1 := by
    -- In the basis `ϱ`, it keeps the coordinates of weight zero and kills the others.
    simp only [P, y, eigenProj, applyFun_conjDiagonal, conjDiagonal_mulVec_mulVec]
    refine congrArg _ (funext fun i ↦ ?_)
    by_cases zero : H.wt i = 0
    · simp [(root_iff i).2 zero, show x i = 0 from hx i (by simp [zero])]
    · simp [root_iff, zero, coweight_apply_eq_zero zero]
  -- Lagrange's formula bounds `P`, and the product of its denominators is the discriminant.
  have diagonal : H.ad ℂ (ϱ.1 *ᵥ h) = conjDiagonal ϱ α := by
    rw [conjDiagonal_apply, (isDiag_ad cartan).diagonal_diag, hϱ.1.ad_mulVec_eq_conj h ϱ.mul_inv]
  have norm_le : v.abs.matrixNorm (conjDiagonal ϱ α) ≤ p ^ e := by
    grw [← diagonal, H.matrixNorm_ad_le, small]
  have coweight_le := calc v.abs.supNorm (ϱ.1 *ᵥ H.coweight ℂ 1)
    _ ≤ v.abs.matrixNorm P := by
        grw [← image, v.abs.supNorm_mulVec_le_of_le le_rfl, y_le, mul_one]
        exact v.abs.matrixNorm_nonneg
    _ ≤ ∏ i with α i ≠ 0, p ^ e / v.abs (0 - α i) := matrixNorm_eigenProj_conjDiagonal_le norm_le 0
    _ = (∏ i with ¬ H.wt i = 0, (p : ℝ) ^ e) / v.abs (H.discriminant (ϱ.1 *ᵥ h)) := by
        simp only [ne_eq, root_iff]
        simp [discriminant_mulVec hϱ.1, discriminant_eq_prod cartan, α]
    _ ≤ p ^ (e * n) := by
        grw [pow_mul, ← large, div_one, Finset.prod_const, card_finset_fin_le]
        exact_mod_cast NeZero.one_le
  -- So the torus has a frame `ϱ t` with small denominators.
  obtain ⟨t, ht, near⟩ := exists_isBoundedWithInverse lt hϱ.1 coweight_le
  refine ⟨ϱ * t, mul_mem hϱ (torus_le_identityComponent ht), h, regular, ?_, near⟩
  rw [Units.val_mul, ← mulVec_mulVec,
    H.isLargeCharacteristic_of_charZero.mulVec_eq_self_of_mem_torus ht cartan]

open Polynomial in
/-- Let `p` be large, `g ∈ G(ℂ)` and `f(1) = 1`. For some vector `z` of natural numbers the
discriminant of `f(g) z` has absolute value at least `1` at `v`. For `g` in a torus this was shown
above, and such `g` are dense. -/
theorem exists_one_le_abs_discriminant {g} (hg : g ∈ H.identityComponent ℂ) {f : ℂ[X]}
    (one : f.eval 1 = 1) :
    ∃ z : Fin n → ℕ, 1 ≤ v.abs (H.discriminant (f.aeval g.1 *ᵥ Nat.cast ∘ z)) := by
  -- Take a polynomial path `γ s` in `G` with `γ 1 = g` that lies in a torus for all but finitely
  -- many `s`. The discriminant of `f(γ s) z` is a polynomial `Q z` in `s`.
  obtain ⟨γ, rfl, toral⟩ := exists_path_eventually_conj_mem_torus hg
  let Q (z : Fin n → ℕ) := H.discriminant (f.aeval γ.1 *ᵥ Nat.cast ∘ z)
  have value (z s) :
      H.discriminant (f.aeval (γ.map (evalRingHom s)).1 *ᵥ Nat.cast ∘ z) = (Q z).eval s := by
    rw [← coe_evalRingHom, map_discriminant, RingHom.comp_mulVec, γ.map_evalRingHom_aeval]
    simp [Function.comp_def]
  -- If all `Q z` are small at `s = 1`, the finitely many with `z ≤ p` are small at infinitely many
  -- `s` at once, so at some point of a torus. But there one of them is large.
  simp only [value]
  by_contra! small
  obtain ⟨s, close, ϱ, hϱ, mem⟩ :=
    ((v.frequently_abs_eval_lt_one (Set.finite_Iic ↑p) small).and_eventually toral).exists
  obtain ⟨z, le, large⟩ := exists_one_le_abs_discriminant_of_mem_torus (v := v) lt hϱ.1 mem one
  rw [value] at large
  exact large.not_gt (close z le)

/-- **A regular fixed vector.** Let `p` exceed the characteristic bound of `H`. Let `g` lie in the
adjoint group `G(ℂ)`, and come from a matrix `g₀` over `ℚ_p` whose eigenvalue `1` is semisimple.
Then `g` is diagonalisable (in the adjoint group the eigenvalue `1` decides this). The projection
onto its fixed vectors takes some vector `z` of natural numbers to a vector `x` over `ℚ_p` whose
discriminant (on a Cartan subalgebra, `±` the product of the roots) has absolute value at least `1`
at `v`; so `x` is regular semisimple. -/
theorem isDiagonalizable_and_exists_regular {g} (hg : g ∈ H.identityComponent ℂ) {g₀}
    (rational : Matrix.map g₀ v.ofPadic = g.1) (simple : g₀.IsSemisimpleAtOne) :
    g.1.IsDiagonalizable ∧ ∃ (z : Fin n → ℕ) (x : Fin n → ℚ_[p]),
      g.1.eigenProj 1 *ᵥ Nat.cast ∘ z = v.ofPadic ∘ x ∧
        1 ≤ v.abs (H.discriminant (v.ofPadic ∘ x)) := by
  -- The idea: `g` fixes a regular semisimple vector, so it lies in its centraliser, a torus.
  -- Let `g f(g) = f(g)` with `f(1) = 1`. Some `f(g) z` has a large discriminant.
  obtain ⟨f₀, one, fixes⟩ := simple.exists_mul_aeval_eq
  let f := f₀.map v.ofPadic
  have image : (f₀.aeval g₀).map v.ofPadic = f.aeval g.1 := by rw [map_aeval, rational]
  replace fixes : g.1 * f.aeval g.1 = f.aeval g.1 := by
    rw [← image, ← rational, ← Matrix.map_mul, fixes]
  obtain ⟨z, large⟩ := exists_one_le_abs_discriminant (v := v) (f := f) lt hg (by simp [f, one])
  have padic : f.aeval g.1 *ᵥ Nat.cast ∘ z = v.ofPadic ∘ (f₀.aeval g₀ *ᵥ Nat.cast ∘ z) := by
    rw [RingHom.comp_mulVec, image]
    simp [Function.comp_def]
  -- It is regular, and `g` fixes it. So `g` lies in a torus.
  obtain ⟨ϱ, -, mem⟩ := exists_conj_mem_torus_of_discriminant_ne_zero hg
    (v.abs.pos_iff.1 (one_pos.trans_le large)) (by rw [mulVec_mulVec, fixes])
  obtain ⟨d, g_eq : g.1 = conjDiagonal ϱ d⟩ := exists_eq_conjDiagonal mem
  -- The eigenvalues of `f(g)` satisfy `d f(d) = f(d)`. So it is the projection.
  have proj : g.1.eigenProj 1 = f.aeval g.1 := by
    have eigenvalues : d * f.aeval d = f.aeval d :=
      conjDiagonal_injective ϱ (by rwa [map_mul, ← f.aeval_algHom_apply, ← g_eq])
    rw [g_eq, f.aeval_algHom_apply, eigenProj, applyFun_conjDiagonal]
    refine congrArg _ (funext fun i ↦ .symm ?_)
    by_cases same : d i = 1
    · simp [f, same, one]
    · simpa [same, mul_left_eq_self₀] using congrFun eigenvalues i
  rw [proj]
  exact ⟨g_eq ▸ isDiagonalizable_conjDiagonal ϱ d, z, _, padic, padic ▸ large⟩

end ChevalleyLattice
