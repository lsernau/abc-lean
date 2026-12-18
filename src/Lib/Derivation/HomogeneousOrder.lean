import Lib.Polynomial.Multivariate.Taylor
import Lib.Polynomial.Multivariate.TotalDegree
import Lib.Derivation.Determinant
import Lib.CommAlg.Submodule.HilbertFunction
import Lib.LinearAlgebra.Subspace.EchelonBasis

/-!
# Orders of vanishing in homogeneous coordinates, and a zero estimate

Let `R` be a `ℂ`-algebra with `N` derivations `δ`, such as the holomorphic functions on a domain in
`ℂ ^ N`. A *point* is a homomorphism `ε : R → ℂ`, and an element has *order at least `j`* at `ε` if
it lies in the `j`-th power of the kernel of `ε`. A family `a` of elements is read as a map to
projective space. The *Wronskian* of `N + 1` elements is the determinant of their values and first
derivatives (`wronskian`); where it is not zero they are local homogeneous coordinates.

The main result bounds the order of a form against its degree
(`mul_pow_le_factorial_mul_finrank`). Let `a` contain local coordinates at every point, and let
`Ω ⊆ Y ≠ ∅` be sets of points such that each hypersurface of degree `d` through `Ω` contains `Y`.
Let the form `G` have order `s > 0` on `Ω`, and let `G H` have order `s` on `Y` only if `H` has
(classically true if `Y` is irreducible and `G` is not zero on it). Then `G` has degree at least
`(d + 1) s / C` for `C = N! D / s ^ N + 1`, where `D` is the dimension of the forms of degree
`2 r s` and `r` is the number of the `a i`. So `C` is bounded if the forms of degree `m` span
`O(m ^ N)` dimensions. The proof counts forms modulo those of order `s` along `Y` in two ways
(`Lib.CommAlg.Submodule.HilbertFunction`). It is used in
`New.Period.Translates.SliceIsogeny.Hypersurfaces`.

Reference: cf. Waldschmidt, Propriétés arithmétiques de fonctions de plusieurs variables II, 1977;
Skoda, Estimations L² pour l'opérateur ∂̄ et applications arithmétiques, 1977 (sharper, in affine
space).
-/

open Derivation Module Submodule

/-- The ideal of a point is maximal. -/
instance AlgHom.isMaximal_ker {K R : Type*} [Field K] [CommRing R] [Algebra K R] (ε : R →ₐ[K] K) :
    (RingHom.ker ε).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective ε fun s ↦ ⟨_, ε.commutes s⟩

variable {R : Type} [CommRing R] [Algebra ℂ R] {N e : ℕ} {δ : Fin N → Derivation ℂ R R}

namespace MvPolynomial

/-- Let the Wronskian of the `a i` be nonzero at the point `ε`, so that the map `a` to projective
space is étale there. If `P` is homogeneous and `P (a)` has an order above the degree of `P` at `ε`,
then `P = 0`. -/
theorem IsHomogeneous.eq_zero_of_aeval_mem_ker_pow {a : Fin (N + 1) → R} {P : MvPolynomial _ ℂ}
    {ε : R →ₐ[ℂ] ℂ} (hP : P.IsHomogeneous e) (etale : ε (wronskian δ a) ≠ 0)
    (order : P.aeval a ∈ RingHom.ker ε ^ (e + 1)) : P = 0 := by
  induction e generalizing P with
  | zero =>
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP.totalDegree_le)] at order ⊢
    simpa using order
  | succ e ih =>
    -- Euler's identity and the chain rule express the first jet of `P (a)` in those of the `a i`.
    have euler : ∑ i, a i * (P.pderiv i).aeval a = (e + 1) * P.aeval a := by
      simpa using congr(($hP.sum_X_mul_pderiv).aeval a)
    have jet : firstJet δ (e + 1) (P.aeval a) = ∑ i, (P.pderiv i).aeval a • firstJet δ 1 (a i) := by
      ext q
      cases q using Fin.cases <;> simp [← euler, mul_comm, map_aeval_eq_sum_pderiv]
    -- By Cramer's rule `W (∂ᵢ P) (a)` is a Wronskian with `P (a)` in the place of `a i`, so it has
    -- lost at most one order. Cancel `W`.
    have product (i) : wronskian δ a * (P.pderiv i).aeval a ∈ RingHom.ker ε ^ (e + 1) :=
      wronskian_update_of_firstJet_eq_sum (d := 1) jet i ▸ wronskian_update_mem_pow order i
    have zero (i) : P.pderiv i = 0 :=
      ih hP.pderiv ((Ideal.IsMaximal.mul_mem_pow _ (product i)).resolve_left etale)
    -- So Euler's identity gives `(e + 1) P = 0`.
    simpa [zero, Nat.cast_add_one_ne_zero] using hP.sum_X_mul_pderiv

end MvPolynomial

namespace Derivation

open MvPolynomial Ideal.Quotient

/-! ### A zero estimate by counting

From here on `a` is a family of `r` elements of `R`, with span `V`, and `N` is the number of
derivations. A *form* of degree `n` is an element of `V ^ n`, the value at `a` of a homogeneous
polynomial of degree `n`. At each of the points `ε x` some `N + 1` of the `a i` have a nonzero
Wronskian (`etale`). The form `G` has the degree `e`. -/

variable {Y : Type} {r d k : ℕ} {a : Fin r → R} {ε : Y → R →ₐ[ℂ] ℂ} {G : R}
  (etale : ∀ x, ∃ J, ε x (wronskian δ (a ∘ J)) ≠ 0)
include etale

local notation "V" => span ℂ (Set.range a)

/-- At each point some form of a given degree is not zero. -/
theorem exists_mem_pow_apply_ne_zero (x : Y) (n : ℕ) : ∃ f ∈ V ^ n, ε x f ≠ 0 := by
  obtain ⟨J, chart⟩ := etale x
  obtain ⟨i, ne⟩ : ∃ i, ε x (a (J i)) ≠ 0 := by
    by_contra! zero
    rw [wronskian, AlgHom.map_det] at chart
    exact chart (Matrix.det_eq_zero_of_column_eq_zero 0 (by simp [firstJet, zero]))
  exact ⟨a (J i) ^ n, pow_mem_pow _ (subset_span (Set.mem_range_self _)) n, by simp [ne]⟩

/-- **A lower bound for a Hilbert function.** Let forms of degree `d` separate `h` points: `g x`
vanishes at all of them but `x`. Let the form `G` of degree `e` be no zero divisor modulo the ideal
`𝔞`, and let `G` and all elements of `𝔞` have order above `t` at all points. If
`m ≥ d (t + 1) + t + k e`, then the forms of degree `m` span at least `k h (t + N).choose N`
dimensions modulo `𝔞`. The binomial coefficient counts the derivatives of order at most `t` in `N`
variables. -/
theorem mul_card_mul_choose_le_finrank [Fintype Y] {g : Y → R} (form : ∀ x, g x ∈ V ^ d)
    (zero_iff : ∀ x y, ε y (g x) = 0 ↔ x ≠ y) (hG : G ∈ V ^ e) {𝔞 : Ideal R}
    (regular : ∀ H, G * H ∈ 𝔞 → H ∈ 𝔞) {t m : ℕ}
    (order : ∀ x, G ∈ RingHom.ker (ε x) ^ (t + 1))
    (inside : ∀ x, 𝔞 ≤ RingHom.ker (ε x) ^ (t + 1)) (le : d * (t + 1) + t + k * e ≤ m) :
    k * (Fintype.card Y * (t + N).choose N) ≤ finrank ℂ ((V ^ m).map (mkₐ ℂ 𝔞).toLinearMap) := by
  -- The forms `u n x` have order above `t` at all points but `x`, where they are not zero. Multiply
  -- them by forms `Q x` of degree `t` in local coordinates at `x`. The sum `L n Q` is linear in
  -- `Q`.
  classical
  choose f f_mem f_ne using exists_mem_pow_apply_ne_zero etale
  choose J chart using etale
  let u (n : ℕ) (x) := g x ^ (t + 1) * f x n
  let H := homogeneousSubmodule (Fin (N + 1)) ℂ t
  let L (n) := ∑ x, u n x • (aeval (a ∘ J x)).toLinearMap ∘ₗ H.subtype ∘ₗ .proj (φ := fun _ ↦ H) x
  have L_eq (n Q) : L n Q = ∑ x, u n x * (Q x).1.aeval (a ∘ J x) := by simp [L]
  have degree (n Q) : L n Q ∈ V ^ (d * (t + 1) + t + n) := by
    rw [L_eq, add_right_comm, pow_add, pow_add, pow_mul]
    refine sum_mem fun x _ ↦ mul_mem_mul (mul_mem_mul (pow_mem_pow _ (form x) _) (f_mem x n)) ?_
    exact mem_span_range_pow_iff.2 ⟨_, (Q x).2.rename_isHomogeneous, aeval_rename ..⟩
  -- The tuples `Q` span `h (t + N).choose N` dimensions. If the claim fails, division by counting
  -- in the images `S j` of spaces of forms shows that `G` divides some `L n Q` with `Q ≠ 0` modulo
  -- `𝔞`.
  let ρ := mkₐ ℂ 𝔞
  have cancel : ∀ H, ρ G * H = 0 → H = 0 := mk_surjective.forall.2 fun H zero ↦
    eq_zero_iff_mem.2 (regular H (eq_zero_iff_mem.1 zero))
  have dimension : finrank ℂ (Y → H) = Fintype.card Y * (t + N).choose N := by
    simp [H, finrank_pi_fintype, finrank_homogeneousSubmodule (Fintype.card_fin _)]
  obtain ⟨v, rfl⟩ := exists_add_of_le le
  rw [← dimension, add_assoc, add_comm _ v]
  by_contra! few
  let S (j) := (V ^ (d * (t + 1) + t + (v + j * e))).map ρ.toLinearMap
  have product (j) : ∀ B ∈ S j, ρ G * B ∈ S (j + 1) := by
    rintro _ ⟨B, hB, rfl⟩
    refine ⟨G * B, ?_, map_mul ρ ..⟩
    rw [add_one_mul j, ← add_assoc v, ← add_assoc, pow_add]
    exact mul_mem_mul_rev hB hG
  obtain ⟨j, -, Q, Q_ne, ⟨B⟩, eq : ρ (L _ Q) = ρ (G * B)⟩ :=
    exists_dvd_of_finrank_lt product cancel
      (L := fun j ↦ ρ.toLinearMap ∘ₗ L (v + (j + 1) * e))
      (fun _ _ Q ↦ mem_map_of_mem (degree _ Q)) few
  -- Then the sum has order above `t` at each `x`, and so has its term `x`. Cancel `u n x`.
  set n := v + (j + 1) * e
  have difference : L n Q - G * B ∈ 𝔞 := Ideal.Quotient.eq.1 eq
  refine Q_ne (funext fun x ↦ Subtype.ext ?_)
  let 𝔪 := RingHom.ker (ε x)
  let term (y) := u n y * (Q y).1.aeval (a ∘ J y)
  have all : ∑ y, term y ∈ 𝔪 ^ (t + 1) := by
    simpa [L_eq] using add_mem (inside x difference) (Ideal.mul_mem_right B _ (order x))
  have others (y) (hy : y ∈ Finset.univ.erase x) : term y ∈ 𝔪 ^ (t + 1) := by
    simpa [term, u, mul_assoc] using
      Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ((zero_iff y x).2 (by simpa using hy)) _)
  have own : term x ∈ 𝔪 ^ (t + 1) := by simpa using sub_mem all (sum_mem others)
  have unit : u n x ∉ 𝔪 := by simp [𝔪, u, zero_iff, f_ne]
  exact (Q x).2.eq_zero_of_aeval_mem_ker_pow (chart x)
    ((Ideal.IsMaximal.mul_mem_pow _ own).resolve_left unit)

/-- **Zero estimate.** Let `Y` be a set of points of a space of dimension `N`, with a point `p` and
a subset `Ω`. Let each form of degree `d` in the `r` coordinates `a` that vanishes on `Ω` vanish on
`Y`. Let the form `G` of degree `e` have order `s > 0` on `Ω`, and let a product `G H` have order
`s` on `Y` only if `H` has; classically this holds if `Y` is irreducible and `G` is not zero on it.
Then each number `k ≤ (d + 1) s / e` has `k s ^ N ≤ N! D`, where `D` is the dimension of the forms
of degree `2 r s`. If `D = O(s ^ N)`, which is not assumed here, this bounds the ratio `s / e` of
order and degree. -/
theorem mul_pow_le_factorial_mul_finrank {Ω : Set Y} (p : Y)
    (contains : ∀ g ∈ V ^ d, (∀ x ∈ Ω, ε x g = 0) → ∀ x, ε x g = 0)
    (hG : G ∈ V ^ e) {s} (pos : 0 < s) (order : ∀ x ∈ Ω, G ∈ RingHom.ker (ε x) ^ s)
    (regular : ∀ H, (∀ x, G * H ∈ RingHom.ker (ε x) ^ s) → ∀ x, H ∈ RingHom.ker (ε x) ^ s)
    (low : k * e ≤ (d + 1) * s) :
    k * s ^ N ≤ N.factorial * finrank ℂ (V ^ (r * (2 * s)) :) := by
  -- The functions on `Ω` given by forms of degree `d` span `h > 0` dimensions.
  let φ := (AlgHom.pi fun x : Ω ↦ ε x).toLinearMap
  let h := finrank ℂ ((V ^ d).map φ)
  have spreads (g) (hg : g ∈ V ^ d) (zero : φ g = 0) : ∀ x, ε x g = 0 :=
    contains g hg fun x hx ↦ congrFun zero ⟨x, hx⟩
  obtain ⟨f, f_mem, f_ne⟩ := exists_mem_pow_apply_ne_zero etale p d
  have h_pos : 0 < h := finrank_pos_iff_exists_ne_zero.2
    ⟨⟨_, f, f_mem, rfl⟩, fun zero ↦ f_ne (spreads f f_mem congr($zero.1) p)⟩
  -- So these forms separate `h` points `x j` of `Ω`.
  obtain ⟨E⟩ := ((V ^ d).map φ).nonempty_echelonBasis
  let x := E.pivot
  choose g form value using E.mem
  have separates (j l) : φ (g j) (x l) = 0 ↔ j ≠ l := by simp [x, value, E.row_pivot]
  -- Let `ρ` divide by the ideal `𝔞` of the elements of order `s` on `Y`. Leading monomials bound
  -- the rank of `ρ` on the forms of degree `m` from above.
  let m := (d + r) * (2 * s)
  let 𝔞 := ⨅ x, RingHom.ker (ε x) ^ s
  let ρ := mkₐ ℂ 𝔞
  have nilpotent (g) (hg : g ∈ V ^ d) (zero : φ g = 0) : ρ g ^ (2 * s) = 0 :=
    eq_zero_iff_mem.2 <| Ideal.mem_iInf.2 fun x ↦
      Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow (spreads g hg zero x) _)
  have upper : finrank ℂ ((V ^ m).map ρ.toLinearMap) ≤ h * finrank ℂ (V ^ (r * (2 * s)) :) := by
    grw [← finrank_map_le ρ.toLinearMap]
    -- Read the forms as values of homogeneous polynomials.
    unfold h
    repeat rw [← map_homogeneousSubmodule_aeval, ← Submodule.map_comp]
    exact finrank_map_homogeneousSubmodule_le (π := ρ.comp (aeval a)) (by omega)
      fun P hP ↦ nilpotent _ (mem_span_range_pow_iff.2 ⟨P, hP, rfl⟩)
  -- The multiples of `G` bound it from below. There is room for them, as `r > 0`.
  obtain ⟨J, -⟩ := etale p
  have room : (d + 1) * s + k * e ≤ (d + r) * (2 * s) := by nlinarith [(J 0).pos]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_one.2 pos
  have lower : k * (h * (t + N).choose N) ≤ finrank ℂ ((V ^ m).map ρ.toLinearMap) := by
    simpa using mul_card_mul_choose_le_finrank (etale <| x ·) form separates hG
      (regular := by simpa [𝔞] using regular) (order := fun j ↦ order _ (x j).2)
      (inside := fun j ↦ iInf_le _ (x j).1) (le := by lia)
  -- Cancel `h`, and use `s ^ N ≤ N! (t + N).choose N` for `s = t + 1`.
  have count : k * (t + N).choose N ≤ finrank ℂ (V ^ (r * (2 * (t + 1))) :) :=
    Nat.le_of_mul_le_mul_left (by grw [mul_left_comm, lower, upper]) h_pos
  grw [← count, Nat.succ_pow_le_factorial_mul_choose, mul_left_comm]

end Derivation
