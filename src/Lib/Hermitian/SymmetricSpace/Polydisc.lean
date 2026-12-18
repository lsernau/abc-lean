import Lib.Hermitian.SymmetricSpace.Domain
import Lib.Lie.Nilpotent.Neutral

/-!
# The polydisc theorem

This file shows that each tangent vector of a hermitian symmetric domain is tangent to a totally
geodesic product of upper half planes. The domain of `D` (`HermitianDatum`) lies in its real Lie
algebra `𝔤 = ℝⁿ`, with Killing form `B`: a point `y` satisfies `(ad y)³ = -ad y`, the map
`θ = 1 + 2 (ad y)²` is a Cartan involution, and the tangent space at `y` is `𝔭 = [y, 𝔤]`.

A *polydisc* at `y` (`Polydisc`) is given by finitely many vectors `e j` such that `e j`,
`[e j, y]`, `θ (e j)` span commuting copies of `𝔰𝔩₂`. The theorem (`exists_eq_flatVector`) writes
each `H ∈ 𝔭` as `∑ t_j [e j, y]`, with *speeds* `t_j > 0`. The `e j` are `-2` times the components
of `y` in the eigenspaces of `ad H` for positive eigenvalues; the main step is that two components
of `y` commute unless their eigenvalues are opposite (`component_lie_component`). If `H` is tangent
to a slice, the polydisc lies in it (`IsNormalisedSubalgebra.exists_eq_flatVector`). The point
`exp (ad H) y` is then explicit in the numbers `exp t_j` (`Polydisc.point_eq`), and the largest
eigenvalue of `ad H` is the largest `|t_j|` (`Polydisc.forall_mem_spectrum_le_iff`). The vector with
all speeds two grades `𝔤` in the degrees from `-2` to `2` (`Polydisc.isBoundedGrading`). The
polydisc here depends on `H` and need not be maximal, unlike that of the classical theorem, where
the translates of one polydisc by the stabiliser of `y` cover the domain.
`Lib.Hermitian.SymmetricSpace.Geodesic` and the files on the bounded realisation and on cusps use
this to compute along geodesics in one variable.
-/

open Matrix Submodule

noncomputable section

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {y H : Fin n → ℝ}

/-- One has `[[v, y], y] = (θ v - v) / 2`. For a point `y` of the domain this is minus the part of
`v` in `𝔭`. -/
theorem lie_lie_self_eq (y v : Fin n → ℝ) :
    ⁅⁅v, y⁆, y⁆ = (2⁻¹ : ℝ) • (L.cartanInvolution y *ᵥ v - v) := by
  rw [cartanInvolution_mulVec_eq, ← lie_skew, ← lie_skew v, lie_neg]
  module

variable (hy : y ∈ L.periodPoints) (hH : H ∈ L.tangent y)
include hy

/-- One has `[θ v, y] = -[v, y]`, as `θ` fixes `y` and reverses the tangent vector `[v, y]`. -/
theorem cartanInvolution_mulVec_lie_self (v) : ⁅L.cartanInvolution y *ᵥ v, y⁆ = -⁅v, y⁆ := by
  simpa [cartanInvolution_mulVec_lie hy, cartanInvolution_mulVec_self, -lie_skew] using
    cartanInvolution_mulVec_of_mem_tangent hy (lie_mem_comm.1 (lie_mem_tangent (x := v)))

include hH

/-- For a tangent vector `H` at `y`, each eigenvalue `a` of `ad H` satisfies `2 a² ≤ B(H, H)`. The
factor two counts `a` and the eigenvalue `-a` in `B(H, H) = tr (ad H)²`. -/
theorem two_mul_sq_le_killing {a} (ha : a ∈ spectrum ℝ (L.ad ℝ H)) :
    2 * a ^ 2 ≤ H ⬝ᵥ L.killing ℝ *ᵥ H := by
  obtain ⟨P, ν, eq⟩ := (isDiagonalizable_ad hy hH).exists_eq_conjDiagonal
  have opposite := neg_mem_spectrum_ad hy hH ha
  rw [eq, spectrum_conjDiagonal] at ha opposite
  obtain ⟨⟨i, rfl⟩, j, neg⟩ := And.intro ha opposite
  rw [killing_self_of_ad_eq eq]
  -- If `i = j`, then `ν i = 0`.
  calc 2 * ν i ^ 2 = ∑ k ∈ {i, j}, ν k ^ 2 := by grind
    _ ≤ ∑ k, ν k ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-! ### The components of a point

Here `H` is a tangent vector at `y`, and `e s` is the component of `y` in the eigenspace of `ad H`
for `s`; it is zero if `s` is no eigenvalue. -/

variable {e : ℝ → Fin n → ℝ} (he : ∀ s, (L.ad ℝ H).eigenProj s *ᵥ y = e s)
include he

/-- The component `e s` satisfies `[H, e s] = s (e s)`. -/
theorem lie_component (s : ℝ) : ⁅H, e s⁆ = s • e s :=
  he s ▸ (isDiagonalizable_ad hy hH).mulVec_eigenProj_mulVec s y

/-- The bracket `[e s, y]` is odd in `s`. -/
theorem component_neg_lie (s : ℝ) : ⁅e (-s), y⁆ = -⁅e s, y⁆ := by
  -- The Cartan involution fixes `y` and changes the signs of the eigenvalues.
  rw [← he, ← he, ← cartanInvolution_mulVec_lie_self hy,
    ← (isDiagonalizable_ad hy hH).eigenProj_mulVec_mulVec neg_injective
      fun _ _ ↦ lie_cartanInvolution_mulVec hy hH, cartanInvolution_mulVec_self]

/-- A subspace that `ad H` preserves and that contains `[H, y]` contains each `e s` with `s ≠ 0`. -/
theorem component_mem {V : Submodule ℝ (Fin n → ℝ)} (stable : ∀ v ∈ V, ⁅H, v⁆ ∈ V)
    (mem : ⁅H, y⁆ ∈ V) {s : ℝ} (ne : s ≠ 0) : e s ∈ V := by
  have component : (L.ad ℝ H).eigenProj s *ᵥ ⁅H, y⁆ = s • e s := by
    rw [eigenProj_mulVec_lie (isDiagonalizable_ad hy hH) (a := 0) (by simp), sub_zero, he,
      lie_component hy hH he]
  rw [← V.smul_mem_iff ne, ← component]
  exact applyFun_mulVec_mem_of_invariant stable _ mem

/-- **The components of `y` commute** unless their eigenvalues are opposite. -/
theorem component_lie_component {s t : ℝ} (ne : s + t ≠ 0) : ⁅e s, e t⁆ = 0 := by
  -- Let `w = s + t`. The component `F r` of `[e r, y]` at `w` is odd in `r`, and is
  -- `[e r, e (w - r)]`, so is also odd under `r ↦ w - r`. Hence it has the period `w`. But its
  -- support is finite.
  set w := s + t
  let F (r) := ⁅e r, e (w - r)⁆
  have component (r) : F r = (L.ad ℝ H).eigenProj w *ᵥ ⁅e r, y⁆ := by
    rw [eigenProj_mulVec_lie (isDiagonalizable_ad hy hH) (lie_component hy hH he r), he]
  have periodic (r) : F (r + w) = F r := calc
    _ = -F (-r) := by simp [F, add_comm]
    _ = F r := by simp only [component, component_neg_lie hy hH he, mulVec_neg, neg_neg]
  have finite : F.support.Finite := (L.ad ℝ H).finite_spectrum.subset fun r ne ↦
    mem_spectrum_iff_exists_mulVec_eq.2
      ⟨e r, fun zero ↦ ne (by simp [F, zero]), lie_component hy hH he r⟩
  by_contra nonzero
  obtain ⟨r, hr, largest⟩ := Set.exists_max_image _ (· * w) finite ⟨s, by simpa [F, w]⟩
  linarith [largest (r + w) (by simpa [periodic] using hr), mul_self_pos.2 ne]

/-- For `s, t > 0` the bracket `[[e s, y], e t]` is `-(e s) / 2` if `s = t`, and zero otherwise. So
the vectors `-2 (e s)` are orthogonal idempotents for the product `[[v, y], w]`, as in a
polydisc. -/
theorem component_lie_lie_component [DecidableEq ℝ] {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ⁅⁅e s, y⁆, e t⁆ = if s = t then (-2⁻¹ : ℝ) • e s else 0 := by
  -- In `[e s, y] = ∑ [e s, e r]` only the term of weight zero is left.
  have weight := lie_component hy hH he
  have zero : ⁅H, ⁅e s, y⁆⁆ = (0 : ℝ) • ⁅e s, y⁆ := by
    rw [zero_smul, ← (isDiagonalizable_ad hy hH).sum_eigenProj_mulVec y, lie_sum, lie_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [he, lie_lie_eq_add_smul (weight s) (weight r), smul_eq_zero, or_iff_not_imp_left]
    exact component_lie_component hy hH he
  -- So the bracket is the component at `t` of `[[e s, y], y] = (θ (e s) - e s) / 2`.
  calc _ = (L.ad ℝ H).eigenProj t *ᵥ ⁅⁅e s, y⁆, y⁆ := by
        rw [eigenProj_mulVec_lie (isDiagonalizable_ad hy hH) zero, sub_zero, he]
    _ = _ := by
        rw [lie_lie_self_eq, mulVec_smul, mulVec_sub, eigenProj_mulVec_of_mulVec_eq (weight s),
          eigenProj_mulVec_of_mulVec_eq (lie_cartanInvolution_mulVec hy hH (weight s)),
          ite_eq_right (show -s ≠ t by linarith)]
        split_ifs <;> simp

end LieLattice

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {y H : Fin n → ℝ}

open Classical in
variable (D y) in
/-- A polydisc through the point `y` of the domain: a totally geodesic product of upper half planes,
in which `y = (i, …, i)`. It is given by vectors `e j` such that `e j`, `[e j, y]` and `θ (e j)`
span commuting copies of `𝔰𝔩₂`. For `𝔰𝔩₂` itself and `y = (f - e) / 2` take the one vector `e`. -/
structure Polydisc where
  /-- The point `y` lies in the domain. -/
  mem : y ∈ D.domain
  /-- The finite index set of the half planes. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The nilpotent vector that generates the translations of the `j`-th half plane. -/
  e : ι → Fin n → ℝ
  /-- The vectors `e j` are nonzero. -/
  ne (j) : e j ≠ 0
  /-- The vectors `e j` are orthogonal idempotents for the product `[[v, y], w]`. -/
  lie_lie_eq (i j) : ⁅⁅e i, y⁆, e j⁆ = if i = j then e i else 0

namespace Polydisc

variable (P : D.Polydisc y) (t l : P.ι → ℝ) {c : P.ι → ℝ}

local notation "θ" => D.cartanInvolution y

instance : Fintype P.ι := P.fintype

/-- The combination `∑ l_j e j`, which generates the translation by `l_j` in the `j`-th half
plane. -/
def combination : (P.ι → ℝ) →ₗ[ℝ] Fin n → ℝ := Fintype.linearCombination ℝ P.e

/-- The tangent vector `∑ t_j [e j, y]`, which has the speed `t_j` in the `j`-th half plane. -/
def flatVector : Fin n → ℝ := ⁅P.combination t, y⁆

variable (c) in
/-- The point `(i c_j)` of the product of half planes, for `c_j > 0`. It is `exp (ad T) y`, where
`T` has the speeds `log c_j`. -/
def point : Fin n → ℝ := D.innerAut ℝ (P.flatVector fun j ↦ (c j).log) *ᵥ y

/-- The weight `a_j = B(y, e j) / 2` of the `j`-th half plane: the factor by which the Killing form
scales its metric (`killing_flatVector`). It is one for `𝔰𝔩₂`. -/
def weight (j : P.ι) : ℝ := y ⬝ᵥ D.killing ℝ *ᵥ P.e j / 2

theorem combination_apply : P.combination l = ∑ j, l j • P.e j := rfl

theorem flatVector_mem_tangent : P.flatVector t ∈ D.tangent y := lie_mem_comm.1 lie_mem_tangent

theorem point_mem : P.point c ∈ D.domain := (isRealAut_innerAut _).mapsTo P.mem

/-- The vector `T = ∑ t_j [e j, y]` satisfies `[T, e j] = t_j (e j)`. -/
theorem flatVector_lie (j) : ⁅P.flatVector t, P.e j⁆ = t j • P.e j := by
  classical
  simp [flatVector, combination_apply, sum_lie, P.lie_lie_eq, -lie_lie]

/-- Each `t_j` is an eigenvalue of `ad T`, for `T = ∑ t_j [e j, y]`. -/
theorem mem_spectrum (j) : t j ∈ spectrum ℝ (D.ad ℝ (P.flatVector t)) :=
  mem_spectrum_iff_exists_mulVec_eq.2 ⟨_, P.ne j, P.flatVector_lie t j⟩

/-- The vector `T = ∑ t_j [e j, y]` satisfies `[T, θ (e j)] = -t_j θ (e j)`. -/
theorem flatVector_lie_cartanInvolution (j) : ⁅P.flatVector t, θ *ᵥ P.e j⁆ = -t j • θ *ᵥ P.e j :=
  D.lie_cartanInvolution_mulVec (mem_periodPoints P.mem) (P.flatVector_mem_tangent t)
    (P.flatVector_lie t j)

/-- For `T = ∑ t_j [e j, y]`, the map `ad T` takes `∑ l_j e j` to `∑ t_j l_j e j`, and
`θ (∑ l_j e j)` to `-θ (∑ t_j l_j e j)`. -/
theorem flatVector_lie_combination :
    ⁅P.flatVector t, P.combination l⁆ = P.combination (t * l) ∧
      ⁅P.flatVector t, θ *ᵥ P.combination l⁆ = -θ *ᵥ P.combination (t * l) := by
  simp [combination_apply, lie_sum, mulVec_sum, mulVec_smul, neg_mulVec,
    flatVector_lie, flatVector_lie_cartanInvolution, smul_smul, mul_comm]

/-- The sum `e = ∑ e j` of the vectors of a polydisc at `y`. It is the unit of `topPart` for the
product `[[v, y], w]` (`mem_topPart_iff`). -/
abbrev unit : Fin n → ℝ := P.combination 1

/-- The tangent vector `H = [2 e, y]` of a polydisc at `y`. The eigenspaces of `ad H` grade `𝔤` in
the degrees from `-2` to `2` (`isBoundedGrading`). -/
abbrev grading : Fin n → ℝ := P.flatVector 2

/-- The part `𝔤₂` of degree two for the grading `H` of a polydisc. -/
abbrev topPart : Submodule ℝ (Fin n → ℝ) := D.degreePart P.grading 2

theorem grading_mem_tangent : P.grading ∈ D.tangent y := P.flatVector_mem_tangent 2

theorem grading_eq : P.grading = (2 : ℝ) • ⁅P.unit, y⁆ := by
  simp [grading, flatVector, ← smul_lie, ← map_smul, Pi.smul_def, Pi.ofNat_def]

/-- The vectors of degree two are those on which `e` acts as a unit for the product
`[[v, y], w]`. -/
theorem mem_topPart_iff {v} : v ∈ P.topPart ↔ ⁅⁅P.unit, y⁆, v⁆ = v := by
  simp [D.mem_degreePart, P.grading_eq, -lie_lie]

/-- All combinations of the vectors `e j` have degree two for `H`. -/
theorem combination_mem_topPart : P.combination l ∈ P.topPart :=
  P.mem_topPart_iff.2 ((P.flatVector_lie_combination 1 l).1.trans (by rw [one_mul]))

theorem unit_mem_topPart : P.unit ∈ P.topPart := P.combination_mem_topPart 1

/-- `H` is a neutral element for `e`: it lies in the image of `ad e`, and `[H, e] = 2 e`. -/
theorem isNeutral : D.IsNeutral P.unit P.grading :=
  ⟨⟨(2 : ℝ) • y, by simp [grading_eq]⟩, mod_cast D.mem_degreePart.1 P.unit_mem_topPart⟩

/-- The point `y` is the sum of the vectors `-(e j + θ (e j)) / 2` and a vector that commutes with
all `∑ t_j [e j, y]`. -/
theorem flatVector_lie_add :
    ⁅P.flatVector t, y + (2⁻¹ : ℝ) • (P.unit + θ *ᵥ P.unit)⁆ = 0 := by
  simp only [lie_add, lie_smul, P.flatVector_lie_combination, mul_one, neg_mulVec]
  rw [flatVector, D.lie_lie_self_eq]
  module

/-- Let `c_j > 0` and `T = ∑ (log c_j) [e j, y]`. Then `exp (ad T)` takes `∑ e j` to `∑ c_j e j`,
and `θ (∑ e j)` to `θ (∑ c_j⁻¹ e j)`. -/
theorem innerAut_mulVec_combination (hc : ∀ j, 0 < c j) :
    let g := D.innerAut ℝ (P.flatVector fun j ↦ (c j).log)
    g *ᵥ P.unit = P.combination c ∧ g *ᵥ θ *ᵥ P.unit = θ *ᵥ P.combination c⁻¹ := by
  -- The vectors `e j` and `θ (e j)` are eigenvectors of `ad T` for `log c_j` and `-log c_j`.
  simp [combination_apply, mulVec_sum, mulVec_smul, Real.exp_neg, Real.exp_log, hc,
    D.innerAut_mulVec_of_lie_eq_smul (P.flatVector_lie ..),
    D.innerAut_mulVec_of_lie_eq_smul (P.flatVector_lie_cartanInvolution ..), -mulVec_mulVec]

/-- **The points of a flat.** For `c_j > 0`, the point `(i c_j)` of the polydisc arises from `y` by
multiplying its summands `-e j / 2` and `-θ (e j) / 2` by `c_j` and `1 / c_j`. -/
theorem point_eq (hc : ∀ j, 0 < c j) :
    P.point c = y - (2⁻¹ : ℝ) • (P.combination (c - 1) + θ *ᵥ P.combination (c⁻¹ - 1)) := by
  have fixed := D.innerAut_mulVec_of_commute (P.flatVector_lie_add fun j ↦ (c j).log)
  simp only [mulVec_add, mulVec_smul, P.innerAut_mulVec_combination hc] at fixed
  simp only [point, map_sub, mulVec_sub]
  linear_combination (norm := module) fixed

/-- One has `B(y, ∑ l_j e j) = 2 ∑ l_j a_j`, with the weights `a_j`. -/
theorem killing_combination : y ⬝ᵥ D.killing ℝ *ᵥ P.combination l = 2 * ∑ j, l j * P.weight j := by
  simp [combination_apply, weight, mulVec_sum, mulVec_smul,
    dotProduct_sum, Finset.mul_sum, mul_left_comm (2 : ℝ), mul_div_cancel₀]

/-- The vector `T = ∑ t_j [e j, y]` satisfies `B(T, T) = 2 ∑ t_j² a_j`, with the weights `a_j`. -/
theorem killing_flatVector :
    P.flatVector t ⬝ᵥ D.killing ℝ *ᵥ P.flatVector t = 2 * ∑ j, (t * t) j * P.weight j := by
  rw [← P.killing_combination, ← (P.flatVector_lie_combination t t).1, ← D.killing_assoc,
    D.killing_comm ⁅y, _⁆, ← D.killing_assoc, flatVector]

/-- The weights are at least one, as `ad [e j, y]` has the eigenvalue one. -/
theorem one_le_weight (j) : 1 ≤ P.weight j := by
  classical
  simpa [P.killing_flatVector, Pi.single_apply] using D.two_mul_sq_le_killing
    (mem_periodPoints P.mem) (P.flatVector_mem_tangent _) (P.mem_spectrum (Pi.single j 1) j)

/-- A weighted sum of nonnegative terms bounds each term. -/
theorem le_sum_mul_weight {f : P.ι → ℝ} (nonneg : ∀ j, 0 ≤ f j) (j) :
    f j ≤ ∑ i, f i * P.weight i :=
  calc f j ≤ ∑ i, f i := Finset.single_le_sum (fun i _ ↦ nonneg i) (Finset.mem_univ j)
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ le_mul_of_one_le_right (nonneg i) (P.one_le_weight i)

/-- The vector `M = ∑ l_j e j` is isotropic, as it has degree two. -/
theorem killing_combination_self : P.combination l ⬝ᵥ D.killing ℝ *ᵥ P.combination l = 0 :=
  D.killing_eq_zero_of_mem_degrees (P.combination_mem_topPart l) (P.combination_mem_topPart l)

/-- The vector `M = ∑ l_j e j` has `|M|² = 2 B([M, y], [M, y]) = 4 ∑ l_j² a_j`, with the weights
`a_j`. -/
theorem hodgeNormSq_combination :
    D.hodgeNormSq y (P.combination l) = 4 * ∑ j, (l * l) j * P.weight j := by
  rw [D.hodgeNormSq_eq_two_mul_sub, P.killing_combination_self, ← neg_dotProduct_neg, ← mulVec_neg,
    lie_skew, ← flatVector, P.killing_flatVector]
  ring

/-- Let `x` be the point of the polydisc with the coordinate `i c_j` in the `j`-th half plane, where
`c_j > 0`. Then `B(y, y) - B(y, x) = ∑ a_j (c_j - 1)² / c_j`, with the weights `a_j`. -/
theorem killing_sub_killing (hc : ∀ j, 0 < c j) :
    y ⬝ᵥ D.killing ℝ *ᵥ y - y ⬝ᵥ D.killing ℝ *ᵥ P.point c =
      ∑ j, (c j - 1) ^ 2 / c j * P.weight j := by
  -- Pair `y` with the formula for the point. The involution `θ` does not change the pairing.
  have reflected (v) : y ⬝ᵥ D.killing ℝ *ᵥ θ *ᵥ v = y ⬝ᵥ D.killing ℝ *ᵥ v := by
    simp [D.cartanInvolution_mulVec_eq, mulVec_add, mulVec_smul, ← D.killing_assoc]
  calc _ = 2⁻¹ * y ⬝ᵥ D.killing ℝ *ᵥ P.combination (c - 1 + (c⁻¹ - 1)) := by
        simp [P.point_eq hc, mulVec_sub, mulVec_add, mulVec_smul, reflected, mul_add,
          -map_sub, -mulVec_mulVec]
    _ = _ := by
        rw [P.killing_combination, inv_mul_cancel_left₀ two_ne_zero]
        congr! 2 with j
        simp only [Pi.sub_apply, Pi.add_apply, Pi.inv_apply, Pi.one_apply]
        field [(hc j).ne']

/-- Let `T = ∑ t_j [e j, y]` and `r ≥ 0`. All eigenvalues of `ad T` are at most `r` if and only if
all `|t_j| ≤ r`. -/
theorem forall_mem_spectrum_le_iff {r : ℝ} (hr : 0 ≤ r) :
    (∀ a ∈ spectrum ℝ (D.ad ℝ (P.flatVector t)), a ≤ r) ↔ ∀ j, |t j| ≤ r := by
  refine ⟨fun le j ↦ le _ (D.abs_mem_spectrum_ad (mem_periodPoints P.mem)
    (P.flatVector_mem_tangent t) (P.mem_spectrum t j)), fun le a ha ↦ ?_⟩
  -- Let `w` be an eigenvector for the largest eigenvalue `c`, and suppose that `c > r`.
  obtain ⟨c, le_c, largest⟩ := (finite_spectrum _).exists_le_maximal ha
  refine le_c.trans (le_of_not_gt fun lt ↦ ?_)
  obtain ⟨w, ne, eigen⟩ := mem_spectrum_iff_exists_mulVec_eq.1 largest.prop
  -- As `(ad w)²` raises eigenvalues by `2 c`, it kills the eigenvectors for all `b ≥ -r`.
  have kills {v : Fin n → ℝ} {b} (hv : ⁅P.flatVector t, v⁆ = b • v) (hb : -r ≤ b) :
      ⁅w, ⁅w, v⁆⁆ = 0 := by_contra fun ne ↦ by
    have mem : c + (c + b) ∈ spectrum ℝ (D.ad ℝ (P.flatVector t)) :=
      mem_spectrum_iff_exists_mulVec_eq.2
        ⟨_, ne, D.lie_lie_eq_add_smul eigen (D.lie_lie_eq_add_smul eigen hv)⟩
    exact largest.not_prop_of_gt (by linarith) mem
  -- The point `y` is a sum of eigenvectors for `t_j`, `-t_j` and `0`.
  have up (j) : ⁅w, ⁅w, P.e j⁆⁆ = 0 := kills (P.flatVector_lie t j) (neg_le_of_abs_le (le j))
  have down (j) : ⁅w, ⁅w, θ *ᵥ P.e j⁆⁆ = 0 :=
    kills (P.flatVector_lie_cartanInvolution t j) (neg_le_neg (le_of_abs_le (le j)))
  have square : ⁅w, ⁅w, y⁆⁆ = 0 := by
    simpa [combination_apply, mulVec_sum, lie_sum, up, down] using
      kills ((P.flatVector_lie_add t).trans (zero_smul ..).symm) (neg_nonpos.2 hr)
  -- So `[y, w]` is isotropic, as is `w`, and the length of `w` is zero.
  have isotropic : ⁅y, w⁆ ⬝ᵥ D.killing ℝ *ᵥ ⁅y, w⁆ = 0 := by
    rw [D.killing_assoc, ← lie_skew y, lie_neg, square]
    simp
  refine ne (eq_zero_of_hodgeNormSq_eq_zero P.mem ?_)
  rw [D.hodgeNormSq_eq_two_mul_sub, isotropic,
    D.killing_eq_zero_of_eigen eigen eigen (by linarith), mul_zero, sub_zero]

/-- The tangent vector `H = [2 e, y]` grades `𝔤` in the degrees from `-2` to `2`. -/
theorem isBoundedGrading : D.IsBoundedGrading 2 P.grading := by
  -- The eigenvalues of `ad H` are integers, at most `2`, and symmetric about zero.
  have integral := P.isNeutral.isBoundedGrading.isDiagonalizable
  refine integral.eq_top fun a mem v hv => ?_
  obtain ⟨k, -, rfl⟩ := integral.spectrum_subset mem
  have le : |(k : ℝ)| ≤ 2 := (P.forall_mem_spectrum_le_iff 2 zero_le_two).2 (by simp) _
    (D.abs_mem_spectrum_ad (mem_periodPoints P.mem) P.grading_mem_tangent mem)
  have bounded : k ∈ Set.Icc (-2) 2 := abs_le.1 (mod_cast le)
  exact D.mem_degrees_of_subset (D.mem_degreePart.2 hv)

/-- Any two linear combinations of the vectors `e j` commute, as they have degree two. -/
theorem combination_lie_combination : ⁅P.combination t, P.combination l⁆ = 0 :=
  P.isBoundedGrading.lie_eq_zero (P.combination_mem_topPart t) (P.combination_mem_topPart l)

/-- The weights add up to at most `n`, the dimension of the Lie algebra. -/
theorem sum_weight_le : ∑ j, P.weight j ≤ n := by
  -- Let `S` be the sum and `e = ∑ e j`. Then `B(y, e) = 2 S`, `|e|² = 4 S` and `|y|² ≤ n`.
  have cauchy : (2 * ∑ j, P.weight j) ^ 2 ≤ D.hodgeNormSq y y * (4 * ∑ j, P.weight j) := by
    simpa [P.killing_combination, P.hodgeNormSq_combination] using
      D.killing_sq_le_hodgeNormSq_mul_hodgeNormSq (mem_periodPoints P.mem) y P.unit
  nlinarith [hodgeNormSq_self_le_rank P.mem, hodgeNormSq_nonneg P.mem y]

end Polydisc

/-- **The polydisc theorem** on the slice of a rational subalgebra `U` that `y` normalises. Each
tangent vector `H ∈ U ⊗ ℝ` at `y` is `∑ t_j [e j, y]` for some `t_j > 0` and a polydisc at `y` whose
vectors `e j` lie in `U ⊗ ℝ`. -/
theorem IsNormalisedSubalgebra.exists_eq_flatVector {U} (hU : D.IsNormalisedSubalgebra U y)
    (hH : H ∈ D.tangent y) (mem : H ∈ U.realSpan) :
    ∃ P : D.Polydisc y, (∀ j, P.e j ∈ U.realSpan) ∧ ∃ t, (∀ j, 0 < t j) ∧ H = P.flatVector t := by
  -- Take `-2` times the nonzero components `e s` of `y` for the eigenvalues `s > 0` of `ad H`.
  classical
  have period := mem_periodPoints hU.mem
  let e (s) := (D.ad ℝ H).eigenProj s *ᵥ y
  have he (s) : (D.ad ℝ H).eigenProj s *ᵥ y = e s := rfl
  let S := (D.ad ℝ H).finite_spectrum.toFinset
  let ι := {s ∈ S | e s ≠ 0 ∧ 0 < s}
  have pos (s : ι) : e s ≠ 0 ∧ 0 < s.1 := (Finset.mem_filter.1 s.2).2
  let P : D.Polydisc y :=
    { mem := hU.mem, ι, e s := (-2 : ℝ) • e s, ne s := by simp [(pos s).1]
      lie_lie_eq s t := by
        simp [D.component_lie_lie_component period hH he (pos s).2 (pos t).2, smul_smul, -lie_lie] }
  have e_mem (s : ι) : e s ∈ U.realSpan := D.component_mem period hH he
    (hU.isSubalgebra.piBaseChange ℝ H mem) (lie_mem_comm.1 (hU.ad_mem H mem)) (pos s).2.ne'
  refine ⟨P, fun s ↦ smul_mem _ _ (e_mem s), (·.1⁺), fun s ↦ posPart_pos (pos s).2, ?_⟩
  -- Now `H = -[[H, y], y] = -∑ s [e s, y]`. Add `∑ |s| [e s, y]`, which is zero as its terms are
  -- odd and the spectrum is symmetric. The factor `s + |s|` is twice the positive part `s⁺`.
  have symmetric : S.map (Equiv.neg ℝ).toEmbedding = S := Finset.eq_of_subset_of_card_le
    (fun s ↦ by simpa [S] using D.neg_mem_spectrum_ad period hH (a := -s)) (by simp)
  have odd : ∑ s ∈ S, |s| • ⁅e s, y⁆ = 0 := Function.Odd.finsetSum_eq_zero
    (fun s ↦ by simp [D.component_neg_lie period hH he, -lie_skew]) symmetric
  have sum_e : ∑ s ∈ S, e s = y := (D.isDiagonalizable_ad period hH).sum_eigenProj_mulVec y
  have eigen (s) : ⁅H, e s⁆ = s • e s := D.lie_component period hH he s
  calc H = -⁅⁅H, y⁆, y⁆ := by
        rw [lie_skew, ← lie_skew H, lie_neg, (D.mem_tangent_iff_ad_ad_eq_neg period).1 hH, neg_neg]
    _ = -∑ s ∈ S, s • ⁅e s, y⁆ := by
        simp only [← smul_lie, ← eigen, ← sum_lie, ← lie_sum, sum_e]
    _ = -∑ s ∈ S, (s + |s|) • ⁅e s, y⁆ := by
        simp only [add_smul, Finset.sum_add_distrib, odd, add_zero]
    _ = ⁅∑ s ∈ S, s⁺ • (-2 : ℝ) • e s, y⁆ := by
        simp [sum_lie, add_abs_eq_two_nsmul_posPart, smul_smul, mul_comm, -lie_skew]
    _ = ⁅∑ s ∈ ι, s⁺ • (-2 : ℝ) • e s, y⁆ := by
        -- The terms with `e s = 0` or `s ≤ 0` vanish.
        rw [Finset.sum_filter_of_ne (by simp +contextual)]
    _ = ⁅∑ s : ι, s.1⁺ • (-2 : ℝ) • e s, y⁆ := by rw [← ι.sum_coe_sort]

/-- **The polydisc theorem.** Each tangent vector `H` at a point `y` of the domain is
`∑ t_j [e j, y]` for some polydisc at `y` and some `t_j > 0`. -/
theorem exists_eq_flatVector (hy : y ∈ D.domain) (hH : H ∈ D.tangent y) :
    ∃ (P : D.Polydisc y) (t : P.ι → ℝ), (∀ j, 0 < t j) ∧ H = P.flatVector t :=
  ((isNormalisedSubalgebra_top hy).exists_eq_flatVector hH (by simp)).imp fun _ ↦ And.right

end HermitianDatum
