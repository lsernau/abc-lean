import Lib.Curve.Residue.Cauchy
import Lib.CurveFamily.Slope
import New.Curves.CanonicalClass.FunctionField.VanishingForms
import New.Curves.CanonicalClass.FunctionField.FrobeniusPairing

/-!
# Degree inequalities from two pairings modulo `p`

This file is the core of the canonical class inequality, which bounds `ω²` for a family of curves by
a sum over the places of the base. Let `F` be a function field of genus at least two over
`k = 𝕜(t)^alg`, `𝕜` algebraically closed of characteristic `p`, and let `x ∈ F` have degree below
`p` and finite branch values among `b = (b i)`. A lift `a ↦ a ^ p + p δ a` of Frobenius on the `b i`
extends to the curve up to an obstruction in `H¹(ω^(-p))` (Deligne–Illusie). A *log tangent vector*,
a vector of velocities of the `b i`, has a Kodaira–Spencer class, with a Frobenius pull-back in the
same space. By residues the two classes (`H` and `W` in `FrobeniusPairing`) are linear forms `P` and
`Q` on `H⁰(ω ^ (p + 1))`, and so pair `H⁰(ωᵃ)` with `H⁰(ωᶜ)` for `a + c = p + 1`.

Main result (`canonical_class_inequality_charP`, the last theorem): fix a weight `l ≥ 2`, and
let `dₗ` be the degree of `H⁰(ωˡ)`; in use `2 dₗ / (l + 2)²` is close to `ω²`. Let `u a` be log
tangent vectors, and let one lift of Frobenius become logarithmic (`IsLogFrobeniusLift`) at each
place if a combination of the `u a ^ p` is added. Then for large `p`
  `2 dₗ / (l + 2)² ≤ ∑ᵥ (term of a local bound at v + O(1 / p))`
for any local Kodaira–Spencer bounds, or *local bounds*, for the poles of the `u a`
(`LocalKodairaSpencerBound`). Idea: a bound for the entries of a pairing bounds the degrees of the
paired spaces. Apply this to `Q`, and to `P` on the two kernels of `Q`, where Cauchy's estimate
bounds it; the section on degrees has the count. Used in `FunctionField.KappaBound`.
-/

noncomputable section

open Curve IntermediateField Matrix Real WittVector Module Module.Dual GeometricField

namespace CanonicalClass

variable {𝕜 F σ : Type} [Field 𝕜] [Field F] [Algebra (Ω 𝕜) F] [IsFunctionField (Ω 𝕜) F]
  [Fintype σ] {x : F} {v : GeometricField.Place 𝕜}

local notation "k" => Ω 𝕜

/-- Think of `y i` as the value `δ (b i)` of a `p`-derivation, which satisfies
`δ (a + c) = δ a + δ c + carry p a c` with `carry p a c = (a^p + c^p - (a + c)^p) / p`. The lift of
Frobenius `a ↦ a^p + p δ a` is logarithmic at the place `v` if `(b i - b j) ^ p` divides
`δ (b i - b j)` in the valuation ring, for all `i`, `j`. This is the analogue of a derivation `D`
with all `D (b i - b j) / (b i - b j)` integral. -/
def IsLogFrobeniusLift (v : GeometricField.Place 𝕜) (p : ℕ) (b y : σ → k) : Prop :=
  ∀ i j, v.abs (y i - y j - carry p (b i - b j) (b j)) ≤ v.abs (b i - b j) ^ p

/-! ### The two classes -/

section Classes

variable {b : σ → Ω 𝕜} (p : ℕ) (y w : σ → Ω 𝕜)

variable (x b) in
/-- The obstruction to extending the lift of Frobenius `δ (b i) = y i` to the curve, as a
repartition that represents a class in `H¹(ω^(-p))`. At the places above `b i` it is the value
`δ x = y i + carry p (x - b i) (b i)` of the local lift with `δ (x - b i) = 0`, and it is zero
elsewhere. -/
def frobeniusLiftObstruction : repartitions k F := repartitionAbove x b fun i ↦
  algebraMap k F (y i) + carry p (x - algebraMap k F (b i)) (algebraMap k F (b i))

/-- Adding `w` to the values `y` of the lift adds to its class the linear form
`η ↦ ∑ w i * res (η dx)`, the residues being taken above `b i`. -/
theorem residuePairing_frobeniusLiftObstruction_add :
    residuePairing x (frobeniusLiftObstruction x b p (y + w)) = residuePairing x
    (frobeniusLiftObstruction x b p y) + branchPairing x b w := by
  simp only [frobeniusLiftObstruction, ← residuePairing_repartitionAbove_comp, ← map_add]
  congr 2 with i
  simp [add_right_comm]

variable [IsTame (Ω 𝕜) x] (hb : IsBranchSet x b)
include hb

/-- At each place `P` the component `H` of the obstruction to lifting Frobenius satisfies
`dH/dx = -x ^ (p - 1) + f` with `f dx^(1 - p)` regular at `P`. This is the hypothesis of
`Curve.exists_pairingKer_eq_bot`. -/
theorem valuation_derivation_frobeniusLiftObstruction_add_le [Fact p.Prime]
    (P : Curve.Place k F) :
    P.1 (derivation k x ((frobeniusLiftObstruction x b p y).1 P) + x ^ (p - 1)) ≤
      .exp ((1 - p) * P.ordForm (diff k x)) := by
  -- The sum is `(x - c) ^ (p - 1)` for a constant `c` such that `(x - c) d/dx` is regular at `P`.
  set H := (frobeniusLiftObstruction x b p y).1 P
  suffices ∃ c : k, (∀ j, P ∈ fibre k x (b j) → b j = c) ∧
      derivation k x H + x ^ (p - 1) = (x - algebraMap k F c) ^ (p - 1) by
    obtain ⟨c, off, eq⟩ := this
    have regular : P.1 (x - algebraMap k F c) ≤ .exp (-P.ordForm (diff k x)) :=
      hb.valuation_sub_le off
    grw [eq, map_pow, regular, ← WithZero.exp_nsmul]
    simp [(Fact.out : p.Prime).pos, sub_mul]
  by_cases! hP : ∃ i, P ∈ fibre k x (b i)
  · -- Above `b i` take `c = b i`. Up to a constant, `H` is `((x - c) ^ p - x ^ p) / p`.
    obtain ⟨i, hP⟩ := hP
    have H_eq : H = algebraMap k F (y i) +
        carry p (x - algebraMap k F (b i)) (algebraMap k F (b i)) :=
      repartitionAbove_apply_of_mem _ hb.injective hP
    refine ⟨b i, fun j above ↦ fibre.unique above hP, ?_⟩
    simp [H_eq, derivation_carry, derivation_self hb.diff_ne_zero]
  · -- Elsewhere `H = 0`; take `c = 0`.
    refine ⟨0, fun j above ↦ (hP j above).elim, ?_⟩
    simp [H, frobeniusLiftObstruction, repartitionAbove, hP]

variable {p y} [Fact p.Prime]

/-- Let the lift of Frobenius with `δ (b i) = y i` have `|δ (b i - b j)| ≤ |b i - b j| ^ p`
(`IsLogFrobeniusLift`). Then the obstruction to extending it to the curve pairs to at most one with
each form of weight `p + 1` and canonical norm at most one. -/
theorem abs_residuePairing_frobeniusLiftObstruction_le [Nontrivial σ]
    (logarithmic : IsLogFrobeniusLift v p b y) {η : F} (hη : η ∈ canonicalBall v.ring x (p + 1)) :
    v.abs (residuePairing x (frobeniusLiftObstruction x b p y) η) ≤ 1 := by
  -- The values above the `b i` have poles of order at most `p`. On a disc of radius `ρ` they
  -- differ by a constant `s` plus a carry, whose arguments have size at most `ρ`.
  let H (i) := algebraMap k F (y i) + carry p (x - algebraMap k F (b i)) (algebraMap k F (b i))
  have degree (i) (P : Curve.Place k F) : P.1 (H i) ≤ max 1 (P.1 x) ^ p := by
    have constant (c : k) : P.1 (algebraMap k F c) ≤ max 1 (P.1 x) :=
      le_max_of_le_left (P.algebraMap_mem_ring c)
    refine P.1.map_add_le (le_trans (P.algebraMap_mem_ring _) (one_le_pow₀ (le_max_left ..))) ?_
    exact valuation_carry_le _ (P.1.map_sub_le (le_max_right ..) (constant _)) (constant _)
  have jump (i j) (V : ConstantReduction v.ring F) {ρ} (d_le : v.ring.valuation (b i - b j) ≤ ρ)
      (z_le : V.norm (x - algebraMap k F (b i)) ≤ ρ) : V.norm (H i - H j) ≤ 1 * ρ ^ p := by
    let s := y i - y j - carry p (b i - b j) (b j)
    let z := x - algebraMap k F (b i)
    let d := algebraMap k F (b i - b j)
    have s_le : v.ring.valuation s ≤ v.ring.valuation ((b i - b j) ^ p) :=
      v.abs.valuation_le_valuation_iff.2 (by simpa using logarithmic i j)
    have carry_le : V.norm (carry p z d) ≤ ρ ^ p :=
      valuation_carry_le _ z_le ((V.norm_algebraMap _).trans_le d_le)
    have difference : H i - H j = algebraMap k F s + carry p z d := by
      have cocycle := carry_add_carry (p := p) z d (algebraMap k F (b j))
      simp only [H, s, z, d, map_sub, map_carry, sub_add_cancel, sub_add_sub_cancel] at cocycle ⊢
      linear_combination cocycle
    rw [difference, one_mul]
    exact V.norm.map_add_le (by grw [V.norm_algebraMap, s_le, map_pow, d_le]) carry_le
  -- Cauchy's estimate bounds the residues by these jumps.
  have cauchy : v.ring.valuation (residuePairing x (repartitionAbove x b H) η) ≤ 1 :=
    hb.valuation_residuePairing_le degree
      (v.abs.valuation_eq_one_iff.2 (v.abs_natCast (NeZero.ne _))) hη jump
  exact (v.ring.valuation_le_one_iff _).1 cauchy

/-- **The obstruction is small on the kernel of a Kodaira–Spencer class.** Let `u i` and `u₀` be
vectors of velocities of the branch values `b`. At the place `v` let the lift `y` of Frobenius be
logarithmic (`IsLogFrobeniusLift`) and let the `e i` be integral. For each `i` let some
`u' = u i - r • u₀` have slopes `(u' j - u' j') / (b j - b j')` of size at most `exp δ ≥ 1`. Then
the obstruction for the moved lift `y + ∑ e i • u i ^ p` is at most `exp (p δ)` on the forms of
weight `p + 1` and norm at most one that the class of `u₀ ^ p` kills. -/
theorem abs_residuePairing_frobeniusLiftObstruction_le_exp [Nontrivial σ] [CharP 𝕜 p]
    {ι : Type*} [Fintype ι] {u : ι → σ → k} {u₀ : σ → k} {e : ι → k} {δ : ℝ} (hδ : 0 ≤ δ)
    (logarithmic : IsLogFrobeniusLift v p b y) (integral : ∀ i, v.abs (e i) ≤ 1)
    (multiple : ∀ i, ∃ r, ∀ q, v.abs (slope b (u i) q - r * slope b u₀ q) ≤ exp δ) {φ : F}
    (hφ : φ ∈ canonicalBall v.ring x (p + 1)) (zero : branchPairing x b (u₀ ^ p) φ = 0) :
    v.abs (residuePairing x (frobeniusLiftObstruction x b p (y + ∑ i, e i • u i ^ p)) φ) ≤
      exp (p * δ) := by
  -- On `φ` the class of `u i ^ p` is that of `u' ^ p`, where `u'` has small slopes. This is the
  -- `p`-th power of the pairing of `u'` with the Cartier image of `φ`.
  have : CharP F p := charP_of_injective_algebraMap' k p
  have hv := v.isNonarchimedean
  have image := cartierOperator_mem_canonicalBall hb.diff_ne_zero hφ
  have motion (i) : v.abs (branchPairing x b (u i ^ p) φ) ≤ exp δ ^ p := by
    obtain ⟨r, slope_le⟩ := multiple i
    calc _ = v.abs (branchPairing x b ((u i - r • u₀) ^ p) φ) := by
          simp [sub_pow_char, smul_pow, zero]
      _ ≤ exp δ ^ p := by
        grw [branchPairing_pow hb.diff_ne_zero, map_pow, hb.abs_branchPairing_le_of_slope_le hv
          (v.abs_natCast (NeZero.ne _)) image (by simpa using slope_le)]
  -- The class differs from that of the logarithmic lift by a combination of these classes.
  have lift_le : v.abs (residuePairing x (frobeniusLiftObstruction x b p y) φ) ≤ exp (p * δ) :=
    (abs_residuePairing_frobeniusLiftObstruction_le hb logarithmic hφ).trans
      (one_le_exp (by positivity))
  have sum_le : v.abs (∑ i, e i * branchPairing x b (u i ^ p) φ) ≤ exp (p * δ) :=
    hv.abs_sum_le_of_forall_le (exp_nonneg _) fun i _ ↦ by
      grw [map_mul, motion, integral, one_mul, exp_nat_mul]
  simpa [residuePairing_frobeniusLiftObstruction_add] using hv.abs_add_le lift_le sum_le

end Classes

/-! ### Degrees

From here on `g` is the genus. That a function `Ψ` of the places *has degree at least* `d`
(`DegreeGE`) stands for: its sum over the places is at least `d`. Let `dₙ` be the degree of
`E n = H⁰(ωⁿ)`, and `R ⊆ E a`, `S ⊆ E c` the kernels of `Q`, for the weights `a ≤ c` of the fibre
lemma (`exists_pairingKer_eq_bot`). A pairing gives a function `Ψ` with at least the degree of the
two quotients by its kernels (`exists_degreeGE_pairing`). Three pairings are used
(`exists_degreeGE_of_pairingKer_eq_bot`).
* `P` on `S × E a` has a small kernel `V` in `S` and none in `E a`. Rank `dim E a`, degree
  `dₐ + (deg S - deg V)`.
* `P` on `R × E c` has no kernel in `R` and some kernel `V'` in `E c`. Rank `dim R`, degree
  `deg R + (d_c - deg V')`. The bracket is the degree of a quotient of the direct image of `ωᶜ`,
  which is nonnegative for `c ≥ 2` (`kollar_semipositivity` in `Lib.CurveFamily.Slope`): the Cartier
  operator divides the poles of forms along the base by `p`, so forms with arbitrarily small poles
  span (`Lib.CurveFamily.CartierNef`). For `c = 1` this can fail in characteristic `p`.
* `Q` on `E a × E c`. Rank `dim E c - dim S`, degree `(dₐ - deg R) + (d_c - deg S)`.

The degrees add up to at least `2 dₐ + (d_c - deg V)`. This is at least about `p² ω² / 3`, as `dₙ`
is about `n² ω² / 2` and `3 (2 a² + c²) = 2 (a + c)² + (2 a - c)²` (`le_two_mul_degree_add`).
The first two ranks add up to at most `dim E a + dim E c = (2 g - 2) p`. The third is at most
`dim E a`, and at most `dim E c - dim E a` since `dim S ≥ dim E a`; so three times it is at most
`(2 g - 2) p`. Hence if `exp γ ≥ 1` bounds `P` on the kernel of `Q` and `exp β ≥ 1` bounds `Q`, the
sum of the three functions at a place is at most `(2 g - 2) p (γ + β / 3)`.
From here on `δ` is not the
`p`-derivation but the number `B.δ` of a local bound `B`, the rank-one error, which measures how far
the `u a` are from multiples of one vector (`rankOneErrors`). With `p δ` and `p B.β` for `γ` and `β`
the bound is the source of `3 δ + B.β` in `B.term`.

The weights `a`, `c` grow with `p`, so `dₐ` and `d_c` cannot be taken over from characteristic zero.
One weight `l` can, and products of forms give `dₙ ≥ n² dₗ / (l + 2)²` for large `n`
(`le_hodgeDegree_sub_degree`). By Mumford's formula `dₗ / (l + 2)²` tends to `ω² / 2`. -/

variable [IsAlgClosed 𝕜] [IsTame (Ω 𝕜) x] (hx : Transcendental (Ω 𝕜) x)

local notation "E" => pluricanonical k x
local notation "d" => hodgeDegree 𝕜 x
local notation "deg" n:arg V:arg => degree (fun v ↦ canonicalNorm v.abs x n) V

section

include hx

/-- **Determinants on a quotient of a space of forms.** Let `ℓ` map `A ⊆ E n` onto `k ^ m`. Some
function `Ψ` of the places has at least the degree of the quotient of `A` by the kernel, and this
property. At each place, for effective divisors `Z i` of degree at most `i` there are integral forms
`ζ i ∈ A` that vanish on `Z i` with `log |det (ℓ ζ)| ≥ Ψ`. -/
theorem exists_degreeGE_quotient {n m : ℕ} {A : Submodule k F} [Module.Finite k A] (hA : A ≤ E n)
    {ℓ : A →ₗ[k] Fin m → k} (onto : Function.Surjective ℓ) :
    ∃ Ψ, (places 𝕜).DegreeGE Ψ (deg n A - deg n (ℓ.ker.map A.subtype)) ∧
      ∀ (v : GeometricField.Place 𝕜) (Z : ℕ → Divisor k F), (∀ i, 0 ≤ Z i ∧ (Z i).deg ≤ i) →
        ∃ ζ : Fin m → A, (∀ i : Fin m, ↑(ζ i) ∈ vanishingForms v.ring x n (Z i)) ∧
          exp (Ψ v) ≤ v.abs (of (ℓ ∘ ζ)).det := by
  -- To vanish on `Z i` is at most `i` conditions, and forms of norm one are integral.
  obtain ⟨Ψ, degree, large⟩ := ((isAdelic_canonicalNorms hx).mono hA).exists_exp_le_abs_det onto
  refine ⟨Ψ, degree, fun v Z flag ↦ ?_⟩
  obtain ⟨ζ, unit, le⟩ := large v _ fun i ↦ Divisor.finrank_le_finrank_comap_add hA (flag i)
  exact ⟨ζ, fun i ↦ ⟨(mem_canonicalBall_iff hx).2 ⟨hA (ζ i).2, (unit i).2.le⟩, (unit i).1⟩, le⟩

/-- **The degree inequality for a pairing.** Let `A ⊆ E a = H⁰(ωᵃ)`, and let the linear form `P`
pair `A` with `E c = H⁰(ωᶜ)` by `P (ζ η)`. Both kernels have the same codimension `m`, the rank.
Bounds for the entries bound the degrees of the quotients of `A` and `E c` by the kernels: some real
function `Ψ` on the places has at least the sum of these two degrees as its degree. Moreover
`Ψ v ≤ m β + C` if, on the integral forms in a space `S` that contains all `ζ η`, the values of `P`
at `v` are at most `exp β` up to factors for rows and columns of total size `exp C`
(`EntriesLE`). -/
theorem exists_degreeGE_pairing {a c n : ℕ} {A : Submodule k F} [Module.Finite k A] (hA : A ≤ E a)
    (weights : a + c = n) (P : Dual k F) :
    ∃ m Ψ, finrank k (P.pairingKer A (E c)) + m = finrank k A ∧
      finrank k (P.pairingKer (E c) A) + m = finrank k (E c) ∧ (places 𝕜).DegreeGE Ψ
        (deg a A - deg a (P.pairingKer A (E c)) + (d c - deg c (P.pairingKer (E c) A))) ∧
      ∀ (v : GeometricField.Place 𝕜) S β C, A * E c ≤ S →
        EntriesLE x v.isNonarchimedean P S n β C → Ψ v ≤ m * β + C := by
  -- The pairing is the dot product of two quotients, `ℓ` of `A` and `ℓ'` of `E c`.
  obtain ⟨m, ℓ, ℓ', onto, onto', eq : ∀ (ζ : A) (η : E c), P (ζ * η) = ℓ ζ ⬝ᵥ ℓ' η⟩ :=
    P.exists_eq_dotProduct A (E c)
  obtain ⟨ker : P.pairingKer A (E c) = ℓ.ker.map A.subtype, rank⟩ :=
    pairingKer_eq_map_ker onto onto' eq
  obtain ⟨ker' : P.pairingKer (E c) A = ℓ'.ker.map (E c).subtype, rank'⟩ :=
    pairingKer_eq_map_ker (P := P) onto' onto fun η ζ ↦ by rw [mul_comm, eq, dotProduct_comm]
  -- Each quotient has a function whose degree is its own, and that bounds determinants from below.
  obtain ⟨Ψ, hΨ, rows⟩ := exists_degreeGE_quotient hx hA onto
  obtain ⟨Ψ', hΨ', columns⟩ := exists_degreeGE_quotient hx le_rfl onto'
  refine ⟨m, Ψ + Ψ', rank, rank', ?_, fun v S β C products ⟨Z, t, flag, cost, entries⟩ ↦ ?_⟩
  · -- The degrees add up.
    simpa only [ker, ker', ← neg_add] using! hΨ.add hΨ'
  -- At `v` take integral forms that vanish on the `Z i`, on which `ℓ`, `ℓ'` have large
  -- determinants.
  obtain ⟨ζ, hζ, le : exp (Ψ v) ≤ v.abs (of (ℓ ∘ ζ)).det⟩ := rows v Z flag
  obtain ⟨η, hη, le' : exp (Ψ' v) ≤ v.abs (of (ℓ' ∘ η)).det⟩ := columns v Z flag
  have entry_le (i j : Fin m) : v.abs (P (ζ i * η j)) ≤ exp (β + t i + t j) :=
    entries i j _ (products (Submodule.mul_mem_mul (ζ i).2 (η j).2))
      (weights ▸ mul_mem_vanishingForms (hζ i) (hη j))
  -- Then apply Hadamard's inequality.
  rw [← exp_le_exp]
  calc exp (Ψ v + Ψ' v) ≤ v.abs (of (ℓ ∘ ζ) * (of (ℓ' ∘ η))ᵀ).det := by
        grw [exp_add, le, le', det_mul, det_transpose, map_mul]
    _ = v.abs (of fun i j ↦ P (ζ i * η j)).det := by simp only [eq]; rfl
    _ ≤ exp (m * β + ∑ i : Fin m, t i + ∑ j : Fin m, t j) := by
        simpa [AbsoluteValue.arch, v.isNonarchimedean, Finset.sum_add_distrib] using!
          v.abs.det_le_exp (A := of _) entry_le
    _ ≤ exp (m * β + C) := by grw [cost, add_assoc, add_halves]

/-- **Three pairings added up**, to bound the degrees `dₙ` of the spaces `E n = H⁰(ωⁿ)` by the sizes
of two linear forms `P` and `Q` on the forms of weight `a + c = p + 1`, where `a, c ≥ 2`. Let
`R ⊆ E a` and `S ⊆ E c` be the kernels of `Q`; the pairings are `P` on `S × E a` and on `R × E c`,
and `Q` on `E a × E c`. Suppose that the first has no kernel in `E a`, and let `V` be its kernel in
`S`. Then some real function `Ψ` of the places has degree (sum over the places) at least
`2 dₐ + (d_c - deg V)`, and
  `Ψ v ≤ (2 g - 2) p (γ + β / 3) + C`
for all `γ, β ≥ 0` and `C` such that, on the forms of norm at most one at `v`,
* `β` and `C` bound the values of `Q` as in `EntriesLE`, and
* `P` is at most `exp γ` on the kernel of `Q`. -/
theorem exists_degreeGE_of_pairingKer_eq_bot (p : ℕ) [Fact p.Prime] [CharP 𝕜 p]
    (hg : 2 ≤ genus k F) {a c : ℕ} (ha : 2 ≤ a) (hc : 2 ≤ c) (sum_eq : a + c = p + 1)
    {P Q : Dual k F} (perfect : P.pairingKer (E a) (Q.pairingKer (E c) (E a)) = ⊥) :
    ∃ Ψ, (places 𝕜).DegreeGE Ψ
        (2 * d a + (d c - deg c (P.pairingKer (Q.pairingKer (E c) (E a)) (E a)))) ∧
      ∀ v : GeometricField.Place 𝕜, ∀ γ ≥ 0, ∀ β ≥ 0, ∀ C,
        (Q_le : EntriesLE x v.isNonarchimedean Q ⊤ (p + 1) β C) →
        (P_le : ∀ φ ∈ canonicalBall v.ring x (p + 1), Q φ = 0 → v.abs (P φ) ≤ exp γ) →
        Ψ v ≤ (2 * genus k F - 2) * p * (γ + β / 3) + C := by
  -- Let `R`, `S` be the kernels of `Q`. Apply the degree inequality to `P` on `S × E a` and on
  -- `R × E c`, and to `Q` on `E a × E c`.
  set S := Q.pairingKer (E c) (E a)
  let R := Q.pairingKer (E a) (E c)
  have ⟨R_le, S_le⟩ : R ≤ E a ∧ S ≤ E c := ⟨pairingKer_le .., pairingKer_le ..⟩
  have perfect' : P.pairingKer R (E c) = ⊥ :=
    eq_bot_mono (fun ζ hζ ↦ mem_pairingKer.2 ⟨R_le hζ.1, fun η hη ↦ hζ.2 η (S_le hη)⟩) perfect
  obtain ⟨m₁, Ψ₁, rank₁, rank₁', hΨ₁, le₁⟩ :=
    exists_degreeGE_pairing hx S_le (add_comm a c ▸ sum_eq) P
  obtain ⟨m₂, Ψ₂, -, rank₂', hΨ₂, le₂⟩ := exists_degreeGE_pairing hx R_le sum_eq P
  obtain ⟨m₃, Ψ₃, rank₃, rank₃', hΨ₃, le₃⟩ := exists_degreeGE_pairing hx (le_refl (E a)) sum_eq Q
  -- As `P` has no kernel in `E a` and in `R`, the three degrees are `(deg S - deg V) + d a`,
  -- `deg R + (d c - deg V')` and `(d a - deg R) + (d c - deg S)`, with `d n = deg (E n)`.
  -- In the sum `deg R` and `deg S` cancel, and `d c - deg V' ≥ 0`.
  set V := P.pairingKer S (E a)
  have total_degree : (places 𝕜).DegreeGE (fun v ↦ Ψ₁ v + Ψ₂ v + Ψ₃ v)
      (2 * d a + (d c - deg c V)) := by
    have nef : deg c (P.pairingKer (E c) R) ≤ d c :=
      kollar_semipositivity p hx hg hc (pairingKer_le ..)
    refine ((hΨ₁.add hΨ₂).add hΨ₃).mono (fun _ ↦ by linarith) ?_
    simp only [perfect, perfect', degree_bot, hodgeDegree] at nef ⊢
    linarith
  refine ⟨_, total_degree, fun v γ hγ β hβ C entries small ↦ ?_⟩
  -- In the first two pairings the products lie in the kernel of `Q`, where `P` is at most `exp γ`.
  have killed (A B) : Q.pairingKer A B * B ≤ Q.ker := Submodule.mul_le.2 fun _ hζ ↦ hζ.2
  have bounded : EntriesLE x v.isNonarchimedean P Q.ker (p + 1) γ 0 :=
    ⟨0, 0, by simp, by simp, fun _ _ φ zero hφ ↦ by simpa using small φ hφ.1 zero⟩
  have first : Ψ₁ v ≤ m₁ * γ + 0 := le₁ v _ γ 0 (killed ..) bounded
  have second : Ψ₂ v ≤ m₂ * γ + 0 := le₂ v _ γ 0 (killed ..) bounded
  have third : Ψ₃ v ≤ m₃ * β + C := le₃ v ⊤ β C le_top entries
  -- The first two ranks are at most the dimensions. The third is at most `dim E a`, and it is
  -- `dim E c - dim S` with `dim S ≥ m₁ = dim E a`; so it is at most a third of the total.
  have m₁_eq : m₁ = finrank k (E a) := by rwa [perfect, finrank_bot, zero_add] at rank₁'
  have add_le : m₁ + m₂ ≤ finrank k (E a) + finrank k (E c) := by linarith [m₁_eq, rank₂']
  have third_le : 3 * m₃ ≤ finrank k (E a) + finrank k (E c) := by
    linarith [m₁_eq, rank₁, rank₃, rank₃']
  have total : (finrank k (E a) + finrank k (E c) : ℤ) = (2 * genus k F - 2) * p := by
    zify [finrank_pluricanonical hx.diff_ne_zero hg ha,
      finrank_pluricanonical hx.diff_ne_zero hg hc] at sum_eq ⊢
    linear_combination (2 * genus k F - 2) * sum_eq
  rify at add_le third_le total
  calc Ψ₁ v + Ψ₂ v + Ψ₃ v ≤ (m₁ + m₂) * γ + 3 * m₃ * (β / 3) + C := by linarith
    _ ≤ _ := by grw [add_le, third_le, total, mul_add]

/-- **Both degrees grow like squares.** Let `l ≥ 2`. Let `V` be a space of forms of weight `c`, and
let `c ≥ a ≥ (dim V + 2 l + 5) (l + 2)` and `a + c ≥ p`. Then
`2 dₐ + (d_c - deg V) ≥ (2 / 3) (p / (l + 2))² dₗ`. -/
theorem le_two_mul_degree_add (p : ℕ) [Fact p.Prime] [CharP 𝕜 p] (hg : 2 ≤ genus k F)
    {l a c : ℕ} (hl : 2 ≤ l) {V : Submodule k F} [Module.Finite k V] (le : V ≤ E c)
    (large : (finrank k V + 2 * l + 5) * (l + 2) ≤ a) (a_le : a ≤ c) (p_le : p ≤ a + c) :
    2 / 3 * (p / (l + 2)) ^ 2 * d l ≤ 2 * d a + (d c - deg c V) := by
  have nonneg : 0 ≤ d l := hodgeDegree_nonneg p hx hg hl
  have whole : (a / (l + 2)) ^ 2 * d l ≤ d a - deg a ⊥ :=
    le_hodgeDegree_sub_degree p hx hg hl bot_le (by grind [finrank_bot])
  have most : (c / (l + 2)) ^ 2 * d l ≤ d c - deg c V :=
    le_hodgeDegree_sub_degree p hx hg hl le (large.trans a_le)
  rw [degree_bot] at whole
  -- Add them up by `3 (2 a² + c²) = 2 (a + c)² + (2 a - c)²`.
  grw [p_le, Nat.cast_add]
  linear_combination 2 * whole + most + d l / 3 * sq_nonneg ((2 * a - c) / (l + 2) : ℝ)

end

/-- **A degree bound from the two classes.** Let `P` be the obstruction to extending the lift
`δ (b i) = y i` of Frobenius and `Q` the linear form `η ↦ ∑ w i * res (η dx)`, on a curve of genus
`g ≥ 2`. Let `l ≥ 2` and `p ≥ 90 (g + l) (l + 2)`. Then some function `Ψ` of the places has degree
at least `(2 / 3) (p / (l + 2))² dₗ`, for the degree `dₗ` of `H⁰(ωˡ)`. Moreover
`Ψ v ≤ (2 g - 2) p (γ + β / 3) + C` for all `γ, β ≥ 0` and `C` such that
* `Q_le`: the values of `Q` at `v` on the integral forms of weight `p + 1` are at most `exp β`, up
  to factors for rows and columns of total size `exp C` (`EntriesLE`), and
* `P_le`: `P` is at most `exp γ` on the forms of norm at most one in the kernel of `Q`. -/
theorem exists_degreeGE_frobeniusLiftObstruction {p l : ℕ} [Fact p.Prime] [CharP 𝕜 p]
    {b : σ → k} (hb : IsBranchSet x b) (hg : 2 ≤ genus k F) (hl : 2 ≤ l)
    (hp : 90 * (genus k F + l) * (l + 2) ≤ p) (y w : σ → k) :
    ∃ Ψ, (places 𝕜).DegreeGE Ψ (2 / 3 * (p / (l + 2)) ^ 2 * d l) ∧
      ∀ v : GeometricField.Place 𝕜, ∀ γ ≥ 0, ∀ β ≥ 0, ∀ C,
        (Q_le : EntriesLE x v.isNonarchimedean (branchPairing x b w) ⊤ (p + 1) β C) →
        (P_le : ∀ φ ∈ canonicalBall v.ring x (p + 1), branchPairing x b w φ = 0 →
          v.abs (residuePairing x (frobeniusLiftObstruction x b p y) φ) ≤ exp γ) →
        Ψ v ≤ (2 * genus k F - 2) * p * (γ + β / 3) + C := by
  -- The class `Q` is that of a repartition `W` with constant entries. So the fibre lemma gives
  -- weights `a ≤ c` in which `P` pairs `E a` nearly perfectly with the kernel `S c a` of `Q` in
  -- weight `c`.
  rw [← residuePairing_repartitionAbove_comp]
  set W := repartitionAbove x b (algebraMap k F ∘ w)
  have constant (R) : derivation k x (W.1 R) = 0 := by simp [W, repartitionAbove, apply_ite]
  have p_large : 20 ≤ p := by nlinarith
  let P : Dual k F := residuePairing x (frobeniusLiftObstruction x b p y)
  let S (c a) := (residuePairing x W).pairingKer (E c) (E a)
  obtain ⟨a, c, sum_eq : a + c = p + 1, a_le : a ≤ c, third : p ≤ 3 * a + 14,
      perfect : P.pairingKer (E a) (S c a) = ⊥,
      corank : finrank k (P.pairingKer (S c a) (E a)) ≤ 30 * genus k F⟩ :=
    exists_pairingKer_eq_bot hb.diff_ne_zero constant
      (valuation_derivation_frobeniusLiftObstruction_add_le p y hb) hg p_large
  set V := P.pairingKer (S c a) (E a)
  -- Both weights are at least about `p / 3 ≥ 30 (g + l) (l + 2)`, and `dim V ≤ 30 g`.
  have large : (finrank k V + 2 * l + 5) * (l + 2) ≤ a := by nlinarith
  have growth : 2 / 3 * (p / (l + 2)) ^ 2 * d l ≤ 2 * d a + (d c - deg c V) :=
    le_two_mul_degree_add hb.transcendental p hg hl ((pairingKer_le ..).trans (pairingKer_le ..))
      large a_le (by omega)
  -- The three pairings give a function with the degree on the right.
  obtain ⟨Ψ, hΨ : (places 𝕜).DegreeGE Ψ (2 * d a + (d c - deg c V)), estimate⟩ :=
    exists_degreeGE_of_pairingKer_eq_bot hb.transcendental p hg (by omega) (by omega) sum_eq perfect
  exact ⟨Ψ, hΨ.trans_le (neg_le_neg growth), estimate⟩

/-- **A form of the canonical class inequality in characteristic `p`**:
`N ≤ ∑ᵥ (term at v + O(1 / p))` for `N = 2 dₗ / (l + 2)²`, which is near `ω²` if `l` is large;
here `l ≥ 2` and `p ≥ 90 (g + l) (l + 2)`. Take a cover of the line over `𝕜(t)^alg` and vectors
`u a` of velocities of its branch values. Suppose that the lift `y` of Frobenius becomes logarithmic
(`IsLogFrobeniusLift`) at each place if a combination of the `u a ^ p` is added. Then some function
`ψ` of the places has degree at least `N`, and
`ψ v ≤ B.term + 54 g B.r / p` for each estimate `B` of the poles of the `u a` at `v`
(`LocalKodairaSpencerBound`). For example, for one vector whose Kodaira–Spencer class is at most
`exp β ≥ 1` on the forms of norm at most one, the term is `(2 g - 2) β` and `B.r = 0`. In general
`exp B.r` is a further pole, caused by at most `6 g` nodes of the stable model; the error pays for
rounding orders of vanishing there. -/
theorem canonical_class_inequality_charP {p l : ℕ} [Fact p.Prime] [CharP 𝕜 p] (hl : 2 ≤ l)
    {m g : ℕ} (hp : 90 * (g + l) * (l + 2) ≤ p) {X : BranchedCover k F m g}
    {ι : Type*} [Fintype ι] {y : Fin (m + 2) → k} {u : ι → Fin (m + 2) → k}
    (lifts : ∀ v : GeometricField.Place 𝕜,
      ∃ z : ι → k, IsLogFrobeniusLift v p X.b (y + ∑ a, z a • u a ^ p)) :
    ∃ ψ, (places 𝕜).DegreeGE ψ (2 / (l + 2) ^ 2 * hodgeDegree 𝕜 X.x l) ∧
      ∀ (v : GeometricField.Place 𝕜) (B : X.LocalKodairaSpencerBound u v.abs),
        ψ v ≤ B.term + 54 * g * B.r / p := by
  -- The pairings need one lift `y + U z₀` and one vector `u₀` for all places. At a place the class
  -- of a logarithmic lift `y + U z` is at most one, and `z₀ - z` is integral. Each `u a` is a
  -- multiple of `u₀` up to slopes of size `exp δ`; the multiple drops out on the kernel of `Q`. So
  -- there `|P| ≤ exp (p δ)`. Take `ψ = 3 Ψ / p²`.
  have hb := X.isBranchSet
  let x := X.x
  let b := X.b
  -- One move `z₀` is near a logarithmic one at each place. One vector `u₀` has the largest poles.
  let U (z : ι → k) := ∑ a, z a • u a ^ p
  obtain ⟨z₀, near⟩ : ∃ z₀ : ι → k, ∀ w : GeometricField.Place 𝕜, ∃ z,
      IsLogFrobeniusLift w p b (y + U z) ∧ ∀ a, w.abs (z₀ a - z a) ≤ 1 := by
    refine exists_forall_abs_sub_le_one p fun v ↦ (lifts v).imp fun z logarithmic ↦ ?_
    simp only [IsLogFrobeniusLift, ← map_pow, Filter.eventually_all] at logarithmic ⊢
    exact fun i j ↦ v.eventually_abs_le (logarithmic i j)
  obtain ⟨h, general : ∀ (w : GeometricField.Place 𝕜) q a,
      w.abs (slope b (u a) q) ≤ max 1 (w.abs (∑ i, h i • slope b (u i) q))⟩ :=
    exists_forall_abs_le_abs_sum fun q a ↦ slope b (u a) q
  let u₀ := ∑ a, algebraMap 𝕜 k (h a) • u a
  let P : Dual k F := residuePairing x (frobeniusLiftObstruction x b p (y + U z₀))
  let Q : Dual k F := branchPairing x b (u₀ ^ p)
  -- Three pairings by `P` and `Q` give a function `Ψ` whose degree grows like `p²`.
  obtain ⟨Ψ, hΨ : (places 𝕜).DegreeGE Ψ
      (2 / 3 * (p / (l + 2)) ^ 2 * hodgeDegree 𝕜 x l), estimate⟩ :=
    exists_degreeGE_frobeniusLiftObstruction hb X.two_le_genus hl (by rwa [X.genus_eq])
      (y + U z₀) (u₀ ^ p)
  rw [X.genus_eq] at estimate
  refine ⟨fun w ↦ 3 / p ^ 2 * Ψ w,
    (hΨ.const_mul (3 / p ^ 2)).mono (by simp) (le_of_eq (by field [NeZero.ne p])), fun w B ↦ ?_⟩
  obtain ⟨z, logarithmic, close⟩ := near w
  -- At `w` the rank-one error `B.δ` of the local bound bounds `P` on the kernel of `Q`.
  have hδ : 0 ≤ B.δ := B.rank_one.1
  have h_le (i) : w.abs (algebraMap 𝕜 k (h i)) ≤ 1 := w.abs_algebraMap_le_one (h i)
  have multiple (i) : ∃ r, ∀ q, w.abs (slope b (u i) q - r * slope b u₀ q) ≤ exp B.δ :=
    exists_abs_sub_mul_le B.rank_one w.isNonarchimedean h_le (by simp [u₀, b])
      (by simpa [u₀] using general w) i
  have move : y + U z₀ = y + U z + ∑ a, (z₀ a - z a) • u a ^ p := by simp [U, sub_smul]
  have small (φ) (hφ : φ ∈ canonicalBall w.ring x (p + 1)) (zero : Q φ = 0) :
      w.abs (P φ) ≤ exp (p * B.δ) := by
    simpa only [P, move] using
      abs_residuePairing_frobeniusLiftObstruction_le_exp hb hδ logarithmic close multiple hφ zero
  -- The local bound also controls the entries of `Q`. Its term pays for `δ`, `β` and the nodes.
  let C := p ^ 2 * B.r * ∑ j, 1 / B.m j + 18 * p * g * B.r
  have entries : EntriesLE x w.isNonarchimedean Q ⊤ (p + 1) (p * B.β) C := B.entriesLE h_le
  have Ψ_le : Ψ w ≤ (2 * g - 2) * p * (p * B.δ + p * B.β / 3) + C :=
    estimate w _ (by positivity) _ (by positivity [B.β_nonneg]) C entries small
  calc 3 / p ^ 2 * Ψ w ≤ 3 / p ^ 2 * ((2 * g - 2) * p * (p * B.δ + p * B.β / 3) + C) := by gcongr
    _ = B.term + 54 * g * B.r / p := by
      simp only [BranchedCover.LocalKodairaSpencerBound.term, C]
      field [NeZero.ne p]

end CanonicalClass
