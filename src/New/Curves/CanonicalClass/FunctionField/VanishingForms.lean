import Lib.LinearAlgebra.Determinant.Bounds
import Lib.Cartier.Curve
import New.Curves.CanonicalClass.LogTangent

/-!
# Kodaira–Spencer pairings in characteristic `p` on forms that vanish near the nodes

This file, the second in the reading order of `FunctionField`, accounts for the node term of a local
Kodaira–Spencer bound (`LocalKodairaSpencerBound`) in the proof modulo `p` of the canonical class
inequality (`FunctionField.PairingDegrees`). Let `F` be a function field of genus at least two over
an algebraically closed nonarchimedean field of characteristic `p`, and `x ∈ F` a tame map to the
line. *Integral* forms are those of canonical norm at most one (`canonicalBall`), the sections of
`ωⁿ` on the stable model. A log tangent vector `u` at the branch values has a Kodaira–Spencer class
`⟨u, ·⟩` on `H⁰(ω²)` (`branchPairing`), with the Frobenius pull-back `⟨u ^ p, ·⟩` on
`H⁰(ω ^ (p + 1))`.

Take one node `X Y = c` of thickness `T = -log |c|` that causes a pole of size `exp r`, `r ≤ T`:
each integral `ψ` has `|⟨u, ψ⟩| ≤ exp β`, or `|⟨u, ψ⟩| ≤ exp (β + r) |ψ (Q)|` at a point
`Q : X = Y = ±√c`. The plain bound for the `s × s` minors of `⟨u ^ p, ζ η⟩` on integral forms is
`exp (s p (β + r))`. **Main result** (`LocalKodairaSpencerBound.entriesLE`): if row and column `i`
vanish on a suitable divisor of degree at most `i`, then the entries are so small that Hadamard's
inequality gives `exp (s p β + p² r² / T + O(p r))`. In use `s ≤ (2 g - 2) p / 3`, so after
division by `p² / 3` the pole costs `3 r² / T` in place of `(2 g - 2) r`. Idea: `⟨u ^ p, ζ η⟩ = ⟨u,
ψ⟩ ^ p` for the Cartier image `ψ` of `ζ η`, which is small at `Q` if `ζ η` has many zeros near the
node. Most rows and columns can have them; the last section has the count.
-/

open FunctionField Module WithZero

noncomputable section

namespace Curve

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [IsFunctionField k F]
  {W : ValuationSubring k} {x : F}

variable (W x) in
/-- The integral forms `φ (dx)ⁿ` over `W` that vanish on the divisor `Z`. -/
def vanishingForms (n : ℕ) (Z : Divisor k F) : Set F :=
  ↑(canonicalBall W x n) ∩ (n • divForm (diff k x) - Z).sections

/-- Weights and zeros add up in a product of integral forms. -/
theorem mul_mem_vanishingForms {a c : ℕ} {Z Z' : Divisor k F} {ζ η : F}
    (hζ : ζ ∈ vanishingForms W x a Z) (hη : η ∈ vanishingForms W x c Z') :
    ζ * η ∈ vanishingForms W x (a + c) (Z + Z') :=
  ⟨mul_mem_canonicalBall hζ.1 hη.1,
    by simpa only [add_nsmul, add_sub_add_comm] using! Divisor.mul_mem_sections hζ.2 hη.2⟩

omit [IsAlgClosed k] in
/-- To vanish on an effective divisor `Z` of degree at most `i` is at most `i` linear conditions on
the sections of `D`. -/
theorem Divisor.finrank_le_finrank_comap_add {D Z : Divisor k F} {A : Submodule k F}
    (hA : A ≤ D.sections) {i : ℕ} (hZ : 0 ≤ Z ∧ Z.deg ≤ i) :
    finrank k A ≤ finrank k ((D - Z).sections.comap A.subtype) + i := by
  -- The sum of `A` and `L(D - Z)` lies in `L(D)`, whose dimension is at most `ℓ(D - Z) + deg Z`.
  have := Submodule.finiteDimensional_of_le hA
  have le : D - Z ≤ D := sub_le_self D hZ.1
  have count : finrank k A + (D - Z).ell ≤ D.ell + finrank k ↥(A ⊓ (D - Z).sections) := by
    grw [ell, ← A.finrank_sup_add_finrank_inf_eq,
      Submodule.finrank_mono (sup_le hA (sections_mono le)), ell]
  have cost : (D.ell : ℤ) ≤ (D - Z).ell + Z.deg := by simpa using ell_le_ell_add_deg_sub le
  rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
  omega

end Curve

/-! ### Forms that vanish near a node

In this section `𝔭` is the local ring at a closed point of the special fibre of a nodal model `M`,
that is, some branch passes through it; `M.sp Q` is that at the point below a place `Q`, and
`θ` generates `ω` there, like `dX/X` at `X Y = c`. The *coefficient* of `φ (dx)ⁿ = a θⁿ` is `a`
(`localCoeff`). The letter `δ` is the derivation `d/θ`, `J` is the *Jacobian ideal* that its values
generate, `(X, Y)` at a node, and `C` is the Cartier operator. At a place of depth `D` the members
of `Jⁿ` have size at most `exp (-n D)`.

The function `t` has a simple zero on both branches, and so two zeros on the annulus of the points
that reduce to the node; in use `t = δ u`, like `X - Y = δ (X + Y)`. Three steps follow: if a form
vanishes `n` times at these zeros, `tⁿ` divides its coefficient; then the `p`-th power of the
coefficient of its Cartier image lies in `Jⁿ`; so it is small at deep places. In the statements `Y`
is the divisor of the two zeros, not the coordinate. -/

namespace Curve.Model

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [IsFunctionField k F]
  {v : AbsoluteValue k ℝ} {hv : IsNonarchimedean v} {M : Model (v.valuationSubring hv) F}
  {𝔭 : Subalgebra (v.valuationSubring hv) F} {x : F}
  (hM : M.IsNodal) (hx : diff k x ≠ 0)
include hM hx

local notation "J" => M.jacobianIdeal 𝔭

/-- Let `t` have a simple zero on both branches of a node. If an integral form vanishes `i` times at
the zeros of `t` above the node, then `t ^ i` divides its coefficient. -/
theorem IsNodal.pow_dvd_localCoeff (node : 𝔭 ∈ M.nodes) {t : 𝔭} {n i : ℕ} {φ}
    (ht : M.IsBranchUniformizer 𝔭 t)
    (hφ : φ ∈ vanishingForms (v.valuationSubring hv) x n (i • M.divAt 𝔭 t)) :
    t ^ i ∣ ⟨_, hM.localCoeff_mem hφ.1 node.nonempty⟩ := by
  -- Above the node `θ` has neither zeros nor poles. So the coefficient has the order of the form,
  -- which is at least `z`; that of `φ` is at least `z - d`, where `d` is the order of `(dx) ^ n`.
  refine ht.pow_dvd node.nonempty fun P hP ↦ ?_
  let d := (n • divForm (diff k x)) P
  let z := (i • M.divAt 𝔭 t) P
  have zeros : P.1 φ ≤ exp (d - z) := hφ.2 P
  calc P.1 (M.localCoeff 𝔭 x n φ) = P.1 φ / exp d := hP ▸ hM.valuation_localCoeff hx P
    _ ≤ exp (d - z) / exp d := div_le_div_of_nonneg_right zeros zero_le
    _ = exp (-z) := by rw [← exp_sub, sub_sub_cancel_left]

variable {p : ℕ} [Fact p.Prime] [CharP F p] {h𝔭 : (M.branchesAt 𝔭).Nonempty}

local notation "δ" => hM.localDerivation h𝔭
local notation "C" => Cartier.cartierOperator p fun _ : Unit ↦ x

/-- At a closed point of a nodal model, with local ring `𝔭` and generator `θ` of the dualising
sheaf, write `φ (dx) ^ (p + 1) = g θ ^ (p + 1)` and its Cartier image `C φ (dx)² = y θ²`, and let
`g`, `y` and `u` lie in `𝔭`. If `δ u = du / θ` is nonzero and its `n`-th power divides `g`, then
`y ^ p` lies in `J ^ n`. Here `J` is the Jacobian ideal, spanned by all `δ a` for `a ∈ 𝔭`
(`jacobianIdeal`); at a node `X Y = c` it is `(X, Y)`. -/
theorem IsNodal.cartierOperator_pow_mem_jacobianIdeal_pow {n φ} {u g y : 𝔭}
    (ne : (δ u : F) ≠ 0) (g_eq : g = M.localCoeff 𝔭 x (p + 1) φ)
    (y_eq : y = M.localCoeff 𝔭 x 2 (C φ)) (dvd : δ u ^ n ∣ g) : y ^ p ∈ J ^ n := by
  have deriv_mem (g) : δ g ∈ J := hM.localDerivation_mem g
  cases n with
  | zero => simp
  | succ n =>
    -- Write `g = δ u · h` with `h ∈ J ^ n`. Both terms of Katz's formula lie in `J ^ (n + 1)`,
    -- as `δ` maps each power of `J` into itself.
    obtain ⟨h, hh, rfl⟩ : ∃ h ∈ J ^ n, g = δ u * h :=
      let ⟨q, eq⟩ := dvd
      ⟨δ u ^ n * q, Ideal.mul_mem_right q _ (Ideal.pow_mem_pow (deriv_mem u) n), by rw [eq]; ring⟩
    have katz : y ^ p = δ^[p] u * h - δ^[p - 1] (δ u * h) := by
      let D := M.localDeriv 𝔭
      have coe_iterate (m) (f : 𝔭) : (δ^[m] f : F) = D^[m] f :=
        Function.Semiconj.iterate_right hM.coe_localDerivation m f
      have value : D u * h = φ * D x ^ (1 * p + 1) := by rwa [one_mul]
      have du : diff k u.1 ≠ 0 :=
        mt (by simp [localDeriv, dualVectorField_apply, formRatio, ·]) ne
      have power : D^[p] u = D^[p] u / D u * D u := (div_mul_cancel₀ _ ne).symm
      ext
      push_cast [coe_iterate, hM.coe_localDerivation, y_eq, localCoeff]
      rw [katz_formula hx du power value, ← mul_assoc, ← power]
    have first : δ^[p] u * h ∈ J ^ (n + 1) := by
      rw [← Nat.succ_pred (NeZero.ne p), Function.iterate_succ_apply']
      exact Ideal.mul_mem_mul_rev hh (deriv_mem _)
    have stable : Set.MapsTo δ ↑(J ^ (n + 1)) ↑(J ^ (n + 1)) := fun _ ↦
      Derivation.apply_mem_pow_mul δ (fun g _ ↦ deriv_mem g) n
    have second : δ^[p - 1] (δ u * h) ∈ J ^ (n + 1) :=
      stable.iterate _ (Ideal.mul_mem_mul_rev hh (deriv_mem u))
    exact katz ▸ sub_mem first second

/-- **Cartier images of forms with zeros near a node are small there.** Let `Q true` and `Q false`
be places of depth `D` above one node (`IsDeepPair`), like the points `X = Y = ±γ`,
`|γ| = exp (-D)`, above `X Y = γ²`; nothing is asked of them if `D ≤ 0`. Then there is an effective
divisor `Y` of degree at most two with the following property. If a form `φ` of weight `p + 1` and
norm at most one vanishes on `n Y`, then the values `y` of its Cartier image at both places, read
against a generator of `ω` (`valueAt`), have `|y| ^ p ≤ exp (-D) ^ n`. -/
theorem IsNodal.exists_divisor_abs_valueAt_pow_le {D : ℝ} {Q : Bool → Place k F}
    (pair : 0 < D → M.IsDeepPair D Q) :
    ∃ Y : Divisor k F, 0 ≤ Y ∧ Y.deg ≤ 2 ∧ ∀ n : ℕ,
      ∀ φ ∈ vanishingForms (v.valuationSubring hv) x (p + 1) (n • Y), ∀ s,
        v (M.valueAt (Q s) x 2 (C φ)) ^ p ≤ Real.exp (-D) ^ n := by
  obtain shallow | pos := le_or_gt D 0
  · -- Without depth it is enough that the values are integral.
    refine ⟨0, le_rfl, by simp, fun n φ hφ s ↦ ?_⟩
    have image := cartierOperator_mem_canonicalBall hx hφ.1
    grw [hM.abs_valueAt_le_one _ image, ← Real.one_le_exp (neg_nonneg.2 shallow), one_pow,
      one_pow]
  -- Otherwise the point is a node, and the derivative `t` of a uniformiser `u` is a uniformiser.
  -- Let `Y` be its two zeros.
  obtain ⟨deep, same⟩ := pair pos
  let 𝔭 := M.sp (Q true)
  have node : 𝔭 ∈ M.nodes := (deep true).mem_nodes hM pos
  have hQ : ∀ s, M.sp (Q s) = 𝔭 := Bool.forall_bool.2 ⟨same.symm, rfl⟩
  obtain ⟨u, hu⟩ := hM.exists_isBranchUniformizer 𝔭
  let t := hM.localDerivation node.nonempty u
  have ht : M.IsBranchUniformizer 𝔭 t := hu.localDeriv hM node
  refine ⟨M.divAt 𝔭 t, divAt_nonneg t.2, (ht.deg_divAt_eq_two hM node).le,
    fun n φ hφ s ↦ ?_⟩
  -- Then `t ^ n` divides the coefficient of `φ`. So the `p`-th power of the coefficient `y` of its
  -- image lies in the `n`-th power of the Jacobian ideal.
  let y : 𝔭 := ⟨_, hM.localCoeff_mem (cartierOperator_mem_canonicalBall hx hφ.1) node.nonempty⟩
  have mem : y ^ p ∈ M.jacobianIdeal 𝔭 ^ n :=
    hM.cartierOperator_pow_mem_jacobianIdeal_pow hx (ht.ne_zero node.nonempty) rfl rfl
      (hM.pow_dvd_localCoeff hx node ht hφ)
  have value_eq : M.valueAt (Q s) x 2 (C φ) = evalAt (hQ s) y := by
    simp only [valueAt_apply, hQ, coe_evalAt, y]
  simpa [value_eq] using (deep s).abs_le_pow (hQ s) mem

end Curve.Model

/-! ### Bounds for entries

The count for one node of thickness `T`, with the depth `T / 2` and the divisor `Y` of two points.
An entry `⟨u ^ p, ζ η⟩` is at most `exp (p β + p r - (i + j) T / 2)` or `exp (p β)` if `ζ`, `η`
vanish on `i Y`, `j Y`. Give `ζ` the level `l ≤ p` if `i ≥ (p - l) r / T`, and `η` likewise the
level `l'`; then the entry is at most `exp (p β + l r / 2 + l' r / 2)`. The level `l` asks for about
`2 (p - l) r / T` zeros, so all rows but that many can have it, and the levels add up to about
`p² r / T`. Rows and columns each cost `r / 2` times this sum. In `EntriesLE` the letter `C` is the
total cost, a real number. -/

namespace CanonicalClass

open Curve Model Real Finset

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [IsFunctionField k F]
  {p : ℕ} {v : AbsoluteValue k ℝ} {x : F}

variable (x) in
/-- A bound for the entries of matrices `P (ζ i * η j)` of integral forms, where row and column `i`
vanish on a divisor `Z i`. There are effective divisors `Z i` of degree at most `i` and real numbers
`t i`, the *prices*, any first `m` of which add up to at most `C / 2`, such that
`|P φ| ≤ exp (β + t i + t j)` for each integral form `φ ∈ S` of weight `n` that vanishes on
`Z i + Z j`. By the ultrametric form of Hadamard's inequality such a matrix of size `m` has a
determinant at most `exp (m β + C)`. The simplest case is `Z = 0`, `t = 0`, `C = 0`: all values are
at most `exp β`. -/
def EntriesLE (hv : IsNonarchimedean v) (P : Dual k F) (S : Submodule k F) (n : ℕ) (β C : ℝ) :
    Prop :=
  ∃ (Z : ℕ → Divisor k F) (t : ℕ → ℝ), (∀ i, 0 ≤ Z i ∧ (Z i).deg ≤ i) ∧
    (∀ m, ∑ i : Fin m, t i ≤ C / 2) ∧ ∀ i j, ∀ φ ∈ S,
      φ ∈ vanishingForms (v.valuationSubring hv) x n (Z i + Z j) → v (P φ) ≤ rexp (β + t i + t j)

/-- **Counting a staircase by rows and by columns.** If `D L = 0`, then each `i` has a level `d i`
with `D (d i) ≤ i`, such that the levels add up to at most `∑ D l`. -/
theorem exists_level_sum_le {D : ℕ → ℕ} {L : ℕ} (last : D L = 0) :
    ∃ d : ℕ → ℕ, (∀ i, D (d i) ≤ i) ∧ ∀ m, ∑ i : Fin m, d i ≤ ∑ l ∈ range L, D l := by
  -- Let `d i` be the least level with `D l ≤ i`.
  have level (i) : ∃ l, D l ≤ i := ⟨L, by omega⟩
  refine ⟨fun i ↦ Nat.find (level i), fun i ↦ Nat.find_spec (level i), fun m ↦ ?_⟩
  have below (i) : range (Nat.find (level i)) ⊆ {l ∈ range L | i < D l} := by
    have le : Nat.find (level i) ≤ L := Nat.find_le (by omega)
    grind [Nat.find_min]
  calc _ ≤ ∑ i : Fin m, #{l ∈ range L | i < D l} :=
        sum_le_sum fun i _ ↦ by simpa using card_le_card (below i)
    _ = ∑ l ∈ range L, #{i : Fin m | i < D l} := by simpa only [card_filter] using sum_comm
    _ ≤ _ := sum_le_sum fun l _ ↦ by simp [Fin.card_filter_val_lt]

/-- An elementary estimate: for `m ≥ 1` the numbers `(p - l) / m`, `l < p`, rounded up, have a sum
at most `(p² / m + 3 p) / 2`. They will be orders of vanishing at a node. -/
theorem two_mul_sum_ceil_le (p : ℕ) {m : ℝ} (hm : 1 ≤ m) :
    2 * ∑ l ∈ range p, (⌈(p - l) / m⌉₊ : ℝ) ≤ p ^ 2 / m + 3 * p := by
  induction p with
  | zero => simp
  | succ p ih =>
    -- The new term is that of `l = 0`.
    have round_up : ⌈(p + 1) / m⌉₊ < (p + 1) / m + 1 := Nat.ceil_lt_add_one (by positivity)
    have inv_le : 1 / m ≤ 1 := div_le_self zero_le_one hm
    push_cast [sum_range_succ', add_sub_add_right_eq_sub, sub_zero]
    linear_combination ih + 2 * round_up + inv_le

variable [Fact p.Prime] [CharP k p]

/-- **A local bound controls the entries on `(p + 1)`-forms.** Take a local bound
(`LocalKodairaSpencerBound`, as in the head of the file) for log tangent vectors `u i` at the branch
values, with the exponents `β`, `r` and with nodes of the stable model of thicknesses `m j * r`. For
integral `y` the Frobenius pull-back of the class of `∑ y i • u i`, a linear form on the forms of
weight `p + 1`, satisfies `EntriesLE` with `p β` for `β` and `C = p² r ∑ 1 / m j + 18 p g r`. The
last term pays for rounding the orders of vanishing at the nodes, of which there are at most
`6 g`. -/
theorem BranchedCover.LocalKodairaSpencerBound.entriesLE {κ : Type*} [Fintype κ] {N g : ℕ}
    {X : BranchedCover k F N g} {u : κ → Fin (N + 2) → k} (B : X.LocalKodairaSpencerBound u v)
    {y : κ → k} (hy : ∀ i, v (y i) ≤ 1) :
    EntriesLE X.x B.nonarch (branchPairing X.x X.b ((∑ i, y i • u i) ^ p)) ⊤ (p + 1) (p * B.β)
      (p ^ 2 * B.r * ∑ j, 1 / B.m j + 18 * p * g * B.r) := by
  -- At the `j`-th node let `Z l` be `n j l` times the divisor `Y j` of the pair, where `n j l` is
  -- `(p - l) / m j` rounded up.
  have hx := X.isBranchSet.diff_ne_zero
  have hr := B.r_nonneg
  have : CharP F p := charP_of_injective_algebraMap' k p
  obtain ⟨Q, pairs, bounded⟩ := B.bounded
  choose Y effective deg_le value_le using fun j ↦
    B.stable.isNodal.exists_divisor_abs_valueAt_pow_le hx (p := p) (pairs j)
  let n (j) (l : ℕ) := ⌈(p - l) / B.m j⌉₊
  let Z (l) := ∑ j, n j l • Y j
  have term_nonneg (l j) : 0 ≤ n j l • Y j := nsmul_nonneg (effective j) _
  have deg_Z (l) : (Z l).deg ≤ (2 * ∑ j, n j l : ℕ) := by
    simpa [Z, mul_sum, mul_comm] using
      sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (deg_le j) (n j l).cast_nonneg
  -- Give row `i` a level whose divisor has degree at most `i`, and the price `r / 2` per level.
  obtain ⟨level, fits, levels⟩ :=
    exists_level_sum_le (D := fun l ↦ 2 * ∑ j, n j l) (L := p) (by simp [n])
  refine ⟨fun i ↦ Z (level i), fun i ↦ level i * (B.r / 2),
    fun i ↦ ⟨sum_nonneg fun j _ ↦ term_nonneg _ j, by grw [deg_Z, fits]⟩,
    fun s ↦ ?cost, fun i j φ _ ↦ ?gain⟩
  case cost =>
    -- The first `s` prices add up to at most half of `p² r ∑ 1 / m j + 18 p g r`.
    calc _ = B.r / 2 * (∑ i : Fin s, level i : ℕ) := by simp [← sum_mul, mul_comm]
      _ ≤ B.r / 2 * (∑ l ∈ range p, 2 * ∑ j, n j l : ℕ) := by grw [levels]
      _ = B.r / 2 * ∑ j, 2 * ∑ l ∈ range p, (n j l : ℝ) := by
          simp [mul_sum, sum_comm (s := range p)]
      _ ≤ B.r / 2 * ∑ j, (p ^ 2 / B.m j + 3 * p) := by
          grw [sum_le_sum fun j _ ↦ two_mul_sum_ceil_le p (B.one_le j)]
      _ = (p ^ 2 * B.r * ∑ j, 1 / B.m j + 3 * p * Fintype.card B.J * B.r) / 2 := by
          simp [sum_add_distrib, div_eq_mul_inv, ← mul_sum]
          ring
      _ ≤ _ := by
          grw [B.few]
          push_cast
          linarith
  case gain =>
    -- Let `φ` vanish on `Z d + Z e`. The bound is `exp (p β + d r / 2 + e r / 2)`.
    beta_reduce
    generalize level i = d, level j = e
    intro hφ
    have restrict (j) :
        φ ∈ vanishingForms (v.valuationSubring B.nonarch) X.x (p + 1) ((n j d + n j e) • Y j) := by
      have le (l) : n j l • Y j ≤ Z l := single_le_sum (fun j _ ↦ term_nonneg l j) (mem_univ j)
      exact ⟨hφ.1, Divisor.sections_mono (by grw [add_nsmul _ (n j d), le, le]) hφ.2⟩
    -- The pairing is a sum of `p`-th powers of pairings with the Cartier image `ψ`. Bound each.
    let ψ := Cartier.cartierOperator p (fun _ : Unit ↦ X.x) φ
    let ξ (i) := branchPairing X.x X.b (u i) ψ
    have pullback : branchPairing X.x X.b ((∑ i, y i • u i) ^ p) φ = ∑ i, (y i * ξ i) ^ p := by
      simp [ξ, ψ, branchPairing_pow hx, sum_pow_char]
    suffices bound : ∀ i, v (ξ i) ^ p ≤ rexp (p * B.β + d * (B.r / 2) + e * (B.r / 2)) from
      pullback ▸ B.nonarch.abs_sum_le_of_forall_le (exp_nonneg _) fun i _ ↦ by
        grw [map_pow, map_mul, hy, one_mul, bound]
    intro i
    obtain small | ⟨j, s, le⟩ : v (ξ i) ≤ rexp B.β ∨
        ∃ j s, v (ξ i) ≤ rexp (B.β + B.r) * v (B.M.valueAt (Q j s) X.x 2 ψ) :=
      bounded i ψ (cartierOperator_mem_canonicalBall hx hφ.1)
    · have slack : 0 ≤ d * (B.r / 2) + e * (B.r / 2) := by positivity
      grw [small, ← exp_nat_mul, Real.exp_le_exp]
      linarith
    · -- The vanishing at the `j`-th node gains `(p - d) r / 2 + (p - e) r / 2`.
      have gain (l : ℕ) : p - l ≤ n j l * B.m j :=
        (div_le_iff₀ (one_pos.trans_le (B.one_le j))).1 (Nat.le_ceil _)
      calc v (ξ i) ^ p
        _ ≤ rexp (B.β + B.r) ^ p * rexp (-(B.m j * B.r / 2)) ^ (n j d + n j e) := by
          grw [le, mul_pow, value_le j _ φ (restrict j)]
        _ ≤ rexp (p * B.β + d * (B.r / 2) + e * (B.r / 2)) := by
          simp only [← exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, Nat.cast_add]
          linear_combination B.r / 2 * gain d + B.r / 2 * gain e

end CanonicalClass

