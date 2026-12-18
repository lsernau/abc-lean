import Lib.Cartier.Curve
import Lib.Curve.Extension.Integral
import Lib.Curve.Residue.Coefficient
import Lib.Curve.Residue.Repartition
import Lib.LinearAlgebra.Rank.Pairing
import Lib.Polynomial.Derivative.Bivariate
import Lib.WittVector.SecondCoeff

/-!
# Two classes in `H¹(ω^(-p))`: the obstruction to lifting Frobenius is nearly nondegenerate

The folder `FunctionField` bounds `ω²` of a curve over `ℂ(t)^alg` by the norms of Kodaira–Spencer
classes; its main file is `KappaBound`. Modulo a large prime `p` two classes in `H¹(ω^(-p))` pair
the spaces of pluricanonical forms: the obstruction `H` to lifting Frobenius, and the `p`-th power
`W` of a Kodaira–Spencer class. Determinants of these pairings bound the degrees of the spaces. Read
this file, `VanishingForms`, `PairingDegrees`, `FrobeniusLift`, `ReductionModP` and `KappaBound`, in
this order.

This file shows that in suitable weights the two pairings together have nearly the largest rank, so
that the determinants reach almost all forms. Let `F / k` be a function field of genus at least two,
`k = k̄` of characteristic `p`, with a separating element `x`, and let `E n = H⁰(ωⁿ)` be the forms
of *weight* `n`. The classes are given by repartitions (adeles with entries in `F`) times
`(d/dx)^p`, and each pairs `E a` with `E c` for `a + c = p + 1` (Serre). Main result, the *fibre
lemma* (`exists_pairingKer_eq_bot`), so called as it concerns one fibre of a family: for some `a`
between about `p / 3` and `p / 2`, the pairing by `H` of `E a` with the kernel of `W` in `E c` has
no left kernel, and a right kernel of dimension bounded in terms of the genus.
-/

open Module Module.Dual WithZero

namespace Curve

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- **A section and a linear form that kills it.** Let the derivation `δ` keep the ring `O`, and let
`e ∈ O`. On triples put `∇ (s, s₀, s₁) = (δ s, δ s₀ + e s, δ s₁)`. Let the triple `σ = s (1, A, B)`
and the linear form `ℓ = z (-(A + y B), 1, y)`, which kills it, have entries in `O`. Then `O`
contains `ℓ (∇ σ) = s z (δ A + e + y δ B)` and, if this is zero, `(∇ ℓ) (∇ σ) = s z δ y δ B`. -/
theorem linearForm_connection_mem {δ : Derivation k F F} {O : ValuationSubring F}
    (keeps : ∀ {u}, u ∈ O → δ u ∈ O) {s z y A B e : F} (he : e ∈ O)
    (hs : s ∈ O) (hs₀ : s * A ∈ O) (hs₁ : s * B ∈ O)
    (ht : z * (A + y * B) ∈ O) (hz₀ : z ∈ O) (hz₁ : z * y ∈ O) :
    s * z * (δ A + e + y * δ B) ∈ O ∧ (δ A + e + y * δ B = 0 → s * z * (δ y * δ B) ∈ O) := by
  have first : s * z * (δ A + e + y * δ B) =
      z * (δ (s * A) + e * s) + z * y * δ (s * B) - z * (A + y * B) * δ s := by
    simp
    ring
  have second : s * z * (δ y * δ B) = δ z * (δ (s * A) + e * s) + δ (z * y) * δ (s * B) -
      (δ (z * (A + y * B)) + e * z) * δ s + (z * δ s - s * δ z) * (δ A + e + y * δ B) := by
    simp
    ring
  rw [first, second]
  refine ⟨?_, fun zero ↦ ?_⟩
  · apply_rules [sub_mem, add_mem, mul_mem]
  · rw [zero, mul_zero, add_zero]
    apply_rules [sub_mem, add_mem, mul_mem]

variable [IsAlgClosed k] [IsFunctionField k F] {x : F} (hx : diff k x ≠ 0)
include hx

/-- In genus at least two, a form `f dxⁿ` of negative weight `n` that is regular at all places is
zero. -/
theorem eq_zero_of_forall_mul_zpow_mem (hg : 2 ≤ genus k F) {n : ℤ} (neg : n < 0) {f : F}
    (mem : ∀ P : Place k F, f * derivation k P.uniformizer x ^ n ∈ P.ring) : f = 0 := by
  have deg_neg : (n • divForm (diff k x)).deg < 0 := by
    rw [map_zsmul, deg_divForm hx]
    exact mul_neg_of_neg_of_pos neg (by omega)
  exact (Divisor.sections_eq_bot_of_deg_neg deg_neg).le fun P ↦ by
    simpa using (P.valuation_le_iff_mul_zpow_mem hx).2 (mem P)

/-- **Serre duality for a class in `H¹(ω^(-p))`.** Let `m + n = p + 1`, and let the repartition `α`
pair `u dxᵐ ≠ 0` to zero with all forms of weight `n`. Then one function `g` is close to `α` at all
places: `u dxᵐ (g - α) dx^(-p)` is regular. -/
theorem exists_forall_mul_sub_mem {p m n : ℕ} {α : repartitions k F} {u : F} (ne : u ≠ 0)
    (weights : m + n = p + 1)
    (kills : ∀ η ∈ pluricanonical k x n, residuePairing x α (u * η) = 0) :
    ∃ g, ∀ P : Place k F, u * derivation k P.uniformizer x ^ (m : ℤ) *
      ((g - α.1 P) * derivation k P.uniformizer x ^ (-p : ℤ)) ∈ P.ring := by
  -- The repartition `u α` kills the forms of weight `n`, so it is close to a function `u g`.
  obtain ⟨g, close⟩ : ∃ g, ∀ P : Place k F,
      P.1 (u * (g - α.1 P)) ≤ exp ((1 - n) * P.ordForm (diff k x)) := by
    obtain ⟨h, close⟩ := Divisor.mem_approximable.1 <|
      (forall_residuePairing_eq_zero_iff hx (α := u • α)).1
        (by simpa only [residuePairing_smul] using kills)
    exact ⟨h / u, fun P ↦ by simpa [mul_sub, mul_div_cancel₀ _ ne] using close P⟩
  -- The weights `m` and `-p` add up to `1 - n`.
  refine ⟨g, fun P ↦ ?_⟩
  rw [mul_mul_mul_comm, ← zpow_add₀ (derivation_ne_zero P.diff_uniformizer_ne_zero hx),
    show (m + -p : ℤ) = 1 - n by omega]
  exact (P.valuation_le_iff_mul_zpow_mem hx).1 (close P)

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-! ### The two kernels

The space `P.pairingKer A B` is the kernel in `A`, the first argument, of the pairing `P (ζ η)` of
`A` with `B`. So `S c a` consists of the `η ∈ E c` with `⟨W, ζ η⟩ = 0` for all `ζ ∈ E a`. The
hypothesis `constant` says that `dW/dx = 0`, as for a `p`-th power. The hypothesis `lift` says that
`(dH + x ^ (p - 1) dx) (d/dx)^p` is regular at each place, as for a local lift `x ↦ x ^ p + p H` of
Frobenius. We write `K` for the canonical class.
-/

variable {H W : repartitions k F}

local notation "E" => pluricanonical k x
local notation "S" c:arg a:arg => pairingKer (residuePairing x W) (E c) (E a)

variable (constant : ∀ P, derivation k x (W.1 P) = 0) (lift : ∀ P : Place k F,
    P.1 (derivation k x (H.1 P) + x ^ (p - 1)) ≤ exp ((1 - p) * P.ordForm (diff k x)))
include constant lift

/-- **A right kernel excludes a left kernel four weights away.** Let the genus be at least two, and
let `H`, `W` be the two classes in `H¹(ω^(-p))` of this section. Pair the forms of weight `n`, by
`H`, with the kernel of `W` in the weight `p + 1 - n`. If this pairing has a nonzero right kernel
for `n = a + 4`, then its left kernel for `n = a` is zero. -/
theorem pairingKer_eq_bot_of_ne_bot (hg : 2 ≤ genus k F) {a c : ℕ} (sum_eq : a + (c + 4) = p + 1)
    (right : (residuePairing x H).pairingKer (S c (a + 4)) (E (a + 4)) ≠ ⊥) :
    (residuePairing x H).pairingKer (E a) (S (c + 4) a) = ⊥ := by
  -- Let `f ≠ 0` be in the right kernel and `ζ ≠ 0` in the left kernel. The classes glue an
  -- extension of `𝒪(p K)` by `𝒪²`: its local sections are the `(f, g₀, g₁)` with `f H - g₀` and
  -- `f W - g₁` regular, with the connection `∇ (f, g₀, g₁) = (f', g₀' + x ^ (p - 1) f, g₁')`. The
  -- pairing with `-ζ H` is that with some `ζ₁ W`, `ζ₁ = ζ y`. By duality `ζ H + ζ₁ W` is then a
  -- function `ζ j` up to regular terms, which gives a linear form `ℓ = ζ (-j, 1, y)` on the
  -- extension. Likewise `f` lifts to a section `s = f (1, y₀, y₁)`. The forms `ℓ s`, `ℓ (∇ s)`,
  -- `(∇ ℓ) (∇ s)` are regular of weight `-3`, `-2`, `-1`, so zero; then `x ^ (p - 1) dx` would be
  -- exact, which it is not.
  obtain ⟨f, right, f_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot right
  refine (Submodule.eq_bot_iff _).2 fun ζ left ↦ by_contra fun ne ↦ ?_
  have ⟨hζ, hf⟩ : ζ ∈ E a ∧ f ∈ E c := ⟨left.1, right.1.1⟩
  obtain ⟨ζ₁, hζ₁, related⟩ : ∃ ζ₁ ∈ E a, ∀ η ∈ E (c + 4),
      residuePairing x H (-ζ * η) = residuePairing x W (ζ₁ * η) :=
    exists_forall_eq_apply_mul (φ := residuePairing x H ∘ₗ .mul k F (-ζ)) (neg_mem left).2
  obtain ⟨y, rfl⟩ := (Ne.isUnit ne).dvd (a := ζ₁)
  -- Near `P` take the frame of a uniformiser `u`, with `δ = d/du` and `τ n = (dx / du) ^ n`.
  have : CharP F p := charP_of_injective_algebraMap' k p
  let δ (P : Place k F) := derivation k P.uniformizer
  let τ (P) (n : ℤ) := δ P x ^ n
  have keeps {P u} : u ∈ P.ring → δ P u ∈ P.ring := P.valuation_derivation_le_one P.ord_uniformizer
  have shift (P m n) : τ P (m + n) = τ P m * τ P n :=
    zpow_add₀ (derivation_ne_zero P.diff_uniformizer_ne_zero hx) ..
  set D := derivation k x
  have chain (P u) : δ P u = D u * τ P 1 :=
    (apply_eq_derivation_mul_apply hx ..).trans (by simp [τ, D])
  have flat (P) : D (τ P (-p)) = 0 := by simp [τ, Derivation.leibniz_inv]
  -- By duality, functions `ζ j`, `f y₀`, `f y₁` are close to `ζ (H + y W)`, `f H`, `f W` at all
  -- places.
  let s (P) := f * τ P c
  let z (P) := ζ * τ P a
  obtain ⟨j, t_mem : ∀ P, z P * ((j - (H.1 P + y * W.1 P)) * τ P (-p)) ∈ P.ring⟩ :=
    exists_forall_mul_sub_mem hx (α := H + y • W) ne sum_eq fun η hη ↦ by
      simpa [residuePairing_smul, mul_left_comm y, mul_assoc, neg_eq_iff_add_eq_zero]
        using related η hη
  obtain ⟨y₀, sA_mem : ∀ P, s P * ((y₀ - H.1 P) * τ P (-p)) ∈ P.ring⟩ :=
    exists_forall_mul_sub_mem hx f_ne (p := p) (m := c) (by omega) right.2
  obtain ⟨y₁, sB_mem : ∀ P, s P * ((y₁ - W.1 P) * τ P (-p)) ∈ P.ring⟩ :=
    exists_forall_mul_sub_mem hx f_ne (p := p) (m := c) (by omega) right.1.2
  -- In this frame the section is `s (1, A, B)`, and the connection has the one coefficient `e`. All
  -- entries of the section and of the form are regular.
  let A (P) := (y₀ - H.1 P) * τ P (-p)
  let B (P) := (y₁ - W.1 P) * τ P (-p)
  let e (P) := (D (H.1 P) + x ^ (p - 1)) * τ P (1 + -p)
  have regular {u : F} {n : ℕ} (hu : u ∈ E n) (P) : u * τ P n ∈ P.ring :=
    (P.valuation_le_iff_mul_zpow_mem hx).1 (mem_pluricanonical_iff.1 hu P)
  have zy_mem (P) : z P * y ∈ P.ring := mul_right_comm ζ y _ ▸ regular hζ₁ P
  have e_mem (P) : e P ∈ P.ring := (P.valuation_le_iff_mul_zpow_mem hx).1 (lift P)
  -- The pairings `ℓ s`, `ℓ (∇ s)`, `(∇ ℓ) (∇ s)` are forms `f ζ u` of weight `c + a + n`, where
  -- `c + a = p - 3` and `n = -p, 1 - p, 2 - p`. If such a form is regular, then `u = 0`.
  have vanish {u : F} {n} (mem : ∀ P, s P * z P * (u * τ P n) ∈ P.ring)
      (neg : c + a + n < 0 := by omega) : u = 0 := by
    have eq (P) : s P * z P * (u * τ P n) = f * ζ * u * τ P (c + a + n) := by
      simp only [shift]
      ring
    simp only [eq] at mem
    simpa [f_ne, ne] using eq_zero_of_forall_mul_zpow_mem hx hg neg mem
  -- First `ℓ s`, where `-t` is the first entry of the form.
  let t (P) := z P * ((j - (H.1 P + y * W.1 P)) * τ P (-p))
  have zeroth_eq (P) : s P * z P * ((y₀ + y * y₁ - j) * τ P (-p)) =
      z P * (s P * A P) + z P * y * (s P * B P) - t P * s P := by ring
  obtain rfl : y₀ + y * y₁ = j := sub_eq_zero.1 <| vanish fun P ↦ zeroth_eq P ▸
    sub_mem (add_mem (mul_mem (regular hζ P) (sA_mem P)) (mul_mem (zy_mem P) (sB_mem P)))
      (mul_mem (t_mem P) (regular hf P))
  -- So the form is `z (-(A + y B), 1, y)`.
  have t_eq (P) : t P = z P * (A P + y * B P) := by ring
  have pairings (P) : s P * z P * (δ P (A P) + e P + y * δ P (B P)) ∈ P.ring ∧
      (δ P (A P) + e P + y * δ P (B P) = 0 → s P * z P * (δ P y * δ P (B P)) ∈ P.ring) :=
    linearForm_connection_mem keeps (e_mem P) (regular hf P) (sA_mem P) (sB_mem P)
      (t_eq P ▸ t_mem P) (regular hζ P) (zy_mem P)
  -- The factors in the other two pairings are global forms, written in the frame. Here
  -- `δ = τ 1 * D` (`chain`), and `D` kills `τ (-p)` (`flat`) and `W` (`constant`).
  have first_eq (P) : δ P (A P) + e P + y * δ P (B P) =
      (x ^ (p - 1) + (D y₀ + y * D y₁)) * τ P (1 + -p) := by
    simp [A, B, e, shift, chain, flat, constant]
    ring
  have second_eq (P) : δ P y * δ P (B P) = D y * D y₁ * τ P (1 + (1 + -p)) := by
    simp [B, shift, chain, flat, constant]
    ring
  have first : x ^ (p - 1) = -(D y₀ + y * D y₁) := eq_neg_of_add_eq_zero_left <|
    vanish (n := 1 + -p) fun P ↦ by simpa only [first_eq] using (pairings P).1
  have second : D y * D y₁ = 0 := vanish (n := 1 + (1 + -p)) fun P ↦ by
    simpa only [second_eq] using (pairings P).2 (by simp [first_eq, first])
  -- Either way `x ^ (p - 1) dx` is exact.
  obtain (zero : D y = 0) | (zero : D y₁ = 0) := mul_eq_zero.1 second
  · exact derivation_ne_pow_char_sub_one hx (-(y₀ + y * y₁)) (by simp [first, D, zero])
  · exact derivation_ne_pow_char_sub_one hx (-y₀) (by simp [first, D, zero])

/-! ### Counting dimensions -/

omit constant lift [Fact p.Prime] [CharP k p] in
/-- In genus at least two the kernel of `W` in weight `a` is no larger than that in weight `a + 5`:
multiply by a nonzero form of weight five. -/
theorem finrank_pairingKer_le_add_five (hg : 2 ≤ genus k F) (a c : ℕ) :
    finrank k (S a (c + 5)) ≤ finrank k (S (a + 5) c) := by
  obtain ⟨s, hs, s_ne⟩ : ∃ s ∈ E 5, s ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot <|
    Submodule.one_le_finrank_iff.1 (by grind [finrank_pluricanonical hx hg (n := 5) (by omega)])
  rw [← Submodule.finrank_span_singleton_mul s_ne]
  refine Submodule.finrank_mono fun _ product ↦ ?_
  obtain ⟨ζ, ⟨hζ, kills⟩, rfl⟩ := Submodule.mem_span_singleton_mul.1 product
  exact ⟨mul_comm s ζ ▸ mul_mem_pluricanonical hζ hs, fun η hη ↦ by
    simpa only [mul_assoc, mul_comm s] using! kills _ (mul_mem_pluricanonical hη hs)⟩

/-- **The pairing by the obstruction is nearly perfect** (the fibre lemma of the file head). Let
the genus be `g ≥ 2`, so that `E n = H⁰(ωⁿ)` has the dimension `(2 n - 1) (g - 1)` for `n ≥ 2`.
Let `p ≥ 20`, and let `H`, `W` be repartitions with `dH/dx ≡ -x ^ (p - 1)` (`lift`) and `dW/dx = 0`
(`constant`). Let `S c a` consist of the `η ∈ E c` with `⟨W, ζ η⟩ = 0` for all `ζ ∈ E a`. For
some `a ≤ c` with `a + c = p + 1` and `p ≤ 3 a + 14` the pairing of `E a` with `S c a` by `H` is
nearly perfect: its kernels have the dimensions zero and at most `30 g`. The numerals come from a
comparison with the weights `a + 5` and `c - 5`, where the right kernel is no larger than the left
one; five weights change a dimension by less than `10 g`. -/
theorem exists_pairingKer_eq_bot (hg : 2 ≤ genus k F) (hp : 20 ≤ p) :
    ∃ a c, a + c = p + 1 ∧ a ≤ c ∧ p ≤ 3 * a + 14 ∧
      (residuePairing x H).pairingKer (E a) (S c a) = ⊥ ∧
      finrank k ((residuePairing x H).pairingKer (S c a) (E a)) ≤ 30 * genus k F := by
  -- Let `left` and `right` be the dimensions of the two kernels.
  let left (a c) := finrank k ((residuePairing x H).pairingKer (E a) (S c a))
  let right (a c) := finrank k ((residuePairing x H).pairingKer (S c a) (E a))
  have rank {n} (hn : 2 ≤ n := by omega) :
      (finrank k (E n) : ℤ) = (2 * n - 1) * (genus k F - 1) := finrank_pluricanonical hx hg hn
  -- The kernels of each pairing have equal codimensions. This gives the difference of the two.
  have index (a c) :
      right a c + 2 * finrank k (E a) = left a c + finrank k (S a c) + finrank k (E c) := by
    have by_H : left a c + finrank k (S c a) = right a c + finrank k (E a) :=
      finrank_pairingKer_add ..
    have by_W : finrank k (S c a) + finrank k (E a) = finrank k (S a c) + finrank k (E c) :=
      finrank_pairingKer_add ..
    omega
  -- In equal weights `S n n` lies in `E n`, so the right kernel is not the larger one. As `p` is
  -- odd, this applies to the weight `(p + 1) / 2`. Let `n` be the least weight with this property.
  have equal (n) : right n n ≤ left n n := by
    have S_le : finrank k (S n n) ≤ finrank k (E n) := Submodule.finrank_mono (pairingKer_le ..)
    linarith [index n n]
  have odd : p = 2 ∨ p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd
  obtain ⟨n, le_half, ⟨hn, c, sum_eq, le⟩, least⟩ := exists_minimal_le_of_wellFoundedLT
    (fun n ↦ 2 ≤ n ∧ ∃ c, n + c = p + 1 ∧ right n c ≤ left n c) (p / 2 + 1)
    ⟨by omega, p / 2 + 1, by omega, equal _⟩
  -- This bounds the kernel of `W` in weight `n`. So `n` is at least about `p / 3`; write
  -- `n = a + 5`.
  have bound : finrank k (S n c) + finrank k (E c) ≤ 2 * finrank k (E n) := by linarith [index n c]
  zify [rank hn, rank (n := c)] at bound
  have large : c < 2 * n := by
    zify at hg ⊢
    nlinarith [(finrank k (S n c)).cast_nonneg (α := ℤ)]
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 5 := ⟨n - 5, by omega⟩
  -- In weight `a + 4` the right kernel is the larger one, so it is not zero. Hence in weight `a`
  -- the left kernel is zero.
  have kernel : right (a + 4) (c + 1) ≠ 0 := fun zero ↦ by
    simpa using least (y := a + 4) ⟨by omega, c + 1, by omega, by omega⟩
  have perfect : (residuePairing x H).pairingKer (E a) (S (c + 5) a) = ⊥ :=
    pairingKer_eq_bot_of_ne_bot hx constant lift hg (by omega)
      (Submodule.finrank_eq_zero.not.1 kernel)
  refine ⟨a, c + 5, by omega, by omega, by omega, perfect, ?_⟩
  -- Count in the weights `a`, `c + 5`, where the left kernel is zero and the kernel of `W` is no
  -- larger than in the weights `a + 5`, `c`.
  have grows : finrank k (S a (c + 5)) ≤ finrank k (S (a + 5) c) :=
    finrank_pairingKer_le_add_five hx hg a c
  have count : right a (c + 5) + 2 * finrank k (E a) =
      finrank k (S a (c + 5)) + finrank k (E (c + 5)) := by
    simp [index, left, perfect]
  zify [rank (n := a), rank (n := c + 5)] at count bound grows ⊢
  linarith

end Curve
