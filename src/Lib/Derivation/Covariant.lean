import Lib.Derivation.Determinant
import Lib.Derivation.DifferentialPower

/-!
# Covariant derivatives along homogeneous coordinates

This file builds derivatives that take automorphic forms to automorphic forms, in a purely algebraic
setting. Let `R` be a `ℂ`-algebra with `N` derivations `δ q`, and let `a 0, …, a N` be elements of
`R`, thought of as forms of weight `k > 0`; an element of *degree* `d` stands for a form of weight
`d k`. Their Wronskian is `W = det (a j, δ₁ (a j), …, δ_N (a j))`. The *covariant derivative*
`W ^ k ∂ / ∂ (a j)` of `r` is `W ^ (k - 1)` times the Wronskian in which `r`, of degree `d`, takes
the place of `a j`. It raises the degree by `(N + 1) k`.

Covariant derivatives detect orders of vanishing, by Cramer's rule: if `W` is not a zero divisor
modulo an ideal `I`, `d ≠ 0`, and all `j`-fold covariant derivatives of `r` lie in `I`, then so do
all derivatives of `r` of order at most `j`
(`mem_iterate_differentialSquare_of_covariantDerivWord`). Being products of Wronskians, they take
forms to forms (`Lib.Automorphic.Wronskian.CovariantWord`).
-/

open Function Matrix

noncomputable section

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] {N : ℕ}

namespace Derivation

/-! ### One derivative -/

section One

variable (k : ℕ) (δ : Fin N → Derivation ℂ R R) (a : Fin (N + 1) → R) (d : ℕ) (j : Fin (N + 1))

/-- The covariant derivative `W ^ k ∂ / ∂ (a j)` of an element `r` of degree `d`, where `W` is the
Wronskian of the `a j`: it is `W ^ (k - 1)` times the Wronskian in which `r` takes the place of
`a j`, for `k > 0`. The power of `W` makes the weight of the result a multiple of `k`, so that the
result has a degree. -/
def covariantDeriv : R →ₗ[ℂ] R where
  toFun r := wronskian δ a ^ (k - 1) * wronskian δ (update a j r) (update 1 j d)
  map_add' _ _ := by simp [wronskian_update, mul_add]
  map_smul' _ _ := by simp [wronskian_update]

theorem covariantDeriv_apply (r : R) : covariantDeriv k δ a d j r =
    wronskian δ a ^ (k - 1) * wronskian δ (update a j r) (update 1 j d) := rfl

variable {k δ a d j} {r : R}

/-- A covariant derivative preserves a subalgebra that contains the coordinates and is stable under
the derivations. -/
theorem covariantDeriv_mem {U : Subalgebra ℂ R} (ha : ∀ p, a p ∈ U) (hδ : ∀ q, ∀ r ∈ U, δ q r ∈ U)
    (hr : r ∈ U) : covariantDeriv k δ a d j r ∈ U := by
  have mem {f e} (hf : ∀ p, f p ∈ U) : wronskian δ f e ∈ U :=
    wronskian_mem hf fun q p ↦ hδ q _ (hf p)
  exact mul_mem (pow_mem (mem ha) _) (mem (by grind))

/-- A homomorphism that intertwines the derivations on the coordinates and on `r` intertwines the
covariant derivatives of `r`. -/
theorem map_covariantDeriv {ψ : R →ₐ[ℂ] S} {δ' : Fin N → Derivation ℂ S S}
    (ha : ∀ q p, δ' q (ψ (a p)) = ψ (δ q (a p))) (hr : ∀ q, δ' q (ψ r) = ψ (δ q r)) :
    ψ (covariantDeriv k δ a d j r) = covariantDeriv k δ' (ψ ∘ a) d j (ψ r) := by
  have updated (q p) : δ' q (ψ (update a j r p)) = ψ (δ q (update a j r p)) := by grind
  simp [covariantDeriv_apply, map_wronskian ha, map_wronskian updated, comp_update]

/-- **Cramer's rule.** For `k > 0`, `W ^ k` times the first jet of `r` is the combination of the
first jets of the coordinates whose coefficients are the covariant derivatives of `r`. -/
theorem pow_mul_firstJet (pos : 0 < k) (q : Fin (N + 1)) :
    wronskian δ a ^ k * firstJet δ d r q =
      ∑ j, covariantDeriv k δ a d j r * firstJet δ 1 (a j) q := by
  -- The Wronskians in the covariant derivatives are the numerators in Cramer's rule for `M`.
  let M := of fun i ↦ firstJet δ 1 (a i)
  have cramer : Mᵀ.cramer (firstJet δ d r) ᵥ* M = M.det • firstJet δ d r := by
    rw [← mulVec_transpose, mulVec_cramer, det_transpose]
  simp only [← pow_sub_one_mul pos.ne' (wronskian ..), covariantDeriv_apply, wronskian_update,
    mul_assoc, ← Finset.mul_sum]
  exact congrArg _ (congrFun cramer q).symm

/-- **Covariant derivatives in affine coordinates.** Let `k > 0` and `a = (1, t)`, and let the `c q`
be the partial derivatives of `r` in the `t_q`, in the sense of the chain rule. Then the covariant
derivatives of `r` are `d r - ∑ t_q c q` (Euler's formula) and the `c q`, times the `k`-th power of
the Jacobian determinant of `t`. -/
theorem covariantDeriv_of_apply_eq_sum (pos : 0 < k) (one : a 0 = 1) {c : Fin N → R}
    (chain : ∀ p, δ p r = ∑ q, c q * δ p (a q.succ)) : covariantDeriv k δ a d j r =
      (jacobian δ (a ·.succ)).det ^ k * (Fin.cons (d * r - ∑ q, c q * a q.succ) c : _ → R) j := by
  -- These are the coefficients of the first jet of `r` in those of the `a i`. Apply Cramer's rule.
  set C : _ → R := Fin.cons (d * r - ∑ q, c q * a q.succ) c
  have jet : firstJet δ d r = ∑ i, C i • firstJet δ 1 (a i) := by
    ext q
    cases q using Fin.cases <;> simp [C, Fin.sum_univ_succ, one, chain]
  rw [covariantDeriv_apply, wronskian_update_of_firstJet_eq_sum (d := 1) jet, ← mul_assoc,
    pow_sub_one_mul pos.ne', wronskian_eq_det _ one]

/-- For `k > 0`, the covariant derivative of `a j` along `a j` is `W ^ k`. -/
theorem covariantDeriv_self (pos : 0 < k) (j) :
    covariantDeriv k δ a 1 j (a j) = wronskian δ a ^ k := by
  simp [covariantDeriv_apply, pow_sub_one_mul pos.ne']

/-- **Homogeneity.** For `k > 0`, multiply the coordinates by `u` and the element of degree `d` by
`u ^ d`. Then a covariant derivative gains `u` to the sum of the degrees in its `k` Wronskians. -/
theorem covariantDeriv_mul (pos : 0 < k) (u : R) : covariantDeriv k δ (u * a ·) d j (u ^ d * r) =
    u ^ (d + ((N + 1) * k - 1)) * covariantDeriv k δ a d j r := by
  let e := update (1 : Fin (N + 1) → ℕ) j d
  have degree : ∑ i, e i = d + N := by simp [e, j.sum_univ_succAbove]
  have rows : update (u * a ·) j (u ^ d * r) = fun i ↦ u ^ e i * update a j r i := by
    ext1 i
    by_cases h : i = j <;> simp [e, h]
  rw [covariantDeriv_apply, covariantDeriv_apply, rows, wronskian_pow_mul, degree, wronskian_mul,
    show (N + 1) * k - 1 = (N + 1) * (k - 1) + N by grind [Nat.mul_sub_one]]
  ring

end One

/-! ### Iterated covariant derivatives -/

/-- The iterated covariant derivative of an element of degree `d` along a list (a *word*) of indices
of coordinates (its *letters*). The letters are applied from left to right, and each derivative
raises the degree used for the next by `(N + 1) k`. -/
def covariantDerivWord (k : ℕ) (δ : Fin N → Derivation ℂ R R) (a : Fin (N + 1) → R) (d : ℕ) :
    List (Fin (N + 1)) → R →ₗ[ℂ] R
  | [] => .id
  | x :: l => covariantDerivWord k δ a (d + (N + 1) * k) l ∘ₗ covariantDeriv k δ a d x

variable {k j d : ℕ} {a : Fin (N + 1) → R} {r : R} {ψ : R →ₐ[ℂ] S} {U : Subalgebra ℂ R}
  {I : Ideal R} {δ : Fin N → Derivation ℂ R R} {δ' : Fin N → Derivation ℂ S S}
  {l : List (Fin (N + 1))}

/-- Iterated covariant derivatives preserve a subalgebra that contains the coordinates and is stable
under the derivations. -/
theorem covariantDerivWord_mem (ha : ∀ p, a p ∈ U) (hδ : ∀ q, ∀ r ∈ U, δ q r ∈ U) (hr : r ∈ U) :
    covariantDerivWord k δ a d l r ∈ U := by
  induction l generalizing d r with
  | nil => exact hr
  | cons x l ih => exact ih (covariantDeriv_mem ha hδ hr)

/-- Iterated covariant derivatives commute with multiplication by a constant for the derivations. -/
theorem covariantDerivWord_mul {w : R} (constant : ∀ q, δ q w = 0) :
    covariantDerivWord k δ a d l (w * r) = w * covariantDerivWord k δ a d l r := by
  have jet (d r) : firstJet δ d (w * r) = w • firstJet δ d r :=
    funext <| Fin.cases (by simp [mul_left_comm]) fun q => by simp [constant]
  have letter (d x r) : covariantDeriv k δ a d x (w * r) = w * covariantDeriv k δ a d x r := by
    simp [covariantDeriv_apply, wronskian_update, jet, mul_left_comm _ w]
  induction l generalizing d r with
  | nil => rfl
  | cons x l ih => simp [covariantDerivWord, letter, ih]

/-- Let the subalgebra `U` contain the coordinates and be stable under the derivations. A
homomorphism that intertwines the derivations on `U` intertwines the iterated covariant derivatives
on `U`. -/
theorem map_covariantDerivWord (ha : ∀ p, a p ∈ U) (hδ : ∀ q, ∀ r ∈ U, δ q r ∈ U)
    (map : ∀ q, ∀ r ∈ U, δ' q (ψ r) = ψ (δ q r)) (hr : r ∈ U) :
    ψ (covariantDerivWord k δ a d l r) = covariantDerivWord k δ' (ψ ∘ a) d l (ψ r) := by
  induction l generalizing d r with
  | nil => rfl
  | cons x l ih =>
    exact (ih (covariantDeriv_mem ha hδ hr)).trans
      (congrArg _ (map_covariantDeriv (fun q p ↦ map q _ (ha p)) fun q ↦ map q r hr))

/-- An `n`-fold covariant derivative maps `I ^ (j + n)` into `I ^ j`. -/
theorem covariantDerivWord_mem_pow (hr : r ∈ I ^ (j + l.length)) :
    covariantDerivWord k δ a d l r ∈ I ^ j := by
  induction l generalizing d r with
  | nil => exact hr
  | cons x l ih => exact ih (Ideal.mul_mem_left _ _ (wronskian_update_mem_pow hr x))

/-- **Covariant derivatives detect the order of vanishing.** Let `k > 0` and `d ≠ 0`, and let the
Wronskian not be a zero divisor modulo `I`. If all `j`-fold covariant derivatives of `r` lie in `I`,
then so do all derivatives of `r` of order at most `j`. -/
theorem mem_iterate_differentialSquare_of_covariantDerivWord (pos : 0 < k) (ne : d ≠ 0)
    (etale : ∀ r, wronskian δ a * r ∈ I → r ∈ I)
    (mem : ∀ l, l.length = j → covariantDerivWord k δ a d l r ∈ I) :
    r ∈ (differentialSquare (Set.range δ))^[j] I := by
  -- The power `W ^ k` in Cramer's rule is not a zero divisor modulo `I` either.
  have regular : IsSMulRegular (R ⧸ I) (wronskian δ a ^ k) :=
    .pow k ((isSMulRegular_quotient_iff_mem_of_smul_mem ..).2 etale)
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at regular
  induction j generalizing d r with
  | zero => exact mem [] rfl
  | succ j ih =>
    -- Induction gives the order of the covariant derivatives, as the word `l` applied to the
    -- derivative along `p` is the word `p :: l` applied to `r`. Cramer's rule gives that of the
    -- jets.
    let 𝒪 := (differentialSquare (Set.range δ))^[j] I
    have derivative (p) : covariantDeriv k δ a d p r ∈ 𝒪 := ih (d := d + (N + 1) * k) (by omega)
      fun l hl => mem (p :: l) (by simpa)
    have jet (q) : firstJet δ d r q ∈ 𝒪 := mem_iterate_differentialSquare_of_mul regular _ <| by
      rw [pow_mul_firstJet pos]
      exact sum_mem fun p _ ↦ 𝒪.mul_mem_right _ (derivative p)
    have multiple : (d : ℂ) • r ∈ 𝒪 := by simpa [Algebra.smul_def] using jet 0
    rw [iterate_succ_apply']
    exact ⟨((𝒪.restrictScalars ℂ).smul_mem_iff (mod_cast ne)).1 multiple,
      Set.forall_mem_range.2 fun q => jet q.succ⟩

open MvPolynomial in
/-- Regard `r` as an element of degree `d + i` and apply the covariant derivatives along the
coordinates `a` listed in `l`. The value at a complex point `ψ` is a polynomial in `i` of degree at
most the length of `l`. -/
theorem covariantDerivWord_polynomial_in_degree (ψ : R →ₐ[ℂ] ℂ) (d : ℕ) (l r) :
    ∃ P : MvPolynomial Unit ℂ, P.totalDegree ≤ l.length ∧
      ∀ i : ℕ, P.eval i = ψ (covariantDerivWord k δ a (d + i) l r) := by
  induction l generalizing d r with
  | nil => exact ⟨C (ψ r), by simp, by simp [covariantDerivWord]⟩
  | cons x l ih =>
    -- The first letter is affine in the degree, with the slope `s`. So the value at `i` is
    -- `P(i) + i Q(i)`.
    let s := covariantDeriv k δ a (d + 1) x r - covariantDeriv k δ a d x r
    have affine (i : ℕ) :
        covariantDeriv k δ a (d + i) x r = covariantDeriv k δ a d x r + i • s := by
      simp [s, covariantDeriv_apply, wronskian_update, cramer_eq_adjugate_mulVec, mulVec,
        dotProduct, Fin.sum_univ_succ]
      ring
    obtain ⟨P, P_le, P_eq⟩ := ih (d + (N + 1) * k) (covariantDeriv k δ a d x r)
    obtain ⟨Q, Q_le, Q_eq⟩ := ih (d + (N + 1) * k) s
    refine ⟨P + X () * Q, ?_, fun i ↦ ?_⟩
    · grw [totalDegree_add, totalDegree_mul, P_le, Q_le]
      simp [add_comm]
    · simp only [covariantDerivWord, LinearMap.comp_apply, add_right_comm d i, affine, map_add,
        map_nsmul, ← P_eq, ← Q_eq]
      simp

end Derivation

