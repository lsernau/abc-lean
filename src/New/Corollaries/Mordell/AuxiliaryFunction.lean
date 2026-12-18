import Lib.Curve.Differential.Cartier
import Lib.WittJet.Isobaric
import Lib.WittVector.SecondCoeff
import New.Corollaries.Mordell.Model

/-!
# The first `p`-jet space of a hyperbolic plane curve has no small section

This file builds the auxiliary function of the effective Mordell theorem, for `VanishingChain`, from
an effective form of Raynaud's theorem that Frobenius does not lift modulo `p²`. Let `K` be an
algebraically closed field of characteristic `p`, and let `G(t, s)` have coefficients in `W(K)`,
total degree at most `N` and hyperbolic reduction (`IsOrbifoldHyperbolic N m`). In the Witt
coordinates `t₀, s₀, t₁, s₁` the first `p`-jet space, an analogue of the tangent bundle, is
`G₀ = G(t₀, s₀) = 0`, `G₁ = c + G_t ^ p t₁ + G_s ^ p s₁ = 0`, where `c(t₀, s₀)` is the value of `G₁`
at `t₁ = s₁ = 0`. The *jet weight* counts `t₀, s₀` as `1` and `t₁, s₁` as `p + p / m + 1`
(`jetWeight`).

Main result (`IsOrbifoldHyperbolic.exists_auxiliaryFunction`): for `j = 4 N p` and any `κ > 0` with
`10 (m N)² κ ≤ p`, some `y`, not zero at a given point, has jet weight at most `j - κ`, and so has
`φ(t₀, s₀) y` modulo `G₁` and `G₀ ^ κ` if `deg φ ≤ j`. So `y` behaves like a function with zeros of
order `κ` over the points at infinity of the curve.

The picture, which the proof does not use: on the complete curve `C` of genus `g` such a function is
zero, but the jet space is a bundle of affine lines over `C`, a torsor under the Frobenius pullback
of the tangent bundle. Close it to a `ℙ¹`-bundle by a section `D`, with `D² = p (2 g - 2)`. For
`g ≥ 2` the torsor is not trivial (Raynaud) and `D` is ample (Buium). So poles along `D`, which the
powers of `t₁, s₁` supply, pay for zeros along the fibres over the points at infinity: `e D - κ H`,
for `H` the sum of these fibres, is ample if `κ / (e p)` is small.

The proof makes both facts effective. There is no rational section `t₁, s₁` of low degree
(`IsOrbifoldHyperbolic.independent_jetSpaceEquationCoeffs`): the operator
`dy₁ + y₀ ^ (p - 1) dy₀ = d(y₀ ^ p + p y₁) / p`, the divided Frobenius of Deligne–Illusie, obeys a
chain rule (`WittVector.derivation_coeff_one_eval₂`), which gives
`dc = G_t ^ p t₀ ^ (p - 1) dt₀ + G_s ^ p s₀ ^ (p - 1) ds₀` on the curve. So a section would have
`G_t ^ p (dt₁ + t₀ ^ (p - 1) dt₀) + G_s ^ p (ds₁ + s₀ ^ (p - 1) ds₀) = 0`. By
hyperbolicity both brackets vanish (`IsOrbifoldHyperbolic.independent_pderiv_pow`), but `t₀ ^ (p -
1) dt₀` is not exact. So `c`, `G_t ^ p`, `G_s ^ p` have no relation of low degree, and in place of
ampleness the Bezoutian of `G₀ ^ κ` and `G₁` gives `y`
(`IsIndependentMod.exists_vanishingAtInfinity`).

Reference: Raynaud, Around the Mordell conjecture for function fields and a conjecture of Serge
Lang, LNM 1016, 1983, I.5.4 (no lift of Frobenius in genus ≥ 2); Buium, Geometry of p-jets, Duke
1996 (preprint, Prop. 1.8).
-/

open Curve MvPolynomial

noncomputable section

namespace PlaneModel

variable {K : Type} [Field K] {p N m : ℕ}

/-! ### The equation of the jet space

A function `u₀ + u₁ t₁ + u₂ s₁` is the triple of its coefficients, indexed by `o : Option (Fin 2)`,
with `none` for `u₀`. The number `N` bounds the degree of `G`, and `m` is the order in
`IsOrbifoldHyperbolic`.
-/

/-- The degrees `0` for `1` (index `none`) and `p + p / m + 1` for the second Witt coordinates
`t₁, s₁` of a point `(t, s)`, when the first coordinates `t₀, s₀` have degree one. The natural
degree of a second Witt coordinate is `p`. The extra `p / m + 1` allows for the higher poles of
`t₁, s₁` when `t, s` are quotients with a denominator `w ^ m`. -/
def jetWeight (p m : ℕ) (o : Option (Fin 2)) : ℕ := o.elim 0 fun _ ↦ p + p / m + 1

variable (K m) in
/-- The functions of jet weight at most `n` at the Witt vector point `z = (t, s)`: the values of the
polynomials in `t₀, s₀, t₁, s₁` of degree at most `n`, if `t₁, s₁` count `p + p / m + 1` times
(`jetWeight`). These are functions on the first `p`-jet space of the plane. -/
def jetFunctions {S : Type} [CommRing S] [Algebra K S] (z : Fin 2 → WittVector p S) (n : ℕ) :
    Submodule K S :=
  (weightLE K (Sum.elim 1 (jetWeight p m ∘ some)) n).map
    (aeval (Sum.elim (z · |>.coeff 0) (z · |>.coeff 1))).toLinearMap

variable [Fact p.Prime] {G : MvPolynomial (Fin 2) (WittVector p K)}

variable (G) in
/-- The coefficients `c, G_t ^ p, G_s ^ p` in the equation `c + G_t ^ p t₁ + G_s ^ p s₁ = 0` of the
first `p`-jet space. Here `c` is the second Witt coordinate of `G` at the Teichmüller lifts of `t`
and `s`, and `G_t`, `G_s` are the partial derivatives of the reduction of `G`. -/
def jetSpaceEquationCoeffs (o : Option (Fin 2)) : MvPolynomial (Fin 2) K :=
  o.elim (WittVector.coeffOneAtTeichmuller G) fun l ↦ pderiv l (G.map WittVector.constantCoeff) ^ p

/-- If `G` has total degree at most `N`, then the coefficients `c`, `G_t ^ p`, `G_s ^ p` of the
equation `G₁` of the jet space have total degree at most `p N`. This bounds the jet weight of
`G₁`. -/
theorem totalDegree_jetSpaceEquationCoeffs_le (hG : G.totalDegree ≤ N) :
    ∀ o, (jetSpaceEquationCoeffs G o).totalDegree ≤ p * N
  | none => by
    -- Filter by the total degree. Call a Witt vector isobaric of weight `a` if its coordinate `j`
    -- has degree at most `p ^ j a`. The lifts `(t, 0)`, `(s, 0)` have weight `1`, so the value of
    -- `G` at them has weight `N`, and `c` is its coordinate `j = 1`.
    let 𝒜 := weightLE K (1 : Fin 2 → ℕ)
    have lifts (l) : WittVector.IsIsobaricBelow 𝒜 2 1 (.teichmuller p (X l)) :=
      .teichmuller (X_mem_weightLE l)
    have value : WittVector.IsIsobaricBelow 𝒜 2 N
        (WittJet.valueAt (fun l ↦ .teichmuller p (X l)) G) :=
      WittJet.isIsobaricBelow_eval₂ weightLE_mono lifts (mem_weightLE_one_iff_totalDegree_le.2 hG)
    simpa using! mem_weightLE_one_iff_totalDegree_le.1 (value 1 one_lt_two)
  | some l => by
    change (pderiv l (G.map WittVector.constantCoeff) ^ p).totalDegree ≤ p * N
    grw [totalDegree_pow, totalDegree_pderiv_le, totalDegree_map_le, hG]

variable [CharP K p] [IsAlgClosed K] (h : IsOrbifoldHyperbolic N m (G.map WittVector.constantCoeff))
include h

/-- **The jet space has no rational section of low degree.** Let the reduction `G₀` of `G` be
hyperbolic for `N`, `m`, and let `m N (2 n + N + 1) < p`. If `G₀` divides
`α c + β G_t ^ p + γ G_s ^ p`, where `α` has total degree at most `n` and `β`, `γ` at most
`n + p + p / m + 1`, then it divides `α`, `β` and `γ` (`IsIndependentMod`). A relation with `α ≠ 0`
on the curve would be a rational section `t₁ = β / α`, `s₁ = γ / α` of the jet space
`c + G_t ^ p t₁ + G_s ^ p s₁ = 0`. This is why `β`, `γ` may exceed `α` by the jet weight of `t₁`,
`s₁`. A section is a lift of Frobenius modulo `p ^ 2`, so this is an effective form of
Raynaud's theorem that there is none in genus at least two. -/
theorem IsOrbifoldHyperbolic.independent_jetSpaceEquationCoeffs {n : ℕ}
    (lt : m * N * (2 * n + N + 1) < p) :
    IsIndependentMod (n + jetWeight p m ·) (G.map WittVector.constantCoeff)
      (jetSpaceEquationCoeffs G) := by
  -- Eliminate `c` from the relation `r = α c + β₀ G_t ^ p + β₁ G_s ^ p` and its derivative along
  -- the curve, by `D = G_s ∂/∂t - G_t ∂/∂s`. It kills `G₀` and raises the degree by at most `N`.
  intro x x_le ⟨q, relation⟩
  have independent := h.independent_pderiv_pow lt
  set G₀ := G.map WittVector.constantCoeff
  let α := x none
  let β (l) := x (some l)
  let c := WittVector.coeffOneAtTeichmuller G
  let g (l) := pderiv l G₀
  let r := α * c + β ⬝ᵥ (g · ^ p)
  replace relation : r = G₀ * q := by simpa [r, dotProduct, jetSpaceEquationCoeffs] using relation
  have hα : α.totalDegree ≤ n := x_le none
  have hβ (l) : (β l).totalDegree ≤ n + (p + p / m + 1) := x_le (some l)
  let D := g 1 • pderiv 0 - g 0 • pderiv (R := K) (1 : Fin 2)
  have tangent : D G₀ = 0 := by simp [D, g, mul_comm]
  have D_le (v) : (D v).totalDegree ≤ N + v.totalDegree := by
    have term (i j) : (g i * pderiv j v).totalDegree ≤ N + v.totalDegree := by
      grw [totalDegree_mul, totalDegree_pderiv_le, totalDegree_pderiv_le, h.totalDegree_le]
    exact (totalDegree_sub ..).trans (max_le (term 1 0) (term 0 1))
  -- The chain rule at the Teichmüller lifts of `t`, `s` gives the derivative of `c`.
  have chain : D c = ∑ l, g l ^ p * (X l ^ (p - 1) * D (X l)) := by
    simpa [WittVector.coeff_zero_eval₂, tangent, ← pderiv_map, G₀, -algebraMap_eq]
      using! WittVector.derivation_coeff_one_eval₂ G D fun l ↦ .teichmuller p (X l)
  -- So `α D r - r D α` is a relation between `G_t ^ p` and `G_s ^ p`. Its coefficients `γ` have low
  -- degree, hence vanish on the curve.
  let γ (l) := α * D (β l) - β l * D α + α ^ 2 * X l ^ (p - 1) * D (X l)
  have derived : γ ⬝ᵥ (g · ^ p) = G₀ * (α * D q - q * D α) :=
    calc _ = α * D r - r * D α := by
          simp [γ, r, dotProduct, chain]
          ring
      _ = _ := by
          simp [relation, tangent]
          ring
  have γ_le (l) : (γ l).totalDegree ≤ p + p / m + (2 * n + N + 1) := by
    grw [totalDegree_add, totalDegree_sub, totalDegree_mul, totalDegree_mul, totalDegree_mul,
      totalDegree_mul, D_le, D_le, D_le, totalDegree_pow, totalDegree_X_pow, totalDegree_X, hα, hβ]
    lia
  have dvd : G₀ ∣ γ 0 := independent γ γ_le ⟨_, derived⟩ 0
  -- It is enough to show that `α` vanishes on the curve.
  suffices zero : G₀ ∣ α from Option.forall.2 ⟨zero, independent β (fun l ↦ by lia [hβ l])
    ((dvd_add_right (zero.mul_right c)).1 ⟨q, relation⟩)⟩
  -- There `ds / dt = -G_t / G_s`, so `D = G_s d/dt`.
  obtain ⟨L, _, _, _, t, s, equation, dt, -⟩ := h
  rw [← equation.aeval_eq_zero_iff_dvd] at dvd ⊢
  set φ := aeval (R := K) ![t, s]
  have simple : φ (g 1) ≠ 0 := equation.aeval_pderiv_ne_zero dt
  have D_eq (v) : φ (D v) = φ (g 1) * derivation K t (φ v) := by
    simp [D, φ, g, Derivation.map_aeval_eq_sum_pderiv, derivation_self dt,
      equation.derivation_eq_neg_pderiv_div_pderiv dt]
    field
  -- If `α ≠ 0`, then `γ₀ = 0` says `du = t ^ (p - 1) dt` for `u = -β₀ / α`. But this form is not
  -- exact.
  by_contra ne
  let u := -φ (β 0) / φ α
  have value : φ (γ 0) = φ α ^ 2 * φ (g 1) * (t ^ (p - 1) - derivation K t u) := by
    simp [γ, u, D_eq, φ, derivation_self dt, Derivation.leibniz_div]
    field
  exact derivation_ne_pow_char_sub_one (p := p) dt u
    (.symm (by simpa [value, ne, simple, sub_eq_zero] using dvd))

/-- **The auxiliary function.** Let `G` have total degree at most `N`, let its reduction be
hyperbolic for `N`, `m`, and put `j = 4 N p`. Let `z = (t, s)` be a point in Witt vectors over `S`,
let `G₀`, `G₁` be the first coordinates of `G(t, s)`, and let `π : S → K` be a homomorphism.
There is a function `y` of jet weight (the degree in which `t₁, s₁` count `p + p / m + 1`) at most
`n = j - κ` with `π y ≠ 0` that vanishes at infinity (`VanishesAtInfinity`): `φ(t₀, s₀) y`, for `φ`
of degree at most `j`, still has jet weight at most `n` modulo `G₁` and `G₀ ^ κ`. The saving `κ` in
weight is also the power of `G₀` modulo which one works; any `κ > 0` with `10 (m N)² κ ≤ p` will
do. -/
theorem IsOrbifoldHyperbolic.exists_auxiliaryFunction (hG : G.totalDegree ≤ N) {κ n : ℕ}
    (κ_pos : 0 < κ) (thin : 10 * (m * N) ^ 2 * κ ≤ p) (hn : n + κ = p * (4 * N))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : Fin 2 → WittVector p S)
    (π : S →ₐ[K] K) :
    ∃ y ∈ jetFunctions K m z n, π y ≠ 0 ∧ VanishesAtInfinity (jetFunctions K m z) (z · |>.coeff 0)
      ((WittJet.valueAt z G).coeff 1) ((WittJet.valueAt z G).coeff 0 ^ κ) n (p * (4 * N)) y := by
  -- Apply `exists_vanishingAtInfinity` to the equations `G₀ ^ κ`, of degree at most `N κ`, and
  -- `G₁`, of jet weight at most `p + p / m + 1 + p N`. It needs independence in the degree
  -- `κ + N κ + 1`, which must be small against `p`. Here `1`, `κ` and `N` are at most `N κ`.
  have κ_le : κ ≤ N * κ := Nat.le_mul_of_pos_left κ h.pos
  have N_le : N ≤ N * κ := Nat.le_mul_of_pos_right N κ_pos
  have count : m * N * (2 * (κ + N * κ + 1) + N + 1) < p :=
    calc _ < m * N * (10 * (N * κ)) := by
          gcongr
          · exact mul_pos h.one_le h.pos
          · lia
      _ ≤ m * (m * N * (10 * (N * κ))) := Nat.le_mul_of_pos_left _ h.one_le
      _ ≤ p := by linarith
  -- It also needs that the two weights add up to at most `n = 4 p N - κ`.
  have le_n : N * κ + (p + p / m + 1 + p * N) ≤ n := by
    have le_p : κ + N * κ + 1 ≤ p := by
      lia [(Nat.le_mul_of_pos_left _ (mul_pos h.one_le h.pos)).trans_lt count]
    suffices (κ + N * κ + 1) + p + p / m + p * N ≤ 3 * p + p * N by
      lia [Nat.le_mul_of_pos_right p h.pos]
    lia [Nat.div_le_self p m]
  -- The jet weight is a multiplicative filtration `𝒥`, with `t₀, s₀` of weight one.
  let 𝒥 := jetFunctions K m z
  have : SetLike.GradedMonoid 𝒥 := .map _
  have mono : Monotone 𝒥 := fun _ _ le ↦ Submodule.map_mono (weightLE_mono le)
  have head (l) : (z l).coeff 0 ∈ 𝒥 1 := ⟨X (.inl l), X_mem_weightLE _, aeval_X ..⟩
  have jet : ∀ o : Option (Fin 2), o.elim 1 (z · |>.coeff 1) ∈ 𝒥 (jetWeight p m o)
    | none => SetLike.one_mem_graded 𝒥
    | some l => ⟨X (.inr l), X_mem_weightLE _, aeval_X ..⟩
  -- The two equations are `G₀ ^ κ` and `G₁ = c + G_t ^ p t₁ + G_s ^ p s₁`.
  let G₀ := G.map WittVector.constantCoeff
  have first : (WittJet.valueAt z G).coeff 0 ^ κ = aeval (z · |>.coeff 0) (G₀ ^ κ) := by
    rw [WittVector.coeff_zero_eval₂, map_pow]
  have second : (WittJet.valueAt z G).coeff 1 =
      ∑ o, o.elim 1 (z · |>.coeff 1) * aeval (z · |>.coeff 0) (jetSpaceEquationCoeffs G o) := by
    simp [WittVector.coeff_one_eval₂, jetSpaceEquationCoeffs, mul_comm]
  -- The coefficients of `G₁` have low degree, and no small relation on the curve `G₀ ^ κ = 0`.
  have degree_le : (G₀ ^ κ).totalDegree ≤ N * κ := by
    grw [totalDegree_pow, h.totalDegree_le, mul_comm]
  have low (o) :
      jetWeight p m o + (jetSpaceEquationCoeffs G o).totalDegree ≤ p + p / m + 1 + p * N :=
    add_le_add (by cases o <;> simp [jetWeight]) (totalDegree_jetSpaceEquationCoeffs_le hG o)
  have independent : IsIndependentMod (κ + N * κ + 1 + jetWeight p m ·) (G₀ ^ κ)
      (jetSpaceEquationCoeffs G) :=
    (h.independent_jetSpaceEquationCoeffs count).pow h.ne_zero κ
  rw [first, ← hn]
  exact independent.exists_vanishingAtInfinity mono head le_n
    (pow_ne_zero κ h.ne_zero) degree_le low jet second π (l₀ := none) (map_one π)

end PlaneModel
