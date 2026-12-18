import Lib.Combinatorics.MonomialsOfDegree
import Lib.Complex.Holomorphic.VanishingConditions
import Lib.Complex.Multivalued.Liouville
import Lib.Complex.RiemannDomain.Ring
import Lib.Polynomial.Homogeneous.Homogenize

/-!
# Siegel's theorem on quotients of functions of polynomial growth

This file bounds the transcendence degree of the quotients of holomorphic functions of polynomial
growth on a finite cover. Let `p : Y → ℂ^σ ∖ {Δ = 0}` be the universal covering, `n = card σ`, and
`H` a subgroup of finite index in the deck group. Any `n + 2` or more holomorphic functions on `Y`
that grow at most polynomially in `‖p‖` and have `H`-invariant ratios satisfy a nonzero homogeneous
equation (`UniversalCover.exists_isHomogeneous_aeval_eq_zero_of_isPolyBounded`).

By a count of dimensions some form in the functions vanishes to a high order at one point of each
orbit of `H` in a fibre, hence on the whole fibre. The order exceeds the exponent of growth, so by
Schwarz's lemma the form is zero on `Y`. Used in `Lib.AxSchanuel.Moderate`.

Reference: Siegel, Meromorphe Funktionen auf kompakten analytischen Mannigfaltigkeiten, 1955
(compact case).
-/

open Asymptotics Filter Metric MvPolynomial Set Topology

namespace UniversalCover

variable {σ : Type} [Fintype σ] {p : UniversalCover σ}
  {H : Subgroup (deck p)} [H.FiniteIndex] {ι : Type} [Fintype ι] {f : ι → p.holomorphic} {o : ι}

/-- **Siegel's theorem.** Let `f` be a tuple of more than `card σ + 1` holomorphic functions of
polynomial growth in `‖p‖`. Let the entry `f o` not be zero, and let the ratios `f i / f o` be
invariant under a subgroup `H` of finite index. Then `Q(f) = 0` for some nonzero homogeneous
polynomial `Q`. -/
theorem exists_isHomogeneous_aeval_eq_zero_of_isPolyBounded (ne : f o ≠ 0)
    (invariant : ∀ (h : H) i, h • f i * f o = f i * h • f o)
    (growth : IsPolyBounded ⊤ (fun y i ↦ (f i).1 y) p)
    (many : Fintype.card σ + 1 < Fintype.card ι) :
    ∃ k, ∃ Q ≠ (0 : MvPolynomial ι ℂ), Q.IsHomogeneous k ∧ aeval f Q = 0 := by
  -- The translates of the denominator `f o` are not zero. So those that belong to the set `S` of
  -- cosets have a nonzero product, and none of them is zero at some point `y₀`.
  let S := deck p ⧸ H
  have := Fintype.ofFinite S
  have product : ∏ c : S, c.out • f o ≠ 0 := by
    simp [Finset.prod_eq_zero_iff, smul_eq_zero_iff_eq, ne]
  obtain ⟨y₀, y₀_ne⟩ : ∃ y₀, ∀ c : S, (c.out • f o).1 y₀ ≠ 0 := by
    simpa [Finset.prod_eq_zero_iff] using Function.ne_iff.1 (Subtype.coe_ne_coe.2 product)
  let s := p.sheet y₀
  let F (y i) := (f i).1 y
  have limit (γ : deck p) : Tendsto ((γ • f o).1 ∘ s) (𝓝 (p y₀)) (𝓝 ((γ • f o).1 y₀)) := by
    simpa using! ((γ • f o).2 y₀).continuousAt.tendsto
  -- For a form `Q` of degree `k` the function `φ Q = Q (f)` grows with the exponent `m k`. So it is
  -- zero if its translates by `S` have the order `m k + 1` at `y₀`: the values of `f` on the other
  -- translates are proportional.
  obtain ⟨m, bound : (1 + ‖F ·‖) =O[⊤] fun y ↦ (1 + ‖p y‖) ^ m⟩ :=
    (isPolyBounded_const 1).add growth.norm
  let φ : MvPolynomial ι ℂ →ₐ[ℂ] p.holomorphic := aeval f
  have value (Q y) : (φ Q).1 y = eval (F y) Q := comp_aeval_apply f (p.holomorphic.eval y) Q
  have determined {k} (Q) (hQ : Q.IsHomogeneous k)
      (order : ∀ c : S, VanishesToOrder ((c.out • φ Q).1 ∘ s) (p y₀) (m * k + 1)) :
      φ Q = 0 := by
    have fibre (γ : deck p) : VanishesToOrder ((γ • φ Q).1 ∘ s) (p y₀) (m * k + 1) := by
      -- Let `γ h` represent the coset of `γ`. The values of `f` at `y` and `h⁻¹ y` are
      -- proportional.
      obtain ⟨h, eq : (γ : S).out = γ * h⟩ := QuotientGroup.mk_out_eq_mul H γ
      have ratios (y) : F (h⁻¹ • y) o • F y = F y o • F (h⁻¹ • y) :=
        funext fun i ↦ by simpa [mul_comm] using! congr(($(invariant h i)).1 y).symm
      have proportional : ((γ • φ Q).1 ∘ s) =O[𝓝 (p y₀)] (((γ * h) • φ Q).1 ∘ s) := by
        simpa only [← value] using!
          hQ.isBigO_eval (limit γ) (limit (γ * h)) (eq ▸ y₀_ne γ) (.of_forall fun η ↦ ratios _)
      exact proportional.trans (eq ▸ order γ)
    have slow : (φ Q).1 =O[⊤] fun y ↦ (1 + ‖p y‖) ^ (m * k) := by
      simpa only [← value, pow_mul] using! (isBigO_eval hQ.totalDegree_le F).trans (bound.pow k)
    exact Subtype.ext (p.eq_zero_of_vanishesToOrder (φ Q).2 slow (fibre ·⁻¹))
  -- So their jets at these points determine the forms. In degree `k` they span a space `W k` whose
  -- dimension is, for large `k`, less than the number of monomials.
  let W (k) := (homogeneousSubmodule ι ℂ k).map φ.toLinearMap
  have rank_le (k) : Module.rank ℂ (W k) ≤ (Fintype.card S * (m * k + 1) ^ Fintype.card σ : ℕ) :=
    rank_map_le_of_vanishesToOrder
      (fun c : S ↦ .pi fun η ↦ ((p.holomorphic.eval (c.out⁻¹ • s η)).comp φ).toLinearMap)
      (fun c Q _ ↦ (c.out • φ Q).2 y₀) determined
  exact ⟨_, exists_isHomogeneous_map_eq_zero_of_forall_rank_le _ rank_le many
    fun _ Q hQ ↦ ⟨Q, hQ, rfl⟩⟩

end UniversalCover
