import Lib.Automorphic.Holomorphic.VanishingIdeal

/-!
# Covariant derivatives of automorphic forms

This file constructs differential operators that send automorphic forms to automorphic forms, as
Rankin–Cohen brackets do. On a hermitian symmetric domain of dimension `N = D.dim`, let
`a_0, …, a_N` be holomorphic functions of weight `k > 0` with Wronskian `W` in the fixed chart; a
function of weight `k d` has degree `d`. The `a_j` as homogeneous coordinates give the covariant
derivatives `W ^ k ∂/∂a_j`, each of which raises the degree by `(N + 1) k`. By the chain rule their
iterates (`Derivation.covariantDerivWord`, for the partial derivatives of the fixed chart) commute
with the slash action (`slashHom_covariantDerivWord`), so they send forms to forms if the `a_j`
are forms (`covariantDerivWord_mem_formSpace`). They are used to differentiate the auxiliary
forms of `New.Period.Translates`.

Reference: Wang, *The classification of free algebras of orthogonal modular forms*, arXiv
2006.02291, Thm 2.5(1), for type IV; after Aoki and Ibukiyama, Internat. J. Math. 16, 2005, Prop.
2.1, for Siegel forms.
-/

open Matrix Size Derivation

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n}

/-- The chart in which Wronskians are taken. -/
local notation "𝐜" => fixedChart D

variable (D) in
/-- The `k`-th power of the Wronskian, in the fixed chart, of `D.dim + 1` functions `a` of weight
`k`. It has degree `(D.dim + 1) k + 1`, that is, its weight is `k` times this number. -/
abbrev wronskianPow (k : ℕ) (a : Fin (D.dim + 1) → D.holomorphic) : D.holomorphic :=
  Derivation.wronskian 𝐜.derivation a ^ k

variable {k d : ℕ} {a : Fin (D.dim + 1) → D.holomorphic} {F : D.holomorphic}
    {l : List (Fin (D.dim + 1))}
  {y : D.domain} {g : Matrix (Fin n) (Fin n) ℝ} {Λ : Subgroup D.aut}

/-- At each point some `D.dim + 1` of the generators `θ_i` are local homogeneous coordinates: their
Wronskian in the ring of holomorphic functions is not zero there. -/
theorem GeneratesForms.exists_wronskian_component_ne_zero {κ : Type} [Fintype κ]
    {θ : (Fin n → ℝ) → κ → ℂ} (hθ : D.GeneratesForms Λ k θ) (y : D.domain) :
    ∃ J, (wronskian 𝐜.derivation (D.holomorphicComponent θ ∘ J)).1 y ≠ 0 :=
  (hθ.exists_wronskian_ne_zero 𝐜 y y.2).imp fun J ↦
    (𝐜.wronskian_apply fun i ↦ toHolomorphic_apply (hθ.mem_boundedForms (J i)).1).trans_ne

open Function in
/-- **Covariant derivatives commute with the slash action** of a real automorphism `g`, for `k > 0`:
the slash of the derivative of `F` along `a_j` is the derivative of `F ∣ g` along `a_j ∣ g`. Each
function is slashed in `k` times its degree. -/
theorem Chart.slashHom_covariantDeriv (c : D.Chart) (hg : D.IsRealAut g) (pos : 0 < k) (j) :
    hg.slashHom (k * (d + (D.dim + 1) * k)) (covariantDeriv k c.derivation a d j F) =
      covariantDeriv k c.derivation (hg.slashHom k ∘ a) d j (hg.slashHom (k * d) F) := by
  -- Let `J` be the Jacobian of `g` and `u = J ^ k`. The slash in weight `k e` is `u ^ e` times the
  -- pullback.
  let u := (c.autJacobian hg).det ^ k
  let δ a := covariantDeriv k c.derivation a d j
  simp only [comp_def, c.slashHom_eq, pow_mul]
  -- By the chain rule each of the `(k - 1) + 1` Wronskians in `δ` gains a factor `J`.
  have chain : δ (hg.pullback <| a ·) (hg.pullback F) = u * hg.pullback (δ a F) := by
    simp [δ, u, covariantDeriv_apply, c.wronskian_pullback hg, ← funext (apply_update _ a j F),
      ← pow_sub_one_mul pos.ne' (det _)]
    ring
  -- The other powers of `u` come out by homogeneity.
  calc _ = u ^ (d + ((D.dim + 1) * k - 1)) * (u * hg.pullback (δ a F)) := by
        rw [← mul_assoc, ← pow_succ, add_assoc, Nat.sub_one_add_one (by positivity)]
    _ = δ (fun i ↦ u * hg.pullback (a i)) (u ^ d * hg.pullback F) := by
        rw [covariantDeriv_mul pos, chain]

/-- For `k > 0`, iterated covariant derivatives commute with the slash action of a real automorphism
`g`: the slash of a derivative of `F` with respect to the coordinates `a` is the same derivative of
`F ∣ g` with respect to the coordinates `a_i ∣ g`. Each function is slashed in `k` times its
degree. -/
theorem slashHom_covariantDerivWord (hg : D.IsRealAut g) (pos : 0 < k) :
    hg.slashHom (k * (d + l.length * ((D.dim + 1) * k)))
        (covariantDerivWord k 𝐜.derivation a d l F) =
      covariantDerivWord k 𝐜.derivation (hg.slashHom k ∘ a) d l (hg.slashHom (k * d) F) := by
  induction l generalizing d F with
  | nil => simp [covariantDerivWord]
  | cons x l ih =>
    -- The letter `x` acts first and raises the degree by `e = (N + 1) k`; the word `l` follows.
    have degree (e) : d + (x :: l).length * e = d + e + l.length * e := by grind
    rw [degree, covariantDerivWord, LinearMap.comp_apply, ih, 𝐜.slashHom_covariantDeriv hg pos]
    rfl

/-- **The covariant derivatives of a form are forms.** If the `a_i` are forms of weight `k > 0` for
`Λ` and `F` is a form of weight `k d`, then a covariant derivative of `F` of order `m` is a form of
weight `k (d + m (D.dim + 1) k)`. -/
theorem covariantDerivWord_mem_formSpace (pos : 0 < k)
    (ha : ∀ i, a i ∈ D.formSpace Λ k) (hF : F ∈ D.formSpace Λ (k * d)) :
    covariantDerivWord k 𝐜.derivation a d l F ∈
      D.formSpace Λ (k * (d + l.length * ((D.dim + 1) * k))) := by
  simp only [mem_formSpace_iff] at ha hF ⊢
  refine ⟨covariantDerivWord_mem (fun i => (ha i).1)
    (fun q _ => 𝐜.derivation_mem_range_moderateGrowthToHolomorphic q) hF.1, fun γ hγ => ?_⟩
  rw [slashHom_covariantDerivWord _ pos, hF.2 γ hγ]
  exact congrArg (covariantDerivWord k 𝐜.derivation · d l F) (funext fun i => (ha i).2 γ hγ)

end HermitianDatum
