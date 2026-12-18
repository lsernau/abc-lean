import Lib.Polynomial.Roots.PowerSum
import Lib.GradedDatum.Form
import Lib.GradedDatum.Leaf

/-!
# Zariski closed sets of a mixed Shimura variety and change of group

This file compares the Zariski closed subsets of `Γ \ X` for different groups `Γ`. Here `X` is the
domain of a mixed Shimura datum `D`, the groups `Γ`, `Γ₀`, `Λ` act on it by integral automorphisms,
and a subset of `Γ \ X` is given by its preimage in `X`. A set is *cut out by forms* in weight `δ`
(`IsCutOutByForms`) if it is the common zero set of sums of automorphic forms whose weights and
Jacobi indices have size at most `δ`.

If a set is cut out for an arithmetic group `Γ₀`, then the union of the orbits of `Γ` in it is cut
out for `Γ`, by the traces of powers of the equations (`IsCutOutByForms.setOf_forall_smul_mem`). The
results are used in `Lib.GradedDatum.Invariant` and in `New.Mixed`.
-/

open Matrix Set

namespace GradedShimuraDatum

variable {n : ℕ} {D : GradedShimuraDatum n} {Γ Λ Γ₀ : Subgroup D.aut} {γ : D.aut}
  {k δ δ' : ℕ} {χ : Fin n → ℚ} {F : (Fin n → ℂ) → ℂ} {μ : Fin n → ℂ} {Y : Set (Fin n → ℂ)}

/-! ### Sums of automorphic forms -/

variable (D Γ) in
/-- For `p = (k, δ)`, the complex span of the automorphic forms of weight `k` for `Γ` whose Jacobi
indices have size at most `δ`. Its elements are the *sums of automorphic forms*, or sums of forms
for short. -/
def automorphicForms (p : ℕ × ℕ) : Submodule ℂ ((Fin n → ℂ) → ℂ) :=
  .span ℂ {F | ∃ χ, IndexSizeLE p.2 χ ∧ D.IsAutomorphicForm Γ p.1 χ F}

/-- The space of sums of forms grows when the group shrinks and the bound on the indices grows. -/
theorem automorphicForms_le_automorphicForms (le : Λ ≤ Γ) (le' : δ ≤ δ') :
    D.automorphicForms Γ (k, δ) ≤ D.automorphicForms Λ (k, δ') :=
  Submodule.span_mono fun _ ⟨χ, size, hF⟩ =>
    ⟨χ, size.mono le', { hF with invariant := fun γ hγ => hF.invariant γ (le hγ) }⟩

/-- **The law of transformation.** A sum `F` of forms of weight `k` for `Γ` has `F ∣ γ = F` on the
domain, for all `γ ∈ Γ`. -/
theorem slash_apply_of_mem_automorphicForms (hF : F ∈ D.automorphicForms Γ (k, δ)) (hγ : γ ∈ Γ)
    (hμ : μ ∈ D.domain) : slash k (toRealAut γ) F μ = F μ := by
  refine LinearMap.eqOn_span (f := .proj μ ∘ₗ slash k (toRealAut γ)) (g := .proj μ) ?_ hF
  rintro F ⟨χ, -, form⟩
  exact form.invariant γ hγ hμ

/-- **Traces and Poincaré series.** Let `F` be a form for `Γ₀`, and let `T` represent the right
cosets of `Γ₀ ∩ Γ` in `Γ`. If the sum of the translates `F ∣ t` is a form for the trivial group,
then it is a form for `Γ`. -/
theorem IsAutomorphicForm.tsum_slash (hF : D.IsAutomorphicForm Γ₀ k χ F) {T : Set Γ}
    (hT : Subgroup.IsComplement (Γ₀.subgroupOf Γ : Set Γ) T)
    (sum : D.IsAutomorphicForm ⊥ k χ (∑' t : T, slash k (toRealAut t.1.1) F ·)) :
    D.IsAutomorphicForm Γ k χ (∑' t : T, slash k (toRealAut t.1.1) F ·) := by
  refine { sum with invariant γ hγ μ hμ := ?_ }
  -- An element `γ` of `Γ` permutes the cosets, hence the terms: `t γ = β (τ t)` with `β ∈ Γ₀`.
  obtain ⟨τ, coset⟩ := hT.exists_perm ⟨γ, hγ⟩
  have same (t : T) : slash k (toRealAut γ) (slash k (toRealAut t.1.1) F) μ =
      slash k (toRealAut (τ t).1.1) F μ := by
    let β := t.1.1 * γ * (τ t).1.1⁻¹
    calc _ = slash k (toRealAut (τ t).1.1) (slash k (toRealAut β) F) μ := by
          simp [slash_slash hμ, β]
      _ = _ := slash_congr (hF.invariant β (coset t)) hμ
  rw [slash_tsum, tsum_congr same]
  exact τ.tsum_eq fun t => slash k (toRealAut t.1.1) F μ

/-- Under products of sums of forms the weights add, and so do the bounds on the indices. -/
instance : SetLike.GradedMonoid (D.automorphicForms Γ) where
  one_mem := Submodule.subset_span ⟨0, fun _ => by simp, isAutomorphicForm_const 1⟩
  mul_mem _ _ _ _ hF hG := by
    refine Submodule.span_mono ?_ ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul hF hG))
    rintro _ ⟨_, ⟨χ, size, form⟩, _, ⟨χ', size', form'⟩, rfl⟩
    exact ⟨χ + χ', size.add size', form.mul form'⟩

/-! ### Closed sets -/

variable (D Γ δ Y) in
/-- The set `Y` is *cut out by forms* in weight `δ`: it is the common zero set in the domain of sums
of automorphic forms whose weights and index sizes are at most `δ`. The number `δ` plays the part of
the degree of the equations of a projective variety. -/
structure IsCutOutByForms : Prop where
  /-- `Y` lies in the domain. -/
  subset : Y ⊆ D.domain
  /-- For each other point of the domain, a sum of forms vanishes on `Y` and not at that point. -/
  exists_eqOn_zero : ∀ μ ∈ D.domain, μ ∉ Y →
    ∃ k ≤ δ, ∃ F ∈ D.automorphicForms Γ (k, δ), EqOn F 0 Y ∧ F μ ≠ 0

/-- A set that is cut out by forms is so for a smaller group and a larger bound. -/
theorem IsCutOutByForms.mono (hY : D.IsCutOutByForms Γ δ Y) (le : Λ ≤ Γ) (le' : δ ≤ δ') :
    D.IsCutOutByForms Λ δ' Y :=
  ⟨hY.subset, fun μ hμ notMem =>
    have ⟨k, k_le, F, hF, separates⟩ := hY.exists_eqOn_zero μ hμ notMem
    ⟨k, k_le.trans le', F, automorphicForms_le_automorphicForms le le' hF, separates⟩⟩

variable (D F) in
/-- The zeros of `F` in the domain. -/
def zeros : Set (Fin n → ℂ) := {μ ∈ D.domain | F μ = 0}

/-! ### Change of group -/

/-- **The trace.** Let the finite set `T` represent the right cosets of `Γ₀ ∩ Γ` in `Γ`. If `F` is a
sum of forms for `Γ₀`, then the sum of its translates by `T` is a sum of forms for `Γ`. -/
theorem sum_slash_mem_automorphicForms {T : Set Γ} [Fintype T]
    (hT : Subgroup.IsComplement (Γ₀.subgroupOf Γ : Set Γ) T)
    (hF : F ∈ D.automorphicForms Γ₀ (k, δ)) :
    (∑ t : T, slash k (toRealAut t.1.1)) F ∈ D.automorphicForms Γ (k, δ) := by
  -- The trace is linear, so we may take a single form.
  suffices le : D.automorphicForms Γ₀ (k, δ) ≤
      (D.automorphicForms Γ (k, δ)).comap (∑ t : T, slash k (toRealAut t.1.1)) from le hF
  refine Submodule.span_le.2 fun F ⟨χ, size, hF⟩ => Submodule.subset_span ⟨χ, size, ?_⟩
  have sum : D.IsAutomorphicForm ⊥ k χ (∑ t : T, slash k (toRealAut t.1.1) F) :=
    (D.automorphicFormsOfIndex ⊥ k χ).sum_mem fun t _ => hF.slash _
  simpa [Finset.sum_fn] using hF.tsum_slash hT (by simpa [Finset.sum_fn] using sum)

/-- **Change of group.** Let `Γ₀` be an arithmetic group, that is, a subgroup of finite index in the
group `D.aut` of integral automorphisms, and let `Γ` be any subgroup of `D.aut`. If `Y` is cut out
by forms in weight `δ` for `Γ₀` (`IsCutOutByForms`), then the union of the orbits of `Γ` that lie in
`Y` is cut out by forms in weight `[D.aut : Γ₀] δ` for `Γ`. -/
theorem IsCutOutByForms.setOf_forall_smul_mem [Γ₀.FiniteIndex] (hY : D.IsCutOutByForms Γ₀ δ Y) :
    D.IsCutOutByForms Γ (Γ₀.index * δ) {ν | ∀ γ ∈ Γ, γ • ν ∈ Y} := by
  -- If `F` separates a translate `γ μ` from `Y`, then the trace to `Γ` of some power `F ^ m`
  -- separates `μ` from the orbits in `Y`.
  refine ⟨fun ν hν => hY.subset (by simpa [one_smul] using hν 1 Γ.one_mem), fun μ hμ notMem => ?_⟩
  obtain ⟨γ, off⟩ : ∃ γ : Γ, γ.1 • μ ∉ Y := by simpa using notMem
  obtain ⟨k, hk, F, hF, vanish, ne⟩ := hY.exists_eqOn_zero _ (act_mem_domain γ.1 hμ) off
  -- Translate `F` by representatives `t` of the cosets of `Γ₀` in `Γ`. The translate by `γ` is
  -- nonzero at `μ`, so some power sum is.
  obtain ⟨T, hT, γ_mem⟩ := (Γ₀.subgroupOf Γ).exists_isComplement_right γ
  have : Fintype T := hT.finite_right.fintype
  obtain ⟨m, m_pos, m_le, sum_ne⟩ :
      ∃ m : ℕ, 0 < m ∧ m ≤ Fintype.card T ∧ ∑ t : T, slash k (toRealAut t.1.1) F μ ^ m ≠ 0 :=
    Finset.univ.exists_sum_pow_ne_zero
      ⟨⟨γ, γ_mem⟩, Finset.mem_univ _, (slash_apply_eq_zero_iff hμ).not.2 ne⟩
  rw [Fintype.card_eq_nat_card, hT.card_right] at m_le
  replace m_le : m ≤ Γ₀.index := m_le.trans Γ₀.relIndex_le_index
  -- This power sum is the trace `Φ` of `F ^ m`.
  let Φ := (∑ t : T, slash (m * k) (toRealAut t.1.1)) (F ^ m)
  have hΦ : Φ ∈ D.automorphicForms Γ (m * k, m * δ) :=
    sum_slash_mem_automorphicForms hT (SetLike.pow_mem_graded m hF)
  have power_sum (ν) : Φ ν = ∑ t : T, slash k (toRealAut t.1.1) F ν ^ m := by
    simp [Φ, slash, mul_pow, ← pow_mul, mul_comm k]
  refine ⟨m * k, by grw [m_le, hk], Φ,
    automorphicForms_le_automorphicForms le_rfl (by grw [m_le]) hΦ, fun ν hν => ?_,
    (power_sum μ).trans_ne sum_ne⟩
  -- On an orbit in `Y` every term of the power sum vanishes.
  have zero (β : Γ) : F (β.1 • ν) = 0 := vanish (hν β β.2)
  simp [power_sum, slash, zero, m_pos.ne']

end GradedShimuraDatum
