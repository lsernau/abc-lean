import Lib.Automorphic.BailyBorel.Embedding
import Lib.Hermitian.Datum.Faithful
import Lib.Hermitian.Thick.AutBelow

/-!
# Translates of automorphic forms by rational automorphisms

This file collects the facts on Hecke translates `f ∣ α` that are needed to compare forms with their
translates. Let `X` be the hermitian symmetric domain of a Lie algebra on `ℤⁿ`
(`D : HermitianDatum n`), `Λ` a group of integral automorphisms, and `α` a rational automorphism
that preserves `X`. It has *denominator* `q` if `q α` and `q α⁻¹` are integral.

The translate of a form for `Λ` depends only on the coset `Λ α`, so bounds for the denominator and
for the index of `Λ` bound the number of translates (`exists_eqOn_slash`). If `Λ` is trivial modulo
`M > 2 q²`, then the Hecke correspondence of `α` in `Λ \ X × Λ \ X` does not cross itself
(`IsHecke.mem_conjInto`), by Minkowski's lemma for an automorphism with a fixed point. Used in
`Lib.Automorphic.Degree.HeckeContraction` and in `New.Shimura.SmallForms`.

Reference: Shimura, Introduction to the Arithmetic Theory of Automorphic Functions, 1971, ch. 3.
-/

open Matrix MvPolynomial Set

namespace HermitianDatum

variable {n w : ℕ} {D : HermitianDatum n} {Γ Λ : Subgroup D.aut} {τ : GrowthScale} {s : ℕ}

/-- **The number of Hecke translates of bounded denominator.** Let `τ.dim s ≤ τ s` be the bounds for
exponents and for sizes of a growth scale. Let `n ≤ τ.dim s`, and let `Λ` have index at most `τ s`
in the group of all integral automorphisms. There is a set `R` of at most `τ (s + 5)` rational
automorphisms of denominator at most `τ s` such that each `b` of denominator at most `τ s` has a
representative `a ∈ R`: on the domain, `f ∣ a = f ∣ b` for all functions `f` of any weight for
`Λ`. -/
theorem exists_eqOn_slash [Λ.FiniteIndex] (hΛ : Λ.index ≤ τ s) (dim_le : n ≤ τ.dim s) :
    ∃ R : Finset (GL _ ℚ), ↑R ⊆ D.autDenLE (τ s) ∧ R.card ≤ τ (s + 5) ∧
      ∀ b ∈ D.autDenLE (τ s), ∃ a : R, ∀ {w f}, D.HasWeight Λ w f →
        EqOn (D.slash w (a.1.1.map (↑)) f) (D.slash w (b.1.map (↑)) f) D.domain := by
  -- Let `R` represent the cosets `Λ b`, on which `f ∣ b` depends.
  obtain ⟨R, below, few, cosets⟩ := exists_cosetReps_card_le hΛ dim_le
  refine ⟨R, below, few, fun b hb ↦ ?_⟩
  obtain ⟨γ, hγ, mem : γ.1.toRat * b ∈ R⟩ := cosets b hb
  exact ⟨⟨_, mem⟩, fun hf y hy ↦ by
    simpa [map_mul_ratCast, Function.comp_def] using hf.slash_mul hγ hb.1 hy⟩

variable {ι : Type} [Fintype ι] {Θ : (Fin n → ℝ) → ι → ℂ}

/-- Let the cusp forms `Θ_i` embed `Γ \ X` in projective space (`GeneratesForms`). If
their translates by an automorphism `g` of the domain have proportional values at `x` and `y`, then
`g x` and `g y` lie in one orbit of `Γ`. -/
theorem GeneratesForms.exists_act_eq_of_slash_eq (hΘ : D.GeneratesForms Γ w Θ) {g x y} {c : ℂ}
    (hg : D.IsRealAut g) (hx : x ∈ D.domain) (hy : y ∈ D.domain)
    (eq : ∀ i, D.slash w g (Θ · i) x = c * D.slash w g (Θ · i) y) :
    ∃ γ ∈ Γ, g *ᵥ x = γ • (g *ᵥ y) := by
  let j (x) := D.automorphyFactor (g.map Complex.ofReal) x ^ w
  refine hΘ.generatesFormsLocally.exists_act_eq (hg.mapsTo hx) (hg.mapsTo hy) (c * j x / j y)
    (funext fun i ↦ ?_)
  calc Θ (g *ᵥ x) i = c * (Θ (g *ᵥ y) i / j y) * j x :=
        (div_eq_iff (pow_ne_zero w (hg.automorphyFactor_ne_zero hx))).1 (eq i)
    _ = c * j x / j y * Θ (g *ᵥ y) i := by ring

/-- **A Hecke correspondence of high level does not cross itself.** Let `α` be a rational
automorphism of the domain `X` with `q α` and `q α⁻¹` integral (`IsHecke`), and let `Λ` lie in the
principal congruence subgroup of level `M > 2 q²`. If `α δ y = γ α y` for some `γ, δ ∈ Λ` and one
point `y ∈ X`, then `α δ α⁻¹` lies in `Λ` (`conjInto`). -/
theorem IsHecke.mem_conjInto {α q M γ δ y} (hecke : D.IsHecke q α)
    (deep : Λ ≤ D.congruenceSubgroup M)
    (large : q * q * 2 < M) (hγ : γ ∈ Λ) (hδ : δ ∈ Λ) (hy : y ∈ D.domain)
    (eq : α • δ • y = γ • α • y) : δ ∈ conjInto α Λ := by
  -- The automorphism `g = (γ α)⁻¹ α δ` fixes `y`, so it is an isometry of the Hodge form at `y`.
  have hα := hecke.mem
  let g := (γ.1.toRat * α)⁻¹ * (α * δ.1.toRat)
  suffices g = 1 from HermitianDatum.mem_conjInto.2 ⟨γ, hγ, inv_mul_eq_one.1 this⟩
  have aut : g ∈ D.rationalGroup := by
    apply_rules [mul_mem, inv_mem, toRat_mem_rationalGroup_iff.2, Subtype.property]
  have fixes : g • y = y := by simp [g, mul_smul, ← Subgroup.smul_def, eq, inv_smul_eq_iff]
  have isometry := aut.isHom.transpose_mul_hodgeForm_mul aut.1.isUnit (y := y)
  rw [← rat_smul_def, fixes] at isometry
  -- `q² (g - 1)` is an integer matrix that vanishes modulo `M`, say `M W`.
  obtain ⟨A, hA⟩ := den_dvd_iff_exists_map_intCast_eq_smul.1 hecke.den_dvd
  obtain ⟨B, hB⟩ := den_dvd_iff_exists_map_intCast_eq_smul.1 hecke.inv.den_dvd
  have level {γ} (hγ : γ ∈ Λ) : γ.1.1.map ((↑) : ℤ → ZMod M) = 1 := deep hγ
  obtain ⟨W, hW⟩ : ∃ W, B * (γ.1⁻¹ * A * δ.1) - B * A = M • W := map_zmod_eq_iff.1 <| by
    simp [map_mul_intCast, level hδ, show γ.1⁻¹.1.map _ = 1 from level (inv_mem hγ), -coe_units_inv]
  have multiple : (q * q : ℚ) • (g.1 - 1) = (M : ℚ) • W.map (↑) := by
    simpa [g, Matrix.map_sub, map_mul_intCast, hA, hB, smul_sub, smul_smul, mul_assoc, ← map_inv,
      map_intCast_nsmul_eq_smul, -coe_units_inv, -nsmul_eq_mul] using congr(($hW).map ((↑) : ℤ → ℚ))
  -- So `g = 1 + (M / q²) W` with `M / q² > 2`, and `g = 1` by Minkowski's lemma.
  have pos : (0 : ℝ) < q * q := by positivity [hecke.pos]
  have g_eq : g.1.map Rat.cast = 1 + (M / (q * q) : ℝ) • W.map ((↑) : ℤ → ℝ) := by
    rw [← sub_eq_iff_eq_add', div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ pos.ne']
    simpa [← ext_iff, Matrix.one_apply, apply_ite Rat.cast] using
      fun i j ↦ congr(($multiple i j : ℝ))
  have one := (posDef_hodgeForm hy).eq_one_of_isometry isometry
    ((lt_div_iff₀' pos).2 (mod_cast large)) g_eq
  exact Units.ext (map_injective Rat.cast_injective (one.trans (by simp)))

end HermitianDatum
