import Lib.Modular.Forms.Arithmetic
import Lib.Modular.Functions.InvariantDerivative

/-!
# Modular functions over a valuation ring

This file defines the modular functions that are integral over a valuation ring `O ⊆ ℂ`, and shows
that they can be divided by powers of `j - z`. A *modular function of level `N` over `O`*
(`modularFunctions`) is a holomorphic function on the upper half plane, invariant under `Γ(N)`,
whose `q`-expansions at all cusps are Laurent series with coefficients in `O`. It is defined as the
member `f 1` of the family `f g` of its translates under `SL(2, ℤ)`, which is indexed by
`g ∈ SL(2, ℤ / N)` and is a vector-valued form of weight zero (`forms`).

Such a function has its value in `O` at each point where the modular invariant `j` does
(`apply_mem_of_mem_modularFunctions`). If `z ∈ O` and its quotient by a power of `j - z` is
holomorphic, then the quotient is again a modular function over `O`
(`mem_modularFunctions_of_mul_pow_mem`), because the expansion of `j - z` has leading coefficient
`1`. `Lib.Modular.Functions.LocalIntersection` uses this to remove the zeros of a function.
-/

open UpperHalfPlane LaurentSeries CongruenceSubgroup SetLike
open ModularGroup (sl_moeb)
open scoped MatrixGroups Manifold

namespace Modular

variable {N : ℕ} {O : ValuationSubring ℂ} {h : ℍ → ℂ} {τ : ℍ}

variable (N O) in
/-- The `O`-algebra of the modular functions of level `N` over the valuation ring `O`. A function on
`Y(N)` is the member `f 1` of the family `f g`, `g ∈ SL(2, ℤ / N)`, of its translates, a form of
weight zero. It is over `O` if the `q`-expansions of all `f g`, its expansions at the cusps, have
their coefficients in `O`. Poles are allowed only at the cusps. -/
noncomputable def modularFunctions : Subalgebra O (ℍ → ℂ) where
  carrier := {h | ∃ f ∈ forms N SL(2, ZMod N) 0,
    (∀ g, (f g).series ∈ coeffSubring O.toSubring) ∧ f 1 = h}
  add_mem' := by
    rintro _ _ ⟨f, form, mem, rfl⟩ ⟨f', form', mem', rfl⟩
    exact ⟨f + f', add_mem form form', fun g => add_mem (mem g) (mem' g), rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, form, mem, rfl⟩ ⟨f', form', mem', rfl⟩
    exact ⟨f * f', by simpa using mul_mem_graded form form',
      fun g => mul_mem (mem g) (mem' g), rfl⟩
  algebraMap_mem' c := ⟨_, algebraMap_mem_graded _ c.1,
    by simpa using single_mem_coeffSubring (S := O.toSubring) 0 c.2, rfl⟩

/-- A modular function over `O` is holomorphic. -/
theorem modularFunctions.holo [NeZero N] (h : modularFunctions N O) : MDiff h.1 := by
  obtain ⟨-, f, -, -, rfl⟩ := h
  exact (f 1).mdifferentiable

section

variable (hh : h ∈ modularFunctions N O)
include hh

/-- A modular function of level `N` is invariant under `Γ(N)`. -/
theorem apply_smul_of_mem_modularFunctions {γ : SL(2, ℤ)} (hγ : γ ∈ Γ(N)) (τ : ℍ) :
    h (γ • τ) = h τ := by
  obtain ⟨f, form, -, rfl⟩ := hh
  simpa [Gamma_mem'.1 hγ] using form γ 1 τ

/-- If `N ∣ M`, a modular function of level `N` over `O` is one of level `M`. -/
theorem mem_modularFunctions_of_dvd {M : ℕ} [NeZero M] (dvd : N ∣ M) :
    h ∈ modularFunctions M O := by
  -- Expand the translates at level `M = N d`, and reduce the indices modulo `N`.
  obtain ⟨f, form, mem, rfl⟩ := hh
  let π := Matrix.SpecialLinearGroup.map (n := Fin 2) (ZMod.castHom dvd (ZMod N))
  have reduces (γ : SL(2, ℤ)) : π γ = γ := Subtype.ext (mapMatrix_reduce dvd γ)
  obtain ⟨d, rfl⟩ := dvd
  have := NeZero.mk (right_ne_zero_of_mul (NeZero.ne (N * d)))
  -- The member `F g` is the function `f (π g)`, with `q ^ d` substituted for `q` in its series.
  let F (g) :=
    ((hasQExpansion_substXPow_iff (n := d) rfl).2 (f (π g)).hasQExpansion).toQSeriesFunction
  exact ⟨F, fun γ g => by simpa [F, reduces] using form γ (π g),
    fun _ => substXPow_mem_coeffSubring d (mem _), by simp [F]⟩

variable [NeZero N]

/-- A modular function over `O` takes a value in `O` at every point where `j` does. -/
theorem apply_mem_of_mem_modularFunctions (hj : jInvariant τ ∈ O) : h τ ∈ O := by
  obtain ⟨f, form, mem, rfl⟩ := hh
  exact apply_mem_of_mem_forms form mem hj 1

/-- If `1 / N ∈ O`, the invariant derivative `∂ = (E₄ E₆ / Δ) q d/dq` maps the ring of the modular
functions of level `N` over `O` to itself. -/
theorem invariantDeriv_mem_modularFunctions (hN : (1 / N : ℂ) ∈ O) :
    invariantDeriv h ∈ modularFunctions N O := by
  obtain ⟨f, form, mem, rfl⟩ := hh
  refine ⟨_, invariantDeriv_mem_forms form, fun g => ?_, (f 1).coe_invariantDeriv⟩
  simpa using smul_invariantDeriv_mem_coeffSubring (mem g) hN

end

variable [NeZero N]

/-- If `h` is holomorphic, `z ∈ O` and the product `h · (j - z) ^ m` is a modular function over `O`,
then so is `h`. -/
theorem mem_modularFunctions_of_mul_pow_mem {z : ℂ} {m : ℕ} (hz : z ∈ O) (hh : MDiff h)
    (mem : h * (fun τ => jInvariant τ - z) ^ m ∈ modularFunctions N O) :
    h ∈ modularFunctions N O := by
  -- The expansion of `J = (j - z) ^ m` has leading coefficient `1`, so the inverse series also has
  -- its coefficients in `O`.
  let J := (jFunction N - algebraMap ℂ _ z) ^ m
  have monic : StartsWith J.series (m * -N) 1 := by
    simpa [J] using (startsWith_jFunction_sub N z).pow m
  have ne := monic.ne_zero one_ne_zero
  have J_mem : J.series ∈ coeffSubring O.toSubring := by
    simpa [J] using! pow_mem
      (sub_mem (levelOneMonomial_mem_coeffSubring O.toSubring) (single_mem_coeffSubring 0 hz)) m
  have inv_mem : J.series ^ (-1 : ℤ) ∈ coeffSubring O.toSubring :=
    monic.zpow_mem_coeffSubring J_mem (-1)
  -- As `J` is invariant, it divides each translate `f g` of `h J`. The quotients `K g` are the
  -- translates of `h`.
  obtain ⟨f, form, f_mem, first⟩ := mem
  replace first : f 1 = h * J := by simpa [J] using! first
  have invariant (γ : SL(2, ℤ)) (τ) : J (γ • τ) = J τ := by
    simp [J, jInvariant_smul, -sl_moeb]
  have dvd (g) : J ∣ f g := by
    obtain ⟨γ, hγ⟩ := exists_coe_eq g⁻¹
    refine (f g).dvd_of_coe_eq_mul (hh.comp_smul γ) ne (funext fun τ => ?_)
    simpa [hγ, first, invariant, -sl_moeb] using (form γ g τ).symm
  choose K f_eq using fun g => exists_eq_mul_left_of_dvd (dvd g)
  have law (γ : SL(2, ℤ)) (g) : (fun τ => K (γ * g) (γ • τ)) = K g :=
    J.hasQExpansion.mul_right_cancel ne ((K _).mdifferentiable.comp_smul γ) (K g).mdifferentiable <|
      funext fun τ => by simpa [f_eq, invariant, -sl_moeb] using form γ g τ
  refine ⟨K, mem_forms_zero.2 fun γ g => congrFun (law γ g), fun g => ?_,
    J.hasQExpansion.mul_right_cancel ne (K 1).mdifferentiable hh (by simpa [f_eq] using first)⟩
  simpa [f_eq, ne] using mul_mem (f_mem g) inv_mem

/-- An arithmetic modular function, that is, a modular function over `ℤ` on the canonical model of
`Y(N)`, is a family of functions `f g` on `ℍ` indexed by matrices `g` modulo `N`. The function `f 1`
is a modular function over every valuation ring `O`. -/
theorem IsArithmeticForm.mem_modularFunctions {f : MatMod N → QSeriesFunction N}
    (hf : IsArithmeticForm 0 f) : ⇑(f 1) ∈ modularFunctions N O :=
  ⟨_, hf.coe_mem_forms, fun g => hf.mem_coeffSubring_valuationSubring O g, rfl⟩

end Modular
