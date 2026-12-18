import Lib.Chevalley.Torus.Rational
import Lib.Chevalley.Witt.Lang

/-!
# The maximal tori are dense

This file proves that the conjugates of a maximal torus are dense in a complex adjoint group, in the
form of a polynomial path. Let `H` be a Chevalley lattice (a split semisimple Lie algebra `𝔤` over
`ℤ` with a Chevalley basis) of rank `l`. Let `G` be its adjoint group (`identityComponent`), `T` the
split maximal torus and `𝔥` the Cartan subalgebra, the weight space of `0`. The *discriminant* of
`x ∈ 𝔤` is the coefficient of `X ^ l` in the characteristic polynomial of `ad x`. Over `ℂ` a vector
of nonzero discriminant is conjugate to a regular element of `𝔥`, one whose centraliser is `𝔥`
(`exists_mulVec_eq_of_discriminant_ne_zero`), so an element of `G` that fixes it lies in a conjugate
of `T` (`exists_conj_mem_torus_of_discriminant_ne_zero`).

Main result (`exists_path_eventually_conj_mem_torus`): each point of `G(ℂ)` is the value at `1` of a
polynomial path `γ` all but finitely many of whose values lie in conjugates of `T`. The path starts
at `t = exp (ad h)` for a regular `h ∈ 𝔥`. If `f` is a polynomial with `f(t) = ad h`, the projection
of `f(γ)` to `𝔤` for the trace form is fixed by `γ` and starts at `h`, so its discriminant has
finitely many zeros. `New.Period.ToralLift.SmallTorus` uses this to find maximal tori over `ℚ_p`.

Reference: Borel, Linear Algebraic Groups, 1991, §12; Bourbaki, Lie Groups and Lie Algebras, ch.
VII.
-/

open Matrix Polynomial

noncomputable section

/-- Let `γ` be an invertible matrix over `ℂ[X]` and `f` a polynomial. The value of `f(γ)` at `s` is
`f(γ(s))`. -/
theorem Matrix.GeneralLinearGroup.map_evalRingHom_aeval {n} (γ : GL (Fin n) ℂ[X]) (f : ℂ[X]) (s) :
    (f.aeval γ.1).map (evalRingHom s) = f.aeval (γ.map (evalRingHom s)).1 :=
  (f.aeval_algHom_apply (aeval s).mapMatrix γ.1).symm

namespace ChevalleyLattice

variable {n : ℕ} {H : ChevalleyLattice n} {R : Type} [CommRing R] {g : GL (Fin n) ℂ}
  {x : Fin n → ℂ}

variable (H) in
/-- The discriminant of a vector `x`: the coefficient of `X ^ l`, `l` the rank, in the
characteristic polynomial of `ad x`. On the Cartan subalgebra it is the product of the roots, up to
sign. Over `ℂ` it is nonzero exactly at the regular semisimple vectors. -/
def discriminant (x : Fin n → R) : R := (H.ad R x).charpoly.coeff H.rank

/-- The discriminant commutes with a change of the ring of coefficients. -/
theorem map_discriminant {S : Type} [CommRing S] (f : R →+* S) (x : Fin n → R) :
    f (H.discriminant x) = H.discriminant (f ∘ x) := by
  simp [discriminant, ← H.map_ad, charpoly_map]

/-- The discriminant is invariant under automorphisms. -/
theorem discriminant_mulVec {ϱ : GL (Fin n) R} (hϱ : ϱ ∈ H.autGroup R) (x : Fin n → R) :
    H.discriminant (ϱ.1 *ᵥ x) = H.discriminant x := by
  rw [discriminant, hϱ.ad_mulVec_eq_conj x ϱ.mul_inv, coe_units_inv, charpoly_units_conj,
    discriminant]

/-- On the standard Cartan subalgebra the discriminant is the product of the `-α(h)` over all roots
`α`. -/
theorem discriminant_eq_prod {h : Fin n → R} (hh : h ∈ H.weightSpace R {0}) :
    H.discriminant h = ∏ i with ¬ H.wt i = 0, -H.ad R h i i := by
  -- The characteristic polynomial is `X ^ l` times the product of the `X - α(h)`.
  rw [discriminant, ← (isDiag_ad hh).diagonal_diag, charpoly_diagonal,
    ← Finset.prod_filter_mul_prod_filter_not _ (H.wt · = 0),
    Finset.prod_eq_pow_card (b := X) (by simp +contextual [ad_eq_diagonal hh, dotProduct]),
    card_wt_eq_zero]
  simp [coeff_X_pow_mul', coeff_zero_prod]

/-- In large characteristic, the discriminant of the sum of the fundamental coweights is a unit. -/
theorem IsLargeCharacteristic.isUnit_discriminant_coweight_one (hR : H.IsLargeCharacteristic R) :
    IsUnit (H.discriminant (H.coweight R 1)) := by
  rw [discriminant_eq_prod (coweight_mem_weightSpace_zero _), IsUnit.prod_iff]
  simpa [ad_coweight] using fun i ↦ hR.isUnit_degree_one

/-- **Regular elements.** A vector of nonzero discriminant is conjugate under `G(ℂ)` to an element
whose centraliser lies in the standard Cartan subalgebra. -/
theorem exists_mulVec_eq_of_discriminant_ne_zero (ne : H.discriminant x ≠ 0) :
    ∃ ϱ ∈ H.identityComponent ℂ, ∃ h, H.kerAd h ≤ H.weightSpace ℂ {0} ∧ ϱ.1 *ᵥ h = x := by
  -- Let `x = s + e` be the Jordan decomposition, and let `g 𝔥` commute with `s`. We show that
  -- `g 𝔥` is the generalised kernel `W` of `ad x`, which contains the centraliser of `x`.
  obtain ⟨s, e, eq, semisimple, ⟨N, nilpotent⟩, -, commute⟩ :=
    H.isKilling.exists_eq_isSemisimple_add_isNilpotent x
  obtain ⟨g, hg, kills : ∀ h ∈ H.weightSpace ℂ {0}, ⁅s, g.1 *ᵥ h⁆ = 0⟩ :=
    exists_lie_mulVec_eq_zero_of_isSemisimple semisimple
  replace hg : g ∈ H.identityComponent ℂ := H.elementaryGroup_le_identityComponent hg
  let W := Module.End.maxGenEigenspace (H.ad ℂ x).toLin' 0
  let V := W.comap g.toLin.toLinearEquiv.1
  -- As `ad e` commutes with `ad x` and is nilpotent, a power of `ad x` is a multiple of `ad s`.
  have both : Commute (H.ad ℂ x) (H.ad ℂ e) := (H.commute_ad_of_lie_eq_zero commute).symm
  obtain ⟨E, factor⟩ : ∃ E, E * H.ad ℂ s = H.ad ℂ x ^ N :=
    ⟨_, by simpa [nilpotent, eq] using both.geom_sum₂_mul N⟩
  have le : H.weightSpace ℂ {0} ≤ V := fun h hh ↦ (Module.End.mem_maxGenEigenspace ..).2
    ⟨N, by simp [← toLin'_pow, ← factor, kills h hh, -mulVec_mulVec]⟩
  -- As the discriminant is not zero, `V = g⁻¹ W` is no larger than `𝔥`.
  have rank := calc Module.finrank ℂ V
    _ = Module.finrank ℂ W := (g.toLin.toLinearEquiv.ofSubmodule' W).finrank_eq
    _ = (H.ad ℂ x).charpoly.natTrailingDegree := by
      rw [LinearMap.finrank_maxGenEigenspace_zero_eq, charpoly_toLin']
    _ ≤ H.rank := natTrailingDegree_le_of_ne_zero ne
    _ = Module.finrank ℂ (H.weightSpace ℂ {0}) := by
      simp [finrank_weightSpace, Fintype.card_subtype, card_wt_eq_zero]
  have cartan : H.weightSpace ℂ {0} = V := Submodule.eq_of_le_of_finrank_le le rank
  -- If `x = g h` and `y` commutes with `h`, then `ad x` kills `g y`.
  obtain ⟨h, rfl⟩ : ∃ h, g.1 *ᵥ h = x := ⟨_, g.mulVec_inv_mulVec x⟩
  refine ⟨g, hg, h, fun y (commute : ⁅h, y⁆ = 0) ↦ cartan.ge ?_, rfl⟩
  exact (Module.End.mem_maxGenEigenspace ..).2
    ⟨1, by simp [← hg.1.mulVec_lie, commute, -mulVec_mulVec]⟩

/-- An element of `G(ℂ)` that fixes a vector of nonzero discriminant lies in a conjugate of the
torus. -/
theorem exists_conj_mem_torus_of_discriminant_ne_zero (hg : g ∈ H.identityComponent ℂ)
    (ne : H.discriminant x ≠ 0) (fixed : g.1 *ᵥ x = x) :
    ∃ ϱ ∈ H.identityComponent ℂ, ϱ⁻¹ * g * ϱ ∈ H.torus ℂ := by
  obtain ⟨ϱ, hϱ, h, regular, rfl⟩ := exists_mulVec_eq_of_discriminant_ne_zero ne
  exact ⟨ϱ, hϱ, conj_mem_torus_of_mulVec_eq hϱ hg regular fixed⟩

/-- **The maximal tori are dense.** Every `g ∈ G(ℂ)` is the value at `1` of a polynomial path `γ`
all of whose values, with finitely many exceptions, lie in conjugates of the torus. -/
theorem exists_path_eventually_conj_mem_torus (hg : g ∈ H.identityComponent ℂ) :
    ∃ γ : GL (Fin n) ℂ[X], γ.map (evalRingHom 1) = g ∧ ∀ᶠ s in .cofinite,
      ∃ ϱ ∈ H.identityComponent ℂ, ϱ⁻¹ * γ.map (evalRingHom s) * ϱ ∈ H.torus ℂ := by
  -- Join `t = exp (ad h)` to `g`, where `h` is the sum of the fundamental coweights. The group
  -- `G(ℂ)` is generated by the elementary group and the torus, and the torus is elementary.
  let h := H.coweight ℂ 1
  let t := H.cocharacter 1 (.mk0 _ (Complex.exp_ne_zero 1))
  have ht : t ∈ H.identityComponent ℂ := cocharacter_mem_classStabilizer
  have elementary : g * t⁻¹ ∈ H.elementaryGroup (H.weightSpace ℂ .univ) := by
    simpa using sup_le le_rfl H.torus_le_elementaryGroup ((mul_mem hg (inv_mem ht)).2 ℂ (.id ℂ))
  obtain ⟨B, hB, start, stop⟩ := exists_polynomial_path_of_mem_elementaryGroup elementary
  let γ := B * t.map C
  have hγ : γ ∈ H.identityComponent _ :=
    mul_mem (H.elementaryGroup_le_identityComponent hB) (map_mem_identityComponent C ht)
  -- The eigenvalues of `ad h` are the logarithms of those of `t`. So `ad h = f(t)`, by
  -- interpolation.
  have log : t.1.applyFun (Real.log ‖·‖) = H.ad ℂ h := by
    simpa [t, h, val_cocharacter, ad_coweight, conjDiagonal_apply, Function.comp_def,
      Complex.norm_exp] using
      applyFun_conjDiagonal 1 (Complex.exp 1 ^ H.degree 1 ·) (Real.log ‖·‖)
  obtain ⟨f, f_eq⟩ : ∃ f : ℂ[X], f.aeval t.1 = H.ad ℂ h := ⟨_, log⟩
  -- The path commutes with `f(γ)`, so fixes its projection `y` to the Lie algebra.
  have good : H.IsLargeCharacteristic ℂ := H.isLargeCharacteristic_of_charZero
  have perfect := (good.map C).isUnit_killing
  let y := H.killingProj _ (f.aeval γ.1)
  have fixed : y = γ.1 *ᵥ y :=
    hγ.1.killingProj_eq_mulVec perfect (aeval_intertwine rfl f)
  -- At `0` it is `h`, where no root vanishes. So it is regular at almost all `s`.
  have origin : evalRingHom 0 ∘ y = h := by
    rw [H.comp_killingProj perfect, γ.map_evalRingHom_aeval]
    simp [γ, start, f_eq, H.killingProj_ad good.isUnit_killing]
  have regular : H.discriminant y ≠ 0 := by
    apply ne_zero_of_map (f := evalRingHom 0)
    rw [map_discriminant, origin]
    exact good.isUnit_discriminant_coweight_one.ne_zero
  refine ⟨γ, by simp [γ, stop], (eventually_eval_ne_zero_cofinite regular).mono fun s ne ↦ ?_⟩
  -- There `γ(s)` fixes the regular vector `y(s)`.
  refine exists_conj_mem_torus_of_discriminant_ne_zero (x := evalRingHom s ∘ y)
    (map_mem_identityComponent _ hγ) (by rwa [← map_discriminant]) ?_
  exact ((congrArg _ fixed).trans (RingHom.comp_mulVec ..)).symm

end ChevalleyLattice
