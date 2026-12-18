import Lib.CommAlg.Complete.Lifting
import Lib.Derivation.Taylor
import Lib.Padic.Ring.Dense

/-!
# Rings with étale coordinates and their Taylor expansions

This file proves Taylor's theorem for a ring with étale coordinates. A *point* of a ring `R` is a
homomorphism `x : R → A`. An `EtaleChart dim R` consists of `dim` coordinates in `R` that make it
formally étale over the polynomial ring over `ℤ`. So a point lifts along a surjection with complete
source, and a lift is determined by its coordinates.

Adding indeterminates to the coordinates gives the Taylor expansion `R → A⟦X⟧` at `x`
(`EtaleChart.taylor`). Then, over an `I`-adically complete ring, every point congruent to `x` modulo
`I` is obtained from it by substituting elements of `I` for `X`
(`EtaleChart.exists_comp_taylor_eq`), since both points have the same coordinates.
`Lib.Padic.Display.Connection` studies flat connections over such rings, and
`New.Period.IntegralModel.EtaleTower` uses them for integral models of modular varieties.
-/

open MvPowerSeries

noncomputable section

variable (dim : ℕ) (R : Type) [CommRing R]

/-- A system of `dim` étale coordinates on the ring `R`. The simplest example is
`ℤ[X_1, …, X_dim]` with the coordinates `X_i`. -/
structure EtaleChart where
  /-- The coordinates. -/
  coord : Fin dim → R
  /-- The ring `R` is formally étale over the polynomial ring over `ℤ` in the coordinates. -/
  formallyEtale : (MvPolynomial.eval₂Hom (Int.castRingHom R) coord).FormallyEtale

namespace EtaleChart

variable {dim R} (a : EtaleChart dim R) {A B : Type} [CommRing A] [CommRing B] (x : R →+* A)

/-! ### Lifts of points -/

include a in
/-- A point lifts along a surjection whose source is complete for the kernel. -/
theorem exists_lift {π : B →+* A} (surjective : Function.Surjective π)
    [IsAdicComplete (RingHom.ker π) B] : ∃ y : R →+* B, π.comp y = x := by
  choose τ coords using fun i ↦ surjective (x (a.coord i))
  obtain ⟨y, -, lifts⟩ := a.formallyEtale.formallySmooth.exists_lift_of_isAdicComplete
    surjective (MvPolynomial.eval₂Hom (Int.castRingHom B) τ) x (by ext <;> simp [coords])
  exact ⟨y, lifts⟩

variable {x} in
/-- If `A` is `I`-adically separated, two points that are congruent modulo `I` and have the same
coordinates are equal. -/
theorem eq_of_eqModIdeal {I : Ideal A} [IsHausdorff I A] {x' : R →+* A}
    (near : RingHom.EqModIdeal I x x') (coords : ∀ i, x' (a.coord i) = x (a.coord i)) : x' = x :=
  a.formallyEtale.formallyUnramified.ext_of_isHausdorff (by ext <;> simp [coords]) near

/-! ### The Taylor expansion -/

/-- There is a ring homomorphism `R → R⟦X⟧` that sends each `f` to a series with constant term `f`,
and the `i`-th coordinate `t_i` to `t_i + X_i`. -/
theorem exists_taylor : ∃ τ : R →ₐ[ℤ] MvPowerSeries (Fin dim) R,
    (∀ i, τ (a.coord i) = C (a.coord i) + X i) ∧ ∀ f, constantCoeff (τ f) = f :=
  a.formallyEtale.formallySmooth.exists_taylor_expansion (.id ℤ R)

/-- The Taylor expansion at the point `x : R → A`: the ring homomorphism `f ↦ f(x + X)` to `A⟦X⟧`.
Its constant term is `x`, and it sends the `i`-th coordinate `t_i` to `x(t_i) + X_i`. -/
def taylor : R →+* MvPowerSeries (Fin dim) A := (map x).comp a.exists_taylor.choose

@[simp] theorem taylor_coord (i : Fin dim) : a.taylor x (a.coord i) = C (x (a.coord i)) + X i := by
  simp [taylor, a.exists_taylor.choose_spec.1]

@[simp] theorem constantCoeff_taylor (f : R) : constantCoeff (a.taylor x f) = x f :=
  congr(x $(a.exists_taylor.choose_spec.2 f))

theorem map_comp_taylor (j : A →+* B) : (map j).comp (a.taylor x) = a.taylor (j.comp x) := by
  simp [taylor, ← RingHom.comp_assoc, map_comp]

variable {x} in
/-- Let `u : A⟦X⟧ → B` extend `j : A → B` and send the variables into `I`. Then the composite of the
Taylor expansion at `x` with `u` is a point congruent to `j ∘ x` modulo `I`. -/
theorem eqModIdeal_comp_taylor {I : Ideal B} {j : A →+* B} {u : MvPowerSeries (Fin dim) A →+* B}
    (u_C : u.comp C = j) (u_X : ∀ i, u (X i) ∈ I) :
    RingHom.EqModIdeal I (j.comp x) (u.comp (a.taylor x)) := fun f ↦ by
  simpa using eqModIdeal_comp_constantCoeff u_C u_X (a.taylor x f)

variable {x} in
/-- **Taylor's theorem.** Let `j : A → B`, and let `B` be `I`-adically complete. A point `z`
congruent to `j ∘ x` modulo `I` is the composite of the Taylor expansion at `x` with a map
`u : A⟦X⟧ → B` that extends `j` and sends the variables into `I`. -/
theorem exists_comp_taylor_eq {I : Ideal B} [IsAdicComplete I B] {j : A →+* B} {z}
    (near : RingHom.EqModIdeal I (j.comp x) z) :
    ∃ u : MvPowerSeries (Fin dim) A →+* B,
      u.comp C = j ∧ (∀ i, u (X i) ∈ I) ∧ u.comp (a.taylor x) = z := by
  -- Substitute the difference `z(t_i) - j(x(t_i)) ∈ I` of the coordinates for `X i`.
  obtain ⟨u, ⟨u_C, u_X : ∀ i, u (X i) = z (a.coord i) - j (x (a.coord i))⟩, -⟩ :=
    existsUnique_eval (I := I) j fun i ↦ near (a.coord i)
  have mem (i) : u (X i) ∈ I := u_X i ▸ near (a.coord i)
  -- The new point is congruent to `j ∘ x`, so to `z`, and it has the coordinates of `z`.
  have coords (i) : u (a.taylor x (a.coord i)) = z (a.coord i) := by
    simp [u_X, ← u.comp_apply C, u_C]
  exact ⟨u, u_C, mem,
    a.eq_of_eqModIdeal (near.symm.trans (a.eqModIdeal_comp_taylor u_C mem)) coords⟩

variable {x} in
/-- **Taylor's formula.** Let `x` be a point with values in a `ℚ`-algebra `A`, and let the commuting
derivations `D k` of `A` act on its coordinates as the partial derivatives. Then the Taylor
expansion at `x` takes `f` to the series `∑ D ^ α (x f) X ^ α / α!`. -/
theorem taylorHom_comp [Algebra ℚ A] {K : Type} [CommRing K] [Algebra K A]
    {D : Fin dim → Derivation K A A} (comm : Derivation.IsCommuting D)
    (dual : ∀ k l, D k (x (a.coord l)) = if k = l then 1 else 0) :
    (comm.taylorHom (.id K A)).toRingHom.comp x = a.taylor x :=
  -- Both maps are points with the same constant term and the same coordinates.
  a.eq_of_eqModIdeal (I := idealOfVars _ A) (fun f ↦ by simp [Derivation.constantCoeff_taylor])
    fun j ↦ (comm.taylor_eq_C_add_X _ (dual · j)).trans (a.taylor_coord x j).symm

end EtaleChart
