import Lib.BDivisor.Basic

/-!
# The lattice of b-divisors

This file proves that the b-divisors of a field extension `K / k` form a lattice. A b-divisor is a
`ℚ`-Cartier divisor on some model, given by its coefficients at the real valuations; an example is
the divisor of poles `(x) : v ↦ log max(1, |xᵢ|ᵥ)` of finitely many functions.

A multiple of each b-divisor is a difference of two divisors of poles
(`exists_nsmul_eq_poleDivisor_sub`). So the pointwise maximum of two b-divisors is a b-divisor, and
each b-divisor is at most a divisor of poles (`exists_le_poleDivisor`). The files on volumes and
duality use these facts throughout.

Reference: Boucksom, Favre, Jonsson, Differentiability of volumes of divisors, 2006, Def 1.6, Prop
1.7; Boucksom, de Fernex, Favre, The volume of an isolated singularity, 2010, Prop 2.15.
-/

open Finset Module

namespace FunctionField.CartierBDivisor

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
  {D D' : CartierBDivisor k K} {α β : Type*} [Fintype α] [Fintype β]
  {x : α → K} {y : β → K}

/-- If some product `x a * y b` is `1`, then the sum of the hyperplane divisors of `x` and `y` is
the divisor of poles of a finite family `z`; the proof takes the family of all the products. -/
theorem exists_poleDivisor_eq_add_of_mul_eq_one {a : α} {b : β} (one : x a * y b = 1) :
    ∃ (l : ℕ) (z : Fin l → K), poleDivisor k z = hyperplaneDivisor k x + hyperplaneDivisor k y := by
  refine ⟨_, segreProduct x y ∘ (Fintype.equivFin _).symm, ?_⟩
  rw [← hyperplaneDivisor_segreProduct (Function.ne_iff.2 ⟨a, left_ne_zero_of_mul_eq_one one⟩)
    (Function.ne_iff.2 ⟨b, right_ne_zero_of_mul_eq_one one⟩)]
  exact hyperplaneDivisor_congr (by simpa [Option.range_elim] using ⟨a, b, one⟩)

open Pointwise in
variable (D) in
/-- A positive multiple of each b-divisor is a difference of two divisors of poles. -/
theorem exists_nsmul_eq_poleDivisor_sub : ∃ m > (0 : ℕ), ∃ (a b : ℕ) (w : Fin a → K)
    (x : Fin b → K), m • D = poleDivisor k w - poleDivisor k x := by
  -- A sum of two divisors of poles is a divisor of poles, so their differences form a group `G`.
  let P := {E | ∃ (l : ℕ) (z : Fin l → K), poleDivisor k z = E}
  have sum {E E'} : E ∈ P → E' ∈ P → E + E' ∈ P := by
    rintro ⟨_, y, rfl⟩ ⟨_, y', rfl⟩
    exact exists_poleDivisor_eq_add_of_mul_eq_one (a := none) (b := none) (mul_one 1)
  let G : AddSubgroup (CartierBDivisor k K) :=
    .ofSub (P - P) (by simpa using ⟨_, 0, ![], rfl⟩) <| by
    rintro _ ⟨A, hA, B, hB, rfl⟩ _ ⟨A', hA', B', hB', rfl⟩
    exact ⟨A + B', sum hA hB', B + A', sum hB hA', by module⟩
  -- It contains the hyperplane divisor of each `x`, whose sum with the poles of `1 / x a` is a
  -- divisor of poles.
  have hyperplane (x : Σ l, Fin l → K) : hyperplaneDivisor k x.2 ∈ G := by
    obtain zero | ⟨a, ha⟩ := (eq_or_ne x.2 0).imp_right Function.ne_iff.1
    · simp [zero]
    have mem : hyperplaneDivisor k x.2 + poleDivisor k ![(x.2 a)⁻¹] ∈ P :=
      exists_poleDivisor_eq_add_of_mul_eq_one (a := a) (b := some 0) (mul_inv_cancel₀ ha)
    exact ⟨_, mem, _, ⟨_, _, rfl⟩, add_sub_cancel_right ..⟩
  -- Clear denominators: some `m D` is an integral combination of hyperplane divisors.
  obtain ⟨⟨m, hm : 0 < m⟩, integral⟩ :=
    multiple_mem_span_of_mem_localization_span (.pos ℤ) ℚ _ D D.mem_span_hyperplaneDivisor
  obtain ⟨_, ⟨_, w, rfl⟩, _, ⟨_, x, rfl⟩, eq⟩ : m • D ∈ G.toIntSubmodule :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hyperplane) integral
  lift m to ℕ using hm.le
  exact ⟨m, mod_cast hm, _, _, w, x, mod_cast eq.symm⟩

/-- The union of two families gives the pointwise maximum of their divisors of poles. -/
theorem poleDivisor_sumElim_apply (v : RealValuation k K) :
    poleDivisor k (Sum.elim x y) v = max (poleDivisor k x v) (poleDivisor k y v) := by
  -- Either side is at most `c` if and only if `c ≥ 0` and `x`, `y` have values at most `exp c`.
  refine eq_of_forall_ge_iff fun c ↦ ?_
  simp [poleDivisor_apply_le_iff, ← and_and_left]

variable (D D') in
/-- The pointwise maximum of two b-divisors is a b-divisor. -/
theorem sup_mem_cartierBDivisors : ⇑D ⊔ ⇑D' ∈ cartierBDivisors k K := by
  -- Write `m (D - D') = (w) - (x)`. The maximum `M` of `(w)` and `(x)` is a divisor of poles.
  obtain ⟨m, hm, _, _, w, x, eq⟩ := (D - D').exists_nsmul_eq_poleDivisor_sub
  let M := poleDivisor k (Sum.elim w x)
  -- As `M - (x) = max (m (D - D'), 0)`, the maximum of `D` and `D'` is `D' + (M - (x)) / m`.
  let E := D' + (m : ℚ)⁻¹ • (M - poleDivisor k x)
  suffices ⇑D ⊔ ⇑D' = E from this ▸ E.2
  ext v
  simp [E, M, poleDivisor_sumElim_apply, eq_add_of_sub_eq eq.symm, ← max_sub_sub_right,
    mul_max_of_nonneg, hm.ne', ← max_add_add_left]

noncomputable instance :
    Max (CartierBDivisor k K) := ⟨fun D D' ↦ ⟨_, sup_mem_cartierBDivisors D D'⟩⟩

noncomputable instance : Min (CartierBDivisor k K) := ⟨fun D D' ↦ -(-D ⊔ -D')⟩

@[simp] theorem sup_apply (v) : (D ⊔ D') v = max (D v) (D' v) := rfl

@[simp] theorem inf_apply (v) : (D ⊓ D') v = min (D v) (D' v) :=
  show -max (-D v) (-D' v) = _ by rw [max_neg_neg, neg_neg]

/-- The b-divisors form a lattice, under the pointwise maximum and minimum. -/
noncomputable instance : Lattice (CartierBDivisor k K) :=
  DFunLike.coe_injective.lattice _ .rfl .rfl (fun _ _ ↦ rfl) fun _ _ ↦ funext inf_apply

@[simp] theorem abs_apply (v) : |D| v = |D v| := rfl

@[simp] theorem negPart_apply (v) : D⁻ v = (D v)⁻ := rfl

/-- Every b-divisor is at most the divisor of poles of some finite family of functions. -/
theorem exists_le_poleDivisor (D : CartierBDivisor k K) :
    ∃ (l : ℕ) (y : Fin l → K), D ≤ poleDivisor k y := by
  obtain ⟨m, hm, l, _, w, x, eq⟩ := D.exists_nsmul_eq_poleDivisor_sub
  have le : m • D ≤ m • poleDivisor k w := by
    grw [eq, sub_le_self _ poleDivisor_nonneg, ← le_self_nsmul poleDivisor_nonneg hm.ne']
  exact ⟨l, w, by simpa [le_def, hm] using le⟩

end FunctionField.CartierBDivisor
