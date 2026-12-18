import Lib.Chevalley.Witt.QuasiSplit
import Lib.NumberField.Place.NormOne
import Lib.Chevalley.Torus.Regular
import Lib.Hermitian.Datum.ExtensionAut

/-!
# The components of `l`-adic vectors of `𝔤 ⊗ F`

`D` is a datum (a Lie algebra `𝔤` over `ℤ` with a hermitian symmetric domain), and `E` its Weil
restriction `𝔤 ⊗ F`, viewed over `ℚ`, for a totally real field `F ⊂ ℂ`. A place `v` (`PadicPlace l`)
is an isomorphism `ℂ ≃ ℂ_l`; it embeds `ℚ_l` in `ℂ`, and so `𝔤 ⊗ F ⊗ ℚ_l` in `∏ 𝔤_ℂ`, the product
over the embeddings of `F`. For an automorphism `φ` of `ℂ`, the *component* `(v, φ)` of a vector is
its image in the factor for `φ|F` (`E.component v.ofPadic φ`). It is the part of the vector in the
completion of `F` at the place `z ↦ |φ z|_v` (`v.twist φ`). For `F` quadratic, the two factors
belong to the two places over `l` if `l` splits; if `l` is inert, they carry conjugate vectors and
belong to one place. Norms are largest absolute values of entries.

A vector with an integral component at each place of `F` is integral
(`norm_le_one_of_forall_place`). By Galois descent, a vector over one completion of a subfield of
`F` extends by zero to an `l`-adic vector (`exists_component_eq`). The facts are known.
-/

open Matrix Matrix.GeneralLinearGroup

noncomputable section

/-- **Equivariant extension by zero.** If the stabiliser of `x` fixes `e`, there is an equivariant
map that takes `x` to `e` and vanishes outside the orbit of `x`. -/
theorem MulAction.exists_equivariant_eq_zero {G X Y : Type*} [Group G] [MulAction G X] [AddMonoid Y]
    [DistribMulAction G Y] {x : X} {e : Y} (fixed : stabilizer G x ≤ stabilizer G e) :
    ∃ A : X → Y, (∀ (g : G) z, A (g • z) = g • A z) ∧ A x = e ∧ ∀ z ∉ orbit G x, A z = 0 := by
  -- The vector `g e` depends only on `g x`.
  have factors : (· • e : G → Y).FactorsThrough (· • x) := fun g h eq ↦ by
    simpa [mul_smul, inv_smul_eq_iff, eq] using @fixed (h⁻¹ * g)
  obtain ⟨A, on, off⟩ : ∃ A : X → Y, (∀ g : G, A (g • x) = g • e) ∧ ∀ z ∉ orbit G x, A z = 0 :=
    ⟨_, factors.extend_apply 0, Function.extend_apply' _ _⟩
  refine ⟨A, fun g z ↦ ?_, by simpa using on 1, off⟩
  obtain ⟨h, rfl⟩ | outside := em (z ∈ orbit G x)
  · simp only [← mul_smul, on]
  · rw [off z outside, off _ (by simpa [← orbit_eq_iff] using outside), smul_zero]

/-! ### Complex places -/

namespace PadicPlace

variable {l : ℕ} [Fact l.Prime] (v : PadicPlace l)

/-- On natural numbers the absolute value of `v` is the `l`-adic norm. -/
theorem abs_natCast (q : ℕ) : v.abs q = ‖(q : ℚ_[l])‖ := by
  rw [← abs_ofPadic (v := v), map_natCast v.ofPadic]

open NumberField nonZeroDivisors in
/-- A number without pole over `l` has `l`-integral coordinates in an integral basis of its
field. -/
theorem norm_equivFun_le_one {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℤ (𝓞 K)) {a : K} (le : ∀ w : PadicPlace l, w.abs a ≤ 1) (j : ι) :
    ‖((b.localizationLocalization ℚ ℤ⁰ K).equivFun a j : ℚ_[l])‖ ≤ 1 := by
  -- Its least denominator `B` clears the denominators of the coordinates, and is prime to `l`.
  obtain ⟨B, -, integral, least⟩ := exists_least_denominator a
  have clears : ((b.localizationLocalization ℚ ℤ⁰ K).equivFun a j).den ∣ B := by
    refine Rat.den_dvd_iff_exists_intCast_eq.2 ⟨b.repr ⟨B • a, integral⟩ j, ?_⟩
    rw [← nsmul_eq_mul, ← Pi.smul_apply, ← map_nsmul]
    exact (b.localizationLocalization_repr_algebraMap ℚ ℤ⁰ K _ j).symm
  refine Padic.norm_rat_le_one fun dvd ↦ ?_
  obtain ⟨v, lt⟩ := least l (dvd.trans clears)
  apply lt.not_ge
  grw [map_mul, le, mul_one, IsNonarchimedean.abs_natCast_le_of_dvd Fact.out (dvd.trans clears)]

end PadicPlace

/-! ### Integral vectors -/

namespace HermitianDatum.WeilRestriction

variable {n : ℕ} {D : HermitianDatum n} (E : D.WeilRestriction) {l : ℕ}
  [Fact l.Prime]

/-- The matrix of the projection to a component has entries that are integral at `v`. -/
theorem matrixNorm_evalAt_le_one (v : PadicPlace l) (ψ : E.F →+* ℂ) :
    v.abs.matrixNorm (E.evalAt ψ) ≤ 1 :=
  -- The entries are conjugates of integers of `F`.
  (AbsoluteValue.matrixNorm_le_iff zero_le_one).2 fun i p ↦ v.abs_le_one_of_isIntegral
    ((E.integralBasis.piFin n p i).isIntegral_coe.map ψ.toIntAlgHom)

/-- **Integrality is local.** An `l`-adic vector `x` of `𝔤 ⊗ F` has integral coordinates, that is,
lies in `𝔤_ℤ ⊗ 𝓞_F ⊗ ℤ_l`, if at each place `v` its first component is integral. -/
theorem norm_le_one_of_forall_place {x : Fin E.lieDim → ℚ_[l]}
    (le : ∀ v : PadicPlace l, v.abs.supNorm (E.component v.ofPadic 1 x) ≤ 1) (p) : ‖x p‖ ≤ 1 := by
  -- Approximate `x` by a rational vector `y`. It is enough that the coordinate `p = (i, j)` of `y`
  -- is integral.
  choose y near using fun p ↦ Padic.rat_dense l (x p) one_pos
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  suffices integral : ‖(y (finProdFinEquiv (i, j)) : ℚ_[l])‖ ≤ 1 by
    grw [← sub_add_cancel (x _) (y _), IsUltrametricDist.norm_add_le_max, near, integral, max_self]
  -- This is a coordinate of a number `a` of `F`. It is enough that `a` has no pole over `l`.
  let a := E.ratBasis.equivFun.symm fun j ↦ y (finProdFinEquiv (i, j))
  suffices no_pole : ∀ w : PadicPlace l, w.abs a ≤ 1 by
    simpa only [a, LinearEquiv.apply_symm_apply] using
      PadicPlace.norm_equivFun_le_one E.integralBasis no_pole j
  intro v
  have error : v.abs.supNorm (E.component v.ofPadic 1 (x - (↑) ∘ y)) ≤ 1 := by
    grw [component_apply, v.abs.supNorm_mulVec_le_of_le (E.matrixNorm_evalAt_le_one v _), one_mul]
    exact (AbsoluteValue.supNorm_le_iff zero_le_one).2 fun p ↦
      (v.abs_ofPadic _).trans_le (near p).le
  calc v.abs a
    _ = v.abs ((E.component v.ofPadic 1 x - E.component v.ofPadic 1 (x - (↑) ∘ y)) i) := by
      simp [a, component_apply, mulVec, dotProduct, sum_evalAt_mul, Rat.smul_def, sub_mul, mul_comm]
    _ ≤ 1 := by grw [v.abs.le_supNorm i, v.abs.supNorm_sub_le_max, error, le, max_self]

/-! ### Extension by zero -/

/-- An automorphism `τ` of `ℂ` carries the component `σ` of a vector to the component `τ σ` of its
conjugate. -/
theorem eval_mul_mulVec (τ σ : ℂ ≃+* ℂ) (x : Fin E.lieDim → ℂ) :
    E.eval (τ * σ) *ᵥ τ ∘ x = τ ∘ (E.eval σ *ᵥ x) :=
  (τ.toRingHom.comp_mulVec (E.eval σ) x).symm

/-- **Galois descent.** Let `A` be a family of vectors of `𝔤_ℂ`, one for each embedding of `F`, that
is permuted by the decomposition group of `w`. Then these are the components at `w` of an `l`-adic
vector of `𝔤 ⊗ F`. -/
theorem exists_evalAt_mulVec_ofPadic_eq {w : PadicPlace l} {A : (E.F →+* ℂ) → Fin n → ℂ}
    (permutes : ∀ τ ∈ w.decompositionGroup, ∀ φ, τ ∘ A φ = A (τ.toRingHom.comp φ)) :
    ∃ b : Fin E.lieDim → ℚ_[l], ∀ φ, E.evalAt φ *ᵥ w.ofPadic ∘ b = A φ := by
  -- The complex vector `x` with these components is fixed by the decomposition group.
  let x := ∑ φ, E.inclAt φ *ᵥ A φ
  have part (φ) : E.evalAt φ *ᵥ x = A φ := E.evalAt_mulVec_sum φ A
  have invariant (τ) (hτ : τ ∈ w.decompositionGroup) : τ ∘ x = x :=
    E.eq_of_eval_mulVec_eq <| (mul_left_surjective τ).forall.2 fun σ ↦ by
      rw [eval_mul_mulVec, part, part, permutes τ hτ]
      rfl
  choose b hb using fun i ↦ w.mem_range_ofPadic fun τ hτ ↦ congrFun (invariant τ hτ) i
  exact ⟨b, (funext hb : w.ofPadic ∘ b = x) ▸ part⟩

/-- **Extension by zero.** The algebra `𝔤 ⊗ F' ⊗ ℚ_l`, for a subfield `F' ⊆ F`, is the product of
the `𝔤 ⊗ F'_w` over the places `w` above `l`. Let `e` be a vector over one completion `F'_w`, that
is, a vector of `𝔤_ℂ` fixed by the part over `F'` of the decomposition group of `w`. Put `e` in that
factor and zero in the others. This gives an `l`-adic vector `b` of `𝔤 ⊗ F`. Its component
`(v, φ)` is `ψ e` for each automorphism `ψ` of `ℂ` that agrees with `φ` on `F'` and has
`|ψ z|_v = |z|_w`, and it is zero if there is no such `ψ`. -/
theorem exists_component_eq {w : PadicPlace l} {F'} (le : F' ≤ E.F) {e : Fin n → ℂ}
    (fixed : ∀ ρ, w.Carries F' w ρ → ρ ∘ e = e) :
    ∃ b,
      (∀ {v : PadicPlace l} {φ ψ : ℂ ≃+* ℂ}, Set.EqOn ψ φ F' →
        (∀ z, v.abs (ψ z) = w.abs z) → E.component v.ofPadic φ b = ψ ∘ e) ∧
      ∀ (v : PadicPlace l) (φ : ℂ ≃+* ℂ), E.component v.ofPadic φ b = 0 ∨
        ∃ ψ : ℂ ≃+* ℂ, Set.EqOn ψ φ F' ∧ ∀ z, v.abs (ψ z) = w.abs z := by
  -- The decomposition group `G` acts on the maps from `F'` to `ℂ`. Let `A` take the restriction of
  -- `ρ ∈ G` to `ρ e`, and the other maps to zero.
  let G := w.decompositionGroup
  obtain ⟨A, permutes, first, zero⟩ := MulAction.exists_equivariant_eq_zero (G := G)
    (x := ((↑) : F' → ℂ)) (e := e) fun ρ hρ ↦
      fixed ρ ⟨fun z hz ↦ congrFun hρ ⟨z, hz⟩, ρ.2⟩
  -- These vectors are the components at `w` of an `l`-adic vector `b`.
  obtain ⟨b, part⟩ := E.exists_evalAt_mulVec_ofPadic_eq (A := fun φ ↦ A fun z ↦ φ ⟨z, le z.2⟩)
    fun τ hτ φ ↦ (permutes ⟨τ, hτ⟩ _).symm
  replace part (σ) : E.component w.ofPadic σ b = A fun z ↦ σ z := part _
  -- If `ψ` carries `w` to `v`, it carries the component `(w, ψ⁻¹ φ)` to the component `(v, φ)`.
  have image {v : PadicPlace l} {ψ : ℂ ≃+* ℂ} (abs_eq : ∀ z, v.abs (ψ z) = w.abs z) (φ) :
      E.component v.ofPadic φ b = ψ ∘ A fun z ↦ (ψ⁻¹ * φ) z := by
    rw [← part, component_apply, component_apply, ← E.eval_mul_mulVec, mul_inv_cancel_left]
    simp [Function.comp_def, v.apply_ofPadic_of_isometry abs_eq]
  refine ⟨b, fun {v φ ψ} agree abs_eq ↦ ?_, fun v φ ↦ or_iff_not_imp_right.2 fun none ↦ ?_⟩
  · -- Here `ψ⁻¹ φ` restricts to the inclusion of `F'`, which `A` takes to `e`.
    have inclusion : (fun z : F' ↦ (ψ⁻¹ * φ) z) = (↑) :=
      funext fun z ↦ ψ.symm_apply_eq.2 (agree z.2).symm
    rw [image abs_eq, inclusion, first]
  · -- Write `|z|_w = |χ z|_v`. If `χ⁻¹ φ` agreed on `F'` with some `ρ ∈ G`, then `ψ = χ ρ` would
    -- serve. So `χ⁻¹ φ` restricts to a map outside the orbit, which `A` takes to zero.
    obtain ⟨χ, rfl⟩ := v.twist_surjective w
    have off : (fun z : F' ↦ (χ⁻¹ * φ) z) ∉ MulAction.orbit G (↑) := by
      rintro ⟨ρ, eq⟩
      have agree : Set.EqOn (χ * ρ : ℂ ≃+* ℂ) φ F' := fun z hz ↦
        χ.eq_symm_apply.1 (congrFun eq ⟨z, hz⟩)
      exact none ⟨χ * ρ, agree, ρ.2⟩
    rw [image (ψ := χ) fun _ ↦ rfl, zero _ off]
    simp

end HermitianDatum.WeilRestriction
