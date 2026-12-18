import Lib.Lie.Automorphism.InnerGroup
import Lib.Chevalley.Building.Apartment
import Lib.Chevalley.Torus.Regular
import Lib.Lie.Norm.Basic
import Lib.Lie.Padic.Group
import Lib.Lie.Root.SplitElement
import Lib.Chevalley.Witt.Lattice
import Lib.Padic.Ramification.TameField
import Lib.Valuation.LinearAlgebra.EigenProjection

/-!
# Maximal tori over `ℚ_p`

This file describes the maximal tori over `ℚ_p` of a split group as conjugates of the split torus.
Let `G` be the split group of the Chevalley lattice `H` of dimension `n`, and `T` its split torus.
The place `v` gives `ℂ` a `p`-adic absolute value, and `K ⊆ ℂ` is the fraction field of the Witt
vectors `W` of its residue field. A frame is an element `ϱ` of `G(ℂ)`; its torus is `ϱ T ϱ⁻¹`. That
torus is defined over `ℚ_p` when `ϱ⁻¹ γ(ϱ)` normalises `T` for all isometries `γ` of `ℂ`
(`IsTorusFrame`), for instance if `ϱ` takes a regular element of the standard Cartan subalgebra to a
vector over `ℚ_p` (`isTorusFrame_of_mulVec_eq`).

If `p` is large and `p ^ B` clears the denominators of `ϱ h`, for the sum `h` of the fundamental
coweights, then the torus has a frame whose denominators, and those of its inverse, divide
`p ^ (n B)` (`exists_isBoundedWithInverse`). So the standard lattice is near the apartment of the
torus: by the Iwasawa decomposition, one meets it after a move by the value of `h` at `p ^ B`. The
file is used in `Lib.Chevalley.Torus.Parahoric` and in `New.Period.ToralLift`.
-/

open Matrix

noncomputable section

variable {n p : ℕ} [Fact p.Prime] (H : ChevalleyLattice n) (v : PadicPlace p)

/-- The Galois cocycle `ϱ⁻¹ γ(ϱ)` of an invertible complex matrix `ϱ`: the matrix of the basis
`γ(ϱ)` in the basis `ϱ`, for an automorphism `γ` of `ℂ`. -/
abbrev Matrix.GeneralLinearGroup.cocycle (ϱ : GL (Fin n) ℂ) (γ : ℂ ≃+* ℂ) : GL (Fin n) ℂ :=
  ϱ⁻¹ * ϱ.map γ.toRingHom

/-- Replacing `ϱ` by `ϱ s` changes its cocycle `c` to the cohomologous cocycle `s⁻¹ c(γ) γ(s)`. -/
theorem Matrix.GeneralLinearGroup.cocycle_mul (ϱ s : GL (Fin n) ℂ) (γ : ℂ ≃+* ℂ) :
    (ϱ * s).cocycle γ = s⁻¹ * ϱ.cocycle γ * s.map γ.toRingHom := by
  simp [cocycle, mul_assoc]

/-- The cocycle identity `c(γ γ') = c(γ) γ(c(γ'))`. -/
theorem Matrix.GeneralLinearGroup.cocycle_apply_mul (ϱ : GL (Fin n) ℂ) (γ γ' : ℂ ≃+* ℂ) :
    ϱ.cocycle (γ * γ') = ϱ.cocycle γ * (ϱ.cocycle γ').map γ.toRingHom := by
  rw [map_mul, map_inv, mul_assoc, mul_inv_cancel_left]
  rfl

/-- If a vector has the coordinates `x` in the basis `ϱ`, its image under `γ` has the coordinates
`c(γ) γ(x)`, where `c` is the cocycle of `ϱ`. -/
theorem Matrix.GeneralLinearGroup.smul_mulVec (ϱ : GL (Fin n) ℂ) (γ : ℂ ≃+* ℂ) (x : Fin n → ℂ) :
    γ • ϱ.1 *ᵥ x = ϱ.1 *ᵥ (ϱ.cocycle γ).1 *ᵥ γ • x := by
  rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel_left]
  exact γ.toRingHom.comp_mulVec ..

/-- The homomorphism that takes an element `b` over `K` to its matrix `ϱ⁻¹ b ϱ` in a frame `ϱ` over
`ℂ`. This matrix lies in `T` if and only if `b` is a point of the torus `ϱ T ϱ⁻¹`, and then its
diagonal entries are the eigenvalues of `b`. -/
abbrev PadicPlace.inFrame (ϱ : GL (Fin n) ℂ) : GL (Fin n) v.WittField →* GL (Fin n) ℂ :=
  .mk' (ϱ⁻¹ * v.toComplexGL · * ϱ) (by simp [mul_assoc])

namespace ChevalleyLattice

/-! ### The torus of a frame -/

/-- A frame of a maximal torus over `ℚ_p`: an element `ϱ` of `G(ℂ)` such that every automorphism of
`ℂ` that preserves the `p`-adic absolute value maps the torus `ϱ T ϱ⁻¹` to itself. The frame `1`
gives the split torus. -/
structure IsTorusFrame (ϱ : GL (Fin n) ℂ) : Prop where
  /-- The frame lies in `G(ℂ)`. -/
  mem : ϱ ∈ H.identityComponent ℂ
  /-- The cocycle of `ϱ` has its values in the normaliser of `T`. -/
  exists_induces : ∀ γ ∈ v.decompositionGroup, ∃ w, H.Induces (ϱ.cocycle γ) w

variable {H v} {b j : GL (Fin n) v.WittField} {ϱ : GL (Fin n) ℂ}

/-- A matrix over `K` lies in `G(K)` if and only if its image over `ℂ` lies in `G(ℂ)`. -/
theorem toComplexGL_mem_identityComponent_iff :
    v.toComplexGL b ∈ H.identityComponent ℂ ↔ b ∈ H.identityComponent v.WittField :=
  H.isLargeCharacteristic_of_charZero.map_mem_identityComponent_iff_of_injective
    v.ofWittField.injective

/-! ### Elements of a torus -/

/-- The diagonal entries of a point of the torus are not zero. -/
theorem apply_ne_zero_of_mem_torus {t : GL (Fin n) ℂ} (ht : t ∈ H.torus ℂ) (i) : t.1 i i ≠ 0 := by
  obtain ⟨d, eq⟩ := H.isLargeCharacteristic_of_charZero.exists_eq_diagonal_of_mem_torus ht
  simp [eq]

/-- The eigenvalues of a `K`-point `j` of the torus of `ϱ` are as close to `1` as `j` is. The frame
`ϱ` need not be integral. -/
theorem abs_inFrame_sub_one_le (hj : v.inFrame ϱ j ∈ H.torus ℂ) (i) :
    v.abs ((v.inFrame ϱ j).1 i i - 1) ≤ v.abs.matrixNorm ((v.toComplexGL j).1 - 1) := by
  obtain ⟨d, eq⟩ := H.isLargeCharacteristic_of_charZero.exists_eq_diagonal_of_mem_torus hj
  have conjugate : (v.toComplexGL j).1 - 1 = conjDiagonal ϱ fun i ↦ (d i).1 - 1 := by
    simp [conjDiagonal_apply, ← diagonal_sub, ← eq, mul_sub, sub_mul, mul_assoc]
  rw [conjugate, eq]
  exact abs_le_matrixNorm_of_mem_spectrum (by simp [spectrum_conjDiagonal])

/-- Let `p` be large. Two points `g` and `t` of the torus have `g t⁻¹` integral at `v` if and only
if their diagonal entries have the same absolute values. -/
theorem mul_inv_mem_integralGroup_iff_abs (lt : H.characteristicBound < p) {g t : GL (Fin n) ℂ}
    (hg : g ∈ H.torus ℂ) (ht : t ∈ H.torus ℂ) :
    g * t⁻¹ ∈ H.integralGroup v.ring ↔ ∀ i, v.abs (g.1 i i) = v.abs (t.1 i i) := by
  simp only [(isLargeCharacteristic_of_lt v.ring lt).mul_inv_mem_integralGroup_iff hg ht,
    v.ring_valuation_eq_iff]

/-- Let `p` be large. A point of the torus is integral at `v` if and only if its diagonal entries
have absolute value `1`. -/
theorem mem_integralGroup_iff_abs (lt : H.characteristicBound < p) {t : GL (Fin n) ℂ}
    (ht : t ∈ H.torus ℂ) : t ∈ H.integralGroup v.ring ↔ ∀ i, v.abs (t.1 i i) = 1 := by
  simpa using mul_inv_mem_integralGroup_iff_abs lt ht (one_mem _)

/-- An automorphism of the Lie algebra over `K` that Frobenius fixes comes from an automorphism over
`ℚ_p`. -/
theorem exists_map_ofPadic_eq (hb : b ∈ H.autGroup v.WittField) (fixed : v.frobeniusGL b = b) :
    ∃ B ∈ H.autGroup ℚ_[p], B.map (WittVector.ofPadic p _) = b := by
  obtain ⟨B, rfl⟩ := v.frobeniusGL_eq_self_iff.1 fixed
  exact ⟨B, .of_map hb (RingHom.injective _), rfl⟩

/-! ### Rational frames -/

theorem cocycle_mem_identityComponent (hϱ : ϱ ∈ H.identityComponent ℂ) (γ) :
    ϱ.cocycle γ ∈ H.identityComponent ℂ :=
  mul_mem (inv_mem hϱ) (map_mem_identityComponent _ hϱ)

/-- Let `y` be a regular element of the standard Cartan subalgebra, and `ϱ ∈ G(ℂ)`. If `ϱ y` has its
coordinates in `ℚ_p`, then its centraliser `ϱ T ϱ⁻¹` is defined over `ℚ_p`. -/
theorem isTorusFrame_of_mulVec_eq (hϱ : ϱ ∈ H.identityComponent ℂ) {y x}
    (regular : H.kerAd y ≤ H.weightSpace ℂ {0}) (eq : ϱ.1 *ᵥ y = v.ofPadic ∘ x) :
    H.IsTorusFrame v ϱ := by
  -- The cocycle takes the conjugate of `y`, which lies in the Cartan subalgebra again, to `y`.
  refine ⟨hϱ, fun γ hγ ↦ ?_⟩
  have conjugate : (ϱ.cocycle γ).1 *ᵥ γ • y = y := by
    apply mulVec_injective_of_isUnit ϱ.isUnit
    rw [← ϱ.smul_mulVec, eq]
    exact funext fun i ↦ v.apply_ofPadic_of_isometry hγ (x i)
  exact H.isLargeCharacteristic_of_charZero.exists_induces_of_mulVec_eq
    (cocycle_mem_identityComponent hϱ γ).1
    (map_mem_weightSpace γ.toRingHom (regular (lie_self y))) regular conjugate

/-! ### The distance to the apartment -/

/-- Let `c` be integral. If all roots take values between `-e` and `e` on the cocharacter `ν`, then
the entries of `ν(c)` and of its inverse have absolute value at most `|c| ^ (-e)`. -/
theorem isBoundedWithInverse_cocharacter {c : ℂˣ} (hc : ↑c ∈ v.ring) {e : ℕ}
    {ν : Fin H.rank → ℤ} (hν : ∀ i, |H.degree ν i| ≤ e) :
    v.abs.IsBoundedWithInverse (v.abs (c ^ e))⁻¹ (H.cocharacter ν c) := by
  have entry_le (μ) (small : ∀ i, |H.degree μ i| ≤ e) (i j) :
      v.abs ((H.cocharacter μ c).1 i j) ≤ (v.abs (c ^ e))⁻¹ := by
    obtain rfl | ne := eq_or_ne i j
    · simpa [val_cocharacter] using
        zpow_le_zpow_right_of_le_one₀ (v.abs.pos c.ne_zero) hc (neg_le_of_abs_le (small i))
    · simp [val_cocharacter, ne]
  rw [v.abs.isBoundedWithInverse_iff (by positivity), ← cocharacter_neg]
  exact fun i j ↦ ⟨entry_le ν hν i j, entry_le (-ν) (by simpa using hν) i j⟩

/-- **A frame near the standard lattice.** Let `p` exceed the characteristic bound of `H`, let `ϱ`
be an automorphism over `ℂ`, and let `h` be the sum of the fundamental coweights. If `p ^ B ϱ h` is
integral at the place `v`, then for some `t ∈ T(ℂ)` so are `p ^ (n B)` times `ϱ t` and its inverse.
The matrix `ϱ t` conjugates `T` to the same torus as `ϱ`. -/
theorem exists_isBoundedWithInverse (lt : H.characteristicBound < p) (hϱ : ϱ ∈ H.autGroup ℂ)
    {B : ℕ} (small : v.abs.supNorm (ϱ.1 *ᵥ H.coweight ℂ 1) ≤ p ^ B) :
    ∃ t ∈ H.torus ℂ, v.abs.IsBoundedWithInverse (p ^ (n * B)) (ϱ * t) := by
  -- Let `a = h(c)` with `c = p ^ B`. Then `a k ϱ t` is integral, for some integral `k`.
  let c : ℂˣ := (IsUnit.natCast p).unit ^ B
  have hc : ↑c ∈ v.ring := pow_mem (natCast_mem _ p) B
  let a := H.cocharacter 1 c
  obtain ⟨k, hk : k ∈ v.ring.generalLinear _, t, ht, far : a * (k * ϱ) * t ∈ H.integralGroup _⟩ :=
    (isLargeCharacteristic_of_lt v.ring lt).exists_cocharacter_mul_mem_integralGroup isRegular_one
      hϱ hc fun i ↦ by simpa [c, v.abs_le_pow_iff] using (v.abs.le_supNorm i).trans small
  -- In `ϱ t = k⁻¹ a⁻¹ (a k ϱ t)` only `a⁻¹` has a denominator: `c ^ n`, as heights are less than
  -- `n`.
  have near : v.abs.IsBoundedWithInverse (p ^ (n * B)) a := by
    simpa [a, c, ← pow_mul, mul_comm, v.isPadic_abs.apply_prime] using
      isBoundedWithInverse_cocharacter hc fun i ↦ (H.abs_degree_one_lt_dim i).le
  refine ⟨t, ht, ?_⟩
  simpa [mul_assoc] using (near.mul_of_mem hk).inv.mul_of_mem far.2

end ChevalleyLattice
