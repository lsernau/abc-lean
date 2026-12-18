import Lib.Chevalley.Building.Contraction
import New.Period.IntegralModel.Frobenius.MaximalDifferent
import New.Period.IntegralModel.Frobenius.GenericPoint

/-!
# The differential of an extremal isometry vanishes in the residue field

This file shows that the branch of the Hecke correspondence at `p` that should reduce to Frobenius
has differential zero modulo `p`, the first step to the Eichler–Shimura congruence. `T` is the tower
of congruence covers of a Shimura variety of dimension `N` with Hodge cocharacter `μ`, `p` a split
prime of good reduction (`SplitPrime`), and `t` are the affine coordinates of an étale chart `J`.
`O` is a *Gauss place*, a valuation ring of the function field over the generic point modulo `p`,
with inertia group `I`. Symmetries (Hecke maps times deck maps) act on the *vertices*, the cosets of
`G(ℤ_p)`, with `o` the coset of `1`. An *extremal isometry* `β` preserves `O`, has type `μ(p)` at
`p` and a Jacobian determinant of absolute value `|p| ^ N`, like the quotient by the canonical
subgroup; `β o` is then the *parent* of `o` and `β⁻¹ o` a *child*.

Main result (`valuation_gradient_smul_lt`): if `y ∈ O` is fixed by `I`, the derivatives of `β y` in
`t` lie in the maximal ideal. Idea: let `K` be the fixed field of `I`. Conjugation by `β` maps `I`
onto the stabiliser of `β⁻¹ o`, of index `p ^ N`, the degree of `β⁻¹ K / K`; by the Jacobian the
different is as large as the degree. Over a finite Galois extension of `K` this becomes abelian of
exponent `p`, as the elements of `I` with trivial Levi part modulo `p` reduce to commuting matrices
`exp (ad Z)` (`exists_isMaximalDifferentStep`). So it behaves like `K(t ^ (1 / p))`
(`Frobenius.MaximalDifferent`). Used in `Frobenius.Congruence`; `Crystalline.Gauss` uses the
conjugation `conjInertia`.
-/

open Matrix MulAction PadicInt ValuationSubring

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} {O : ValuationSubring T.FunctionField}
  {J : T.WronskianChart} {ψ κ β : T.Symmetry}

local notation "I" => T.placeInertia O
local notation "𝕂" => T.FunctionField

namespace SplitPrime

variable [T.GoodReduction v] (e : T.SplitPrime v) (h : e.IsExtremalIsometry O β)

local notation "𝐝" => gradient J

/-! ### Conjugation by an extremal isometry -/

/-- Let `ψ` be an isometry of the place `O`: it preserves `O` and is of base level at the primes
other than `p` (`isometryGroup`). If `κ` lies in the inertia group of `O` and fixes the vertex
`ψ o`, then `ψ⁻¹ κ ψ` lies in the inertia group; the condition on `ψ o` makes it a deck map. -/
theorem conj_mem_placeInertia (hψ : ψ ∈ T.isometryGroup p O) (hκ : κ ∈ I)
    (fixes : κ • ψ • e.baseVertex = ψ • e.baseVertex) : ψ⁻¹ * κ * ψ ∈ I :=
  ⟨e.conj_mem_deckGroup hκ.1 hψ.1 fixes, conj_mem_inertia hκ.2 hψ.2⟩

include h

/-- The map `κ ↦ β⁻¹ κ β` of the inertia group of `O` to itself. It is defined since inertia fixes
the vertex `β o`, the parent of `o`. -/
def conjInertia : I →* I :=
  ((MulAut.conj β).symm.toMonoidHom.comp (I).subtype).codRestrict _ fun κ ↦
    e.conj_mem_placeInertia h.mem_isometryGroup κ.2 (h.smul_eq_of_mem_placeInertia κ.2)

local notation "φ" => conjInertia e h

@[simp] theorem coe_conjInertia (κ : I) : (φ κ).1 = β⁻¹ * κ * β := rfl

/-- The `j`-th iterate of `conjInertia` is `κ ↦ β⁻ʲ κ βʲ`. -/
theorem coe_conjInertia_iterate (κ : I) (j : ℕ) : (φ^[j] κ).1 = (β ^ j)⁻¹ * κ * β ^ j :=
  j.rec (by simp) fun j ih ↦ by simp [Function.iterate_succ_apply', ih, pow_succ, mul_assoc]

/-- The conjugates `β⁻¹ κ β`, for `κ` in inertia, are the elements of inertia that fix the child
`β⁻¹ o`. -/
theorem range_conjInertia : (φ).range = MulAction.stabilizer I (β⁻¹ • e.baseVertex) := by
  refine le_antisymm ?_ fun κ fixes ↦ ?_
  · rintro _ ⟨κ, rfl⟩
    simp [Subgroup.smul_def, mul_smul, e.smul_baseVertex_of_mem κ.2.1]
  · exact ⟨⟨_, e.conj_mem_placeInertia (inv_mem h.mem_isometryGroup) κ.2 fixes⟩,
      Subtype.ext (by simp [mul_assoc])⟩

/-- If inertia fixes the function `y`, it fixes `β y`. -/
theorem placeInertia_smul_smul_eq {y : 𝕂} (fixed : ∀ κ : I, κ • y = y) (κ : I) :
    κ • β • y = β • y := by
  simpa [Subgroup.smul_def, mul_smul, inv_smul_eq_iff] using fixed (φ κ)

/-! ### Inertia modulo `p` -/

local notation "ρ" => GeneralLinearGroup.map (n := Fin n) (toZMod (p := p))

/-- **The conjugates `β⁻ʲ κ βʲ`, `j > 0`, of `κ` in inertia all reduce to `1`, or none does.**
Let `a⁻¹ β a`, at `p`, be `μ(p)` times an integral element of the Levi subgroup of `μ` (`frame`),
and for `κ` in inertia let `U κ = a⁻¹ κ a` be a point of `G(ℤ_p)` (`inner`, `hU`). Then modulo `p`
the matrix `U κ` is a product `exp (ad Z) m`, with `Z` of degree `-1`, such that for each `j > 0`
the reduction of `U (β⁻ʲ κ βʲ)` is `1` if and only if `m = 1`. In the proof `U κ` reduces into a
parabolic subgroup, `m` is the Levi part, and these reductions are conjugate to it; the statement
does not record this. -/
theorem exists_map_eq_translation_mul {a : GL (Fin n) ℚ_[p]} {U : I → GL (Fin n) ℤ_[p]}
    (frame : a⁻¹ * e.localComponent β * a * e.stepDown p ∈ e.padicIntegralLevi p)
    (inner : ∀ κ, U κ ∈ e.conjClassStabilizer ℤ_[p])
    (hU : ∀ κ, (U κ).rationalize = a⁻¹ * e.localComponent κ * a) (κ) :
    ∃ Z m, ρ (U κ) = e.translation Z * m ∧ ∀ j, ρ (U (φ^[j + 1] κ)) = 1 ↔ m = 1 := by
  -- Write `β = μ(p) u` with commuting factors. The conjugates of `U κ` by the `μ(p)ʲ` are integral.
  have good := e.isLargeCharacteristic
  obtain ⟨⟨u, hu, u_eq⟩, levi⟩ := frame
  have commute := e.commute_of_mul_stepDown_mem levi
  let g (j : ℕ) := u ^ j * U (φ^[j] κ) * (u ^ j)⁻¹
  have conj (j : ℕ) :
      e.stepDown p ^ j * (U κ).rationalize * (e.stepDown p ^ j)⁻¹ = (g j).rationalize := by
    have power : (a⁻¹ * e.localComponent β * a) ^ j = a⁻¹ * e.localComponent β ^ j * a :=
      conj_pow (a := a⁻¹)
    simp only [g, map_mul, map_inv, map_pow, u_eq, ← commute.eq, commute.mul_pow, power]
    simp [hU, e.coe_conjInertia_iterate h, mul_assoc]
  -- So `U κ = exp (ad Z) m` with integral factors, where `m` lies in the Levi subgroup.
  obtain ⟨Z, _, ⟨⟨m, -, rfl⟩, graded⟩, eq, -⟩ := e.exists_eq_translation_mul good fun j ↦
    ⟨g j, mul_mem (mul_mem (pow_mem hu j) (inner _)) (inv_mem (pow_mem hu j)), (conj j).symm⟩
  -- The conjugates are `exp (ad (pʲ Z)) m`, which is `m` modulo `p` for `j > 0`.
  have parts (j : ℕ) : g j = e.translation ((p : ℤ_[p]) ^ j • Z) * m := by
    apply GeneralLinearGroup.rationalize_injective
    rw [← conj, eq, e.stepDown_conj_translation_mul graded, map_mul,
      e.map_translation good]
    rfl
  have reduce (j : ℕ) :
      ρ (g j) = e.translation (toZMod ∘ ((p : ℤ_[p]) ^ j • Z)) * ρ m := by
    rw [parts, map_mul, e.map_translation good]
  refine ⟨toZMod ∘ Z, ρ m, by simpa [g] using reduce 0, fun j ↦ ?_⟩
  have later : ρ u ^ (j + 1) * ρ (U (φ^[j + 1] κ)) * (ρ u ^ (j + 1))⁻¹ = ρ m := by
    simpa [g, Function.comp_def, ← Pi.zero_def] using reduce (j + 1)
  rw [← later, conj_eq_one_iff]

/-- **The reduction of inertia modulo `p`.** Let `φ κ = β⁻¹ κ β`. There is a homomorphism `π` from
inertia to `GL_n(𝔽_p)` whose kernel lies in the image of `φ`, and such that each `π κ` is a product
`exp (ad Z) m`, with `Z` of degree `-1`, where `π (φʲ κ) = 1` if and only if `m = 1`, for each
`j > 0`. So the subgroup `φ⁻¹ (ker π)` is its own preimage under `φ`, and `π` maps it to the abelian
group of the `exp (ad Z)`. The proof reduces the component at `p`, after conjugation by an integral
matrix that takes `β` to `μ(p)` up to the Levi subgroup. -/
theorem exists_hom_ker_le_range_conjInertia :
    ∃ π : I →* GL (Fin n) (ZMod p), π.ker ≤ (φ).range ∧
      ∀ κ, ∃ Z m, π κ = e.translation Z * m ∧ ∀ j, π (φ^[j + 1] κ) = 1 ↔ m = 1 := by
  -- Conjugated by `a`, the component of `κ` is an integral matrix `U κ`, multiplicative in `κ`.
  obtain ⟨a, ha : a ∈ e.padicIntegralGroup p, frame⟩ := h.exists_frame
  have integral (κ : I) : ∃ g ∈ e.conjClassStabilizer ℤ_[p],
      g.rationalize = a⁻¹ * e.localComponent κ * a :=
    mul_mem (mul_mem (inv_mem ha) (e.localComponent_mem_padicIntegralGroup_iff.2
      (deckGroup_le_integralGroup κ.2.1))) ha
  choose U inner hU using integral
  have U_mul (κ κ') : U (κ * κ') = U κ * U κ' :=
    GeneralLinearGroup.rationalize_injective (by simp [hU, mul_assoc])
  refine ⟨(ρ).comp (.mk' U U_mul), fun κ (one : ρ (U κ) = 1) ↦ ?_,
    e.exists_map_eq_translation_mul h frame inner hU⟩
  -- An element that is trivial modulo `p` fixes the child `β⁻¹ o = a μ(p)⁻¹ o`.
  have child : β⁻¹ • e.baseVertex = ↑(a * e.stepDown p) :=
    QuotientGroup.eq.2 (by simpa [mul_assoc] using mul_mem ha frame.1)
  rw [range_conjInertia, MulAction.mem_stabilizer_iff, child]
  calc _ = QuotientGroup.mk (a * (U κ).rationalize * e.stepDown p) := by
        simp [hU, Subgroup.smul_def, SplitFrame.smul_mk, mul_assoc]
    _ = QuotientGroup.mk (a * (1 : GL _ ℤ_[p]).rationalize * e.stepDown p) :=
        (e.isLargeCharacteristic.mk_mul_stepDown_eq_iff (inner κ) (one_mem _)).2 (by simp [one])
    _ = _ := by simp

/-! ### The differential -/

/-- At `O` the Jacobian determinant of `β⁻¹` in the coordinates `t` has the absolute value
`|p| ^ (-N)`, for the dimension `N`. -/
theorem valuation_pow_mul_det_jacobian :
    O.valuation (p ^ D.dim * (jacobian J J β⁻¹).det) = 1 := by
  -- By the chain rule it is inverse to that of `β`, up to the isometry `β`.
  have inverse : (jacobian J J β).det * β • (jacobian J J β⁻¹).det = 1 := by
    simpa [← RingHom.mapMatrix_apply, ← RingHom.map_det] using congr(det $(jacobian_mul_map J J))
  simpa [h.valuation_det_jacobian h.mem_isometryGroup.1,
    h.isGauss.valuation_smul h.mem_isometryGroup.2] using congr(O.valuation $inverse)

open Polynomial in
/-- **The extension `β⁻¹ K / K` has the largest different**, that of `K(t ^ (1 / p)) / K`, as
large as the degree. Let `K` be the fixed field of inertia
and `t` the affine coordinates. The extension `β⁻¹ K / K` has the degree `p ^ N`, contains the
integral functions `β⁻¹ t`, whose Jacobian determinant has the absolute value `|p| ^ (-N)`, and
becomes abelian of exponent `p` over the fixed field of a normal subgroup `H` of finite index with
`φ⁻¹ H = H` that fixes the `p`-th roots of unity; `IsMaximalDifferentStep` lists these conditions.
For `H` the proof takes the elements with trivial Levi part modulo `p` that fix these roots. -/
theorem exists_isMaximalDifferentStep : ∃ H, O.IsMaximalDifferentStep p 𝐝
    (MulSemiringAction.toRingEquiv _ 𝕂 β) φ H (β⁻¹ • chartCoord J) := by
  -- Let `π` be the reduction modulo `p`. Its kernel fixes the child, and each `π κ` is a
  -- translation `τ Z` times a matrix `m` that decides whether `π (φʲ⁺¹ κ) = 1`.
  obtain ⟨π, kernel : π.ker ≤ (φ).range, split⟩ := e.exists_hom_ker_le_range_conjInertia h
  let τ : AddChar (Fin D.dim → ZMod p) (GL (Fin n) (ZMod p)) :=
    ⟨e.translation, by simp, fun _ _ ↦ e.translation_add (e.isLargeCharacteristic.map toZMod)⟩
  choose Z m eq one_iff using
    show ∀ κ, ∃ Z m, π κ = τ Z * m ∧ ∀ j, π (φ^[j + 1] κ) = 1 ↔ m = 1 from split
  -- So `H = φ⁻¹ (ker π)` is given by `m κ = 1`, and `π` maps it to translations.
  let H := (π.comp φ).ker
  have mem_iff {κ} : κ ∈ H ↔ m κ = 1 := one_iff κ 0
  have periodic (κ) : φ κ ∈ H ↔ κ ∈ H := (one_iff κ 1).trans mem_iff.symm
  have translation {κ} (hκ : κ ∈ H) : π κ = τ (Z κ) := by rw [eq, mem_iff.1 hκ, mul_one]
  -- Translations have order dividing `p` and commute.
  have pow_eq {κ} (hκ : κ ∈ H) : π (κ ^ p) = 1 := by
    simp [translation hκ, ← τ.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul (ZMod p)]
  have swap {κ κ'} (hκ : κ ∈ H) (hκ' : κ' ∈ H) : π κ * π κ' = π κ' * π κ := by
    rw [translation hκ, translation hκ', ← τ.map_add_eq_mul, ← τ.map_add_eq_mul, add_comm]
  -- The symmetries that fix the roots of unity form a normal subgroup. Let `F` be its part in `I`.
  let σ := toPermHom T.Symmetry ((X ^ p - C 1 : ℤ[X]).rootSet 𝕂)
  let F := σ.ker.subgroupOf I
  have roots {κ} : κ ∈ σ.ker ↔ ∀ ζ : 𝕂, ζ ^ p = 1 → κ • ζ = ζ := by
    simp [σ, Equiv.ext_iff, Subtype.ext_iff, (monic_X_pow_sub_C _ (NeZero.ne p)).mem_rootSet,
      sub_eq_zero, -map_one, -eq_intCast]
  -- As `φ` is a conjugation and the subgroup is normal, `F` is its own preimage under `φ`.
  have permuted (κ) : φ κ ∈ F ↔ κ ∈ F :=
    σ.normal_ker.mem_comm_iff.trans (by simp [F, Subgroup.mem_subgroupOf])
  -- The index is the number of conjugates of the child `β⁻¹ o`, which fill a big cell.
  have index_eq : (φ).range.index = p ^ D.dim := by
    rw [range_conjInertia, index_stabilizer, h.orbit_eq_bigCell (h.child J),
      e.isLargeCharacteristic.ncard_bigCell h.mem_neighborsBelow]
  exact ⟨H ⊓ F, {
    (h.isGauss.isLogBase J) with
    index_eq
    isometry := h.isGauss.valuation_smul h.mem_isometryGroup.2
    conj := by simp [Subgroup.smul_def, mul_smul]
    -- The deck map `κ` fixes `t`, so `φ κ = β⁻¹ κ β` fixes `β⁻¹ t`.
    mem_fixed i := by
      rintro ⟨_, ⟨κ, deck, _⟩, rfl⟩
      have fixed : κ • chartCoord J = chartCoord J := smul_chartCoord_of_mem_deckGroup deck
      simpa [Subgroup.smul_def, mul_smul] using! congrFun fixed i
    -- The coordinates `t` are integral, and `β⁻¹` is an isometry.
    valuation_le i := by
      simpa [h.isGauss.valuation_smul (inv_mem h.mem_isometryGroup.2), chartCoord_eq]
        using h.isGauss.coord_mem _
    valuation_det := e.valuation_pow_mul_det_jacobian h
    normal := inferInstance
    finiteIndex := inferInstance
    comap_eq := Subgroup.ext fun κ ↦ (periodic κ).and (permuted κ)
    smul_root κ := roots.1 κ.2.2
    pow_mem κ := kernel (pow_eq κ.2.1)
    commutator_le := Subgroup.commutator_le.2 fun κ hκ κ' hκ' ↦ kernel <| by
      simp [commutatorElement_eq_one_iff_mul_comm, map_commutatorElement, swap hκ.1 hκ'.1] }⟩

/-- **The differential of `β` vanishes in the residue field**, as for a lift of Frobenius: if
inertia fixes the function `y ∈ O`, the partial derivatives of `β y` in the affine coordinates lie
in the maximal ideal of `O`. -/
theorem valuation_gradient_smul_lt {y : O} (fixed : ∀ κ : I, κ • y.1 = y) (j) :
    O.valuation (𝐝 j (β • y.1)) < 1 := by
  -- The valuation has rank one, and the roots of unity are constants.
  have := h.isGauss.mulArchimedean
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (algebraicClosure ℚ ℂ) p
  have primitive := hζ.map_of_injective (J.ξ.toRingHom.comp (algebraMap _ _)).injective
  have : HasEnoughRootsOfUnity 𝕂 p := ⟨⟨_, primitive⟩, inferInstance⟩
  -- Moved by `β⁻¹`, this gradient is that of `y` in the coordinates of the child.
  obtain ⟨H, step⟩ := e.exists_isMaximalDifferentStep h
  have chain (b) : 𝐝 b y.1 = ∑ l, β⁻¹ • 𝐝 l (β • y.1) * jacobian J J β⁻¹ l b := by
    simpa using! gradient_smul (J' := J) (ψ := β⁻¹) J (β • y.1) b
  calc _ = O.valuation (β⁻¹ • 𝐝 j (β • y.1)) :=
        (h.isGauss.valuation_smul (inv_mem h.mem_isometryGroup.2) _).symm
    _ ≤ O.valuation p * O.valuation y := step.valuation_le_of_apply_eq_sum fixed chain j
    _ < 1 := by grw [O.valuation_le_one y, mul_one, h.isGauss.lt]

end SplitPrime

end HermitianDatum.CongruenceTower
