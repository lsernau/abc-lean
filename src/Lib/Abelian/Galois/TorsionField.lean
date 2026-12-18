import Lib.Abelian.Galois.Action
import Lib.Theta.Marking.FieldOfModuli

/-!
# Torsion fields and the field of moduli of the Zarhin model

This file shows that the principally polarised torus attached to an abelian variety by Zarhin's
trick has its field of moduli in a torsion field. Let `A` have dimension `g` over `K ⊆ ℂ`. A finite
morphism `f` to projective space over `K` is given by theta functions (`f.theta`) whose type is a
Riemann form `E` on the period lattice; its Zarhin model is the torus `(A^∨)⁴ × A⁴`. The
field `K(A[N])` (`torsionField`) has degree at most `N ^ (4 g²)` over `K`
(`finrank_torsionField_mem_Icc`).

Conjugating the theta functions on a principally polarised cover shows that the matrix of
`σ ∈ Aut(ℂ/K)` on the Tate module marks `σ` on the polarised torus (`isTorusMarking`);
in particular it multiplies the Riemann form by the cyclotomic character (classically, the
equivariance of the Weil pairing). Hence `σ` acts on the Zarhin model, compatibly with the
inclusion of `A`, and by a matrix that is `1` modulo `N` if `σ` fixes `K(A[N])`
(`exists_isMarking`). This is used to compare heights and reduction on `A` and on the model.

Reference: Milne, *Abelian Varieties* (course notes, v2.0), 2008, I, §13 (Weil pairings, Example
13.3; Zarhin's trick).
-/

open Matrix Module ProfiniteInt SiegelSpace Heisenberg

theorem thirtyTwo_dvd_two_mul_sq {M : ℕ} (dvd : 4 ∣ M) : 32 ∣ 2 * M ^ 2 :=
  mul_dvd_mul_left 2 (pow_dvd_pow_of_dvd dvd 2)

namespace AbelianVariety

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {σ : Gal(ℂ/K)} {N : ℕ} [NeZero N]

/-! ### The degree of the torsion field -/

variable (A N) in
/-- The degree of `K(A[N])` over `K` is finite, at most `N ^ (4 g²)`, the number of `2g × 2g`
matrices modulo `N`. -/
theorem finrank_torsionField_mem_Icc :
    finrank K (A.torsionField N) ∈ Set.Icc 1 (N ^ (4 * A.dim ^ 2)) := by
  -- The degree is the index of the group of the field, which is the kernel of the representation on
  -- the Tate module modulo `N`.
  rw [IntermediateField.finrank_eq_index_fixingSubgroup Gal(ℂ/K)]
  let f : Gal(ℂ/K) →* Matrix A.PeriodIndex A.PeriodIndex (ZMod N) :=
    (reduce N).mapMatrix.toMonoidHom.comp A.tateRepresentation
  have kernel : fixingSubgroup Gal(ℂ/K) (A.torsionField N : Set ℂ) = f.ker :=
    Subgroup.ext fun _ ↦ A.mem_fixingSubgroup_torsionField_iff
  have count : Nat.card (Matrix A.PeriodIndex A.PeriodIndex (ZMod N)) = N ^ (4 * A.dim ^ 2) := by
    simp [Matrix, ← pow_mul, ← two_mul, ← sq, mul_pow]
  rw [kernel, ← f.ker_toHomUnits, Subgroup.index_ker, ← count]
  exact ⟨Nat.card_pos, Nat.card_le_card_of_injective _
    (Units.val_injective.comp Subtype.val_injective)⟩

instance : FiniteDimensional K (A.torsionField N) :=
  .of_finrank_pos (A.finrank_torsionField_mem_Icc N).1

instance [NumberField K] : NumberField (A.torsionField N) := .of_module_finite K _

/-- The value of a regular function at a torsion point is algebraic over `K`. -/
theorem isIntegral_pointValue {P : A.points (algebraMap K ℂ)} (hP : N • P = 0) {U}
    (hU : AlgebraicGeometry.IsAffineOpen U) (mem : PointMem P U) (s) :
    IsIntegral K (pointValue P U s) :=
  (IsIntegral.of_finite K
    (⟨_, pointValue_mem_torsionField hP hU mem s⟩ : A.torsionField N)).algebraMap

/-- The same field as an intermediate field of `ℂ / ℚ` instead of `ℂ / K`, the form in which it is
compared with fields of moduli. -/
instance [NumberField K] : NumberField ((A.torsionField N).restrictScalars ℚ) :=
  inferInstanceAs (NumberField (A.torsionField N))

omit [NeZero N] in
/-- An automorphism of `ℂ` that fixes `K(A[N])` is an automorphism over `K`. -/
theorem exists_mem_fixingSubgroup_torsionField {γ}
    (hγ : γ ∈ fixingSubgroup (ℂ ≃+* ℂ) (A.torsionField N : Set ℂ)) :
    ∃ σ ∈ (A.torsionField N).fixingSubgroup, σ.toRingEquiv = γ :=
  ⟨.ofRingEquiv fun c ↦ hγ ⟨_, IntermediateField.algebraMap_mem _ c⟩, hγ, rfl⟩

/-! ### The matrix of an automorphism -/

namespace FiniteMorphismToProj

variable (f : A.FiniteMorphismToProj)

variable (σ) in
/-- **The polarisation is defined over `K`.** Let `E` be the Riemann form of the morphism `f`.
The matrix `ρ(σ)` of `σ` on the Tate module multiplies `E` by the cyclotomic character
(classically, the equivariance of the Weil pairing). Moreover some theta function `θ` of a
type `n E` with `θ 0 ≠ 0` has a conjugate `θ'` of the same type: `σ (θ x) = θ' (ρ(σ) x)` for
rational `x`. Such a matrix is called a marking (`IsTorusMarking`). -/
theorem isTorusMarking : IsTorusMarking σ.toRingEquiv A.periodMap.complexStructure f.riemannForm
    A.periodMap.complexStructure f.riemannForm (A.tateRepresentation σ) := by
  -- Take a principally polarised cover `b` of the torus, a marking `v` on it and the conjugate `b'`
  -- of `b`. Both pull `2 E` back to the same form, so `v` descends along them to `ρ(σ)`.
  set E := f.riemannForm
  -- An isogeny `b` from a principally polarised torus pulls `2 E` back to `F = -M² J`, `4 ∣ M`.
  obtain ⟨τ, b, M, _, dvd : 4 ∣ M, hb, det_ne, order : bᵀ * 2 • E * b = M ^ 2 • -J _ ℤ⟩ :=
    (f.ample.isRiemannForm.nsmul two_ne_zero).exists_isogeny_pullback_eq_smul_principal
  obtain ⟨τ', v, hv⟩ := exists_isMarking σ.toRingEquiv τ
  have over_K : (σ.toRingEquiv : ℂ →+* ℂ).comp _ = _ := σ.toAlgHom.comp_algebraMap
  obtain ⟨b', hb', image : ∀ ⦃y y'⦄, IsConjugatePoint σ.toRingEquiv τ τ' v y y' →
      σ • A.expRealCoord (b.map (↑) *ᵥ y) = A.expRealCoord (b'.map (↑) *ᵥ y')⟩ :=
    A.exists_isComplexTorusHom_conjugate over_K hv hb
  -- Let `g` be the products `ϑ_k(x) ϑ_l(-x)` of the theta functions, of type `2 E` and trivial
  -- semicharacter. They commute with `σ`, as the `ϑ_k` do.
  let g (x) := segreProduct (f.theta x) (f.theta (-x))
  have ample : IsAmpleFamily A.periodMap.complexStructure (2 • E) g := by
    simpa using f.ample.add_mul_sub 0
  have along {x x'} (eq : σ • A.expRealCoord x = A.expRealCoord x') :
      Proportional (g x') (σ.toRingEquiv ∘ g x) := by
    have neg : σ • A.expRealCoord (-x) = A.expRealCoord (-x') := by simp [eq]
    rw [comp_segreProduct]
    exact (f.proportional_comp over_K eq).segreProduct (f.proportional_comp over_K neg)
  -- The functions `g ∘ b` have conjugates `G` of type `F`, proportional to `g ∘ b'` at each point.
  have pullback (i) : (fun y ↦ g (b.map (↑) *ᵥ y) i) ∈ τ.thetaSpace (M ^ 2) := by
    simpa only [order, Pi.one_comp] using comp_mem_thetaFunctions hb (ample.mem i)
  choose G G_mem G_conj using fun i ↦ hv.exists_mem_thetaFunctions (by grind) _ (pullback i)
  have same (y') : Proportional (g (b'.map (↑) *ᵥ y')) (G · y') := by
    -- Both are proportional to `σ (g (b y))`, where `y'` is the conjugate of `y`.
    obtain ⟨y, hy⟩ := hv.exists_isConjugatePoint_left y'
    obtain ⟨a, a_ne, values⟩ := hy.exists_map_nsmul_eq hv dvd
    have multiple : Proportional (G · y') (σ ∘ g (b.map (↑) *ᵥ y)) :=
      ⟨a, a_ne, funext fun i ↦ by simpa using values 1 _ (pullback i) _ (G_mem i) (G_conj i)⟩
    exact (along (image hy)).trans multiple.symm
  -- So the two systems on `τ'` have one type: `b'` also pulls `2 E` back to `F`.
  have order' : M ^ 2 • -J _ ℤ = b'ᵀ * 2 • E * b' :=
    type_eq_of_proportional G_mem (fun i ↦ comp_mem_thetaFunctions hb' (ample.mem i))
      (fun _ ↦ ample.ne_zero _) same
  have riemann : IsRiemannForm τ'.complexStructure (b'ᵀ * 2 • E * b') :=
    order' ▸ τ'.isRiemannForm_neg_J.nsmul (NeZero.ne _)
  -- As `ρ(σ) b = b' v`, the marking `v` of these forms descends to `ρ(σ)`.
  have cover : IsTorusMarking σ.toRingEquiv τ.complexStructure (bᵀ * 2 • E * b)
      τ'.complexStructure (b'ᵀ * 2 • E * b') v := by
    rwa [order, ← order', IsTorusMarking.nsmul_iff]
  exact (IsTorusMarking.nsmul_iff 2).1 (cover.of_comap hb hb' det_ne
    riemann.det_ne_zero_of_pullback (A.tateRepresentation_mul_eq_mul hv image))

/-! ### The field of moduli of the Zarhin model -/

local notation "W" => ZarhinModel.periodMatrix (zarhinModel f)

/-- The image in the Zarhin model of the point of `A(ℂ)` with real coordinates `x`. -/
local notation "incl(" x ")" => Matrix.map (ZarhinModel.incl (zarhinModel f)) Int.cast *ᵥ x

variable (σ) in
/-- **The inclusion of `A` in its Zarhin model is Galois equivariant.** Let `W = (A^∨)⁴ × A⁴` be the
principally polarised torus of Zarhin's trick. An automorphism `σ` over `K` fixes `W`: it acts on
the torsion points of `W` by a matrix `w` (`IsMarking`). The induced action on all points of `W`
restricts to the action of `σ` on `A(ℂ)`, and `w ≡ 1` modulo `N` if `σ` fixes `A[N]`. -/
theorem exists_isMarking : ∃ w, IsMarking σ.toRingEquiv W W w ∧
    (∀ x x', IsConjugatePoint σ.toRingEquiv W W w incl(x) incl(x') ↔
      σ • A.expRealCoord x = A.expRealCoord x') ∧
    ∀ (N : ℕ) [NeZero N], σ ∈ (A.torsionField N).fixingSubgroup → w.map (reduce N) = 1 := by
  -- Zarhin's trick gives a marking `w` of `W` that restricts to `ρ = ρ(σ)` along the inclusion `a`,
  -- and is `1` modulo `N` if `ρ` is.
  let Z := f.zarhinModel
  let a := Z.incl
  let b := Z.proj
  let e : ℤ → ProfiniteInt := (↑)
  let ρ := A.tateRepresentation σ
  obtain ⟨w, hw, restricts : w * a.map e = a.map e * ρ, level⟩ :=
    Z.exists_isMarking (f.isTorusMarking σ)
  refine ⟨w, hw, fun x x' ↦ ?_, fun N _ hσ ↦ level N (mem_fixingSubgroup_torsionField_iff.1 hσ)⟩
  -- Let `b'` be the conjugate of the projection `b : W → A`. Then `a b'` is the conjugate of `a b`.
  obtain ⟨b', hb', image : ∀ ⦃z z'⦄, IsConjugatePoint σ.toRingEquiv W W w z z' →
      σ • A.expRealCoord (b.map (↑) *ᵥ z) = A.expRealCoord (b'.map (↑) *ᵥ z')⟩ :=
    A.exists_isComplexTorusHom_conjugate σ.toAlgHom.comp_algebraMap hw Z.isComplexTorusHom_proj
  have projects : ρ * b.map e = b'.map e * w := A.tateRepresentation_mul_eq_mul hw image
  have comm : w * (a * b).map e = (a * b').map e * w := by
    simp only [e, map_mul_intCast]
    rw [← Matrix.mul_assoc, restricts, Matrix.mul_assoc, projects, Matrix.mul_assoc]
  -- Let `z` be a conjugate of `a x`, and `y = b' z`. As `b a = 1`, the automorphism takes `x` to
  -- `y` on `A`, and `a x = a b (a x)` to `a y` on `W`.
  obtain ⟨z, hz⟩ := hw.exists_isConjugatePoint incl(x)
  let y := b'.map (↑) *ᵥ z
  have on_A : σ • A.expRealCoord x = A.expRealCoord y := by
    rw [← image hz, Z.proj_mulVec_incl_mulVec]
  have on_W : IsConjugatePoint σ.toRingEquiv W W w incl(b.map (↑) *ᵥ incl(x)) incl(y) := by
    simpa only [map_mul_intCast, ← mulVec_mulVec] using
      hz.mulVec hw (Z.isComplexTorusHom_incl.mul Z.isComplexTorusHom_proj)
        (Z.isComplexTorusHom_incl.mul hb') comm
  rw [Z.proj_mulVec_incl_mulVec] at on_W
  -- Conjugates are unique up to periods.
  calc _ ↔ incl(x') - incl(y) ∈ intVectors _ := on_W.iff_sub_mem_intVectors hw
    _ ↔ A.expRealCoord x' = A.expRealCoord y := Z.incl_sub_mem_iff
    _ ↔ _ := by rw [on_A, eq_comm]

/-- **The field of moduli of the Zarhin model lies in a torsion field.** The group
`Aut(ℂ / K(A[N]))` fixes the Zarhin model with its structure of level `N`. -/
theorem fixingSubgroup_torsionField_le :
    fixingSubgroup (ℂ ≃+* ℂ) (A.torsionField N : Set ℂ) ≤ (W).levelStabilizer N := fun _ hγ ↦ by
  obtain ⟨σ, fixes, rfl⟩ := exists_mem_fixingSubgroup_torsionField hγ
  obtain ⟨w, hw, -, level⟩ := f.exists_isMarking σ
  exact ⟨w, hw, level N fixes⟩

/-- The field of moduli of level `N` of the Zarhin model lies in `K(A[N])`. -/
theorem fieldOfModuli_le :
    (W).fieldOfModuli N ≤ (A.torsionField N).restrictScalars ℚ :=
  fixedPoints_le_of_fixingSubgroup_le f.fixingSubgroup_torsionField_le

/-- The ratios of the theta constants of level `N` of the Zarhin model lie in `K(A[2 N²])`. -/
theorem hasRatiosIn_torsionField :
    HasRatiosIn (A.torsionField (2 * N ^ 2)) (f.zarhinModel.periodMatrix.thetaNull N) :=
  fun c c' ↦ f.fieldOfModuli_le (hasRatiosIn_fieldOfModuli c c')

/-- Over a number field, the Zarhin model has only finitely many conjugates. -/
theorem hasAlgebraicModuli [NumberField K] : f.zarhinModel.periodMatrix.HasAlgebraicModuli :=
  hasAlgebraicModuli_of_fixingSubgroup_le (k := (A.torsionField 1).restrictScalars ℚ)
    (f.fixingSubgroup_torsionField_le (N := 1))

end FiniteMorphismToProj

end AbelianVariety
