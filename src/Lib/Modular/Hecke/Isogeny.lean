import Lib.Elliptic.Uniformization
import Lib.Modular.Hecke.IntegerMatrix
import Lib.Modular.Expansions.JInvariant

/-!
# Isogenies as integer matrices acting on `ℍ`

This file describes isogenies of complex elliptic curves by matrices. The point `τ` of the upper
half-plane stands for the curve `ℂ / (ℤ + ℤ τ)`. An integer matrix `X = !![a, b; c, d]` with
`det X > 0` and `X τ = τ'` is an isogeny of degree `det X` (`IsIsogeny`): multiplication by
`c τ + d` maps the lattice of `τ'` into that of `τ`. Every non-zero multiplier between the lattices
arises in this way (`exists_isIsogeny_of_mul_mem`).

Hence `j τ = j τ'` if and only if `τ` and `τ'` are equivalent under `SL(2, ℤ)`
(`jInvariant_eq_iff`). If `τ` has no complex multiplication (`NonCM`), the isogenies from `τ` to
`τ'` are multiples of one matrix (`NonCM.exists_generatesIsogenies`), so the degree determines them
up to sign. The files on torsion values of `℘`, on the Galois action and on counting isogenies use
these results.

Reference: Lang, Elliptic Functions, 1973; Serre, A Course in Arithmetic, 1973, ch. VII.
-/

open UpperHalfPlane Matrix Real
open scoped MatrixGroups LaurentSeries

namespace Modular

/-- The number `a τ + b`, where `(a, b)` is the row `i` of the integer matrix `X`. The two rows give
the numerator and the denominator of `X τ`. -/
@[simp] noncomputable abbrev rowValue (X : MatInt) (i : Fin 2) (τ : ℍ) : ℂ := X i 0 * τ + X i 1

/-- The Möbius action `(a τ + b) / (c τ + d)` of an integer matrix `!![a, b; c, d]` on the upper
half-plane. It is meaningful for positive determinant; for `det X ≤ 0` it is a junk point. -/
noncomputable def moebiusAct (X : MatInt) (τ : ℍ) : ℍ := ofComplex (rowValue X 0 τ / rowValue X 1 τ)

/-- `X` has positive determinant and carries `τ` to `τ'`. It is then an isogeny of degree `det X`
from `ℂ / (ℤ + ℤ τ)` to `ℂ / (ℤ + ℤ τ')`: the dual of multiplication by `c τ + d`, which goes the
other way, where `(c, d)` is the second row of `X`. -/
def IsIsogeny (X : MatInt) (τ τ' : ℍ) : Prop := 0 < X.det ∧ moebiusAct X τ = τ'

/-- Every isogeny from `τ` to `τ'` is an integer multiple of `X`. If the two points are isogenous,
`X` is the cyclic isogeny between them, up to sign; with complex multiplication there is then no
such `X`. If they are not isogenous, every `X` qualifies. -/
def GeneratesIsogenies (X : MatInt) (τ τ' : ℍ) : Prop := ∀ Y, IsIsogeny Y τ τ' → ∃ k : ℤ, Y = k • X

/-- The lattice `ℤ + ℤ τ` has no complex multiplication: every isogeny from `τ` to itself is a
scalar matrix. -/
def NonCM (τ : ℍ) : Prop := GeneratesIsogenies 1 τ τ

variable {X Y : MatInt} {τ τ' τ'' : ℍ}

/-! ### The action -/

section Action

/-- The number `(a τ + b) / (c τ + d)` lies in the upper half-plane if and only if `a d - b c > 0`:
its imaginary part is `(a d - b c) Im τ / |c τ + d| ^ 2`. -/
theorem im_div_pos_iff (X : MatInt) (τ : ℍ) :
    0 < (rowValue X 0 τ / rowValue X 1 τ).im ↔ 0 < X.det := by
  have im_eq : (rowValue X 0 τ / rowValue X 1 τ).im =
      X.det * τ.im / Complex.normSq (rowValue X 1 τ) := by
    simp [Complex.div_im, det_fin_two]
    ring
  by_cases zero : rowValue X 1 τ = 0
  · have c_eq : X 1 0 = 0 := by simpa [τ.im_pos.ne'] using congrArg Complex.im zero
    simp_all [det_fin_two]
  · simp [im_eq, div_pos_iff_of_pos_right (Complex.normSq_pos.2 zero), τ.im_pos]

/-- For a matrix of positive determinant, the denominator `c τ + d` is not zero. -/
theorem denom_ne_zero_of_det_pos (hX : 0 < X.det) (τ : ℍ) : rowValue X 1 τ ≠ 0 :=
  fun zero => by simpa [zero] using (im_div_pos_iff X τ).2 hX

/-- For a matrix of positive determinant, `X τ` is the complex number `(a τ + b) / (c τ + d)`. -/
theorem coe_moebiusAct (hX : 0 < X.det) (τ : ℍ) :
    (moebiusAct X τ : ℂ) = rowValue X 0 τ / rowValue X 1 τ := by
  rw [moebiusAct, ofComplex_apply_of_im_pos ((im_div_pos_iff X τ).2 hX)]

/-- On `SL(2, ℤ)` the Möbius action of integer matrices is the usual action. -/
theorem moebiusAct_coe (g : SL(2, ℤ)) (τ : ℍ) : moebiusAct g τ = g • τ := by
  ext
  rw [coe_moebiusAct (by simp), coe_specialLinearGroup_apply]
  simp

/-- The cocycle rule: the numerator (`i = 0`) or denominator (`i = 1`) of `X Y` at `τ` is that of
`X` at `Y τ` times the denominator of `Y` at `τ`. -/
theorem row_mul_of_det_pos (X : MatInt) (hY : 0 < Y.det) (τ : ℍ) (i : Fin 2) :
    rowValue (X * Y) i τ = rowValue X i (moebiusAct Y τ) * rowValue Y 1 τ := by
  simp [coe_moebiusAct hY, Matrix.mul_apply]
  field [denom_ne_zero_of_det_pos hY τ]

/-- If `Y` has positive determinant, then `(X Y) τ = X (Y τ)`. -/
theorem moebiusAct_mul (X : MatInt) (hY : 0 < Y.det) (τ : ℍ) :
    moebiusAct (X * Y) τ = moebiusAct X (moebiusAct Y τ) := by
  rw [moebiusAct, row_mul_of_det_pos X hY, row_mul_of_det_pos X hY,
    mul_div_mul_right _ _ (denom_ne_zero_of_det_pos hY τ), ← moebiusAct]

/-- For `g ∈ SL(2, ℤ)` and `det X > 0`, `(g X) τ = g (X τ)`. -/
theorem moebiusAct_coe_mul (g : SL(2, ℤ)) (hX : 0 < X.det) (τ : ℍ) :
    moebiusAct (g * X) τ = g • moebiusAct X τ := by
  rw [moebiusAct_mul _ hX, moebiusAct_coe]

open Function.Periodic in
/-- For `M = N e d`, the value of `q_N = exp (2 π i τ / N)` at `(a τ + b) / d` is
`ζ_M ^ (e b) q_M ^ (e a)`. -/
theorem qParam_moebiusAct_upperTriangular {N M a d e : ℕ} [NeZero M] (ha : 0 < a)
    (level_eq : N * (e * d) = M) (b : ℤ) (τ : ℍ) :
    qParam N (moebiusAct !![(a : ℤ), b; 0, (d : ℤ)] τ) =
      ZMod.stdAddChar (e * b : ZMod M) * qParam M τ ^ (e * a) := by
  -- Compare the exponents: `(a τ + b) / (d N) = e b / M + e a τ / M`.
  subst level_eq
  obtain ⟨hN, he, hd⟩ : 0 < N ∧ 0 < e ∧ 0 < d := by simpa using NeZero.pos (N * (e * d))
  rw [← Int.cast_natCast e, ← Int.cast_mul, ZMod.stdAddChar_coe, coe_moebiusAct (by simp [ha, hd]),
    qParam, qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  refine congrArg _ ?_
  simp
  field [show (e : ℂ) ≠ 0 from mod_cast he.ne']

open PowerSeries in
/-- If `f` is the sum of a power series in `q_N = exp (2 π i τ / N)`, then `f ((a τ + b) / d)` has
an expansion of every level `M = N e d`, obtained by substituting `ζ_M ^ (e b) q_M ^ (e a)` for
`q_N`. -/
theorem HasQExpansion.comp_moebiusAct_upperTriangular {N M a d e : ℕ} [NeZero M] {f : ℍ → ℂ}
    {φ : ℂ⟦X⟧} (hf : HasQExpansion N f φ) (ne : e * a ≠ 0) (level_eq : N * (e * d) = M) (b : ℤ) :
    HasQExpansion M (fun τ => f (moebiusAct !![(a : ℤ), b; 0, (d : ℤ)] τ))
      (expand _ ne (rescale (ZMod.stdAddChar (e * b : ZMod M)) φ) : ℂ⟦X⟧) := by
  refine hasQExpansion_ofPowerSeries_iff.2 fun τ => ?_
  simp only [coeff_expand, ite_mul, zero_mul, hasSum_ite_dvd_iff ne]
  refine (hasQExpansion_ofPowerSeries_iff.1 hf _).congr_fun fun n => ?_
  rw [qParam_moebiusAct_upperTriangular (by grind) level_eq, Nat.mul_div_cancel_left _ ne.bot_lt,
    coeff_rescale]
  ring

end Action

/-! ### Isogenies -/

section Isogeny

/-- The matrix `!![a, b; c, d]` is an isogeny from `τ` to `τ'` if and only if
`(a τ + b) / (c τ + d) = τ'`. The determinant is then positive because `τ'` lies in `ℍ`. -/
theorem isIsogeny_iff_div_eq : IsIsogeny X τ τ' ↔ rowValue X 0 τ / rowValue X 1 τ = τ' := by
  refine ⟨fun ⟨det_pos, act_eq⟩ => by rw [← act_eq, coe_moebiusAct det_pos], fun div_eq => ?_⟩
  have det_pos : 0 < X.det := (im_div_pos_iff X τ).1 (by simpa [div_eq] using τ'.im_pos)
  exact ⟨det_pos, UpperHalfPlane.ext ((coe_moebiusAct det_pos τ).trans div_eq)⟩

/-- An element `g` of `SL(2, ℤ)` is an isogeny from `τ` to `τ'` if and only if `g τ = τ'`. -/
theorem isIsogeny_coe_iff {g : SL(2, ℤ)} : IsIsogeny g τ τ' ↔ g • τ = τ' := by
  simp [IsIsogeny, moebiusAct_coe]

/-- An isogeny can be cancelled from a product of matrices. -/
theorem IsIsogeny.isRegular (hX : IsIsogeny X τ τ') : IsRegular X :=
  isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero hX.1.ne').left

/-- A Hecke matrix `X` is an isogeny from `τ` to `X τ`. -/
theorem isIsogeny_moebiusAct {m : ℕ} (hX : X ∈ heckeReps m) (τ : ℍ) :
    IsIsogeny X τ (moebiusAct X τ) :=
  ⟨det_pos_of_mem_heckeReps hX, rfl⟩

/-- The Hermite normal form of an isogeny: it is a Hecke matrix `Z` followed by an element of
`SL(2, ℤ)`. -/
theorem IsIsogeny.exists_mem_heckeReps (hX : IsIsogeny X τ τ') :
    ∃ m, ∃ Z ∈ heckeReps m, ∃ g : SL(2, ℤ), X = g * Z ∧ τ' = g • moebiusAct Z τ := by
  obtain ⟨pos, rfl⟩ := hX
  obtain ⟨Z, hZ, g, rfl⟩ : ∃ Z ∈ heckeReps X.det.natAbs, ∃ g : SL(2, ℤ), X = g * Z :=
    exists_eq_mul_heckeReps (by omega) (by omega)
  exact ⟨_, Z, hZ, g, rfl, moebiusAct_coe_mul g (det_pos_of_mem_heckeReps hZ) τ⟩

/-- The identity is an isogeny. -/
theorem IsIsogeny.refl (τ : ℍ) : IsIsogeny 1 τ τ := isIsogeny_iff_div_eq.2 (by simp)

/-- The composite of two isogenies is an isogeny. -/
theorem IsIsogeny.mul (hY : IsIsogeny Y τ' τ'') (hX : IsIsogeny X τ τ') :
    IsIsogeny (Y * X) τ τ'' := by
  obtain ⟨detY_pos, rfl⟩ := hY
  obtain ⟨detX_pos, rfl⟩ := hX
  exact ⟨by simpa using mul_pos detY_pos detX_pos, moebiusAct_mul Y detX_pos τ⟩

/-- A non-zero multiple of `X` is an isogeny from `τ` to `τ'` if and only if `X` is one. -/
theorem isIsogeny_smul_iff {k : ℤ} (hk : k ≠ 0) : IsIsogeny (k • X) τ τ' ↔ IsIsogeny X τ τ' := by
  simp [isIsogeny_iff_div_eq, mul_assoc, ← mul_add, mul_div_mul_left, hk, -zsmul_eq_mul]

/-- The dual isogeny: the adjugate of an isogeny from `τ` to `τ'` is an isogeny from `τ'` to `τ`. -/
theorem IsIsogeny.adjugate (hX : IsIsogeny X τ τ') : IsIsogeny X.adjugate τ' τ := by
  refine ⟨by simpa [det_adjugate] using hX.1, ?_⟩
  rw [← hX.2, ← moebiusAct_mul _ hX.1, adjugate_mul]
  exact ((isIsogeny_smul_iff hX.1.ne').2 (.refl τ)).2

/-- If `τ` and `τ'` are isogenous, a generator of their isogenies is itself an isogeny. -/
theorem GeneratesIsogenies.isIsogeny (h : GeneratesIsogenies X τ τ') (hY : IsIsogeny Y τ τ') :
    IsIsogeny X τ τ' := by
  obtain ⟨k, rfl⟩ := h Y hY
  exact (isIsogeny_smul_iff (left_ne_zero_of_smul hY.isRegular.ne_zero)).1 hY

/-- An isogeny that generates all isogenies between its ends is cyclic: it is not zero modulo any
`N > 1`. -/
theorem GeneratesIsogenies.reduce_ne_zero (h : GeneratesIsogenies X τ τ') (hX : IsIsogeny X τ τ')
    {N : ℕ} (hN : 1 < N) :
    reduce N X ≠ 0 := fun zero => by
  obtain ⟨Y, rfl⟩ := reduce_eq_zero_iff.1 zero
  rw [isIsogeny_smul_iff (by omega)] at hX
  obtain ⟨k, eq⟩ := h Y hX
  have one : k * N = 1 := smul_left_injective ℤ hX.isRegular.ne_zero
    (by simp only [mul_smul, ← eq, one_smul])
  exact hN.ne' (mod_cast Int.eq_one_of_mul_eq_one_left N.cast_nonneg one)

end Isogeny

/-! ### Isogenies as maps of lattices -/

section Lattice

/-- For an isogeny `X` from `τ` to `τ'`, multiplication by `c τ + d` maps the lattice of `τ'` into
that of `τ`, and its matrix in the coordinates of `latticePoint` is the adjugate of `X`. -/
theorem IsIsogeny.denom_mul_latticePoint (hX : IsIsogeny X τ τ') (v : Fin 2 → ℤ) :
    rowValue X 1 τ * latticePoint τ' v = latticePoint τ (X.adjugate *ᵥ v) := by
  have numerator : rowValue X 1 τ * τ' = rowValue X 0 τ := by
    rw [← isIsogeny_iff_div_eq.1 hX, mul_div_cancel₀ _ (denom_ne_zero_of_det_pos hX.1 τ)]
  simp [adjugate_fin_two, vecHead, vecTail]
  linear_combination -(v 1 : ℂ) * numerator

/-- If multiplication by `u ≠ 0` maps the lattice of `τ'` into that of `τ`, then `u` is the
denominator `c τ + d` of an isogeny from `τ` to `τ'`. -/
theorem exists_isIsogeny_of_mul_mem {u : ℂ} (hu : u ≠ 0)
    (h : ∀ z ∈ (periodPair τ').lattice, u * z ∈ (periodPair τ).lattice) :
    ∃ X, IsIsogeny X τ τ' ∧ rowValue X 1 τ = u := by
  obtain ⟨a, b, image : a * (τ : ℂ) + b * 1 = u * τ'⟩ :=
    PeriodPair.mem_lattice.1 (h τ' (periodPair τ').ω₁_mem_lattice)
  obtain ⟨c, d, one : c * (τ : ℂ) + d * 1 = u * 1⟩ :=
    PeriodPair.mem_lattice.1 (h 1 (periodPair τ').ω₂_mem_lattice)
  simp only [mul_one] at one image
  exact ⟨!![a, b; c, d], isIsogeny_iff_div_eq.2 (by simp [one, image, hu]), one⟩

/-- An isogeny from `τ` to itself whose denominator `c τ + d` is an integer `k` is the scalar matrix
`k`. -/
theorem IsIsogeny.eq_smul_one (hX : IsIsogeny X τ τ) {k : ℤ} (denom_eq : rowValue X 1 τ = k) :
    X = k • 1 := by
  have adjugate_eq : X.adjugate = k • 1 := ext_iff_mulVec.2 fun v => latticePoint_injective τ <| by
    rw [← hX.denom_mul_latticePoint, denom_eq, smul_mulVec, one_mulVec, map_zsmul, zsmul_eq_mul]
  simpa [adjugate_adjugate', ↓adjugate_smul] using congr(($adjugate_eq).adjugate)

/-- The Weierstrass curve with `c₄ = E₄ τ` and `c₆ = E₆ τ` has the invariant `j τ`. -/
theorem weierstrassCurve_j (τ : ℍ) : (weierstrassCurve τ).j = jInvariant τ := by
  simp [WeierstrassCurve.j, jInvariant, div_eq_inv_mul]

open ModularForm WeierstrassCurve in
/-- If `E₄ τ' = c ^ 4 E₄ τ` and `E₆ τ' = c ^ 6 E₆ τ`, then `τ' = g τ` for some `g ∈ SL(2, ℤ)` whose
automorphy factor at `τ` is `c`. -/
theorem exists_smul_eq_and_denom_eq {c : ℂ} (h₄ : c ^ 4 * E₄ τ = E₄ τ')
    (h₆ : c ^ 6 * E₆ τ = E₆ τ') : ∃ g : SL(2, ℤ), g • τ = τ' ∧ denom g τ = c := by
  -- The number `c` is not zero, since `E₄` and `E₆` have no common zero.
  have hc : c ≠ 0 := fun zero => discriminant_ne_zero τ' <| by
    simp [discriminant_eq_E₄_cube_sub_E₆_sq, ← h₄, ← h₆, zero]
  -- Scaling by `c` turns the curve of `τ'` into that of `τ`. So up to the factor `2 π`, both
  -- `c (ℤ + ℤ τ')` and `ℤ + ℤ τ` are the periods of this curve.
  have homothetic (z) : c * z ∈ (periodPair τ).lattice ↔ z ∈ (periodPair τ').lattice := by
    have scaled : (⟨.mk0 c hc, 0, 0, 0⟩ : VariableChange ℂ) • weierstrassCurve τ' =
        weierstrassCurve τ := by
      ext <;> simp [weierstrassCurve, variableChange_def, ← h₄, ← h₆] <;> field
    obtain ⟨L, h, mem_iff⟩ := exists_isPeriodPair scaled
    obtain ⟨L', h', mem_iff'⟩ := exists_isPeriodPair (one_smul _ (weierstrassCurve τ))
    rw [← mem_iff, ← mem_iff', h.lattice_eq h']
    simp [VariableChange.one_def, mul_assoc]
  -- The isogenies of `c` and `c⁻¹` are inverse to each other.
  obtain ⟨X, hX, denom_X⟩ := exists_isIsogeny_of_mul_mem hc fun z => (homothetic z).2
  obtain ⟨Y, hY, denom_Y⟩ := exists_isIsogeny_of_mul_mem (τ := τ') (τ' := τ) (inv_ne_zero hc)
    fun z hz => (homothetic _).1 (by rwa [mul_inv_cancel_left₀ hc])
  have inverse : Y * X = (1 : ℤ) • 1 := (hY.mul hX).eq_smul_one <| by
    rw [row_mul_of_det_pos _ hX.1, hX.2, denom_X, denom_Y, inv_mul_cancel₀ hc, Int.cast_one]
  have det_eq : X.det = 1 :=
    Int.eq_one_of_mul_eq_one_left hX.1.le (by simpa using congr(det $inverse))
  exact ⟨⟨X, det_eq⟩, isIsogeny_coe_iff.1 hX, denom_X⟩

open WeierstrassCurve in
/-- **The invariant `j` separates the orbits** of `SL(2, ℤ)`: two points have the same invariant if
and only if they are equivalent. -/
theorem jInvariant_eq_iff : jInvariant τ = jInvariant τ' ↔ ∃ g : SL(2, ℤ), g • τ = τ' := by
  refine ⟨fun hj => ?_, fun ⟨g, hg⟩ => by rw [← hg, jInvariant_smul]⟩
  obtain ⟨C, hC⟩ := (weierstrassCurve τ).exists_variableChange_of_j_eq (weierstrassCurve τ')
    (by simpa [weierstrassCurve_j])
  obtain ⟨g, smul_eq, -⟩ := exists_smul_eq_and_denom_eq (τ := τ) (τ' := τ') (c := ↑C.u⁻¹)
    (by simpa [variableChange_c₄] using congr(c₄ $hC))
    (by simpa [variableChange_c₆] using congr(c₆ $hC))
  exact ⟨g, smul_eq⟩

end Lattice

/-! ### Points without complex multiplication -/

section NonCM

/-- A point has no complex multiplication if only integers multiply its lattice into itself. -/
theorem nonCM_of_mul_mem (h : ∀ α : ℂ,
    (∀ z ∈ (periodPair τ).lattice, α * z ∈ (periodPair τ).lattice) → ∃ n : ℤ, α = n) : NonCM τ := by
  refine fun X hX => (h _ ?_).imp fun _ => hX.eq_smul_one
  simp only [mem_periodPair_lattice]
  rintro _ ⟨v, rfl⟩
  exact ⟨_, (hX.denom_mul_latticePoint v).symm⟩

/-- If `τ` has no complex multiplication, the isogenies from `τ` to `τ'` are all multiples of one
matrix. -/
theorem NonCM.exists_generatesIsogenies (hτ : NonCM τ) (τ' : ℍ) :
    ∃ X, GeneratesIsogenies X τ τ' := by
  obtain ⟨X, hX⟩ | none := em (∃ X, IsIsogeny X τ τ')
  · -- Composition with the dual of `X` is injective and takes the isogenies to scalars. So they
    -- lie in a cyclic group `H`.
    let dual := AddMonoidHom.mulLeft X.adjugate
    have injective : Function.Injective dual := hX.adjugate.isRegular.left
    let H := (AddSubgroup.zmultiples 1).comap dual
    obtain ⟨Z, generates⟩ : ∃ Z, AddSubgroup.zmultiples Z = H :=
      H.isAddCyclic_iff_exists_zmultiples_eq.1 <| isAddCyclic_of_injective
        (dual.addSubgroupComap _) fun _ _ eq => Subtype.ext (injective congr($eq))
    have mem (Y) (hY : IsIsogeny Y τ τ') : Y ∈ H := (hτ _ (hX.adjugate.mul hY)).imp fun _ => .symm
    exact ⟨Z, fun Y hY => (generates.ge (mem Y hY)).imp fun _ => .symm⟩
  · exact ⟨0, fun Y hY => absurd ⟨Y, hY⟩ none⟩

/-- A point that is isogenous to a point without complex multiplication has none. -/
theorem NonCM.of_isIsogeny (hτ : NonCM τ) (hX : IsIsogeny X τ τ') : NonCM τ' := fun Y hY => by
  -- For a generator `Z` of the isogenies from `τ` to `τ'`, `Y Z` is a multiple of `Z`; cancel `Z`.
  obtain ⟨Z, generator⟩ := hτ.exists_generatesIsogenies τ'
  have hZ := generator.isIsogeny hX
  obtain ⟨k, mul_eq⟩ := generator _ (hY.mul hZ)
  exact ⟨k, hZ.isRegular.right (by simpa using mul_eq)⟩

/-- Without complex multiplication, an isogeny is determined up to sign by its ends and its
degree. -/
theorem NonCM.eq_or_eq_neg (hτ : NonCM τ) (hX : IsIsogeny X τ τ') (hY : IsIsogeny Y τ τ')
    (det_eq : X.det = Y.det) : Y = X ∨ Y = -X := by
  -- Both are multiples `a Z` and `b Z` of a generator, and `a ^ 2 = b ^ 2`.
  obtain ⟨Z, generator⟩ := hτ.exists_generatesIsogenies τ'
  have det_ne := (generator.isIsogeny hX).1.ne'
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (generator X hX) (generator Y hY)
  obtain rfl | rfl : a = b ∨ a = -b := by
    simpa [det_ne, sq_eq_sq_iff_eq_or_eq_neg, -zsmul_eq_mul] using det_eq
  all_goals simp

open ModularForm in
/-- A point without complex multiplication is not a zero of `E₄ E₆`, that is `j ≠ 0, 1728`. -/
theorem NonCM.E₄_mul_E₆_ne_zero (hτ : NonCM τ) : E₄ τ * E₆ τ ≠ 0 := fun zero => by
  -- Otherwise a root of unity `c` in `ℍ` is the automorphy factor of a matrix that fixes `τ`. But
  -- this matrix is a scalar, so its automorphy factor is real.
  obtain ⟨c, h₄, h₆⟩ : ∃ c : ℍ, c ^ 4 * E₄ τ = E₄ τ ∧ c ^ 6 * E₆ τ = E₆ τ := by
    obtain zero | zero := mul_eq_zero.1 zero
    · exact ⟨ρ, by simp [zero], by grind [ρ_sq]⟩
    · exact ⟨.I, by simp, by simp [zero]⟩
  obtain ⟨g, fixed, denom_eq⟩ := exists_smul_eq_and_denom_eq h₄ h₆
  obtain ⟨k, scalar⟩ := hτ g (isIsogeny_coe_iff.2 fixed)
  simpa [ModularGroup.denom_apply, scalar, c.im_ne_zero.symm, -zsmul_eq_mul] using
    congrArg Complex.im denom_eq

open ModularForm Derivative Classical in
/-- If `τ` has no complex multiplication, then all zeros of `j - j τ` are simple. -/
theorem NonCM.orderAt_jInvariant_sub (hτ : NonCM τ) (τ' : ℍ) :
    orderAt (fun z => jInvariant z - jInvariant τ) τ' =
      if jInvariant τ = jInvariant τ' then 1 else 0 := by
  split_ifs with eq
  · -- The zero `τ'` has no complex multiplication, so the derivative `-E₄ ^ 2 E₆ / Δ` is not zero.
    obtain ⟨g, hg⟩ := jInvariant_eq_iff.1 eq
    have ne : normalizedDerivOfComplex jInvariant τ' ≠ 0 := by
      simpa [normalizedDeriv_jInvariant, discriminant_ne_zero] using
        (hτ.of_isIsogeny (isIsogeny_coe_iff.2 hg)).E₄_mul_E₆_ne_zero
    rw [eq, ← orderAt_normalizedDeriv_add_one mdifferentiable_jInvariant, orderAt_of_ne_zero ne,
      zero_add]
  · exact orderAt_of_ne_zero (sub_ne_zero.2 (Ne.symm eq))

open scoped Classical in
open Finset in
/-- Let `X` generate the isogenies from `τ` to `τ'`, and let `Φ`, with values in `ℕ`, be invariant
under left multiplication by `SL(2, ℤ)`. The sum of `Φ Z` over the Hecke matrices `Z` of degree at
most `M` with `j (Z τ) = j τ'` is at most the sum of `Φ (n X)` over `1 ≤ n ≤ M`. It is zero if `X`
is not itself an isogeny. -/
theorem GeneratesIsogenies.sum_heckeReps_le_sum_multiples (hX : GeneratesIsogenies X τ τ') (M : ℕ)
    {Φ : MatInt → ℕ} (invariant : ∀ (g : SL(2, ℤ)) X, Φ (g * X) = Φ X) :
    ∑ x ∈ (Icc 1 M).sigma heckeReps with jInvariant (moebiusAct x.2 τ) = jInvariant τ', Φ x.2 ≤
      if IsIsogeny X τ τ' then ∑ n ∈ Icc 1 M, Φ (n • X) else 0 := by
  -- Each `Z` has `g Z = n X` with `n ^ 2 det X = det Z`, and `n` determines `Z`.
  set s := {x ∈ (Icc 1 M).sigma heckeReps | jInvariant (moebiusAct x.2 τ) = jInvariant τ'}
  have mem {x} (hx : x ∈ s) : x.1 ∈ Icc 1 M ∧ x.2 ∈ heckeReps x.1 := mem_sigma.1 (mem_filter.1 hx).1
  have isogeny (x) (hx : x ∈ s) : ∃ g : SL(2, ℤ), IsIsogeny (g * x.2) τ τ' :=
    (jInvariant_eq_iff.1 (mem_filter.1 hx).2).imp fun _ hg =>
      (isIsogeny_coe_iff.2 hg).mul (isIsogeny_moebiusAct (mem hx).2 τ)
  split_ifs with isogenous
  case neg =>
    -- There is no `Z`, or else `τ` and `τ'` are isogenous.
    refine (sum_eq_zero fun x hx => absurd ?_ isogenous).le
    obtain ⟨g, hg⟩ := isogeny x hx
    exact hX.isIsogeny hg
  have multiple (x) (hx : x ∈ s) : ∃ (n : ℕ) (g : SL(2, ℤ)), g * x.2 = n • X := by
    obtain ⟨g, hg⟩ := isogeny x hx
    obtain ⟨k, eq⟩ := hX _ hg
    obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact ⟨n, g, by simp [eq]⟩
    · exact ⟨n, -g, by simp [eq]⟩
  choose! n g eq using multiple
  have det_eq (x) (hx : x ∈ s) : (x.1 : ℤ) = n x ^ 2 * X.det := by
    simpa [det_of_mem_heckeReps (mem hx).2, ↓det_smul_of_tower] using congr(det $(eq x hx))
  refine sum_le_sum_of_injOn n ?injective (image_subset_iff.2 fun x hx => ?range)
    (fun x hx => by rw [← eq x hx, invariant]) (by simp)
  case injective =>
    rintro ⟨m, Z⟩ hx ⟨m', Z'⟩ hx' same
    obtain rfl : m = m' := by simpa [same, ← det_eq _ hx'] using det_eq _ hx
    have moved : g ⟨m, Z⟩ * Z = g ⟨m, Z'⟩ * Z' := by rw [eq _ hx, eq _ hx', same]
    exact congrArg _ (eq_of_mem_heckeReps_of_mul_eq_mul (mem hx).2 (mem hx').2 moved)
  case range =>
    obtain ⟨m_pos, m_le⟩ := mem_Icc.1 (mem hx).1
    have dvd : n x ∣ x.1 := Int.natCast_dvd_natCast.1 ⟨_, by rw [det_eq x hx, sq, mul_assoc]⟩
    exact mem_Icc.2 ⟨Nat.pos_of_dvd_of_pos dvd m_pos, (Nat.le_of_dvd m_pos dvd).trans m_le⟩

end NonCM

end Modular
