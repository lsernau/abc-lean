import Lib.LinearAlgebra.Spectrum.MinimalDegree
import Lib.LinearAlgebra.Integral.IntegerMatrix
import Lib.LinearAlgebra.Integral.SubringGL
import Lib.Hermitian.Basic

/-!
# The bracket and the Killing form of a Lie algebra over `ℤ`

This file collects the rules for computing in a *Lie lattice* `L`, a Lie algebra structure on `ℤⁿ`
given by structure constants. For a commutative ring `R` it makes `Rⁿ` a Lie algebra `𝔤_R`. The
adjoint action (`L.ad R x`), the Killing form `B` (`L.killing R`) and homomorphisms (`IsHom`) are
all matrices. For a subspace `U` over a field, `U.piBaseChange K` is its span over an algebra `K`.

The Killing form is the trace form `tr (ad x ad y)` of the adjoint representation
(`killing_eq_traceForm`), so it is invariant (`killing_assoc`) and preserved by
isomorphisms. Brackets, centralisers and normalisers of subspaces commute with extension of scalars
(`bracket_piBaseChange`, `centralizer_piBaseChange`, `transporter_piBaseChange`), being
given by linear conditions. If `B` is nondegenerate on a subalgebra `V`, an element that normalises
`V` acts on it as its orthogonal projection to `V` does (`sub_proj_mem_centralizer`). The files on
period points, gradings and semisimple Lie algebras start from these rules.
-/

open Matrix Submodule

/-- A matrix is determined by its bilinear form. -/
theorem Matrix.ext_dotProduct_mulVec {ι κ R : Type*} [Fintype ι] [Fintype κ] [CommSemiring R]
    {A B : Matrix ι κ R} (eq : ∀ x z, x ⬝ᵥ A *ᵥ z = x ⬝ᵥ B *ᵥ z) : A = B :=
  ext_iff_mulVec.2 fun z => dotProduct_eq _ _ fun x => by simp only [dotProduct_comm _ x, eq]

namespace LieLattice

variable {n : ℕ} (L : LieLattice n) {R S : Type} [CommRing R] [CommRing S]

section Ring

variable (x x' z : Fin n → R)

/-! ### The adjoint representation -/

variable {L x x'} in
/-- If `[x, x'] = 0`, then the matrices `ad x` and `ad x'` commute. -/
theorem commute_ad_of_lie_eq_zero (zero : ⁅x, x'⁆ = 0) : Commute (L.ad R x) (L.ad R x') := by
  rw [commute_iff_eq, ← sub_eq_zero, ← L.ad_lie, zero, map_zero]

variable {L} in
/-- Eigenvalues of `ad h` add under the bracket, as `ad h` is a derivation. -/
theorem lie_lie_eq_add_smul {h v w : Fin n → R} {a b : R} (hv : ⁅h, v⁆ = a • v)
    (hw : ⁅h, w⁆ = b • w) : ⁅h, ⁅v, w⁆⁆ = (a + b) • ⁅v, w⁆ := by
  rw [leibniz_lie, hv, hw, smul_lie, lie_smul, add_smul]

variable {L} in
/-- Let `ad h` be diagonalisable and `[h, v] = a v`. The component of `[v, y]` for the eigenvalue
`w` of `ad h` is the bracket of `v` with the component of `y` for `w - a`. -/
theorem eigenProj_mulVec_lie {K : Type} [Field K] {h v : Fin n → K} {S a}
    (split : (L.ad K h).IsDiagonalizable S) (hv : ⁅h, v⁆ = a • v) (w : K) (y : Fin n → K) :
    (L.ad K h).eigenProj w *ᵥ ⁅v, y⁆ = ⁅v, (L.ad K h).eigenProj (w - a) *ᵥ y⁆ := by
  simpa only [add_sub_cancel, ad_mulVec] using split.eigenProj_mulVec_mulVec (M := L.ad K v)
    (add_right_injective a) (fun _ _ ↦ lie_lie_eq_add_smul hv) (w - a) y

/-! ### Change of coefficients -/

/-- A ring homomorphism, applied to the coordinates, preserves brackets. -/
theorem comp_lie (f : R →+* S) : f ∘ ⁅x, x'⁆ = ⁅f ∘ x, f ∘ x'⁆ := by
  rw [← ad_mulVec, f.comp_mulVec, map_ad, ad_mulVec]

variable {L} in
/-- Two vectors commute if and only if their images under an injective ring homomorphism do. -/
theorem comp_lie_comp_eq_zero_iff {f : R →+* S} (hf : Function.Injective f)
    {x z : Fin n → R} : ⁅f ∘ x, f ∘ z⁆ = 0 ↔ ⁅x, z⁆ = 0 := by
  simp [← comp_lie, funext_iff, map_eq_zero_iff f hf]

/-- For an integral vector `a`, the matrix `ad a` over `R` is the image of the matrix `ad a` over
`ℤ`. -/
theorem map_intCast_ad (R : Type) [CommRing R] (a : Fin n → ℤ) :
    (L.ad ℤ a).map (↑) = L.ad R ((↑) ∘ a) :=
  L.map_ad a (Int.castRingHom R)

/-- A ring homomorphism `R → S` takes the matrix of the Killing form over `R` to that over `S`. -/
theorem map_killing (f : R →+* S) : (L.killing R).map f = L.killing S := by
  ext i j
  simp [killing]

/-- The discriminant of the Killing form over `R` is the image of the discriminant over `ℤ`. -/
theorem det_killing_eq_intCast (R : Type) [CommRing R] :
    (L.killing R).det = ((L.killing ℤ).det : R) := by
  rw [← L.map_killing (Int.castRingHom R)]
  exact (Int.cast_det _).symm

/-- The Killing form commutes with a change of coefficients. -/
theorem map_dotProduct_killing_mulVec (f : R →+* S) :
    f (x ⬝ᵥ L.killing R *ᵥ x') = (f ∘ x) ⬝ᵥ L.killing S *ᵥ (f ∘ x') := by
  simp [dotProduct, mulVec, killing]

/-! ### Trace forms and the Killing form -/

section TraceForm

variable {κ : Type} [Fintype κ] [DecidableEq κ] (ρ : (Fin n → R) →ₗ[R] Matrix κ κ R)

/-- The Gram matrix of the trace form `tr (ρ x ρ z)` of a representation `ρ`. -/
noncomputable def traceForm : Matrix (Fin n) (Fin n) R :=
  LinearMap.toMatrix₂' R (((LinearMap.mul R _).compr₂ (traceLinearMap κ R R)).compl₁₂ ρ ρ)

theorem isSymm_traceForm : (traceForm ρ).IsSymm := .ext fun _ _ => trace_mul_comm ..

/-- The bilinear form with the Gram matrix `traceForm ρ` is `tr (ρ x ρ z)`. -/
theorem dotProduct_traceForm_mulVec : x ⬝ᵥ traceForm ρ *ᵥ z = (ρ x * ρ z).trace := by
  simp [traceForm, ← toLinearMap₂'_apply']

variable {L ρ} in
/-- The trace form of a representation is invariant: each `ad x` is skew for it. -/
theorem transpose_ad_mul_traceForm (lie : ∀ x z, ρ ⁅x, z⁆ = ρ x * ρ z - ρ z * ρ x) (x) :
    (L.ad R x)ᵀ * traceForm ρ = -(traceForm ρ * L.ad R x) := by
  -- Both sides pair `a` and `b` to the trace of `ρ x ρ a ρ b - ρ a ρ x ρ b`.
  refine ext_dotProduct_mulVec fun a b ↦ ?_
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, ← mulVec_mulVec]
  simp [dotProduct_traceForm_mulVec, lie, mul_sub, sub_mul, mul_assoc, trace_mul_comm (ρ x),
    -mulVec_mulVec]

end TraceForm

/-- The Killing form is the trace form of the adjoint representation. -/
theorem killing_eq_traceForm : L.killing R = traceForm (L.ad R) := by
  ext i j
  simp [killing, traceForm, ad_single, trace, Matrix.mul_apply]

/-- The Killing form is `B(x, x') = tr (ad x ad x')`. -/
theorem dotProduct_killing_mulVec_eq_trace :
    x ⬝ᵥ L.killing R *ᵥ x' = (L.ad R x * L.ad R x').trace := by
  simp [killing_eq_traceForm, dotProduct_traceForm_mulVec]

/-- The matrix of the Killing form is symmetric. -/
theorem isSymm_killing : (L.killing R).IsSymm := by
  simpa only [killing_eq_traceForm] using isSymm_traceForm (L.ad R)

/-- The Killing form is symmetric: `B(x, x') = B(x', x)`. -/
theorem killing_comm : x ⬝ᵥ L.killing R *ᵥ x' = x' ⬝ᵥ L.killing R *ᵥ x :=
  L.isSymm_killing.dotProduct_mulVec_comm

/-- The matrix `ad x` is skew-adjoint for the Killing form. -/
theorem transpose_ad_mul_killing : (L.ad R x)ᵀ * L.killing R = -(L.killing R * L.ad R x) := by
  simpa only [killing_eq_traceForm] using transpose_ad_mul_traceForm L.ad_lie x

variable {L} in
/-- The trace form is invariant: `tr (ad [x, y] M) = tr (ad y [M, ad x])` for every matrix `M`. -/
theorem trace_ad_lie_mul (x y : Fin n → R) (M : Matrix (Fin n) (Fin n) R) :
    (L.ad R ⁅x, y⁆ * M).trace = (L.ad R y * (M * L.ad R x - L.ad R x * M)).trace := by
  simp only [ad_lie, mul_sub, sub_mul, trace_sub, ← mul_assoc]
  rw [trace_mul_cycle (L.ad R y) M]

/-- The Killing form is invariant: `B([x, x'], z) = -B(x', [x, z])`. -/
theorem lie_dotProduct_killing :
    ⁅x, x'⁆ ⬝ᵥ L.killing R *ᵥ z = -(x' ⬝ᵥ L.killing R *ᵥ ⁅x, z⁆) := by
  simp only [dotProduct_killing_mulVec_eq_trace]
  rw [trace_ad_lie_mul, ad_lie, ← trace_neg, ← mul_neg, neg_sub]

/-- The Killing form is associative: `B([x, x'], z) = B(x, [x', z])`. -/
theorem killing_assoc :
    ⁅x, x'⁆ ⬝ᵥ L.killing R *ᵥ z = x ⬝ᵥ L.killing R *ᵥ ⁅x', z⁆ := by
  rw [← lie_skew x x', neg_dotProduct, lie_dotProduct_killing, neg_neg]

variable {L} in
/-- Over a ring without zero divisors, eigenvectors of `ad h` are orthogonal for the Killing form
unless their eigenvalues are opposite. -/
theorem killing_eq_zero_of_eigen [NoZeroDivisors R] {h v w : Fin n → R} {a b : R}
    (hv : ⁅h, v⁆ = a • v) (hw : ⁅h, w⁆ = b • w) (ne : a + b ≠ 0) :
    v ⬝ᵥ L.killing R *ᵥ w = 0 := by
  -- By invariance `a B(v, w) = -b B(v, w)`.
  simpa [hv, hw, mulVec_smul, eq_neg_iff_add_eq_zero, ← add_mul, ne, -mulVec_mulVec] using
    L.lie_dotProduct_killing h v w

/-! ### Homomorphisms -/

variable {L} {m : ℕ} {L' : LieLattice m} {φ : Matrix (Fin m) (Fin n) R}

/-- A matrix `φ` is a Lie homomorphism if and only if `φ [x, z] = [φ x, φ z]` for all vectors. -/
theorem isHom_iff_mulVec : L.IsHom L' φ ↔ ∀ x z, φ *ᵥ ⁅x, z⁆ = ⁅φ *ᵥ x, φ *ᵥ z⁆ := by
  simp only [IsHom, ext_iff_mulVec, mulVec_mulVec, ← ad_mulVec]

/-- A Lie homomorphism satisfies `φ [x, z] = [φ x, φ z]`. -/
theorem IsHom.mulVec_lie (hφ : L.IsHom L' φ) (x z : Fin n → R) :
    φ *ᵥ ⁅x, z⁆ = ⁅φ *ᵥ x, φ *ᵥ z⁆ :=
  isHom_iff_mulVec.1 hφ x z

/-- For a linear map `φ` one has `ad (φ x) = ∑ xᵢ ad (φ eᵢ)`, where the `eᵢ` are the standard
basis. -/
theorem ad_mulVec_eq_sum_smul_ad_col (φ : Matrix (Fin m) (Fin n) R) (x : Fin n → R) :
    L'.ad R (φ *ᵥ x) = ∑ i, x i • L'.ad R (φ.col i) := by
  simp only [mulVec_eq_sum, op_smul_eq_smul, map_sum, map_smul, col_def]

/-- A linear map `φ` is a Lie homomorphism if and only if `φ ∘ ad eᵢ = ad (φ eᵢ) ∘ φ` for each
standard basis vector `eᵢ`. -/
theorem isHom_iff_forall_col :
    L.IsHom L' φ ↔ ∀ i, φ * (L.c i).map (Int.cast : ℤ → R) = L'.ad R (φ.col i) * φ := by
  refine ⟨fun hφ i => by simpa [ad_single] using hφ (Pi.single i 1), fun basis x => ?_⟩
  rw [ad_mulVec_eq_sum_smul_ad_col, ad_eq_sum]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, basis]

/-- A Lie homomorphism remains one when a ring homomorphism is applied to its entries. -/
theorem IsHom.map (hφ : L.IsHom L' φ) (f : R →+* S) : L.IsHom L' (φ.map f) := by
  refine isHom_iff_forall_col.mpr fun i => ?_
  simpa only [Matrix.map_mul, map_ad, Matrix.map_map, Function.comp_def, map_intCast] using!
    congr($(isHom_iff_forall_col.mp hφ i).map f)

/-- A matrix is a Lie homomorphism if its image under an injective ring homomorphism is one. -/
theorem IsHom.of_map {f : R →+* S} (hφ : L.IsHom L' (φ.map f)) (injective : Function.Injective f) :
    L.IsHom L' φ := fun x ↦ map_injective injective <| by
  simpa only [Matrix.map_mul, map_ad, f.comp_mulVec] using hφ (f ∘ x)

/-- A matrix is a Lie homomorphism if and only if its image under an injective ring homomorphism is
one. -/
theorem isHom_map_iff (f : R →+* S) (injective : Function.Injective f) :
    L.IsHom L' (φ.map f) ↔ L.IsHom L' φ :=
  ⟨(·.of_map injective), (·.map f)⟩

section

variable {L' : LieLattice n} {g g' : Matrix (Fin n) (Fin n) R}

/-- An isomorphism `g` conjugates `ad x` to `ad (g x)`. -/
theorem IsHom.ad_mulVec_eq_conj (hg : L.IsHom L' g) (inv : g * g' = 1) :
    L'.ad R (g *ᵥ x) = g * L.ad R x * g' := by
  rw [hg x, mul_assoc, inv, mul_one]

/-- An isomorphism preserves the Killing form. -/
theorem IsHom.mulVec_dotProduct_killing (hg : L.IsHom L' g) (unit : IsUnit g) :
    (g *ᵥ x) ⬝ᵥ L'.killing R *ᵥ g *ᵥ z = x ⬝ᵥ L.killing R *ᵥ z := by
  simp only [dotProduct_killing_mulVec_eq_trace]
  exact (SemiconjBy.mul_right (hg x) (hg z)).trace_eq unit

/-- An isomorphism `g` preserves the Killing form, in terms of matrices: `gᵀ B' g = B`. -/
theorem IsHom.transpose_mul_killing_mul (hg : L.IsHom L' g) (unit : IsUnit g) :
    gᵀ * L'.killing R * g = L.killing R := by
  refine ext_dotProduct_mulVec fun x z ↦ ?_
  rw [dotProduct_transpose_mul_mul_mulVec, hg.mulVec_dotProduct_killing x z unit]

end

/-! ### Orthogonality and duality -/

variable (L) in
/-- The orthogonal complement of a submodule of `𝔤_R` for the Killing form. -/
abbrev killingPerp (V : Submodule R (Fin n → R)) : Submodule R (Fin n → R) := (L.killing R).perp V

/-- A vector `a` lies in the orthogonal complement of `V` if and only if `B(x, a) = 0` for all
`x ∈ V`. -/
theorem mem_killingPerp {V : Submodule R (Fin n → R)} {a : Fin n → R} :
    a ∈ L.killingPerp V ↔ ∀ x ∈ V, x ⬝ᵥ L.killing R *ᵥ a = 0 :=
  mem_perp

/-- Taking orthogonal complements reverses inclusions. -/
theorem killingPerp_antitone : Antitone (L.killingPerp (R := R)) :=
  fun _ _ ↦ LinearMap.BilinForm.orthogonal_le

/-- If `ad a` maps `V` into `W`, it maps the orthogonal complement of `W` into that of `V`. -/
theorem lie_mem_killingPerp {V W : Submodule R (Fin n → R)} {a x : Fin n → R}
    (maps : ∀ v ∈ V, ⁅a, v⁆ ∈ W) (hx : x ∈ L.killingPerp W) :
    ⁅a, x⁆ ∈ L.killingPerp V :=
  mulVec_mem_perp_of_skew (L.transpose_ad_mul_killing a) maps hx

/-- If the matrix of the Killing form is invertible and `B(w, x) = B(w, y)` for all `w`, then
`x = y`. -/
theorem eq_of_forall_killing_eq {x y : Fin n → R} (perfect : IsUnit (L.killing R))
    (eq : ∀ w, w ⬝ᵥ L.killing R *ᵥ x = w ⬝ᵥ L.killing R *ᵥ y) : x = y :=
  mulVec_injective_of_isUnit perfect <|
    dotProduct_eq _ _ fun w => by simpa only [dotProduct_comm w] using eq w

/-- If the Killing form has no kernel, the adjoint representation is faithful. -/
theorem ad_injective (regular : Function.Injective (L.killing R).mulVec) :
    Function.Injective (L.ad R) := fun x y eq => regular <| dotProduct_eq _ _ fun w => by
  simp only [dotProduct_comm _ w, dotProduct_killing_mulVec_eq_trace, eq]

variable (L) in
/-- The Killing form of the Lie lattice is nondegenerate: its Gram matrix has nonzero determinant.
By Cartan's criterion this says that `𝔤_ℚ` is semisimple. -/
def IsKilling : Prop := (L.killing ℤ).det ≠ 0

theorem IsKilling.det_ne_zero (hL : L.IsKilling) : (L.killing ℤ).det ≠ 0 := hL

/-- Nondegeneracy of the Killing form can be tested over any ring of characteristic zero. -/
theorem isKilling_iff_det_ne_zero (R : Type) [CommRing R] [CharZero R] :
    L.IsKilling ↔ (L.killing R).det ≠ 0 := by
  rw [det_killing_eq_intCast, Int.cast_ne_zero, IsKilling]

/-- A nondegenerate Killing form has an invertible Gram matrix over every commutative `ℚ`-algebra,
because its determinant is a nonzero integer. -/
theorem IsKilling.isUnit_killing (hL : L.IsKilling) (R : Type) [CommRing R] [Algebra ℚ R] :
    IsUnit (L.killing R) := by
  rw [isUnit_iff_isUnit_det, det_killing_eq_intCast, ← map_intCast (algebraMap ℚ R)]
  exact (Int.cast_ne_zero.2 hL).isUnit.map _

/-- If the Killing form is nondegenerate, `ad` is injective over every domain of characteristic
zero. -/
theorem IsKilling.ad_injective (hL : L.IsKilling) (K : Type) [CommRing K]
    [IsDomain K] [CharZero K] : Function.Injective (L.ad K) :=
  L.ad_injective (mulVec_injective_of_det_ne_zero ((isKilling_iff_det_ne_zero K).1 hL))

end Ring

/-! ### Subspaces -/

/-- A Lie homomorphism `α` satisfies `[α U, α V] = α [U, V]`. -/
theorem IsHom.bracket_map {L : LieLattice n} {m : ℕ} {L' : LieLattice m}
    {α : Matrix (Fin m) (Fin n) R} (hα : L.IsHom L' α) (U V : Submodule R (Fin n → R)) :
    ⁅U.map α.mulVecLin, V.map α.mulVecLin⁆ = ⁅U, V⁆.map α.mulVecLin :=
  (Submodule.map_bracket fun a _ b _ ↦ hα.mulVec_lie a b).symm

/-! ### Extension of scalars -/

section Extension

variable {L} {F K : Type} [Field F] [CommRing K] [Algebra F K] {U V W : Submodule F (Fin n → F)}
  {x z : Fin n → K}

/-- The transporter `{z | [U, z] ⊆ W}` commutes with extension of scalars. -/
theorem transporter_piBaseChange :
    (U.piBaseChange K).transporter (W.piBaseChange K) = (U.transporter W).piBaseChange K :=
  have eq : U.transporter W = ⨅ a ∈ U, W.comap (L.ad F a).mulVecLin := by
    simp [Submodule.ext_iff, mem_transporter]
  .symm <| Submodule.ext fun z ↦ calc
    _ ↔ ∀ a ∈ U, ⁅algebraMap F K ∘ a, z⁆ ∈ W.piBaseChange K := by
        simp [eq, Submodule.piBaseChange_iInf, Submodule.mem_piBaseChange_comap_iff, L.map_ad]
    -- the condition is linear in `a`, by antisymmetry
    _ ↔ U.piBaseChange K ≤ (W.piBaseChange K).comap (L.ad K z).mulVecLin := by
        simp [Submodule.piBaseChange_le, ← lie_skew z, -lie_skew]

/-- If `[U, V] ⊆ W`, the same inclusion holds for the spans over `K`. -/
theorem lie_mem_of_mem_piBaseChange (le : ∀ a ∈ U, ∀ b ∈ V, ⁅a, b⁆ ∈ W)
    (hx : x ∈ U.piBaseChange K) (hz : z ∈ V.piBaseChange K) : ⁅x, z⁆ ∈ W.piBaseChange K :=
  transporter_piBaseChange.ge (Submodule.piBaseChange_mono le hx) z hz

variable (L K U V) in
/-- Brackets commute with extension of scalars. -/
theorem bracket_piBaseChange :
    ⁅U.piBaseChange K, V.piBaseChange K⁆ = ⁅U, V⁆.piBaseChange K := by
  rw [U.lie_eq_span, Submodule.piBaseChange_span,
    Set.image_image2_distrib (L.comp_lie · · (algebraMap F K))]
  exact Submodule.map₂_span_span ..

variable (K) in
/-- The span over `K` of a subalgebra is a subalgebra. -/
theorem _root_.Submodule.IsSubalgebra.piBaseChange (hU : U.IsSubalgebra) :
    (U.piBaseChange K).IsSubalgebra :=
  fun _ hx _ hz => lie_mem_of_mem_piBaseChange hU hx hz

/-- The span over `K` of an ideal is an ideal. -/
theorem _root_.Submodule.IsIdeal.piBaseChange (hU : U.IsIdeal) : (U.piBaseChange K).IsIdeal :=
  ⟨le_top, fun _ _ _ ↦ lie_mem_of_mem_piBaseChange hU.normalizes (by simp)⟩

variable (L K U) in
/-- Centralisers commute with extension of scalars. -/
theorem centralizer_piBaseChange :
    (U.piBaseChange K).centralizer = U.centralizer.piBaseChange K := by
  rw [← transporter_piBaseChange, Submodule.piBaseChange_bot]

variable (L K U) in
/-- Orthogonal complements commute with extension of scalars. -/
theorem killingPerp_piBaseChange :
    L.killingPerp (U.piBaseChange K) = (L.killingPerp U).piBaseChange K := by
  rw [← perp_piBaseChange, map_killing]

/-- The spans of commuting subspaces commute. -/
theorem lie_eq_zero_of_le_centralizer (le : V ≤ U.centralizer)
    (hx : x ∈ U.piBaseChange K) (hz : z ∈ V.piBaseChange K) : ⁅x, z⁆ = 0 :=
  mem_centralizer_iff.1 ((L.centralizer_piBaseChange K U).ge (Submodule.piBaseChange_mono le hz))
    x hx

/-- If a matrix `M` commutes with `ad a` for all `a ∈ U`, then `tr (ad x M) = 0` for all
`x ∈ [U, V]`. -/
theorem trace_ad_mul_eq_zero_of_commute {U V : Submodule K (Fin n → K)}
    {M : Matrix (Fin n) (Fin n) K} (mem : x ∈ ⁅U, V⁆)
    (commute : ∀ a ∈ U, Commute (L.ad K a) M) : (L.ad K x * M).trace = 0 := by
  let τ := traceLinearMap _ K K ∘ₗ .mulRight K M ∘ₗ L.ad K
  exact (lie_le_iff (W := τ.ker)).2
    (fun a ha b _ ↦ by simp [τ, trace_ad_lie_mul, (commute a ha).eq]) mem

end Extension

/-! ### Orthogonal complements over a field -/

section Complement

variable {L} {K : Type} [Field K] {V : Submodule K (Fin n → K)}

/-- If the Killing form is nondegenerate, every subspace is the orthogonal complement of its
orthogonal complement. -/
theorem killingPerp_killingPerp (perfect : IsUnit (L.killing K)) (V : Submodule K (Fin n → K)) :
    L.killingPerp (L.killingPerp V) = V :=
  perp_perp perfect L.isSymm_killing V

variable (hV : (L.killing K).NondegenerateOn V) (E : Type) [Field E] [Algebra K E]

variable (V) in
/-- The orthogonal projection onto `V` commutes with extension of the field. -/
theorem map_proj : (L.proj V).map (algebraMap K E) = L.proj (V.piBaseChange E) := by
  rw [map_orthogonalProj, map_killing]

include hV

/-- If the Killing form is nondegenerate on `V`, it is so on the span of `V` over an extension
field. -/
theorem nondegenerateOn_piBaseChange : (L.killing E).NondegenerateOn (V.piBaseChange E) :=
  L.map_killing (algebraMap K E) ▸ hV.piBaseChange E

variable {z : Fin n → K} (normalizes : ∀ x ∈ V, ⁅z, x⁆ ∈ V)
include normalizes

omit hV in
/-- If `z` normalises `V`, then `ad z` commutes with the orthogonal projection onto `V`. -/
theorem commute_ad_proj : Commute (L.ad K z) (L.proj V) :=
  commute_orthogonalProj_of_skew (L.transpose_ad_mul_killing z) normalizes

omit hV in
/-- The same on vectors: `p [z, x] = [z, p x]` for the orthogonal projection `p` onto `V`. -/
theorem orthogonalProj_ad_comm (x : Fin n → K) : L.proj V *ᵥ ⁅z, x⁆ = ⁅z, L.proj V *ᵥ x⁆ := by
  simpa [← mulVec_mulVec] using congr($((commute_ad_proj normalizes).symm.eq) *ᵥ x)

/-- If the Killing form is nondegenerate on a subalgebra `V` and `z` normalises `V`, then `z` minus
its orthogonal projection to `V` centralises `V`. -/
theorem sub_proj_mem_centralizer (subalgebra : V.IsSubalgebra) :
    z - L.proj V *ᵥ z ∈ V.centralizer :=
  -- For `x ∈ V` the projection `p` commutes with `ad x` and fixes `[x, z] ∈ V`:
  -- `[x, p z] = [x, z]`.
  mem_centralizer_iff.2 fun x hx ↦ by
    rw [lie_sub, ← orthogonalProj_ad_comm (subalgebra x hx),
      hV.orthogonalProj_eq_self_iff.2 (lie_mem_comm.1 (normalizes x hx)), sub_self]

omit normalizes in
/-- If the Killing form is nondegenerate on a subalgebra `V`, the normaliser of `V` is the sum of
`V` and its centraliser. -/
theorem normalizer_eq_sup_centralizer (subalgebra : V.IsSubalgebra) :
    V.normalizer = V ⊔ V.centralizer :=
  le_antisymm (fun z normalizes ↦ Submodule.mem_sup.2 ⟨_, orthogonalProj_mem z, _,
      sub_proj_mem_centralizer hV normalizes subalgebra, add_sub_cancel ..⟩)
    (sup_le subalgebra centralizer_le_normalizer)

end Complement

/-! ### Real spans of centralisers -/

/-- A real vector commutes with a rational vector `c` if and only if it lies in the real span of the
rational centraliser of `c`. -/
theorem mem_realSpan_centralizer_span_singleton_iff {L : LieLattice n} {c : Fin n → ℚ}
    {z : Fin n → ℝ} : z ∈ (ℚ ∙ c).centralizer.realSpan ↔ ⁅z, (↑) ∘ c⁆ = 0 := by
  rw [Submodule.realSpan, ← centralizer_piBaseChange, Submodule.piBaseChange_span,
    Set.image_singleton]
  exact mem_centralizer_span_singleton_iff

end LieLattice
