import Lib.Complex.Holomorphic.LeftInverse
import Lib.Theta.Basic

/-!
# Coordinates on Siegel space

This file gives Siegel space, the set of complex symmetric matrices `τ` with positive definite
imaginary part, its holomorphic coordinates. They are the entries of `τ`, indexed by unordered pairs
of elements of `ι` (`coord`, with inverse `coord.invFun`). They identify Siegel space with an open
convex subset of a complex vector space (`isOpenEmbedding_coord`, `convex_range_coord`), so it is
connected. The files on theta series, on the Bergman metric and on families of tori differentiate
with respect to the entries of `τ` in these coordinates.
-/

open Complex Matrix
open scoped Real

noncomputable section

variable {ι : Type} {R : Type*} [Semiring R]

/-! ### Matrices -/

/-- The symmetric matrix whose entry `(j, k)` is the value of `s` at the unordered pair of `j` and
`k`. -/
def Matrix.ofSym2 : (Sym2 ι → R) →ₗ[R] Matrix ι ι R where
  toFun s := .of fun j k => s s(j, k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem Matrix.ofSym2_apply (s : Sym2 ι → R) (j k) : ofSym2 s j k = s s(j, k) := rfl

theorem Matrix.isSymm_ofSym2 (s : Sym2 ι → R) : (ofSym2 s).IsSymm :=
  .ext fun _ _ => congrArg s Sym2.eq_swap

theorem Matrix.ofSym2_injective : Function.Injective (ofSym2 (ι := ι) (R := R)) :=
  fun _ _ h => funext <| Sym2.ind fun j k => congrFun₂ h j k

theorem Matrix.continuous_ofSym2 [TopologicalSpace R] : Continuous (ofSym2 (ι := ι) (R := R)) :=
  continuous_matrix fun j k => continuous_apply s(j, k)

/-! ### The coordinates and the topology -/

namespace SiegelSpace

/-- The entries of the period matrix `τ`, indexed by unordered pairs. These are holomorphic
coordinates on Siegel space. -/
def coord (τ : SiegelSpace ι) : Sym2 ι → ℂ :=
  Sym2.lift ⟨fun j k => τ.val j k, fun j k => τ.isSymm.apply k j⟩

variable (τ : SiegelSpace ι)

@[simp] theorem ofSym2_coord : ofSym2 τ.coord = τ.val := rfl

/-- The points of Siegel space are the symmetric matrices with positive definite imaginary part. -/
theorem mem_range_coord {s : Sym2 ι → ℂ} : s ∈ Set.range coord ↔ ((ofSym2 s).map im).PosDef :=
  ⟨fun ⟨τ, eq⟩ => eq ▸ τ.posDef_im, fun h => ⟨⟨_, isSymm_ofSym2 s, h⟩, ofSym2_injective rfl⟩⟩

/-- Siegel space is convex in the coordinates, as positive definite matrices form a convex cone. -/
theorem convex_range_coord : Convex ℝ (Set.range (coord (ι := ι))) := by
  have cone : Convex ℝ {A : Matrix ι ι ℝ | A.PosDef} :=
    convex_iff_forall_pos.2 fun _ hA _ hB _ _ ha hb _ => (hA.out.smul ha).add (hB.out.smul hb)
  -- The range is the preimage of this cone under the real linear map `s ↦ Im (ofSym2 s)`.
  let imaginary : (Sym2 ι → ℂ) →ₗ[ℝ] Matrix ι ι ℝ := ofSym2 ∘ₗ imLm.compLeft (Sym2 ι)
  have preimage : Set.range coord = imaginary ⁻¹' {A | A.PosDef} :=
    Set.ext fun _ => mem_range_coord
  exact preimage ▸ cone.linear_preimage imaginary

@[fun_prop]
theorem continuous_val : Continuous (val (ι := ι)) := continuous_induced_dom

@[fun_prop]
theorem continuous_imPart : Continuous (imPart (ι := ι)) := continuous_val.matrix_map continuous_im

/-- The diagonal period matrix `i diag y`, for positive `y`. The base point of Siegel space is
`imDiagonal 1 = i · 1`. -/
def imDiagonal [DecidableEq ι] (y : ι → ℝ) (pos : ∀ i, 0 < y i := by simp) : SiegelSpace ι where
  val := diagonal fun i => y i * I
  isSymm := isSymm_diagonal _
  posDef_im := by simpa using PosDef.diagonal pos

instance [DecidableEq ι] : Nonempty (SiegelSpace ι) := ⟨imDiagonal 1⟩

variable [Fintype ι]

theorem isOpen_range_coord : IsOpen (Set.range (coord (ι := ι))) := by
  have cont : Continuous fun s : Sym2 ι → ℂ => (ofSym2 s).map im :=
    continuous_ofSym2.matrix_map continuous_im
  simp only [isOpen_iff_eventually, mem_range_coord]
  intro s hs
  filter_upwards [(cont.tendsto s).eventually hs.eventually_posDef] with t posDef_of_symm
  exact posDef_of_symm (isHermitian_iff_isSymm.2 ((isSymm_ofSym2 t).map _))

/-- There is an `s > 0` such that `v·(Im τ')v ≥ s v·v` for all `τ'` near `τ` and all real `v`. -/
theorem exists_eventually_le_imPart :
    ∃ s > (0 : ℝ), ∀ᶠ τ' in nhds τ, ∀ v : ι → ℝ, s * (v ⬝ᵥ v) ≤ v ⬝ᵥ τ'.imPart *ᵥ v := by
  obtain ⟨c, pos, le⟩ := τ.posDef_im.exists_pos_mul_dotProduct_self_le
  refine ⟨c / 2, half_pos pos, ?_⟩
  filter_upwards [continuous_imPart.tendsto τ τ.posDef_im.eventually_le_two_mul] with τ' near v
  linarith [le v, near v]

/-- **Coordinates on Siegel space.** The entries of the period matrix embed Siegel space as an open
subset of `Sym2 ι → ℂ`. -/
theorem isOpenEmbedding_coord : Topology.IsOpenEmbedding (coord (ι := ι)) := by
  have val_embedding : Topology.IsEmbedding (val (ι := ι)) :=
    Function.Injective.isEmbedding_induced fun _ _ => SiegelSpace.ext
  have cont : Continuous (coord (ι := ι)) :=
    continuous_pi <| Sym2.ind fun j k => continuous_val.matrix_elem j k
  -- The embedding `val` factors as `ofSym2 ∘ coord`.
  exact ⟨.of_comp cont continuous_ofSym2 val_embedding, isOpen_range_coord⟩

variable [DecidableEq ι]

/-- The polarization form of `i diag y` is `diag (y, y⁻¹)`. -/
theorem polarizationForm_imDiagonal {y : ι → ℝ} (pos : ∀ i, 0 < y i) :
    (imDiagonal y pos).polarizationForm = diagonal (Sum.elim y y⁻¹) := by
  have inv_eq : (diagonal y)⁻¹ = diagonal y⁻¹ := inv_eq_left_inv (by simp [(pos _).ne'])
  simp [polarizationForm_eq_conj_fromBlocks_imPart, imPart, imDiagonal, inv_eq]

/-- Siegel space is connected, being convex in the coordinates. -/
instance : ConnectedSpace (SiegelSpace ι) where
  isPreconnected_univ := by
    rw [← isOpenEmbedding_coord.isInducing.isPreconnected_image, Set.image_univ]
    exact convex_range_coord.isPreconnected
  toNonempty := inferInstance

/-- The inverse `coord.invFun` of the coordinates recovers a point from its entries. -/
@[simp] theorem invFun_coord : coord.invFun τ.coord = τ :=
  Function.leftInverse_invFun isOpenEmbedding_coord.injective τ

end SiegelSpace

end
