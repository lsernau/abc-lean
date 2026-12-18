import Lib.GeometryOfNumbers.SmallKernel
import Lib.Hermitian.Slice.Denominator
import Lib.MixedDomain.Product

/-!
# Subalgebras spanned by integer vectors of bounded size

This file bounds the size of spanning vectors of a rational subalgebra under the usual operations,
and counts such subalgebras. Let `M` be a mixed Shimura datum with Lie algebra
`P = ℚ w ⊕ 𝔢 ⊕ V ⊕ W`; its size bounds its dimensions, structure constants and base point
(`SizeLE`). Bounds are values `σ s` of a growth scale, in which a step in `s` allows raising a bound
to the power `σ.dim s`, and the data have size at most `σ.dim s`. Small means at most `σ (s + c)`
for an absolute constant `c`; a subalgebra is small if small integer vectors span it
(`Submodule.SpanSizeLE`).

Graded parts and normalisers of small subalgebras are small, as are their images under morphisms
with small matrices: each is the solution set or the image of a linear system with small integer
coefficients. The number of small subalgebras is small, and hence so is the number of special
subvarieties of small complexity (`encard_isSpecialOfComplexityLE_le`). Reduction theory
(`Lib.MixedDomain.Reduction.Basic`) and the degree bounds of `Lib.MixedDomain.Model` use these
estimates.
-/

open Matrix Module

noncomputable section

namespace PolarizedMixedDatum

variable {n n' : ℕ} {α α' β β' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β'] {M : PolarizedMixedDatum n α β}
  {M' : PolarizedMixedDatum n' α' β'} {U V : LieSubalgebra ℚ (M.LieAlg ℚ)} {p : M.Point} {B B' : ℕ}
  {σ : GrowthScale} {s b b' : ℕ}

/-! ### Sizes of data -/

theorem SizeLE.mono (size : M.SizeLE b) (le : b ≤ b') : M.SizeLE b' where
  card_α := size.card_α.trans le
  card_β := size.card_β.trans le
  ρ i j j' := (size.ρ i j j').trans le
  pure := size.pure.mono le

variable (M) in
/-- For every growth scale `σ`, the unbounded sequence `σ.dim s` bounds the ranks, structure
constants and base point of `M` (`SizeLE`) for all large `s`. So the effective bounds apply to each
datum. -/
theorem eventually_sizeLE (σ : GrowthScale) : ∀ᶠ s in .atTop, M.SizeLE (σ.dim s) := by
  obtain ⟨g, lattice⟩ := M.pure.toLieLattice.exists_sizeLE
  have large : ∀ᶠ b : ℕ in Filter.atTop, g ≤ b ∧ ‖M.pure.base‖ ≤ b ∧
      Fintype.card α + Fintype.card α ≤ b ∧ Fintype.card β ≤ b ∧
      ∀ i j j', (M.ρ i j j').natAbs ≤ b := by
    simp only [Filter.eventually_and, Filter.eventually_all, Filter.eventually_ge_atTop,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop, implies_true, and_self]
  filter_upwards [large] with b ⟨g_le, base, card_α, card_β, ρ⟩
  have size : M.SizeLE b := { pure := ⟨lattice.mono g_le, base⟩, card_α, card_β, ρ }
  exact size.mono (by small)

theorem SizeLE.norm_base_le (size : M.SizeLE (σ.dim s)) : ‖M.pure.base‖ ≤ σ s :=
  size.pure.norm_base_le.trans (mod_cast σ.dim_le_size s)

/-- The product of two data of size at most `b` has size at most `2 b`. -/
theorem SizeLE.prod (size : M.SizeLE b) (size' : M'.SizeLE b) : (M.prod M').SizeLE (2 * b) := by
  have left : M.SizeLE (2 * b) := size.mono (by omega)
  have right : M'.SizeLE (2 * b) := size'.mono (by omega)
  -- Dimensions add, and an entry of the product is an entry of a factor, or zero.
  exact
    { card_α := by grw [Fintype.card_sum, add_add_add_comm, size.card_α, size'.card_α, two_mul]
      card_β := by grw [Fintype.card_sum, size.card_β, size'.card_β, two_mul]
      ρ i := by induction i using Fin.addCases <;>
        simp [PolarizedMixedDatum.prod, directSum_apply, left.ρ, right.ρ]
      pure := size.pure.prod size'.pure }

/-- The Lie algebra of a datum of size at most `σ.dim s` has dimension at most `σ.dim (s + 2)`. -/
theorem SizeLE.card_index_le (size : M.SizeLE (σ.dim s)) :
    Fintype.card M.Index ≤ σ.dim (s + 2) := by
  have four_mul_le := GrowthScale.two_pow_mul_le_dim (le_refl (σ.dim s)) 2
  simp only [Fintype.card_unit, Fintype.card_sum, Fintype.card_fin]
  linarith [σ.two_le_dim s, size.pure.dim_le, size.card_α, size.card_β]

/-! ### Small matrices -/

/-- The Gram matrices of the bracket `V × V → W` have entries at most `σ (s + 5)`, because those of
the polarisation `J` and of the endomorphisms `ε` are at most `1` in every datum (`natAbs_ε_le`). -/
theorem SizeLE.natAbs_ψ_le (size : M.SizeLE (σ.dim s)) (k i j) :
    (M.ψ k i j).natAbs ≤ σ (s + 5) := by
  have ε_le (i j) := (M.natAbs_ε_le k i j).trans (σ.one_le s)
  simp only [ψ, Matrix.sub_apply, Matrix.mul_apply, transpose_apply]
  small [σ.natAbs_J_le s (ι := α), size.card_α]

open LieAlg

/-- The structure constants of `P`, the entries of the matrices of `ad e` for the basis vectors `e`,
are at most `σ (s + 5)` in absolute value. -/
theorem SizeLE.natAbs_adMatrix_single_le (size : M.SizeLE (σ.dim s)) (k i j) :
    (M.adMatrix ℤ (Pi.single k 1) i j).natAbs ≤ σ (s + 5) := by
  -- The entry is coordinate `i` of `[e_k, e_j]`. Place each index in a summand of `P`; the entry
  -- vanishes except for the eight brackets below, where the weights add.
  obtain _ | _ | _ | _ := i <;> obtain _ | _ | _ | _ := k <;> obtain _ | _ | _ | _ := j <;>
    simp [adMatrix, Bracket.bracket, LieAlg.mk, t, x, v, LieAlg.s, LieLattice.ad_eq_sum, rep_apply,
      pairing_apply, mulVec, dotProduct, Pi.single_apply, -Fintype.sum_sum_type]
  · small [size.pure.natAbs_le] -- `[𝔢, 𝔢]`: a structure constant of `𝔢`
  · small -- `[w, V]`: `0` or `1`
  · small [size.ρ] -- `[𝔢, V]`: an entry of `ρ`
  · small -- `[V, w]`: `0` or `-1`
  · small [size.ρ] -- `[V, 𝔢]`: an entry of `-ρ`
  · small -- `[w, W]`: `0` or `2`
  · small [size.natAbs_ψ_le] -- `[V, V]`: an entry of `ψ`
  · small -- `[W, w]`: `0` or `-2`

/-- If the integer vector `c` has entries at most `σ s`, the matrix of `ad c` has entries at most
`σ (s + 8)`, in absolute value. -/
theorem SizeLE.natAbs_adMatrix_le (size : M.SizeLE (σ.dim s)) {c : M.LieAlg ℤ}
    (hc : ∀ i, (c i).natAbs ≤ σ s) (i j) : (M.adMatrix ℤ c i j).natAbs ≤ σ (s + 8) := by
  simp only [adMatrix_eq_sum c, Matrix.sum_apply, Matrix.smul_apply, map_apply, Int.cast_id]
  small [size.natAbs_adMatrix_single_le, size.pure.dim_le, size.card_α, size.card_β]

namespace Hom

/-- The morphism `φ` has size at most `b`: the entries of its integer matrix on the Lie algebras are
at most `b` in absolute value. -/
abbrev SizeLE (φ : M.Hom M') (b : ℕ) : Prop := ∀ i j, (φ.matrix i j).natAbs ≤ b

theorem SizeLE.mono {φ : M.Hom M'} (hφ : φ.SizeLE b) (le : b ≤ b') : φ.SizeLE b' :=
  fun i j => (hφ i j).trans le

/-- The morphism that is given on `𝔢`, `V` and `W` by integer matrices with entries at most `b`,
where `b ≥ 1`, has size at most `b`. -/
theorem sizeLE_blockDiagonal {γ g c pure rep pairing} (one_le : 1 ≤ b)
    (hγ : ∀ i j, (γ i j).natAbs ≤ b) (hg : ∀ i j, (g i j).natAbs ≤ b)
    (hc : ∀ i j, (c i j).natAbs ≤ b) :
    (blockDiagonal γ g c pure rep pairing : M.Hom M').SizeLE b := by
  simp [SizeLE, blockDiagonal, *]

theorem sizeLE_fst : (fst M M').SizeLE (σ s) := by
  apply sizeLE_blockDiagonal <;> simp [symplecticComap, (natAbs_one_apply_le ..).trans, σ.one_le]

theorem sizeLE_snd : (snd M M').SizeLE (σ s) := by
  apply sizeLE_blockDiagonal <;> simp [symplecticComap, (natAbs_one_apply_le ..).trans, σ.one_le]

end Hom

/-! ### Small subalgebras -/

/-- If `H ⊆ 𝔢`, `A ⊆ V` and `L ⊆ W` are spanned by vectors of size at most `σ s`, then so is the
subalgebra `T ⊕ H ⊕ A ⊕ L`, where `T` is zero or the line of the grading element `w`. The arguments
`pure`, `acts` and `pairs` say that this sum is closed under brackets. -/
theorem spanSizeLE_graded {T H A L pure acts pairs} (hH : H.SpanSizeLE (σ s))
    (hA : A.SpanSizeLE (σ s)) (hL : L.SpanSizeLE (σ s)) :
    (graded (M := M) (H := H) (B := A) (L := L) T pure acts pairs).SpanSizeLE (σ s) := by
  have hT : (T.comap (.proj (φ := fun _ => ℚ) ())).SpanSizeLE (σ s) := by
    obtain rfl | rfl := eq_bot_or_eq_top T
    · exact fun a ha => (show a = 0 from funext fun _ => ha) ▸ zero_mem _
    · exact Submodule.spanSizeLE_top
  exact hT.sum (hH.sum (hA.sum hL))

section Size

variable (size : M.SizeLE (σ.dim s))
include size

/-- At most `σ (s + 10)` subalgebras are spanned by vectors of size at most `σ s`. -/
theorem encard_spanSizeLE_le :
    {U : LieSubalgebra ℚ (M.LieAlg ℚ) | U.SpanSizeLE (σ s)}.encard ≤ σ (s + 10) :=
  calc _ ≤ {W : Submodule ℚ (M.Index → ℚ) | W.SpanSizeLE (σ (s + 6))}.encard :=
        Set.encard_le_encard_of_injOn (fun U hU => hU.out.mono (by small))
          LieSubalgebra.toSubmodule_injective.injOn
    _ ≤ σ (s + 10) := Submodule.encard_spanSizeLE_le (by small [size.card_index_le])

/-- Let `U` be spanned by vectors of size at most `σ s`, and let `N` be the space of the vectors
whose coordinates in `T` vanish. The projection of `U ∩ N` to the coordinates listed by `e` is
spanned by vectors of size at most `σ (s + 10)`. The three graded parts of `U` are of this form. -/
theorem _root_.Submodule.SpanSizeLE.map_inf (hU : U.SpanSizeLE (σ s)) (T : Set M.Index)
    {N} (mem_iff : ∀ a, a ∈ N ↔ ∀ i ∈ T, a i = 0) {κ : Type} (e : κ → M.Index) :
    ((U.toSubmodule ⊓ N).map (.funLeft ℚ ℚ e)).SpanSizeLE (σ (s + 10)) := by
  obtain rfl : N = .pi T fun _ => ⊥ := Submodule.ext mem_iff
  exact (((hU.mono (by small)).inf (Submodule.spanSizeLE_pi_bot T)
    size.card_index_le).map_funLeft e).mono (by small)

theorem _root_.Submodule.SpanSizeLE.purePart (hU : U.SpanSizeLE (σ s)) :
    (purePart U).SpanSizeLE (σ (s + 10)) :=
  hU.map_inf size {.inl ()} (by simp [t]) _

theorem _root_.Submodule.SpanSizeLE.abelianPart (hU : U.SpanSizeLE (σ s)) :
    (abelianPart U).SpanSizeLE (σ (s + 10)) :=
  hU.map_inf size (Set.range (.inr ∘ .inr))ᶜ (by simp [t, x, funext_iff, Unique.forall_iff]) _

theorem _root_.Submodule.SpanSizeLE.toricPart (hU : U.SpanSizeLE (σ s)) :
    (toricPart U).SpanSizeLE (σ (s + 10)) :=
  hU.map_inf size (Set.range (.inr ∘ .inr ∘ .inr))ᶜ
    (by simp [t, x, v, funext_iff, Unique.forall_iff, and_assoc]) _

/-! ### Images, normalisers and graphs -/

/-- The image of a subalgebra spanned by vectors of size at most `σ s`, under a morphism of size at
most `σ s`, is spanned by vectors of size at most `σ (s + 4)`. -/
theorem Hom.SizeLE.spanSizeLE_map {φ : M.Hom M'} (hφ : φ.SizeLE (σ s))
    (hU : U.SpanSizeLE (σ s)) : (U.map φ.lie).SpanSizeLE (σ (s + 4)) :=
  (hU.mono (by small)).map size.card_index_le (hφ.mono (by small))

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- The normaliser of a subalgebra spanned by vectors of size at most `σ s` is spanned by vectors of
size at most `σ (s + 20)`. -/
theorem _root_.Submodule.SpanSizeLE.normalizer (hU : U.SpanSizeLE (σ s)) :
    U.normalizer.SpanSizeLE (σ (s + 20)) := by
  -- The normaliser is a transporter: it holds the vectors that all `ad z`, `z ∈ U`, map into `U`.
  let ad := (M.adMatrix ℚ).toLinearMap
  have mem_iff (a) : a ∈ U.normalizer ↔ ∀ z ∈ U, ad z *ᵥ a ∈ U := by
    simpa [ad] using U.mem_normalizer_iff' a
  -- At the level `s + 8` the matrices of the small generators are small, and so are the rank and
  -- `U`.
  have card : Fintype.card M.Index ≤ σ.dim (s + 8) := by small [size.card_index_le]
  have target : U.SpanSizeLE (σ (s + 8)) := hU.mono (by small)
  exact (target.of_mem_iff_forall_mulVec_mem card card hU ad (map_adMatrix · (Int.castRingHom ℚ))
    (fun _ => size.natAbs_adMatrix_le) mem_iff).mono (by small)

/-- The correspondence that applies a morphism `φ : M → M'` and then projects along the slices of
`U'` to the special subdomain of `C` is given by a subalgebra for `M × M'` (`projectionGraph`),
which is small if the data are. Let `σ.dim s` bound `M` and `M'`, and let `σ s` bound the entries of
the matrix of `φ` and of integer vectors that span `U'` and `C`. Then integer vectors with entries
at most `σ (s + 40)` span this subalgebra. -/
theorem Hom.spanSizeLE_projectionGraph (size' : M'.SizeLE (σ.dim s))
    {U' C : LieSubalgebra ℚ (M'.LieAlg ℚ)} (hU' : U'.SpanSizeLE (σ s)) {φ : M.Hom M'}
    (hφ : φ.SizeLE (σ s)) (hC : C.SpanSizeLE (σ s)) :
    (φ.projectionGraph U' C).SpanSizeLE (σ (s + 40)) := by
  -- It is the intersection of two preimages of small spaces under small matrices.
  have card : Fintype.card (M.prod M').Index ≤ σ.dim (s + 7) := by
    small [((size.prod size').mono (σ.two_mul_dim_le s)).card_index_le]
  have target : (U'.normalizer ⊓ C).SpanSizeLE (σ (s + 26)) :=
    (hU'.normalizer size').inf (hC.mono (by small)) (by small [size'.card_index_le])
  let δ := (φ.lie.comp (fst M M').lie).toLinearMap - (snd M M').lie.toLinearMap
  let A := φ.matrix * (fst M M').matrix - (snd M M').matrix
  have δ_eq : δ = (A.map (↑)).mulVecLin :=
    LinearMap.ext fun a => by simp [δ, A, lie_apply, map_mul_intCast, Matrix.map_sub]
  have A_le (i j) : (A i j).natAbs ≤ σ (s + 26) := by
    have first : (fst M M').SizeLE (σ s) := sizeLE_fst
    have second : (snd M M').SizeLE (σ s) := sizeLE_snd
    simp only [A, Matrix.sub_apply, Matrix.mul_apply]
    small [size.pure.dim_le, size.card_α, size.card_β]
  have congruent : (U'.toSubmodule.comap δ).SpanSizeLE (σ (s + 34)) :=
    δ_eq ▸ .comap (hU'.mono (by small)) (by small) (by small [size'.card_index_le]) A_le
  have preimage : ((U'.normalizer ⊓ C).comap (snd M M').lie).SpanSizeLE (σ (s + 34)) :=
    target.comap (by small) (by small [size'.card_index_le]) sizeLE_snd
  exact preimage.inf congruent (by small)

end Size

/-! ### Special sets of bounded complexity -/

variable {Γ : Subgroup M.Aut} {S : Set M.Point}

theorem IsSpecialOfComplexityLE.mono (hS : IsSpecialOfComplexityLE Γ S B) (le : B ≤ B') :
    IsSpecialOfComplexityLE Γ S B' :=
  hS.imp fun _ ⟨nonempty, small, eq⟩ => ⟨nonempty, small.mono le, eq⟩

/-- **Counting special sets.** For a datum of size at most `σ.dim s` and any `Γ`, there are at most
`σ (s + 10)` special sets (preimages of special subvarieties) of complexity at most `σ s`. -/
theorem encard_isSpecialOfComplexityLE_le (size : M.SizeLE (σ.dim s)) :
    {S | IsSpecialOfComplexityLE Γ S (σ s)}.encard ≤ σ (s + 10) := by
  -- Each is the orbit of the special subdomain of a small subalgebra.
  grw [← encard_spanSizeLE_le size, ← Set.encard_image_le (Zariski.orbit Γ ∘ specialSubdomain)]
  exact Set.encard_le_encard fun S ⟨U, _, small, eq⟩ => ⟨U, small, eq.symm⟩

end PolarizedMixedDatum

