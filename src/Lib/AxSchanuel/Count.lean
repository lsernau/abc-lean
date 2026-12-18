import Lib.AxSchanuel.LieAlgebra
import Lib.CommAlg.Affine.JacobianCriterion
import Lib.Elimination.Variety.GenericSection
import Lib.LinearAlgebra.Rank.Basic

/-!
# The count of vector fields in the Ax–Schanuel theorem

This file proves the dimension inequality behind the Ax–Schanuel theorem for period maps, by
differential algebra. Take a covering space of an algebraic variety (the base) with group `G`, a
monodromy representation `τ` of `G` with irreducible Zariski closure, and a *patch*: a holomorphic
curve or domain in the covering space with Zariski dense image in the base (`DensePatch`). Let `c`
be the matrix function with the value `τ γ⁻¹` on the translate of the patch by `γ⁻¹`. The constant
matrices of the form `c⁻¹ D c`, with `D` a vector field, form a Lie algebra `𝔥`; it plays the part
of that of the algebraic monodromy group.

Main result (`DensePatch.ax_schanuel`): let `F` be a family of subspaces that transforms by `τ` and
is the image of one projection matrix of functions on the covering space
(`IsEquivariantProjection`), such as a step of the Hodge filtration. Let `N` be a matrix of
polynomials in functions `u` on the patch that lie on an algebraic curve, and `ν` a section of `F`
with `N ν = 0`. Then at a general point `dim N (𝔥 ν + F) ≤ dim N F + dim base`. Idea: if `D`
annihilates `u`, differentiating `ν ∈ F` and `N ν = 0` gives `c⁻¹ D c ν ∈ F + W + ker N`, where by
the chain rule `W` is spanned by `dim base` vectors that do not depend on `D`. The demand on `D`
costs nothing: subtract a multiple of a vector field that annihilates `c`, which Ax's lemma
provides. Used in `Lib.AxSchanuel.Main`.

Reference: Blázquez-Sanz, Casale, Freitag, Nagloo, A differential approach to Ax-Schanuel I, 2021,
Thm 3.6.
-/

open Matrix Module MvPolynomial Set

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

noncomputable section

/-- The rank of the matrix `N` on a subspace `W`: the dimension of the image `N W`. -/
abbrev Matrix.rankOn {K ι κ : Type} [Field K] [Fintype κ] (N : Matrix ι κ K)
    (W : Submodule K (κ → K)) : ℕ :=
  finrank K (W.map N.mulVecLin)

/-- The rank of `N` on the column space of `Y` is the rank of `N Y`. -/
theorem Matrix.rankOn_range {K ι κ J : Type} [Field K] [Fintype κ] [Fintype J] (N : Matrix ι κ K)
    (Y : Matrix κ J K) : N.rankOn Y.mulVecLin.range = (N * Y).rank := by
  rw [rank, mulVecLin_mul, LinearMap.range_comp]

/-- The rank of `N` on the sum of a span and an image is the rank of one matrix. -/
theorem Matrix.rankOn_span_sup_range {K ι κ J : Type} [Field K] [Fintype κ] [Fintype J]
    (N : Matrix ι κ K) (v : J → κ → K) (Y : Matrix κ κ K) :
    N.rankOn (.span K (range v) ⊔ Y.mulVecLin.range) = (N * fromCols (of v)ᵀ Y).rank := by
  have columns : (fromCols (of v)ᵀ Y).col = Sum.elim v Y.col := by ext (_ | _) <;> rfl
  simp only [← rankOn_range, range_mulVecLin, columns, Sum.elim_range, Submodule.span_union]

/-- **The rank is lower semicontinuous.** Let `X` be a matrix over a commutative `ℂ`-algebra `M`,
and `φ` a point of `M` with values in a field over `ℂ`. At all such points off some hypersurface
that misses `φ`, the rank of `X` is at least its rank at `φ`. -/
theorem Matrix.exists_rank_map_le {M K ι κ : Type} [CommRing M] [Field K] [Algebra ℂ M]
    [Algebra ℂ K] [Fintype κ] (X : Matrix ι κ M) (φ : M →ₐ[ℂ] K) :
    ∃ m, φ m ≠ 0 ∧ ∀ {L : Type} [Field L] [Algebra ℂ L] (ψ : M →ₐ[ℂ] L),
      ψ m ≠ 0 → (X.map φ).rank ≤ (X.map ψ).rank := by
  -- Take a largest minor that is not zero at `φ`.
  obtain ⟨i, j, ne⟩ := le_rank_iff_exists_submatrix_det_ne_zero.1 (X.map φ).rank.le_refl
  refine ⟨(X.submatrix i j).det, by rwa [φ.map_det], fun ψ off => ?_⟩
  exact le_rank_iff_exists_submatrix_det_ne_zero.2 ⟨i, j, by rwa [ψ.map_det] at off⟩

namespace DensePatch

open Monodromy

variable {G A M σ n : Type} [Group G] [CommRing A] [IsDomain A] [Algebra ℂ A]
  [MulSemiringAction G A] [SMulCommClass G ℂ A] [CommRing M] [Algebra ℂ M] [Fintype σ]
  [Fintype n] [DecidableEq n] {τ : G →* Matrix n n ℂ} {𝒞 : DensePatch G A M σ}

/-- **A flat connection moves an equivariant subbundle in at most `dim base` directions.** Work over
the field `OrbitField` of functions on the translates of a patch, with the developing matrix `c`,
which is `τ γ⁻¹` on the translate indexed by `γ`. Let `C` be a family of projections on the covering
space whose images `τ` permutes (`IsEquivariantProjection`), and `Q` its restriction to the patch;
for a period domain the image is the Hodge step `F⁰`. Let `ν` lie in the image of `Q`. There are
vectors `w s`, one for each coordinate of the base, such that for each vector field `D` the
covariant derivative
`c⁻¹ (D c) ν + D ν` lies in the sum of this image and the span of the `w s`. -/
theorem exists_connection_mem_sup_span {C : Matrix n n A}
    (projection : IsEquivariantProjection τ C) {Q} (hQ : Q = (C.map 𝒞.ev).map (algebraMap ..)) {ν}
    (hν : Q *ᵥ ν = ν) : ∃ w : σ → n → OrbitField M τ, ∀ D ∈ 𝒞.vectorFields τ,
      (development M τ).logDerivative D *ᵥ ν + D ∘ ν ∈
        Q.mulVecLin.range ⊔ .span (OrbitField M τ) (range w) := by
  -- A projection `P = c Q V` onto the image of `c Q` comes from the covering space. So `D`
  -- differentiates it by the chain rule.
  obtain ⟨P₀, V₀, mul_eq₀, factor₀, mem⟩ := projection.exists_translates_mul_eq
  let ψ := (IsScalarTower.toAlgHom ℂ _ (OrbitField M τ)).comp (map τ 𝒞.ev)
  let P := P₀.map ψ
  let V := V₀.map ψ
  set c := development M τ
  have c_eq : ψ.mapMatrix (developingMatrix A τ).1 = c.1 := Matrix.ext fun _ _ =>
    congrArg (algebraMap (RationalFunction M τ) _) (RationalFunction.ext fun _ =>
      𝒞.ev.commutes _)
  obtain ⟨mul_eq, factor⟩ : P * (c.1 * Q) = c.1 * Q ∧ c.1 * Q * V = P := by
    simpa only [hQ, map_mul, c_eq] using!
      And.intro (congrArg ψ.mapMatrix mul_eq₀) (congrArg ψ.mapMatrix factor₀)
  -- As `Q ν = ν`, the vector `y = c ν` lies in the image of `c Q`, so `P y = y`.
  let y := c.1 *ᵥ ν
  have fixes : P *ᵥ y = y := by simpa [← mulVec_mulVec, hν] using congr($mul_eq *ᵥ ν)
  -- Let `P' s` be the partial derivatives of `P`. By the chain rule `D P = ∑ a s • P' s`, so by the
  -- Leibniz rule `D y = P (D y) + ∑ a s • P' s y`.
  let P' (s) := (P₀.map (derivation τ (𝒞.partialDeriv s))).map ψ
  refine ⟨fun s => c⁻¹.1 *ᵥ P' s *ᵥ y, fun D ⟨a, chain⟩ => ?_⟩
  have P_map : P.map D = ∑ s, a s • P' s := Matrix.ext fun i j => by
    simpa [Matrix.sum_apply] using! chain ⟨P₀ i j, mem i j⟩
  have derivative : D ∘ y = P *ᵥ D ∘ y + ∑ s, a s • P' s *ᵥ y := by
    simpa [fixes, P_map, sum_mulVec, smul_mulVec, add_comm] using D.comp_mulVec P y
  -- Here `P (D y) = c Q z` for `z = V (D y)`. The vector in question is `c⁻¹ (D y)`.
  let z := V *ᵥ D ∘ y
  have P_mulVec : P *ᵥ D ∘ y = c.1 *ᵥ Q *ᵥ z := by simp only [z, mulVec_mulVec, ← mul_assoc, factor]
  refine Submodule.mem_sup.2 ⟨_, ⟨z, rfl⟩, _,
    (Submodule.mem_span_range_iff_exists_fun _).2 ⟨a, rfl⟩, ?_⟩
  calc _ = c⁻¹.1 *ᵥ D ∘ y := by
        rw [derivative, P_mulVec]
        simp [mulVec_add, mulVec_sum, mulVec_smul, ← mul_assoc]
    _ = _ := by simp [y, D.comp_mulVec, c.map_eq_mul_logDerivative, mulVec_add]

variable [IsDomain M] [HasIrreducibleClosure τ]

/-- **The inequality of Ax–Schanuel at the generic point.** Work over the field `OrbitField`, which
holds the entries of the developing matrix `c` and the coordinates of the base, indexed by `σ`. Let
the vector `ν` lie in the kernel of a matrix `N` and in the image `F` of an equivariant projection
`Q`. Let each matrix `b i` be the logarithmic derivative `c⁻¹ (D c)` along a vector field `D` that
annihilates the entries of `N`. Then the rank of `N` on the span of `F` and the vectors `b i ν`
exceeds its rank on `F` by at most the dimension of the base. -/
theorem rankOn_logDerivative_le {C : Matrix n n A} (projection : IsEquivariantProjection τ C) {Q}
    (hQ : Q = (C.map 𝒞.ev).map (algebraMap ..)) {ι J : Type} {N : Matrix ι n _} {ν}
    (in_F : Q *ᵥ ν = ν) (in_K : N *ᵥ ν = 0) {b : J → _}
    (hb : ∀ i, ∃ D ∈ 𝒞.vectorFields τ, N.map D = 0 ∧ (development M τ).logDerivative D = b i) :
    N.rankOn (.span _ (range (b · *ᵥ ν)) ⊔ Q.mulVecLin.range) ≤
      N.rankOn Q.mulVecLin.range + Fintype.card σ := by
  -- The vector `y = b i ν + D ν` lies in `F + W`, for the span `W` of `#σ` vectors. The derivative
  -- of `N ν = 0` is `N (D ν) = 0`, so `N (b i ν) = N y`.
  obtain ⟨w, parallel⟩ := exists_connection_mem_sup_span projection hQ in_F
  let F := Q.mulVecLin.range
  let W := Submodule.span (OrbitField M τ) (range w)
  have image (i) : N *ᵥ b i *ᵥ ν ∈ (F ⊔ W).map N.mulVecLin := by
    obtain ⟨D, field, kills, eq⟩ := hb i
    have velocity : N *ᵥ D ∘ ν = 0 := by simpa [in_K, kills] using (D.comp_mulVec N ν).symm
    exact ⟨_, parallel D field, by simp [eq, mulVec_add, velocity]⟩
  have few : N.rankOn W ≤ Fintype.card σ := (W.finrank_map_le _).trans (finrank_range_le_card w)
  calc _ ≤ N.rankOn (F ⊔ W) := Submodule.finrank_mono <| by
        rw [Submodule.map_sup, Submodule.map_span, ← range_comp]
        exact sup_le (Submodule.span_le.2 (range_subset_iff.2 image))
          (Submodule.map_mono le_sup_left)
    _ ≤ N.rankOn F + N.rankOn W := by
        rw [rankOn, Submodule.map_sup]
        exact Submodule.finrank_add_le_finrank_add_finrank ..
    _ ≤ _ := by grw [few]

/-- Let holomorphic functions `u` on a curve or domain in a covering space have transcendence degree
(`pointDim`) at most one. Then each member of the monodromy Lie algebra (`lieAlgebra`) is the
logarithmic derivative `c⁻¹ D c` of the developing matrix along a vector field `D` that annihilates
the `u k`. -/
theorem exists_logDerivative_eq_of_pointDim_le_one {Λ : Type} [Finite Λ] {u : Λ → M}
    (curve : pointDim ℂ (algebraMap M (OrbitField M τ) ∘ u) ≤ 1) {b} (hb : b ∈ 𝒞.lieAlgebra τ) :
    ∃ D ∈ 𝒞.vectorFields τ, (∀ k, D (algebraMap M _ (u k)) = 0) ∧
      (development M τ).logDerivative D = const _ b := by
  -- Let `b = c⁻¹ D c`. If `D` annihilates the `u k`, nothing is to do.
  set φ := algebraMap M (OrbitField M τ)
  obtain ⟨D, hD, eq⟩ := hb
  by_cases! kills : ∀ k, D (φ (u k)) = 0
  · exact ⟨D, hD, kills, eq⟩
  -- Otherwise some `u k` is not constant. By Ax's lemma some vector field `D₀` annihilates `c` but
  -- not `u k`.
  obtain ⟨k, ne⟩ := kills
  obtain ⟨D₀, hD₀, fixes, D₀_ne⟩ : ∃ D₀ ∈ 𝒞.vectorFields τ,
      (development M τ).logDerivative D₀ = 0 ∧ D₀ (φ (u k)) ≠ 0 := by
    by_contra! zero
    obtain ⟨z, value : _ = φ (u k)⟩ := mem_range_of_isAlgebraic (isAlgebraic_algebraMap _) zero
    simp [← value] at ne
  -- On a curve the derivations `D` and `D₀` are proportional.
  have proportional (l) : D (φ (u l)) * D₀ (φ (u k)) = D (φ (u k)) * D₀ (φ (u l)) := by
    by_contra jacobian
    refine pointDim_le_iff_forall_not_algebraicIndependent.1 curve ![l, k]
      (Derivation.algebraicIndependent_of_det_ne_zero ![D, D₀] ?_)
    simpa [det_fin_two, sub_eq_zero, mul_comm, φ] using jacobian
  -- So a multiple of `D₀` agrees with `D` on the `u l`. Subtract it.
  refine ⟨D - (D (φ (u k)) / D₀ (φ (u k))) • D₀, sub_mem hD (Submodule.smul_mem _ _ hD₀),
    fun l => ?_, by simp [fixes, eq]⟩
  simp [sub_eq_zero, div_mul_eq_mul_div, eq_div_iff D₀_ne, proportional l]

/-- **Ax–Schanuel, algebraic form**: modulo an equivariant subspace `F` and linear conditions that
move on a curve, the monodromy Lie algebra moves a vector in at most `d` directions, where `d = #σ`
is the dimension of the base. Let the monodromy `τ` have an irreducible Zariski closure.
Let `M` be the ring of holomorphic functions on a patch `𝒞`: a domain in a covering space whose
image in the base is Zariski dense (`DensePatch`). Let `𝔥` be the Lie algebra that the monodromy `τ`
gives on it (`lieAlgebra`). Let `F` be the image of a projection `C` whose images `τ` permutes
(`IsEquivariantProjection`), such as the Hodge step `F⁰`. Let the vector `u` over `M` lie on the
algebraic curve `g = 0`, let `N = E(u)` for a matrix `E` of polynomials, and let `ν` lie in `F`
and in the kernel of `N`. Then `dim N (𝔥 ν + F) ≤ dim N F + d` at the points `z` off a
hypersurface `m = 0`. -/
theorem ax_schanuel {Λ ι : Type} [Finite Λ] {C : Matrix n n A}
    (projection : IsEquivariantProjection τ C) {g : Ideal (MvPolynomial Λ ℂ)} {u : Λ → M}
    (curve : ZerosDimLE g 1) (root : ∀ P ∈ g, aeval u P = 0) {E : Matrix ι n (MvPolynomial Λ ℂ)} {ν}
    (in_F : C.map 𝒞.ev *ᵥ ν = ν) (in_K : E.map (aeval u) *ᵥ ν = 0) :
    ∃ m ≠ 0, ∀ z : M →ₐ[ℂ] ℂ, z m ≠ 0 →
      let N := (E.map (aeval u)).map z
      let F := ((C.map 𝒞.ev).map z).mulVecLin.range
      N.rankOn ((𝒞.lieAlgebra τ).toSubmodule.map ((mulVecBilin ℂ ℂ).flip (z ∘ ν)) ⊔ F) ≤
        N.rankOn F + Fintype.card σ := by
  -- The hypotheses pass to the generic point `π`, where the bound is a count of vector fields.
  let π := IsScalarTower.toAlgHom ℂ M (OrbitField M τ)
  let N := E.map (aeval u)
  let Q := C.map 𝒞.ev
  have at_π {m : Type} {X : Matrix m n M} {y} (eq : X *ᵥ ν = y) : X.map π *ᵥ π ∘ ν = π ∘ y :=
    funext fun i => eq ▸ (π.toRingHom.map_mulVec X ν i).symm
  have trdeg : pointDim ℂ (π ∘ u) ≤ 1 := curve fun P hP => by
    simpa [root P hP] using! (comp_aeval_apply u π P).symm
  -- Let the `b i` span `𝔥`. They belong to vector fields that annihilate `u`, and therefore `N`.
  obtain ⟨k, b, spans⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (𝒞.lieAlgebra τ).toSubmodule)
  have fields (i) : ∃ D ∈ 𝒞.vectorFields τ, (N.map π).map D = 0 ∧
      (development M τ).logDerivative D = const _ (b i) := by
    obtain ⟨D, field, kills, eq⟩ :=
      exists_logDerivative_eq_of_pointDim_le_one trdeg (spans.le (Submodule.subset_span ⟨i, rfl⟩))
    have polynomial (P : MvPolynomial Λ ℂ) : D (π (aeval u P)) = 0 :=
      D.eqOn_adjoin (D2 := 0) (forall_mem_range.2 kills) <|
        (Algebra.adjoin_range_eq_range_aeval ..).ge ⟨P, (comp_aeval_apply u π P).symm⟩
    exact ⟨D, field, Matrix.ext fun j l => polynomial (E j l), eq⟩
  -- At any point `χ` the ranks of `N` on `𝔥 ν + F` and on `F` are those of matrices `X` and `Y`.
  let X := N * fromCols (of fun i => const M (b i) *ᵥ ν)ᵀ Q
  let Y := N * Q
  have X_rank {K : Type} [Field K] [Algebra ℂ K] (χ : M →ₐ[ℂ] K) :
      (X.map χ).rank = (N.map χ).rankOn
        (.span K (range fun i => const K (b i) *ᵥ χ ∘ ν) ⊔ (Q.map χ).mulVecLin.range) := by
    rw [rankOn_span_sup_range, Matrix.map_mul, fromCols_map]
    congr 3
    exact Matrix.ext (by simp [mulVec, dotProduct, Function.swap])
  have Y_rank {K : Type} [Field K] [Algebra ℂ K] (χ : M →ₐ[ℂ] K) :
      (Y.map χ).rank = (N.map χ).rankOn (Q.map χ).mulVecLin.range := by
    rw [rankOn_range, Matrix.map_mul]
  -- Off a hypersurface the rank of `Y` is as large as at `π`. The rank of `X` is largest at `π`,
  -- which lies on no hypersurface.
  obtain ⟨m, ne, generic⟩ := Y.exists_rank_map_le π
  refine ⟨m, ne_zero_of_map ne, fun z off => ?_⟩
  obtain ⟨m', ne', special⟩ := X.exists_rank_map_le z
  calc _ = (X.map z).rank := by
        rw [X_rank, ← spans, Submodule.map_span, ← range_comp]
        rfl
    _ ≤ (X.map π).rank := special π (by simpa [π] using ne_zero_of_map ne')
    _ ≤ (Y.map π).rank + Fintype.card σ := by
        rw [X_rank, Y_rank]
        exact rankOn_logDerivative_le projection rfl (at_π in_F)
          (by simpa using at_π (X := N) in_K) fields
    _ ≤ _ := by grw [generic z off, Y_rank]

end DensePatch
