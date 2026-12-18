import Lib.Complex.Variety.Generic
import Lib.Elimination.Specialization.NumberFieldPoint
import Lib.Optimal.Projective.Dimension

/-!
# Generic points and Galois conjugate points

This file relates the dimension of a subvariety to the transcendence degree of a generic point, and
shows that points conjugate over a field have the same equations and degree over it, and the same
height. Here `P` is a *model*
(`QuasiProjectiveModel`): a set with homogeneous coordinates `P.coords` whose image is locally
closed in complex projective space. `K` is a subfield of `ℂ`, and `pointDim K x` is the
transcendence degree of `K(x)` over `K`.

A point of a subvariety `W`, with coordinate vector `x`, is *generic over `K`* if every relation of
`x` over `K` holds on the affine cone over `W`. So `dim W < pointDim K x`
(`IsGenericPoint.dim_lt_pointDim`), and two generic points are conjugate over `K`.

Two points are *conjugate* under an automorphism `τ` of `ℂ` if `τ` carries the image of the first in
projective space to that of the second. If `τ` fixes a field pointwise, conjugation preserves the
sets defined over it (`IsCutOut.mem_of_isConjugate`) and the degrees of points over it
(`IsConjugate.pointDegreeLE`). If it maps the image of the model onto itself, it carries
subvarieties to subvarieties of the same dimension (`IsSubvariety.conjugate`). These facts
are used for Galois orbits of optimal points and for conjugates of Shimura varieties.
-/

open MvPolynomial Set

namespace QuasiProjectiveModel

variable {A : Type} {P : QuasiProjectiveModel A} {V W Z : Set A} {p q p' : A} {δ d : ℕ}
  {K : Subfield ℂ} {x y : P.κ → ℂ}

/-! ### Generic points -/

namespace IsGenericPoint

variable (generic : P.IsGenericPoint K W p x)
include generic

/-- Two generic points over `K` of one subvariety are conjugate over `K`. -/
theorem exists_isConjugate (other : P.IsGenericPoint K W q y) :
    ∃ τ : Gal(ℂ/K), P.IsConjugate τ p q := by
  obtain ⟨τ, rfl⟩ := (generic.specializes y ⟨q, other.mem, other.above⟩).exists_algEquiv_comp_eq
    (other.specializes x ⟨p, generic.mem, generic.above⟩)
  exact ⟨τ, generic.mem_carrier, other.mem_carrier, (generic.above.map τ).trans other.above.symm⟩

/-- The vector of a generic point of `W` has `dim W + 1` algebraically independent entries. -/
theorem exists_algebraicIndependent :
    ∃ j : Fin (P.dim W + 1) → P.κ, AlgebraicIndependent K (x ∘ j) := by
  -- Otherwise any `dim W + 1` entries have a relation `R`, and it holds on the cone.
  by_contra! dependent
  refine (generic.isSubvariety.coords_dependent_iff_dim_lt.1 fun j => ?_).false
  obtain ⟨R, root, ne⟩ : ∃ R : MvPolynomial _ K, aeval (x ∘ j) R = 0 ∧ R ≠ 0 := by
    simpa [algebraicIndependent_iff] using dependent j
  refine ⟨_, (map_ne_zero_iff _ (map_injective _ (algebraMap K ℂ).injective)).2 ne,
    fun y hy => ?_⟩
  simpa [aeval_rename] using! generic.specializes y hy (rename j R) (by rwa [aeval_rename])

/-- The dimension of `W` is less than the transcendence degree over `K` of the coordinate vector of
a generic point. -/
theorem dim_lt_pointDim : P.dim W < pointDim K x :=
  have ⟨_, free⟩ := generic.exists_algebraicIndependent
  (Fintype.card_fin _).ge.trans free.card_le_pointDim

end IsGenericPoint

/-! ### Conjugation -/

variable {τ : ℂ ≃+* ℂ}

variable (P τ) in
/-- The conjugate of the set `W` under the automorphism `τ` of `ℂ`: the points whose image in
projective space is `τ` of the image of a point of `W`. -/
def conjugate (W : Set A) : Set A := {q | ∃ p ∈ W, P.IsConjugate τ p q}

theorem IsConjugate.symm (h : P.IsConjugate τ p p') : P.IsConjugate τ.symm p' p :=
  ⟨h.right_mem, h.left_mem,
    by simpa [Function.comp_def] using (h.comp_coords.map τ.symm).symm⟩

theorem IsConjugate.trans {p'' : A} {τ' : ℂ ≃+* ℂ} (h : P.IsConjugate τ p p')
    (h' : P.IsConjugate τ' p' p'') : P.IsConjugate (τ.trans τ') p p'' :=
  ⟨h.left_mem, h'.right_mem, (h.comp_coords.map τ').trans h'.comp_coords⟩

/-- If `τ` conjugates `p` to `q`, it carries each coordinate vector of `p` to a coordinate vector of
`q`. -/
theorem IsConjugate.proportional_comp (h : P.IsConjugate τ p q) (hx : Proportional (P.coords p) x) :
    Proportional (P.coords q) (τ ∘ x) :=
  h.comp_coords.symm.trans (hx.map τ)

/-- If `τ` conjugates `p` to `q`, it carries the equations of `p` to the equations of `q`. -/
theorem IsConjugate.mapEquiv_mem_ideal_iff (h : P.IsConjugate τ p q) (F : MvPolynomial P.κ ℂ) :
    mapEquiv P.κ τ F ∈ P.ideal {q} ↔ F ∈ P.ideal {p} := by
  have line (x) : Proportional (P.coords q) (τ ∘ x) ↔ Proportional (P.coords p) x :=
    ⟨fun above => by simpa [Function.comp_def] using h.symm.proportional_comp above,
      h.proportional_comp⟩
  -- Write the vectors on the line over `q` as `τ ∘ x`, with `x` on the line over `p`.
  rw [ideal, mem_vanishingIdeal_iff, τ.surjective.comp_left.forall]
  simp [ideal, coneOver, line, eval_comp_map_eq_zero_iff, -eval_map]

/-- Two conjugates of a point under the same automorphism have the same image. -/
theorem IsConjugate.proportional (h : P.IsConjugate τ p q) (h' : P.IsConjugate τ p p') :
    Proportional (P.coords q) (P.coords p') :=
  h.comp_coords.symm.trans h'.comp_coords

/-- A set that is cut out over `K` is stable under conjugation over `K`. -/
theorem IsCutOut.mem_of_isConjugate (hV : P.IsCutOut K δ V) {τ : Gal(ℂ/K)}
    (h : P.IsConjugate τ p q) (hp : p ∈ V) : q ∈ V := by
  -- An equation `F` of `V` over `K` vanishes at the vector of `p`, so also at its image under `τ`,
  -- which lies over `q`.
  have above : Proportional (P.coords q) (τ ∘ P.coords p) := h.comp_coords.symm
  refine hV.mem_of_forall_eval_eq_zero h.right_mem above fun F ⟨vanishes, _, coeffs⟩ => ?_
  exact specializesOver_iff_coeffs_subset.1 (.algHom_comp _ τ.toAlgHom) F coeffs
    (eval_eq_zero_of_mem_ideal vanishes hp)

/-- **Conjugate subvarieties.** Let the automorphism `τ` of `ℂ` map the image of the model onto
itself: every point has a conjugate under `τ` and under its inverse. Then the conjugate under `τ` of
a subvariety is a subvariety of the same dimension. -/
theorem IsSubvariety.conjugate (hW : P.IsSubvariety W)
    (forth : ∀ p ∈ P.carrier, ∃ q, P.IsConjugate τ p q)
    (back : ∀ q ∈ P.carrier, ∃ p, P.IsConjugate τ.symm q p) :
    P.IsSubvariety (P.conjugate τ W) ∧ P.dim (P.conjugate τ W) = P.dim W := by
  -- Every point has a conjugate and is one. Conjugate points have conjugate equations, hence so
  -- have `W` and its conjugate `W'`.
  replace back (q) (hq : q ∈ P.carrier) : ∃ p, P.IsConjugate τ p q :=
    (back q hq).imp fun _ => .symm
  set W' := P.conjugate τ W
  obtain ⟨closed, prime⟩ := isSubvariety_iff.1 hW
  let T {ι} := mapEquiv ι τ
  have equations (p q) (h : P.IsConjugate τ p q) (F) : T F ∈ P.ideal {q} ↔ F ∈ P.ideal {p} :=
    h.mapEquiv_mem_ideal_iff F
  have ideal_eq : (P.ideal W').comap T = P.ideal W := by
    -- Both ideals are tested point by point.
    ext F
    rw [Ideal.mem_comap, mem_ideal_iff, mem_ideal_iff]
    grind [closed.subset, QuasiProjectiveModel.conjugate]
  -- Hence `W'` is closed and its ideal is prime.
  have closed' : P.IsClosed W' := by
    -- It is the zero set of the conjugates of the equations of `W`: each point `q` of the model is
    -- a conjugate of some `p`, and solves them exactly if `p` lies in `W`.
    obtain ⟨𝒢, rfl⟩ := closed
    refine ⟨T '' 𝒢, ext fun q => ?_⟩
    simp only [W', QuasiProjectiveModel.conjugate, zeroSet, mem_ofPred, forall_mem_image]
    grind [IsConjugate]
  have hW' : P.IsSubvariety W' := by
    rw [isSubvariety_iff, ← Ideal.map_comap_of_surjective T T.surjective (P.ideal W'), ideal_eq]
    exact ⟨closed', inferInstance⟩
  -- The same coordinates `j` are dependent on both, so the dimensions agree.
  have related {ι} (j : ι → P.κ) : (∃ F ≠ 0, rename j F ∈ P.ideal W') ↔
      ∃ F ≠ 0, rename j F ∈ P.ideal W := by
    refine T.surjective.exists.trans (exists_congr fun F => ?_)
    rw [T.map_ne_zero_iff, ← ideal_eq, Ideal.mem_comap, mapEquiv_apply, mapEquiv_apply, map_rename]
  have lt_iff (m) : P.dim W' < m ↔ P.dim W < m := by
    simp only [← hW.coords_dependent_iff_dim_lt, ← hW'.coords_dependent_iff_dim_lt, related]
  exact ⟨hW', eq_of_forall_gt_iff lt_iff⟩

/-! ### Degrees of points -/

open IntermediateField Module

variable {k : Type} [Field k] [Algebra k ℂ]

theorem PointDegreeLE.mono (h : P.PointDegreeLE k d p) {d' : ℕ} (le : d ≤ d') :
    P.PointDegreeLE k d' p :=
  h.imp fun _ ⟨finite, degree, mem⟩ => ⟨finite, degree.trans le, mem⟩

/-- A point with an algebraic coordinate vector `x` has at most the degree of the field `k(x)`. -/
theorem pointDegreeLE_finrank_adjoin (above : Proportional (P.coords p) x)
    (algebraic : ∀ i, IsIntegral k (x i)) : P.PointDegreeLE k (finrank k (adjoin k (range x))) p :=
  ⟨_, finiteDimensional_adjoin (forall_mem_range.2 algebraic), le_rfl, above.hasRatiosIn_adjoin⟩

/-- Degrees multiply in towers: a point of degree at most `d` over an extension of `k` of degree at
most `D` has degree at most `D * d` over `k`. -/
theorem PointDegreeLE.restrictScalars {K : IntermediateField k ℂ} [FiniteDimensional k K] {D : ℕ}
    (hK : finrank k K ≤ D) (h : P.PointDegreeLE K d p) : P.PointDegreeLE k (D * d) p := by
  obtain ⟨L, _, hL : finrank K L ≤ d, mem⟩ := h
  exact ⟨L.restrictScalars k, .trans k K L,
    (finrank_mul_finrank k K L).ge.trans (mul_le_mul' hK hL), mem⟩

/-- If `p` has degree at most `d` over `k`, so do its conjugates over `k`. -/
theorem IsConjugate.pointDegreeLE {τ : Gal(ℂ/k)} (h : P.IsConjugate τ p p')
    (degree : P.PointDegreeLE k d p) : P.PointDegreeLE k d p' := by
  -- Take the conjugate field.
  obtain ⟨L, _, le, mem⟩ := degree
  let e := (L.equivMap τ.toAlgHom).toLinearEquiv
  exact ⟨_, e.finiteDimensional, e.finrank_eq.ge.trans le,
    fun i j => ⟨_, mem i j, (map_div₀ τ ..).trans (h.comp_coords.div_eq i j).symm⟩⟩

/-! ### Heights of points -/

open NumberField

variable (P) in
/-- The absolute logarithmic Weil height of the image of `p` in projective space. The value has no
meaning if the image is not an algebraic point. -/
noncomputable def height (p : A) : ℝ := absLogHeight (P.coords p)

theorem height_nonneg : 0 ≤ P.height p := absLogHeight_nonneg _

/-- Points that are conjugate under an automorphism of `ℂ` have the same height. -/
theorem IsConjugate.height_eq (h : P.IsConjugate τ p p') : P.height p' = P.height p :=
  h.comp_coords.symm.absLogHeight_eq_of_comp

end QuasiProjectiveModel
