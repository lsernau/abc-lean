import Lib.Derivation.Taylor
import Lib.Elimination.Arithmetic.Shadow
import Lib.Elimination.Derivation.SmallRelations
import Lib.Pluricanonical.Basic

/-!
# Derivatives and Jacobians of algebraic functions of bounded size

This file bounds the size of the partial derivatives of an algebraic function. The field `K / k` has
characteristic zero, and the partial derivatives (`partials`) are taken with respect to a
transcendence basis `τ`. A *root of size* `g` over a set `S` is a root of a nonzero polynomial
over `ℤ[S]` of degree at most `g` and `ℓ¹`-norm at most `2 ^ g` (`smallPolyRoots`). It is called
*small* if `g` is a given term `σ s` of a fast growing sequence; each operation raises `s` by a
constant.

By implicit differentiation, the partial derivatives of a small root over constants and `τ` are
small (`apply_mem_smallPolyRoots`), also along a basis of boundedly many small roots
(`partials_mem_smallPolyRoots`), and so are logarithmic Jacobians
(`logJacobian_mem_smallPolyRoots`). At a point where all small functions are defined, the chain rule
holds for each vector tangent to all the polynomials of bounded size that vanish at their values
(`apply_eq_sum_of_mem_relationTangentSpace`). These facts are used in
`Lib.Elimination.Coordinates.Small`, `New.Vojta.Inequality.LogJacobianBound` and
`New.GeneralType.BigPairs`.
-/

open Set Size FunctionField

namespace IsTranscendenceBasis

variable {k K ι : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {σ : GrowthScale} {s : ℕ}
  {S : Set K}

/-- Let `S` consist of constants and members of the transcendence basis. The partial derivatives of
a root of size `σ s` over `S` are roots of size `σ (s + 30)` over `S`. -/
theorem apply_mem_smallPolyRoots {τ : ι → K}
    (hτ : IsTranscendenceBasis k τ) {f : K} (hf : f ∈ smallPolyRoots (σ s) S) (i : ι)
    (hS : S ⊆ range (algebraMap k K) ∪ range τ := by simp) :
    partials k τ i f ∈ smallPolyRoots (σ (s + 30)) S := by
  -- The derivatives of constants and parameters are `0` or `1`.
  classical
  have := Algebra.charZero_of_charZero k K
  refine mem_smallPolyRoots_of_le (derivation_mem_smallPolyRoots _ hf fun a ha ↦ ?_) (by omega)
  obtain ⟨c, rfl⟩ | ⟨j, rfl⟩ := hS ha
  · simp [zero_mem_smallPolyValues]
  · rw [hτ.1.partials_apply]
    split_ifs <;> small

/-- **Partial derivatives along a basis of bounded size.** Size `g` means degree at most `g` and
`ℓ¹`-norm at most `2 ^ g`. Let `S ⊆ k` be a set of constants, let `τ` be algebraically independent
and `z` a transcendence basis, both with the same set of at most `σ.dim s` indices. If `f` and the
`z l` are roots of nonzero polynomials of size `σ s` over `ℤ[S, τ]`, then `∂f/∂z l` is one of size
`σ (s + 50)`. -/
theorem partials_mem_smallPolyRoots [Fintype ι] {τ z : ι → K}
    (hz : IsTranscendenceBasis k z) {S : Set k}
    (free : AlgebraicIndependent k τ) (few : Fintype.card ι ≤ σ.dim s)
    (small : ∀ l, z l ∈ smallPolyRoots (σ s) (algebraMap k K '' S ∪ range τ)) {f : K}
    (hf : f ∈ smallPolyRoots (σ s) (algebraMap k K '' S ∪ range τ)) (l : ι) :
    partials k z l f ∈ smallPolyRoots (σ (s + 50)) (algebraMap k K '' S ∪ range τ) := by
  -- Pass to the basis `z` (`10` terms), differentiate there (`30`), and return to `τ` (`10`).
  have over_z : f ∈ smallPolyRoots (σ (s + 10)) (algebraMap k K '' S ∪ range z) :=
    mem_smallPolyRoots_of_isAlgebraic_adjoin free few small hf (hz.isAlgebraic_field.1 f)
  have derivative :
      partials k z l f ∈ smallPolyRoots (σ (s + 40)) (algebraMap k K '' S ∪ range z) :=
    hz.apply_mem_smallPolyRoots over_z l (by grw [image_subset_range])
  exact mem_smallPolyRoots_trans (s := s + 40) (finite_range z) (by small) derivative (by small)

/-- **Higher derivatives of algebraic functions have bounded degree and height.** *Size* `g` means
degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. Let `z` be a transcendence basis of at most
`σ.dim s` elements, and `τ` an algebraically independent family with the same index set. Let `f` and
the `z l` be roots of nonzero polynomials of size `σ s` over `ℤ[τ]`. The derivatives of `f` along
`z` of order at most `m` are such roots of size `σ (s + 50 * m)`: each derivative costs `50` levels
(`partials_mem_smallPolyRoots`). -/
theorem jets_subset_smallPolyRoots [Fintype ι] {τ z : ι → K} (hz : IsTranscendenceBasis k z)
    (free : AlgebraicIndependent k τ) (few : Fintype.card ι ≤ σ.dim s)
    (small : ∀ l, z l ∈ smallPolyRoots (σ s) (range τ)) {f : K}
    (hf : f ∈ smallPolyRoots (σ s) (range τ))
    (m : ℕ) : Derivation.jets (partials k z) {f} m ⊆ smallPolyRoots (σ (s + 50 * m)) (range τ) := by
  intro a ha
  induction ha with
  | base m eq => exact eq ▸ mem_smallPolyRoots_of_le hf le_self_add
  | @deriv m _ l _ ih =>
    have card : Fintype.card ι ≤ σ.dim (s + 50 * m) := σ.le_dim_of_level_le few le_self_add
    simpa [mul_add_one, ← add_assoc] using
      hz.partials_mem_smallPolyRoots (S := ∅) free card (by small) (by simpa) l

/-- Let `S` consist of constants and members of the transcendence basis, and let `n ^ 2 ≤ σ.dim s`.
The logarithmic Jacobian `det (∂uᵢ/∂τⱼ / uᵢ)` of `n` roots of size `σ s` over `S` is a root of
size `σ (s + 55)` over `S`. -/
theorem logJacobian_mem_smallPolyRoots {n : ℕ} {τ u : Fin n → K}
    (hτ : IsTranscendenceBasis k τ) (dim : n ^ 2 ≤ σ.dim s) (hu : ∀ i, u i ∈ smallPolyRoots (σ s) S)
    (hS : S ⊆ range (algebraMap k K) ∪ range τ := by simp) :
    logJacobian (partials k τ) u ∈ smallPolyRoots (σ (s + 55)) S := by
  have entry_mem (i j : Fin n) : partials k τ j (u i) / u i ∈ smallPolyRoots (σ (s + 42)) S := by
    small [hτ.apply_mem_smallPolyRoots (hu i) j hS]
  exact det_mem_smallPolyRoots
    (GrowthScale.le_dim_of_level_le (by simpa using dim) le_self_add) entry_mem

end IsTranscendenceBasis

/-- Evaluation at a point commutes with the logarithmic Jacobian. Let `t` be a transcendence basis.
Let the `v i` be roots of polynomials over `ℤ[t]` of size (degree and logarithmic height) at most
`σ s`, and let `z` be defined on all such roots of size `σ (s + 40)`. Then the value at `z` of the
logarithmic Jacobian of `v` is the determinant of the quotients `z (∂vᵢ/∂tⱼ) / z (vᵢ)`. -/
theorem FunctionField.Specialization.map_logJacobian {k F F' τ : Type} [Field k] [CharZero k]
    [Field F] [Field F'] [Algebra k F] [Fintype τ] [DecidableEq τ] {σ : GrowthScale} {s : ℕ}
    (z : Specialization F F') {t v : τ → F} (ht : IsTranscendenceBasis k t)
    (small : ∀ i, v i ∈ smallPolyRoots (σ s) (range t))
    (tame : z.IsGenericUpTo (σ (s + 40)) (range t)) :
    z (logJacobian (partials k t) v) =
      (Matrix.of fun i j ↦ z (partials k t j (v i)) / z (v i)).det := by
  have mem (i) : v i ∈ z.domain := tame (by small)
  have inv_mem (i) : (v i)⁻¹ ∈ z.domain := tame (by small)
  have deriv_mem (i j) : partials k t j (v i) ∈ z.domain :=
    tame (by small [ht.apply_mem_smallPolyRoots (small i) j])
  rw [logJacobian, z.map_det]
  · congr 1 with i j
    exact z.map_div (deriv_mem i j) (mem i) (inv_mem i)
  · intro i j
    simpa [div_eq_mul_inv] using mul_mem (deriv_mem i j) (inv_mem i)

/-- **Chain rule at a point.** Let `x a` be a root of size `σ s` over the transcendence basis
`τ = x ∘ e` and constants `S`, and let `z` be defined on all roots of size
`σ (s + 40)` over these. If `u` is tangent to the relations of size `σ (s + 2)` among the values
`z ∘ x`, over the values of `S`, then `u a` is the sum of the `u (e j)` times the values of the
partial derivatives of `x a`. -/
theorem IsTranscendenceBasis.apply_eq_sum_of_mem_relationTangentSpace {k K F ι κ : Type}
    [Field k] [CharZero k] [Field K] [Algebra k K] [Field F] [Fintype ι] [Fintype κ]
    {τ : κ → K} (hτ : IsTranscendenceBasis k τ) {x : ι → K}
    {e : κ → ι} (basis : x ∘ e = τ) {S : Set K} {σ : GrowthScale} {s : ℕ}
    {z : Specialization K F} (tame : z.IsGenericUpTo (σ (s + 40)) (S ∪ range τ)) {u : ι → F}
    (tangent : u ∈ relationTangentSpace (σ (s + 2)) (z ∘ x) (z '' S)) {a : ι}
    (small : x a ∈ smallPolyRoots (σ s) (S ∪ range τ))
    (constants : S ⊆ range (algebraMap k K) := by simp) :
    u a = ∑ j, u (e j) * z (partials k τ j (x a)) := by
  -- Keep only the coordinate `a` (index `none`) and the transcendence basis (indices `some l`). The
  -- point is generic on these and on the constants, which all lie in the domain `A` of `z`.
  subst basis
  classical
  have := Algebra.charZero_of_charZero k K
  let o (i : Option κ) : ι := i.elim a e
  have generic : z.IsGenericUpTo (σ (s + 4)) (S ∪ range (x ∘ o)) := by
    rw [Option.range_eq, union_insert, ← union_singleton]
    exact tame.union (finite_singleton _) (by small)
      (singleton_subset_iff.2 (mem_smallPolyRoots_of_le small le_self_add))
  let A := z.domain
  lift S to Set A using subset_union_left.trans generic.subset
  let y (i) : A := ⟨x (o i), generic.subset (.inr ⟨i, rfl⟩)⟩
  -- Differentiate implicitly over `A`, where small elements are zero or units.
  have root : y none ∈ smallPolyRoots (σ s) (S ∪ range (y ∘ some)) := by
    rwa [← map_mem_smallPolyRoots_iff A.subtype_injective, image_union, ← range_comp]
  obtain ⟨c, -, formula : ∀ {L : Type} [Field L] (φ : A →+* L),
      ∀ v ∈ relationTangentSpace (σ (s + 2)) (φ ∘ y) (φ '' S),
        v none = ∑ l, φ (c l) * v (some l)⟩ := exists_forall_eq_dotProduct root
    (A.isUnit_of_smallPolyRoots_subset (by rwa [image_union, ← range_comp]))
  -- In `K` the formula says that the coefficients `c j` are the partial derivatives.
  have coefficient (j) : partials k (x ∘ e) j (x a) = c j := by
    let D := partials k (x ∘ e) j
    have dual (l) : D (x (e l)) = if j = l then 1 else 0 := hτ.1.partials_apply j l
    have chain : D (x a) = ∑ l, c l * D (x (e l)) :=
      formula A.subtype _ (D.comp_mem_relationTangentSpace constants _)
    simpa [dual] using chain
  -- In `F` it applies to `u`.
  rw [image_image] at tangent
  have chain : u a = ∑ l, z (c l) * u (e l) :=
    formula z.toRingHom _ (comp_mem_relationTangentSpace tangent o)
  simpa [coefficient, mul_comm] using chain
