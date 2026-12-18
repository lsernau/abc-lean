import Lib.Elimination.Tactic
import Lib.Projective.Hypersurface.Basic
import Lib.Valuation.IntegralClosure.Basic

/-!
# Isomorphisms between smooth hypersurfaces

This file shows that linear isomorphisms between smooth hypersurfaces of degree `d ≥ 3` are integral
and algebraic. Let `F` be a form of degree `d` in `n` variables over a field and `g` an invertible
matrix. If `F` and `F ∘ g` are smooth over a valuation ring `O`, then `g ∈ GL_n(O)`
(`mem_generalLinear_of_isSmoothOver_pullback`): otherwise a column of a multiple of `g` or `g⁻¹`
would reduce to a singular point. So `g` is algebraic over any field of definition of the two forms.

Call an element *small* over a set `W` if it is a root of a nonzero polynomial over `ℤ[W]` of
bounded degree and logarithmic height (`smallPolyRoots`); the bounds are terms `σ s` of a
fast-growing sequence, with `n + d ≤ σ s`. If `F` is smooth and the coefficients of both forms are
small, the entries of `g` are small (`entry_mem_smallPolyRoots`). The file is used for small
translates, the Hodge metric and the twists of a form, in this folder.

Reference: Javanpeykar–Loughran, Complete intersections: moduli, Torelli, and good reduction, 2017,
Lemmas 2.3, 4.7 and Prop. 2.2 (due to Benoist); Matsumura–Monsky 1964; Mumford, GIT.
-/

open MvPolynomial Form Size Matrix.Module

namespace Hypersurface

variable {K : Type} [Field K] {n d s : ℕ} {σ : GrowthScale} {F : Form K n d} {g : GL (Fin n) K}
  {O : ValuationSubring K}

section Integral

variable (hd : 3 ≤ d)
include hd

/-- **A largest entry is integral**, the step that makes isomorphisms integral. Let `F` be a form
over `O` of degree at least three, and let `G = F ∘ g` be smooth over `O`. If the valuation of an
entry of `g⁻¹` bounds those of all entries of `g` and of its own column, then this entry lies in
`O`. -/
theorem inv_apply_mem (mem : ∀ α, F α ∈ O) (smooth : IsSmoothOver O (F.pullback g)) {i j : Fin n}
    (column : ∀ k, O.valuation (g⁻¹ k j) ≤ O.valuation (g⁻¹ i j))
    (entries : ∀ k l, O.valuation (g k l) ≤ O.valuation (g⁻¹ i j)) : g⁻¹ i j ∈ O := by
  -- Otherwise its inverse `a` reduces to zero. Let `x` be `a` times the column, so `g x = a y` for
  -- a standard basis vector `y`. We show that `x` reduces to a singular point of `G`.
  by_contra pole
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  lift F to Form O n (e + 3) using mem
  let G : Form O n (e + 3) := fun α ↦ ⟨_, smooth.apply_mem () α⟩
  have eq : O.subtype ∘ G = pullback g.val (O.subtype ∘ F) := rfl
  let φ := IsLocalRing.residue O
  let a : O := ⟨_, (O.mem_or_inv_mem _).resolve_left pole⟩
  have a_eq : φ a = 0 :=
    (O.residue_eq_zero_iff_valuation_lt_one a).2 (O.inv_mem_nonunits_iff.2 (.inr pole))
  let x (k) : O := ⟨_, O.div_mem_of_valuation_le (column k)⟩
  let y : Fin n → O := Pi.single j 1
  have point : g • O.subtype ∘ x = O.subtype ∘ (a • y) := by
    rw [smul_eq_iff_eq_inv_smul]
    simp [funext_iff, x, y, a, Units.smul_def, Pi.single_apply, apply_ite, div_eq_mul_inv]
  -- So `P ∘ g` has the value `a ^ m P (y)` at `x`, for a form `P` of degree `m`.
  have moved {m} {P : MvPolynomial (Fin n) O} (hP : P.IsHomogeneous m) : eval (O.subtype ∘ x)
      (aeval g.val.toMvPolynomial (P.map O.subtype)) = O.subtype (a ^ m * eval y P) := by
    rw [← hP.eval_smul, map_eval, ← point]
    exact (FunctionField.aeval_smul g _ _).symm
  have value : eval x G.poly = a ^ (e + 3) * eval y F.poly := by
    apply O.subtype_injective
    rw [map_eval, map_poly, eq, poly_pullback, ← map_poly, moved F.isHomogeneous_poly]
  -- In the chain rule one factor `a` makes the entries of `g` integral.
  have gradient (l) : eval x (pderiv l G.poly) = a ^ (e + 1) *
      ∑ k, ⟨_, O.div_mem_of_valuation_le (entries k l)⟩ * eval y (pderiv k F.poly) := by
    apply O.subtype_injective
    rw [map_eval, ← pderiv_map, map_poly, eq, pderiv_pullback, ← map_poly]
    simp only [map_sum, smul_eval, pderiv_map, moved F.isHomogeneous_poly.pderiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [a]
    ring
  -- So `x` reduces to a singular point, that is, to zero. But its coordinate `i` is one.
  have singular : φ ∘ x = 0 := (isSmooth_iff (F := G)).1 smooth.smooth _ φ _
    (by simp [← eval₂_comp, value, a_eq]) (by simp [← eval₂_comp, gradient, a_eq])
  have one : x i = 1 := Subtype.ext (div_self (ne_of_mem_of_not_mem (zero_mem O) pole).symm)
  simpa [one] using congrFun singular i

/-- **Isomorphisms are integral.** If the forms `F` and `F ∘ g`, of degree at least three, are both
smooth over a valuation ring `O`, then `g ∈ GL_n(O)`. -/
theorem mem_generalLinear_of_isSmoothOver_pullback (smooth : IsSmoothOver O F)
    (smooth' : IsSmoothOver O (F.pullback g)) : g ∈ O.toSubring.generalLinear (Fin n) := by
  -- It is enough that a largest entry of `g` and `g⁻¹` is integral.
  let entry : Fin n × Fin n ⊕ Fin n × Fin n → K := Sum.elim (fun p ↦ g p.1 p.2) fun p ↦ g⁻¹ p.1 p.2
  suffices mem : ∀ p, entry p ∈ O from ⟨fun i j ↦ mem (.inl (i, j)), fun i j ↦ mem (.inr (i, j))⟩
  intro p
  have nonempty := Nonempty.intro p
  obtain ⟨q, largest⟩ := Finite.exists_max (O.valuation <| entry ·)
  refine O.mem_of_valuation_le (largest p) ?_
  obtain ⟨i, j⟩ | ⟨i, j⟩ := q
  · -- An entry of `g`: the smooth form `F` is the translate of `F ∘ g` by `g⁻¹`.
    exact inv_apply_mem (g := g⁻¹) hd (smooth'.apply_mem ()) (by rwa [pullback_pullback_inv])
      (fun k ↦ largest (.inl (k, j))) fun k l ↦ largest (.inr (k, l))
  · -- An entry of `g⁻¹`.
    exact inv_apply_mem hd (smooth.apply_mem ()) smooth'
      (fun k ↦ largest (.inr (k, j))) fun k l ↦ largest (.inl (k, l))

end Integral

/-- Let `F` and `G` be smooth forms over `K` of degree at least three. If `F ∘ g = G` for an
invertible matrix `g` over an extension field, then the entries of `g` are algebraic over `K`. -/
theorem isAlgebraic_of_pullback_eq {L : Type} [Field L] [Algebra K L] (hd : 3 ≤ d)
    {G : Form K n d} (hF : F.IsSmooth)
    (hG : G.IsSmooth) {g : GL (Fin n) L}
    (eq : pullback g.val (algebraMap K L ∘ F) = algebraMap K L ∘ G) (i j : Fin n) :
    IsAlgebraic K (g i j) := by
  -- Both forms are smooth at all valuation rings over `K`.
  refine (isIntegral_iff_forall_mem_valuationSubring.2 fun O hO ↦ ?_).isAlgebraic
  exact (mem_generalLinear_of_isSmoothOver_pullback hd (hF.isSmoothOver hO)
    (eq ▸ hG.isSmoothOver hO)).1 i j

/-- **A linear isomorphism passes to a copy.** Let `S ⊆ K × L` match elements of `K` with elements
of `L` so that both sides satisfy the same integer polynomial equations of degree and logarithmic
height at most `σ (s + 6)`; here `σ` is a fast-growing sequence with `n + d ≤ σ s`. Let `S` match
the coefficients of `F` and of `F ∘ g` with those of `F'` and `G'`, and the entries of the
invertible matrix `g` with those of `g'`. Then `g'` is invertible too, and `F' ∘ g' = G'`. -/
theorem pullback_eq_of_sameSmallRelations {L : Type} [Field L] {S : Set (K × L)}
    (size : n + d ≤ σ s)
    (alike : SameSmallRelations (σ (s + 6)) S) {F' G' : Form L n d} {g' : Matrix (Fin n) (Fin n) L}
    (hF : ∀ α, (F α, F' α) ∈ S) (hg : ∀ i j, (g i j, g' i j) ∈ S)
    (hG : ∀ α, (F.pullback g α, G' α) ∈ S) : g'.det ≠ 0 ∧ F'.pullback g' = G' := by
  -- Treat the two matrices as one matrix `M` over `K × L`. Its determinant and the coefficients of
  -- a translate by it are small polynomials in `S`.
  let M : Matrix (Fin n) (Fin n) (K × L) := .of fun i j ↦ (g i j, g' i j)
  have M_mem : ∀ i j, M i j ∈ S := hg
  have det : RingHom.fst K L M.det = 0 ↔ RingHom.snd K L M.det = 0 := alike _ (by small)
  simp only [RingHom.map_det] at det
  refine ⟨det.not.1 g.det_ne_zero, funext fun α ↦ ?_⟩
  have coeff_eq : pullback M (fun β ↦ (F β, F' β)) α = (F.pullback g α, F'.pullback g' α) :=
    Prod.ext (congrFun (comp_pullback (.fst K L) M) α) (congrFun (comp_pullback (.snd K L) M) α)
  have small : (F.pullback g α, F'.pullback g' α) ∈ smallPolyValues (σ (s + 4)) S :=
    coeff_eq ▸ pullback_mem_smallPolyValues size hF M_mem α
  exact (alike.smallPolyValues.eq_iff_eq small (mem_smallPolyValues_of_mem (hG α))).1 rfl

/-- **An isomorphism between small smooth forms is small.** Let `F` be smooth of degree at least
three. Let the coefficients of `F` and of `F ∘ g` be roots of nonzero polynomials over `ℤ[W]` of
degree and logarithmic height at most `σ s`. Then so are the entries of `g`, with the bound
`σ (s + 40)`. Here `σ` is a fast-growing sequence of bounds (a `GrowthScale` that absorbs `id`), and
the number `n` of variables and the degree `d` satisfy `n + d ≤ σ s`. -/
theorem entry_mem_smallPolyRoots (hσ : σ.Absorbs id) (hd : 3 ≤ d) (size : n + d ≤ σ s)
    (smooth : F.IsSmooth) {W : Set K}
    (small : ∀ α, F α ∈ smallPolyRoots (σ s) W)
    (small' : ∀ α, F.pullback g α ∈ smallPolyRoots (σ s) W) (i j : Fin n) :
    g i j ∈ smallPolyRoots (σ (s + 40)) W := by
  -- It is enough to show that a matrix `h` is algebraic if it satisfies the same relations of
  -- bounded size as `g` over the small roots `U`.
  set U := smallPolyRoots (σ s) W
  suffices g.val.uncurry (i, j) ∈ smallPolyRoots (σ (s + 14)) U from
    mem_smallPolyRoots_of_subset_smallPolyRoots hσ this subset_rfl
  refine mem_smallPolyRoots_of_forall_isAlgebraic (by small) fun L _ _ h solves below ↦ ?_
  -- The relations of `g` hold at `h` (`solves`), and those of `h` at `g` (`below`).
  have alike : SameSmallRelations (σ (s + 6))
      (U.graphOn (algebraMap K L) ∪ pairs g.val.uncurry h) :=
    (sameSmallRelations_image_union_pairs_iff (.id _) _).2 fun Q hQ ↦ ⟨solves Q hQ, below Q⟩
  -- So it is invertible and gives the same translate.
  obtain ⟨ne, same⟩ := pullback_eq_of_sameSmallRelations (g' := .of h.curry) size alike
    (hF := fun α ↦ .inl ⟨_, small α, rfl⟩)
    (hg := fun i j ↦ .inr ⟨(i, j), rfl⟩)
    (hG := fun α ↦ .inl ⟨_, small' α, rfl⟩)
  exact isAlgebraic_of_pullback_eq (g := .mkOfDetNeZero _ ne) hd smooth (smooth.pullback g) same i j

end Hypersurface

