import Definitions.Size.PolynomialCode
import New.GeneralType.Heights.Hyperbolic
import Lib.Computability.FunProp
import Lib.Elimination.Specialization.Spread

/-!
# The height bound on a hyperbolic variety is computable

This file proves that the constant in the bound `logHeight_le_of_hyperbolicModulo` is a computable
function of the equations of the variety and the degree of the number field
(`logHeight_le_of_mem_zeroSet`). An integer polynomial is given by a *code* (`PolynomialCode`),
a list of signed monomials, each a list of indices of variables; `c.val x` is the value of the
polynomial at `x`. The variables are `θ, y₀, y₁, …`, so `y₀² - θ y₁` has the code
`[(false, [1, 1]), (true, [0, 2])]`. In this file `G` and `H` are lists of codes, not bounds.

A cone is cut out by the homogeneous parts of its equations, and their size (degree and `log₂` of
the `ℓ¹`-norm) is at most the Gödel number of the code. So the height bound applies, with a value of
the Ackermann function as its constant. The algorithm only evaluates this total function; it does
not test hyperbolicity. Used in `Theorems.LangVojta`.
-/

namespace FunctionField

open MvPolynomial NumberField Module Height Encodable Size PolynomialCode

variable {R : Type} [CommRing R]

/-! ### The size of a coded polynomial -/

/-- Evaluating a code commutes with ring homomorphisms. -/
theorem map_val {S Φ : Type} [CommRing S] [FunLike Φ R S] [RingHomClass Φ R S] (φ : Φ)
    (x : ℕ → R) (c : PolynomialCode) : φ (c.val x) = c.val fun n => φ (x n) := by
  simp [PolynomialCode.val, map_list_sum, map_list_prod, Function.comp_def, apply_ite φ]

/-- Ring homomorphisms commute with the value of a code at the members of a list, where the further
variables are `0`. -/
theorem map_val_getD {S Φ : Type} [CommRing S] [FunLike Φ R S] [RingHomClass Φ R S] (φ : Φ)
    (l : List R) (c : PolynomialCode) : φ (c.val (l.getD · 0)) = c.val ((l.map φ).getD · 0) := by
  simp only [map_val, ← l.getD_map 0 φ, map_zero]

/-- The Gödel number of a member of a list is at most that of the list. -/
theorem _root_.Encodable.encode_le_of_mem {α : Type*} [Encodable α] {a : α} {l : List α}
    (ha : a ∈ l) : encode a ≤ encode l := by
  induction ha with
  | head l => exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
  | tail b _ ih => exact (ih.trans (Nat.right_le_pair _ _)).trans (Nat.le_succ _)

/-- If each `x n` is zero or a member of `S`, the value at `x` of the polynomial with code `c` has
size over `S` at most the Gödel number of `c`. -/
theorem val_mem_smallPolyValues {S : Set R} {x : ℕ → R} (hx : ∀ n, x n = 0 ∨ x n ∈ S)
    (c : PolynomialCode) : c.val x ∈ smallPolyValues (encode c) S := by
  -- The Gödel number of a list exceeds those of its head and its tail. A further factor or a
  -- further term raises the size by one.
  have small (n) : x n ∈ smallPolyValues 1 S := by
    grind [zero_mem_smallPolyValues, mem_smallPolyValues_self]
  have monomial (m : List ℕ) : (m.map x).prod ∈ smallPolyValues (encode m) S := by
    induction m with
    | nil => exact one_mem_smallPolyValues
    | cons n m ih =>
      rw [List.map_cons, List.prod_cons, mul_comm]
      exact mul_mem_smallPolyValues_add
        (smallPolyValues_mono (Nat.right_le_pair ..) le_rfl ih) (small n)
  induction c with
  | nil => exact zero_mem_smallPolyValues
  | cons m c ih =>
    have le : encode m.2 ≤ (encode m).pair (encode c) :=
      (Nat.right_le_pair ..).trans (Nat.left_le_pair ..)
    refine add_mem_smallPolyValues_of_lt (g := encode m.2) ?_ ih
      (Nat.lt_succ_of_le (max_le le (Nat.right_le_pair ..)))
    cases sign : m.1 <;> simp [sign, monomial, neg_mem_smallPolyValues]

/-- The coded equations of a point are preserved and reflected by embeddings of fields. -/
theorem comp_mem_zeroSet_iff {F L : Type} [Field F] [Field L] (σ : F →+* L) {θ : F} {N : ℕ}
    {G : List PolynomialCode} {y : Fin N → F} : σ ∘ y ∈ zeroSet (σ θ) N G ↔ y ∈ zeroSet θ N G := by
  simp only [zeroSet, Set.mem_ofPred, ← List.map_ofFn, ← List.map_cons, ← map_val_getD, map_eq_zero]

/-- **A coded cone is cut out by forms.** Let `θ` lie in a field `F ⊆ ℂ`, and let the complex zeros
`zeroSet θ N G` of a list `G` of codes be a cone. Then they are the common zeros of forms over `F`
whose size over `θ` is at most the Gödel number of `G`. -/
theorem exists_isHomogeneous_zeroSet_eq {F : Type} [Field F] [Algebra F ℂ] {N : ℕ} {θ : F}
    {G : List PolynomialCode} (cone : ∀ t : ℂ, ∀ Y ∈ zeroSet (algebraMap F ℂ θ) N G,
      t • Y ∈ zeroSet (algebraMap F ℂ θ) N G) :
    ∃ E : Set (MvPolynomial (Fin N) F),
      (∀ P ∈ E, (∃ a, P.IsHomogeneous a) ∧ P ∈ smallPolysOver (encode G) {θ} (Fin N)) ∧
      zeroSet (algebraMap F ℂ θ) N G = {Y | ∀ P ∈ E, aeval Y P = 0} := by
  -- Evaluated at the list `l` of `θ` and the variables, a code `c` is a small polynomial `P c`.
  -- Take the homogeneous parts of these polynomials.
  let l : List (MvPolynomial (Fin N) F) := C θ :: List.ofFn X
  let P (c : PolynomialCode) := c.val (l.getD · 0)
  let w : Fin N → ℕ := 1
  refine ⟨{weightedHomogeneousComponent w a (P c) | (c ∈ G) (a)}, ?_, Set.ext fun Y ↦ ?_⟩
  · rintro _ ⟨c, hc, a, rfl⟩
    have size : P c ∈ smallPolysOver (encode G) {θ} (Fin N) :=
      smallPolyValues_mono (encode_le_of_mem hc) le_rfl (val_mem_smallPolyValues (by grind) c)
    exact ⟨⟨a, weightedHomogeneousComponent_isWeightedHomogeneous ..⟩,
      weightedHomogeneousComponent_mem_smallPolysOver size w a⟩
  -- A point lies in the cone if and only if its line does, and a polynomial vanishes on the line if
  -- and only if its parts vanish at the point.
  set ϑ := algebraMap F ℂ θ
  have value_eq (c) (t : ℂ) :
      aeval (weightedSMul w t Y) (P c) = c.val ((ϑ :: List.ofFn (t • Y)).getD · 0) := by
    simp only [P, map_val_getD]
    simp [l, w, ϑ, Function.comp_def, Pi.smul_def]
  calc Y ∈ zeroSet ϑ N G ↔ ∀ t ≠ (0 : ℂ), t • Y ∈ zeroSet ϑ N G :=
        ⟨fun mem t _ ↦ cone t Y mem, fun line ↦ by simpa using line 1 one_ne_zero⟩
    _ ↔ ∀ c ∈ G, ∀ t ≠ 0, aeval (weightedSMul w t Y) (P c) = 0 := by
        simpa only [zeroSet, Set.mem_ofPred, value_eq] using forall₂_comm
    _ ↔ ∀ c ∈ G, ∀ a, aeval Y (weightedHomogeneousComponent w a (P c)) = 0 := by
        simp only [aeval_weightedSMul_eq_zero_iff]
    _ ↔ _ := by grind

/-! ### The bound in terms of codes -/

/-- **The height bound on a hyperbolic variety, in terms of codes.** Let the code `w` give an
irreducible polynomial over `ℚ` with a complex root `θ`, and let the lists of codes `G`, `H` give
cones in `ℂ^N` over `ℤ[θ]`. Let the first be Kobayashi hyperbolic modulo the second. Let `y` be a
zero of `G` and not of `H`, over a number field `F` with a root `t` of `w` in place of `θ`. Then
`logHeight y ≤ ack 8 (g + [F : ℚ] + 1) (1 + log |D_F|)`, where `g` is `N` plus the Gödel numbers of
`w` and `G`. -/
theorem logHeight_le_of_mem_zeroSet {N : ℕ} {w : PolynomialCode} {G H : List PolynomialCode} {θ : ℂ}
    (irreducible : Irreducible (w.val fun _ ↦ (Polynomial.X : Polynomial ℚ)))
    (hθ : w.val (fun _ ↦ θ) = 0) (cone_G : ∀ c : ℂ, ∀ y ∈ zeroSet θ N G, c • y ∈ zeroSet θ N G)
    (cone_H : ∀ c : ℂ, ∀ y ∈ zeroSet θ N H, c • y ∈ zeroSet θ N H)
    (hyperbolic : IsHyperbolicModulo (zeroSet θ N G \ {0}) (zeroSet θ N H))
    {F : Type} [Field F] [NumberField F] {t : F} (ht : w.val (fun _ ↦ t) = 0) {y : Fin N → F}
    (mem : y ∈ zeroSet t N G) (notMem : y ∉ zeroSet t N H) :
    logHeight y ≤
      ack 8 (N + encode w + encode G + finrank ℚ F + 1) * (1 + Real.log |(discr F : ℝ)|) := by
  -- Embed the field of the point into `ℂ`, turn the codes into forms, and apply the height bound.
  -- That allows an excluded hypersurface of any size, so the bound does not depend on `H`.
  obtain rfl | y_ne := eq_or_ne y 0
  · rw [logHeight_zero]
    positivity [log_abs_discr_nonneg F]
  let g := N + encode w + encode G
  -- The code `w` gives a nonzero integer polynomial of size `g` with the root `t`.
  have t_small : t ∈ smallPolyRoots g ∅ := by
    refine mem_smallPolyRoots_iff_hasSmallRelation.2 <| hasSmallRelation_empty_iff.2
      ⟨w.val fun _ ↦ X (), fun zero ↦ irreducible.ne_zero ?_, ?_, by simpa [map_val] using ht⟩
    · simpa [map_val] using congrArg (aeval fun _ ↦ (Polynomial.X : Polynomial ℚ)) zero
    · exact (mem_smallPolyValues_range_X.1 (val_mem_smallPolyValues (by simp) w)).mono (by omega)
  -- As `w` is irreducible, `θ` is a conjugate of `t`.
  have conjugate : (minpoly ℚ t).aeval θ = 0 := by
    simp [← minpoly.eq_of_irreducible (x := t) irreducible (by simpa [map_val] using ht), map_val,
      hθ]
  obtain ⟨σ, rfl⟩ : ∃ σ : F →+* ℂ, σ t = θ :=
    (Embeddings.range_eval_eq_rootSet_minpoly F ℂ t).ge
      (Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero_of_finite ℚ t, conjugate⟩)
  let := σ.toAlgebra
  have value_map (P : MvPolynomial (Fin N) F) : aeval (σ ∘ y) P = σ (aeval y P) :=
    aeval_algebraMap_apply ℂ y P
  -- The first cone is cut out by forms `E` of size `g`. The second is cut out by forms `E'`, one of
  -- which, `h`, is not zero at `y`.
  obtain ⟨E, forms, cut_G : zeroSet (σ t) N G = _⟩ := exists_isHomogeneous_zeroSet_eq cone_G
  obtain ⟨E', forms', cut_H : zeroSet (σ t) N H = _⟩ := exists_isHomogeneous_zeroSet_eq cone_H
  rw [← comp_mem_zeroSet_iff σ] at mem notMem
  have on : ∀ P ∈ E, aeval y P = 0 := by simpa [cut_G, value_map] using mem
  obtain ⟨h, h_mem, h_ne⟩ : ∃ h ∈ E', aeval y h ≠ 0 := by simpa [cut_H, value_map] using notMem
  obtain ⟨⟨a, form⟩, -⟩ := forms' h h_mem
  have small (P) (hP : P ∈ E) : (∃ a, P.IsHomogeneous a) ∧ P ∈ smallPolys g (Fin N) :=
    (forms P hP).imp_right (smallPolysOver_mono le_add_self (Set.singleton_subset_iff.2 t_small) ·)
  -- So the variety is hyperbolic modulo the hypersurface `h = 0`, which misses `y`.
  have variety : zeroSet (σ t) N G \ {0} = {Y | Y ≠ 0 ∧ ∀ P ∈ E, aeval Y P = 0} := by
    simp [cut_G, Set.ext_iff, and_comm]
  rw [variety, cut_H] at hyperbolic
  exact logHeight_le_of_hyperbolicModulo (G := fun g ↦ ack 8 (g + 1)) (fun _ ↦ le_rfl) (by omega)
    small form y_ne on h_ne fun p hp q hq near ↦
      (hyperbolic p hp q hq near).imp_right fun ⟨on_p, on_q⟩ ↦ ⟨on_p h h_mem, on_q h h_mem⟩

attribute [local fun_prop] Computable.encode in
/-- The constant in `logHeight_le_of_mem_zeroSet` is a computable function of the number `N` of
variables, the codes `w` and `G`, and the degree `d` of the number field. -/
theorem computable_ack_encode :
    Computable fun ((N, w, G, d) : ℕ × PolynomialCode × List PolynomialCode × ℕ) ↦
      ack 8 (N + encode w + encode G + d + 1) := by
  fun_prop

end FunctionField
