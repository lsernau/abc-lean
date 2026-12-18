import Lib.Khovanskii.FewZeros

/-!
# Tame sets

This file defines tame sets, an analogue of sub-Pfaffian sets, for use in point counting. A
Khovanskii chain (`IsKhovanskiiChain`) is a family of real functions whose derivatives are
polynomials in the family and the coordinates, and in which a system of degree `d` has `d ^ O(1)`
regular solutions. A subset of a real normed space `X` is tame (`IsTameSet`) if it is the image of
the zero set of a system under a map, both polynomial in one such chain. Its degree bounds all the
degrees; its format bounds the number of variables and controls the exponent `O(1)`.

Adding unknowns, imposing polynomial conditions and taking a linear image keep a set tame, with
explicit degree and format (`IsTameSet.image_inter`). So that products of degrees need no formulas,
degrees are bounded by the terms `σ s` of a growth scale, a sequence in which each term is at least
the square of the one before. `Lib.Khovanskii.LimitSet` passes to limits of tame sets.

Reference: sub-Pfaffian sets with format and degree, Binyamini, Jones, Schmidt, Thomas, 2023, §1.
-/

open Set Function Module

namespace Khovanskii

variable {E X Y V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {𝒢 : FunctionFamily E}
      {σ : GrowthScale}
  {α α' c c' d s : ℕ} {A : Set X}

/-- The zeros of a polynomial system of degree at most `d` are those of one nonnegative polynomial
of degree at most `2 * d`, the sum of the squares of its coordinates. -/
theorem _root_.IsPolyIn.exists_nonneg_eq_zero_iff [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {f : E → V} (hf : IsPoly 𝒢 d f) :
    ∃ g : E → ℝ, IsPoly 𝒢 (2 * d) g ∧ (∀ x, 0 ≤ g x) ∧ ∀ x, g x = 0 ↔ f x = 0 := by
  let basis := finBasis ℝ V
  refine ⟨fun x => ∑ i, basis.coord i (f x) ^ 2, .sum fun i _ => (hf.map (basis.coord i)).pow 2,
    fun x => by positivity, fun x => ?_⟩
  simp [Finset.sum_eq_zero_iff_of_nonneg, sq_nonneg, ← basis.forall_coord_eq_zero_iff]

/-- The zero set of a polynomial system on `ℝ ^ Λ` is a real algebraic set with one equation. -/
theorem _root_.IsPolyIn.exists_setOf_eq_zero_eq {Λ : Type} [Fintype Λ] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {f : (Λ → ℝ) → V} (hf : IsPoly ∅ d f) :
    ∃ F : MvPolynomial Λ ℝ, {v | f v = 0} = {v | F.eval v = 0} := by
  obtain ⟨g, poly, -, zero_iff⟩ := hf.exists_nonneg_eq_zero_iff
  obtain ⟨F, value : ∀ v, F.eval v = g v⟩ := poly.exists_mvPolynomial_eval_eq
  exact ⟨F, by simp [value, zero_iff]⟩

/-- A set is tame of degree `α` and format `c` if it is `φ '' {z | g z = 0}`, where `φ` and `g` are
polynomials of degree at most `α` in a Khovanskii chain of degree `α` and format `c`, on a real
vector space of dimension at most `c`. This imitates sub-Pfaffian sets; the empty chain gives the
images of real algebraic sets under polynomial maps. -/
inductive IsTameSet (α c : ℕ) : Set X → Prop
  /-- The image under `φ` of the zero set of `g` is tame. -/
  | image {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {𝒢 : FunctionFamily E}
    {φ : E → X} {g : E → V}
    (dim : finrank ℝ E ≤ c) (chain : IsKhovanskiiChain 𝒢 α c) (map : IsPoly 𝒢 α φ)
    (system : IsPoly 𝒢 α g) : IsTameSet α c (φ '' {z | g z = 0})

/-- A tame set is also tame of any larger degree and format. -/
theorem IsTameSet.mono (h : IsTameSet α c A) (degree : α ≤ α') (format : c ≤ c') :
    IsTameSet α' c' A := by
  obtain ⟨dim, chain, map, system⟩ := h
  exact ⟨dim.trans format, chain.mono degree format, map.mono degree, system.mono degree⟩

/-- **Semialgebraic operations keep sets tame.** Let `A` be tame of degree `σ s` and format `c`. Let
`f` and `g` be ordinary polynomial maps, of degree at most `σ s`, in a point `x` and further
unknowns `t`. Then the image under a linear map `ψ` of the pairs `(x, t)` with `x ∈ A`, `f = 0` and
`g ≥ 0` is tame of degree `σ (s + 2)`. The format grows by one more than the number of coordinates
of `t`. -/
theorem IsTameSet.image_inter [FiniteDimensional ℝ E] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (h : IsTameSet (σ s) c A) (ψ : X × E →ₗ[ℝ] Y) {f : X × E → V}
    {g : X × E → ℝ} (hf : IsPoly ∅ (σ s) f) (hg : IsPoly ∅ (σ s) g) :
    IsTameSet (σ (s + 2)) (c + finrank ℝ E + 1) (ψ '' {z | z.1 ∈ A ∧ f z = 0 ∧ 0 ≤ g z}) := by
  -- Let `A` be the image under `φ` of `G = 0`. Add the unknowns `t` and `r`, and the equations
  -- `f = 0` and `g = r * r` at the point `(φ e, t)`.
  obtain @⟨E', _, _, _, _, _, _, _, 𝒢, φ, G, dim, chain, poly, hG⟩ := h
  let π := ContinuousLinearMap.fst ℝ E' (E × ℝ)
  have new : IsPoly (comap π 𝒢) (σ s) Prod.snd := (isPoly_linear .id).snd.mono (σ.one_le s)
  have point : IsPoly (comap π 𝒢) (σ s) fun (e, t, _) => (φ e, t) := (poly.comap π).prodMk new.fst
  have square : IsPoly (comap π 𝒢) (σ s * σ s) fun (_, _, r) => r * r :=
    (new.snd.mul new.snd).mono (Nat.add_le_mul (σ.two_le s) (σ.two_le s))
  let F : E' × E × ℝ → _ := fun (e, t, r) => (G e, f (φ e, t), g (φ e, t) - r * r)
  have system : IsPoly (comap π 𝒢) (σ s * σ s) F :=
    ((hG.comap π).mono (Nat.le_mul_self _)).prodMk
      ((hf.comp_of_empty point).prodMk ((hg.comp_of_empty point).sub square))
  have eq : ψ '' {z | z.1 ∈ φ '' {e | G e = 0} ∧ f z = 0 ∧ 0 ≤ g z} =
      (fun (e, t, _) => ψ (φ e, t)) '' {z | F z = 0} := by
    ext y
    simp [F, sub_eq_zero, ← Real.isSquare_iff, IsSquare, and_assoc]
  exact eq ▸ ⟨by simpa [add_assoc], (chain.comap π Prod.fst_surjective).mono (by small) (by omega),
    (point.map ψ).mono (by small), system.mono (by small)⟩

end Khovanskii
