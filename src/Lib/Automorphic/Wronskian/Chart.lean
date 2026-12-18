import Lib.Complex.Holomorphic.Wronskian
import Lib.Automorphic.Holomorphic.VectorField
import Lib.Automorphic.Weight.Slash

/-!
# The Wronskian of functions on a hermitian domain

This file defines the Wronskian (or Jacobian) of automorphic forms in several variables. Let
`D.domain` be a hermitian symmetric domain of dimension `N = D.dim`, with a global Harish-Chandra
chart `c`. The Wronskian of `N + 1` functions is the determinant of their values and first partial
derivatives. That it is holomorphic if they are, and its transformation law, are proved in
`Lib.Automorphic.Holomorphic.Slash`.

Reference: Wang and Williams, *Free algebras of modular forms on ball quotients*, 2021, Thm 3.1, for
balls; Aoki and Ibukiyama, 2005, Prop. 2.1, for Siegel forms; cf. Rankin, 1956, for one variable.
-/

open Matrix Complex Filter Topology

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ}

/-- The first jet `(f, ∂_1 f, …, ∂_N f)` of `f` at `y` in the chart `c`, where `N = D.dim`. It is a
row of a Wronskian. -/
def Chart.firstJet (c : D.Chart) (f : (Fin n → ℝ) → ℂ) (y : Fin n → ℝ) : Fin (D.dim + 1) → ℂ :=
  Fin.cons (f y) (c.partialDeriv · f y)

/-- The Wronskian `det (f_i, ∂_1 f_i, …, ∂_N f_i)` of `N + 1` functions in the chart `c`, where
`N = D.dim`. In one variable it is `f_0 f_1' - f_1 f_0'`. -/
def Chart.wronskian (c : D.Chart) (f : Fin (D.dim + 1) → (Fin n → ℝ) → ℂ) (y : Fin n → ℝ) : ℂ :=
  (of fun i => c.firstJet (f i) y).det

variable (c : D.Chart) {f f' : Fin (D.dim + 1) → (Fin n → ℝ) → ℂ}

/-- On the domain this is the Wronskian of the functions read in the chart. -/
theorem Chart.wronskian_eq_wronskianAt (hy : y ∈ D.domain) :
    c.wronskian f y = wronskianAt (f · ∘ c.point) (c.coord y) := by
  unfold wronskianAt firstJetsAt
  simp only [wronskian, firstJet, partialDeriv, Function.comp, c.point_coord hy]

/-- On the domain the Wronskian depends only on the values of the functions on the domain. -/
theorem Chart.wronskian_congr (eq : ∀ i, Set.EqOn (f i) (f' i) D.domain) (hy : y ∈ D.domain) :
    c.wronskian f y = c.wronskian f' y := by
  simp only [wronskian, firstJet, eq _ hy, c.partialDeriv_congr (eq _) hy]

/-- Functions with a nonzero Wronskian at a point do not all vanish there. -/
theorem Chart.ne_zero_of_wronskian_ne_zero {c : D.Chart} (ne : c.wronskian f y ≠ 0) : (f · y) ≠ 0 :=
  fun zero ↦ ne (det_eq_zero_of_column_eq_zero 0 (congrFun zero))

/-- Multiplying `N + 1` functions by `u` multiplies their Wronskian by `u ^ (N + 1)`. -/
theorem Chart.wronskian_mul {u} (hu : D.IsHolomorphic u)
    (hf : ∀ i, D.IsHolomorphic (f i)) (hy : y ∈ D.domain) :
    c.wronskian (u * f ·) y = u y ^ (D.dim + 1) * c.wronskian f y := by
  simpa [c.wronskian_eq_wronskianAt hy, c.point_coord hy] using! wronskianAt_mul
    (c.isHolomorphic_iff.1 hu _ (c.coord_mem hy))
    fun i ↦ c.isHolomorphic_iff.1 (hf i) _ (c.coord_mem hy)

variable (D) in
/-- The vector of the Wronskians, in the fixed chart, of all choices `J` of `N + 1` of the `θ_j`. -/
abbrev wronskians {κ : Type} (θ : (Fin n → ℝ) → κ → ℂ) (y : Fin n → ℝ)
    (J : Fin (D.dim + 1) → κ) : ℂ :=
  D.fixedChart.wronskian (fun l x ↦ θ x (J l)) y

/-- The weight `(N + 1) k + 1` of the Wronskian of `N + 1` forms of weight `k`, with `N` the
dimension of the domain. The `k`-th power of this Wronskian has the weight of `(N + 1) k + 1` such
forms. -/
abbrev wronskianDegree (D : HermitianDatum n) (k : ℕ) : ℕ := (D.dim + 1) * k + 1

/-- The value at the point `y` of `G_J = ω W_J ^ k`, where `W_J` is the Wronskian of the members
`θ_(J 0), …, θ_(J N)` of the family `θ`, in a Harish-Chandra chart chosen once and for all
(`fixedChart`). For forms of weight `k` the weight of `G_J` is a multiple of `k`, so it can be
compared with polynomials in the `θ_i`. The constant `ω` is a normalisation: it makes one `G_J`
equal to `1` at the base point in `New.Shimura.SmallForms.Deformation.Defs`, and makes the `G_J` of
a chart a product of coordinates in `Model.WronskianChart`. -/
def wronskianPowers (k : ℕ) {κ : Type} (D : HermitianDatum n) (θ : (Fin n → ℝ) → κ → ℂ) (ω : ℂ)
    (y : Fin n → ℝ) (J : Fin (D.dim + 1) → κ) : ℂ :=
  ω * D.wronskians θ y J ^ k

/-- The functions `(1, z_1, …, z_N)`: the constant `1` and the coordinates of the chart `c`. -/
def Chart.homogeneousCoord (l : Fin (D.dim + 1)) (x : Fin n → ℝ) : ℂ :=
  Fin.cons (α := fun _ ↦ ℂ) 1 (c.coord x) l

/-- The constant `1` and the coordinates of a chart are holomorphic and bounded. -/
theorem Chart.homogeneousCoord_mem_growthLE : ∀ l, c.homogeneousCoord l ∈ D.growthLE 0 :=
  Fin.cases (SetLike.one_mem_graded _) c.coord_mem_growthLE

/-- The Wronskian of combinations `∑ a_lj θ_j` is a combination of the Wronskians of the `θ_j`. -/
theorem Chart.wronskian_eq_sum {κ : Type} [Fintype κ] {θ : (Fin n → ℝ) → κ → ℂ}
    {a : Fin (D.dim + 1) → κ → ℂ} (hθ : ∀ j, D.IsHolomorphic (θ · j))
    (eq : ∀ l, ∀ y ∈ D.domain, f l y = ∑ j, a l j * θ y j) (hy : y ∈ D.domain) : c.wronskian f y =
      ∑ J : Fin (D.dim + 1) → κ, (∏ l, a l (J l)) * c.wronskian (fun l x ↦ θ x (J l)) y := by
  -- The first jet of `f_l` is the same combination of the first jets of the `θ_j`.
  have jets (l) : c.firstJet (f l) y = ∑ j, a l j • c.firstJet (θ · j) y := by
    have derivative := HasFDerivAt.fun_sum (u := .univ) fun j _ ↦
      ((hθ j).differentiableAt_comp_point c hy).hasFDerivAt.const_mul (a l j)
    have partials (p) : c.partialDeriv p (f l) y = ∑ j, a l j * c.partialDeriv p (θ · j) y :=
      (c.partialDeriv_congr (eq l) hy p).trans
        (by simpa using! congr($derivative.fderiv (Pi.single p 1)))
    ext p
    cases p using Fin.cases <;> simp [firstJet, eq l y hy, partials]
  -- The determinant is multilinear in its rows.
  change detRowAlternating.toMultilinearMap (fun l ↦ c.firstJet (f l) y) = _
  simp only [jets, MultilinearMap.map_sum, MultilinearMap.map_smul_univ]
  rfl

end HermitianDatum
