import Lib.Abelian.Form.Closed
import Lib.Abelian.LogGroup.Charts
import Lib.Abelian.LogGroup.CutOut

/-!
# An abelian variety as a group with invariant forms

This file prepares abelian varieties for Faltings' theorem on subvarieties and its height bounds
(`Theorems.Faltings`), which are proved for commutative group varieties given by explicit
equations, group law and invariant one-forms (`GroupWithLogForms`). Here an abelian variety `A` over
a field `K`, with an embedding `c` in `ℙ^r`, is put in this shape (`groupWithLogForms`). The group
law is given by finitely many *subtraction laws*: vectors of polynomials in the coordinates of `P`
and `Q` that are homogeneous coordinates of `P - Q` wherever they are not zero. The group has no
boundary, and its forms are closed.

A closed subset has finitely many equations (`exists_cutsOut`), and a coset inside it lies in a
coset with equations of bounded degree (`exists_coset_isCutOutInDegree`).

Reference: for addition laws, Lange and Ruppert, *Complete systems of addition laws on abelian
varieties*, 1985.
-/

open MvPolynomial

namespace AbelianVariety

variable {K : Type} [Field K] {A : AbelianVariety K} {r : ℕ} (c : A.ClosedEmbedding (r + 1))

/-- **Finitely many subtraction laws form a complete system**: at each pair of points over each
field one of them is not zero. -/
theorem exists_isCompleteSystem :
    ∃ (n : ℕ) (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) K),
      ∀ {L : Type} [Field L] [Algebra K L] {P Q : A.points (algebraMap K L)} {x y},
        (proj c P).HasCoordinates x → (proj c Q).HasCoordinates y →
          (proj c (P - Q)).IsCompleteSystem fun j l ↦ aeval (Sum.elim x y) (law j l) := by
  -- Finitely many entries `H l` of laws `H` have the common zeros of all entries. Take the laws to
  -- which these entries belong.
  obtain ⟨n, chosen, same_zeros⟩ := exists_fin_forall_aeval_eq_zero
    fun p : {H // IsSubtractionLaw c H} × Fin (r + 1) ↦ p.1.val p.2
  refine ⟨n, fun j ↦ (chosen j).1.val, fun hx hy ↦ ⟨?_, fun j ↦ (chosen j).1.prop hx hy⟩⟩
  -- Some law `H` has an entry that is not zero at `(x, y)`, so the chosen ones do not all vanish.
  by_contra! vanish
  obtain ⟨H, isLaw, l, ne⟩ := exists_isSubtractionLaw_aeval_ne_zero hx hy
  exact ne ((same_zeros _).1 (fun j ↦ vanish j _) (⟨H, isLaw⟩, l))

/-- An abelian variety embedded in `ℙ^r` by `c`, described by equations, group law and
invariant one-forms, so that the theorems on `GroupWithLogForms` apply to it. It is closed in `ℙ^r`,
so it has no boundary and the forms have no poles. Its equations are those of `exists_equations`,
and its laws those of `exists_isCompleteSystem`. The forms are the Maurer–Cartan
forms; their values are the logarithmic derivative of a point (`AbelianVariety.logDeriv`). Its
points are by definition those of `A`, with the same coordinates
(`coordinates_iff`). -/
noncomputable def groupWithLogForms : Faltings.GroupWithLogForms K r := by
  -- The equations of `A`; that they are homogeneous is not needed here.
  choose ι equation homogeneous zero_iff using exists_equations c ⊤
  choose n law complete using exists_isCompleteSystem c
  -- In the chart `b` the `a`-th invariant form is `∑ l, form a b l · d (X l / X b)`.
  choose form velocity_eq using fun a b =>
    A.exists_logDeriv_eq_sum (c.affine b) (surjective_aeval_ratio c b) a
  -- The function `form a b l` is a polynomial `coeff a b l` in the affine coordinates of the chart.
  choose coeff form_eq using fun a b l => surjective_aeval_ratio c b (form a b l)
  exact {
    Point L _ _ := A.points (algebraMap K L)
    proj := ⟨proj c, proj_injective⟩
    ι, equation
    boundaryCoords _ := ∅
    exists_has_iff := by
      intro L _ _ x
      simpa [Function.ne_iff, pointsIn] using (zero_iff (y := x)).symm
    κ := Fin n
    law, complete
    α := Fin A.dim
    formCoeff := coeff
    logDeriv := .pi A.logDeriv
    value_eq := by
      -- As `x b = 1`, the functions `X l / X b` have the values `x l`.
      intro L _ _ P x b hx hb D a
      have ne := ne_zero_of_eq_one hb
      simp [velocity_eq a b L D P ((pointMem_iff hx).2 ne), ← form_eq, pointValue_aeval hx ne,
        pointValue_ratio hx ne, hb]
    spanning := by
      -- A point with logarithmic derivative zero has constant affine coordinates.
      intro L _ _ P D zero
      obtain ⟨j, mem⟩ := exists_pointMem_chart c P
      exact ⟨_, hasCoordinates_affineCoord mem, fun l ↦ by
        simpa using (logDeriv_eq_iff (c.affine j) mem).1 zero (c.s j l)⟩ }

instance : Finite (groupWithLogForms c).κ := inferInstanceAs (Finite (Fin _))

instance : Finite (groupWithLogForms c).α := inferInstanceAs (Finite (Fin _))

theorem hasClosedForms_groupWithLogForms : (groupWithLogForms c).HasClosedForms :=
  fun _ _ _ ↦ A.logDeriv_lie

/-- At each prime a point reduces into some chart, and no chart has boundary. -/
theorem boundaryCount_groupWithLogForms {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    (groupWithLogForms c).boundaryCount z = 0 := by
  classical
  refine finsum_eq_zero_of_forall_eq_zero fun v ↦ finsum_eq_if.trans (ite_eq_right fun less ↦ ?_)
  obtain ⟨o, largest⟩ := Finite.exists_max fun o ↦ v.valuation F (z o)
  obtain ⟨j, lt⟩ := less o rfl
  exact lt.not_ge (largest j)

/-! ### Subvarieties and cosets -/

/-- A closed subset has finitely many homogeneous equations, which serve over every field. -/
theorem exists_cutsOut {X : Set A.toOver.left} (hX : IsClosed X) :
    ∃ (m : ℕ) (e : Fin m → MvPolynomial (Fin (r + 1)) K),
      ∀ (E : Type) [Field E] [Algebra K E], c.CutsOut e (A.pointsIn X E) := by
  -- There are equations `F` of `X`, and finitely many of them have the same common zeros.
  obtain ⟨_, F, homogeneous, zero_iff⟩ := exists_equations c ⟨X, hX⟩
  obtain ⟨m, kept, same_zeros⟩ := exists_fin_forall_aeval_eq_zero F
  refine ⟨m, F ∘ kept, fun E _ _ ↦ ⟨fun _ ↦ homogeneous _, fun y hy ↦ ?_⟩⟩
  simp only [coordinates_iff, and_comm (a := _ ∈ _)]
  exact (same_zeros y).trans ((and_iff_left hy).symm.trans zero_iff)

namespace ClosedEmbedding.CutsOut

variable {c} {E ι κ : Type} [Field E] [Algebra K E] {e : ι → MvPolynomial (Fin (r + 1)) K}
  {V : Set (A.points (algebraMap K E))} (cuts : c.CutsOut e V)
include cuts

/-- A nonzero solution of the equations of `V` is a point of `A`, so it satisfies the equations of
the group. -/
theorem aeval_equation (y : Fin (r + 1) → E) (ne : y ≠ 0) (zero : ∀ i, aeval y (e i) = 0) (i) :
    aeval y ((groupWithLogForms c).equation i) = 0 :=
  have ⟨P, _, has⟩ := (cuts.zero_iff y ne).1 zero
  Projectivization.HasCoordinates.aeval_equation (G := groupWithLogForms c) (P := P)
    (coordinates_iff.1 has) i

/-- The set `V` consists of the points of the group at which its equations vanish. -/
theorem zeroSet_eq : (groupWithLogForms c).zeroSet e E = V := by
  -- A point `P` is the only one with its coordinates.
  ext P
  have has := (proj c P).hasCoordinates_rep
  refine (cuts.zero_iff _ has.ne_zero).trans ⟨?_, fun mem ↦ ⟨P, mem, coordinates_iff.2 has⟩⟩
  rintro ⟨Q, mem, has_Q⟩
  exact proj_injective (has.ext (coordinates_iff.1 has_Q)) ▸ mem

open Projectivization in
/-- **Cosets in a subvariety can be taken of bounded degree.** Let `g ≥ r` bound the degrees of the
equations of `V` and of subtraction laws on `V`. A coset `P + H ⊆ V` lies in a coset `P + H' ⊆ V`
such that `H'` and `P + H'` have equations of degree at most `(g + 2) ^ (2 (g + 2)²)`, the bound
that elimination gives. -/
theorem exists_coset_isCutOutInDegree [IsAlgClosed E] {g : ℕ} (r_le : r ≤ g)
    (degree_le : ∀ i, (e i).totalDegree ≤ g)
    {law : κ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) K}
    (laws : c.IsSubtractionSystemOn law V) (law_le : ∀ j l, (law j l).totalDegree ≤ g) {P}
    {H : AddSubgroup (A.points (algebraMap K E))} (coset : ∀ b ∈ H, P + b ∈ V) :
    ∃ H' ≥ H, (∀ b ∈ H', P + b ∈ V) ∧ c.IsCutOutInDegree ((g + 2) ^ (2 * (g + 2) ^ 2)) H'.carrier ∧
      c.IsCutOutInDegree ((g + 2) ^ (2 * (g + 2) ^ 2)) ((P + ·) '' H') := by
  -- Read the coordinates as those of the images under the embedding `θ` in `ℙ^r`.
  let θ : A.points (algebraMap K E) ↪ _ := ⟨proj c, proj_injective⟩
  have hV : IsCutOut θ g V :=
    .of_equations degree_le (by simpa only [coordinates_iff] using! cuts.zero_iff)
  have forms {d S} (cut : IsCutOut θ d S) : c.IsCutOutInDegree d S :=
    have ⟨μ, τ, homogeneous, degree, zero_iff⟩ := cut.exists_forms
    ⟨μ, τ, ⟨homogeneous, by simpa only [coordinates_iff] using! zero_iff⟩, degree⟩
  -- The laws compute differences of points of `V`, so they give formulas of degree `g` for the maps
  -- `Q ↦ Q - w` and `Q ↦ w - Q`.
  simp only [IsSubtractionSystemOn, coordinates_iff] at laws
  have sub (w) (hw : w ∈ V) : HasFormulaOn θ V (· - w) g ∧ HasFormulaOn θ V (w - ·) g :=
    hasFormulaOn_sub (fun Q hQ R hR x y hx hy ↦ (laws Q hQ R hR x y hx hy).elim .mk) law_le hw
  obtain ⟨H', le, inside, cut, cut_coset⟩ := hV.exists_coset (by simpa) sub coset
  exact ⟨H', le, inside, forms cut, forms cut_coset⟩

end ClosedEmbedding.CutsOut

end AbelianVariety
