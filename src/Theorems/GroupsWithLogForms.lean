import Theorems.Bridge.MultiplicativeGroup
import New.Faltings.Cosets.Finite

/-!
# Points on subvarieties of commutative groups with logarithmic forms

Faltings (1991, 1994) for abelian varieties and Vojta (1996) for semiabelian varieties proved that
the integral points of a subvariety lie on finitely many cosets inside it. This file has theorems of
this type, with explicit height bounds, for commutative groups `G ⊆ ℙ^r` given with invariant
logarithmic one-forms that span the cotangent spaces (`Faltings.GroupWithLogForms`). It is not
claimed that every semiabelian variety carries such data; an abelian variety in `ℙ^r` does, which
gives `Theorems.Faltings`. Invariant forms on a commutative group variety are always closed; this
is asked below only because it is not proved here for such data in general.

A subvariety is given by homogeneous polynomials `e i`; in the height bounds they are equations in
`ℙ^r`, so their common zeros satisfy the equations of `G`. Subgroups consist of points over an
algebraic closure `E` of the number field `F`. The height `logHeight` is relative to the field of
the coordinates, `ack` is Ackermann's function, and `G.boundaryCount z` sums `log N v` over the
primes `v` at which the point `z` reduces into the boundary.
-/

open MvPolynomial NumberField Height Module Faltings

namespace Theorems

open IsDedekindDomain in
/-- **Integral points lie on finitely many cosets**, a theorem of the type of Faltings (1994) and
Vojta (1996). Let `G ⊆ ℙ^r` over a number field `F` have finitely many subtraction laws and finitely
many invariant forms, which are closed. Let `X` be a subvariety and `S` a finite set of primes of
`F`. A point with coordinates `z` in `F` is `S`-integral if at each prime outside `S` it reduces
into a chart without boundary. There are finitely many cosets `Q + B` of connected algebraic
subgroups of `G(F̄)` (subgroups with equations of some size), each contained in `X`, that contain
all `S`-integral points of `X`. -/
theorem faltings_logForms {F E ι : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
    [IsAlgClosure F E] {r : ℕ} (G : GroupWithLogForms F r) [Finite G.κ] [Finite G.α]
    (closed : G.HasClosedForms) (e : ι → MvPolynomial (Fin (r + 1)) F)
    (homogeneous : ∀ i, ∃ d, (e i).IsHomogeneous d) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ cosets : Finset (G.Point E × AddSubgroup (G.Point E)),
      (∀ c ∈ cosets, ∀ b ∈ c.2, c.1 + b ∈ G.zeroSet e E) ∧
      (∀ c ∈ cosets, ∃ g, G.IsSubgroupOfSize g c.2) ∧
      ∀ P ∈ G.zeroSet e E, ∀ z : Fin (r + 1) → F, (G.proj P).HasCoordinates (algebraMap F E ∘ z) →
        (∀ v ∉ S, ∃ o, G.boundaryCoords o = ∅ ∧ ∀ j, v.valuation F (z j) ≤ v.valuation F (z o)) →
          ∃ c ∈ cosets, P - c.1 ∈ c.2 :=
  have : CharZero E := Algebra.charZero_of_charZero F E
  have ⟨_, cuts⟩ := G.exists_cutsOutSubvariety_zeroSet homogeneous
  G.exists_finite_cosets F closed cuts S

/-- **A height bound of Faltings–Vojta type, off the infinite cosets.** Let `g` bound the degrees of
the equations in `ℙ^r` of a subvariety `X` of `G ⊆ ℙ^r` and their number plus `r`, and let `H ≥ 0`
bound the heights of their coefficients relative to `F`. A point of `X` with coordinates `z` in `F`
lies on a coset of an infinite subgroup inside `X`, or
  `h(z) ≤ a(g) (N + H) + a(g + [F : ℚ]) (1 + log |D_F|)`,
where `a(g) = ack 8 (g + 5)` and `N` sums the logarithms of the norms of the primes at which `z`
reduces into the boundary. For `x + y = 1` in the torus of the `(1 : x : 1 / x : y : 1 / y)`, which
contains no infinite coset, this has the shape of the abc inequality with a large constant in place
of `1 + ε`. Neither the forms nor the group law enter the bound. -/
theorem faltings_logForms_effective {F E ι : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
    [IsAlgClosure F E] [Fintype ι] {r g : ℕ} (G : GroupWithLogForms F r)
    (e : ι → MvPolynomial (Fin (r + 1)) F) (homogeneous : ∀ i, ∃ d, (e i).IsHomogeneous d)
    (inside : ∀ y : Fin (r + 1) → E, y ≠ 0 → (∀ i, aeval y (e i) = 0) →
      ∀ j, aeval y (G.equation j) = 0)
    (card_le : Fintype.card ι + r ≤ g) (degree_le : ∀ i, (e i).totalDegree ≤ g)
    {H : ℝ} (nonneg : 0 ≤ H) (height_le : ∀ i m, logHeight₁ ((e i).coeff m) ≤ H)
    {P : G.Point E} (mem : P ∈ G.zeroSet e E) {z : Fin (r + 1) → F}
    (coordinates : (G.proj P).HasCoordinates (algebraMap F E ∘ z)) :
    (∃ B : AddSubgroup (G.Point E), Infinite B ∧ ∀ b ∈ B, P + b ∈ G.zeroSet e E) ∨
      logHeight z ≤ ack 8 (g + 5) * (G.boundaryCount z + H) +
        ack 8 (g + finrank ℚ F + 5) * (1 + Real.log |(discr F : ℝ)|) :=
  have cuts : G.CutsOutSubvariety e (G.zeroSet e E) := ⟨homogeneous, inside, .rfl⟩
  cuts.exists_infinite_or_logHeight_le card_le degree_le nonneg height_le coordinates mem

/-- **Each point lies on a coset of bounded complexity.** Let `G ⊆ ℙ^r` and its subvariety `X` be
defined over a number field `k`, and let the invariant forms be closed. Let `g` bound `r`, `[k : ℚ]`
and the degrees and absolute coefficient heights of the equations of `X` in `ℙ^r`, of the
subtraction laws and of the forms; put `a(g) = ack 6 (g + 5)`. Then each point `P` of `X` with
coordinates `z` in a number field `F ⊇ k` lies on a coset `Q + B` inside `X`. The subgroup `B`,
which may be trivial, is an irreducible subvariety with equations of size `a(g)`, and `Q` has
coordinates `y` in a field `F'` with `[F' : F] ≤ a(g)` and
  `h(y) ≤ a(g) N + a(g + [F : ℚ]) (1 + log |D_F|)`.
Here the height is relative to `F'`, and `N` sums the logarithms of the norms of the primes of `F`
at which `z` reduces into the boundary. -/
theorem faltings_logForms_cosets {k F E ι : Type} [Field k] [NumberField k] [Field F]
    [NumberField F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    [IsAlgClosure F E] {r g : ℕ} (G : GroupWithLogForms k r) (closed : G.HasClosedForms)
    (e : ι → MvPolynomial (Fin (r + 1)) k) (homogeneous : ∀ i, ∃ d, (e i).IsHomogeneous d)
    (inside : ∀ y : Fin (r + 1) → E, y ≠ 0 → (∀ i, aeval y (e i) = 0) →
      ∀ j, aeval y (G.equation j) = 0)
    (finrank_le : finrank ℚ k ≤ g) (dimension_le : r ≤ g)
    (equations : ∀ i, (e i).totalDegree ≤ g ∧ ∀ m, absLogHeight₁ ((e i).coeff m) ≤ g)
    (laws : ∀ j l, (G.law j l).totalDegree ≤ g ∧ ∀ m, absLogHeight₁ ((G.law j l).coeff m) ≤ g)
    (forms : ∀ a b l, (G.formCoeff a b l).totalDegree ≤ g ∧
      ∀ m, absLogHeight₁ ((G.formCoeff a b l).coeff m) ≤ g)
    {P : G.Point E} (mem : P ∈ G.zeroSet e E) {z : Fin (r + 1) → F}
    (coordinates : (G.proj P).HasCoordinates (algebraMap F E ∘ z)) :
    ∃ (B : AddSubgroup (G.Point E)) (Q : G.Point E) (F' : IntermediateField F E)
      (_ : NumberField F') (y : Fin (r + 1) → F'),
      G.IsSubgroupOfSize (ack 6 (g + 5)) B ∧ (G.proj Q).HasCoordinates (algebraMap F' E ∘ y) ∧
      P - Q ∈ B ∧ (∀ b ∈ B, Q + b ∈ G.zeroSet e E) ∧ finrank F F' ≤ ack 6 (g + 5) ∧
      logHeight y ≤ ack 6 (g + 5) * G.boundaryCount z +
        ack 6 (g + finrank ℚ F + 5) * (1 + Real.log |(discr F : ℝ)|) :=
  have cuts : G.CutsOutSubvariety e (G.zeroSet e E) := ⟨homogeneous, inside, .rfl⟩
  cuts.exists_coset_of_bounded_complexity closed finrank_le dimension_le equations laws forms
    coordinates mem

/-- The hypotheses on the group can be met with a nonempty boundary. The multiplicative group,
embedded in `ℙ²` by `t ↦ (1 : t : 1 / t)`, is a group with finitely many subtraction laws and
finitely many closed logarithmic forms, and `x₀ ≠ 0` is its only chart without boundary. -/
theorem exists_groupWithLogForms_multiplicative (k : Type) [Field k] :
    ∃ G : GroupWithLogForms k 2, Finite G.κ ∧ Finite G.α ∧ G.HasClosedForms ∧
      (∀ o, G.boundaryCoords o = ∅ ↔ o = 0) ∧
      ∀ (L : Type) [Field L] [Algebra k L], ∃ φ : Additive Lˣ ≃+ G.Point L, ∀ t : Lˣ,
        (G.proj (φ (.ofMul t))).HasCoordinates ![1, t, (t : L)⁻¹] := by
  refine ⟨Bridge.multiplicativeGroup k, inferInstanceAs (Finite Unit),
    inferInstanceAs (Finite Unit), ?_, by simp [Bridge.multiplicativeGroup],
    fun _ _ _ ↦ ⟨.refl _, fun _ ↦ ⟨_, rfl⟩⟩⟩
  -- The form `dt / t` is closed.
  intro L _ _ (t : Lˣ) δ δ' _
  change ⁅δ, δ'⁆ t / t = δ (δ' t / t) - δ' (δ t / t)
  simp [Derivation.leibniz_div, Derivation.commutator_apply]
  field

end Theorems
