import Definitions.AbelianVariety.ClosedEmbedding
import Theorems.GroupsWithLogForms
import Lib.Abelian.Variety.Projective
import New.Faltings.Cosets.Abelian

/-!
# Faltings' theorem on subvarieties of abelian varieties

Let `X` be a closed subvariety of an abelian variety `A` over a number field `K`. Its rational
points form a finite union of cosets of subgroups of `A(K)` (`faltings`), and a finitely generated
group of algebraic points meets `X` in finitely many cosets (`mordell_lang`). The
height of a rational point on no infinite coset has an explicit bound (`faltings_effective`,
`faltings_effective_degree`). These bounds refer to a closed embedding in `ℙ^r`, which exists
(`exists_closedEmbedding`). The field `E` is an algebraic closure `K̄` of `K`. The theorems
`faltings` and `faltings_effective` follow from the case without boundary of their analogues in
`Theorems.GroupsWithLogForms`.
-/

open NumberField Height Module MvPolynomial AbelianVariety

namespace Theorems

/-- **Faltings' theorem** (1991, 1994; conjectured by Lang). Let `X` be a closed subset of an
abelian variety `A` over a number field `K`. Then `X(K)` is a finite union of cosets of subgroups
of `A(K)`. This is equivalent to the form with translates of abelian subvarieties: the Zariski
closure of such a coset lies in `X` and is a finite union of translates of an abelian subvariety
(classical; not proved here). Finitely many cosets of connected algebraic subgroups of `A(K̄)`,
inside `X` and containing `X(K)`, come from `faltings_logForms` with the existence theorems
below. -/
theorem faltings {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    {X : Set A.toOver.left} (closed : IsClosed X) :
    ∃ cosets : Finset (A.RationalPoint × AddSubgroup A.RationalPoint),
      ∀ P : A.RationalPoint, P ∈ A.pointsIn X K ↔ ∃ c ∈ cosets, P - c.1 ∈ c.2 := by
  let f := Algebra.ofId K (AlgebraicClosure K)
  obtain ⟨r, ⟨c⟩⟩ := A.exists_closedEmbedding
  obtain ⟨cosets, inside, cover⟩ := exists_finite_cosets (E := AlgebraicClosure K) c K closed
  simp only [← mapPoints_mem_pointsIn_iff f]
  refine (A.mapPoints f).exists_mem_iff_exists_sub_mem inside fun P mem ↦ ?_
  -- The image of `P` in `A(K̄)` has coordinates in `K`.
  obtain ⟨z, ne, has⟩ := exists_forall_hasCoordinates_comp c P f
  exact cover _ mem z (has _ ne)

/-- **Faltings' finiteness theorem** (1991). A closed subset of an abelian variety that contains no
coset of an infinite subgroup of `A(K̄)` (classically: no translate of a nonzero abelian subvariety
over `K̄`) has finitely many points over the number field `K`. -/
theorem faltings_finite {K : Type} [Field K] [NumberField K] {E : Type} [Field E] [Algebra K E]
    [IsAlgClosure K E] {A : AbelianVariety K} {X : Set A.toOver.left}
    (closed : IsClosed X)
    (no_coset : ∀ Q (H : AddSubgroup (A.points (algebraMap K E))),
      (∀ b ∈ H, Q + b ∈ A.pointsIn X E) → Finite H) :
    (A.pointsIn X K).Finite := by
  obtain ⟨cosets, mem_iff⟩ := faltings closed
  -- Each of the subgroups is finite, as its image in `A(K̄)` has a coset in `X`.
  let f := Algebra.ofId K E
  have finite (c) (hc : c ∈ cosets) : (c.2 : Set A.RationalPoint).Finite := by
    refine .of_finite_image (no_coset (A.mapPoints f c.1) (c.2.map (A.mapPoints f)) ?_)
      (mapPoints_injective f).injOn
    rintro _ ⟨b, hb, rfl⟩
    rw [← map_add, mapPoints_mem_pointsIn_iff]
    exact (mem_iff _).2 ⟨c, hc, (add_sub_cancel_left c.1 b).symm ▸ hb⟩
  refine (cosets.finite_toSet.biUnion fun c hc ↦
    (finite c hc).preimage (sub_left_injective (b := c.1)).injOn).subset fun P mem ↦ ?_
  obtain ⟨c, hc, sub_mem⟩ := (mem_iff P).1 mem
  exact Set.mem_biUnion hc sub_mem

/-- **The Mordell–Lang conjecture** for finitely generated groups of algebraic points (Faltings
1994). Let `X` be a closed subset of an abelian variety over a number field, and `Γ` a finitely
generated subgroup of `A(K̄)`. Then `X ∩ Γ` is a finite union of cosets of subgroups of `Γ`. Groups
of finite rank that are not finitely generated (so the Manin–Mumford case) and transcendental
points are not treated here, and `X` is defined over the ground field, which can be enlarged. -/
theorem mordell_lang {K : Type} [Field K] [NumberField K] {E : Type} [Field E] [Algebra K E]
    [IsAlgClosure K E] {A : AbelianVariety K} {X : Set A.toOver.left}
    (closed : IsClosed X) {Γ : AddSubgroup (A.points (algebraMap K E))} (fg : Γ.FG) :
    ∃ cosets : Finset (Γ × AddSubgroup Γ),
      ∀ P : Γ, P.1 ∈ A.pointsIn X E ↔ ∃ c ∈ cosets, P - c.1 ∈ c.2 := by
  -- The points of `Γ` have coordinates in one number field `F`.
  obtain ⟨r, ⟨c⟩⟩ := A.exists_closedEmbedding
  obtain ⟨F, _, rational⟩ := (groupWithLogForms c).exists_finiteDimensional_hasCoordinates fg
  have : NumberField F := .of_module_finite K F
  have : IsAlgClosure F E := ⟨IsAlgClosure.isAlgClosed K, inferInstance⟩
  obtain ⟨cosets, inside, cover⟩ := exists_finite_cosets (E := E) c F closed
  exact Γ.subtype.exists_mem_iff_exists_sub_mem inside fun P mem ↦
    (rational P.1 P.2).elim (cover P.1 mem)

/-- **Effective Faltings theorem.** Let `V ⊆ A(K̄)` be the set of points of a subvariety of an
abelian variety in `ℙ^r`, cut out in `ℙ^r` by forms `e` over `K`. Let `g` bound their degrees and
their number plus `r`, and let `H ≥ 0` bound the heights of their coefficients. A point of `V`
with coordinates `z` in `K` lies on a coset of an infinite subgroup inside `V`, or
  `h(z) ≤ a(g) H + a(g + [K : ℚ]) (1 + log |disc K|)`,
where `a(g) = ack 8 (g + 5)` is a value of Ackermann's function. Heights are relative to `K`, and
the group law does not enter the bound. Faltings' proof gives no such bound. Nothing is claimed on
the number or the heights of the infinite cosets. Every closed subset has such equations
(`exists_equations_and_subtraction_laws`). -/
theorem faltings_effective {K E ι : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    [IsAlgClosure K E] [Fintype ι] {A : AbelianVariety K} {r : ℕ} (c : A.ClosedEmbedding (r + 1))
    {e : ι → MvPolynomial (Fin (r + 1)) K} {V : Set (A.points (algebraMap K E))}
    (cuts : c.CutsOut e V) {g : ℕ} (card_le : Fintype.card ι + r ≤ g)
    (degree_le : ∀ i, (e i).totalDegree ≤ g) {H : ℝ} (nonneg : 0 ≤ H)
    (height_le : ∀ i m, logHeight₁ ((e i).coeff m) ≤ H) {P : A.points (algebraMap K E)}
    (mem : P ∈ V) {z : Fin (r + 1) → K} (coordinates : c.HasCoordinates P (algebraMap K E ∘ z)) :
    (∃ B : AddSubgroup (A.points (algebraMap K E)), Infinite B ∧ ∀ b ∈ B, P + b ∈ V) ∨
      logHeight z ≤
        ack 8 (g + 5) * H + ack 8 (g + finrank ℚ K + 5) * (1 + Real.log |(discr K : ℝ)|) := by
  -- An abelian variety is a group with invariant forms and without boundary.
  simpa only [cuts.zeroSet_eq, boundaryCount_groupWithLogForms, zero_add] using!
    faltings_logForms_effective (groupWithLogForms c) e cuts.homogeneous cuts.aeval_equation card_le
      degree_le nonneg height_le (cuts.zeroSet_eq.ge mem) (coordinates_iff.1 coordinates)

/-- **Effective Faltings theorem, with the degree of the coset.** In the setting of
`faltings_effective`, let `g` also bound the degrees of a complete system of subtraction laws on
`V`. Then the infinite subgroup `B` and its coset `P + B` can be taken to be cut out in `ℙ^r` by
forms over `K̄` of degree at most `(g + 2) ^ (2 (g + 2) ^ 2)`. Such laws always exist
(`exists_equations_and_subtraction_laws`). -/
theorem faltings_effective_degree {K E ι κ : Type} [Field K] [NumberField K] [Field E] [Algebra K E]
    [IsAlgClosure K E] [Fintype ι] {A : AbelianVariety K} {r : ℕ} (c : A.ClosedEmbedding (r + 1))
    {e : ι → MvPolynomial (Fin (r + 1)) K} {V : Set (A.points (algebraMap K E))}
    (cuts : c.CutsOut e V) {law : κ → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) K}
    (laws : c.IsSubtractionSystemOn law V) {g : ℕ} (card_le : Fintype.card ι + r ≤ g)
    (degree_le : ∀ i, (e i).totalDegree ≤ g) (law_degree_le : ∀ j l, (law j l).totalDegree ≤ g)
    {H : ℝ} (nonneg : 0 ≤ H) (height_le : ∀ i m, logHeight₁ ((e i).coeff m) ≤ H)
    {P : A.points (algebraMap K E)} (mem : P ∈ V) {z : Fin (r + 1) → K}
    (coordinates : c.HasCoordinates P (algebraMap K E ∘ z)) :
    (∃ B : AddSubgroup (A.points (algebraMap K E)), Infinite B ∧ (∀ b ∈ B, P + b ∈ V) ∧
        c.IsCutOutInDegree ((g + 2) ^ (2 * (g + 2) ^ 2)) (B : Set (A.points (algebraMap K E))) ∧
        c.IsCutOutInDegree ((g + 2) ^ (2 * (g + 2) ^ 2)) ((P + ·) '' B)) ∨
      logHeight z ≤
        ack 8 (g + 5) * H + ack 8 (g + finrank ℚ K + 5) * (1 + Real.log |(discr K : ℝ)|) := by
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed K
  refine (faltings_effective c cuts card_le degree_le nonneg height_le mem coordinates).imp_left ?_
  -- A coset in `V` lies in a coset of bounded degree, of a larger and so infinite subgroup.
  rintro ⟨B, infinite, coset⟩
  obtain ⟨B', le, cut⟩ :=
    cuts.exists_coset_isCutOutInDegree (by omega) degree_le laws law_degree_le coset
  exact ⟨B', .of_injective _ (AddSubgroup.inclusion_injective le), cut⟩

/-- **Abelian varieties are projective** (Barsotti, Matsusaka, Weil), here over number fields: the
effective theorems apply to every abelian variety. -/
theorem exists_closedEmbedding {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) :
    ∃ r, Nonempty (A.ClosedEmbedding (r + 1)) :=
  A.exists_closedEmbedding

/-- The data of the effective theorems exist. A closed subset of an abelian variety in `ℙ^r` over a
field `K` has finitely many homogeneous equations over `K`, and finitely many subtraction laws form
a complete system on every set of points. They serve over every field `E ⊇ K`. -/
theorem exists_equations_and_subtraction_laws {K : Type} [Field K] {A : AbelianVariety K} {r : ℕ}
    (c : A.ClosedEmbedding (r + 1)) {X : Set A.toOver.left} (closed : IsClosed X) :
    ∃ (m n : ℕ) (e : Fin m → MvPolynomial (Fin (r + 1)) K)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) K),
      ∀ (E : Type) [Field E] [Algebra K E], c.CutsOut e (A.pointsIn X E) ∧
        ∀ V : Set (A.points (algebraMap K E)), c.IsSubtractionSystemOn law V := by
  obtain ⟨m, e, cuts⟩ := exists_cutsOut c closed
  obtain ⟨n, law, complete⟩ := exists_isCompleteSystem c
  refine ⟨m, n, e, law, fun E _ _ ↦ ⟨cuts E, ?_⟩⟩
  simp only [ClosedEmbedding.IsSubtractionSystemOn, coordinates_iff]
  exact fun _ _ _ _ _ _ _ hx hy ↦ ⟨(complete hx hy).exists_ne_zero, (complete hx hy).has⟩

/-- A point over `K`, seen over a field `E ⊇ K`, has homogeneous coordinates in `K`. So the
effective theorems apply to all rational points. -/
theorem exists_hasCoordinates_of_rational {K : Type} [Field K] (E : Type) [Field E] [Algebra K E]
    {A : AbelianVariety K} {r : ℕ} (c : A.ClosedEmbedding (r + 1))
    (P : A.RationalPoint) : ∃ z : Fin (r + 1) → K,
      c.HasCoordinates (A.mapPoints (Algebra.ofId K E) P) (algebraMap K E ∘ z) :=
  have ⟨z, ne, has⟩ := exists_forall_hasCoordinates_comp c P (Algebra.ofId K E)
  ⟨z, coordinates_iff.2 (has _ ne)⟩

/-- An abelian variety in `ℙ^r` is a group with finitely many subtraction laws and closed invariant
forms and without boundary, with the same points and coordinates. So the theorems of
`Theorems.GroupsWithLogForms` apply to it, among them the bound `faltings_logForms_cosets` on the
cosets. There `g` depends on the laws and forms of this group, for which no bound is stated. -/
theorem exists_groupWithLogForms_abelianVariety {K : Type} [Field K] {A : AbelianVariety K} {r : ℕ}
    (c : A.ClosedEmbedding (r + 1)) :
    ∃ G : Faltings.GroupWithLogForms K r, Finite G.κ ∧ Finite G.α ∧ G.HasClosedForms ∧
      (∀ o, G.boundaryCoords o = ∅) ∧ ∀ (L : Type) [Field L] [Algebra K L],
        ∃ φ : A.points (algebraMap K L) ≃+ G.Point L,
          ∀ P y, c.HasCoordinates P y ↔ (G.proj (φ P)).HasCoordinates y :=
  ⟨groupWithLogForms c, inferInstance, inferInstance, hasClosedForms_groupWithLogForms c,
    fun _ ↦ rfl, fun _ _ _ ↦ ⟨.refl _, fun _ _ ↦ coordinates_iff⟩⟩

end Theorems
