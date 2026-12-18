import Lib.CurveFamily.Node.Local

/-!
# Finite maps to the line that are local coordinates at given points

This file finds a finite map from a semistable model to the projective line that is a local
coordinate at finitely many given points. Here `L / K` is a function field over an algebraically
closed field, `W` is a valuation ring of `K`, and `M` is a model over `W`, semistable for the marked
places `T`. That `M` is the *normalisation along* `x` means that `x` is a finite morphism
`M → ℙ¹_W`.

Let a Cartier divisor `H` have positive degree on every component. A high multiple of `H`, plus any
fixed divisor, has a section whose local coefficient takes given values at finitely many closed
points, to given orders on the branches (`IsSemistable.exists_section_ord_sub_eq`). Take for `H` the
poles of a finite morphism `f`, and prescribe the value one at these poles. Then the section has the
same poles as `f` (`IsSemistable.exists_same_poles_ord_sub_eq`), so it is again a finite morphism.
The results are used in `Charts.Existence`, `Families.Polarization` and
`Lib.CurveFamily.Mumford.Local`.

Reference: Green, Recent results in the theory of constant reductions, JTNB 1991, 7.1(v), 7.2.1;
Green, On curves over valuation rings and morphisms to P¹, 1996.
-/

open IsLocalRing FunctionField

namespace Curve.Model

variable {K L : Type*} [Field K] {W : ValuationSubring K} [Field L] [Algebra K L] {M : Model W L}
  {T : Finset (Place K L)} {f x : L}

variable [IsAlgClosed K] [IsFunctionField K L]

omit [IsAlgClosed K] [IsFunctionField K L] in
/-- If `x - 1` has a zero on a branch, then `x` is a unit there. -/
theorem _root_.Curve.Branch.valuation_eq_one_of_ord_sub_one {b : Branch W L}
    (zero : 0 < b.ord (x - 1)) : b.ring.valuation x = 1 := by
  simpa using b.ring.valuation.map_one_add_of_lt (b.valuation_lt_one_of_ord_pos zero)

/-- **Prescribed values and orders.** Let `M` be semistable for the marked places `T`, let `H` have
positive degree on every component, and let constants `c p ∈ W` and orders `r > 0` be given. Then
for some `n > 0` the divisor `n H + D` has a section `y` as follows. At each point `p` of a given
finite set `B`, the quotient of `y` by the local generator, minus `c p`, has the order `r b` on each
branch `b` through `p` and vanishes at the places of `T` that specialise to `p`. -/
theorem IsSemistable.exists_section_ord_sub_eq (hM : M.IsSemistable T) {H : M.CartierDivisor}
    (ample : ∀ V ∈ M.components, 0 < (H.special V).deg) (D : M.CartierDivisor)
    {B : Set (Subalgebra W L)} (hB : B.Finite) (c : Subalgebra W L → W) {r : Branch W L → ℤ}
    (pos : ∀ b, 0 < r b) : ∃ n : ℕ, n ≠ 0 ∧ ∃ y ∈ M.sections ((n : ℤ) • H + D).generic,
      ∀ p ∈ B, ∀ b ∈ M.branchesAt p, let u := y / ((n : ℤ) • H + D).gen p - algebraMap W L (c p)
      b.ord u = r b ∧ ∀ Q ∈ T, M.sp Q = p → Q.1 u < 1 := by
  -- Let `s p` have these orders on the branches at `p` and vanish at the marks there.
  classical
  choose s s_mem order zero using (hM.exists_ord_eq_vanishing_on_marks · pos)
  -- They generate an ideal sheaf `I`. For large `n` some section `y` of `E = n H + D` has the
  -- coefficient `c p + s p` modulo `I²`.
  lift B to Finset (Subalgebra W L) using hB
  have unit (p) (_ : p ∈ B) (b) (hb : b ∈ M.branchesAt p) : IsUnitIn b.1.ring (s p) :=
    b.isUnitIn_of_ord_ne_zero ((order p b hb).trans_ne (pos b).ne')
  let I := CartierDivisor.ofLocalGenerators unit
  have ideal (p) : ((2 : ℤ) • I).gen p ∈ p := by simp [I, apply_ite, s_mem, pow_mem]
  obtain ⟨n, hn, large⟩ := ((Filter.eventually_ne_atTop 0).and
    ((D + (2 : ℤ) • I).eventually_lt_deg_special ample (M.logDegree ∅))).exists
  set E := (n : ℤ) • H + D
  obtain ⟨y, hy, jet⟩ := hM.isNodal.exists_mem_sections_prescribed_mod (D := E)
    (by simpa [E, add_assoc] using large) ideal fun p ↦ add_mem (algebraMap_mem p (c p)) (s_mem p)
  -- At a given point the coefficient minus `c p` is `s p` times a unit `ε`.
  refine ⟨n, hn, y, hy, ?_⟩
  rintro _ mem b ⟨hb, rfl⟩
  set p := M.point b
  obtain ⟨g, hg, y_eq⟩ : ∃ g ∈ p, y / E.gen p = algebraMap W L (c p) + s p + g * s p ^ 2 := by
    simpa [I, Finset.mem_coe.1 mem] using jet p ⟨b, hb, rfl⟩
  let ε := 1 + g * s p
  have ε_mem : ε ∈ p := add_mem (one_mem p) (mul_mem hg (s_mem p))
  have ε_eq : b.ring.valuation ε = 1 := b.ring.valuation.map_one_add_of_lt <|
    b.ring.valuation_mul_lt_one (point_subset_ring b hg)
      (b.valuation_lt_one_of_ord_pos ((pos b).trans_eq (order p b ⟨hb, rfl⟩).symm))
  rw [show y / E.gen p - algebraMap W L (c p) = s p * ε by linear_combination y_eq]
  refine ⟨?_, fun Q hQ near ↦ ?_⟩
  · rw [b.ord_mul_of_valuation_eq_one (point_subset_component b (s_mem p)) ε_eq,
      order p b ⟨hb, rfl⟩]
  · grw [map_mul, show Q.1 ε ≤ 1 from sp_eq_point_iff.1 near ε_mem, mul_one, zero p Q hQ near]

/-- Let `M` be semistable for the marked places `T`, let `f` be a finite morphism `M → ℙ¹_W`, and
let constants `c p ∈ W` and orders `r > 0` be given. Then some function `x` has the same poles as
`f`, and at each point `p` of a given finite set `B` where `f` is regular, `x - c p` has the order
`r b` on each branch `b` through `p` and vanishes at the places of `T` that specialise to `p`. -/
theorem IsSemistable.exists_same_poles_ord_sub_eq (hM : M.IsSemistable T)
    (cut : M.IsNormalizationAlong f) {B : Set (Subalgebra W L)} (hB : B.Finite)
    (c : Subalgebra W L → W) {r : Branch W L → ℤ} (pos : ∀ b, 0 < r b) :
    ∃ x, (∀ U : ValuationSubring L, U.IsOver W → (x ∈ U ↔ f ∈ U)) ∧
      ∀ p ∈ B, f ∈ p → ∀ b ∈ M.branchesAt p, let u := x - algebraMap W L (c p)
      b.ord u = r b ∧ ∀ Q ∈ T, M.sp Q = p → Q.1 u < 1 := by
  -- Take a section `x` of a multiple of the poles of `f`, with the values `c p` at the points of
  -- `B` and with `x / fⁿ = 1` at the finitely many poles on the special fibre.
  classical
  have few : {b : Branch W L | b.1 ∈ M.components ∧ f ∉ M.point b}.Finite :=
    M.components.finite_toSet.sigma fun V hV ↦
      eventually_mem_point hV (cut.mem_components_iff.1 hV).mem_ring
  obtain ⟨n, hn, x, hx, value⟩ := hM.exists_section_ord_sub_eq cut.deg_special_poles_pos 0
    (hB.union (few.image M.point)) (fun p ↦ if f ∈ p then c p else 1) pos
  refine ⟨x, fun U hU ↦ ?_, fun p mem finite ↦ by
    simpa [CartierDivisor.poles, finite] using value p (.inl mem)⟩
  -- A valuation ring `U` contains a point, and there both functions are regular or `x` is `fⁿ`
  -- times a unit.
  obtain ⟨b, hb, subset⟩ := M.exists_point_subset hU
  have regular : x / (if f ∈ M.point b then 1 else f) ^ n ∈ M.point b := by
    simpa [CartierDivisor.poles] using (CartierDivisor.mem_sections_iff _).1 hx b hb
  split_ifs at regular with finite
  · exact iff_of_true (subset (by simpa using regular)) (subset finite)
  have order : b.ord (x / f ^ n - 1) = r b := by
    simpa [CartierDivisor.poles, finite] using
      (value _ (.inr ⟨b, ⟨hb, finite⟩, rfl⟩) b ⟨hb, rfl⟩).1
  have unit : IsUnitIn (M.point b) (x / f ^ n) :=
    (isUnitIn_point_iff regular).2 (b.valuation_eq_one_of_ord_sub_one ((pos b).trans_eq order.symm))
  have size : U.valuation x = U.valuation f ^ n := by
    simpa [div_eq_one_iff_eq, cut.transcendental.ne_zero] using unit.valuation_eq_one subset
  rw [← U.valuation_le_one_iff, size, pow_le_one_iff hn, U.valuation_le_one_iff]

/-- Let `M` be semistable for the marked places `T`, and let a constant `c p ∈ W` be given at each
point `p` of a finite set `B` of closed points. Then there is a finite morphism `x : M → ℙ¹_W` such
that, at each `p ∈ B`, the function `x - c p` has a simple zero on each branch through `p` and
vanishes at the places of `T` that specialise to `p`. -/
theorem IsSemistable.exists_isNormalizationAlong_uniformizer_at (hM : M.IsSemistable T)
    {B : Set (Subalgebra W L)} (hB : B.Finite) (c : Subalgebra W L → W) :
    ∃ x, M.IsNormalizationAlong x ∧ ∀ p ∈ B,
      let u := x - algebraMap W L (c p)
      M.IsBranchUniformizer p u ∧ ∀ Q ∈ T, M.sp Q = p → Q.1 u < 1 := by
  -- Take a finite morphism `f` that is regular at the points of `B`, and `x` with the same poles.
  obtain ⟨f, cut, no_pole : ∀ b ∈ ⋃ p ∈ B, M.branchesAt p, f ∈ M.point b⟩ :=
    M.exists_isNormalizationAlong_mem_point (hB.biUnion fun p _ ↦ M.finite_branchesAt p)
  obtain ⟨x, same, value⟩ := hM.exists_same_poles_ord_sub_eq cut hB c fun _ ↦ one_pos
  have regular {p b} (mem : p ∈ B) (hb : b ∈ M.branchesAt p) : f ∈ p :=
    hb.2.le (no_pole b (Set.mem_biUnion mem hb))
  -- `V` is a Gauss point of a function exactly if the function is integral at `V` and its reduction
  -- has a pole.
  have gauss_iff (V : ConstantReduction W L) : V.IsGauss f ↔ V.IsGauss x := by
    simp only [V.isGauss_iff_exists_notMem, same _ V.liesOver.algebraMap_mem,
      same _ (Branch.liesOver _).algebraMap_mem]
  refine ⟨x, ⟨cut.mem_components_iff.trans (gauss_iff _)⟩,
    fun p mem ↦ ⟨fun b hb ↦ (value p mem (regular mem hb) b hb).1, ?_⟩⟩
  -- A mark specialises to the point of some branch.
  rintro Q hQ rfl
  obtain ⟨b, hb⟩ := M.exists_point_eq_sp Q
  exact (value _ mem (regular mem hb) b hb).2 Q hQ rfl

end Curve.Model
