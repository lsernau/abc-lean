import Lib.LinearAlgebra.Congruence.Minkowski
import Lib.Theta.LineBundle.ZeroClosure
import Lib.Theta.Marking.PointMap

/-!
# Conjugation of homomorphisms of complex tori

This file shows that the conjugate `σ φ σ⁻¹` by `σ ∈ Aut ℂ` of a homomorphism between principally
polarised abelian varieties is a homomorphism. The varieties are given as complex tori `ℝ^κ / ℤ^κ`
with a complex structure `j`, so homomorphisms are integer matrices. A marking (`IsMarking`) is the
matrix over `ℤ̂` by which `σ` maps the torsion points of a principally polarised torus to those of
its conjugate.

The map `σ φ σ⁻¹` is additive and has an algebraic graph, so it is holomorphic
(`IsMarking.exists_isComplexTorusHom_conjugate`). Conjugation keeps the norm of a homomorphism, so
by Minkowski's lemma, if `σ` fixes two polarised tori, the homomorphisms between them intertwine its
markings that are `1` modulo some `n ≥ 3` (`IsMarking.intertwines_of_reduce_eq_one`). The last
section treats complex conjugation. This is used for Galois actions on abelian varieties and for
fields of moduli.

Reference: Bost, Bourbaki exposé 795, 1996, Prop. B.1; Milne, *Abelian Varieties*, 2008, I, Prop.
14.4(b); Silverberg, *Fields of definition for homomorphisms of abelian varieties*, 1992.
-/

open Matrix ProfiniteInt Heisenberg

noncomputable section

namespace SiegelSpace

variable {κ κ' ι ι' : Type} [Fintype κ] [Fintype κ'] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] {σ : ℂ ≃+* ℂ} {τ τ' : SiegelSpace ι} {τ₁ τ₁' : SiegelSpace ι'}
  {u : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt} {u₁ : Matrix (ι' ⊕ ι') (ι' ⊕ ι') ProfiniteInt}

open MvPolynomial in
/-- **Conjugation preserves holomorphic homomorphisms.** Let `σ ∈ Aut ℂ` carry the torus `B` of `τ`
to the torus `σB` of `τ'`, with the matrix `u` on torsion points. Let `X` be a torus with complex
structure `j` and an ample family `g` of theta functions, of Riemann form `E` and semicharacter `χ`;
likewise `X'`, where `g'` is projectively constant on no real line through `0`. Let `s : X → X'` be
additive and act like `σ`: if `s y = y'`, then `σ (g y)` is proportional to `g' y'`. Then for each
homomorphism of tori `φ : B → X` there is a homomorphism of tori `φ' : σB → X'` with
`s (φ x) = φ' (σ x)`. -/
theorem IsMarking.exists_isComplexTorusHom_conjugate_of_proportional
    (hu : IsMarking σ τ τ' u) [DecidableEq κ] [DecidableEq κ']
    {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {χ : (κ → ℤ) → Circle}
    {j' : Matrix κ' κ' ℝ} {E' : Matrix κ' κ' ℤ} {χ' : (κ' → ℤ) → Circle}
    {β : Type} [Fintype β] {g : (κ → ℝ) → β → ℂ} {g' : (κ' → ℝ) → β → ℂ}
    (hg : IsAmpleFamily j E g χ) (hg' : IsAmpleFamily j' E' g' χ')
    (moves : ∀ w, (∀ t : ℝ, Proportional (g' 0) (g' (t • w))) → w = 0)
    (s : (κ → ℝ) ⧸ intVectors κ →+ (κ' → ℝ) ⧸ intVectors κ')
    (along : ∀ (y : κ → ℝ) (y' : κ' → ℝ), s y = y' → Proportional (g' y') (σ ∘ g y))
    {φ : Matrix κ (ι ⊕ ι) ℤ} (hφ : IsComplexTorusHom τ.complexStructure j φ) :
    ∃ φ' : Matrix κ' (ι ⊕ ι) ℤ, IsComplexTorusHom τ'.complexStructure j' φ' ∧
      ∀ ⦃x x'⦄, IsConjugatePoint σ τ τ' u x x' → s ↑(φ.map (↑) *ᵥ x) = ↑(φ'.map (↑) *ᵥ x') := by
  -- Conjugation is an isomorphism `r` from `B` to `σB`, and `φ` induces a map `Φ : B → X` of the
  -- quotients. Put `c = s Φ r⁻¹`, the map `σ φ σ⁻¹`.
  obtain ⟨r, r_eq : ∀ x x' : ι ⊕ ι → ℝ,
      r x = x' ↔ IsConjugatePoint σ τ τ' u x x'⟩ := hu.exists_addEquiv
  let Φ := QuotientAddGroup.map (intVectors _) (intVectors _)
    (φ.map Int.cast).mulVecLin.toAddMonoidHom fun _ => mulVec_mem_intVectors φ
  let c := (s.comp Φ).comp r.symm.toAddMonoidHom
  have c_eq {x x'} (hx : IsConjugatePoint σ τ τ' u x x') : c x' = s ↑(φ.map (↑) *ᵥ x) :=
    congrArg (s ∘ Φ) (r.symm_apply_eq.2 ((r_eq x x').2 hx).symm)
  -- Embed the sources by the coordinates `θ` and their conjugates `θ'`. The products `P` map the
  -- graph of `c` onto the conjugate of the graph of `φ`.
  let θ := τ.thetaBasis 4
  obtain ⟨θ', hθ', -, conj_iff : ∀ x x', IsConjugatePoint σ τ τ' u x x' ↔
      Proportional (θ' x') (σ ∘ θ x)⟩ := hu.exists_isConjugatePoint_iff_proportional dvd_rfl
  have conjugate {x x'} {y' : κ' → ℝ} (hx : IsConjugatePoint σ τ τ' u x x') (image : c x' = y') :
      Proportional (g' y') (σ ∘ g (φ.map (↑) *ᵥ x)) := along _ _ ((c_eq hx).symm.trans image)
  let P (z : _ ⊕ _ → ℝ) := segreProduct (θ' (z ∘ .inl)) (g' (z ∘ .inr))
  let p (x) := segreProduct (σ ∘ θ x) (σ ∘ g (φ.map (↑) *ᵥ x))
  have pair (z : _ ⊕ κ' → ℝ) (image : c ↑(z ∘ Sum.inl) = ↑(z ∘ Sum.inr)) :
      ∃ x, Proportional (P z) (p x) :=
    (hu.exists_isConjugatePoint_left _).imp fun x hx =>
      ((conj_iff x _).1 hx).segreProduct (conjugate hx image)
  -- By Chow's theorem the cone over `p` is algebraic. So a point `(0, y')` that satisfies its
  -- equations is conjugate to some `(x, φ x)`; then `x` has the conjugate `0`, so `g' y'` is a
  -- multiple of `g' 0`.
  have fibre (y') (mem : P (0 ⊕ᵥ y') ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver p .univ))) :
      Proportional (g' 0) (g' y') := by
    have graph := τ.isAmpleFamily_thetaBasis_four.segreProduct_comp hg hφ
    obtain ⟨x, both⟩ := graph.exists_proportional_of_mem_zeroLocus σ
      (segreProduct_ne_zero.2 ⟨hθ'.ne_zero 0, hg'.ne_zero y'⟩)
      (by simpa only [comp_segreProduct] using! mem)
    obtain ⟨source : Proportional (θ' 0) (σ ∘ θ x),
        target : Proportional (g' y') (σ ∘ g (φ.map (↑) *ᵥ x))⟩ := by
      rwa [comp_segreProduct, proportional_segreProduct_iff (hθ'.ne_zero _) (hg'.ne_zero _)] at both
    have origin : Proportional (g' 0) (σ ∘ g (φ.map (↑) *ᵥ x)) :=
      conjugate ((conj_iff x 0).2 source) (by simp)
    exact origin.trans target.symm
  -- An equation `Q` gives a theta function `Q ∘ P` on the product that vanishes on the graph of
  -- `c`. These vanish together on no line above the origin, so `c` is holomorphic.
  obtain ⟨φ', hφ', graph⟩ : ∃ φ', IsComplexTorusHom τ'.complexStructure j' φ' ∧
      ∀ x' : ι ⊕ ι → ℝ, c x' = ↑(φ'.map (↑) *ᵥ x') := by
    refine c.exists_isComplexTorusHom_of_graph fun w line => moves w fun t =>
      fibre _ (mem_zeroLocus_vanishingIdeal_coneOver_iff.2 fun d Q form zero => ?_)
    have theta := eval_mem_thetaFunctions (g := P)
      (fun i => mul_mem_thetaFunctions_fromBlocks (hθ'.mem i.1) (hg'.mem i.2)) form
    have on_graph (z image) : Q.eval (P z) = 0 :=
      have ⟨x, same⟩ := pair z image
      (same.eval_eq_zero_iff form).2 (zero x trivial)
    exact line _ _ _ theta on_graph t
  exact ⟨φ', hφ', fun x x' hx => (c_eq hx).symm.trans (graph x')⟩

/-- **Conjugates of homomorphisms are homomorphisms.** Let `σ` act on torsion points by the matrices
`u` from `τ` to `τ'` and `u₁` from `τ₁` to `τ₁'` (`IsMarking`). For each homomorphism `φ` from the
torus of `τ` to that of `τ₁`, the matrix `u₁ φ u⁻¹` is a homomorphism from the torus of `τ'` to that
of `τ₁'`. -/
theorem IsMarking.exists_isComplexTorusHom_conjugate (hu : IsMarking σ τ τ' u)
    (hu₁ : IsMarking σ τ₁ τ₁' u₁)
    {φ} (hφ : IsComplexTorusHom τ.complexStructure τ₁.complexStructure φ) :
    ∃ φ', IsComplexTorusHom τ'.complexStructure τ₁'.complexStructure φ' ∧
      u₁ * φ.map (Int.cast : ℤ → ProfiniteInt) = φ'.map (Int.cast : ℤ → ProfiniteInt) * u := by
  -- Conjugation on `τ₁` is an additive map `s`, which carries the coordinates `g` to a family `g'`.
  let g := τ₁.thetaBasis 4
  obtain ⟨g', hg', -, conj_iff : ∀ y y', IsConjugatePoint σ τ₁ τ₁' u₁ y y' ↔
      Proportional (g' y') (σ ∘ g y)⟩ := hu₁.exists_isConjugatePoint_iff_proportional dvd_rfl
  obtain ⟨s, s_eq : ∀ y y' : ι' ⊕ ι' → ℝ,
      s y = y' ↔ IsConjugatePoint σ τ₁ τ₁' u₁ y y'⟩ := hu₁.exists_addEquiv
  have along (y y' : ι' ⊕ ι' → ℝ) (image : s y = y') : Proportional (g' y') (σ ∘ g y) :=
    (conj_iff y y').1 ((s_eq y y').1 image)
  -- The points of a line on which `g'` is constant are conjugates of the origin, so periods.
  have origin : Proportional (g' 0) (σ ∘ g 0) := (conj_iff 0 0).1 isConjugatePoint_zero
  have moves (w) (same : ∀ t : ℝ, Proportional (g' 0) (g' (t • w))) : w = 0 := by
    refine eq_zero_of_forall_smul_mem_intVectors fun t => ?_
    have conj : IsConjugatePoint σ τ₁ τ₁' u₁ 0 (t • w) :=
      (conj_iff 0 _).2 ((same t).symm.trans origin)
    rwa [isConjugatePoint_zero.iff_sub_mem_intVectors hu₁, sub_zero] at conj
  -- So the criterion gives the conjugate of `φ`.
  obtain ⟨φ', hφ', image⟩ := hu.exists_isComplexTorusHom_conjugate_of_proportional
    τ₁.isAmpleFamily_thetaBasis_four hg' moves s.toAddMonoidHom along hφ
  have conj {x x'} (hx : IsConjugatePoint σ τ τ' u x x') :
      IsConjugatePoint σ τ₁ τ₁' u₁ (φ.map (↑) *ᵥ x) (φ'.map (↑) *ᵥ x') := (s_eq _ _).1 (image hx)
  -- If `u a ≡ a'` modulo `N`, then `a' / N` is a conjugate of `a / N`. So `φ' a' / N` is one of
  -- `φ a / N`, that is `u₁ φ a ≡ φ' a'`.
  refine ⟨φ', hφ', mul_eq_mul_iff_forall_mulVecModEq.2 fun N _ a a' lifts => ?_⟩
  have torsion : IsConjugatePoint σ τ₁ τ₁' u₁ ((φ *ᵥ a) · / N) ((φ' *ᵥ a') · / N) := by
    simpa only [map_intCast_mulVec_div] using conj (hu.isConjugatePoint_div lifts)
  exact hu₁.isConjugatePoint_div_iff.1 torsion

/-! ### Rigidity -/

/-- A marking is a similitude: `u† u` is the cyclotomic character. -/
theorem IsMarking.symplecticAdjoint_mul_eq (hu : IsMarking σ τ τ' u) :
    u† * u = cyclotomic σ • 1 := by
  simp [symplecticAdjoint_mul_self, hu.similitude, J_squared]

/-- **Rigidity.** Let `σ ∈ Aut ℂ` fix the polarised tori of `τ` and `τ₁`, and act on their torsion
points by matrices `u` and `u₁` over `ℤ̂` (`IsMarking`), both `1` modulo some `n ≥ 3`. Then
`u₁ φ = φ u` for every homomorphism `φ` from the torus of `τ` to that of `τ₁`
(Silverberg, *Fields of definition for homomorphisms of abelian varieties*). -/
theorem IsMarking.intertwines_of_reduce_eq_one (hu : IsMarking σ τ τ u)
    (hu₁ : IsMarking σ τ₁ τ₁ u₁) {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (congr : u.map (reduce n) = 1) (congr₁ : u₁.map (reduce n) = 1)
    {φ} (hφ : IsComplexTorusHom τ.complexStructure τ₁.complexStructure φ) :
    u₁ * φ.map (Int.cast : ℤ → ProfiniteInt) = φ.map (Int.cast : ℤ → ProfiniteInt) * u := by
  -- Both markings are similitudes with the multiplier `χ`, so they multiply the norm by `χ`.
  let e := Int.castRingHom ProfiniteInt
  let norm {R : Type} [CommRing R] (a : Matrix (ι' ⊕ ι') (ι ⊕ ι) R) := (a† * a).trace
  have cast (a) : e (norm a) = norm (a.map e) := by
    simp [norm, e, ← map_intCast_symplecticAdjoint, ← map_mul_intCast, trace]
  have left (A) : norm (u₁ * A) = cyclotomic σ * norm A := by
    simp [norm, symplecticAdjoint_mul, Matrix.mul_assoc _ (u₁†), ← Matrix.mul_assoc (u₁†),
      hu₁.symplecticAdjoint_mul_eq]
  have flip : u * u† = cyclotomic σ • 1 :=
    hu.isUnit.mul_right_cancel (by simp [mul_assoc, hu.symplecticAdjoint_mul_eq])
  have right (B) : norm (B * u) = cyclotomic σ * norm B := by
    simp only [norm, symplecticAdjoint_mul, Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp [Matrix.mul_assoc, flip]
  -- Hence conjugation preserves the finite set `S` of the homomorphisms with the norm of `φ`.
  let S := {a | IsComplexTorusHom τ.complexStructure τ₁.complexStructure a ∧ norm a = norm φ}
  have finite : S.Finite := τ.finite_setOf_isComplexTorusHom_trace_eq τ₁ (norm φ)
  have stable : ∀ a : S, ∃ b : S, u₁ * a.1.map e = b.1.map e * u := by
    intro ⟨a, ha⟩
    obtain ⟨b, hb, comm : u₁ * a.map e = b.map e * u⟩ :=
      hu.exists_isComplexTorusHom_conjugate hu₁ ha.1
    have scaled : cyclotomic σ * e (norm b) = cyclotomic σ * e (norm a) := by
      rw [cast, cast, ← right, ← left, comm]
    have same : norm b = norm a := e.injective_int ((isUnit_cyclotomic σ).mul_left_cancel scaled)
    exact ⟨⟨b, hb, same.trans ha.2⟩, comm⟩
  -- So the orbit `X` of `φ` is finite, and constant by Minkowski's lemma.
  choose f image using stable
  let X (k) := (f^[k] ⟨φ, hφ, rfl⟩).1
  have orbit (k) : u₁ * (X k).map e = (X (k + 1)).map e * u := by
    simp only [X, f.iterate_succ_apply', image]
  have fixed : X 1 = φ := eq_of_finite_orbit hn (reduce n) congr₁ congr
    (finite.subset (Set.range_subset_iff.2 fun _ => Subtype.mem _)) orbit 1
  simpa only [zero_add, fixed] using! orbit 0

/-- A marking from `τ` to itself that is `1` modulo some `n ≥ 3` commutes with the endomorphisms of
the torus. -/
theorem IsMarking.commute_of_reduce_eq_one (hu : IsMarking σ τ τ u) {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (congr : u.map (reduce n) = 1) {φ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ}
    (hφ : IsComplexTorusHom τ.complexStructure τ.complexStructure φ) : Commute u (φ.map Int.cast) :=
  hu.intertwines_of_reduce_eq_one hu hn congr congr hφ

/-! ### Complex conjugation -/

/-- The point `-τ̄` of Siegel space: the period matrix of the complex conjugate of the abelian
variety of `τ`. -/
def negConj (τ : SiegelSpace ι) : SiegelSpace ι where
  val := -τ.val.map (starRingEnd ℂ)
  isSymm := (τ.isSymm.map _).neg
  posDef_im := by
    convert τ.posDef_im using 1
    ext i j
    simp

/-- The matrix `diag(1, -1)` is a homomorphism from the torus of `-τ̄` to the torus of `τ` with the
opposite complex structure. -/
theorem isComplexTorusHom_negConj (τ : SiegelSpace ι) :
    IsComplexTorusHom τ.negConj.complexStructure (-τ.complexStructure) (fromBlocks 1 0 0 (-1)) := by
  rw [IsComplexTorusHom, τ.complexStructure_eq_fromBlocks rfl rfl,
    τ.negConj.complexStructure_eq_fromBlocks
    (X := -τ.val.map Complex.re) (Y := τ.imPart) (ext (by simp [negConj]))
    (ext (by simp [negConj, imPart]))]
  simp [fromBlocks_map, fromBlocks_neg, fromBlocks_multiply, Matrix.map_neg]

/-- Complex conjugation has the marking `diag(1, -1)` from `τ` to `-τ̄`. -/
theorem isMarking_conj (τ : SiegelSpace ι) :
    IsMarking starRingAut τ τ.negConj ((fromBlocks 1 0 0 (-1) : Matrix _ _ ℤ).map (↑)) := by
  -- The identity marks it from the torus to the conjugate torus. Pull back to `-τ̄`.
  simpa [IsMarking, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg] using!
    τ.isMarking_one.conj_left.comap (isComplexTorusHom_one _) τ.isComplexTorusHom_negConj
      (by simp [← map_mul_intCast, fromBlocks_multiply])

/-- Under complex conjugation the point `x` of the torus of `τ` has the conjugate `diag(1, -1) x` on
the torus of `-τ̄`. -/
theorem isConjugatePoint_conj (τ : SiegelSpace ι) (x : ι ⊕ ι → ℝ) :
    letI γ : Matrix _ _ ℤ := fromBlocks 1 0 0 (-1)
    IsConjugatePoint starRingAut τ τ.negConj (γ.map (↑)) x (γ.map (↑) *ᵥ x) :=
  -- Complex conjugation is continuous.
  isConjugatePoint_of_forall_map_eq fun _ _ hf hf' conj => conj.map_eq_of_continuous hf.star hf' x

end SiegelSpace

end


