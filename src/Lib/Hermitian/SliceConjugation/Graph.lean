import Lib.Hermitian.Model.TowerProduct

/-!
# Graphs of homomorphisms and congruences

This file encodes a homomorphism between the Lie algebras of two hermitian data (adjoint Shimura
data with a lattice) by its graph, so that results on conjugates of subalgebras apply to
homomorphisms. The graph of a morphism `α` of data is a subalgebra of the product that the points
`(y, α y)` normalise (`IsMorphism.isNormalisedSubalgebra_graphOn`). The denominator of the
orthogonal projection onto it is bounded in terms of the entries of `α` and the ranks and structure
constants of the two Lie algebras (`den_graphOn_le`).

A pair `(g, g')` of invertible matrices carries the graph of `α` onto that of `g' α g⁻¹`
(`directSum_smul_graphOn_eq_iff`). The normaliser of the graph of a homomorphism over `U` is its
graph over the normaliser of `U`, if
the image of `U` has trivial centraliser (`normalizer_graphOn`). The Killing-orthogonal projection
onto the graph of an automorphism `α` has the blocks `1 / 2`, `α / 2` and `α⁻¹ / 2`
(`IsRealAut.proj_graphOn`). A rational subspace that becomes a graph after extension of scalars is a
rational graph (`exists_eq_graphOn`); this shows that conjugates of Hecke maps
(`SliceConjugation.Hecke`) and maps between period maps (`PeriodMap.Rigidity`) are rational.

In the same way the pairs `(a, b)` with `a - b` in a subalgebra `U` and `b` in one that normalises
it give a subalgebra of `𝔤 × 𝔤` (`pairAlgebra`). It is used in `Slice.Transport` and for the degrees
of points on weakly special subdomains.
-/

open Matrix

namespace HermitianDatum

variable {n n' : ℕ} {D : HermitianDatum n} {D' : HermitianDatum n'}
  {U : Submodule ℚ (Fin n → ℚ)} {α : Matrix (Fin n') (Fin n) ℚ} {y : Fin n → ℝ}

section Ring

variable {R : Type} [CommRing R] {U : Submodule R (Fin n → R)} {α : Matrix (Fin n') (Fin n) R}

/-- The matrix of the map `a ↦ (a, A a)`: the identity matrix stacked on `A`. -/
def graphMatrix (A : Matrix (Fin n') (Fin n) R) : Matrix (Fin (n + n')) (Fin n) R :=
  .of (Fin.append (1 : Matrix (Fin n) (Fin n) R) A)

/-- The graph `{(a, α a) | a ∈ U}` of `α` over `U`, as a subspace of the product. -/
def graphOn (U : Submodule R (Fin n → R)) (α : Matrix (Fin n') (Fin n) R) :
    Submodule R (Fin (n + n') → R) :=
  U.map (graphMatrix α).mulVecLin

theorem graphMatrix_mulVec (A : Matrix (Fin n') (Fin n) R) (a : Fin n → R) :
    graphMatrix A *ᵥ a = Fin.append a (A *ᵥ a) :=
  (Fin.comp_append (· ⬝ᵥ a) _ A).trans congr(Fin.append $(one_mulVec a) _)

theorem append_mem_graphOn {a : Fin n → R} {b : Fin n' → R} :
    Fin.append a b ∈ graphOn U α ↔ a ∈ U ∧ b = α *ᵥ a := by
  simp [graphOn, graphMatrix_mulVec, Fin.append_inj, eq_comm]

theorem forall_mem_graphOn {Q : (Fin (n + n') → R) → Prop} :
    (∀ p ∈ graphOn U α, Q p) ↔ ∀ a ∈ U, Q (Fin.append a (α *ᵥ a)) := by
  simp [graphOn, graphMatrix_mulVec]

open Pointwise in
/-- A pair `(g, g')` of invertible matrices carries the graph of `α` onto the graph of `β` if and
only if `g' α = β g`. -/
theorem directSum_smul_graphOn_eq_iff {g : GL (Fin n) R} {g' : GL (Fin n') R} {β} :
    GeneralLinearGroup.directSum (g, g') • graphOn ⊤ α = graphOn ⊤ β ↔ g'.1 * α = β * g.1 := by
  -- The image consists of the pairs `(g a, g' α a)`, and the graph of `β` of the pairs
  -- `(g a, β g a)`.
  have mem_iff (a b) :
      Fin.append (g.1 *ᵥ a) b ∈ GeneralLinearGroup.directSum (g, g') • graphOn ⊤ α ↔
        b = (g'.1 * α) *ᵥ a := Submodule.mem_map.trans <| by
    simp [graphOn, graphMatrix_mulVec, directSum_mulVec_append, Fin.append_inj, eq_comm,
      (mulVec_injective_of_isUnit g.isUnit).eq_iff]
  rw [Submodule.ext_iff, Fin.forall_append, (mulVec_surjective_iff_isUnit.2 g.isUnit).forall]
  simp [mem_iff, append_mem_graphOn, ext_iff_mulVec]

/-- **The normaliser of a graph is a graph.** Let `α [a, b] = [α a, α b]` for `a` in the normaliser
of `U` and `b` in `U`, and let `α U` have trivial centraliser. Then the normaliser of the graph of
`α` over `U` is the graph of `α` over the normaliser of `U`. -/
theorem normalizer_graphOn (hom : ∀ a ∈ U.normalizer, ∀ b ∈ U, α *ᵥ ⁅a, b⁆ = ⁅α *ᵥ a, α *ᵥ b⁆)
    (free : (U.map α.mulVecLin).centralizer = ⊥) :
    (graphOn U α).normalizer = graphOn U.normalizer α := by
  refine Submodule.ext (Fin.forall_append.2 fun z z' ↦ ?_)
  have normalizes : Fin.append z z' ∈ (graphOn U α).normalizer ↔
      ∀ b ∈ U, ⁅z, b⁆ ∈ U ∧ ⁅z', α *ᵥ b⁆ = α *ᵥ ⁅z, b⁆ := forall_mem_graphOn.trans <| by
    simp only [LieLattice.append_lie_append, append_mem_graphOn]
  rw [normalizes, append_mem_graphOn]
  refine ⟨fun moves ↦ ?_, fun ⟨mem, eq⟩ b hb ↦ ⟨mem b hb, by rw [eq, hom z mem b hb]⟩⟩
  -- If `(z, z')` normalises the graph, then `z` normalises `U`, and `z' - α z` centralises `α U`.
  have mem : z ∈ U.normalizer := fun b hb ↦ (moves b hb).1
  have central : z' - α *ᵥ z ∈ (U.map α.mulVecLin).centralizer :=
    Set.forall_mem_image.2 fun b hb ↦ by simp [(moves b hb).2, hom z mem b hb]
  exact ⟨mem, sub_eq_zero.1 (free.le central)⟩

end Ring

theorem map_graphMatrix {K : Type} [CommRing K] (f : ℚ →+* K) :
    (graphMatrix α).map f = graphMatrix (α.map f) := by
  rw [graphMatrix, graphMatrix, ← Matrix.map_one f f.map_zero f.map_one]
  exact Fin.comp_append (f ∘ ·) (1 : Matrix (Fin n) (Fin n) ℚ) α

/-- The span of a graph over a `ℚ`-algebra `K` is the graph over the span. -/
theorem piBaseChange_graphOn {K : Type} [CommRing K] [Algebra ℚ K] :
    (graphOn U α).piBaseChange K = graphOn (U.piBaseChange K) (α.map (algebraMap ℚ K)) := by
  rw [graphOn, Submodule.piBaseChange_map, map_graphMatrix, graphOn]

/-- The real span of the graph of `α` over `U` is the graph of `α` over the real span of `U`. -/
theorem append_mem_realSpan_graphOn {a : Fin n → ℝ} {b : Fin n' → ℝ} :
    Fin.append a b ∈ (graphOn U α).realSpan ↔ a ∈ U.realSpan ∧ b = α.map (↑) *ᵥ a :=
  (Submodule.ext_iff.1 piBaseChange_graphOn _).trans append_mem_graphOn

/-- **A rational subspace that becomes a graph is a rational graph.** If the span of the rational
subspace `E` over a nonzero `ℚ`-algebra `K` is the graph of `η`, then `η` is a rational matrix, and
`E` is its graph. -/
theorem exists_eq_graphOn {K : Type} [CommRing K] [Algebra ℚ K] [Nontrivial K]
    {E : Submodule ℚ (Fin (n + n') → ℚ)} {η : Matrix (Fin n') (Fin n) K}
    (graph : E.piBaseChange K = graphOn ⊤ η) :
    ∃ α, E = graphOn ⊤ α ∧ η = α.map (algebraMap ℚ K) := by
  -- Take a `ℚ`-linear map `φ : K → ℚ` that fixes `1`. It maps `E_K` to `E`, so `(a, η a)` to a
  -- rational point of the graph above `a`. Thus `η` takes rational vectors to rational vectors.
  let j := algebraMap ℚ K
  obtain ⟨φ, one⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero' K)
  have rational (a) : j ∘ φ ∘ (η *ᵥ j ∘ a) = η *ᵥ j ∘ a := by
    have mem : φ ∘ Fin.append (j ∘ a) (η *ᵥ j ∘ a) ∈ E :=
      Submodule.comp_mem_of_mem_piBaseChange (graph.ge (append_mem_graphOn.2 ⟨trivial, rfl⟩)) φ
    have fixes : φ ∘ j ∘ a = a :=
      funext (by simp [j, Algebra.algebraMap_eq_smul_one, one, -eq_ratCast])
    simpa [Fin.comp_append, append_mem_graphOn, fixes] using
      graph.le (Submodule.algebraMap_comp_mem_piBaseChange_iff.2 mem)
  obtain ⟨α, rfl⟩ := exists_map_eq_of_mulVec_comp j fun a ↦ ⟨_, rational a⟩
  -- The two rational subspaces have the same span.
  have same : E.piBaseChange K = (graphOn ⊤ α).piBaseChange K := by
    simp [graph, piBaseChange_graphOn, j]
  refine ⟨α, ?_, rfl⟩
  simpa only [le_antisymm_iff, Submodule.piBaseChange_le_piBaseChange_iff] using same

/-- For a morphism `α`, the map `a ↦ (a, α a)` is a morphism to the product. -/
theorem IsMorphism.isMorphism_graphMatrix (hα : D.IsMorphism D' (α.map (↑))) :
    D.IsMorphism (D.prod D') ((graphMatrix α).map (↑)) where
  isHom := by
    refine .map (LieLattice.isHom_iff_mulVec.2 fun a b ↦ ?_) (Rat.castHom ℝ)
    simp only [graphMatrix_mulVec, hα.isHom_rat.mulVec_lie, LieLattice.append_lie_append]
  mapsTo y hy := by
    rw [← Rat.coe_castHom, map_graphMatrix, graphMatrix_mulVec]
    exact append_mem_domain_prod.2 ⟨hy, hα.mapsTo hy⟩

/-- The graph of a morphism `α` is a subalgebra of `𝔤 × 𝔤'` normalised at `(y, α y)`. -/
theorem IsMorphism.isNormalisedSubalgebra_graphOn (hα : D.IsMorphism D' (α.map (↑)))
    (hy : y ∈ D.domain) :
    (D.prod D').IsNormalisedSubalgebra (graphOn ⊤ α) (Fin.append y (α.map (↑) *ᵥ y)) := by
  simpa only [← Rat.coe_castHom, map_graphMatrix, graphMatrix_mulVec] using!
    hα.isMorphism_graphMatrix.isNormalisedSubalgebra_map (isNormalisedSubalgebra_top hy)

/-- **The graph of a small matrix has a small denominator.** Let `σ` be a fast growing sequence
with `σ t ≤ σ.dim (t + 1)` (`hσ`), and let `σ s` bound the ranks and structure constants of the two
Lie algebras and the numerators and denominators of the entries of `α`. Then the entries of the
Killing-orthogonal projection onto the graph of `α` have a common denominator at most
`σ (s + 21)`. -/
theorem den_graphOn_le {σ : GrowthScale} {s : ℕ} (hσ : σ.Absorbs id)
    (hD : D.toLieLattice.SizeLE (σ s)) (hD' : D'.toLieLattice.SizeLE (σ s))
    (small : α.RatSizeLE (σ s)) : (D.prod D').den (graphOn ⊤ α) ≤ σ (s + 21) := by
  -- The graph is spanned by the columns of the identity matrix stacked on `α`, which are small.
  have columns : (graphMatrix α).RatSizeLE (σ (s + 1)) := by
    -- Split the rows into those of `1` and those of `α`.
    simp only [RatSizeLE, Fin.forall_fin_add, graphMatrix, of_apply,
      Fin.append_left (1 : Matrix _ _ ℚ) α, Fin.append_right (1 : Matrix _ _ ℚ) α]
    exact ⟨ratSizeLE_one, small.mono (by small)⟩
  have spanned : (graphOn ⊤ α).SpanSizeLE (σ (s + 11)) := by
    rw [graphOn, Submodule.map_top]
    exact spanSizeLE_range hσ columns
  -- A rational subspace with small generators has a small denominator.
  exact (D.prod D').den_le_of_spanSizeLE ((hD.prod hD').mono (by small)) spanned

/-- The Killing-orthogonal projection onto the graph of a rational automorphism `α` of the domain is
`(a, b) ↦ ½ (a + α⁻¹ b, α a + b)`. -/
theorem IsRealAut.proj_graphOn {α : GL (Fin n) ℚ} (hα : D.IsRealAut (α.1.map (↑))) :
    (D.prod D).proj (graphOn ⊤ α.1) =
      (2⁻¹ : ℚ) • reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 α⁻¹.1 α.1 1) := by
  -- As `α` is an isometry, the product of `(x, α x)` with `(a, α c)` is `B(x, a + c)`.
  have form (x a c) : Fin.append x (α.1 *ᵥ x) ⬝ᵥ (D.prod D).killing ℚ *ᵥ Fin.append a (α.1 *ᵥ c) =
      x ⬝ᵥ D.killing ℚ *ᵥ (a + c) := by
    rw [mulVec_add, dotProduct_add, ← hα.isHom_rat.mulVec_dotProduct_killing x c α.isUnit]
    simp [LieLattice.killing_prod, directSum_mulVec_append, dotProduct, Fin.sum_univ_add,
      -Fin.natAdd_eq_addNat]
  -- The matrix takes `(a, α c)` to the point `½ (a + c, α (a + c))` of the graph, which has the
  -- same products.
  have graph := hα.isNormalisedSubalgebra_graphOn base_mem_domain
  refine ext_iff_mulVec.2 (Fin.forall_append.2 fun a b ↦ ?_)
  obtain ⟨c, rfl⟩ := mulVec_surjective_iff_isUnit.2 α.isUnit b
  rw [smul_mulVec, reindex_fromBlocks_mulVec_append, mulVec_mulVec, α.inv_mul]
  refine graph.nondegenerateOn_killing.orthogonalProj_eq_iff.2
    ⟨Submodule.smul_mem _ _ ?_, mem_perp.2 <| forall_mem_graphOn.2 fun x _ ↦ ?_⟩
  · simp [append_mem_graphOn, mulVec_add]
  · simp [mulVec_sub, mulVec_smul, ← mulVec_add, form, ← two_smul ℚ, -smul_add]

/-! ### Pairs that are congruent modulo a subalgebra -/

open Submodule

variable {V : Submodule ℚ (Fin n → ℚ)} {K : Type} [CommRing K] {a b : Fin n → K}

/-- The subspace of the pairs `(u, 0) + (v, v)` in `𝔤 × 𝔤` with `u ∈ U` and `v ∈ V`, that is, of the
`(a, b)` with `a - b ∈ U` and `b ∈ V`. It is a subalgebra if `U` and `V` are and `[V, U] ⊆ U`. It
exhibits the slice of `U` through a point `y` of `V_ℝ` as the fibre over `y` of a special subdomain
of `X × X`; for `U = 0` it is the diagonal of `V`. -/
def pairAlgebra (U V : Submodule K (Fin n → K)) : Submodule K (Fin (n + n) → K) :=
  graphOn U 0 ⊔ graphOn V 1

/-- A pair `(a, b)` lies in `pairAlgebra U V` if and only if `a - b ∈ U` and `b ∈ V`. -/
theorem append_mem_pairAlgebra {U V} : Fin.append a b ∈ pairAlgebra U V ↔ a - b ∈ U ∧ b ∈ V := by
  -- The sum of `(u, 0)` and `(v, v)` is `(a, b)` if and only if `v = b` and `u = a - b`.
  have add (u v : Fin n → K) : Fin.append u 0 + Fin.append v v = Fin.append (u + v) v := by
    simp [funext_iff, Fin.forall_fin_add, -Fin.natAdd_eq_addNat]
  simp [pairAlgebra, mem_sup, graphOn, graphMatrix_mulVec, add, Fin.append_inj,
    ← eq_sub_iff_add_eq (G := Fin n → K), and_comm]

/-- A pair `(a, b)` over a `ℚ`-algebra `K` lies in the span of `pairAlgebra U V` if and only if
`a - b ∈ U_K` and `b ∈ V_K`. -/
theorem append_mem_piBaseChange_pairAlgebra [Algebra ℚ K] :
    Fin.append a b ∈ (pairAlgebra U V).piBaseChange K ↔
      a - b ∈ U.piBaseChange K ∧ b ∈ V.piBaseChange K := by
  simp [← append_mem_pairAlgebra, pairAlgebra, piBaseChange_sup, piBaseChange_graphOn]

/-- If `U` and `V` are subalgebras and `V` normalises `U`, then `pairAlgebra U V` is a subalgebra of
`𝔤 × 𝔤`. -/
theorem isSubalgebra_pairAlgebra (hU : U.IsSubalgebra) (hV : V.IsSubalgebra)
    (le : V ≤ U.normalizer) : (pairAlgebra U V).IsSubalgebra := by
  simp only [Submodule.IsSubalgebra, Fin.forall_append, LieLattice.append_lie_append,
    append_mem_pairAlgebra]
  rintro a b ⟨hab, hb⟩ a' b' ⟨hab', hb'⟩
  -- Both `a` and `b'` normalise `U`, and `[a, a'] - [b, b'] = [a, a' - b'] + [a - b, b']`.
  have ha : a ∈ U.normalizer := by simpa using add_mem (hU.le_normalizer hab) (le hb)
  refine ⟨?_, hV b hb b' hb'⟩
  simpa [sub_lie] using add_mem (ha _ hab') (mem_transporter.1 (le hb') _ hab)

/-- Let `y` normalise `U`, let `x` lie on the slice of `U` through `y`, and let `V` be a subalgebra
that normalises `U` with `x ∈ V_ℝ`. Then the pairs `(a, b)` with `a - b ∈ U` and `b ∈ V` form a
subalgebra normalised by `(y, x)`, since this point lies in their real span. -/
theorem IsNormalisedSubalgebra.pairAlgebra (hU : D.IsNormalisedSubalgebra U y) {x}
    (hx : x ∈ D.slice U y) (hV : V.IsSubalgebra) (le : V ≤ U.normalizer) (mem : x ∈ V.realSpan) :
    (D.prod D).IsNormalisedSubalgebra (pairAlgebra U V) (Fin.append y x) :=
  isNormalisedSubalgebra_of_mem_realSpan (append_mem_domain_prod.2 ⟨hU.mem, hx.1⟩)
    (isSubalgebra_pairAlgebra hU.isSubalgebra hV le)
    (append_mem_piBaseChange_pairAlgebra.2 ⟨sub_mem_comm_iff.1 hx.2, mem⟩)

end HermitianDatum
