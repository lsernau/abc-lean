import Lib.Definable.Correspond.Basic
import New.Period.Translates.FarFromCommuting.Minors
import New.Period.GaloisImage.Hull

/-!
# Subalgebras that do not commute modulo `r` with matrices with two values

This is the main file of the folder `FarFromCommuting` and the algebraic half of step 16, *Large
orbits*. The two translates lemma yields a subalgebra that nearly commutes with the mark modulo
primes `r`; this file shows that certain subalgebras do not. The model is `𝔰𝔩₂` with the projection
`m` onto the line of `h`, which has the values `1` and `c = 0`. Were `m` to commute with `𝔰𝔩₂`, its
fixed vectors would form a nonzero submodule and so be everything, against `c ≠ 1`. A subspace `V`
is *far from commuting* with a set of `r`-adic matrices (`IsFarFromCommuting`) if exponentials of
its elements fail to commute with them modulo `r`, for one linear reason for the whole set. `U` is a
subspace of `𝔤_ℂ`, in use a semisimple subalgebra. For the Weil restriction `X` from a totally real
field `F`, the algebra `(𝔤 ⊗ F)_ℂ` has one *component* `𝔤_ℂ` for each embedding `ς|F`, where `ς` is
an automorphism of `ℂ` (`X.eval ς`, `X.incl ς`); the *first* is that of `ς = 1` (`X.eval`,
`X.incl`).

A matrix has *two values* `1 ≠ c` on a `U`-module `N ≤ 𝔤_ℂ` if it fixes a nonzero vector in each
nonzero submodule and its Killing adjoint has the eigenvalue `c` in `N` (`HasTwoValues`). Let `N` be
completely reducible, with a nondegenerate Killing form. Let `G = V_ℂ` for a semisimple subalgebra
`V` of `𝔤 ⊗ F`, and let each `a ∈ U` act on `N` as the first component and the component `ς` of some
vector of `G` do, as for `G = U ⊗ 1`. Let `F` and the other data be algebraic and bounded in the
scales of a tower (`IsBoundedQuasiSplit`). Then at their split places `V` is far from commuting with
the matrices `m` whose block from `ς` to the first component has two values `1 ≠ c` on `N` and is
the only nonzero block in its row and column (`atSplitPlaces_isFarFromCommuting`). The argument of
the model survives for limits of the graphs of such `m` (`isApartFromGraphs_twoValued`), and
`Minors` makes it uniform modulo `r`. `FewLattices.CrudeSlice` uses the result.
-/

open Matrix Submodule LieLattice Size Function

noncomputable section

/-- The matrix `A` has the *two values* `1 ≠ c` on the `U`-module `N`: each submodule `≠ 0` holds a
vector `≠ 0` that `A` fixes, and `N` holds an eigenvector `η` for `c` of the adjoint of `A` for the
Killing form `B`, so `B(η, A ·) = c B(η, ·)`. This is stronger than having the eigenvalues `1` and
`c`, and `A` need not preserve `N`. The two conditions differ as they play different parts. If `A`
commuted with `U`, the first would make `A = 1` on all of a completely reducible `N`, and for `B`
nondegenerate on `N` a single linear form with the eigenvalue `c ≠ 1` contradicts this. An example
is the projection onto the line of `h` in `N = U = 𝔰𝔩₂`, with `c = 0`: it fixes `h` and kills `e`.
-/
@[mk_iff]
structure LieLattice.HasTwoValues {n : ℕ} (L : LieLattice n) (U N : Submodule ℂ (Fin n → ℂ))
    (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) : Prop where
  /-- The values differ. -/
  ne : 1 ≠ c
  /-- Each submodule `≠ 0` holds a fixed vector. -/
  meets : ∀ S ≤ N, S ≠ ⊥ → U ≤ S.normalizer → ∃ z ∈ S, z ≠ 0 ∧ A *ᵥ z = z
  /-- The adjoint for the Killing form has an eigenvector for `c` in `N`. -/
  exists_eigenvector : ∃ η ∈ N, η ≠ 0 ∧ L.killingAdjoint A *ᵥ η = c • η

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale} {s : ℕ}
  {X : D.WeilRestriction}

variable (X) in
/-- The complex matrices `m` on `𝔤 ⊗ F` that act from one copy of `𝔤_ℂ` to another by a matrix with
two values. Write `a_χ = X.eval χ a` for the component of `a` at the embedding `χ|F`, where `χ` is
an automorphism of `ℂ`. The matrix `m` maps the component `ς` to the component `1` by a matrix
`A` with the two values `1` and `c` on the `U`-module `N` (`HasTwoValues`), and always
`(m a)₁ = A a_ς`. In use `m` is a Galois conjugate of the mark, which permutes the components. -/
def WeilRestriction.twoValued (ς : ℂ ≃+* ℂ) (U N : Submodule ℂ (Fin n → ℂ)) (c : ℂ) :
    Set (Matrix (Fin X.lieDim) (Fin X.lieDim) ℂ) :=
  {m | ∃ A, X.eval * m = A * X.eval ς ∧ m * X.incl ς = X.incl * A ∧ D.HasTwoValues U N c A}

/-! The aim is that `G = V_ℂ ≤ (𝔤 ⊗ F)_ℂ` commutes with none of these matrices. For this let
`N` be a completely reducible `U`-module (`normal`, `compl`) on which the Killing form `B` is
nondegenerate. For each `a ∈ U` let there be a `ξ ∈ G` such that `a`, `ξ₁` and `ξ_ς` act
on `N` in the same way (`alike`). If `m` commutes with `G`, then the vectors of `N` that `A` fixes
form a `U`-submodule. -/

variable {ς : ℂ ≃+* ℂ} {c : ℂ} {U N : Submodule ℂ (Fin n → ℂ)}
  {V : Submodule ℚ (Fin X.lieDim → ℚ)}
  (nondegenerate : (D.killing ℂ).NondegenerateOn N) (normal : U ≤ N.normalizer)
  (compl : ∀ S ≤ N, U ≤ S.normalizer → ∃ S', IsCompl S S' ∧ U ≤ S'.normalizer)
  (alike : ∀ a ∈ U, ∃ ξ ∈ V.complexSpan,
    a - X.eval *ᵥ ξ ∈ N.centralizer ∧ a - X.eval ς *ᵥ ξ ∈ N.centralizer)
include nondegenerate normal compl alike

/-- **No limit of the graphs is stable.** Let `N` be a completely reducible `U`-module on which the
Killing form is nondegenerate. For each `a ∈ U` let some `ξ ∈ G = V_ℂ` be such that its components
in `𝔤_ℂ` for the two embeddings `F ⊆ ℂ` and `ς|F` both act on `N` as `a` does. Then a space `R` of
pairs of vectors that is stable under `G` is no limit of graphs of matrices with the two values `1`
and `c` on `N` (`twoValued`): some subspace `S` is a complement of `R` but of none of these graphs
(`IsApartFromGraphs`). -/
theorem WeilRestriction.isApartFromGraphs_twoValued (R)
    (stable : ∀ ξ ∈ V.complexSpan, ∀ u ∈ R, X.datum.ad ℂ ξ • u ∈ R) :
    IsApartFromGraphs (X.twoValued ς U N c) R := by
  obtain rfl | ne := eq_or_ne 1 c
  · -- For `c = 1` there are no such matrices.
    obtain ⟨S, hS⟩ := R.exists_isCompl
    exact ⟨S, hS.symm, fun _ ⟨_, _, _, values⟩ _ ↦ values.ne rfl⟩
  -- Put `Δ z = (z, z)` and `q (a, b) = b - c a`, in the components `ς` and `1`. The `z ∈ N` with
  -- `Δ z ∈ R` play the part of the fixed vectors of a matrix. Either they fill `N` or not.
  let Δ := (X.incl ς).mulVecLin.prod X.incl.mulVecLin
  let q := (-c • X.eval ς).mulVecLin.coprod X.eval.mulVecLin
  have composite (z) : q (Δ z) = (1 - c) • z := by simp [q, Δ, sub_smul, neg_add_eq_sub]
  replace ne : 1 - c ≠ 0 := sub_ne_zero.2 ne
  by_cases all : N ≤ R.comap Δ
  · -- If `Δ N ≤ R`, then `R` and the pairs `u` with `q u ⟂ N` span. Take `S` among these pairs.
    have spans : Codisjoint R ((D.killingPerp N).comap q) := by
      -- Subtract from `u` the pair `Δ z`, where `(1 - c) z` is the part of `q u` in `N`.
      refine codisjoint_iff_exists_add_eq.2 fun u ↦ ?_
      let z := (1 - c)⁻¹ • (D.killing ℂ).orthogonalProj N *ᵥ q u
      have mem : z ∈ N := smul_mem _ _ (orthogonalProj_mem (q u))
      have perp : q (u - Δ z) ∈ D.killingPerp N := by
        simpa [z, composite, smul_smul, ne] using! nondegenerate.sub_orthogonalProj_mem (q u)
      exact ⟨Δ z, u - Δ z, all mem, perp, add_sub_cancel ..⟩
    obtain ⟨S, le, hS⟩ := spans.symm.exists_isCompl
    refine ⟨S, hS, fun m ⟨A, row, _, values⟩ complement ↦ ?_⟩
    -- For the eigenvector `η` the form `f u = B (η, q u)` is zero on the graph and on `S`.
    obtain ⟨η, hη, η_ne, eigen⟩ := values.exists_eigenvector
    have left (a) : η ⬝ᵥ D.killing ℂ *ᵥ A *ᵥ a = c * η ⬝ᵥ D.killing ℂ *ᵥ a := by
      rw [D.isKilling.dotProduct_killing_mulVec, eigen, smul_dotProduct, smul_eq_mul]
    let f := dotProductBilin ℂ ℂ η ∘ₗ (D.killing ℂ).mulVecLin ∘ₗ q
    have on_graph : m.mulVecLin.graph ≤ f.ker := fun u (eq : u.2 = m *ᵥ u.1) ↦ by
      -- Here `q u = (A - c) a`, with `a` the component `ς` of `u.1`.
      have image : X.eval *ᵥ u.2 = A *ᵥ X.eval ς *ᵥ u.1 := by simp [eq, row]
      simp [f, q, image, left, mulVec_add, mulVec_neg, mulVec_smul, -mulVec_mulVec]
    have on_S : S ≤ f.ker := fun u hu ↦ mem_killingPerp.1 (le hu) η hη
    -- If these two spaces span, then `f (Δ z) = (1 - c) B (η, z)` is zero for all `z`, so `η = 0`.
    have zero (z) : f (Δ z) = 0 := complement.codisjoint on_graph on_S trivial
    refine η_ne (nondegenerate.le_bot ⟨hη, mem_killingPerp.2 fun z _ ↦ ?_⟩)
    simpa [f, composite, ne, killing_comm] using zero z
  -- Else the `z ∈ N` with `Δ z ∈ R` form a proper submodule: some `ξ ∈ G` acts on `Δ N` as `a ∈ U`.
  have submodule : U ≤ (N ⊓ R.comap Δ).normalizer := fun a ha z ⟨hz, mem⟩ ↦ by
    obtain ⟨ξ, hξ, first, second⟩ := alike a ha
    have acts : X.datum.ad ℂ ξ • Δ z = Δ ⁅a, z⁆ := by
      simp [Δ, (X.isDirectFactor_evalAt _).lie_mulVec, ← lie_eq_of_sub_mem_centralizer first hz,
        ← lie_eq_of_sub_mem_centralizer second hz, -mulVec_mulVec]
    exact ⟨normal ha z hz, mem_comap.2 (acts ▸ stable ξ hξ _ mem)⟩
  -- It has a complement `N ⊓ C ≠ 0`, whose image is disjoint from `R`. Take `S` around this image.
  obtain ⟨C, hC, keeps⟩ := compl _ inf_le_left submodule
  have ne_bot : N ⊓ C ≠ ⊥ := fun zero ↦ all <| inf_eq_left.1 <|
    eq_of_le_of_inf_le_of_sup_le inf_le_left (zero.trans_le bot_le) (hC.sup_eq_top ▸ le_top)
  have misses : Disjoint ((N ⊓ C).map Δ) R := disjoint_def.2 <| by
    rintro _ ⟨z, mem, rfl⟩ hz
    rw [disjoint_def.1 hC.disjoint z ⟨mem.1, hz⟩ mem.2, map_zero]
  obtain ⟨S, le, hS⟩ := misses.exists_isCompl
  refine ⟨S, hS, fun m ⟨A, _, column, values⟩ complement ↦ ?_⟩
  -- But the block fixes some `z ≠ 0` in `N ⊓ C`, so `Δ z ≠ 0` lies in `S` and on the graph.
  have normal' : U ≤ (N ⊓ C).normalizer := fun a ha z hz ↦ ⟨normal ha z hz.1, keeps ha z hz.2⟩
  obtain ⟨z, hz, z_ne, fixed : A *ᵥ z = z⟩ := values.meets _ inf_le_left ne_bot normal'
  have on_graph : Δ z ∈ m.mulVecLin.graph := show X.incl *ᵥ z = m *ᵥ X.incl ς *ᵥ z by
    rw [mulVec_mulVec, column, ← mulVec_mulVec, fixed]
  have zero : Δ z = 0 := disjoint_def.1 complement.disjoint _ on_graph (le (mem_map_of_mem hz))
  exact smul_ne_zero ne z_ne (by rw [← composite, zero, map_zero])

set_option maxHeartbeats 600000 in
-- `small` and `corresponds` work through large formulas.
/-- **Criterion for being far from commuting.** Let a tower for `𝔤` satisfy
`IsBoundedQuasiSplit σ τ s`, and let `F` be small at `τ s` (`IsSmallNumberField`). Let `N` be a
completely reducible `U`-module on which the Killing form is nondegenerate. Let `G = V_ℂ` for a
semisimple subalgebra `V` of `𝔤 ⊗ F`, and let each `a ∈ U` act on `N` as the first component and the
component `ς` of some vector of `G` do. Let `U` and `N` be the ranges of matrices `R` and `P` with
at most `σ s` columns, and let `c` and the entries of `R`, `P` and the projection onto `G` be roots
of nonzero integer polynomials of degree at most `τ s` and `ℓ¹`-norm at most `2 ^ τ s`
(`smallPolyRoots`). Then there are at most `τ.dim (s + 1000)` numbers of
degree and logarithmic height at most `τ (s + 1000)` such that the following holds at each place
whose `ℤ_r` contains them (`AtSplitPlaces`). Modulo `r` the space `V` commutes with no integral
`r`-adic matrix whose block from `ς` to the first component has the two values `1` and `c` on `N`
and is alone in its row and column (`twoValued`), uniformly: one space of dimension at most
`τ.dim (s + 1000)`, without vectors fixed by the exponentials of `V`, holds vectors fixed by their
centralisers (`IsFarFromCommuting`). The offsets count steps of the growth scale and are not
sharp. -/
theorem CongruenceTower.IsBoundedQuasiSplit.atSplitPlaces_isFarFromCommuting
    (hT : T.IsBoundedQuasiSplit σ τ s)
    (hX : X.F.IsSmallNumberField τ s) (hG : X.datum.IsSemisimpleSubalgebra V.complexSpan)
    (G_mem : ∀ i j, X.datum.proj V.complexSpan i j ∈ smallPolyRoots (τ s) ∅) {m}
    (m_le : m ≤ σ s) {R P : Matrix (Fin n) (Fin m) ℂ}
    (R_mem : ∀ i j, R i j ∈ smallPolyRoots (τ s) ∅)
    (P_mem : ∀ i j, P i j ∈ smallPolyRoots (τ s) ∅) (spans : R.mulVecLin.range = U)
    (range : P.mulVecLin.range = N) (c_mem : c ∈ smallPolyRoots (τ s) ∅) :
    τ.AtSplitPlaces (s + 1000) fun w ↦
      X.datum.IsFarFromCommuting V
        {m | m.map w.v.ofPadic ∈ X.twoValued ς U N c} (τ.dim (s + 1000)) := by
  -- Collect all constants in a small set `S`, show that `twoValued` is constructible over `S`,
  -- and pass from `ℂ` (`isApartFromGraphs_twoValued`) to split places.
  have hσ := hT.absorbs.id_of_ack
  have size : X.datum.SizeIn τ (s + 89) := (hT.hasSmallSpecialBasePoint_datum hX).sizeIn
  have ⟨n_le, c_le⟩ := hT.isSmallWithSpecialBasePoint.sizeLE.toSizeLE
  have dim_le : X.lieDim ≤ σ (s + 89) := size.rank_le_of_dim_eq hT.dim_eq
  have degree_le : Fintype.card (X.F →+* ℂ) ≤ σ s :=
    (NumberField.Embeddings.card ..).trans_le (hX.finrank_le.trans (hT.dim_eq ▸ σ.dim_le_size _))
  -- The set `S` holds `c`, the entries of `R`, `P`, `Γ` and `evalAt`, and the structure constants.
  let Γ := X.datum.proj V.complexSpan
  let S := {c} ∪ Set.range R.uncurry ∪ .range P.uncurry ∪ .range Γ.uncurry ∪
    .range (fun p : _ × _ × _ ↦ X.evalAt p.1 p.2.1 p.2.2) ∪
    .range fun p : _ × _ × _ ↦ (X.datum.c p.1 p.2.1 p.2.2 : ℂ)
  -- The indices run up to `m`, `n`, `X.lieDim` and `[F : ℚ]`, all at most `σ (s + 89)`.
  have few : S.ncard + X.lieDim ≤ σ (s + 700) := by unfold S; small
  have crude : S ⊆ smallPolyRoots (τ (s + 700)) ∅ := by
    simp only [S, Set.union_subset_iff, Set.range_subset_iff, Set.singleton_subset_iff, uncurry]
    split_ands <;> small [X.evalAt_mem_smallPolyRoots hX, size.natAbs_le]
  obtain ⟨hc, hR, hP, proj_mem, eval_mem, bracket_mem⟩ : c ∈ S ∧ (∀ i j, R i j ∈ S) ∧
      (∀ i j, P i j ∈ S) ∧ (∀ i j, Γ i j ∈ S) ∧ (∀ χ i j, X.evalAt χ i j ∈ S) ∧
      ∀ i j l, ↑(X.datum.c i j l) ∈ S := by
    simpa only [S, Set.union_subset_iff, Set.range_subset_iff, Set.singleton_subset_iff,
      Prod.forall, and_assoc] using! (subset_refl S : (_ ∪ _ : Set ℂ) ⊆ S)
  -- The statement over `ℂ` passes to split places, if the set of matrices is constructible.
  suffices constructible :
      IsConstructibleOfSize (σ (s + 700)) S (curry ⁻¹' X.twoValued ς U N c) from
    atSplitPlaces_isFarFromCommuting_of_isApartFromGraphs hσ hT.dim_eq hG S.toFinite few crude
      bracket_mem proj_mem constructible
      (X.isApartFromGraphs_twoValued nondegenerate normal compl alike)
  -- The inclusions are adjoint to the projections, so are fractions in the constants `S`. Hence
  -- they correspond to themselves if the constants do.
  have incl {H} (fixed : ∀ a ∈ S, SameFraction σ H 0 a a) (χ i j) :
      SameFraction σ H (s + 200) (X.inclAt χ i j) (X.inclAt χ i j) := by
    simp only [X.inclAt_eq, killing, trace, diag, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
    corresponds
  -- Membership must agree at lists `z`, `z'` of entries that correspond.
  refine .of_agree hσ S.toFinite fun H fixed z z' same ↦ ?_
  change Agree σ H (s + 700) (of z.curry ∈ X.twoValued ς U N c) (of z'.curry ∈ X.twoValued ς U N c)
  -- Membership is a first-order formula: two equations for `m` and `A`, and two values for `A`.
  have formula (m) : m ∈ X.twoValued ς U N c ↔
      ∃ A, X.eval * m = A * X.eval ς ∧ m * X.incl ς = X.incl * A ∧ 1 ≠ c ∧
        (∀ I : Submodule ℂ _, (∀ z ∈ I, z ∈ N) → (¬ ∀ z ∈ I, z = 0) →
          (∀ a ∈ U, ∀ z ∈ I, D.ad ℂ a *ᵥ z ∈ I) → ∃ z ∈ I, z ≠ 0 ∧ A *ᵥ z = z) ∧
        ∃ η ∈ N, η ≠ 0 ∧ D.killingAdjoint A *ᵥ η = c • η := by
    simp only [WeilRestriction.twoValued, hasTwoValues_iff, ne_eq, Submodule.eq_bot_iff]
    rfl
  rw [formula, formula, ← spans, ← range]
  -- Now `U` and `N` are column spaces. Let `A` run over lists of entries, and write `ad` and the
  -- adjoint `B⁻¹ Aᵀ B` by the structure constants of `𝔤`, small integers. The other constants lie
  -- in `S` or are inclusions (`incl`). Recursion on the formula costs a bounded number of levels
  -- for each quantifier, over numbers or over subspaces.
  have matrices : Surjective fun A : Fin n × Fin n → ℂ ↦ of A.curry := (Equiv.curry ..).surjective
  simp only [matrices.exists, ne_eq, LieLattice.ad_eq_sum, killingAdjoint, killing]
  unfold curry
  corresponds

end HermitianDatum

