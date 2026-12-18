import Lib.Optimal.Complexity.Small
import Lib.Hermitian.Model.Product
import Lib.MixedDomain.Slice.Morphism
import Lib.Hermitian.Datum.Product
import Lib.Theta.Torus.Product

/-!
# Products of mixed data

This file defines the product of two mixed Shimura data in integral coordinates. A mixed datum has
the Lie algebra `P = ℚ w ⊕ 𝔢 ⊕ V ⊕ W` and a domain of points `(y, v, s)` with Hodge cocharacters
`μ`. In the product (`PolarizedMixedDatum.prod`) the parts `𝔢`, `V` and `W` are direct sums, the
grading element `w` is shared, and the domain is the product of the domains. The file also gives the
two projections (`Hom.fst`, `Hom.snd`) and pairs of points and of automorphisms. A morphism followed
by the projection along a family of weakly special subdomains has a special subdomain of the product
as its graph (`Hom.projectionGraph`). These graphs are the correspondences of
`Lib.MixedDomain.Reduction.WeaklySpecial` and `New.Mixed.Descent.Basic`.
-/

open Matrix Module SiegelSpace
open scoped Pointwise

noncomputable section

namespace PolarizedMixedDatum

variable {n n' : ℕ} {α α' β β' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β'] {M : PolarizedMixedDatum n α β}
  {M' : PolarizedMixedDatum n' α' β'} {p : M.Point} {q : M'.Point}

/-! ### The product and its points -/

variable (M M')

/-- The product of two mixed data. Its pure part, its representation `V` and its part `W` are the
direct sums of those of the factors, which share the grading element `w`. -/
@[instance_reducible]
def prod : PolarizedMixedDatum (n + n') (α ⊕ α') (β ⊕ β') where
  pure := M.pure.prod M'.pure
  ρ := Fin.append (fun i ↦ pairBlocks (M.ρ i, 0)) fun i ↦ pairBlocks (0, M'.ρ i)
  ε o := pairBlocks (M.ε (o.bind Sum.getLeft?), M'.ε (o.bind Sum.getRight?))
  τ y := (M.τ (y ∘ Fin.castAdd n')).prod (M'.τ (y ∘ Fin.natAdd n))
  ρ_bracket := by
    -- Block by block, this is the identity for `M`, the identity for `M'`, or `0 = 0`.
    have left := M.ρ_bracket
    have right := M'.ρ_bracket
    simp_all [← Matrix.ext_iff, Fin.forall_fin_add, Fin.sum_univ_add, LieLattice.prod,
      directSum_apply, fromBlocks_multiply, Matrix.sum_apply, -zsmul_eq_mul]
  ρ_mem_sp := by
    simp [Fin.forall_fin_add, Siegel.mem_sp_iff, J_sum_eq_pairBlocks, transpose_directSum,
      ← map_mul, ← map_neg, transpose_ρ_mul_J]
  ε_none := by simp [ε_none, Prod.mk_one_one]
  natAbs_ε_le := by simp [directSum_apply, natAbs_ε_le]
  commute_ε := by simp [Fin.forall_fin_add, commute_iff_eq, ← map_mul, (commute_ε ..).eq]
  complexStructure_τ {y} mem := by
    obtain ⟨hy, hy'⟩ := HermitianDatum.mem_domain_prod.1 mem
    rw [complexStructure_prod, M.complexStructure_τ hy, M'.complexStructure_τ hy']
    simp [← Matrix.ext_iff, directSum_apply, Matrix.sum_apply, Fin.sum_univ_add]

/-- Each factor of the pure part of a product acts on its own summand of `V`. -/
theorem rep_prod {R : Type} [CommRing R] (x : Fin (n + n') → R) : (M.prod M').rep R x =
    pairBlocks (M.rep R (x ∘ Fin.castAdd n'), M'.rep R (x ∘ Fin.natAdd n)) := by
  simp [← Matrix.ext_iff, prod, directSum_apply, rep_apply, Matrix.sum_apply, Fin.sum_univ_add]

/-- The bracket on `V` of a product is computed in each summand. -/
theorem pairing_prod {R : Type} [CommRing R] (v w : (α ⊕ α') ⊕ α ⊕ α' → R) :
    (M.prod M').pairing R v w =
      Sum.elim (M.pairing R (v ∘ Sum.map .inl .inl) (w ∘ Sum.map .inl .inl))
        (M'.pairing R (v ∘ Sum.map .inr .inr) (w ∘ Sum.map .inr .inr)) := by
  obtain ⟨⟨v, v', rfl⟩, w, w', rfl⟩ := And.intro (exists_eq_pair v) (exists_eq_pair w)
  ext (k | k) <;> simp [pairing_eq_sub, prod, map_directSum, bilinForm_neg_J_pair,
    ε_none, -map_neg]

theorem rep_prod_mulVec {R : Type} [CommRing R] (x) (v : (α ⊕ α') ⊕ α ⊕ α' → R) :
    (M.prod M').rep R x *ᵥ v = pair (M.rep R (x ∘ Fin.castAdd n') *ᵥ v ∘ Sum.map .inl .inl)
      (M'.rep R (x ∘ Fin.natAdd n) *ᵥ v ∘ Sum.map .inr .inr) := by
  obtain ⟨v, v', rfl⟩ := exists_eq_pair v
  simp [rep_prod]

variable {M M'}

/-- A pair of points as a point of the product. -/
def Point.pair (p : M.Point) (q : M'.Point) : (M.prod M').Point :=
  .mk (Fin.append p.y q.y) (SiegelSpace.pair p.v q.v) (Sum.elim p.s q.s)

/-- Every point of a product is a pair. -/
theorem Point.exists_eq_pair (r : (M.prod M').Point) : ∃ p q, r = Point.pair p q := by
  obtain ⟨y, y', hy⟩ := Fin.exists_eq_append r.y
  obtain ⟨v, v', hv⟩ := SiegelSpace.exists_eq_pair r.v
  exact ⟨.mk y v (r.s ∘ .inl), .mk y' v' (r.s ∘ .inr),
    Point.ext hy hv (Sum.elim_comp_inl_inr _).symm⟩

theorem pair_mem_domain_iff : p.pair q ∈ (M.prod M').domain ↔ p ∈ M.domain ∧ q ∈ M'.domain :=
  HermitianDatum.append_mem_domain_prod

/-! ### Pairs of automorphisms -/

namespace Aut

variable (a : M.Aut) (b : M'.Aut)

/-- The automorphism of the product that acts by `a` on the first factor and by `b` on the
second. -/
@[simps -fullyApplied l m]
def pair : (M.prod M').Aut where
  γ := HermitianDatum.prodAut (a.γ, b.γ)
  g := ⟨pairBlocks (a.g.1, b.g.1), by
    simp [SymplecticGroup.mem_iff', J_sum_eq_pairBlocks, transpose_directSum, ← map_mul,
      symplecticGroup.similitude]⟩
  l := SiegelSpace.pair a.l b.l
  m := Sum.elim a.m b.m
  mul_rep x := by
    obtain ⟨y, y', rfl⟩ := Fin.exists_eq_append x
    simp [directSum_mulVec_append, rep_prod, Function.comp_def, ← map_mul, a.mul_rep,
      b.mul_rep]
  commute_ε _ := Commute.map (.prod (a.commute_ε _) (b.commute_ε _)) pairBlocks

@[simp] theorem g_pair : (a.pair b).g.1 = pairBlocks (a.g.1, b.g.1) := rfl

/-- A pair of automorphisms acts on a pair of points factor by factor. -/
theorem pair_smul_pair (p : M.Point) (q : M'.Point) :
    a.pair b • p.pair q = (a • p).pair (b • q) := by
  refine Point.ext HermitianDatum.act_directSum_append ?_ ?_
  · -- The component `4 l + g v` in `V`: the matrix `g` of the pair is block diagonal.
    ext ((i | i) | i | i) <;> simp [Point.pair, map_directSum] <;> rfl
  · -- The component `m + s + ψ (4 l, g v) / 2` in `W`: the bracket `ψ` is taken in each summand.
    ext (k | k) <;> simp [Point.pair, map_directSum, pairing_prod, Function.comp_assoc]

end Aut

/-! ### Projections -/

attribute [local simp] map_intCast_submatrix_one_mulVec

variable (M M') in
/-- The projection from a product of mixed data to its first factor, as a morphism. -/
def Hom.fst : (M.prod M').Hom M :=
  blockDiagonal (submatrix 1 (Fin.castAdd n') id) (symplecticComap _ .inl)
    (submatrix (m := β ⊕ β') 1 .inl id)
    (pure := by simpa [prod, ← submatrix_map] using HermitianDatum.isMorphism_fst)
    (rep := by simp [rep_prod_mulVec, -mulVec_mulVec])
    (pairing := by simp [pairing_prod])

variable (M M') in
/-- The projection from a product of mixed data to its second factor, as a morphism. -/
def Hom.snd : (M.prod M').Hom M' :=
  blockDiagonal (submatrix 1 (Fin.natAdd n) id) (symplecticComap _ .inr)
    (submatrix (m := β ⊕ β') 1 .inr id)
    (pure := by simpa [prod, ← submatrix_map] using HermitianDatum.isMorphism_snd)
    (rep := by simp [rep_prod_mulVec, -mulVec_mulVec])
    (pairing := by simp [pairing_prod])

@[simp] theorem Hom.fst_pair : Hom.fst M M' (p.pair q) = p := by
  ext1 <;> simp [fst, blockDiagonal, Point.pair, funext_iff]

@[simp] theorem Hom.snd_pair : Hom.snd M M' (p.pair q) = q := by
  ext1 <;> simp [snd, blockDiagonal, Point.pair, funext_iff]

/-! ### Projection along slices -/

namespace Hom

variable (φ : M.Hom M') (N C : LieSubalgebra ℚ (M'.LieAlg ℚ))

/-- The pairs `(a, b)` such that `b` normalises `N`, lies in `C` and is congruent to `φ a` modulo
`N`. The special subdomain relates `x` to the points `y` of `X_C` such that `y` normalises `N` and
`φ x` lies on the slice of `N` through `y`, the weakly special subdomain in the direction `N`: apply
`φ`, then project along these slices to `X_C`. For `N = ⊥` and `C = ⊤` it is the graph of `φ`. -/
def projectionGraph : LieSubalgebra ℚ ((M.prod M').LieAlg ℚ) where
  toSubmodule := ((N.normalizer ⊓ C).comap (snd M M').lie).toSubmodule ⊓
    N.toSubmodule.comap ((φ.lie.comp (fst M M').lie).toLinearMap - (snd M M').lie.toLinearMap)
  lie_mem' := by
    have congruent {a a' b b' : M'.LieAlg ℚ} (ha : a ∈ N.normalizer) (hb : b ∈ N.normalizer)
        (a_congr : a' - a ∈ N) (b_congr : b' - b ∈ N) : ⁅a', b'⁆ - ⁅a, b⁆ ∈ N := by
      have ha' : a' ∈ N.normalizer := by simpa using add_mem ha (N.le_normalizer a_congr)
      simpa using add_mem (N.ideal_in_normalizer ha' b_congr)
        ((N.mem_normalizer_iff' b).1 hb _ a_congr)
    rintro z w ⟨hz, z_congr⟩ ⟨hw, w_congr⟩
    exact ⟨LieSubalgebra.lie_mem _ hz hw, by simpa using congruent hz.1 hw.1 z_congr w_congr⟩

theorem mem_projectionGraph_iff {a} : a ∈ φ.projectionGraph N C ↔
    (snd M M').lie a ∈ N.normalizer ⊓ C ∧ φ.lie ((fst M M').lie a) - (snd M M').lie a ∈ N :=
  Iff.rfl

/-- Let `p` be a point of the domain of `M` such that `φ p` normalises `N` (`IsNormalizedBy`). Then
`(p, q)` lies in the special subdomain of the projection graph if and only if `q` lies both on the
slice of `N` through `φ p` and in the special subdomain of `C`. -/
theorem pair_mem_specialSubdomain_projectionGraph_iff (hp : p ∈ M.domain)
    (hN : IsNormalizedBy N (φ p)) : p.pair q ∈ specialSubdomain (φ.projectionGraph N C) ↔
      q ∈ slice N (φ p) ∩ specialSubdomain C := by
  -- The linear conditions that define the graph pass to its complexification.
  have μ_mem (r : (M.prod M').Point) : r.μ ∈ (φ.projectionGraph N C).complexSpan ↔
      (snd M M' r).μ ∈ (N.normalizer ⊓ C).complexSpan ∧
        (φ (fst M M' r)).μ - (snd M M' r).μ ∈ N.complexSpan := by
    simp only [Submodule.mem_piBaseChange_iff_forall_comp_mem, LieSubalgebra.mem_toSubmodule,
      mem_projectionGraph_iff, map_comp_sub, μ_toFun, map_complex, forall_and]
  -- Both sides now list the same conditions, except that a point of the slice normalises `N`.
  have normal (hq : q ∈ slice N (φ p)) : q ∈ specialSubdomain N.normalizer :=
    isNormalizedBy_iff_mem_specialSubdomain_normalizer.1 (hN.of_mem_slice hq)
  simp only [specialSubdomain, Cocharacter.sliceOf, Set.mem_inter_iff, Set.mem_ofPred_eq,
    pair_mem_domain_iff,
    μ_mem, fst_pair, snd_pair, complexSpan_inf, Submodule.mem_inf] at normal ⊢
  rw [sub_mem_comm_iff]
  tauto

end Hom

end PolarizedMixedDatum
