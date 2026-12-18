import Lib.Curve.Extension.BranchSet
import Lib.StableReduction.Models.Contraction

/-!
# The model of the tree of a branch set

This file constructs the model of a cover of the line that separates its branch values. Here `L / K`
is a function field of one variable, `K` is algebraically closed with a valuation ring `W`, and
`x ∈ L` is nonconstant. The `b i` are a *branch set* of `x` (`IsBranchSet`): distinct constants,
here finitely many and at least two, that include the finite branch values of `x`. The closed discs
of centre `b i` and radius `|b j - b i|`, for `i ≠ j`, are the vertices of a tree in the `x`-line.

A *Gauss point* over a disc is an extension to `L` of the Gauss valuation of the disc. The Gauss
points over these discs are the components of the special fibre of a normal model over `W`
(`IsBranchSet.treeModel`). At each of its points there is an `i` for which all
`(x - b i) / (x - b l)` are regular (`IsBranchSet.exists_nearest`): take `x - b i` of least absolute
value. This is used for stable reduction in `Lib.StableReduction.Stability.Existence` and in
`Lib.Curve.CanonicalNorm.Disc`.

Reference: Arzdorf, Wewers, arXiv 1211.4624, §1.3.
-/

noncomputable section

namespace Curve

variable {K L σ : Type*} [Field K] [IsAlgClosed K] {W : ValuationSubring K} [Field L] [Algebra K L]
  [IsFunctionField K L] {x : L} {b : σ → K} {V : ConstantReduction W L}

/-- Let `V` be a Gauss point over the disc of centre `a` and radius `|ρ|`. If `y / (x - a)` is
integral at `V`, then `|y| ≤ |ρ|` at `V`. -/
theorem ConstantReduction.IsGauss.norm_le_of_div_mem {a ρ : K} {y : L}
    (hV : V.IsGauss (discCoordinate x a ρ)) (mem : y / (x - algebraMap K L a) ∈ V.ring) :
    V.norm y ≤ W.valuation ρ := by
  -- The coordinate of the disc has norm one, so `|x - a| = |ρ|`.
  have radius : V.norm (x - algebraMap K L a) = W.valuation ρ := by
    simpa [discCoordinate, norm_algebraMap, div_eq_one_iff_eq, hV.radius_ne_zero] using
      V.norm_eq_one_iff.2 hV.isUnitIn
  rwa [← V.norm_le_one_iff, map_div₀, radius,
    div_le_one₀ (W.valuation.pos_iff.2 hV.radius_ne_zero)] at mem

namespace IsBranchSet

variable (hb : IsBranchSet x b)
include hb

omit [IsAlgClosed K] [IsFunctionField K L] in
/-- If `(x - b i) / (x - b l)` is regular at a place where `x` takes the value `b l`, then
`b l = b i`. -/
theorem eq_of_div_mem {Q : Place K L} {i l : σ} (above : Q ∈ fibre K x (b l))
    (mem : (x - algebraMap K L (b i)) / (x - algebraMap K L (b l)) ∈ Q.ring) : b l = b i := by
  -- The function `x - b i` is a regular multiple of `x - b l`, so it vanishes at `Q` too.
  rw [Q.mem_ring_iff, map_div₀, div_le_one₀
    (Q.1.pos_iff.2 (sub_algebraMap_ne_zero_of_transcendental hb.transcendental (b l)))] at mem
  exact fibre.unique above (mem.trans_lt above)

variable [Finite σ] [Nontrivial σ]

variable (W) in
/-- The model over `W` attached to the branch set `b` of `x`. The components of its special fibre,
the *vertices*, are the Gauss points over the discs of centre `b i` and radius `|b j - b i|`, for
`i ≠ j`; these discs form a tree under inclusion. For example, if `b` consists of `0` and `1`, the
only disc is the unit disc, and the model is the normalisation in `L` of the `x`-line `ℙ¹_W`. -/
def treeModel : Model W L :=
  .ofFamily W (fun p : σ × σ ↦ discCoordinate x (b p.1) (b p.2 - b p.1)) <|
    have ⟨j, i, ne⟩ := exists_pair_ne σ
    ⟨(i, j), transcendental_discCoordinate hb.transcendental (sub_ne_zero.2 (hb.injective.ne ne))⟩

/-- A Gauss point is a component of the model of the tree if and only if it lies over the disc of
centre `b i` and radius `|b j - b i|` for some `i` and `j`. -/
theorem mem_treeModel_components : V ∈ (hb.treeModel W).components ↔
    ∃ i j, V.IsGauss (discCoordinate x (b i) (b j - b i)) := by
  simp [treeModel]

variable (W) in
/-- For each valuation ring `U` of `L`, one of the constants `b i` is *nearest* to `x` at the centre
of `U` on `treeModel`: all quotients `(x - b i) / (x - b l)` lie in the local ring there. So near
each point of this model one `x - b i` is a multiple of all the others. -/
theorem exists_nearest (U : ValuationSubring L) : ∃ i, ∀ l,
    (x - algebraMap K L (b i)) / (x - algebraMap K L (b l)) ∈ (hb.treeModel W).localRing U := by
  -- Take the smallest `x - b i`. The quotient is `1 - 1 / z` for the coordinate `z` of the disc
  -- about `b l` through `b i`, and the Gauss points of `1 / z` are vertices.
  obtain ⟨i, least⟩ := Finite.exists_min fun i ↦ U.valuation (x - algebraMap K L (b i))
  refine ⟨i, fun l ↦ ?_⟩
  let z := discCoordinate x (b l) (b i - b l)
  have eq : (x - algebraMap K L (b i)) / (x - algebraMap K L (b l)) = 1 - z⁻¹ := by
    simp [z, discCoordinate,
      one_sub_div (sub_algebraMap_ne_zero_of_transcendental hb.transcendental (b l))]
  have regular : z⁻¹ ∈ (hb.treeModel W).localRing U := Model.mem_localRing_of_mem_morphisms
    (fun V gauss ↦ hb.mem_treeModel_components.2 ⟨l, i, V.isGauss_inv.1 gauss⟩)
    (by simpa [eq] using sub_mem (one_mem U) (U.div_mem_of_valuation_le (least l)))
  exact eq ▸ sub_mem (one_mem _) regular

end IsBranchSet

end Curve
