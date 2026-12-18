import Lib.StableReduction.Models.Contraction

/-!
# The special fibre of a model is connected

This file proves Zariski's connectedness theorem for normal models of a curve. Let `L / K` be a
function field of one variable, `K` algebraically closed, `W` a valuation ring of `K`, and `M` a
model: the normalisation of `ℙ¹_W` along a function. The components of its special fibre are Gauss
points, valuation rings of `L` over `W` with transcendental residue field. A branch is a place of
the residue field of a Gauss point, and a closed point is identified with its local ring in `L`.

The special fibre is connected (`Model.specialFibre_connected`), so the regular functions on it are
constant (`Model.exists_eq_const_of_locally_lifts`). If a set of components meets no other, contract
the others. By Zariski's main theorem no point on the set changes, so the points to which the others
are contracted lie on both. The results are used in `Residue.Cauchy`, `Mumford.Local`,
`Families.RealizationFibre` and `Berkovich.Curve`.

Reference: Zariski's connectedness theorem; Green, Recent results in the theory of constant
reductions, JTNB 1991, 7.2.1 (discrete case).
-/

open IsLocalRing Module FunctionField IntermediateField Polynomial

noncomputable section

namespace Curve

variable {K L : Type*} [Field K] [IsAlgClosed K] {W : ValuationSubring K} [Field L] [Algebra K L]
  [IsFunctionField K L] {b : Branch W L}

omit [IsAlgClosed K] in
/-- If a valuation ring `U` over `W` contains a function that is not regular at its centre on the
model, then this centre is also the centre of a Gauss point. -/
theorem Model.exists_localRing_eq {M : Model W L} {U : ValuationSubring L} (hU : U.LiesOver W)
    {w : L} (mem : w ∈ U) (pole : w ∉ M.localRing U) :
    ∃ V : ConstantReduction W L, M.localRing V.ring = M.localRing U := by
  -- By Zariski's main theorem some Gauss point dominates the local ring.
  obtain ⟨V, dominates : Dominates V.ring (M.localRing U), -⟩ :=
    (subset_or_exists_isGauss hU (Set.finite_singleton w) (by simpa)
      (dominates_localRing hU)).resolve_left (by simpa)
  exact ⟨V, (localRing_eq_of_dominates hU dominates).2⟩

variable (b) in
/-- **Every closed point of the special fibre is the centre of a divisorial valuation**, like that
of the exceptional curve of a blow-up. Let `W ≠ K`. A Gauss point is a valuation ring of `L` over
`W` whose residue field is transcendental over that of `W`. A branch `b` is a Gauss point with a
place of its residue field; its centre on the model `M` is the closed point `M.point b`. This point
is also the centre of some Gauss point `V`. -/
theorem Model.exists_localRing_eq_point (M : Model W L) (hW : W ≠ ⊤) :
    ∃ V : ConstantReduction W L, M.localRing V.ring = M.point b := by
  -- Let `u` be a unit along the components that vanishes at a place `Q` through the point.
  obtain ⟨Q, hQ⟩ := M.exists_sp_eq_point b
  obtain ⟨u, hu, zero : Q.1 u < 1⟩ := M.exists_isNormalizationAlong_valuation_lt_one Q
  -- A large multiple `γ u` still vanishes at `Q`, but it has a pole along each component.
  obtain ⟨γ, large⟩ : ∃ γ, 1 < W.valuation γ := by simpa [SetLike.ext_iff, ← not_le] using hW
  have above := Q.liesOver_compositeRing (W := W)
  have mem : γ • u ∈ Q.compositeRing W :=
    Q.mem_of_valuation_lt_one Q.compositeRing_le ((Q.valuation_smul_le ..).trans_lt zero)
  obtain ⟨V, hV, through⟩ := M.exists_localRing_subset above
  have unit : V.norm u = 1 := V.norm_eq_one_iff.2 (hu.mem_components_iff.1 hV).isUnitIn
  have pole : γ • u ∉ V.ring := by rwa [← V.norm_le_one_iff, V.norm_smul, unit, mul_one, not_le]
  -- So `γ u` is not regular at the centre of `Q`, which is the point.
  rw [← hQ]
  exact exists_localRing_eq above mem (mt (through ·) pole)

/-- **The special fibre is connected.** A map on Gauss points that has the same value on any two
components through a common closed point has the same value on all components of the model. -/
theorem Model.specialFibre_connected {M : Model W L} {α : Type*} {φ : ConstantReduction W L → α}
    (meet : ∀ b : Branch W L, b.1 ∈ M.components →
      ∀ V ∈ M.components, (M.point b : Set L) ⊆ V.ring → φ V = φ b.1)
    {V₀ V₁} (hV₀ : V₀ ∈ M.components) (hV₁ : V₁ ∈ M.components) : φ V₀ = φ V₁ := by
  -- Contract the components at which `φ` has another value than at `V₁`. The ring of `V₀` contains
  -- a closed point `c` of the contraction `M'`.
  classical
  let M' := ofFinset {V ∈ M.components | φ V = φ V₁} ⟨V₁, by simp [hV₁]⟩
  obtain ⟨c, hc, subset⟩ := M'.exists_point_subset V₀.liesOver.algebraMap_mem
  obtain ⟨component, value⟩ : c.1 ∈ M.components ∧ φ c.1 = φ V₁ := Finset.mem_filter.1 hc
  -- All components of `M` through it are kept, so it is a point of `M`. It lies on `V₀`.
  have kept (V) (hV : V ∈ M.components) (through : (M.point c : Set L) ⊆ V.ring) : φ V = φ V₁ :=
    (meet c component V hV through).trans value
  have same : M'.point c = M.point c := localRing_eq_of_forall_mem (Finset.filter_subset ..)
    c.liesOver fun V hV through ↦ Finset.mem_filter.2 ⟨hV, kept V hV through⟩
  exact kept V₀ hV₀ (by rwa [← same])

/-- **Regular functions on the special fibre are constant.** Let `x V` be a function on each
component `V`. If at every closed point the `x V` on the components through it are the reductions of
one function regular there, then all `x V` are one constant `a` of the residue field of `W`. -/
theorem Model.exists_eq_const_of_locally_lifts {M : Model W L}
    {x : ∀ V : ConstantReduction W L, V.Residue}
    (lift : ∀ b, ∃ s ∈ M.point b, ∀ c ∈ M.branchesAt (M.point b), c.1.red s = x c.1) :
    ∃ a : ResidueField W, ∀ V ∈ M.components, x V = algebraMap _ _ a := by
  -- On a component there is no pole, so `x V` is a constant `k V`, the value at each of its points.
  choose s mem red_eq using lift
  have regular (b : Branch W L) (hb : b.1 ∈ M.components) : b.2.1 (x b.1) ≤ 1 := by
    rw [← red_eq b b ⟨hb, rfl⟩]
    exact redValuation_le_one_of_mem_point (mem b)
  have constant (V) (hV : V ∈ M.components) : ∃ k, algebraMap (ResidueField W) _ k = x V :=
    IsIntegrallyClosedIn.algebraMap_eq_of_integral
      (isAlgebraic_iff_valuation_le_one.2 (regular ⟨V, ·⟩ hV)).isIntegral
  choose! k hk using constant
  have value {b c : Branch W L} (hc : c ∈ M.branchesAt (M.point b)) : k c.1 = b.value (s b) := by
    rw [value_eq_of_point_eq hc.2.symm (mem b), Branch.value, red_eq b c hc, ← hk _ hc.1,
      c.2.value_algebraMap]
  -- Components that meet have the same constant.
  obtain ⟨V, hV⟩ := M.components_nonempty
  have same {V'} : V' ∈ M.components → k V = k V' := by
    refine specialFibre_connected (fun b hb ↦ forall_of_forall_branchesAt fun c hc ↦ ?_) hV
    exact (value hc).trans (value ⟨hb, rfl⟩).symm
  exact ⟨k V, fun V' hV' ↦ by rw [same hV', hk V' hV']⟩

/-- For a place `Q`, the divisor `-Q` has no nonzero section on the special fibre: a regular
function on the special fibre that vanishes at the specialisation of `Q` is zero. -/
theorem Model.hasNoFibreSection_neg_single (M : Model W L) (Q : Place K L) :
    M.HasNoFibreSection (-.single Q 1) := fun x hx ↦ by
  -- As the special fibre is connected, the function is a constant `a`. It vanishes below `Q`.
  obtain ⟨a, constant⟩ : ∃ a : ResidueField W, ∀ V ∈ M.components, x V = algebraMap _ _ a :=
    exists_eq_const_of_locally_lifts fun b ↦ (hx _).imp fun _ ↦ .imp_left (·.mem_point (by simp))
  obtain ⟨b, hb, eq⟩ := M.exists_point_eq_sp Q
  have vanishes : b.2.1 (x b.1) < 1 := (hx _).valuation_lt_one hb eq.symm
  have value : a = 0 := by_contra fun ne ↦ vanishes.ne <| by
    rw [constant _ hb, Valuation.IsTrivialOn.eq_one _ ne]
  simpa only [value, map_zero] using constant

end Curve
