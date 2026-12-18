import Lib.Automorphic.FormRing.Generation
import Lib.Automorphic.Weight.FrameForm
import Lib.Optimal.ArithmeticQuotient.Hermitian
import Lib.Optimal.Complexity.Small

/-!
# Subvarieties of an arithmetic quotient under change of group

This file compares the Zariski topology of `Γ \ X`, for any arithmetic group `Γ`, with that of a
projective model for a subgroup `Λ` of finite index. Here `X` is the hermitian symmetric domain of
the datum `D`. The closed sets for `Γ` are the common zero sets in `X` of cusp forms, that is, of
automorphic forms of bounded Petersson norm (`boundedForms`). The model is given by forms `θ` for
`Λ` in which all cusp forms of suitable weights are locally rational (`GeneratesFormsLocally`).

The trace of a power of a cusp form is a cusp form for `Γ`. So the orbits of `Γ` in a closed set of
the model form a closed set for `Γ`, with a weight at most linear in the degree
(`GeneratesFormsLocally.cutOutInWeight_setOf`). Conversely the zero set of a cusp form is locally a
hypersurface section. This makes `Γ \ X` an open quotient of the model with finite fibres
(`GeneratesFormsLocally.isOpenQuotient`). Hence it has the dimension of `X`
(`IsArithmetic.isGreatest_chainLengths`), and each of its subvarieties lies in a least special
subvariety. This carries the Zilber–Pink theorem from a model to `Γ \ X`.

Reference: Baily, Borel, Compactification of arithmetic quotients of bounded symmetric domains,
1966, §10 (as in Milne, Shimura varieties and moduli, 2011, Thm 4.2).
-/

open MvPolynomial Set Zariski

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {Γ Λ : Subgroup D.aut} {γ : D.aut}
  {k δ : ℕ} {V : Set (Fin n → ℝ)} {y : Fin n → ℝ} {f : (Fin n → ℝ) → ℂ}

/-- The special sets for a group of matrices are those for the subgroup of `D.aut`. -/
theorem special_eq : D.IsSpecial (Γ.map D.aut.subtype) = D.IsSpecialSubvariety Γ := by
  ext
  simp only [IsSpecialSubvariety, orbit_eq_setOf]
  rfl

/-! ### Separation by cusp forms -/

variable (D Γ k V y) in
/-- Some bounded automorphic form of weight `k` for `Γ` separates `y` from `V`: it vanishes on `V`
and not at `y`. -/
def HasSeparatingForm : Prop := ∃ f ∈ D.boundedForms Γ k, EqOn f 0 V ∧ f y ≠ 0

/-- A set is the common zero set of forms on the frame bundle (`IsForm`)
whose weights satisfy `p` if and only if it lies in the domain and bounded
forms with such weights separate it from every other point of the domain. -/
theorem exists_eq_zeros_iff {p : ℕ → Prop} :
    (∃ T : Set _, (∀ g ∈ T, ∃ k, p k ∧ D.IsForm (Γ.map D.aut.subtype) k g) ∧
      V = {x ∈ D.domain | ∀ g ∈ T, ∀ B, D.frameBundle.IsFrame x B → g B = 0}) ↔
        V ⊆ D.domain ∧ ∀ y ∈ D.domain, y ∉ V → ∃ k, p k ∧ D.HasSeparatingForm Γ k V y := by
  rw [exists_equations_iff_forall_separating]
  refine and_congr_right fun subset => forall₃_congr fun y hy _ => ⟨?_, ?_⟩
  · -- Take the values at the standard frames.
    rintro ⟨g, ⟨k, hk, hg⟩, zero, ne⟩
    obtain ⟨f, hf, lifts⟩ := exists_mem_boundedForms_of_isForm hg
    exact ⟨k, hk, f, hf, fun x hx => (lifts.forall_eq_zero_iff (subset hx)).1 (zero x hx),
      (lifts.forall_eq_zero_iff hy).not.1 ne⟩
  · -- Lift the form to the frames.
    rintro ⟨k, hk, f, hf, zero, ne⟩
    obtain ⟨g, hg, lifts⟩ := exists_isForm_of_mem_boundedForms hf
    exact ⟨g, ⟨k, hk, hg⟩, fun x hx => (lifts.forall_eq_zero_iff (subset hx)).2 (zero hx),
      (lifts.forall_eq_zero_iff hy).not.2 ne⟩

/-- A set is closed for `Γ` if and only if it lies in the domain and bounded forms for `Γ` separate
it from every other point of the domain. -/
theorem closed_iff : D.IsZariskiClosed (Γ.map D.aut.subtype) V ↔
    V ⊆ D.domain ∧ ∀ y ∈ D.domain, y ∉ V → ∃ k, D.HasSeparatingForm Γ k V y := by
  simpa only [true_and] using! exists_eq_zeros_iff (p := fun _ => True)

/-- The zero set of a bounded form for `Γ` is a union of orbits. -/
theorem orbit_subset_zeros (hf : f ∈ D.boundedForms Γ k) (y) (hy : y ∈ {x ∈ D.domain | f x = 0}) :
    orbit Γ {y} ⊆ {x ∈ D.domain | f x = 0} := by
  rintro _ ⟨γ, hγ, _, rfl, rfl⟩
  exact ⟨act_mem_domain γ hy.1, by simp [hf.2.left.apply_act hγ hy.1, hy.2]⟩

/-- **The trace of a power.** Let `Λ` be arithmetic. If a bounded form of weight `k` for `Λ`
separates `y` from `V`, then a bounded form of weight at most `k * [Γ : Λ ∩ Γ]` for `Γ` separates it
from the orbits of `Γ` in `V`. -/
theorem HasSeparatingForm.of_finiteIndex (separates : D.HasSeparatingForm Λ k V y)
    [Λ.FiniteIndex] (hy : y ∈ D.domain) :
    ∃ m ≤ Λ.relIndex Γ, D.HasSeparatingForm Γ (k * m) {x | orbit Γ {x} ⊆ V} y := by
  -- Some power sum of the translates of `f` by representatives `t` is nonzero at `y`.
  obtain ⟨f, hf, zero, ne⟩ := separates
  obtain ⟨T, hT, one_mem, card_eq⟩ := Λ.exists_transversal Γ
  obtain ⟨m, m_pos, m_le, sum_ne⟩ :
      ∃ m : ℕ, 0 < m ∧ m ≤ T.card ∧ ∑ t ∈ T, D.slash k (D.realMatrix t) f y ^ m ≠ 0 :=
    Finset.exists_sum_pow_ne_zero ⟨1, one_mem, by simpa [slash_one hy]⟩
  -- It is the trace `F` of `f ^ m`, a bounded form for `Γ` that vanishes on these orbits.
  have power : f ^ m ∈ D.boundedForms Λ (k * m) := pow_mem_boundedForms hf m
  have form := sum_slash_mem_automorphicForms hT (boundedForms_le_automorphicForms power)
  set F := ∑ t ∈ T, D.slash (k * m) (D.realMatrix t) (f ^ m)
  have bounded : F ∈ D.boundedForms ⊥ (k * m) := sum_mem fun t _ =>
    slash_mem_boundedForms (boundedForms_anti bot_le power) t.1
  refine ⟨m, card_eq ▸ m_le, F, ⟨bounded.1, form.2, bounded.2.2⟩, fun x hx => ?_,
    by simpa [F, slash, div_pow, pow_mul] using sum_ne⟩
  exact (Finset.sum_apply ..).trans <| Finset.sum_eq_zero fun t _ =>
    slash_eq_zero ((pow_eq_zero_iff m_pos.ne').2 (zero (hx ⟨t, t.2, x, rfl, rfl⟩)))

section Orbits

variable (P : D.Model) (le : P.Γ ≤ Γ)
include le

/-- An orbit of `Γ` is a finite set of points in a model for a subgroup. -/
theorem Model.isUnionOf_orbit_singleton (y) (hy : y ∈ D.domain) :
    IsUnionOf P.toQuasiProjectiveModel.IsClosed (P.toQuasiProjectiveModel.dim · = 0)
      (orbit Γ {y}) := by
  -- The point `γ y` is the slice of the zero algebra through it, which has dimension `0`.
  refine P.toQuasiProjectiveModel.isNoetherian.isUnionOf_orbit le fun γ _ => ?_
  have mem : γ • y ∈ D.domain := act_mem_domain γ hy
  have normalised := isNormalisedSubalgebra_bot mem
  have point : γ • {y} = D.slice ⊥ (γ • y) := image_singleton.trans (slice_bot mem).symm
  obtain ⟨subvariety, dim_eq⟩ := P.isSubvariety_and_dim_orbit_slice normalised
  rw [point]
  exact ⟨subvariety, dim_eq.trans (normalised.sliceDim_eq_zero bot_le)⟩

/-- **A special set for `Γ` is a finite union of special sets for a subgroup.** Let `P` be a model
of `Λ \ X` with `Λ ≤ Γ`, and let `S` be special for `Λ`. The union `Γ S` of the `Γ`-translates of
`S` is closed in `P`. Its components are special for `Λ` and have no larger dimension than `S`. -/
theorem Model.isUnionOf_orbit_of_isSpecialSubvariety {S} (hS : D.IsSpecialSubvariety P.Γ S) :
    IsUnionOf P.toQuasiProjectiveModel.IsClosed (fun Y => D.IsSpecialSubvariety P.Γ Y ∧
      P.toQuasiProjectiveModel.dim Y ≤ P.toQuasiProjectiveModel.dim S) (orbit Γ S) := by
  -- The set `S` is the hull `Λ X_U` of one of its points `y`, where `U = mt y` and `X_U = X ∩ U_ℝ`.
  let G := P.specialGeometry
  obtain ⟨y, hy, rfl : S = orbit P.Γ (D.subdomain (D.mumfordTateAlgebra y))⟩ := G.exists_eq_hull hS
  replace hy : y ∈ D.domain := (G.isClosed_of_special hS).subset hy
  rw [orbit_orbit le]
  refine P.toQuasiProjectiveModel.isNoetherian.isUnionOf_orbit le fun γ _ => ?_
  -- The piece `Λ γ X_U` is the hull of `γ y`, and automorphisms keep the dimension of hulls.
  have special : G.Special (G.hull (γ • y)) := G.special_hull (act_mem_domain γ hy)
  rw [act_image_subdomain, ← mumfordTateAlgebra_act]
  exact ⟨G.isSubvariety _ special, special, (P.hullDim_smul γ hy).le⟩

end Orbits

/-! ### Degrees and weights -/

namespace GeneratesFormsLocally

variable {κ : Type} [Fintype κ] {θ : (Fin n → ℝ) → κ → ℂ} (hθ : D.GeneratesFormsLocally Λ k θ)

/-- The zero set of a cusp form is closed, and Krull's theorem holds for it. -/
theorem isHypersurface {j} (hf : f ∈ D.boundedForms Λ j) :
    IsHypersurface hθ.toModel.toQuasiProjectiveModel.IsClosed {x ∈ D.domain | f x = 0} := by
  -- Near a point `y` write `f ^ k = F(θ) / G(θ)`.
  refine QuasiProjectiveModel.isHypersurface (sep_subset ..) fun y hy => ?_
  obtain ⟨e, F, G, hF, hG, G_ne, eq : ∀ x ∈ D.domain, f x ^ k * eval (θ x) G = eval (θ x) F⟩ :=
    hθ.exists_mul_eval_eq j (f ^ k) (by simpa only [mul_comm] using pow_mem_boundedForms hf k) y hy
  refine ⟨F, G, _, _, hF, hG, G_ne, fun x (hx : x ∈ D.domain) => ?_⟩
  show eval (θ x) F = 0 ↔ _ ∨ eval (θ x) G = 0
  simp [← eq x hx, hx, hθ.pos.ne']

/-- **From degree to weight.** Let `V` be cut out in degree `δ` in forms `θ` of weight `k` for `Λ`.
Then the union of the orbits of `Γ` in `V` is cut out by forms for `Γ` of weight at most
`k * δ * [Γ : Λ ∩ Γ]`. -/
theorem cutOutInWeight_setOf (hV : hθ.toModel.toQuasiProjectiveModel.IsCutOut univ δ V) {ω}
    (hω : k * δ * Λ.relIndex Γ ≤ ω) :
    D.IsCutOutInWeight (Γ.map D.aut.subtype) ω {x | orbit Γ {x} ⊆ V} := by
  refine exists_eq_zeros_iff.2
    ⟨fun x hx => hV.isClosed.subset (hx (subset_orbit rfl)), fun y hy notMem => ?_⟩
  -- An equation `F` of `V` fails at a translate `γ y`. So does the trace `f` of a power of `F(θ)`.
  obtain ⟨_, ⟨γ, hγ, y, rfl, rfl⟩, off⟩ := not_subset.1 notMem
  have mem : γ • y ∈ D.domain := act_mem_domain γ hy
  obtain ⟨j, j_le, F, hF, -, zero, ne⟩ := (QuasiProjectiveModel.isCutOut_iff.1 hV).2 _ mem off
  have form : D.HasSeparatingForm Λ (j * k) V (γ • y) :=
    ⟨_, hF.eval_mem_graded hθ.mem_boundedForms, zero, ne⟩
  have := hθ.finiteIndex
  obtain ⟨m, m_le, f, hf, vanish, f_ne⟩ := form.of_finiteIndex mem
  -- The zeros of `f` form a union of orbits, so `y` is none.
  have invariant : f y ≠ 0 :=
    fun root => f_ne (orbit_subset_zeros hf y ⟨hy, root⟩ ⟨γ, hγ, y, rfl, rfl⟩).2
  exact ⟨_, by grw [j_le, m_le, mul_comm δ, hω], f, hf, vanish, invariant⟩

/-- **Change of group.** Let `θ` embed `Λ \ X` in projective space, with cusp forms locally rational
in `θ` (`GeneratesFormsLocally`), and let `Λ ≤ Γ`. Then `Γ \ X`, with the zero sets of cusp forms as
closed sets, is an open quotient of `Λ \ X`, with the Zariski topology of this embedding. The
quotient respects special subvarieties, and its fibres, the orbits of `Γ`, have dimension `0`. -/
theorem isOpenQuotient (le : Λ ≤ Γ) :
    IsOpenQuotient D.domain hθ.toModel.toQuasiProjectiveModel.IsClosed (D.IsSpecialSubvariety Λ)
      (D.IsZariskiClosed (Γ.map D.aut.subtype))
      (D.IsSpecial (Γ.map D.aut.subtype)) (orbit Γ {·}) 0 := by
  rw [special_eq]
  let P := hθ.toModel
  exact { P.toQuasiProjectiveModel.isNoetherian, P.specialGeometry.hasSpecialClosures with
    self_mem _ := subset_orbit rfl
    mem_symm := by
      -- The point `y` lies in the orbit of its translate `γ y`.
      rintro y _ ⟨γ, hγ, _, rfl, rfl⟩
      exact mem_orbit_of_smul_mem hγ rfl
    isUnionOf_fibre := P.isUnionOf_orbit_singleton le
    isClosed_setOf V hV := by
      -- A closed set `V` has a degree, so the orbits in it have a weight.
      obtain ⟨δ, cut⟩ := hV.exists_isCutOut
      obtain ⟨ℱ, forms, eq⟩ := hθ.cutOutInWeight_setOf cut le_rfl
      exact ⟨ℱ, fun g hg => (forms g hg).imp fun _ => And.right, eq⟩
    exists_isHypersurface hW := by
      obtain ⟨subset, separates⟩ := closed_iff.1 hW
      refine ⟨subset, fun y hy notMem => ?_⟩
      -- Take the zero set of a form `f` for `Γ` that separates `y`. It is a union of orbits.
      obtain ⟨j, f, hf, zero, ne⟩ := separates y hy notMem
      exact ⟨_, hθ.isHypersurface (boundedForms_anti le hf), orbit_subset_zeros hf,
        fun x hx => ⟨subset hx, zero hx⟩, fun mem => ne mem.2⟩
    of_special := by
      -- The set `Γ X_U` is the union `Γ S` of the orbits through `S = Λ X_U`.
      rintro _ ⟨U, hU, nonempty, rfl⟩
      let S := orbit Λ (D.subdomain U)
      have special : D.IsSpecialSubvariety Λ S := ⟨U, hU, nonempty, rfl⟩
      have union := P.isUnionOf_orbit_of_isSpecialSubvariety le special
      rw [show orbit Γ (D.subdomain U) = orbit Γ S from (orbit_orbit le).symm]
      exact ⟨union.mono fun _ => And.left, S, special, biUnion_orbit_singleton.symm⟩
    special_biUnion S hS _ _ _ _ _ := by
      -- If `S = Λ X_U`, the union `Γ S` of the orbits through `S` is `Γ X_U`.
      obtain ⟨-, components⟩ := P.isUnionOf_orbit_of_isSpecialSubvariety le hS
      obtain ⟨U, hU, nonempty, rfl⟩ := hS
      rw [biUnion_orbit_singleton]
      exact ⟨⟨U, hU, nonempty, orbit_orbit le⟩,
        P.toQuasiProjectiveModel.isNoetherian.dim_le_of_forall fun Y hY => (components Y hY).2⟩ }

end GeneratesFormsLocally

/-- **From weight to degree.** A set that is cut out by forms for `Γ` of weight at most `δ` is cut
out by polynomials of degree at most `2 δ + 1` in any model whose coordinates are generators
(`GeneratesForms`) for a subgroup of `Γ`. -/
theorem GeneratesForms.isCutOut_of_cutOutInWeight {P : D.Model} (hP : D.GeneratesForms P.Γ k P.θ)
    (le : P.Γ ≤ Γ) (hV : D.IsCutOutInWeight (Γ.map D.aut.subtype) δ V) :
    P.toQuasiProjectiveModel.IsCutOut univ (2 * δ + 1) V := by
  obtain ⟨subset, separates⟩ := exists_eq_zeros_iff.1 hV
  -- Let `f` separate `y` from `V`. So does the product `F` of `f ^ k` and a power of a boundary
  -- form.
  refine QuasiProjectiveModel.isCutOut_iff.2 ⟨subset, fun y hy notMem => ?_⟩
  obtain ⟨j, j_le, f, hf, zero, ne⟩ := separates y hy notMem
  obtain ⟨β, boundary, β_ne⟩ := hP.exists_isBoundaryForm y hy
  obtain ⟨F, hF, eq⟩ := hP.exists_pow_mul_eq_eval boundary j (f ^ k)
    (boundedForms_le_automorphicForms <|
      mul_comm j k ▸ pow_mem_boundedForms (boundedForms_anti le hf) k)
  have vanish (x) (hx : x ∈ V) : eval (P.θ x) F = 0 := by
    simp [← eq x (subset hx), zero hx, hP.pos.ne']
  have F_ne : eval (P.θ y) F ≠ 0 := by simp [← eq y hy, ne, β_ne]
  exact ⟨_, by omega, F, hF, subset_univ _, vanish, F_ne⟩

/-! ### Subvarieties of an arithmetic quotient -/

variable (Γ) in
/-- **A weak form of Baily–Borel.** An arithmetic quotient, with its closed sets and special
subvarieties, is an open quotient of some projective model, with fibres of dimension zero.
Classically, it is itself quasi-projective. -/
theorem exists_isOpenQuotient [Γ.FiniteIndex] : ∃ P : D.Model,
    IsOpenQuotient D.domain P.toQuasiProjectiveModel.IsClosed (D.IsSpecialSubvariety P.Γ)
      (D.IsZariskiClosed (Γ.map D.aut.subtype))
      (D.IsSpecial (Γ.map D.aut.subtype)) (orbit Γ {·}) 0 := by
  obtain ⟨_, generators⟩ := exists_generatesForms (inf_le_right (a := Γ))
  obtain ⟨_, _, generates⟩ := generators _ le_rfl
  have hθ := generates.generatesFormsLocally
  exact ⟨hθ.toModel, hθ.isOpenQuotient inf_le_left⟩

namespace IsArithmetic

variable {Γ : Subgroup (GL (Fin n) ℤ)} (arithmetic : D.IsArithmetic Γ)
include arithmetic

/-- An arithmetic group of matrices is a subgroup of finite index of the group `D.aut`. -/
theorem exists_eq_map : ∃ Γ₀ : Subgroup D.aut, Γ₀.map D.aut.subtype = Γ ∧ Γ₀.FiniteIndex ∧
    Γ₀.index = Γ.relIndex D.aut :=
  ⟨_, Subgroup.map_subgroupOf_eq_of_le arithmetic.le,
    ⟨arithmetic.isFiniteRelIndex.relIndex_ne_zero⟩, rfl⟩

/-- The elements of an arithmetic group that are congruent to `1` modulo `M ≥ 1` form an arithmetic
group, and the index grows by a factor of at most `M ^ n ^ 2`. -/
theorem exists_congruent {M : ℕ} (pos : 0 < M) :
    ∃ Λ : Subgroup (GL (Fin n) ℤ), (∀ γ, γ ∈ Λ ↔ γ ∈ Γ ∧ ∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) ∧
      D.IsArithmetic Λ ∧ Λ.relIndex D.aut ≤ Γ.relIndex D.aut * M ^ n ^ 2 := by
  let Λ := Γ ⊓ (Units.coeHom _).congruenceSubgroup M
  have eq : Λ.subgroupOf D.aut = Γ.subgroupOf D.aut ⊓ D.congruenceSubgroup M := rfl
  have := D.finiteIndex_congruenceSubgroup pos
  have : (Γ.subgroupOf D.aut).FiniteIndex := ⟨arithmetic.isFiniteRelIndex.relIndex_ne_zero⟩
  refine ⟨Λ, fun γ => and_congr_right' MonoidHom.mem_congruenceSubgroup_iff,
    ⟨inf_le_left.trans arithmetic.le, ⟨?_⟩⟩, ?_⟩
  · rw [Subgroup.relIndex, eq]
    exact Subgroup.FiniteIndex.index_ne_zero
  · rw [Subgroup.relIndex, eq]
    exact Subgroup.index_inf_le.trans
      (Nat.mul_le_mul_left _ (D.index_congruenceSubgroup_le_pow pos))

/-- An arithmetic quotient is a noetherian space of finite dimension. -/
theorem isNoetherian : IsNoetherian (D.IsZariskiClosed Γ) D.domain := by
  obtain ⟨Γ, rfl, _, -⟩ := arithmetic.exists_eq_map
  obtain ⟨P, quotient⟩ := exists_isOpenQuotient Γ
  exact quotient.isNoetherian

/-- Special sets are subvarieties, and every subvariety lies in a least special one. -/
theorem hasSpecialClosures : HasSpecialClosures (D.IsZariskiClosed Γ) (D.IsSpecial Γ) := by
  obtain ⟨Γ, rfl, _, -⟩ := arithmetic.exists_eq_map
  obtain ⟨P, quotient⟩ := exists_isOpenQuotient Γ
  exact quotient.hasSpecialClosures

/-- The points of an arithmetic quotient, the orbits, are subvarieties. -/
theorem isSubvariety_translates (hy : y ∈ D.domain) : D.IsSubvariety Γ (Γ.translates {y}) := by
  obtain ⟨Γ, rfl, _, -⟩ := arithmetic.exists_eq_map
  obtain ⟨P, quotient⟩ := exists_isOpenQuotient Γ
  simpa only [orbit_eq_setOf] using! quotient.isSubvariety_fibre hy

/-- The Krull dimension of the arithmetic quotient `Γ \ X` is the complex dimension of `X`. -/
theorem isGreatest_chainLengths :
    IsGreatest (chainLengths (D.IsZariskiClosed Γ) D.domain) D.dim := by
  -- In a projective model `P` for a subgroup of finite index the domain is the slice of the whole
  -- algebra, so it is a subvariety of dimension `D.dim`.
  obtain ⟨Γ, rfl, _, -⟩ := arithmetic.exists_eq_map
  obtain ⟨P, quotient⟩ := exists_isOpenQuotient Γ
  have invariant : orbit P.Γ D.domain = D.domain :=
    orbit_eq_self_iff.2 fun γ _ _ => act_mem_domain γ
  obtain ⟨irreducible, dim_eq⟩ :
      P.toQuasiProjectiveModel.IsSubvariety D.domain ∧
        P.toQuasiProjectiveModel.dim D.domain = D.dim := by
    simpa only [slice_top, invariant, sliceDim_top] using
      P.isSubvariety_and_dim_orbit_slice (isNormalisedSubalgebra_top base_mem_domain)
  simpa only [dim_eq] using! quotient.isGreatest_chainLengths_sub irreducible

end IsArithmetic

end HermitianDatum
