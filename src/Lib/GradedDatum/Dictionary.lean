import Definitions.Shimura.Mixed
import Lib.GradedDatum.Invariant

/-!
# Mixed Shimura data as graded Shimura data

This file translates the notions of `Definitions.Shimura.Mixed`, in which the Zilber–Pink conjecture
is stated, into those of `GradedShimuraDatum`, the mixed Shimura data used in the proof. A datum `D`
is a Lie lattice `P = P₀ ⊕ P₁ ⊕ P₂`, graded over `ℚ` by the eigenvalues of `ad w` for a rational
element `w`, with a rational subspace `u` of `P₂` and a Hodge cocharacter as base point. Forgetting
`u` and choosing as base a *pure point* `J ∈ P₀` below the base point, a point of the underlying
hermitian symmetric domain, gives a graded Shimura datum (`toGraded`).

The domains and arithmetic groups on the two sides agree, and the forms of `D` are the lifts to
frames of the automorphic forms of the graded datum (`exists_frameBundle`). The equations of `D` are
sums of forms whose Jacobi indices agree on `u`, so that `u_ℂ` acts on them by a character. A set
cut out by them is cut out for the graded datum (`isCutOutByForms_of_cutOutInWeight`). Conversely
they cut out the union of the sets `Γ (μ + u_ℂ)` that lie in a closed set of the graded datum
(`cutOutInWeight_setOf`). This carries the Zilber–Pink theorem from graded data to `Γ \ X / u_ℂ`.
-/

open Matrix Set

noncomputable section

namespace MixedShimuraDatum

open GradedShimuraDatum

variable {n : ℕ} (D : MixedShimuraDatum n) {J : Fin n → ℝ} {s δ : ℕ} {Y : Set (Fin n → ℂ)}

/-! ### The datum and its domain -/

/-- The graded parts are the parts of each degree for `w`. -/
theorem mem_gradedPart {R : Type} [Field R] {k : ℕ} {x : Fin n → R} :
    x ∈ D.gradedPart D.w R k ↔ x ∈ D.degreePart (fun i => (D.w i : R)) k := by
  rw [LieLattice.mem_degreePart, Int.cast_natCast]
  rfl

open Polynomial in
/-- The equation `A (A - 1) (A - 2) = 0` for `A = ad w` says that `w` is a grading with degrees
`0, 1, 2`. -/
theorem isGradingElement_w : D.IsGradingElement D.w (Icc 0 2) := by
  rw [LieLattice.isGradingElement_iff_aeval_eq_zero]
  simpa [show Finset.Icc (0 : ℤ) 2 = {0, 1, 2} from rfl, mul_assoc, map_ofNat] using! D.deg

/-- The definition `IsPure` is equivalent to `IsPurePoint`, which the proof uses. Both say that the
real element `J` of `P₀` is a point of a hermitian symmetric domain, that `2 ad J` is a polarised
complex structure on `P₁`, and that `J` centralises `P₂`. They differ only in the sign convention
for the definite form on `P₀`. -/
theorem isPure_iff_isPurePoint : D.IsPure J ↔ D.IsPurePoint (fun i => D.w i) J := by
  have hodgeForm_pos_iff (x : Fin n → ℝ) :
      0 < x ⬝ᵥ D.hodgeForm J *ᵥ x ↔ x ⬝ᵥ (D.killing ℝ * D.cartanInvolution J) *ᵥ x < 0 := by
    rw [LieLattice.hodgeForm, neg_mulVec, dotProduct_neg, neg_pos]
  simp only [GradedLieLattice.IsPure, mem_gradedPart, ← hodgeForm_pos_iff, forall_and,
    exists_and_left]
  exact ⟨fun ⟨mem, ⟨cube, pos⟩, ⟨square, polarisation⟩, central⟩ =>
    ⟨mem, cube, pos, square, polarisation, central⟩, fun hJ =>
      ⟨hJ.mem, ⟨hJ.cube_eq, hJ.hodgeForm_pos⟩, ⟨hJ.sq_eq, hJ.exists_polarisation⟩, hJ.ad_eq_zero⟩⟩

/-- The graded Shimura datum with the Lie lattice and the grading of `D`, and with base point a pure
point `J` of which the base point of `D` is a translate under `exp (P₁ ⊕ P₂)`. The subspace `u` is
forgotten. -/
@[instance_reducible]
def toGraded : GradedShimuraDatum n where
  toLieLattice := D.toLieLattice
  w := D.w
  base := D.base_mem.choose
  isGradingElement_w := D.isGradingElement_w
  ad_eq_zero := by simpa only [mem_gradedPart] using! D.cen
  base_mem :=
    have ⟨_, _, hJ, _⟩ := D.base_mem.choose_spec
    D.isPure_iff_isPurePoint.1 hJ

/-- The base point of `D` lies in the domain of the graded datum. -/
theorem mem_domain_toGraded : D.base ∈ D.toGraded.domain := by
  -- It comes from the base point by the automorphism `exp (ad v)`, `v ∈ P₁`, and the translation by
  -- some `s ∈ P₂`. Both preserve the domain.
  let G := D.toGraded
  obtain ⟨v, s, -, hv, hs, eq : D.base = G.point G.base v s⟩ := D.base_mem.choose_spec
  rw [D.mem_gradedPart] at hv hs
  have aut : G.IsRealAut (G.innerAut ℝ v) :=
    isRealAut_innerAut_of_mem_unipotentRadicalOf (LieLattice.mem_degrees_of_subset hv)
  have translate : D.base = (G.innerAut ℝ v).map Complex.ofReal *ᵥ G.basePoint + s := by
    simpa using! eq.trans (point_eq_mulVec_add G.base_mem hv hs (zero_mem _))
  exact mem_of_eq_of_mem translate (add_mem_domain (aut.mulVec_mem_domain basePoint_mem) hs)

/-- The subspace `u` lies in `P₂`. -/
theorem u_le_gradedPiece_two : D.u ≤ D.toGraded.gradedPiece ℚ 2 :=
  fun _ hx => D.mem_gradedPart.1 (D.low hx)

variable {D} in
/-- If `D` has size at most `s`, then so has its graded datum. -/
theorem SizeLE.toGraded (size : D.SizeLE s) : D.toGraded.SizeLE s :=
  ⟨size.toSizeLE, fun i => Size.mem_smallPolyRoots_of_num_den_le (size.w_le i)⟩

/-- The domain of `D` is the domain of the graded datum. -/
theorem domain_eq_toGraded : D.domain = D.toGraded.domain := by
  -- Both are the connected component of the base point of `D` in the same set.
  simp only [domain, GradedLieLattice.hodgeCocharacters, isPure_iff_isPurePoint, mem_gradedPart]
  exact (connectedComponentIn_eq D.mem_domain_toGraded).symm

/-- The complex dimension of the domain is that of the graded datum. -/
theorem dim_eq_toGraded : D.dim = D.toGraded.dim :=
  (dim_eq_sub_rank D.mem_domain_toGraded).symm

/-- The subdomain of a rational subspace `U` is its subdomain for the graded datum. -/
theorem subdomain_eq_toGraded (U : Submodule ℚ (Fin n → ℚ)) :
    D.subdomain U = D.toGraded.subdomain U := by
  rw [subdomain, domain_eq_toGraded]
  rfl

/-! ### Automorphisms and arithmetic groups -/

/-- The real automorphisms of `D` are those of the graded datum. -/
theorem isRealAut_iff {a : Matrix (Fin n) (Fin n) ℝ} : D.IsRealAut a ↔ D.toGraded.IsRealAut a := by
  rw [IsRealAut, domain_eq_toGraded, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det]
  simp only [mem_gradedPart]
  exact ⟨fun ⟨unit, endo, fixed, image⟩ => ⟨⟨unit, endo⟩, fixed, image⟩,
    fun ha => ⟨ha.isUnit, ha.isHom, ha.mulVec_eq, ha.image_eq⟩⟩

/-- The integral automorphisms of `D` are those of the graded datum. -/
theorem aut_eq_toGraded : D.aut = D.toGraded.aut :=
  Subgroup.ext fun _ => D.isRealAut_iff

variable {D} in
/-- An arithmetic group of matrices is a subgroup of finite index of the group `aut` of the graded
datum. -/
theorem IsArithmetic.exists_eq_map {Γ} (hΓ : D.IsArithmetic Γ) : ∃ Λ : Subgroup D.toGraded.aut,
    Λ.map (Subgroup.subtype _) = Γ ∧ Λ.FiniteIndex ∧ Λ.index = Γ.relIndex D.aut := by
  rw [← aut_eq_toGraded]
  exact ⟨_, Subgroup.map_subgroupOf_eq_of_le hΓ.le, ⟨hΓ.isFiniteRelIndex.relIndex_ne_zero⟩, rfl⟩

variable {Γ : Subgroup D.toGraded.aut}

/-- The group `Γ` as a group of integer matrices. -/
local notation "Γ'" => Γ.map (Subgroup.subtype _)

/-- The index of `Γ` as a group of matrices is its index in the group `aut` of the graded datum. -/
theorem relIndex_map : (Γ').relIndex D.aut = Γ.index := by
  rw [aut_eq_toGraded, Subgroup.relIndex, Subgroup.subgroupOf,
    Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _)]

/-- A subgroup of finite index of the group `aut` of the graded datum is arithmetic. -/
theorem isArithmetic_map [Γ.FiniteIndex] : D.IsArithmetic Γ' :=
  ⟨(Subgroup.map_subtype_le Γ).trans D.aut_eq_toGraded.ge,
    ⟨D.relIndex_map.trans_ne Subgroup.FiniteIndex.index_ne_zero⟩⟩

/-! ### Forms -/

/-- Let `f` be the lift to cotangent frames of a function `F` in weight `k`: `f B = F μ / det B ^ k`
for a frame `B` at `μ` (`IsHomogeneousLift`). Then `F ∣ γ = F` on the domain for all `γ ∈ Γ`, where
`F ∣ γ` is the translate in weight `k` (`slash`), if and only if `f (γᵀ B) = f B` for all frames `B`
and all matrices `γ` of `Γ` (`pull`, `Γ'`). The definition `IsForm` asks for the latter. -/
theorem forall_eqOn_slash_iff {k F f}
    (lifts : D.toGraded.frameBundle.IsHomogeneousLift k F f) :
    (∀ γ ∈ Γ, EqOn (slash k (toRealAut γ) F) F D.toGraded.domain) ↔
      ∀ γ ∈ Γ', ∀ μ B, D.toGraded.IsFrame μ B → f (pull (γ.1.map (↑)) B) = f B := by
  -- The lift of `F ∣ γ` is `f` after the pull-back along `γ⁻¹`, and `Γ` is closed under inverses.
  let G := D.toGraded
  have slash_iff (γ : G.aut) : EqOn (slash k (toRealAut γ) F) F G.domain ↔
      ∀ μ B, G.IsFrame μ B → f (pull (γ⁻¹.1.1.map (↑)) B) = f B :=
    (isHomogeneousLift_slash lifts (toRealAut γ)).eqOn_iff lifts
  constructor
  · rintro invariant _ ⟨γ, hγ, rfl⟩
    simpa using (slash_iff γ⁻¹).1 (invariant γ⁻¹ (inv_mem hγ))
  · intro invariant γ hγ
    exact (slash_iff γ).2 (invariant _ ⟨γ⁻¹, inv_mem hγ, rfl⟩)

variable (Γ) in
/-- **The two definitions of an automorphic form agree.** For the datum `D` a form
(`IsForm`) is a function `f` of the bases `B` of the cotangent spaces (`IsFrame`); for
`toGraded` it is a function `F` of the points `μ` of the domain (`IsAutomorphicForm`). These bases
are the frames of a bundle `E` on the domain, and the forms `f` are exactly the lifts `f B = F μ /
det B ^ k` of the forms `F`. The bundle is `frameBundle`, with its rank written as `D.dim`. -/
theorem exists_frameBundle : ∃ E : SubspaceFrameBundle (Fin n → ℂ) n D.dim,
    E.domain = D.toGraded.domain ∧ E.IsFrame = D.IsFrame ∧
    ∀ k χ f, D.IsForm Γ' k χ f ↔
      ∃ F, D.toGraded.IsAutomorphicForm Γ k χ F ∧ E.IsHomogeneousLift k F f := by
  -- The five fields of `IsForm` say that `f` is analytic, homogeneous, invariant, of
  -- index `χ` and bounded on orbits. Write them as a conjunction, so that the dimension, the domain
  -- and the automorphisms in them can be replaced by those of the graded datum `G`.
  let G := D.toGraded
  have fields {k χ f} : D.IsForm Γ' k χ f ↔ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨fun h => ⟨h.holo, h.wt, h.inv, h.index, h.bdd⟩, fun ⟨holo, wt, inv, index, bdd⟩ =>
      ⟨holo, wt, inv, index, bdd⟩⟩
  simp only [fields, isRealAut_iff D, mem_gradedPart]
  delta IsFrame FrameMatrix
  rw [dim_eq_toGraded D, domain_eq_toGraded D]
  refine ⟨G.frameBundle, rfl, rfl, fun k χ f => ⟨?mp, ?mpr⟩⟩
  case mp =>
    -- A homogeneous function of frames is the lift of its values `F` at the standard frames.
    rintro ⟨analytic : AnalyticOn ℂ f G.frameSet, homogeneous, invariant, translate, bounded⟩
    let F := f ∘ G.frameBundle.frame
    have lifts : G.frameBundle.IsHomogeneousLift k F f :=
      G.frameBundle.isHomogeneousLift_comp_frame homogeneous
    have index : G.HasJacobiIndex χ F := (hasJacobiIndex_iff lifts).2 translate
    refine ⟨F, ?_, lifts⟩
    exact {
      holomorphic := (analyticOn_iff_isHolomorphic lifts).1 analytic
      invariant := (forall_eqOn_slash_iff D lifts).2 invariant
      index
      growth := (growth_iff_bounded_on_orbits lifts index).2 bounded }
  case mpr =>
    -- Each of the five properties of the lift comes from one of `F`.
    rintro ⟨F, hF, lifts⟩
    exact ⟨(analyticOn_iff_isHolomorphic lifts).2 hF.holomorphic, lifts.homogeneous,
      (forall_eqOn_slash_iff D lifts).1 hF.invariant, (hasJacobiIndex_iff lifts).1 hF.index,
      (growth_iff_bounded_on_orbits lifts hF.index).1 hF.growth⟩

/-- A function lies in `equationsLE δ` if and only if it has the same zeros in the domain as an
eigenform of weight and indices at most `δ`. An eigenform is a sum of automorphic forms on which the
translations by the complex span of `u ⊆ P₂` act through one character `ψ`. -/
theorem mem_equationsLE_iff {F : (Fin n → ℂ) → ℂ} : F ∈ D.equationsLE Γ' δ ↔
    ∃ k ≤ δ, ∃ ψ, ∃ g ∈ D.toGraded.eigenforms Γ D.u k δ ψ,
      D.toGraded.zeros F = D.toGraded.zeros g := by
  -- The left side asks for a weight `k ≤ δ`, a finite set `I` of small indices that give one
  -- character, and lifts `h χ` of forms `f χ`, for `χ ∈ I`, whose sum has the zeros of `F` on all
  -- frames.
  let G := D.toGraded
  obtain ⟨E, domain_eq, frame_eq, form_iff⟩ := exists_frameBundle D Γ
  simp only [equationsLE, mem_ofPred, form_iff, ← frame_eq, ← characterOn_eq_iff]
  refine exists_congr fun k => and_congr_right fun _ => ⟨?mp, ?mpr⟩
  case mp =>
    -- The sum of the `f χ` is an eigenform.
    rintro ⟨I, h, terms, same_zeros : ∀ μ B, E.IsFrame μ B → (F μ = 0 ↔ ∑ χ ∈ I, h χ B = 0)⟩
    obtain ⟨ψ, ψ_eq⟩ : ∃ ψ, ∀ χ ∈ I, characterOn D.u χ = ψ :=
      (pairwise_eq_iff_exists_eq _ _).1 fun χ hχ χ' hχ' _ => (terms χ hχ).2.2 χ' hχ'
    have exists_form (χ) (hχ : χ ∈ I) :
        ∃ f, G.IsAutomorphicForm Γ k χ f ∧ E.IsHomogeneousLift k f (h χ) := (terms χ hχ).2.1
    choose! f form lifts using exists_form
    have eigenform : ∑ χ ∈ I, f χ ∈ G.eigenforms Γ D.u k δ ψ :=
      sum_mem fun χ hχ => mem_eigenforms (form χ hχ) (terms χ hχ).1 (ψ_eq χ hχ)
    refine ⟨ψ, _, eigenform, sep_ext_iff.2 fun μ hμ => ?_⟩
    -- Compare the zeros at the standard frame.
    have frame : E.IsFrame μ (E.frame μ) := E.isFrame_frame (domain_eq.ge hμ)
    calc F μ = 0 ↔ ∑ χ ∈ I, h χ (E.frame μ) = 0 := same_zeros μ _ frame
      _ ↔ (∑ χ ∈ I, f χ) μ = 0 := E.sum_eq_zero_iff_of_isHomogeneousLift lifts frame
  case mpr =>
    -- Write the eigenform as a sum of forms `f χ`, and lift them.
    rintro ⟨ψ, g, eigenform, zeros_eq⟩
    obtain ⟨I, f, rfl, terms⟩ := exists_sum_eq_of_mem_eigenforms eigenform
    choose h lifts using fun χ => E.exists_isHomogeneousLift k (f χ)
    refine ⟨I, h, fun χ hχ => ?term, fun μ B hB => ?zeros⟩
    case term =>
      obtain ⟨⟨small, ψ_eq⟩, form⟩ := terms χ hχ
      exact ⟨small, ⟨f χ, form, lifts χ⟩, fun χ' hχ' => by rw [ψ_eq, (terms χ' hχ').1.2]⟩
    case zeros =>
      calc F μ = 0 ↔ (∑ χ ∈ I, f χ) μ = 0 :=
          sep_ext_iff.1 zeros_eq μ (domain_eq.le (E.mem_domain hB))
        _ ↔ ∑ χ ∈ I, h χ B = 0 :=
          (E.sum_eq_zero_iff_of_isHomogeneousLift (fun χ _ => lifts χ) hB).symm

variable {D} in
/-- Every equation has bounded weight and indices. -/
theorem mem_equations_iff {Γ} {F : (Fin n → ℂ) → ℂ} :
    F ∈ D.equations Γ ↔ ∃ δ, F ∈ D.equationsLE Γ δ := by
  constructor
  · rintro ⟨k, I, f, hf, zero_iff⟩
    have sizes : ∀ᶠ δ in Filter.atTop, ∀ χ ∈ I, HeightAtMost δ χ :=
      I.eventually_all.2 fun _ _ => Filter.eventually_all.2 fun _ =>
        (Filter.eventually_ge_atTop _).and (Filter.eventually_ge_atTop _)
    obtain ⟨δ, hk, size⟩ := ((Filter.eventually_ge_atTop k).and sizes).exists
    exact ⟨δ, k, hk, I, f, fun χ hχ => ⟨size χ hχ, hf χ hχ⟩, zero_iff⟩
  · rintro ⟨δ, k, -, I, f, hf, zero_iff⟩
    exact ⟨k, I, f, fun χ hχ => (hf χ hχ).2, zero_iff⟩

/-! ### Closed sets -/

variable {D} in
theorem closed_of_cutOutInWeight {Γ} (hY : D.IsCutOutInWeight Γ δ Y) : D.IsZariskiClosed Γ Y :=
  hY.imp fun _ => .imp_left fun subset _ hF => mem_equations_iff.2 ⟨δ, subset hF⟩

/-- A set `Y` is the common zero set in the domain of members of a family `𝓕` if and only if it
lies in the domain and every other point of the domain is separated from `Y` by the zeros of a
member of `𝓕`. -/
theorem closed_iff_zeros {𝓕 : Set ((Fin n → ℂ) → ℂ)} :
    (∃ T ⊆ 𝓕, Y = {μ ∈ D.domain | ∀ F ∈ T, F μ = 0}) ↔
    Y ⊆ D.toGraded.domain ∧ ∀ μ ∈ D.toGraded.domain, μ ∉ Y →
      ∃ F ∈ 𝓕, Y ⊆ D.toGraded.zeros F ∧ μ ∉ D.toGraded.zeros F := by
  rw [domain_eq_toGraded D]
  refine exists_equations_iff_forall_separating.trans (and_congr_right fun subset => ?_)
  simp +contextual [zeros, subset_def, @subset _]

/-- A common zero set of equations of weight at most `δ` is a common zero set of sums of
automorphic forms of weight and indices at most `δ`. -/
theorem isCutOutByForms_of_cutOutInWeight (hY : D.IsCutOutInWeight Γ' δ Y) :
    D.toGraded.IsCutOutByForms Γ δ Y := by
  obtain ⟨subset, separates⟩ := (closed_iff_zeros D).1 hY
  refine ⟨subset, fun μ hμ notMem => ?_⟩
  obtain ⟨F, hF, zero, ne⟩ := separates μ hμ notMem
  obtain ⟨k, hk, ψ, g, hg, zeros_eq⟩ := (mem_equationsLE_iff D).1 hF
  rw [zeros_eq] at zero ne
  exact ⟨k, hk, g, eigenforms_le hg, fun ν hν => (zero hν).2, fun root => ne ⟨hμ, root⟩⟩

/-- Let `Y` be cut out in weight `δ` (`IsCutOutByForms`) for an arithmetic group `Γ₀` of index `m`.
Then the union of the sets `Γ (μ + u_ℂ)` in `Y` is cut out in weight `2 ^ (m δ)` by equations of `D`
(`IsCutOutInWeight`): sums of forms for `Γ` on which `u_ℂ` acts by one character. -/
theorem cutOutInWeight_setOf {Γ₀} (hY : D.toGraded.IsCutOutByForms Γ₀ δ Y)
    [Γ₀.FiniteIndex] {δ' : ℕ} (hδ : 2 ^ (Γ₀.index * δ) ≤ δ') :
    D.IsCutOutInWeight Γ' δ' {μ | Zariski.orbit Γ (coset D.u μ) ⊆ Y} := by
  refine (closed_iff_zeros D).2
    ⟨fun μ hμ => hY.subset (hμ (Zariski.subset_orbit (by simp [coset]))), fun μ hμ notMem => ?_⟩
  -- An eigenform `f` vanishes on this union and not at `μ`, and it is an equation of `D`.
  obtain ⟨k, hk, ψ, f, hf, separates⟩ :=
    hY.exists_mem_eigenforms (u_le_gradedPiece_two D) hδ hμ notMem
  exact ⟨f, (mem_equationsLE_iff D).2 ⟨k, hk, ψ, f, hf, rfl⟩, separates⟩

end MixedShimuraDatum
