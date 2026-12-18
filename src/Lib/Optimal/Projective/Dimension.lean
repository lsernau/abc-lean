import Lib.Optimal.Projective.CoordinateRing
import Lib.Field.Automorphism.GenericPoint
import Lib.Elimination.Size

/-!
# Equations and generic points of quasi-projective varieties

This file constructs Weil's generic points of a complex subvariety over a countable field. The
setting is a *model* `P : QuasiProjectiveModel A`: a set with homogeneous coordinates `P.coords`,
not necessarily injective, whose image is locally closed in complex projective space. A subvariety
is an irreducible Zariski closed subset; its *cone* consists of the nonzero multiples of the
coordinate vectors of its points. A set is *cut out in degree `δ` over `K`* (`IsCutOut`) if it is
the zero set of polynomials of degree at most `δ` with coefficients in `K ⊆ ℂ`.

For a countable subfield `K` of `ℂ`, every subvariety `W` has a *generic point*: a point with a
coordinate vector whose polynomial relations over `K` all hold on the cone of `W`
(`IsSubvariety.exists_isGenericPoint`). It is a zero of the prime ideal of `W` that avoids countably
many hypersurfaces. So it can be taken off countably many closed sets that do not contain `W`
(`IsSubvariety.exists_isGenericPoint_forall_subset`). The file also has basic facts on counts of
images and on equations. It serves the Ax–Schanuel theorem and the counts of optimal points.

Reference: Hartshorne, *Algebraic Geometry*, 1977; Weil, *Foundations of Algebraic Geometry*, 1946.
-/

open MvPolynomial Set

/-! ### Polynomials over a set of coefficients -/

namespace MvPolynomial

variable {κ : Type} {F : MvPolynomial κ ℂ} {δ δ' : ℕ}

/-- If `K` contains `0`, the condition on the nonzero coefficients is one on all coefficients. -/
theorem degreeLEOver_iff {K : Set ℂ} (zero : 0 ∈ K) :
    F.DegreeLEOver K δ ↔ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K := by
  grind [DegreeLEOver, mem_coeffs_iff]

/-- A complex polynomial has its coefficients in the subfield `K` if and only if it comes from a
polynomial over `K`. -/
theorem coeffs_subset_iff_mem_range (K : Subfield ℂ) :
    ↑F.coeffs ⊆ (K : Set ℂ) ↔ F ∈ (map (algebraMap K ℂ)).range := by
  simpa [Subfield.algebraMap_ofSubfield] using
    (mem_range_map_iff_coeffs_subset (f := algebraMap K ℂ)).symm

namespace DegreeLEOver

theorem mono {K K' : Set ℂ} (hF : F.DegreeLEOver K δ) (hK : K ⊆ K') (hδ : δ ≤ δ') :
    F.DegreeLEOver K' δ' :=
  ⟨hF.1.trans hδ, hF.2.trans hK⟩

end DegreeLEOver

end MvPolynomial

/-- Specialisation over a subfield `K` of `ℂ`, read on complex polynomials with coefficients in
`K`. -/
theorem specializesOver_iff_coeffs_subset {κ : Type} {K : Subfield ℂ} {x y : κ → ℂ} :
    SpecializesOver K x y ↔
      ∀ F : MvPolynomial κ ℂ, ↑F.coeffs ⊆ (K : Set ℂ) → eval x F = 0 → eval y F = 0 := by
  simp [SpecializesOver, coeffs_subset_iff_mem_range, aeval_def]

namespace QuasiProjectiveModel

variable {A : Type} {P : QuasiProjectiveModel A} {V W Z : Set A} {p q : A} {δ m ω : ℕ}

/-! ### Counting images -/

theorem imageCount_mono (subset : V ⊆ W) :
    P.imageCount V ≤ P.imageCount W := encard_le_encard (image_mono subset)

/-- If every point of `V` has the same image in projective space as a point of `W`, and the finite
subsets of `W` have at most `ω` elements, then the image of `V` has at most `ω` points. -/
theorem imageCount_le_of_forall_card_le
    (cover : ∀ p ∈ V, ∃ q ∈ W, Proportional (P.coords p) (P.coords q))
    (card_le : ∀ T : Finset A, ↑T ⊆ W → T.card ≤ ω) : P.imageCount V ≤ ω := by
  -- The set `W` has at most `ω` elements, so at most `ω` images.
  have few : W.encard ≤ ω :=
    Cardinal.toENat_le_natCast.2 (Cardinal.mk_le_iff_forall_finset_subset_card_le.2 card_le)
  grw [← few, ← encard_image_le (ℂ ∙ P.coords ·)]
  -- The image of a point of `V` is one of them.
  refine encard_le_encard (image_subset_iff.2 fun p hp => ?_)
  obtain ⟨q, hq, same⟩ := cover p hp
  exact ⟨q, hq, proportional_iff_span_eq.1 same.symm⟩

variable (P) in
/-- The cone over the model does not contain zero. -/
theorem zero_notMem_cone : 0 ∉ P.cone P.carrier :=
  fun ⟨p, hp, above⟩ => above.ne_zero (P.ne_zero p hp) rfl

/-! ### Closed sets and their equations -/

section CutOut

variable {K : Set ℂ}

theorem IsCutOut.isClosed (hV : P.IsCutOut K δ V) : P.IsClosed V := hV.imp fun _ => And.right

theorem IsCutOut.mono {K' : Set ℂ} {δ' : ℕ} (hV : P.IsCutOut K δ V) (hK : K ⊆ K') (hδ : δ ≤ δ') :
    P.IsCutOut K' δ' V :=
  hV.imp fun _ h => ⟨fun F hF => (h.1 F hF).mono hK hδ, h.2⟩

theorem IsCutOut.inter (hV : P.IsCutOut K δ V) (hW : P.IsCutOut K δ W) :
    P.IsCutOut K δ (V ∩ W) := by
  obtain ⟨𝒢, h𝒢, rfl⟩ := hV
  obtain ⟨ℋ, hℋ, rfl⟩ := hW
  exact ⟨𝒢 ∪ ℋ, fun F hF => hF.elim (h𝒢 F) (hℋ F), by grind [zeroSet]⟩

variable (P) in
/-- The equations of `V` of degree at most `δ` with coefficients in `K`. -/
abbrev equations (K : Set ℂ) (δ : ℕ) (V : Set A) : Set (MvPolynomial P.κ ℂ) :=
  {F ∈ P.ideal V | F.DegreeLEOver K δ}

/-- A subset `V` of the model is cut out in degree `δ` over `K` if it contains every point of the
model that satisfies all equations of `V` of degree at most `δ` with coefficients in `K`. -/
theorem isCutOut_of_forall_eval_eq_zero_imp_mem (subset : V ⊆ P.carrier)
    (mem : ∀ p ∈ P.carrier, (∀ F ∈ P.equations K δ V, eval (P.coords p) F = 0) → p ∈ V) :
    P.IsCutOut K δ V := by
  refine ⟨P.equations K δ V, fun _ => And.right, ?_⟩
  refine (subset_zeroSet_iff.2 ⟨subset, fun _ => And.left⟩).antisymm fun p ⟨hp, zero⟩ => ?_
  exact mem p hp fun F hF => eval_eq_zero_of_mem_ideal (zero F hF) rfl

/-- A set `V` is cut out in degree `δ` over `K` if and only if it lies in the model, and forms of
degree at most `δ` with coefficients in `K` separate it from every other point. -/
theorem isCutOut_iff : P.IsCutOut K δ V ↔ V ⊆ P.carrier ∧ ∀ p ∈ P.carrier, p ∉ V →
    ∃ k ≤ δ, ∃ F, IsHomogeneous F k ∧ ↑F.coeffs ⊆ K ∧
      (∀ q ∈ V, eval (P.coords q) F = 0) ∧ eval (P.coords p) F ≠ 0 := by
  constructor
  · -- Take a homogeneous component of an equation `F` that fails at `p`.
    rintro ⟨𝒢, bound, rfl⟩
    refine ⟨sep_subset .., fun p hp notMem => ?_⟩
    obtain ⟨F, hF, k, mem, ne⟩ := exists_homogeneousComponent hp notMem
    obtain ⟨degree_le, coeff_mem⟩ := bound F hF
    have le : k ≤ δ :=
      not_lt.1 fun lt => ne (by simp [homogeneousComponent_eq_zero k F (degree_le.trans_lt lt)])
    have coeffs : (homogeneousComponent k F).coeffs ⊆ F.coeffs := by
      grind [mem_coeffs_iff, coeff_homogeneousComponent]
    exact ⟨k, le, _, homogeneousComponent_isHomogeneous k F, .trans coeffs coeff_mem,
      fun _ => eval_eq_zero_of_mem_ideal mem, ne⟩
  · rintro ⟨subset, separate⟩
    refine isCutOut_of_forall_eval_eq_zero_imp_mem subset fun p hp zero => by_contra fun off => ?_
    obtain ⟨k, le, F, form, coeffs, vanish, ne⟩ := separate p hp off
    exact ne (zero F
      ⟨form.mem_vanishingIdeal_coneOver_iff.2 vanish, form.totalDegree_le.trans le, coeffs⟩)

/-- Let `V` be cut out in degree `δ` over `K`. A point lies in `V` if one of its coordinate
vectors satisfies all equations of `V` of degree at most `δ` with coefficients in `K`. -/
theorem IsCutOut.mem_of_forall_eval_eq_zero (hV : P.IsCutOut K δ V) (hp : p ∈ P.carrier)
    {x : P.κ → ℂ} (above : Proportional (P.coords p) x)
    (zero : ∀ F ∈ P.equations K δ V, eval x F = 0) :
    p ∈ V := by
  by_contra notMem
  obtain ⟨k, le, F, form, coeffs, vanish, ne⟩ := (isCutOut_iff.1 hV).2 p hp notMem
  exact ne <| (above.eval_eq_zero_iff form).2 <| zero F
    ⟨form.mem_vanishingIdeal_coneOver_iff.2 vanish, form.totalDegree_le.trans le, coeffs⟩

/-- Let `V` be cut out in degree `δ` over `K`. The cone over `V` consists of the vectors of the cone
of the model that satisfy all equations of `V` of degree at most `δ` with coefficients in `K`. -/
theorem IsCutOut.cone_eq (hV : P.IsCutOut K δ V) :
    P.cone V = {x ∈ P.cone P.carrier | ∀ F ∈ P.equations K δ V, eval x F = 0} := by
  apply subset_antisymm
  · exact fun x hx => ⟨coneOver_mono hV.isClosed.subset hx, fun F hF => hF.1 x hx⟩
  · rintro x ⟨⟨p, hp, above⟩, zero⟩
    exact ⟨p, hV.mem_of_forall_eval_eq_zero hp above zero, above⟩

/-- The model is cut out by no equation. -/
theorem isCutOut_carrier : P.IsCutOut K δ P.carrier := ⟨∅, nofun, by simp [zeroSet]⟩

/-- The empty set is cut out by the constant `1`. -/
theorem isCutOut_empty (one : 1 ∈ K) : P.IsCutOut K δ ∅ :=
  ⟨{1}, by simpa [DegreeLEOver, coeffs_one_of_nontrivial], zeroSet_one.symm⟩

/-- The zero set of polynomials with coefficients in `K` is cut out in some degree over a finite
subset of `K`, since finitely many of them suffice by Hilbert's basis theorem. -/
theorem exists_isCutOut_zeroSet {𝒢 : Set (MvPolynomial P.κ ℂ)}
    (coeff_mem : ∀ F ∈ 𝒢, ↑F.coeffs ⊆ K) :
    ∃ δ, ∃ T : Finset ℂ, ↑T ⊆ K ∧ P.IsCutOut T δ (P.zeroSet 𝒢) := by
  -- Take the coefficients of a finite subset `ℱ` that spans the same ideal, so has the same zeros.
  classical
  obtain ⟨ℱ, subset, span_eq : Ideal.span 𝒢 = Ideal.span ℱ⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset 𝒢).mp (IsNoetherian.noetherian (Ideal.span 𝒢))
  refine ⟨ℱ.sup totalDegree,
    ℱ.biUnion coeffs, by simpa using fun F hF => coeff_mem F (subset hF), ℱ,
    fun F hF => ⟨Finset.le_sup hF, Finset.subset_biUnion_of_mem coeffs hF⟩, ?_⟩
  rw [zeroSet_eq, span_eq, zeroSet_eq]

end CutOut

/-- A closed set is cut out in some degree. -/
theorem IsClosed.exists_isCutOut (hV : P.IsClosed V) : ∃ δ, P.IsCutOut univ δ V := by
  obtain ⟨𝒢, rfl⟩ := hV
  obtain ⟨δ, T, subset, cut⟩ := P.exists_isCutOut_zeroSet (𝒢 := 𝒢) fun _ _ => subset_univ _
  exact ⟨δ, cut.mono subset le_rfl⟩

/-- **Preimages under linear maps keep the degree.** Let `f` map the model `Q` to `P`, and let
linear forms `ℓ` in the coordinates of `Q` refine the coordinates of the image points
(`RefinesCoords`). If `V` is cut out in degree `δ`, with any complex coefficients, so is its
preimage. -/
theorem IsCutOut.preimage {B ι : Type} {Q : QuasiProjectiveModel B} {f : B → A}
    (ℓ : (Q.κ → ℂ) →ₗ[ℂ] ι → ℂ) (maps : MapsTo f Q.carrier P.carrier)
    (refines : RefinesCoords Q.carrier (fun q => ℓ (Q.coords q)) fun q => P.coords (f q))
    (hV : P.IsCutOut univ δ V) : Q.IsCutOut univ δ (Q.carrier ∩ f ⁻¹' V) := by
  -- Substitute the linear forms `j` into a form `F` that vanishes on `V` and not at `f q`.
  classical
  refine isCutOut_iff.2 ⟨inter_subset_left, fun q hq notMem => ?_⟩
  obtain ⟨j, ne, multiple⟩ := refines q hq
  obtain ⟨k, le, F, form, -, vanish, off⟩ := (isCutOut_iff.1 hV).2 _ (maps hq) (notMem ⟨hq, ·⟩)
  let F' : MvPolynomial Q.κ ℂ := aeval (ℓ.toMatrix'.toMvPolynomial ∘ j) F
  have form' : F'.IsHomogeneous (1 * k) :=
    form.aeval _ fun _ => Matrix.toMvPolynomial_isHomogeneous ..
  have value (y) : eval y F' = eval (ℓ y ∘ j) F := by
    rw [eval_aeval_eq_aeval_eval]
    simp [Matrix.toMvPolynomial_eval_eq_apply, Function.comp_def]
  -- The form `F'` vanishes on the preimage, and not at `q`.
  refine ⟨_, by omega, F', form', subset_univ _, fun w ⟨hw, mem⟩ => ?_, ?_⟩
  · obtain ⟨t, eq⟩ := Submodule.mem_span_singleton.1 (multiple w hw)
    simp [value, ← eq, form.eval_smul, vanish _ mem]
  · rwa [value, Ne, ← (Proportional.of_mem_span (multiple q hq) ne).eval_eq_zero_iff form]

/-! ### Generic points -/

variable {K : Subfield ℂ} {x : P.κ → ℂ}

variable (P) in
/-- The point `p`, with the coordinate vector `x`, is a generic point of the subvariety `W` over
`K`, in Weil's sense: every polynomial over `K` that vanishes at `x` vanishes on the cone of `W`.
The subvariety need not be defined over `K`. -/
structure IsGenericPoint (K : Subfield ℂ) (W : Set A) (p : A) (x : P.κ → ℂ) : Prop where
  isSubvariety : P.IsSubvariety W
  mem : p ∈ W
  /-- The vector `x` is a nonzero multiple of the homogeneous coordinates of `p`. -/
  above : Proportional (P.coords p) x
  /-- Every polynomial over `K` that vanishes at `x` vanishes on the cone of `W`. -/
  specializes : ∀ y ∈ P.cone W, SpecializesOver K x y

theorem IsGenericPoint.mem_carrier (generic : P.IsGenericPoint K W p x) : p ∈ P.carrier :=
  generic.isSubvariety.isClosed.subset generic.mem

/-- A generic point over an extension of `K` is generic over `K`. -/
theorem IsGenericPoint.restrictScalars {L : IntermediateField K ℂ}
    (generic : P.IsGenericPoint L.toSubfield W p x) : P.IsGenericPoint K W p x :=
  { generic with specializes y hy := .restrictScalars (R := L) K (generic.specializes y hy) }

/-- The zero set of equations over `K` of a generic point contains the subvariety. -/
theorem IsGenericPoint.subset_zeroSet (generic : P.IsGenericPoint K W p x) {𝒢}
    (equations : ∀ F ∈ 𝒢, ↑F.coeffs ⊆ (K : Set ℂ) ∧ eval x F = 0) : W ⊆ P.zeroSet 𝒢 :=
  subset_zeroSet_iff.2 ⟨generic.isSubvariety.isClosed.subset, fun F hF y hy =>
    (equations F hF).elim (specializesOver_iff_coeffs_subset.1 (generic.specializes y hy) F)⟩

/-- A set that is cut out over `K` and contains a generic point of `W` over `K` contains `W`. -/
theorem IsGenericPoint.subset_of_isCutOut_of_mem (generic : P.IsGenericPoint K W p x)
    (hV : P.IsCutOut K δ V) (hp : p ∈ V) : W ⊆ V := by
  obtain ⟨𝒢, bound, rfl⟩ := hV
  exact generic.subset_zeroSet
    fun F hF => ⟨(bound F hF).2, mem_ideal_zeroSet hF x ⟨p, hp, generic.above⟩⟩

/-- **Existence of generic points.** A subvariety `W` has a generic point over each countable
subfield of `ℂ`, off each member of a given countable family of closed sets that does not contain
`W`. -/
theorem IsSubvariety.exists_isGenericPoint_forall_subset (hW : P.IsSubvariety W) (K : Subfield ℂ)
    [Countable K] {𝒮 : Set (Set A)} (countable : 𝒮.Countable) (closed : ∀ S ∈ 𝒮, P.IsClosed S) :
    ∃ p x, P.IsGenericPoint K W p x ∧ ∀ S ∈ 𝒮, p ∈ S → W ⊆ S := by
  -- Such a member `S` has an equation `F S` outside the ideal of `W`.
  have equation (S) (hS : S ∈ 𝒮) (proper : ¬W ⊆ S) : ∃ F ∈ P.ideal S, F ∉ P.ideal W :=
    not_subset.1 (mt (IsClosed.ideal_le_iff hW.isClosed (closed S hS)).1 proper)
  choose! F mem outside using equation
  -- Take a vector `x` of the cone with no other equation among these and those over `K`.
  obtain ⟨x, ⟨p, hp, above⟩, generic⟩ : ∃ x ∈ P.cone W,
      ∀ G ∈ range (map (algebraMap K ℂ)) ∪ F '' 𝒮, eval x G = 0 → G ∈ P.ideal W :=
    hW.exists_mem_cone_forall_mem ((countable_range _).union (countable.image F))
  have specializes (y) (hy : y ∈ P.cone W) : SpecializesOver K x y := fun G => by
    simpa [aeval_def] using fun zero => generic (G.map (algebraMap K ℂ)) (by simp) zero y hy
  refine ⟨p, x, ⟨hW, hp, above, specializes⟩, fun S hS in_S => by_contra fun proper => ?_⟩
  exact outside S hS proper (generic _ (by grind) (mem S hS proper x ⟨p, in_S, above⟩))

/-- Every subvariety has a generic point over each countable subfield of `ℂ`. -/
theorem IsSubvariety.exists_isGenericPoint (hW : P.IsSubvariety W) (K : Subfield ℂ) [Countable K] :
    ∃ p x, P.IsGenericPoint K W p x := by
  simpa using hW.exists_isGenericPoint_forall_subset K countable_empty nofun

end QuasiProjectiveModel
