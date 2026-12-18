import Lib.Curve.PlaneModel.Monic
import Lib.StableReduction.Defs

/-!
# The model of a curve defined by a function

This file constructs the normalisation of `ℙ¹_W` in `L` along a transcendental function `f`, where
`L / K` is a function field in one variable and `W` is a valuation ring of `K`. The Gauss points of
`f` are the extensions to `L` of the Gauss valuation of `K(f)`. They are constant reductions:
valuation rings over `W` with transcendental residue extension.

The Gauss points are finite in number and are the components of the special fibre of a model
(`exists_model_isNormalizationAlong`). A `W`-subalgebra of `L` that contains `f`, is integrally
closed in `L` and is dominated by one of them is equal to it (`IsGauss.coe_eq_ring`).
`Models.LocalRing`, `Charts.Adjoint` and `CanonicalNorm.Disc` build on these results.

Reference: Green, Recent results in the theory of constant reductions, JTNB 1991, 7.1.
-/

open IsLocalRing Module FunctionField IntermediateField Polynomial

noncomputable section

namespace Curve

variable {K L : Type*} [Field K] {W : ValuationSubring K} [Field L] [Algebra K L] {f x : L}

/-! ### The model of a function -/

/-- **The fundamental inequality** in degrees, for algebraically closed `K`. The degrees of the
residues of `f` at finitely many Gauss points of `f` add up to at most the degree of `f`, the degree
of a function being that of its divisor of poles. -/
theorem sum_deg_poles_red_le [IsFunctionField K L] [IsAlgClosed K]
    {S : Finset (ConstantReduction W L)} (hf : Transcendental K f) (gauss : ∀ V ∈ S, V.IsGauss f) :
    ∑ V ∈ S, (poles (ResidueField W) (V.red f)).deg ≤ (poles K f).deg := by
  -- These are the degrees of the field extensions defined by `f` and its residues.
  simp only [deg_poles_eq_finrank]
  exact_mod_cast sum_le_finrank hf gauss fun _ _ ↦ Cardinal.natCast_toNat_le _

/-- A function has only finitely many Gauss points. -/
theorem finite_setOf_isGauss [IsFunctionField K L] (f : L) :
    {V : ConstantReduction W L | V.IsGauss f}.Finite := by
  -- Each residue degree is at least one, so `[L : K(f)] + 1` Gauss points would be too many.
  by_contra! infinite
  obtain ⟨V, hV : V.IsGauss f⟩ := infinite.nonempty
  obtain ⟨S, hS, card_eq⟩ := infinite.exists_subset_card_eq (finrank K⟮f⟯ L + 1)
  simpa [card_eq] using sum_le_finrank hV.transcendental hS (n := fun _ ↦ 1)
    (by simp [Cardinal.one_le_iff_pos, rank_pos])

variable (W) in
/-- A transcendental function has at least one Gauss point. -/
theorem exists_isGauss (hf : Transcendental K f) : ∃ V : ConstantReduction W L, V.IsGauss f :=
  have ⟨O, _, extension⟩ := exists_liesOver_iff W hf
  O.exists_liesOver.elim fun U hU ↦ ((extension U).1 hU).imp fun _ ↦ And.left

/-- If `x` is integral at all Gauss points of `f`, then an irreducible equation `G(f, x) = 0` that
is monic in `x` has its coefficients in `W`. -/
theorem IsIrreducibleEquation.mem_lifts {G}
    (hG : IsIrreducibleEquation (Bivariate.equivMvPolynomial K G) f x) (monic : G.Monic)
    (hx : ∀ V : ConstantReduction W L, V.IsGauss f → x ∈ V.ring) :
    G ∈ lifts (mapRingHom (algebraMap W K)) := by
  -- Over `K(f)` the equation is the minimal polynomial of `x`, whose coefficients lie in the Gauss
  -- valuation ring `O`.
  obtain ⟨O, coefficients, extension⟩ := exists_liesOver_iff W hG.transcendental
  have mem : ∀ i, (minpoly K⟮f⟯ x).coeff i ∈ O :=
    (O.forall_coeff_minpoly_mem_iff hG.isIntegral).2 (by simpa [extension])
  exact (lifts_iff_coeff_lifts G).2 fun i ↦
    coefficients _ (by simpa [← hG.map_eq_minpoly monic] using mem i)

/-- A valuation ring over `W` that contains `f` contains the integral closure of `W[f]`. -/
theorem _root_.ValuationSubring.LiesOver.integralOver_subset {U : ValuationSubring L}
    (hU : U.LiesOver W) (hf : f ∈ U) : (integralOver W {f} : Set L) ⊆ U :=
  U.integralOver_subset hU.algebraMap_mem (Set.singleton_subset_iff.2 hf)

/-- Let the Gauss point `V` of `f` dominate a `W`-algebra `R` that contains `f` and is integrally
closed in `L`. Then `R` is the valuation ring of `V`. -/
theorem ConstantReduction.IsGauss.coe_eq_ring [IsFunctionField K L] {V : ConstantReduction W L}
    (hV : V.IsGauss f) {R : Subalgebra W L} [IsIntegrallyClosedIn R L]
    (dominates : Dominates V.ring R) (mem : f ∈ R) : (R : Set L) = V.ring := by
  have basis := hV.transcendental.isTranscendenceBasis Unit (IsFunctionField.trdeg_eq K L)
  exact dominates.coe_eq_of_isGaussFamily (fun c hc ↦ R.algebraMap_mem ⟨c, V.liesOver.le hc⟩)
    (fun _ ↦ mem) hV.isGaussFamily basis.isAlgebraic_field.isAlgebraic

/-! ### Discs -/

/-- The function `(x - a) / ρ`, which maps the disc of centre `a` and radius `|ρ|` in the `x`-line
onto the unit disc. Its Gauss points are the extensions to `L` of the Gauss norm of this disc. -/
def discCoordinate (x : L) (a ρ : K) : L := (x - algebraMap K L a) / algebraMap K L ρ

section Disc

variable {a ρ : K} {V : ConstantReduction W L}

theorem transcendental_discCoordinate (hx : Transcendental K x) (hρ : ρ ≠ 0) :
    Transcendental K (discCoordinate x a ρ) := fun algebraic ↦ hx <| by
  simpa [discCoordinate, hρ] using
    (algebraic.mul (isAlgebraic_algebraMap ρ)).add (isAlgebraic_algebraMap a)

theorem ConstantReduction.IsGauss.radius_ne_zero (hV : V.IsGauss (discCoordinate x a ρ)) : ρ ≠ 0 :=
  fun zero ↦ by simpa [discCoordinate, zero] using hV.isUnitIn.ne_zero

end Disc

/-! ### Models -/

namespace Model

variable {M : Model W L}

variable (W) in
/-- The normalisation of `ℙ¹_W` in `L` along a transcendental function `f` is a model: its
components are the Gauss points of `f`. -/
theorem _root_.Curve.exists_model_isNormalizationAlong [IsFunctionField K L]
    (hf : Transcendental K f) : ∃ M : Model W L, M.IsNormalizationAlong f :=
  ⟨{ components := (finite_setOf_isGauss f).toFinset
     components_nonempty := by simpa using! exists_isGauss W hf
     exists_mem_components_iff := ⟨f, by simp⟩ }, ⟨by simp⟩⟩

variable (M) in
/-- Every model is the normalisation of `ℙ¹_W` along some function. -/
theorem exists_isNormalizationAlong : ∃ f, M.IsNormalizationAlong f :=
  M.exists_mem_components_iff.imp fun _ hf ↦ ⟨hf _⟩

theorem IsNormalizationAlong.transcendental (hf : M.IsNormalizationAlong f) : Transcendental K f :=
  M.components_nonempty.elim fun _ hV ↦ (hf.mem_components_iff.1 hV).transcendental

theorem _root_.Curve.ConstantReduction.exists_model_mem_components [IsFunctionField K L]
    (V : ConstantReduction W L) : ∃ M : Model W L, V ∈ M.components :=
  have ⟨_, hf⟩ := V.exists_isGauss
  have ⟨M, cut⟩ := exists_model_isNormalizationAlong W hf.transcendental
  ⟨M, cut.mem_components_iff.2 hf⟩

theorem IsNormalizationAlong.inv (hf : M.IsNormalizationAlong f) : M.IsNormalizationAlong f⁻¹ :=
  ⟨hf.mem_components_iff.trans ConstantReduction.isGauss_inv.symm⟩

theorem IsNormalizationAlong.sub_algebraMap (hf : M.IsNormalizationAlong f) (a : W) :
    M.IsNormalizationAlong (f - algebraMap W L a) :=
  ⟨hf.mem_components_iff.trans
    ⟨(·.sub_algebraMap a), fun gauss ↦ by simpa using gauss.sub_algebraMap (-a)⟩⟩

theorem mem_sections {D : Divisor K L} :
    x ∈ M.sections D ↔ x ∈ D.sections ∧ ∀ V ∈ M.components, x ∈ V.ring := by
  simp [sections]

/-- For algebraically closed `K`, an integral member of `L(D)` is a local section of `D` at every
point. -/
theorem isLocalSection_of_mem_sections [IsAlgClosed K] [IsFunctionField K L] {D : Divisor K L}
    (hx : x ∈ M.sections D) (p : Subalgebra W L) : M.IsLocalSection D p x :=
  ⟨fun _ hb ↦ (mem_sections.1 hx).2 _ hb.1, fun Q _ ↦ (mem_sections.1 hx).1 Q⟩

/-- For algebraically closed `K`, a local section of `D` at `p` is one of every divisor that is at
least as large on the formal fibre of `p`. -/
theorem IsLocalSection.mono [IsAlgClosed K] [IsFunctionField K L] {D D' : Divisor K L}
    {p : Subalgebra W L} (hx : M.IsLocalSection D p x) (le : ∀ Q, M.sp Q = p → D Q ≤ D' Q) :
    M.IsLocalSection D' p x :=
  ⟨hx.integral, fun Q hQ ↦ (hx.le Q hQ).trans (WithZero.exp_le_exp.2 (le Q hQ))⟩

variable [IsFunctionField K L]

variable (M) in
/-- Given an element of the residue field of each component, some function is integral along all
components and reduces to the given elements. -/
theorem exists_forall_red_eq (y : ∀ V : ConstantReduction W L, V.Residue) :
    ∃ x, ∀ V ∈ M.components, x ∈ V.ring ∧ V.red x = y V := by
  obtain ⟨f, hf⟩ := M.exists_isNormalizationAlong
  exact Curve.exists_forall_red_eq hf.transcendental (fun _ ↦ hf.mem_components_iff.1) y

end Model

end Curve
