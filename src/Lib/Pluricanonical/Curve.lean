import Lib.Birational.Dimension
import Lib.Curve.Divisor.LinearSystem
import Lib.Pluricanonical.Birational

/-!
# Curves of genus at least two are of general type

This file treats the canonical and tricanonical maps of a curve, given by its function field `K`
over a field `F` of characteristic zero that is algebraically closed in `K`. Let the genus `g` be
at least two. Then two regular differentials have a nonconstant ratio `u` of degree at most
`2 g - 2` (`Curve.exists_transcendental_div`). So the curve is of general type
(`Curve.hasBigPluricanonicalSystem_one`). The tricanonical forms span `K` over `F(u)` by the
Riemann–Roch theorem, so their ratios generate `K` (`Curve.isBirationalSystem_tricanonical`). The
ratio and the tricanonical map are used in `Lib.Curve.PlaneModel.Small` to construct plane models of
bounded degree.

Reference: Hartshorne, Algebraic Geometry, 1977, IV.3, IV.5.
-/

namespace Curve

open IntermediateField Set Module FunctionField

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsFunctionField F K]

/-- A form `f (dt)ⁿ` is regular at all places (`pluricanonical`) if and only if it is regular in the
sense of prime divisors in any dimension (`pluriforms`): it takes regular values on regular vector
fields. -/
theorem pluricanonical_eq_pluriforms {t : K} (ht : diff F t ≠ 0) (n : ℕ) :
    pluricanonical F t n = pluriforms F (fun _ : Fin 1 ↦ t) n := by
  -- The prime divisors are the rings of the places. At a place with uniformiser `u` both conditions
  -- say that `f (dt / du)ⁿ` is regular.
  ext f
  have at_place (P : Place F K) : f ∈ formsAt F ∅ P.ring (fun _ : Fin 1 ↦ t) n ↔
      P.1 (f * derivation F P.uniformizer t ^ n) ≤ 1 := by
    have coordinate := P.isLocalCoordinates P.ord_uniformizer
    have dual : (fun _ ↦ derivation F P.uniformizer) = partials F fun _ : Unit ↦ P.uniformizer :=
      coordinate.basis.eq_partials (by simp [derivation_self P.diff_uniformizer_ne_zero])
    rw [← formsAt_comp_equiv finOneEquiv.symm, coordinate.mem_formsAt_iff]
    simp [← dual, jacobian, P.mem_ring_iff]
  simp only [mem_pluricanonical_iff_valuation_le_one ht, ← at_place]
  refine ⟨fun regular O hO ↦ ?_, fun hf P ↦ hf _ <|
    .of_curve F P.algebraMap_mem_ring P.ring_ne_top (IsFunctionField.trdeg_eq F K).le⟩
  obtain ⟨P, rfl⟩ := (eq_top_or_exists_ring_eq O hO.isOver).resolve_left hO.ne_top
  exact regular P

variable [IsIntegrallyClosedIn F K] (hg : 2 ≤ genus F K)
include hg

/-- In genus `g ≥ 2`, let the forms `a dt`, `a ∈ S`, span the regular differentials. Then some ratio
of two of them is a nonconstant function of degree at most `2 g - 2`. -/
theorem exists_transcendental_div {t : K} (ht : diff F t ≠ 0) {S : Set K}
    (span_eq : Submodule.span F S = pluricanonical F t 1) :
    ∃ a ∈ S, ∃ b ∈ S, Transcendental F (b / a) ∧ (finrank F⟮b / a⟯ K : ℤ) ≤ 2 * genus F K - 2 := by
  -- Take two members of a basis `f` chosen in `S`.
  rw [pluricanonical, one_smul] at span_eq
  have : FiniteDimensional F (Submodule.span F S) := span_eq ▸ inferInstance
  obtain ⟨f, among, -, free⟩ := Submodule.exists_fun_fin_finrank_span_eq F S
  have two_le : 2 ≤ finrank F (Submodule.span F S) := by
    rwa [span_eq, ← Divisor.ell, ell_divForm_eq_genus ht]
  obtain ⟨i, j, ne⟩ := (Fin.nontrivial_iff_two_le.2 two_le).exists_pair_ne
  have mem (l) : f l ∈ (divForm (diff F t)).sections :=
    span_eq.le (Submodule.subset_span (among l))
  refine ⟨f j, among j, f i, among i, free.transcendental_div ne, ?_⟩
  rw [← deg_divForm ht]
  exact Divisor.finrank_le_deg_of_mul_mem (free.ne_zero j) (mem j)
    (by simp [mul_div_cancel₀ _ (free.ne_zero j), mem])

/-- **A curve of genus at least two is of general type**: the function field is algebraic over the
ratios of its regular differentials. -/
theorem hasBigPluricanonicalSystem_one : HasBigPluricanonicalSystem F K 1 := by
  obtain ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := F) (K := K)
  obtain ⟨a, ha, b, hb, nonconstant, -⟩ :=
    exists_transcendental_div hg ht.diff_ne_zero (Submodule.span_eq _)
  rw [pluricanonical_eq_pluriforms ht.diff_ne_zero] at ha hb
  -- The ratio `b / a` is a transcendence basis, as is `t`.
  have dim := IsFunctionField.trdeg_eq F K
  exact .of_forall_mem inferInstance (ht.transcendental.isTranscendenceBasis _ dim)
    (nonconstant.isTranscendenceBasis Unit dim) fun _ ↦ div_mem_fieldOfRatios hb ha

/-- On a curve of genus at least two the tricanonical system is birational: the ratios of the
regular tricanonical forms generate the function field. -/
theorem isBirationalSystem_tricanonical {t : K} (ht : diff F t ≠ 0) :
    IsBirationalSystem F (pluricanonical F t 3 : Set K) := by
  -- A ratio `b / a = a² b / a³` of these forms has degree at most `2 g - 2`, while their divisors
  -- have the degree `6 g - 6 ≥ (2 g - 2) + (2 g - 1)`. So they span the field over `F(b / a)`.
  obtain ⟨a, ha, b, hb, nonconstant, degree_le⟩ :=
    exists_transcendental_div hg ht (Submodule.span_eq _)
  have ne : a ≠ 0 := (div_ne_zero_iff.1 nonconstant.ne_zero).2
  have form {c : K} (hc : c ∈ pluricanonical F t 1) : a ^ 2 * c ∈ pluricanonical F t 3 := by
    simpa using mul_mem_pluricanonical (pow_mem_pluricanonical ha 2) hc
  have ratio : b / a ∈ fieldOfRatios F (pluricanonical F t 3 : Set K) :=
    mul_div_mul_left b a (pow_ne_zero 2 ne) ▸ div_mem_fieldOfRatios (form hb) (form ha)
  have large : finrank F⟮b / a⟯ K + (2 * genus F K - 1 : ℤ) ≤ (3 • divForm (diff F t)).deg := by
    rw [deg_nsmul_divForm ht]
    omega
  exact .of_span_eq_top (adjoin_simple_le_iff.2 ratio)
    (Divisor.span_sections_eq_top nonconstant large)

end Curve
