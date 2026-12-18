import New.GeneralType.Hyperbolic.LogVectorField.Existence
import New.GeneralType.Hyperbolic.LogVectorField.Equicontinuity
import New.GeneralType.Hyperbolic.Bigness
import New.GeneralType.Hyperbolic.LowerBound

/-!
# Hyperbolic varieties are of logarithmic general type

This is the main file of the folder. It proves that *hyperbolic implies big*;
for a projective manifold, that hyperbolic implies general type, as conjectured by Kobayashi and
Lang. Let `X` be a projective variety over a countable field `k ⊆ ℂ`, with function field `K`, and
`Δ ≠ X` the common zeros of finitely many forms. Let `X(ℂ) ∖ Δ` be Kobayashi hyperbolic modulo a
hypersurface that does not contain `X`: chains of holomorphic discs from a point off the
hypersurface to another point are not arbitrarily short (`IsHyperbolicModulo`). This holds for `ℙ¹`
minus three points and fails for `ℂˣ`. Then `K_X + Δ` is big, on a log resolution with the reduced
preimage of `Δ` as boundary (`isOfLogGeneralType_of_hyperbolicModulo`).

`LogVectorField.Existence` gives a model with polynomial vector fields in place of `T(-log Δ)`. On
a chart of it that misses the hypersurface the discs with a given centre are equicontinuous
(`LogVectorField.Equicontinuity`). So the infimum of the supersolutions of the Kähler–Einstein
equation is not `-∞` there (`LowerBound`). It is a metric of positive curvature on `K_X + Δ`, and
such a metric gives many sections (`Bigness`). The head of `LogVectorField.Basic` has the reading
order and the glossary of the folder. `Heights.Hyperbolic` derives the height bounds on hyperbolic
varieties from this theorem.
-/

namespace FunctionField

open MvPolynomial Hyperbolic SeveralVariables Filter Topology Set

variable {k K ρ : Type} [Field k] [Countable k] [Algebra k ℂ] [Field K] [Algebra k K] {N : ℕ}
  {B : ρ → MvPolynomial (Fin N) k} {e : ρ → ℕ} {S Z : Set (Fin N → ℂ)}

/-- **Hyperbolic implies big.** Let `x` be the generic point of a projective variety with function
field `K` over a countable field `k ⊆ ℂ`, with one homogeneous coordinate equal to `1`. Let `B j`
be finitely many forms of degrees `e j` that do not all vanish on it. Let its complex points, less
the common zeros of the `B j`, lie in a set `S` that is Kobayashi hyperbolic modulo a set `Z`. Let
`Z` lie in a hypersurface `G = 0` over `k` that does not contain the variety. Then `K_X + Δ` is big,
where `Δ` is the set of valuation rings of `K` centred on the common zeros: for some `m` the
`m`-canonical forms with at most logarithmic poles along `Δ` define a generically finite map. -/
theorem isOfLogGeneralType_of_hyperbolicModulo [Finite ρ] {x : Fin N → K}
    (top : IntermediateField.adjoin k (range x) = ⊤) {o} (x_o : x o = 1)
    (hB : ∀ j, (B j).IsHomogeneous (e j)) (hBx : ∃ j, aeval x (B j) ≠ 0)
    (mem_S : ∀ y, IsProjectiveSpecialization k x y ∧ (∃ j, aeval y (B j) ≠ 0) → y ∈ S)
    (proper : ∃ G : MvPolynomial _ k, aeval x G ≠ 0 ∧ ∀ y ∈ Z, aeval y G = 0)
    (hyperbolic : IsHyperbolicModulo S Z) :
    IsOfLogGeneralType k K (commonZeroValuations x B e) := by
  -- Take a transcendence basis `ξ` among the coordinates, and a model with logarithmic vector
  -- fields on which the sections of `K_Y + D` are logarithmic forms. On its chart `M` let the
  -- coordinates and `1 / G(x)` be regular.
  obtain ⟨G, G_ne, vanishes⟩ := proper
  have fg : Algebra.EssFiniteType k K := .of_adjoin_eq_top (finite_range x) top
  obtain ⟨_ | n, z, hz⟩ := exists_isTranscendenceBasis_fin fg
  · exact ⟨0, hz.hasBigPluricanonicalSystem_of_dim_eq_zero fg rfl⟩
  obtain ⟨T, hξ : IsTranscendenceBasis k (x ∘ T)⟩ :=
    hz.exists_comp_of_isAlgebraic (Algebra.isAlgebraic_adjoin_of_adjoin_eq_top top)
  set ξ := x ∘ T
  obtain ⟨M, C, regular, charts, forms⟩ :=
    exists_logVectorFieldModel_sections_le_pluriforms
      (Function.ne_iff.2 ⟨o, by simp [x_o]⟩) hBx e hξ (insert (aeval x G)⁻¹ (range x))
  -- It maps to the variety by the regular functions `x'`, and the points off its boundary go to
  -- `S`. The fibres are finite, as those of `ξ` are. The images miss `Z`, as `G(x')` is a unit. So
  -- discs are equicontinuous at each point of the chart.
  let x' (l) : M.ring := ⟨x l, regular (by simp)⟩
  have image_mem {y w} (limit : (y, w) ∈ closure (C.graph x')) (off : y ∈ C.interior) (ne : w ≠ 0) :
      w ∈ S := mem_S w (C.isProjectiveSpecialization_of_mem_closure_graph limit hB charts off ne)
  have finite (p : M.Point) : {q : M.Point | q ∘ x' = p ∘ x'}.Finite :=
    (ComplexPoint.finite_fiber M.finiteEtale _).subset fun q same ↦ congrArg (· ∘ T) same
  have unit : IsUnit (aeval x' G) := .of_mul_eq_one ⟨_, regular (.inl rfl)⟩ <|
    Subtype.ext (by simp [← M.ring.mvPolynomial_aeval_coe, x', G_ne])
  have off (p : M.Point) : p ∘ x' ∉ Z := fun mem ↦
    (unit.map p).ne_zero ((comp_aeval_apply x' p G).trans (vanishes _ mem))
  have slow (p : M.Point) : C.HasEquicontinuousDiscsAt p :=
    C.hasEquicontinuousDiscsAt_of_hyperbolicModulo image_mem (Subtype.ext x_o) hyperbolic (off p)
      (finite p)
  -- There the envelope is finite, so `K_Y + D` is big. Then the étale coordinates are ratios of
  -- sections of a multiple.
  have big : (2 • C.logCanonical).IsBig :=
    C.isBig_of_envelope_ne_bot fun p ↦ C.envelope_ne_bot (slow p)
  obtain ⟨m, s, ne, sections⟩ := big.exists_mul_mem_sections_nsmul ξ
  refine ⟨m * 2, .of_mul_mem fg hξ ne hξ fun t ht ↦ forms _ ?_⟩
  simpa only [mul_smul, mul_comm s] using sections t ht

end FunctionField
