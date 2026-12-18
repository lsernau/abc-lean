import Lib.Abelian.Reduction.Multipliers
import New.Abelian.FaltingsHeight.SemistableModel
import New.Abelian.FaltingsHeight.SlopeSharp

/-!
# The height conjecture for abelian varieties

The stable Faltings height of an abelian variety of dimension `g` over a number field is at most
`g / 2 + ε` times the logarithm of the radical of the conductor and of the discriminant of the
field, both divided by the degree, plus a constant. For the radical the factor `g / 2` is best
possible. The last theorems show that the heights of `Definitions.AbelianVariety.FaltingsHeight` are
well defined and are computed on Néron and semi-abelian models. Where good reduction occurs, number
fields are subfields of `AlgebraicClosure ℚ`.
-/

open AlgebraicGeometry IsDedekindDomain Module NumberField
open scoped nonZeroDivisors

namespace Theorems

/-- **The height conjecture** (Frey, 1989; Hindry's generalised Szpiro conjecture, 2007), for the
stable height and with the radical of the conductor in place of the conductor.
Let `A` be an abelian variety of dimension `g` over a number field `K` of degree `d`, with
good reduction outside a finite set `S` of primes. For `ε > 0` its stable Faltings height is at
most `(g / 2 + ε) (∑_{w ∈ S} log N(w) + log |D_K|) / d + C`, where `C` depends only on `g`, `d` and
`ε`. This bounds the height over `K` itself if `A` has semistable reduction
(`Theorems.height_conjecture_semistable`); otherwise no such bound is claimed. -/
theorem height_conjecture (g d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K], finrank ℚ K = d →
      ∀ A : AbelianVariety K, A.dim = g →
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.HasGoodReductionAt w) →
        A.stableFaltingsHeight ≤ (g / 2 + ε) *
          ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / d) + C := by
  obtain ⟨n, lt⟩ := exists_nat_one_div_lt hε
  refine ⟨ack 7 (g + n + d + 1), ?_⟩
  rintro K _ rfl A rfl S good
  obtain ⟨L, _, _, a, le⟩ := A.exists_faltingsHeightOver_le good n
  have discr_nonneg := log_abs_discr_nonneg K
  grw [A.isGLB_stableFaltingsHeight.1 ⟨L, _, ‹_›, a, rfl⟩, le, lt]

/-- **The height conjecture for semistable abelian varieties.** If `A` has a model over `𝓞 K` with
semi-abelian reduction, the same bound holds for the Faltings height over `K` itself. -/
theorem height_conjecture_semistable (g d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K], finrank ℚ K = d →
      ∀ A : AbelianVariety K, A.dim = g → ∀ 𝒢 : A.SmoothModel (𝓞 K), 𝒢.HasSemiabelianReduction →
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.HasGoodReductionAt w) →
        A.faltingsHeight ≤ (g / 2 + ε) *
          ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / d) + C := by
  obtain ⟨C, bound⟩ := height_conjecture g d hε
  exact ⟨C, fun K _ degree A dim 𝒢 semiabelian S good ↦
    (𝒢.faltingsHeightOver_eq_stableFaltingsHeight (.inl semiabelian) .refl).trans_le
      (bound K degree A dim S good)⟩

/-- **The height conjecture with an explicit constant.** For `ε = 1 / (n + 1)` the constant
`C = ack 7 (g + n + d + 1)` serves, where `ack` is Ackermann's function. The bound holds for the
height over some finite extension `L` of `K`; so it holds over all finite extensions of `L`
(`Theorems.faltingsHeightOver_comp_le`) and for the stable height
(`Theorems.isGLB_stableFaltingsHeight`). -/
theorem height_conjecture_explicit {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField K]
    {d : ℕ} (degree : finrank ℚ K = d) (A : AbelianVariety K) {g : ℕ} (dim : A.dim = g)
    {S : Finset (HeightOneSpectrum (𝓞 K))} (good : ∀ w ∉ S, A.HasGoodReductionAt w) (n : ℕ) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (a : K →+* L),
      A.faltingsHeightOver a ≤ (g / 2 + 1 / (n + 1 : ℝ)) *
        ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / d) +
          ack 7 (g + n + d + 1) := by
  subst degree dim
  exact A.exists_faltingsHeightOver_le good n

/-- **The factor `g / 2` in the height conjecture is sharp**, over each number field `K` and in each
dimension `g > 0`: the bound fails with any factor `s < g / 2` and any constant `C`. Powers of Frey
curves show this; for elliptic curves over `ℚ` Masser (1990) proved more. As `K` is fixed, nothing
is claimed about the best factor of the discriminant alone, nor for the conductor itself. -/
theorem height_conjecture_sharp (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    {d : ℕ} (degree : finrank ℚ K = d) {g : ℕ} (hg : 0 < g) {s : ℝ} (hs : s < g / 2) (C : ℝ) :
    ∃ (A : AbelianVariety K) (S : Finset (HeightOneSpectrum (𝓞 K))), A.dim = g ∧
      (∀ w ∉ S, A.HasGoodReductionAt w) ∧
      s * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / d) + C <
        A.stableFaltingsHeight :=
  degree ▸ AbelianVariety.exists_lt_stableFaltingsHeight K C hg hs

/-! ### The notions are well defined -/

/-- An abelian variety over a number field has good reduction at all but finitely many primes. -/
theorem finite_setOf_not_hasGoodReductionAt {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    [NumberField K] (A : AbelianVariety K) : {w | ¬ A.HasGoodReductionAt w}.Finite :=
  have ⟨S, good⟩ := A.exists_forall_hasGoodReductionAt
  S.finite_toSet.subset fun w ↦ not_imp_comm.1 (good w)

/-- An abelian variety over a number field `K` has a regular top form `ω`, and the regular top forms
are the nonzero multiples of `ω` by elements of `K`. -/
theorem exists_regular_topForm {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) :
    ∃ ω : TopFormModel K A.functionField A.dim, ω.Regular ∧
      ∀ ω' : TopFormModel K A.functionField A.dim, ω'.Regular ↔ ∃ c : K,
        ω'.formIn K A.functionField =
          algebraMap K A.functionField c • ω.formIn K A.functionField :=
  A.exists_regular_and_forall_regular_iff

/-- For every extension `L` of the number field `K` there is a function field `L(A)`. -/
theorem exists_isFunctionFieldOver {K L : Type} [Field K] [NumberField K] [Field L]
    (A : AbelianVariety K) (a : K →+* L) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra L E) (_ : Algebra A.functionField E),
      A.IsFunctionFieldOver E a :=
  A.exists_isFunctionFieldOver a

/-- **The Faltings height does not depend on choices.** For every regular top form `ω` and every
function field `E = L(A)`, the `c ∈ L` with `c ω` regular at all smooth places form a nonzero
fractional ideal `I`, and the height over `L` is the normalised Arakelov degree of `I ω`. -/
theorem faltingsHeightOver_eq_arakelovDegree {K L E : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Field E] {A : AbelianVariety K} [Algebra L E] [Algebra A.functionField E]
    {a : K →+* L} (hE : A.IsFunctionFieldOver E a)
    {ω : TopFormModel K A.functionField A.dim} (regular : ω.Regular) :
    ∃ I : FractionalIdeal (𝓞 L)⁰ L, I ≠ 0 ∧
      (I : Set L) = FunctionField.smoothMultipliers L (ω.formIn L E) ∧
      A.faltingsHeightOver a = ω.arakelovDegree I :=
  A.coe_multiplierModule hE ▸ A.exists_faltingsHeightOver_eq a regular

/-- **The Faltings height is the degree on a Néron model.** Let `B` be an abelian variety over `L`
with the function field `L(A)`, such as the base change of `A`. Let `𝒩` be a Néron model or a smooth
proper model of `B` over `𝓞 L`. The `c ∈ L` with `c ω` regular on `𝒩` form a nonzero fractional
ideal `I`, and the height of `A` over `L` is the normalised Arakelov degree of `I ω`. That `B`
and Néron models exist is not claimed; for `L = K` take `B = A`. -/
theorem faltingsHeightOver_eq_of_isNeron {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] {A : AbelianVariety K} {B : AbelianVariety L}
    [Algebra A.functionField B.functionField] {a : K →+* L}
    (hB : A.IsFunctionFieldOver B.functionField a)
    {𝒩 : B.SmoothModel (𝓞 L)} (neron : 𝒩.IsNeron ∨ IsProper 𝒩.hom)
    {ω : TopFormModel K A.functionField A.dim} (regular : ω.Regular) :
    ∃ I : FractionalIdeal (𝓞 L)⁰ L, I ≠ 0 ∧
      (I : Set L) = 𝒩.multipliers (ω.formIn L B.functionField) ∧
      A.faltingsHeightOver a = ω.arakelovDegree I := by
  rw [𝒩.multipliers_eq_smoothMultipliers neron (hB.isTranscendenceBasis ω.isTranscendenceBasis)]
  exact faltingsHeightOver_eq_arakelovDegree hB regular

/-- The Faltings height does not increase under extension of the number field. -/
theorem faltingsHeightOver_comp_le {K L M : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Field M] [NumberField M] (A : AbelianVariety K) (a : K →+* L) (b : L →+* M) :
    A.faltingsHeightOver (b.comp a) ≤ A.faltingsHeightOver a :=
  have ⟨_, regular, _⟩ := exists_regular_topForm A
  (A.faltingsHeightLE_iff regular).1
    (((A.faltingsHeightLE_iff regular).2 le_rfl).baseChange regular b)

/-- The heights over the finite extensions of `K` are bounded below, and the stable height is their
greatest lower bound. In particular it is at most the height over `K`. -/
theorem isGLB_stableFaltingsHeight {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) :
    IsGLB {h | ∃ (L : Type) (_ : Field L) (_ : NumberField L) (a : K →+* L),
      h = A.faltingsHeightOver a} A.stableFaltingsHeight :=
  A.isGLB_stableFaltingsHeight

/-- **Over a field of semistable reduction the height is the stable height.** Let `B` be an abelian
variety over `L` with the function field `L(A)`, such as the base change of `A`, and let it have a
semistable model over `𝓞 L`: one with semi-abelian reduction, or one without empty fibres on which
all multiplications by `n > 0` extend to quasi-finite maps. For `L = K` take `B = A`. That such an
`L` exists (Grothendieck) is not claimed. -/
theorem faltingsHeightOver_eq_stableFaltingsHeight {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] {A : AbelianVariety K} {B : AbelianVariety L}
    [Algebra A.functionField B.functionField] {a : K →+* L}
    (hB : A.IsFunctionFieldOver B.functionField a) {𝒢 : B.SmoothModel (𝓞 L)}
    (semistable : 𝒢.HasSemiabelianReduction ∨ 𝒢.HasQuasiFiniteMultiplication) :
    A.faltingsHeightOver a = A.stableFaltingsHeight :=
  𝒢.faltingsHeightOver_eq_stableFaltingsHeight semistable hB

/-- **The stable height is the degree on a semi-abelian model**, which is Faltings' definition
(1983). Let `B` be an abelian variety over `L` with the function field `L(A)` and a semistable model
`𝒢`, as in the last theorem, and let `ω` be a regular top form on `A`. The `c ∈ L` with `c ω`
regular on `𝒢` form a nonzero fractional ideal `I`, and the stable height of `A` is the normalised
Arakelov degree of `I ω`. -/
theorem stableFaltingsHeight_eq_arakelovDegree {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] {A : AbelianVariety K} {B : AbelianVariety L}
    [Algebra A.functionField B.functionField] {a : K →+* L}
    (hB : A.IsFunctionFieldOver B.functionField a) {𝒢 : B.SmoothModel (𝓞 L)}
    (semistable : 𝒢.HasSemiabelianReduction ∨ 𝒢.HasQuasiFiniteMultiplication)
    {ω : TopFormModel K A.functionField A.dim} (regular : ω.Regular) :
    ∃ I : FractionalIdeal (𝓞 L)⁰ L, I ≠ 0 ∧
      (I : Set L) = 𝒢.multipliers (ω.formIn L B.functionField) ∧
      A.stableFaltingsHeight = ω.arakelovDegree I := by
  rw [← faltingsHeightOver_eq_stableFaltingsHeight hB semistable,
    𝒢.multipliers_eq_of_hasUniformDenominators regular hB
      (𝒢.exists_hasUniformDenominators semistable)]
  exact A.exists_faltingsHeightOver_eq a regular

end Theorems
