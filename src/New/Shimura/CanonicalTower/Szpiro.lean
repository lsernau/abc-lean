import Lib.Automorphic.Degree.HeckeContraction
import Lib.NumberField.Discriminant.SmallField
import New.GeneralType.BigPairs.Main
import Lib.Pluricanonical.Wronskian
import New.Shimura.CanonicalTower.Graph
import New.Shimura.GaloisOrbit.UniformizedModel.Basic
import New.Shimura.SmallForms.SmallWronskians
import New.Shimura.SmallForms.Model.Existence

/-!
# An inequality of Szpiro type on a Shimura variety

This file proves Szpiro's bound of step 14 (Theta bound) for pure Shimura varieties, the arithmetic
hypothesis of step 15 (Dichotomy). Let `X` be a hermitian symmetric domain whose Lie algebra and
special base point are bounded by a term `σ s` of a fast growing sequence (`GrowthScale`), and let a
later term `σ t` bound a model. *Small* means at most `σ (t + c)`; the offsets `c` are crude counts
of steps.

**Main result** (`Model.SizeLE.hasSzpiroBound`). Let `θ` embed `Γ \ X` with small data, for a
*deep* level: `Γ ⊆ Γ(M)` for `M = (σ (s + 15000))!`. Then a point `θ y` over a number field `K` of
degree `d` has height at most
`g ((1 + log d) ^ g + log |disc K| / d)`, with `g` small. There is no conductor term, as the deep
level absorbs it: on `Y(M)`, an elliptic curve over `F` gives a point over `K = F(E[M])`, which
ramifies over `F` only at `M` and the primes of bad reduction. So the discriminant of `F` and the
conductor bound the height: a bound of Szpiro type, uniform in `F`, with a large factor in place of
`6 + ε`.

**Idea.** Take an embedding by the cusp forms of weight `k` (sections of the `k`-th power of the
canonical bundle) in which one coordinate `θ₀` has level `3`. Its order of vanishing at the cusps
grows with the level: `Δ(z) dz⁶` has order `N - 6` at the cusps of `X(N)`. So at a deep level `θ₀`
decays faster than a power of the Wronskians of the coordinates (`IsBelowWronskians`), and the
`θ₀ θ_i` are pluricanonical forms without poles: deep levels are of general type, a theorem of Tai
and Mumford (see `Extras.ArithmeticQuotients`). The general type bound, with empty boundary, applies
off the small hypersurfaces (`IsGenericAtLevel.affineAbsLogHeight_le_degreeDiscrError`). A small
Hecke map moves `y` there; it keeps the field, up to small numbers, and changes heights at most
linearly (`CanonicalTower.Graph`). It also leads from the given model to one by cusp forms, as it
conjugates `Γ` into the group of the latter.
-/

open Matrix MvPolynomial NumberField Set Size FunctionField RiemannDomain.Meromorphic

open IntermediateField (adjoin subset_adjoin)

namespace HermitianDatum

variable {n k s t : ℕ} {σ : GrowthScale} {D : HermitianDatum n} {P : D.Model} {y : Fin n → ℝ}
  {Γ : Subgroup D.aut} {K : IntermediateField ℚ ℂ} {ω : ℂ}

/-- The point `y` is *exceptional* at size `g` for the affine chart `J` of a model `θ`: it lies off
the chart, or its coordinates `θ (J i) / θ (J 0)` are a zero of a nonzero integer polynomial of
degree and logarithmic height at most `g`. The height bound for varieties of general type omits
these points. -/
def Model.WronskianChart.IsExceptional (J : P.WronskianChart k ω) (g : ℕ) (y : Fin n → ℝ) : Prop :=
  P.θ y (J 0) = 0 ∨ HasSmallRelation g ∅ fun i : Fin D.dim ↦ P.θ y (J i.succ) / P.θ y (J 0)

namespace Model.IsSmall

/-! In this section `P` is a small model (`Model.IsSmall`) by cusp forms `θ_i` of weight `k`, with
bound `σ s`, and `J` is a Wronskian chart: an affine open set `θ (J 0) ≠ 0`, étale over affine space
by the `θ (J i) / θ (J 0)`. The constant `ω` removes a period from the Wronskians: `ω W ^ k` is a
monomial in `θ` for the Wronskian `W` of the chart. The notations below read these functions in the
field of meromorphic functions on `X`. -/

variable (h : P.IsSmall k σ s) (J : P.WronskianChart k ω)
include h

/-- The form `θ (J 0)`, the common denominator in the affine chart `J`. -/
local notation "θ₀" => meromorphicOfFun D (Model.θ P · (J 0))
/-- The coordinates `θ (J i) / θ₀` of the chart. -/
local notation "𝓉" => affineCoord D (Model.θ P · ∘ J)
/-- The ratios `θ_i / θ₀`. -/
local notation "𝓍" => fun i ↦ meromorphicOfFun D (Model.θ P · i) / θ₀

/-- **Wronskians of the ratios bound the ratios at all valuations.** Let `θ₀` decay faster than the
Wronskians of `θ` (`IsBelowWronskians`), and let `N` be the dimension. Let `w I` be the Wronskian of
the `N + 1` ratios `𝓍 i = θ_i / θ₀` listed by `I`, taken along the coordinates `𝓉` of the chart:
times the Jacobian determinant of `𝓉` it is the Wronskian along those of the domain (`chain`).
There is an integer `q > 0`, which clears denominators, such that every valuation of the field of
meromorphic functions has `|q / u ^ 2 * 𝓍 i ^ ((N + 1) 2 k + 1)| ≤ max_I |w I| ^ (2 k)` for all `i`:
if all `c * w I` lie in a valuation ring, so does `c ^ (2 k)` times the element on the left. Here
`u = J.monomial 𝓍`: the power `ω W ^ k` of the Wronskian `W` of the `θ (J i)` is a monomial in the
`θ_i`, and `u` is this monomial in the `𝓍 i`. -/
theorem exists_ratio_pow_mem_of_wronskian_mem (fast : D.IsBelowWronskians k P.θ (J 0))
    {w : (Fin (D.dim + 1) → P.κ) → D.Meromorphic} (chain : ∀ I,
      Derivation.wronskian D.fixedChart.del (𝓍 ∘ I) = w I * jacobian D.fixedChart.del 𝓉) :
    ∃ q > (0 : ℕ), ∀ (V : ValuationSubring D.Meromorphic) (c), (∀ I, c * w I ∈ V) → ∀ i,
      c ^ (2 * k) * (q / J.monomial 𝓍 ^ 2 * 𝓍 i ^ ((D.dim + 1) * (2 * k) + 1)) ∈ V := by
  -- Put `ℓ = (N + 1) k`. The forms `G = ω W ^ k`, for the Wronskians `W` of `θ`, have the weight of
  -- `ℓ + 1` coordinates, and the `G ^ 2` dominate the `f = q θ_i ^ (2 ℓ + 1) θ₀`. Divide by `θ₀`.
  obtain ⟨q, ⟨pos, -⟩, dominates⟩ :=
    h.exists_integrallyDominates_wronskianPowers h.toIsAutomorphic J (e := id) rfl
  refine ⟨q, pos, fun V c integral i ↦ ?_⟩
  have ne := h.meromorphicOfFun_ne_zero
  set ℓ := (D.dim + 1) * k with hℓ
  set u := J.monomial 𝓍
  have u_ne : u ≠ 0 := by simp [u, ne, Finset.prod_ne_zero_iff]
  let G (I) := toMeromorphic (D.holomorphicComponent (D.wronskianPowers k P.θ ω) I)
  let f := q * (D.meromorphicOfFun (P.θ · i) ^ (2 * ℓ + 1) * θ₀)
  -- The factor `r` turns `G` into `(c w) ^ k`, which lies in `V`.
  let r := c ^ k / u / θ₀ ^ (ℓ + 1)
  have G_div (I) : G I / θ₀ ^ (ℓ + 1) = u * w I ^ k :=
    h.wronskianPowers_div_eq J P.isHolomorphic (chain I)
  have mul_G_mem (I) : r * G I ∈ V := by
    convert pow_mem (integral I) k using 1
    calc r * G I = c ^ k / u * (G I / θ₀ ^ (ℓ + 1)) := by ring
      _ = (c * w I) ^ k := by
        rw [G_div]
        field
  -- The `r G` dominate `r ^ 2 f`. So it is integral over them, and `V` is integrally closed.
  have scaled : IntegrallyDominates (σ.exp 2 (s + 3210)) 2 (r * G ·) (r ^ 2 * f) := by
    simpa only [map_mul, map_pow, map_natCast] using!
      (dominates _ fast i).pow_mul_map D.riemannDomain.toMeromorphic r
  have mul_f_mem : r ^ 2 * f ∈ V :=
    V.integralOver_subset (intCast_mem V) (range_subset_iff.2 mul_G_mem)
      scaled.isIntegralOfGrowth.isIntegral
  -- The powers of `θ₀` cancel, so `r ^ 2 f` is the element in question.
  convert mul_f_mem using 1
  simp only [r, f, hℓ, div_pow]
  field [ne]

section Field

variable (K : Type) [Field K] [Algebra K ℂ] [Algebra K D.Meromorphic]
  [IsScalarTower K ℂ D.Meromorphic]

/-- The ratios `θ_i / θ₀` as coordinates of the field that they generate over `K ⊆ ℂ`. The
coordinates of the chart `J` are the transcendence basis. -/
noncomputable def ratioCoordinates : AffineModel K (adjoin K (range 𝓍)) P.κ where
  n := D.dim
  x i := ⟨𝓍 i, subset_adjoin K _ ⟨i, rfl⟩⟩
  basisIndex := J ∘ .succ
  adjoin_x := IntermediateField.adjoin_range_coord_eq_top K 𝓍
  basis :=
    have free := h.algebraicIndependent_affineCoord J
    IntermediateField.isTranscendenceBasis_of_forall_isAlgebraic
      (free.restrictScalars (algebraMap K ℂ).injective) <|
      forall_mem_range.2 fun i ↦ isAlgebraic_of_mem_smallPolyRoots (subset_adjoin K _)
        (h.div_mem_smallPolyRoots le_rfl free i)

/-- **General type.** Let the denominator `θ₀` of the affine chart `J` decay faster than the
Wronskians `W` of `θ`: `|θ₀| ≤ C max |W| ^ (2 k)` in Petersson norms (`IsBelowWronskians`). Then for
each field `K ⊆ ℂ` the `2 k`-canonical map of the field `K(θ_i / θ₀)` is generically finite: the
`θ₀ θ_i` are pluricanonical forms without poles. -/
theorem hasBigPluricanonicalSystem (fast : D.IsBelowWronskians k P.θ (J 0)) :
    HasBigPluricanonicalSystem K (adjoin K (range 𝓍)) (2 * k) := by
  -- It is enough that the Wronskians `w` of the ratios `X.x` bound the ratios at all valuations. By
  -- the chain rule they can be taken along the derivations of the domain.
  let X := h.ratioCoordinates J K
  let w (I) := Derivation.wronskian X.D (X.x ∘ I)
  have chain (I) :
      Derivation.wronskian D.fixedChart.del (𝓍 ∘ I) = w I * jacobian D.fixedChart.del 𝓉 :=
    X.basis.wronskian_map (adjoin K _).val (D.fixedChart.del · |>.restrictScalars K) (X.x ∘ I)
  obtain ⟨q, pos, bounded⟩ := h.exists_ratio_pow_mem_of_wronskian_mem J fast chain
  -- The factor `a` in the bound is made of ratios, so it lies in the field that they generate.
  let a := q / J.monomial X.x ^ 2
  have a_eq : (a : D.Meromorphic) = q / J.monomial 𝓍 ^ 2 := by simp [a, X, ratioCoordinates]
  have ne := h.meromorphicOfFun_ne_zero
  have a_ne : (a : D.Meromorphic) ≠ 0 := by simp [a_eq, pos.ne', ne, Finset.prod_ne_zero_iff]
  refine X.basis.hasBigPluricanonicalSystem_of_wronskian X.fg (Subtype.ext (div_self (ne _)))
    (a := a) (by simpa using a_ne) fun O c integral i _ ↦ ?_
  -- A valuation ring `O` of this field extends to one `V` of the meromorphic functions.
  obtain ⟨V, rfl⟩ := O.exists_liesOver (L := D.Meromorphic)
  change (c : D.Meromorphic) ^ (2 * k) * (a * 𝓍 i ^ ((D.dim + 1) * (2 * k) + 1)) ∈ V
  exact a_eq ▸ bounded V c integral i

end Field

variable (hσ : σ.Absorbs (ack 6)) (hy : y ∈ D.domain)
include hσ hy

/-- **Points that are not exceptional have small height.** Let the denominator `θ (J 0)` of the
affine chart `J` decay faster than the Wronskians of `θ` (`IsBelowWronskians`). Let `θ y` be a point
over a number field `K` of degree `d` that is not *exceptional*: it lies in the chart, and its
coordinates `θ (J i) / θ (J 0)` are a zero of no nonzero integer polynomial of size `σ (s + 4890)`.
Then its height is at most `B ((1 + log d) ^ B + log |disc K| / d)`, where `B = σ (s + 5500)`. -/
theorem absLogHeight_le_of_not_exceptional [NumberField K]
    (fast : D.IsBelowWronskians k P.θ (J 0)) (rational : HasRatiosIn K (P.θ y))
    (general : ¬ J.IsExceptional (σ (s + 4890)) y) :
    absLogHeight (P.θ y) ≤ σ (s + 5500) * degreeDiscrError K (σ (s + 5500)) := by
  -- The ratios `X` of the `θ_i` generate a field of general type. They have size `σ u`,
  -- `u = s + 3770`, over the coordinates, and the bound asks for no relation of size
  -- `σ (u + 1120)`.
  obtain ⟨first : P.θ y (J 0) ≠ 0, unrelated⟩ := not_or.1 general
  let X := h.ratioCoordinates J K
  let φ := (adjoin K (range 𝓍)).val
  have hid := hσ.id_of_ack
  have small_x (i) : 𝓍 i ∈ smallPolyRoots (σ (s + 3770)) (range 𝓉) :=
    h.div_mem_smallPolyRoots (by small) (h.algebraicIndependent_affineCoord J) i
  have hX : X.IsSmallModel σ (s + 3770) :=
    { dim_le := by simpa using by small [h.card_le]
      x_mem i := (map_mem_smallPolyRoots_iff φ.injective).1
        (by simpa [← range_comp] using! small_x i) }
  have k_le : 2 * k ≤ σ (s + 3770) := by small [h.weight_le]
  -- The values `v` of the ratios at `y` lie in `K`. Evaluation at `y` keeps all equations of the
  -- ratios over `ℂ`, so `v` satisfies those of `X` over `K`.
  lift y to D.domain using hy
  let v (i) : K := ⟨P.θ y i / P.θ y (J 0), rational i (J 0)⟩
  let ι := Algebra.ofId K ℂ
  have values : SpecializesOver ℂ 𝓍 (ι ∘ v) :=
    (isAlgHomOn_value y).specializesOver_of_apply_eq fun i ↦
      value_div_meromorphicOfFun (P.isHolomorphic i) (P.isHolomorphic _) first
  have generic : SpecializesOver K X.x 𝓍 := .algHom_comp X.x φ
  have point : SpecializesOver K X.x v :=
    (generic.trans (values.restrictScalars K)).trans (.of_injective v ι ι.injective)
  -- The entries of `v` at the basis have no small relation, over `K` as over `ℂ`. So `v` extends
  -- to a specialization `π` at which all functions of level `s + 4770` have values.
  have free : ¬ HasSmallRelation (σ (s + 4770 + 120)) ∅ (v ∘ X.basisIndex) := by
    rwa [← hasSmallRelation_map_iff ι.injective, image_empty]
  obtain ⟨π, tame : X.IsGenericAtLevel σ (s + 3770) (s + 4770) π, extends_v : π ∘ X.x = v, -⟩ :=
    hX.exists_isGenericAtLevel hid point (by simpa using free)
  have big : HasBigPluricanonicalSystem K (adjoin K (range 𝓍)) (2 * k) :=
    h.hasBigPluricanonicalSystem J K fast
  calc absLogHeight (P.θ y) = absLogHeight v :=
        (Proportional.div first).absLogHeight_eq.symm.trans (absLogHeight_coe K v)
    _ ≤ affineAbsLogHeight (π ∘ X.x) := extends_v ▸ absLogHeight_le_affineAbsLogHeight v
    _ ≤ σ (s + 5500) * degreeDiscrError K (σ (s + 5500)) :=
        tame.affineAbsLogHeight_le_degreeDiscrError hσ big k_le (σ.mono (by omega))

/-- **General position.** Some small Hecke translate of `y` is not exceptional. Some Hecke map `β`
of denominator at most `σ (s + 440)` takes `y` to a point with `θ₀ ≠ 0` whose coordinates
`θ (J i) / θ₀` in the chart `J` are a zero of no nonzero integer polynomial of size `σ s`.
The offset `440` is a crude count of steps in the scale `σ`. -/
theorem exists_not_exceptional_mulVec :
    ∃ β ∈ D.autDenLE (σ (s + 440)), ¬ J.IsExceptional (σ s) (β • y) := by
  -- One polynomial `H` of small degree vanishes at all points with such an equation. It gives a
  -- nonzero cusp form `f`, and `f` does not vanish at all small translates of `y`.
  have dim_le : D.dim ≤ σ s := by small [h.dim_domain_le]
  obtain ⟨H, H_ne, degree : H.totalDegree ≤ σ (s + 10),
      vanishes : ∀ p, HasSmallRelation (σ s) ∅ p → eval p H = 0⟩ :=
    exists_forall_hasSmallRelation_eval_eq_zero (k := ℂ) (τ := Fin D.dim) hσ.id_of_ack
      Set.finite_empty (by simpa)
  -- Let `F` be a homogeneous polynomial that vanishes exactly where `θ₀ = 0` or `H(𝓉) = 0`. The
  -- form `f = F(θ)` vanishes at the exceptional points and has the small weight `w`.
  obtain ⟨F, homogeneous, zero_iff⟩ :=
    exists_isHomogeneous_aeval_eq_zero_iff (J 0) (J ∘ .succ) (f := H) le_rfl
  let f (y) := eval (P.θ y) F
  have exceptional (x) (hx : J.IsExceptional (σ s) x) : f x = 0 :=
    (zero_iff _).2 (hx.imp_right (vanishes _))
  let w := (1 + H.totalDegree) * k
  have form : f ∈ D.boundedForms P.Γ w := homogeneous.eval_mem_graded h.mem_boundedForms
  have weight : w ∈ Ioc 0 (σ (s + 20)) :=
    ⟨Nat.mul_pos (by omega) h.pos, show (1 + H.totalDegree) * k ≤ _ by small [h.weight_le]⟩
  -- It is not zero, as `θ₀ ≠ 0` and the `𝓉` are algebraically independent.
  have f_ne : D.restrict f ≠ 0 := fun zero ↦ by
    let Θ (i) := D.meromorphicOfFun (P.θ · i)
    have relation : aeval Θ F = 0 :=
      aeval_meromorphicOfFun_eq_zero P.isHolomorphic fun x hx ↦ congrFun zero ⟨x, hx⟩
    obtain vanishing | root : θ₀ = 0 ∨ aeval 𝓉 H = 0 := (zero_iff Θ).1 relation
    · exact h.meromorphicOfFun_ne_zero _ vanishing
    · exact H_ne ((h.algebraicIndependent_affineCoord J).eq_zero_of_aeval_eq_zero H root)
  -- Write `y` as a thick point pushed towards a cusp (`c`). Then `f` is within the factor `c.loss`
  -- of its supremum at some translate `β y`, so it is not zero there.
  have small : D.IsSmallQuotient P.Γ (σ (s + 20)) := .mono { h with } (σ.mono le_self_add)
  obtain ⟨c, -⟩ := exists_cuspPosition (small.discrLE hσ.id_of_ack) hy
  obtain ⟨β, hβ, large : D.IsLargeAt w f (β • y) c.loss⟩ :=
    small.exists_isLargeAt_heckeTranslate weight form f_ne (hσ.of_ack_le (by norm_num)) c
  exact ⟨β, hβ, mt (exceptional _) large.ne_zero⟩

end Model.IsSmall

/-- **Models of deep level.** Let the term `σ s` of a sequence that outgrows Ackermann's function
`ack 4` bound the structure constants of the Lie algebra and its special base point. Every
arithmetic group inside the congruence subgroup of level `3 σ (s + 2780)`, of index at most `σ t`,
`t ≥ s`, has a small model with bound `σ (t + 6510)` (`Model.IsSmall`) and an affine étale chart
`θ_(J 0) ≠ 0` (`Model.WronskianChart`), such that `|θ_(J 0)| ≤ C max |W| ^ (2 k)` for the Wronskians
`W` of all coordinates (`IsBelowWronskians`). The level depends on `s` alone because, in the proof,
the weight `k` and the level `3` of `θ_(J 0)` do. -/
theorem IsSmallWithSpecialBasePoint.exists_model_isBelowWronskians (hσ : σ.Absorbs (ack 4))
    (hD : D.IsSmallWithSpecialBasePoint (σ s)) (le : s ≤ t) [Γ.FiniteIndex]
    (deep : Γ ≤ D.congruenceSubgroup (3 * σ (s + 2780))) (index : Γ.index ≤ σ t) :
    ∃ (P : D.Model) (k : ℕ) (ω : ℂ) (J : P.WronskianChart k ω),
      P.Γ = Γ ∧ P.IsSmall k σ (t + 6510) ∧ D.IsBelowWronskians k P.θ (J 0) := by
  -- One weight `k ≤ σ (s + 2700)` serves all groups.
  obtain ⟨k, ⟨-, k_le⟩, models⟩ := hD.exists_model_isSmall hσ
  have le_three : Γ ≤ D.congruenceSubgroup 3 :=
    deep.trans (congruenceSubgroup_anti (dvd_mul_right ..))
  obtain ⟨_, θ, hθ, small⟩ := models t le le_three index
  obtain ⟨J, -⟩ := small.exists_wronskianChart _ base_mem_domain
  refine ⟨hθ.toModel, k, _, J, rfl, small, ?_⟩
  -- The form `θ_(J 0)` has level three. The weight, the Lie lattice and the index of level three
  -- are bounded at step `s + 2700`, and the level of `Γ` is `80` steps deeper: so it decays faster.
  have base : D.HasSmallSpecialBasePoint σ (s + 10) :=
    hD.hasSmallSpecialBasePoint_of_absorbs hσ.id_of_ack
  have index_three : (D.congruenceSubgroup 3).index ≤ σ (s + 2700) :=
    base.index_congruenceSubgroup_three_le.trans (by small)
  have level : σ (s + 2700 + 80) ≤ 3 * σ (s + 2780) := Nat.le_mul_of_pos_left _ three_pos
  exact isBelowWronskians (base.discrLE.mono (by omega)) small.le_weight level k_le
    deep small.toSpansCuspForms index_three J.isBoundaryForm.mem

/-- **Small numbers may be adjoined.** Let each term of `σ` be at most the next exponent (`hσ`). If
Szpiro's inequality holds with the constant `σ s` over the number fields that contain the algebraic
numbers of size `σ s`, it holds over all number fields with the constant `σ (s + 40)`. -/
theorem _root_.HasSzpiroBound.of_smallPolyRoots_subset {Pt κ : Type} {θ : Pt → κ → ℂ}
    (hσ : σ.Absorbs id) (bound : ∀ (K : IntermediateField ℚ ℂ) [NumberField K] p,
      smallPolyRoots (σ s) ∅ ⊆ (K : Set ℂ) → HasRatiosIn K (θ p) →
        absLogHeight (θ p) ≤ σ s * degreeDiscrError K (σ s)) : HasSzpiroBound θ (σ (s + 40)) := by
  -- These numbers lie in a field `K₀` of small degree and discriminant. Pass to `K K₀`.
  intro K _ p rational
  obtain ⟨K₀, small, numbers⟩ :=
    IntermediateField.exists_isSmallNumberField_smallPolyRoots_subset hσ s
  have := small.numberField
  calc absLogHeight (θ p) ≤ σ s * degreeDiscrError (K ⊔ K₀ :) (σ s) :=
        bound _ p (numbers.trans (le_sup_right : K₀ ≤ K ⊔ K₀))
          (rational.mono (le_sup_left : K ≤ K ⊔ K₀))
    _ ≤ ↑(σ s * σ (s + 30)) * degreeDiscrError K (σ s) := by
        grw [small.degreeDiscrError_sup_le (by small), Nat.cast_mul, mul_assoc]
    _ ≤ _ := mul_degreeDiscrError_mono (by small) (by small)

/-- **A bound of Szpiro type**: height against degree and discriminant. Let the Lie algebra and its
special base point have size `σ s`. Let `Q` be a model of `Γ \ X` of size `σ t`, `t ≥ s + 15000`
(`Model.SizeLE`), where `Γ` lies in the principal congruence subgroup of level `(σ (s + 15000))!`.
Put `g = σ (t + 10 ^ 7)`. If `Q.θ y` is defined over a number field `K` of degree `d`, its absolute
logarithmic height is at most
`g ((1 + log d) ^ g + log |disc K| / d)` (`HasSzpiroBound`).

One step of `σ` outgrows Ackermann's function `ack 6`, as the height bound for varieties of general
type needs. The offset `15000` leaves room for the level in `exists_model_isBelowWronskians` and
the Hecke denominator in `exists_not_exceptional_mulVec`, and `10 ^ 7` is a crude count of
steps. -/
theorem Model.SizeLE.hasSzpiroBound {Q : D.Model} (h : Q.SizeLE (σ t))
    (hσ : σ.Absorbs (ack 6)) (hD : D.IsSmallWithSpecialBasePoint (σ s)) (le : s + 15000 ≤ t)
    (deep : Q.Γ ≤ D.congruenceSubgroup (σ (s + 15000)).factorial) :
    HasSzpiroBound (fun y : D.domain ↦ Q.θ y) (σ (t + 10 ^ 7)) := by
  -- It is enough to treat fields `K` that contain the numbers of a small size `σ v`.
  obtain ⟨v, hv⟩ : ∃ v, t + 2 * 10 ^ 6 = v := exists_eq'
  refine .mono (.of_smallPolyRoots_subset hσ.id_of_ack (s := v) ?_) (σ.mono (by omega))
  rintro K _ ⟨y, hy⟩ numbers (rational : HasRatiosIn K (Q.θ y))
  show absLogHeight (Q.θ y) ≤ σ v * degreeDiscrError K (σ v)
  -- They contain the numbers over which the graphs of small Hecke maps are defined.
  replace numbers : smallPolyRoots (σ (t + 10 ^ 6)) ∅ ⊆ (K : Set ℂ) :=
    (smallPolyRoots_mono (σ.mono (by omega)) subset_rfl).trans numbers
  have absorbs_four : σ.Absorbs (ack 4) := hσ.of_ack_le (by norm_num)
  -- Take a small model `P` of a deep level `L`, with bound `σ u`.
  let L := 3 * σ (s + 2780)
  let u := s + 2800 + 6510
  have L_pos : 0 < L := mul_pos three_pos (σ.one_le _)
  have := D.finiteIndex_congruenceSubgroup L_pos
  have index : (D.congruenceSubgroup L).index ≤ σ (s + 2800) :=
    (index_congruenceSubgroup_le_pow L_pos).trans (by small [hσ.id_of_ack, hD.sizeLE.dim_le])
  obtain ⟨P, k, ω, J, group : P.Γ = D.congruenceSubgroup L, small : P.IsSmall k σ u, fast⟩ :=
    hD.exists_model_isBelowWronskians absorbs_four le_self_add le_rfl index
  have size : P.SizeLE (σ t) := (small.sizeLE_model hσ.id_of_ack).of_le (by omega)
  -- A small Hecke map `β` moves `y` into general position on `P`.
  obtain ⟨β, hβ, general : ¬ J.IsExceptional (σ (u + 4890)) (β • y)⟩ :=
    (small.mono (u.le_add_right 4890)).exists_not_exceptional_mulVec J hσ hy
  have ⟨_, N, (N_le : N ≤ σ (u + 4890 + 440)), (hecke : D.IsHecke N β)⟩ := hβ
  replace hβ : β ∈ D.autDenLE (σ t) := autDenLE_mono (σ.mono (by omega)) hβ
  -- It conjugates `Γ` into the group of `P`, so the translate `β y` is a point over `K` too.
  have level_le : L * N ^ 2 ≤ σ (s + 15000) := by small
  have level : Q.Γ ≤ D.congruenceSubgroup (L * N ^ 2) :=
    deep.trans (D.congruenceSubgroup_anti (Nat.dvd_factorial (by positivity [hecke.pos]) level_le))
  have conjugates : Q.Γ ≤ conjInto β P.Γ :=
    level.trans (group ▸ hecke.congruenceSubgroup_le_conjInto L)
  have ratios : HasRatiosIn K (P.θ (β • y)) :=
    h.hasRatiosIn_mulVec absorbs_four size hβ hy conjugates numbers rational
  -- So the general type bound applies to `β y`, and the height comes back along `β⁻¹`.
  let B := σ (u + 5500)
  have height_le : absLogHeight (P.θ (β • y)) ≤ B * degreeDiscrError K B :=
    small.absLogHeight_le_of_not_exceptional J hσ (hβ.1.mapsTo hy) fast ratios general
  have constant_le : σ (t + 10 ^ 6) * (B + 1) ≤ σ v :=
    (show _ ≤ σ (t + 10 ^ 6 + 10) by small).trans (σ.mono (by omega))
  calc absLogHeight (Q.θ y) = absLogHeight (Q.θ (β⁻¹ • β • y)) := by simp
    _ ≤ σ (t + 10 ^ 6) * (absLogHeight (P.θ (β • y)) + 1) :=
        size.absLogHeight_mulVec_le absorbs_four h (inv_mem_autDenLE hβ) (hβ.1.mapsTo hy) ratios
    -- The error term is at least `1`, so it absorbs the constant.
    _ ≤ σ (t + 10 ^ 6) * (B * degreeDiscrError K B + degreeDiscrError K B) := by
        grw [height_le, one_le_degreeDiscrError K B]
    _ = ↑(σ (t + 10 ^ 6) * (B + 1)) * degreeDiscrError K B := by
        rw [Nat.cast_mul, mul_assoc, Nat.cast_add_one, add_one_mul]
    _ ≤ σ v * degreeDiscrError K (σ v) := mul_degreeDiscrError_mono constant_le (σ.mono (by omega))

end HermitianDatum
