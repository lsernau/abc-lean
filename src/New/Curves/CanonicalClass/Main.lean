import New.Curves.CanonicalClass.Cover.Exists
import New.Curves.CanonicalClass.NumberField.DetDegree
import New.Curves.CanonicalClass.NumberField.KappaBound

/-!
# Bounds of the shape of arithmetic Bogomolov–Miyaoka–Yau for stable models

This is the main file of the folder. It proves the inequalities behind
`Theorems.bogomolov_miyaoka_yau` (of Parshin's type, for degrees of `Γ(ωʲ)` in place of Arakelov's
`ω²`) from the arithmetic derivations theorem and the height transfer theorem. Let `C` be a curve of
genus `g ≥ 2` over a number field `F`, whose base change `C'` to `E` has a stable model `f` over
`𝓞 E`. Let `dⱼ` be the arithmetic degree of `Γ(ωʲ)` (`detDegree`) and `δ = ∑ m log N 𝔓` over the
geometric nodes of thickness `m` (`nodeSum`), both divided by `[E : ℚ]`. Classically `d₂ - d₁` is
`ω²` up to archimedean terms, which are not bounded here. **Main result**
(`detDegree_sub_le_and_nodeSum_le`): `d₂ - d₁` and `(g - 1) δ / (2 g + 1)` are at most
  `M + (M + 𝒮 (𝒮 (s + 6430))) / s`, where `M = ((2 g - 2) log |D_F| + ∑ τ_l log N l) / [F : ℚ]`.
Here `𝒮` is a fast growing computable sequence, `s` is any number with `g + [F : ℚ] ≤ s`, and
`τ_l ≤ 2 g - 2` is a weight of the nodes at `l` (`reductionWeight`), zero at the good primes.

## The argument of the folder

For a family of curves over the `t`-line, `κ = ω²` is at most a sum of local terms that measure the
poles of the Kodaira–Spencer class of `d/dt`; this is proved by reduction modulo large primes
(`FunctionField.KappaBound`). The letter `κ` is kept for families. Write `C` as a cover of the line
whose branch values are invariants of the curve, like `j`. The same formulas, in functions of `t`
that satisfy the same integer equations of bounded size, define such a family, a *copy*, and
arithmetic derivations take the place of `d/dt`. Place by place `d₂ - d₁` is nearly at most `κ` of
each copy (`IsBelowKappa`), and so is `(g - 1) δ / (2 g + 1)`, by Noether's formula and the slope
inequality. Hence the bound for `κ` passes to both numbers, with an error that is small against the
heights of the branch values (`NumberField.KappaBound`). A share of these heights is bounded in the
same way, so they are linear in the main term `M`, and the error is a small part of `M` plus a
constant. Reading order: `Cover`, `NodeValue`, `BranchPairing`, `LogTangent`, `Frame`,
`ChangeOfField`, `FunctionField`, `NumberField`.
-/

open CategoryTheory AlgebraicGeometry Module Set NumberField IsDedekindDomain Curve
  AbsoluteValue GeometricField Size
open NodalModel
open Real (log)

namespace CanonicalClass

/-! ### Two numbers below `κ` -/

variable {E : Type} [Field E] [NumberField E]
  {C' : SmoothCurve E} {𝒳 : Scheme.{0}}
  {f : 𝒳 ⟶ Spec (.of (𝓞 E))} {i : C'.X ⟶ 𝒳} {n₁ n₂ : ℕ} {ξ₁ : Fin n₁ → GlobalSections C' f i 1}
  {ξ₂ : Fin n₂ → GlobalSections C' f i 2} {s₁ : Fin n₁ → C'.field} {s₂ : Fin n₂ → C'.field}
  {t₁ t₂ : C'.field}

/-- The total thickness of the geometric nodes above a prime is zero for almost all primes. -/
theorem hasFiniteSupport_finsum_node (model : IsModel C' f i) :
    Function.HasFiniteSupport fun l : HeightOneSpectrum (𝓞 E) ↦
      ∑ᶠ q : Node f l.asIdeal, (q.1.2 : ℝ) := by
  have := model.finite_node
  have finite := finite_range fun q : Σ P : PrimeSpectrum (𝓞 E), Node f P.asIdeal ↦ q.1.asIdeal
  refine (finite.preimage HeightOneSpectrum.asIdeal_injective.injOn).subset fun l ne ↦ ?_
  -- A nonzero sum has a term.
  obtain ⟨q⟩ : Nonempty (Node f l.asIdeal) :=
    not_isEmpty_iff.1 fun _ ↦ ne (finsum_of_isEmpty _)
  exact ⟨⟨⟨l.asIdeal, l.isPrime⟩, q⟩, rfl⟩

section Cover

variable {k K : Type} [Field k] [Field K] [Algebra E k] [IsAlgClosed k] [Algebra.IsAlgebraic E k]
  [Algebra k K] [IsFunctionField k K] [Algebra C'.field K]
  {N g : ℕ} {D : BranchedCover k K N g} {s : ℕ} (h : IsConstantExtension E C'.field k K)
include h

/-- **The difference `d₂ - d₁` is below `κ`.** Let `D` present the curve over an algebraic closure
of `E` as a cover of the line by a function `x` on `C'`, and let `d₁`, `d₂` be the Arakelov degrees
of `Γ(ω)` and `Γ(ω²)` on a nodal model (`detDegree`), divided by `[E : ℚ]`. Then `d₂ - d₁` is *below
`κ`* (`IsBelowKappa`): place by place it is nearly at most `κ = ω²` of each copy of `D`, a family
over `ℂ(t)^alg` with the same formulas. The cover is small (`IsSmall`), so that bases of the forms
have copies too. -/
theorem isBelowKappa_detDegree_sub (small : D.IsSmall s)
    (model : IsModel C' f i) (frame₁ : IsFrame C' f i 1 ξ₁ s₁ t₁)
    (frame₂ : IsFrame C' f i 2 ξ₂ s₂ t₂) (x_mem : D.x ∈ range (algebraMap C'.field K)) :
    D.IsBelowKappa s
      (detDegree C' 2 ξ₂ s₂ t₂ / finrank ℚ E - detDegree C' 2 ξ₁ s₁ t₁ / finrank ℚ E) := by
  -- Take `α = L₁ - L₂` for the logarithms of local volumes of small bases of weights one and two.
  obtain ⟨x, hx : Transcendental E x, x_eq⟩ := D.exists_transcendental h x_mem
  obtain ⟨r₁, φ₁, basis₁, mem₁⟩ := small.exists_basis 1 (by simp)
  obtain ⟨r₂, φ₂, basis₂, mem₂⟩ := small.exists_basis 2 (by simp)
  obtain ⟨L₁, first, degree₁⟩ :=
    exists_hasDegree_log_localVolume h hx x_eq one_pos basis₁ model frame₁
  obtain ⟨L₂, second, degree₂⟩ :=
    exists_hasDegree_log_localVolume h hx x_eq two_pos basis₂ model frame₂
  -- The degree of `α` is `d₂ - d₁`.
  refine ⟨fun w ↦ L₁ w - L₂ w, by simpa only [neg_sub_neg] using degree₁.lower.sub degree₂.upper,
    fun K' _ _ _ D' G copy ↦ ?_⟩
  -- On a copy `D'` the same fractions give bases. The same difference has the degree `κ`.
  have paired : range D.b ⊆ Prod.fst '' G := range_subset_iff.2 (mem_image_of_mem _ <| copy.b_mem ·)
  obtain ⟨φ₁', basis₁', same₁⟩ :=
    copy.exists_isPluricanonicalBasis (𝒮.one_le (s + 100)) paired mem₁ basis₁
  obtain ⟨φ₂', basis₂', same₂⟩ :=
    copy.exists_isPluricanonicalBasis (𝒮.two_le (s + 100)) paired mem₂ basis₂
  let L' (v : GeometricField.Place) (n) {r} (φ' : Fin r → K') :=
    log (NormedLattice.wedgeNorm Ω (canonicalNorm v.abs D'.x n) φ')
  have degree : (places ℂ).DegreeLE (fun v ↦ L' v 1 φ₁' - L' v 2 φ₂') (kappaDegree D'.x) := by
    simpa only [neg_sub_neg] using! (basis₁'.hasDegree_log_wedgeNorm D'.transcendental).upper.sub
      (basis₂'.hasDegree_log_wedgeNorm D'.transcendental).lower
  refine ⟨_, degree, fun ε v w hw close ↦ ?_⟩
  -- Up to errors, `L₁` is at most and `L₂` at least its counterpart at the close place `v`.
  have upper : L₁ w ≤ L' v 1 φ₁' + 𝒮 (s + 120) * ε + D.logDistanceSum w / 𝒮 (s + 139) :=
    (close.log_localVolume_le v.isNonarchimedean (𝒮.one_le _) basis₁ same₁ (first w hw)).2
  have lower : L' v 2 φ₂' ≤ L₂ w + 𝒮 (s + 120) * ε :=
    (close.log_localVolume_le v.isNonarchimedean (𝒮.two_le _) basis₂ same₂ (second w hw)).1
  have error : 2 * 𝒮 (s + 120) * ε ≤ 𝒮 (s + 900) * ε :=
    mul_le_mul_of_nonneg_right (by small) close.pos.le
  linear_combination upper + lower + error

/-- **A multiple of the node sum is below `κ`.** Let `D` present the curve over an algebraic closure
of `E` as a cover of the line, and let `δ = ∑ m log N 𝔓` over the geometric nodes, of thickness `m`,
of a stable model. Then `(g - 1) δ / ((2 g + 1) [E : ℚ])` is *below `κ`* (`IsBelowKappa`): place by
place it is nearly at most `κ = ω²` of each copy of `D`, a family over `ℂ(t)^alg` with the same
formulas. For on such a family `g - 1` times the total thickness of the nodes is at most
`(2 g + 1) κ`, by Noether's formula and the slope inequality
(`exists_isGlobalDepthBound_degreeLE`). -/
theorem isBelowKappa_nodeSum (stable : IsStable C' f i) :
    D.IsBelowKappa s ((g - 1) / (2 * g + 1) * (nodeSum f / finrank ℚ E)) := by
  -- Let `c = (g - 1) / (2 g + 1)`. Compare `c` times the thickness of the nodes, place by place,
  -- with `c` times that on a copy over `ℂ(t)^alg`, whose degree is at most `κ`.
  set c : ℝ := (g - 1) / (2 * g + 1)
  have two_le : (2 : ℝ) ≤ g := mod_cast D.two_le
  have ⟨c_nonneg, c_le⟩ : c ∈ Icc (0 : ℝ) 1 :=
    unitInterval.div_mem (by linarith) (by positivity) (by linarith)
  let δ (l : HeightOneSpectrum (𝓞 E)) : ℝ := ∑ᶠ q : Node f l.asIdeal, (q.1.2 : ℝ)
  -- Take the function `α` that is `0` at infinity, and `c δ l` times `-log |π|` above a prime `l`.
  have finite : δ.HasFiniteSupport := hasFiniteSupport_finsum_node stable.1
  obtain ⟨α, degree, α_eq⟩ := exists_hasDegree_placeAverage k (c * ·.divisorSize δ)
  have nodeSum_eq : nodeSum f / finrank ℚ E = primeAverage δ := by
    simp only [nodeSum, primeAverage, δ, finsum_mul, HeightOneSpectrum.logNorm]
  refine ⟨α, by simpa [nodeSum_eq] using degree.lower, fun K' _ _ _ D' G _ ↦ ?_⟩
  -- On a copy `D'`, which has the same genus, take `c` times the total thickness `δ'`.
  obtain ⟨δ', models, degree'⟩ :=
    exists_isGlobalDepthBound_degreeLE D'.transcendental D'.two_le_genus
  rw [D'.genus_eq] at degree'
  refine ⟨_, degree', fun ε v w hw copy ↦ ?_⟩
  -- Let `w` be `ε`-close to `v`, and lie above the place `l`. The thickness at `l` is nearly at
  -- most `δ' v`.
  have ε_pos := copy.pos
  obtain ⟨l, below⟩ := hw.exists_liesOver E
  have thickness : l.divisorSize δ ≤ δ' v + 𝒮 (s + 900) * ε := by
    obtain _ | l := l
    · -- At infinity there are no nodes.
      simpa using by positivity [models.nonneg v]
    -- As `w` is close to `v`, the bound `δ' v` for depths passes to each stable model `M` of the
    -- curve, where it bounds the total thickness of the nodes above the prime `l`.
    obtain ⟨M', hM' : M'.IsStable ∅, bounds : M'.BoundsDepths (δ' v)⟩ := models v
    exact sum_thickness_le h below stable fun M hM ↦ copy.boundsDepths hM hM' (by omega) bounds
  calc α w = c * l.divisorSize δ := α_eq below
    _ ≤ c * δ' v + c * (𝒮 (s + 900) * ε) := by grw [thickness, mul_add]
    _ ≤ c * δ' v + 𝒮 (s + 900) * ε := by
        grw [mul_le_of_le_one_left (b := 𝒮 (s + 900) * ε) (by positivity) c_le]
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

end Cover

/-! ### The inequalities

Sizes of equations are measured by the fast growing sequence `𝒮`, and each step of elimination
raises its index by a fixed number. The sequence has to grow at least like a tower of exponentials,
and the proof applies it twice. Here `𝒮` is a row of Ackermann's function `ack`. -/

variable {F : Type} [Field F] [NumberField F] [Algebra F E]
  {C : SmoothCurve F} (hg : 2 ≤ C.genus) (stable : IsStable C' f i)
  {p : C'.X ⟶ C.X} (base : SmoothCurve.IsBaseChange p)
include hg stable base

/-- **An inequality of arithmetic Bogomolov–Miyaoka–Yau type, with the bound for the nodes.** It
bounds `d₂ - d₁` in place of Arakelov's `ω²`. Let `C` have genus `g ≥ 2`, let
`g + [F : ℚ] ≤ s`, and let `f` be a stable model of the base change `C'` of `C` to `E`. Then
`d₂ - d₁` and `(g - 1) δ / (2 g + 1)` are at most the main term
`M = ((2 g - 2) log |D_F| + ∑ τ_l log N l) / [F : ℚ]` (`kappaBound`) plus the error
`(M + 𝒮 (𝒮 (s + 6430))) / s`. Here `dⱼ` is the arithmetic degree of `Γ(ωʲ)` and `δ` the sum of
`m log N 𝔓` over the geometric nodes, both divided by `[E : ℚ]`, and `τ_l = reductionWeight C l`;
the numeral adds up the shifts of the index of `𝒮 = ack 5` in the steps of elimination. The degrees
are computed from independent global sections of full rank (`IsFrame`), with twice Lebesgue measure
at infinity (the argument `2` of `detDegree`). -/
theorem detDegree_sub_le_and_nodeSum_le (frame₁ : IsFrame C' f i 1 ξ₁ s₁ t₁)
    (frame₂ : IsFrame C' f i 2 ξ₂ s₂ t₂) {s : ℕ} (hs : C.genus + finrank ℚ F ≤ s) :
    max (detDegree C' 2 ξ₂ s₂ t₂ / finrank ℚ E - detDegree C' 2 ξ₁ s₁ t₁ / finrank ℚ E)
        ((C.genus - 1) / (2 * C.genus + 1) * (nodeSum f / finrank ℚ E)) ≤
      kappaBound C + (kappaBound C + 𝒮 (𝒮 (s + 6430))) / s := by
  -- Both numbers are below `κ` for a small cover whose numbers are moduli, so the canonical class
  -- inequality bounds them. One geometric function field `K` serves the curve and its base change.
  obtain ⟨π, extension⟩ : ∃ π, IsConstantExtension F C.field E C'.field π :=
    ⟨_, base.isConstantExtension⟩
  let k := AlgebraicClosure E
  obtain ⟨K, _, _, _, _, hF : IsConstantExtension F C.field k K (algebraMap _ K)⟩ :=
    Curve.exists_isConstantExtension F C.field k
  -- The pull-back `π` of functions lifts: `K` contains the function field of `C'`, through `ψ`.
  obtain ⟨ψ, hE : IsConstantExtension E C'.field k K ψ,
      comp_eq : ψ.comp π = algebraMap C.field K⟩ :=
    extension.exists_lift (F' := k) (by rwa [← IsScalarTower.algebraMap_eq])
  algebraize [ψ]
  -- Take a cover `D` defined over `F`, with small formulas over its branch values, which are
  -- moduli of the curve. Sizes are measured on the scale `𝒮 = ack 5`.
  have s_le : s ≤ 𝒮 s := 𝒮.strictMono.le_apply
  have genus_eq : C.genus = genus F C.field := C.genus_eq_genus_field
  obtain ⟨r, ξ, τ, t, A, hτ : Shafarevich.HasModuli 𝒮 (s + 515) 3 A ξ τ fun _ ↦ t⟩ :=
    exists_hasModuli (s := s) (hg.trans_eq genus_eq) (by omega)
  obtain ⟨N, D, rational : D.IsDefinedOver F C.field, small : D.IsSmall (s + 5000),
      moduli : range D.b ⊆ moduliOfSize k D.x (𝒮 (s + 5000)), -⟩ :=
    exists_branchedCover hg genus_eq.symm hF hτ
  -- The map of the cover is a function `x` on `C`, hence on `C'`.
  have x_mem : D.x ∈ range ψ :=
    range_comp_subset_range π ψ (by simpa [← comp_eq] using rational.x_mem)
  -- The canonical class inequality bounds every number `a` below `κ`. It shifts the index
  -- `s + 5000` of the size of `D` by `1430`.
  have bounded {a} (ha : D.IsBelowKappa (s + 5000) a) :
      a ≤ kappaBound C + (kappaBound C + 𝒮 (𝒮 (s + 6430))) / s :=
    D.canonical_class_inequality_of_isSmall rational small (by small [hs.trans s_le]) moduli ha
      (by omega) (by small [s_le])
  exact max_le (bounded (isBelowKappa_detDegree_sub hE small stable.1 frame₁ frame₂ x_mem))
    (bounded (isBelowKappa_nodeSum hE stable))

end CanonicalClass
