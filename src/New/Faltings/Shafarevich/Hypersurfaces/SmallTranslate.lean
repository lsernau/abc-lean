import Lib.Elimination.Root.FieldOfDefinition
import Lib.Projective.Hypersurface.LogModuli
import Lib.Projective.Hypersurface.TwistDescent
import New.Faltings.Shafarevich.ModuliHeight

/-!
# A translate of small height of a form that is smooth outside `S`

This folder proves the effective Shafarevich theorem for smooth hypersurfaces. The theorem is in
`Main`; this file, to be read first, has the height bound behind it. Let `y` be a form of degree
`d ≥ 3` in `n` variables over a number field `K`, integral with smooth reduction at all primes
outside a finite set `S`. The main result `exists_pullback_mem_lowNumbersOfLevel` finds
`γ ∈ GL_n(K)` such that the coefficients of `y ∘ γ` have height at most
`([K : ℚ] + 2) ^ c * cond S`, where `c` depends only on `n + d`.

The coefficients of `y` are a point `z`, generic up to a high level, of a small variety over `ℚ`,
whose generic point `X.x` is a form over a function field. Some translate of this form is small over
a few independent `GL_n`-invariants `τ`, its moduli; for plane cubics one can think of `τ = j`. A
Hodge metric gives many forms `g (dτ) ^ l` with logarithmic poles along the discriminant locus.
Poles are measured on the variety of coefficients, where
`ω = (dj)⁶ / (j⁴ (j - 1728)³)` and `j ω` are such forms (`Hypersurface.LogModuli`). So
the values `z τ` have height linear in the conductor (`New.Faltings.Shafarevich.ModuliHeight`). The
form `y` has a translate over the algebraic closure that is small over these values
(`exists_hasSmallTranslate_lowNumbersOfLevel`), and Galois descent brings it down to `K`.

## Glossary

* conductor, `cond S`: the number `1 + ∑_{v ∈ S} log N v + log |D_K|`.
* scale, level (`GrowthScale`): a fast growing sequence `𝓈`; a quantity at most `𝓈 s` has level `s`.
  `𝓈.Absorbs f` says that applying `f` costs one level, and `ack m` is a row of Ackermann's
  function. Offsets such as `s + 340` only count steps; only their order matters.
* `𝓈.exp (X + 2)`: the scale `(X + 2) ^ 𝓈 s` of bounds that are polynomial in `X`.
* small: algebraic, by equations whose degree and height are bounded in terms of `n + d`. A small
  root over `W` (`smallPolyRoots g W`) is a root of an integer polynomial in one variable and
  elements of `W`, of degree at most `g` and length at most `2 ^ g` (of size `g`), that is nonzero
  once these elements are put in.
* small function (`smallFunctions`): a small root over the chosen transcendence basis.
  `IsSmallModel` says that the generators of a function field are few and small.
* small family (`IsSmallFamily`): few small roots over given numbers and few indeterminates; a
  family of functions, not of varieties.
* generic up to level `t` (`IsGenericAtLevel`): said of a specialization that is defined on all
  functions of level `t`, so that it creates no small equation between small functions
  (`IsGenericUpTo`).
* form (`Form K n d`): the vector of coefficients, indexed by the monomials `Exponent n d`.
* translate (`Form.pullback`): the form `F ∘ g` for `g ∈ GL_n`; small (`HasSmallTranslate`) if its
  coefficients are small roots. The definition asks for such a `g` over each algebraically closed
  extension.
* smooth over `O` (`IsSmoothOver`): integral, with smooth reduction; smooth at `v` if `O` is the
  valuation ring of `v`. The valuation rings over which the form is not smooth are the boundary,
  the discriminant locus.
* moduli (`moduli`): the `GL_n`-invariants of a form, defined as the elements that are constant for
  every derivation that moves the form along its orbit.
* log moduli (`IsAlgebraicOverFormRatios`): functions `τ` algebraic over the ratios of the forms `g
  (dτ)^m` with logarithmic poles along the boundary; small moduli (`IsAlgebraicOverTensorRatios`) if
  the `τ` are independent and small, and small `g` suffice.
* low number (`lowNumbersOfLevel`): a number of absolute height at most
  `([K : ℚ] + 2) ^ 𝓈 s * cond S`.
-/

open MvPolynomial NumberField IsDedekindDomain Module Hypersurface Size Matrix Set FunctionField

namespace Shafarevich.Hypersurface

variable {n d s : ℕ} {𝓈 : GrowthScale} (size : n + d ≤ 𝓈 s) (hd : 3 ≤ d)
include size hd

/-- **The parameters of a small translate can be removed.** An integer polynomial has *size* `e` if
its degree is at most `e` and its length at most `2 ^ e`; the sizes are terms of a fast-growing
sequence `𝓈` (`absorbs`) with `n + d ≤ 𝓈 s`. Let `x` be a smooth form over `F` of degree `d ≥ 3` in
`n` variables, and let `τ` consist of roots of polynomials of size `𝓈 s` in `x`. Suppose that the
coefficients of a translate of `x` over an extension `K` are roots of polynomials of size `𝓈 s` in
`τ` and in boundedly many parameters that are algebraically independent over `F` (`IsSmallFamily`).
Let the specialization `v` of `F`, to a field of characteristic zero, have a finite value at all
roots of polynomials of size `𝓈 (s + 91)` in `x` (`IsGenericUpTo`); an embedding is an example.
Then, over each algebraically closed extension, some translate of `v ∘ x` has coefficients that are
roots of polynomials of size `𝓈 (s + 110)` in `v ∘ τ` alone. -/
theorem HasSmallTranslate.of_isSmallFamily (absorbs : 𝓈.Absorbs id) {F K L : Type} [Field F]
    [Field K] [Field L] [CharZero L] [Algebra F K] {x : Form F n d} (smooth : x.IsSmooth)
    {p : ℕ} {τ : Fin p → F} (small : range τ ⊆ smallPolyRoots (𝓈 s) (range x)) {g : GL (Fin n) K}
    (family : IsSmallFamily 𝓈 s (range τ) (range (Form.pullback g.val (algebraMap F K ∘ x))))
    {v : Specialization F L} (tame : v.IsGenericUpTo (𝓈 (s + 91)) (range x)) :
    HasSmallTranslate (v ∘ x) (𝓈 (s + 110)) (range (v ∘ τ)) := by
  -- Take an extension `π` of `v` that is generic on the set `W` of `x` and the parameters `u`. It
  -- sends `u` to small integers, so small roots over `Y` and `u` go to ones over `v '' Y`.
  intro E _ _ _
  have : CharZero E := Algebra.charZero_of_charZero L E
  set ι := algebraMap F K
  set y := Form.pullback g.val (ι ∘ x)
  obtain ⟨m, u, free, few_u, root : range y ⊆ smallPolyRoots (𝓈 s) (ι '' range τ ∪ range u)⟩ :=
    family.exists_parameters
  let W := ι '' range x ∪ range u
  obtain ⟨π, above, generic, drop⟩ : ∃ π : Specialization K E, π.LiesOver v ∧
      π.IsGenericUpTo (𝓈 (s + 70)) W ∧ ∀ Y ⊆ smallPolyRoots (𝓈 (s + 70)) (range x),
        ∀ a ∈ smallPolyRoots (𝓈 (s + 70)) (ι '' Y ∪ range u),
          π a ∈ smallPolyRoots (𝓈 (s + 110)) (algebraMap L E '' (v '' Y)) :=
    tame.exists_liesOver_map_mem_smallPolyRoots E absorbs
      (by small [card_exponent_le absorbs size]) free
  -- The smooth forms `x` and `y` are small over `W`, and so is the isomorphism `g` between them.
  let U := smallPolyRoots (𝓈 (s + 60)) W
  have x_small (α) : ι (x α) ∈ smallPolyRoots (𝓈 (s + 20)) W :=
    mem_smallPolyRoots_of_mem (.inl ⟨_, ⟨α, rfl⟩, rfl⟩)
  have y_small (α) : y α ∈ smallPolyRoots (𝓈 (s + 20)) W :=
    mem_smallPolyRoots_of_subset_smallPolyRoots absorbs (root ⟨α, rfl⟩)
      (image_union_subset_smallPolyRoots small)
  have g_small : ∀ i j, g i j ∈ U :=
    entry_mem_smallPolyRoots absorbs hd (by small) (smooth.comp ι) x_small y_small
  -- So `π` respects the equations `y = x ∘ g`: the value of `y` is a translate of that of `x`.
  have alike : SameSmallRelations (𝓈 (s + 6)) (U.graphOn π) :=
    (generic.of_subset_smallPolyRoots (s := s + 7) absorbs subset_rfl).sameSmallRelations
  have graph {a} (ha : a ∈ smallPolyRoots (𝓈 (s + 20)) W) : (a, π a) ∈ U.graphOn π :=
    ⟨a, mem_smallPolyRoots_of_le ha (by omega), rfl⟩
  obtain ⟨ne, translate⟩ :
      (g.val.map π).det ≠ 0 ∧ Form.pullback (g.val.map π) (π ∘ ι ∘ x) = π ∘ y :=
    pullback_eq_of_sameSmallRelations size alike (fun α ↦ graph (x_small α))
      (fun i j ↦ ⟨_, g_small i j, rfl⟩) fun α ↦ graph (y_small α)
  have value : π ∘ ι ∘ x = algebraMap L E ∘ v ∘ x :=
    funext fun α ↦ (above _ (tame.subset ⟨α, rfl⟩)).2
  -- Its coefficients are the values of small roots over `τ` and `u`, so they are small over
  -- `v ∘ τ`.
  have value_small (α) :
      π (y α) ∈ smallPolyRoots (𝓈 (s + 110)) (algebraMap L E '' (v '' range τ)) :=
    drop (range τ) (by small) (y α) (mem_smallPolyRoots_of_le (root ⟨α, rfl⟩) (by omega))
  refine ⟨.mkOfDetNeZero _ ne, fun α ↦ ?_⟩
  rw [← value, GeneralLinearGroup.val_mkOfDetNeZero, translate, range_comp]
  exact value_small α

/-- **Moduli of the generic form.** The bounds are terms of a fast-growing sequence `𝓈` (`absorbs`),
and the offsets only count algebraic steps. Let the coefficients `X.x` of a smooth form of degree
`d ≥ 3` in `n` variables, `n + d ≤ 𝓈 s`, generate a function field `K / ℚ`, with equations of size
(degree and logarithmic height) at most `𝓈 s`, and let there be at most `𝓈.dim s` coefficients
(`IsSmallModel`). Then there are `p ≤ 𝓈 s` independent `GL_n`-invariants `τ` of size `𝓈 (s + 200)`
that serve as coordinates on the space of orbits, as `j` does for plane cubics. That is, let all
roots of polynomials of size `𝓈 (s + 321)` in `X.x` be defined at a point `w` in characteristic
zero. Then over
algebraically closed fields some translate of the form `w ∘ X.x` has coefficients that are roots of
polynomials of size `𝓈 (s + 340)` in the values `w ∘ τ`. -/
theorem exists_moduli_hasSmallTranslate (absorbs : 𝓈.Absorbs id) {K : Type} [Field K] [CharZero K]
    {X : AffineModel ℚ K (Exponent n d)} (hX : X.IsSmallModel 𝓈 s)
    (smooth : Form.IsSmooth X.x) :
    ∃ p ≤ 𝓈 s, ∃ τ : Fin p → K, AlgebraicIndependent ℚ τ ∧ (∀ i, τ i ∈ moduli X.x) ∧
      range τ ⊆ X.smallFunctions 𝓈 (s + 200) ∧
      ∀ {L : Type} [Field L] [CharZero L] {w : Specialization K L},
        w.IsGenericUpTo (𝓈 (s + 321)) (range X.x) →
          HasSmallTranslate (w ∘ X.x) (𝓈 (s + 340)) (range (w ∘ τ)) := by
  -- A generic translate `G` is a small family over the set `C` of moduli that are small over `X.x`.
  let C := smallPolyRoots (𝓈 (s + 96)) (range X.x) ∩ moduli X.x
  obtain ⟨Ω, _, _, g, over_C⟩ := exists_isSmallFamily_pullback (F := X.x) absorbs size
  set G := Form.pullback g.val (algebraMap K Ω ∘ X.x)
  change IsSmallFamily 𝓈 (s + 73) C (range G) at over_C
  -- These are small functions, so they, and `G`, are small over a basis `τ` among them.
  have C_small : C ⊆ X.smallFunctions 𝓈 (s + 200) := fun a ha ↦
    mem_smallPolyRoots_of_subset_smallPolyRoots absorbs ha.1 (range_subset_iff.2 hX.x_mem)
  obtain ⟨p, τ, independent : AlgebraicIndependent ℚ τ, τ_mem : range τ ⊆ C,
      over_τ : C ⊆ smallPolyRoots (𝓈 (s + 210)) (range τ)⟩ :=
    (hX.mono le_self_add).exists_algebraicIndependent_subset C_small
  have p_le : p ≤ 𝓈 s := by simpa using hX.card_le_of_algebraicIndependent independent
  have family : IsSmallFamily 𝓈 (s + 230) (range τ) (range G) :=
    (over_C.mono (by omega) le_rfl le_rfl).of_subset_smallPolyRoots absorbs over_τ
  -- The `τ` are small over `X.x`, so removing the parameters of this family costs `110` levels.
  exact ⟨p, p_le, τ, independent, fun i ↦ (τ_mem ⟨i, rfl⟩).2, τ_mem.trans C_small,
    .of_isSmallFamily (by small) hd absorbs smooth (by small [τ_mem.trans inter_subset_left])
      family⟩

/-- **With good reduction a translate is small over few numbers of low height.** Let the
coefficients `X.x` of a form of degree `d ≥ 3` in `n` variables, `n + d ≤ 𝓈 s`, generate a function
field `K / ℚ`, with equations of size (degree and logarithmic height) at most `𝓈 s`, and let there
be at most `𝓈.dim s` coefficients (`IsSmallModel`). Let all functions of size `𝓈 (s + 3200)` be
defined at the point `z` over a number field `L` (`tame`), and let the form `z ∘ X.x` be integral
and smooth at the primes outside `S`. Then there are `p ≤ 𝓈 s` numbers `c` of absolute height at
most `([L : ℚ] + 2) ^ 𝓈 (s + 4200) * cond S` such that, over algebraically closed fields, some
translate of this form has coefficients that are roots of polynomials of size `𝓈 (s + 340)` in `c`.
Here `cond S = 1 + ∑_{v ∈ S} log N v + log |D_L|`. In the proof the numbers are the values of
coordinates `τ` on the space of `GL_n`-orbits, like `j` for plane cubics. The weight of the forms
`g (dτ) ^ l` that bound their height is bounded only by row `6` of Ackermann's function, so `𝓈` must
grow at least as fast as the iterates of this row (`strong`). -/
theorem exists_hasSmallTranslate_lowNumbersOfLevel (strong : 𝓈.Absorbs (ack 6)) {K L : Type}
    [Field K] [CharZero K] [Field L] [NumberField L] {X : AffineModel ℚ K (Exponent n d)}
    {z : Specialization K L} (tame : X.IsGenericAtLevel 𝓈 s (s + 3200) z)
    {S : Finset (HeightOneSpectrum (𝓞 L))}
    (good : ∀ v ∉ S, IsSmoothOver v.valuationRing (z ∘ X.x)) :
    ∃ p ≤ 𝓈 s, ∃ c : Fin p → L, range c ⊆ lowNumbersOfLevel S 𝓈 (s + 4200) ∧
      HasSmallTranslate (z ∘ X.x) (𝓈 (s + 340)) (range c) := by
  -- The point meets the discriminant locus `Δ` only at primes of `S`. So `Δ` misses the trivial
  -- valuation ring, that is, the generic form is smooth.
  let Δ := {O | ¬ IsSmoothOver O X.x}
  have meets : X.MeetsBoundaryOnlyAt 𝓈 (s + 200) Δ z S :=
    tame.meetsBoundaryOnlyAt_singular size (fun _ ↦ tame.x_mem) (by omega) good
  have generic : IsSmoothOver ⊤ X.x := of_not_not (meets.hasPolesAlong ⊤ (by simp [subset_def]))
  -- It has moduli `τ`. The form and its value at `z` have translates that are small over them.
  obtain ⟨p, p_le : p ≤ 𝓈 s, τ, independent : AlgebraicIndependent ℚ τ,
      invariant : ∀ i, τ i ∈ moduli X.x, τ_small : range τ ⊆ X.smallFunctions 𝓈 (s + 200),
      translate⟩ :=
    exists_moduli_hasSmallTranslate size hd tame.absorbs tame.toIsSmallModel generic.isSmooth
  have at_generic : HasSmallTranslate X.x (𝓈 (s + 340)) (range τ) :=
    translate (Specialization.isGenericUpTo_ofRingHom (.id K))
  replace tame : X.IsGenericAtLevel 𝓈 (s + 200) (s + 3200) z := tame.mono le_self_add
  have at_z : HasSmallTranslate (z ∘ X.x) (𝓈 (s + 340)) (range (z ∘ τ)) :=
    translate (tame.isGenericUpTo (range_subset_iff.2 tame.x_mem))
  -- By the Hodge metric they are log moduli, of a small weight `l`.
  obtain ⟨l, l_le, log_moduli⟩ : ∃ l ≤ ack 6 (p + 3), IsAlgebraicOverFormRatios ℚ l Δ τ :=
    isAlgebraicOverFormRatios hd X.fg generic.isSmooth independent invariant at_generic
  have l_small : l ≤ 𝓈 (s + 200) := by small [l_le.trans (strong (s + 2) _ (by small))]
  -- Small forms suffice, so the values of `τ` are low numbers.
  have weak : 𝓈.Absorbs (ack 4) := strong.of_ack_le (by norm_num)
  have small_moduli : X.IsAlgebraicOverTensorRatios 𝓈 (s + 200) Δ τ :=
    tame.isAlgebraicOverTensorRatios_of_formRatios weak τ_small independent meets.hasPolesAlong
      log_moduli l_small
  exact ⟨p, p_le, z ∘ τ,
    range_subset_iff.2 (tame.moduli_mem_lowNumbersOfLevel weak meets small_moduli), at_z⟩

omit size in
/-- **A form with smooth reduction outside `S` has a translate of small height.** Let `y` be a form
of degree `d ≥ 3` in `n` variables over `K` that is integral and smooth at every prime outside `S`,
and let applying `ack 6` cost one level of the scale `𝓈`. Then some translate by `γ ∈ GL_n(K)` has
coefficients of absolute height at most
`([K : ℚ] + 2) ^ 𝓈 (𝓈 (n + d + 40)) * cond S`. The level is itself a value of the scale
because the level of the small variety through `y` grows with the number of coefficients of `y`. -/
theorem exists_pullback_mem_lowNumbersOfLevel (strong : 𝓈.Absorbs (ack 6)) {K : Type}
    [Field K] [NumberField K]
    {S : Finset (HeightOneSpectrum (𝓞 K))} {y : Form K n d}
    (smooth : ∀ v ∉ S, IsSmoothOver v.valuationRing y) :
    ∃ γ : GL (Fin n) K, ∀ α, y.pullback γ α ∈ lowNumbersOfLevel S 𝓈 (𝓈 (n + d + 40)) := by
  -- The form is the value `y = z ∘ X.x` of the coordinates of an affine model `X` of bounded level
  -- `t` at a point `z` that is generic up to a high level.
  have absorbs := strong.id_of_ack
  have size : n + d ≤ 𝓈 (n + d) := 𝓈.strictMono.le_apply
  have card : Nat.card (Exponent n d) ≤ 𝓈 (n + d + 5) :=
    Nat.card_eq_fintype_card.trans_le (card_exponent_le absorbs size)
  -- The values of the moduli are low `4200` levels above `t`, and Galois descent costs `152` more.
  obtain ⟨t, ⟨le_t, t_le⟩, F, _, _, X, z,
      tame : X.IsGenericAtLevel 𝓈 t (t + 3200) z, rfl : z ∘ X.x = y, -⟩ :=
    AffineModel.exists_isGenericAtLevel_comp_eq ℚ (s := n + d + 6) absorbs
      (absorbs.le_dim_succ_of_le_size card) 3200 y
  obtain ⟨_, rfl⟩ := Algebra.exists_charZero_eq_toRatAlgebra F
  have level : t + 4352 ≤ 𝓈 (n + d + 40) := by
    grw [t_le, card]
    small
  -- The form has a translate that is small over few low numbers `c`.
  have vars : n + d ≤ 𝓈 t := by small
  obtain ⟨p, p_le : p ≤ 𝓈 t, c, low : range c ⊆ lowNumbersOfLevel S 𝓈 (t + 4200),
      translate : HasSmallTranslate (z ∘ X.x) (𝓈 (t + 340)) (range c)⟩ :=
    exists_hasSmallTranslate_lowNumbersOfLevel vars hd strong tame smooth
  -- So the translate descends to `K`; both facts are used at the common level `t + 4200`.
  have defined : HasSmallTranslate (z ∘ X.x) (𝓈 (t + 4200)) (range c) :=
    fun E _ _ _ ↦ (translate E).imp fun _ root α ↦ mem_smallPolyRoots_of_le (root α) (by omega)
  obtain ⟨γ, descends⟩ : ∃ γ : GL (Fin n) K,
      ∀ α, Form.pullback γ.val (z ∘ X.x) α ∈ lowNumbersOfLevel S 𝓈 (t + 4352) :=
    defined.exists_pullback_mem_lowNumbersOfLevel absorbs hd (by small) smooth low
  exact ⟨γ, fun α ↦ lowNumbersOfLevel_mono level (descends α)⟩

end Shafarevich.Hypersurface
