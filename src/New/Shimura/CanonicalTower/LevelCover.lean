import New.Shimura.CanonicalTower.LevelDetection
import Lib.Hermitian.Model.Marking
import Lib.Automorphic.Tower.Point
import New.Shimura.SmallForms.SmallBase
import New.Shimura.CanonicalTower.Small

/-!
# Level covers of canonical towers

This file constructs the covers of a small tower (`CongruenceTower.IsSmall`), like `Y(2 ^ j M) →
Y(M)`, that step 15 (Dichotomy) needs; the glossary is in `CanonicalTower.Small`. Let `θ = (θ_i)` be
its projective model of `Γ(M)\X`. A *symmetry* is an automorphism of its ring of forms of all
levels, with a matrix `a ∈ GL_n(𝔸_f)`; a *deck transformation* has `a ≡ 1` modulo `M`; *denominator*
`q` means that `q a` and `q a⁻¹` are integral. A *boundary coordinate* `θ_b` is the first coordinate
of a chart (`WronskianChart`); its powers turn all forms of level `M` into polynomials in `θ`.

**Main result** (`IsSmall.hasLevelCovers`, at the end). For each `j` there is a finite cover of
degree polynomial in `2 ^ j`, unramified off the boundary and an integer `N` of small logarithm,
whose points determine level structures modulo `2 ^ j`. That the `l`-adic tower is unramified
outside `l N`, for some `N`, is known (Klevdal, Patrikis, arXiv 2303.03863, Thm 1.3(1), under a
condition on the real rank); the bounds are the point here.

**Idea**, in the order of the sections.
1. Let `q` *detect* a factor `p`: an automorphism of the Lie algebra whose commutators with the
   adelic Hecke maps of denominator `q` are `1` modulo `L` is `1` modulo `L p`
   (`CanonicalTower.LevelDetection`). The coordinates
   of the cover are the images of the `θ_i` under at most `j` symmetries of denominator `q`, times
   powers of an integer `N`, of boundary coordinates and of their images. A deck transformation
   that fixes them is `1` modulo `M p ^ j`. The level covers take `p = 2`.
2. The cover is unramified at a place if each deck transformation `κ` that keeps the residues of the
   coordinates fixes them. As `3 q² ∣ M`, the conjugate `ψ⁻¹ κ ψ` by a symmetry of denominator `q`
   has level `3`. If this level acts freely modulo the place, the conjugate is a deck
   transformation, and induction on `j` applies.
3. The level `3` acts freely (Minkowski), so for any other `ψ` of this level the differences
   `ψ θ_i - θ_i` have no common zero off the boundary. By the Nullstellensatz a power of a boundary
   coordinate is a combination of them; this gives a relation of integral dependence over `ℚ̄`.
   The forms have small
   equations, so it holds over `ℤ[1 / N]` for the factorial `N` of a small number, hence modulo the
   places prime to `N` (`HasIntegralTranslates`).
4. The last section assembles the cover.

Letters: `N` is the integer of the bad places, `κ` and `ψ` are symmetries
(`T.κ` is the index type of `θ`). *Small* means bounded by a term `σ (s + c)` of a
`GrowthScale`, where `σ s` bounds the tower; the offsets `c` are crude counts of steps.
-/

open Matrix Set FiniteAdele Pointwise Size

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n p q N j d : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [h : T.IsCanonical]
  {ψ κ : T.Symmetry} {F : T.formRing} {b : T.κ} {Ω : Type} [Field Ω] {ξ : T.Point Ω}
  {O : ValuationSubring Ω} {σ : GrowthScale} {s : ℕ}

/-! ### Growth bounds

`IntegrallyDominates e d B F` says that `|F| ≤ max |B i| ^ d` at all valuations, and
`|F| ≤ 2 ^ e max |B i| ^ d` at all complex points. `IsIntegralOfGrowth e m B F` says the same with
the exponent `m`, and with `1` added to the `B i`; it holds for integer polynomials in `B` of degree
`m` and `ℓ¹`-norm `2 ^ e`.
-/

/-- If the coordinates dominate a form `F` in degree `d`, then at each point `x` the affine
coordinates `θ_i / θ_b` dominate the value `F / θ_b ^ d`. -/
theorem integrallyDominates_div {e : ℕ} (dominates : IntegrallyDominates e d T.coord F)
    (x : D.domain) (b : T.κ) :
    IntegrallyDominates e d (T.θ x · / T.θ x b) (evalForm (x, 1) F / T.θ x b ^ d) := by
  simpa [evalForm_coord, inv_mul_eq_div] using
    dominates.pow_mul_map (evalForm (x, 1)) (T.θ x b)⁻¹

/-! ### Iterated Hecke translates of the coordinates -/

variable (T q) in
/-- The *translates* of denominator `q`: the slashes `β⁻¹ θ_i = θ_i ∣ β` of the coordinates by the
rational automorphisms `β` of denominator `q`, and zero. These are forms; the translate
`ξ.translate ψ` of a point is `F ↦ ξ (ψ F)`. -/
def translates : Set T.formRing := insert 0
  {F | ∃ β : D.rationalGroup, HasDenominator q β.1.toAdelic ∧ ∃ i, β⁻¹ • T.coord i = F}

/-- The images `ψ θ_i` of the coordinates under a symmetry `ψ` of denominator `q` are translates. -/
theorem smul_coord_mem_translates (den : HasDenominator q ψ.adelicMatrix) (i) :
    ψ • T.coord i ∈ T.translates q := by
  -- A deck transformation changes neither the denominator nor the coordinates.
  obtain ⟨β, κ, deck, rfl⟩ : ∃ β, ∃ κ ∈ T.deckGroup, ψ = .hecke T β⁻¹ * κ :=
    inv_surjective.exists.1 ψ.exists_eq_hecke_mul_deckGroup
  have β_den : HasDenominator q (Symmetry.hecke T β).adelicMatrix := by
    simpa using den.inv.mul_left_of_mem deck
  exact .inr ⟨β, β_den, i, by rw [mul_smul, smul_coord_of_mem_deckGroup deck, Symmetry.hecke_smul]⟩

theorem coord_mem_translates (pos : 0 < q) (i) : T.coord i ∈ T.translates q :=
  .inr ⟨1, by simpa using hasDenominator_one pos, i, by simp⟩

theorem isHomogeneous_of_mem_translates (hF : F ∈ T.translates q) : IsHomogeneous 1 F := by
  obtain rfl | ⟨β, -, i, rfl⟩ := hF
  exacts [zero_mem _, (isHomogeneous_coord i).rat_smul _]

variable (q N) in
/-- `IsIteratedHeckeTranslate q N j F`: the form `F` is an *iterated Hecke translate* (for short, an
iterated translate) of length `j`, and so of degree `2 ^ j`. It arises from a coordinate `θ_i` in
`j` steps `G ↦ (N θ_b) ^ (deg G) · ψ G`, where `ψ` is a symmetry of denominator `q` and `θ_b` a
boundary coordinate; the factor keeps the form integral over `ℤ[θ]`. Those of length at most `j` are
the coordinates of the cover that determines level structures modulo `M p ^ j`. For a modular
curve they are, up to such factors,
the values of the `θ_i` at the ends of chains of isogenies. -/
inductive IsIteratedHeckeTranslate : ℕ → T.formRing → Prop
  | coord : ∀ i, IsIteratedHeckeTranslate 0 (T.coord i)
  | smul : ∀ {j F} (J : T.WronskianChart) {ψ : T.Symmetry}, HasDenominator q ψ.adelicMatrix →
    IsIteratedHeckeTranslate j F → IsIteratedHeckeTranslate (j + 1)
      ((N * T.coord (J 0)) ^ 2 ^ j * ψ • F)

/-- A deck transformation `κ` acts on the result of a step as `ψ⁻¹ κ ψ` acts on the form before
it. -/
theorem smul_step (deck : κ ∈ T.deckGroup) :
    κ • ((N * T.coord b) ^ d * ψ • F) = (N * T.coord b) ^ d * ψ • (ψ⁻¹ * κ * ψ) • F := by
  have constant : κ • (N : T.formRing) = N := map_natCast (MulSemiringAction.toRingHom _ _ κ) N
  simp [constant, smul_coord_of_mem_deckGroup deck, mul_smul]

namespace IsIteratedHeckeTranslate

variable (hF : IsIteratedHeckeTranslate q N j F)
include hF

theorem isHomogeneous : IsHomogeneous (2 ^ j) F := by
  induction hF with
  | coord i => exact isHomogeneous_coord i
  | @smul j _ _ ψ _ _ ih =>
    simpa [Nat.two_pow_succ] using
      (((isHomogeneous_algebraMap N).mul (isHomogeneous_coord _)).pow (2 ^ j)).mul (ih.smul ψ)

/-- A form that arises from a coordinate in `j` steps of denominator `q > 0` is fixed by the
symmetries that are `1` modulo `q ^ (2 j) M`. -/
theorem smul_eq_self_of_mem_congruenceGroup (pos : 0 < q)
    (level : κ ∈ T.congruenceGroup ((q ^ j) ^ 2 * T.M)) : κ • F = F := by
  induction hF generalizing κ with
  | coord i =>
    exact smul_coord_of_mem_deckGroup
      (FiniteAdele.congruenceSubgroup_anti (dvd_mul_left ..) level) i
  | @smul j G _ ψ den _ ih =>
    have conjugate : ψ⁻¹ * κ * ψ ∈ T.congruenceGroup ((q ^ j) ^ 2 * T.M) :=
      den.inv.conj_mem_congruenceSubgroup_of_sq_mul (by ring_nf at level ⊢; exact level)
    rw [smul_step (FiniteAdele.congruenceSubgroup_anti (dvd_mul_left ..) level), ih conjugate]

end IsIteratedHeckeTranslate

variable (T q N j) in
/-- The iterated Hecke translates of length `j`. The deck group permutes them. -/
def iteratedHeckeTranslates : SubMulAction T.deckGroup T.formRing where
  carrier := {F | IsIteratedHeckeTranslate q N j F}
  smul_mem' := by
    rintro ⟨κ, deck⟩ _ (i | ⟨J, den, hF⟩)
    · simpa [smul_coord_of_mem_deckGroup deck] using .coord i
    · rw [Subgroup.mk_smul, smul_step deck, ← mul_smul, mul_assoc, mul_inv_cancel_left]
      exact .smul J (den.mul_left_of_mem deck) hF

/-- There are finitely many iterated translates of denominator `q > 0` and length `j`. -/
theorem finite_iteratedHeckeTranslates (pos : 0 < q) :
    ∀ j, {F : T.formRing | IsIteratedHeckeTranslate q N j F}.Finite
  | 0 => (finite_range T.coord).subset (by rintro _ ⟨i⟩; exact ⟨i, rfl⟩)
  | j + 1 => by
    -- A shorter iterated translate `G` has a level, so it has finitely many images `ψ G`.
    let images (G : T.formRing) :=
      range fun ψ : {ψ : T.Symmetry // HasDenominator q ψ.adelicMatrix} ↦ ψ.1 • G
    have finite : (⋃ G ∈ {G | IsIteratedHeckeTranslate q N j G}, images G).Finite :=
      (finite_iteratedHeckeTranslates pos j).biUnion fun _ hG ↦ finite_range_smul pos
        (by positivity [T.M.pos]) fun _ ↦ hG.smul_eq_self_of_mem_congruenceGroup pos
    refine (finite_univ.image2 (fun b G ↦ (N * T.coord b) ^ 2 ^ j * G) finite).subset ?_
    rintro _ (_ | ⟨J, den, hG⟩)
    exact mem_image2_of_mem (mem_univ (J 0)) (mem_biUnion hG ⟨⟨_, den⟩, rfl⟩)

/-- Let the denominator `q` detect the factor `p` of the level (`DetectsLevel`), and let
`N > 0`. A symmetry that fixes all iterated translates of length at most `j` has a matrix congruent
to `1` modulo `M p ^ j`. -/
theorem mem_congruenceGroup_of_smul_eq (detects : D.DetectsLevel p q) (hN : 0 < N)
    (fixes : ∀ k ≤ j, ∀ {F : T.formRing}, IsIteratedHeckeTranslate q N k F → κ • F = F) :
    κ ∈ T.congruenceGroup (T.M * p ^ j) := by
  induction j generalizing κ with
  | zero => simpa using! mem_deckGroup_iff_smul_coord.2 fun i ↦ fixes 0 le_rfl (.coord i)
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    refine detects.mem_congruenceSubgroup
      κ.adelicMatrix_mem_autGroup fun a den ↦ ?_
    -- The conjugate by `x`, of denominator `q`, fixes the shorter iterated translates: cancel the
    -- power of a boundary coordinate.
    let x : T.Symmetry := .adelicHecke a
    have deck := mem_deckGroup_iff_smul_coord.2 fun i ↦ fixes 0 (by omega) (.coord i)
    obtain ⟨J⟩ : Nonempty T.WronskianChart := inferInstance
    refine ih (κ := x⁻¹ * κ * x) fun k le G hG ↦ ?_
    have step : (N * T.coord (J 0)) ^ 2 ^ k * x • (x⁻¹ * κ * x) • G =
        (N * T.coord (J 0)) ^ 2 ^ k * x • G :=
      (smul_step deck).symm.trans (fixes (k + 1) (by omega) (.smul J den hG))
    simpa [hN.ne', coord_ne_zero] using step

/-! ### Iterated Hecke translates modulo a place

A *point* of the tower (`Point`) is a ring homomorphism from the forms to a field, off the boundary.
Let `O` be a valuation ring of `Ω` and `ξ` a point over `Ω`. Its norm `|ξ|` (`Point.norm`) is the
largest valuation of a coordinate `ξ θ_i`. The point `ξ` is *integral* (`Point.IsIntegral`; for a
cover, *interior*) if it reduces to a point off the boundary, like an elliptic curve with integral
`j`. Forms `F`, `G` of degree `d` have *equal residues* at `ξ` if `|ξ F - ξ G| < |ξ| ^ d`. -/

variable (ξ O) in
/-- If the coordinates dominate `F` in degree `d`, then `|ξ F| ≤ |ξ| ^ d`. -/
theorem Point.valuation_le_norm_pow {e} (dominates : IntegrallyDominates e d T.coord F) :
    O.valuation (ξ F) ≤ ξ.norm O ^ d :=
  dominates.valuation_le_pow (O.valuation.comap ξ.toRingHom) ξ.norm_ne_zero
    ξ.valuation_coord_le_norm

/-- The forms `G i` have no common zero off the boundary, over any field. -/
def HasNoCommonZero {ι : Type} (G : ι → T.formRing) : Prop :=
  ∀ ⦃Ω⦄ [Field Ω] (η : T.Point Ω), ∃ i, η (G i) ≠ 0

variable (T q N) in
/-- Integrality and good reduction of the Hecke correspondences of denominator `q`, away from an
integer `N`, which also bounds the complex places. Let `F` run over the translates `ψ θ_i` of the
coordinates `θ_i` of `Γ(M)\X` by symmetries `ψ` of denominator `q`. First, `N θ_b F` is integral
over `ℤ[θ]` for each boundary coordinate `θ_b`. Second, families of such `F` that differ at all
points differ modulo the places prime to `N` at which a point reduces off the boundary. This bounds
the growth of the level covers and makes them unramified away from `N`.
-/
structure HasIntegralTranslates : Prop where
  /-- The denominator `q` is positive. -/
  denominator_pos : 0 < q
  /-- The integer `N` is positive. -/
  pos : 0 < N
  /-- `|N θ_b F| ≤ ‖θ‖²` at all valuation rings, and `|N θ_b F| ≤ 4 ^ N ‖θ‖²` at all complex
  places. -/
  integrallyDominates : ∀ (J : T.WronskianChart) {F}, F ∈ T.translates q →
    IntegrallyDominates (2 * N) 2 T.coord (N * (T.coord (J 0) * F))
  /-- Two finite families of translates that differ at all points have different residues at each
  point `ξ` that reduces off the boundary at a valuation ring `O` in which `N` is a unit. -/
  exists_norm_le {ι : Type} [Finite ι] {F F' : ι → T.formRing} :
    (∀ i, F i ∈ T.translates q) → (∀ i, F' i ∈ T.translates q) → HasNoCommonZero (F - F') →
    ∀ {Ω : Type} [Field Ω] {ξ : T.Point Ω} {O}, O.valuation N = 1 → ξ.IsIntegral O →
      ∃ i, ξ.norm O ≤ O.valuation (ξ (F i - F' i))

namespace HasIntegralTranslates

variable (good : T.HasIntegralTranslates q N)
include good

/-- An iterated translate `F` of degree `d = 2 ^ j` has `|F| ≤ ‖θ‖ ^ d` at all valuations and
`|F| ≤ (4 ^ N ‖θ‖) ^ d` at all complex places. -/
theorem integrallyDominates_of_isIteratedHeckeTranslate (hF : IsIteratedHeckeTranslate q N j F) :
    IntegrallyDominates (2 ^ j * (2 * N)) (2 ^ j) T.coord F := by
  induction hF with
  | coord i => exact .mono (.self _ i) (Nat.zero_le _)
  | @smul j G J ψ den _ ih =>
    -- Apply `ψ` and the scaling by `N θ_b` to the bound for `G`.
    let b := J 0
    have rest : IntegrallyDominates (2 ^ j * (2 * N)) (2 ^ j)
        (fun i ↦ N * (T.coord b * ψ • T.coord i)) ((N * T.coord b) ^ 2 ^ j * ψ • G) := by
      simpa only [mul_assoc] using!
        ih.pow_mul_map (MulSemiringAction.toRingHom _ _ ψ) (N * T.coord b)
    simpa [Nat.two_pow_succ, add_mul, mul_two] using
      rest.trans fun i ↦ good.integrallyDominates J (smul_coord_mem_translates den i)

variable (unit : O.valuation N = 1)
include unit

/-- At a place prime to `N`, a boundary coordinate `θ_b` and the translate `ξ ψ` of a point by a
symmetry of denominator `q` satisfy `|ξ θ_b| |ξ ψ| ≤ |ξ|²`, as the coordinates dominate
`N θ_b · ψ θ_i` in degree two. -/
theorem valuation_coord_mul_norm_translate_le (J : T.WronskianChart)
    (den : HasDenominator q ψ.adelicMatrix) :
    O.valuation (ξ (T.coord (J 0))) * (ξ.translate ψ).norm O ≤ ξ.norm O ^ 2 := by
  obtain ⟨i, largest⟩ := (ξ.translate ψ).exists_valuation_coord_eq_norm O
  simpa [unit, ← largest] using
    ξ.valuation_le_norm_pow O (good.integrallyDominates J (smul_coord_mem_translates den i))

/-- At a place prime to `N`, the translate of an integral point by a symmetry of denominator `q` is
integral and has the same norm. -/
theorem isIntegral_translate (integral : ξ.IsIntegral O) (den : HasDenominator q ψ.adelicMatrix) :
    (ξ.translate ψ).IsIntegral O ∧ (ξ.translate ψ).norm O = ξ.norm O := by
  have ⟨J, largest⟩ := integral
  have mem := smul_coord_mem_translates den
  -- Cancel the largest coordinate `θ_b` from `|ξ θ_b| |ξ ψ| ≤ |ξ|²`.
  have norm_le : (ξ.translate ψ).norm O ≤ ξ.norm O := by
    simpa [largest, sq, ξ.norm_pos] using
      good.valuation_coord_mul_norm_translate_le (ξ := ξ) unit J den
  -- The translates of the boundary coordinates have no common zero, so one of them is large.
  obtain ⟨I, large⟩ :
      ∃ I : T.WronskianChart, ξ.norm O ≤ O.valuation (ξ.translate ψ (T.coord (I 0))) := by
    simpa using good.exists_norm_le (fun I : T.WronskianChart ↦ mem (I 0)) (fun _ ↦ .inl rfl)
      (fun _ _ η ↦ by simpa using (η.translate ψ).exists_ne_zero) unit integral
  have le := (ξ.translate ψ).valuation_coord_le_norm (O := O) (I 0)
  exact ⟨⟨I, by order⟩, by order⟩

/-- **The level `3` acts freely modulo a place.** Standing hypotheses: the Hecke translates of the
coordinates `θ_i` have good reduction away from `N` (`HasIntegralTranslates`), and `N` is a unit of
the valuation ring `O`. Let the point `ξ` reduce off the boundary, put `|ξ| = max |ξ θ_i|`, and let
the matrix of the symmetry `ψ` be `1` modulo `3`. If `|ξ (ψ θ_i) - ξ θ_i| < |ξ|` for all `i`, then
the matrix is `1` modulo the level `M`: the symmetry is a deck transformation. -/
theorem mem_deckGroup_of_valuation_sub_lt (level : ψ ∈ T.congruenceGroup 3)
    (integral : ξ.IsIntegral O)
    (keeps : ∀ i, O.valuation (ξ (ψ • T.coord i) - ξ (T.coord i)) < ξ.norm O) :
    ψ ∈ T.deckGroup := by
  -- The differences `ψ θ_i - θ_i` vanish modulo the place, so they vanish at some point `η`.
  have pos := good.denominator_pos
  have den : HasDenominator q ψ.adelicMatrix := by
    simpa using (hasDenominator_one pos).mul_left_of_mem level
  have common : ¬ HasNoCommonZero ((ψ • T.coord ·) - T.coord) := fun differ ↦ by
    obtain ⟨i, far⟩ := good.exists_norm_le (smul_coord_mem_translates den)
      (coord_mem_translates pos) differ unit integral
    exact far.not_gt (by simpa using keeps i)
  obtain ⟨_, _, η, same : ∀ i, η (ψ • T.coord i) = η (T.coord i)⟩ := by
    simpa [HasNoCommonZero, sub_eq_zero] using common
  -- So `ψ` moves `η` as some deck transformation `κ` does, and the level `3` acts freely.
  obtain ⟨κ, deck, eq⟩ : ∃ κ ∈ T.deckGroup, η.translate ψ = η.translate κ :=
    η.exists_eq_translate (by simp [smul_zetaForm]) same
  have fixes : η.IsMultiple (η.translate (ψ * κ⁻¹)) :=
    IsScalarMultiple.of_forall_eq (by simp [η.translate_mul, eq])
  have trivial : ψ * κ⁻¹ = 1 := η.eq_one_of_mem_congruenceGroup fixes (mul_mem level
    (inv_mem (FiniteAdele.congruenceSubgroup_anti h.three_dvd deck)))
  rwa [mul_inv_eq_one.1 trivial]

/-- **Separation modulo a place.** Let the Hecke correspondences of denominator `q` have good
reduction away from `N`. Let `3 q²` divide the level `M` (`deep`), so that these correspondences
conjugate the level `M` into the level `3`, which acts freely. Let the point `ξ` reduce off the
boundary at a place prime to `N`. Let the deck transformation `κ` keep the residues at `ξ` of the
iterated translates `G` of each length `k ≤ j` (`IsIteratedHeckeTranslate`), forms of degree
`2 ^ k`: `|ξ (κ G) - ξ G| < |ξ| ^ 2 ^ k` with `|ξ| = max |ξ θ_i|`. Then `κ F = F` for each `F` of
length `j`. -/
theorem smul_eq_self_of_valuation_sub_lt (deep : q ^ 2 * 3 ∣ T.M.val)
    (hF : IsIteratedHeckeTranslate q N j F) (deck : κ ∈ T.deckGroup) (integral : ξ.IsIntegral O)
    (keeps : ∀ k ≤ j, ∀ {G}, IsIteratedHeckeTranslate q N k G →
      O.valuation (ξ (κ • G) - ξ G) < ξ.norm O ^ 2 ^ k) : κ • F = F := by
  induction hF generalizing κ ξ with
  | coord i => exact smul_coord_of_mem_deckGroup deck i
  | @smul j G _ ψ den _ ih =>
    -- Cancel the power of `N θ_b`, for a largest boundary coordinate, from the congruences. So
    -- `κ' = ψ⁻¹ κ ψ` keeps the residues of the shorter translates at the integral point `ξ ψ`.
    let κ' := ψ⁻¹ * κ * ψ
    obtain ⟨J, largest : O.valuation (ξ (T.coord (J 0))) = ξ.norm O⟩ := id integral
    obtain ⟨integral', norm_eq : (ξ.translate ψ).norm O = ξ.norm O⟩ :=
      good.isIntegral_translate unit integral den
    have keeps' (k) (le : k ≤ j) {G} (hG : IsIteratedHeckeTranslate q N k G) :
        O.valuation (ξ (ψ • κ' • G) - ξ (ψ • G)) < (ξ.translate ψ).norm O ^ 2 ^ k := by
      have product : ξ.norm O ^ 2 ^ k * O.valuation (ξ (ψ • κ' • G) - ξ (ψ • G)) <
          ξ.norm O ^ 2 ^ k * ξ.norm O ^ 2 ^ k := by
        simpa [smul_step deck, ← mul_sub, unit, largest, pow_succ 2, pow_mul, sq] using
          keeps (k + 1) (by omega) (.smul J den hG)
      rw [norm_eq]
      exact lt_of_mul_lt_mul_left' product
    -- As `κ'` has the level `M / q ^ 2`, a multiple of `3`, it is a deck transformation.
    have level : κ' ∈ T.congruenceGroup 3 :=
      den.inv.conj_mem_congruenceSubgroup_of_sq_mul (FiniteAdele.congruenceSubgroup_anti deep deck)
        good.denominator_pos
    have deck' : κ' ∈ T.deckGroup := good.mem_deckGroup_of_valuation_sub_lt unit level integral'
      fun i ↦ by simpa using keeps' 0 j.zero_le (.coord i)
    rw [smul_step deck, ih deck' integral' keeps']

end HasIntegralTranslates

/-! ### Small towers have integral translates

By the rigidity of forms under Hecke maps (`New.Shimura.SmallForms`), the translates satisfy small
equations. So an integral dependence over `ℚ̄` between their quotients *spreads out*: up to a small
factorial `N` it holds over `ℤ`. Both estimates of `HasIntegralTranslates` come from it.
-/

/-- **Nullstellensatz.** If the forms `G i` have no common zero off the boundary, a power of each
boundary coordinate `θ_b`, the first of a chart `J`, lies in the ideal that they generate. -/
theorem HasNoCommonZero.coord_mem_radical {ι : Type} {G : ι → T.formRing}
    (free : HasNoCommonZero G) (J : T.WronskianChart) :
    T.coord (J 0) ∈ (Ideal.span (range G)).radical := by
  -- A prime ideal without `θ_b` is a point off the boundary, so it misses some `G i`.
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro (P : Ideal _) ⟨le, prime⟩
  by_contra not_mem
  obtain ⟨i, ne⟩ := free ⟨algebraMap _ P.ResidueField, J, by simpa⟩
  exact ne (by simpa using le (Ideal.subset_span ⟨i, rfl⟩))

namespace IsSmall

variable (hT : T.IsSmall σ s) (pos : 0 < q) (q_le : q ≤ σ s)
include hT pos q_le

/-- **The Hecke translates satisfy small equations.** Let the term `σ s` of a fast growing sequence
bound the data of the tower and `q`; *size* `g` means degree at most `g` and `ℓ¹` norm at most
`2 ^ g`. Let `W` be the set of quotients of forms that are roots of nonzero polynomials of size
`σ (s + 30)` over the `translates` of denominator `q` (`smallPolyRoots`). Then (`IsSmallFamily`) `W`
has at most `d = σ.dim (s + 3000)` elements, `σ.dim ≤ σ` being the bound for numbers of variables,
and they are roots of nonzero polynomials of size `σ (s + 3000)` over at most `d` quotients of forms
that are algebraically independent over `ℚ̄`. The offsets are crude. -/
theorem isSmallFamily_smallPolyRoots_translates :
    IsSmallFamily σ (s + 3000) (∅ : Set (algebraicClosure ℚ ℂ))
      (smallPolyRoots (σ (s + 30)) (algebraMap _ (FractionRing T.formRing) '' T.translates q)) := by
  -- By rigidity the ratios of the translates to a coordinate `θ₀` have small equations over the
  -- affine coordinates `t` of a chart.
  have hσ := hT.absorbs.id_of_ack
  have model := hT.isSmall_baseModel
  obtain ⟨J⟩ : Nonempty T.WronskianChart := inferInstance
  let θ₀ := D.meromorphicOfFun (T.θ · (J 0))
  let t := D.affineCoord (T.θ · ∘ J)
  have ne : θ₀ ≠ 0 := model.meromorphicOfFun_ne_zero _
  have independent : AlgebraicIndependent ℂ t := model.algebraicIndependent_affineCoord J
  -- Forms are polynomials in a variable `X` that scales the cone. Take `u = (θ₀ X, t)`.
  obtain ⟨u, free : AlgebraicIndependent ℂ u, root : ∀ {m g}, m ≤ σ (s + 2910) →
      g / θ₀ ^ m ∈ smallPolyRoots (σ (s + 2910)) (range t) →
        algebraMap _ _ (Polynomial.monomial m g) ∈ smallPolyRoots (σ (s + 2940)) (range u)⟩ :=
    exists_forall_monomial_mem_smallPolyRoots σ (s + 2910) independent ne
  -- Embed the forms in the rational functions in `X` over the meromorphic functions.
  let φ : T.formRing →+* RatFunc D.Meromorphic :=
    (algebraMap _ _).comp ((Polynomial.mapRingHom D.riemannDomain.toMeromorphic).comp toPolynomial)
  have injective : Function.Injective φ := (RatFunc.algebraMap_injective _).comp <|
    (Polynomial.map_injective _ (IsFractionRing.injective ..)).comp Subtype.val_injective
  -- A translate is the monomial `f X` for a slash `f` of a coordinate; `f / θ₀` is a small root.
  have roots : φ '' T.translates q ⊆ smallPolyRoots (σ (s + 2940)) (range u) := by
    rintro _ ⟨_, rfl | ⟨β, den, i, rfl⟩, rfl⟩
    · simpa using zero_mem_smallPolyRoots
    let slash := D.slash T.weight (β.1.1.map (↑)) (T.θ · i)
    let f := D.meromorphicOfFun slash
    have monomial : toPolynomial (β⁻¹ • T.coord i) = .monomial 1 (D.toHolomorphic slash) :=
      (hasValues_inv_smul_coord β i).toPolynomial_eq ((T.isHolomorphic i).slash β.2)
    have ratio : f / θ₀ ∈ smallPolyRoots (σ (s + 2910)) (range t) :=
      model.slash_div_mem_smallPolyRoots (by small) independent
        (IsHecke.mem_autDenLE ⟨pos, β.2, den⟩ q_le) i
    have value : φ (β⁻¹ • T.coord i) = algebraMap _ _ (Polynomial.monomial 1 f) := by
      simp [φ, f, monomial, meromorphicOfFun]
    rw [value]
    exact root (σ.one_le _) (by rwa [pow_one])
  -- The small roots over `u` form a small family. The map `φ` keeps the constants; extend it to
  -- quotients and pull the family back.
  have few : 1 + D.dim ≤ σ.dim (s + 2972) := by small [model.dim_domain_le]
  have family : IsSmallFamily σ (s + 2979) (∅ : Set (algebraicClosure ℚ ℂ))
      (smallPolyRoots (σ (s + 2972)) (range u)) := by
    simpa using isSmallFamily_smallPolyRoots (S := ∅) hσ
      (free.restrictScalars (RingHom.injective _)) (by simpa)
  have constants (c : algebraicClosure ℚ ℂ) : φ (algebraMap _ _ c) = algebraMap _ _ c :=
    congrArg (algebraMap _ (RatFunc _)) (Polynomial.map_C D.riemannDomain.toMeromorphic)
  let χ : FractionRing T.formRing →ₐ[_] _ :=
    IsFractionRing.liftAlgHom (g := ⟨φ, constants⟩) injective
  suffices χ '' smallPolyRoots (σ (s + 30)) (algebraMap _ _ '' T.translates q) ⊆
      smallPolyRoots (σ (s + 2972)) (range u) from
    .of_image χ (family.mono (by omega) subset_rfl this)
  -- A small root over the translates, which are small roots over `u`, is a small root over `u`.
  rintro _ ⟨x, hx, rfl⟩
  have image : χ x ∈ smallPolyRoots (σ (s + 30)) (φ '' T.translates q) :=
    map_mem_smallPolyRoots χ.injective (by simp [χ, image_image]) hx
  exact mem_smallPolyRoots_of_subset_smallPolyRoots hσ image roots

/-- **Spreading out.** Let `σ s` bound the tower and the integer `q > 0`. Let the quotients of forms
`a` and `x j` be roots of nonzero integer polynomials of size `σ (s + 30)`
over the translates of denominator `q`, and let `a` be integral over `ℚ̄[x]`. Put
`N = (σ (s + 3200))!`. Then `N a` is integral over `ℤ[x]`; more precisely,
`|N a| ≤ max (1, |x j|) ^ N` at all valuations and, up to the factor `4 ^ N`, at complex places
(`IsIntegralOfGrowth`). The offsets are crude. -/
theorem isIntegralOfGrowth_of_isIntegral {ι : Type} {x : ι → FractionRing T.formRing} {a}
    (ha : a ∈ smallPolyRoots (σ (s + 30)) (algebraMap _ _ '' T.translates q))
    (hx : ∀ j, x j ∈ smallPolyRoots (σ (s + 30)) (algebraMap _ _ '' T.translates q))
    (integral : IsIntegral (Algebra.adjoin (algebraicClosure ℚ ℂ) (range x)) a) :
    let N := (σ (s + 3200)).factorial
    IsIntegralOfGrowth (2 * N) N x (N * a) := by
  -- The quotients lie in a small family, so the denominator `d` is small and divides `N`.
  intro N
  have hσ := hT.absorbs.id_of_ack
  obtain ⟨d, d_pos, d_le, growth⟩ :=
    (hT.isSmallFamily_smallPolyRoots_translates pos q_le).exists_isIntegralOfGrowth_natCast_mul
      (insert_subset ha (range_subset_iff.2 hx)) integral
  have dvd : d ∣ N := Nat.dvd_factorial d_pos (d_le.trans (by small))
  -- The degree and the cost of the growth, and the cost `log N` of the multiple, are at most `N`.
  have crude : σ (s + 3090) ≤ N := (σ.mono (by omega)).trans (Nat.self_le_factorial _)
  exact (growth.natCast_mul_of_dvd dvd N.lt_two_pow_self.le).mono (by grw [two_mul, crude]) crude

/-- **Integral dependence among translates holds over `ℤ` up to a factorial.** Let `σ s` bound the
data of the tower (`IsSmall`) and the integer `q > 0`. Let the form `F` of degree `d` be an integer
polynomial of size `σ (s + 10)` in the slashes `θ_i ∣ β` of denominator `q`
(`translates`), and integral over `ℚ̄[B]` for some such slashes `B i`. Put `N = (σ (s + 3200))!`;
the offsets are crude. Then `|N F| ≤ max |B i| ^ d` at valuation rings, and up to the factor `4 ^ N`
at complex places (`IntegrallyDominates`). -/
theorem integrallyDominates_factorial_mul {ι : Type} {B : ι → T.formRing}
    (hB : ∀ i, B i ∈ T.translates q) (hF : IsHomogeneous d F)
    (small : F ∈ smallPolyValues (σ (s + 10)) (T.translates q))
    (integral : IsIntegral (Algebra.adjoin (algebraicClosure ℚ ℂ) (range B)) F) :
    let N := (σ (s + 3200)).factorial
    IntegrallyDominates (2 * N) d B (N * F) := by
  -- The form `N F` grows polynomially in the `B i`.
  intro N
  have hσ := hT.absorbs.id_of_ack
  let φ := algebraMap T.formRing (FractionRing T.formRing)
  have growth : IsIntegralOfGrowth (2 * N) N (φ ∘ B) (N * φ F) :=
    hT.isIntegralOfGrowth_of_isIntegral pos q_le
      (by small [map_mem_smallPolyValues φ (mapsTo_image ..) small])
      (fun i ↦ show φ (B i) ∈ _ by small [mem_image_of_mem φ (hB i)])
      ((isIntegral_adjoin_range_comp_iff (IsScalarTower.toAlgHom ..)
        (IsFractionRing.injective ..)).2 integral)
  replace growth : IsIntegralOfGrowth (2 * N) N B (N * F) :=
    .of_map (f := φ) (IsFractionRing.injective ..) (by simpa using! growth)
  -- It grows in degree `d`, as the grading takes a form `G` of degree `j` to `G X ^ j`.
  have graded : IsIntegralOfGrowth (2 * N) N (.monomial 1 ∘ B) (Polynomial.monomial d (N * F)) := by
    simpa [Function.comp_def, (isHomogeneous_of_mem_translates (hB _)).grading_eq, hF.grading_eq,
      ← nsmul_eq_mul] using growth.map grading
  exact graded.integrallyDominates

/-- **Translates that differ at all points differ modulo large primes.** Let `σ s` bound the data of
the tower (`IsSmall`) and the integer `q > 0`. Let finitely many differences `G i = F i - F' i` of
translates of denominator `q` have no common zero, let the integers up to the crude bound
`σ (s + 3200)` be units of the valuation ring `O`, and let the first coordinate of some chart be the
largest of the coordinates `θ_j` at the point `ξ` (`Point.IsIntegral`). Then
`max |ξ θ_j| ≤ |ξ (G i)|` for some `i`: the residue of `G i` at `ξ` is not zero. -/
theorem exists_norm_le {ι : Type} [Finite ι] {F F' : ι → T.formRing}
    (hF : ∀ i, F i ∈ T.translates q) (hF' : ∀ i, F' i ∈ T.translates q)
    (free : HasNoCommonZero (F - F')) (unit : O.valuation (σ (s + 3200)).factorial = 1)
    (integral : ξ.IsIntegral O) : ∃ i, ξ.norm O ≤ O.valuation (ξ ((F - F') i)) := by
  -- At `ξ` let `β` be a largest boundary coordinate and `δ` the largest difference. Write `x / y`
  -- for the family of the quotients `θ_j / β` and `G k / δ`.
  set G := F - F'
  obtain ⟨J, largest⟩ := integral
  obtain ⟨i, i_ne, max⟩ := exists_ne_zero_forall_map_le O.valuation (Function.ne_iff.2 (free ξ))
  set β := T.coord (J 0)
  set δ := G i
  let x := Sum.elim T.coord G
  let denominator : T.κ ⊕ ι → T.κ ⊕ ι := Sum.map (fun _ ↦ J 0) fun _ ↦ i
  let y := x ∘ denominator
  let φ := algebraMap T.formRing (FractionRing T.formRing)
  let A := Algebra.adjoin (algebraicClosure ℚ ℂ) (range fun j ↦ φ (x j) / φ (y j))
  have member (j) : IsIntegral A (φ (x j) / φ (y j)) := subset_integralOver ⟨j, rfl⟩
  -- Divide the forms by powers of `β`; this gives a point `g` with `g β = 1`. Its values are
  -- integral over `ℚ̄[θ / β]`, so over `A = ℚ̄[x / y]`.
  have φ_ne : φ β ≠ 0 := by simpa [φ] using coord_ne_zero _
  obtain ⟨g, multiple, one : g β = 1⟩ :=
    Point.exists_isMultiple_coord_eq_one (ξ := ⟨φ, J, φ_ne⟩) φ_ne
  have value {H} (hH : IsHomogeneous 1 H) : g H = φ H / φ β := multiple.apply_eq_div one hH
  have values (H) : IsIntegral A (g H) := isIntegral_map_of_mul_coord_eq_one J
    (fun j ↦ value (isHomogeneous_coord j) ▸ member (.inl j)) isIntegral_one (by simpa) H
  -- By the Nullstellensatz `β ^ m = ∑ H k * G k`. Apply `g`: then `β / δ = ∑ g (H k) * (G k / δ)`
  -- is integral over `A` too.
  have := Fintype.ofFinite ι
  obtain ⟨m, mem⟩ := free.coord_mem_radical J
  obtain ⟨H, eq : ∑ k, H k * G k = β ^ m⟩ := Ideal.mem_span_range_iff_exists_fun.1 mem
  have linear (k) : IsHomogeneous 1 (G k) :=
    sub_mem (isHomogeneous_of_mem_translates (hF k)) (isHomogeneous_of_mem_translates (hF' k))
  have sum : ∑ k, g (H k) * φ (G k) = φ β := eq_of_div_eq_one <| by
    simpa [Finset.sum_div, mul_div_assoc, value (linear _), one] using congr(g $eq)
  have ratio : IsIntegral A (φ β / φ δ) := by
    simp only [← sum, Finset.sum_div, mul_div_assoc]
    exact .sum _ fun k _ ↦ (values _).mul (member (.inr k))
  -- The quotients are small roots over the translates, so this spreads out to `N β / δ`.
  set N := (σ (s + 3200)).factorial
  have hσ := hT.absorbs.id_of_ack
  have small : ∀ j, φ (x j) ∈ smallPolyRoots (σ (s + 20)) (φ '' T.translates q) :=
    Sum.rec (fun j ↦ by small [mem_image_of_mem φ (coord_mem_translates (T := T) pos j)])
      fun k ↦ map_sub φ (F k) (F' k) ▸
        by small [mem_image_of_mem φ (hF k), mem_image_of_mem φ (hF' k)]
  have quotient (j l) := div_mem_smallPolyRoots (small j) (small l)
  have growth : IsIntegralOfGrowth _ N (fun j ↦ φ (x j) / φ (y j)) (N * (φ β / φ δ)) :=
    hT.isIntegralOfGrowth_of_isIntegral pos q_le (quotient (.inl _) (.inr i))
      (fun j ↦ quotient j (denominator j)) ratio
  rw [← mul_div_assoc, ← map_natCast φ, ← map_mul] at growth
  -- Evaluate at `ξ`, where `|x j| ≤ |y j|`; and `|N| = 1`, `|β| = |ξ|`.
  let v := O.valuation.comap ξ.toRingHom
  have β_ne : v β ≠ 0 := largest.trans_ne ξ.norm_ne_zero
  have δ_ne : v δ ≠ 0 := O.valuation.ne_zero_iff.2 i_ne
  have x_le : ∀ j, v (x j) ≤ v (y j) :=
    Sum.rec (fun j ↦ (ξ.valuation_coord_le_norm j).trans_eq largest.symm) max
  have le : v (N * β) ≤ v δ :=
    growth.valuation_le_of_div v δ_ne (Sum.rec (fun _ ↦ β_ne) fun _ ↦ δ_ne) x_le
  exact ⟨i, by simpa [v, unit, largest] using le⟩

/-- **Hecke correspondences of small denominator have good reduction away from a small integer.**
Let `σ s` bound `q` and the data of the tower. Put `N = (σ (s + 3200))!`; the offset is crude. Let
`F` run over the images of the `θ_i` under symmetries of denominator `q`. For each boundary
coordinate `θ_b` the form `N θ_b F` is integral over `ℤ[θ]` and at most `4 ^ N ‖θ‖²`. Families of
`F` that differ at all points differ modulo the places prime to `N`, off the boundary. -/
theorem hasIntegralTranslates : T.HasIntegralTranslates q (σ (s + 3200)).factorial where
  denominator_pos := pos
  pos := by positivity
  integrallyDominates J F hF :=
    -- The products `θ_b F` are integral over `ℚ̄[θ]`.
    have coords := coord_mem_translates (T := T) pos
    have linear := isHomogeneous_of_mem_translates hF
    hT.integrallyDominates_factorial_mul pos q_le coords ((isHomogeneous_coord _).mul linear)
      (by small [coords (J 0)]) (by simpa using linear.isIntegral_pow_mul J)
  exists_norm_le hF hF' free := hT.exists_norm_le pos q_le hF hF' free

end IsSmall

/-! ### The cover -/

/-- Let `τ` carry `x` to `x'` and level structures by `u` (a *marking*). Then some deck
transformation `κ` has the matrix `u`, and `τ` takes the value in a chart of each homogeneous form
`F` at `x` to that of `κ F` at `x'`. -/
theorem exists_map_div_eq_of_marking {τ : ℂ ≃+* ℂ} {x x' : D.domain} {u : T.K}
    (marking : T.Marking τ x x' u) : ∃ κ : T.deckGroup, κ.1.adelicMatrix = u.1 ∧
      ∀ i₀ {d} {F : T.formRing}, IsHomogeneous d F →
        τ (evalForm (x, 1) F / T.θ x i₀ ^ d) =
          evalForm (x', 1) (κ • F) / T.θ x' i₀ ^ d := by
  obtain ⟨κ, deck, -, adele_eq, multiple⟩ := marking.exists_isMultiple
  refine ⟨⟨κ, deck⟩, adele_eq, fun i₀ d F hF ↦ ?_⟩
  -- The conjugate of the point `θ(x)` is a multiple of the translate of `θ(x')` by `κ`, so forms of
  -- equal degree have the same ratio at both.
  simpa [smul_coord_of_mem_deckGroup deck, Point.ofCone, evalForm_coord] using
    multiple.div_eq hF (isHomogeneous_coord_pow i₀ d)

variable (N j) in
/-- The deck transformations induce at most `(M Q²) ^ n²` permutations of the iterated translates
of length at most `j`, the number of `n × n` matrices modulo `M Q²`, where `Q = q ^ j`. -/
theorem ncard_range_smul_le (pos : 0 < q) :
    (range fun (κ : T.deckGroup) (w : Σ k : Fin (j + 1), T.iteratedHeckeTranslates q N k) ↦
      κ • w).ncard ≤ T.M ^ n ^ 2 * (q ^ (2 * n ^ 2)) ^ j := by
  -- A permutation depends only on the coset of `κ` modulo `M Q ^ 2`, as this level fixes the
  -- iterated translates.
  set twist :=
    fun (κ : T.deckGroup) (w : Σ k : Fin (j + 1), T.iteratedHeckeTranslates q N k) ↦ κ • w
  have alike (κ κ' : T.deckGroup) (level : κ.1⁻¹ * κ'.1 ∈ T.congruenceGroup ((q ^ j) ^ 2 * T.M)) :
      twist κ = twist κ' := by
    funext ⟨k, F⟩
    have fixed : (κ⁻¹ * κ') • F = F := Subtype.ext <|
      IsIteratedHeckeTranslate.smul_eq_self_of_mem_congruenceGroup F.2 pos
        (FiniteAdele.congruenceSubgroup_anti (by grw [k.is_le]) level)
    simpa [twist, mul_smul, eq_inv_smul_iff] using fixed.symm
  -- The matrices of deck transformations have denominator `1`, so they fall into few cosets.
  have integral (κ : T.deckGroup) : HasDenominator 1 κ.1.adelicMatrix :=
    hasDenominator_of_mem_congruenceSubgroup κ.2
  have count : (range twist).encard ≤ ((1 ^ 2 * ((q ^ j) ^ 2 * T.M)) ^ n ^ 2 : ℕ) :=
    encard_range_le_of_hasDenominator one_pos (by positivity [T.M.pos]) integral alike
  calc (range twist).ncard
    _ ≤ (1 ^ 2 * ((q ^ j) ^ 2 * T.M)) ^ n ^ 2 := ENat.toNat_le_of_le_natCast count
    _ = T.M ^ n ^ 2 * (q ^ (2 * n ^ 2)) ^ j := by ring

namespace HasIntegralTranslates

variable (good : T.HasIntegralTranslates q N) (deep : q ^ 2 * 3 ∣ T.M.val)

variable {i₀ : T.κ} {x : D.domain}

include good deep in
/-- Separation in a chart. Assume `HasIntegralTranslates q N` and `3 q² ∣ M`. Let `x` lie in the
chart `θ_{i₀} ≠ 0` and reduce off the boundary at a place `O` prime to `N`. If for all iterated
translates `G` of length at most `j` the values of `κ G` and `G` at `x` are congruent, the deck
transformation `κ` fixes those of length `j`. -/
theorem smul_eq_self_of_valuation_div_lt {O : ValuationSubring ℂ} (ne : T.θ x i₀ ≠ 0)
    (off : IsOffZeroLocus T.boundary (T.θ x) O)
    (unit : O.valuation N = 1) (hF : IsIteratedHeckeTranslate q N j F) (deck : κ ∈ T.deckGroup)
    (close : ∀ k ≤ j, ∀ G : T.formRing, IsIteratedHeckeTranslate q N k G →
      O.valuation (evalForm (x, 1) (κ • G - G) / T.θ x i₀ ^ 2 ^ k) < 1) :
    κ • F = F := by
  -- The point `ξ = θ(x)` is integral, and `κ G` and `G` have equal residues there.
  let ξ : T.Point ℂ := .ofCone (x, 1)
  have coords (i) : ξ (T.coord i) = T.θ x i := by simp [ξ, Point.ofCone_coord]
  obtain ⟨J, largest⟩ := IsCanonical.exists_inChart off
  have integral : ξ.IsIntegral O := ⟨J, (ξ.valuation_coord_le_norm _).antisymm <|
    Point.norm_le_iff.2 fun i ↦ by simpa only [coords] using largest.valuation_le i⟩
  refine good.smul_eq_self_of_valuation_sub_lt unit deep hF deck integral fun k le G hG ↦ ?_
  calc O.valuation (ξ (κ • G) - ξ G)
    _ < O.valuation (T.θ x i₀) ^ 2 ^ k := by
      simpa [div_lt_one₀ (pow_pos (O.valuation.pos_iff.2 ne) _)] using! close k le G hG
    _ ≤ ξ.norm O ^ 2 ^ k := by grw [← coords, ξ.valuation_coord_le_norm]

variable (j) in
/-- The *level cover*: the finite cover of the model of `Γ(M)\X` whose coordinates, in the chart
`θ_{i₀} ≠ 0`, are the `F / θ_{i₀} ^ 2 ^ k` for the iterated translates `F` of denominator `q` and
length `k ≤ j`. The points of a fibre (the `twists`) are indexed by the permutations that
deck transformations induce on these `F`. They stay distinct modulo a place prime to `N` at which
the point reduces off the boundary. It plays the part of `Y(M p ^ j) → Y(M)`.

The `size` is the larger of two bounds: `(M q ^ (2 j)) ^ n²` for the number of twists, where `n` is
the rank of the matrices (`ncard_range_smul_le`), and `(2 N + 1) 2 ^ j` for the growth of the
coordinates (`integrallyDominates_of_isIteratedHeckeTranslate`). -/
def cover : T.toUniformizedModel.Cover where
  Index := Σ k : Fin (j + 1), T.iteratedHeckeTranslates q N k
  finite :=
    have (k : ℕ) : Finite (T.iteratedHeckeTranslates q N k) :=
      finite_iteratedHeckeTranslates good.denominator_pos k
    inferInstance
  value i₀ x := fun ⟨k, F⟩ ↦ evalForm (x, 1) F.1 / T.θ x i₀ ^ 2 ^ k.1
  twists := range fun κ : T.deckGroup ↦ (κ • ·)
  id_mem := ⟨1, funext (one_smul _)⟩
  exists_map_value conjugate :=
    have ⟨κ, _, moves⟩ :=
      exists_map_div_eq_of_marking (exists_marking_of_isConjugate conjugate).choose_spec
    ⟨_, ⟨κ, rfl⟩, fun i₀ ⟨_, F⟩ ↦ moves i₀ (IsIteratedHeckeTranslate.isHomogeneous F.2)⟩
  continuousAt_value ne := fun ⟨k, F⟩ ↦ by
    have form : Continuous fun x : D.domain ↦ evalForm (x, 1) F.1 :=
      (RiemannDomain.continuous_holomorphic (formToHolomorphic F.1)).congr fun _ ↦
        formToHolomorphic_apply ..
    have coordinates : Continuous fun x : D.domain ↦ T.θ x :=
      T.toUniformizedModel.continuous_θ
    fun_prop (disch := exact pow_ne_zero _ ne)
  size := max (T.M ^ n ^ 2 * (q ^ (2 * n ^ 2)) ^ j) ((2 * N + 1) * 2 ^ j)
  ncard_twists_le := le_max_of_le_left (ncard_range_smul_le N j good.denominator_pos)
  isIntegralOfGrowth_value _ := fun ⟨k, F, hF⟩ ↦
    have le : 2 ^ k.1 ≤ 2 ^ j := Nat.pow_le_pow_right two_pos k.is_le
    have dominates := good.integrallyDominates_of_isIteratedHeckeTranslate hF
    (integrallyDominates_div dominates _ _).isIntegralOfGrowth.mono
      (le_max_of_le_right (by grw [le]; lia)) (le_max_of_le_right (by grw [le]; lia))
  N := ⟨N, good.pos⟩
  separated ne off unit := by
    -- The quotient `κ κ'⁻¹` keeps the residues of all values, so fixes the translates `κ' F`.
    rintro ⟨κ, rfl⟩ ⟨κ', rfl⟩ close
    funext ⟨k, F⟩
    have fixes : (κ * κ'⁻¹) • κ' • F = κ' • F := Subtype.ext <|
      good.smul_eq_self_of_valuation_div_lt deep ne off unit (κ' • F).2 (κ * κ'⁻¹).2
        fun l le G hG ↦ by
          simpa [mul_smul, sub_div] using! close ⟨⟨l, by omega⟩, κ'⁻¹ • ⟨G, hG⟩⟩
    simpa [mul_smul] using fixes

end HasIntegralTranslates

omit h in
/-- **Level covers.** Let `T` be a small tower with bound `σ s` (`IsSmall`); the proof uses that its
translates have small equations and that `3 q² ∣ M` for a `q` that detects the factor `2`. Put
`b = σ (s + 4010)`, here a number and not an index. For each `j` the model of `Γ(M)\X` has a
finite cover with degree and growth exponent at most `(2 · 2 ^ j) ^ b`, unramified off the boundary
at the places prime to some `N ≤ 2 ^ b`, such that an automorphism of `ℂ` that carries `x` to `x'`
on the cover moves level structures by a matrix `u ≡ 1` modulo `2 ^ j` (`HasLevelCovers`). -/
theorem IsSmall.hasLevelCovers (canonical : T.IsSmall σ s) :
    T.HasLevelCovers (σ (s + 4010)) := fun j ↦ by
  -- Let `q` detect the factor `2`. The translates of denominator `q` are integral away from an
  -- `N` of small logarithm. The cover for `2 ^ j` is given by the iterated translates of length at
  -- most `j`.
  have := canonical.toIsCanonical
  have hσ := canonical.absorbs.id_of_ack
  have M_le : T.M ≤ σ s := canonical.level_le
  obtain ⟨t, -, hD, -, dvd⟩ := canonical.exists_factorial_dvd
  obtain ⟨q, detects : D.DetectsLevel 2 q, deep⟩ :=
    canonical.exists_detectsLevel_dvd hD dvd ⟨two_pos, σ.two_le _⟩
  have q_le : q ≤ σ s := by nlinarith [Nat.le_of_dvd T.M.pos deep]
  let N := (σ (s + 3200)).factorial
  have good : T.HasIntegralTranslates q N := canonical.hasIntegralTranslates detects.1 q_le
  let Λ := good.cover j deep
  let b := σ (s + 4010)
  have N_le : N ≤ 2 ^ b := GrowthScale.le_two_pow_of_le (by unfold N; small)
  refine ⟨Λ, ?size, N_le, fun τ x x' (conjugate : Λ.IsConjugate τ x x') ↦ ?level⟩
  case size =>
    -- The number of twists and the growth have the form `a c ^ j`, with `a` and `c` at most `b`.
    have n_le : n ≤ σ s := canonical.isSmallWithSpecialBasePoint.sizeLE.dim_le
    have budget {a c} (ha : a ≤ b) (hc : c ≤ b) : a * c ^ j ≤ (2 * 2 ^ j) ^ b := by
      grw [ha, hc, mul_pow, pow_right_comm, ← Nat.lt_two_pow_self]
    have degree : T.M ^ n ^ 2 * (q ^ (2 * n ^ 2)) ^ j ≤ (2 * 2 ^ j) ^ b :=
      budget (by small) (by small)
    have growth : (2 * N + 1) * 2 ^ j ≤ (2 * 2 ^ j) ^ b :=
      budget (by unfold N; small) (by small)
    exact max_le degree growth
  case level =>
    -- The deck transformation `κ` of a marking `u` fixes the iterated translates, so it has the
    -- level `M 2 ^ j`.
    obtain ⟨u, marking : T.Marking τ x x' u⟩ := exists_marking_of_isConjugate conjugate.1
    obtain ⟨κ, adele_eq : κ.1.adelicMatrix = u.1, moves⟩ := exists_map_div_eq_of_marking marking
    have trivial : (κ • · : (Σ k : Fin (j + 1), T.iteratedHeckeTranslates q N k) → _) = id :=
      conjugate.twist_eq_id ⟨κ, rfl⟩ fun i₀ ⟨_, F⟩ ↦
        moves i₀ (IsIteratedHeckeTranslate.isHomogeneous F.2)
    have fixes (k) (le : k ≤ j) {F : T.formRing} (hF : IsIteratedHeckeTranslate q N k F) :
        κ.1 • F = F :=
      congrArg (fun w ↦ (w.2 : T.formRing)) (congrFun trivial ⟨⟨k, by omega⟩, F, hF⟩)
    have level : u.1 ∈ FiniteAdele.congruenceSubgroup _ (T.M * 2 ^ j) :=
      adele_eq ▸ mem_congruenceGroup_of_smul_eq detects good.pos fixes
    exact ⟨u, marking, FiniteAdele.congruenceSubgroup_anti (dvd_mul_left ..) level⟩

end HermitianDatum.CongruenceTower
