import Lib.Pluricanonical.GeneralType
import New.GeneralType.BigPairs.DimensionInduction
import New.GeneralType.BigPairs.SmallTensors

/-!
# The general type bound

This is the main file of the folder. It proves the *general type bound*,
an effective inequality of Bombieri–Lang–Vojta type. Let `K / k` be a function field of
characteristic zero with coordinates `X`, and `Δ` a boundary such that `|m (K_X + Δ)|` is
generically finite, where `m` and the equations of `X` are bounded. A *generic* point over a number
field `F` of degree `d`, one at which all functions of bounded degree and height are defined (so it
lies on no hypersurface of that kind), has height `h ≤ b (N + H + η)`
(`IsGenericAtLevel.affineAbsLogHeight_le_of_big`). Here `N = ∑ log N𝔭 / d` over a finite set of
primes outside which such functions show that it misses `Δ`, `H` bounds the heights of the constants
in the equations, and `η = (1 + log d) ^ b + log |D_F| / d`. The factor `b` is effective but huge,
not Vojta's conjectured constant. For `ℙ¹` minus `0`, `1`, `∞` it is a weak form of the abc
conjecture. The glossary of the folder is in `BigPairs.LogTensorBound`.

The bound is the induction of `BigPairs.DimensionInduction`: if the height is large, cut the variety
through the point by a hypersurface of far lower height, which the short tangent theorem or a ratio
of pluricanonical forms provides, and repeat until only the point is left. This file checks that
each subvariety on the way has such a ratio (`IsGenericAtLevel.subvarietiesHaveFormRatio_of_big`).
Let its equations have coefficients `c`, numbers in `F`. Replace `c` by generators `w` of an
extension `K(w)`, as far as possible new variables. Over `E = k(w)` the coordinates define a
variety, the general member of a family that covers `X`
(`IsGenericAtLevel.exists_isGenericAtLevel_algHom`, with an example); so it is of logarithmic
general type by Iitaka's easy addition (`HasBigPluricanonicalSystem.of_algHom`). In the code a
nonconstant ratio of small forms reads
`¬ X.tensorRatios σ s Δ X.parameters 0 ⊆ algebraicClosure k K`, where `0` means forms. Used in
`New.GeneralType.Heights` and `UniformBounds`, `New.Corollaries.FourTerm.Main` and
`New.Shimura.CanonicalTower.Szpiro`.
-/

open Set Size NumberField IntermediateField

namespace FunctionField.AffineModel

variable {k K F ν : Type} [Field k] {𝔠 : Finset k} [Field K] [Algebra k K]
  [Field F] [Finite ν] {X : AffineModel k K ν 𝔠} {σ : GrowthScale} {s m : ℕ}
  {z : Specialization K F} {Δ : Set (ValuationSubring K)}

variable [CharZero k]

/-- **A subvariety through a generic point is a member of a family that covers.** *Level* bounds the
degree and logarithmic height of equations, and a point is *generic* up to a level if all functions
of that level are defined at it. The bounds are those of the scale `𝒮 = ack 5` of the induction on
the dimension. Let the coordinates `X` of `K / k` have level `t` over the constants `𝔠`, and let the
point `z` be generic up to level `t + 3420`. Let its coordinates `y = z ∘ X.x` be algebraic of level
`t` over the `d` coordinates `y ∘ T` and a set `C` of at most `𝒮 t` numbers that holds the values of
`𝔠` (`roots`), and let `y ∘ T` have no relation of level `t + 3420` over `C` (`free`). Replace these
numbers by functions `w`, as far as possible new variables, and let `j` embed `K` in `L = K(w)`.
Over `E = k(w)` there are a variety `X'`, whose constants `𝔠'` are `𝔠` and `w`, and a point `z'`
such that, in the order of the statement,
* `X'` has level `t + 300`, and `z'` is generic on it up to level `t + 3300`;
* the coordinates of `X'` are those of `X`;
* the functions of level `t` on `X` have level `t + 300` on `X'` and keep their values;
* the values of the constants `𝔠'` are the members of `C`;
* `X'` has the dimension `d` and the parameters `T`.

The levels are those of `SubvarietiesHaveFormRatio`: `3300 = 300 + 3000`, and `3420` adds a margin.
For example, let a point of the plane lie on the line `a x₁ + b x₂ = 1`. Replace `a` by a new
variable `w₁` and `b` by `w₂ = (1 - w₁ x₁) / x₂`. Then `x` is a generic point of the line
`w₁ x₁ + w₂ x₂ = 1` over `E = k(w₁, w₂)`, and these lines cover the plane. -/
theorem IsGenericAtLevel.exists_isGenericAtLevel_algHom {t : ℕ}
    (tame : X.IsGenericAtLevel 𝒮 t (t + 3420) z) {C : Finset F}
    (constants_mem : z '' (algebraMap k K '' 𝔠) ⊆ C) (few : Nat.card C ≤ 𝒮 t)
    {d : ℕ} {T : Fin d → ν}
    (roots : ∀ l, (z ∘ X.x) l ∈ smallPolyRoots (𝒮 t) (C ∪ range ((z ∘ X.x) ∘ T)))
    (free : ¬ HasSmallRelation (𝒮 (t + 3420)) C ((z ∘ X.x) ∘ T)) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra.EssFiniteType k L)
      (E : IntermediateField k L) (𝔠' : Finset E) (X' : AffineModel E L ν 𝔠')
      (z' : Specialization L F) (j : K →ₐ[k] L),
      X'.IsGenericAtLevel 𝒮 (t + 300) (t + 3300) z' ∧
      j ∘ X.x = X'.x ∧
      (∀ b ∈ X.smallFunctions 𝒮 t, j b ∈ X'.smallFunctions 𝒮 (t + 300) ∧ z' (j b) = z b) ∧
      z' '' (algebraMap E L '' 𝔠') = C ∧
      ∃ dim : X'.n = d, X'.basisIndex = T ∘ Fin.cast dim := by
  -- Spread `C` out above `z`, with a margin of `200` levels. Each member may cost `320` levels, so
  -- count these on a slower scale `τ`, from `a` to `R`. Its sizes stay below `𝒮 (t + 3420)`.
  classical
  obtain ⟨τ, hτ, τ_le⟩ := absorbs_ack.exists_absorbs_id
  let a := 𝒮 (t + 3300)
  let R := a + 320 * Nat.card C
  have lower : a ≤ τ.dim a := τ.le_dim_of_le_add_two le_self_add
  have upper : τ (R + 321) ≤ 𝒮 (t + 3420) := τ_le (by small [R, a])
  have card : Nat.card (C ⊕ ν) + 𝔠.card ≤ τ.dim a := by
    grw [← lower, Nat.card_sum, add_assoc, few, tame.dim_le]
    small [a]
  have slow : X.IsGenericAtLevel τ a (R + 321) z :=
    { toIsSmallModel := (tame.1.mono le_self_add).of_size_le le_rfl
      absorbs := hτ
      generic := tame.generic.mono upper le_rfl }
  -- This gives `W` over `X`, of a level `r` in `[a, R]`, and a point `z'` of `W` above `z`. The new
  -- coordinates of `W` take the values `C` at `z'`, and the others are those of `X`.
  obtain ⟨r, ⟨le_r : a ≤ r, r_le : r ≤ R⟩, L, _, _, _, _, W, z',
      total : W.IsGenericAtLevel τ r (r + 200) z', above : z'.LiesOver z,
      values : z' ∘ W.x ∘ .inl = (↑), same : W.x ∘ .inr = algebraMap K L ∘ X.x⟩ :=
    slow.exists_liesOver_comp_eq (c := 200) card ((↑) : C → F)
  have size_ge : 𝒮 (t + 3300) ≤ τ r := le_r.trans τ.strictMono.le_apply
  have size_le : τ (r + 17) ≤ 𝒮 (t + 3420) := (τ.mono (by omega)).trans upper
  -- The coordinates `W` of `L / k` are `w` and `x`. The new constants `A` are `𝔠` and `w`.
  let j := IsScalarTower.toAlgHom k K L
  set w := W.x ∘ .inl
  set x := W.x ∘ .inr
  let E := adjoin k (range w)
  let w' (i) : E := ⟨w i, subset_adjoin k _ ⟨i, rfl⟩⟩
  let 𝔠' := 𝔠.image (algebraMap k E) ∪ Finset.univ.image w'
  let A := algebraMap E L '' 𝔠'
  have constants : A = algebraMap k L '' 𝔠 ∪ range w := by simpa [A, 𝔠'] using! image_union_range
  have small : A ∪ range x ⊆ W.smallFunctions τ r := by
    rw [constants, union_assoc, ← Sum.range_eq]
    exact union_range_subset_smallFunctions total.x_mem
  -- The point `z'` is generic on them. It takes `x` to the given point and `A` to `C`.
  have generic : z'.IsGenericUpTo (𝒮 (t + 3300)) (A ∪ range x) :=
    (total.isGenericUpTo small).mono size_ge le_rfl
  have value {b} (hb : b ∈ X.smallFunctions 𝒮 t) : z' (j b) = z b :=
    (above b (tame.mem_domain hb)).2
  have point : z' ∘ x = z ∘ X.x := same ▸ funext fun l ↦ value (tame.x_mem l)
  have image : z' '' A = C := by
    have kept (c) (hc : c ∈ 𝔠) : z' (algebraMap k L c) ∈ C := by
      rw [← j.commutes, value (mem_smallPolyRoots_of_mem (.inl ⟨c, hc, rfl⟩))]
      exact constants_mem ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    have onto : z' '' range w = C := by simp [← range_comp, values]
    rw [constants, image_union, onto, union_eq_right]
    simpa using! kept
  -- The values of `x ∘ T` have no small relation over `C`, so `x ∘ T` is independent over `E`.
  have free' : ¬ HasSmallRelation (τ (r + 17)) (z' '' A) ((z' ∘ x) ∘ T) := by
    rw [image, point]
    exact mt (·.mono size_le le_rfl) free
  have independent : AlgebraicIndependent E (x ∘ T) :=
    total.algebraicIndependent_adjoin (Y := range w) (range_subset_iff.2 fun _ ↦ total.x_mem _)
      (fun _ ↦ total.x_mem _) (by rwa [← constants])
  -- The equations of the point lift to `x`. So `x` are coordinates of `L / E` with parameters `T`.
  let P := A ∪ range (x ∘ T)
  have P_subset : P ⊆ A ∪ range x := union_subset_union_right _ (range_comp_subset_range ..)
  have root (l) : x l ∈ smallPolyRoots (𝒮 t) P :=
    have value_root : z' (x l) ∈ smallPolyRoots (𝒮 t) (z' '' P) := by
      simpa only [P, image_union, image, ← range_comp, ← point] using! roots l
    generic.mem_smallPolyRoots_of_map_mem_smallPolyRoots
      (insert_subset (.inr ⟨l, rfl⟩) P_subset) value_root
  have top : adjoin E (range x) = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := k), adjoin_adjoin_left, ← Sum.range_eq, W.adjoin_x]
  let X' : AffineModel E L ν 𝔠' :=
    ⟨d, x, T, top,
      isTranscendenceBasis_of_mem_smallPolyRoots independent top (range_subset_iff.2 root)⟩
  have few' : Nat.card ν + 𝔠'.card ≤ 𝒮.dim (t + 300) := by
    grw [Finset.card_union_le, Finset.card_image_le, Finset.card_image_le, ← add_assoc,
      Finset.card_univ, ← Nat.card_eq_fintype_card]
    small [tame.dim_le, absorbs_id]
  have member : X'.IsGenericAtLevel 𝒮 (t + 300) (t + 3300) z' :=
    { dim_le := few'
      x_mem l := smallPolyRoots_mono (𝒮.mono le_self_add) subset_rfl (root l)
      absorbs := absorbs_id
      generic := generic.mono le_rfl P_subset }
  -- The constants and parameters of `X` are small on `X'`, and so are the small roots over them.
  have old : j '' (algebraMap k K '' 𝔠 ∪ range X.parameters) ⊆ X'.smallFunctions 𝒮 t := by
    rintro _ ⟨_, ⟨c, hc : c ∈ 𝔠, rfl⟩ | ⟨i, rfl⟩, rfl⟩
    · -- A constant of `X` lies in `A`.
      exact mem_smallPolyRoots_of_mem (.inl (constants.ge (by simp [hc])))
    · -- A parameter of `X` is a coordinate.
      exact mem_of_eq_of_mem (congrFun same _).symm (root _)
  have stays {b} (hb : b ∈ X.smallFunctions 𝒮 t) : j b ∈ X'.smallFunctions 𝒮 (t + 300) :=
    mem_smallPolyRoots_of_subset_smallPolyRoots absorbs_id
      (map_mem_smallPolyRoots j.toRingHom.injective le_rfl hb) old
  exact ⟨L, _, _, W.fg, E, 𝔠', X', z', j, member, same.symm, fun _ hb ↦ ⟨stays hb, value hb⟩, image,
    rfl, rfl⟩

/-- **Subvarieties of bounded degree through a generic point have nonconstant ratios of
pluricanonical forms**, or are points, if the point is generic on them too. The forms have bounded
degree and height, and logarithmic poles on a boundary that the point meets only at `S`. This is
`SubvarietiesHaveFormRatio`, the hypothesis of the induction on the dimension in
`BigPairs.DimensionInduction`. *Level* `s` means an equation of degree and logarithmic height at
most `σ s`, and each step of `σ` outgrows the function `𝒮 = ack 5` (`hσ`). Let `|m (K_X + Δ)|` be
generically finite with `m ≤ σ s`. Let `X` have level `s`, let all functions of level `s + 1000` be
defined at `z`, let `z` meet `Δ` only at the primes `S`, and let `C` contain the values of the
constants. Such a subvariety is the general member of a family that covers `X`, so it is of
logarithmic general type too. -/
theorem IsGenericAtLevel.subvarietiesHaveFormRatio_of_big [NumberField F] {C : Finset F} {S}
    (tame : X.IsGenericAtLevel σ s (s + 1000) z) (hσ : σ.Absorbs 𝒮)
    (good : X.MeetsBoundaryOnlyAt σ s Δ z S) (constants_mem : z '' (algebraMap k K '' 𝔠) ⊆ C)
    (big : HasBigPluricanonicalSystem k K m Δ) (hm : m ≤ σ s) :
    SubvarietiesHaveFormRatio (σ s) C (z ∘ X.x) S := by
  -- The induction asks for the levels `t` of `𝒮` in a range. As `σ s + 20 ≤ σ (s + 11)` and each
  -- `𝒮` costs one level of `σ`, the sizes in the range are at most `σ (s + 13)`.
  intro t (start : σ s ≤ t) (stop : t + 3420 ≤ 𝒮 (σ s + 20)) C' (subset : C ⊆ C')
    (few : Nat.card ν + C'.card ≤ 𝒮 t) d T pos roots free
  have upper := calc 𝒮 (t + 3420)
    _ ≤ 𝒮 (𝒮 (σ s + 20)) := 𝒮.mono stop
    _ ≤ σ (s + 13) := hσ.iterate_le (s := s + 11) (by small) 2
    _ ≤ σ (s + 1000) := σ.mono (by omega)
  have lower : σ s ≤ 𝒮 t := start.trans 𝒮.strictMono.le_apply
  have slow : X.IsGenericAtLevel 𝒮 t (t + 3420) z :=
    ⟨tame.of_size_le start, absorbs_id, tame.generic.mono upper le_rfl⟩
  -- Let `X'` be the member through the point, with the parameters `T` and the constants `C'`.
  obtain ⟨L, _, _, fg, E, 𝔠', X', z', j, member : X'.IsGenericAtLevel 𝒮 (t + 300) (t + 3300) z',
      listed : j ∘ X.x = X'.x, keeps, values : z' '' (algebraMap E L '' 𝔠') = C',
      rfl : X'.n = d, rfl : X'.basisIndex = T⟩ :=
    slow.exists_isGenericAtLevel_algHom (constants_mem.trans subset)
      (by simpa using le_of_add_le_right few) roots free
  -- Its field `L` is the compositum of `E` and `K`, so the system stays big for the rings `Δ'`
  -- above those of `Δ`.
  have top' : adjoin E (range j) = ⊤ :=
    eq_top_mono (adjoin.mono _ _ _ (listed ▸ range_comp_subset_range ..)) X'.adjoin_x
  let Δ' := {O : ValuationSubring L | O.comap j.toRingHom ∈ Δ}
  have big' : HasBigPluricanonicalSystem E L m Δ' := big.of_algHom j fg top'
  -- The point meets `Δ'` only at `S`. For let `𝔭 ∉ S`, and let `O` contain the small functions with
  -- `𝔭`-integral values. Among them are the `j b` for such `b` on `X`, so `O ∩ K` is not in `Δ`.
  have good' : X'.MeetsBoundaryOnlyAt 𝒮 (t + 300) Δ' z' S := by
    refine ⟨good.finite, fun 𝔭 off O le ↦ good.off 𝔭 off _ fun b ⟨hb, integral⟩ ↦ ?_⟩
    obtain ⟨small : j b ∈ X'.smallFunctions 𝒮 (t + 300), value : z' (j b) = z b⟩ :=
      keeps b (smallPolyRoots_mono lower le_rfl hb)
    exact show j b ∈ O from le ⟨small, by rwa [value]⟩
  -- A parameter is transcendental over `E`, and algebraic over the ratios of the big system.
  have ratio : ¬ X'.tensorRatios 𝒮 (t + 300) Δ' X'.parameters 0 ⊆ algebraicClosure E L :=
    member.not_tensorRatios_subset_algebraicClosure absorbs_ack good'.hasPolesAlong
      (by small [hm.trans lower]) ((big'.isAlgebraic X'.basis).1 _)
      (X'.basis.1.transcendental ⟨0, pos⟩)
  -- The given tuple lists the values of the parameters of `X'` at `z'`.
  have point : z' ∘ X'.x = z ∘ X.x := listed ▸ funext fun l ↦ (keeps _ (slow.x_mem l)).2
  rw [← point]
  exact .intro member values.le good' ratio

/-- **The general type bound**, an effective inequality of Bombieri–Lang–Vojta type. Let
`|m (K_X + Δ)|` be generically finite (`big`), and let the generic point `z` over a number field `F`
of degree `d` meet `Δ` only at the primes of a finite set `S`, as functions of level `s` show
(`good`). Then `h(1 : z x) ≤ b (N + H + η)` for each `b ≥ σ (s + 20)`. Here `x` are the coordinates,
`N = ∑_{𝔭 ∈ S} log N𝔭 / d`, `H ≥ 0` bounds the heights of the values of the constants (`low`), and
`η = (1 + log d) ^ b + log |D_F| / d`. The sizes are as follows: `m ≤ σ s`; the coordinates have
level `s` and all functions of level `s + 1000` are defined at `z` (`tame`); and each step of `σ`
outgrows the row `ack 6` of the Ackermann function (`hσ`). These two numbers are rounded up:
the proof uses only the row `ack 5` and `b ≥ σ (s + 13)`, and `Heights.General` needs `ack 6`
anyway, to bound `m`. The class `HasSmallInterpolants` is the arithmetic input of the Witt vanishing
theorem (step 8). It is no restriction: `New.WittVanishing.Range` has an instance for every number
field. It is a hypothesis so that `F = ℚ` can avoid the general proof. -/
theorem IsGenericAtLevel.affineAbsLogHeight_le_of_big [NumberField F]
    [WittVanishing.HasSmallInterpolants F] {S} {H : ℝ} (tame : X.IsGenericAtLevel σ s (s + 1000) z)
    (hσ : σ.Absorbs (ack 6)) (good : X.MeetsBoundaryOnlyAt σ s Δ z S)
    (big : HasBigPluricanonicalSystem k K m Δ) (hm : m ≤ σ s) (hH : 0 ≤ H)
    (low : z '' (algebraMap k K '' 𝔠) ⊆ numbersOfHeightLE F H) {b}
    (hb : σ (s + 20) ≤ b) :
    affineAbsLogHeight (z ∘ X.x) ≤ b * (truncatedCount S + H + degreeDiscrError F b) := by
  -- Descend through members of covering families, over the values `C` of the constants.
  classical
  let C := 𝔠.image (z ∘ algebraMap k K)
  have values : ↑C = z '' (algebraMap k K '' 𝔠) := by simp [C, image_image]
  have card : Nat.card ν + C.card ≤ σ s := by
    grw [Finset.card_image_le, tame.dim_le, σ.dim_le_size]
  have jump : σ.Absorbs 𝒮 := hσ.of_ack_le (by norm_num)
  have step : SubvarietiesHaveFormRatio (σ s) C (z ∘ X.x) S :=
    tame.subvarietiesHaveFormRatio_of_big jump good values.ge big hm
  exact step.affineAbsLogHeight_le (values.le.trans low) jump card hH ((σ.mono (by omega)).trans hb)

/-- The general type bound without boundary and without constants. Let the `m`-canonical map be
generically finite, `m ≤ σ s`, let the coordinates have level `s`, and let `σ` absorb `ack 6`. A
point over a number field `F` that is generic up to level `s + 1000` has height at most
`b * degreeDiscrError F b` for each `b ≥ σ (s + 20)`. -/
theorem IsGenericAtLevel.affineAbsLogHeight_le_degreeDiscrError [NumberField F]
    [WittVanishing.HasSmallInterpolants F] {X : AffineModel k K ν}
    (tame : X.IsGenericAtLevel σ s (s + 1000) z) (hσ : σ.Absorbs (ack 6))
    (big : HasBigPluricanonicalSystem k K m) (hm : m ≤ σ s) {b} (hb : σ (s + 20) ≤ b) :
    affineAbsLogHeight (z ∘ X.x) ≤ b * degreeDiscrError F b :=
  -- No prime meets the empty boundary.
  calc affineAbsLogHeight (z ∘ X.x)
    _ ≤ b * (truncatedCount ∅ + 0 + degreeDiscrError F b) :=
      tame.affineAbsLogHeight_le_of_big hσ (good := ⟨finite_empty, fun _ _ _ _ ↦ id⟩) big hm
        (hH := le_rfl) (low := by simp) hb
    _ = _ := by simp [truncatedCount]

end FunctionField.AffineModel
