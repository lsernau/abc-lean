import New.GeneralType.BigPairs.LogTensorBound
import New.Vojta.TangentVectors.OffHypersurfaces

/-!
# The height bound by induction on the dimension

This file is the induction behind the general type bound of `BigPairs.Main`.
It lowers the dimension by cutting with one equation at a time. Let `y` be a point over a
number field `F` such that each subvariety of bounded degree through `y` is a point or has positive
logarithmic Kodaira dimension, in an effective form (`SubvarietiesHaveFormRatio`). Then
`h(y) ≤ b (N + H + η)` (`SubvarietiesHaveFormRatio.affineAbsLogHeight_le`), where `H` bounds the
heights of the constants. The words *size*, *scale*, *level*, *small*, *generic*, `N` and `η` are
those of `BigPairs.LogTensorBound`. The hypothesis is best read through the criterion
`SubvarietiesHaveFormRatio.of_forall_isGenericAtLevel`, and of the offsets in levels such as
`s + 1550` only the order matters.

Suppose that `h = h(y)` is larger. Cut the variety through `y` by a hypersurface whose coefficients
have height far below `h`, and repeat. At the end `y` is cut out by such equations, so its height is
below `h`, which is absurd. The one deep input is the short tangent theorem
(`LogTangent.hasBoundedHeightRelation_or_hasShortFamily`): it gives such a hypersurface at once, or
short tangent vectors. In the second case a nonconstant ratio `a` of pluricanonical forms has a
value `c = a(y)` of small height (`IsGenericAtLevel.absLogHeight₁_le_of_mem_tensorRatios`), and `a =
c` is the hypersurface. The coefficients of the cuts may have height far above `H`. This does no
harm: they become constants of the next variety, short vectors are tangent to the relations over the
constants and so do not differentiate them, and their height is still far below `h`.
The section "One more equation" explains the bookkeeping and has an example.

Used in `BigPairs.Main`, `New.Faltings.Cosets.OffCosets` and `New.Mixed.Heights.Szpiro`.
-/

open Set Size NumberField LogTangent Real

variable {k K F ν : Type} [Field F] [NumberField F] [Finite ν] {σ : GrowthScale} {s g : ℕ} {H : ℝ}

namespace FunctionField

namespace AffineModel

variable [Field k] {𝔠 : Finset k} [Field K] [Algebra k K] {X : AffineModel k K ν 𝔠}
  {z : Specialization K F}

namespace IsGenericAtLevel

-- Standing hypothesis: `X` has level `s`, and the functions of level `s + 3000` are defined at `z`.
variable (tame : X.IsGenericAtLevel σ s (s + 3000) z)
include tame

omit [NumberField F] in
/-- **A nonconstant function gives an equation over its value.** Let `a` be a function of level
`s + 1550`, like the ratios of small tensors, that is not algebraic over `k`. Then the values of the
transcendence basis satisfy an equation of size `σ (s + 1550)` over the value of `a` and the values
of the constants. -/
theorem hasSmallRelation_of_notMem_algebraicClosure {a}
    (small : a ∈ X.smallFunctions σ (s + 1550)) (moves : a ∉ algebraicClosure k K) :
    HasSmallRelation (σ (s + 1550)) (insert (z a) (z '' (algebraMap k K '' 𝔠)))
      (z ∘ X.parameters) := by
  -- The value of `a` is a root over the values of the constants `c` and the basis `p`, but not over
  -- those of `c` alone. By exchange, its equation is one for the values of `p`.
  set c := algebraMap k K '' 𝔠
  set p := X.parameters
  have root : z a ∈ smallPolyRoots (σ (s + 1550)) (z '' c ∪ range (z ∘ p)) := by
    simpa only [image_union, range_comp z] using
      tame.generic.val_mem_smallPolyRoots small
  have free : z a ∉ smallPolyRoots (σ (s + 1550)) (z '' c) := by
    rw [tame.map_mem_smallPolyRoots_iff (fun _ hc ↦ mem_smallPolyRoots_of_mem (.inl hc)) small]
    exact fun root ↦ moves <| mem_algebraicClosure_iff.2 <|
      isAlgebraic_of_mem_smallPolyRoots_of_isAlgebraic (by simp [isAlgebraic_algebraMap]) root
  rw [mem_smallPolyRoots_iff_hasSmallRelation] at root free
  simpa using root.exchange.resolve_left free

/-! ### One more equation

Each cut raises the degree of the equations, while their coefficients must keep a height far below
`h = h(y)`. Both are measured on the fixed scale `𝒮 t = ack 5 t` (`Size.𝒮`; the lemmas on one
variety hold for any scale `σ`). Roughly, an equation has *type* `[t, u]` if its degree is at most
`𝒮 t` and its coefficients have height at most `h / 𝒮 u`. This is useful while `t` is well below
`u`: a root then has height at most about `𝒮 t * h / 𝒮 u`, which is below `h`. Precisely, it is an
integer polynomial of size `𝒮 t` in its unknowns and in numbers of `F` of height at most `h / 𝒮 u`
(`numbersOfHeightLE`), nonzero as a polynomial in the unknowns. The word does not occur in the
code, which writes out the two
bounds: `HasSmallRelation` says that a tuple satisfies such an equation, and `smallPolyRoots` are
the roots of such equations in one unknown. An equation of type `[t, u]` also has the type of each
interval inside `[t, u]`, since a larger `t` allows a higher degree and a smaller `u` a larger
height. So each cut can only shrink the interval in which all equations so far are counted.

Let `y` be algebraic over some of its coordinates, the *free* ones, by equations of type `[t, u]`,
and let `t < v < u`. If the free coordinates have no equation of about this type, they are the
parameters of a small variety on which `y` is generic. The short tangent theorem gives an equation
of type about `[v, u]` between them, or tangent vectors of total length `h / 𝒮 v`, and then the
ratio gives an equation of type `[t, v]`. We do not know which case occurs, so `v` is taken well
inside the interval. In both cases one free coordinate drops out and a third of the length is left.

For example, let `y` lie on a surface of general type, with free coordinates `y₁`, `y₂` and an
interval of length `9`, in units of `4000` levels. The first cut gives `P(y₁, y₂) = 0`, a curve
through `y`, with an interval of length `3`. By hypothesis the curve has genus at least two, so it
has a ratio `a = ω₂ / ω₁` of regular differentials. The second cut gives an equation for `y₁` alone,
with an interval of length `1`. So `h(y) < h`. -/

/-- **Short tangent vectors at a point on no hypersurface of small height.** Let the values of the
transcendence basis have height at most `h` and satisfy no equation of size `σ (v + 32)` over the
numbers of height at most `h / σ u`. Then the tangent space has a basis of vectors that are integral
up to simple poles at the primes and whose lengths add up to at most `h / σ v`
(`HasShortTangentBasis`). Here `v` is at least the level up to which functions are defined at `z`,
and `h` is large against a bound `H` for the heights of the constants and the error term `η`.
This is where the short tangent theorem enters. Its class `HasSmallInterpolants` is no restriction:
it has an instance for every number field. -/
theorem hasShortTangentBasis_of_not_hasSmallRelation [WittVanishing.HasSmallInterpolants F] {u v}
    (low : z '' (algebraMap k K '' 𝔠) ⊆ numbersOfHeightLE F H) (le_v : s + 3000 ≤ v)
    (le_u : v + 32 ≤ u) (error : degreeDiscrError F (σ u) ≤ H)
    {h : ℝ} (large : σ (u + 60) * H ≤ h)
    (height_le : ∀ l, absLogHeight₁ (z (X.x (X.basisIndex l))) ≤ h)
    (generic : ¬ HasSmallRelation (σ (v + 32)) (numbersOfHeightLE F (h / σ u))
      (z ∘ X.parameters)) :
    X.HasShortTangentBasis σ s X.parameters z 0 (h / σ v) := by
  -- We have `1 ≤ H ≤ h`, and the sizes in use are at most `σ v`.
  have size_le (n) (le : n ≤ 3000 := by omega) : σ (s + n) ≤ σ v := σ.mono (by omega)
  have one_le : 1 ≤ H := (one_le_degreeDiscrError ..).trans error
  have H_le : H ≤ h := by grw [← large, ← σ.one_le_cast, one_mul]
  have nonneg : 0 ≤ h := by linarith
  -- List the parameters and all small functions. Their values `x` are few, and are small roots over
  -- the values of the constants and of the parameters. So their heights are `O(h)`.
  let f : Fin X.n ⊕ X.smallFunctions σ (s + 1100) → K := Sum.elim X.parameters (↑)
  let x := z ∘ f
  have few : Fintype.card (Fin X.n ⊕ X.smallFunctions σ (s + 1100)) ≤ σ v :=
    (tame.card_sum_smallFunctions_le X.basis.1).trans (size_le 1112)
  have root (l) :
      x l ∈ smallPolyRoots (σ (s + 1100)) (numbersOfHeightLE F H ∪ range (x ∘ .inl)) := by
    have small : f l ∈ X.smallFunctions σ (s + 1100) :=
      l.rec (fun _ ↦ smallFunctions_mono le_self_add (tame.x_mem _)) Subtype.prop
    refine smallPolyRoots_mono le_rfl ?_ (tame.generic.val_mem_smallPolyRoots small)
    rw [image_union, ← range_comp]
    exact union_subset_union_left _ low
  have heights (l) : absLogHeight₁ (x l) ≤ σ v * h := by
    grw [← size_le 1110]
    refine absLogHeight₁_le_mul_of_mem_smallPolyRoots tame.absorbs (root l) (one_le.trans H_le) ?_
    rintro _ (low | ⟨l, rfl⟩)
    · exact low.trans H_le
    · exact height_le l
  -- As there is no relation, there are short vectors `e r` of lengths `ℓ r`, tangent to the
  -- relations of `x`. Their entries at the parameters form a basis.
  obtain ⟨e, ℓ, tangent : ∀ r, e r ∈ relationTangentSpace (σ v) x (numbersOfHeightLE F H),
      det_ne : (Matrix.of fun r ↦ e r ∘ .inl).det ≠ 0, short : ∀ r, IsShort x (ℓ r) (e r),
      sum_le : ∑ r, ℓ r ≤ h / σ v⟩ :=
    exists_isShort_det_ne_zero_of_not_hasSmallRelation tame.absorbs few le_u error large heights
      .inl generic fun l ↦ smallPolyRoots_mono (size_le 1100) le_rfl (root l)
  -- They serve at all places `w`, with the bounds `ℓ r` at infinity and `0` at the primes.
  refine ⟨.of fun r ↦ e r ∘ .inl, fun r w ↦ w.arch * ℓ r, fun r w ↦ ⟨e r, ?_, rfl, short r w⟩,
    det_ne, by fun_prop, ?_, by simp⟩
  · -- Keep only the relations over the values of the constants.
    exact relationTangentSpace_anti (size_le 1112) low (tangent r)
  · -- The mean of the bounds over the places is the length `ℓ r`.
    simpa only [placeAverage_arch_mul] using sum_le

end IsGenericAtLevel

end AffineModel

open AffineModel FunctionField.Specialization

variable {C : Finset F} {y : ν → F} {S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 F))}
  {d : ℕ} {T : Fin d → ν} {p : Fin d → F}

variable (s S) in
/-- A tuple of numbers lists the values of the parameters at a generic point of a variety of level
`s` for the scale `𝒮`, which has a nonconstant ratio of pluricanonical forms with logarithmic poles
along some boundary, and so has positive logarithmic Kodaira dimension. An example is `ℙ¹` minus
`0`, `1`, `∞` with the ratio `(t - 1) / t` of `dt / t` and `dt / (t - 1)`. The single constructor
only says that there exist a variety with coordinates `X`, a point `z` of it and a boundary `Δ` with
the following properties.
* `tame`: `X` has level `s`, and `z` is generic up to level `s + 3000`. The tuple is the value of
  the transcendence basis of `X` at `z`.
* `constants_mem`: the constants take values in the set `C` of numbers. The point `z` may specialize
  them, so `k` need not be `F`: the variety may be the generic fibre of a family.
* `good`: `z` meets `Δ` only at the finitely many primes `S`.
* `ratio`: not all ratios of small forms are constant, that is, algebraic over `k` (the argument `0`
  means forms, not tensors). -/
inductive HasFormRatio (C : Set F) : ∀ {d}, (Fin d → F) → Prop
  | intro {k K ν : Type} [Field k] [CharZero k] {𝔠 : Finset k} [Field K] [Algebra k K] [Finite ν]
      {X : AffineModel k K ν 𝔠} {z : Specialization K F} {Δ}
      (tame : X.IsGenericAtLevel 𝒮 s (s + 3000) z)
      (constants_mem : z '' (algebraMap k K '' 𝔠) ⊆ C)
      (good : X.MeetsBoundaryOnlyAt 𝒮 s Δ z S)
      (ratio : ¬ X.tensorRatios 𝒮 s Δ X.parameters 0 ⊆ algebraicClosure k K) :
      HasFormRatio C (z ∘ X.parameters)

/-- The set that contains the values of the constants may be enlarged. -/
theorem HasFormRatio.mono {C C' : Set F} (model : HasFormRatio s S C p) (le : C ⊆ C') :
    HasFormRatio s S C' p := by
  obtain ⟨tame, constants_mem, good, ratio⟩ := model
  exact ⟨tame, constants_mem.trans le, good, ratio⟩

/-- **One more equation**: a nonconstant ratio of pluricanonical forms cuts the variety at a high
point. Let the numbers `p`, of height at most `h`, be the parameters of a generic point on a variety
of level `s` with such a ratio (`HasFormRatio`), and let `h / 𝒮 (u + 60)` bound the heights of its
constants, the count of the primes `S` and the error term. Let `s + 3000 ≤ v` and `v + 33 ≤ u`. Then
`p` satisfies an equation of size `𝒮 (s + 1550)` over the numbers of height at most `h / 𝒮 v`
(from the value of the ratio), or one of the larger size `𝒮 (v + 33)` over those of the smaller
height `h / 𝒮 u` (if there are no short tangent vectors). These are the left and the right part of
the interval. The margins `33` and `60` are the levels that the short tangent theorem costs. -/
theorem HasFormRatio.hasSmallRelation_left_or_right [WittVanishing.HasSmallInterpolants F] {u v h}
    (model : HasFormRatio s S (numbersOfHeightLE F (h / 𝒮 (u + 60))) p) (le_v : s + 3000 ≤ v)
    (le_u : v + 33 ≤ u) (height : ∀ l, absLogHeight₁ (p l) ≤ h)
    (count : truncatedCount S ≤ h / 𝒮 (u + 60))
    (error : degreeDiscrError F (𝒮 u) ≤ h / 𝒮 (u + 60)) :
    HasSmallRelation (𝒮 (s + 1550)) (numbersOfHeightLE F (h / 𝒮 v)) p ∨
      HasSmallRelation (𝒮 (v + 33)) (numbersOfHeightLE F (h / 𝒮 u)) p := by
  -- The heights in use are `1 ≤ H ≤ J ≪ h / 𝒮 v ≪ h`. Here `H` bounds the constants, `J` the total
  -- length of the short vectors and `h / 𝒮 v` the value of the ratio. Each gap absorbs the sizes of
  -- the variety.
  obtain @⟨k, K, _, _, _, _, _, _, _, X, z, Δ, tame, low, good, ratio⟩ := model
  set H := h / 𝒮 (u + 60)
  let J := h / 𝒮 (v + 1)
  have one_le : 1 ≤ H := (one_le_degreeDiscrError ..).trans error
  have pos : 0 < h := (div_pos_iff_of_pos_right (𝒮.cast_pos _)).1 (one_pos.trans_le one_le)
  -- If `p` has no equation of the second type, there is a basis of short tangent vectors.
  refine or_iff_not_imp_right.2 fun generic ↦ ?_
  have frames : X.HasShortTangentBasis 𝒮 s X.parameters z 0 J :=
    tame.hasShortTangentBasis_of_not_hasSmallRelation low (by omega) le_u error
      (large := (mul_div_cancel₀ h (𝒮.cast_pos _).ne').le) height generic
  -- There is a nonconstant ratio `a`. Forms are small on the short basis, so `a` has a value of
  -- small height, and this is an equation for `p`.
  obtain ⟨a, ratio, moves : a ∉ algebraicClosure k K⟩ := not_subset.1 ratio
  have H_le {r} (le : r ≤ u + 60 := by omega) : H ≤ h / 𝒮 r :=
    div_le_div_of_nonneg_left pos.le (𝒮.cast_pos r) (mod_cast 𝒮.mono le)
  have value : absLogHeight₁ (z a) ≤ 𝒮 (s + 1910) * J :=
    tame.absLogHeight₁_le_of_mem_tensorRatios (fun _ ↦ mem_smallPolyRoots_of_mem ∘ .inr) X.basis.1
      (low.trans fun _ ↦ le_trans' H_le) good (count.trans H_le) (one_le.trans H_le) frames ratio
  refine (tame.hasSmallRelation_of_notMem_algebraicClosure
    (tensorRatios_subset_smallFunctions ratio) moves).mono le_rfl ?_
  exact insert_subset (value.trans (𝒮.mul_div_le pos.le (by small) v.lt_add_one))
    (low.trans fun _ ↦ le_trans' H_le)

/-! ### The induction

Let the number `g` bound the sizes of the data and the number `n` of coordinates. Each cut costs
some levels, so the cuts are counted on the fixed scale `𝒮 t = ack 5 t`, which absorbs `ack 4` as
`BigPairs.SmallTensors` needs. They take `4000 * 3 ^ n` levels, and those from `g` to `𝒮 (g + 20)`
are enough. If `g ≤ σ s` for a scale `σ` that absorbs `𝒮`, then the whole loop costs only a few
levels of `σ`. -/

variable (g C y S) in
/-- The small subvarieties through the point `y` are points or have positive logarithmic Kodaira
dimension, in the effective form that the induction needs. On a surface of general type without
boundary it says roughly that the curves of bounded degree through `y` have genus at least two. It
holds at a generic point of a variety of general type, and off the infinite cosets in a subvariety
of an abelian variety.
A subvariety is given here by its parameters `T` and its constants `C'` alone; read first
the criterion `SubvarietiesHaveFormRatio.of_forall_isGenericAtLevel` below, in which the
subvarieties `X` are written out.

Precisely, take levels `t` to `t + 3420` of the scale `𝒮` between `g`, the size of the data, and
`𝒮 (g + 20)`, which leaves enough levels for all cuts. Let `y` be algebraic over `d > 0` coordinates
`y ∘ T` and a set `C' ⊇ C` of numbers by equations of size `𝒮 t`; these cut out the subvariety. Let
there be at most `𝒮.dim t` coordinates and numbers together, and let `y ∘ T` have no relation of
size `𝒮 (t + 3420)` over `C'`. Then `y ∘ T` are the parameters of a generic point on a variety of
level `t + 300` with constants in `C'` and a nonconstant ratio of pluricanonical forms, whose
boundary the point meets only at the primes `S` (`HasFormRatio`). The `300` levels leave room to
build the variety, the point must be generic on it for `3000` more, and making it so costs another
`120`. -/
def SubvarietiesHaveFormRatio : Prop :=
  ∀ ⦃t : ℕ⦄ (_start : g ≤ t) (_stop : t + 3420 ≤ 𝒮 (g + 20))
    ⦃C' : Finset F⦄ (_subset : C ⊆ C') (_few : Nat.card ν + C'.card ≤ 𝒮.dim t)
    ⦃d : ℕ⦄ ⦃T : Fin d → ν⦄ (_pos : 0 < d)
    (_algebraic : ∀ l, y l ∈ smallPolyRoots (𝒮 t) (C' ∪ range (y ∘ T)))
    (_free : ¬ HasSmallRelation (𝒮 (t + 3420)) C' (y ∘ T)),
    HasFormRatio (t + 300) S C' (y ∘ T)

/-- **It suffices to test the subvarieties over the field `F` of the point.** A function has *level*
`t` if it has an equation of degree and logarithmic height at most `𝒮 t` over the transcendence
basis and finitely many constants, for the fast growing scale `𝒮`. Consider the varieties `X` over
`F` with coordinates of level `t`, where `g ≤ 𝒮 t` and the constants include `C`, on which `y` is a
point `z` where all functions of level `t + 3300` are defined. Let each, unless it is a point, have
a boundary `Δ` that `z` meets only at the finitely many primes `S` and a nonconstant ratio of
pluricanonical forms of level `t + 300` with logarithmic poles along `Δ`. Then the hypothesis of the
height bound `SubvarietiesHaveFormRatio.affineAbsLogHeight_le` holds. -/
theorem SubvarietiesHaveFormRatio.of_forall_isGenericAtLevel
    (ratio : ∀ ⦃t⦄, g ≤ 𝒮 t → ∀ 𝔠 ⊇ C,
      ∀ ⦃K : Type⦄ [Field K] [Algebra F K] ⦃X : AffineModel F K ν 𝔠⦄ ⦃z⦄,
        X.IsGenericAtLevel 𝒮 t (t + 3300) z → IsAlgHomOn F z z.domain →
          z ∘ X.x = y → 0 < X.n → ∃ Δ, X.MeetsBoundaryOnlyAt 𝒮 (t + 300) Δ z S ∧
            ¬ X.tensorRatios 𝒮 (t + 300) Δ X.parameters 0 ⊆ algebraicClosure F K) :
    SubvarietiesHaveFormRatio g C y S := by
  -- The tuple `y` is a generic point of a small variety over `F` with the parameters `T`.
  intro t start _ C' subset few d T pos roots free
  obtain ⟨K, _, _, X, z, tame : X.IsGenericAtLevel 𝒮 t (t + 3300) z, hom, rfl : z ∘ X.x = y,
      rfl, rfl : X.basisIndex = T⟩ :=
    exists_isGenericAtLevel_isAlgHomOn absorbs_id few (y := y) (T := T)
      (by simpa using roots) (by simpa using free)
  obtain ⟨Δ, good, ratio⟩ :=
    ratio (start.trans 𝒮.strictMono.le_apply) C' subset tame hom rfl pos
  exact .intro (tame.mono (t.le_add_right 300))
    (constants_mem := by simp [image_image, hom.map_algebraMap]) good ratio

namespace SubvarietiesHaveFormRatio

variable (step : SubvarietiesHaveFormRatio g C y S) (card : Nat.card ν + C.card ≤ g)
  (low : ↑C ⊆ numbersOfHeightLE F H)
include step card low

section Level

variable {t : ℕ} (start : g ≤ t)
include start

/-- **A variety through the point, with constants of small height.** Let the small subvarieties
through `y` have ratios of forms (`step`), for at most `g ≤ t` coordinates and constants `C`
together, and let `t + 3430 ≤ 𝒮 (g + 20)`, so that `step` applies. Let each coordinate of `y`
be a root of a nonzero polynomial of size `𝒮 t` over `d > 0` coordinates `y ∘ T` and over
numbers of height at most `H`, like those in `C`. Let `y ∘ T` have no relation of a much larger size
over these numbers. Then `y ∘ T` are the parameters of a generic point on a small variety with a
ratio of forms (`HasFormRatio`) and constants of height at most `H`. -/
theorem hasFormRatio_numbersOfHeightLE (stop : t + 3430 ≤ 𝒮 (g + 20)) (pos : 0 < d)
    (roots : ∀ l, y l ∈ smallPolyRoots (𝒮 t) (numbersOfHeightLE F H ∪ range (y ∘ T)))
    (free : ¬ HasSmallRelation (𝒮 (t + 3430)) (numbersOfHeightLE F H) (y ∘ T)) :
    HasFormRatio (t + 310) S (numbersOfHeightLE F H) (y ∘ T) := by
  -- The equations of `y` over `y ∘ T` have few coefficients `c`. Add them to `C`.
  classical
  replace card : Nat.card ν + C.card ≤ 𝒮 t := card.trans (start.trans 𝒮.strictMono.le_apply)
  rw [← image_id (numbersOfHeightLE F H)] at roots
  obtain ⟨c, c_low, c_le : c.card ≤ Nat.card ν * (𝒮 t * 2 ^ 𝒮 t), over_c⟩ :=
    exists_finset_forall_mem_smallPolyRoots roots
  let C' := C ∪ c
  have few : Nat.card ν + C'.card ≤ 𝒮.dim (t + 10) := by
    grw [Finset.card_union_le, ← add_assoc, c_le]
    small [le_of_add_le_left card, absorbs_id]
  have low' : ↑C' ⊆ numbersOfHeightLE F H :=
    (Finset.coe_union C c).le.trans (union_subset low c_low)
  -- Apply the hypothesis at the level `t + 10`.
  have over_C' (l) : y l ∈ smallPolyRoots (𝒮 (t + 10)) (C' ∪ range (y ∘ T)) :=
    smallPolyRoots_mono (by small) (union_subset_union_left _ (by simp [C'])) (over_c l)
  have model : HasFormRatio (t + 310) S C' (y ∘ T) :=
    step (by omega) stop Finset.subset_union_left few pos over_C' (mt (·.mono le_rfl low') free)
  exact model.mono low'

/-- **The induction on the free coordinates.** Let the small subvarieties through `y` have ratios of
forms (`step`), for at most `g` coordinates and constants `C` together, and let `g ≤ t` and
`u ≤ 𝒮 (g + 20)`. Let `h` be the height of `y`, and let `H ≤ h / 𝒮 u` bound the heights of `C`,
the count `N` of the primes `S` and the error term `η`. If `u ≥ t + 4000 * 3 ^ d`, then `y` is not
algebraic over `d` coordinates `y ∘ T` by equations of type `[t, u]`, that is, of size `𝒮 t` over
numbers of height at most `h / 𝒮 u`. For if it is, the same holds with one coordinate less for the
left or the right part of the interval. Each part keeps a third of this length; the last third, at
least `4000` levels, pays for the margins at the ends. -/
theorem not_forall_mem_smallPolyRoots [WittVanishing.HasSmallInterpolants F] {u}
    (count : truncatedCount S ≤ H) (error : degreeDiscrError F (𝒮 (𝒮 (g + 20))) ≤ H)
    (H_le : H ≤ affineAbsLogHeight y / 𝒮 u) (stop : u ≤ 𝒮 (g + 20)) (gap : t + 4000 * 3 ^ d ≤ u) :
    ¬ ∀ l, y l ∈
      smallPolyRoots (𝒮 t) (numbersOfHeightLE F (affineAbsLogHeight y / 𝒮 u) ∪ range (y ∘ T)) := by
  -- Induct on `d`. The height `h` is positive, as it lies far above the error term.
  set h := affineAbsLogHeight y
  intro roots
  have one_le : 1 ≤ H := (one_le_degreeDiscrError ..).trans error
  have pos : 0 < h := (div_pos_iff_of_pos_right (𝒮.cast_pos u)).1 (by linarith)
  let A (u) := numbersOfHeightLE F (h / 𝒮 u)
  induction d generalizing t u with
  | zero =>
    -- Roots over numbers of height far below `h` do not reach the height `h`.
    have := Fintype.ofFinite ν
    have few : Fintype.card ν ≤ t := by simpa using (le_of_add_le_left card).trans start
    have lower := calc h
      _ ≤ ∑ l, absLogHeight₁ (y l) := affineAbsLogHeight_le_sum y
      _ ≤ 𝒮 (t + 11) * (h / 𝒮 u) := sum_absLogHeight₁_le_mul_of_mem_smallPolyRoots absorbs_id
        (by small [few.trans 𝒮.strictMono.le_apply]) roots (one_le.trans H_le)
        (by simp [numbersOfHeightLE])
      _ ≤ h / 𝒮 (t + 11) := 𝒮.mul_div_le pos.le le_rfl (by omega)
      _ < h := div_lt_self pos (mod_cast 𝒮.two_le _)
    exact lower.false
  | succ d ih =>
    -- With one coordinate less an interval of length `4000 * 3 ^ d` suffices. So there is no
    -- equation for a subinterval that is ten levels longer, as it would remove a coordinate.
    have length : 0 < 3 ^ d := by positivity
    have free {t' u'} (le : t ≤ t' ∧ t' + 10 + 4000 * 3 ^ d ≤ u' ∧ u' ≤ u) :
        ¬ HasSmallRelation (𝒮 t') (A u') (y ∘ T) := fun relation ↦ by
      have larger : h / 𝒮 u ≤ h / 𝒮 u' :=
        div_le_div_of_nonneg_left pos.le (𝒮.cast_pos _) (mod_cast 𝒮.mono le.2.2)
      obtain ⟨T', roots' : ∀ l, y l ∈ smallPolyRoots (𝒮 (t' + 10)) (A u' ∪ range (y ∘ T'))⟩ :=
        relation.exists_forall_mem_smallPolyRoots_pred fun l ↦
          smallPolyRoots_mono (𝒮.mono le.1) (union_subset_union_left _ fun _ ↦ larger.trans')
            (roots l)
      exact ih (by omega) (by omega) (by omega) (H_le.trans larger) roots'
    -- So `y` is generic on a variety with the parameters `T`. But this gives such an equation, left
    -- or right of `v = t + 3400 + 4000 * 3 ^ d`.
    obtain ⟨u, rfl⟩ : ∃ u', u = u' + 60 := ⟨u - 60, by omega⟩
    have model : HasFormRatio (t + 310) S (A (u + 60)) (y ∘ T) :=
      step.hasFormRatio_numbersOfHeightLE card (low.trans fun _ ↦ le_trans' H_le) start
        (by omega) d.succ_pos roots (free (by omega))
    have error' : degreeDiscrError F (𝒮 u) ≤ h / 𝒮 (u + 60) := by
      grw [degreeDiscrError_mono F (𝒮.mono (le_of_add_le_left stop)), error, H_le]
    obtain left | right := model.hasSmallRelation_left_or_right (v := t + 3400 + 4000 * 3 ^ d)
      (by omega) (by omega) (fun _ ↦ absLogHeight₁_le_affineAbsLogHeight y _)
      (count.trans H_le) error'
    · exact free (by omega) left
    · exact free (by omega) right

end Level

omit step card in
/-- **The height bound by induction.** Let the small subvarieties through `y` have nonconstant
ratios of forms (`step`), over constants `C` of height at most `H ≥ 0` (`low`). Then
`h(1 : y) ≤ b (N + H + η)` for each `b ≥ σ (s + 13)`, where `N` is the truncated count of the
primes `S` and `η` is the error term `degreeDiscrError F b`. There are at most `σ s` coordinates
and constants together (`card`), and the scale `σ` absorbs `𝒮`, the row `ack 5` of the Ackermann
function. -/
theorem affineAbsLogHeight_le [WittVanishing.HasSmallInterpolants F] (hσ : σ.Absorbs 𝒮)
    (step : SubvarietiesHaveFormRatio (σ s) C y S) (card : Nat.card ν + C.card ≤ σ s) (hH : 0 ≤ H)
    {b} (hb : σ (s + 13) ≤ b) :
    affineAbsLogHeight y ≤ b * (truncatedCount S + H + degreeDiscrError F b) := by
  -- The levels of `𝒮` from `g` to `u` are enough to cut once for each coordinate. As
  -- `g + 20 ≤ σ (s + 11)` and each `𝒮` costs one level of `σ`, the last size `𝒮 u` is at most `b`.
  replace hb : 𝒮 (𝒮 (σ s + 20)) ≤ b := (hσ.iterate_le (s := s + 11) (by small) 2).trans hb
  set g := σ s
  have gap : g + 4000 * 3 ^ Nat.card ν ≤ 𝒮 (g + 20) := by
    small [le_of_add_le_left card, absorbs_id]
  set u := 𝒮 (g + 20)
  -- The sum `H'` bounds each of its three terms.
  set H' := truncatedCount S + H + degreeDiscrError F b
  obtain ⟨count, le, error⟩ :
      truncatedCount S ≤ H' ∧ H ≤ H' ∧ degreeDiscrError F (𝒮 u) ≤ H' := by
    refine ⟨?_, ?_, (degreeDiscrError_mono F hb).trans ?_⟩ <;>
      linarith! [truncatedCount_nonneg (S := S), one_le_degreeDiscrError F b]
  -- If the bound fails, the induction applies to the interval `[g, u]` and a list `T` of all
  -- coordinates. But each coordinate occurs in the list, so is a small root over it.
  by_contra! high
  have H_le : H' ≤ affineAbsLogHeight y / 𝒮 u := by
    grw [le_div_iff₀' (𝒮.cast_pos u), hb, high]
    exact hH.trans le
  exact step.not_forall_mem_smallPolyRoots card (low.trans fun _ ↦ le.trans') le_rfl
    (T := (Finite.equivFin ν).symm) count error H_le le_rfl gap
    fun l ↦ mem_smallPolyRoots_of_mem (.inr (by simp))

end SubvarietiesHaveFormRatio

end FunctionField


