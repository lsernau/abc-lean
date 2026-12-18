import New.Vojta.Foliation.Darboux
import New.Vojta.Foliation.AlgebraicLeaves

/-!
# No form of very negative height at a generic point

This is the main file of the folder, the input of step 10 of the overview, the short basis theorem
(*Span*). Let `f` be a tuple over a number field `k`, of height `O(J)` for a large `J`. Let it have
equations of bounded size over numbers of height `o(J)` and some of its coordinates `t`, which have
no relation over such numbers up to far larger bounds. Then `f` can be differentiated like a
function of `t`. The image `V` of `dlog f` has the maximum norm, at primes modulo simple poles along
`ord f` (`logTangentNorm`). A form has *height* at most `s`, a real of either sign, if its log
operator norms average at most `s` over the places (`IsFormOfHeightLE`).
Main result (`IsSmallAlgebraicFamily.le_ker_of_isFormOfHeightLE`): for `a` bounded, a form on `V`
of height below `-J / a` is zero, so `V` has no quotient line of very negative degree. The short
tangent theorem gives this only for the degree of `V` itself, which suffices if `V` is a line, as
for `f = (t, 1 - t)`. By transference short vectors then span `V` (`ShortBasis.Main`). The folder
takes from earlier ones the short tangent theorem
(`LogTangent.hasShortFamily_of_not_hasSmallRelation`) and the tangent lifting theorem
(`Vojta.exists_liftsTangentVectors`).

The method is that of generic semipositivity (Miyaoka; Campana and Păun): a sufficiently positive
subbundle of a tangent bundle is a foliation with algebraic, rationally connected leaves. So, if
there are no such leaves,
quotients of the *co*tangent bundle have degree at least `0`. Here it is quotients of a log tangent
space, as the poles allowed raise its degree by a truncated counting function: for `f = (t, 1 - t)`
the degree is at most `log rad + log 2` less the height of `t`, and that it is `≳ 0` gives abc. As
`V` has degree `≳ 0`, a quotient of negative degree has a kernel of positive degree, and there the
method starts.

Signs. From here on all is said in heights, as in the statements; a height is minus an Arakelov
degree, and `≲` hides small shares of `J`.
* A subspace: a line `k u` has the height `avg log ‖u‖_w`, so small vectors make it negative.
* A quotient: the *normal height* `h = height T - height W` (`normalHeight`) is that of `T / W`.
* A form `θ ≠ 0` on `W` of height at most `s`: `height (ker θ) ≤ height W + s`
  (`height_inf_ker_le`), so the line `W / ker θ` has height at least `-s`. Call `W` *positive* if no
  nonzero form on it has height at most a small `s > 0` (`HasNoShortForm`).

Let `W` be the leaf direction of a foliation at `t` (`IsFoliation`) in the tangent space `T`, and
`h` its normal height. The claim is `h ≲ 0`.
1. If `h` is large, a form on `W` gives a foliation of smaller rank with `h' > 0`
   (`exists_lt_normalHeight`). Let `θ ≠ 0` have height at most `s` on `W`, with
   `h > s + dim T · max(s, 0)` by a margin. The kernel `W₀` has the normal height `h₀ ≥ h - s > 0`,
   and `height T ≲ 0` by the short tangent theorem (`height_range_dlog_le`). So
   `height W₀ = height T - h₀ ≤ 0`. Then a foliation of smaller rank, perhaps at a point with more
   coordinates, has `h' ≳ h₀ - dim T · max(s, 0) > 0` (`Darboux`). The last term bounds what `dθ`
   costs.
2. Every foliation has `h ≲ 0` (`normalHeight_le`), by induction on the rank. Take a small `s > 0`.
   If `W` is positive, the leaves are fibres of an algebraic map `g` (`Algebraicity`), and `h` is at
   most about the height of the image of `dlog g`, which is `≲ 0` (`AlgebraicLeaves`). If not, item
   1 would turn a positive `h` into a positive `h'`. The norm is not fixed: positivity is asked for
   the norms from all bounded families of numbers, and the family that gives a form is added to `f`.
   This lowers `h` by at most `(dim T) ^ 2` (`normalHeight_le_sumElim`).
3. The space `T` is a foliation with `h = 0`. By item 1 a nonzero form of height `s ≪ 0` on it would
   give a foliation with `h' > 0`, against item 2.

Example: let `θ = dz - c dx` at `t = (x, z)` have height `s ≪ 0`. If the slope `c` is algebraic over
`t`, the line `W = ker θ` is a foliation with `h ≳ -s > 0`. If not, pass to `(x, z, c)`. There `dθ`
makes the plane `H = ker θ` its own dual by a form of height `≲ s < 0`, so `height H ≳ 0`, and the
foliation by points has `h = height T' ≳ -s + height H ≳ -s`, against the short tangent theorem. In
the statements read `𝓈 m` as "bounded", `𝓈 m * J` as `O(J)`, `J / 𝓈 m` as `o(J)`, *generic* as
transcendental over the numbers of height `o(J)`, and a bound on the room as "enough operations are
allowed for the dimension".

Read `GenericPoint` (the bounds and the glossary) and `Calculus` (numbers as functions),
`FoliatedPoint` (definitions), `SecondFundamentalForm` and `ExteriorDerivative` (local estimates),
`Darboux` (lowering the rank), `Algebraicity` and `AlgebraicLeaves` (the other case), then this
file.
-/

open NumberField Set LogTangent Module Vojta.TangentLift

namespace Foliation

open DegreeHeightScale.GenericPoint

variable {k : Type} [Field k] [NumberField k] [WittVanishing.HasSmallInterpolants k]
    {Λ : DegreeHeightScale k} {U : Type} [Fintype U] {P : Λ.GenericPoint U} {𝓈 : GrowthScale}
    {ι : Type} [Fintype ι] {f : ι → k} {m : ℕ}

/-- **A form of low height lowers the rank** (item 1 of the head). Take a foliation at a generic
point of `T = k ^ U`, with leaf direction `W` and normal height `h`, the height of `T / W`. Let a
linear form `θ ≠ 0` on `W` have height at most `s`, so that `T / ker θ` has height at least `h - s`.
If `h` exceeds `s + #U max(s, 0)` by a margin, then some foliation `W'` of smaller rank, at some
generic point `P'`, has normal height above `J / 𝓈 (m + 30)`, for the norm from some numbers `F`
with the bound `𝓈 (m + 30)`, an index that is merely large enough. In the proof `P'` extends `P`,
and `W'` is the radical of the two-form `dθ` on `ker θ` (`Hyperplane.radical`).

The bounds are terms of the fast-growing sequence `𝓈`. The term `a = 𝓈 m` bounds the numbers `f`
whose logarithmic differentials give the norm on `T` (`hf`), and the margin is `2 J / a`, for the
unit of height `J`. The rank is at most `𝓈.dim m`, so it may serve as an exponent. The *room* of a
point bounds the number of algebraic operations allowed there. It is at least `𝓈 (m + n + 32)` at
`P` and `𝓈 (m + n + 30)` at `P'`: the new point costs two terms, and `n` stay for the caller. -/
theorem IsFoliation.exists_lt_normalHeight {W} (hW : IsFoliation P W) {n : ℕ} {s : ℝ} {θ}
    {injective : Function.Injective (P.dlog f)} (hf : P.IsSmallAlgebraicFamily (𝓈 m) f)
    (hr : finrank k W ≤ 𝓈.dim m) (hA : 𝓈 (m + n + 32) ≤ P.room)
    (short : (P.norm injective).IsFormOfHeightLE W s θ) (ne : ¬ W ≤ θ.ker)
    (large : 2 * (Λ.J / 𝓈 m) + s + Fintype.card U * max s 0 < P.normalHeight injective W) :
    ∃ (U' : Type) (_ : Fintype U') (P' : Λ.GenericPoint U') (W' : Submodule k (U' → k))
      (κ : Type) (_ : Fintype κ) (F : κ → k) (injective' : Function.Injective (P'.dlog F)),
      IsFoliation P' W' ∧ finrank k W' < finrank k W ∧ 𝓈 (m + n + 30) ≤ P'.room ∧
        P'.IsSmallAlgebraicFamily (𝓈 (m + 30)) F ∧
        Λ.J / 𝓈 (m + 30) < P'.normalHeight injective' W' := by
  -- The hyperplane `Z` consists of the kernel `W₀` of the form, its equation `Z.form` and the
  -- extended point `Z.point`. The normal height of `W₀` is `h₀ ≥ h - s`.
  have U_le : Fintype.card U ≤ 𝓈 m := hf.dim_le injective
  have power_le : 𝓈 (m + n + 30) ^ (finrank k W + 2) ≤ 𝓈 (m + n + 32) := by small
  obtain ⟨Z, room : Z.point.room = 𝓈 (m + n + 30), form_short⟩ :=
    hW.exists_hyperplane short ne (by small) (power_le.trans hA)
  let h₀ := P.normalHeight injective Z.toSubmodule
  have kernel : (P.norm injective).height Z.toSubmodule ≤ (P.norm injective).height W + s :=
    form_short.height_inf_ker_le _ (Z.mem Z.p) (by simp [Z.slope_p])
  have le_plane : P.normalHeight injective W ≤ h₀ + s := by
    unfold h₀ normalHeight
    linarith only [kernel]
  -- As `T` has height at most `J / a`, it follows that `W₀` has height at most `0`.
  have whole : (P.norm injective).height ⊤ ≤ Λ.J / 𝓈 m := by
    simpa [DegreeHeightScale.GenericPoint.norm] using hf.height_range_dlog_le (by small)
  have nonpos : (P.norm injective).height Z.toSubmodule ≤ 0 :=
    calc _ = (P.norm injective).height ⊤ - h₀ := (sub_sub_cancel ..).symm
      _ ≤ 0 := by linarith [show 0 ≤ Fintype.card U * max s 0 + Λ.J / 𝓈 m by positivity [Λ.J_pos]]
  -- So the Darboux step applies.
  obtain ⟨κ, _, F, injective', hF, le_radical : h₀ ≤
      Z.point.normalHeight injective' Z.radical + Fintype.card U * max s 0 + Λ.J / 𝓈 m⟩ :=
    Z.exists_le_normalHeight_radical hf (by small [room.ge]) hr form_short nonpos
  -- The new foliation is the radical, at the extended point. It remains to bound its normal height.
  refine ⟨_, _, Z.point, Z.radical, κ, _, F, injective',
    Z.isFoliation_radical, Z.finrank_radical_lt, room.ge, hF, ?_⟩
  calc Λ.J / 𝓈 (m + 30) ≤ Λ.J / 𝓈 m := Λ.J_div_le (by small)
    _ < Z.point.normalHeight injective' Z.radical := by linarith only [large, le_plane, le_radical]

/-- **Every foliation has nearly nonpositive normal height** (item 2 of the head), that is, a normal
bundle of nearly nonnegative degree. Let `W` be the leaf direction of a foliation in the tangent
space `T`, normed by `dlog f`. Let `a = 𝓈 m` bound the count, the equations and the heights of the
numbers `f` (`hf`), and let `J` be the unit of height. Then `T / W` has height at most `J / a`. This
is an analogue of generic semipositivity (see the head). The rank is at most `𝓈.dim m`, and the
point has room for `150` terms of `𝓈` for each step of the induction on the rank (`hA`); a step
raises `m` by `69`, and its new point costs two terms of the room. -/
theorem IsFoliation.normalHeight_le {W} (hW : IsFoliation P W)
    {injective : Function.Injective (P.dlog f)} (hf : P.IsSmallAlgebraicFamily (𝓈 m) f)
    (hr : finrank k W ≤ 𝓈.dim m) (hA : 𝓈 (m + 150 * (finrank k W + 1)) ≤ P.room) :
    P.normalHeight injective W ≤ Λ.J / 𝓈 m := by
  -- The leaves are algebraic, or a form of height at most `4 η` lowers the rank. Here `η` is far
  -- below `J / a`.
  induction rank : finrank k W using Nat.strong_induction_on generalizing U ι m with
  | _ r ih =>
  subst rank
  set r := finrank k W
  let η := Λ.J / 𝓈 (m + 6)
  by_cases positive : HasNoShortForm P W (𝓈 (m + 36)) (4 * η)
  · -- The leaves of a positive foliation are algebraic: they have enough first integrals.
    have algebraic (p : Option (Fin r) → ι) :
        HasRelationOverFirstIntegrals P W (𝓈 (m + 25)) (f ∘ p) :=
      hW.hasRelationOverFirstIntegrals (by small) positive (by small)
        (hf.mono.comp p (by small))
    calc _ ≤ Λ.J / 𝓈 (m + 25) :=
          normalHeight_le_of_hasSmallRelation hf.mono (by small) algebraic (by small)
      _ ≤ _ := Λ.J_div_le (by small)
  -- Otherwise a form `φ ≠ 0` has height at most `4 η` for some numbers `g`. Add them to `f`, so
  -- that the pullback of `φ` has this height for the norm on `T`.
  simp only [HasNoShortForm, not_forall, Submodule.map_le_iff_le_comap] at positive
  obtain ⟨κ, _, g, φ, hg, short, ne⟩ := positive
  have extended : P.IsSmallAlgebraicFamily (𝓈 (m + 39)) (Sum.elim f g) := hf.sumElim hg
  have separates : Function.Injective (P.dlog (Sum.elim f g)) :=
    fun _ _ eq ↦ injective congr($eq ∘ Sum.inl)
  have pullback : (P.norm separates).IsFormOfHeightLE W (4 * η) (φ ∘ₗ P.dlog g) :=
    short.comp fun _ _ ↦ dlogNorm_comp_le (y := Sum.elim f g) .inr
  -- Suppose that the claim fails. The new numbers lower the normal height by at most `#U ^ 2`, so
  -- it is still positive, by a margin of many times `η`.
  by_contra! large
  have U_le : Fintype.card U ≤ 𝓈 m := hf.dim_le injective
  have cost : (4 * Fintype.card U + 6) * η + Fintype.card U ^ 2 ≤ Λ.J / 𝓈 m :=
    mod_cast P.mul_J_div_add_le (n := m + 3) (by small) (by small) (by small)
  have margin : 2 * (Λ.J / 𝓈 (m + 39)) + 4 * η + Fintype.card U * max (4 * η) 0 <
      P.normalHeight separates W := by
    grw [normalHeight_le_sumElim injective separates, finrank_pi] at large
    grw [max_eq_left (by positivity [Λ.J_pos]),
      show Λ.J / 𝓈 (m + 39) ≤ η from Λ.J_div_le (by small)]
    linarith only [large, cost]
  -- So a foliation `W'` of smaller rank, at a point `P'` normed by numbers `F`, has large normal
  -- height, against the induction hypothesis. The rank, the bound `𝓈 (m + 69)` of `F` and the
  -- room of `P'` meet its conditions.
  obtain ⟨U', _, P', W', ι', _, F, injective',
      hW' : IsFoliation P' W', lt : finrank k W' < r, room, hF, large'⟩ :=
    hW.exists_lt_normalHeight (n := 150 * r) extended (by small) (by small) pullback ne
      margin
  exact large'.not_ge (ih _ lt hW' hF (by small) (by small) rfl)

/-- **No nonzero linear form of very negative height.** Let `V` be the image of `dlog f`, for at
most `a = 𝓈 m` numbers `f` of height at most `a J`, small algebraic of complexity `a` at the
generic point, whose coordinates are among them. Let `θ` be a linear form on `k ^ ι` with
`|θ x|_w ≤ exp (β w) ‖x‖_w` for `x ∈ V` and all places `w`, where `β` has finite support and average
at most `-ℓ < -J / a`, and `‖·‖` is the maximum norm modulo simple poles along `ord f`
(`logTangentNorm`). Then `θ` vanishes on `V`. By `hA` the point allows enough algebraic operations
for the induction on foliations of rank up to the dimension; the number `151` is merely large
enough. The class `HasSmallInterpolants k`, the arithmetic input, holds for every number field. -/
theorem DegreeHeightScale.GenericPoint.IsSmallAlgebraicFamily.le_ker_of_isFormOfHeightLE
    (hf : P.IsSmallAlgebraicFamily (𝓈 m) f) (among : range P.t ⊆ range f)
    (hA : 𝓈 (m + 151 * (Fintype.card U + 1)) ≤ P.room) {ℓ : ℝ} (hℓ : Λ.J / 𝓈 m < ℓ) {θ}
    (hθ : (logTangentNorm f).IsFormOfHeightLE (P.dlog f).range (-ℓ) θ) :
    (P.dlog f).range ≤ θ.ker := by
  -- The coordinates are among the `f l`, so `dlog f` is injective.
  have injective : Function.Injective (P.dlog f) := fun u u' eq ↦ funext fun s ↦ by
    obtain ⟨l, hl⟩ := among ⟨s, rfl⟩
    have both (u) : f l * P.dlog f u l = u s := by rw [P.mul_dlog, hl, P.deriv_coord]
    rw [← both u, eq, both]
  have rank : finrank k (⊤ : Submodule k (U → k)) = Fintype.card U := by simp
  -- All tangent vectors form a foliation with a single leaf, so its normal height is zero.
  have height_zero : P.normalHeight injective ⊤ = 0 := sub_self _
  rw [LinearMap.range_eq_map] at hθ ⊢
  have pullback : (P.norm injective).IsFormOfHeightLE ⊤ (-ℓ) (θ ∘ₗ P.dlog f) :=
    hθ.comp fun _ _ ↦ le_rfl
  -- Use an index `n` above the rank.
  let n := m + Fintype.card U + 1
  have margin :
      2 * (Λ.J / 𝓈 n) + -ℓ + Fintype.card U * max (-ℓ) 0 < P.normalHeight injective ⊤ := by
    have share : 2 * (Λ.J / 𝓈 n) < ℓ := hℓ.trans_le' (Λ.mul_J_div_le (by small))
    rw [height_zero, max_eq_right (neg_nonpos.2 (Λ.J_div_pos.trans hℓ).le)]
    linarith
  -- A nonzero form would give a foliation `W'` of large normal height, at a point `P'` normed by
  -- numbers `F`. There is none: its rank is below `#U`, so `P'` has room for the induction.
  rw [Submodule.map_le_iff_le_comap]
  by_contra ne
  obtain ⟨U', _, P', W', κ, _, F, injective',
      hW' : IsFoliation P' W', lt, room, hF, large⟩ :=
    isFoliation_top.exists_lt_normalHeight (n := 150 * Fintype.card U) hf.mono (by small)
      (hA.trans' (𝓈.mono (by omega))) pullback ne margin
  replace lt : finrank k W' < Fintype.card U := lt.trans_eq rank
  exact large.not_ge (hW'.normalHeight_le hF (by small) (by small))

end Foliation
