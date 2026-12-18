import New.Vojta.Foliation.Algebraicity
import New.Vojta.TangentLifting.Main

/-!
# Foliations with algebraic leaves

This file closes one of the two cases of the induction in `Foliation.Main` (for step 10 of the
overview): a foliation with algebraic leaves has a normal bundle of almost nonnegative degree. The
model is the foliation by the fibres of a map, such as the lines `y = const` in the plane, whose
normal bundle is pulled back from the tangent bundle of the base. Let `T` be the tangent space at
the generic point `P`, `W` a subspace of rank `r` (in use: the tangent space of the leaf), `f` the
numbers whose `df / f` norm `T`, and `h = height T - height W` the normal height, minus the degree
of `T / W`. The bounds `𝓈 s`, `A` and `J` are as in `Foliation.GenericPoint`, `a = 𝓈 s`, and
`P.deriv u ∘ f = df(u)`.

Main result (`normalHeight_le_of_hasSmallRelation`): let `r ≤ 𝓈.dim s`, and let any `r + 1` of the
`f l` be a zero of a nonzero polynomial of size `𝓈 s` (degree and `log₂` of the `ℓ¹`-norm) over
first integrals `y` (`dy = 0` on `W`), as `Foliation.Algebraicity` provides. Let `f`, and `y` with
these `r + 1`, be small algebraic families with the bound `𝓈 s` (`IsSmallAlgebraicFamily`), and let
`𝓈 (s + 33 r + 59) ≤ A`. Then `h ≤ J / a`. For `r + 1` numbers `x` the leaf is a hypersurface in a
family over `y`, so the tangent lifting theorem (`exists_liftsTangentVectors`) bounds `dx / x`
modulo `W` by a few polynomials in `y` (`exists_firstIntegrals_isSlow`). As `W` has rank `r`, a
distance from it can be tested on `r + 1` coordinates at a time, up to the factor `r + 1` at
infinity (a bound of Helly's type, `Place.exists_forall_abs_add_le`).
So the values `g` of all these polynomials and a small loss `μ`
have this property: at each place `w` each `u ∈ T` has a `z ∈ W` with
`‖u + z‖ ≤ exp (μ w) ‖dlog g (u)‖`. Hence `T / W` is isomorphic to the image `M` of `dlog g`, and
`h ≤ height M + dim T · (average of μ + dim T)` (`AdelicNorm.height_sub_le_of_bounded`, a
slope inequality). The short tangent theorem bounds `height M` by a small share of `J`
(`height_range_dlog_le`), and the loss is as small.
-/

open NumberField Set LogTangent Real Size Vojta Vojta.TangentLift MvPolynomial Module TrivSqZeroExt

variable {k ι : Type} [Field k] [NumberField k] {r s : ℕ}

/-- **A Helly-type bound for boxes.** Let `M ≤ k ^ ι` have rank `r`. Suppose that for any `r + 1`
coordinates `p` that separate the vectors of `M` some translate of `ξ` by `M` is at most `B` at `p`,
for the place `w`. Then one translate is at most `B` at all coordinates, times `r + 1` at infinity.
-/
theorem NumberField.Place.exists_forall_abs_add_le [Finite ι] (w : Place k)
    {M : Submodule k (ι → k)} (rank : finrank k M = r) {ξ : ι → k} {B : ℝ}
    (few : ∀ p : Option (Fin r) → ι, (∀ η ∈ M, η ∘ p = 0 → η = 0) →
      ∃ η ∈ M, ∀ o, w.abs ((ξ + η) (p o)) ≤ B) :
    ∃ ζ ∈ M, ∀ l, w.abs ((ξ + ζ) l) ≤ (r + 1 : ℕ) ^ w.arch * B := by
  -- The entries of some translate are the values at `ξ` of integral equations of `M`.
  subst rank
  obtain ⟨E, integral, ζ, hζ, value⟩ := M.exists_add_eq_equation w.abs ξ
  refine ⟨ζ, hζ, fun l ↦ ?_⟩
  -- Each equation involves `r + 1` coordinates. Evaluate it at a translate that is small there.
  obtain ⟨η, hη, le⟩ := few (·.elim l E.pivot)
    fun η hη zero ↦ E.eq_zero_of_pivot hη fun s ↦ congrFun zero (some s)
  calc _ = w.abs (E.equation l ⬝ᵥ (ξ + η) ∘ (·.elim l E.pivot)) := by
        rw [value, Pi.add_comp, dotProduct_add, E.equation_dotProduct l hη, add_zero]
    _ ≤ Fintype.card (Option (Fin (finrank k M))) ^ w.arch * B :=
        w.abs.sum_le_card_pow_arch_mul ((w.abs.nonneg _).trans (le none))
          fun o _ ↦ by grw [map_mul, integral, one_mul, Function.comp_apply, le]
    _ = _ := by simp

namespace Foliation

variable {Λ : DegreeHeightScale k} {U : Type} [Fintype U] {P : Λ.GenericPoint U} {𝓈 : GrowthScale}
  {W : Submodule k (U → k)}

open DegreeHeightScale.GenericPoint

/-! ### The leaf in `r + 1` coordinates

Let `r` be the rank of `W`, and let `r + 1` numbers `x` be a zero of a nonzero polynomial of size
`a = 𝓈 s` over first integrals `y` (`HasRelationOverFirstIntegrals`).
The `x` and `y` are at most `a` numbers of height at most `a J`,
small algebraic of complexity `a` over the generic point (`IsSmallAlgebraicFamily`); `J` is the unit
of height. Let `dx` be injective on the tangent space `W` of the leaf. -/

section Hypersurface

variable {x : Option (Fin (finrank k W)) → k} (separates : ∀ z ∈ W, P.deriv z ∘ x = 0 → z = 0)
include separates

/-- A solution of the linearised equations of `x` over first integrals `y` is a derivative. Let `x`
be a zero of a nonzero polynomial of size `𝓈 s` over `y`, with `(y, x)` a small algebraic family.
Let `v` be tangent to the integer relations of `(y, x)` of size `𝓈 (s + 2) ≤ A`, where `A = P.room`
bounds the sizes for which numbers can be differentiated like functions. If the part of `v` at `y`
is `dy(u)`, its part at `x` is `dx(u + z)` for some `z` in the tangent space of the leaf. -/
theorem exists_deriv_add_eq_of_mem_relationTangentSpace {γ : Type} [Fintype γ] {y : γ → k}
    (family : P.IsSmallAlgebraicFamily (𝓈 s) (Sum.elim y x)) (integral : ∀ u ∈ W, P.deriv u ∘ y = 0)
    (relation : HasSmallRelation (𝓈 s) (range y) x) (hA : 𝓈 (s + 2) ≤ P.room) {u v}
    (keeps : v ∈ relationTangentSpace (𝓈 (s + 2)) (Sum.elim y x))
    (above : v ∘ .inl = P.deriv u ∘ y) : ∃ z ∈ W, P.deriv (u + z) ∘ x = v ∘ .inr := by
  -- Derivatives are tangent to the relations of `(y, x)`. A tangent vector that vanishes at `y`
  -- lies in the tangent space `V` of the relations of `x` over `y`.
  have tangent (u) : P.deriv u ∘ Sum.elim y x ∈ relationTangentSpace (𝓈 (s + 2)) (Sum.elim y x) :=
    deriv_mem_relationTangentSpace family.isSmallAlgebraic.mono (family.card_le.trans (by small))
      (by small [P.le_level])
  let V := relationTangentSpace (𝓈 (s + 2)) x (range y)
  have vertical {v} (hv : v ∈ relationTangentSpace (𝓈 (s + 2)) (Sum.elim y x))
      (zero : v ∘ .inl = 0) : v ∘ .inr ∈ V :=
    comp_mem_relationTangentSpace_of_comp_eq_zero hv zero .inr
  -- So `dx` maps `W` into `V`. It is injective, and `V` is at most a hyperplane: `dx(W) = V`.
  let D := LinearMap.funLeft k k x ∘ₗ P.deriv
  have le : W.map D ≤ V :=
    Submodule.map_le_iff_le_comap.2 fun z hz ↦ vertical (tangent z) (integral z hz)
  have rank_le : finrank k V ≤ finrank k (W.map D) := by
    simpa [W.finrank_map_of_forall_eq_zero (f := D) separates, Nat.lt_succ_iff] using
      relation.finrank_relationTangentSpace_lt
  -- Hence `v` differs from the derivative along `u` by some `dx(z)`.
  obtain ⟨z, hz, eq : P.deriv z ∘ x = v ∘ .inr - P.deriv u ∘ x⟩ :=
    (Submodule.eq_of_le_of_finrank_le le rank_le).ge
      (vertical (sub_mem keeps (tangent u)) (sub_eq_zero.2 above))
  exact ⟨z, hz, by simp [Pi.add_comp, eq]⟩

/-- **The lifting theorem on a leaf.** Let `W` have rank `r`, and let `x` be `r + 1` numbers that
are algebraically dependent on the leaves with the bound `𝓈 s` and whose differentials separate the
vectors of `W`. Let `n ≥ s + 33 r + 40` and `b = 𝓈 (n + 3) ≤ A = P.room`; the lifting theorem costs
`33` terms of the scale `𝓈` for each variable. Then there are at most `b` first integrals `g`, small
algebraic of complexity `b` and of height at most `b J`, and a loss `m ≥ 0` on the places, of mean
at most `J / 𝓈 (s + 4)`, with this property. If each `g + ε dg(u)` is slow at the place `w` with the
pole `c` and the error `ρ`, then for some `z ∈ W` each `x + ε dx(u + z)` is slow with the pole `c`
and the error `exp (m w) ρ`. *Slow* (`IsSlow`) bounds logarithmic derivatives: if `|π c| ≤ ρ` for a
uniformiser `π` and `g ≠ 0`, it says `|dg(u) / g - c ord(g)| ≤ ρ`. -/
theorem exists_firstIntegrals_isSlow
    (algebraic : HasRelationOverFirstIntegrals P W (𝓈 s) x) {n : ℕ}
    (hn : s + 33 * finrank k W + 40 ≤ n) (hA : 𝓈 (n + 3) ≤ P.room) :
    ∃ (κ : Type) (_ : Fintype κ) (g : κ → k) (m : Place k → ℝ),
      P.IsSmallAlgebraicFamily (𝓈 (n + 3)) g ∧ (∀ u ∈ W, P.deriv u ∘ g = 0) ∧
      IsEffectiveOfDegreeLE (Λ.J / 𝓈 (s + 4)) m ∧ ∀ (w : Place k) c ρ u,
        (∀ i, IsSlow w c ρ {P.withDeriv u (g i)}) →
        ∃ z ∈ W, ∀ o, IsSlow w c (exp (m w) * ρ) {P.withDeriv (u + z) (x o)} := by
  -- The lifting theorem gives polynomials `S` of size `𝓈 n` in the first integrals `y`. The loss
  -- is a small share of the height and the constant `2 ^ 𝓈 n`.
  obtain ⟨l, y, family : P.IsSmallAlgebraicFamily (𝓈 s) (Sum.elim y x),
    integral : ∀ u ∈ W, P.deriv u ∘ y = 0, relation⟩ := algebraic
  have le_n (t : ℕ) (le : t ≤ n := by omega) : 𝓈 t ≤ 𝓈 n := 𝓈.mono le
  have le_room : 𝓈 n ≤ P.room := le_trans (by small) hA
  have larger : P.IsSmallAlgebraicFamily (𝓈 (s + 2)) (Sum.elim y x) := family.mono
  obtain ⟨S, m, cost : IsEffectiveOfDegreeLE (Λ.J / 𝓈 (s + 5) + 2 ^ 𝓈 n) m,
      controls : LiftsTangentVectors (𝓈 (s + 2)) (𝓈 n) m (Sum.elim y x) .inl S⟩ :=
    exists_liftsTangentVectors_of_height_le _ larger.card_le Λ.one_le_J larger.height_le
      (show 𝓈 (s + 2) ≤ _ by small) (by simpa using le_n _)
  have loss : Λ.J / 𝓈 (s + 5) + 2 ^ 𝓈 n ≤ Λ.J / 𝓈 (s + 4) := by
    simpa using mul_J_div_add_le (c := 1) (N := 2 ^ 𝓈 n) hA (by simp) (by small [le_n (s + 5)])
  -- The values `g` of `S` are small algebraic, and first integrals by the chain rule.
  let g (Q : S) := aeval y Q.1
  have hy : P.IsSmallAlgebraicFamily (𝓈 n) y :=
    (family.comp .inl ((Fintype.card_le_of_embedding .inl).trans family.card_le)).mono (le_n _)
  have values : P.IsSmallAlgebraicFamily (𝓈 (n + 3)) g :=
    hy.of_mem_smallPolyValues (by small [controls.card_le]) fun Q ↦
      (controls.small Q Q.2).aeval_mem y
  have chain (u) (Q : S) : Q.1.aeval (P.withDeriv u ∘ y) = P.withDeriv u (g Q) :=
    hy.aeval_withDeriv le_room (controls.small Q Q.2) u
  have constant (u) (hu : u ∈ W) : P.deriv u ∘ g = 0 := funext fun Q ↦ by
    simpa [integral u hu] using congrArg snd
      ((chain u Q).symm.trans (Q.1.aeval_inl_add_inr y (P.deriv u ∘ y)))
  refine ⟨S, _, g, m, values, constant, cost.mono loss, fun w c ρ u near ↦ ?_⟩
  -- These values are slow along `dy(u)`, which therefore lifts to a vector `v` tangent at `(y, x)`,
  -- along which all coordinates are slow. At `x` it is `dx(u + z)`.
  have slow (Q) (hQ : Q ∈ S) : IsSlow w c ρ {Q.aeval (P.withDeriv u ∘ y)} :=
    chain u ⟨Q, hQ⟩ ▸ near ⟨Q, hQ⟩
  obtain ⟨v, keeps : v ∈ relationTangentSpace (𝓈 (s + 2)) (Sum.elim y x),
      above : v ∘ .inl = P.deriv u ∘ y,
      follows : ∀ l, IsSlow w c (exp (m w) * ρ) {inl (Sum.elim y x l) + inr (v l)}⟩ :=
    controls.lifts slow
  obtain ⟨z, mem_leaf, motion : P.deriv (u + z) ∘ x = v ∘ .inr⟩ :=
    exists_deriv_add_eq_of_mem_relationTangentSpace separates family integral relation
      ((le_n _).trans le_room) keeps above
  have velocity (o) : P.deriv (u + z) (x o) = v (.inr o) := congrFun motion o
  exact ⟨z, mem_leaf, fun o ↦ by simpa only [withDeriv, velocity] using! follows (.inr o)⟩

end Hypersurface

/-- **A foliation with algebraic leaves has normal height at most `J / a`**, for `a = 𝓈 s`. The
normal height is minus the degree of `T / W`. Let the rank `r` be at most `𝓈.dim s`. Let `f` be
at most `a` numbers of height at most `a J`, small algebraic over the generic point of complexity
`a` (`hf`). The leaves are algebraic in this sense: any `r + 1` of the `f l` are a zero of a nonzero
polynomial of size `a` over numbers `y` with `dy = 0` on `W`, which with them have the same bounds
(`HasRelationOverFirstIntegrals`). By `hA` all numbers of the proof can be differentiated like
functions. The class `HasSmallInterpolants k` holds for every `k`. -/
theorem normalHeight_le_of_hasSmallRelation [WittVanishing.HasSmallInterpolants k] [Fintype ι]
    {f : ι → k} {injective : Function.Injective (P.dlog f)} (hf : P.IsSmallAlgebraicFamily (𝓈 s) f)
    (hr : finrank k W ≤ 𝓈.dim s) (algebraic : ∀ p : Option (Fin (finrank k W)) → ι,
      HasRelationOverFirstIntegrals P W (𝓈 s) (f ∘ p))
    (hA : 𝓈 (s + 33 * finrank k W + 59) ≤ P.room) : P.normalHeight injective W ≤ Λ.J / 𝓈 s := by
  -- For each choice `p` of `r + 1` coordinates that separate the vectors of `N = dlog f (W)` take
  -- first integrals `g p` and a loss `m p`. Let `Y` list all `g p`, and add the losses.
  classical
  set r := finrank k W
  let N := W.map (P.dlog f)
  let C := {p : Option (Fin r) → ι // ∀ η ∈ N, η ∘ p = 0 → η = 0}
  have card_C : Fintype.card C ≤ 𝓈 (s + 2) :=
    (Fintype.card_subtype_le _).trans (by small [hf.card_le])
  have separates (p : C) (z) (hz : z ∈ W) (zero : P.deriv z ∘ f ∘ p.1 = 0) : z = 0 :=
    injective (by simpa using p.2 _ ⟨z, hz, rfl⟩ (dlog_eq_zero zero))
  -- The `g p` are small algebraic (`values`) first integrals (`constant`), the loss is small
  -- (`cost`), and bounds for `dlog (g p)` pass to `dlog (f ∘ p)` modulo the leaf (`follows`).
  choose κ _ g m values constant cost follows using fun p : C ↦
    exists_firstIntegrals_isSlow (separates p) (algebraic p) le_rfl
      ((𝓈.mono (by omega)).trans hA)
  let Y := Sigma.uncurry g
  let μ (w : Place k) := ∑ p, m p w + (r + 1 : ℕ) * w.arch
  let ε := Λ.J / 𝓈 (s + 2)
  have share : Fintype.card C * (Λ.J / 𝓈 (s + 4)) + (r + 1 : ℕ) ≤ ε :=
    mul_J_div_add_le hA (by small) (by small)
  have loss : IsEffectiveOfDegreeLE ε μ :=
    .mono (.add (.sum cost) (isEffectiveOfDegreeLE_arch.const_mul (by positivity)))
      (by simpa using share)
  -- The main step: the distance of `u` from `W` is at most `exp (μ w)` times the norm `ρ` of
  -- `dlog Y (u)`. Let `c` be the pole of this vector, and `ξ = dlog f (u) - c ord(f)`.
  have lifts (w u) : ∃ z ∈ W, P.dlogNorm f w (u + z) ≤ exp (μ w) * P.dlogNorm Y w u := by
    set ρ := P.dlogNorm Y w u
    obtain ⟨c, pole : w.abs c ≤ exp w.valueGroupStep * ρ,
        near : ∀ l, IsSlow w c ρ {P.withDeriv u (Y l)}⟩ := P.exists_forall_isSlow_withDeriv Y w u
    let ξ := P.dlog f u - fun l ↦ c * w.ord (f l)
    have entry (z l) : P.dlog f (u + z) l - c * w.ord (f l) = (ξ + P.dlog f z) l := by
      simp [ξ, sub_add_eq_add_sub]
    -- For each `p` some translate of `ξ` by `N` is small at `p`. So one is small everywhere.
    let B := exp (∑ p, m p w) * ρ
    have few (p : C) : ∃ η ∈ N, ∀ o, w.abs ((ξ + η) (p.1 o)) ≤ B := by
      obtain ⟨z, hz, slow⟩ := follows p w c ρ u fun i ↦ near ⟨p, i⟩
      refine ⟨P.dlog f z, ⟨z, hz, rfl⟩, fun o ↦ ?_⟩
      calc w.abs ((ξ + P.dlog f z) (p.1 o))
          = w.abs (P.deriv (u + z) (f (p.1 o)) / f (p.1 o) - c * w.ord (f (p.1 o))) := by
            rw [← entry, dlog_eq_div]
            rfl
        _ ≤ exp (m p w) * ρ := (slow o).abs_div_sub_le
        _ ≤ B := by grw [Finset.single_le_sum (fun p _ ↦ (cost p).nonneg w) (Finset.mem_univ p)]
    have rank_N : finrank k N = r := (W.equivMapOfInjective _ injective).finrank_eq.symm
    obtain ⟨_, ⟨z, hz, rfl⟩, le : ∀ l, w.abs ((ξ + P.dlog f z) l) ≤ (r + 1 : ℕ) ^ w.arch * B⟩ :=
      w.exists_forall_abs_add_le rank_N (Subtype.forall.1 few)
    refine ⟨z, hz, logTangentNorm_le_iff.2 ⟨c, ?_, fun l ↦ ?_⟩⟩
    · grw [pole, ← one_le_exp (loss.nonneg w), one_mul]
    · calc w.abs (P.dlog f (u + z) l - c * w.ord (f l))
          ≤ (r + 1 : ℕ) ^ w.arch * B := entry z l ▸ le l
        _ ≤ exp (μ w) * ρ := by grw [w.natCast_pow_arch_le, ← mul_assoc, ← exp_add, add_comm]
  -- Vectors lift along `dlog Y`, which kills `W`. So by the slope inequality the normal height is
  -- nearly that of the image `M` or less, which is nearly nonpositive.
  let M := (P.dlog Y).range
  let d := finrank k (U → k)
  have kills : W.map (P.dlog Y) = ⊥ := LinearMap.le_ker_iff_map.1
    fun u hu ↦ funext fun ⟨p, i⟩ ↦ congrFun (dlog_eq_zero (constant p u hu)) i
  let 𝒩 := P.norm injective
  let 𝒩' := logTangentNorm Y
  have slope_inequality : 𝒩.height (.map .id ⊤) - 𝒩.height (W.map .id) ≤
      𝒩'.height (.map (P.dlog Y) ⊤) - 𝒩'.height (W.map (P.dlog Y)) + d * (ε + d) :=
    𝒩'.height_sub_le_of_bounded 𝒩 loss le_top (by simp) lifts
  have slope : P.normalHeight injective W ≤ 𝒩'.height M + d * (ε + d) := by
    simpa [kills, normalHeight] using slope_inequality
  have low : 𝒩'.height M ≤ ε :=
    have hY : P.IsSmallAlgebraicFamily (𝓈 (s + 33 * r + 49)) Y := .sigma values (by small)
    (hY.height_range_dlog_le hA).trans (Λ.J_div_le (by small))
  have dim_le : d ≤ 𝓈 s := (finrank_pi k).trans_le (hf.dim_le injective)
  calc _ ≤ (d + 1) * ε + d ^ 2 := by linarith only [low, slope]
    _ ≤ Λ.J / 𝓈 s := mod_cast mul_J_div_add_le hA (by small) (by small)

end Foliation
