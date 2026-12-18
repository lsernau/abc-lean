import New.Vojta.Foliation.ExteriorDerivative
import New.Vojta.Foliation.FoliatedPoint

/-!
# Lowering the rank of a foliation along a linear form of low height

This file is the inductive step of `Foliation.Main` (for step 10 of the overview). Let `W` be a
foliation of rank `r` (`IsFoliation`) in the tangent space `T` at the generic point `t`, normed by
`dlog f`. It is spanned by a *frame*, commuting vectors `v a` dual to the coordinates `t (pivot a)`.
For complexities, levels, the room `A` and the bounds `𝓈 n`, `J` see `Foliation.GenericPoint`; `≲`
hides small fractions of `J`, and `h` is a normal height (`normalHeight`), minus a degree. Let a
linear form `θ ≠ 0` on `W` have height at most `s` (log operator norms of average at most `s`, of
either sign; `IsFormOfHeightLE`), and let `W₀` be its kernel (a `Hyperplane`; any such form gives
one whose equation has height at most `s`, by `exists_hyperplane`). Main results: the radical `R`
below is a foliation of smaller rank (`isFoliation_radical`); if `height W₀ ≤ 0`, it has the normal
height `h' ≳ h₀ - #U max(s, 0)`, where `h₀ = height T - height W₀` and `#U = dim T`
(`exists_le_normalHeight_radical`).

The hypothesis `height W₀ ≤ 0` (named `volume`), which `Main` derives from the short tangent
theorem, bounds the Plücker height of `W₀`. Write `θ = ∑ ω a dt a`, add to the coordinates enough
slopes `ω a` that all slopes are roots of small polynomials, so that `dθ` makes sense, and take
the radical `R` of `dθ` (the *characteristics*) on the preimage `H` of `W₀` in the new tangent space
`T'`, as in Darboux's theorem. For `θ = dz - p dx` on the plane: if `p` is a new coordinate, `dθ` is
nondegenerate on `H = ⟨∂x + p ∂z, ∂p⟩` and `R = 0`; if not, `R` is the line `H`. Now
`h' = (height T' - height H) + (height H - height R)`. Forgetting the slopes maps `T' / H` onto
`T / W₀` and shortens vectors, so the first term is `≳ h₀`. At each place a multiple of `θ` of size
about `1` has integral coefficients in the `dlog f`, hence a nearly integral derivative once a few
numbers are added to `f`, so `dθ` has
height `≲ s` (`exists_abs_leviForm_le`). It makes `H / R`, of dimension at most `2 #U`, its own
dual, so the second term is `≳ -#U max(s, 0)` (`two_mul_height_radical_sub_le`).
-/

open NumberField Set LogTangent Module Submodule Matrix Real

namespace Foliation

variable {k : Type} [Field k] [NumberField k] {Λ : DegreeHeightScale k}
    {U : Type} [Fintype U] {P : Λ.GenericPoint U} {𝓈 : GrowthScale} {n : ℕ}

open DegreeHeightScale GenericPoint

/-! ### A hyperplane in the leaf -/

namespace IsFoliation

variable {W : Submodule k (U → k)} {hW : IsFoliation P W}

/-- A hyperplane in the tangent space of the leaf, given by a frame and an equation
`∑ ω a · dt (pivot a) = 0` with one coefficient equal to `1`, together with a list `Z.T` of
coefficients that become further coordinates of the point. Differentiating the coefficients turns it
into a field of hyperplanes, as for a contact form `dz - p dx`. -/
structure Hyperplane (hW : IsFoliation P W) extends W.EchelonBasis where
  /-- The slopes: the coefficients `ω a` of the equation. -/
  slope : Fin (finrank k W) → k
  /-- The index (not a slope) of a coefficient `1`; the vector `v p` is not in the hyperplane. -/
  p : Fin (finrank k W)
  slope_p : slope p = 1
  /-- The number of slopes that become coordinates. -/
  d : ℕ
  /-- Their indices (this `T` is not the tangent space). -/
  T : Fin d ↪ Fin (finrank k W)
  /-- The extended point: `t` with the slopes of index in `T` as further coordinates. -/
  point : Λ.GenericPoint (U ⊕ Fin d)
  point_t : point.t = Sum.elim P.t (slope ∘ T)
  /-- Its room is at most that of `t`: adjoining numbers spends room (`GenericPoint.adjoin`). -/
  room_le : point.room ≤ P.room
  /-- Its level is above those of all equations in use at `t`, which are below `2 * P.level`. -/
  le_level : 2 * P.level ≤ point.level
  /-- All slopes are roots of small polynomials over the extended point. -/
  isSmallAlgebraic : point.IsSmallAlgebraic 0 slope

namespace Hyperplane

variable (Z : hW.Hyperplane)

/-- The equation of the hyperplane: the linear form `∑ ω a · dt (pivot a)` on tangent vectors. -/
noncomputable def form : Dual k (U → k) := dotProductBilin k k Z.slope ∘ₗ .funLeft k k Z.pivot

/-- The hyperplane as a subspace: the kernel of the equation in the tangent space of the leaf. -/
noncomputable abbrev toSubmodule : Submodule k (U → k) := W ⊓ Z.form.ker

/-- The preimage `H` of the hyperplane: the tangent vectors at the extended point whose projection
to `t` (forget the slope coordinates) lies in the hyperplane. The next leaf is found inside it. -/
noncomputable abbrev preimage : Submodule k (U ⊕ Fin Z.d → k) :=
  Z.toSubmodule.comap (.funLeft k k .inl)

/-- The Levi form: the exterior derivative `∑ dω a ∧ dt (pivot a)` of the equation, at the extended
point. On the preimage it is, up to sign, the bracket modulo the preimage
(`bracket_sub_smul_mem`). -/
noncomputable def leviForm : LinearMap.BilinForm k (U ⊕ Fin Z.d → k) :=
  Z.point.dWedge Z.slope (.funLeft k k (.inl ∘ Z.pivot))

/-- The Cauchy characteristics of the preimage: the radical of the Levi form on it. They are the
tangent space of the leaf of the foliation of smaller rank. -/
noncomputable abbrev radical : Submodule k (U ⊕ Fin Z.d → k) :=
  Z.preimage ⊓ Z.leviForm.orthogonal Z.preimage

@[simp] theorem form_row (a) : Z.form (Z.row a) = Z.slope a := by
  simp [form, dotProduct, Z.row_pivot]

/-- Projecting a vector of the leaf along `v p` gives a vector of the hyperplane. -/
theorem sub_smul_mem {u : U → k} (hu : u ∈ W) :
    u - Z.form u • Z.row Z.p ∈ Z.toSubmodule :=
  ⟨sub_mem hu (smul_mem _ _ (Z.mem _)), by simp [Z.slope_p]⟩

/-! ### The characteristics

This part is geometry: it reads only that the frame and the slopes are small algebraic and that the
frame commutes. -/

variable {Z} {u u' : U ⊕ Fin Z.d → k}

/-- A characteristic that is vertical (its projection to `t` is zero) is zero. -/
theorem eq_zero_of_mem_radical (vertical : u ∘ .inl = 0) (hu : u ∈ Z.radical) : u = 0 := by
  -- Pairing it with the vectors `v a - ω a • v p` of the hyperplane differentiates the slopes.
  refine funext (Sum.forall.2 ⟨congrFun vertical, fun l ↦ ?_⟩)
  let h : U ⊕ Fin Z.d → k :=
    Sum.elim (Z.row (Z.T l) - Z.form (Z.row (Z.T l)) • Z.row Z.p) 0
  have still (s) : u (.inl s) = 0 := congrFun vertical s
  calc u (.inr l) = Z.point.deriv u (Z.slope (Z.T l)) := by
        simpa [Z.point_t] using (Z.point.deriv_coord (.inr l)).symm
    _ = Z.point.deriv u ∘ Z.slope ⬝ᵥ h ∘ .inl ∘ Z.pivot := by
        simp [h, dotProduct, Z.row_pivot, mul_sub, Z.slope_p]
    _ = -Z.leviForm h u := by simp [leviForm, dWedge_apply, dotProduct, still]
    _ = 0 := neg_eq_zero.2 (hu.2 h (Z.sub_smul_mem (Z.mem _)))

/-- The radical of the Levi form has rank less than the rank of the leaf: forgetting the slope
coordinates embeds it in the kernel of the equation, a proper subspace of the leaf's tangent space.
-/
theorem finrank_radical_lt : finrank k Z.radical < finrank k W := by
  have proper : Z.toSubmodule < W :=
    inf_lt_left.2 fun le ↦ by simpa [Z.slope_p] using le (Z.mem Z.p)
  calc finrank k Z.radical = finrank k (Z.radical.map (.funLeft k k .inl)) :=
        (finrank_map_of_forall_eq_zero fun _ hu vertical ↦ eq_zero_of_mem_radical vertical hu).symm
    _ ≤ finrank k Z.toSubmodule := Submodule.finrank_mono (map_le_iff_le_comap.2 inf_le_left)
    _ < _ := finrank_lt_finrank_of_lt proper

/-- Small algebraic numbers at `t` have complexity zero at the extended point, which has the
coordinates of `t` and at least twice its level. -/
theorem isSmallAlgebraic_point {ι : Type} {y : ι → k} (hy : P.IsSmallAlgebraic Z.point.room y) :
    Z.point.IsSmallAlgebraic 0 y := fun l ↦
  have le_level : 2 * P.level ≤ Z.point.level := Z.le_level
  Size.smallPolyRoots_mono (by small [P.le_level])
    (union_subset_union (Λ.constants_mono (by omega)) (by simp [Z.point_t])) (hy.mono Z.room_le l)

/-- Further coordinates do not change a derivative. Let the numbers `y` be small algebraic at `t`
(`smallAlgebraic`), with the room of the extended point, which is at most that of `t`, as bound for
the complexity. Their derivative along a vector `u` at the extended point is their derivative at
`t` along the projection `u ∘ .inl`. -/
theorem deriv_eq {ι : Type} {y : ι → k} (hy : P.IsSmallAlgebraic Z.point.room y) :
    Z.point.deriv u ∘ y = P.deriv (u ∘ .inl) ∘ y := funext fun l ↦ by
  -- The graph of the derivative at the extended point is tangent at a tuple that contains `t`.
  have graph : (Option.elim · (Z.point.deriv u (y l)) u) ∈
      Λ.tangent (2 * P.level) (Option.elim · (y l) Z.point.t) :=
    optionElim_mem_tangent ((isSmallAlgebraic_point hy).mono (by omega) l) (by grind [Z.le_level])
  -- Read it at `P`: the entries `some (.inl s)` of the tuple are `t`, the entry `none` is `y l`.
  have contains : (Option.elim · (y l) Z.point.t) ∘ some ∘ .inl = P.t := by
    rw [Z.point_t]
    rfl
  have small : y l ∈ P.smallAlgebraic (P.room + 1) := hy.mono (by grind [Z.room_le]) l
  exact (deriv_eq_of_mem_tangent graph (some ∘ .inl) contains none small).symm

theorem dlog_eq {ι : Type} {y : ι → k} (hy : P.IsSmallAlgebraic Z.point.room y) :
    Z.point.dlog y = P.dlog y ∘ₗ .funLeft k k .inl :=
  LinearMap.ext fun _ ↦ congrArg (y⁻¹ * ·) (deriv_eq hy)

/-- The rank of the foliation is within the room at the extended point, as the pivots are among the
coordinates. -/
theorem rank_le_room : finrank k W ≤ Z.point.room := by
  grind [W.finrank_le_card, Z.point.le_room, Fintype.card_sum]

/-- The preimage `H` of the hyperplane is defined over the algebraic functions of the extended
point: it is spanned by vectors whose entries are polynomials in the slopes and the frame, and so
are small algebraic of complexity `1`. -/
theorem isSpannedBy_preimage : Z.preimage.IsSpannedBy (Z.point.IsSmallAlgebraic 1) := by
  -- Take the vectors `h a = v a - ω a • v p` of the hyperplane and the unit vectors `e l` of the
  -- slopes.
  let h (a) : U ⊕ Fin Z.d → k := Sum.elim (Z.row a - Z.slope a • Z.row Z.p) 0
  let e (l) : U ⊕ Fin Z.d → k := Sum.elim 0 (Pi.single l 1)
  have h_mem (a) : h a ∈ Z.preimage := by simpa only [form_row] using! Z.sub_smul_mem (Z.mem a)
  have e_mem (l) : e l ∈ Z.preimage := zero_mem Z.toSubmodule
  have frame (a) : Z.point.IsSmallAlgebraic 0 (Z.row a) :=
    Z.isSmallAlgebraic_point (hW.isSmallAlgebraic _ a).mono
  have entry (a s) : Z.row a s - Z.slope a * Z.row Z.p s ∈ Z.point.smallAlgebraic 1 := by
    small [Z.isSmallAlgebraic a]
  have h_small (a) : Z.point.IsSmallAlgebraic 1 (h a) :=
    Sum.forall.2 ⟨entry a, fun _ ↦ Size.zero_mem_smallPolyRoots⟩
  have e_small (l) : Z.point.IsSmallAlgebraic 1 (e l) := by
    rintro (s | l') <;>
      simp [e, Pi.single_apply, ite_mem, Size.zero_mem_smallPolyRoots, Size.one_mem_smallPolyRoots]
  -- Take the coordinates `c` of `u` in the old frame; the terms in `v p` cancel by the equation.
  intro u hu
  let c (a) := u (.inl (Z.pivot a))
  have relation : ∑ a, c a * Z.slope a = 0 := (dotProduct_comm ..).trans hu.2
  have expand : u = ∑ a, c a • h a + ∑ l, u (.inr l) • e l := by
    ext (s | l)
    · calc u (.inl s) = ∑ a, c a * Z.row a s := by simpa using congrFun (Z.eq_sum _ hu.1) s
        _ = ∑ a, c a * Z.row a s - (∑ a, c a * Z.slope a) * Z.row Z.p s := by simp [relation]
        _ = _ := by simp [h, e, mul_sub, Finset.sum_mul, mul_assoc]
    · simp [h, e, Pi.single_apply]
  rw [expand]
  exact add_mem (sum_mem fun a _ ↦ smul_mem _ _ (subset_span ⟨h_mem a, h_small a⟩))
    (sum_mem fun l _ ↦ smul_mem _ _ (subset_span ⟨e_mem l, e_small l⟩))

/-- The characteristics are the vectors of the preimage that are orthogonal to its vectors of
complexity `1`. -/
theorem mem_radical_iff : u ∈ Z.radical ↔ u ∈ Z.preimage ∧
    ∀ x ∈ Z.preimage, Z.point.IsSmallAlgebraic 1 x → Z.leviForm x u = 0 :=
  and_congr_right' ⟨fun hu x hx _ ↦ hu x hx, fun orthogonal ↦
    show Z.preimage ≤ (Z.leviForm.flip u).ker from
      isSpannedBy_preimage.trans (span_le.2 fun x hx ↦ orthogonal x hx.1 hx.2)⟩

/-- The Levi form of two vectors of complexity `1` has complexity `3`. -/
theorem leviForm_mem_smallAlgebraic (hu : Z.point.IsSmallAlgebraic 1 u)
    (hu' : Z.point.IsSmallAlgebraic 1 u') : Z.leviForm u u' ∈ Z.point.smallAlgebraic 3 := by
  -- The sum has `2 r` terms, each a product of a derivative of a slope and a coordinate.
  simp only [leviForm, dWedge_apply, dotProduct, LinearMap.funLeft_apply]
  exact mem_smallAlgebraic_succ
    (by small [Z.rank_le_room, Z.point.le_level,
      isSmallAlgebraic_deriv Z.isSmallAlgebraic.mono hu,
      isSmallAlgebraic_deriv Z.isSmallAlgebraic.mono hu'])

section Bracket

variable (mem : u ∈ Z.preimage) (mem' : u' ∈ Z.preimage)
  (hu : Z.point.IsSmallAlgebraic Z.point.room u)
  (hu' : Z.point.IsSmallAlgebraic Z.point.room u')
include mem mem' hu hu'

/-- For small algebraic vectors `u`, `u'` of the preimage, the value of the equation on the
projection of `[u, u']` is the Levi form of `u'` and `u`. -/
theorem form_bracket : Z.form (Z.point.bracket u u' ∘ .inl) = Z.leviForm u' u :=
  dotProduct_bracket (by simpa using rank_le_room) (L := .funLeft k k (Sum.inl ∘ Z.pivot))
    (closed := rfl) Z.isSmallAlgebraic.mono
    (fun _ ↦ hu _) (fun _ ↦ hu' _) (zero := mem.2) (zero' := mem'.2)

/-- Let `u`, `u'` be vectors at the extended point whose projections to `t` lie in the hyperplane
(`mem`, `mem'`). Let their entries be small algebraic there, of complexity at most the room (`hu`,
`hu'`), so that they can be differentiated like vector fields (`bracket`). Then the projection of
`[u, u']` lies in the tangent space `W` of the leaf. -/
theorem bracket_mem_leafTangent : Z.point.bracket u u' ∘ .inl ∈ W := by
  have hv (a) : Z.point.IsSmallAlgebraic Z.point.room (Z.row a) :=
    (Z.isSmallAlgebraic_point (hW.isSmallAlgebraic _ a).mono).mono
  -- Modulo the leaf a derivative is the second fundamental form of the frame.
  let II := P.secondFundamentalForm Z.toEchelonBasis
  have derivative (u) {u'} (mem' : u' ∈ Z.preimage)
      (hu' : Z.point.IsSmallAlgebraic Z.point.room u') :
      Z.point.deriv u ∘ u' ∘ .inl - II (u ∘ .inl) (u' ∘ .inl) ∈ W := by
    simpa only [II, secondFundamentalForm_apply, Z.deriv_eq (hW.isSmallAlgebraic _ _).mono] using!
      deriv_sub_secondFundamentalForm_mem (u := u) Z.toEchelonBasis rank_le_room hv mem'.1
        fun _ ↦ hu' _
  -- As the frame commutes, this form is symmetric on the leaf, so it cancels in the bracket.
  have pair (a b) :
      II (Z.row a) (Z.row b) = II.flip (Z.row a) (Z.row b) := by
    simpa [II, secondFundamentalForm_apply, Z.row_pivot] using sub_eq_zero.1 (hW.commute _ a b)
  have symm {x y} (hx : x ∈ W) (hy : y ∈ W) : II x y = II.flip x y := by
    rw [Z.eq_sum x hx, Z.eq_sum y hy]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, pair]
  have difference := sub_mem (derivative u mem' hu') (derivative u' mem hu)
  rwa [symm (x := u ∘ .inl) (y := u' ∘ .inl) mem.1 mem'.1, LinearMap.flip_apply,
    sub_sub_sub_cancel_right] at difference

/-- Modulo the preimage the bracket is the Levi form times `v p`. -/
theorem bracket_sub_smul_mem :
    Z.point.bracket u u' ∘ .inl - Z.leviForm u' u • Z.row Z.p ∈ Z.toSubmodule := by
  rw [← form_bracket mem mem' hu hu']
  exact Z.sub_smul_mem (bracket_mem_leafTangent mem mem' hu hu')

end Bracket

/-- **Proportional forms have proportional derivatives.** Let `θ' = ∑ γ a · dlog (x a)` vanish on
the hyperplane `θ = 0` of the leaf. As `θ` is `1` at the vector `v p` of the frame,
`θ' = θ' (v p) • θ` on the leaf. Then `dθ' = θ' (v p) • dθ` on the preimage of the hyperplane. The
`x a` are small algebraic at `P` and the `γ a` at `Z.point`, whose room bounds their number. -/
theorem dWedge_eq_leviForm_mul {κ : Type} [Fintype κ] (card : Fintype.card κ ≤ Z.point.room)
    {γ x : κ → k} (hγ : Z.point.IsSmallAlgebraic Z.point.room γ)
    (hx : P.IsSmallAlgebraic Z.point.room x) (zero : ∀ y ∈ Z.toSubmodule, γ ⬝ᵥ P.dlog x y = 0)
    (hu : u ∈ Z.preimage) (hu' : u' ∈ Z.preimage) :
    Z.point.dWedge γ (Z.point.dlog x) u u' = Z.leviForm u u' * γ ⬝ᵥ P.dlog x (Z.row Z.p) := by
  -- Both sides are bilinear, so it is enough to take vector fields.
  replace hu := isSpannedBy_preimage hu
  replace hu' := isSpannedBy_preimage hu'
  induction hu, hu' using span_induction₂ with
  | mem_mem u u' hu hu' =>
    -- Both are the value of `θ'` at `[u', u]`, the first by Cartan's formula, as `dlog x` is
    -- closed.
    have small : Z.point.IsSmallAlgebraic 1 x := (isSmallAlgebraic_point hx).mono
    have kills {u} (hu : u ∈ Z.preimage) : γ ⬝ᵥ Z.point.dlog x u = 0 := dlog_eq hx ▸ zero _ hu
    have cartan : γ ⬝ᵥ Z.point.dlog x (Z.point.bracket u' u) = Z.point.dWedge γ _ u u' :=
      dotProduct_bracket card (dlog_bracket small hu'.2 hu.2 (by order_le)) hγ
        (isSmallAlgebraic_dlog small hu'.2).mono (isSmallAlgebraic_dlog small hu.2).mono
        (kills hu'.1) (kills hu.1)
    have levi :
        γ ⬝ᵥ P.dlog x (Z.point.bracket u' u ∘ .inl - Z.leviForm u u' • Z.row Z.p) = 0 :=
      zero _ (bracket_sub_smul_mem hu'.1 hu.1 hu'.2.mono hu.2.mono)
    rw [← cartan, dlog_eq hx]
    simpa [sub_eq_zero] using! levi
  | _ => simp [*, add_mul, mul_assoc]

/-- The bracket of two characteristics of complexity `4` is a characteristic, by the Jacobi
identity. -/
theorem bracket_mem_radical (mem : u ∈ Z.radical) (mem' : u' ∈ Z.radical)
    (hu : Z.point.IsSmallAlgebraic 4 u) (hu' : Z.point.IsSmallAlgebraic 4 u') :
    Z.point.bracket u u' ∈ Z.radical := by
  -- The bracket with a characteristic maps the preimage to itself.
  have stable {u x} (mem : u ∈ Z.radical) (mem' : x ∈ Z.preimage)
      (hu : Z.point.IsSmallAlgebraic 4 u) (hx : Z.point.IsSmallAlgebraic Z.point.room x) :
      Z.point.bracket u x ∈ Z.preimage := by
    simpa [show Z.leviForm x u = 0 from mem.2 x mem'] using!
      bracket_sub_smul_mem mem.1 mem' hu.mono hx
  have first : Z.point.bracket u u' ∈ Z.preimage := stable mem mem'.1 hu hu'.mono
  refine mem_radical_iff.2 ⟨first, fun x x_mem hx ↦ ?_⟩
  -- So does the bracket with `[u, u']`, a difference of two double brackets.
  have twice {u u'} (mem : u ∈ Z.radical) (mem' : u' ∈ Z.radical)
      (hu : Z.point.IsSmallAlgebraic 4 u) (hu' : Z.point.IsSmallAlgebraic 4 u') :
      Z.point.bracket u (Z.point.bracket u' x) ∈ Z.preimage :=
    stable mem (stable mem' x_mem hu' hx.mono) hu (isSmallAlgebraic_bracket hu' hx.mono).mono
  rw [← form_bracket first x_mem (isSmallAlgebraic_bracket hu hu').mono hx.mono,
    bracket_jacobi hu hu' hx.mono (by order_le)]
  exact (sub_mem (twice mem mem' hu hu') (twice mem' mem hu' hu)).2

/-- **The characteristics form a foliation.** The radical of the Levi form on the preimage of the
hyperplane is the leaf direction of a foliation at `Z.point`, the point with the slopes as further
coordinates. Its rank is smaller (`finrank_radical_lt`). -/
theorem isFoliation_radical : IsFoliation Z.point Z.radical where
  isSmallAlgebraic frame b := by
    -- The radical is cut out in the preimage by equations with small algebraic coefficients: its
    -- vectors are orthogonal to the set `X` of vectors of complexity `1` of the preimage. So the
    -- rows of an echelon basis are vector fields.
    let X := {x ∈ Z.preimage | Z.point.IsSmallAlgebraic 1 x}
    have cut (u) : u ∈ Z.radical ↔ u ∈ Z.preimage ∧ ∀ x : X, Z.leviForm x u = 0 :=
      mem_radical_iff.trans (by simp [X])
    -- On vectors of complexity `1`, which span the preimage, the equations have complexity `3`.
    have values (x : X) (u) (hu : Z.point.IsSmallAlgebraic 1 u) :
        Z.leviForm x u ∈ Z.point.smallAlgebraic 3 := leviForm_mem_smallAlgebraic x.2.2 hu
    exact isSmallAlgebraic_echelonBasis isSpannedBy_preimage (card := by order_le) (by omega) _
      values cut frame b
  bracket_mem _ mem _ mem' := bracket_mem_radical mem mem'

/-! ### The size of the Levi form

From here on `f` consists of at most `𝓈 n` roots of small polynomials over `t`, of height at most
`𝓈 n * J` (`hf`), and the extended point has room at least `𝓈 (n + 30)` (`hA`). Here `𝓈` is a
fast-growing sequence (`GrowthScale`), and a lemma raises the index `n` by a constant. The two
theorems also bound the rank by `𝓈.dim n` (`hr`), because it occurs as an exponent. -/

variable {ι : Type} [Fintype ι] {f : ι → k} {injective : Function.Injective (P.dlog f)}
  (hf : P.IsSmallAlgebraicFamily (𝓈 n) f) (hA : 𝓈 (n + 30) ≤ Z.point.room)
include hf hA

theorem isSmallAlgebraicFamily : Z.point.IsSmallAlgebraicFamily (𝓈 n) f :=
  ⟨hf.card_le, (isSmallAlgebraic_point hf.isSmallAlgebraic.mono).mono, hf.height_le⟩

/-- The seminorm that `f` defines at the extended point is that of the projection to `t`. -/
theorem dlogNorm_comp_inl {w : Place k} : P.dlogNorm f w (u ∘ .inl) = Z.point.dlogNorm f w u := by
  rw [dlogNorm, dlogNorm, Z.dlog_eq hf.isSmallAlgebraic.mono]
  rfl

/-- Let `dlog f` be injective at `t`. If the seminorm of `(f, g)` at a place bounds the Levi form on
the preimage, then `dlog (f, g)` is injective at the extended point. -/
theorem injective_dlog_sumElim (injective : Function.Injective (P.dlog f)) {κ : Type} [Fintype κ]
    {g : κ → k} {w : Place k} {C : ℝ} (levi_le : ∀ u ∈ Z.preimage, ∀ u' ∈ Z.preimage,
      w.abs (Z.leviForm u u') ≤
        C * Z.point.dlogNorm (Sum.elim f g) w u * Z.point.dlogNorm (Sum.elim f g) w u') :
    Function.Injective (Z.point.dlog (Sum.elim f g)) := by
  -- A vector in the kernel is a vertical characteristic.
  refine (injective_iff_map_eq_zero _).2 fun u zero ↦ ?_
  have fixes_f : Z.point.dlog f u = 0 := congr($zero ∘ Sum.inl)
  have vertical : u ∘ .inl = 0 :=
    injective (by simpa [Z.dlog_eq hf.isSmallAlgebraic.mono] using! fixes_f)
  have mem : u ∈ Z.preimage := show u ∘ .inl ∈ Z.toSubmodule from vertical ▸ zero_mem _
  have orthogonal (x) (hx : x ∈ Z.preimage) : Z.leviForm x u = 0 := by
    simpa [dlogNorm, zero] using! levi_le x hx u mem
  exact eq_zero_of_mem_radical vertical ⟨mem, orthogonal⟩

variable (hr : finrank k W ≤ 𝓈.dim n) {s : ℝ}
  (short : (P.norm injective).IsFormOfHeightLE W s Z.form)
  (volume : (P.norm injective).height Z.toSubmodule ≤ 0)
include hr short volume

/-- **The Levi form `dθ` is as small as the equation `θ` of the hyperplane** (`Z.form`). Let the log
operator norms of `θ` on the tangent space of the leaf average at most `s` over the places, and let
the hyperplane have height at most `0`. Enlarge the norm by adding to `f` suitable numbers `g`,
algebraic over the extended point, of bounded number, degree and height. Then
`|dθ (u, u')| ≤ exp (μ w) ‖u‖ ‖u'‖` for `u`, `u'` in the preimage of the hyperplane, where `μ`
averages at most `s` plus a small fraction of the unit of height `J`. -/
theorem exists_abs_leviForm_le : ∃ (κ : Type) (_ : Fintype κ) (g : κ → k) (μ : Place k → ℝ),
    Z.point.IsSmallAlgebraicFamily (𝓈 (n + 26)) g ∧ μ.HasFiniteSupport ∧
    placeAverage μ ≤ s + Λ.J / 𝓈 (n + 13) ∧
    ∀ w : Place k, ∀ u ∈ Z.preimage, ∀ u' ∈ Z.preimage,
      w.abs (Z.leviForm u u') ≤ exp (μ w) * Z.point.dlogNorm (Sum.elim f g) w u *
        Z.point.dlogNorm (Sum.elim f g) w u' := by
  -- The space `M = dlog f (W₀)` is small algebraic at the extended point, of height `O(J)`. So are
  -- the equations in the columns of its echelon bases, which are few.
  let M := Z.toSubmodule.map (P.dlog f)
  have image : Z.preimage.map (Z.point.dlog f) = M := by
    simp only [M, Z.dlog_eq hf.isSmallAlgebraic.mono, map_comp, map_comap_eq_of_surjective
      (LinearMap.funLeft_surjective_of_injective k k _ Sum.inl_injective)]
  have hf' : Z.point.IsSmallAlgebraicFamily (𝓈 n) f := isSmallAlgebraicFamily hf hA
  have hM : M.IsSpannedBy (Z.point.IsSmallAlgebraic (𝓈 (n + 8))) := image ▸
    isSpannedBy_preimage.map _ fun u hu ↦ (isSmallAlgebraic_dlog hf'.isSmallAlgebraic hu.mono).mono
  have equations (p : M.EchelonBasis × ι) :
      Z.point.IsSmallAlgebraicFamily (𝓈 (n + 13)) (p.1.equation p.2) :=
    hf'.equation (by order_le) hM (by simpa [GenericPoint.norm] using volume) ..
  have rank_le : finrank k M ≤ 𝓈.dim n := by
    grw [finrank_map_le, Submodule.finrank_mono inf_le_left, ← hr]
  have count := hf.card_le
  have few : Fintype.card M.EchelonBasis ≤ 𝓈 (n + 1) :=
    (Fintype.card_le_of_injective _ EchelonBasis.pivot_injective).trans (by small)
  have terms : Fintype.card (Option (Fin (finrank k M))) ≤ 𝓈.dim (n + 13) := by small
  -- All these data have the bound `𝓈 (n + 13)`. Bound the derivatives of the equations with the
  -- loss `δ`, and add the log operator norms `β` of `θ`.
  obtain ⟨κ, _, g, δ, family : Z.point.IsSmallAlgebraicFamily (𝓈 (n + 26)) g,
      ⟨_, -, cost : placeAverage δ ≤ Λ.J / 𝓈 (n + 13)⟩, bounded⟩ :=
    exists_abs_dWedge_le hf'.mono (by order_le) (by small) terms equations
  obtain ⟨β, _, average : placeAverage β ≤ s,
    form_le : ∀ w, ∀ x ∈ W, w.abs (Z.form x) ≤ exp (β w) * P.dlogNorm f w x⟩ := short
  refine ⟨κ, _, g, fun w ↦ β w + δ w, family, by fun_prop,
    by grw [placeAverage_add, average, cost], fun w u hu u' hu' ↦ ?_⟩
  -- The Levi form is the value of `θ` at `x = dθ (u, u') • v p + y`, for any `y ∈ W₀`. For some `y`
  -- the entries of `dlog f (x)` are values of integral equations `θ' = γ l · dlog (z l)` of `W₀`.
  obtain ⟨E, integral : ∀ l o, w.abs (E.equation l o) ≤ 1, _, ⟨y, hy : y ∈ Z.toSubmodule, rfl⟩,
      value⟩ :=
    M.exists_add_eq_equation w.abs (P.dlog f (Z.leviForm u u' • Z.row Z.p))
  let x := Z.leviForm u u' • Z.row Z.p + y
  let γ := E.equation
  let z (l) := f ∘ (·.elim l E.pivot : Option _ → ι)
  have zero (l) {u} (hu : u ∈ Z.preimage) : γ l ⬝ᵥ Z.point.dlog (z l) u = 0 :=
    E.equation_dotProduct l (image.le ⟨u, hu, rfl⟩)
  -- These values are `dθ (u, u') θ' (v p) = dθ' (u, u')`, as `θ'` is a multiple of `θ` on the leaf.
  have entry (l) := calc P.dlog f x l
    _ = Z.leviForm u u' * γ l ⬝ᵥ P.dlog (z l) (Z.row Z.p) := by
        rw [map_add, value, map_smul]
        exact dotProduct_smul ..
    _ = Z.point.dWedge (γ l) (Z.point.dlog (z l)) u u' :=
        have hz : P.IsSmallAlgebraic (𝓈 n) (z l) := fun _ ↦ hf.isSmallAlgebraic _
        (dWedge_eq_leviForm_mul (le_trans (by small) hA) (equations (E, l)).isSmallAlgebraic.mono
          hz.mono (fun _ hy ↦ E.equation_dotProduct l ⟨_, hy, rfl⟩) hu hu').symm
  -- As `θ'` is integral and vanishes at `u` and `u'`, they are small. So `x` is small, and the
  -- bound for `θ` applies to it.
  set N := Z.point.dlogNorm (Sum.elim f g) w
  have dWedge_le (l) :
      w.abs (Z.point.dWedge (γ l) (Z.point.dlog (z l)) u u') ≤ exp (δ w) * N u * N u' :=
    bounded w (E, l) (integral l) (zero l hu) (zero l hu')
  have x_le : P.dlogNorm f w x ≤ exp (δ w) * N u * N u' :=
    logTangentNorm_le_of_forall_le fun l ↦ entry l ▸ dWedge_le l
  calc w.abs (Z.leviForm u u')
      = w.abs (Z.form x) := by simp [x, Z.slope_p, show Z.form y = 0 from hy.2]
    _ ≤ exp (β w) * P.dlogNorm f w x := form_le w x (add_mem (smul_mem _ _ (Z.mem _)) hy.1)
    _ ≤ exp (β w + δ w) * N u * N u' := by grw [x_le, exp_add, ← mul_assoc, ← mul_assoc]

/-! ### The normal height of the characteristics -/

/-- **The normal bundle of the characteristics has small degree.** Let `T` be the tangent space at
the old point and `W₀ = Z.toSubmodule` the hyperplane. Let the log operator norms of its equation on
the leaf average at most `s`, and let `W₀` have height at most `0`. Then some numbers `F` with the
bound `𝓈 (n + 30)` norm the tangent space at the extended point so that the normal height of the
radical of the Levi form is at least that of `W₀` less `#U max(s, 0)`, up to the share `J / 𝓈 n` of
the unit of height `J`. -/
theorem exists_le_normalHeight_radical : ∃ (κ : Type) (_ : Fintype κ) (F : κ → k)
    (injective' : Function.Injective (Z.point.dlog F)),
      Z.point.IsSmallAlgebraicFamily (𝓈 (n + 30)) F ∧ P.normalHeight injective Z.toSubmodule ≤
        Z.point.normalHeight injective' Z.radical + Fintype.card U * max s 0 + Λ.J / 𝓈 n := by
  -- Take `F = (f, g)`, the numbers that bound the Levi form. The normal height is that of the
  -- preimage plus the height of the preimage modulo the radical.
  obtain ⟨κ, _, g, μ, family, finite, average, levi_le⟩ :=
    exists_abs_leviForm_le hf hA hr short volume
  set F := Sum.elim f g
  have injective' : Function.Injective (Z.point.dlog F) :=
    injective_dlog_sumElim hf hA injective (levi_le (.infinite (Classical.arbitrary _)))
  refine ⟨_, _, F, injective', (isSmallAlgebraicFamily hf hA).sumElim family, ?_⟩
  -- The new tangent space has dimension `N ≤ 2 #U`.
  let N := finrank k (U ⊕ Fin Z.d → k)
  have few : Z.d ≤ finrank k W := by simpa using Fintype.card_le_of_embedding Z.T
  have N_le : N ≤ 2 * Fintype.card U := by
    simpa [N, two_mul] using few.trans W.finrank_le_card
  -- The projection to the old point shortens vectors and identifies the two quotients.
  let H := Z.preimage
  let 𝒩 := Z.point.norm injective'
  have quotient_le : P.normalHeight injective Z.toSubmodule ≤ 𝒩.height ⊤ - 𝒩.height H + N ^ 2 :=
    𝒩.height_sub_le_of_contracts (P.norm injective)
      (LinearMap.funLeft_surjective_of_injective k k _ Sum.inl_injective)
      (fun _ _ ↦ (dlogNorm_comp_inl hf hA).trans_le (dlogNorm_comp_le (y := F) .inl)) _
  -- The new leaf is the radical `R` of an alternating form `B` on `H` of height at most `b`. So
  -- each of the at most `2 #U` dimensions of `H / R` costs `b / 2`.
  let B := Z.leviForm.restrict H
  let R := B.orthogonal ⊤
  have alt : Z.leviForm.IsAlt := fun _ ↦ by simp [leviForm, dWedge_apply]
  have R_eq : Z.radical = R.map H.subtype := by
    change H ⊓ Z.leviForm.orthogonal H = _
    ext
    simp [R, B, and_comm]
  set η := Λ.J / 𝓈 (n + 13)
  let b := max s 0 + η
  have μ_le : placeAverage μ ≤ b := by grw [average, le_max_left s 0]
  have codim_le : (finrank k H - finrank k R : ℝ) ≤ 2 * Fintype.card U := by
    grw [sub_le_self _ (Nat.cast_nonneg _), H.finrank_le.trans N_le, Nat.cast_mul, Nat.cast_two]
  have leaf_le := calc 2 * (𝒩.height Z.radical - 𝒩.height H)
    _ = 2 * ((𝒩.restrict H).height R - (𝒩.restrict H).height ⊤) := by simp [R_eq]
    _ ≤ (finrank k H - finrank k R) * b :=
        (𝒩.restrict H).two_mul_height_radical_sub_le (alt.isRefl.domRestrict H) finite μ_le
          fun w u u' ↦ levi_le w u u.2 u' u'.2
    _ ≤ 2 * Fintype.card U * b := mul_le_mul_of_nonneg_right codim_le (by positivity [Λ.J_pos])
  have dim_le : Fintype.card U ≤ 𝓈 n := hf.dim_le injective
  have error : Fintype.card U * η + N ^ 2 ≤ Λ.J / 𝓈 n :=
    mod_cast mul_J_div_add_le hA (by small) (by grw [N_le]; small)
  calc P.normalHeight injective Z.toSubmodule
    _ ≤ 𝒩.height ⊤ - 𝒩.height Z.radical + N ^ 2 + Fintype.card U * b := by
        linarith only [quotient_le, leaf_le]
    _ ≤ 𝒩.height ⊤ - 𝒩.height Z.radical + Fintype.card U * max s 0 + Λ.J / 𝓈 n := by
        linarith only [error]

end Hyperplane

/-- A linear form of low height gives a hyperplane whose equation can be differentiated. Let a form,
nonzero on the tangent space of the leaf, have log operator norms of average at most `s` over the
places. Then there is a hyperplane `Z` whose equation has the same bound. (In the proof the equation
is a multiple of the form on the leaf; the statement does not record this.) Adding some coefficients
of `Z` to the coordinates of `t` gives a generic point at which all coefficients are small
algebraic. It has any given room `B ≥ #U + r + 20`, `r` the rank, if `t` has the room `B ^ (r + 2)`
that `GenericPoint.adjoin` asks for `r` numbers. -/
theorem exists_hyperplane (hW : IsFoliation P W) {κ : Type} [Finite κ] {𝒩 : AdelicNorm k (U → k) κ}
    {B : ℕ} {s : ℝ} {θ} (short : 𝒩.IsFormOfHeightLE W s θ) (ne : ¬ W ≤ θ.ker)
    (le_B : Fintype.card U + finrank k W + 20 ≤ B) (room : B ^ (finrank k W + 2) ≤ P.room) :
    ∃ Z : hW.Hyperplane, Z.point.room = B ∧ 𝒩.IsFormOfHeightLE W s Z.form := by
  -- Take a frame `v`, and divide the form `θ` by a nonzero coefficient `θ (v p)`.
  obtain ⟨G⟩ := W.nonempty_echelonBasis
  obtain ⟨p, hp : θ (G.row p) ≠ 0⟩ := not_forall.1 (mt G.le_iff.2 ne)
  let ω (a) := θ (G.row a) / θ (G.row p)
  -- Adjoin to `t` a transcendence basis `T` of the slopes `ω`. The condition that any `r + 1` of
  -- them be dependent is void, as there are only `r`.
  have void (j : Option (Fin (finrank k W)) ↪ Fin (finrank k W)) : False := by
    simpa using Fintype.card_le_of_embedding j
  obtain ⟨d, T, point, -, point_t, rfl : point.room = B, le_level, isSmallAlgebraic⟩ :=
    P.adjoin ω le_B room (void · |>.elim)
  let Z : hW.Hyperplane :=
    { G with
      slope := ω, p, slope_p := div_self hp
      d, T, point, point_t, le_level, isSmallAlgebraic
      room_le := (Nat.le_self_pow (by omega) _).trans room }
  -- On the leaf the equation of `Z` is `θ / θ (v p)`, which has the same height as `θ`.
  have form_row (a) : Z.form (G.row a) = θ (G.row a) / θ (G.row p) := Z.form_row a
  refine ⟨Z, rfl, short.of_eq_div hp fun u hu ↦ ?_⟩
  rw [G.eq_sum u hu]
  simp [form_row, Finset.sum_div, mul_div_assoc]

end IsFoliation

end Foliation
