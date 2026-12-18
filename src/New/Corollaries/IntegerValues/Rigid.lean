import New.Corollaries.IntegerValues.Frames

/-!
# Numbers that are rigid over a typical number

This file gives a test by derivations for a number to be a polynomial in a given number `s`.
`Jacobian` applies it to the coordinates of a point `z` with `s = f(z)`, to get `z = q(s)`. In the
field `Hyperrat L` (see `Derivations`) the numbers with a small denominator, one of height `o(L)`,
imitate polynomials, `log growthRate` the degree, and the low numbers, of height `o(L)`, the
constants. Let `F` be a field of low numbers. A map `T` has *norm at most `θ`* on `Y` if, for `a ∈
Y`, `T a` has a small denominator and `growthRate (T a) ≤ θ * growthRate a`. A finite set `Y` of
numbers with small denominators is *rigid over `F(s)`* if, for some `θ > 1`, every derivation over
`F(s)` of norm at most `θ` on `Y` vanishes on `Y`.

Main result (`IsRigidOver.subset_adjoin`): let `s` be typical (`IsTypical`) and not low, and let `F`
be algebraically closed in `Hyperrat L`, as `ℚ` and the field of all low numbers are. Then a set
that is rigid over `F(s)` lies in `F[s]`. Idea: one derivation `D = d/ds` has
`growthRate (D a) ≤ growthRate a / growthRate s` on all rigid sets. Derivatives of rigid sets are
rigid, so a power of `D` annihilates them, and one inducts on that power: `D a` and `a - s D a / m`
have smaller degree than `a`, if `m` is the degree of `a`.
-/

open Filter Set Hyperrat
open scoped NNReal Topology

namespace BinaryValues

variable {ι F : Type} {U : Ultrafilter ι} {L : U.Scale} [Field F] [Algebra F (Hyperrat L)]
  {s a : Hyperrat L} {β η θ : ℝ≥0} {Y Y' : Set (Hyperrat L)}
  {δ D : Derivation F (Hyperrat L) (Hyperrat L)}

/-! ### Norms of derivations, and rigid sets -/

variable (θ Y) in
/-- The maps `T` of *norm at most `θ`* on the set `Y`: for each `a ∈ Y` the number `T a` has a small
denominator, and `growthRate (T a) ≤ θ * growthRate a`. They form a vector space over the low
numbers. In the analogy of integers with polynomials and of the growth rate with `e ^ degree`, `T`
takes the members of `Y` to polynomials, and raises degrees by at most `log θ`. So `d/dX` and
`X d/dX` have norm at most one. -/
noncomputable def normLEOn : Submodule (smallHeightField L) (Hyperrat L → Hyperrat L) where
  carrier := {T | ∀ a ∈ Y, T a ∈ smallDenominatorRing L ∧ growthRate (T a) ≤ θ * growthRate a}
  add_mem' hS hT a ha :=
    ⟨add_mem (hS a ha).1 (hT a ha).1, growthRate.map_add_le (hS a ha).2 (hT a ha).2⟩
  zero_mem' := by simp
  smul_mem' c T hT a ha :=
    have ⟨near, le⟩ := mem_smallHeightField.1 c.2
    ⟨mul_mem near (hT a ha).1,
      (growthRate.map_mul c _).trans_le (mul_le_of_le_one_of_le le (hT a ha).2)⟩

theorem normLEOn_mono (le : η ≤ θ) : normLEOn η Y ≤ normLEOn θ Y :=
  fun _ hT a ha ↦ (hT a ha).imp_right (·.trans (by gcongr))

/-- Norms multiply under composition: if `T` has norm at most `η` on `Y` and maps `Y` into `Y'`, and
`S` has norm at most `θ` on `Y'`, then `S ∘ T` has norm at most `θ η` on `Y`. -/
theorem comp_mem_normLEOn {S T : Hyperrat L → Hyperrat L} (hS : S ∈ normLEOn θ Y')
    (hT : T ∈ normLEOn η Y) (maps : MapsTo T Y Y') : S ∘ T ∈ normLEOn (θ * η) Y :=
  fun a ha ↦ (hS _ (maps ha)).imp_right (·.trans (by grw [(hT a ha).2, mul_assoc]))

/-- Multiplication by a number `n` with a small denominator multiplies the norm by `growthRate
n`. -/
theorem smul_mem_normLEOn {T : Hyperrat L → Hyperrat L} {n} (mem : n ∈ smallDenominatorRing L)
    (hT : T ∈ normLEOn η Y) : n • T ∈ normLEOn (growthRate n * η) Y := fun a ha ↦
  ⟨mul_mem mem (hT a ha).1, (growthRate.map_mul ..).trans_le (by grw [(hT a ha).2, mul_assoc])⟩

variable (F s Y) in
/-- `Y` is *rigid over `F(s)`*: a finite set of numbers with small denominators such that, for some
`θ > 1`, every derivation over `F` that vanishes at `s` and has norm at most `θ` on `Y` vanishes on
`Y`. It weakens being algebraic over `F(s)`, which makes all derivations over `F(s)` vanish on
`Y`. For an integer `s` the set `{s ^ 2, s + 1}` is rigid, as is every finite set of polynomials in
`s` over `F`; `IsRigidOver.subset_adjoin` is a converse. For `s = 0` it is rigidity over `F`. The
notion is unrelated to `FieldCount.rigidPoints`. -/
structure IsRigidOver : Prop where
  finite : Y.Finite
  /-- The members have small denominators. -/
  mem : Y ⊆ smallDenominatorRing L
  /-- For all `θ` near one, a derivation that vanishes at `s` and has norm at most `θ` on `Y`
  vanishes on `Y`. This holds if it holds for one `θ > 1`, since it passes to smaller `θ`. -/
  eq_zero : ∀ᶠ θ in 𝓝 1,
    ∀ δ : Derivation F _ _, δ s = 0 → ⇑δ ∈ normLEOn θ Y → ∀ a ∈ Y, δ a = 0

namespace IsRigidOver

variable (rigid : IsRigidOver F s Y)
include rigid

theorem union (rigid' : IsRigidOver F s Y') : IsRigidOver F s (Y ∪ Y') where
  finite := rigid.finite.union rigid'.finite
  mem := union_subset rigid.mem rigid'.mem
  eq_zero := by
    filter_upwards [rigid.eq_zero, rigid'.eq_zero] with θ on_Y on_Y' δ fixes short
    obtain ⟨short_Y, short_Y'⟩ := forall_mem_union.1 short
    exact forall_mem_union.2 ⟨on_Y δ fixes short_Y, on_Y' δ fixes short_Y'⟩

/-- Let `Y` be rigid over `F(s)`, and `θ` near one. Two derivations of norm at most `θ` on `Y` that
agree at `s` agree on `Y`. -/
theorem apply_eq : ∀ᶠ θ in 𝓝 1, ∀ δ D : Derivation F _ _, δ s = D s →
    ⇑δ ∈ normLEOn θ Y → ⇑D ∈ normLEOn θ Y → ∀ a ∈ Y, δ a = D a := by
  filter_upwards [rigid.eq_zero] with θ eq_zero δ D eq hδ hD a ha
  exact sub_eq_zero.1 (eq_zero (δ - D) (sub_eq_zero.2 eq) (sub_mem hδ hD :) a ha)

variable [Algebra F (smallHeightField L)] [IsScalarTower F (smallHeightField L) (Hyperrat L)]

open FunctionField in
/-- **What cannot be moved is constant.** If `s` is low (of height `o(L)`) and `Y` is rigid over
`F(s)`, all members of `Y` are low. -/
theorem subset_smallHeightField (low : s ∈ smallHeightField L) : Y ⊆ smallHeightField L := by
  -- A member that is not low gives a frame with one derivation at the point `y` that lists `Y`.
  intro a ha
  by_contra high
  have := rigid.finite.fintype
  let y := ((↑) : Y → Hyperrat L)
  obtain ⟨δ, frame⟩ := exists_isFrame (y := y) (.punit ⟨a, ha⟩)
    (algebraicIndependent_unique_type_iff.2 fun algebraic ↦
      high (mem_smallHeightField_of_isAlgebraic algebraic))
  -- Its determinants are the logarithmic derivatives: all have growth rate at most one, and one is
  -- not zero.
  have det_eq (I) : logJacobian δ (y ∘ I) = δ () (y (I ())) / y (I ()) := Matrix.det_unique _
  have le (j) : growthRate (δ () (y j) / y j) ≤ 1 :=
    det_eq (fun _ ↦ j) ▸ frame.growthRate_le fun _ ↦ j
  have short : ⇑(δ ()) ∈ normLEOn 1 Y := fun b hb ↦
    ⟨frame.apply_mem () ⟨b, hb⟩ _ integers_le_smallDenominatorRing (rigid.mem hb),
      Valuation.logDeriv_le_iff.1 (le ⟨b, hb⟩)⟩
  -- But the derivation vanishes at the low number `s`, hence on `Y`.
  have rests : ∀ b ∈ Y, δ () b = 0 := rigid.eq_zero.self_of_nhds
    ((δ ()).restrictScalars F) ((δ ()).map_algebraMap ⟨s, low⟩) short
  obtain ⟨I, ne⟩ := frame.exists_ne_zero
  exact ne (by rw [det_eq, rests _ (I ()).2, zero_div])

omit rigid in
/-- **What cannot be moved over `F` is algebraic over `F`.** Let `F` be a field of low numbers (of
height `o(L)`). The members of a set that is rigid over `F` are algebraic over `F`. -/
theorem isAlgebraic [CharZero F] (rigid : IsRigidOver F 0 Y) (ha : a ∈ Y) : IsAlgebraic F a := by
  -- The members lie in the field `k` of the low numbers. Extend a derivation `d` of `k`.
  let k := smallHeightField L
  have low : Y ⊆ k := rigid.subset_smallHeightField (zero_mem k)
  refine (Derivation.isAlgebraic_of_forall_apply_eq_zero
    (a := (⟨a, low ha⟩ : k)) fun d ↦ ?_).algebraMap
  obtain ⟨δ, eq : ∀ b : k, δ b = d b⟩ :=
    d.exists_extension_algHom (IsScalarTower.toAlgHom F k (Hyperrat L))
  -- It raises no growth rates, since `δ b / b` lies in `k`, so has growth rate at most one.
  have short : ⇑δ ∈ normLEOn 1 Y := fun b hb ↦
    have mem : δ b ∈ k := eq ⟨b, low hb⟩ ▸ (d _).2
    ⟨mem.1, Valuation.logDeriv_le_iff.1 (div_mem mem (low hb)).2⟩
  have rests : δ a = 0 := rigid.eq_zero.self_of_nhds δ δ.map_zero short a ha
  exact Subtype.ext ((eq _).symm.trans rests)

/-! ### The derivation `d/ds` -/

variable (typical : IsTypical s) (large : 1 < growthRate s)
include typical large

/-- **A derivation that moves `s` and is slow at `a`**, an analogue of Minkowski's theorem on boxes.
Let `s` be in general position (`IsTypical`), with an order of magnitude `growthRate s > 1`. Let `Y`
be rigid over `F(s)`: for some `θ > 1`, derivations of norm at most `θ` on `Y` (`normLEOn`) that
vanish at `s` vanish on `Y`. Let `a` be `s` or a member of `Y`, and `1 ≤ β ≤ growthRate s`. Then
some derivation `δ` over `F` has norm at most one on `Y`, takes `s` to a *nonzero* number with a
denominator of height `o(L)` and growth rate at most `β`, and has
`growthRate (δ a) ≤ growthRate a / β`. So a large `β` makes `δ` slow at `a`, at the price of a
larger bound for `δ s`; for `β = 1`, `δ / δ s` is `d/ds` on `Y`. -/
theorem exists_derivation_mul_growthRate_le (ha : a ∈ insert s Y) (one_le : 1 ≤ β)
    (le : β ≤ growthRate s) :
    ∃ δ : Derivation F _ _, ⇑δ ∈ normLEOn 1 Y ∧ δ s ∈ smallDenominatorRing L ∧ δ s ≠ 0 ∧
      growthRate (δ s) ≤ β ∧ β * growthRate (δ a) ≤ growthRate a := by
  -- Apply Minkowski's theorem to the point `y` that lists `s`, `a` and the members of `Y`, with the
  -- weights `growthRate s / β`, `β` and one.
  have := rigid.finite.fintype
  have pos : 0 < β := one_pos.trans_le one_le
  let y : Fin 2 ⊕ Y → Hyperrat L := Sum.elim ![s, a] (↑)
  let weight : Fin 2 ⊕ Y → ℝ≥0 := Sum.elim ![growthRate s / β, β] 1
  obtain ⟨δ, moves, keeps⟩ := IsTypical.exists_derivation_mul_growthRate_le (y := y) (o := .inl 0)
    typical large (θ := weight) (by simp [weight, one_le_div₀ pos, le, one_le])
    (by simp [weight, y, pos.ne'])
  have poles (l) (mem : y l ∈ smallDenominatorRing L) : δ (y l) ∈ smallDenominatorRing L :=
    (keeps l).1.mem integers_le_smallDenominatorRing mem
  have at_member (b : Y) : 1 * growthRate (δ b) ≤ growthRate b.1 := (keeps (.inr b)).2
  have short : ⇑δ ∈ normLEOn 1 Y := fun b hb ↦
    ⟨poles (.inr ⟨b, hb⟩) (rigid.mem hb), by simpa using at_member ⟨b, hb⟩⟩
  have at_s : growthRate s / β * growthRate (δ s) ≤ growthRate s := (keeps (.inl 0)).2
  have small : growthRate (δ s) ≤ β := by
    rwa [div_mul_eq_mul_div, div_le_iff₀ pos, mul_le_mul_iff_right₀ large.pos] at at_s
  have at_a : β * growthRate (δ a) ≤ growthRate a := (keeps (.inl 1)).2
  -- As `Y` is rigid, `s` has to move: otherwise all coordinates of `y` would rest.
  have ne : δ s ≠ 0 := fun still ↦ by
    have rests : ∀ b ∈ insert s Y, δ b = 0 := forall_mem_insert.2 ⟨still,
      rigid.eq_zero.self_of_nhds (δ.restrictScalars F) still short⟩
    have listed : ∀ l, y l ∈ insert s Y :=
      Sum.rec (Fin.forall_fin_two.2 ⟨.inl rfl, ha⟩) fun b ↦ .inr b.2
    obtain ⟨l, moves : δ (y l) ≠ 0⟩ := moves
    exact moves (rests _ (listed l))
  exact ⟨δ.restrictScalars F, short, poles (.inl 0) typical.mem, ne, small, at_a⟩

/-- The derivative `d/ds` lowers growth rates by the factor `growthRate s`, as it lowers the degree
of a polynomial in `s` by one. Let `s` be in general position (`IsTypical`) and `Y` rigid over
`F(s)` (`IsRigidOver`). If the derivation `D` has `D s = 1` and `growthRate (D a) ≤ growthRate a`
for `a ∈ Y`, with small denominators (`normLEOn`), then even
`growthRate (D a) ≤ growthRate a / growthRate s`. -/
theorem mem_normLEOn_inv_growthRate (one : D s = 1) (short : ⇑D ∈ normLEOn 1 Y) :
    ⇑D ∈ normLEOn (growthRate s)⁻¹ Y := fun a ha ↦ by
  -- Let `ρ ≤ 1` be the norm of `D` on `Y`, attained at `b`, and suppose `ρ > 1 / growthRate s`.
  obtain ⟨b, hb, largest⟩ := exists_max_image Y (fun b ↦ growthRate (D b / b)) rigid.finite ⟨a, ha⟩
  set ρ := growthRate (D b / b)
  have norm_le : ⇑D ∈ normLEOn ρ Y := fun c hc ↦
    ⟨(short c hc).1, Valuation.logDeriv_le_iff.1 (largest c hc)⟩
  refine normLEOn_mono (le_of_not_gt fun gt : (growthRate s)⁻¹ < ρ ↦ ?_) norm_le a ha
  have lt : 1 < growthRate s * ρ := (inv_lt_iff_one_lt_mul₀' large.pos).1 gt
  have le_one : ρ ≤ 1 := Valuation.logDeriv_le_iff.2 (short b hb).2
  -- Take `θ` with `1 < θ ≤ growthRate s * ρ`, so near one that derivations of norm at most `θ` that
  -- agree at `s` agree on `Y`. Put `β = θ / ρ`, so that `1 ≤ β ≤ growthRate s`.
  obtain ⟨θ, one_lt : 1 < θ, agree, θ_le : θ ≤ growthRate s * ρ⟩ :=
    (rigid.apply_eq.and (eventually_le_nhds lt)).exists_gt
  let β := θ / ρ
  have cancel : β * ρ = θ := div_mul_cancel₀ θ gt.pos.ne'
  have one_le : 1 ≤ β := (one_le_div₀ gt.pos).2 (le_one.trans one_lt.le)
  have le_s : β ≤ growthRate s := (div_le_iff₀ gt.pos).2 θ_le
  -- Some `δ` has `growthRate (δ s) ≤ β` and lowers the growth rate of `b` by the factor `β`, more
  -- than `D` does.
  obtain ⟨δ, short', mem, ne, small : growthRate (δ s) ≤ β,
      slow : β * growthRate (δ b) ≤ growthRate b⟩ :=
    rigid.exists_derivation_mul_growthRate_le typical large (.inr hb) one_le le_s
  -- But `δ = δ(s) D` on `Y`, as this multiple has norm at most `β ρ = θ`; and
  -- `growthRate (δ s) ≥ 1`.
  have multiple : δ s • ⇑D ∈ normLEOn θ Y :=
    normLEOn_mono (by grw [small, cancel]) (smul_mem_normLEOn mem norm_le)
  have eq : δ b = δ s * D b :=
    agree δ (δ s • D) (by simp [one]) (normLEOn_mono one_lt.le short') multiple b hb
  apply one_lt.not_ge
  calc θ ≤ β * (growthRate (δ s) * ρ) := by grw [← one_le_growthRate mem ne, one_mul, cancel]
    _ = β * growthRate (δ b) / growthRate b := by simp [eq, ρ, mul_div_assoc]
    _ ≤ 1 := div_le_one_of_le₀ slow zero_le

/-! ### Derivatives of rigid numbers -/

/-- **Derivatives are rigid.** Let `s` be in general position (`IsTypical`). Let `Y` be rigid over
`F(s)`: for some `θ > 1`, derivations of norm at most `θ` on `Y` (`normLEOn`) that vanish at `s`
vanish on `Y`. Let the derivation `D` have `D s = 1` and norm at most `1 / growthRate s` on `Y`. For
a constant `c` the numbers `D a` and `a - c s D a`, where `a ∈ Y`, form a rigid set again. If `a` is
a polynomial of degree `m` in `s` and `c = 1 / m`, both have a smaller degree. -/
theorem isRigidOver_image (one : D s = 1) (short : ⇑D ∈ normLEOn (growthRate s)⁻¹ Y) (c : F) :
    IsRigidOver F s ((fun a ↦ a - c • (s * D a)) '' Y ∪ D '' Y) := by
  -- Multiplication by `c s` raises norms by the factor `growthRate s`. So `P = 1 - c s D` has norm
  -- at most one.
  have scaled {η T} (hT : T ∈ normLEOn (η * (growthRate s)⁻¹) Y) : c • s • T ∈ normLEOn η Y :=
    Submodule.smul_of_tower_mem _ c <| normLEOn_mono (by simp [mul_left_comm, large.pos.ne'])
      (smul_mem_normLEOn typical.mem hT)
  let P (a) := a - c • (s * D a)
  have identity : id ∈ normLEOn 1 Y := fun a ha ↦ ⟨rigid.mem ha, by simp⟩
  have short_P : P ∈ normLEOn 1 Y := sub_mem identity (scaled (by simpa))
  refine ⟨(rigid.finite.image _).union (rigid.finite.image _), ?_,
    rigid.eq_zero.mono fun θ eq_zero δ fixes short' ↦ ?_⟩
  · rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact (short_P a ha).1
    · exact (short a ha).1
  -- If `δ` has norm at most `θ` on the new set, then `δ P` has norm at most `θ` on `Y`, and `δ D`
  -- at most `θ / growthRate s`.
  have first : δ ∘ P ∈ normLEOn θ Y :=
    mul_one θ ▸ comp_mem_normLEOn short' short_P fun a ha ↦ .inl ⟨a, ha, rfl⟩
  have second : δ ∘ D ∈ normLEOn (θ * (growthRate s)⁻¹) Y :=
    comp_mem_normLEOn short' short fun a ha ↦ .inr ⟨a, ha, rfl⟩
  -- So `δ = δ P + c s δ D` has norm at most `θ`, and vanishes on `Y`.
  have kills : ∀ a ∈ Y, δ a = 0 := eq_zero δ fixes fun a ha ↦ by
    simpa [P, fixes] using add_mem first (scaled second) a ha
  -- The bracket of `δ` and `D` vanishes on `s` and takes `a` to `δ (D a)`. So its norm on `Y` is
  -- at most `θ`.
  replace second : δ ∘ D ∈ normLEOn θ Y :=
    normLEOn_mono (mul_le_of_le_one_right' (inv_le_one_of_one_le₀ large.le)) second
  have bracket (a) (ha : a ∈ Y) : ⁅δ, D⁆ a = δ (D a) := by
    simp [Derivation.commutator_apply, kills a ha]
  have kills_bracket : ∀ a ∈ Y, ⁅δ, D⁆ a = 0 :=
    eq_zero _ (by simp [Derivation.commutator_apply, fixes, one]) fun a ha ↦
      bracket a ha ▸ second a ha
  have kills_apply (a) (ha : a ∈ Y) : δ (D a) = 0 := (bracket a ha).symm.trans (kills_bracket a ha)
  rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) <;> simp [fixes, kills a ha, kills_apply a ha]

/-- The derivative `D = d/ds` is nilpotent on rigid numbers, as on polynomials. Let `s` be typical,
and let `D` with `D s = 1` have norm at most `1 / growthRate s` on all sets that are rigid over
`F(s)`. If `a` lies in such a set and `growthRate a < growthRate s ^ n`, then `Dⁿ a = 0`. -/
theorem iterate_eq_zero (one : D s = 1)
    (short : ∀ Y, IsRigidOver F s Y → ⇑D ∈ normLEOn (growthRate s)⁻¹ Y) (ha : a ∈ Y) {n : ℕ}
    (lt : growthRate a < growthRate s ^ n) : D^[n] a = 0 := by
  -- The derivatives lie in the rigid set `Y ∪ D Y` (take `c = 0`), and each gains a
  -- factor `1 / growthRate s`.
  induction n generalizing a Y with
  | zero =>
    exact by_contra fun ne ↦ (one_le_growthRate (rigid.mem ha) ne).not_gt (by simpa using lt)
  | succ n ih =>
    have smaller :=
      calc growthRate (D a) ≤ (growthRate s)⁻¹ * growthRate a := (short Y rigid a ha).2
        _ < growthRate s ^ n := by rwa [inv_mul_lt_iff₀ large.pos, ← pow_succ']
    exact ih (rigid.isRigidOver_image typical large one (short Y rigid) 0) (.inr ⟨a, ha, rfl⟩)
      smaller

omit rigid in
/-- **The derivation `d/ds`.** Let `s` be in general position (`IsTypical`), with an order of
magnitude `growthRate s > 1`. A finite set of numbers with small denominators is rigid
(`IsRigidOver`) if, for some `θ > 1`, the derivations over `F` that vanish at `s` and have norm at
most `θ` on it (`normLEOn`) vanish on it. Then one derivation `D` has `D s = 1` and norm at most
`1 / growthRate s` on all rigid sets. -/
theorem exists_derivation_forall_mem_normLEOn :
    ∃ D : Derivation F _ _, D s = 1 ∧ ∀ Y, IsRigidOver F s Y →
      ⇑D ∈ normLEOn (growthRate s)⁻¹ Y := by
  -- For each rigid set `Z` the box with `β = 1` gives a `δ` of norm at most one that takes `s` to a
  -- nonzero low number. Dividing by it keeps the norm: put `d Z = δ / δ(s)`.
  let α := {Z // IsRigidOver F s Z}
  have normalized (Z : α) : ∃ d : Derivation F _ _, d s = 1 ∧ ⇑d ∈ normLEOn 1 Z := by
    obtain ⟨δ, short, mem, ne : δ s ≠ 0, small : growthRate (δ s) ≤ 1, -⟩ :=
      Z.2.exists_derivation_mul_growthRate_le typical large (.inl rfl) le_rfl large.le
    exact ⟨(δ s)⁻¹ • δ, inv_mul_cancel₀ ne,
      Submodule.smul_mem _ (⟨_, mem, small⟩⁻¹ : smallHeightField L) short⟩
  choose d one short using normalized
  -- For `Z ⊆ Z'` the derivations `d Z'` and `d Z` agree on `Z`, where both have norm at most one.
  have agree {Z Z' : α} (le : Z.1 ⊆ Z') : ∀ a ∈ Z.1, d Z' a = d Z a :=
    Z.2.apply_eq.self_of_nhds _ _ (by rw [one, one]) (fun b hb ↦ short Z' b (le hb)) (short Z)
  -- Pass to the limit `D` over all rigid sets.
  have : Nonempty α := ⟨∅, by simp, by simp, by simp⟩
  let : SemilatticeSup α := Subtype.semilatticeSup fun _ _ ↦ IsRigidOver.union
  obtain ⟨D, limit⟩ := Derivation.exists_apply_eq_eventual_value atTop d
  have same (Z : α) (a) (ha : a ∈ Z.1) : D a = d Z a :=
    limit a _ ((eventually_ge_atTop Z).mono fun _ le ↦ agree le a ha)
  have D_one : D s = 1 := limit s 1 (.of_forall one)
  exact ⟨D, D_one, fun Z rigid ↦ rigid.mem_normLEOn_inv_growthRate typical large D_one
    fun a ha ↦ same ⟨Z, rigid⟩ a ha ▸ short _ a ha⟩

omit large in
/-- **Rigid numbers are polynomials.** Let `s` be in general position (`IsTypical`), of a height
that is not `o(L)`. Let `F` be a field of numbers of height `o(L)` that is algebraically closed in
`Hyperrat L`. Then every set `Y` that is rigid over `F(s)` (`IsRigidOver`: derivations over `F(s)`
of small norm vanish on it) consists of polynomials in `s` with coefficients in `F`. -/
theorem subset_adjoin [CharZero F] (high : s ∉ smallHeightField L)
    (closed : ∀ a : Hyperrat L, IsAlgebraic F a → ∃ c, a = algebraMap F _ c) :
    Y ⊆ Algebra.adjoin F {s} := by
  -- Take the derivation `D = d/ds`, and induct on a power of it that annihilates `Y`.
  have large : 1 < growthRate s := lt_of_not_ge fun le ↦ high ⟨typical.mem, le⟩
  obtain ⟨D, one, short⟩ := exists_derivation_forall_mem_normLEOn (F := F) typical large
  obtain ⟨n, zero⟩ : ∃ n, ∀ a ∈ Y, D^[n + 1] a = 0 := by
    -- For large `n` all members `a` of the finite set `Y` have
    -- `growthRate a < growthRate s ^ (n + 1)`.
    have powers := (tendsto_pow_atTop_atTop_of_one_lt large).comp (tendsto_add_atTop_nat 1)
    have above := rigid.finite.eventually_all.2 fun a _ ↦ powers.eventually_gt_atTop (growthRate a)
    exact above.exists.imp fun n lt a ha ↦
      rigid.iterate_eq_zero typical large one short ha (lt a ha)
  induction n generalizing Y with
  | zero =>
    -- A `δ` of norm at most `θ` agrees on `Y` with `δ(s) D`, so it vanishes on these constants of
    -- `D`. Hence they are rigid over `F`, so algebraic, and lie in `F`.
    have constant : ∀ a ∈ Y, D a = 0 := zero
    have over_F : IsRigidOver F 0 Y := by
      refine { rigid with eq_zero := ?_ }
      filter_upwards [rigid.apply_eq] with θ agree δ _ hδ a ha
      have eq : δ a = (δ s • D) a :=
        agree δ _ (by simp [one]) hδ (fun b hb ↦ by simp [constant b hb]) a ha
      simp [eq, constant a ha]
    intro a ha
    obtain ⟨c, rfl⟩ := closed a (over_F.isAlgebraic ha)
    exact algebraMap_mem _ c
  | succ n ih =>
    -- If `a` has degree `m = n + 1` in `s`, then `D a` and `a - s D a / m` have smaller degrees.
    let c : F := (n + 1)⁻¹
    have leibniz (a) (m : ℕ) :
        D^[m] (a - c • (s * D a)) = (1 - m * c) • D^[m] a - c • (s * D^[m + 1] a) := by
      induction m with
      | zero => simp
      | succ m ih =>
        simp [Function.iterate_succ_apply', ih, one]
        module
    have polynomial : (fun a ↦ a - c • (s * D a)) '' Y ∪ D '' Y ⊆ Algebra.adjoin F {s} := by
      refine ih (rigid.isRigidOver_image typical large one (short Y rigid) c) ?_
      rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · simp [leibniz, zero a ha, c, n.cast_add_one_ne_zero, -Function.iterate_succ]
      · exact zero a ha
    -- So both are polynomials in `s`, and so is `a = (a - c s D a) + c s D a`.
    intro a ha
    have product : s * D a ∈ Algebra.adjoin F {s} :=
      mul_mem (Algebra.self_mem_adjoin_singleton F s) (polynomial (.inr ⟨a, ha, rfl⟩))
    simpa using add_mem (polynomial (.inl ⟨a, ha, rfl⟩)) (Subalgebra.smul_mem _ product c)

end IsRigidOver

end BinaryValues
