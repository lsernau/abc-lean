import Lib.Curve.Weierstrass.Extension

/-!
# Normal Weierstrass forms of a pointed curve

This file extends the short equation `y² = x³ + a x + b` to curves of any genus. Let `L / K` be a
function field of genus `g` over a perfect field, with a rational place (the centre), a uniformiser
`t` there and `n` marked places, and let `Γ` be the semigroup of pole orders at the centre. A
function is monic of order `k` if it is `t ^ (-k) + ⋯` and has no other pole. A Weierstrass form
(`IsWeierstrassForm`) consists of monic functions `f k`, its members, for the `0 < k ∈ Γ` up to a
prime `q > 4 g + 2`. Its coordinates are their values at the marks and, for each `0 < k < q`, the
coefficients of the equation between `f k` and `f q` (the row `k`). Like `a₁, …, a₆`, each scales
with `t` by a power, its weight. The definition of a form also asks that `2 g + n ≥ 2` and that the
characteristic be zero or exceed `q ^ 2` (`IsOfGenus`).

If `K` is algebraically closed, the coordinates of a form determine the pointed curve
(`IsWeierstrassForm.exists_algEquiv_of_coord_eq`). Adding to the members functions whose orders are
lower by `w` is a *move* of weight `w`. From now on let the characteristic be zero, and leave out
the coordinates that belong to a gap `k ∉ Γ`. A move keeps the coordinates of weight below `w`, and
adds to each one of weight `w` a linear form, with integer slopes, in the leading coefficients of
the added functions (`WeierstrassCoord.slope`, `IsWeierstrassForm.coord_eq_add`). Choose coordinates
of weight `w` whose linear forms are a basis of the span of all, the *pivots*. The coordinates at
the pivots can be prescribed (`IsOfGenus.exists_isWeierstrassForm_eqOn_pivots`), and they determine
the form (`IsWeierstrassForm.eq_of_eqOn_pivots`). A form is normal if they vanish, like `a₁`, `a₂`,
`a₃`. It is defined over each subring containing `ℚ` over which there are monic functions of all
pole orders (`IsNormalForm.coord_mem`). In `New.Curves.SharpMordell` the coordinates of normal forms
serve as points of the moduli space.
-/

open Finset LaurentSeries PointedCurve Weierstrass
open Finsupp (linearCombination)
open scoped LaurentSeries Pointwise

namespace Curve.Pointed

variable {K L L' : Type*} [Field K] [PerfectField K] [Field L] [Algebra K L]
    [IsFunctionField K L] [Field L']
  [Algebra K L'] [IsFunctionField K L'] {g n k w : ℕ} {D : Pointed K L n}
  {D' : Pointed K L' n} {t : L} {t' : L'}
  {f f₀ : ℕ → L} {f' : ℕ → L'} {x z : WeierstrassCoord g n → K} {ι : L →ₐ[K] K⸨X⸩}
  {σ : Type*} [SetLike σ K] [SubringClass σ K] {R : σ}

local notation "Γ" => Place.poleOrders (centre D)
local notation "q" => baseOrder g

/-! ### A form determines the curve -/

/-- Products of members of a Weierstrass form give monic functions of all pole orders: for a pole
order `k`, a submonoid that contains the members `f j`, `0 < j < q`, contains a function
`t ^ (-k) + ⋯` with no other pole. -/
theorem IsWeierstrassForm.exists_isMonic (h : D.IsWeierstrassForm t f z)
    {S : Submonoid L} (hk : k ∈ Γ)
    (mem : ∀ j ∈ equationOrders g, j ∈ Γ → f j ∈ S) : ∃ a ∈ S, D.centre.IsMonic t k a := by
  induction k using Nat.strong_induction_on with | _ k ih
  obtain rfl | pos := k.eq_zero_or_pos
  · exact ⟨1, one_mem S, Place.isMonic_one h.ord_eq⟩
  obtain lt | large := lt_or_ge k q
  · exact ⟨f k, mem k ⟨pos, lt⟩ hk, h.monic k ⟨pos, lt.le⟩ hk⟩
  · replace large : 4 * g + 2 < k := (lt_baseOrder g).trans_le large
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * g + 1 ≤ k by omega)
    obtain ⟨a, ha, monic_a⟩ := ih (2 * g + 1) (by omega) (h.mem_poleOrders (by omega))
    obtain ⟨b, hb, monic_b⟩ := ih j (by omega) (h.mem_poleOrders (by omega))
    exact ⟨a * b, mul_mem ha hb, monic_a.mul monic_b⟩

omit [PerfectField K] in
/-- Let `M ≤ S` be `R`-modules of functions that are regular off `x` and have their Laurent
coefficients in the image of `R`. If `M` contains a function `t ^ (-k) + ⋯` for each pole order
`k` at `x`, then `M = S`. -/
theorem _root_.Curve.Place.IsExpansionAlong.eq_of_isMonic {x : Place K L}
    (hι : x.IsExpansionAlong t ι) {R : Type*} [CommRing R] [Algebra R K] [Algebra R L]
    [IsScalarTower R K L] {M S : Submodule R L} (le : M ≤ S)
    (regular : ∀ a ∈ S, a ∈ x.affineRing)
    (rational : ∀ a ∈ S, ∀ m, (ι a).coeff m ∈ (algebraMap R K).range)
    (monic : ∀ k ∈ x.poleOrders, ∃ a ∈ M, x.IsMonic t k a) : M = S := by
  -- Subtract from `a ∈ S` some `b ∈ M` that clears its terms at all pole orders. Nothing is left.
  refine le.antisymm fun a ha ↦ ?_
  have leading (k) (hk : k ∈ x.poleOrders) : ∃ e ∈ M, StartsWith (ι e) (-k) 1 := by
    grind [hι.isMonic_iff, monic k hk]
  obtain ⟨b, hb, zero : ∀ k ∈ x.poleOrders, (ι a - ι b).coeff (-k) = 0⟩ :=
    exists_coeff_sub_eq_zero M (ι a) leading
      fun b hb k _ ↦ by simpa using rational _ (sub_mem ha (le hb)) (-k)
  have eq : a - b = 0 := hι.eq_zero_of_coeff_poleOrders
    (regular _ (sub_mem ha (le hb))) (by simpa using zero)
  rwa [sub_eq_zero.1 eq]

/-- The functions over `R` are those regular off the centre whose Laurent coefficients and values at
the marks lie in `R`. If the members `f k`, `0 < k < q`, of a Weierstrass form are functions over
`R`, they generate all these functions: an `R`-algebra `S` that contains the former contains the
latter. -/
theorem IsWeierstrassForm.functionsOver_le (h : D.IsWeierstrassForm t f z)
    (hι : D.centre.IsExpansionAlong t ι) {S : Subalgebra R L}
    (mem : ∀ k ∈ equationOrders g, k ∈ Γ → f k ∈ D.functionsOver R ι ⊓ S) :
    D.functionsOver R ι ≤ S := by
  -- The functions over `R` that lie in `S` have all pole orders. So they are all such functions.
  have all : (D.functionsOver R ι ⊓ S).toSubmodule = (D.functionsOver R ι).toSubmodule :=
    hι.eq_of_isMonic (fun _ ha ↦ ha.1) (regular := fun _ ha ↦ ha.1)
      (rational := fun _ ha m ↦ ⟨⟨_, ha.2.1 m⟩, rfl⟩)
      (monic := fun _ hk ↦ h.exists_isMonic (S := (D.functionsOver R ι ⊓ S).toSubmonoid) hk mem)
  exact fun _ ha ↦ (all.ge ha).2

section Closed

omit [PerfectField K]
variable [IsAlgClosed K] {x P Q : Place K L}

/-- Let `K` be algebraically closed, `t` a uniformiser at `x`, and `P, Q ≠ x`. Suppose that for each
pole order `k` at `x` some function regular off `x`, with leading term `t ^ (-k)`, has the same
value at `P` and `Q`. Then `P = Q`, because these functions span the functions that are regular off
`x`. -/
theorem _root_.Curve.Place.eq_of_isMonic_value_eq (ht : x.ord t = 1) (hP : P ≠ x) (hQ : Q ≠ x)
    (same : ∀ k ∈ x.poleOrders, ∃ a, x.IsMonic t k a ∧ P.value a = Q.value a) : P = Q := by
  -- The functions with equal values form a space `B`, which contains all functions regular off `x`.
  let B := x.affineRing.toSubmodule ⊓ P.value.eqLocus Q.value
  have monic (k) (hk : k ∈ x.poleOrders) : ∃ a ∈ B, x.IsMonic t k a :=
    (same k hk).imp fun a ⟨monic, eq⟩ ↦ ⟨⟨monic.regular, eq⟩, monic⟩
  have all : B = x.affineRing.toSubmodule :=
    (Place.isExpansionAlong_expansion x.deg_eq_one ht).eq_of_isMonic inf_le_left (fun _ ↦ id)
      (by simp) monic
  exact Subtype.mk.inj <| Place.character_injective (a₁ := ⟨P, hP⟩) (a₂ := ⟨Q, hQ⟩)
    (AlgHom.ext fun a ↦ (all.ge a.2).2)

/-- Let `K` be algebraically closed, and let `x₀` be a rational place of a function field `L₀` over
a perfect field. Let `x` lie above it as in an extension of the constants: the genus is the same,
and `x` is unramified and the only place above `x₀` (`Place.IsExtension`). The functions on `L₀`
that are regular off `x₀` separate the places other than `x`, as they have all pole orders at
`x`. -/
theorem _root_.Curve.Place.IsExtension.eq_of_value_eq {K₀ L₀ : Type*} [Field K₀] [PerfectField K₀]
    [Field L₀] [Algebra K₀ L₀] [IsFunctionField K₀ L₀] {x₀ : Place K₀ L₀} {e φ}
    (h : x₀.IsExtension x e φ) (hx₀ : x₀.deg = 1) (hP : P ≠ x) (hQ : Q ≠ x)
    (same : ∀ a : x₀.affineRing, P.value (φ a) = Q.value (φ a)) : P = Q :=
  Place.eq_of_isMonic_value_eq (h.ord_map.trans x₀.ord_uniformizer) hP hQ fun _ hk ↦
    (h.exists_isMonic hx₀ x.deg_eq_one x₀.ord_uniformizer hk).elim fun a monic ↦ ⟨_, monic, same a⟩

/-- Over an algebraically closed field, the members `f k`, `0 < k < q`, of a form separate the
places other than the centre. -/
theorem IsWeierstrassForm.eq_of_value_eq (h : D.IsWeierstrassForm t f z) (hP : P ≠ D.centre)
    (hQ : Q ≠ D.centre)
    (same : ∀ k : equationOrders g, k.1 ∈ Γ → P.value (f k) = Q.value (f k)) : P = Q := by
  -- The functions regular off the centre with the same values at `P` and `Q` form an algebra `B`.
  let B := ((Place.character ⟨P, hP⟩).equalizer (Place.character ⟨Q, hQ⟩)).map (Subalgebra.val _)
  have member (j) (row : j ∈ equationOrders g) (hj : j ∈ Γ) : f j ∈ B :=
    ⟨⟨_, (h.monic j ⟨row.1, row.2.le⟩ hj).regular⟩, same ⟨j, row⟩ hj, rfl⟩
  -- It contains the members, so it has all pole orders.
  refine Place.eq_of_isMonic_value_eq h.ord_eq hP hQ fun k hk ↦ ?_
  obtain ⟨_, ⟨a, eq : P.value a = Q.value a, rfl⟩, monic⟩ :=
    h.exists_isMonic (S := B.toSubmonoid) hk member
  exact ⟨a, monic, eq⟩

/-- **The coordinates determine the curve.** Let two pointed curves over an algebraically closed
field have Weierstrass forms with the same coordinates; so `2 g + n ≥ 2`, and the characteristic is
zero or exceeds `baseOrder g ^ 2`. Then there is an isomorphism of the function fields that respects
the centres and the marks and takes `t` to `t' + ⋯`. -/
theorem IsWeierstrassForm.exists_algEquiv_of_coord_eq (h : D.IsWeierstrassForm t f z)
    (h' : D'.IsWeierstrassForm t' f' z) :
    ∃ e : L ≃ₐ[K] L', D.IsExtension D' (.id K) e ∧ D'.centre.IsTangent (e t) t' := by
  -- One equation gives the isomorphism `e`. It takes each place `P` to a place `π P`.
  obtain ⟨e, at_centre, tangent, base : e (f q) = f' q⟩ :=
    (h.pair 0).exists_algEquiv (h'.pair 0)
  obtain ⟨π, same⟩ := Place.exists_equiv (.refl K) e.toRingEquiv e.commutes
  have extension (P : Place K L) : P.IsExtension (π P) (.id K) e := .of_algEquiv (same P)
  have gaps : D'.centre.poleOrders = Γ := at_centre.poleOrders_eq D.deg_centre D'.deg_centre
  -- It takes members to members, because an equation has only one monic solution.
  have member_eq (k : equationOrders g) (hk : k.1 ∈ Γ) : e (f k) = f' k :=
    have pair := h'.pairAt k (gaps.ge hk)
    pair.snd_eq h.isUnit_baseOrder { pair with
      isMonic_snd := (at_centre.isMonic (h.pairAt k hk).isMonic_snd).of_isTangent tangent
      isRoot := base ▸ (h.isRoot k hk).algHom e.toAlgHom }
  -- Only one place lies above the centre of `D`, so the images of the marks are other places.
  have centre_eq : D'.centre = π D.centre :=
    (extension _).unique _ (.of_eq (Valuation.ext at_centre.centre))
  have ne (i) : π (D.marked i) ≠ D'.centre := centre_eq ▸ π.injective.ne (D.marked_ne i)
  -- There the members have the same values as at the marks of `D'`, and they separate places.
  have marked (i) : D'.marked i = π (D.marked i) :=
    h'.eq_of_value_eq (D'.marked_ne i) (ne i) fun k hk ↦
      let l : Set.Ioc 0 q := ⟨k, k.2.1, k.2.2.le⟩
      calc (D'.marked i).value (f' k) = z (.value l i) := h'.value_eq l i hk
        _ = (π (D.marked i)).value (e (f k)) :=
          (fibre.value_eq ((extension _).mem_fibre (h.mem_fibre l i (gaps.le hk)))).symm
        _ = (π (D.marked i)).value (f' k) := by rw [member_eq k (gaps.le hk)]
  exact ⟨e, ⟨at_centre, fun i ↦ marked i ▸ extension (D.marked i)⟩, tangent⟩

end Closed

/-! ### Normal forms

Below, `Π w` is the set of the pivots of weight `w`. -/

section Rows

variable {P J F : Type*} [Field F] [CharZero F]

/-- In a sum `∑ j, v j * b j`, cutting `v` off outside a set is the same as cutting `b` off. -/
theorem _root_.Finsupp.linearCombination_filter (T : Set J) [DecidablePred (· ∈ T)] (b : J → F)
    (v : J →₀ ℚ) :
    linearCombination ℚ b (v.filter (· ∈ T)) = linearCombination ℚ (T.indicator b) v := by
  simp +contextual [Finsupp.linearCombination_apply, Finsupp.sum, sum_filter, Set.indicator_apply]

/-- Let the rational vectors `r p`, `p ∈ T`, be linearly independent, and let `S ⊇ ℚ` be a subring
of a field `F`. For any `y p ∈ S`, the equations `∑ j, r p j * b j = y p`, `p ∈ T`, have a solution
`b` with entries in `S`. -/
theorem _root_.LinearIndepOn.exists_linearCombination_eq {r : P → J →₀ ℚ} {T : Set P}
    (independent : LinearIndepOn ℚ r T) {σ : Type*} [SetLike σ F] [SubringClass σ F] {S : σ}
    (rat_mem : ∀ a : ℚ, (a : F) ∈ S) {y : P → F} (mem : ∀ p ∈ T, y p ∈ S) :
    ∃ b : J → F, (∀ j, b j ∈ S) ∧ ∀ p ∈ T, linearCombination ℚ b (r p) = y p := by
  -- A `ℚ`-linear map `φ` with values in `S` sends `r p` to `y p` for each `p ∈ T`: read off the
  -- coefficients `γ` of a combination of these vectors, and combine the `y p` with them.
  obtain ⟨γ, hγ⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.2 independent)
  let φ := linearCombination ℚ (fun p : T ↦ y p) ∘ₗ γ
  have φ_mem (v) : φ v ∈ S := sum_mem fun p _ ↦ by
    simpa [Rat.smul_def] using mul_mem (rat_mem _) (mem p p.2)
  have value (p : T) : φ (r p) = y p := by
    simpa [φ] using congr(linearCombination ℚ (fun p : T ↦ y p) ($hγ (.single p 1)))
  -- Let `b` list the values of `φ` at the unit vectors.
  let b (j : J) := φ (.single j 1)
  have eq : linearCombination ℚ b = φ := by
    ext j
    simp [b]
  exact ⟨b, fun j ↦ φ_mem _, fun p hp ↦ eq ▸ value ⟨p, hp⟩⟩

end Rows

local notation "Π" w:arg => pivots g n (Place.poleOrders (centre D)) w

section FirstOrder

/-! Let two forms differ by a move `b` of weight `w`: `f₀ k = f k + b k * X ^ (w - k) + ⋯`. -/

variable (h : D.IsWeierstrassForm t f z) (h₀ : D.IsWeierstrassForm t f₀ x)
  (hι : D.centre.IsExpansionAlong t ι) {b : ℕ → K}
  (near : ∀ k ∈ Set.Ioc 0 (baseOrder g), k ∈ D.centre.poleOrders →
    StartsWith (ι (f₀ k - f k)) (w - k) (b k))
include h h₀ hι near

omit [PerfectField K] in
/-- The coefficient `b k` of `X ^ (w - k)` in `f₀ k - f k` vanishes unless `k - w` is a pole order:
otherwise no function without other poles starts with a multiple of `X ^ (w - k)`. -/
theorem IsWeierstrassForm.move_eq_zero_of_notMem (order : k ∈ Set.Ioc 0 q) (hk : k ∈ Γ)
    (stays : k ∉ w +ᵥ Γ) : b k = 0 :=
  hι.eq_zero_of_startsWith (sub_mem (h₀.monic k order hk).regular (h.monic k order hk).regular)
    (near k order hk) (by grind [Set.mem_vadd_set, vadd_eq_add])

/-- Let the forms `f₀`, `f` with the coordinates `x`, `z` differ by
`f₀ j = f j + b j * t ^ (w - j) + ⋯` at all members, with `w > 0`. In the equation of `f k` over
`f q`, the differences `x - z` of the coefficients of weight `w` add up to `k * b q - q * b k`.
There is at most one such coefficient; if there is none, this number is zero. -/
theorem IsWeierstrassForm.sum_sub_eq (pos : 0 < w) (k : equationOrders g) (hk : k.1 ∈ Γ) :
    ∑ p with p.weight = w, (x (.coeff k p) - z (.coeff k p)) = k * b q - q * b k := by
  -- Compare the equations of the row `k` in both forms, as equations between Laurent series.
  obtain ⟨base, monic, root⟩ := (h.pairAt k hk).series hι
  obtain ⟨-, -, root₀⟩ := (h₀.pairAt k hk).series hι
  have moved {j} (order : j ∈ Set.Ioc 0 q) (hj : j ∈ Γ) :
      StartsWith (ι (f₀ j) - ι (f j)) (w - j) (b j) := by
    simpa using near j order hj
  exact root.sum_sub_eq base monic (coprime_baseOrder k) root₀ pos
    (moved baseOrder_mem_Ioc h.baseOrder_mem) (moved (Set.Ioo_subset_Ioc_self k.2) hk)

omit [PerfectField K] in
/-- The values of `f₀ w` and `f w` at a mark, which are coordinates of weight `w`, differ by the
constant term `b w` of `f₀ w - f w`. -/
theorem IsWeierstrassForm.value_sub_eq (order : w ∈ Set.Ioc 0 q) (hw : w ∈ Γ) (i) :
    x (.value ⟨w, order⟩ i) - z (.value ⟨w, order⟩ i) = b w := by
  -- The difference has the value `b w` at the centre and no pole, so it is the constant `b w`.
  have value : D.centre ∈ fibre K (f₀ w - f w) (b w) := by
    simpa only [sub_self, zpow_zero, div_one] using hι.startsWith_iff.1 (near w order hw)
  have regular := sub_mem (h₀.monic w order hw).regular (h.monic w order hw).regular
  have constant : f₀ w - f w = algebraMap K L (b w) :=
    Place.eq_algebraMap_of_mem_fibre regular value
  rw [← h.value_eq _ i hw, ← h₀.value_eq _ i hw, ← map_sub, constant, Place.value_algebraMap]

/-- **First-order change of the coordinates.** Take two lists of functions `t ^ (-k) + ⋯` with no
other pole (Weierstrass forms) that differ by `f₀ k = f k + b k * t ^ (w - k) + ⋯`. Let `z` (for
`f`) and `x` (for `f₀`) list the coefficients of their equations and their values at the marked
places. In characteristic zero, an entry `p` of weight `w`, one that scales with `t ^ (-w)`, changes
by `∑ j, p.slope j * b j`, unless it belongs to a gap. -/
theorem IsWeierstrassForm.coord_eq_add [CharZero K] {p} (weight : p.weight = w)
    (hp : p.poleOrder ∈ Γ) : x p = z p + linearCombination ℚ b p.slope := by
  rw [← sub_eq_iff_eq_add']
  obtain ⟨k, r⟩ | ⟨⟨k, order⟩, i⟩ := p
  · -- A row has at most one term of each weight, with the slopes `k` at `q` and `-q` at `k`.
    obtain rfl : r.weight = w := weight
    calc x (.coeff k r) - z (.coeff k r)
        = ∑ r' with r'.weight = r.weight, (x (.coeff k r') - z (.coeff k r')) := by
          rw [r.sum_filter_weight (coprime_baseOrder k)]
      _ = k * b q - q * b k := h.sum_sub_eq h₀ hι near r.weight_pos k hp
      _ = _ := by simp [WeierstrassCoord.slope, Rat.smul_def]
  · -- A value of `f k` has the slope `1` at `k`.
    obtain rfl : k = w := weight
    calc x (.value ⟨k, order⟩ i) - z (.value ⟨k, order⟩ i) = b k :=
          h.value_sub_eq h₀ hι near order hp i
      _ = _ := by simp [WeierstrassCoord.slope]

/-- **A change of the functions that changes no coordinate is zero**, in characteristic zero. Let
two Weierstrass forms differ by `f₀ k = f k + b k * X ^ (w - k) + ⋯`, where `w > 0`. If their
coordinates of weight `w`, those that scale with `t ^ (-w)`, agree, then `b k = 0` for each pole
order `k > 0` at the centre up to `q = baseOrder g`. -/
theorem IsWeierstrassForm.move_eq_zero_of_coord_eq [CharZero K] (pos : 0 < w)
    (same : ∀ p, p.weight = w → p.poleOrder ∈ Γ → x p = z p) (order : k ∈ Set.Ioc 0 q)
    (hk : k ∈ Γ) : b k = 0 := by
  -- The rows give `k * b q = q * b k`.
  have proportional (k) (order : k ∈ Set.Ioc 0 q) (hk : k ∈ Γ) : k * b q = q * b k := by
    obtain rfl | row : k = q ∨ k ∈ equationOrders g := by grind
    · rfl
    rw [← sub_eq_zero, ← h.sum_sub_eq h₀ hι near pos ⟨k, row⟩ hk]
    exact sum_eq_zero fun p hp ↦ sub_eq_zero.2 (same _ (mem_filter.1 hp).2 hk)
  -- So if `b k` is not zero, then neither is any `b l`.
  by_contra ne
  have lt := lt_baseOrder g
  have base : b q ≠ 0 := fun zero ↦ by simpa [zero, ne, lt.ne_zero] using proportional k order hk
  have moves (l) (order : l ∈ Set.Ioc 0 q) (hl : l ∈ Γ) : b l ≠ 0 := fun zero ↦ by
    simpa [zero, base, order.1.ne'] using proportional l order hl
  -- Hence `l - w` is a pole order again. Such steps lead down to zero, the last one from `w`.
  have descent (l) (order : l ∈ Set.Ioc 0 q) (hl : l ∈ Γ) : w ∈ Γ ∧ w ∣ l := by
    induction l using Nat.strong_induction_on with | _ l ih
    obtain ⟨d, hd, rfl⟩ : ∃ d ∈ Γ, w + d = l :=
      by_contra (moves l order hl ∘ h.move_eq_zero_of_notMem h₀ hι near order hl)
    obtain rfl | d_pos := d.eq_zero_or_pos
    · exact ⟨hl, dvd_rfl⟩
    · simpa using ih d (by omega) (by grind) hd
  -- As `w` divides `2 g + 1` and `2 g + 2`, it is one. So the curve is a line and has a mark.
  obtain ⟨line, odd⟩ := descent (2 * g + 1) (by grind) (h.mem_poleOrders le_self_add)
  obtain ⟨-, even⟩ := descent (2 * g + 2) (by grind) (h.mem_poleOrders le_self_add)
  obtain rfl : w = 1 := Nat.dvd_one.1 ((Nat.dvd_add_right odd).1 even)
  have mark : 0 < n := by
    grind [Place.genus_eq_zero_of_one_mem_poleOrders D.deg_centre line, h.genus_eq, h.two_le]
  -- The constant `b 1` changes the value of `f 1` there.
  refine moves 1 ⟨pos, lt.pos⟩ line ?_
  rw [← h.value_sub_eq h₀ hι near ⟨pos, lt.pos⟩ line ⟨0, mark⟩, sub_eq_zero]
  exact same _ rfl line

end FirstOrder

omit [PerfectField K]
variable [CharZero K]

/-- **The pivots determine a Weierstrass form.** In characteristic zero, if the coordinates of two
forms agree at the pivots of all weights (`pivots`), then their functions `f k` agree for all
pole orders `0 < k ≤ q`. -/
theorem IsWeierstrassForm.eq_of_eqOn_pivots (h : D.IsWeierstrassForm t f z)
    (h₀ : D.IsWeierstrassForm t f₀ x) (agree : ∀ w, ∀ p ∈ (Π w), x p = z p) :
    ∀ k ∈ Set.Ioc 0 q, k ∈ Γ → f₀ k = f k := by
  -- Show by induction on `w > 0` that `f₀ k - f k` has order at least `w - k`.
  classical
  obtain ⟨ι, -, hι⟩ := D.centre.exists_isExpansionAlong D.deg_centre h.ord_eq
  suffices near : ∀ w > 0, ∀ k ∈ Set.Ioc 0 q, k ∈ Γ →
      ((w : ℕ) - k : ℤ) ≤ (ι (f₀ k - f k)).orderTop by
    -- Then each coefficient of the series of `f₀ k - f k` is zero.
    intro k order hk
    rw [← sub_eq_zero, ← map_eq_zero ι]
    ext m
    exact le_orderTop_iff.1 (near ((m + k).toNat + 1) (by omega) k order hk) m (by omega)
  refine Nat.le_induction (fun k order hk ↦ ?_) fun w pos near k order hk ↦ ?_
  · exact le_orderTop_mono
      (hι.valuation_lt_exp_iff.1 ((h₀.monic k order hk).valuation_sub_lt (h.monic k order hk)))
  -- The forms differ by the move `b` that lists the leading coefficients.
  let b (k : ℕ) := (ι (f₀ k - f k)).coeff (w - k)
  have start (k) (order : k ∈ Set.Ioc 0 q) (hk : k ∈ Γ) :
      StartsWith (ι (f₀ k - f k)) (w - k) (b k) := ⟨near k order hk, rfl⟩
  -- As `b` vanishes outside `w +ᵥ Γ`, only the slopes at these orders count, the `row` of `p`.
  let row (p : WeierstrassCoord g n) := p.slope.filter (· ∈ w +ᵥ Γ)
  have change {p} (weight : p.weight = w) (hp : p.poleOrder ∈ Γ) :
      x p = z p + linearCombination ℚ b (row p) := by
    rw [Finsupp.linearCombination_filter]
    refine h.coord_eq_add h₀ hι (fun k order hk ↦ ?_) weight hp
    rw [Set.indicator_apply_eq_self.2 (h.move_eq_zero_of_notMem h₀ hι start order hk)]
    exact start k order hk
  -- The change vanishes at the pivots, and their rows span all rows of weight `w`.
  have at_pivots : Submodule.span ℚ (row '' (Π w)) ≤ (linearCombination ℚ b).ker := by
    refine Submodule.span_le.2 (Set.forall_mem_image.2 fun p hp ↦ ?_)
    obtain ⟨weight, pole⟩ := LinearIndepOn.extend_subset _ _ hp
    simpa [agree w p hp] using change weight pole
  have same (p) (weight : p.weight = w) (hp : p.poleOrder ∈ Γ) : x p = z p := by
    have spanned : row p ∈ Submodule.span ℚ (row '' (Π w)) :=
      LinearIndepOn.image_subset_span_image_extend _ _ ⟨p, ⟨weight, hp⟩, rfl⟩
    rw [change weight hp, at_pivots spanned, add_zero]
  -- Hence the move is zero, and the leading terms vanish.
  have zero : b k = 0 := h.move_eq_zero_of_coord_eq h₀ hι start pos same order hk
  exact le_orderTop_mono (startsWith_zero_iff.1 (zero ▸ start k order hk))

section Over

variable (hι : D.centre.IsExpansionAlong t ι)
  (monic : ∀ k ∈ D.centre.poleOrders, ∃ a ∈ D.functionsOver R ι, D.centre.IsMonic t k a)
include hι monic

/-- **Changing a form in one weight.** In characteristic zero, let each pole order `k` be that of a
function `t ^ (-k) + ⋯` with Laurent coefficients and values in `R` (`functionsOver`), and let the
members `f k` of a form be such functions. Let `w > 0` and `b j ∈ R`. Then some form with members
over `R` has, off the gaps, the same coordinates `z p` in the weights below `w`, and
`z p + ∑ j, p.slope j * b j` in the weight `w`, where `j` runs over `w +ᵥ Γ`. -/
theorem IsWeierstrassForm.exists_move (h : D.IsWeierstrassForm t f z)
    (rational : ∀ k ∈ Γ, f k ∈ D.functionsOver R ι) (pos : 0 < w) {b : ℕ → K}
    (mem : ∀ j, b j ∈ R) :
    ∃ (f' : _) (z' : WeierstrassCoord g n → K), D.IsWeierstrassForm t f' z' ∧
      (∀ k ∈ Γ, f' k ∈ D.functionsOver R ι) ∧ ∀ p, p.poleOrder ∈ Γ →
        (p.weight < w → z' p = z p) ∧
        (p.weight = w → z' p = z p + linearCombination ℚ ((w +ᵥ Γ).indicator b) p.slope) := by
  -- Add to `f k` a function `a k = b k * X ^ (w - k) + ⋯` if `k ∈ w +ᵥ Γ`, and zero otherwise.
  have term (k : ℕ) :
      ∃ a ∈ D.functionsOver R ι, StartsWith (ι a) (w - k) ((w +ᵥ Γ).indicator b k) := by
    by_cases translate : k ∈ w +ᵥ Γ
    · rw [Set.indicator_of_mem translate]
      obtain ⟨d, hd, rfl : w + d = k⟩ := translate
      obtain ⟨e, e_mem, monic⟩ := monic d hd
      refine ⟨b (w + d) • e, Subalgebra.smul_mem _ e_mem ⟨_, mem _⟩, ?_⟩
      simpa [algHom_smul] using (hι.isMonic_iff.1 monic).2.smul _
    · exact ⟨0, zero_mem _, by simp, by simp [translate]⟩
  choose a a_mem start using term
  obtain ⟨z', form⟩ := h.exists_isWeierstrassForm_of_isMonic (f := f + a) fun k order hk ↦
    (h.monic k order hk).add (a_mem k).1 (hι.valuation_lt_exp_iff.2 (start k).le_orderTop)
  refine ⟨f + a, z', form, fun k hk ↦ add_mem (rational k hk) (a_mem k),
    fun p hp ↦ ⟨fun lt ↦ ?_, fun weight ↦ ?_⟩⟩
  · -- In a smaller weight this is the move zero.
    have zero (k : ℕ) : StartsWith (ι (a k)) (p.weight - k) 0 :=
      startsWith_zero_iff.2 (start k).le_orderTop
    simpa using h.coord_eq_add (b := 0) form hι (by simp [zero]) rfl hp
  · exact h.coord_eq_add form hι (by simp [start]) weight hp

variable (rat_mem : ∀ r : ℚ, (r : K) ∈ R)
include rat_mem

/-- **The pivots can be prescribed.** Adding lower terms to the members of a Weierstrass form
changes its coordinates of weight `w` linearly. The pivots `Π w` are coordinates whose changes are a
basis for those of weight `w`, like `a₁`, `a₂`, `a₃` for an elliptic curve. Let `R` contain the
rational numbers, and let each pole order `k` be that of a function `t ^ (-k) + ⋯` with Laurent
coefficients and values in `R` (`functionsOver`). Then any values `x p ∈ R` at the pivots `p` are
taken by a form whose members are such functions. -/
theorem IsOfGenus.exists_isWeierstrassForm_eqOn_pivots (h : D.IsOfGenus g)
    (mem : ∀ w, ∀ p ∈ (Π w), x p ∈ R) :
    ∃ (f : _) (z : WeierstrassCoord g n → K), D.IsWeierstrassForm t f z ∧
      (∀ k ∈ Γ, f k ∈ D.functionsOver R ι) ∧ ∀ w, ∀ p ∈ (Π w), z p = x p := by
  classical
  have pivot {w p} (hp : p ∈ (Π w)) : p.weight = w ∧ p.poleOrder ∈ Γ :=
    LinearIndepOn.extend_subset _ _ hp
  -- Reach the weights up to `w` by induction on `w`. All weights lie between `1` and `q ^ 2`.
  suffices ∀ w, ∃ (f : _) (z : WeierstrassCoord g n → K), D.IsWeierstrassForm t f z ∧
      (∀ k ∈ Γ, f k ∈ D.functionsOver R ι) ∧ ∀ v ≤ w, ∀ p ∈ (Π v), z p = x p by
    obtain ⟨f, z, form, rational, eq⟩ := this (q ^ 2)
    exact ⟨f, z, form, rational, fun w p hp ↦ eq w ((pivot hp).1.ge.trans p.weight_le) p hp⟩
  intro w
  induction w with
  | zero =>
    choose! e mem_e monic using monic
    obtain ⟨z, form⟩ := h.exists_isWeierstrassForm_of_isMonic fun k _ ↦ monic k
    exact ⟨e, z, form, mem_e, fun v _ p hp ↦ by grind [p.weight_pos]⟩
  | succ w ih =>
  -- Make a move `b` that changes the pivots of weight `w + 1` by `x - z`.
  obtain ⟨f, z, form, rational, eq⟩ := ih
  obtain ⟨b, b_mem, reaches : ∀ p ∈ (Π (w + 1)),
      linearCombination ℚ b (p.slope.filter (· ∈ (w + 1) +ᵥ Γ)) = x p - z p⟩ :=
    (LinearIndepOn.linearIndepOn_extend _ _).exists_linearCombination_eq rat_mem fun p hp ↦
      sub_mem (mem _ p hp) (form.coord_mem hι (rational q form.baseOrder_mem) p (rational _))
  obtain ⟨f', z', form', rational', move⟩ := form.exists_move hι monic rational w.succ_pos b_mem
  refine ⟨f', z', form', rational', fun v le p hp ↦ ?_⟩
  obtain ⟨weight, pole⟩ := pivot hp
  obtain ⟨lower, moved⟩ := move p pole
  obtain lt | rfl := le.lt_or_eq
  · exact (lower (weight.trans_lt lt)).trans (eq v (by omega) p hp)
  · rw [moved weight, ← Finsupp.linearCombination_filter, reaches p hp, add_sub_cancel]

/-- **Descent to a ring.** Let the coordinates of a Weierstrass form at all pivots lie in such a
ring `R`. Then its members are functions over `R`, because a form over `R` has these values at the
pivots too. -/
theorem IsWeierstrassForm.mem_functionsOver (h : D.IsWeierstrassForm t f z)
    (mem : ∀ w, ∀ p ∈ (Π w), z p ∈ R) (order : k ∈ Set.Ioc 0 q) (hk : k ∈ Γ) :
    f k ∈ D.functionsOver R ι :=
  have ⟨_, _, form, rational, agree⟩ := h.exists_isWeierstrassForm_eqOn_pivots hι monic rat_mem mem
  h.eq_of_eqOn_pivots form agree k order hk ▸ rational k hk

/-- The coordinates of a normal form lie in each subring `R` that contains the rational numbers and
over which there are monic functions of all pole orders. -/
theorem IsNormalForm.coord_mem (h : D.IsNormalForm t x) (p) : x p ∈ R :=
  -- The coordinates at the pivots are zero, so the members of the form are functions over `R`.
  have ⟨f, form⟩ := h.exists_form
  have at_pivots (w) : ∀ p ∈ (Π w), x p ∈ R := fun p hp ↦ h.pivot_eq_zero w p hp ▸ zero_mem R
  have rational {k} : k ∈ Set.Ioc 0 q → k ∈ Γ → f k ∈ D.functionsOver R ι :=
    form.mem_functionsOver hι monic rat_mem at_pivots
  form.coord_mem hι (rational baseOrder_mem_Ioc form.baseOrder_mem) p (rational p.poleOrder_mem)

end Over

/-- **Existence of normal forms** in characteristic zero, if `2 g + n ≥ 2` (`IsOfGenus`), for each
uniformiser `t` at the centre. -/
theorem IsOfGenus.exists_isNormalForm (h : D.IsOfGenus g) (ht : D.centre.ord t = 1) :
    ∃ x : WeierstrassCoord g n → K, D.IsNormalForm t x := by
  -- Prescribe the value zero at the pivots, over the ring `K` of all constants.
  have monic (k) (hk : k ∈ Γ) {ι} :
      ∃ a ∈ D.functionsOver (⊤ : Subring K) ι, D.centre.IsMonic t k a :=
    (Place.exists_isMonic D.deg_centre ht hk).imp
      fun _ monic ↦ ⟨⟨monic.regular, by simp⟩, monic⟩
  obtain ⟨f, z, form, -, zero⟩ := h.exists_isWeierstrassForm_eqOn_pivots (x := 0)
    (Place.isExpansionAlong_expansion D.deg_centre ht) (monic · ·) (by simp) (by simp)
  exact ⟨z, h, ⟨f, form⟩, zero⟩

end Curve.Pointed
