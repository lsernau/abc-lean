import Lib.Projective.Cone.Proportional

/-!
# The Segre embedding

This file proves the basic properties of the Segre embedding of a product of two complex projective
spaces. In homogeneous coordinates it sends `x`, `x'` to the vector of all products `x i * x' j`
(`segreProduct`). It is injective (`proportional_segreProduct_iff`), because the column and the row
through a nonzero entry of this matrix are multiples of the two factors. More generally,
coordinates refine others (`RefinesCoords`) if for each point some of them are not all zero at it
and are everywhere a multiple of these.

The second part bounds affine coordinates. `InChart x j P` says that `x j ≠ 0` and all `x i / x j`
lie in `P`. Each member `T` of a family `𝓑` stands for the monomial `∏ j ∈ T, x j`, and `x` is far
from their common zeros if all variables of one of them are at least `exp (-R) * ‖x‖`
(`IsFarFromZeroLocus`). We show how these conditions behave under Segre products and for
monomials in the coordinates (`IsMonomialIn`), which off these common zeros are conjugate, up to a
scalar, at conjugate points. The file is used for products of theta embeddings, for heights of
points on products and for sums of hyperplane divisors (there over any field).
-/

open Filter Metric Submodule

/-! ### The Segre map -/

/-- The Segre product of two vectors: the vector of all products `x i * x' j`. It gives the
homogeneous coordinates of the image of a pair of points under the Segre embedding. -/
def segreProduct {K κ κ' : Type*} [Mul K] (x : κ → K) (x' : κ' → K) (i : κ × κ') : K :=
  x i.1 * x' i.2

theorem segreProduct_ne_zero {K κ κ' : Type*} [Field K] {x : κ → K} {x' : κ' → K} :
    segreProduct x x' ≠ 0 ↔ x ≠ 0 ∧ x' ≠ 0 := by
  simp [Function.ne_iff, segreProduct]

variable {κ κ' : Type} {x w : κ → ℂ} {x' w' : κ' → ℂ}

theorem segreProduct_comp_swap : segreProduct x x' ∘ .swap = segreProduct x' x :=
  funext fun _ => mul_comm ..

/-- The Segre product of multiples of `w` and `w'` is a multiple of their Segre product. -/
theorem segreProduct_mem_span (mem : x ∈ ℂ ∙ w) (mem' : x' ∈ ℂ ∙ w') :
    segreProduct x x' ∈ ℂ ∙ segreProduct w w' := by
  obtain ⟨⟨s, rfl⟩, s', rfl⟩ := mem_span_singleton.1 mem, mem_span_singleton.1 mem'
  exact mem_span_singleton.2 ⟨s * s', funext fun _ => mul_mul_mul_comm ..⟩

/-- The columns of the Segre product of `x` and `x'` are multiples of `x`. -/
theorem segreProduct_column_mem_span (j : κ') : segreProduct x x' ∘ (·, j) ∈ ℂ ∙ x :=
  mem_span_singleton.2 ⟨x' j, funext fun _ => mul_comm ..⟩

/-- If the coordinates `x ∘ j` lie on the line of `y`, so do those of every multiple of `x`. -/
theorem mapsTo_comp_span {ι : Type} {j : ι → κ} {y : ι → ℂ} (mem : x ∘ j ∈ ℂ ∙ y) :
    Set.MapsTo (fun v : κ → ℂ => v ∘ j) (ℂ ∙ x) (ℂ ∙ y) := fun _ multiple =>
  have ⟨c, eq⟩ := mem_span_singleton.1 multiple
  eq ▸ smul_mem _ c mem

/-- The Segre product commutes with field automorphisms of `ℂ`. -/
theorem comp_segreProduct (σ : ℂ ≃+* ℂ) :
    σ ∘ segreProduct x x' = segreProduct (σ ∘ x) (σ ∘ x') :=
  funext fun _ => map_mul σ _ _

/-- Proportional vectors stay proportional when the same coordinates are selected from both. -/
theorem Proportional.comp {ι κ : Type} {x x' : κ → ℂ} (h : Proportional x x') (i : ι → κ) :
    Proportional (x ∘ i) (x' ∘ i) :=
  h.imp fun _ ⟨ne, eq⟩ => ⟨ne, congrArg (· ∘ i) eq⟩

theorem Proportional.segreProduct (h : Proportional x w) (h' : Proportional x' w') :
    Proportional (segreProduct x x') (segreProduct w w') := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨s', hs', rfl⟩ := h'
  exact ⟨s * s', mul_ne_zero hs hs', funext fun _ => mul_mul_mul_comm ..⟩

/-- The columns and rows of a multiple of the Segre product of `x` and `x'` are multiples of `x` and
of `x'`. -/
theorem column_and_row_mem_span {z : κ × κ' → ℂ} (mem : z ∈ ℂ ∙ segreProduct x x') :
    (∀ j, z ∘ (·, j) ∈ ℂ ∙ x) ∧ ∀ i, z ∘ (i, ·) ∈ ℂ ∙ x' := by
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 mem
  exact ⟨fun j => smul_mem _ c (segreProduct_column_mem_span j),
    fun i => smul_mem _ c (mem_span_singleton.2 ⟨x i, rfl⟩)⟩

/-- Let the matrix `z` be proportional to the Segre product of `x` and `x'`. Then the column and the
row through a nonzero entry of `z` are proportional to `x` and to `x'`. -/
theorem Proportional.column_and_row_of_segreProduct {z : κ × κ' → ℂ}
    (h : Proportional (_root_.segreProduct x x') z) {i j} (ne : z (i, j) ≠ 0) :
    Proportional x (z ∘ (·, j)) ∧ Proportional x' (z ∘ (i, ·)) :=
  have ⟨column, row⟩ := column_and_row_mem_span h.mem_span
  ⟨.of_mem_span (column j) (Function.ne_iff.2 ⟨i, ne⟩),
    .of_mem_span (row i) (Function.ne_iff.2 ⟨j, ne⟩)⟩

/-! ### Coordinates that refine others -/

/-- The homogeneous coordinates `z` on `S` *refine* the coordinates `θ`: for each point some of
them, `z ∘ j`, are a multiple of `θ` on `S` and not zero at this point. So `θ` is locally a
projection of `z`. The example is the matrix `(θ_i ψ_o)`, whose columns are multiples of `θ`. -/
def RefinesCoords {A : Type} (S : Set A) (z : A → κ → ℂ) (θ : A → κ' → ℂ) : Prop :=
  ∀ p ∈ S, ∃ j, z p ∘ j ≠ 0 ∧ ∀ q ∈ S, z q ∘ j ∈ ℂ ∙ θ q

namespace RefinesCoords

variable {A B ι ι' : Type} {S : Set A} {T : Set B} {z : A → ι → ℂ} {θ : A → κ → ℂ}

theorem refl (ne : ∀ p ∈ S, θ p ≠ 0) : RefinesCoords S θ θ :=
  fun p hp => ⟨id, ne p hp, fun _ _ => mem_span_singleton_self _⟩

variable (h : RefinesCoords S z θ)
include h

theorem ne_zero (p) (hp : p ∈ S) : z p ≠ 0 := fun zero => by simpa [zero] using h p hp

theorem comp {f} (maps : T.MapsTo f S) : RefinesCoords T (z ∘ f) (θ ∘ f) :=
  fun _ hp => (h _ (maps hp)).imp fun _ => .imp_right fun multiple _ hq => multiple _ (maps hq)

/-- Refinement is transitive: select coordinates twice. -/
theorem trans {η : A → κ' → ℂ} (h' : RefinesCoords S θ η) : RefinesCoords S z η := fun p hp => by
  -- On `S`, `z ∘ j` is a multiple of `θ` and `θ ∘ j'` of `η`, so `z ∘ j ∘ j'` is a multiple of `η`.
  obtain ⟨⟨j, ne, multiple⟩, j', ne', multiple'⟩ := h p hp, h' p hp
  refine ⟨j ∘ j', ?_, fun q hq => mapsTo_comp_span (multiple' q hq) (multiple q hq)⟩
  -- At `p` the first factor is not zero, as `z p ∘ j ≠ 0`, and `θ p ∘ j' ≠ 0`.
  have same : Proportional (θ p) (z p ∘ j) := .of_mem_span (multiple p hp) ne
  exact (same.comp j').ne_zero ne'

/-- On a product of sets, Segre products of refinements are refinements. -/
theorem prod {z' : B → ι' → ℂ} {θ' : B → κ' → ℂ} (h' : RefinesCoords T z' θ') :
    RefinesCoords (S ×ˢ T) (fun p => segreProduct (z p.1) (z' p.2))
      fun p => segreProduct (θ p.1) (θ' p.2) := fun p hp => by
  obtain ⟨⟨j, ne, multiple⟩, j', ne', multiple'⟩ := h _ hp.1, h' _ hp.2
  exact ⟨Prod.map j j', segreProduct_ne_zero.2 ⟨ne, ne'⟩,
    fun q hq => segreProduct_mem_span (multiple _ hq.1) (multiple' _ hq.2)⟩

omit h in
/-- The products `z ⊗ ψ` refine `z`, if they have no common zero. -/
theorem segreProduct {ψ : A → ι' → ℂ} (ne : ∀ p ∈ S, segreProduct (z p) (ψ p) ≠ 0) :
    RefinesCoords S (fun p => segreProduct (z p) (ψ p)) z := fun p hp =>
  have ⟨c, ne⟩ := Function.ne_iff.1 (ne p hp)
  ⟨(·, c.2), Function.ne_iff.2 ⟨c.1, ne⟩, fun _ _ => segreProduct_column_mem_span c.2⟩

end RefinesCoords

/-! ### Injectivity -/

/-- **The Segre map is well defined and injective**, also on a part `c` of the entries that holds
the column and the row through a nonzero entry. -/
theorem proportional_segreProduct_comp_iff {ν : Type} {c : ν → κ × κ'} {i j} (hi : x i ≠ 0)
    (hj : x' j ≠ 0) (column : ∀ l, (l, j) ∈ Set.range c) (row : ∀ l, (i, l) ∈ Set.range c) :
    Proportional (segreProduct x x' ∘ c) (segreProduct w w' ∘ c) ↔
      Proportional x w ∧ Proportional x' w' := by
  refine ⟨fun ⟨s, hs, eq⟩ => ?_, fun h => (h.1.segreProduct h.2).comp c⟩
  have entry : ∀ a ∈ Set.range c, w a.1 * w' a.2 = s * (x a.1 * x' a.2) :=
    Set.forall_mem_range.2 (congrFun eq)
  obtain ⟨left, right⟩ : w i ≠ 0 ∧ w' j ≠ 0 := by simp [← mul_ne_zero_iff, entry _ (row j), *]
  -- The column and the row give the same affine coordinates.
  exact ⟨.of_div_eq left fun l => by grind [entry _ (column l), entry _ (column i)],
    .of_div_eq right fun l => by grind [entry _ (row l), entry _ (row j)]⟩

/-- For nonzero `x` and `x'`, two Segre products are proportional if and only if their first factors
are and their second factors are. -/
theorem proportional_segreProduct_iff (hx : x ≠ 0) (hx' : x' ≠ 0) :
    Proportional (segreProduct x x') (segreProduct w w') ↔
      Proportional x w ∧ Proportional x' w' := by
  obtain ⟨⟨i, hi⟩, j, hj⟩ := Function.ne_iff.1 hx, Function.ne_iff.1 hx'
  exact proportional_segreProduct_comp_iff (c := id) hi hj (by simp) (by simp)

/-! ### Bounded affine coordinates and the distance from the zeros of monomials -/

variable {P : Set ℂ} {j : κ} {j' : κ'} {R : ℝ}

/-- The affine coordinates of `x` in the chart `j` have absolute value at most `R` if and only if
`x j ≠ 0` and `‖x‖ ≤ R * ‖x j‖`. -/
theorem inChart_closedBall [Fintype κ] : InChart x j (closedBall 0 R) ↔ x j ≠ 0 ∧ ‖x‖ ≤ R * ‖x j‖ :=
  have : Nonempty κ := ⟨j⟩
  and_congr_right fun ne => by simp [pi_norm_le_iff_of_nonempty, div_le_iff₀, ne]

namespace InChart

theorem of_proportional (h : InChart x j P) (same : Proportional x w) : InChart w j P :=
  ⟨same.apply_ne_zero h.1, by simpa only [same.div_eq] using h.2⟩

/-- If a multiple of `w` lies in a chart, so does `w`, with the same affine coordinates. -/
theorem of_mem_span (h : InChart x j P) (mem : x ∈ ℂ ∙ w) : InChart w j P :=
  h.of_proportional (.symm (.of_mem_span mem (Function.ne_iff.2 ⟨j, h.1⟩)))

/-- If the affine coordinates of a Segre product in the chart `(j, j')` lie in `P`, then so do those
of the factors in the charts `j` and `j'`. -/
theorem of_segreProduct (h : InChart (segreProduct x x') (j, j') P) :
    InChart x j P ∧ InChart x' j' P :=
  have ⟨left, right⟩ : x j ≠ 0 ∧ x' j' ≠ 0 := mul_ne_zero_iff.1 h.1
  ⟨⟨left, fun i => by simpa [segreProduct, mul_div_mul_right, right] using h.2 (i, j')⟩,
    right, fun i => by simpa [segreProduct, mul_div_mul_left, left] using h.2 (j, i)⟩

/-- A bound `exp R` for the affine coordinates is at least one, since one of them equals one. -/
theorem nonneg (h : InChart x j (closedBall 0 R.exp)) : 0 ≤ R := by simpa [h.1] using h.2 j

end InChart

/-- The point `x` is far from the common zeros of the monomials `∏ j ∈ T, x j` with `T ∈ 𝓑`: for one
of them, each variable is nonzero at `x` and at least `exp (-R) * ‖x‖` in absolute value. -/
abbrev IsFarFromZeroLocus (𝓑 : Set (Finset κ)) (x : κ → ℂ) (R : ℝ) : Prop :=
  IsOffZeroLocus 𝓑 x (closedBall 0 R.exp)

variable {𝓑 : Set (Finset κ)} {𝓑' : Set (Finset κ')}

/-- If a multiple of `w` is off the zero locus, so is `w`, with the same affine coordinates. -/
theorem IsOffZeroLocus.of_mem_span (off : IsOffZeroLocus 𝓑 x P) (mem : x ∈ ℂ ∙ w) :
    IsOffZeroLocus 𝓑 w P :=
  off.imp fun _ => .imp_right fun charts j hj => (charts j hj).of_mem_span mem

section Product

variable (ne : ∀ T ∈ 𝓑, T.Nonempty) (ne' : ∀ T ∈ 𝓑', T.Nonempty)
include ne ne'

/-- Let `𝓑` and `𝓑'` be families of nonconstant monomials. If a matrix is off the zero locus of the
monomials `T ×ˢ T'` with `T ∈ 𝓑` and `T' ∈ 𝓑'`, with affine coordinates in `P`, then some column
and some row are off the zero loci of `𝓑` and `𝓑'`, with the same `P`. -/
theorem IsOffZeroLocus.exists_column_and_row {z : κ × κ' → ℂ}
    (off : IsOffZeroLocus (Set.image2 (· ×ˢ ·) 𝓑 𝓑') z P) :
    ∃ i j, IsOffZeroLocus 𝓑 (z ∘ (·, j)) P ∧ IsOffZeroLocus 𝓑' (z ∘ (i, ·)) P := by
  obtain ⟨_, ⟨T, hT, T', hT', rfl⟩, charts⟩ := off
  obtain ⟨⟨i, hi⟩, j, hj⟩ := ne T hT, ne' T' hT'
  -- Take any `i ∈ T` and `j ∈ T'`. The ratios within a column or row are ratios of the matrix, so
  -- the chart `(a, j)` of `z` restricts to the chart `a` of the column `j`, and likewise for rows.
  exact ⟨i, j, ⟨T, hT, fun a ha => (charts (a, j) (by grind)).imp_right (· ⟨·, j⟩)⟩,
    T', hT', fun b hb => (charts (i, b) (by grind)).imp_right (· ⟨i, ·⟩)⟩

/-- So the factors of a Segre product that is off the zero locus of the `T ×ˢ T'` are off the zero
loci of `𝓑` and `𝓑'`, with the same `P`. -/
theorem IsOffZeroLocus.of_segreProduct
    (off : IsOffZeroLocus (Set.image2 (· ×ˢ ·) 𝓑 𝓑') (segreProduct x x') P) :
    IsOffZeroLocus 𝓑 x P ∧ IsOffZeroLocus 𝓑' x' P :=
  have ⟨i, j, left, right⟩ := off.exists_column_and_row ne ne'
  have ⟨column, row⟩ := column_and_row_mem_span (mem_span_singleton_self (segreProduct x x'))
  ⟨left.of_mem_span (column j), right.of_mem_span (row i)⟩

end Product

/-- If a monomial `T ∈ 𝓑` is nonzero at `x` and a monomial `T' ∈ 𝓑'` is nonzero at `x'`, then one of
the monomials `T ×ˢ T'` is nonzero at their Segre product. -/
theorem IsOffZeroLocus.segreProduct (off : IsOffZeroLocus 𝓑 x) (off' : IsOffZeroLocus 𝓑' x') :
    IsOffZeroLocus (Set.image2 (· ×ˢ ·) 𝓑 𝓑') (segreProduct x x') := by
  obtain ⟨⟨T, hT, ne⟩, T', hT', ne'⟩ := off, off'
  exact ⟨_, ⟨T, hT, T', hT', rfl⟩, by simp_all [_root_.segreProduct]⟩

/-- Let a monomial `∏ j ∈ T, x j` with `T ∈ 𝓑` be nonzero at `x`. Then for some `R` all points `w`
near `x` are far from the common zeros of these monomials: for one of them, each variable is nonzero
and at least `exp (-R) * ‖w‖` in absolute value. -/
theorem IsOffZeroLocus.exists_eventually_isFarFromZeroLocus [Finite κ]
    (off : IsOffZeroLocus 𝓑 x) : ∃ R, ∀ᶠ w in nhds x, IsFarFromZeroLocus 𝓑 w R := by
  -- For large `R` the inequalities hold strictly at `x`, so they hold near `x`.
  obtain ⟨T, hT, ne⟩ := off
  have := Fintype.ofFinite κ
  have large : ∀ᶠ R : ℝ in atTop, ∀ j ∈ T, ‖x‖ < R.exp * ‖x j‖ := T.eventually_all.2 fun j hj =>
    (Real.tendsto_exp_atTop.atTop_mul_const (by simpa using ne j hj)).eventually_gt_atTop _
  obtain ⟨R, lt⟩ := large.exists
  have near : ∀ᶠ w in nhds x, ∀ j ∈ T, ‖w‖ < R.exp * ‖w j‖ := T.eventually_all.2 fun j hj =>
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (lt j hj)
  -- A strict inequality also gives `w j ≠ 0`.
  exact ⟨R, near.mono fun w lt => ⟨T, hT, by grind [inChart_closedBall, norm_nonneg, norm_zero]⟩⟩

/-! ### Monomials in the coordinates of a model -/

section Monomial

variable {A A' J S : Type} (L : Type) [Fintype L] (z : A → J → ℂ) (π : J → S) (θ : A → κ → ℂ)

variable (𝓑) in
/-- The functions `z`, sorted into classes by `π`, are monomials in the coordinates `θ`, and no
class vanishes off the common zeros of `𝓑`. Precisely, for each `B ∈ 𝓑` they are, up to a common
factor, monomials of degree `#L`, and each class has one whose variables lie in `B`. The factor `a`
multiplies the `z x c`; it depends on `x` and is zero where all these monomials vanish and `z x`
does not. -/
def IsMonomialIn : Prop := ∀ B ∈ 𝓑, ∃ f : J → L → κ,
  (∀ x, ∃ a, ∀ c, a * z x c = ∏ l, θ x (f c l)) ∧ ∀ s, ∃ c, π c = s ∧ ∀ l, f c l ∈ B

namespace IsMonomialIn

variable {L z π θ} (h : IsMonomialIn 𝓑 L z π θ)
include h

/-- **Each class has a largest coordinate.** Let the functions `z`, sorted into classes by `π`, be
monomials of degree `#L` in the coordinates `θ`. Let `θ x` be off the
common zeros of `𝓑` with affine coordinates in `P`, and let products of `#L` members of `P` lie in
`P'`. Then each class `s` contains an index `c` such that `z x c ≠ 0` and all ratios
`z x i / z x c` lie in `P'`. If `P = P'` is a valuation ring, `z x c` is a largest of all the
`z x i`; if `P` and `P'` are discs about zero, it is a largest one up to a bounded factor. -/
theorem exists_inChart {x} {P P' : Set ℂ} (off : IsOffZeroLocus 𝓑 (θ x) P)
    (prod_mem : ∀ t : L → ℂ, (∀ l, t l ∈ P) → ∏ l, t l ∈ P') (s) :
    ∃ c, π c = s ∧ InChart (z x) c P' := by
  -- Up to a factor the `z x c` are monomials. Take the member of the class with variables in
  -- `B`.
  obtain ⟨B, hB, charts⟩ := off
  obtain ⟨f, monomial, classes⟩ := h B hB
  obtain ⟨c, class_eq : π c = s, mem : ∀ l, f c l ∈ B⟩ := classes s
  -- The ratio of another monomial to this one is a product of `#L` affine coordinates.
  have chart : InChart (fun i => ∏ l, θ x (f i l)) c P' :=
    ⟨Finset.prod_ne_zero_iff.2 fun l _ => (charts _ (mem l)).1,
      fun i => by simpa using prod_mem _ fun l => (charts _ (mem l)).2 (f i l)⟩
  exact ⟨c, class_eq, chart.of_mem_span (mem_span_singleton.2 ((monomial x).imp fun _ => funext))⟩

/-- Where the variables of `B ∈ 𝓑` do not vanish, `z` is proportional to a vector of monomials. -/
theorem exists_proportional [Nonempty S] {B} (hB : B ∈ 𝓑) : ∃ f : J → L → κ,
    ∀ y, (∀ i ∈ B, θ y i ≠ 0) → Proportional (z y) fun c => ∏ l, θ y (f c l) := by
  obtain ⟨f, monomial, classes⟩ := h B hB
  refine ⟨f, fun y ne => ?_⟩
  obtain ⟨a, eq : ∀ c, a * z y c = ∏ l, θ y (f c l)⟩ := monomial y
  -- The factor `a` is not zero, as one monomial has all its variables in `B`.
  obtain ⟨c, -, mem : ∀ l, f c l ∈ B⟩ := classes (Classical.arbitrary S)
  have product : a * z y c ≠ 0 := by simp_all [Finset.prod_ne_zero_iff]
  exact ⟨a, left_ne_zero_of_mul product, (funext eq).symm⟩

/-- Let the functions `z` be monomials in the coordinates `θ`, and let `θ x` lie off the common
zeros of `𝓑`. An automorphism of `ℂ` that takes `θ x` to a multiple of `θ x'` takes `z x` to a
multiple of `z x'`. -/
theorem proportional_comp [Nonempty S] {σ : ℂ ≃+* ℂ} {x x'} (off : IsOffZeroLocus 𝓑 (θ x))
    (conjugate : Proportional (σ ∘ θ x) (θ x')) : Proportional (σ ∘ z x) (z x') := by
  obtain ⟨⟨B, hB, ne⟩, t, t_ne, θ_eq⟩ := off, conjugate
  -- Where the variables of `B` do not vanish, `z` is a multiple of a vector `m` of monomials.
  obtain ⟨f, multiple⟩ := h.exists_proportional hB
  let m (y c) := ∏ l, θ y (f c l)
  -- The monomials at `x` and `x'` are conjugate up to `t ^ #L`.
  have monomials : Proportional (σ ∘ m x) (m x') :=
    ⟨_, pow_ne_zero (Fintype.card L) t_ne, by simp [funext_iff, m, θ_eq, Finset.prod_mul_distrib]⟩
  exact ((multiple x (by simpa using ne)).map σ).trans
    (monomials.trans (multiple x' (by simp_all)).symm)

variable (g : A' → A) (θ' : A' → κ' → ℂ)
  (ne : ∀ B ∈ 𝓑', B.Nonempty)
include ne

/-- Let `z` be monomials in `θ` for the family `𝓑` (`IsMonomialIn`), and let the members of `𝓑'` be
nonempty. Pull `z` and `θ` back along `g`. Then `z ∘ g` are monomials in the Segre product of
`θ ∘ g` with any coordinates `θ'`, for the family of the `B ×ˢ B'`, `B ∈ 𝓑`, `B' ∈ 𝓑'`. -/
theorem segreProduct_left : IsMonomialIn (Set.image2 (· ×ˢ ·) 𝓑 𝓑') L (z ∘ g) π
    fun x => segreProduct (θ (g x)) (θ' x) := by
  rintro _ ⟨B, hB, B', hB', rfl⟩
  obtain ⟨⟨f, eq, classes⟩, j, hj⟩ := h B hB, ne B' hB'
  -- Fix `j ∈ B'` and replace each variable `θ_i` by `θ_i θ'_j`. As `(i, j) ∈ B ×ˢ B'` for `i ∈ B`,
  -- the condition on classes remains. All monomials gain the factor `θ'_j ^ #L`.
  refine ⟨fun c l => (f c l, j), fun x => ?_, by simpa [hj]⟩
  obtain ⟨a, eq⟩ := eq (g x)
  use θ' x j ^ Fintype.card L * a
  intro c
  calc _ = (∏ l, θ (g x) (f c l)) * θ' x j ^ Fintype.card L := by grind
    _ = ∏ l, θ (g x) (f c l) * θ' x j := by simp [Finset.prod_mul_distrib]

theorem segreProduct_right : IsMonomialIn (Set.image2 (· ×ˢ ·) 𝓑' 𝓑) L (z ∘ g) π
    fun x => segreProduct (θ' x) (θ (g x)) := by
  -- Exchange the factors.
  rintro _ ⟨B', hB', B, hB, rfl⟩
  obtain ⟨f, eq, classes⟩ := h.segreProduct_left g θ' ne _ ⟨B, hB, B', hB', rfl⟩
  exact ⟨fun c l => (f c l).swap, by simpa [segreProduct, mul_comm] using eq,
    by simpa [and_comm] using classes⟩

end IsMonomialIn

end Monomial
