import Lib.Optimal.ArithmeticQuotient.Hermitian
import Lib.Hermitian.SliceConjugation.Graph

/-!
# Points isolated by a subalgebra

The step "Large orbits" bounds the degrees of certain points by counting their conjugates. This file
has the count: few points of a Hermitian symmetric domain are determined by a rational subalgebra of
bounded denominator. Let `D` be a datum (`HermitianDatum`): a Lie algebra `𝔤` on `ℤⁿ` with a domain
`X ⊆ 𝔤_ℝ`. A point `x` is the generator of the rotations about it (for `𝔰𝔩₂`, minus half the
complex structure of `τ`), and `stabilizer x` consists of the rational elements that commute with
it. A rational subalgebra `R` is *normalised at* `x` if `[x, R_ℝ] ⊆ R_ℝ`, and `den R` is the
denominator of the Killing-orthogonal projection onto it.
If `R` is normalised at `x`, it *isolates* `x` in the directions of a rational subspace
`F` when `N(R) ∩ F` commutes with `x`, for `N(R)` its normaliser; then it is normalised at no
other point of `X ∩ (x + F_ℝ)`. Bounds are terms of a sequence with `σ s ^ σ.dim s ≤ σ (s + 1)`
(`GrowthScale`), and *small* means a fixed number of steps above the data.

Main result (`encard_isIsolatedBySubalgebra_le`): a Siegel set has few points in `y + F_ℝ` that are
isolated with small denominator, since there `R` has small generators. The case `F = 𝔤` covers
special points, and `F = 0 × 𝔤'` a point determined by `y` through a subalgebra of `𝔤 × 𝔤'`
(`IsIsolatedInFiber`). `IsTorusAt.isIsolatedInFiber` builds the subalgebra used in the induction of
`New.Period.Main`, and `den_pairAlgebra_le` bounds its denominator.
-/

open Matrix

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {U V R F : Submodule ℚ (Fin n → ℚ)} {x y : Fin n → ℝ}
  {σ : GrowthScale} {s B : ℕ}

/-- If `U` and `V` are spanned by integral vectors with entries at most `B`, then so is the space
`pairAlgebra U V` of the pairs `(a, b)` with `a - b ∈ U` and `b ∈ V`. This bounds the subalgebra
at the end of the file. -/
theorem spanSizeLE_pairAlgebra (hU : U.SpanSizeLE B) (hV : V.SpanSizeLE B) :
    (pairAlgebra U V).SpanSizeLE B := by
  -- It is spanned by the pairs `(u, 0)` and `(v, v)`.
  refine .sup (hU.map_of_forall _ fun a ha ↦ ⟨Fin.append a 0, ?_⟩)
    (hV.map_of_forall _ fun a ha ↦ ⟨Fin.append a a, ?_⟩)
  all_goals
    simp [graphMatrix_mulVec, Fin.comp_append, Fin.forall_fin_add, ha, -Fin.natAdd_eq_addNat]

/-! ### Isolated points -/

variable (D R F) in
/-- The rational subalgebra `R` pins down the point `x` of the domain `X ⊆ 𝔤_ℝ` within the affine
space `x + F_ℝ`. Precisely, `[x, R_ℝ] ⊆ R_ℝ`, and the elements of `F` that normalise `R` commute
with `x`. Then no other `y ∈ X ∩ (x + F_ℝ)` has `[y, R_ℝ] ⊆ R_ℝ` (`eq_of_sub_mem`), so counting the
`R` counts such points. Example: a special (CM) point, `F = 𝔤_ℚ`, and `R` a rational torus with
`x ∈ R_ℝ`. -/
structure IsIsolatedBySubalgebra (x : Fin n → ℝ) : Prop extends D.IsNormalisedSubalgebra R x where
  /-- The elements of `F` that normalise `R` commute with `x`. -/
  le_stabilizer : R.normalizer ⊓ F ≤ D.stabilizer x

/-- Let `R` isolate `x` in the directions `F`, and let `R` be normalised at `y` too. If
`y - x ∈ F_ℝ`, then `y = x`. -/
theorem IsIsolatedBySubalgebra.eq_of_sub_mem (hx : D.IsIsolatedBySubalgebra R F x)
    (hy : D.IsNormalisedSubalgebra R y) (mem : y - x ∈ F.realSpan) : y = x := by
  -- Both points normalise `R`, so `y` lies on the slice of `N(R) ∩ F`, which is a point.
  have normal : y - x ∈ R.normalizer.realSpan :=
    sub_mem hy.mem_realSpan_normalizer hx.mem_realSpan_normalizer
  exact eq_of_mem_slice_of_le_stabilizer hx.mem hx.le_stabilizer
    ⟨hy.mem, Submodule.piBaseChange_inf.ge ⟨normal, mem⟩⟩

variable (D F y) in
/-- **Counting.** A Siegel set contains few points of `y + F_ℝ` that a rational subalgebra of
bounded denominator determines. Put `b = σ s`, and consider the points `x ∈ y + F_ℝ` of the Siegel
set with constant `b` (`siegelSet`, like a union of classical Siegel sets at several cusps) for
which some subalgebra `R` has `[x, R_ℝ] ⊆ R_ℝ`, a Killing-orthogonal
projection of denominator at most `b`, and a normaliser whose elements in `F` commute with `x`.
They number at most `σ (s + 34)`. Here `σ` and `σ.dim ≥ n` are increasing sequences with
`σ s ^ σ.dim s ≤ σ (s + 1)`, so `σ (s + 34)` allows raising `b` to such a power `34` times. -/
theorem encard_isIsolatedBySubalgebra_le (dim_le : n ≤ σ.dim s) :
    {x ∈ D.siegelSet 1 (σ s) | x - y ∈ F.realSpan ∧
      ∃ R, D.IsIsolatedBySubalgebra R F x ∧ D.den R ≤ σ s}.encard ≤ σ (s + 34) := by
  -- The subalgebra `R x` is spanned by small vectors, and it determines `x`.
  choose! R isolated den using
    fun x (hx : ∃ R, D.IsIsolatedBySubalgebra R F x ∧ D.den R ≤ σ s) => hx
  have few : {U : Submodule ℚ (Fin n → ℚ) | U.SpanSizeLE (σ (s + 30))}.encard ≤ σ (s + 34) :=
    Submodule.encard_spanSizeLE_le (by small)
  refine (Set.encard_le_encard_of_injOn (f := R) ?spanned ?injective).trans few
  case spanned =>
    exact fun x ⟨reduced, _, hx⟩ =>
      (isolated x hx).spanSizeLE_of_mem_siegelSet_one dim_le reduced (den x hx)
  case injective =>
    rintro x' ⟨-, mem', hx'⟩ x ⟨-, mem, hx⟩ (eq : R x' = R x)
    have difference : x' - x ∈ F.realSpan := by simpa using sub_mem mem' mem
    exact (isolated x hx).eq_of_sub_mem (eq ▸ (isolated x' hx').toIsNormalisedSubalgebra) difference

/-- Special points of bounded size are among the points counted. Let the dimension and structure
constants of `𝔤` be at most `σ.dim s`. Let `x` have norm at most `σ s` and lie in the real span of a
rational torus with integral generators of entries at most `σ s` (`IsSmallWithSpecialBasePoint`, for
the datum with base point `x`). Then a subalgebra of denominator at most `σ (s + 10)` isolates `x`
in all directions. -/
theorem IsSmallWithSpecialBasePoint.isIsolatedBySubalgebra_top {hx : x ∈ D.domain}
    (pointed : (D.recenter x hx).IsSmallWithSpecialBasePoint (σ s))
    (size : D.toLieLattice.SizeLE (σ.dim s)) :
    ∃ R, D.IsIsolatedBySubalgebra R ⊤ x ∧ D.den R ≤ σ (s + 10) := by
  obtain ⟨U, small, commutative : U ≤ U.centralizer, mem : x ∈ U.realSpan⟩ := pointed.exists_torus
  have stable : D.IsNormalisedSubalgebra U x := isNormalisedSubalgebra_of_mem_realSpan hx
    (commutative.trans Submodule.centralizer_le_normalizer) mem
  -- The normaliser of the torus is its centraliser, which commutes with `x`.
  have central : U.normalizer = U.centralizer :=
    stable.normalizer_eq_sup_centralizer.trans (sup_of_le_right commutative)
  refine ⟨U, ⟨stable, ?_⟩, D.den_le_of_spanSizeLE size small⟩
  exact inf_le_of_left_le (central.trans_le (centralizer_le_stabilizer mem))

/-! ### Points isolated in a fibre -/

variable (n) in
/-- The second factor `0 × ℚ ^ n'` of `ℚ ^ n × ℚ ^ n'`. In a product of two domains it gives the
directions of the fibres of the first projection. -/
def sndFactor (n' : ℕ) : Submodule ℚ (Fin (n + n') → ℚ) :=
  ((1 : Matrix _ _ ℚ).submatrix (Fin.castAdd n' (n := n)) id).mulVecLin.ker

/-- A vector over `K` lies in the `K`-span of the second factor if and only if its first `n` entries
vanish. -/
theorem mem_piBaseChange_sndFactor {n' : ℕ} {K : Type} [CommRing K] [Algebra ℚ K]
    {p : Fin (n + n') → K} :
    p ∈ (sndFactor n n').piBaseChange K ↔ p ∘ Fin.castAdd n' = 0 := by
  simp [sndFactor, Submodule.piBaseChange_ker, ← submatrix_map, one_submatrix_mulVec]

section Graph

variable {n' : ℕ} {D' : HermitianDatum n'} {x : Fin n' → ℝ} {R : Submodule ℚ (Fin (n + n') → ℚ)}

variable (D D' R) in
/-- The subalgebra `R` of `𝔤 × 𝔤'` isolates the point `(y, x)` of `X × X'` in the directions
`0 × 𝔤'`, and thus determines `x` from `y`. The example is the graph of a morphism `α`, with
`x = α y`. -/
abbrev IsIsolatedInFiber (y : Fin n → ℝ) (x : Fin n' → ℝ) : Prop :=
  (D.prod D').IsIsolatedBySubalgebra R (sndFactor n n') (Fin.append y x)

/-- Let `n + n' ≤ σ.dim s`. Over a point `y` of the Siegel set of `X`, at most `σ (s + 34)` points
of the Siegel set of `X'` are isolated in the fibre with denominator at most `σ s`. -/
theorem encard_isIsolatedInFiber_le (dim_le : n + n' ≤ σ.dim s)
    (reduced : y ∈ D.siegelSet 1 (σ s)) :
    {x ∈ D'.siegelSet 1 (σ s) |
      ∃ R, D.IsIsolatedInFiber D' R y x ∧ (D.prod D').den R ≤ σ s}.encard ≤ σ (s + 34) := by
  -- The map `x ↦ (y, x)` is injective, with values in the set `Z` of isolated points of `X × X'`.
  let F := sndFactor n n'
  let Z := {z ∈ (D.prod D').siegelSet 1 (σ s) | z - Fin.append y 0 ∈ F.realSpan ∧
    ∃ R, (D.prod D').IsIsolatedBySubalgebra R F z ∧ (D.prod D').den R ≤ σ s}
  have few : Z.encard ≤ σ (s + 34) := encard_isIsolatedBySubalgebra_le _ F _ dim_le
  refine (Set.encard_le_encard_of_injOn (f := Fin.append y) ?_ ?_).trans few
  · exact fun x ⟨reduced', isolated⟩ => ⟨append_mem_siegelSet_one reduced reduced',
      mem_piBaseChange_sndFactor.2 (funext (by simp)), isolated⟩
  · simp [Set.InjOn, Fin.append_inj]

/-- Let the subalgebra `R` of `𝔤 × 𝔤'` be normalised at `(y, x)`. It isolates `(y, x)` in its fibre
if each `m` such that `(0, m)` normalises `R` commutes with `x`. -/
theorem IsNormalisedSubalgebra.isIsolatedInFiber
    (hR : (D.prod D').IsNormalisedSubalgebra R (Fin.append y x))
    (alone : ∀ m, Fin.append 0 m ∈ R.normalizer → m ∈ D'.stabilizer x) :
    D.IsIsolatedInFiber D' R y x := by
  -- Let `(a, m)` normalise `R` and lie in the second factor, so `a = 0`.
  refine ⟨hR, Fin.forall_append.2 fun a m ⟨normal, in_factor⟩ => ?_⟩
  obtain rfl : a = 0 := by
    simpa [sndFactor, one_submatrix_mulVec, Function.comp_def] using in_factor
  -- Then `[(y, x), (0, m)] = (0, [x, m])` vanishes.
  have commutes : ⁅x, (↑) ∘ m⁆ = 0 := mem_stabilizer_iff.1 (alone m normal)
  simp [mem_stabilizer_iff, Fin.comp_append, LieLattice.append_lie_append,
    Fin.append_eq_zero_iff, commutes]

end Graph

/-- A subalgebra of `𝔤 × 𝔤` determines from `y` a fixed point `x` of a torus in a weakly special
subdomain through `y`. Precisely, let the rational subalgebra `U` be normalised at `y`, and
let `x ∈ X ∩ (y + U_ℝ)` (`slice`) commute with a commutative subalgebra `C` (`IsTorusAt`) of
semisimple elements that is its own centraliser in `U` (`IsCartanIn`). The pairs `(a, b)` with
`a - b ∈ U` and `b` normalising `U` and centralising `C` (`pairAlgebra`) form a subalgebra that
isolates `(y, x)` in the directions `0 × 𝔤` (`IsIsolatedInFiber`).

For example, let `X = X₁ × X₂` and `U = 𝔤₂`, and move `y = (y₁, y₂)` to `x = (y₁, x₂)` for a CM
point `x₂` with maximal torus `C`. The pairs are those with `a₁ = b₁` and `b₂ ∈ C`, and they relate
each `(z₁, z₂)` to `(z₁, x₂)`. -/
theorem IsTorusAt.isIsolatedInFiber {C} (torus : D.IsTorusAt C x)
    (hU : D.IsNormalisedSubalgebra U y) (hx : x ∈ D.slice U y) (maximal : D.IsCartanIn U C) :
    D.IsIsolatedInFiber D (pairAlgebra U (U.normalizer ⊓ C.centralizer)) y x := by
  let V := U.normalizer ⊓ C.centralizer
  -- The point `x` normalises `U` and commutes with `C`.
  have mem : x ∈ V.realSpan := Submodule.piBaseChange_inf.ge
    ⟨(hU.of_mem_slice hx).mem_realSpan_normalizer, le_stabilizer_iff.1 torus.le_stabilizer⟩
  have stable : (D.prod D).IsNormalisedSubalgebra (pairAlgebra U V) (Fin.append y x) :=
    hU.pairAlgebra hx (Submodule.isSubalgebra_normalizer.inf Submodule.isSubalgebra_centralizer)
      inf_le_left mem
  -- Let `(0, m)` normalise the pairs. For `v ∈ V` its bracket `(0, [m, v])` with `(v, v)` is a
  -- pair, so `[m, v]` lies in `U` and centralises `C`, so lies in `C`.
  refine stable.isIsolatedInFiber fun m hm ↦ ?_
  have into : m ∈ V.transporter C := fun v hv ↦ by
    obtain ⟨in_U, -, commutes⟩ : ⁅m, v⁆ ∈ U ∧ ⁅m, v⁆ ∈ V := by
      simpa [LieLattice.append_lie_append, append_mem_pairAlgebra, -lie_skew] using
        hm (Fin.append v v) (append_mem_pairAlgebra.2 ⟨by simp, hv⟩)
    exact maximal.inf_centralizer.le ⟨in_U, commutes⟩
  -- Thus `m` is the sum of an element of `C` and one that commutes with `x`.
  exact sup_le torus.le_stabilizer le_rfl
    (torus.isNormalisedSubalgebra.transporter_le_sup_stabilizer mem into)

/-- The subalgebra of `IsTorusAt.isIsolatedInFiber` is small if `U` and `C` are. If integral
generators of `U` and `C` have entries `≤ σ s`, and the dimension and structure constants of `𝔤`
are `≤ σ.dim s`, its denominator is `≤ σ (s + 40)`. -/
theorem den_pairAlgebra_le {C : Submodule ℚ (Fin n → ℚ)}
    (size : D.toLieLattice.SizeLE (σ.dim s)) (small : U.SpanSizeLE (σ s))
    (C_small : C.SpanSizeLE (σ s)) :
    (D.prod D).den (pairAlgebra U (U.normalizer ⊓ C.centralizer)) ≤ σ (s + 40) := by
  have dim_le := size.dim_le
  have spanned : (U.normalizer ⊓ C.centralizer).SpanSizeLE (σ (s + 16)) :=
    (D.spanSizeLE_normalizer size small).inf
      (D.spanSizeLE_centralizer size C_small) (by small)
  exact (D.prod D).den_le_of_spanSizeLE
    ((size.prod size).mono ((σ.two_mul_dim_le s).trans (by small)))
    (spanSizeLE_pairAlgebra (small.mono (by small)) (spanned.mono (by small)))

end HermitianDatum

