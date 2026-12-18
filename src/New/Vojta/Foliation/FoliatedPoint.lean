import Lib.NumberField.Place.LocalError
import New.Vojta.Foliation.Calculus
import New.Vojta.TangentVectors.OffHypersurfaces

/-!
# Foliations at a point over a number field, and the degree of a tangent space

This file defines the objects of the induction in `Foliation.Main` (for step 10 of the overview) and
proves its arithmetic input. The point `t ∈ T = k ^ U` is *generic*: it has no polynomial relation
of bounded degree and height. So *small algebraic* numbers, the roots of such polynomials over `t`,
can be differentiated like functions of `t` (`Foliation.Calculus`), and a vector with such entries
is a vector field. Heights are measured against a large `J`; a bound `a = 𝓈 s`, below the *room* `A`
of the point, makes `a J` stand for `O(J)` and `J / a` for `o(J)` (`Foliation.GenericPoint`).

* A subspace `W` of `T` is a foliation at `t` (`IsFoliation`) if it is spanned by vector fields and
  contains the brackets of its vector fields.
* Numbers `f` give `T` a norm at each place by `df / f` (`GenericPoint.norm`). The height of a line
  `k u` is the average of `log ‖u‖_w` (`AdelicNorm.height`; for a basis take the largest minor). The
  *normal height* `height T - height W` (`GenericPoint.normalHeight`) is minus the Arakelov degree
  of `T / W`, up to normalisation. The induction shows that it is at most `o(J)`.
* Main result (`IsSmallAlgebraicFamily.height_range_dlog_le`): for at most `a` small algebraic
  numbers `g`, of complexity `a` and height at most `a J`, the image of `dg / g` has height at most
  `J / a`, by the short tangent theorem. This says that the log tangent space has nearly nonnegative
  degree; it is the bound for the foliation by points (`W = 0`). `AlgebraicLeaves` applies it to
  first integrals, `Main` to `T`.
-/

open NumberField Set LogTangent Module Submodule Size
open GrowthScale (slowest slowest_apply)

namespace Foliation

variable {k : Type} [Field k] [NumberField k] {U ι κ : Type} [Fintype U]
    [Fintype ι] [Fintype κ]
  {Λ : DegreeHeightScale k} {P : Λ.GenericPoint U} {𝓈 : GrowthScale} {s : ℕ}

/-! ### Foliations -/

variable (P) in
/-- The subspace `W` of `k ^ U` has echelon bases with small algebraic entries and is closed under
Lie brackets: it imitates the tangent space of the leaf through the generic point `t`, for an
involutive field of subspaces. The rows `v b` of an echelon basis of `W` (the identity matrix in the
pivot columns), a *frame*, are vector fields dual to the pivot coordinates of `t`, which serve as
coordinates on the leaf.

Example: the lines through the origin of the plane, at `t = (x, y)`. For the pivot `x` the frame
is `v = (1, y / x)`, and `y / x` is a first integral. -/
structure IsFoliation (W : Submodule k (U → k)) : Prop where
  /-- The vectors of each frame are vector fields: their entries are small algebraic. The complexity
  (`smallAlgebraic`) `4` is the one that the radical of `dθ` has in `Darboux`; it is below the room
  at any generic point. -/
  isSmallAlgebraic : ∀ (G : W.EchelonBasis) b, P.IsSmallAlgebraic 4 (G.row b)
  /-- Frobenius's condition: vector fields in `W` have their Lie brackets in `W`. -/
  bracket_mem : ∀ u ∈ W, ∀ u' ∈ W, P.IsSmallAlgebraic 4 u → P.IsSmallAlgebraic 4 u' →
    P.bracket u u' ∈ W

/-- Each frame commutes: the brackets lie in `W`, and their entries at the pivots are derivatives of
`0` and `1`. -/
theorem IsFoliation.commute {W} (hW : IsFoliation P W) (G : W.EchelonBasis) (a b) :
    P.bracket (G.row a) (G.row b) = 0 :=
  have mem : P.bracket (G.row a) (G.row b) ∈ W :=
    hW.bracket_mem _ (G.mem a) _ (G.mem b) (hW.isSmallAlgebraic G a) (hW.isSmallAlgebraic G b)
  G.eq_zero_of_pivot mem fun c ↦ by
    simp [DegreeHeightScale.GenericPoint.bracket, G.row_pivot, apply_ite (P.deriv _)]

/-- The whole tangent space is a foliation, with a single leaf. -/
theorem isFoliation_top : IsFoliation P ⊤ where
  isSmallAlgebraic G b s := by
    -- Every coordinate is a pivot, or else its unit vector would vanish at all pivots. So the
    -- entries of a frame are `0` and `1`.
    classical
    obtain ⟨c, rfl⟩ : ∃ c, G.pivot c = s := by
      by_contra! outside
      simpa using G.eq_zero_of_pivot (v := Pi.single s 1) trivial (by simp [outside])
    simp [G.row_pivot, ite_mem, one_mem_smallPolyRoots, zero_mem_smallPolyRoots]
  bracket_mem _ _ _ _ _ _ := trivial

/-! ### The norm on tangent vectors

The numbers `f` play the part of functions whose logarithmic differentials separate tangent vectors
(`injective`). The derivatives in `dlog f` have their meaning only for small algebraic `f`, so the
main theorems assume `P.IsSmallAlgebraicFamily a f` for some bound `a`. -/

namespace DegreeHeightScale.GenericPoint

variable {f : ι → k} {g : κ → k} (injective : Function.Injective (P.dlog f))
  {W : Submodule k (U → k)}

variable (P) in
/-- The adelic norm on tangent vectors at `t`: the pullback along `dlog f` of `logTangentNorm f`. At
a prime with uniformiser `π` the unit ball of the latter consists of the `c • ord f + ξ` with `ξ`
integral and `π c` integral: simple poles with residues proportional to the valuations `ord f`, as
for `δ f / f` with `δ` a derivation. At an infinite place it is the maximum norm. The index
`ι ⊕ ι × ι` lists the linear forms that define it, the coordinates and the `2 × 2` minors with
`ord f`. -/
noncomputable def norm : AdelicNorm k (U → k) (ι ⊕ ι × ι) :=
  (logTangentNorm f).comap (P.dlog f) injective

variable (P W) in
/-- The normal height of a subspace `W` of the tangent space `T`: the height of `T` less that of
`W`, for the norm that `f` defines. Up to normalisation it is minus the Arakelov degree of `T / W`;
the induction on the rank bounds it from above for leaves.
Example: `t = f = (x, y)` and `W` spanned by `v = (1, y / x)`. As `dlog f (v)` is a multiple of
`(1, 1)`, the normal height is the average of `log |π|` over the primes where `ord (y / x)` is
prime to the residue characteristic: nearly minus the truncated count of the zeros and poles of
`y / x`. -/
noncomputable def normalHeight : ℝ := (P.norm injective).height ⊤ - (P.norm injective).height W

/-- Adding numbers to `f` lowers the normal height by at most the square of the dimension. -/
theorem normalHeight_le_sumElim (injective' : Function.Injective (P.dlog (Sum.elim f g))) :
    P.normalHeight injective W ≤ P.normalHeight injective' W + finrank k (U → k) ^ 2 :=
  (P.norm injective').height_sub_le_of_contracts (P.norm injective) (p := .id)
    Function.surjective_id (fun _ _ ↦ P.dlogNorm_comp_le (y := Sum.elim f g) .inl) W

include injective in
/-- If `f` is a family with the bound `a`, the point has at most `a` coordinates, since `dlog f` is
injective and `f` has at most `a` members. -/
theorem IsSmallAlgebraicFamily.dim_le {a : ℕ} (hf : P.IsSmallAlgebraicFamily a f) :
    Fintype.card U ≤ a :=
  le_trans (by simpa using LinearMap.finrank_le_finrank_of_injective injective) hf.card_le

end DegreeHeightScale.GenericPoint

/-! ### The height of the image of `dlog g` -/

/-- Let `n` and `A` be the integers `level` and `room` of a generic point, whose definition gives
`A ≥ 20` and `n ≥ 200 A`. Let `c ≤ A` and `j = A n - 17`. Then
`2 ^ 2 ^ (c (L + 1)) ≤ slowest j = 2 ^ 2 ^ ((j + 1) j)`, where `L = (3 n + 3) (3 n + 2)` is the
double binary logarithm of `slowest (3 n + 2)`. This is the hypothesis `degree` of
`hasShortFamily_of_not_hasSmallRelation` for relations kept at level `3 n` and excluded at level
`j + 2`. Here `17 = 4 + 13`, as `range_dlog_eq` is used at level `j + 4` with a margin of `13`. -/
theorem DegreeHeightScale.GenericPoint.tower_le_slowest {c j : ℕ} (hc : c ≤ P.room)
    (hj : P.room * P.level = j + 17) :
    Growth.tower 2 (c * ((3 * P.level + 3) * (3 * P.level + 2) + 1)) ≤ slowest j := by
  -- The exponent `c (L + 1)` is at most `A n * 10 n`, at most about half of `j ^ 2`.
  have level : 4000 ≤ P.level := by linarith [P.le_level, P.le_room]
  have half : 2 * (10 * P.level) ≤ j + 17 := by linarith [P.mul_level_le]
  rw [slowest_apply]
  refine Growth.tower_mono le_rfl ?_
  calc c * ((3 * P.level + 3) * (3 * P.level + 2) + 1)
    _ ≤ P.room * (P.level * (10 * P.level)) := Nat.mul_le_mul hc (by nlinarith only [level])
    _ = (j + 17) * (10 * P.level) := by rw [← mul_assoc, hj]
    _ ≤ (j + 1) * j := by nlinarith only [half, show 100 ≤ j by omega]

/-- **The short tangent theorem at a generic point** of level `n` and room `A`. A level `i` stands
for polynomials of size `slowest i` over the numbers of low height `Λ.constants i`. Let
`j = A n - 17`, and let `g` be at most `a = 𝓈 s` small algebraic numbers of height at most `a J`
(`hg`), where `𝓈 (s + 9) ≤ A` ensures `(8 a ^ 2) ^ 20 ≤ A`. Let the members `g ∘ I`, indexed by
`κ`, have no polynomial relation of size `slowest (j + 2)` over the constants of level `j + 4`.
Then the tangent space of `g` at level `3 n` holds `#κ` short vectors `u` with independent `u / g`,
of total log length at most `J / a` (`HasShortFamily`). The class `HasSmallInterpolants k` holds
for every number field. -/
theorem DegreeHeightScale.GenericPoint.IsSmallAlgebraicFamily.hasShortFamily
    [WittVanishing.HasSmallInterpolants k] {g : ι → k} (hg : P.IsSmallAlgebraicFamily (𝓈 s) g)
    (hA : 𝓈 (s + 9) ≤ P.room) {j : ℕ} (hj : P.room * P.level = j + 17) {I : κ ↪ ι}
    (free : ¬ HasSmallRelation (slowest (j + 2)) (Λ.constants (j + 4)) (g ∘ I)) :
    HasShortFamily κ g (Λ.tangent (3 * P.level) g) (Λ.J / 𝓈 s) := by
  -- Apply `hasShortFamily_of_not_hasSmallRelation` in the scale `slowest`, at levels `i ≤ j ≤ t`:
  -- relations are kept at level `i`, and the constants of level `j + 4` are the numbers of height
  -- at most `J / 2 ^ slowest t`.
  classical
  let i := 3 * P.level
  let t := Λ.top - (j + 4)
  have i_le : i + 9 ≤ j := by grind [P.mul_level_le, P.le_level, P.le_room]
  have le_top : 2 * (j + 17) ≤ Λ.top := hj ▸ P.le_top
  have j_le : j ≤ t := by omega
  -- Sizes: `#ι ≤ A ≤ slowest i`, and `slowest j` is far above `slowest (i + 2) = 2 ^ 2 ^ L`.
  let L := (i + 3) * (i + 2)
  have card_le : Fintype.card ι ≤ P.room := by small [hg.card_le]
  have few : Fintype.card ι ≤ slowest i := by small [card_le, P.le_level]
  have size_le : slowest (i + 2) ≤ Growth.tower 2 L := (slowest_apply _).le
  have degree : Growth.tower 2 ((8 * 𝓈 s ^ 2) ^ 20 * (L + 1)) ≤ slowest j :=
    tower_le_slowest (le_trans (by small) hA) hj
  -- Heights: the constants of level `i` are above the error term, and far below those of `j + 4`.
  have error : degreeDiscrError k (slowest t) ≤ Λ.heightThreshold i :=
    degreeDiscrError_le_heightThreshold tsub_le_self
  have large : slowest.exp 2 (t + 9) * Λ.heightThreshold i ≤ Λ.J :=
    calc _ ≤ Λ.heightThreshold (i + 1) := mul_heightThreshold_le_succ (by omega)
      _ ≤ Λ.J := heightThreshold_le_J
  exact hasShortFamily_of_not_hasSmallRelation (𝓈.one_le _) hg.card_le few size_le degree
    (le_of_add_le_left i_le) j_le error large hg.height_le I free

/-- **The image of `dlog g` has nearly nonpositive height.** Let `g` be at most `a = 𝓈 s` numbers,
small algebraic of complexity `a` at a generic point and of height at most `a J`, with
`𝓈 (s + 10) ≤ A`. Then the height of the image of `dlog g`, for the logarithmic tangent norm at `g`,
is at most `J / a`. The proof finds a basis of norm at most `1` at the primes whose logarithmic
norms at infinity add up to at most `J / a`. For `g = (t, 1 - t)` the image is the line through
`(1 / t, 1 / (t - 1))`. If `t = x / z` with coprime integers `x + y = z`, its height is at least
`log max (|x|, |y|) - log rad (x y z)`, so the bound is an abc inequality. The class
`HasSmallInterpolants k`, the arithmetic input of the short tangent theorem, holds for every number
field (`WittVanishing.Range`). -/
theorem DegreeHeightScale.GenericPoint.IsSmallAlgebraicFamily.height_range_dlog_le
    [WittVanishing.HasSmallInterpolants k] {g : ι → k} (hg : P.IsSmallAlgebraicFamily (𝓈 s) g)
    (hA : 𝓈 (s + 10) ≤ P.room) : (logTangentNorm g).height (P.dlog g).range ≤ Λ.J / 𝓈 s := by
  -- The short tangent theorem gives short vectors tangent to the relations of level `i`, three
  -- times that of the point, unless there is a relation of a far higher level `j + 2`. Take `j`
  -- as large as `range_dlog_eq` allows at the level `j + 4`, where it asks for a margin of `13`.
  classical
  have card_le : Fintype.card ι ≤ P.room := by small [hg.card_le]
  let i := 3 * P.level
  have far : i + 17 ≤ P.room * P.level := by grind [P.mul_level_le, P.le_level, P.le_room]
  obtain ⟨j, hj⟩ : ∃ j, P.room * P.level = j + 4 + 13 := ⟨P.room * P.level - 17, by omega⟩
  -- Take a largest subfamily `I` of `d` members without small relations. Each `g l` is a small
  -- root over it, so the tangent space of level `j + 4` has dimension at most `d`.
  obtain ⟨d, I, free : ¬ HasSmallRelation (slowest (j + 2)) (Λ.constants (j + 4)) (g ∘ I), roots⟩ :=
    exists_not_hasSmallRelation_forall_mem_smallPolyRoots slowest (j + 2) (Λ.constants (j + 4)) g
  have tangent_le : finrank k (Λ.tangent (j + 4) g) ≤ Fintype.card (Fin d) :=
    finrank_relationTangentSpace_le roots
  -- The image of `dlog g` is the tangent space divided by `g`, at all levels from `i` to `j + 4`.
  have image {n} (low : i ≤ n) (high : n ≤ j + 4) :
      (P.dlog g).range = logTangentSpace (slowest n) g (Λ.constants n) :=
    range_dlog_eq hg.isSmallAlgebraic.mono (by omega) low (by omega)
  have rank_le : finrank k (P.dlog g).range ≤ Fintype.card (Fin d) := by
    grw [image (by omega) le_rfl, finrank_map_le, tangent_le]
  -- The short tangent theorem, with the bound `𝓈 (s + 1)`, gives `d` short vectors.
  have short : HasShortFamily (Fin d) g (Λ.tangent i g) (Λ.J / 𝓈 (s + 1)) :=
    hg.mono.hasShortFamily hA hj free
  -- Their span is the whole image, by the ranks. The error in Hadamard's inequality is a count.
  obtain ⟨V, le : V ≤ logTangentSpace (slowest i) g (Λ.constants i),
      rank : finrank k V = Fintype.card (Fin d), low⟩ := short.exists_finrank_eq_height_le
  rw [← image le_rfl (by omega)] at le
  obtain rfl : V = (P.dlog g).range := eq_of_le_of_finrank_le le (rank_le.trans rank.ge)
  calc _ ≤ Λ.J / 𝓈 (s + 1) + Fintype.card (Fin d) ^ 2 := low
    _ ≤ 1 * (Λ.J / 𝓈 (s + 1)) + (𝓈 s ^ 2 : ℕ) := by
        grw [Fintype.card_le_of_embedding I, hg.card_le, one_mul, Nat.cast_pow]
    _ ≤ Λ.J / 𝓈 s := mul_J_div_add_le hA (by simp) (by small)

end Foliation
