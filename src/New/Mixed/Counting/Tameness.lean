import Lib.MixedDomain.Theta.Coord
import Lib.MixedDomain.Reduction.Basic
import Lib.Theta.Identities.Degeneration
import New.Shimura.ZilberPink.Counting.TameMap
import New.Mixed.ThetaModel.Bounded
import Lib.MixedDomain.Model.Height
import New.Shimura.ZilberPink.Counting.TameOnSiegelSet
import New.Shimura.CanonicalTower.Theta

/-!
# Effective definability of the theta embedding on a Siegel set

This folder is the point count of the Pila–Zannier strategy for Zilber–Pink on a mixed Shimura
variety: an optimal point of small complexity, or with a small descent to a rational point, has
small degree (main theorems in `Points`). The count has two inputs. This file replaces the o-minimal
definability of the uniformising map on a fundamental set. The functional transcendence is
Ax–Schanuel (`Lib.AxSchanuel`); `PolynomialArc` supplies two hypotheses under which the count uses
it. Read this file, then `PolynomialArc` and `Points`.

A point of the domain is `p = (y, v, s)`, with `y` in a hermitian symmetric domain `X`, `v` on the
abelian variety of period matrix `τ y` and `s` a logarithm on a torus. Main result
(`isTameOn_reducedSet`): over a Siegel set the graph of the projective embedding by theta functions
(`ThetaTower`) is a limit of sets of sub-Pfaffian type and bounded complexity (`IsTameOn`). Theta
functions are Fourier–Jacobi coefficients of theta constants of larger genus. So border `τ y` by
rows made from `v` and diagonal entries `i t` plus polynomials in `s`. As `t → ∞` this matrix enters
a Siegel set and its scaled theta constants tend to the coordinates of `p`. This reduces the claim
to the pure case of `X` times Siegel space.

## Glossary

* *kind*: the index `o : Option β` of a block of theta coordinates, where `β` indexes the
  coordinates of `s`. Up to a common factor, the coordinate `(o, c)` is `exp (2 π i χ_o s)` times
  the theta function of characteristic `c` at a linear image `ε_o v` of `v` (`torusPoint`). Here
  `χ_o s` (`character`) is `0` for `o = none` and `-s k` for `o = k`. On `𝔾ₘ` this gives
  `(1 : 1 / x)`.
* *bordered period matrix* (`borderedPeriodMatrix`): `τ y` with one more row and column for each
  kind, made from the point `4 ε_o v` and a diagonal term (`corner`).
* *level*: in a bound `σ s`, the letter `s` is not the toric coordinate but a level of the growth
  scale `σ` (`GrowthScale`), a fast growing sequence. The offsets in `σ (s + c)` are not sharp.
-/

open Set hiding diagonal
open Khovanskii Matrix Filter Topology Module Complex
open scoped Real UpperHalfPlane

noncomputable section

variable {σ : GrowthScale} {s : ℕ}

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β}

/-! ### The bordered period matrices -/

section Corner

variable (M) (t : ℕ) (p : M.Point)

/-- A common shift for the diagonal entries that are added to a period matrix (`corner`). Let `s` be
the toric coordinate of the point `p`, and let `χ_o s` run over `0` and the numbers `-s k`. The
shift is `h = ∑ (1 + (Im 32 χ_o s)²)`, so that all `32 χ_o s + i h` lie in the upper half plane. As
`h` does not depend on `o`, it changes the limits of the theta constants only by a common factor. -/
def cornerShift : ℝ := ∑ o, (1 + (32 * character ℂ o p.s).im ^ 2)

/-- The shift exceeds `-Im (32 χ_o s)`, as `0 < r + (1 + r²)` for real `r`. -/
theorem im_add_cornerShift_pos (o) : 0 < (32 * character ℂ o p.s).im + M.cornerShift p := by
  let r (o) := (32 * character ℂ o p.s).im
  calc 0 < r o + (1 + r o ^ 2) := by nlinarith [sq_nonneg (r o + 1)]
    _ ≤ r o + ∑ o, (1 + r o ^ 2) := by
        grw [← Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_univ o)]

/-- The diagonal entries `w_o = 32 χ_o s + i (h + t)` in the upper half plane that
`borderedPeriodMatrix` adds to the period matrix at `p = (y, v, s)`, one for each linear form `χ_o`
on `W`, with `h = cornerShift p`. The factor `32` makes `exp (π i w_o / 16)` a multiple of
`exp (2 π i χ_o s)`. -/
def corner (o : Option β) : ℍ where
  coe := 32 * character ℂ o p.s + (M.cornerShift p + t) * I
  coe_im_pos := by
    simpa [← add_assoc] using
      add_pos_of_pos_of_nonneg (M.im_add_cornerShift_pos p o) t.cast_nonneg

/-- For fixed `t`, the vector of the corner entries `w_o` (`corner`), one for each kind `o`, is a
polynomial map of degree at most two in the real coordinates of the point `p = (y, v, s)`, those of
`s` being its real and imaginary parts (`IsPoly ∅`: no further functions occur). -/
theorem isPoly_corner : IsPoly ∅ 2 fun p o ↦ (M.corner t p o : ℂ) := by
  -- An entry is `32 χ_o s + (h + t) i`, where `χ_o s` is linear and `h` is a sum of squares.
  have toric : IsPoly ∅ 1 fun p : M.Point ↦ p.s := isPoly_linear (Point.s (M := M)).toLinearMap
  have linear (o) : IsPoly ∅ 1 fun p : M.Point ↦ 32 * character ℂ o p.s :=
    (toric.map ((character ℂ o).restrictScalars ℝ)).map (.mulLeft ℝ 32)
  have shift : IsPoly ∅ 2 M.cornerShift := by
    show IsPoly ∅ 2 fun p : M.Point ↦ ∑ o, (1 + (32 * character ℂ o p.s).im ^ 2)
    exact .sum fun o _ ↦ (IsPolyIn.const 1).add (((linear o).map imLm).pow 2)
  have height : IsPoly ∅ 2 fun p ↦ (M.cornerShift p + t : ℂ) :=
    (shift.map ofRealAm.toLinearMap).add (IsPolyIn.const _)
  refine isPolyIn_pi_iff.2 fun o ↦ ?_
  show IsPoly ∅ 2 fun p : M.Point ↦ 32 * character ℂ o p.s + (M.cornerShift p + t) * I
  exact ((linear o).mono one_le_two).add (height.map (.mulRight ℝ I))

/-- The heights `Im w_o` of the corner entries are polynomials of degree at most two in the
point. -/
theorem isPoly_im_corner : IsPoly ∅ 2 fun p o ↦ (M.corner t p o).im :=
  (M.isPoly_corner t).map (imLm.compLeft _)

end Corner

section Border

variable (M) (t : ℕ)

/-- The point of Siegel space of genus `g + |β| + 1`, `g` the genus of `τ y`, obtained by adding to
`τ y` the rows given by the points `4 ε_o v` (`torusPoint`) and the entries `corner`
(`SiegelSpace.border`; the new block is the diagonal matrix of these entries plus a term quadratic
in the points). Its theta constants degenerate to the theta coordinates of `p` as `t → ∞`.
The factor four cancels the characteristic `1 / 4` of these theta constants. -/
def borderedPeriodMatrix (p : M.Point) : SiegelSpace (α ⊕ Option β) :=
  (M.τ p.y).border ((4 : ℝ) • of (M.torusPoint · p)) (M.corner t p)

open SiegelSpace in
/-- The bordered period matrix depends rationally on the point `p` of the mixed domain. Precisely,
the element `-J / 2` of `𝔰𝔭(ℝ)` given by its complex structure `J` is a polynomial of degree at most
six in `p` and the inverses of the numbers `Im w_o`, where `w_o` are the added diagonal entries. -/
theorem exists_isPoly_periodPoint_borderedPeriodMatrix :
    ∃ ψ : M.Point × (Option β → ℝ) → Fin (Siegel.spDim (α ⊕ Option β)) → ℝ, IsPoly ∅ 6 ψ ∧
      ∀ p ∈ M.domain, ψ (p, fun o ↦ (M.corner t p o).im⁻¹) =
        Siegel.periodPoint (M.borderedPeriodMatrix t p) := by
  -- The Riemann form `Q` of `τ y` is linear in the point, and a point of Siegel space is a linear
  -- function of its Riemann form.
  let Q : M.Point →ₗ[ℝ] _ := .mulLeft ℝ (J α ℝ) ∘ₗ ((-2 : ℝ) • M.rep ℝ ∘ₗ .fst ℝ _ _)
  have Q_eq (p) (hp : p ∈ M.domain) : (M.τ p.y).polarizationForm = Q p :=
    congrArg (J α ℝ * ·) (M.complexStructure_eq hp)
  obtain ⟨toPoint, point_eq⟩ : ∃ l : _ →ₗ[ℝ] _, ∀ τ : SiegelSpace (α ⊕ Option β),
      Siegel.periodPoint τ = l τ.polarizationForm :=
    ⟨Siegel.ofMatrix ∘ₗ .mulLeft ℝ ((2⁻¹ : ℝ) • J _ ℝ),
      by simp [Siegel.periodPoint, polarizationForm, ← Matrix.mul_assoc, J_squared]⟩
  -- The bordered form is `Sᵀ B S`, where the shear `S` and the block diagonal `B` are quadratic.
  let Z := M.Point × (Option β → ℝ)
  let x (p) := (4 : ℝ) • of (M.torusPoint · p)
  let w (z : Z) (o) : ℂ := M.corner t z.1 o
  let S (z : Z) := (borderShear (x z.1) (re ∘ w z)).1
  let B (z : Z) := pairBlocks (Q z.1, diagonal (Sum.elim (im ∘ w z) z.2))
  have point : IsPoly ∅ 1 fun z : Z ↦ z := isPoly_linear .id
  have part (l : ℂ →ₗ[ℝ] ℝ) : IsPoly ∅ 2 fun z : Z ↦ l ∘ w z :=
    ((M.isPoly_corner t).comp_of_empty point.fst).map (l.compLeft _)
  have shear : IsPoly ∅ 2 S := by
    -- Each entry is constant, an entry of `± x`, or an entry of the quadratic block
    -- `(b aᵀ - a bᵀ) / 2 + diag (Re w)`, where `x = (a, b)`.
    have entry (o i) : IsPoly ∅ 1 fun z : Z ↦ x z.1 o i :=
      isPolyIn_pi_iff.1 ((point.fst.map (M.torusPoint o).toLinearMap).const_smul 4) i
    have ha : IsPoly ∅ 1 fun z : Z ↦ (x z.1).toCols₁ := isPolyIn_matrix_iff.2 fun _ _ ↦ entry ..
    have hb : IsPoly ∅ 1 fun z : Z ↦ (x z.1).toCols₂ := isPolyIn_matrix_iff.2 fun _ _ ↦ entry ..
    have quadratic : IsPoly ∅ 2 fun z ↦ (S z).toBlocks₂₁.toBlocks₂₂ :=
      (((hb.matrix_mul ha.transpose).sub (ha.matrix_mul hb.transpose)).const_smul 2⁻¹).add
        ((part reLm).map (diagonalLinearMap _ ℝ ℝ))
    have linear (o i) : IsPoly ∅ 2 fun z : Z ↦ x z.1 o i := (entry o i).mono one_le_two
    simpa [isPolyIn_matrix_iff, S, borderShear, IsPolyIn.const, linear, (linear ..).neg] using
      quadratic
  have middle : IsPoly ∅ 2 B := by
    -- It is linear in `Q` and the vector of the heights and their inverses.
    have heights : IsPoly ∅ 2 fun z : Z ↦ Sum.elim (im ∘ w z) z.2 :=
      (part imLm).sumElim (point.snd.mono one_le_two)
    exact (((point.fst.map Q).mono one_le_two).prodMk
      (heights.map (diagonalLinearMap _ ℝ ℝ))).map pairBlocks.toLinearMap
  refine ⟨fun z ↦ toPoint ((S z)ᵀ * B z * S z),
    ((shear.transpose.matrix_mul middle).matrix_mul shear).map toPoint, fun p hp ↦ ?_⟩
  rw [point_eq, borderedPeriodMatrix, border, polarizationForm_inv_smul, polarizationForm_prod,
    polarizationForm_imDiagonal, Q_eq p hp]
  rfl

/-- The bordered period matrix depends continuously on the point of the mixed domain. -/
theorem continuousOn_borderedPeriodMatrix : ContinuousOn (M.borderedPeriodMatrix t) M.domain := by
  -- Its period point is a rational function without poles.
  obtain ⟨ψ, poly, eq⟩ := M.exists_isPoly_periodPoint_borderedPeriodMatrix t
  have inverse : Continuous fun p o ↦ (M.corner t p o).im⁻¹ :=
    continuous_pi fun o ↦ (continuous_pi_iff.1 (M.isPoly_im_corner t).continuous o).inv₀
      fun p ↦ (M.corner t p o).im_ne_zero
  have continuous : Continuous fun p ↦ ψ (p, fun o ↦ (M.corner t p o).im⁻¹) :=
    poly.continuous.comp (continuous_id.prodMk inverse)
  exact Siegel.isEmbedding_periodPoint.isInducing.continuousOn_iff.2
    (continuous.continuousOn.congr fun p hp ↦ (eq p hp).symm)

open SiegelSpace in
/-- **The theta coordinates are limits of theta constants.** Extend the characteristic `c` of level
four by `1 / 4` in place `o`. As `t → ∞` and `q → p` in the domain, the theta constant of the
bordered period matrix at `q` tends to the coordinate `(o, c)` of `p`, after multiplication by a
factor `a t` that is the same for all `(o, c)`. -/
theorem exists_tendsto_thetaNull_borderedPeriodMatrix {p : M.Point} (hp : p ∈ M.domain) :
    ∃ a : ℕ → ℂ, ∀ o c,
    Tendsto (fun ((t, q) : ℕ × M.Point) ↦ a t *
      (M.borderedPeriodMatrix t q).thetaNull 4 (pair c (Pi.single (.inl o) 1)))
      (atTop ×ˢ 𝓝[M.domain] p) (𝓝 (M.thetaCoord p (o, c))) := by
  -- Take the leading Fourier–Jacobi coefficient for the extended characteristic `χ`.
  refine ⟨fun t ↦ exp (M.logFactor p) * (exp (π * M.cornerShift p / 4 ^ 2) * exp (π * t / 4 ^ 2)),
    fun o c ↦ ?_⟩
  have : Fact (1 < 4) := ⟨by omega⟩
  let χ := pair c.toReal (Sum.elim (Pi.single o 4⁻¹) 0)
  have char : ThetaChar.toReal (M := 4) (pair c (Pi.single (.inl o) 1)) = χ := by
    ext ((i | i) | (i | i)) <;> simp [χ, pair, ThetaChar.toReal,
      Pi.single_apply, apply_ite ZMod.val, ite_div, ZMod.val_one, -ZMod.natCast_val]
  have small (o') : |χ (.inl (.inr o'))| < 2⁻¹ := by
    by_cases eq : o' = o <;> norm_num [χ, pair, eq]
  have square : ∑ o, χ (.inl (.inr o)) ^ 2 = (4 ^ 2)⁻¹ := by simp [χ, pair, Pi.single_apply]
  -- The matrix for `t` lies above that for `0`. So the scaled nulls tend to a partial sum.
  let τ' := M.borderedPeriodMatrix
  have above (z : ℕ × M.Point) (u) : u ⬝ᵥ (τ' z.1 z.2).val *ᵥ u =
      u ⬝ᵥ (τ' 0 z.2).val *ᵥ u + (z.1 : ℝ) * I * ∑ o, u (.inr o) ^ 2 := by
    simp [τ', borderedPeriodMatrix, dotProduct_border_mulVec, corner, add_assoc, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, -Fintype.sum_option]
  have limit : Tendsto (fun (t, q) ↦ exp (π * (t : ℕ) / 4 ^ 2) * (τ' t q).theta χ 0)
      (atTop ×ˢ 𝓝[M.domain] p) (𝓝 (∑' n, (τ' 0 p).thetaTerm χ 0 (Sum.elim n 0))) := by
    simpa [square, -ofReal_sum] using! tendsto_theta_cusp
      ((M.continuousOn_borderedPeriodMatrix 0 p hp).tendsto.comp tendsto_snd)
      (tendsto_natCast_atTop_atTop.comp tendsto_fst) above small
  -- This sum is the unitary coordinate, up to the factor that comes from the shift.
  have value : M.unitaryCoord p (o, c) = exp (π * M.cornerShift p / 4 ^ 2) *
      ∑' n, (τ' 0 p).thetaTerm χ 0 (Sum.elim n 0) := by
    have scale : Pi.single o 4⁻¹ ᵥ* ((4 : ℝ) • of (M.torusPoint · p)) = M.torusPoint o p :=
      (single_vecMul ..).trans (inv_smul_smul₀ four_ne_zero _)
    have sum : ∑' n, (τ' 0 p).thetaTerm χ 0 (Sum.elim n 0) =
        exp (π * I * (M.corner 0 p o / 4 ^ 2)) *
          (M.τ p.y).unitaryTheta c.toReal (M.torusPoint o p) := by
      simp only [τ', χ, borderedPeriodMatrix, tsum_thetaTerm_border, scale]
      simp [Pi.single_apply, apply_ite ofReal, div_eq_mul_inv]
    -- The corner entry is `32 χ_o s + h i`.
    have exponent : π * M.cornerShift p / 4 ^ 2 + π * I * (M.corner 0 p o / 4 ^ 2) =
        2 * π * I * character ℂ o p.s := by
      simp [corner]
      linear_combination π * M.cornerShift p / 16 * I_sq
    rw [sum, ← mul_assoc, ← exp_add, exponent]
    rfl
  rw [thetaCoord, Pi.smul_apply, value]
  simpa only [thetaNull, char, smul_eq_mul, mul_assoc] using (limit.const_mul _).const_mul _

variable (hσ : σ.Absorbs id) (size : M.SizeLE (σ s))
include hσ size

/-- The bordered period matrix of a point of a Siegel set lies in a Siegel set. Let `p = (y, v, s)`
have `y` in the Siegel set with constant `b = σ s` (its Hodge form satisfies
`|Q(m, eᵢ)| ≤ b Q(m, m)` for integral `m`) and the coordinates of `v` and `Re s` at most `b`. Let
`b` also bound the ranks and structure constants of `M`. Then the matrix `borderedPeriodMatrix t p`,
which extends `τ y` by rows for the points `4 ε_o v` and by corner entries of imaginary part at
least `t`, is for large `t` in the Siegel set with constant `σ (s + 268)`. By `Absorbs id` the
sequence `σ` grows so fast that its terms can serve as exponents in the estimates. -/
theorem eventually_borderedPeriodMatrix_mem_siegelSet_one {p : M.Point}
    (hp : p ∈ M.reducedSet (σ s)) :
    ∀ᶠ t in atTop, Siegel.periodPoint (M.borderedPeriodMatrix t p) ∈ (Siegel.datum _).siegelSet 1
    (σ (s + 268)) := by
  -- The period matrix is reduced, and the points and the real parts of the characters are small.
  obtain ⟨hy, hv, hs⟩ := hp
  have genus := size.genus_le
  have card_β := size.card_β
  have point_le (o a) : |4 * ∑ j, M.ε o a j * p.v j| ≤ σ (s + 200) := by
    small [size.card_α, fun j ↦ (M.natAbs_ε_le o a j).trans (σ.one_le s),
      fun j ↦ (norm_le_pi_norm p.v j).trans hv]
  have re_le (t o) : |(M.corner t p o).re| ≤ σ (s + 200) := by
    have character_le : |(character ℂ o p.s).re| ≤ σ s := by cases o <;> simp [hs]
    calc _ = 32 * |(character ℂ o p.s).re| := by simp [corner]
      _ ≤ σ (s + 200) := by small
  -- By a weak form of Orr's theorem the polarisation form of `τ y`, the Hodge form of `V`, is
  -- weakly reduced.
  have form : (M.τ p.y).polarizationForm.IsWeaklyReduced (σ (s + 22)) := by
    rw [← fibreHodgeForm_eq hy.1]
    exact (size.mono (hσ.le_dim_succ_of_le_size le_rfl)).isWeaklyReduced_fibreHodgeForm
      (HermitianDatum.siegelSet_mono (by small) hy)
  -- As `t → ∞` the corner tends to `i ∞`, since `Im w_o = Im (32 χ_o s) + h + t ≥ t`.
  have high (T : ℝ) : ∀ᶠ t : ℕ in atTop, ∀ o, T ≤ (M.corner t p o).im :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop T).mono fun t le o ↦ le.trans <| by
      simpa [corner, ← add_assoc] using (M.im_add_cornerShift_pos p o).le
  filter_upwards
    [high 1, eventually_all.2 fun i ↦ high ((M.τ p.y).polarizationForm i i)] with t one_le diag_le
  have reduced : (M.borderedPeriodMatrix t p).polarizationForm.IsWeaklyReduced (σ (s + 208)) :=
    SiegelSpace.isWeaklyReduced_border
      (by small) point_le (by small) (form.mono (by small)) (re_le t) one_le diag_le
  exact Siegel.periodPoint_mem_siegelSet_one hσ (by small) reduced

omit hσ in
/-- For a datum of size at most `σ s` the real vector space of triples `(y, v, s)` has dimension at
most `σ (s + 3)`. -/
theorem _root_.PolarizedMixedDatum.SizeLE.finrank_point_le : finrank ℝ M.Point ≤ σ (s + 3) := by
  change finrank ℝ ((Fin n → ℝ) × (α ⊕ α → ℝ) × (β → ℂ)) ≤ _
  simpa [finrank_pi_fintype] using by small [size.pure.dim_le, size.card_α, size.card_β]

end Border

/-! ### Tameness of the model -/

namespace ThetaTower

variable {𝒯 : M.ThetaTower} (hσ : σ.Absorbs (ack 4)) (bounded : 𝒯.ConstantsLE (σ s))
include hσ bounded

/-- The theta constants of level `largeThetaLevel` embed a quotient of the Siegel space of the
bordered period matrices in projective space, and `baseModel` embeds a quotient of `X`. If `σ s`
bounds the constants of `𝒯` and `σ` absorbs `ack 4`, their Segre product has index, growth and
equations bounded by `σ (s + 1624)` (`Model.SizeLE`). -/
theorem sizeLE_prod :
    (𝒯.pureTower.baseModel.prod (Siegel.model (ι := α ⊕ Option β) dvd_rfl)).SizeLE
      (σ (s + 1624)) := by
  have absorbs := hσ.id_of_ack
  have genus : Fintype.card (α ⊕ Option β) ≤ σ (s + 2) := by
    small [bounded.datum.genus_le, bounded.datum.card_β]
  have nulls :=
    Siegel.sizeLE_model dvd_rfl absorbs (by small) (largeThetaLevel_le_growthScale absorbs genus)
  exact ((bounded.pure.sizeLE_baseModel.of_le (by omega)).prod absorbs nulls).of_le (by omega)

/-- **Effective definability of the theta embedding on a Siegel set**, in place of o-minimality. Let
`L` be the cone over the graph of the embedding `𝒯`: the pairs of a point `p` of the domain and a
multiple of its coordinate vector `θ p`. Over the Siegel set with constant `σ s` (`reducedSet`), `L`
is a limit of *tame* sets of complexity `b`. These are of sub-Pfaffian type: images of zero sets of
degree `b` to which Khovanskii's bound applies (`IsTameSet`).

Precisely (`IsTameOn`), take a compact set off `L`, and finitely many pairs of `L` with `p` in the
Siegel set. Then at most `b` tame sets that miss the compact set cover these pairs.
Missing any given compact set is the sense in which the tame sets approach `L`, and a point count
may lose the factor `b`. Here `σ s` bounds the constants of `𝒯` (`ConstantsLE`), in a growth scale
`σ` that absorbs Ackermann's function `ack 4`, and `b = σ (s + 4960)`. -/
theorem isTameOn_reducedSet :
    IsTameOn (σ (s + 4960)) (σ (s + 4960)) 𝒯.model.coords (M.reducedSet (σ s)) M.domain := by
  -- Approximate the theta functions by nulls of the bordered matrices. These are coordinates of the
  -- tame model `Q` of the base times Siegel space, at a rational function `Ψ t` of the point. The
  -- offsets in `σ` add up the costs of the lemmas used.
  let Q := (𝒯.pureTower.baseModel.prod
      (Siegel.model (ι := α ⊕ Option β) dvd_rfl)).toQuasiProjectiveModel
  let 𝔉 := (M.pure.prod (Siegel.datum (α ⊕ Option β))).siegelSet 1 (σ (s + 1624))
  have pure : IsTameOn (σ (s + 4946)) (σ (s + 4946)) Q.coords 𝔉 Q.carrier :=
    (sizeLE_prod hσ bounded).isTameOn hσ
  -- `Ψ t p` consists of the base point `y p` and the bordered matrix, which is a polynomial `ψ t`
  -- in `p` and the inverses of the heights of its corner.
  choose ψ (poly : ∀ t, IsPoly ∅ 6 (ψ t)) (ψ_eq : ∀ t, ∀ p ∈ M.domain,
      ψ t (p, fun o ↦ (M.corner t p o).im⁻¹) = Siegel.periodPoint (M.borderedPeriodMatrix t p))
    using M.exists_isPoly_periodPoint_borderedPeriodMatrix
  let y := Point.y (M := M)
  let Ψ (t) (p : M.Point) := Fin.append (y p) (ψ t (p, fun o ↦ (M.corner t p o).im⁻¹))
  have pair_poly (t) : IsPoly ∅ 6 fun z : M.Point × _ ↦ Fin.append (y z.1) (ψ t z) := by
    have base : IsPoly ∅ 1 fun z : M.Point × (Option β → ℝ) ↦ y z.1 :=
      (isPoly_linear .id).fst.map y.toLinearMap
    simpa [isPolyIn_pi_iff, Fin.forall_fin_add] using And.intro (base.mono (by omega)) (poly t)
  -- The approximation `Θ t` of the coordinate `c` is the coordinate `index c` of `Q`.
  let index (c : 𝒯.model.κ) : Q.κ :=
    (c.2, ThetaChar.raiseLevel _ (N := 4) (SiegelSpace.pair c.1.2 (Pi.single (.inl c.1.1) 1)))
  let Θ (t) := LinearMap.funLeft ℂ ℂ index ∘ Q.coords ∘ Ψ t
  -- Its lines are tame over the set where `Ψ t` is reduced.
  have dim := bounded.datum.finrank_point_le
  have card := bounded.card_le
  have tame (t) : IsTameOn (σ (s + 4955)) (σ (s + 4955)) (Θ t) (Ψ t ⁻¹' 𝔉) M.domain := by
    have subset : Ψ t ⁻¹' Q.carrier ⊆ M.domain :=
      fun p hp ↦ (HermitianDatum.append_mem_domain_prod.1 hp).1
    -- Pull back along `Ψ t`, a polynomial in the point and the inverse heights.
    have pullback :
        IsTameOn (σ (s + 4955)) (σ (s + 4955)) (Θ t) (Ψ t ⁻¹' 𝔉) (Ψ t ⁻¹' Q.carrier) :=
      pure.comp ((pair_poly t).mono (by small)) ((M.isPoly_im_corner t).mono (by small))
        (ne := fun p o ↦ (M.corner t p o).im_ne_zero) _ (dim := by small)
        (card := by small [bounded.datum.card_β]) (eq := fun _ ↦ rfl)
    exact pullback.mono le_rfl le_rfl subset_rfl subset
  -- The image of a reduced point is reduced for large `t`.
  have enters (p) (hp : p ∈ M.reducedSet (σ s)) : ∀ᶠ t in atTop, Ψ t p ∈ 𝔉 := by
    filter_upwards
      [M.eventually_borderedPeriodMatrix_mem_siegelSet_one hσ.id_of_ack bounded.datum hp]
      with t reduced
    rw [← ψ_eq t p hp.1.1] at reduced
    exact HermitianDatum.append_mem_siegelSet_one (HermitianDatum.siegelSet_mono (by small) hp.1)
      (HermitianDatum.siegelSet_mono (by small) reduced)
  -- On the domain `Θ t` is a null times a coordinate of the base.
  have Θ_eq (t) (p) (hp : p ∈ M.domain) (o c i) : Θ t p ((o, c), i) =
      (M.borderedPeriodMatrix t p).thetaNull 4 (SiegelSpace.pair c (Pi.single (.inl o) 1)) *
        𝒯.pureTower.baseModel.θ p.y i :=
    calc Q.coords (Ψ t p) (index ((o, c), i))
      -- The coordinates of the Segre product `Q` are products of those of its factors.
      _ = (M.borderedPeriodMatrix t p).thetaNull _ (index ((o, c), i)).2 *
          𝒯.pureTower.baseModel.θ p.y i := by
        simp [Q, Ψ, y, index, ψ_eq t p hp, Siegel.model, segreProduct, mul_comm]
      -- The null of higher level that `index` picks equals the given one of level four.
      _ = _ := by simp [index, SiegelSpace.thetaNull_raiseLevel, four_dvd_largeThetaLevel]
  -- The first factor converges after scaling by `a t`, and the second is continuous.
  have limit (p) (hp : p ∈ M.domain) : ∃ a : ℕ → ℂ,
      Tendsto (fun z ↦ a z.1 • Θ z.1 z.2) (atTop ×ˢ 𝓝[M.domain] p) (𝓝 (𝒯.θ p)) := by
    obtain ⟨a, nulls⟩ := M.exists_tendsto_thetaNull_borderedPeriodMatrix hp
    have base : ContinuousWithinAt (fun q ↦ 𝒯.pureTower.baseModel.θ q.y) M.domain p :=
      𝒯.pureTower.baseModel.continuousOn_θ.comp y.continuous.continuousOn (fun _ ↦ id) p hp
    refine ⟨a, tendsto_pi_nhds.2 fun ((o, c), i) ↦ ?_⟩
    refine ((nulls o c).mul ((base.tendsto.comp tendsto_snd).apply_nhds i)).congr' ?_
    filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with (t, q) hq
    exact (mul_assoc ..).trans (congrArg (a t * ·) (Θ_eq t q hq o c i).symm)
  -- Tameness passes to the limit.
  exact .of_tendsto (closed := isClosed_domain)
    (subset := fun _ hp ↦ hp.1.1) (ne := 𝒯.model.ne_zero) tame enters limit
    (dim := by small) (card := by small)

end ThetaTower

end PolarizedMixedDatum
