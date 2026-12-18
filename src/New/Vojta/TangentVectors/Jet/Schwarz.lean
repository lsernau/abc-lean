import New.Vojta.AuxiliaryPolynomial.Poles
import New.Vojta.TangentVectors.Jet.Taylor
import Lib.WittJet.IntegerPower

/-!
# Schwarz's lemma after a monomial change of variables

This file is the extrapolation estimate of the short tangent theorem: a zero of high order of the
auxiliary polynomial makes it small on discs of moderate size. Classically, let `x = c + u ^ e w` be
a change of variables with integer exponents under which `u ^ a Q(x)` becomes a polynomial
`R(u, w)`. If `Q` is tiny near a point, so is `R`; its degree bounds `R` on the unit disc, and
Schwarz's lemma interpolates. Here points are tuples of Witt vectors over a `K`-algebra `S` of
characteristic `p` with a real valuation trivial on the field `K`. `Q` and `R` are polynomials over
`K` in the Witt coordinates `0, …, m`, and `u ^ a` becomes `ū ^ a` with `ū = u₀ ^ p ^ m`.

Main result (`schwarz_lemma_chart`), for integral data: let `x = c + U ^ e w` with `U` invertible
and a centre `c = (f(x'), 0)` that is polynomial in the last coordinates `x'` of `x`. Let `U`, `w`
and their derivatives along the columns of a matrix `Y` be integral. Let `F = Ū ^ a Q` be a
polynomial in `U`, `w`, and let `ε = exp (-σ)` be less than a suitable power of `|U₀|`. If
`|F| ≤ (ε η) ^ t` on a disc of radius `η = exp (-ρ) ≤ 1` about `x`, then `|F(x + Y Z)| ≤ ε ^ t`
for `Z` in the disc of radius `ε`. In use `η` is far smaller than `ε`. There are three steps: `R` is
tiny within `ε η` of `(U, w)` (`mem_ball_wittDiscNorm_chart`); as `|R| ≤ 1` on the unit disc, the
three circles theorem gives `|R| ≤ ε ^ t` within `ε`; and this passes back to `Q`
(`frameExpansion_mem_ball_chart`). `Extrapolation` applies this with `t` an order of vanishing.
-/

open MvPolynomial WittJet WittVector SetLike Valuation

noncomputable section

namespace LogTangent

/-- The shear `X ↦ X + c(x)` of the points `X = (y, x)`, as a tuple of polynomials; `ι` indexes the
coordinates `x`, and `ν` the added coordinates `y`, one for each equation of the point. If
`c = (f, 0)` it is the automorphism `(y, x) ↦ (y + f(x), x)`, which takes `y = 0` to the graph of
`f`. -/
def graphShear {ι ν R : Type} [CommRing R] (c : ν ⊕ ι → MvPolynomial ι R) (l : ν ⊕ ι) :
    MvPolynomial (ν ⊕ ι) R := X l + rename .inr (c l)

variable {ι ν κ : Type} {g μ : ℝ} {k r : ℕ} {e : ν ⊕ ι → ℤ}

/-- The shear by a map of degree at most `k > 0` has degree at most `k`. -/
theorem totalDegree_graphShear_le {R : Type} [CommRing R] {c : ν ⊕ ι → MvPolynomial ι R}
    (hk : 0 < k) (hc : ∀ l, (c l).totalDegree ≤ k) (l) : (graphShear c l).totalDegree ≤ k := by
  grw [graphShear, totalDegree_add, (isHomogeneous_X ..).totalDegree_le, totalDegree_rename_le, hc,
    max_eq_right hk]

/-! ### Moving a point and its coordinates

A Witt vector has *size* `s` if its `j`-th coordinate has value at most `exp (p ^ j s)`
(`WittSizeLE`). A move has size `τ ≤ 0`, and the point is that errors are quadratic in the move; the
multiples of `g` are immaterial. `v.IsLinearApprox K n τ g y dy y'` says that `y`, `dy` and
`y' - y - dy` have the sizes `g`, `g + τ` and `g + 2 τ`. The scale moves by a factor `θ = 1 + α`,
and in this sense `θ ^ j` is `1 + j α` to the first order (`exists_isLinearApprox_zpow`).
`chartCoord` and `coordDeriv` are the values at a point of the coordinates of
`tangentChartFamily` (file `Atlas`). -/

variable {p : ℕ} [Fact p.Prime] {K S : Type} [Field K] [CommRing S] [Algebra K S]
  {c : ν ⊕ ι → MvPolynomial ι (WittVector p K)} {U : (WittVector p S)ˣ}
  {x : ν ⊕ ι → WittVector p S} (base : ∀ i, c (.inr i) = 0)

variable (c e U x) in
/-- The coordinates `(U, w)` of the point `x` in the monomial chart `x = c + U ^ e w` with the scale
`U`, indexed by `none` and `some l`: `w = U ^ (-e) (x - c(x))`. -/
def chartCoord (o : Option (ν ⊕ ι)) : WittVector p S :=
  o.elim U fun l ↦ (U ^ (-e l)).val * (x l - valueAt (x ∘ .inr) (c l))

include base in
/-- If the centre has no `x`-part, then a point with the coordinates `(U, w)` is the image of
`U ^ e w` under the shear. -/
theorem valueAt_graphShear (l) :
    valueAt (fun l ↦ (U ^ e l).val * chartCoord e c U x (some l)) (graphShear c l) = x l := by
  simp [chartCoord, graphShear, eval₂_rename, base, Function.comp_def]

variable [Fintype ι]

variable (c e U x) in
/-- The first-order change of the chart coordinates `(U, w)` when `x` changes by `δ` and `U` by
`U α`, so that `α` is the logarithmic differential of `U`. For `w = U ^ (-e) (x - c(x))` it is given
by Leibniz's rule. -/
def coordDeriv (δ : ν ⊕ ι → WittVector p S) (α : WittVector p S) : Option (ν ⊕ ι) → WittVector p S
  | none => U * α
  | some l => (U ^ (-e l)).val * (δ l - ∑ i, valueAt (x ∘ .inr) (pderiv i (c l)) * δ (.inr i)) -
      chartCoord e c U x (some l) * e l • α

variable (hk : 0 < k) (hc : ∀ l, (c l).totalDegree ≤ k) (he : ∀ l, (e l).natAbs ≤ r) (hg : 0 ≤ g)

include base hc he hg in
/-- **The chart moves no more than its differential**, over a valued field of characteristic `p`.
Let `x = c + U ^ e w` with a centre `c` without `x`-part, `deg c ≤ k` and `|e l| ≤ r`, and let `w`
and the `U ^ j`, `|j| ≤ r + 1`, have size `g ≥ 0` (`WittSizeLE`). Move `x` by `δ` and `U` by `U α`,
and let the differentials of `U` and `w` (`coordDeriv`) have size `s < -(2 k + 3) g`. Then for some
unit `U'` with `|U'₀| = |U₀|` the coordinates of `x + δ` in the chart with the scale `U'` differ
from `(U, w)` by vectors of size `s`. -/
theorem exists_wittSizeLE_chartCoord_sub {T : Type} [Field T] [Algebra K T] [CharP T p]
    {v : Valuation T NNReal} [v.IsTrivialOn K] {U : (WittVector p T)ˣ} {x δ α} {m : ℕ} {s : ℝ}
    (hs : (2 * k + 3) * g + s < 0)
    (hU : ∀ j : ℤ, j.natAbs ≤ r + 1 → v.WittSizeLE K (m + 1) g (U ^ j).val)
    (hw : ∀ o, v.WittSizeLE K (m + 1) g (chartCoord e c U x o))
    (hd : ∀ o, v.WittSizeLE K (m + 1) s (coordDeriv e c U x δ α o)) :
    ∃ U' : (WittVector p T)ˣ, v (U'.val.coeff 0) = v (U.val.coeff 0) ∧
      ∀ o, v.WittSizeLE K (m + 1) s (chartCoord e c U' (x + δ) o - chartCoord e c U x o) := by
  -- Take `U' = U θ` with `θ = 1 + α`, where `α = U⁻¹ (U α)` has size `τ`.
  let τ := g + s
  have hτ : τ < 0 := by linarith [mul_nonneg k.cast_nonneg hg]
  have hα : v.WittSizeLE K (m + 1) τ α := by
    simpa [coordDeriv] using (hU (-1) (by simp)).mul (hd none)
  obtain ⟨θ, θ_eq, norm, power⟩ := exists_isLinearApprox_zpow hα hτ
  refine ⟨U * θ, by simp [mul_coeff_zero, norm], ?_⟩
  rintro (_ | l)
  · simpa [chartCoord, coordDeriv, θ_eq, mul_add] using hd none
  -- First keep the scale. Then `w` has the differential `b = dw + e w α`.
  let w (x l) := chartCoord e c U x (some l)
  let dw (l) := coordDeriv e c U x δ α (some l)
  let b (l) := dw l + w x l * e l • α
  have b_le (l) : v.WittSizeLE K (m + 1) (g + τ) (b l) :=
    (power (e l) (.linear (hw _) ((hd _).mono (by linarith)))).deriv
  -- The centre depends only on coordinates with `x = U ^ e w` and `δ = U ^ e b`.
  have base_le (i) :
      v.IsLinearApprox K (m + 1) τ (g + g) (x (.inr i)) (δ (.inr i)) ((x + δ) (.inr i)) := by
    simpa [b, w, dw, coordDeriv, chartCoord, base, mul_add] using
      (IsLinearApprox.const (hU (e (.inr i)) (by grind))).mul hτ.le
        (.linear (hw (some (.inr i))) (b_le (.inr i)))
  let centre (x : ν ⊕ ι → WittVector p T) := valueAt (x ∘ .inr) (c l)
  let dc := ∑ i, valueAt (x ∘ .inr) (pderiv i (c l)) * δ (.inr i)
  have taylor : v.IsLinearApprox K (m + 1) τ (k * (g + g)) (centre x) dc (centre (x + δ)) :=
    .taylor hτ.le (by positivity) base_le (hc l)
  -- The error of `w` is that of Taylor's formula for the centre, times `U ^ (-e)`.
  have error_eq :
      w (x + δ) l - w x l - b l = 0 - (U ^ (-e l)).val * (centre (x + δ) - centre x - dc) := by
    simp only [b, w, dw, centre, dc, coordDeriv, chartCoord, Option.elim, Pi.add_apply]
    ring
  let G := g + k * (g + g)
  have le : g ≤ G := le_add_of_nonneg_right (by positivity)
  have fixed : v.IsLinearApprox K (m + 1) τ G (w x l) (b l) (w (x + δ) l) :=
    { size := (hw _).mono le
      deriv := (b_le l).mono (by linarith)
      error := by
        simpa only [error_eq, G, add_assoc] using
          IsIsobaricBelow.zero.sub ((hU (-e l) (by grind)).mul taylor.error) }
  -- Now move the scale, which multiplies `w` by `θ ^ (-e)`. By the power rule the differential
  -- becomes `b - e w α = dw`. The error has size `(2 k + 1) g + 2 τ ≤ s`.
  have chain : v.IsLinearApprox K (m + 1) τ G (w x l) (dw l) (w (x + δ) l * (θ ^ (-e l)).val) := by
    simpa [b] using power (-e l) fixed
  simpa [w, dw, chartCoord, mul_zpow, mul_right_comm, -zpow_neg] using
    (hd (some l)).add (chain.error.mono (by linarith))

/-! ### Sizes of expansions

`v.ball K μ` is the set of elements of value at most `exp μ`. Two Gauss norms extend `v`.

* `v.polydiscNorm p _ ℓ`: of polynomials in new vectors `Z j` of size `ℓ j`.
* `v.wittDiscNorm x ρ`: of `Q(x + Z)` for `Z l` of size `ρ`, the norm of `Q` on a disc about `x`.

For `m = 0` these are the Gauss norms of ordinary polynomials on polydiscs. The exponents `e l` may
be negative, so the moved scale `U (1 + α)` must be inverted; bounds for these norms are therefore
tested at the generic points (`exists_eval_eq_polydiscNorm`) of discs of radius below `1`, where it
is a unit as `|α₀| < 1`. `frameExpansion x Y Q` is `Q(x + Y Z)`, and `IsClearedPullback p a e Q R`
says that `ū ^ a Q(u ^ e w)` is the polynomial `R(u, w)`. -/

variable {m M : ℕ} {Q : JetRing K (ν ⊕ ι) (m + 1)} {R : JetRing K (Option (ν ⊕ ι)) (m + 1)}
  {a : ℤ}

/-- Vectors over `S`, and the scale, regarded over an extension `T` of `S`. -/
local notation "φ" => WittVector.map (algebraMap S _)
local notation "u" => Units.map (RingHom.toMonoidHom φ) U

variable {v : Valuation S NNReal} [v.IsTrivialOn K]
  (clears : IsClearedPullback p a e (pullback _ (graphShear c) Q) R)
  (hU : ∀ j : ℤ, j.natAbs ≤ r + 1 → v.WittSizeLE K (m + 1) g (U ^ j).val)

/-- The logarithm of the value of `Ū ^ a`. -/
local notation "L" => (a * Real.log (v (WittVector.coeff (Units.val U) 0)) * p ^ m : ℝ)

omit [Fintype ι] in
theorem map_chartCoord {T : Type} [CommRing T] [Algebra K T] [Algebra S T] [IsScalarTower K S T]
    (o) : chartCoord (S := T) e c u (φ ∘ x) o = φ (chartCoord e c U x o) := by
  cases o <;> simp [chartCoord, map_valueAt, ← map_zpow, Function.comp_def]

variable [Fintype ν] [Fintype κ] [CharP S p]
  {Y : Matrix (ν ⊕ ι) κ (WittVector p S)} {α : κ → WittVector p S} {ℓ : κ → ℝ} {ρ σ : ℝ}
  (hY : ∀ o j, v.WittSizeLE K (m + 1) (ℓ j) (coordDeriv e c U x (Y · j) (α j) o))
include base hk hc he

section Transfer

variable (hσ : (2 * k + 3) * g < σ)
  (hw : ∀ o, v.WittSizeLE K (m + 1) g (chartCoord e c U x o))
include hU clears hg hσ hw

/-- **If `Q` is small near the point, then `R` is small near its chart coordinates.** Here
`x = c + U ^ e w` with a centre `c` without `x`-part, `deg c ≤ k`, `k > 0` and `|e l| ≤ r`. The
polynomial `R(u, w) = u₀ ^ (a p ^ m) Q(c + u ^ e w)` is `Q` cleared of its pole of order `a`; the
first factor has the value `exp L` at `U`. Let `w` and the `U ^ j`, `|j| ≤ r + 1`, have size `g`
(`WittSizeLE`), and `σ > (2 k + 3) g`. If `|Q| ≤ exp (μ - L)` on the disc of radius `exp (-ρ) ≤ 1`
about `x` (`wittDiscNorm`), then `|R| ≤ exp μ` on the disc of radius `exp (-(σ + ρ))` about
`(U, w)`. -/
theorem mem_ball_wittDiscNorm_chart (hρ : 0 ≤ ρ)
    (hQ : Q ∈ (v.wittDiscNorm x (-ρ)).ball K (μ - L)) :
    R ∈ (v.wittDiscNorm (chartCoord e c U x) (-(σ + ρ))).ball K μ := by
  -- Move the coordinates `(U, w)` by the generic point `Z` of the disc. The new scale `U + Z none`
  -- is a unit `U θ`, and the point moves to some `x'` in the disc where `Q` is small.
  obtain ⟨T, _, _, _, _, _, v', _, Z, extends_eq, hZ, generic⟩ :=
    exists_eval_eq_polydiscNorm p K (m + 1) v fun _ : Option (ν ⊕ ι) ↦ -(σ + ρ)
  let τ := g + -(σ + ρ)
  have hτ : τ < 0 := by linarith [mul_nonneg k.cast_nonneg hg]
  have hu (j : ℤ) (hj : j.natAbs ≤ r + 1) : v'.WittSizeLE K (m + 1) g (u ^ j).val := by
    simpa [← map_zpow] using (hU j hj).map extends_eq
  obtain ⟨θ, θ_eq, norm, power⟩ :=
    exists_isLinearApprox_zpow ((hu (-1) (by simp)).mul (hZ none)) hτ
  let z (o) : WittVector p T := φ (chartCoord e c U x o)
  have scale_eq : (u * θ).val = (z + Z) none := by
    simp [z, chartCoord, θ_eq, mul_add, ← mul_assoc, ← map_mul]
  -- The monomials `U ^ e w` move to `y'`. Their differentials do not matter.
  let y' (l) := (u ^ e l).val * (z + Z) (some l) * (θ ^ e l).val
  have monomial (l) :
      v'.IsLinearApprox K (m + 1) τ (g + g) ((u ^ e l).val * z (some l)) _ (y' l) :=
    power _ <| (IsLinearApprox.const (hu _ (by grind))).mul hτ.le
      (.linear ((hw _).map extends_eq) ((hZ _).mono (by linarith)))
  -- By Taylor's formula for the shear, the image `x'` of `y'` is within `exp (-ρ)` of `x`, as
  -- `σ ≥ (2 k + 1) g`.
  let x' (l) := valueAt y' (graphShear c l)
  have move_le (l) : v'.WittSizeLE K (m + 1) (k * (g + g) + τ) (x' l - φ (x l)) := by
    have shear :=
      IsLinearApprox.taylor hτ.le (by positivity) monomial (totalDegree_graphShear_le hk hc l)
    simpa only [z, ← map_chartCoord, valueAt_graphShear base] using! shear.wittSizeLE_sub hτ.le
  have Q_le : eval K _ x' Q ∈ v'.ball K (μ - L) :=
    eval_mem_ball_of_mem_ball_wittDiscNorm extends_eq hQ fun l ↦ (move_le l).mono (by linarith)
  -- Pass to `R`; the scales `U` and `U θ` give the same `L`.
  have same : v' ((u * θ).val.coeff 0) = v (U.val.coeff 0) := by
    simp [mul_coeff_zero, norm, extends_eq]
  have R_le : eval K _ (z + Z) R ∈ v'.ball K μ := by
    rw [clears.eval_mem_ball_iff scale_eq, eval_pullback, same]
    simpa only [x', y', mul_zpow, Units.val_mul, mul_right_comm] using Q_le
  rwa [mem_ball_wittDiscNorm_iff_translate, mem_ball, ← generic, eval_translate]

omit [Fintype ν] hk in
include hY in
/-- **If `R` is small near the chart coordinates, then `Q` is small near the point.** The point
`x = c + U ^ e w` moves to `x + Y Z`, for a matrix `Y` and small Witt vectors `Z j`, one for each
column; `frameExpansion x Y Q` is `Q(x + Y Z)` as a polynomial in the coordinates of `Z`. Let the
centre `c` have no `x`-part (`base`), let `deg c ≤ k` and `|e l| ≤ r`, let `w` and the powers of `U`
with exponents up to `r + 1` in absolute value have size `g` (`WittSizeLE`), and let
`σ > (2 k + 3) g`. When `x` changes by the column `j` and `U` by `U α j`, let the first-order
changes of `U` and `w` (`coordDeriv`) have size `ℓ j`. In `R(u, w) = u₀ ^ (a p ^ m) Q(c + u ^ e w)`
the first factor has the value `exp L` at `U`. If `|R| ≤ exp μ` on the disc of radius `exp (-σ)`
about `(U, w)`, then `|Q(x + Y Z)| ≤ exp (μ - L)` for `Z j` of size `-(σ + ℓ j)`. -/
theorem frameExpansion_mem_ball_chart
    (hR : R ∈ (v.wittDiscNorm (chartCoord e c U x) (-σ)).ball K μ) :
    frameExpansion x Y Q ∈ (v.polydiscNorm p _ fun j ↦ -(σ + ℓ j)).ball K (μ - L) := by
  -- Move the point by `δ = Y Z` and the scale by `U α Z`. To the first order the coordinates
  -- `(U, w)` then move by the small vectors `D`. So they stay in the disc where `R` is small, and
  -- `Q` is small at `x + δ`. We take for `Z` the generic point of the disc.
  obtain ⟨T, _, _, _, _, _, v', _, Z, extends_eq, hZ, generic⟩ :=
    exists_eval_eq_polydiscNorm p K (m + 1) v fun j ↦ -(σ + ℓ j)
  let δ (l) := φ ∘ Y l ⬝ᵥ Z
  let D := coordDeriv e c u (φ ∘ x) δ (φ ∘ α ⬝ᵥ Z)
  have D_eq : ∀ o, D o = φ ∘ (fun j ↦ coordDeriv e c U x (Y · j) (α j) o) ⬝ᵥ Z
    | none => by simp [D, coordDeriv, dotProduct, Finset.mul_sum, mul_assoc]
    | some l => by
      -- Both sides are linear forms in `Z`; compare the coefficients of `Z j`.
      simp only [D, coordDeriv, δ, dotProduct, map_chartCoord, Finset.mul_sum, Finset.smul_sum,
        Finset.sum_comm (γ := ι), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [map_valueAt, ← map_zpow, ← mul_assoc, ← Finset.sum_mul, Function.comp_assoc]
      ring
  have D_le (o) : v'.WittSizeLE K (m + 1) (-σ) (D o) :=
    D_eq o ▸ wittSizeLE_dotProduct extends_eq hZ fun j ↦ (hY o j).mono (by linarith)
  -- For a new scale `U'` the coordinates `z'` of `x + δ` are close to the old ones.
  obtain ⟨U', same, close⟩ := exists_wittSizeLE_chartCoord_sub base hc he hg (by linarith)
    (fun j hj ↦ by simpa [← map_zpow] using (hU j hj).map extends_eq)
    (fun o ↦ by simpa only [map_chartCoord] using (hw o).map extends_eq) D_le
  let z' := chartCoord e c U' (φ ∘ x + δ)
  have R_le : eval K _ z' R ∈ v'.ball K μ := eval_mem_ball_of_mem_ball_wittDiscNorm extends_eq hR
    fun o ↦ by simpa only [map_chartCoord] using close o
  have Q_le : eval K _ (φ ∘ x + δ) Q ∈ v'.ball K (μ - L) := by
    simpa [z', same, extends_eq, eval_pullback, valueAt_graphShear base] using!
      (clears.eval_mem_ball_iff rfl).1 R_le
  rwa [mem_ball, ← generic, eval_frameExpansion]

end Transfer

include hY in
/-- **Schwarz's lemma in a chart.** Let `x = c + U ^ e w`, `Ū = U₀ ^ p ^ m` and `F = Ū ^ a Q`. If
`|F| ≤ exp (μ - t (σ + ρ))` within `exp (-ρ) ≤ 1` of `x`, then `|F(x + Y Z)| ≤ exp (μ - t σ)` where
the `Z j` have size `-(σ + ℓ j)` (`WittSizeLE`). In use `t` is an order of vanishing of `Q`: a zero
of order `t` makes `|F|` decay like `ε ^ t` at distance `ε`. In the statement `L = log |Ū ^ a|`;
for integral data take `s = ℓ j = μ = 0`. The conditions:
* The chart: the centre `c` has no `x`-part and degree at most `k > 0`, and `|e l| ≤ r`. The vectors
  `U`, `w` have size `s ≥ 0`, their derivatives along the column `j` of `Y` size `ℓ j`
  (`coordDeriv`).
* The polynomial: `Q(c + y)` has degree at most `M p ^ m` in `y`, the `j`-th coordinates counting
  `p ^ j`, and `F` is a polynomial `R` in `U`, `w` (`HasPoleOrderLE`). Its degree, so counted, is at
  most `b p ^ m` for `b ≥ |a| + (r + 1) M`, and `μ = b s p ^ m` is the bound that this gives for
  `log |R|` on the unit disc.
* The radius: by `hσ` the chart moves no more than its differential within `exp (-σ)`. -/
theorem schwarz_lemma_chart [CharP K p] {s t : ℝ} (hs : 0 ≤ s)
    (coord : ∀ o, v.WittSizeLE K (m + 1) s (chartCoord e c U x o))
    (hσ : (2 * k + 3) * ((r + 1 + m) * (2 * s - Real.log (v (U.val.coeff 0)))) < σ)
    (pole : HasPoleOrderLE p a e (pullback (m + 1) (graphShear c) Q))
    (degree : pullback (m + 1) (graphShear c) Q ∈ totalWeightLE p K _ (M * p ^ m))
    (hρ : 0 ≤ ρ) {b : ℕ} (hb : a.natAbs + (r + 1) * M ≤ b) (hμ : μ = b * s * p ^ m)
    (hQ : Q ∈ (v.wittDiscNorm x (-ρ)).ball K (μ - t * (σ + ρ) - L)) :
    frameExpansion x Y Q ∈ (v.polydiscNorm p _ fun j ↦ -(σ + ℓ j)).ball K (μ - t * σ - L) := by
  obtain ⟨R, clears⟩ := pole
  have on_unit_disc : R ∈ (v.wittDiscNorm (chartCoord e c U x) 0).ball K μ := by
    simpa [hμ, mul_right_comm] using mem_ball_wittDiscNorm_of_mem_totalWeightLE hs coord hs
      (clears.mem_totalWeightLE he degree hb)
  -- The vectors `w` and the powers of `U` that occur have the size `g`.
  set g := (r + 1 + m) * (2 * s - Real.log (v (U.val.coeff 0)))
  have log_le : Real.log (v (U.val.coeff 0)) ≤ s := (coord none).log_le hs
  have le_g : s ≤ g := by nlinarith [show (0 : ℝ) ≤ r + m by positivity]
  have hg := hs.trans le_g
  have hw (o) := (coord o).mono le_g
  have hU (j : ℤ) (hj : j.natAbs ≤ r + 1) : v.WittSizeLE K (m + 1) g (U ^ j).val := by
    have ⟨lower, upper⟩ : (0 : ℝ) ≤ r + 1 + j ∧ (0 : ℝ) ≤ r + 1 - j := mod_cast by omega
    refine (WittSizeLE.zpow (coord none) j).mono ?_
    linear_combination (r + 1 + j) * log_le + (r + 1 - j + m) * hs
  -- The polynomial `R` is tiny near `(U, w)`, like `Q` near `x`. The three circles theorem bounds
  -- it at the radius `exp (-σ)`.
  have tiny : R ∈ (v.wittDiscNorm (chartCoord e c U x) (-(σ + ρ))).ball K (μ - t * (σ + ρ)) :=
    mem_ball_wittDiscNorm_chart base hk hc he hg clears hU hσ hw hρ hQ
  exact frameExpansion_mem_ball_chart base hc he hg clears hU hY hσ hw
    (three_circles on_unit_disc tiny (hσ.le.trans' (by positivity)) (by linarith))

end LogTangent

