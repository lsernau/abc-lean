import New.Vojta.TangentVectors.Parameters
import New.WittVanishing.Main

/-!
# The atlas of monomial charts

This file defines the atlas to which the proof of the short tangent theorem applies the Witt
vanishing theorem (`Atlas.exists_vanishingChain`; `Hypersurface` adds one more family of charts and
makes the call), and bounds its size. An atlas here is a list of substitutions with denominators,
not a cover of a scheme. The model is Mason's proof of abc for polynomials: at each place write
`x = c + U ^ e w` with a local parameter `U` and a unit `w`, read off the order of `dx`, and apply
the product formula. Here `dx` is replaced by the Taylor coefficients of an auxiliary polynomial `Q`
along a basis `Y` of tangent vectors (the frame).

Add to `x` one variable `y i` for each of its equations `f i`, and put `X = (y, x)`; the point used
later is `(0, x)`. A *monomial chart* is a substitution `X l = c l + U ^ e l * w l` with bounded
integer exponents, centre `c = 0` or `(f(x), 0)`, and scale `U = u` or `1` for one variable `u`. A
place may use a chart if `U`, the `w l` and their derivatives along `Y` are integral there (bounded,
at infinity). A power of `U`, the multiplier, is then a common denominator of the leading Taylor
coefficients. The second centre serves above a large integer `q`. For `f = x₁ + x₂ - 1` and
`U ^ e ≈ q`, integrality of the derivative of `w = (y - f(x)) / U ^ e` says `δy ≡ δx₁ + δx₂` modulo
`q`; short vectors have `δy = 0` (`Box`) and are then tangent (`Congruence`). Main results
(`width_tangentAtlas_le`, `sizeLE_tangentAtlas`): the numbers of charts and variables, the degrees
and the log norms of `tangentAtlas` are at most `atlasSize`. Letters from `Parameters`: `N` is the
dimension, `H` bounds the size of `f`, `r` the `|e l|`, `M` the degree of `Q` in each vector;
`growthScale 0 ≤ atlasSize` are crude bounds. `Extrapolation` and `Box` use the file.
-/

open MvPolynomial NumberField WittVanishing Fintype Matrix Size

noncomputable section

namespace LogTangent

variable {A ν ι κ : Type} [CommRing A] [Fintype ν] [Fintype ι] [Fintype κ] [DecidableEq ν]
  [DecidableEq ι] {P : ShortTangentParameters κ} {j : ℕ}

/-- A chart at a point `X` indexed by `κ`: the discrete data of a substitution
`X l = c l + U ^ e l * w l` with a centre `c`, a number `U` (the scale), exponents `|e l| ≤ r` and
new coordinates `w l`. At a prime the powers `U ^ e l` are to match the absolute values of the
`X l - c l`, so that `w` is integral. Example: if `U` is a uniformiser, `c = 0` and
`e l = ord (X l)`, then the nonzero `w l` are units. -/
structure MonomialChart (κ : Type) (r : ℕ) where
  /-- `sheared`: the centre `c` is not the origin but `(f(x), 0)`, for `X = (y, x)` and the
  equations `f` (`centre`); the name refers to the shear `(y, x) ↦ (y + f(x), x)`. `scaled`: `U` is
  not `1` but the number `u` that all charts share. `moving`: `U` changes along tangent vectors;
  otherwise it is treated as a constant. In `ChartAtPlace` the charts above `q` are sheared and
  fixed; those at polar primes, where `U` is a uniformiser, move and are not sheared; all others do
  neither, and are unscaled where `q` and all nonzero coordinates have absolute value `1`. -/
  (sheared scaled moving : Bool)
  /-- The exponents of `U`. -/
  e : κ → Set.Icc (-r : ℤ) r

/-- The scale `U` of the chart `X = c + U ^ e w` at a point where the variable `u` has a given
value: this value, or `1` if the chart is not scaled. It acts as a common local parameter whose
powers match the sizes of the coordinates. -/
def MonomialChart.scale {r : ℕ} (χ : MonomialChart κ r) (u : Aˣ) : Aˣ := bif χ.scaled then u else 1

instance [DecidableEq κ] {r : ℕ} : Fintype (MonomialChart κ r) :=
  .ofEquiv _ (proxy_equiv% (MonomialChart κ r))

variable (P) in
/-- The number of monomial charts is at most the common bound `growthScale 0` for the parameters.
The proof counts `8 (2 r + 1) ^ N` charts in `N` coordinates. -/
theorem card_monomialChart_le [DecidableEq κ] :
    card (MonomialChart κ P.exponentBound) ≤ P.growthScale 0 := by
  -- A chart consists of three bits and `N` integers in `[-r, r]`. As `r ≥ 2`, the factors `8` and
  -- `2 r + 1` of the count are at most `r ^ 3`.
  set r := P.exponentBound
  have card_Icc : card (Set.Icc (-r : ℤ) r) = 2 * r + 1 := by
    rw [card_ofFinset, Int.card_Icc]
    omega
  have card_eq : card (MonomialChart κ r) = 2 ^ 3 * (2 * r + 1) ^ card κ := by
    simp [← card_congr (proxy_equiv% (MonomialChart κ r)), card_Icc, ← mul_assoc, -card_ofFinset]
  have two_le : 2 ≤ r := P.two_le_exponentBound
  have factor_le : 2 * r + 1 ≤ r ^ 3 :=
    calc 2 * r + 1 ≤ 2 ^ 2 * r := by omega
      _ ≤ r ^ 2 * r := by gcongr
  calc _ = 2 ^ 3 * (2 * r + 1) ^ card κ := card_eq
    _ ≤ r ^ 3 * (r ^ 3) ^ card κ := by gcongr
    _ = (r ^ 3) ^ (card κ + 1) := (pow_succ' ..).symm
    _ ≤ P.growthScale 0 := P.pow_le_growthScale_zero

/-- The centre of a monomial chart as a polynomial map in `x`: zero, or `(f(x), 0)` for a sheared
chart. In the second case `X - c(x) = (y - f(x), x)` measures the distance from the graph of `f`. -/
def centre (f : ν → MvPolynomial ι A) (sheared : Bool) : ν ⊕ ι → MvPolynomial ι A :=
  bif sheared then Sum.elim f 0 else 0

omit [Fintype ν] [Fintype ι] [DecidableEq ν] [DecidableEq ι] in
@[simp] theorem centre_inr (f : ν → MvPolynomial ι A) (sheared j) :
    centre f sheared (.inr j) = 0 := by
  cases sheared <;> rfl

variable (κ) in
/-- Names for the variables of `tangentAtlas`, when the coordinates of the point `X` are indexed by
`κ`: the coordinates of `X`, an invertible number `u` that serves as local parameter, and the rates
at which `X` and `u` change along the members of a basis of tangent vectors (the frame). -/
inductive AtlasVariable
  /-- The coordinate `X l` of the point. -/
  | point (l : κ)
  /-- The invertible number `u`, whose powers rescale the coordinates. -/
  | scale
  /-- The entry `Y l k` of the frame, the derivative of `X l` along the `k`-th vector. -/
  | frame (l k : κ)
  /-- The logarithmic derivative `δU / U` along the `k`-th vector, in the charts whose scale moves.
  As `X = c + U ^ e w` does not determine `U`, it is a free variable of the atlas; its value comes
  with the vector (`tangentBox`). -/
  | scaleLogDeriv (k : κ)

instance : Fintype (AtlasVariable κ) := .ofEquiv _ (proxy_equiv% (AtlasVariable κ))

/-- The two variables that stand for inverses: of the unit `u`, and of the determinant of the frame
(`tangentAtlas`). -/
inductive InverseVariable
  /-- The inverse of `u`, for the negative powers of a scale. -/
  | scale
  /-- The inverse of that determinant, with which a Taylor expansion in the frame is turned back
  into one in the coordinates. -/
  | frame

instance : Fintype InverseVariable := .ofEquiv _ (proxy_equiv% InverseVariable)

/-- The numerical data of a basis of tangent vectors (the columns `k` of the frame) on which
`tangentAtlas` depends: bounds for the log sizes of the columns at the infinite places, and a cutoff
`c` below all bounds. The number `j` of columns singled out fixes the order `P.targetOrder j` to be
reached. For successive minima `t k`, of which the `j` least are singled out, the cutoff is the
`j`-th, and the bounds are `max (t k) c`. For example, `t = (1, 2, 5)` and `j = 2` give `c = 2` and
the bounds `(2, 2, 5)`. Raising the `j` least lengths to `c` costs little, and it makes them drop
out of `coeffBound`; this is the source of the surplus (`Minima`). -/
structure FrameLengths (P : ShortTangentParameters κ) (j : ℕ) where
  /-- The cutoff `c`, a length granted to all columns. -/
  cutoff : NNReal
  /-- The excess of the bound for a column over the cutoff. -/
  excess : κ → NNReal

/-- The bound for the log size of a column at the infinite places. -/
abbrev FrameLengths.length (s : FrameLengths P j) (k : κ) : ℝ := s.cutoff + s.excess k

/-- The number `M ∑ excess k + (n M + 1) c`, where `n = N - j`, and `M` bounds the degree of
the auxiliary polynomial `Q` in each vector. It bounds the log size at infinite places of those
coefficients of `Q(X + Y Z)`, `Y` the frame, that the proof needs. The coefficient of `Z ^ I` has
degree `I k` in the column `k`, hence log size `∑ I k * length k = ∑ I k * excess k + |I| c`.
Only the terms with
`∑ I k * excess k ≤ M ∑ excess k` and of order `|I| ≤ n M + 1` are needed (the
*light* monomials of `Jet.Taylor`). For `t = (1, 2, 5)` and `j = 2` the number is
`3 M + 2 (M + 1) = 5 M + 2`, while the denominators give about `M ∑ t = 8 M`. -/
def FrameLengths.coeffBound (s : FrameLengths P j) : ℝ :=
  P.M * ∑ k, s.excess k + P.targetOrder j * s.cutoff

variable {P : ShortTangentParameters (ν ⊕ ι)} (f : ν → MvPolynomial ι A)
  (s : FrameLengths P j) (σ : MonomialChart (ν ⊕ ι) P.exponentBound)

/-- The polynomials in the variables of the atlas and the two inverses. From here on `s` is the list
of lengths and `σ` is a chart. -/
local notation "R" => MvPolynomial (AtlasVariable (ν ⊕ ι) ⊕ InverseVariable) A

variable (A) in
/-- The power `U ^ n`, `n ∈ ℤ`, of the scale of the chart, as a monomial in the variables for `u`
and its inverse. -/
def MonomialChart.scalePow (n : ℤ) : R := WittVanishing.unitVarPow A .scale .scale σ.scaled n

variable (A) in
/-- The logarithmic derivative `δU / U` of the scale along the `k`-th vector of the frame: a
variable, or zero if the scale does not move. -/
def MonomialChart.scaleLogDeriv (k : ν ⊕ ι) : R :=
  bif σ.moving then X (.inl (.scaleLogDeriv k)) else 0

/-- A polynomial in `x`, read as a polynomial in the variables of the atlas. -/
abbrev ofBase : MvPolynomial ι A →ₐ[A] R := rename fun j ↦ .inl (.point (.inr j))

/-- The chart coordinate `w l = U ^ (-e l) * (X l - c l (x))`. -/
def MonomialChart.coord (l : ν ⊕ ι) : R :=
  σ.scalePow A (-σ.e l) * (X (.inl (.point l)) - ofBase (centre f σ.sheared l))

/-- All substitutions `X l = c l + U ^ e l * w l` (`MonomialChart`), as one family of charts for the
Witt vanishing theorem. A chart is a change of variables, with one *coordinate* for each variable of
the atlas: `w l` for `X l`, `U` for `u`, and their derivatives along a column `δ = (δy, δx)` of the
frame, namely `δw l = U ^ (-e l) (δ l - dc l (δx)) - e l * w l * (δU / U)` for `δ l` and `δU` for
`δU / U`. A place may use the chart if these are integral there; at infinity `U` and the `w l` must
be at most `1` and their derivatives along the column `k` at most `exp (s.length k)`; these
logarithmic bounds are the *weights*. The *multiplier* of the chart is `U ^ (C + a)`, a common
denominator for the Taylor coefficients at `X` of the auxiliary polynomial (`exists_isAuxiliary`)
of order at most `t + 1`, once it vanishes to order `t` there:
`a = poleOrder` is the pole order of that polynomial in the chart, and `C = degreeUnit` pays for
differentiation (`VanishesToOrder.clearsPoles`). The number `γ` bounds the log size of these
coefficients at infinity. -/
abbrev FrameLengths.tangentChartFamily :
    ChartFamily A (AtlasVariable (ν ⊕ ι) ⊕ InverseVariable) where
  ChartIndex := MonomialChart (ν ⊕ ι) P.exponentBound
  CoordIndex := AtlasVariable (ν ⊕ ι)
  coord σ
    | .point l => σ.coord f l
    | .scale => σ.scalePow A 1
    | .frame l k => σ.scalePow A (-σ.e l) * (X (.inl (.frame l k)) -
        ∑ j, ofBase (pderiv j (centre f σ.sheared l)) * X (.inl (.frame (.inr j) k))) -
          (σ.e l).1 • (σ.coord f l * σ.scaleLogDeriv A k)
    | .scaleLogDeriv k => σ.scalePow A 1 * σ.scaleLogDeriv A k
  coordWeight
    | .point _ | .scale => 0
    | .frame _ k | .scaleLogDeriv k => s.length k
  multiplier σ := σ.scalePow A (P.degreeUnit + P.poleOrder σ.sheared (σ.e ·))
  γ := s.coeffBound

/-- The charts `tangentChartFamily`, as an atlas with one family, on the space of triples of a point
`X`, a number `u` and a matrix `Y` of tangent vectors at `X`. Two polynomials are inverted. One is
`u`, so that negative powers make sense. The other is `det Y`, so that vanishing along the
columns gives vanishing in all directions. -/
def tangentAtlas : Atlas A (AtlasVariable (ν ⊕ ι)) InverseVariable where
  J := Unit
  den
    | .scale => X .scale
    | .frame => det (of fun l k ↦ X (.frame l k))
  chartFamily _ := s.tangentChartFamily f

variable {f s}

/-! ### Sizes -/

variable {S : Set A}

omit [Fintype κ] in
theorem MonomialChart.natAbs_e_le {r : ℕ} (σ : MonomialChart κ r) (l : κ) :
    (σ.e l : ℤ).natAbs ≤ r := by grind

/-- Let the equations come from integer polynomials of size `H` (degree at most `H`, `ℓ¹`-norm at
most `2 ^ H`) in the variables and constants from `S`. Then the coordinates of each chart, that is
`U`, the `w l` and their derivatives, have size `P.atlasSize` over `S`. -/
theorem coord_mem_smallPolysOver (hf : ∀ i, f i ∈ smallPolysOver P.H S ι) (i) :
    (s.tangentChartFamily f).coord σ i ∈ smallPolysOver P.atlasSize S _ := by
  -- They are sums and products of variables and of three kinds of pieces, each of small size.
  -- The powers of the scale.
  have e_le (l) : (σ.e l).1.natAbs ≤ P.growthScale 0 :=
    (σ.natAbs_e_le l).trans P.exponentBound_le_growthScale_zero
  have power_mem (l) : σ.scalePow A (-σ.e l) ∈ smallPolysOver (P.growthScale 0) S _ :=
    unitVarPow_mem_smallPolysOver _ (by simpa using e_le l)
  have scale_mem : σ.scalePow A 1 ∈ smallPolysOver (P.growthScale 0) S _ :=
    unitVarPow_mem_smallPolysOver _ (P.growthScale.one_le 0)
  -- The centre and its derivatives, of which there are at most `growthScale 0`.
  have centre_mem (l) : centre f σ.sheared l ∈ smallPolysOver (P.growthScale 0) S ι :=
    match σ.sheared, l with
    | true, .inl i => smallPolysOver_mono P.H_le_growthScale_zero subset_rfl (hf i)
    | true, .inr _ | false, _ => zero_mem_smallPolyValues
  have value_mem (l) : (ofBase (centre f σ.sheared l) : R) ∈ smallPolysOver (P.growthScale 0) S _ :=
    rename_mem_smallPolysOver (centre_mem l) _
  have derivative_mem (l j) :
      (ofBase (pderiv j (centre f σ.sheared l)) : R) ∈ smallPolysOver (P.growthScale 1) S _ :=
    rename_mem_smallPolysOver (pderiv_mem_smallPolysOver (centre_mem l) j) _
  have card_le : card ι ≤ P.growthScale 0 := P.card_right_le_growthScale_zero
  -- The variables or zeros `δU / U`.
  have rate_mem (k) : σ.scaleLogDeriv A k ∈ smallPolysOver (P.growthScale 0) S _ := by
    cases eq : σ.moving <;> simp only [MonomialChart.scaleLogDeriv, eq, cond] <;> small
  -- Write out each of the four kinds of coordinates in these pieces.
  cases i <;> simp only [MonomialChart.coord, zsmul_eq_mul] <;> small

/-- **Width of the atlas.** The width (`Atlas.width`: the number of variables plus the number of
pairs of a chart and one of its coordinates, up to small terms) is at most `P.atlasSize`. -/
theorem width_tangentAtlas_le : (tangentAtlas f s).width ≤ P.atlasSize := by
  -- The variables are `n` coordinates, `u`, `n ^ 2` entries of the frame and `n` derivatives of
  -- `u`. Each chart has as many coordinates.
  have card_le := P.card_le_growthScale_zero
  set n := card (ν ⊕ ι)
  have card_eq : card (AtlasVariable (ν ⊕ ι)) = n + (1 + (n * n + n)) := by
    simp [n, ← card_congr (proxy_equiv% (AtlasVariable (ν ⊕ ι)))]
  calc _ = 2 + card (AtlasVariable (ν ⊕ ι)) + 1 + 2 +
        card (MonomialChart (ν ⊕ ι) P.exponentBound) * (card (AtlasVariable (ν ⊕ ι)) + 2) := rfl
    _ ≤ P.atlasSize := by
        rw [card_eq]
        small [card_monomialChart_le P]

/-- **Size of the atlas.** Let the equations have size `H` over the constants `S` (`smallPolysOver`:
degree and log norm). Then the two inverted polynomials, the coordinates of the charts and their
multipliers have size at most `P.atlasSize` over `S`. -/
theorem sizeLE_tangentAtlas (hf : ∀ i, f i ∈ smallPolysOver P.H S ι) :
    (tangentAtlas f s).SizeLE P.atlasSize S := by
  -- Each size is a polynomial of low degree in the parameters.
  have card_le := P.card_le_growthScale_zero
  have den_mem : ∀ j, (tangentAtlas f s).den j ∈ smallPolysOver P.atlasSize S _
    | .scale => mem_smallPolyValues_of_mem (.inr ⟨_, rfl⟩)
    | .frame => det_mem_smallPolyValues_of_le (fun _ _ ↦ X_mem_smallPolysOver _) (by small)
  -- The multiplier of a chart is a power of the scale.
  have exponent_le (σ : MonomialChart (ν ⊕ ι) P.exponentBound) :
      (P.degreeUnit + P.poleOrder σ.sheared (σ.e ·) : ℤ).natAbs ≤ P.atlasSize :=
    calc _ ≤ P.degreeUnit + (P.poleOrder σ.sheared (σ.e ·)).natAbs := Int.natAbs_add_le ..
      _ ≤ P.atlasSize := by
          small [P.degreeUnit_le_growthScale_zero, P.natAbs_poleOrder_le σ.sheared σ.natAbs_e_le]
  exact
    { den := den_mem
      coord _ σ := coord_mem_smallPolysOver σ hf
      mult _ σ := unitVarPow_mem_smallPolysOver _ (exponent_le σ) }

end LogTangent
