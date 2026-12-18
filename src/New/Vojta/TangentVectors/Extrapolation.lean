import New.Vojta.TangentVectors.Atlas
import New.Vojta.TangentVectors.AuxiliaryPolynomial
import New.Vojta.TangentVectors.Hypersurface

/-!
# Raising the order of vanishing of the auxiliary polynomial

This file is the extrapolation step of the short tangent theorem, in characteristic `p`. The scheme
is that of transcendence theory: auxiliary polynomial, extrapolation, elimination. The Witt
vanishing theorem replaces a point of the tangent atlas (`Atlas`) by a *vanishing chain* `Z`
(`VanishingChain`): values `Z.x` in Witt vectors over an algebra `Z.S` over `𝔽̄_p` for the
variables `X = (y, x)`, `u`, the frame `Y`, …, a map `Z.σ` for the coefficients, and sets
`Z.T 0, Z.T 1, …` of real valuations `v`. Each `v` comes with a bound `h` (not a height): `j`-th
components have value at most `exp (h p ^ j)`. An element `G` *decays to order `k`* if
`v(G) ≤ exp (-k h p ^ m)` (`decayGE`). The chain encodes the product formula: a polynomial of degree
at most `jetDegreeBound` whose poles the multipliers of the charts clear on `T t` (`ClearsPoles`)
decays to that order on `T (t + 1)`.

Main result (`hasIntegralPolynomial_tangentAtlas`, used in `Minima`): let `p > jetDegreeBound`, and
let the equations have degree at most `H`. Given coordinates of `x` that are all but `n` of the
`X l`, a nonconstant polynomial of bounded degree in their first components has no pole on
`T (n M + 1)`. By induction the auxiliary polynomial `Q`, of degree at most `M` in each vector,
vanishes to order `t` on `T t`, which means that its Taylor coefficients of order below `t` decay
(`JetPoint.vanishesToOrder`). Schwarz's lemma (`Jet.Schwarz`) clears the poles of the next
coefficients along `Y` that are not too large at infinity, so they decay on `T (t + 1)`, and by
`Jet.Taylor` no others matter. At `t = n M + 1` apply `Jet.Elimination`. Here `s` lists bounds for
the lengths of the columns of `Y`, the `j` least raised to a cutoff, and `n = N - j`; `g` is a
valuation with its bound, `Z.σ` the map above, the type `σ` indexes chosen coordinates, and in
Schwarz's lemma `exp (-σ)` is a radius; `M ≪ atlasSize ≪ jetDegreeBound` (see `Parameters`).
-/

open MvPolynomial WittJet WittVanishing Fintype Size Matrix Valuation

noncomputable section

namespace LogTangent

variable {A ν ι σ : Type} [CommRing A] [Fintype ν] [Fintype ι] [DecidableEq ν]
  [DecidableEq ι] {f : ν → MvPolynomial ι A} {P : ShortTangentParameters (ν ⊕ ι)}
  {j : ℕ} {s : FrameLengths P j}

variable (f s) in
/-- A vanishing chain of the tangent atlas (a Witt vector point in characteristic `p` with its sets
of valuations, `Atlas.VanishingChain`), together with an auxiliary polynomial `Q`. Truncated Witt
vectors play the role of jets of order `m`, whence the name. The chain has length `targetOrder + 1`,
one more than the order `n M + 1` to be reached, and applies to functions of degree
`jetDegreeBound`, a bound for all degrees that occur. This is the setting of the induction on the
order of vanishing of `Q`. -/
structure JetPoint extends
    (tangentAtlas f s).VanishingChain (P.jetOrder + 1) (P.targetOrder j + 1) P.jetDegreeBound where
  /-- The auxiliary polynomial, in the first `m + 1` Witt coordinates of `X = (y, x)`. -/
  Q : JetRing 𝔽̄_[p] (ν ⊕ ι) (P.jetOrder + 1)
  /-- The centres of the charts, `0` and `(f(x), 0)`, have degree at most `H`. -/
  totalDegree_le : ∀ sheared l, (map σ (centre f sheared l)).totalDegree ≤ P.H
  /-- At each centre `Q` has the degree bound `degree` and the poles `poleOrder`. -/
  isAuxiliary : ∀ sheared, IsAuxiliary p (P.degree sheared) (P.poleOrder sheared)
    (pullback _ (graphShear fun l ↦ map σ (centre f sheared l)) Q)
  /-- The exponents of all charts are less than `p`. -/
  exponentBound_lt : P.exponentBound < p

namespace JetPoint

variable (Z : JetPoint f s) (g : BoundedValuation (P.jetOrder + 1) Z.x)
  (χ : MonomialChart (ν ⊕ ι) P.exponentBound) {t : ℕ}

/-- The coordinates `X = (y, x)` of the point, with one `y i` for each equation `f i`. -/
abbrev point (l : ν ⊕ ι) : WittVector Z.p Z.S := Z.x (.inl (.point l))

/-- The frame `Y`: the matrix whose columns are the tangent vectors at `X` along which `Q` is
expanded. -/
abbrev frame : Matrix (ν ⊕ ι) (ν ⊕ ι) (WittVector Z.p Z.S) := of fun l k ↦ Z.x (.inl (.frame l k))

/-- The expansion of the auxiliary polynomial in the frame: `Q(X + Y ζ)` as a polynomial in the
coordinates of new Witt vectors `ζ k`, one for each column. -/
abbrev expansion : JetRing Z.S (ν ⊕ ι) (P.jetOrder + 1) := frameExpansion Z.point Z.frame Z.Q

/-- The Witt vector `u` of the point, whose powers rescale the coordinates in the charts
`X = c + u ^ e w`. It is a unit, as the atlas has a variable for its inverse. -/
def scaleUnit : (WittVector Z.p Z.S)ˣ := .mkOfMulEqOne (Z.x (.inl .scale)) (Z.x (.inr .scale))
  (by simpa [tangentAtlas] using Z.isPoint .scale)

@[simp] theorem value_scalePow (n : ℤ) :
    Z.value (χ.scalePow _ n) = (χ.scale Z.scaleUnit ^ n).val :=
  eval₂_unitVarPow _ n _ Z.scaleUnit rfl rfl

@[simp] theorem value_ofBase (q) : Z.value (ofBase q) = valueAt (Z.point ∘ .inr) (map Z.σ q) :=
  (eval₂_rename ..).trans (eval₂_map ..).symm

/-- The derivatives of `U` and `w` along the columns of the frame, as coordinates of the chart, are
those that Schwarz's lemma is stated for (`coordDeriv`). -/
theorem value_coord_eq_coordDeriv (o : Option _) (k) :
    Z.value ((s.tangentChartFamily f).coord χ (o.elim (.scaleLogDeriv k) (.frame · k))) =
    coordDeriv (χ.e ·) (fun l ↦ map Z.σ (centre f χ.sheared l)) (χ.scale Z.scaleUnit)
      Z.point (Z.frame · k) (Z.value (χ.scaleLogDeriv _ k)) o := by
  -- Both sides are Leibniz's rule for `U` and for `w = U ^ (-e) (X - c)`.
  have cast (e : ℤ) : Z.value e = e := map_intCast (eval₂Hom _ _) e
  cases o <;> simp [cast, coordDeriv, chartCoord, MonomialChart.coord, pderiv_map, mul_left_comm]

/-- The first component `U₀` of the scale satisfies `|log v(U₀)| ≤ h`, for the bound `h` of the
point at the valuation, since `u` and its inverse are variables of the atlas. -/
theorem abs_log_scale_le : |Real.log (g.v ((χ.scale Z.scaleUnit).val.coeff 0))| ≤ g.bound := by
  rw [MonomialChart.scale]
  cases χ.scaled
  · simp
  · have large : Real.exp (-g.bound) ≤ g.v (Z.scaleUnit.val.coeff 0) :=
      (g.le (.inr .scale)).exp_neg_le_of_mul_eq_one Z.scaleUnit.mul_inv
    exact abs_le.2 ⟨by simpa using Real.log_le_log (Real.exp_pos _) large,
      (g.le (.inl .scale)).log_le g.bound.coe_nonneg⟩

/-- `Q` vanishes approximately to order `t` at the point: at the valuation `g`, with its bound `h`,
the Taylor coefficients of order below `t p ^ m` have value at most
`exp (-(jetDegreeBound - atlasSize) h p ^ m)`. The `j`-th component of a vector counts `p ^ j` in
the order, so one unit `p ^ m` is the order of the last component, or of the `p ^ m`-th power of the
first. The term `atlasSize`, much smaller than `jetDegreeBound`, allows for inverting the frame. -/
abbrev VanishesToOrder (t : ℕ) : Prop :=
  g.v.HasOrderAt Z.point (t * Z.p ^ P.jetOrder)
    ((P.atlasSize - P.jetDegreeBound) * g.bound * Z.p ^ P.jetOrder) Z.Q

/-- `Q` has degree at most `M` in each vector, as the shear at the centre `0` is the identity. -/
theorem degree_le : ∀ α ∈ Z.Q.support, ∀ l, multidegree Z.p α l ≤ P.M * Z.p ^ P.jetOrder := by
  simpa [centre, graphShear, pullback, eval_genericWittPoint, MvPolynomial.map_id] using
    (Z.isAuxiliary false).degree_le

/-- The total degree of `Q`, at most `N M` for `N` vectors, is within `atlasSize`. -/
theorem Q_mem : Z.Q ∈ totalWeightLE Z.p 𝔽̄_[Z.p] _ (P.atlasSize * Z.p ^ P.jetOrder) := by
  have degree_le : card (ν ⊕ ι) * P.M ≤ P.atlasSize := by
    small [P.card_le_growthScale_zero, P.degree_le_growthScale_zero false]
  exact weightLE_mono (by grw [← degree_le, mul_assoc])
    (mem_totalWeightLE_of_multidegree_le Z.degree_le)

variable {Z g} in
/-- **A zero of order `t` makes `Q` small on discs.** Let `Q` vanish to order `t` at a valuation
with the bound `h`. On the disc of Witt vectors of radius `ε = exp (-R h)` about `X`
(`wittDiscNorm`) the Gauss norm of `Q` is at most `(exp (atlasSize * h) * ε ^ t) ^ p ^ m`, as long
as `t R ≤ jetDegreeBound`, so that the low coefficients obey this bound too. -/
theorem VanishesToOrder.mem_ball (order_ge : Z.VanishesToOrder g t) {R : ℕ}
    (hR : t * R ≤ P.jetDegreeBound) :
    Z.Q ∈ (g.v.wittDiscNorm Z.point (-(R * g.bound))).ball 𝔽̄_[Z.p]
      ((P.atlasSize * g.bound - t * (R * g.bound)) * Z.p ^ P.jetOrder) := by
  -- On the unit disc the degree of `Q` gives the bound `exp c`. Apply Schwarz's lemma.
  let θ := t * Z.p ^ P.jetOrder
  let c : ℝ := P.atlasSize * g.bound * Z.p ^ P.jetOrder
  have unit_disc : Z.Q ∈ (g.v.wittDiscNorm Z.point 0).ball 𝔽̄_[Z.p] c :=
    ball_mono (le_of_eq (by push_cast; ring)) <| mem_ball_wittDiscNorm_of_mem_totalWeightLE
      g.bound.coe_nonneg (fun _ ↦ g.le _) g.bound.coe_nonneg Z.Q_mem
  have low_terms : g.v.HasOrderAt Z.point θ (c - θ * (R * g.bound)) Z.Q := by
    -- The error of `order_ge` is `c - jetDegreeBound * g.bound * p ^ m`.
    refine order_ge.mono ?_
    grw [← hR]
    exact le_of_eq (by push_cast [θ]; ring)
  exact ball_mono (le_of_eq (by push_cast [θ]; ring)) (low_terms.mem_ball (by positivity) unit_disc)

variable {Z g} in
/-- **Schwarz's lemma in a chart.** Let `Q` vanish to order `t < targetOrder` at the valuation `g`.
Take a chart `X = c + U ^ e w` in which the `i`-th Witt components of `U` and `w` are at most
`exp (a p ^ i)`, `a > 0`, and those of their derivatives along the `k`-th column of the frame `Y` at
most `exp (ℓ k * p ^ i)`, `ℓ k = a + β * length k` (`FrameLengths.length`). Put `m = jetOrder`,
`L = log |U₀|`, `C = degreeUnit` and `σ = C (a - L / 2)`; at the radius `exp (-σ) < 1` the chart is
close to its differential. Then on
the polydisc `|ζ k| ≤ exp (-(σ + ℓ k))` the norm of `Q(X + Y ζ)` is at most
`(exp (D a) * exp (-σ) ^ (t - 1) / |U₀| ^ d) ^ p ^ m`. Here `d` is the pole order of `Q` in the
chart, and `D = atlasSize` bounds `t C` and the degree of `Q` in `U` and `w`. -/
theorem VanishesToOrder.expansion_mem_ball (order_ge : Z.VanishesToOrder g t)
    (ht : t + 1 ≤ P.targetOrder j) {β a L σ : ℝ} (ha : 0 < a)
    (le : ∀ i, g.v.WittSizeLE 𝔽̄_[Z.p] (P.jetOrder + 1)
      (β * (s.tangentChartFamily f).coordWeight i + a)
      (Z.value ((s.tangentChartFamily f).coord χ i)))
    (hL : L = Real.log (g.v ((χ.scale Z.scaleUnit).val.coeff 0)))
    (hσ : σ = P.degreeUnit * (a - L / 2)) :
    Z.expansion ∈ (g.v.polydiscNorm Z.p _ fun k ↦ -(σ + (a + β * s.length k))).ball 𝔽̄_[Z.p]
      ((P.atlasSize * a - (t - 1) * σ - P.poleOrder χ.sheared (χ.e ·) * L) *
        Z.p ^ P.jetOrder) := by
  -- On a tiny disc `Q` has order `t`, and one unit of order pays for the pole `U ^ d`. Then
  -- `schwarz_lemma_chart` carries the order `t - 1` to the radius `exp (-σ)`.
  let U := χ.scale Z.scaleUnit
  let d := P.poleOrder χ.sheared (χ.e ·)
  let q : ℝ := Z.p ^ P.jetOrder -- one unit of order
  have point : ∀ o, g.v.WittSizeLE 𝔽̄_[Z.p] (P.jetOrder + 1) a
      (chartCoord (χ.e ·) (fun l ↦ map Z.σ (centre f χ.sheared l)) U Z.point o)
    | none => by simpa using! le .scale
    | some l => by simpa [MonomialChart.coord, chartCoord] using le (.point l)
  have deriv_le (o : Option _) (k) :
      g.v.WittSizeLE 𝔽̄_[Z.p] (P.jetOrder + 1) (a + β * s.length k)
        (Z.value ((s.tangentChartFamily f).coord χ (o.elim (.scaleLogDeriv k) (.frame · k)))) :=
    (le _).mono (by cases o <;> exact (add_comm ..).le)
  simp only [Z.value_coord_eq_coordDeriv] at deriv_le
  -- The radius `exp (-σ)` is small enough.
  have pos : 0 < a - L / 2 := by linarith [hL.trans_le ((point none).log_le ha.le)]
  have lt_σ : (2 * P.H + 3) * ((P.exponentBound + 1 + P.jetOrder) * (2 * a - L)) < σ := by
    rw [hσ]
    refine (mul_lt_mul_of_pos_right (Nat.cast_lt.2 P.mul_lt_degreeUnit) pos).trans_eq' ?_
    push_cast
    ring
  -- As `|L| ≤ h`, the pole `U ^ d` costs at most `D h`, and `t σ` is at most `D (a + h)`.
  let h : ℝ := g.bound
  let D := P.atlasSize
  have L_le : |L| ≤ h := hL ▸ Z.abs_log_scale_le g χ
  have d_le : d.natAbs ≤ P.growthScale 3 := P.natAbs_poleOrder_le _ χ.natAbs_e_le
  have t_le : t + 1 ≤ P.growthScale 2 := ht.trans (P.targetOrder_le_growthScale_two _)
  have d_le_D : d.natAbs ≤ D := by small
  have tC_le_D : t * P.degreeUnit ≤ D := by small [P.degreeUnit_le_growthScale_zero]
  have pole_le : d * L ≤ D * h := by
    grw [le_abs_self (d * L), abs_mul, L_le, ← d_le_D]
    simp
  have mul_le : t * σ ≤ D * (a + h) :=
    calc t * σ = (t * P.degreeUnit : ℕ) * (a - L / 2) := by rw [hσ, Nat.cast_mul, mul_assoc]
      _ ≤ D * (a + h) := by
          gcongr ?_ * ?_
          · exact_mod_cast tC_le_D
          · linarith [neg_le_abs L, abs_nonneg L]
  -- At the tiny radius `exp (-ρ)` one unit of order pays for these losses. So on this disc
  -- `U ^ d Q` has order `t - 1`, up to a factor `exp μ`.
  let ρ := (3 * D : ℕ) * h
  let μ := D * a * q
  have tiny : Z.Q ∈ (g.v.wittDiscNorm Z.point (-ρ)).ball 𝔽̄_[Z.p]
      (μ - (t - 1) * q * (σ + ρ) - d * L * q) := by
    have allowed : t * (3 * D) ≤ P.jetDegreeBound := P.le_jetDegreeBound
    have order_t : Z.Q ∈ (g.v.wittDiscNorm Z.point (-ρ)).ball 𝔽̄_[Z.p] ((D * h - t * ρ) * q) :=
      order_ge.mem_ball allowed
    refine ball_mono ?_ order_t
    have σ_nonneg : 0 ≤ σ := hσ ▸ by positivity
    calc (D * h - t * ρ) * q
      _ ≤ (D * a - (t - 1) * (σ + ρ) - d * L) * q := by
          gcongr ?_ * q
          -- This says `D h + d L + (t - 1) σ ≤ ρ + D a`, where `ρ = 3 D h`.
          push_cast [ρ]
          linarith [pole_le, mul_le, σ_nonneg]
      _ = μ - (t - 1) * q * (σ + ρ) - d * L * q := by ring
  -- At the centre `Q` becomes `Q'`, of total degree at most `n`. Cleared of its pole, it has degree
  -- at most `|d| + (r + 1) n ≤ D` in `U` and `w`. So `μ = D a q` bounds it on the unit disc.
  let Q' := pullback _ (graphShear fun l ↦ map Z.σ (centre f χ.sheared l)) Z.Q
  have pole : HasPoleOrderLE Z.p d (χ.e ·) Q' :=
    (Z.isAuxiliary _).pole _ fun l ↦ (χ.natAbs_e_le l).trans_lt Z.exponentBound_lt
  let n := card (ν ⊕ ι) * P.degree χ.sheared
  have degree : Q' ∈ totalWeightLE Z.p 𝔽̄_[Z.p] _ (n * Z.p ^ P.jetOrder) := by
    simpa only [n, mul_assoc] using mem_totalWeightLE_of_multidegree_le (Z.isAuxiliary _).degree_le
  have le_D : d.natAbs + (P.exponentBound + 1) * n ≤ D := by
    small [P.exponentBound_le_growthScale_zero, P.card_le_growthScale_zero,
      P.degree_le_growthScale_zero χ.sheared]
  have schwarz : Z.expansion ∈ (g.v.polydiscNorm Z.p _ fun k ↦ -(σ + (a + β * s.length k))).ball
      𝔽̄_[Z.p] (μ - (t - 1) * q * σ - d * L * q) := by
    subst hL
    exact schwarz_lemma_chart (by simp) P.H_pos (Z.totalDegree_le _) χ.natAbs_e_le
      deriv_le ha.le (coord := point) (hσ := lt_σ) (pole := pole) (degree := degree)
      (hρ := by positivity) (hb := le_D) (hμ := show μ = D * a * q from rfl) (hQ := tiny)
  have bound_eq : μ - (t - 1) * q * σ - d * L * q = (D * a - (t - 1) * σ - d * L) * q := by ring
  exact bound_eq ▸ schwarz

variable {Z g} in
/-- **Order `t` at the point clears the poles of the coefficients of order up to `t + 1`.** Let `Q`
vanish to order `t < targetOrder j` at the valuation `g`. Let `G` be the coefficient of the monomial
with exponents `I` in `Q(X + Y ζ)` (`expansion`). In units of `p ^ m`, let `I` have order at most
`t + 1` (`low`), and weight at most `M ∑ excess` if `ζ k` weighs `s.excess k` (`light`; see
`FrameLengths.coeffBound`). Then the multipliers clear the poles of `G` at `g` (`ClearsPoles`).
In the simplest case: in a chart `X = c + U ^ e w` in which `U`, `w` and their derivatives along `Y`
are integral at `g`, the product `Ū ^ (C + d) G` is integral. Here `Ū = U₀ ^ p ^ m`,
`C = degreeUnit`, and `d` is the pole order of `Q` in the chart. -/
theorem VanishesToOrder.clearsPoles (order_ge : Z.VanishesToOrder g t)
    (ht : t + 1 ≤ P.targetOrder j) {I}
    (low : monomialWeight Z.p I ≤ ((t + 1 : ℕ) * Z.p ^ P.jetOrder : ℝ))
    (light : I.weight (coordWeight Z.p _ (s.excess · : _ → ℝ)) ≤
      (P.M * Z.p ^ P.jetOrder) • ∑ k, (s.excess k : ℝ)) :
    (s.tangentChartFamily f).ClearsPoles (P.jetOrder + 1) P.jetDegreeBound Z.σ Z.x g.v
      (Z.expansion.coeff I) := by
  -- The simplest case: put `ε = |U₀| ^ (C / 2)` and write sizes to the power `1 / p ^ m`. On a tiny
  -- disc of radius `η` the polynomial `Q` is about `η ^ t`. One factor `η` absorbs `Ū ^ d` and the
  -- powers of `ε` that Schwarz's lemma asks for, so `Ū ^ d Q(X + Y ζ)` is at most `ε ^ (t - 1)` for
  -- `|ζ| ≤ ε`. By Cauchy's estimate `Ū ^ d G` is at most `ε ^ (t - 1) / ε ^ (t + 1)`, and `Ū ^ C`
  -- has the size `ε ^ 2`. In general `ε = exp (-σ)`; in this proof `σ` is this real number. The
  -- coordinates of the chart have size `a > 0`, plus `β` times their weights.
  refine .of_pos fun χ β hβ a ha le ↦ ?_
  let U := χ.scale Z.scaleUnit
  let L := Real.log (g.v (U.val.coeff 0)) -- the logarithm of `|U₀|`
  let C := P.degreeUnit -- the multiplier is `U ^ (C + d)`
  let d := P.poleOrder χ.sheared (χ.e ·) -- the pole order of `Q` in the chart `χ`
  let σ := C * (a - L / 2)
  let q : ℝ := Z.p ^ P.jetOrder -- one unit of order
  let γ := s.coeffBound
  simp only [Z.value_scalePow]
  -- What `ClearsPoles` asks for in the chart `χ`:
  show WittVector.ghostComponent P.jetOrder (U ^ (C + d : ℤ)).val * Z.expansion.coeff I ∈
    g.v.ball 𝔽̄_[Z.p] ((β * γ + P.jetDegreeBound * a) * q)
  let B := (P.atlasSize * a - (t - 1) * σ - d * L) * q
  have schwarz : Z.expansion ∈
      (g.v.polydiscNorm Z.p _ fun k ↦ -(σ + a + β * s.length k)).ball 𝔽̄_[Z.p] B := by
    simpa only [add_assoc] using order_ge.expansion_mem_ball χ ht ha le rfl rfl
  -- A length is the cutoff plus the excess, so the lengths give the monomial a weight of at most
  -- `γ`.
  have length_le : I.weight (coordWeight Z.p _ s.length) ≤ γ * q := by
    grw [weight_coordWeight_add, weight_coordWeight_const, nsmul_eq_mul, light, low, ht]
    exact le_of_eq (by push_cast [γ, FrameLengths.coeffBound, nsmul_eq_mul]; ring)
  have σ_nonneg : 0 ≤ σ := by
    have L_le : L ≤ a := WittSizeLE.log_le (by simpa using! le .scale) ha.le
    positivity [show 0 ≤ a - L / 2 by linarith]
  -- The coefficient exceeds the norm by at most the product of the inverse radii.
  have cauchy : Z.expansion.coeff I ∈
      g.v.ball 𝔽̄_[Z.p] (B + ((t + 1 : ℕ) * q * (σ + a) + β * (γ * q))) :=
    coeff_mem_ball_of_weight_le schwarz (by positivity) hβ low length_le
  -- The multiplier is `U ^ (C + d)`. The factor `U ^ C` pays for two orders, as
  -- `2 σ = C (2 a - L)`.
  have degree_le : P.atlasSize + 2 * C + (t + 1) ≤ P.jetDegreeBound :=
    P.le_jetDegreeBound (by small [ht.trans (P.targetOrder_le_growthScale_two _),
      show C ≤ _ from P.degreeUnit_le_growthScale_zero])
  -- The ghost component is `Ū ^ (C + d)`, of log size `(C + d) L q`. Add the bound of `cauchy`.
  refine ghostComponent_zpow_mul_mem_ball_iff.2 (ball_mono (le_sub_iff_add_le'.2 ?_) cauchy)
  calc (C + d : ℤ) * L * q + (B + ((t + 1 : ℕ) * q * (σ + a) + β * (γ * q)))
    _ = (β * γ + (P.atlasSize + 2 * C + (t + 1) : ℕ) * a) * q := by
        push_cast
        ring
    _ ≤ (β * γ + P.jetDegreeBound * a) * q := by grw [degree_le]

/-- The Taylor coefficients of `Q` are polynomials in the variables of the atlas of degree at most
`jetDegreeBound`, so the vanishing chain applies to them. -/
theorem coeff_expansion_mem (I) :
    Z.expansion.coeff I ∈ valuesDegreeLE (P.jetOrder + 1) P.jetDegreeBound Z.x := by
  -- The entries of `X` and `Y` are variables.
  have isobaric := isIsobaricBelow_valuesWeightLE (P.jetOrder + 1) Z.x
  refine valuesDegreeLE_mono (P.le_jetDegreeBound (c := P.atlasSize)) ?_
  simpa using! coeff_frameExpansion_mem valuesWeightLE_mono zero_le_one Z.Q_mem
    (fun _ ↦ isobaric _) (fun _ _ ↦ isobaric _) I

/-- **The order of vanishing grows along the chain.** For `t ≤ targetOrder`, the auxiliary
polynomial vanishes to order `t` at every valuation of `T t`, the `t`-th of the sets that encode the
product formula (`VanishingChain`). -/
theorem vanishesToOrder (ht : t ≤ P.targetOrder j) : ∀ g ∈ Z.T t, Z.VanishesToOrder g t := by
  induction t with
  | zero => simp [HasSmallTerms]
  | succ t ih =>
  -- On `T t` the charts clear the coefficients of the light monomials of order at most `t + 1`, so
  -- these decay on `T (t + 1)`.
  intro g hg
  have small : HasSmallLightTerms g.v Z.point Z.frame (s.excess · : _ → ℝ) (P.M * Z.p ^ P.jetOrder)
      ((t + 1) * Z.p ^ P.jetOrder) (-(P.jetDegreeBound * g.bound) * Z.p ^ P.jetOrder) Z.Q := by
    refine hasSmallLightTerms_iff.2 fun J low light ↦ ?_
    have clears (g') (hg' : g' ∈ Z.T t) : (s.tangentChartFamily f).ClearsPoles (P.jetOrder + 1)
        P.jetDegreeBound Z.σ Z.x g'.v (Z.expansion.coeff J) :=
      (ih (by omega) g' hg').clearsPoles ht (mod_cast low.le) light
    exact (Z.cleared () t _ (Z.coeff_expansion_mem J) clears).1 g hg
  -- No others matter. The entries of the frame and the inverse of its determinant are variables of
  -- the atlas, so of size `g.bound`.
  have inverse : Z.frame.det * Z.x (.inr .frame) = 1 := by
    simpa only [tangentAtlas, eval₂_det_X] using! Z.isPoint .frame
  have det_large : Real.exp (-g.bound) ≤ g.v (Z.frame.det.coeff 0) :=
    (g.le _).exp_neg_le_of_mul_eq_one inverse
  refine (hasOrderAt_of_light g.bound.coe_nonneg Z.degree_le (fun _ _ ↦ g.le _) (by simp) small
    det_large).mono ?_
  -- It remains to compare the errors. That of `small` has grown by a multiple of `g.bound * p ^ m`
  -- that is polynomial in `N`, `M` and `m`, so within the allowance `atlasSize`.
  set N := card (ν ⊕ ι)
  let loss := (N + 1) * (N * P.M) * ((P.jetOrder + 1) * (2 * N + 1))
  have loss_le : loss ≤ P.atlasSize := by
    unfold loss
    small [P.card_le_growthScale_zero, P.degree_le_growthScale_zero false,
      P.jetOrder_le_growthScale_zero]
  calc _ = (loss - P.jetDegreeBound : ℝ) * g.bound * Z.p ^ P.jetOrder := by
        push_cast [loss]
        ring
    _ ≤ _ := by gcongr

end JetPoint

/-- **The relation among the coordinates.** Let the equations `f` have degree at most `H`, and let
`e` select some coordinates of `x`, all but `n` of those of `X = (y, x)`. Take a vanishing
chain of the tangent atlas in characteristic `p > jetDegreeBound`. Then some nonconstant polynomial
over `𝔽̄_p`, taken at the first components of the selected Witt vectors, has no pole on
`T (n M + 1)` (`HasIntegralPolynomial`). Its degree is at most `jetDegreeBound ^ (j - 1)` if `j`
coordinates are selected, so `1` for one coordinate (`relationDegree`). -/
theorem hasIntegralPolynomial_tangentAtlas [Fintype σ] [Nonempty σ] {s : FrameLengths P (card σ)}
    (e : σ ↪ ι) (hf : ∀ i, (f i).totalDegree ≤ P.H)
    (𝒯 : (tangentAtlas f s).VanishingChain (P.jetOrder + 1) (P.targetOrder (card σ) + 1)
      P.jetDegreeBound)
    (hp : P.jetDegreeBound < 𝒯.p) :
    𝒯.HasIntegralPolynomial (.point ∘ .inr ∘ e) (P.relationDegree (card σ)) := by
  -- Choose `Q`, raise its order along the chain, and eliminate all but the selected coordinates.
  classical
  have exponent_le : P.exponentBound ≤ P.jetDegreeBound :=
    P.le_jetDegreeBound (by small [P.exponentBound_le_growthScale_zero])
  have centre_le (sheared l) : (map 𝒯.σ (centre f sheared l)).totalDegree ≤ P.H :=
    (totalDegree_map_le _ _).trans (by cases sheared <;> cases l <;> simp [centre, hf])
  obtain ⟨Q, Q_ne, hQ⟩ := P.exists_isAuxiliary (c := fun s l ↦ map 𝒯.σ (centre f s l))
    (origin := by simp [centre, Pi.zero_def]) (centre_le true)
  let Z : JetPoint f s := ⟨𝒯, Q, centre_le, hQ, exponent_le.trans_lt hp⟩
  -- Fix the coordinates outside `e` as at a point `y` where `Q` does not vanish, and eliminate.
  let i : σ ↪ ν ⊕ ι := e.trans .inr
  obtain ⟨y, value_ne⟩ := exists_eval_ne_zero (p := Z.p) Q_ne
  let κ := eliminationDegree (card σ * (P.jetOrder + 1)) (card (ν ⊕ ι) * P.M + 1)
  have add_le : P.atlasSize + κ + 1 ≤ P.jetDegreeBound :=
    P.add_eliminationDegree_lt (card_le_of_embedding i)
  have κ_lt : κ < P.jetDegreeBound := by omega
  -- The eliminant `h` has degree at most `κ`. At a point `x` of size `c` that agrees with `y`
  -- outside `i` and a set `T`, a zero of `Q` of order `#T M + 1` with log error `-(κ + 1) c`, both
  -- in units of `p ^ m`, gives `h` the log size `-c` at the first components of `x ∘ i`
  -- (`eliminates`).
  obtain ⟨h : MvPolynomial σ 𝔽̄_[Z.p], ne_zero, totalDegree_le : h.totalDegree ≤ κ, eliminates⟩ :=
    exists_aeval_mem_ball_of_eval_ne_zero (S := Z.S) value_ne i Z.degree_le (hκ := rfl)
      (κ_lt.trans hp)
  -- After the last step `Q` has order `n M + 1`, more than its degree in the other coordinates `T`.
  let T := (Finset.univ.map i)ᶜ
  have order_eq : P.targetOrder (card σ) = T.card * P.M + 1 := by
    simp [T, Finset.card_compl, ShortTangentParameters.targetOrder]
  -- Elimination loses `κ g.bound`. What is left cancels the pole of a coordinate `t l`.
  let t (l) := (Z.point (i l)).coeff 0
  have value (g) (hg : g ∈ Z.T (P.targetOrder (card σ))) :
      aeval t h ∈ g.v.ball 𝔽̄_[Z.p] (-g.bound) := by
    have order_ge : g.v.HasOrderAt Z.point ((T.card * P.M + 1) * Z.p ^ P.jetOrder)
        (-((κ + 1) * g.bound) * Z.p ^ P.jetOrder) Q := by
      refine order_eq ▸ (Z.vanishesToOrder le_rfl g hg).mono ?_
      grw [← add_le]
      exact le_of_eq (by push_cast; ring)
    exact eliminates g.v T g.bound.coe_nonneg (fun _ ↦ g.le _) (by simp [T]) order_ge
  obtain ⟨l⟩ := ‹Nonempty σ›
  have t_mem (g : BoundedValuation (P.jetOrder + 1) Z.x) : t l ∈ g.v.ball 𝔽̄_[Z.p] g.bound :=
    (g.le _).coeff_zero_mem P.jetOrder.succ_pos
  -- `HasIntegralPolynomial` and `relationDegree` unfold to:
  show ∃ R : MvPolynomial σ 𝔽̄_[Z.p], R ≠ 0 ∧ R.coeff 0 = 0 ∧
    R.totalDegree ≤ P.jetDegreeBound ^ (card σ - 1) ∧
    ∀ g ∈ Z.T (P.targetOrder (card σ)), aeval t R ∈ g.v.ball 𝔽̄_[Z.p] 0
  obtain _ | _ := subsingleton_or_nontrivial σ
  · -- One coordinate: take `R = X l`, as `h(t l)` is not small at a pole of `t l`.
    have := uniqueOfSubsingleton l
    refine ⟨X l, X_ne_zero l, by simp, by simp, fun g hg ↦ ?_⟩
    have constant : t = fun _ ↦ t l := funext fun _ ↦ congrArg t (Subsingleton.elim ..)
    have integral : g.v (t l) ≤ 1 :=
      le_one_of_aeval_mem_ball ne_zero (t_mem g) (constant ▸ value g hg)
    simpa [mem_ball] using integral
  · -- Several coordinates: take `R = h X l`. The sizes of `h(t)` and `t l` cancel.
    have degree_le := calc (h * X l).totalDegree
      _ ≤ κ + 1 := by grw [totalDegree_mul, totalDegree_X, totalDegree_le]
      _ ≤ P.jetDegreeBound := κ_lt
      _ ≤ P.jetDegreeBound ^ (card σ - 1) := Nat.le_self_pow (Nat.sub_ne_zero_of_lt one_lt_card) _
    exact ⟨h * X l, by simpa, by simp [← constantCoeff_eq], degree_le,
      fun g hg ↦ by simpa using mul_mem_ball (value g hg) (t_mem g)⟩

end LogTangent


