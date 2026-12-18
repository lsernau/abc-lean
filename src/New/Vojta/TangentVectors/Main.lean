import New.Vojta.TangentVectors.Hypersurface
import Lib.Elimination.Derivation.Tangent
import New.Vojta.TangentVectors.Minima

/-!
# The short tangent theorem

This file proves the short tangent theorem (U), step 9 of the overview. It replaces derivations over
a number field, and steps 10 to 13 rest on it; `Defs` has the reading order and the glossary. Let
`F` be a number field, `x ∈ F ^ ι`, and `C` a set of integers of `F` of house at most `exp Λ`,
`Λ ≥ 0`. Take the vectors `u` tangent at `x` to all relations of `x` over `C` of degree at most `g`
and `ℓ¹`-norm at most `2 ^ g` (size `g`; `relationTangentSpace`). Call `u` short of log length `ℓ`
(`IsShort`) if `u / x` is integral up to a simple pole along `ord x` at each prime and at most
`exp ℓ` at infinity. For `ε > 0` there is `κ`, depending also on `g` and `ι`, such that, if `J`
bounds the heights and is large against `κ`, `Λ`, a number `R ≥ 2` and the degree and discriminant
of `F`, any `j` coordinates lie on a hypersurface of degree at most `κ` and height at most `ε J / R`
(for `j ≥ 2` this beats Siegel's lemma only if `R` is large against `κ`), or `j` independent such
`u` are short of total length at most `ε J`. The last section has the exact form,
`hasBoundedHeightRelation_or_hasShortFamily`, with `ε = 1 / B`, `ℓ = ε J` and so `J = B ℓ`. There
`g` may be huge against `B`.
If `C = ∅` and one coordinate has height above `ε J`, some such `u ≠ 0` is short of length `ε J`
(`exists_ne_zero_isShort`). For `x = (a, 1 - a)` this gives abc: `u = (c, -c)`, and the product
formula for `c / (a (1 - a))` bounds `h(a)` by the log radical plus `ε J + log 2`. (The constant of
`Abc.SlopeOne`, proved directly, is smaller.) `TangentVectors.OffHypersurfaces` uses the first
theorem, `Vojta.RelativeAbc` and `ManyTermAbc.Main` the second.

## Outline of the proof

At a first reading ignore the relations of `x` (item 4 deals with them and doubles the number of
variables): the point is `X = x`, with `N = #ι` coordinates. At each place write `X = c + U ^ e w`
with `U`, `w` integral. The *box* consists of the tangent vectors along which `U` and `w` have
integral derivatives at the primes. Let `Y` be a basis of its successive minima, of log lengths
`t₁ ≤ ⋯ ≤ t_N`. The model is the volume form `∏ dX l`, whose value on `Y` is `det Y`. At the primes
`det Y` is divisible by the covolume, of log size about `∑ t` by Minkowski's theorem, and at
infinity `log |det Y|` is at most about `∑ t`: the product formula holds with nothing to spare.
(Lengths measure `u / x`, so these sizes take `|x l|` near `1` at infinity; else both sides gain
`∑ log |x l|` there.) A polynomial `Q` does better.

What `Q` is. Over a function field take a polynomial in `X`, `X′`, `X″`, …, put `X + Y ζ` for `X`,
with new functions `ζ`, and expand in `ζ`, `ζ′`, …. For `N = 1` and `Q = X′ ^ M`, which stands for
`dX ^ M`, this is `(X′ + Y′ ζ + Y ζ′) ^ M`, and `ζ′ ^ M` has the coefficient `(det Y) ^ M`. Here
Witt coordinates replace derivatives. The Witt vanishing theorem sends the point and the entries of
`Y` to Witt vectors, the `ζ k` are new Witt vectors, one for each column `k`, and `X + Y ζ` is
formed in Witt vectors (`frameExpansion`): `(X + Y ζ)₁ = X₁ + Y₁ ζ₀ ^ p + Y₀ ^ p ζ₁ + (a carry)`.
Below, `ζ ^ I` is a monomial in the coordinates `0, …, m` of the `ζ k`, of degree `I k` in `ζ k`,
where the coordinate `i` counts `p ^ i / p ^ m`.

Why `m` is large. For `N ≥ 2` there is no wedge among polynomials in one jet. Along
`X l = U ^ e l * w l` the form `(∏ dX l) ^ M` has a pole of order `M - M ∑ e` in `U`, as `dU` occurs
once in the wedge, while for `m = 1` the product `∏ (X l)₁ ^ M` has `N M - M ∑ e`. For terms of
degree `d l` in `X l` the pole order is `a - ∑ d l * e l`, where `a` is a degree in `U₁, …, U_m`,
the higher coordinates of one vector, whatever `N` is (`AuxiliaryPolynomial.Poles`). For large `m` a
random monomial has nearly the same degree, just below `M`, in the higher coordinates of each
vector. So few linear conditions give `a ≤ M` and keep all `d l` near `M`, and Siegel's lemma gives
`Q` with about the pole of the wedge (`TangentVectors.AuxiliaryPolynomial`).

The count. Let `Q` have degree at most `M` in each variable and about the poles of `(∏ dX l) ^ M`.
If `Q` vanishes to order `s` at `X`, the coefficients of `Q(X + Y ζ)` of order up to `s + 1` are
about as divisible as `(det Y) ^ M` (Schwarz's lemma, `VanishesToOrder.clearsPoles`). Those of log
size below `M ∑ t` at infinity then vanish, and the order rises by one in each round. The
coefficient of `ζ ^ I` has log size `∑ I k * t k`. A relation among `j` coordinates needs only the
orders up to `(N - j) M + 1`, as fixing one of the other variables lowers the order by at most `M`.
Not all `I` matter: exchange the columns for unit vectors, the longest first; such a column enters
one variable of `Q`, so its degree is at most `M` (`hasOrderAt_of_light`). Some `t k` may be
negative, but `t_j > 0` unless the `j` least lengths are short; raise these to `t_j`
(`FrameLengths`). The worst `I` then puts `M` on each of the `N - j` longest columns and `1` on the
next. For `N = 2`, `j = 1` the terms with `I = (a, b)`, `a + b ≤ M + 1`, `b ≤ M` have size at most
`t₁ + M t₂`, which is `(M - 1) t₁` below `M (t₁ + t₂)`. In general the margin is
`M (t₁ + ⋯ + t_j) - t_j`; it pays for the *surplus* that the Witt vanishing theorem asks for. So `Q`
vanishes to the order needed, unless the `j` least lengths are short.

The proof takes from earlier parts: the Witt vanishing theorem
(`WittVanishing.Atlas.exists_vanishingChain`; read `WittVanishing.Atlas.Basic` before items 2 and
3), elimination of the higher Witt coordinates (`WittJet.jet_elimination`), the count
`WittJet.exists_isAuxiliary`, and Minkowski's second theorem
(`AdelicNorm.exists_basis_isShort_sum_le_height`).

1. Choose the charts (`Atlas`, `ChartAtPlace`) and the successive minima of the box (`Box`). If the
   `j` least have a sum below `ε J`, they give the short vectors.
2. Otherwise the tangent atlas has a large surplus at the point (`Minima`). Take any vanishing chain
   of it: a Witt vector point `x̄` with sets `𝒯.T 0, 𝒯.T 1, …` of valuations. On `𝒯.T s` the
   polynomial `Q` vanishes to order `s`, up to tiny values. Then elimination leaves a nonconstant
   polynomial over `𝔽̄_p` in the `j` chosen coordinates that has no pole; for `j = 1` it has degree
   one (`Extrapolation`).
3. A chain has forgotten `x`, so item 2 is used by contradiction. Suppose that the chosen
   coordinates lie on no hypersurface of that degree and of low height. Then one more family of
   charts has a large surplus, and in its chains each such polynomial has a pole. The Witt vanishing
   theorem, applied once, to the tangent atlas with this family added, gives a chain of both,
   against item 2 (`Hypersurface`). For `j = 1` and the coordinate `ξ` the multipliers of the family
   are `1` and `ξ`, and the larger has the mean log size `h(ξ)`.
4. A point with relations needs one more device. The vectors of item 1 must be tangent, but item 2
   needs a basis of the whole affine space, as `Q` knows nothing of the relations. So tangency is
   forced by a congruence. Take relations `f` that cut out the tangent space; add a coordinate
   `y i`, with the value `0`, for each, and let the box ask for `δy ≡ df(δx)` modulo a large integer
   `q` and for `|δy| ≤ 1 / q` at infinity. A vector much shorter than `log q` has `δy = 0` by the
   product formula, so `df(δx) ≡ 0` modulo `q`. For a suitable `q` it is then tangent
   (`Congruence`).
-/

open MvPolynomial NumberField WittVanishing Real Fintype Module Function Size

namespace LogTangent

variable {F ι τ : Type} [Field F] [NumberField F] [Fintype ι] [Fintype τ]
  {x : ι → F} {n g L B R κ : ℕ} {Λ ℓ : ℝ}

/-! ### Bounds for the parameters

`P.jetOrder = 2 ^ P.logJetOrder` is the index of the last Witt coordinate, `P.H` bounds
the size of the equations, and `P.atlasSize` the degrees and counts of the tangent atlas
(`Parameters` has the table). The lemmas of this section and `exists_shortTangentParameters`
only trace how `κ` depends on the data, and can be skipped; their numerals are generous. -/

namespace ShortTangentParameters

variable (P : ShortTangentParameters ι)

/-- Let the size `P.H` of the equations be at most `l = P.logJetOrder`, the binary logarithm of the
jet order, and let `N = card ι`. Then `width 1 ^ 18 ≤ 2 ^ (2 ^ 120 (N + 1) l)`. Here `width 1`
bounds the numbers of variables and charts (local changes of variables) for one chosen coordinate,
and the Witt vanishing theorem is applied with an exponent `κ ≥ width 1 ^ 18`. The factor `2 ^ 120`
is crude; it leads to the bound for `κ` in `exists_ne_zero_isShort`. -/
theorem width_one_pow_le (hH : P.H ≤ P.logJetOrder) :
    P.width 1 ^ 18 ≤ 2 ^ (2 ^ 120 * ((card ι + 1) * P.logJetOrder)) := by
  -- Put `E = (N + 1) l`. As `H ≤ l < m`, we have `r = H m ≤ 2 ^ (2 l)`, so
  -- `r ^ (3 (N + 1)) ≤ 2 ^ (6 E)`. The number `a` and the width are fixed powers of this at most.
  set E := (card ι + 1) * P.logJetOrder
  have r_le : P.exponentBound ≤ 2 ^ P.logJetOrder * 2 ^ P.logJetOrder :=
    Nat.mul_le_mul_right _ (hH.trans Nat.lt_two_pow_self.le)
  have base_le : (P.exponentBound ^ 3) ^ (card ι + 1) ≤ 2 ^ (6 * E) := by
    grw [r_le]
    exact le_of_eq (by ring)
  -- The number `a` is the term `s = 10` of `growthScale`, and `1 + (s + 1) s = 111`.
  have size_le : P.atlasSize ≤ ((P.exponentBound ^ 3) ^ (card ι + 1)) ^ 2 ^ 111 :=
    P.growthScale_le_pow 10
  -- For one coordinate the relation has degree `1`, and `(1 + 1) ^ (1 + 2) = 8`.
  have le_sq : P.width 1 ≤ P.atlasSize ^ 2 := by
    change P.atlasSize + 8 ^ 3 ≤ _
    nlinarith only [show 8 ^ 3 ≤ P.atlasSize by small]
  calc _ ≤ 2 ^ (6 * E * (2 ^ 111 * (2 * 18))) := by
        grw [le_sq, size_le, base_le, ← pow_mul, ← pow_mul, ← pow_mul]
    -- We have `6 * 2 * 18 ≤ 2 ^ 9`.
    _ ≤ 2 ^ (2 ^ 120 * E) := Nat.pow_le_pow_right two_pos (by linarith)

/-- Let `R ≥ 2`, `Λ ≥ 0` and `κ ≥ width j ^ 18`, where `atlasSize ≤ width j` are crude bounds for
the numbers of variables and charts of the tangent atlas, the second with the family added for `j`
chosen coordinates. Let `d = [F : ℚ]` and `δ = log |disc F| / d`. Then
`atlasSize (Λ + 8 (1 + log d) + δ) ≤ R ^ κ (Λ + (1 + log d) ^ κ + δ)`. So a height bound above the
right side, the threshold of the Witt vanishing theorem, is as large as the geometry of numbers asks
(`IsZeroOfBoundedHeight.large`). -/
theorem atlasSize_mul_le {j : ℕ} (hΛ : 0 ≤ Λ) (hR : 2 ≤ R) (hκ : P.width j ^ 18 ≤ κ) :
    P.atlasSize * (Λ + logDegreeRootDiscr F) ≤ R ^ κ * (Λ + degreeDiscrError F κ) := by
  -- For the width `b` we have `atlasSize ≤ b < R ^ b` and `b + 3 ≤ κ`.
  set b := P.width j
  have two_le : 2 ≤ b := le_add_right (P.growthScale.two_le 10)
  have le_κ : b * 18 ≤ κ := (Nat.mul_le_pow (by omega) 18).trans hκ
  have size_le : P.atlasSize ≤ R ^ b := le_self_add.trans (Nat.lt_pow_self hR : b < _).le
  calc _ ≤ R ^ b * (Λ + logDegreeRootDiscr F) :=
        mul_le_mul_of_nonneg_right (mod_cast size_le) (by positivity [one_le_logDegreeRootDiscr F])
    _ ≤ _ := pow_mul_add_logDegreeRootDiscr_le hΛ hR (by omega)

end ShortTangentParameters

/-! ### Short vectors or a relation

The letters `g`, `L`, `B`, `R`, `κ` are natural numbers, and `τ` is the index type of the
`j = card τ` chosen coordinates `x ∘ e`. The number `0 < g ≤ 2 ^ 2 ^ L` is the size of the
relations, and so the size `H` of the equations `f`. The short vectors will have total length `ℓ`,
the relation will have height `ℓ / R`, and `J = B ℓ` bounds the heights of the point. The proof
finds vectors of length `ℓ` if `W ≤ k ℓ`, where `k` is the precision and `W` is large against the
heights; so `k` must be large against `B`. First `g`, `B` and the dimension fix the parameters `P`
(`exists_shortTangentParameters`), then `P` bounds the number of variables and charts of the tangent
atlas with the family added to it (`width`), and this says how large `B ℓ` must be. The class
`HasSmallInterpolants F`, the arithmetic input of the Witt vanishing theorem, holds for every number
field. The hypotheses on `Λ` and `C` stand in a `variable` line below. -/

/-- **The choice of the parameters.** Let `x` have at most `n` coordinates, `n, B > 0`, and let the
size `g > 0` of its relations be at most `2 ^ (2 ^ L n)`. To get vectors whose length is the share
`1 / B` of the height, take the precision `k = 8 B (n + 1) ^ 5` (the factor by which the proof gains
on its scale `W`; the statement keeps the lower bound `8 B (card ι + 1) ^ 5`) and the size `H = g`.
Then the index `m = 2 ^ l` of the last Witt coordinate can be chosen with
`n ≤ l = logJetOrder ≤ 10 ^ 9 B ^ 2 n ^ 12 (L + 1)`. So `g` enters `l` only through its double
logarithm. -/
theorem exists_shortTangentParameters (card_le : card ι ≤ n) (hn : 0 < n) (hB : 0 < B)
    (g_pos : 0 < g) (hg : g ≤ 2 ^ (2 ^ L * n)) : ∃ P : ShortTangentParameters (ι ⊕ ι), P.H = g ∧
      8 * B * (card ι + 1) ^ 5 ≤ P.precision ∧ n ≤ P.logJetOrder ∧
      P.logJetOrder ≤ 10 ^ 9 * B ^ 2 * n ^ 12 * (L + 1) := by
  let k := 8 * B * (n + 1) ^ 5
  have le_k : 8 * (n + 1) ≤ k := Nat.le_of_dvd (by positivity) ⟨B * (n + 1) ^ 4, by ring⟩
  have k_le : k ≤ 8 * B * (2 * n) ^ 5 := by grw [← show n + 1 ≤ 2 * n by omega]
  have N_le : card (ι ⊕ ι) + 1 ≤ 3 * n := by grind [card_sum]
  have g_le : g ≤ 2 ^ (2 ^ L * k) := hg.trans (by grw [show n ≤ k by omega])
  obtain ⟨P, hH, hk, l_le⟩ :=
    ShortTangentParameters.exists_logJetOrder_le (κ := ι ⊕ ι) g_pos g_le (by grind [card_sum])
  refine ⟨P, hH, by grw [card_le, hk], ?_, ?_⟩
  · -- The number `l` is at least a positive multiple of `k`.
    calc n ≤ P.precision := by omega
      _ ≤ P.logJetOrder := P.mul_le_logJetOrder.trans' (by lia)
  · calc P.logJetOrder ≤ 1000 * k ^ 2 * (card (ι ⊕ ι) + 1) ^ 2 * (L + 1) := l_le
      _ ≤ 1000 * (8 * B * (2 * n) ^ 5) ^ 2 * (3 * n) ^ 2 * (L + 1) := by gcongr
      -- We have `1000 (8 * 2 ^ 5) ^ 2 3 ^ 2 ≤ 10 ^ 9`.
      _ ≤ _ := by lia

/-- **The reason for the precision `8 B (n + 1) ^ 5`.** Let `x` have `n` coordinates of heights at
most `B ℓ`, `B > 0`, `ℓ ≥ 0`. Then the bound `ℓ + (2 n + 2) 4 ∑ h(x l)` for the heights of short
vectors is at most `8 (n + 1) ^ 2 B ℓ`, and `IsZeroOfBoundedHeight.length_le` asks that the scale
`W = k ℓ` be at least `(n + 1) ^ 3` times that bound. -/
theorem add_mul_sum_absLogHeight₁_le (hB : 0 < B) (hℓ : 0 ≤ ℓ)
    (height_le : ∀ l, absLogHeight₁ (x l) ≤ B * ℓ) :
    ℓ + (card (ι ⊕ ι) + 2) * (4 * ∑ l, absLogHeight₁ (x l)) ≤ 8 * (card ι + 1) ^ 2 * (B * ℓ) := by
  -- With `J = B ℓ` the two terms are at most `J` and `8 (n + 1) n J`.
  set n := card ι
  set J := B * ℓ
  have ℓ_le : ℓ ≤ J := le_mul_of_one_le_left hℓ (mod_cast hB)
  have sum_le : ∑ l, absLogHeight₁ (x l) ≤ n * J := by
    grw [height_le]
    simp [n]
  calc _ ≤ J + (n + n + 2) * (4 * (n * J)) := by grw [sum_le, ℓ_le, card_sum, Nat.cast_add]
    -- The difference is `(8 n + 7) J ≥ 0`.
    _ ≤ _ := by nlinarith [n.cast_nonneg (α := ℝ)]

/-- Above the threshold of the Witt vanishing theorem, both factors of the bound `B ℓ` for the
heights are positive. -/
theorem pos_of_pow_mul_le (hΛ : 0 ≤ Λ) (hR : 2 ≤ R)
    (hJ : R ^ κ * (Λ + degreeDiscrError F κ) ≤ B * ℓ) : 0 < B ∧ 0 < ℓ :=
  have J_pos : 0 < B * ℓ := hJ.trans_lt' (by positivity [one_le_degreeDiscrError F κ])
  have ℓ_pos : 0 < ℓ := pos_of_mul_pos_right J_pos B.cast_nonneg
  ⟨Nat.cast_pos.1 (pos_of_mul_pos_left J_pos ℓ_pos.le), ℓ_pos⟩

variable [HasSmallInterpolants F] (hΛ : 0 ≤ Λ) {C : Set F}
  (hC : C ⊆ algebraMap (𝓞 F) F '' Subring.logHouseBall ⊤ Λ)
include hΛ hC

/-- **Short vectors or a relation, for given parameters `P`.** Let all `h(x l) ≤ B ℓ`, let `C`
consist of integers of house at most `exp Λ`, `Λ ≥ 0`, and let `T` be the space of the vectors
tangent to the relations of size `H` over `C`. With `n = card ι`, let the precision `k` be at least
`8 B (n + 1) ^ 5`. Then `T` has `card τ` short vectors `u`, with independent `u / x`, of total
length at most `ℓ`, or the coordinates `x ∘ e` have a relation of height at most `ℓ / R` and degree
at most `relationDegree`, which is `1` for one coordinate. The bounds `R ≥ 2`, `κ ≥ width ^ 18` and
`hJ` put the height in the range of the Witt vanishing theorem. -/
theorem hasBoundedHeightRelation_or_hasShortFamily_of_parameters [Nonempty τ] (e : τ ↪ ι)
    (height_le : ∀ l, absLogHeight₁ (x l) ≤ B * ℓ) {P : ShortTangentParameters (ι ⊕ ι)}
    (hk : 8 * B * (card ι + 1) ^ 5 ≤ P.precision) (hR : 2 ≤ R)
    (hκ : P.width (card τ) ^ 18 ≤ κ) (hJ : R ^ κ * (Λ + degreeDiscrError F κ) ≤ B * ℓ) :
    HasBoundedHeightRelation (P.relationDegree (card τ)) (ℓ / R) (x ∘ e) ∨
      HasShortFamily τ x (relationTangentSpace P.H x C) ℓ := by
  -- Equations `f` that cut out the tangent space make `x` a zero of bounded height at the scale
  -- `W = k ℓ`. Then large successive minima give the relation, and small ones the short vectors.
  classical
  obtain ⟨f, size, root, cuts⟩ := exists_tangentSpace_le
    (R := smallPolysOver P.H ((⊤ : Subring (𝓞 F)).logHouseBall Λ) ι) zero_mem_smallPolyValues x
  have tangent : zariskiTangentSpace (.range f) x ≤ relationTangentSpace P.H x C := fun δ mem ↦
    relationTangentSpace_anti le_rfl hC (mem_relationTangentSpace_image.2 (cuts mem))
  -- The scale `W` is at least `B ℓ`, so above the threshold `hJ`, and large against the heights.
  let W := P.precision * ℓ
  obtain ⟨B_pos, ℓ_pos⟩ : 0 < B ∧ 0 < ℓ := pos_of_pow_mul_le hΛ hR hJ
  have B_le : B ≤ P.precision :=
    hk.trans' (Nat.le_of_dvd (by positivity) ⟨8 * (card ι + 1) ^ 5, by ring⟩)
  have le_W : B * ℓ ≤ W := by grw [B_le]
  have length_le :
      (card ι + 1) ^ 3 * (ℓ + (card (ι ⊕ ι) + 2) * (4 * ∑ l, absLogHeight₁ (x l))) ≤ W := by
    -- The right side is at least `(n + 1) ^ 3 * 8 (n + 1) ^ 2 B ℓ`.
    unfold W
    grw [add_mul_sum_absLogHeight₁_le B_pos ℓ_pos.le height_le, ← hk]
    exact le_of_eq (by push_cast; ring)
  have threshold : R ^ κ * (Λ + degreeDiscrError F κ) ≤ W := hJ.trans le_W
  have point : IsZeroOfBoundedHeight P f x Λ W ℓ :=
    { nonneg := hΛ, size, root, le_mul_length := le_rfl
      large := (P.atlasSize_mul_le hΛ hR hκ).trans threshold
      length_le := (le_div_iff₀' (by positivity)).2 length_le }
  -- Large minima give the relation. Otherwise there is a family of length `ℓ`.
  obtain ⟨⟨Z⟩⟩ | family :=
    point.exists_basis_or_hasShortFamily (card_le_of_embedding (e.trans .inr))
  · exact .inl (Z.hasBoundedHeightRelation e hR hκ threshold)
  · exact .inr (family.mono le_rfl tangent)

/-! ### Short tangent vectors -/

/-- **Short tangent theorem.** The `j = card τ` coordinates `x ∘ e` lie on a hypersurface of degree
at most `κ` with coefficients of height at most `ℓ / R` (`HasBoundedHeightRelation`), or `T` has `j`
short vectors `u` of total length at most `ℓ`, with independent `u / x`. The hypotheses:
* The set `C` consists of integers of house at most `exp Λ`, `Λ ≥ 0` (the `variable` line above),
  and `T` is the space of the vectors tangent to the relations of size `0 < g ≤ 2 ^ 2 ^ L` over `C`.
  So `g` may be far larger than `1 / ε`, and `κ` depends on it only through `L`.
* `x` has at most `B` coordinates, of heights at most `B ℓ`. For the form in the head, given `ε`,
  `g` and `J`, take `B ≥ 1 / ε`, `card ι`, then `ℓ = J / B`, `L = g` and the least
  `κ`; for `C = ∅` take `Λ = 0`.
* `κ ≥ 2 ^ 2 ^ ((8 B) ^ 20 (L + 1))`, `R ≥ 2` and `B ℓ ≥ R ^ κ (Λ + degreeDiscrError F κ)`, the
  error term being `(1 + log d) ^ κ + log |disc F| / d` for `d = [F : ℚ]`. The power `(8 B) ^ 20` is
  a round bound for `5 * 10 ^ 9 B ^ 14`, which `exists_shortTangentParameters` gives. -/
theorem hasBoundedHeightRelation_or_hasShortFamily (e : τ ↪ ι) (card_le : card ι ≤ B)
    (height_le : ∀ l, absLogHeight₁ (x l) ≤ B * ℓ) (g_pos : 0 < g) (hg : g ≤ 2 ^ 2 ^ L)
    (hκ : 2 ^ 2 ^ ((8 * B) ^ 20 * (L + 1)) ≤ κ) (hR : 2 ≤ R)
    (hJ : R ^ κ * (Λ + degreeDiscrError F κ) ≤ B * ℓ) :
    HasBoundedHeightRelation κ (ℓ / R) (x ∘ e) ∨
      HasShortFamily τ x (relationTangentSpace g x C) ℓ := by
  obtain ⟨B_pos, ℓ_pos⟩ : 0 < B ∧ 0 < ℓ := pos_of_pow_mul_le hΛ hR hJ
  obtain _ | _ := isEmpty_or_nonempty τ
  · exact .inr ⟨0, 0, linearIndependent_empty_type, isEmptyElim, by simpa using ℓ_pos.le⟩
  -- Take the parameters for `n = B`.
  obtain ⟨P, rfl, hk, -, l_le⟩ := exists_shortTangentParameters (L := L) card_le B_pos B_pos g_pos
    (by grw [hg, ← Nat.le_mul_of_pos_right _ B_pos])
  -- The number `κ` exceeds a power of the width, and so the degree of the relation.
  have exponent_le : P.logJetOrder * 5 ≤ (8 * B) ^ 20 * (L + 1) :=
    calc _ ≤ 8 ^ 20 * B ^ 14 * (L + 1) := by linarith [l_le, (B ^ 14 * (L + 1)).zero_le]
      _ ≤ _ := by grw [mul_pow, Nat.pow_le_pow_right B_pos (show 14 ≤ 20 by omega)]
  have le_κ : P.width (card τ) ^ 18 ≤ κ :=
    calc _ ≤ 2 ^ (2 ^ P.logJetOrder) ^ 5 := P.width_pow_le (card_le_of_embedding (e.trans .inr))
      _ ≤ κ := by grw [← pow_mul, exponent_le, hκ]
  set D := P.relationDegree (card τ)
  have degree_le : D ≤ κ :=
    calc D ≤ ((D + 1) ^ (card τ + 2)) ^ 3 := by
          grw [← pow_mul, ← Nat.le_self_pow (by omega), ← D.le_add_right 1]
      _ ≤ P.width (card τ) := le_add_self
      _ ≤ κ := (Nat.le_self_pow (by omega) _).trans le_κ
  exact (hasBoundedHeightRelation_or_hasShortFamily_of_parameters hΛ hC e height_le hk
    hR le_κ hJ).imp_left (·.mono degree_le le_rfl)

omit hΛ hC in
/-- **One short tangent vector.** Let all `h(x l) ≤ B ℓ`, and let one coordinate have
height above `ℓ`. Let `card ι ≤ g`, `κ ≥ 2 ^ (2 ^ 160 B ^ 2 g ^ 13)` and
`B ℓ ≥ 2 ^ κ degreeDiscrError F κ`. Then some `u ≠ 0` is tangent to all integer relations of `x` of
degree at most `g` and `ℓ¹`-norm at most `2 ^ g`, and `u / x` is integral up to a simple pole along
`ord x` at each prime and at most `exp ℓ` at infinity (`IsShort`). -/
theorem exists_ne_zero_isShort (card_le : card ι ≤ g)
    (hκ : 2 ^ (2 ^ 160 * B ^ 2 * g ^ 13) ≤ κ) (height_le : ∀ l, absLogHeight₁ (x l) ≤ B * ℓ)
    (hJ : 2 ^ κ * degreeDiscrError F κ ≤ B * ℓ) {l : ι} (lt_height : ℓ < absLogHeight₁ (x l)) :
    ∃ u ∈ relationTangentSpace g x, u ≠ 0 ∧ IsShort x ℓ u := by
  -- The height of `x l` is too large for a relation of degree one, so there is a short vector.
  -- There are no constants, so `hJ` is the threshold of the alternative for `Λ = 0` and `R = 2`.
  have hB : 0 < B := (pos_of_pow_mul_le (Λ := 0) (R := 2) le_rfl le_rfl (by simpa using hJ)).1
  have g_pos : 0 < g := (card_pos_iff.2 ⟨l⟩).trans_le card_le
  -- Choose the parameters `P` for `n = g` and `L = 0`. They are polynomial in `B` and `g`.
  obtain ⟨P, hH, hk, le_l, l_le⟩ := exists_shortTangentParameters (L := 0) card_le g_pos hB g_pos
    (by simpa using g.lt_two_pow_self.le)
  have exponent_le : (card (ι ⊕ ι) + 1) * P.logJetOrder ≤ 3 * g * (10 ^ 9 * B ^ 2 * g ^ 12) :=
    Nat.mul_le_mul (by grind [card_sum]) (by simpa using l_le)
  have H_le : P.H ≤ P.logJetOrder := hH.trans_le le_l
  -- We have `3 * 10 ^ 9 ≤ 2 ^ 40`, and `120 + 40 = 160`.
  have le_κ : P.width 1 ^ 18 ≤ κ := (P.width_one_pow_le H_le).trans <|
    hκ.trans' <| Nat.pow_le_pow_right two_pos (by lia)
  -- Apply the alternative to the single coordinate `l`, with `R = 2`.
  have no_relation : ¬HasBoundedHeightRelation 1 (ℓ / 2) fun _ : Unit ↦ x l := fun relation ↦ by
    linarith [relation.absLogHeight₁_le]
  have family : HasShortFamily Unit x (relationTangentSpace g x) ℓ := hH ▸
    (hasBoundedHeightRelation_or_hasShortFamily_of_parameters (hΛ := le_rfl)
      (Set.empty_subset _) (.punit l)
      height_le hk (hR := le_rfl) le_κ (by simpa)).resolve_left no_relation
  -- The family has one member.
  obtain ⟨u, t, independent, short, sum_le⟩ := family
  exact ⟨u (), (short ()).1, fun zero ↦ independent.ne_zero () (by simp [zero, div_eq_mul_inv]),
    (short ()).2.mono (by simpa using sum_le)⟩

end LogTangent
