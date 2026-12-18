import New.Curves.SharpMordell.Main

/-!
# The sharp Mordell inequality

Vojta's `1 + ε` height inequality for points of bounded degree on curves, uniformly in the curve.
A *pair* `(C, x, Δ)` (`SmoothCurve.Pair`) is a smooth projective curve of genus `g` over a number
field `F` with a rational point `x` and a reduced divisor `Δ` of degree `n` off `x`. Its
*conductor* is `(∑ log N l + log |discr F|) / [F : ℚ]`, summed over the primes `l` at which `C` has
no smooth proper model on which `x + Δ` stays étale. The height of `x` for `ω(Δ)` is at most
`1 + ε` times the conductor, plus a constant. The inequality is stated for Weil heights in families
of stable curves, then with an explicit constant for the disc height, one definite such height, and
for the values of pluricanonical forms. Throughout `ack` is Ackermann's function, and one number
`s` bounds `g + n`, `[F : ℚ]` and `1 / ε - 1`.
-/

open Module NumberField SmoothCurve

namespace Theorems

/-- **The sharp Mordell inequality**: Vojta's height inequality for points of bounded degree on
curves (conjectured by Vojta, 1987, and with truncated counting function, 1998), with a constant
that is uniform in the curve. Let `Φ` be a family of stable pointed curves over a proper base, with
a Weil height for `ω(Z)`, and let `2 g + n > 2` (only the genus `g` and the number `n` of marks of
the fibres of `Φ` matter). For `d` and `ε > 0` there is `B` such that each pair `(C, x, Δ)` of
genus `g` with `deg Δ = n` over a number field of degree at most `d` that occurs in `Φ`, with the
height `w` of `x`, has `w ≤ (1 + ε) * conductor + B`. No constant independent of `d` is claimed.
All pairs occur in finitely many families (`sharp_mordell_families`). For `Δ = ∅` only the bad
primes of the curve count (`isGoodAt_iff_hasGoodReduction`), so on a curve of genus at least two
the height for the canonical class is bounded on the rational points, which implies Mordell's
conjecture; `ℙ¹` with `n = 3` gives `abc` in bounded degree. These deductions are not made here;
see `mordell` and `abc_numberField_of_finrank_le`, and for one fixed curve `vojta_truncated`. -/
theorem sharp_mordell (Φ : WeilFamily) {g n : ℕ} (stable : 2 < 2 * g + n) (d : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ B : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
      ∀ P : Pair F, P.C.genus = g → P.degree = n → ∀ w, Φ.IsHeight P w →
        w ≤ (1 + ε) * P.conductor + B := by
  -- Take `s ≥ d + g + n` with `1 / (s + 1) ≤ ε` in the explicit form.
  obtain ⟨c, height_le⟩ := SharpMordell.exists_forall_weilHeight_le Φ stable
  obtain ⟨s, hs, small : 1 / (s + 1 : ℝ) ≤ ε⟩ := ((Filter.eventually_ge_atTop (d + g + n)).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hε)).exists
  refine ⟨ack 6 (s + 2) + c, fun F _ _ hF P hg hn w hw ↦ ?_⟩
  grw [height_le s (by omega) F (by omega) P hg hn w hw, small, add_assoc]
  exact SharpMordell.conductor_nonneg P

/-- **Finitely many families contain all curves.** For `2 g + n > 2` there are finitely many
families of stable pointed curves with a Weil height such that each pair of genus `g` with
`deg Δ = n`, over any number field, occurs in one of them. This is a weak form of the properness of
the moduli stack of stable pointed curves (Deligne and Mumford, 1969; Knudsen, 1983). -/
theorem sharp_mordell_families {g n : ℕ} (stable : 2 < 2 * g + n) :
    ∃ (N : ℕ) (Φ : Fin N → WeilFamily), ∀ (F : Type) [Field F] [NumberField F] (P : Pair F),
      P.C.genus = g → P.degree = n → ∃ i w, (Φ i).IsHeight P w :=
  SharpMordell.finite_weilFamilies_complete stable

/-- **The sharp Mordell inequality, explicit in `ε` and the degree.** For `s ≥ g + n` the constant
in `sharp_mordell` for `ε = 1 / (s + 1)` and degree at most `s` is `ack 6 (s + 2) + c`, where `c`
depends on the family, `g` and `n` only. No bound for `c` is claimed. -/
theorem sharp_mordell_explicit_family (Φ : WeilFamily) {g n : ℕ} (stable : 2 < 2 * g + n) :
    ∃ c : ℝ, ∀ s : ℕ, g + n ≤ s → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ s →
      ∀ P : Pair F, P.C.genus = g → P.degree = n → ∀ w, Φ.IsHeight P w →
        w ≤ (1 + 1 / (s + 1)) * P.conductor + ack 6 (s + 2) + c :=
  SharpMordell.exists_forall_weilHeight_le Φ stable

/-- **The sharp Mordell inequality with an explicit constant.** If `2 g + n > 2` and `s` bounds
`g + n` and `[F : ℚ]`, the disc height of a pair is at most
`(1 + 1 / (s + 1)) * conductor + ack 6 (s + 2)`. The disc height is a height of `x` for `ω(Δ)`
(`discHeight_sub_weilHeight_bounded`) that is defined without families. -/
theorem sharp_mordell_explicit {F : Type} [Field F] [NumberField F] (P : Pair F)
    (stable : 2 < 2 * P.C.genus + P.degree) {s : ℕ} (hs : P.C.genus + P.degree ≤ s)
    (hF : finrank ℚ F ≤ s) :
    P.discHeight ≤ (1 + 1 / (s + 1)) * P.conductor + ack 6 (s + 2) :=
  SharpMordell.discHeight_le stable hs hF

/-- **The explicit inequality for all pairs.** Without the hypothesis `2 g + n > 2`, there are discs
about `x` that miss `Δ` and have height at most `(1 + 1 / (s + 1)) * conductor + ack 6 (s + 2)`.
In genus zero this bounds the height of the differences of the points of `Δ`, which is zero for
`n ≤ 2`. So the one new case is that of elliptic curves with `Δ = ∅`, where it is not sharp and
no comparison with another height is claimed; compare `szpiro_height_j`. -/
theorem sharp_mordell_discs {F : Type} [Field F] [NumberField F] (P : Pair F) {s : ℕ}
    (hs : P.C.genus + P.degree ≤ s) (hF : finrank ℚ F ≤ s) :
    P.DiscLe ((1 + 1 / (s + 1)) * P.conductor + ack 6 (s + 2)) :=
  SharpMordell.discLe_conductor hs hF

open KaehlerDifferential Curve in
/-- **The explicit inequality for pluricanonical forms**, a bound for an Arakelov degree of the
cotangent line at `x`. Let `2 g + n ≥ 2`, let `s` bound `g + n` and `[F : ℚ]`, and let `C'` be the
base change of the curve to a number field `E ⊇ F`, with a uniformiser `t` at the point `x'` above
`x`. At each place of `E` take an `m`-fold differential `φ (dt) ^ m` with poles above `Δ` only,
nonzero at `x'`, and of norm at most one: `∫ |φ (dt) ^ m| ^ (2 / m) ≤ 1` at an infinite place,
integral (`IsLogarithmic`) at a finite place, where it is written `ψ (dt) ^ m`. Let almost all
values at `x'` (`a` of `φ`, `b` of `ψ`) have size one. Then the sum of the logarithms of their
sizes, normalised as in the product formula and divided by `m [E : ℚ]`, is at most
`(1 + 1 / (s + 1)) * conductor + ack 6 (s + 2)`. Finite mass forces poles of order less than `m`,
so in genus zero `(m - 1) n ≥ 2 m` is needed, and the case `g = 0`, `n = 2` is empty.
Neither the existence of such differentials nor a comparison with Weil heights is claimed. -/
theorem sharp_mordell_pluricanonical {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] (P : Pair F) (two_le : 2 ≤ 2 * P.C.genus + P.degree) {s : ℕ}
    (hs : P.C.genus + P.degree ≤ s) (hF : finrank ℚ F ≤ s)
    {C' : SmoothCurve E} {p : C'.X ⟶ P.C.X} (baseChange : IsBaseChange p)
    {x' : C'.Point} (above : p x'.centre = P.x.centre) {t : C'.field} (parameter : IsParameter x' t)
    {m : ℕ} (hm : 0 < m)
    {φ : InfinitePlace E → C'.field} {a : InfinitePlace E → E}
    (value_infinite : ∀ v, IsSection x' (p ⁻¹' P.Δ) m t (φ v) (a v))
    (mass_le : ∀ σ : E →+* ℂ, C'.mass σ m (φ (.mk σ)) t ≤ 1)
    {ψ : FinitePlace E → C'.field} {b : FinitePlace E → E}
    (value_finite : ∀ v, IsSection x' (p ⁻¹' P.Δ) m t (ψ v) (b v))
    (integral : ∀ v, IsLogarithmic (ψ v • power E m (D E C'.field t)) v.1)
    (finite : {v : FinitePlace E | v (b v) ≠ 1}.Finite) :
    ∑ v : InfinitePlace E, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace E, Real.log (v (b v)) ≤
      m * finrank ℚ E * ((1 + 1 / (s + 1)) * P.conductor + ack 6 (s + 2)) :=
  SharpMordell.canonicalLe_conductor hs hF baseChange above two_le hm t φ a ψ b parameter
    (fun v ↦ ⟨value_infinite v, fun σ hσ ↦ hσ ▸ mass_le σ⟩)
    (fun v ↦ ⟨value_finite v, integral v⟩) finite

/-- **The disc height is a Weil height.** For `2 g + n > 2`, on the pairs of genus `g` with
`deg Δ = n` that occur in a family of stable pointed curves, the disc height differs from the Weil
height of `x` for `ω(Z)` by a bounded amount. So the Weil heights of any two families differ by a
bounded amount too. -/
theorem discHeight_sub_weilHeight_bounded (Φ : WeilFamily) {g n : ℕ} (stable : 2 < 2 * g + n) :
    ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.C.genus = g → P.degree = n →
      ∀ w, Φ.IsHeight P w → |P.discHeight - w| ≤ c :=
  SharpMordell.exists_forall_abs_discHeight_sub_le Φ stable

/-- For `2 g + n > 2` the infimum that defines the disc height exists. -/
theorem isGLB_discHeight {F : Type} [Field F] [NumberField F] (P : Pair F)
    (stable : 2 < 2 * P.C.genus + P.degree) : IsGLB {h | P.DiscLe h} P.discHeight :=
  SharpMordell.isGLB_discHeight stable

/-- The data over which `Pair.DiscLe` quantifies exist: a coordinate and the polynomial of `Δ`
exactly in genus zero, and an expansion at `x` with the ideal of `Δ` in every genus. -/
theorem exists_coordinate_and_expansion {F : Type} [Field F] [NumberField F] (P : Pair F) :
    (P.C.genus = 0 ↔ ∃ u f, P.IsPolynomial u f) ∧ ∃ j I, IsExpansion P.x j ∧ P.IsIdeal j I :=
  have ⟨j, hj⟩ := exists_isExpansion P.x
  have ⟨I, hI⟩ := Pair.exists_isIdeal hj
  ⟨⟨Pair.exists_isPolynomial_of_genus_eq_zero, fun ⟨_, _, h⟩ ↦ h.genus_eq_zero⟩, j, I, hj, hI⟩

/-- The degree of `Δ` is the number of its geometric points: each number field `K ⊇ F` has a finite
extension `E` over which the points above `Δ` are `deg Δ` distinct rational points. The base change
to `E` also has a rational point above `x`. -/
theorem exists_rational_points_above_divisor {F : Type} [Field F] [NumberField F] (P : Pair F)
    (K : Type) [Field K] [NumberField K] [Algebra F K] :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (_ : Algebra K E)
      (_ : IsScalarTower F K E) (C' : SmoothCurve E) (p : C'.X ⟶ P.C.X) (x' : C'.Point)
      (y : Fin P.degree → C'.Point), IsBaseChange p ∧ p x'.centre = P.x.centre ∧ y.Injective ∧
        p ⁻¹' P.Δ = Set.range fun i ↦ (y i).centre := by
  obtain ⟨E, numberField, -, ⟨σ⟩⟩ :=
    P.exists_numberField_split K (k := AlgebraicClosure K) Set.finite_empty
  exact ⟨E, _, numberField, _, _, inferInstance, σ.C, σ.p, σ.x, σ.y, σ.change, σ.point,
    σ.injective, σ.divisor⟩

/-- A pair has finitely many primes of bad reduction, so the conductor is a finite sum. -/
theorem finite_bad_primes {F : Type} [Field F] [NumberField F] (P : Pair F) : P.bad.Finite :=
  SharpMordell.finite_bad P

/-- A curve with a rational point and no divisor has good reduction exactly where the curve has. So
its conductor does not depend on the point. -/
theorem isGoodAt_iff_hasGoodReduction {F : Type} [Field F] (P : Pair F) (empty : P.Δ = ∅)
    (O : ValuationSubring F) : P.IsGoodAt O ↔ P.C.HasGoodReduction O :=
  SharpMordell.isGoodAt_iff_hasGoodReduction P empty O

end Theorems
