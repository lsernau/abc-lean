import New.Lift.FullNorm.Curve

/-!
# Good reduction of pencils, and the shear

This file prepares two changes of variables at a prime over `p`, the tools of `Zeta.FixedPrime` for
the term of `p` in the explicit formula. Let `R` be a ring with a basis and, as many as its rank,
distinct ring maps `k : R → 𝓞 F` called *sheets* (`Φ`), `𝔭` a prime over `p`, and `V`, `U ∈ R`
random, jointly uniform
modulo a large power of `p`. Let the weights `a`, `c` interlace, `a₀ ≥ c₀ ≥ a₁ ≥ ⋯`; the *gaps* are
the `(k, μ)` with `a ≠ c`. Let `x(V, U) = ζ a V ∔ ζ c U` weigh the digits of `V` by `a` and of `U`
by `c`. The `x(V + s U, U)`, `s ∈ ℤ`, are fibres of a limit of filtrations by subbundles on `ℙ¹`,
the *curve* (`FullNorm.Curve`).

1. If the gaps lie in an interval of ratio less than `p` (`NarrowPencil`), the curve loses no
   degree under reduction (`degree_le_degree_redBundleFiltration`, a count over `ℙ¹(𝔽_p)`).
2. *Shear* (`samePairing_shear`): if `a` lives on one period `(t, p t]`, `t > 0`, and `a - c ≤ μ`,
   then `x(V - p U, U)` and `x(V, U)` have the same local pairings, as `-p ≡ 0`.

The second change of variables, the *swap*, compares two such curves (`Zeta.FixedPrime.Swap`).
-/

open NumberField Function Discrete CatZeroCone ModP Filter Topology Module LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {F R κ : Type} [Field F] [NumberField F] [CommRing R] [Fintype κ]
  {A : FiltrationCone F} {Φ : SplittingHoms F R κ}
  {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
  {a c : κ → DigitProfile} {m : ℕ} {V U : SampleSpace → R}

open SplittingHoms

local notation:max "ζ " a:max V:max => A.digitPoint a (Φ ∘ V)
local notation "red" => IsDedekindDomain.HeightOneSpectrum.red 𝔭

/-! ### Good reduction

A pair `W = (X, Y)` is read as the linear polynomial `X + Y T` (`linearPolynomialCoords`);
`taylorCoordsAt s ∘ W = (X + s Y, Y)` are its Taylor coefficients at `s`. A *condition* `(s, y, b)`
says that the weighted flag `y` at `s` adds at least `b` to the parabolic degree. Picture a line
subbundle tangent to a flag to the order `μ`: a weight `t` gains `min t μ` (`gapWeight`). From here
on `θ` is a sum of `m` periods, which records a class modulo `p ^ m` (`IsPeriodSum`). Write `𝐳 W`
for the reduction of the point that weighs the digits of `W` by `θ`; for `W` uniform modulo `p ^ m`
it equals the reduction of `𝓘(W mod p ^ m)`, where `𝓘(Z)` is the point whose squared norm is the
entropy of `Z`. Put `profileMass a = ∑ ∫ a dμ / μ`, the sum being over the sheets and the digits.
Letters: `k` is a sheet, `u ∈ 𝓞 F`, and `t`, `lo`, `τ` are values of `μ`. -/

open ParabolicBundle LimitBundleFiltration

variable {θ : DigitProfile} {t lo : ℝ≥0} {Ω : LimitBundleFiltration A}

variable (𝔭 a c m V U θ t lo) in
/-- A *narrow pencil*: a family of points of the cone `A`, one for each integer `s`, made from a
pair `(V, U)` of random elements of `R`, with a curve `Ω` through them (`IsJetCurve`). The point
over `s` weighs the digits of the images under `Φ` of `V + s U` and `U` by `a` and `c`. These are
interlaced functions of a real `μ > 0` and differ only on `[lo, p t]`, where `t < lo`: an interval
of ratio less than `p`. The pair is uniform modulo `p ^ m`, and `θ` is a sum of `m` periods
`(l, p l]` that covers the support of `a`; its digit points, times `lo` at the `p` points of `𝔽_p`
and times `p t < p lo` at `∞`, are the weights that show that `Ω` keeps its degree modulo the prime
(`degree_le_degree_redBundleFiltration`). -/
structure SplittingHoms.NarrowPencil (Φ : SplittingHoms F R κ) (Ω : LimitBundleFiltration A) :
    Prop extends IsJetCurve a c (Φ.prod ∘ pair V U) Ω where
  /-- The 0/1 weights `θ` are a sum of `m` periods, the digits of a residue modulo `p ^ m`. -/
  isPeriodSum : IsPeriodSum 𝔭.p m θ
  /-- They are one wherever `a ≠ 0`. -/
  isSupportedIn k : (a k).IsSupportedIn θ
  /-- The pair `(V, U)` is uniform modulo `p ^ m`. -/
  uniform : UniformMod (𝔭.p ^ m) (pair V U)
  /-- The weights agree off `[lo, p t]`. -/
  gap : ∀ {k i μ}, a k i μ ≠ c k i μ → μ ∈ Set.Icc (lo : ℝ) (𝔭.p * t)
  /-- This interval has ratio less than `p`. -/
  lt : t < lo

variable (A) in
/-- Let the 0/1 weights `θ` be a sum of `m` periods `(l, p l]` (`IsPeriodSum`) and be one wherever
`a ≠ 0`, and let `(V, U)` be uniform modulo `p ^ m`; so the pair has full norm, which a curve needs.
Let the interlaced weights `a` and `c` differ only at `μ ≤ p t`, let `t < lo`, and replace `a` by
`c` at `μ ≤ lo` (`cutBelow`). Then some curve `Ω` in the cone `A` passes through the points of the
pairs `(V + s U, U)`, read on the sheets `Φ`, and makes them a narrow pencil. -/
theorem IsPeriodSum.exists_narrowPencil (h : IsPeriodSum 𝔭.p m θ)
    (full : ∀ k, (a k).IsSupportedIn θ)
    (uniform : UniformMod (𝔭.p ^ m) (pair V U))
    (interlaced : ∀ k, DigitProfile.Interlaced (a k) (c k))
    (gap : ∀ k i μ, a k i μ ≠ c k i μ → μ ≤ 𝔭.p * t) (lt : t < lo) :
    ∃ Ω : LimitBundleFiltration A, Φ.NarrowPencil 𝔭 (cutBelow a c lo) c m V U θ t lo Ω := by
  -- The cut `a'` lies between `c` and `a`, so it still interlaces with `c`.
  set a' := cutBelow a c lo
  obtain ⟨c_le, le_a⟩ : c ≤ a' ∧ a' ≤ a := cutBelow_mem_Icc fun k => (interlaced k).le
  have cut (k) : (a' k).Interlaced (c k) :=
    { le := c_le k
      succ_le i μ := (le_a k (i + 1) μ).trans ((interlaced k).succ_le i μ) }
  -- The pair `(V, U)` has full norm for `θ`, and `a'` is supported in `θ`. So a curve passes
  -- through the points of the pairs `(V + s U, U)`.
  have pair_full : A.HasFullNorm (fun _ => θ) (Φ.prod ∘ pair V U) :=
    h.hasFullNorm_hom uniform
  have left (k) : (a' k).IsSupportedIn θ := (full k).of_le (le_a k)
  obtain ⟨Ω, curve⟩ := exists_isJetCurve pair_full left cut
  have narrow {k i μ} (ne : a' k i μ ≠ c k i μ) : μ ∈ Set.Icc (lo : ℝ) (𝔭.p * t) := by
    obtain ⟨lo_lt, differ⟩ : lo < μ ∧ a k i μ ≠ c k i μ := lt_and_ne_of_cutBelow_ne ne
    exact ⟨lo_lt.le, gap k i μ differ⟩
  exact ⟨Ω, { curve with isPeriodSum := h, isSupportedIn := left, gap := narrow, uniform, lt }⟩

namespace SplittingHoms.NarrowPencil

variable (g : Φ.NarrowPencil 𝔭 a c m V U θ t lo Ω) {W W' : SampleSpace → R}
include g

local notation "𝐳" W:max => red (ζ (fun _ => θ) W)

/-- The weights `c ≤ a` are supported in `θ` too. -/
theorem isSupportedIn_right (k) : (c k).IsSupportedIn θ :=
  (g.isSupportedIn k).of_le (g.le k)

/-- The fibre of the curve at a rational integer `n` is `ζ a (V + n U) ∔ ζ c U`. -/
theorem fibre_jetCurve (n : ℤ) :
    Ω.fibre ((n : 𝓞 F) : F) = ζ a (V + (n : R) • U) ∔ ζ c U := by
  have sheared : taylorCoordsAt (n : 𝓞 F) ∘ Φ.prod ∘ pair V U =
      Φ.prod ∘ pair (V + (n : R) • U) U := by simp [funext_iff]
  have full : A.HasFullNorm (Sum.elim a c) (Φ.prod ∘ pair (V + (n : R) • U) U) :=
    sheared ▸ g.full (n : 𝓞 F)
  rw [g.fibre_eq n, sheared, full.digitPoint_prod]

-- The curve reduced at the prime, the degree bound `∑ ∫ (a - c) dμ`, and the conditions
-- `(s, y, b)` that the curve meets.
local notation "Ω̄" => IsDedekindDomain.HeightOneSpectrum.redBundleFiltration 𝔭 Ω
local notation "Δ" =>
  SpectralMeasure.PolynomialCoords.orbitDegreeBound (Sum.elim a c) (linearPolynomialCoords κ)
local notation "IsCondition" s:max y:max b:max => IsLocalDegreeCondition (linearPolynomialCoords κ)
  (Sum.elim a c) (SplittingHoms.prod Φ ∘ pair V U) s b y

/-- The reduced curve has finite degree. -/
theorem hasFiniteDegree_red : Ω̄.HasFiniteDegree := ⟨_, g.degreeLE_red _⟩

/-- Let `o` be the point that serves as `-𝓘(Z)` (`oppositeInfo`). The reduced curve has the product
at least `-(profileMass a + profileMass c)` with `o`, as all points of the pencil have. -/
theorem neg_le_inner_redJetCurve {β} (Z : SampleSpace → β) :
    -(profileMass a + profileMass c) ≤ ⟪Ω̄, const (red (oppositeInfo A Z))⟫ := by
  -- The point over `u` is a digit point for the weights `(a, c)`; reduction keeps the bound.
  calc _ = -profileMass (Sum.elim a c) := by simp [profileMass]
    _ ≤ ⟪Ω, const (oppositeInfo A Z)⟫ := g.le_inner fun u =>
      A.neg_profileMass_le_inner_digitPoint Z g.isCompactlySupported (g.full u).dependsOnFinite
    _ ≤ _ := 𝔭.inner_const_le_redBundleFiltration ..

/-! The reduced curve is compared with the points `𝐳 W`. -/

/-- For a uniform pair, the inner products of a value of the reduced curve with `𝐳 W` and `𝐳 W'`
add up to at most `profileMass a + profileMass c`, since `𝐳 W ∔ 𝐳 W'` has an opposite. -/
theorem inner_add_inner_le_profileMass
    (hW : UniformMod (𝔭.p ^ m) (pair W W')) (s) :
    ⟪Ω̄.fibre s, 𝐳 W⟫ + ⟪Ω̄.fibre s, 𝐳 W'⟫ ≤
      profileMass a + profileMass c := by
  -- Both points are reduced information points, of the classes of `W` and `W'`.
  rw [g.isPeriodSum.red_digitPoint hW.fst, g.isPeriodSum.red_digitPoint hW.snd]
  have opposite {β} (Z : SampleSpace → β) : -(profileMass a + profileMass c) ≤
      ⟪Ω̄.fibre s, red (oppositeInfo A Z)⟫ :=
    (g.neg_le_inner_redJetCurve Z).trans (inner_const_le_inner_fibre ..)
  -- Their sum is `𝓘̄(Z)` for the uniform pair `Z` of classes, and the products with `𝓘̄(Z)` and
  -- with its opposite add up to at most zero.
  exact 𝔭.inner_red_info_add_le (opposite _) hW.uniform_pair

/-- The weight `p t` gains the whole degree `∑ ∫ (a - c) dμ`, as `a = c` above `p t`. -/
theorem degree_le_gapWeight : Δ ≤ g.gapWeight (𝔭.p * t) :=
  g.orbitDegreeBound_le_gapWeight fun _ _ _ ne => (g.gap ne).2

/-- Let the first member of the pair at `s`, that is `V + s U`, or `U` at infinity, be the image of
a `W` that is uniform modulo `p ^ m`. The point of `W` for `θ` absorbs it, so `τ` times this point
is a condition at `s` without error, of any value up to `τ * profileMass c + gapWeight τ`. -/
theorem isCondition_smul {s} (top : line s ∘ Φ.prod ∘ pair V U = Φ ∘ W)
    (hW : UniformMod (𝔭.p ^ m) W) {τ : ℝ≥0} {b}
    (le : b ≤ τ * profileMass c + g.gapWeight τ) :
    IsCondition s (τ • ζ (fun _ => θ) W) b :=
  have full : A.HasFullNorm (fun _ => θ) (Φ ∘ W) := g.isPeriodSum.hasFullNorm_hom hW
  g.isCondition_smul_of_eq_one full.isCompactlySupported g.isSupportedIn
    (top ▸ full.absorbsTranslation) (by simpa)

/-- The point of `U` with the weights `θ`, times `p t`, is a condition at infinity that gains the
whole degree. -/
theorem isCondition_infty : IsCondition OnePoint.infty ((𝔭.p * t) • ζ (fun _ => θ) U)
    (𝔭.p * t * profileMass c + Δ) :=
  g.isCondition_smul (by simp [funext_iff]) g.uniform.snd
    (add_le_add_right g.degree_le_gapWeight _)

/-- For a natural number `w` the point of `V + w U` with the weights `θ`, times `lo`, is a condition
at `w` of value `lo * profileMass a`, as `a = c` below `lo`. -/
theorem isCondition_natCast (w : ℕ) : IsCondition (w : 𝓞 F)
    (lo • ζ (fun _ => θ) (V + (w : R) • U)) (lo * profileMass a) :=
  -- The first member of the pair at `w` is `V + w U`, and `min lo μ = lo` on the gaps.
  g.isCondition_smul (by simp [funext_iff]) (g.uniform.pair_add_smul w).fst
    (g.mul_profileMass_le_add_gapWeight fun _ _ _ ne => (g.gap ne).1)

/-- Every condition at an integer keeps its value under reduction. This is the count with the `p`
conditions `isCondition_natCast` and with `isCondition_infty`. -/
theorem le_localParabolicDegree_redJetCurve {u : 𝓞 F} {x b} (test : IsCondition u x b) :
    b ≤ localParabolicDegree (𝔭.toResidue u) (red x) Ω̄ := by
  have cap (w : ℕ) (s) : ⟪Ω̄.fibre s, 𝐳 (V + (w : R) • U)⟫ +
      ⟪Ω̄.fibre s, 𝐳 U⟫ ≤ profileMass a + profileMass c :=
    g.inner_add_inner_le_profileMass (g.uniform.pair_add_smul w) s
  -- So the count holds, and its error term `lo (Δ - Δ) / (lo - t)` vanishes.
  simpa using g.le_localParabolicDegree g.lt (hub := g.isCondition_infty)
    (linear := (g.isCondition_natCast ·)) (cap := (cap ·)) test

/-- The point `𝐳 V`, times `p t`, is a weight at `0` that gains the whole degree. -/
theorem add_le_localParabolicDegree_zero : 𝔭.p * t * profileMass c + Δ ≤
    localParabolicDegree (𝔭.toResidue 0) ((𝔭.p * t) • 𝐳 V) Ω̄ := by
  -- The first member of the pair at `0` is `V`, so its point `x` is a condition there.
  let x := (𝔭.p * t) • ζ (fun _ => θ) V
  have top : line (0 : 𝓞 F) ∘ Φ.prod ∘ pair V U = Φ ∘ V := by simp [funext_iff]
  have gains : IsCondition (0 : 𝓞 F) x (𝔭.p * t * profileMass c + Δ) :=
    g.isCondition_smul top g.uniform.fst (add_le_add_right g.degree_le_gapWeight _)
  have reduced : red x = (𝔭.p * t) • 𝐳 V := 𝔭.red_smul ..
  exact reduced ▸ g.le_localParabolicDegree_redJetCurve gains

/-- **Good reduction.** In a narrow pencil (`NarrowPencil`: the weights `a`, `c` differ only on
`[lo, p t]`, `t < lo`, `a` is supported in a sum of `m` periods `(l, p l]`, and `(V, U)` is uniform
modulo `p ^ m`) the curve `Ω` through the points of the pairs `(V + s U, U)` loses no degree under
reduction at the prime over `p`. That is, its reduction `Ω̄` has degree at least
`Δ = ∑ ∫ (a - c) dμ`, with the sum over all sheets and digits and the integral over `μ > 0`; this
`Δ` bounds the degree of `Ω` from above. The degree is that of quotient bundles
(`LimitBundleFiltration.degree`). -/
theorem degree_le_degree_redBundleFiltration : Δ ≤ Ω̄.degree := by
  -- The conditions below come from a count with the weights `lo` at the `p` points of `𝔽_p` and
  -- `p t < p lo` at `∞` (`le_localParabolicDegree_redJetCurve`).
  -- The value `v` of the reduced curve at `1` has product at least `profileMass a` with
  -- `𝐳 (V + U)`, by the condition at `1`, so at most `profileMass c` with `𝐳 V`.
  let v := Ω̄.fibre (𝔭.toResidue (1 : ℕ))
  have seen : lo * profileMass a ≤ lo * ⟪v, 𝐳 (V + U)⟫ := by
    grw [g.le_localParabolicDegree_redJetCurve (g.isCondition_natCast 1),
      localParabolicDegree_le_inner_fibre, 𝔭.red_smul, CatZeroCone.inner_smul_right,
      Nat.cast_one (R := R), one_smul]
  have both : ⟪v, 𝐳 (V + U)⟫ + ⟪v, 𝐳 V⟫ ≤ profileMass a + profileMass c :=
    g.inner_add_inner_le_profileMass (by simpa [add_comm U] using g.uniform.swap.pair_add_smul 1) _
  have unseen : ⟪v, 𝐳 V⟫ ≤ profileMass c := by
    linarith [le_of_mul_le_mul_left seen g.lt.pos]
  -- But the weight `x = p t 𝐳 V` at `0` gains the whole degree.
  let x := (𝔭.p * t) • 𝐳 V
  refine le_of_add_le_add_left (a := 𝔭.p * t * profileMass c) ?_
  calc 𝔭.p * t * profileMass c + Δ
    _ ≤ localParabolicDegree (𝔭.toResidue 0) x Ω̄ := g.add_le_localParabolicDegree_zero
    _ ≤ ⟪Ω̄, const x⟫ + Ω̄.degree := g.hasFiniteDegree_red.localParabolicDegree_le ..
    _ ≤ ⟪v, x⟫ + Ω̄.degree := add_le_add_left (inner_const_le_inner_fibre ..) _
    _ = 𝔭.p * t * ⟪v, 𝐳 V⟫ + Ω̄.degree := by simp [x, CatZeroCone.inner_smul_right]
    _ ≤ 𝔭.p * t * profileMass c + Ω̄.degree := by grw [unseen]

end SplittingHoms.NarrowPencil

/-! ### The shear -/

/-- **Shear.** Replacing `V` by `V - p U` does not change the term of the prime over `p` in the
product formula for heights. Let `ζ a V` be the point of the cone `A` that weighs the digits of `V`
by `a` (`digitPoint`), and `∔` the sum in `A`. Let `a j μ` vanish unless `j < m` and
`μ ∈ (t, p t]`, let `a` and `c` interlace with `a - c ≤ μ`, and let `(V, U)` be uniform modulo
`p ^ m`. Then `ζ a (V - p U) ∔ ζ c U` and `ζ a V ∔ ζ c U` have the same pairing at this prime with
every point: they are limits of points over `-p ≡ 0` and `0` on curves with good reduction. -/
theorem SplittingHoms.samePairing_shear {t : ℝ} (ht : 0 < t)
    (inside : ∀ k, (a k).IsSupportedIn (.window m t (𝔭.p * t)))
    (interlaced : ∀ k, (a k).Interlaced (c k))
    (small : ∀ k i μ, a k i μ ≤ c k i μ + μ.toNNReal)
    (uniform : UniformMod (𝔭.p ^ m) (pair V U)) :
    𝔭.pairing.SamePairing (ζ a (V - 𝔭.p • U) ∔ ζ c U) (ζ a V ∔ ζ c U) := by
  -- The weights `a` and `c` differ only on the period.
  lift t to ℝ≥0 using ht.le
  have pencil : IsPencilProfile a c := ⟨⟨ht, inside⟩, interlaced⟩
  have gap (k i μ) (ne : a k i μ ≠ c k i μ) : μ ∈ Set.Ioc (t : ℝ) (𝔭.p * t) :=
    ((inside k).mem_box (pencil.ne_zero ne)).2
  have fills : IsPeriodSum 𝔭.p m (.window m t (𝔭.p * t)) := isPeriodSum_period 𝔭.prime_p ht m
  -- Let `β e n` be the pairing of `η` with the point over the integer `n`, for the weights `e` on
  -- the first member. The two points lie over `-p` and `0`.
  intro η
  let β (e) (n : ℤ) := 𝔭.pairing.pair η (ζ e (V + (n : R) • U) ∔ ζ c U)
  suffices β a (-𝔭.p) = β a 0 by simpa [β, sub_eq_add_neg, Nat.cast_smul_eq_nsmul]
  -- Approximate `a` by its cuts, which equal `c` up to `s > t`. The pairing is continuous, so it is
  -- enough to prove the claim for the cuts.
  have continuous : Continuous fun y => 𝔭.pairing.pair η (y ∔ ζ c U) :=
    (LipschitzWith.of_le_add_mul' ‖η‖ fun x x' => by
      linarith [𝔭.pairing.pair_sub_pair_le_mul_dist_right η x x']).continuous.comp (by fun_prop)
  have limit (n : ℤ) : Tendsto (fun s => β (cutBelow a c s) n) (𝓝[>] t) (𝓝 (β a n)) := by
    let X := V + (n : R) • U
    have full : A.HasFullNorm a (Φ ∘ X) := fills.hasFullNorm inside (uniform.pair_add_smul n).fst
    have cuts : Tendsto (fun s => ζ (cutBelow a c s) X) (𝓝[>] t) (𝓝 (ζ a X)) :=
      full.tendsto_digitPoint_cutBelow pencil.le fun k i μ ne => (gap k i μ ne).1
    exact (continuous.tendsto _).comp cuts
  suffices ∀ s > t, β (cutBelow a c s) (-𝔭.p) = β (cutBelow a c s) 0 from
    tendsto_nhds_unique_of_eventuallyEq (limit _) (limit _) (eventually_nhdsWithin_of_forall this)
  intro s lt
  -- A cut gives a narrow pencil with gaps at most `μ`.
  obtain ⟨Ω, narrow⟩ : ∃ Ω, Φ.NarrowPencil 𝔭 (cutBelow a c s) c m V U _ t s Ω :=
    fills.exists_narrowPencil A inside uniform interlaced (fun k i μ ne => (gap k i μ ne).2) lt
  have gaps (k i μ) (pos : 0 < μ) : (cutBelow a c s k i μ : ℝ) ≤ c k i μ + μ := by
    grw [DigitProfile.le_def.1 ((cutBelow_mem_Icc pencil.le).2 k), small]
    simp [pos.le]
  -- Its curve has good reduction, and the two points are the fibres at `-p ≡ 0` and `0`.
  have same : 𝔭.pairing.SamePairing (Ω.fibre ((-𝔭.p : ℤ) : 𝓞 F)) (Ω.fibre ((0 : ℤ) : 𝓞 F)) :=
    narrow.samePairing_fibre (.linear gaps) narrow.degree_le_degree_redBundleFiltration (by simp)
  simpa only [narrow.fibre_jetCurve] using same η

end FiltrationCone
