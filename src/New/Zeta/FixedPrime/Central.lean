import New.Lift.FullNorm.Shear

/-!
# Central profiles: digit points that add like vectors in a local pairing

This file finds the points that can be added to, and removed from, the second argument of a local
pairing at a prime; the proof of the local index inequality (`FixedPrime.Main`) does so throughout.

Let `L` be a number field, `𝔭` a prime of `L` over `p`, and `Λ` a ring with a finite `ℤ`-basis
and as many distinct ring maps `k : Λ → 𝓞 L` (`SplittingHoms`, the family `Φ`); for Galois `L` an
example is `𝓞 L` with its automorphisms. The points `x`, `y` lie in `X`, a CAT(0) cone of limits of
filtered `L`-vector spaces (`FiltrationCone`), with an inner product `⟪x, y⟫`, a sum `x ∔ y` that is
not associative, no subtraction, and reduction `x ↦ x̄` modulo `𝔭`. A random element `W` of `Λ` and
a family `r` of weight functions of `μ > 0` (a *profile*) give the *digit point* `ζ r W` of `X`.
A *local pairing* `β` (`IsLocalPairing`, `B` in the code) gains at least `⟪y, z⟫` when `z` is added
to `x` and `⟪x̄, z̄⟫ = ⟪x, z⟫`. The examples are the pairing of lattices, which plays a local
intersection number, and `⟪ȳ, x̄⟫`. The other words are listed below.

Main result (`IsCentral.pairing_add`). Let `γ` be the 0/1 profile that stands for a residue modulo
`p ^ n` (a *period sum*), and let `u` be *central*: `u + v` is a multiple of `γ` for some `v` with
`⟪ζ u W, ζ v W⟫` unchanged by reduction. Let `W mod p ^ n` be uniform and independent of a random
variable `Z`, let the centered points `x`, `y` depend only on `Z`, and let `r`, `r'` vanish where
`γ` does. Then `β(y ∔ ζ r' W, x ∔ ζ (r + u) W) = β(y ∔ ζ r' W, x ∔ ζ r W) + ⟪r', u⟫`.

Idea: if `z̄ ∔ z̄' = 0` and `⟪w, z⟫ + ⟪w, z'⟫ = 0` for `w = x, y`, then adding `z'` undoes adding
`z`, and `β(y, x ∔ z) = β(y, x) + ⟪y, z⟫` (`IsLocalPairing.apply_coneAdd`). For `z = ζ γ W` such
a `z'` exists, as `z` reduces to the information point of `W mod p ^ n`; adding `ζ v W` to a
multiple of it gives one for `z = ζ u W`. The last section shows that the functions `g` with `g γ`
central are closed under sums, differences, multiples and bounded limits. Read by `Swap`, `Orbits`,
`PairingPeriodic` and `MoveDigits` of this folder, and the first lemma by
`HeightLowerBound.RandomVector`.

## Glossary

* *sheets* `Φ` (`SplittingHoms`): the ring maps `k` to `𝓞 L`.
* *profile* `a` (`DigitProfile` on each sheet): bounded weights `a k j μ ≥ 0`, decreasing in
  `j ∈ ℕ` (the *digit*), with `⟪a, b⟫ = ∑ ∫ a b dμ / μ` (`profileInner`) and the *mass*
  `∑ ∫ a dμ / μ` (`profileMass`).
* *digit point* `ζ a V` (`digitPoint` of the images `Φ ∘ V`): the point of `X` that gives the weight
  `a k j μ` to the digit `j` of the image of `V` on the sheet `k`; see `Lift.DigitPoint.Basic`.
* *information point* `𝓘(Z)` (`info`): for `Z` on finitely many sites its squared norm is the
  entropy of `Z`; `𝓘⁻(Z)` (`oppositeInfo`) is the substitute for `-𝓘(Z)`.
* *centered* (`IsCentered`), *depends only on* `Z` (`DependsOnVar`): the analogues for points of
  "of mean zero" and "a function of `Z`".
* *uniform modulo `m` given `Z`* (`UniformMod`): `V mod m` is uniform and independent of `Z`.
* *opposite* `z`, `z'` (`IsOpposite`): `z ∔ z' = 0`. They *split* `x` (`Splits`) if
  `⟪x, z⟫ + ⟪x, z'⟫ = 0`, as the two filtrations of a grading do for a flag compatible with it.
* *preserved* pair `(x, z)` (`PreservesInner`): `⟪x̄, z̄⟫ = ⟪x, z⟫`; in general only `≥` holds.
* *period*: an interval `(t, p t]`, of mass `log p`. A *period sum* `γ` of `n` periods
  (`IsPeriodSum`) is one on as many low digits at `μ` as there are periods containing `μ`.
* *under* `γ` (`∀ k, (a k).IsSupportedIn γ`): `γ = 1` wherever `a ≠ 0`.
* *central* (`IsCentral`): a summand of a multiple of a period sum with a preserved complement.
* *Frobenius permutation* `φ` of the sheets (`IsFrobenius`): it raises residues modulo `𝔭` to the
  `p`-th power, and the sheets stay distinct modulo `𝔭`. *Orbits* are those of
  `T(k, μ) = (φ k, μ / p)`.
* *gaps* of interlaced profiles `a 0 ≥ c 0 ≥ a 1 ≥ ⋯` (`Interlaced`): the `(k, μ)` with `a ≠ c`.
* *stack* (`periodStack`): one on the lowest digits, at most `n` over `(t, p t]` and the rest over
  `(p t, p² t]`; a *weighted stack* is its product with a function on orbits (`orbitExtension`).
* *line* (`IsLine`): a random `W` that is uniform modulo `p ^ m` and on each sheet `k` equals
  `V + x U`, or `U` if `x = ∞`, for a point `x = ρ k`; it is *tangent* at `x` on that sheet.
* *digit exchange* (`HasDigitExchange`): after reduction, the new digits of two complementary parts
  of growing period sums have no larger product on one variable than on two independent copies.
* `x ∼ x'` (`SamePairing`): `β(y, x) = β(y, x')` for all `y`.
* *polygon* (`polygon`): the weights `∑_{l ≥ j} σ l` over an interval; the `σ l` are its *slopes*.
* *stairs* (`stairs`): the polygon `(n - j) μ` on `n` digits.
-/

open Function Discrete CatZeroCone NumberField ModP DigitProfile Module Filter
  LatticeBox MeasureTheory Topology
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Λ κ β : Type} [CommRing Λ]
  [Fintype κ]
  {C : SplittingHoms L Λ κ} {p : ℕ} {s : ℝ≥0} {a b : κ → DigitProfile}
  {V : SampleSpace → Λ} {Z : SampleSpace → β} {y : X}

/-- Let the profile `a` have compact support, let `V` depend on finitely many sites of the sample
space, and let `T` be uniform; `Z` is arbitrary. Then `⟪ζ a V, 𝓘(T) ∔ 𝓘⁻(Z)⟫` is at least minus the
mass `∑ ∫ a dμ / μ`, as only `𝓘⁻(Z)` can have a negative product with the digit point. -/
theorem neg_profileMass_le_inner_info_coneAdd {α} {T : SampleSpace → α}
    (ha : IsCompactlySupported a) (hV : DependsOnFinite V) (flat : Uniform T) :
    -profileMass a ≤ ⟪X.digitPoint a (C ∘ V), info X T ∔ oppositeInfo X Z⟫ := by
  grw [← inner_add_inner_le, ← inner_info_nonneg flat dependsOnVar_digitPoint_comp hV, zero_add]
  exact X.neg_profileMass_le_inner_digitPoint Z ha (hV.comp _)

/-- If `a` lies under a period sum of `n` periods and `V` is uniform modulo `p ^ n`, then
`⟪ζ a V, y⟫ ≥ 0` for each centered point `y` that depends on finitely many sites. -/
theorem IsPeriodSum.inner_digitPoint_nonneg {n γ} (h : IsPeriodSum p n γ)
    (ha : ∀ k, (a k).IsSupportedIn γ) (hV : UniformMod (p ^ n) V Z)
    [IsCentered y] (hy : IsFinitelySupported y) :
    0 ≤ ⟪X.digitPoint a (C ∘ V), y⟫ :=
  inner_comm y _ ▸ (h.hasFullNorm ha hV).inner_digitPoint_nonneg hy

/-- Let `e`, `a`, `b` lie under a period sum of `n` periods and let `V` be uniform modulo `p ^ n`.
Adding `b` to `a` adds the product of the profiles `e`, `b` to that of the digit points of `e`,
`a`. -/
theorem IsPeriodSum.inner_digitPoint_add {n γ e} (h : IsPeriodSum p n γ)
    (he : ∀ k, (e k).IsSupportedIn γ) (ha : ∀ k, (a k).IsSupportedIn γ)
    (hb : ∀ k, (b k).IsSupportedIn γ) (hV : UniformMod (p ^ n) V Z) :
    ⟪X.digitPoint e (C ∘ V), X.digitPoint (a + b) (C ∘ V)⟫ =
      ⟪X.digitPoint e (C ∘ V), X.digitPoint a (C ∘ V)⟫ + profileInner e b := by
  have hab (k) : ((a + b) k).IsSupportedIn γ := (ha k).add (hb k)
  rw [h.inner_digitPoint_eq_profileInner he hab hV,
    h.inner_digitPoint_eq_profileInner he ha hV,
    profileInner_add_right (h.isCompactlySupported_of_isSupportedIn he)]

namespace SplittingHoms

open IsDedekindDomain.HeightOneSpectrum

variable {Φ : SplittingHoms L Λ κ} {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)}
  {n : ℕ} {γ : DigitProfile} {r r' u v : κ → DigitProfile}
  {W : SampleSpace → Λ} {x : X} [IsCentered x] [IsCentered y]

local notation:max "ζ " a:max V:max => X.digitPoint a (Φ ∘ V)
local notation "red" => IsDedekindDomain.HeightOneSpectrum.red 𝔭

variable (X Φ 𝔭 n γ u) in
/-- Let `u` be a profile, one family `u k` of digit weights for each ring map `k` of `Φ`, and `γ` a
single family of digit weights. For a random element `V` of `Λ` let `ζ u V` be the point of the cone
`X` that weighs the digits of the images of `V` by `u`. Let `p` be the prime below `𝔭`; residues of
`V` are those of its coordinates in the basis of `Φ`. Then `u` is *central* under `γ`, or has a
*preserved complement*, if `γ` is the 0/1 weight formed from `n` intervals `(t, p t]` that stands
for a residue modulo `p ^ n` (`IsPeriodSum`), and `u + v = s γ` (with `γ` for each `k`) for a number
`s` and a profile `v` such that reduction modulo `𝔭` does not change `⟪ζ u V, ζ v V⟫`, for all `V`
uniform modulo `p ^ n`.

Picture, for `u` and `v` with disjoint supports: `ζ (s γ) V` is an orthogonal direct sum of `ζ u V`
and `ζ v V`, and it stays one after reduction. The use: `ζ u V` adds to local pairings like a vector
(`pairing_add`), and reduction does not change its product with `ζ r V` for any `r` that
vanishes where `γ` does (`preservesInner`); hence the word.

Examples: `γ` itself. For `ℤ²` with its two coordinates and `γ` the digit `0` over `(t, p t]`, the
part on the first coordinate; here `u` and `v` stand for the independent residues of `V₁`, `V₂`
modulo `p`. For `γ` on two adjacent intervals (`periodStack`), its product with a function on the
Frobenius orbits (`IsFrobenius.isCentral_smul_periodStack`). If `γ` is the digit `0` over
`(t, p² t]`, its part over `(t, p t]` is not central: the points of the two halves are orthogonal
and have the same nonzero reduction. -/
structure IsCentral : Prop where
  /-- The profile `γ` is the 0/1 weight formed from `n` intervals `(t, p t]`. -/
  isPeriodSum : IsPeriodSum 𝔭.p n γ
  /-- A multiple of the constant family `k ↦ γ` is `u + v` for some `v` such that reduction does
  not change `⟪ζ u V, ζ v V⟫` whenever `V` is uniform modulo `p ^ n`. -/
  exists_add : ∃ (v : κ → DigitProfile) (s : ℝ≥0), u + v = s • (fun _ => γ) ∧
    ∀ {V : SampleSpace → Λ}, UniformMod (𝔭.p ^ n) V → 𝔭.PreservesInner (ζ u V) (ζ v V)

/-- The multiples of a period sum, put on all sheets, are central under it. -/
theorem _root_.FiltrationCone.IsPeriodSum.isCentral (h : IsPeriodSum 𝔭.p n γ) (s : ℝ≥0) :
    Φ.IsCentral X 𝔭 n γ (s • fun _ => γ) :=
  ⟨h, 0, s, add_zero _, fun _ => by simp [PreservesInner, digitPoint_zero]⟩

/-- **Period sums have opposites.** Let `γ` be a period sum of `n` periods, let `u k = s γ` for
all `k`, and let `W` be uniform modulo `p ^ n` given `Z`. There is a point `o'` whose reduction
modulo `𝔭` is opposite to that of `ζ u W`, and such that `⟪x ∔ ζ r W, o'⟫ ≥ -⟪r, u⟫` for each
centered `x` that depends only on `Z` and each `r` that vanishes where `γ` does. As
`⟪x ∔ ζ r W, ζ u W⟫ ≥ ⟪r, u⟫`, the two products then cancel (`IsCentral.exists_isOpposite`). -/
theorem _root_.FiltrationCone.IsPeriodSum.exists_isOpposite (h : IsPeriodSum 𝔭.p n γ)
    (hW : UniformMod (𝔭.p ^ n) W Z) (eq : u = s • fun _ => γ) :
    ∃ o', IsOpposite (red (ζ u W)) (red o') ∧
      ∀ {x r} [IsCentered x], DependsOnVar x Z → (∀ k, (r k).IsSupportedIn γ) →
        -profileInner r u ≤ ⟪x ∔ ζ r W, o'⟫ := by
  -- Let `T` determine `Z`, with `(A, T)` uniform for `A = W mod p ^ n`. The point
  -- `o = 𝓘(T) ∔ 𝓘⁻(A, T)` plays `-𝓘(A)`; take `o' = s o`.
  let A := coordMod Φ.basis (𝔭.p ^ n) ∘ W
  obtain ⟨_, T, f, joint : Uniform (pair A T), rfl⟩ :=
    (hW.uniform (ω := Φ.basis)).exists_eq_comp_of_independent hW.independent
  let o := info X T ∔ oppositeInfo X (pair A T)
  refine ⟨s • o, ?_, fun {x r _} hx hr => ?_⟩
  · -- The point of `γ` reduces to `𝓘(A)`, which is opposite to `o`. Multiply by `s`.
    have reduced : red (ζ u W) = s • red (info X A) := by
      rw [eq, digitPoint_smul, 𝔭.red_smul, h.red_digitPoint hW]
    have opposite : IsOpposite (red (info X A)) (red o) := 𝔭.isOpposite_red_info joint
    rw [reduced, 𝔭.red_smul]
    exact opposite.smul s
  -- As `x` depends only on `T`, it costs nothing against `o`; `ζ r W` costs at most its mass.
  have acute : 0 ≤ ⟪x, o⟫ :=
    (hx.mono (.comp_left .rfl f)).inner_info_coneAdd_nonneg joint.snd.dependsOnFinite
  have cost : -profileMass r ≤ ⟪ζ r W, o⟫ := neg_profileMass_le_inner_info_coneAdd
    (h.isCompactlySupported_of_isSupportedIn hr) hW.dependsOnFinite joint.snd
  -- The mass of `r` is `⟪r, γ⟫`, as `γ = 1` where `r ≠ 0`.
  calc -profileInner r u = s * -profileMass r := by
        simp [eq, profileInner_smul_right, profileInner_eq_profileMass hr]
    _ ≤ s * (⟪x, o⟫ + ⟪ζ r W, o⟫) := by grw [← acute, ← cost, zero_add]
    _ ≤ s * ⟪x ∔ ζ r W, o⟫ := by
        simp only [inner_comm _ o]
        grw [inner_add_inner_le]
    _ = ⟪x ∔ ζ r W, s • o⟫ := (CatZeroCone.inner_smul_right ..).symm

namespace IsCentral

variable (h : Φ.IsCentral X 𝔭 n γ u)
include h

/-- A central profile lies under `γ`. -/
theorem isSupportedIn : ∀ k, (u k).IsSupportedIn γ :=
  let ⟨_, _, sum, _⟩ := h.exists_add
  h.isPeriodSum.isSupportedIn_of_le (sum.le.trans' (by simp))

variable (hW : UniformMod (𝔭.p ^ n) W Z)
include hW

/-- **Central profiles have opposites.** Let `u` be central under `γ` (`IsCentral`), and let `W` be
uniform modulo `p ^ n` given `Z`. There is a point `z'` whose reduction and that of `z = ζ u W` add
up to zero, with the following property. Let `w = x ∔ ζ r W`, where the centered `x` depends only on
`Z` and the profile `r` vanishes where `γ` does. Then `⟪w, z⟫` is the inner product `∑ ∫ r u dμ / μ`
of the profiles, and `⟪w, z'⟫` is its negative (`Splits`). -/
theorem exists_isOpposite : ∃ z', IsOpposite (red (ζ u W)) (red z') ∧
    ∀ {x r} [IsCentered x], DependsOnVar x Z → (∀ k, (r k).IsSupportedIn γ) →
      Splits (ζ u W) z' (x ∔ ζ r W) ∧ ⟪x ∔ ζ r W, ζ u W⟫ = profileInner r u := by
  -- The point `ζ u W ∔ ζ v W` of `u + v = s γ` has an opposite `o'`. Take `z' = ζ v W ∔ o'`.
  obtain ⟨v, s, sum, kept⟩ := h.exists_add
  have fills := h.isPeriodSum
  have under : ∀ k, ((u + v) k).IsSupportedIn γ := fills.isSupportedIn_of_le sum.le
  have on_u := h.isSupportedIn
  have on_v (k) : (v k).IsSupportedIn γ := (under k).of_le (by simp)
  obtain ⟨o', opposite, loss⟩ := fills.exists_isOpposite (X := X) hW sum
  -- `ζ (u + v) W` and `o'` split both summands, so `ζ u W` and `z'` have opposite reductions.
  have splits {e} (he : ∀ k, (e k).IsSupportedIn γ) : Splits (ζ (u + v) W) o' (ζ e W) := by
    have product : ⟪ζ e W, ζ (u + v) W⟫ = profileInner e (u + v) :=
      fills.inner_digitPoint_eq_profileInner he under hW
    have cost : -profileInner e (u + v) ≤ ⟪ζ e W, o'⟫ := by simpa using loss (.zero _) he
    exact (𝔭.isOpposite_of_red opposite).splits_of_nonneg (by linarith)
  have red_add : red (ζ u W) ∔ red (ζ v W) = red (ζ (u + v) W) := by
    rw [fills.digitPoint_add on_u on_v hW, (kept hW.unconditional).red_coneAdd]
  have reverse : IsOpposite (red (ζ u W)) (red (ζ v W ∔ o')) :=
    isOpposite_red_coneAdd opposite (splits on_u) (splits on_v) red_add
  -- The products of `w` with `z` and `z'` are at least `⟪r, u⟫` and `-⟪r, u⟫`.
  refine ⟨_, reverse, fun {x r _} hx hr => ?_⟩
  have gain {e} (he : ∀ k, (e k).IsSupportedIn γ) : profileInner r e ≤ ⟪x ∔ ζ r W, ζ e W⟫ :=
    calc profileInner r e = 0 + ⟪ζ e W, ζ r W⟫ := by
          rw [zero_add, inner_comm, fills.inner_digitPoint_eq_profileInner hr he hW]
      _ ≤ ⟪ζ e W, x⟫ + ⟪ζ e W, ζ r W⟫ := by
          grw [← fills.inner_digitPoint_nonneg he hW
            (hx.isFinitelySupported hW.dependsOnFinite_right)]
      _ ≤ ⟪x ∔ ζ r W, ζ e W⟫ := by grw [inner_add_inner_le, inner_comm]
  set w := x ∔ ζ r W
  have upper : profileInner r u ≤ ⟪w, ζ u W⟫ := gain on_u
  have lower : -profileInner r u ≤ ⟪w, ζ v W ∔ o'⟫ :=
    calc _ = profileInner r v + -profileInner r (u + v) := by
          simp [profileInner_add_right (fills.isCompactlySupported_of_isSupportedIn hr)]
      _ ≤ ⟪w, ζ v W⟫ + ⟪w, o'⟫ := add_le_add (gain on_v) (loss hx hr)
      _ ≤ _ := inner_add_inner_le ..
  -- Their sum is at most `0`, so both bounds are exact.
  have line : IsOpposite (ζ u W) (ζ v W ∔ o') := 𝔭.isOpposite_of_red reverse
  have cancel : ⟪w, ζ u W⟫ + ⟪w, ζ v W ∔ o'⟫ ≤ 0 := line.inner_add_inner_nonpos w
  exact ⟨line.splits_of_nonneg (by linarith), by linarith⟩

/-- **Associativity for a central summand.** Let `u` be central and `r` lie under `γ`, let `W` be
uniform modulo `p ^ n` given `Z`, and let the centered `x` depend only on `Z`. Then
`x ∔ ζ (r + u) W = (x ∔ ζ r W) ∔ ζ u W`, although `∔` is not associative in general. -/
theorem coneAdd_add (hx : DependsOnVar x Z) (hr : ∀ k, (r k).IsSupportedIn γ) :
    x ∔ ζ (r + u) W = x ∔ ζ r W ∔ ζ u W := by
  -- The point `ζ u W` and its opposite `z'` split each `x ∔ ζ r W`, so both `x` and `ζ r W`.
  obtain ⟨z', opposite, splits⟩ := h.exists_isOpposite hW
  have first : Splits (ζ u W) z' x := by
    simpa [digitPoint_zero] using (splits hx isSupportedIn_zero).1
  have second : Splits (ζ u W) z' (ζ r W) := by simpa using (splits (.zero _) hr).1
  -- Hence these two split `ζ u W`, and the sum of the three points is associative.
  have both : Splits x (ζ r W) (ζ u W) :=
    first.of_isOpposite (𝔭.isOpposite_of_red opposite) second
  calc x ∔ ζ (r + u) W = x ∔ (ζ r W ∔ ζ u W) := by
        rw [h.isPeriodSum.digitPoint_add hr h.isSupportedIn hW]
    _ = _ := both.coneAdd_assoc.symm

/-- For `u`, `r`, `W`, `x` as in `coneAdd_add`, reduction does not change `⟪x ∔ ζ r W, ζ u W⟫`. -/
theorem preservesInner_coneAdd (hx : DependsOnVar x Z) (hr : ∀ k, (r k).IsSupportedIn γ) :
    𝔭.PreservesInner (x ∔ ζ r W) (ζ u W) :=
  let ⟨_, opposite, splits⟩ := h.exists_isOpposite hW
  preservesInner_of_splits opposite (splits hx hr).1

/-- If `u` is central, `r` lies under `γ` and `W` is uniform modulo `p ^ n` given `Z`, reduction
does not change `⟪ζ r W, ζ u W⟫`. -/
theorem preservesInner (hr : ∀ k, (r k).IsSupportedIn γ) : 𝔭.PreservesInner (ζ r W) (ζ u W) := by
  simpa using h.preservesInner_coneAdd hW (.zero _) hr

/-- **Adding a central profile.** Let `u` be central under `γ`, let `W` be uniform modulo `p ^ n`
given `Z`, let centered `x`, `y` depend only on `Z`, and let the profiles `r`, `r'` lie under `γ`.
Adding `u` to `r` raises the local pairing of `y ∔ ζ r' W` and `x ∔ ζ r W` by exactly
`∑ ∫ r' u dμ / μ`. -/
theorem pairing_add {B : X → X → ℝ} (hB : 𝔭.IsLocalPairing B) (hx : DependsOnVar x Z)
    (hy : DependsOnVar y Z) (hr : ∀ k, (r k).IsSupportedIn γ) (hr' : ∀ k, (r' k).IsSupportedIn γ) :
    B (y ∔ ζ r' W) (x ∔ ζ (r + u) W) =
      B (y ∔ ζ r' W) (x ∔ ζ r W) + profileInner r' u := by
  -- The point of `u` and its opposite split both arguments.
  obtain ⟨z', opposite, splits⟩ := h.exists_isOpposite hW
  obtain ⟨split, product⟩ := splits hy hr'
  rw [h.coneAdd_add hW hx hr, hB.apply_coneAdd opposite (splits hx hr).1 split, product]

/-- For `u`, `r`, `W`, `x` as in `coneAdd_add`, the reduction of `x ∔ ζ (r + u) W` is the sum of the
reductions of `x ∔ ζ r W` and `ζ u W`. -/
theorem red_coneAdd_add (hx : DependsOnVar x Z) (hr : ∀ k, (r k).IsSupportedIn γ) :
    red (x ∔ ζ (r + u) W) = red (x ∔ ζ r W) ∔ red (ζ u W) := by
  rw [h.coneAdd_add hW hx hr, (h.preservesInner_coneAdd hW hx hr).red_coneAdd]

/-- The case of `pairing_add` where `β` is the inner product of the reductions and no digit point
stands beside `x`: adding `ζ u W` to `x` raises `β(y ∔ ζ r W, x)` by exactly `⟪r, u⟫`. -/
theorem inner_red_coneAdd (hx : DependsOnVar x Z) (hy : DependsOnVar y Z)
    (hr : ∀ k, (r k).IsSupportedIn γ) :
    ⟪red (y ∔ ζ r W), red (x ∔ ζ u W)⟫ = ⟪red (y ∔ ζ r W), red x⟫ + profileInner r u := by
  simpa [digitPoint_zero] using
    h.pairing_add hW 𝔭.isLocalPairing_inner_red hx hy isSupportedIn_zero hr

/-- The case `r' = 0` of `pairing_add`: for centered `x`, `y` that depend only on `Z` and `r` under
`γ`, adding the central `u` to `r` does not change `β(y, x ∔ ζ r W)`. -/
theorem pairing_add_eq {B : X → X → ℝ} (hB : 𝔭.IsLocalPairing B) (hx : DependsOnVar x Z)
    (hy : DependsOnVar y Z) (hr : ∀ k, (r k).IsSupportedIn γ) :
    B y (x ∔ ζ (r + u) W) = B y (x ∔ ζ r W) := by
  simpa [digitPoint_zero] using h.pairing_add hW hB hx hy hr isSupportedIn_zero

/-- The case `r = 0` of `inner_red_coneAdd`: for centered `x`, `y` that depend only on `Z`, adding
`ζ u W` to `x` does not change `⟪ȳ, x̄⟫`. -/
theorem inner_red_coneAdd_eq (hx : DependsOnVar x Z) (hy : DependsOnVar y Z) :
    ⟪red y, red (x ∔ ζ u W)⟫ = ⟪red y, red x⟫ := by
  simpa [digitPoint_zero] using h.inner_red_coneAdd hW hx hy isSupportedIn_zero

end IsCentral

/-! ### Central weights form a closed cone

A *weight* `g` is a function of the sheet and of `μ`. It is called central if its product `g γ` with
the period sum is central. -/

/-- **If `(a, b)` and `(e, a + b)` are preserved pairs, so is `(e, b)`.** Write `ζ a` for the point
that weighs the digits of `V` by `a`, let `e`, `a` and `b` lie under a period sum of modulus
`p ^ n`, and let `V` be uniform modulo `p ^ n`. If reduction at the prime keeps the inner products
`⟪ζ a, ζ b⟫` and `⟪ζ e, ζ (a + b)⟫`, it keeps `⟪ζ e, ζ b⟫`. -/
theorem _root_.FiltrationCone.IsPeriodSum.preservesInner_of_add {e}
    (fills : IsPeriodSum 𝔭.p n γ) (he : ∀ k, (e k).IsSupportedIn γ)
    (ha : ∀ k, (a k).IsSupportedIn γ) (hb : ∀ k, (b k).IsSupportedIn γ)
    (hV : UniformMod (𝔭.p ^ n) V)
    (kept : 𝔭.PreservesInner (ζ a V) (ζ b V)) (h : 𝔭.PreservesInner (ζ e V) (ζ (a + b) V)) :
    𝔭.PreservesInner (ζ e V) (ζ b V) := by
  -- Reduction lowers neither of the two products and keeps their sum.
  refine le_of_add_le_add_left (a := ⟪ζ e V, ζ a V⟫) ?_
  calc ⟪ζ e V, ζ a V⟫ + ⟪red (ζ e V), red (ζ b V)⟫
    _ ≤ ⟪red (ζ e V), red (ζ a V) ∔ red (ζ b V)⟫ := by
        grw [𝔭.inner_le_inner_red (ζ e V), inner_add_inner_le]
    _ = ⟪ζ e V, ζ (a + b) V⟫ := by
        rw [← kept.red_coneAdd, ← fills.digitPoint_add ha hb hV, h.inner_red_eq]
    _ = ⟪ζ e V, ζ a V⟫ + ⟪ζ e V, ζ b V⟫ := by
        rw [fills.inner_digitPoint_add he ha hb hV, fills.inner_digitPoint_eq_profileInner he hb hV]

variable {g g' : κ → Profile}

local notation "𝛄" => fun _ : κ => γ
local notation "Central" g:max => IsCentral X Φ 𝔭 n γ (g • fun _ : κ => γ)

/-- **A test for central weights**, from which the closure properties below follow. Let `γ` be the
0/1 weight formed from `n` intervals `(t, p t]` (`IsPeriodSum`). Then `g γ` is central if and only
if reduction modulo `𝔭` does not change the inner product of the digit points `ζ r V` and
`ζ (g γ) V`, for all profiles `r` that vanish where `γ` does and all `V` uniform modulo `p ^ n`. -/
theorem isCentral_iff (fills : IsPeriodSum 𝔭.p n γ) : Central g ↔
    ∀ V r, UniformMod (𝔭.p ^ n) V → (∀ k, (r k).IsSupportedIn γ) →
      𝔭.PreservesInner (ζ r V) (ζ (g • 𝛄) V) := by
  refine ⟨fun h _ _ => h.preservesInner, fun kept => ?_⟩
  -- For a bound `s` of `g` the complement `(s - g) γ` is such an `r`.
  obtain ⟨s, le⟩ := Profile.exists_uniform_bound_of_finite g
  let v := (s • 1 - g) • 𝛄
  have sum : g • 𝛄 + v = s • 𝛄 := by
    ext k j μ : 3
    simp [v, ← add_mul, le]
  have under (k) : (v k).IsSupportedIn γ := (fills.isSupportedIn_of_le sum.le k).of_le (by simp)
  exact ⟨fills, v, s, sum, fun hV => (kept _ _ hV under).symm⟩

/-- **Sums and differences.** If `g'` is central, then `g + g'` is central if and only if `g` is. -/
theorem IsCentral.add_iff (h : Central g') : Central (g + g') ↔ Central g := by
  have fills := h.isPeriodSum
  rw [isCentral_iff fills, isCentral_iff fills, add_smul]
  refine forall₄_congr fun V r hV under => ?_
  -- The weight `g'` adds the same product `⟪r, g' γ⟫` before and after reduction.
  have on_g (k) : ((g • 𝛄) k).IsSupportedIn γ :=
    fun _ _ ne => fills.eq_one (right_ne_zero_of_mul ne)
  have before : ⟪ζ r V, ζ (g • 𝛄 + g' • 𝛄) V⟫ =
      ⟪ζ r V, ζ (g • 𝛄) V⟫ + profileInner r (g' • 𝛄) :=
    fills.inner_digitPoint_add under on_g h.isSupportedIn hV
  have after : ⟪red (ζ r V), red (ζ (g • 𝛄 + g' • 𝛄) V)⟫ =
      ⟪red (ζ r V), red (ζ (g • 𝛄) V)⟫ + profileInner r (g' • 𝛄) := by
    -- This is `pairing_add` for the product of the reductions, with no independent summands.
    simpa using h.pairing_add hV 𝔭.isLocalPairing_inner_red (.zero _) (.zero _) on_g under
  simp only [PreservesInner, before, after, add_le_add_iff_right]

/-- A multiple of a central weight is central. -/
theorem IsCentral.smul (h : Central g) (c : ℝ≥0) : Central (c • g) := by
  refine (isCentral_iff h.isPeriodSum).2 fun V r hV under => ?_
  -- The point is scaled by `c`, and so are both products.
  have kept : 𝔭.PreservesInner (ζ r V) (ζ (g • 𝛄) V) := h.preservesInner hV under
  rw [smul_assoc, digitPoint_smul]
  simp [PreservesInner, 𝔭.red_smul, CatZeroCone.inner_smul_right, kept.inner_red_eq]

/-- **Limits of central weights are central**, for bounded sequences that converge almost
everywhere. -/
theorem IsCentral.of_tendsto {δ : ℕ → κ → Profile} (h : ∀ i, Central (δ i))
    (le : ∀ i, δ i ≤ s • 1) (le' : g ≤ s • 1)
    (lim : ∀ᵐ μ, ∀ k, Tendsto (δ · k μ) atTop (𝓝 (g k μ))) : Central g := by
  have fills := (h 0).isPeriodSum
  refine (isCentral_iff fills).2 fun V r hV under => ?_
  -- The points of the `δ i` tend to the point of `g`, as all weights lie below `s γ`.
  have below {g : κ → Profile} (le : g ≤ s • 1) : g • 𝛄 ≤ s • 𝛄 :=
    fun k j μ => mul_le_mul_left ((le k μ).trans_eq (mul_one s)) _
  have limit : Tendsto (fun i => ζ (δ i • 𝛄) V) atTop (𝓝 (ζ (g • 𝛄) V)) :=
    (fills.hasFullNorm (fills.isSupportedIn_of_le le_rfl) hV).tendsto_digitPoint
      (below <| le ·) (below le') (lim.mono fun μ lim k j => (lim k).mul_const _)
  -- Reduction is continuous, so the points `x` that form a preserved pair with `ζ r V` are a
  -- closed set. It holds the points of the `δ i`, hence their limit.
  have closed : IsClosed {x : X | ⟪red (ζ r V), red x⟫ ≤ ⟪ζ r V, x⟫} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact closed.mem_of_tendsto limit (.of_forall fun i => (h i).preservesInner hV under)

end SplittingHoms

end FiltrationCone
