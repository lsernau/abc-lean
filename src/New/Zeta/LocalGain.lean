import New.Lift.Height.DigitPoints

/-!
# Height bounds up to a distance, and local gains: the product formula for finite sums

This file gives the form of height bound that links the two halves of the Castelnuovo–Severi
inequality: `HeightUpperBound` proves bounds `NearHeightLEOn` (at the end of the file), and
`HeightLowerBound` turns them into bounds for prime sums. Let `X` be the filtration cone over a
number field `L` (`FiltrationCone`), a CAT(0) cone of limits of real filtrations `y` with a sum `∔`
and an inner product. A definable filtration (finitely many steps, built from the steps of the
filtrations of the adelic model, step 4, by sums, images and kernels) has the Arakelov height
`-∫ deg y_a da`. For integer jumps in `[-ρ, ρ]` it is only at least `-C ρ`
(`exists_height_truncate_le`). In the limit jumps are divided by `k!` and heights by `(k!)²`, so
limits of such filtrations have heights `≥ 0`. For a Lipschitz constant `Λ ≥ 0` (not von Mangoldt's
function) let `H_Λ = lipschitzHeight Λ ≥ 0` be the largest `Λ`-Lipschitz function below these
heights. Digit points are not shown to be such limits, only to be near some; hence the envelope.
`NearHeightLE r x D` says `H_Λ x ≤ D + Λ r` for all `Λ`. At a prime `𝔭` the local pairing `β(y, u)`
(`𝔭.pairing`) is the rate, in the unit `log N𝔭 / [L : ℚ]`, at which the degree of `y` grows when
the lattice at `𝔭` gets the
denominators `𝔭 ^ (-a)` on the steps `u_a`.

Main result (`nearHeightLE_coneSum_sub_gain`): if the points `z i` have the bounds `D i`, their sum
`w` has the bound `∑ D i - ∑_𝔭 (log N𝔭 / [L : ℚ]) (∑ β(z i, u_𝔭) - β(w, u_𝔭))`, with an error linear
in the distances. Proof: for the moved lattices the height is still subadditive, and it is
`H - ∑_𝔭 (log N𝔭 / [L : ℚ]) β(·, u_𝔭)` up to a change of the Lipschitz constant. The bracket is the
*local gain* at `𝔭`; `HeightUpperBound.MainTerm` reads it in the form
`NearHeightLE.sub_gain_of_condProj`. The bound is called the *product formula* for its use, although
it is an inequality, of the type of Liouville's. In `L²` let `z 1`, `z 2` be the indicators of the
lines through `(1, 0)` and `(1, a)`, `0 ≠ a ∈ 𝓞 L`, of heights `0` and `h(1 : a) ≤ log (house a)`;
their sum `w` has the one jump `1` and height zero. Give the first line the denominator `𝔭 ^ (-m)`,
`m = ord_𝔭 a`. Each of the three pairings, a length of lattices, is `m`, the bracket is `m + m - m`,
and `∑_𝔭 ord_𝔭(a) log N𝔭 / [L : ℚ] ≤ log (house a)` results. In the cone a fixed filtration has
height zero; there read `a ^ k!` for `a`. A fixed `V` still gives a digit point a height, as degrees
`k! μ` carry the scale.
-/

open Function Discrete CatZeroCone NumberField IsDedekindDomain ModP
open scoped NNReal RealInnerProductSpace

namespace FiltrationCone

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {α : Type}

/-- The point `x` has height at most `D` *up to the distance* `r`: for every `Λ` the `Λ`-Lipschitz
height of `x` is at most `D + Λ r`. The bound holds if `x` lies within `r` of a limit of definable
filtrations of height at most `D`; so `r` and `D` record an error in the distance and a bound for
the height, before `Λ` is chosen. -/
def NearHeightLE (r : ℝ) (x : X) (D : ℝ) : Prop := ∀ Λ, lipschitzHeight Λ x ≤ D + Λ * r

/-- The point `x` has height at most `D`: the case `r = 0` of `NearHeightLE`. -/
abbrev HeightLE (x : X) (D : ℝ) : Prop := NearHeightLE 0 x D

/-- The apex of the cone has height zero. -/
theorem heightLE_zero : HeightLE (0 : X) 0 := fun _ => lipschitzHeight_zero.trans_le (by simp)

/-- The information point `𝓘(Z)` of a random variable `Z` (`info`; for `Z` on finitely many sites
its squared norm is the entropy) has height zero. -/
theorem heightLE_info_zero (Z : SampleSpace → α) : HeightLE (info X Z) 0 :=
  fun _ => by simp [lipschitzHeight_info]

/-- For uniform `Z` the point `𝓘⁻(Z)` stands for `-𝓘(Z)`, being made like `𝓘(Z)` with the
coefficients `-1` for `1`. It has height zero, so `HeightUpperBound` can remove a summand `𝓘(Z)` at
no cost. -/
theorem heightLE_oppositeInfo_zero (Z : SampleSpace → α) : HeightLE (oppositeInfo X Z) 0 :=
  fun _ => by simp [lipschitzHeight_oppositeInfo]

namespace NearHeightLE

variable {x x' : X} {D D' r r' : ℝ} (h : NearHeightLE r x D)
include h

/-- The distance and the bound for the height may be increased. -/
theorem mono (hr : r ≤ r') (hD : D ≤ D') : NearHeightLE r' x D' := fun Λ => by grw [h Λ, hr, hD]

/-- The bound passes to a point within `r'` of `x`, with the distance `r + r'`. -/
theorem of_dist_le (near : dist x x' ≤ r') : NearHeightLE (r + r') x' D := fun Λ => by
  grw [lipschitzHeight_le_add_dist (y := x), h Λ, dist_comm, near, mul_add, add_assoc]

/-- The distance and the bound for the height are both homogeneous of degree one. -/
theorem smul (c : ℝ≥0) : NearHeightLE (c * r) (c • x) (c * D) := fun Λ => by
  grw [lipschitzHeight_smul, h Λ, mul_add, mul_left_comm]

/-- In a sum under `∔` the distances add, and so do the bounds for the height. -/
theorem coneAdd (h' : NearHeightLE r' x' D') : NearHeightLE (r + r') (x ∔ x') (D + D') :=
  fun Λ => by grw [lipschitzHeight_coneAdd_le, h Λ, h' Λ, mul_add, add_add_add_comm]

/-- Adding a multiple of a point of height zero changes neither the distance nor the bound. -/
theorem coneAdd_smul {o : X} (free : HeightLE o 0) (c : ℝ≥0) : NearHeightLE r (x ∔ c • o) D := by
  simpa using h.coneAdd (free.smul c)

/-- The projection onto the points that depend only on `Z` satisfies the same bound. -/
theorem condProj (Z : SampleSpace → α) : NearHeightLE r (condProj Z x) D :=
  fun Λ => (lipschitzHeight_condProj_le x).trans (h Λ)

end NearHeightLE

/-! ### The product formula -/

variable {ι : Type} [Fintype ι] {S : Finset (HeightOneSpectrum (𝓞 L))} {Λ₀ R : ℝ}

/-- **The product formula for nearby points**: local gains lower the height of a sum. Let `z i` have
height at most `D i` up to the distance `r i`, let `o` have height zero, and let `w` be the sum of
the `z i` and `o`. Suppose that at each prime `𝔭` of a finite set `S` some `u` of norm at most `R`
has `gain 𝔭 ≤ ∑ β(z i, u) + β(o, u) - β(w, u)`, for the local pairing `β` at `𝔭`. Let `R` times the
sum of the numbers `log N𝔭 / [L : ℚ]` be at most `Λ₀`. Then `w` has height at most
`∑ (D i + 2 Λ₀ r i) - ∑ (log N𝔭 / [L : ℚ]) gain 𝔭` up to the distance `∑ r i`. The term `2 Λ₀ r i`
appears since the sum of the local pairings is `Λ₀`-Lipschitz, and it is taken both at `z i` and at
`w`. -/
theorem nearHeightLE_coneSum_sub_gain {z : ι → X} {D r : ι → ℝ}
    (hz : ∀ i, NearHeightLE (r i) (z i) (D i))
    {o : X} (free : HeightLE o 0) {gain : HeightOneSpectrum (𝓞 L) → ℝ}
    (hΛ₀ : (∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm) * R ≤ Λ₀) (test : ∀ 𝔭 ∈ S, ∃ u, ‖u‖ ≤ R ∧
      gain 𝔭 + 𝔭.pairing.pair (coneSum .univ z ∔ o) u ≤
        ∑ i, 𝔭.pairing.pair (z i) u + 𝔭.pairing.pair o u) :
    NearHeightLE (∑ i, r i) (coneSum .univ z ∔ o)
      (∑ i, (D i + 2 * (Λ₀ * r i)) - ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm * gain 𝔭) := by
  -- Let `x 𝔭` be the point `u` chosen at `𝔭`, and move the lattices along these points. The sum `b`
  -- of the local terms has norm at most `Λ₀`.
  choose! x norm_le gain_le using test
  let b (u) := ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm * 𝔭.pairing.pair u (x 𝔭)
  have nonneg (𝔭 : HeightOneSpectrum (𝓞 L)) := 𝔭.normalizedLogNorm_pos.le
  have norm_b : ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm * ‖x 𝔭‖ ≤ Λ₀ := by
    grw [← hΛ₀, Finset.sum_mul]
    exact Finset.sum_le_sum fun 𝔭 h𝔭 => mul_le_mul_of_nonneg_left (norm_le 𝔭 h𝔭) (nonneg 𝔭)
  lift Λ₀ to ℝ≥0 using norm_b.trans' <| Finset.sum_nonneg fun 𝔭 _ =>
    mul_nonneg (nonneg 𝔭) (CatZeroCone.norm_nonneg _)
  have moved : IsLocalSum Λ₀ b := ⟨S, x, norm_b, rfl⟩
  set w := coneSum .univ z ∔ o
  have gains : ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm * gain 𝔭 + b w ≤ ∑ i, b (z i) + b o := by
    simp only [b, Finset.sum_comm (s := .univ (α := ι)), ← Finset.mul_sum,
      ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_le_sum fun 𝔭 h𝔭 => mul_le_mul_of_nonneg_left (gain_le 𝔭 h𝔭) (nonneg 𝔭)
  -- Pass to the height for the moved lattices, which is subadditive, and back.
  intro Λ
  have subadditive := calc lipschitzHeight Λ w - b w
    _ ≤ lipschitzHeight (Λ + Λ₀) w b := moved.sub_le_lipschitzHeight
    _ ≤ ∑ i, lipschitzHeight (Λ + Λ₀) (z i) b + lipschitzHeight (Λ + Λ₀) o b := by
        grw [lipschitzHeight_coneAdd_le, lipschitzHeight_coneSum_le]
    _ ≤ ∑ i, (D i + (Λ + 2 * Λ₀) * r i - b (z i)) - b o := by
        grw [moved.lipschitzHeight_le_sub, moved.lipschitzHeight_le_sub, (hz · _), free _]
        simp [sub_eq_add_neg]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at subadditive ⊢
  linarith

/-- **Local pairings save height.** Let `y` have height at most `D` up to the distance `r`, and let
`u` have height zero. Let the local pairing `β(y, u)` be at least `c` at each prime of a finite set
`S` whose numbers `log N𝔭 / [L : ℚ]` have sum `W`. Let `Z` be a random variable, and let `s • q` be
the point nearest to `s • y ∔ u` among those that depend only on `Z` (`condProj`), for all `s ≥ 0`.
Then `q` has height at most `D + 2 W ‖u‖ r - W (c - ⟪y, u⟫)` up to the distance `r`. -/
theorem NearHeightLE.sub_gain_of_condProj {y u q : X} {r D W c : ℝ} (h : NearHeightLE r y D)
    (free : HeightLE u 0) (hW : ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm = W)
    (le : ∀ 𝔭 ∈ S, c ≤ 𝔭.pairing.pair y u) {Z : SampleSpace → α}
    (projected : ∀ s : ℝ≥0, ModP.condProj Z (s • y ∔ u) = s • q) :
    NearHeightLE r q (D + 2 * (W * ‖u‖ * r) - W * (c - ⟪y, u⟫)) := by
  -- By the product formula the sum saves `β(s y, u) + β(u, u) - β(s y ∔ u, u)` at each prime, and
  -- `β(s y ∔ u, u) ≤ β(u, u) + s ⟪y, u⟫ + s² ‖y‖² / 2`; divide by `s` and let `s → 0`.
  -- It is enough to save `g s` at each prime, for every `s > 0`.
  intro Λ
  let g (s : ℝ) := c - ⟪y, u⟫ - s * ‖y‖ ^ 2 / 2
  suffices ∀ s > 0, lipschitzHeight Λ q ≤ D + 2 * (W * ‖u‖ * r) - W * g s + Λ * r by
    simpa [g] using le_apply_zero this
  intro s pos
  lift s to ℝ≥0 using pos.le
  -- The sum `s • y ∔ u` is nearly parallel to `u`. Test with `u` at every prime.
  let β (𝔭 : HeightOneSpectrum (𝓞 L)) := (𝔭.pairing (X := X)).pair
  have gain (𝔭) (h𝔭 : 𝔭 ∈ S) : s * g s + β 𝔭 (s • y ∔ u) u ≤ β 𝔭 (s • y) u + β 𝔭 u u := by
    have parallel : β 𝔭 (s • y ∔ u) u ≤ β 𝔭 u u + (s * ⟪y, u⟫ + (s * ‖y‖) ^ 2 / 2) := by
      simpa only [one_mul, CatZeroCone.norm_smul, CatZeroCone.inner_smul_left] using
        𝔭.pairing.pair_coneAdd_le (s • y) u
    have homogeneous : β 𝔭 (s • y) u = s * β 𝔭 y u := 𝔭.pairing.smul_left ..
    linear_combination parallel - homogeneous + (s : ℝ) * le 𝔭 h𝔭
  -- The product formula for the single point `s • y`, with `u` as the point of height zero.
  have bound := nearHeightLE_coneSum_sub_gain (ι := Unit) (fun _ => h.smul s) free le_rfl
    fun 𝔭 h𝔭 => ⟨u, le_rfl, by simpa using gain 𝔭 h𝔭⟩
  -- Project to `s • q`. The height is homogeneous, so the bound can be divided by `s`.
  have scaled : s * lipschitzHeight Λ q ≤
      s * D + 2 * (W * ‖u‖ * (s * r)) - W * (s * g s) + Λ * (s * r) := by
    simpa [projected, lipschitzHeight_smul, ← Finset.sum_mul, hW] using bound.condProj Z Λ
  exact le_of_mul_le_mul_left (by linear_combination scaled) pos

/-! ### Bounds on a set of vectors -/

/-- The vectors over `𝓞 L` all of whose coordinates lie in the subring `R` and have house at most
the real number `q`, that is, have all their conjugates of absolute value at most `q`; the usual set
of values in `NearHeightLEOn`. For `R = ⊥` these are the integer vectors up to `q`. -/
def houseBall (q : ℝ) (R : Subring (𝓞 L) := ⊤) : Set (ι → 𝓞 L) :=
  {x | ∀ i, house (x i : L) ≤ q ∧ x i ∈ R}

variable {R : Subring (𝓞 L)}

omit [Fintype ι] in
@[gcongr] theorem houseBall_subset {q q' : ℝ} (le : q ≤ q') :
    (houseBall q R : Set (ι → 𝓞 L)) ⊆ houseBall q' R :=
  fun _ small i => (small i).imp_left (·.trans le)

omit [Fintype ι] in
theorem intCast_mem_houseBall {q : ℝ} {A : ι → ℤ} (le : ∀ k, |(A k : ℝ)| ≤ q) :
    Int.cast ∘ A ∈ houseBall (L := L) q R :=
  fun k => ⟨by simpa using le k, intCast_mem R _⟩

variable (X) in
/-- A height bound for a digit profile `a` that is uniform over a set `B` of vectors over `𝓞 L`: for
every random vector `V` of full norm with values in `B`, the digit point `ζ a V` has height at most
`D` up to the distance `r` (`NearHeightLE`). The profile `a k j μ` gives the weight of the digit `j`
of the coordinate `k` at the real parameter `μ > 0`. The point `ζ a V` (`digitPoint`) is made from
the digits of `E + V` and `E`, for uniform residues `E` modulo powers of a prime `P → ∞`; no
expansion of `V` is taken (`Lift.DigitPoint.DigitFiltration`). *Full norm* (`HasFullNorm`) is the
largest norm possible, the `L²(dμ / μ)` norm of `a`; example: for a prime `p` and `t > 0`, `V`
uniform in `[0, p)` and `a` one on the digit `0` over `(t, p t]`.
`exists_nearHeightLEOn_windowStack` proves such a bound, and `index_inequality` assumes it. -/
def NearHeightLEOn (r : ℝ) (B : Set (ι → 𝓞 L)) (a : ι → DigitProfile) (D : ℝ) : Prop :=
  ∀ V : SampleSpace → ι → 𝓞 L, (∀ o, V o ∈ B) → HasFullNorm X a V →
    NearHeightLE r (X.digitPoint a V) D

variable {a : ι → DigitProfile} {D r : ℝ}

/-- The distance and the bound may be increased, and the set of vectors made smaller. -/
theorem NearHeightLEOn.mono {B B' D' r'} (h : NearHeightLEOn X r B a D)
    (hr : r ≤ r') (hB : B' ⊆ B) (hD : D ≤ D') : NearHeightLEOn X r' B' a D' :=
  fun V mem detached => (h V (hB <| mem ·) detached).mono hr hD

/-- A bound for `b = a ∘ e` on a ball is one for `a`, if `e` is an injection of coordinates and the
profiles `a k` vanish off its range. -/
theorem NearHeightLEOn.of_comp {ι' : Type} [Fintype ι'] {q b}
    (h : NearHeightLEOn X r (houseBall q R) b D) (e : ι' ↪ ι) (eq : ∀ k, b k = a (e k))
    (off : ∀ k ∉ Set.range e, a k = 0) : NearHeightLEOn X r (houseBall q R) a D := by
  obtain rfl := funext eq
  intro V mem detached
  rw [← X.digitPoint_comp e detached.dependsOnFinite off]
  exact h _ (fun o _ => mem o _) (detached.comp_of_le e.injective le_rfl)

end FiltrationCone
