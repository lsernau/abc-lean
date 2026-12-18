import Lib.LinearAlgebra.Subspace.Chain
import Lib.Theta.SmallHeight.Determinant

/-!
# The determinant inequality

This file shows that, on average over the places, theta functions are hardly larger on an abelian
subvariety `B` than on a group `Γ` of points, where a multiple of each small point of `Γ` lies on
`B`. Let `τ` be a principally polarised torus of dimension `g` with algebraic moduli, and let `H`
exceed the height of its theta constants by at least one. Let `S` be the set of the points of `Γ`
whose canonical heights are at most a small fraction of `H`. A theta function of *order* `D` is a
section of the `D`-th power of the polarisation with the trivial semicharacter; for odd `D` and
`g > 0` there is none but zero. At a place `w` its *canonical norm* is its absolute
value times `exp (-D λ)`, for the canonical local height `λ`.

For each bounded order `D`, the main result (`determinant_inequality`) gives an endomorphism `q`
that annihilates `S`, whose kernel has the identity component `B`, and a function `F` of the place
with average at most `C H`. If `ξ` is a real vector with `q ξ = 0`, so a point of `B`, and a theta
function of order `D` is not zero at `c + ξ` and `e^ε` times larger there than on a coset `c + Γ`,
then `ε ≤ F w / C'`. Here `C' ≫ C` are terms of a fast-growing
sequence `σ` that need only depend on `g`. The reason is that a large `ε` makes determinants of
theta values at sums of points of `S` small, which the product formula forbids on average. The
period lemma and the Lang–Silverman bound rest on this result.

Reference: for the method, Looper, Yap, arXiv 2603.23396, §§1.2, 3.
-/

open Matrix ProfiniteInt NumberField Module AbsoluteValue Heisenberg Pointwise

/-- Let `1 ≤ r M ≤ M ^ d` for all positive multiples `M` of `K`. Then
`r (2 M) ≤ 2 ^ (d + 1) r M` for some such multiple with `M ≤ K ^ (d + 1)`. -/
theorem Nat.exists_apply_two_mul_le_mul {K d : ℕ} [NeZero K] {r : ℕ → ℕ}
    (mem : ∀ (M : ℕ) [NeZero M], K ∣ M → r M ∈ Set.Icc 1 (M ^ d)) :
    ∃ M ∈ Set.Ioc 0 (K ^ (d + 1)), K ∣ M ∧ r (2 * M) ≤ 2 ^ (d + 1) * r M := by
  -- Take `M = b K` for the largest `b` with `b ^ (d + 1) ≤ r (b K)`. This bound forces `b ≤ K ^ d`.
  let S := {b | 0 < b ∧ b ^ (d + 1) ≤ r (b * K)}
  have bounded : K ^ d ∈ upperBounds S := fun b ⟨pos, large⟩ ↦ by
    have : NeZero b := ⟨pos.ne'⟩
    have le : b ^ d * b ≤ b ^ d * K ^ d :=
      large.trans ((mem _ (dvd_mul_left ..)).2.trans_eq (mul_pow ..))
    exact Nat.le_of_mul_le_mul_left le (by positivity)
  have one_mem : 1 ∈ S := by simpa [S] using (mem K dvd_rfl).1
  obtain ⟨b, ⟨pos, large⟩, greatest⟩ :=
    BddAbove.exists_isGreatest_of_nonempty ⟨_, bounded⟩ ⟨1, one_mem⟩
  refine ⟨b * K, ⟨mul_pos pos (NeZero.pos K), Nat.mul_le_mul_right K (bounded ⟨pos, large⟩)⟩,
    dvd_mul_left .., ?_⟩
  -- The bound fails for `2 b`.
  have small : r (2 * b * K) < (2 * b) ^ (d + 1) :=
    lt_of_not_ge fun le ↦ (greatest ⟨by omega, le⟩).not_gt (by omega)
  grw [← mul_assoc, small, mul_pow, large]

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {σ : GrowthScale} {s : ℕ}
  {S : Set (ι ⊕ ι → ℝ)} {H : ℝ}

section Symmetric

variable (origin : 0 ∈ S) (symmetric : ∀ x ∈ S, -x ∈ S)
include origin symmetric

/-- **Zero lemma.** Let `M` be even, and let `S = -S` contain the origin. A theta function of order
`M²` that vanishes at all sums of `(2 M²)^g` points of `S` vanishes on the group `⟨S⟩`. -/
theorem eq_zero_of_mem_closure {M : ℕ} [NeZero M] (even : Even M) (f)
    (hf : f ∈ τ.thetaSpace (M ^ 2)) (zero : ∀ x ∈ (2 * M ^ 2) ^ Fintype.card ι • S, f x = 0) :
    ∀ a ∈ AddSubgroup.closure S, f a = 0 := by
  -- The sets `n • S` of sums of `n` points of `S` increase, so the spaces `W n` of the theta
  -- functions of order `2 M²` that vanish on them decrease. Take a small `n` at which they are
  -- stable.
  have mono : Monotone fun n : ℕ => n • S := Set.nsmul_right_monotone origin
  let W (n : ℕ) := (Submodule.pi (n • S) fun _ => ⊥).comap (τ.thetaSpace (2 * M ^ 2)).subtype
  have antitone : Antitone W := fun _ _ le _ vanish x hx => vanish x (mono le hx)
  obtain ⟨n, n_le, stable : W n ≤ W (n + 1)⟩ :=
    Submodule.exists_le_succ_of_antitone antitone τ.finrank_thetaSpace_le
  -- If `f` vanishes on `n • S + a`, it vanishes on `(n + 1) • S + a`: by the theorem of the square
  -- its translate by `a` is a factor of a function `F` in `W n`.
  have translate {a y} (hy : y ∈ S) (vanish : ∀ x ∈ n • S, f (x + a) = 0) :
      ∀ x ∈ n • S, f (x + (y + a)) = 0 := fun x hx => by_contra fun ne => by
    obtain ⟨F, hF, F_ne, F_zero⟩ := (τ.isAmpleFamily_thetaBasis even).exists_vanishing_on_translate
      hf (a := -a) (y := x + y) (by simpa [add_assoc])
    have mem : ⟨F, by rwa [smul_smul] at hF⟩ ∈ W n :=
      fun x hx => F_zero x (by simpa using vanish x hx)
    exact F_ne (stable mem _ (Set.add_mem_add hx hy))
  have group {a} (ha : a ∈ AddSubgroup.closure S) : ∀ x ∈ n • S, f (x + a) = 0 := by
    induction ha using AddSubgroup.closure_induction_left with
    | zero => simpa only [add_zero] using! fun x hx => zero x (mono n_le hx)
    | add_left y hy a _ ih => exact translate hy ih
    | neg_add_cancel y hy a _ ih => exact translate (symmetric y hy) ih
  exact fun a ha => zero_add a ▸ group ha 0 (Set.zero_mem_nsmul origin)

variable (hτ : τ.HasAlgebraicModuli) (height_le : absLogHeight (τ.thetaNull 4) + 1 ≤ H)
  (card_le : Fintype.card ι ≤ σ.dim s) (heightLE : ∀ x ∈ S, τ.CanonicalHeightLE x (H / σ (s + 30)))
include hτ height_le card_le heightLE

/-- **A minor of full rank that is not too small.** Let the points of the symmetric set `S ∋ 0` have
canonical height at most `H / σ (s + 30)`, where `H` exceeds the height of `τ`. Let `M > 0` be even
and at most `σ (s + 19)`. Restrict the theta functions of order `M²` to the group `⟨S⟩`, and let `r`
be the dimension of this space. Then some `r × r` determinant of their values at points of `⟨S⟩` is
nonzero. At each place it falls below the bound got from the sizes of its entries by some factor;
the logarithm of this factor (`deficit`) has average at most `r M σ (s + 5) H` over the places. -/
theorem exists_thetaMinor_deficit_le {M : ℕ} [NeZero M] (even : Even M) (M_le : M ≤ σ (s + 19)) :
    let r := τ.thetaRank (M ^ 2) (AddSubgroup.closure S)
    ∃ X : τ.ThetaMinor (M ^ 2) r, Set.range X.point ⊆ AddSubgroup.closure S ∧
      arithmeticPlaces.DegreeLE X.deficit (r * (M * σ (s + 5) * H)) := by
  -- By the zero lemma the points may be taken among the sums of `n` points of `S`. These
  -- have height at most `T`, and `M T ≤ H`.
  intro r
  set g := Fintype.card ι
  set n := (2 * M ^ 2) ^ g
  set T := n ^ 2 * (H / σ (s + 30))
  have one_le : 1 ≤ H := (le_add_of_nonneg_left (absLogHeight_nonneg _)).trans height_le
  have r_le : r ≤ τ.thetaRank (M ^ 2) (n • S) :=
    thetaRank_le_thetaRank (τ.eq_zero_of_mem_closure origin symmetric even)
  obtain ⟨X, points⟩ := exists_thetaMinor_of_le_thetaRank even r_le
  have T_le : M * T ≤ H := by
    have factor_le : M * (((2 * M ^ 2) ^ g : ℕ) : ℝ) ^ 2 ≤ σ (s + 30) := by small
    grw [← mul_assoc, factor_le, mul_div_cancel₀ _ (σ.cast_pos _).ne']
  have low (b) : τ.CanonicalHeightLE (X.point b) T := by
    obtain ⟨z, mem, sum⟩ := Set.mem_nsmul_iff_sum.1 (points b)
    simpa [sum] using CanonicalHeightLE.sum hτ fun a => heightLE _ (mem a)
  refine ⟨X, Set.range_subset_iff.2
    (AddSubgroup.nsmul_subset AddSubgroup.subset_closure <| points ·),
    (X.degreeLE_deficit hτ low).trans_le ?_⟩
  have M_ge : (1 : ℝ) ≤ M := mod_cast NeZero.one_le
  rw [Nat.cast_pow]
  gcongr
  calc Real.log r + τ.heightDiffBound + M ^ 2 * T
      ≤ 2 * g * M * 1 + 1 * (4 ^ (g + 1) * H) + M * (M * T) := by
        grw [log_thetaRank_le, heightDiffBound, height_le]
        linarith
    _ ≤ 2 * g * M * H + M * (4 ^ (g + 1) * H) + M * H := by gcongr
    _ = M * (2 * g + 4 ^ (g + 1) + 1) * H := by ring
    _ ≤ M * σ (s + 5) * H := by
        gcongr
        small

/-- **The determinant inequality for one order `K²`**: the bound is only linear in `K`. Let the
points of the symmetric set `S ∋ 0` have canonical height at most `H / σ (s + 30)`, where `H`
exceeds the height of `τ`. Each even `K₀` with `0 < K₀ ≤ σ (s + 16)` has a positive multiple
`K ≤ σ (s + 18)` with a function `F` of the place `w` as follows.
* The average of `F` is at most `σ (s + 7) H`, and `F` is at least the gap between the canonical and
  the naive local height of level two, shifted by `logThetaBound` (`localHeightError`).
* Let `ξ` lie in the closure of `⟨S⟩`, where the theta functions of order `(2 K)²` that vanish on
  `⟨S⟩` still vanish (`boundedDegreeZariskiClosure`). If the canonical norm at `w` of a theta
  function of order `K²` is `e^ε` times larger at a point `c + ξ` than on `c + ⟨S⟩`
  (`HasPeakOverCoset`), then `ε ≤ 2 K F w`.

The bounds on `K₀` and `K` keep the points of the determinants at heights far below `H`. -/
theorem determinant_inequality_single_order {K₀ : ℕ} [NeZero K₀] (even : Even K₀)
    (K₀_le : K₀ ≤ σ (s + 16)) : ∃ K ∈ Set.Ioc 0 (σ (s + 18)), K₀ ∣ K ∧
      ∃ F, arithmeticPlaces.DegreeLE F (σ (s + 7) * H) ∧ ∀ w, τ.localHeightError w 2 ≤ F w ∧
        ∀ ξ ∈ τ.boundedDegreeZariskiClosure ((2 * K) ^ 2) (.closure S), ∀ ε,
          τ.HasPeakOverCoset w (K ^ 2) (.closure S) ξ ε → ε ≤ 2 * K * F w := by
  -- The rank `r K` on the group in order `K²` lies between `1` and `K ^ (2 g)`, so it grows slowly
  -- from some multiple `K` of `K₀` to `2 K`. Take a minor `X` of full rank for `2 K`.
  set g := Fintype.card ι
  let r (K : ℕ) := τ.thetaRank (K ^ 2) (AddSubgroup.closure S)
  obtain ⟨K, ⟨K_pos, K_le⟩, dvd, slow : r (2 * K) ≤ 2 ^ (2 * g + 1) * r K⟩ :=
    Nat.exists_apply_two_mul_le_mul (K := K₀) (r := r)
      fun _ _ dvd => ⟨thetaRank_pos (even.trans_dvd dvd), thetaRank_le⟩
  replace K_le : K ≤ σ (s + 18) := by
    grw [K_le, pow_succ, two_mul]
    small
  replace even : Even K := even.trans_dvd dvd
  have : NeZero K := ⟨K_pos.ne'⟩
  obtain ⟨X : τ.ThetaMinor ((2 * K) ^ 2) (r (2 * K)), subset,
      degree : arithmeticPlaces.DegreeLE X.deficit (r (2 * K) * ((2 * K : ℕ) * σ (s + 5) * H))⟩ :=
    exists_thetaMinor_deficit_le origin symmetric hτ height_le card_le heightLE
      (even_two_mul K) (by small)
  -- A peak will allow `n` exchanges of points of `X`, where `n` is half of `r K`. Take
  -- `F = E + γ / (2 n K)`, for the deficit `γ` of `X`. At the archimedean places add `2 g`, which
  -- pays for the loss `log (r (2 K)) ≤ 4 g K` in each exchange.
  let n := (r K + 1) / 2
  have half : r K ≤ 2 * n := by omega
  have pos : 0 < n := Nat.pos_of_mul_pos_left ((thetaRank_pos even).trans_le half)
  have one_le : 1 ≤ H := (le_add_of_nonneg_left (absLogHeight_nonneg _)).trans height_le
  let E (w) := τ.localHeightError w 2
  let F (w) := E w + 2 * g * w.arch + (2 * n * K : ℝ)⁻¹ * X.deficit w
  -- Each of the three terms has average at most a small multiple of `H`.
  let c : ℝ := 2 ^ (2 * g + 2) * σ (s + 5)
  have error : arithmeticPlaces.DegreeLE E (4 ^ (g + 1) * H) :=
    (degreeLE_heightDiffBound hτ).2.trans_le (by grw [heightDiffBound, height_le])
  have arch : arithmeticPlaces.DegreeLE (fun w : AbsoluteValue ℂ ℝ => 2 * g * w.arch) (2 * g * H) :=
    (degreeLE_mul_arch _).trans_le (le_mul_of_one_le_right (by positivity) one_le)
  have deficit : arithmeticPlaces.DegreeLE ((2 * n * K : ℝ)⁻¹ * X.deficit ·) (c * H) := by
    -- The size of `X` is at most `2 ^ (2 g + 2) n`.
    refine (degree.const_mul _).trans_le ?_
    grw [slow, half]
    exact le_of_eq (by push_cast [c]; field)
  have budget : 4 ^ (g + 1) + 2 * g + c ≤ σ (s + 7) := by
    simp only [c, two_mul g]
    small
  have average : arithmeticPlaces.DegreeLE F (σ (s + 7) * H) :=
    ((error.add arch).add deficit).trans_le (by grw [← add_mul, ← add_mul, budget])
  refine ⟨K, ⟨K_pos, K_le⟩, dvd, F, average, fun w => ⟨?_, fun ξ hξ ε coset => ?_⟩⟩
  · -- The last two terms of `F` are not negative.
    simp only [F, E, add_assoc, le_add_iff_nonneg_right]
    positivity [X.deficit_nonneg (w := w)]
  -- The minor has full rank on the closure `Z` too. There are peaks in `Z` over the points of `X`
  -- and any fewer than `n` others. So the deficit is large.
  set Z := τ.boundedDegreeZariskiClosure ((2 * K) ^ 2) (.closure S)
  have rank_le : τ.thetaRank ((2 * K) ^ 2) Z ≤ r (2 * K) :=
    thetaRank_le_thetaRank fun f hf zero z hz => hz _ f hf zero
  have peaks (T : Finset (ι ⊕ ι → ℝ)) (few : T.card < n) :
      ∃ y ∈ Z, ∃ f, τ.IsPeakSection w ((2 * K) ^ 2) f y (.range X.point ∪ T) (ε - 2 * E w) :=
    coset.exists_isPeakSection even le_boundedDegreeZariskiClosure hξ (Set.finite_range _) subset
      (show _ < r K by omega)
  have bound : n * (ε - 2 * E w - Real.log (r (2 * K)) * w.arch) ≤ X.deficit w :=
    X.mul_le_deficit rank_le (subset.trans le_boundedDegreeZariskiClosure) Set.mem_range_self peaks
  have two_le : (2 : ℝ) ≤ 2 * K := mod_cast by omega
  calc ε ≤ 2 * E w + Real.log (r (2 * K)) * w.arch + X.deficit w / n := by
        linarith [(le_div_iff₀' (mod_cast pos)).2 bound]
    _ ≤ 2 * K * E w + 2 * g * (2 * K : ℕ) * w.arch + X.deficit w / n := by
        gcongr
        · exact localHeightError_nonneg
        · exact log_thetaRank_le
    _ = 2 * K * F w := by
        push_cast [F]
        field

end Symmetric

/-- **Determinant inequality.** Let `Γ` be a group of points, and fix an order `0 < D ≤ σ (s + 10)`.
Theta functions of this order are hardly larger on a certain abelian subvariety than on `Γ`. The
subvariety is `q ξ = 0` for real vectors `ξ`, where `q / N` is an orthogonal projection and `q`
annihilates, modulo periods, the points of `Γ` of height at most `H / σ (s + 30)`. If `q ξ = 0` and
a theta function of order `D` is not zero at `c + ξ` and `e^ε` times larger there than on `c + Γ`,
in canonical norm at `w`, then `ε ≤ F w / C'`. Here
`F ≥ localHeightError` has average at most `C H` over the places. The constants `C = σ (s + 7)` and
`C' = σ (s + 15)` lie on a fast-growing sequence, so `C' ≫ C`. -/
theorem determinant_inequality (hτ : τ.HasAlgebraicModuli)
    (height_le : absLogHeight (τ.thetaNull 4) + 1 ≤ H) (card_le : Fintype.card ι ≤ σ.dim s)
    (Γ : AddSubgroup (ι ⊕ ι → ℝ)) {D : ℕ} [NeZero D] (D_le : D ≤ σ (s + 10)) :
    ∃ q, ∃ N ≤ σ (s + 25), τ.IsProjection q N ∧
      (∀ x ∈ Γ, τ.CanonicalHeightLE x (H / σ (s + 30)) → x ∈ q.torusKer) ∧
      ∃ F, arithmeticPlaces.DegreeLE F (σ (s + 7) * H) ∧ ∀ w, τ.localHeightError w 2 ≤ F w ∧ ∀ ξ ε,
        q.map (↑) *ᵥ ξ = 0 → τ.HasPeakOverCoset w D Γ ξ ε → σ (s + 15) * ε ≤ F w := by
  -- The set `S` of the small points of `Γ` is symmetric and contains the origin.
  let S := {x ∈ Γ | τ.CanonicalHeightLE x (H / σ (s + 30))}
  have origin : 0 ∈ S := ⟨Γ.zero_mem, (IsTorsionPoint.canonicalHeightLE ⟨0, by simp⟩).trans_le
    (by grw [← height_le]; positivity [absLogHeight_nonneg (τ.thetaNull 4)])⟩
  have symmetric (x) (hx : x ∈ S) : -x ∈ S := ⟨neg_mem hx.1, by simpa using hx.2.zsmul (-1)⟩
  have le : .closure S ≤ Γ := Γ.closure_le.2 fun _ => And.left
  -- The power of order `K²` of the given function has the gain `K² ε / D`. This is at most
  -- `2 K F w` for a suitable multiple `K = 2 D C' b` of `2 D C'`.
  obtain ⟨K, ⟨K_pos, K_le⟩, ⟨b, K_eq⟩, F, average, bounds⟩ :=
    determinant_inequality_single_order origin symmetric hτ height_le card_le (fun _ => And.right)
      (K₀ := 2 * D * σ (s + 15)) (by grind) (by small)
  -- The zero estimate for the closure of `⟨S⟩` gives the projection.
  have : NeZero K := ⟨K_pos.ne'⟩
  obtain ⟨q, N, N_le, hq, kills, kernel⟩ :=
    τ.exists_isProjection_boundedDegreeZariskiClosure_le_torusKer (.closure S) (even_two_mul K)
  refine ⟨q, N, N_le.trans (by rw [two_mul (Fintype.card ι)]; small), hq,
    fun x hx low => kills (le_boundedDegreeZariskiClosure (AddSubgroup.subset_closure ⟨hx, low⟩)),
    F, average, fun w => ?_⟩
  obtain ⟨error_le, gain_le⟩ := bounds w
  refine ⟨error_le, fun ξ ε zero ⟨f, c, peak⟩ => ?_⟩
  replace peak : τ.IsPeakSection w D f (c + ξ) ((c + ·) '' AddSubgroup.closure S) ε :=
    peak.mono fun x hx _ => Set.image_mono le hx
  let j := K * (2 * b * σ (s + 15))
  have order : j * D = K ^ 2 := by grind
  have power : j * ε ≤ 2 * K * F w := gain_le ξ (kernel ξ zero) _ ⟨f ^ j, c, order ▸ peak.pow j⟩
  have b_pos : 0 < b := Nat.pos_of_mul_pos_left (K_eq ▸ K_pos)
  calc σ (s + 15) * ε = j * ε / (2 * K) / b := by simp [j, field]
    _ ≤ F w / b := by grw [power, mul_div_cancel_left₀ _ (by positivity)]
    _ ≤ F w := div_le_self (localHeightError_nonneg.trans error_le) (mod_cast b_pos)

end SiegelSpace
