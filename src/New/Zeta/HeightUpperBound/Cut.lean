import New.Zeta.HeightUpperBound.MainTerm

/-!
# Cutting a profile at a threshold

This file passes the upper bound for heights in the Castelnuovo–Severi inequality for primes from
given weights to parts of them. `X` is the cone of limits of filtrations over a number field `L`,
and the *digit point* `ζ_a(V)` of a random vector `V` over `𝓞 L` gives the digit `j` of the
coordinate `k` (for residues modulo powers of a large prime) the weight `a k j μ` at `μ > 0` (the
*profile* `a`; glossary in `Main`). For vectors of size about `Q ^ R`, `Q` an auxiliary prime
(`Parameters`), `HeightLEMainTerm` says that `ζ_a(V)`, if of the largest possible norm, has height
at most `R log Q ∑ ∫ a dμ` up to errors, for `V` in a given set. Main results: for a number `θ` the
bound passes from `a` to `min a θ` and to `max (a - θ) 0` (`HeightLEMainTerm.cut`), and from
profiles that vanish off a set and cover it to its indicator (`heightLEMainTerm_of_cover`), each
time with a larger constant and on vectors shorter by the factor `Q ^ n`. Idea: for `a = p + q` add
to `V` an independent uniform point `W` of a cube. As the cut is at a number, `ζ_p(V) ∔ ζ_q(W)` is
no higher than `ζ_a(V + W)` (`HasFullNorm.lipschitzHeight_coneAdd_le_of_cut`), and the product
formula at `Q` removes `ζ_q(W)` with its share of the bound (`MainTerm`). Used in `Tents`, `Jets`
and `Integers`.
-/

open Function Discrete CatZeroCone NumberField ModP FiltrationCone
open SplittingHoms (intCoordinates)
open scoped NNReal

noncomputable section

namespace HeightUpperBound.HeightBoundParameters

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {κ : Type} [Fintype κ]
  {θ C : ℝ≥0} {b : ℕ} {S : HeightBoundParameters L} {R : Subring (𝓞 L)}
  {T : (κ → 𝓞 L) ≃ₗ[𝓞 L] κ → 𝓞 L}

variable (θ) in
/-- **Removing a part of the weights.** Let `p` or `q` be the part `min (p + q) θ` of `p + q` below
a number `θ`, and let `T` be an invertible linear map. If the bound `HeightLEMainTerm` holds for
`p + q` on the images under `T` of the vectors of size at most `cubeSide (b + 1)` over a subring
(`houseBall`), then it holds for `p`, with `5 C` for `C` and `cubeSide b` for the size. Here
`b ≥ 2`, as the proof adds a point of the cube of side `cubeSide 2`. Both halves of
`HeightLEMainTerm.cut` are cases. -/
theorem HeightLEMainTerm.of_add {p q : κ → DigitProfile} (hb : 2 ≤ b)
    (h : S.HeightLEMainTerm X C (p + q) (T '' houseBall (S.cubeSide (b + 1)) R))
    (level : (∀ k, p k = (p k + q k) ⊓ θ • 1) ∨ ∀ k, q k = (q k + p k) ⊓ θ • 1) :
    S.HeightLEMainTerm X (5 * C) p (T '' houseBall (S.cubeSide b) R) := by
  -- Add an independent point `W` of the cube to the given vector `V`, move `q` to it, and remove
  -- it.
  have hp (k) : p k ≤ C • S.roof := (h.le_support k).trans' (by simp)
  have hq (k) : q k ≤ C • S.roof := (h.le_support k).trans' (by simp)
  have C_le : C ≤ 5 * C := by linarith [zero_le (a := C)]
  refine ⟨fun k => (hp k).trans (smul_le_smul_of_nonneg_right C_le zero_le), fun V mem on_V => ?_⟩
  obtain ⟨E, hE, fresh⟩ := on_V.dependsOnFinite.exists_uniform_independent (S.Cube κ 2)
  let W := T ∘ S.cubePoint κ 2 ∘ E
  have apart : Independent W V := fresh.comp_left (T ∘ _)
  -- The point of the cube adds at most its side to the house, and the next cube has room for it.
  have sides := calc (S.cubeSide 2 + S.cubeSide b : ℝ)
    _ ≤ 2 * S.cubeSide b := by
        rw [two_mul, cubeSide, cubeSide]
        gcongr
    _ ≤ S.cubeSide (b + 1) :=
        S.mul_cubeSide_le (mod_cast Nat.one_lt_pow S.n_pos.ne' S.prime.one_lt) b
  have short (o) : (W + V) o ∈ T '' houseBall (S.cubeSide (b + 1)) R := by
    obtain ⟨v, small, eq⟩ := mem o
    refine ⟨S.cubePoint κ 2 (E o) + v, fun k => ?_, by simp [W, eq]⟩
    have cube := intCast_mem_houseBall (R := R) (abs_leastResidue_le (E o)) k
    refine ⟨?_, add_mem cube.2 (small k).2⟩
    exact (house_add_le ..).trans ((add_le_add cube.1 (small k).1).trans sides)
  -- The digit points at `W` and at `W + V` have the largest possible norm (`HasFullNorm`), so `h`
  -- applies to `W + V`.
  have cube : HasFullNorm X (p + q) W := .of_isSupportedIn
    (((S.hasIsometricDigits_cubePoint κ 2 X).linearEquiv_comp T).hasFullNorm hE)
      fun k => S.isSupportedIn_of_le_roof (h.le_support k)
  have on_W : HasFullNorm X q W := cube.of_le (by simp)
  have sum : HasFullNorm X (p + q) (W + V) := cube.add_of_independent apart
  have whole : S.HeightLEUpToError κ C (X.digitPoint (p + q) (W + V))
      (S.heightMainTerm p + S.heightMainTerm q) := by
    rw [← map_add]
    exact h.nearHeightLEOn _ short sum
  -- As one of `p`, `q` is the lower part of a cut, `ζ_p(V) ∔ ζ_q(W)` is no higher than
  -- `ζ_(p + q)(W + V)`, for each Lipschitz height `Λ` in the definition of `NearHeightLE`.
  have both : S.HeightLEUpToError κ C (X.digitPoint p V ∔ digitPoint q W)
      (S.heightMainTerm p + S.heightMainTerm q) := by
    intro Λ
    obtain low | high := level
    · -- The lower part is `p`.
      exact (on_W.lipschitzHeight_coneAdd_le_of_cut on_V sum low apart).trans (whole Λ)
    · -- The lower part is `q`: exchange the roles of `p, V` and `q, W`.
      rw [add_comm p, add_comm W] at whole sum
      rw [coneAdd_comm]
      exact (on_V.lipschitzHeight_coneAdd_le_of_cut on_W sum high apart.symm).trans (whole Λ)
  -- The product formula at `Q` takes off the point of `q` with its main term.
  exact both.of_add_heightMainTerm hE hq fresh.symm dependsOnVar_digitPoint

variable (θ) in
/-- **Cutting at a threshold.** Let `θ ≥ 0` be a number and `T` an invertible linear map. If the
bound `HeightLEMainTerm` holds for the weights `a` on the images under `T` of the vectors of size at
most `cubeSide (b + 1)` over a subring (`houseBall`), `b ≥ 2`, then it holds for `min a θ` and for
`max (a - θ) 0`, with `cubeSide b` for the size and `5 C` for `C`. -/
theorem HeightLEMainTerm.cut {a : κ → DigitProfile} (hb : 2 ≤ b)
    (h : S.HeightLEMainTerm X C a (T '' houseBall (S.cubeSide (b + 1)) R)) :
    letI B := T '' houseBall (S.cubeSide b) R
    S.HeightLEMainTerm X (5 * C) (a · ⊓ θ • 1) B ∧
      S.HeightLEMainTerm X (5 * C) (a · |>.excessOver (θ • 1)) B := by
  set low := (a · ⊓ θ • 1)
  set high := (a · |>.excessOver (θ • 1))
  have sum_eq : low + high = a := by
    ext
    simp [low, high, add_comm (min _ _), tsub_add_min]
  have level (k) : low k = (low k + high k) ⊓ θ • 1 := by rw [← Pi.add_apply, sum_eq]
  exact ⟨of_add θ hb (by rwa [sum_eq]) (.inl level),
    of_add θ hb (by rwa [add_comm, sum_eq]) (.inr level)⟩

/-- **Covers.** Let `g` be the indicator of a set of coordinates, digits and parameters. Let `N`
weights `a i` vanish off the set, and let one of them be at least one at each point of the set. If
the bound `HeightLEMainTerm` holds for all `a i` on the vectors of size at most `cubeSide (b + 1)`
over a subring (`houseBall`), `b ≥ 2`, then it holds for `g`, with `cubeSide b` for the size and
`5 N C` for `C`. -/
theorem heightLEMainTerm_of_cover {N : ℕ} {a : ℕ → κ → DigitProfile} {g : κ → DigitProfile}
    (hb : 2 ≤ b) (h : ∀ i < N, S.HeightLEMainTerm X C (a i) (houseBall (S.cubeSide (b + 1)) R))
    (indicator : ∀ k j μ, g k j μ = 0 ∨ g k j μ = 1)
    (inside : ∀ i < N, ∀ k j μ, g k j μ = 0 → a i k j μ = 0)
    (cover : ∀ k j μ, g k j μ = 1 → ∃ i < N, 1 ≤ a i k j μ) :
    S.HeightLEMainTerm X (5 * (N * C)) g (houseBall (S.cubeSide b) R) := by
  -- The sum `s` of the `a i`, cut off at one, is `g`.
  let s := ∑ i ∈ .range N, a i
  have total : S.HeightLEMainTerm X (N * C) s (id '' houseBall (S.cubeSide (b + 1)) R) := by
    simpa using HeightLEMainTerm.sum fun i mem => h i (Finset.mem_range.1 mem)
  obtain rfl : (s · ⊓ (1 : ℝ≥0) • 1) = g := by
    ext k j μ : 3
    obtain zero | one := indicator k j μ
    · simpa [s, zero] using (inside · · k j μ zero)
    obtain ⟨i, lt, large⟩ := cover k j μ one
    have le : a i ≤ s := Finset.single_le_sum (by simp) (Finset.mem_range.2 lt)
    simpa [one] using large.trans (le k j μ)
  simpa using (total.cut 1 hb (T := 1)).1

end HeightUpperBound.HeightBoundParameters
