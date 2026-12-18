import New.Zeta.FixedPrime.Polygon
import New.Zeta.FixedPrime.MoveDigits

/-!
# The local index inequality

This is the main file of `FixedPrime`, in step 7 of the overview, *Castelnuovo–Severi for primes*:
the term of one prime `p` on the prime side is bounded by the local pairing `β` at a prime `𝔭` over
`p`, for use in `HeightLowerBound.Main`. Let `ζ a` be the digit point of a profile `a` and of `V`,
uniform modulo a high power of `p`, and let `φ` be a Frobenius permutation of the sheets
(`IsFrobenius`), in use a Frobenius element of a Galois group (notation below; in this folder `φ` is
never the trapezoid). Let `f k` be bounded measurable functions to `ℕ` on `(1, top]`.
Write the indicator of the digits `j < f k μ` (`ofCount`) as a sum of
profiles `a i` on periods. Then some *test profile* `u` on a period above `top` has
(`exists_localPrimeSide_add_profileMass_le`)

`∑_{e ≥ 1} ∑_k ∫ f k (p ^ e μ) * f (φ ^ e k) μ dμ + profileMass u ≤ ∑_i β(ζ (a i), ζ u)`.

The mass of `u` stands on the left because the local gain has one more term, the pairing of `ζ u`
with a point of height zero, which is at least minus this mass (`HeightLowerBound.Main`).

The points `ζ (a i)` are orthogonal to `ζ u`. But subspaces meet more modulo a prime: for `V`
uniform modulo `p²` the points of the digit `0` over `(t, p t]` and over `(p t, p² t]` are
orthogonal, and both reduce to the reduction of `𝓘(V mod p)`, of squared norm `log p` for one
sheet. The folder
localises this in `μ`. Digits on different orbits of `T(k, μ) = (φ k, μ / p)` do not interact
(`Swap`, where `y ↦ y ^ p` leads to `T`, and `Orbits`), while along one orbit they may be moved, if
the weights fall by at most `μ` from digit to digit (`PairingPeriodic`, `MoveDigits`). Import order:
`Central`, `Swap`, `Orbits`, `PairingPeriodic`, `MoveDigits`, `Polygon`, `Main`; after this head
one may also read them backwards.

Take for `u` the part above `top` of a polygon `Ψ`, like a Newton polygon, made from the digits on
an orbit (`polygon`, with an example in `Polygon`). Its slopes are at most `μ` and grow up the
orbits, so for `β` it may be replaced by its part on the period of `a i` (`pairing_polygon_le`).
There `β` is at least `⟪a i, Ψ⟫`, and these products add up to at least Weil's term plus the mass
(`localPrimeSide_add_profileMass_le`).

## Notation of the folder

* `X` (`A` in `Swap`, `Orbits`): the filtration cone over a number field (`FiltrationCone`), a
  CAT(0) cone of limits of filtrations, with inner product `⟪x, y⟫` and sum `x ∔ y`.
  `𝓘(Z) = info X Z` is the *information point*; for `Z` on finitely many sites its squared norm is
  the entropy. *Centered* points (`IsCentered`) play the variables of mean zero.
* `x̄ = red x`: the reduction at `𝔭`. It has `⟪x, y⟫ ≤ β(x, y) ≤ ⟪x̄, ȳ⟫`
  (`FiltrationCone.LocalPairing`), and `(x, y)` is *preserved* if `⟪x̄, ȳ⟫ = ⟪x, y⟫`
  (`PreservesInner`). In `variable` lines `β` is a type, and in `Swap`, `Orbits` a real threshold.
* *sheets* `Φ` (`SplittingHoms`): ring maps `k` from a ring with a basis to the integers of the
  field; example: the ring of integers with its conjugations.
* *profile* `a`: weights `a k j μ ≥ 0`, decreasing in the digit `j`, with `⟪a, b⟫ = ∑ ∫ a b dμ / μ`
  and `profileMass a = ∑ ∫ a dμ / μ`. The *digit point* `ζ a V` (`digitPoint`) is not made from an
  expansion of `V`, in base `p` or any other: see `PrimeSide.Defs`.
* *period*: an interval `(t, p t]`. The digit `0` over it has the mass `log p`; after reduction at
  `𝔭`, in general not before, it records a uniform `V mod p` (example at `digitPoint`). A *period
  sum* `θ`
  (`IsPeriodSum`, in `ModP.DigitProfile.Window`) is one on the digits that `n` periods count, and so
  records a uniform `V mod p ^ n` (`IsPeriodSum.red_digitPoint`). If `a` and `b` lie *under* `θ`
  (`(a k).IsSupportedIn θ`: `θ = 1` where `a ≠ 0`) and `V` is uniform modulo `p ^ n`, then
  `⟪ζ a V, ζ b V⟫ = ⟪a, b⟫`.
* *stack* (`periodStack`; not `windowStack`): the weight one on some lowest digits over `(t, p t]`
  and `(p t, p² t]`. A function `γ` on `(t, p t]`, carried along the orbits of `T`
  (`orbitExtension`), makes it a *weighted stack*.
* *central* (`IsCentral`, in `Central`): a profile `u` with `u + v` a multiple of a period sum
  and `(ζ u V, ζ v V)` preserved. Its point adds like a vector:
  `β(ζ a V, ζ (b + u) V) = β(ζ a V, ζ b V) + ⟪a, u⟫` for `a`, `b` under the sum and `V` uniform
  modulo `p ^ n`. Weighted stacks are central (`Orbits`); under the sum of two adjacent periods the
  digit `0` on one of them is not.
-/

open Function Set Discrete CatZeroCone NumberField ModP ModP.DigitProfile Module
  LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone.SplittingHoms.IsFrobenius

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Λ κ ι : Type} [CommRing Λ]
  [Fintype κ] [Fintype ι] {Φ : SplittingHoms L Λ κ}
  {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)}
  {φ : Equiv.Perm κ}
  {V : SampleSpace → Λ} {n N top : ℕ} {f : κ → ℝ → ℕ} {a : ι → κ → DigitProfile}
  {t : ι → ℝ} {hf : ∀ k, Measurable (f k)}

local notation:max "ζ " a:max V:max => X.digitPoint a (Φ ∘ V)

/-- The local pairing at the prime `𝔭` (`HeightOneSpectrum.pairing`). -/
local notation "β(" y ", " x ")" => 𝔭.pairing.pair y x

/-- **The local index inequality.** Let `φ` be a Frobenius permutation of the sheets. Let the
profile of the measurable count `f` be the sum of the `a i`, each on `n` digits over the part below
`top ≥ 1` of one period `(t i, p * t i]` with `1 ≤ t i ≤ top`. Put `N = n (⌊log_p top⌋ + 1)`, a
bound for the number of digits on an orbit, and let `V` be uniform modulo `p ^ (2 N)`. Then for some
profile `u ≤ N top` on `N` digits over `(top, p * top]` the term of `p` in Weil's explicit formula
(`localPrimeSide`, without its logarithmic factor) plus `∑ ∫ u dμ / μ` is at most
`∑ β(ζ (a i), ζ u)`. -/
theorem exists_localPrimeSide_add_profileMass_le (h : Φ.IsFrobenius 𝔭 φ)
    (hN : n * (𝔭.p.log top + 1) = N) (hV : UniformMod (𝔭.p ^ (N + N)) V)
    (sum_eq : ∑ i, a i = fun k => ofCount (f k) (hf k)) (one_le : 1 ≤ top)
    (ht : ∀ i, t i ∈ Icc (1 : ℝ) top)
    (inside : ∀ i k, (a i k).IsSupportedIn (window n (t i) (min top (𝔭.p * t i)))) :
    ∃ u : κ → DigitProfile, u ≤ ((N : ℝ≥0) * top) • (fun _ => window N top (𝔭.p * top)) ∧
      localPrimeSide φ 𝔭.p top f + profileMass u ≤ ∑ i, β(ζ (a i) V, ζ u V) := by
  -- Take the polygon `u` on the period above `top`, and the polygon `Ψ` on `(1, top]`.
  let σ := slope hf top φ 𝔭.p
  let Ψ := polygon σ N 1 top
  let u := polygon σ N top (𝔭.p * top)
  refine ⟨u, fun k => (isSupportedIn_polygon k).le_smul (polygon_le φ 𝔭.p k), ?_⟩
  have low (i k) : (a i k).IsSupportedIn (window n 1 top) :=
    (inside i k).mono le_rfl (ht i).1 (min_le_left ..)
  -- Each `a i` pairs with `u` at least as with the polygon `c` on its own period, which agrees
  -- with `Ψ` where `a i ≠ 0`.
  have piece (i) : profileInner (a i) Ψ ≤ β(ζ (a i) V, ζ u V) := by
    let c := polygon σ N (t i) (𝔭.p * t i)
    have period (k) : (a i k).IsSupportedIn (window N (t i) (𝔭.p * t i)) :=
      (inside i k).mono (by lia) le_rfl (min_le_right ..)
    have t_pos : 0 < t i := one_pos.trans_le (ht i).1
    have fills := isPeriodSum_period 𝔭.prime_p t_pos N
    calc _ = profileInner (a i) c := profileInner_congr fun k j μ ne => by
          simp [Ψ, c, polygon_apply, (low i k).mem_box ne, (period k).mem_box ne, -mem_Ioc]
      _ = ⟪ζ (a i) V, ζ c V⟫ := (fills.inner_digitPoint_eq_profileInner
          period isSupportedIn_polygon (hV.pow_mono le_self_add)).symm
      _ ≤ β(ζ (a i) V, ζ c V) := 𝔭.pairing.inner_le_pairing ..
      _ ≤ β(ζ (a i) V, ζ u V) := h.pairing_polygon_le (σ := σ) (n := N) t_pos
          (fun _ _ _ => slope_le_self φ 𝔭.p) (fun _ _ _ => slope_div_le φ 𝔭.p) (ht i).2 hV
          (dependsOnVar_digitPoint_comp.isFinitelySupported hV.dependsOnFinite)
  -- The profile `∑ a i` of `f` lives on `n` digits over `(1, top]`, as all `a i` do.
  have count (k) : ((∑ i, a i) k).IsSupportedIn (window n 1 top) :=
    isSupportedIn_sum (fun i _ => low i) k
  calc localPrimeSide φ 𝔭.p top f + profileMass u
    _ ≤ profileInner (∑ i, a i) Ψ := by
        rw [sum_eq] at count ⊢
        exact localPrimeSide_add_profileMass_le count φ 𝔭.p one_le hN
    _ = ∑ i, profileInner (a i) Ψ := profileInner_sum_left ⟨one_pos, count⟩
    _ ≤ ∑ i, β(ζ (a i) V, ζ u V) := by grw [piece]

end FiltrationCone.SplittingHoms.IsFrobenius
