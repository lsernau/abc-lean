import New.Zeta.FixedPrime.PairingPeriodic

/-!
# Moving digits along Frobenius orbits

This file shows that the local pairing `β` at a prime over `p` does not tell apart the points of
one orbit of `T(k, μ) = (φ k, μ / p)`. Notation as in `FixedPrime.PairingPeriodic`. Take functions
`σ l ≤ μ` on `(t, p t]`, and carry them to the next period along the orbits (`orbitExtension`). For
`t ≤ s ≤ p t` let `a s` be the profile on `n` digits over `(s, p s]` that falls from digit to digit
by these *slopes* (`polygon`): from `a t` to `a s` the digits over `(t, s]` move one step up their
orbits. For `V` uniform modulo `p ^ (2 n)`, `β(y, ζ (a s) V)` does not depend on `s`
(`samePairing_polygon`), while the inner product does; this is the source of the excess of `β` over
the inner product in `Main`.

Take one digit. For a constant weight `l ≤ t` replace `V` by its least residue mod `p`; then both
points are `l 𝓘(V mod p)`. For a weight `γ ≤ t` that varies, write the constant `t` as `γ + (t - γ)`
before and after the move. The two points for `t` have the same pairings, and the parts `t - γ` can
be cancelled, since this weight is central when it is spread over both periods. Larger `γ` are
reached by adding constants: go up from `(γ - t)₊` to `max γ t ≤ μ`, then down to `γ`. For more
digits do the same with the last slope, which is a weight on all digits.

Main result (`pairing_polygon_le`): if the slopes are at most `μ` and grow up the orbits, then
`β(y, ·)` of the polygon on `n` digits over `(s, p s]` grows with `s`, for `V` as above and centered
`y` that depend on finitely many sites.
-/

open Function Set Discrete CatZeroCone NumberField ModP DigitProfile Module LatticeBox
  MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone.SplittingHoms.IsFrobenius

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Λ κ : Type} [CommRing Λ]
  [Fintype κ] {Φ : SplittingHoms L Λ κ}
  {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)}
  {φ : Equiv.Perm κ} {n : ℕ} {s s' t : ℝ} {V : SampleSpace → Λ} {σ : ℕ → κ → Profile}
  (h : Φ.IsFrobenius 𝔭 φ) (ht : 0 < t)
include h ht

local notation:max "ζ " a:max V:max => X.digitPoint a (Φ ∘ V)

/-- The local pairing at the prime `𝔭` (`HeightOneSpectrum.pairing`). -/
local notation "β(" y ", " x ")" => 𝔭.pairing.pair y x

/-- Two points have the same local pairing with every point. -/
local infix:50 " ∼ " => 𝔭.pairing.SamePairing

section Move

/-! This section shows that polygons with slopes constant on orbits have the same local pairings
over `(s, p s]` and over `(s', p s']`, for `s`, `s'` in `[t, p t]`. The proof changes weights, so
let `a` be any family in which `a s` lies below the stairs over `(s, p s]`. The function `𝐞 γ`
extends `γ` from `(t, p t]` to `(p t, p² t]` along the orbits. -/

/-- For each `s` the weight one on `n` digits over the period `(s, p s]`. -/
local notation "𝛉" n:max => fun (s : ℝ) (_ : κ) => window n s (𝔭.p * s)

local notation "𝐞" => orbitExtension φ 𝔭.p t

/-- The family `a` is *movable* if the points `ζ (a s) V` and `ζ (a s') V` have the same local
pairings. -/
local notation "Movable" a:max => ζ (a s) V ∼ ζ (a s') V

variable (mem : s ∈ Icc t (𝔭.p * t)) (mem' : s' ∈ Icc t (𝔭.p * t))
include mem mem'

section Family

variable {a : ℝ → κ → DigitProfile}

/-- **Raising the weights.** Let `V` be uniform modulo `p ^ n` and `s, s' ∈ [t, p t]`. For each
`r` add a constant `l` to the weights `a r` of the digits `j < n` at `μ ∈ (r, p r]` (`l • 𝛉 n`). For
`r ≥ t` let the raised weights be at most `(n - j) μ` there and zero elsewhere (`stairs`). If the
digit points `ζ (a s) V` and `ζ (a s') V` have the same local pairings (`Movable`), so have those
of the raised weights. -/
theorem samePairing_add_const (hV : UniformMod (𝔭.p ^ n) V) {l : ℝ≥0}
    (small : ∀ s ≥ t, (a + l • 𝛉 n) s ≤ stairs 𝔭.p n s) (movable : Movable a) :
    Movable (a + l • 𝛉 n) := by
  -- By periodicity replace `V` by its remainder `A`.
  set a' := a + l • 𝛉 n
  let A := boxRep Φ.basis ∘ coordMod Φ.basis (𝔭.p ^ n) ∘ V
  have below (s) : a s ≤ a' s := by simp [a']
  have box {e s} (le : t ≤ s) (below : e ≤ a' s) : ζ e V ∼ ζ e A :=
    h.samePairing_boxRep (ht.trans_le le) (below.trans (small s le)) hV
  have before : ζ (a s) A ∼ ζ (a s') A :=
    calc ζ (a s) A
      _ ∼ ζ (a s) V := (box mem.1 (below s)).symm
      _ ∼ ζ (a s') V := movable
      _ ∼ ζ (a s') A := box mem'.1 (below s')
  -- There the constant adds the same point `z` on each period, and it is central.
  let z := l • info X (coordMod Φ.basis (𝔭.p ^ n) ∘ V)
  have sum {s} (le : t ≤ s) : ζ (a' s) A = ζ (a s) A ∔ z ∧ 𝔭.PreservesInner (ζ (a s) A) z := by
    have hA : UniformMod _ A _ := uniformMod_boxRep _ hV.uniform hV.independent
    have fills := isPeriodSum_period 𝔭.prime_p (ht.trans_le le) n
    have central : Φ.IsCentral X 𝔭 _ _ (l • (𝛉 n) s) := fills.isCentral l
    have constant : z = ζ (l • (𝛉 n) s) A := by
      rw [digitPoint_smul, fills.digitPoint_eq_info hV.uniform]
    have inside := isSupportedIn_of_le_stairs ((below s).trans (small s le))
    rw [constant]
    exact ⟨fills.digitPoint_add inside central.isSupportedIn hA, central.preservesInner hA inside⟩
  calc ζ (a' s) V
    _ ∼ ζ (a' s) A := box mem.1 le_rfl
    _ = ζ (a s) A ∔ z := (sum mem.1).1
    _ ∼ ζ (a s') A ∔ z :=
        before.coneAdd (sum mem.1).2.pairing_le_inner (sum mem'.1).2.pairing_le_inner
    _ = ζ (a' s') A := (sum mem'.1).1.symm
    _ ∼ ζ (a' s') V := (box mem'.1 le_rfl).symm

variable (small : ∀ s ≥ t, a s ≤ stairs 𝔭.p n s)
include small

/-- **Lowering the weights.** Let `V` be uniform modulo `p ^ (2 n)`, let `s, s' ∈ [t, p t]`, let
`a r ≤ stairs p n r` for `r ≥ t`, and put `x = ζ (a s) V`, `x' = ζ (a s') V`. Add to `a r`, on the
digits `j < n` over `(r, p r]` (`𝛉 n`), any weight `δ` carried from `(t, p t]` along the Frobenius
orbits (`𝐞 δ`). If the digit points of the sums for `s` and `s'` have the same local pairings, then
`‖x‖² ≤ β(x, x')`. With `s`, `s'` exchanged this shows that `x` and `x'` have the same pairings too
(`samePairing_of_norm_sq_le`). -/
theorem norm_sq_le_pairing_of_add (hV : UniformMod (𝔭.p ^ (n + n)) V) {δ}
    (movable : Movable (a + 𝐞 δ • 𝛉 n)) : ‖ζ (a s) V‖ ^ 2 ≤ β(ζ (a s) V, ζ (a s') V) := by
  -- Spread the weight over the window `γ` of both periods. This profile `u` is central. Show
  -- `‖x‖² + ⟨a s, u⟩ ≤ β(x, ζ (a s' + u) V) = β(x, x') + ⟨a s, u⟩`, and cancel.
  let γ := window n t (𝔭.p * (𝔭.p * t))
  let u := 𝐞 δ • fun _ : κ => γ
  let d := 𝐞 δ • 𝛉 n
  set x := ζ (a s) V
  have central : Φ.IsCentral X 𝔭 (n + n) γ u := by
    simpa only [periodStack_add_self ht] using h.isCentral_smul_periodStack ht n (n + n) δ
  have fills := central.isPeriodSum
  have on_u := central.isSupportedIn
  -- For `r = s, s'` the period `(r, p r]` carries `a r` and `d r`, and lies in `(t, p² t]`.
  have inside {r} (le : t ≤ r) (k) : (a r k).IsSupportedIn (window n r (𝔭.p * r)) :=
    isSupportedIn_of_le_stairs (small r le) k
  have under {r} (mem : r ∈ Icc t (𝔭.p * t)) (k) : (a r k).IsSupportedIn γ :=
    (inside mem.1 k).mono le_rfl mem.1 (by grw [mem.2])
  have part {r} (mem : r ∈ Icc t (𝔭.p * t)) : d r ≤ u :=
    fun k j μ => mul_le_mul_right (window_mono mem.1 (by grw [mem.2]) j μ) _
  -- As `a s` lives on `(s, p s]`, it has the same product with `u` and with its part `d s` there.
  have product : ⟪x, ζ (a s + d s) V⟫ = ‖x‖ ^ 2 + profileInner (a s) u := by
    have seen : profileInner (a s) (d s) = profileInner (a s) u :=
      profileInner_congr fun k j μ ne => by simp [d, u, inside mem.1 k ne, under mem k ne]
    have on_d (k) : (d s k).IsSupportedIn γ := (on_u k).of_le (part mem k)
    rw [fills.inner_digitPoint_add (under mem) (under mem) on_d hV, inner_self, seen]
  -- The pairing grows when the part `d s'` is raised to all of `u`.
  have raise : β(x, ζ (a s' + d s') V) ≤ β(x, ζ (a s' + u) V) := by
    have lower (k) : ((a s' + d s') k).IsSupportedIn (window (n + n) s' (𝔭.p * s')) :=
      ((inside mem'.1 k).add (isSupportedIn_smul_window le_rfl _)).mono le_self_add le_rfl le_rfl
    have upper (k) : ((a s' + u) k).IsSupportedIn γ := (under mem' k).add (on_u k)
    exact h.pairing_mono (ht.trans_le mem'.1) lower fills upper (by grw [part mem']) hV
      (dependsOnVar_digitPoint_comp.isFinitelySupported hV.dependsOnFinite)
  refine le_of_add_le_add_right (a := profileInner (a s) u) ?_
  calc ‖x‖ ^ 2 + profileInner (a s) u = ⟪x, ζ (a s + d s) V⟫ := product.symm
    _ ≤ β(x, ζ (a s + d s) V) := 𝔭.pairing.inner_le_pairing ..
    _ = β(x, ζ (a s' + d s') V) := movable x
    _ ≤ β(x, ζ (a s' + u) V) := raise
    _ = β(x, ζ (a s') V) + profileInner (a s) u := by
        -- This is `pairing_add` with the point zero beside both digit points.
        simpa using central.pairing_add hV 𝔭.isLocalPairing_pairing (.zero _) (.zero _)
          (under mem') (under mem)

/-- **One more digit.** Let `s, s' ∈ [t, p t]`, and let `V` be uniform modulo `p ^ (2 (n + 1))`. For
`r ≥ t` let `a r` be at most `(n - j) μ` on the digits `j < n` at `μ ∈ (r, p r]` and zero elsewhere
(`small`, `stairs`). Add to `a r`, on `n + 1` digits over `(r, p r]`, a weight `γ ≤ μ` carried from
`(t, p t]` along the Frobenius orbits (`𝐞 γ`). If `ζ (a s) V` and `ζ (a s') V` have the same local
pairings (`Movable`), so have the digit points of the new weights. -/
theorem samePairing_add_smul_window (hV : UniformMod (𝔭.p ^ (n + 1 + (n + 1))) V)
    (movable : Movable a) {γ : κ → Profile} (le : ∀ k, ∀ μ > t, γ k μ ≤ μ) :
    Movable (a + 𝐞 γ • 𝛉 (n + 1)) := by
  -- Induct on a bound `d t` for `γ`: go from `(γ - t)₊` up to `max γ t ≤ μ`, and down to `γ`.
  let τ : ℝ≥0 := ⟨t, ht.le⟩
  let b (γ) := a + 𝐞 γ • 𝛉 (n + 1)
  have small' {γ} (le : ∀ k, ∀ μ > t, γ k μ ≤ μ) :
      ∀ s ≥ t, b γ s ≤ stairs 𝔭.p (n + 1) s :=
    fun s ge => add_smul_window_le_stairs (small s ge) fun k μ lt =>
      orbitExtension_le_self ht le (ge.trans_lt lt)
  obtain ⟨d, bounded⟩ : ∃ d : ℕ, ∀ k μ, γ k μ ≤ d * τ := by
    obtain ⟨C, bound⟩ := Profile.exists_uniform_bound_of_finite γ
    obtain ⟨d, C_le⟩ := Archimedean.arch C (show 0 < τ from ht)
    exact ⟨d, fun k μ => (bound k μ).trans (by simpa using C_le)⟩
  induction d generalizing γ with
  | zero => simpa [show γ = 0 by ext; simp_all] using movable
  | succ d ih =>
    -- The excess `(γ - t)₊` is at most `μ` and at most `d t`, so the hypothesis applies to it.
    let excess := γ - τ • 1
    have excess_le (k μ lt) : excess k μ ≤ μ := (le k μ lt).trans' (by simp [excess])
    have lower : Movable (b excess) := ih excess_le (by simpa [excess, add_one_mul] using bounded)
    -- Adding `t` gives `(γ - t)₊ + t = max γ t = γ + (t - γ)₊`, which is at most `μ` as `t < μ`.
    let deficit := τ • 1 - γ
    have max_eq : excess + τ • 1 = γ + deficit := by
      ext k μ : 2
      simp [excess, deficit, tsub_add_eq_max, add_tsub_eq_max]
    have max_le (k) (μ : ℝ) (lt : μ > t) : (γ + deficit) k μ ≤ μ := by
      simpa [deficit, add_tsub_eq_max] using ⟨le k μ lt, lt.le⟩
    have up : b (γ + deficit) = b excess + τ • 𝛉 (n + 1) := by
      simp [b, ← max_eq, add_smul, add_assoc]
    have raised : Movable (b excess + τ • 𝛉 (n + 1)) :=
      h.samePairing_add_const ht mem mem' (hV.pow_mono le_self_add) (up ▸ small' max_le) lower
    -- Remove `(t - γ)₊` again.
    have upper : Movable (b γ + 𝐞 deficit • 𝛉 (n + 1)) := by
      rw [← up] at raised
      simpa only [b, map_add, add_smul, add_assoc] using raised
    exact 𝔭.pairing.samePairing_of_norm_sq_le
      (h.norm_sq_le_pairing_of_add ht mem mem' (small' le) hV upper)
      (h.norm_sq_le_pairing_of_add ht mem' mem (small' le) hV upper.symm)

end Family

/-- **The local pairing does not tell apart the points of a Frobenius orbit.** Carry slopes
`σ l ≤ μ` from `(t, p t]` along the orbits, and let `V` be uniform modulo
`p ^ (2 n)`. Then the pairings of the polygon on `n` digits over `(s, p s]` do not depend on
`s ∈ [t, p t]`. For example a digit at `(k, p μ)` pairs like one of the same weight, at most `μ`,
at `(φ k, μ)`. -/
theorem samePairing_polygon (hV : UniformMod (𝔭.p ^ (n + n)) V)
    (small : ∀ l k, ∀ μ > t, σ l k μ ≤ μ) :
    Movable (fun s => polygon (𝐞 <| σ ·) n s (𝔭.p * s)) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    -- The polygon on `n + 1` digits is that on `n` digits plus the last slope on all digits.
    let a (s) := polygon (𝐞 <| σ ·) n s (𝔭.p * s)
    have below (s) (ge : s ≥ t) : a s ≤ stairs 𝔭.p n s :=
      polygon_le_stairs fun l k μ lt => orbitExtension_le_self ht (small l) (ge.trans_lt lt)
    have movable : Movable a := ih (hV.pow_mono (by omega))
    have added : Movable (a + 𝐞 (σ n) • 𝛉 (n + 1)) :=
      h.samePairing_add_smul_window ht mem mem' below hV movable (small n)
    simpa only [polygon, Finset.sum_range_succ] using! added

end Move

/-- **The pairing grows along the periods.** Let the slopes `σ l` be at most `μ` and grow up the
orbits: `σ l (φ k) (μ / p) ≤ σ l k μ`. Let `V` be uniform modulo `p ^ (2 n)`. For `t ≤ s` the local
pairing `β(y, ·)` of the digit point of the `polygon` on `n` digits over `(s, p s]` is at least that
for `(t, p t]`, for all centered `y` that depend on finitely many sites. -/
theorem pairing_polygon_le (small : ∀ l k, ∀ μ > (0 : ℝ), σ l k μ ≤ μ)
    (grows : ∀ l k μ, σ l (φ k) (μ / 𝔭.p) ≤ σ l k μ) (le : t ≤ s)
    (hV : UniformMod (𝔭.p ^ (n + n)) V) {y : X} [IsCentered y] (hy : IsFinitelySupported y) :
    β(y, ζ (polygon σ n t (𝔭.p * t)) V) ≤ β(y, ζ (polygon σ n s (𝔭.p * s)) V) := by
  -- From `r > 0` go to any `s ∈ [r, p r]`. Carry the slopes from `(r, p r]` along the orbits. The
  -- new slopes `σ'` equal `σ` on this period and are at most `σ`.
  let Ψ (σ : ℕ → κ → Profile) (s) := polygon σ n s (𝔭.p * s)
  let pairs (σ s) := β(y, ζ (Ψ σ s) V)
  have near {r s : ℝ} (pos : 0 < r) (mem : s ∈ Icc r (𝔭.p * r)) : pairs σ r ≤ pairs σ s := by
    let σ' (l) := orbitExtension φ 𝔭.p r (σ l)
    have lower (l k μ) : σ' l k μ ≤ σ l k μ := (ite_le_sup ..).trans (sup_le le_rfl (grows ..))
    have below (s) : Ψ σ' s ≤ Ψ σ s := polygon_mono fun l k μ _ => lower l k μ
    have stays : Ψ σ r = Ψ σ' r :=
      (polygon_mono fun l k μ mem => (ite_eq_left mem.2).ge).antisymm (below r)
    have pos' := pos.trans_le mem.1
    calc pairs σ r = pairs σ' r := by simp only [pairs, stays]
      _ = pairs σ' s := h.samePairing_polygon pos ⟨le_rfl, mem.1.trans mem.2⟩ mem hV
          (fun l k μ lt => small l k μ (pos.trans lt)) y
      _ ≤ pairs σ s := h.pairing_mono pos' isSupportedIn_polygon
          (isPeriodSum_period 𝔭.prime_p pos' _) isSupportedIn_polygon (below s)
          (hV.pow_mono le_self_add) hy
  -- Go from `t` by whole periods to `r e = p ^ e t ≤ s ≤ p r e`, and from there to `s`.
  have one_lt := one_lt_cast_prime 𝔭.p
  let r (e : ℕ) := 𝔭.p ^ e * t
  have next (e) : r (e + 1) = 𝔭.p * r e := by ring
  have whole : Monotone (pairs σ <| r ·) := monotone_nat_of_le_succ fun e => near (by positivity)
    ⟨next e ▸ le_mul_of_one_le_left (by positivity) one_lt.le, (next e).le⟩
  obtain ⟨e, lower, upper⟩ := exists_nat_pow_near ((one_le_div ht).2 le) one_lt
  calc pairs σ t = pairs σ (r 0) := by simp [r]
    _ ≤ pairs σ (r e) := whole e.zero_le
    _ ≤ pairs σ s := near (by positivity)
        ⟨(le_div_iff₀ ht).1 lower, next e ▸ (div_le_iff₀ ht).1 upper.le⟩

end FiltrationCone.SplittingHoms.IsFrobenius
