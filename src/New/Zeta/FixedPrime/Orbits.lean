import New.Zeta.FixedPrime.Swap

/-!
# Profiles on different Frobenius orbits do not interact

This file shows that reduction at a prime over `p` couples only digits on the same Frobenius orbit,
so that the weights of the digits may vary from orbit to orbit. Notation as in
`FixedPrime.Main`, but the cone is `A`, the field `F`, the ring `R`, and `β` is a real
number. The *stack* `θ M` has `M` digits, at most `n` over `(t, p t]` and the others over
`(p t, p² t]`; it stands for `V mod p ^ M`. Take any bounded measurable function on
`(t, p t]`, one for each sheet `k`, and let `γ` be its extension to `(p t, p² t]` along the orbits
of `T(k, μ) = (φ k, μ / p)` (`orbitExtension`). Main result
(`IsFrobenius.isCentral_smul_periodStack`): `γ θ M` is *central* (`IsCentral`), that is, for some
constant `s` and all `V` uniform modulo `p ^ M` reduction keeps
`⟪ζ (γ θ M) V, ζ ((s - γ) θ M) V⟫`. So its point adds to local pairings like a vector. Used in
`PairingPeriodic` and `MoveDigits`.

Here Frobenius enters, through the swap of `FixedPrime.Swap`. Over the pencil `V + v U` on `ℙ¹` a
new digit at `(k, μ)` acts as a subbundle `𝒪(-μ)` with contact `μ` at a point `v` that marks the
sheet `k`. Pull-back by `v ↦ v ^ p` multiplies `μ` by `p` and takes the `p`-th root of the point: it
sends `(φ k, μ)` to `(k, p μ)`. Two new digits, pulled back to one period, meet only if they lie on
one orbit (picture in `Swap`); otherwise they may be put on different variables
(`HasDigitExchange`).

The `γ` for which the result holds are closed under sums, differences, multiples and bounded limits
(`Central`). So it suffices to split a stack into its part `u` on the orbits of a ray `μ > β` on one
sheet and the rest `v`. Example: one sheet, `n = 1`, `M = 2`; `u` is the digit `0` over `(β, p t]`
and `(p β, p² t]`. Induct on `M`: one more digit gives `u' ≥ u` and `v' ≥ v`. The pairs for
`(u', v)`, `(v', u)` (`preservesInner_of_isCentral`) and `(v + u', u + v')`
(`preservesInner_add_succ`) are preserved. If `(a, b)` and `(e, a + b)` are preserved, so is
`(e, b)` (`preservesInner_of_add`); so `u` and then `v` may be removed from the last pair, and
`(u', v')` is preserved.
-/

open NumberField Function Discrete CatZeroCone ModP Module LatticeBox Filter Topology
  MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {F R κ : Type} [Field F] [NumberField F] [CommRing R] [Fintype κ]
  {A : FiltrationCone F} {Φ : SplittingHoms F R κ}
  {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}

namespace SplittingHoms

open IsDedekindDomain.HeightOneSpectrum

variable {φ : Equiv.Perm κ} {t : ℝ} {n K M : ℕ} {V : SampleSpace → R}

local notation:max "ζ " a:max V:max => A.digitPoint a (Φ ∘ V)
local notation "red" => IsDedekindDomain.HeightOneSpectrum.red 𝔭

omit [CommRing R] in
open Ultralimit in
/-- **When reduction preserves an inner product.** Let `x` and `y` depend only on `V`, and let the
local permutation `σ` move `V` to an independent variable, so that `x' = σ • x` is an independent
copy of `x`. Write a bar for reduction. Suppose that `⟪x̄, ȳ⟫ - ⟪x, y⟫ ≤ ⟪x̄', ȳ⟫` (`le`), and that
`x ∔ y` reduces to a centered point `z` of the model over the residue field (`sum`). Then
`⟪x̄, ȳ⟫ ≤ ⟪x, y⟫` (`PreservesInner`); as `≥` always holds, the two are equal.
Centered points (`IsCentered`) play the variables of mean zero, and `x̄`, `ȳ`
are not known to be centered. The picture: if they are real random variables with the means `η`,
`η'`, then `sum` gives `η + η' = 0`, so that `⟪x̄', ȳ⟫ = η η' = -η² ≤ 0`. In the cone the mean is
the projection to the points fixed by all local permutations, and the reduction of `x ∔ y` need not
be `x̄ ∔ ȳ`, but `le` bounds their distance. -/
theorem preservesInner_of_le_inner_smul {x y : A} (hx : DependsOnVar x V) (hy : DependsOnVar y V)
    {σ : LocalPerm} (indep : Independent (σ • V) V)
    (le : ⟪red x, red y⟫ - ⟪x, y⟫ ≤ ⟪red (σ • x), red y⟫)
    {z : (A.fibre 𝔭).M.Filtration} [IsCentered z] (sum : red (x ∔ y) = ofConst _ z) :
    𝔭.PreservesInner x y := by
  -- Let `E` be the product of the independent points, `η` the projection of `x̄` to the invariant
  -- points, and `d` the distance of `x̄ ∔ ȳ` from `z`. Then `E ≤ ⟪η, ȳ⟫`, `⟪z, η⟫ ≤ 0` and
  -- `d² ≤ 2 E`, so `‖η‖² + E ≤ ⟪x̄ ∔ ȳ, η⟫ ≤ d ‖η‖ ≤ ‖η‖² + E / 2`, and `E ≤ 0`.
  set E := ⟪red (σ • x), red y⟫
  let η := condProj (fun _ => ()) (red x)
  let d := dist (red (x ∔ y)) (red x ∔ red y)
  have carries : E ≤ ⟪η, red y⟫ := by
    -- Against the independent `ȳ` only the invariant part of `x̄'` counts, and it is that of `x̄`.
    have on_copy : DependsOnVar (red (σ • x)) (σ • V) := (hx.smul σ).map 𝔭.red_localPerm
    calc E ≤ ⟪condProj (fun _ => ()) (red (σ • x)), red y⟫ :=
          (on_copy.pair_right _).inner_le_of_independent indep (fun _ _ _ => rfl)
            (hy.map 𝔭.red_localPerm)
      _ = ⟪η, red y⟫ := by rw [𝔭.red_localPerm, condProj_smul rfl]
  have null : ⟪red (x ∔ y), η⟫ ≤ 0 := by
    -- The centered `z` depends only on `V`, and the point of the model nearest to `η` is invariant.
    have embeds : IsConeEmbedding (ofConst _ : _ → A.LimitFibre 𝔭) := isConeEmbedding_ofConst
    have on_V : DependsOnVar z V := by
      rw [← embeds.nearest_apply z, ← sum]
      exact ((hx.coneAdd hy).map 𝔭.red_localPerm).nearest embeds fun _ _ => ofConst_group_smul ..
    have invariant : DependsOnVar (embeds.nearest η) fun _ => () :=
      (dependsOnVar_condProj _ _).nearest embeds fun _ _ => ofConst_group_smul ..
    grw [sum, inner_comm, embeds.inner_le_inner_nearest, inner_comm]
    show ⟪z, embeds.nearest η⟫ ≤ 0
    exact indep.right.independent_unit.inner_nonpos on_V invariant
  have near : d ^ 2 ≤ 2 * E := by
    grw [𝔭.isNormPreservingContraction.dist_map_coneAdd_sq_le, le]
  have seen := calc ‖η‖ ^ 2 + E
    _ ≤ ⟪red x ∔ red y, η⟫ := by
        grw [← inner_condProj_self, carries, inner_comm, inner_add_inner_le, inner_comm]
    _ ≤ d * ‖η‖ := by
        grw [inner_le_inner_add_of_dist_le (x := red (x ∔ y)) le_rfl, null, zero_add]
    _ ≤ ‖η‖ ^ 2 + d ^ 2 / 4 := by linarith [sq_nonneg (‖η‖ - d / 2)]
    _ ≤ ‖η‖ ^ 2 + E / 2 := by linarith
  exact sub_nonpos.1 (le.trans (by linarith))

/-- **Removing a central profile from an exchange inequality.** Write `ζ a V` for the point that
weighs the digits of `V` by the profile `a`, and a bar for reduction at the prime. Let `k, k' ≤ f`,
where the point of `f` adds like a vector (`IsCentral`), and let each of `V`, `T` be uniform modulo
`p ^ m` given the other. Suppose that the inner product of the reductions of `ζ k' V ∔ ζ f T` and
`ζ k V ∔ ζ f T` does not fall if `V` and `T` are exchanged in the second point. Then
`⟪x̄, ȳ⟫ - ⟪x, y⟫ ≤ ⟪x̄', ȳ⟫` for `x = ζ k V`, `x' = ζ k T` and `y = ζ k' V`, the hypothesis
`le` of `preservesInner_of_le_inner_smul`. -/
theorem IsCentral.inner_red_sub_le_of_exchange {m c f k k' T} (central : Φ.IsCentral A 𝔭 m c f)
    (le : k ≤ f) (le' : k' ≤ f) (hV : UniformMod (𝔭.p ^ m) V T)
    (hT : UniformMod (𝔭.p ^ m) T V)
    (exchange : ⟪red (ζ k' V ∔ ζ f T), red (ζ k V ∔ ζ f T)⟫ ≤
      ⟪red (ζ k' V ∔ ζ f T), red (ζ k T ∔ ζ f V)⟫) :
    ⟪red (ζ k V), red (ζ k' V)⟫ - ⟪ζ k V, ζ k' V⟫ ≤ ⟪red (ζ k T), red (ζ k' V)⟫ := by
  -- The point of `f` comes out of each factor like a vector and leaves products of profiles.
  set w := red (ζ k' V ∔ ζ f T)
  have under {e} (le : e ≤ f) (k) := (central.isSupportedIn k).of_le (le k)
  have known {e W} : DependsOnVar (ζ e W) W := dependsOnVar_digitPoint_comp
  have left := calc ⟪w, red (ζ k V ∔ ζ f T)⟫
    _ = ⟪w, red (ζ k V)⟫ + profileInner f f :=
        central.inner_red_coneAdd hT known known (under le_rfl)
    _ = ⟪red (ζ k V), red (ζ k' V)⟫ + profileInner f f := by
        rw [inner_comm, central.inner_red_coneAdd_eq hT known known]
  have right := calc ⟪w, red (ζ k T ∔ ζ f V)⟫
    _ = ⟪w, red (ζ k T)⟫ + profileInner k' f := by
        simp only [w, coneAdd_comm _ (ζ f T)]
        exact central.inner_red_coneAdd hV known known (under le')
    _ = ⟪red (ζ k T), red (ζ k' V)⟫ + profileInner k f + profileInner f k' := by
        rw [inner_comm, profileInner_comm k', add_left_inj]
        simpa using central.inner_red_coneAdd hT known (.zero _) (under le)
  -- For the profiles, `⟨f - k, k'⟩ ≤ ⟨f - k, f⟩`.
  have rearranged : profileInner f k' - profileInner k k' ≤ profileInner f f - profileInner k f :=
    profileInner_sub_le_sub
      (central.isPeriodSum.isCompactlySupported_of_isSupportedIn (under le_rfl)) le
      fun i j μ _ => le' i j μ
  rw [central.isPeriodSum.inner_digitPoint_eq_profileInner (under le) (under le') hV]
  linarith only [exchange, left, right, rearranged]

/-! ### Exchanging digits -/

section Exchange

variable {θ : ℕ → DigitProfile} {u v : ℕ → κ → DigitProfile}

variable (A Φ 𝔭 θ u v) in
/-- Let `θ M` be 0/1 weights on `M` digits that stand for a residue modulo `p ^ M` (`IsPeriodSum`),
and split them as `u M + v M` into parts that grow with `M`; in use these are the parts of a stack
on complementary sets of Frobenius orbits. The ring maps `Φ k : R → 𝓞 F` give the conjugates of a
random element `V` of `R`. Write `ζ a V` for the point of
the cone `A` that weighs the digits of these conjugates by `a`, and `red` for reduction at the prime
`𝔭` over `p`. The property says that the digit added from `u M` to `u (M + 1)` and the one added
from `v M'` to `v (M' + 1)` interact no more on one variable than on two independent ones
(`inner_le`). In the simplest case it reads
`⟪red (ζ (u 1) V), red (ζ (v 1) V)⟫ ≤ ⟪red (ζ (u 1) V), red (ζ (v 1) U)⟫`. This is all that the
induction on `M` uses of stacks and Frobenius orbits. -/
structure HasDigitExchange : Prop where
  /-- Each `θ M` is formed from `M` intervals `(t, p t]`. -/
  isPeriodSum : ∀ M, IsPeriodSum 𝔭.p M (θ M)
  /-- The two parts add up to `θ M` on all sheets. -/
  add_eq : ∀ M, u M + v M = fun _ => θ M
  /-- The first part grows with `M`. -/
  monotone_left : Monotone u
  /-- The second part grows with `M`. -/
  monotone_right : Monotone v
  /-- Let `V`, `U` be exchanged by `σ`, and each uniform modulo `p ^ m` given the other. In `x V U`
  the new digit of `u` is read on `V` and the old digits on both variables; likewise for `y V U` and
  the new digit of `v`. On the left both new digits are on `V`; on the right one is on `V` and one
  on `U`. The profiles `w`, `w'` are arbitrary, but all weights lie under `θ m`. Before reduction
  both sides agree if the new digits are orthogonal. -/
  inner_le {m M M' : ℕ} {w w' : κ → DigitProfile} {V U : SampleSpace → R} {σ : LocalPerm}
    (under_left : ∀ k, ((u (M + 1) + w) k).IsSupportedIn (θ m))
    (under_right : ∀ k, ((v (M' + 1) + w') k).IsSupportedIn (θ m))
    (hV : UniformMod (𝔭.p ^ m) V U) (hU : UniformMod (𝔭.p ^ m) U V)
    (smul_V : σ • V = U) (smul_U : σ • U = V) :
    letI x (V U) := red (ζ (u (M + 1) + w) V ∔ ζ (u M + w) U)
    letI y (V U) := red (ζ (v (M' + 1) + w') V ∔ ζ (v M' + w') U)
    ⟪x V U, y V U⟫ ≤ ⟪x V U, y U V⟫

namespace HasDigitExchange

variable (h : Φ.HasDigitExchange A 𝔭 θ u v)
include h

/-- The part `u K` lies under `θ M` for `K ≤ M`. -/
theorem isSupportedIn (le : K ≤ M) (k) : (u K k).IsSupportedIn (θ M) := by
  have below : u K ≤ fun _ => θ M := by
    grw [h.monotone_left le, ← h.add_eq]
    simp
  exact (h.isPeriodSum M).eq_one.of_le (below k)

/-- The parts start from zero. -/
theorem eq_zero : u 0 = 0 :=
  let ⟨_, _, _, inside⟩ := (h.isPeriodSum 0).exists_isSupportedIn
  eq_zero_of_isSupportedIn fun k => (h.isSupportedIn le_rfl k).trans inside

/-- If the parts `u`, `v` of `θ` have `HasDigitExchange`, they have it in the order `v`, `u`. -/
theorem symm : Φ.HasDigitExchange A 𝔭 θ v u where
  isPeriodSum := h.isPeriodSum
  add_eq M := by rw [add_comm, h.add_eq]
  monotone_left := h.monotone_right
  monotone_right := h.monotone_left
  inner_le {_ M K w w' V U σ} under' under hV hU there back := by
    -- Apply the exchange for `(u, v)`, and move both factors by `σ`, which exchanges `V` and `U`.
    let x (V U) := red (ζ (u (K + 1) + w') V ∔ ζ (u K + w') U)
    let y (V U) := red (ζ (v (M + 1) + w) V ∔ ζ (v M + w) U)
    have move (e W) : σ • ζ e W = ζ e (σ • W) := A.smul_digitPoint ..
    have moves (e e' W W') : σ • red (ζ e W ∔ ζ e' W') = red (ζ e (σ • W) ∔ ζ e' (σ • W')) := by
      rw [← 𝔭.red_localPerm, group_smul_coneAdd, move, move]
    calc ⟪y V U, x V U⟫ = ⟪x V U, y V U⟫ := inner_comm ..
      _ ≤ ⟪x V U, y U V⟫ := h.inner_le under under' hV hU there back
      _ = ⟪σ • x V U, σ • y U V⟫ := by rw [inner_group_smul]
      _ = ⟪x U V, y V U⟫ := by rw [moves, moves, there, back]
      _ = ⟪y V U, x U V⟫ := inner_comm ..

variable (hV : UniformMod (𝔭.p ^ (M + 1)) V)
include hV

/-- The first step of the induction in `isCentral`, under `HasDigitExchange` and for `V` uniform
modulo `p ^ (M + 1)`. Suppose that `u M` and all `v K`, `K ≤ M`, are central under `θ M`, `θ K`
(`IsCentral`). Then the points that weigh the digits of `V` by `u (M + 1)` and by `v M` have the
same inner product as their reductions. -/
theorem preservesInner_of_isCentral (hu : Φ.IsCentral A 𝔭 M (θ M) (u M))
    (hv : ∀ K ≤ M, Φ.IsCentral A 𝔭 K (θ K) (v K)) :
    𝔭.PreservesInner (ζ (u (M + 1)) V) (ζ (v M) V) := by
  -- On an independent copy `U` of `V` the central profiles add their own product.
  obtain ⟨σ, -, twice, hU, hV⟩ := hV.exists_copy
  set U := σ • V
  set x := ζ (u (M + 1)) V
  have given {K} (le : K ≤ M) : UniformMod (𝔭.p ^ K) U V :=
    hU.pow_mono (le.trans M.le_succ)
  have on_V {e} : DependsOnVar (ζ e V) V := dependsOnVar_digitPoint_comp
  let w := red (x ∔ ζ (u M) U)
  let b (K) := ⟪red x, red (ζ (v K) V)⟫
  let c (K) := profileInner (v K) (u M)
  have drop (J) {K} (le : K ≤ M) : ⟪red (ζ (v J) V ∔ ζ (v K) U), w⟫ = b J + c K :=
    calc _ = ⟪red (ζ (v J) V ∔ ζ (v K) U), red x⟫ + c K :=
          hu.inner_red_coneAdd (given le_rfl) on_V on_V (h.symm.isSupportedIn le)
      _ = b J + c K := by rw [inner_comm, (hv K le).inner_red_coneAdd_eq (given le) on_V on_V]
  have fills := h.isPeriodSum (M + 1)
  have on_u := h.isSupportedIn (M + 1).le_refl
  have on_v {K} (le : K ≤ M) := h.symm.isSupportedIn (le.trans M.le_succ)
  -- So the exchange says that `b K - c K` decreases in `K`. It starts from zero.
  have step {K} (le : K + 1 ≤ M) : b (K + 1) + c K ≤ b K + c (K + 1) :=
    calc _ = ⟪red (ζ (v (K + 1)) V ∔ ζ (v K) U), w⟫ := (drop _ (by omega)).symm
      _ ≤ ⟪red (ζ (v K) V ∔ ζ (v (K + 1)) U), w⟫ := by
          simpa [inner_comm _ w, coneAdd_comm (ζ _ U)] using h.inner_le (w := 0) (w' := 0)
            (by simpa using on_u) (by simpa using on_v le) hV hU rfl twice
      _ = _ := drop _ le
  have bound (K) (le : K ≤ M) : b K ≤ c K := by
    induction K with
    | zero => simp [b, c, h.symm.eq_zero, digitPoint_zero]
    | succ K ih => linarith [step le, ih (by omega)]
  calc b M ≤ profileInner (v M) (u M) := bound M le_rfl
    _ ≤ profileInner (v M) (u (M + 1)) := profileInner_mono
        (fills.isCompactlySupported_of_isSupportedIn (on_v le_rfl)) le_rfl
        (h.monotone_left M.le_succ)
    _ = ⟪x, ζ (v M) V⟫ := by
        rw [profileInner_comm, fills.inner_digitPoint_eq_profileInner on_u (on_v le_rfl) hV]

/-- The second step of the induction in `isCentral`, under `HasDigitExchange` and for `V` uniform
modulo `p ^ (M + 1)`. The profiles `u M` and `v M` add up to the 0/1 weights `θ M` on `M` digits.
Add only the new digit of `u`, which gives `v M + u (M + 1)`, or only the new digit of `v`. The
points that weigh the digits of `V` in these two ways have the same inner product as their
reductions. -/
theorem preservesInner_add_succ :
    𝔭.PreservesInner (ζ (v M + u (M + 1)) V) (ζ (u M + v (M + 1)) V) := by
  -- Apply `preservesInner_of_le_inner_smul`. Both profiles lie below the central profile `f`.
  set k := v M + u (M + 1)
  set k' := u M + v (M + 1)
  let f (_ : κ) := θ (M + 1)
  have fills := h.isPeriodSum (M + 1)
  have central : Φ.IsCentral A 𝔭 (M + 1) (θ (M + 1)) f := by
    simpa using fills.isCentral (Φ := Φ) 1
  have top : u (M + 1) + v (M + 1) = f := h.add_eq _
  have top' : v (M + 1) + u (M + 1) = f := h.symm.add_eq _
  have le : k ≤ f := by grw [← top', ← h.monotone_right M.le_succ]
  have le' : k' ≤ f := by grw [← top, ← h.monotone_left M.le_succ]
  have under {e} (le : e ≤ f) (k) := (central.isSupportedIn k).of_le (le k)
  -- The sum of the two profiles is `θ M + f`. Both terms reduce to information points, so their
  -- sum reduces to a centered point.
  let z (K) := info (A.fibre 𝔭).M.Filtration (coordMod Φ.basis (𝔭.p ^ K) ∘ V)
  have model {K} (le : K ≤ M + 1) : red (ζ (fun _ => θ K) V) = .ofConst _ (z K) := by
    have hV := hV.pow_mono le
    rw [(h.isPeriodSum K).red_digitPoint hV, 𝔭.red_info hV.uniform]
  have low : v M + u M ≤ f := by grw [← le, h.monotone_left M.le_succ]
  have sum := calc red (ζ k V ∔ ζ k' V)
    _ = red (ζ (v M + u M + f) V) := by
        rw [← fills.digitPoint_add (under le) (under le') hV, add_add_add_comm, top]
    _ = red (ζ (v M + u M) V) ∔ red (ζ f V) := by
        simpa using central.red_coneAdd_add hV (.zero _) (under low)
    _ = .ofConst _ (z M ∔ z (M + 1)) := by
        rw [h.symm.add_eq, model M.le_succ, model le_rfl,
          Ultralimit.isConeEmbedding_ofConst.map_coneAdd]
  -- Let `T` be an independent copy of `V`. Adding `v (M + 1)` to `u (M + 1)`, `u M` gives `f`,
  -- `k'`, and adding `u (M + 1)` to `v (M + 1)`, `v M` gives `f`, `k`. Put the new digits on `T`.
  obtain ⟨σ, fresh, twice, T_given, V_given⟩ := hV.exists_copy
  set T := σ • V
  have exchange : ⟪red (ζ k' V ∔ ζ f T), red (ζ k V ∔ ζ f T)⟫ ≤
      ⟪red (ζ k' V ∔ ζ f T), red (ζ k T ∔ ζ f V)⟫ := by
    simpa only [top, top', coneAdd_comm (ζ f _)] using h.inner_le (w := v (M + 1))
      (w' := u (M + 1)) (under top.le) (under top'.le) T_given V_given twice rfl
  -- Remove `f` from all factors; `ζ k T` is the copy of `ζ k V`.
  refine preservesInner_of_le_inner_smul dependsOnVar_digitPoint_comp dependsOnVar_digitPoint_comp
    fresh ?_ sum
  rw [A.smul_digitPoint]
  exact central.inner_red_sub_le_of_exchange le le' V_given T_given exchange

omit hV in
/-- **Parts with the exchange property are central.** Let `u M` and `v M` be the two parts
of the 0/1 weights `θ M` on `M` digits, and let their new digits satisfy the inequality of
`HasDigitExchange`. Then `u M` is central under `θ M` (`IsCentral`), with the complement `v M`: for
`V` uniform modulo `p ^ M` the points that weigh the digits of `V` by the two parts have the same
inner product as their reductions. -/
theorem isCentral : Φ.IsCentral A 𝔭 M (θ M) (u M) := by
  induction M using Nat.strong_induction_on generalizing u v with | _ M ih =>
  refine ⟨h.isPeriodSum M, v M, 1, by rw [h.add_eq, one_smul], fun {V} hV => ?_⟩
  obtain _ | M := M
  · simp [PreservesInner, h.eq_zero, digitPoint_zero]
  -- Write `u'`, `v'` for the parts with the new digit. The pairs `(u', v M)`, `(v', u M)` and
  -- `(v M + u', u M + v')` are preserved.
  set u' := u (M + 1)
  set v' := v (M + 1)
  have left : 𝔭.PreservesInner (ζ u' V) (ζ (v M) V) :=
    h.preservesInner_of_isCentral hV (ih M M.lt_succ_self h) fun K le => ih K (by omega) h.symm
  have right : 𝔭.PreservesInner (ζ v' V) (ζ (u M) V) :=
    h.symm.preservesInner_of_isCentral hV (ih M M.lt_succ_self h.symm) fun K le => ih K (by omega) h
  have both : 𝔭.PreservesInner (ζ (v M + u') V) (ζ (u M + v') V) := h.preservesInner_add_succ hV
  -- Remove the summand `u M` from the last pair, and then the summand `v M`, to get `(u', v')`.
  have on_v : ∀ k, (v M k).IsSupportedIn (θ (M + 1)) := h.symm.isSupportedIn M.le_succ
  have on_u' : ∀ k, (u' k).IsSupportedIn (θ (M + 1)) := h.isSupportedIn le_rfl
  have on_v' : ∀ k, (v' k).IsSupportedIn (θ (M + 1)) := h.symm.isSupportedIn le_rfl
  have fills := h.isPeriodSum (M + 1)
  have half : 𝔭.PreservesInner (ζ (v M + u') V) (ζ v' V) :=
    fills.preservesInner_of_add (fun k => (on_v k).add (on_u' k)) (h.isSupportedIn M.le_succ) on_v'
      hV right.symm both
  exact (fills.preservesInner_of_add on_v' on_v on_u' hV left.symm half.symm).symm

end HasDigitExchange

end Exchange

/-! ### Functions on the orbits

From here on `θ M` is the stack of `M` digits, at most `n` of them over the first period, and `𝛉 M`
is the same on all sheets. The function `𝐞 g` extends `g` from the first period to the second along
the orbits. -/

local notation "θ" => periodStack 𝔭.p t n
local notation "𝛉" M:max => fun _ : κ => periodStack 𝔭.p t n M
local notation "𝐞" => orbitExtension φ 𝔭.p t

/-- Let `φ` be a Frobenius permutation of the sheets `k` (`IsFrobenius`), let `t > 0` and `β` be
real numbers, and let `θ M` be the stack of `M` digits, at most `n` of them over `(t, p t]`
(`periodStack`). Take the orbits of `(k, μ) ↦ (φ k, μ / p)` through the pairs `(k₀, μ)` with `μ > β`
in `(t, p t]`. Then the parts of `θ M` off these orbits and on them have `HasDigitExchange`, in
this order. They are cut out by the indicators `g`, `g'`, extended along the orbits by `𝐞`. -/
theorem IsFrobenius.hasDigitExchange (hφ : Φ.IsFrobenius 𝔭 φ) (ht : 0 < t) (k₀ : κ) (β : ℝ) :
    let g k := Profile.indicator 1 {μ | k = k₀ ∧ β < μ}ᶜ
    let g' k := Profile.indicator 1 {μ | k = k₀ ∧ β < μ}
    Φ.HasDigitExchange A 𝔭 θ (fun M => 𝐞 g • 𝛉 M) fun M => 𝐞 g' • 𝛉 M := by
  intro g g'
  have sum : g + g' = 1 := by
    ext
    simp [g, g', Set.indicator_compl_add_self_apply]
  refine ⟨isPeriodSum_periodStack ht, fun M => by simp [← add_smul, ← map_add, sum],
    monotone_smul_periodStack, monotone_smul_periodStack,
    fun {m M K w w' V U _} under under' hV hU _ _ => ?_⟩
  -- It remains to show `inner_le`. It is the swap for the interlaced pairs `a (M + 1)`, `a M` and
  -- `a' (K + 1)`, `a' K`, whose gaps are the new digits.
  let a (M) := 𝐞 g • 𝛉 M + w
  let a' (K) := 𝐞 g' • 𝛉 K + w'
  -- A new digit lies over one period, on an orbit where its weight `g` or `g'` is not zero. So,
  -- carried to the first period, the first new digit avoids the ray and the second lies on it.
  obtain ⟨i, off_ray⟩ : ∃ i : ℕ, ∀ k j μ, a (M + 1) k j μ ≠ a M k j μ →
      μ ∈ period 𝔭.p t i ∧ ((φ ^ i) k = k₀ → μ / 𝔭.p ^ i ≤ β) := by
    simpa [a, g] using exists_period_of_smul_periodStack_ne n 𝔭.p t g φ M w
  obtain ⟨i', on_ray⟩ : ∃ i : ℕ, ∀ k j μ, a' (K + 1) k j μ ≠ a' K k j μ →
      μ ∈ period 𝔭.p t i ∧ (φ ^ i) k = k₀ ∧ β < μ / 𝔭.p ^ i := by
    simpa [a', g'] using exists_period_of_smul_periodStack_ne n 𝔭.p t g' φ K w'
  exact hφ.inner_red_coneAdd_le_swap (t := ⟨t, ht.le⟩) (isPeriodSum_periodStack ht m) under under'
    hV hU interlaced_smul_periodStack interlaced_smul_periodStack off_ray on_ray

/-- **Intervals are central.** Let `φ` be a Frobenius permutation of the sheets, let `t > 0`, and
put the stack `θ M` of `M` digits above `t` (`periodStack`) on all sheets. Keep it only on the
orbits of `(k, μ) ↦ (φ k, μ / p)` through the pairs `(k₀, μ)` with `μ` in `(l, l']` and in
`(t, p t]` (`𝐞` is `orbitExtension`). These weights are central under `θ M` (`IsCentral`): some `v`
completes them to a multiple of `θ M` on all sheets, and for `V` uniform modulo `p ^ M` reduction
keeps the inner product of their point with `ζ v V`. -/
theorem IsFrobenius.isCentral_indicator_Ioc [DecidableEq κ] (hφ : Φ.IsFrobenius 𝔭 φ)
    (ht : 0 < t) (k₀ : κ) (l l' : ℝ) :
    Φ.IsCentral A 𝔭 M (θ M) (𝐞 (Pi.single k₀ (.indicator 1 (.Ioc l l'))) • 𝛉 M) := by
  -- Rays are central, and the interval is the difference of two rays.
  let ray (β : ℝ) k := Profile.indicator 1 {μ | k = k₀ ∧ β < μ}
  have central (β) : Φ.IsCentral A 𝔭 M (θ M) (𝐞 (ray β) • 𝛉 M) :=
    (hφ.hasDigitExchange ht k₀ β).symm.isCentral
  have sum : Pi.single k₀ (.indicator 1 (.Ioc l l')) + ray (max l l') = ray l := by
    ext k μ
    by_cases sheet : k = k₀ <;> by_cases lower : l < μ <;> by_cases upper : l' < μ <;>
      simp [ray, ← not_lt, sheet, lower, upper]
  exact (central (max l l')).add_iff.1 (by simpa only [← map_add, sum] using central l)

open MeasureTheory in
/-- **Digits on different Frobenius orbits do not interact modulo `p`.** Let
`T(k, μ) = (φ k, μ / p)` be the Frobenius map on pairs of a sheet `k` and a parameter `μ > 0`. Take
0/1 weights with `M` digits, at most `n` over `(t, p t]` and the others over the next period,
and multiply them by any bounded measurable `γ`, read on `(t, p t]` and carried along the orbits of
`T`. The product is central (`IsCentral`): for a suitable constant `s` the points for `γ` and for
`s - γ` have the same inner product as their reductions. -/
theorem IsFrobenius.isCentral_smul_periodStack (hφ : Φ.IsFrobenius 𝔭 φ) (ht : 0 < t) (n M γ) :
    Φ.IsCentral A 𝔭 M (periodStack 𝔭.p t n M) (𝐞 γ • fun _ => periodStack 𝔭.p t n M) := by
  -- Central weights form a closed cone, and on each sheet step functions are dense.
  classical
  refine Profile.induction_on_Ioc
    (P := fun δ => Φ.IsCentral A 𝔭 _ _ (𝐞 δ • fun _ => periodStack 𝔭.p t n M))
    (zero := by simpa using (isPeriodSum_periodStack ht M).isCentral 0)
    (interval := hφ.isCentral_indicator_Ioc ht)
    (add := fun _ _ h h' => by simpa only [map_add] using h'.add_iff.2 h)
    (smul := fun c _ h => by simpa only [map_smul] using h.smul c)
    (limit := fun {γ δ C} h le le' lim => ?_) γ
  -- The extensions are bounded and converge almost everywhere, as dilations keep null sets.
  have bounded {γ} (le : γ ≤ C • 1) : 𝐞 γ ≤ C • 1 :=
    fun k μ => (ite_le_sup ..).trans (sup_le (le k _) (le (φ k) _))
  have scaling := Measure.quasiMeasurePreserving_smul (volume (α := ℝ))
    (inv_ne_zero (one_pos.trans (one_lt_cast_prime 𝔭.p)).ne')
  refine .of_tendsto h (bounded <| le ·) (bounded le') ?_
  filter_upwards [lim, scaling.ae lim] with μ lim lim' k
  simp only [orbitExtension_apply, div_eq_inv_mul]
  split_ifs
  · exact lim k
  · exact lim' (φ k)

end SplittingHoms

end FiltrationCone

