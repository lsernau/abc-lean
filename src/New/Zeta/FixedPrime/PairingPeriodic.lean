import New.Zeta.FixedPrime.Orbits

/-!
# Profiles on one period: monotonicity and periodicity of the local pairing

This file treats profiles `a` that live on `n` digits of one period `(t, p t]`, and shows when the
local pairing `β(y, ζ a V)` at a prime over `p` depends only on `V` modulo `p ^ n`. Notation as in
`FixedPrime.Main`; `β` is `𝔭.pairing`, `x ∼ x'` means `β(·, x) = β(·, x')`, and in the code `T` is a
random variable on finitely many sites. In all results on `β` there is a Frobenius
permutation of the sheets `Φ` (`IsFrobenius`). In the results on `β(y, ζ a V)` below, `V` is uniform
modulo `p ^ n`; in the inequalities `y` is centered and depends on finitely many sites. Such a
profile is a sum of weights `γ` on the lowest digits, and each term is *central* over those with
fewer digits (`IsCentral`, by `Orbits`): it adds to `β` like a vector. So centered points of
independent variables do not see the profile (`pairing_coneAdd_digitPoint_eq`), and `β` grows when
it is raised (`pairing_mono`).

Let the weights `a j` be at most `(n - j) μ` (`stairs`), and let `(V, Y)` be uniform modulo `p ^ n`.
The *shear* (`samePairing_shear`, proved in `Lift.FullNorm.Shear`) says
`ζ a (V - p Y) ∔ ζ b Y ∼ ζ a V ∔ ζ b Y` for `b j = min (a j) ((n - 1 - j) μ)`, one step down the
stairs; so each step multiplies the modulus by `p`.
Main result (`samePairing_add_smul`): `ζ a V ∼ ζ a (V + p ^ n T)`. On the least residue of `V` the
constant weight `s` gives the point `s F`, `F = 𝓘(V mod p ^ n)`. Two consequences are applied at a
large prime `Q`.

* `⟪y, ζ b V⟫ ≤ β(y, s F)` for `b = R μ ≤ s` on `n - R` digits
  (`inner_digitPoint_le_pairing_info`, for `HeightUpperBound.MainTerm`).
* `(n - r) ∑ ∫ a dμ ≤ β(ζ a V, s F)` for `a` on `r` digits and `s` large
  (`mul_lebesgueWeight_le_pairing_info`, for `HeightLowerBound.Main`).
-/

open Function Set Discrete CatZeroCone NumberField ModP DigitProfile Module LatticeBox
  MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone.SplittingHoms

open IsDedekindDomain.HeightOneSpectrum

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Λ κ : Type} [CommRing Λ]
  [Fintype κ] {Φ : SplittingHoms L Λ κ}
  {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 L)}
  {n r : ℕ} {s : ℝ≥0} {t : ℝ}
  {a b : κ → DigitProfile} {V : SampleSpace → Λ} {φ : Equiv.Perm κ} (ht : 0 < t)
include ht

local notation:max "ζ " a:max V:max => X.digitPoint a (Φ ∘ V)

/-- The local pairing at the prime `𝔭` (`HeightOneSpectrum.pairing`). -/
local notation "β(" y ", " x ")" => 𝔭.pairing.pair y x

/-- The two points have the same local pairing with every point. -/
local infix:50 " ∼ " => 𝔭.pairing.SamePairing

/-- The weight one on `n` digits over the period `(t, p t]`. -/
local notation "𝛉" n:max => fun _ : κ => window n t (𝔭.p * t)

namespace IsFrobenius

/-! From here on there is a Frobenius permutation `φ` of the sheets (`h`). -/

variable (h : Φ.IsFrobenius 𝔭 φ)
include h

/-- **Independent points do not see a profile on one period.** Let the weights `b j μ` vanish unless
`j < n` and `μ ∈ (t, p t]`. Let the centered `x`, `y` depend only on a variable `Z` that is
independent of the uniform class of `W` modulo `p ^ n`. Then adding `ζ b W` to `x` changes no local
pairing with `y`; this serves to add or remove an auxiliary variable. The picture is a tensor
product `E ⊗ E'`, with `x`, `y` made from subspaces `S ⊗ E'` (the variable `Z`) and `ζ b W` from
subspaces `E ⊗ S'` (the variable `W`): these meet in `S ⊗ S'`, also after reduction. -/
theorem pairing_coneAdd_digitPoint_eq (inside : ∀ k, (b k).IsSupportedIn (window n t (𝔭.p * t)))
    {B : X → X → ℝ} (hB : 𝔭.IsLocalPairing B) {W α} {Z : SampleSpace → α} {x y} [IsCentered x]
    [IsCentered y] (hW : UniformMod (𝔭.p ^ n) W Z) (hx : DependsOnVar x Z)
    (hy : DependsOnVar y Z) : B y (x ∔ ζ b W) = B y x := by
  induction n generalizing b with
  | zero => simp [eq_zero_of_isSupportedIn inside, digitPoint_zero]
  | succ n ih =>
    -- The weight `γ` of the last digit, put on all digits, is central over the rest `c`.
    obtain ⟨c, γ, lower, rfl⟩ := exists_eq_add_smul_window inside
    have central : Φ.IsCentral X 𝔭 (n + 1) (window (n + 1) t (𝔭.p * t)) (γ • 𝛉 (n + 1)) := by
      convert h.isCentral_smul_periodStack ht (n + 1) (n + 1) γ using 1 <;> ext <;>
        simp +contextual [periodStack_self, orbitExtension_apply, window_apply]
    calc B y (x ∔ ζ (c + γ • 𝛉 (n + 1)) W) = B y (x ∔ ζ c W) :=
          central.pairing_add_eq hW hB hx hy (fun k => (inside k).of_le (by simp))
      _ = B y x := ih lower (hW.pow_mono n.le_succ)

/-- **Cancellation.** Let `b` live on `n` digits over a period, let the centered `x`, `x'` depend
only on `Z`, and let each of `W`, `W'` be uniform modulo `p ^ n` given `Z`. If `x ∔ ζ b W` and
`x' ∔ ζ b W'` have the same local pairings, so have `x` and `x'`. -/
theorem samePairing_of_coneAdd_digitPoint
    (inside : ∀ k, (b k).IsSupportedIn (window n t (𝔭.p * t)))
    {W W' α} {Z : SampleSpace → α} {x x'} [IsCentered x] [IsCentered x']
    (hW : UniformMod (𝔭.p ^ n) W Z) (hW' : UniformMod (𝔭.p ^ n) W' Z)
    (hx : DependsOnVar x Z) (hx' : DependsOnVar x' Z) (same : x ∔ ζ b W ∼ x' ∔ ζ b W') :
    x ∼ x' := by
  -- Points on `Z` do not see `b`. So each of `x`, `x'` pairs with the other as with itself.
  have equal {y} [IsCentered y] (hy : DependsOnVar y Z) : β(y, x) = β(y, x') := by
    rw [← h.pairing_coneAdd_digitPoint_eq ht inside 𝔭.isLocalPairing_pairing hW hx hy, same y,
      h.pairing_coneAdd_digitPoint_eq ht inside 𝔭.isLocalPairing_pairing hW' hx' hy]
  have full (y : X) : ‖y‖ ^ 2 ≤ β(y, y) := by grw [← 𝔭.pairing.inner_le_pairing, inner_self]
  exact 𝔭.pairing.samePairing_of_norm_sq_le ((full x).trans_eq (equal hx))
    ((full x').trans_eq (equal hx').symm)

/-- Let `b` live on `n` digits over a period, and let `W` be uniform modulo `p ^ n` given `V`. Then
the reduction of `ζ b W` is orthogonal to that of each digit point of `V`. -/
theorem inner_red_digitPoint_eq_zero (inside : ∀ k, (b k).IsSupportedIn (window n t (𝔭.p * t))) {W}
    (hW : UniformMod (𝔭.p ^ n) W V) : ⟪𝔭.red (ζ a V), 𝔭.red (ζ b W)⟫ = 0 := by
  simpa using h.pairing_coneAdd_digitPoint_eq ht inside 𝔭.isLocalPairing_inner_red hW (.zero _)
    dependsOnVar_digitPoint_comp

/-- **Monotonicity of the local pairing.** Let `b` live on `n` digits over `(t, p t]`, let `a ≥ b`
lie under a period sum `γ` of modulus `p ^ n`, and let `V` be uniform modulo `p ^ n`. Then
`β(y, ζ b V) ≤ β(y, ζ a V)` for all centered `y` that depend on finitely many sites of the sample
space. The tool is a change of variables: in `ζ e U ∔ ζ e' U'` with `e' ≤ e` under `γ` and the pair
`(U, U')` uniform modulo `p ^ n`, the smaller profile may be read on `U' + U` in place of `U'`
(`digitPoint_add_coneAdd`). -/
theorem pairing_mono (inside : ∀ k, (b k).IsSupportedIn (window n t (𝔭.p * t))) {γ}
    (fills : IsPeriodSum 𝔭.p n γ) (under : ∀ k, (a k).IsSupportedIn γ) (le : b ≤ a)
    (hV : UniformMod (𝔭.p ^ n) V) {y : X} [IsCentered y] (hy : IsFinitelySupported y) :
    β(y, ζ b V) ≤ β(y, ζ a V) := by
  -- Let `S` be independent of `V` and `y`, `W = V - S`, and `c ≥ a` a central profile. The pairing
  -- with `y` never falls along the chain
  --   `ζ b V`,
  --   `ζ a S ∔ ζ b V = ζ a S ∔ ζ b W` (a preserved pair; then `b ≤ a`),
  --   `ζ a S ∔ ζ (b + c) W = ζ a V ∔ ζ (b + c) W` (`c` is central; then `a ≤ b + c`),
  --   `ζ a V` (`V` and `y` are independent of `W`, so they see neither `c` nor `b`).
  obtain ⟨I, hI⟩ := id hy
  obtain ⟨S, hS, fresh⟩ :=
    (hV.dependsOnFinite.prodMk (dependsOnFinite_pattern I)).exists_uniformMod (𝔭.p ^ n) Φ.basis
  obtain ⟨s, a_le⟩ := exists_le_smul_of_isSupportedIn under
  set c := s • fun _ : κ => γ
  have central : Φ.IsCentral X 𝔭 _ γ c := fills.isCentral s
  have b_under (k) : (b k).IsSupportedIn γ := (under k).of_le (le k)
  have c_under := central.isSupportedIn
  have sum_under (k) : ((b + c) k).IsSupportedIn γ := (b_under k).add (c_under k)
  let W := V - S
  have V_given : UniformMod _ V S := hV.of_independent fresh.of_pair_left.symm
  have W_given : UniformMod _ W S := V_given.sub .rfl
  have kept : 𝔭.PreservesInner (ζ a S) (ζ b V) :=
    (h.inner_red_digitPoint_eq_zero ht inside V_given).trans_le
      (fills.inner_digitPoint_nonneg under hS
        (dependsOnVar_digitPoint_comp.isFinitelySupported hV.dependsOnFinite))
  have kept' : 𝔭.PreservesInner (ζ a S ∔ ζ b W) (ζ c W) :=
    central.preservesInner_coneAdd W_given dependsOnVar_digitPoint_comp b_under
  have hidden : UniformMod _ W (pair V (pattern I)) :=
    hS.sub_left (factorsThrough_pair_left ..)
  have on_V : DependsOnVar (ζ a V) (pair V (pattern I)) := dependsOnVar_digitPoint_comp.pair_left _
  calc β(y, ζ b V) ≤ β(y, ζ b V ∔ ζ a S) :=
        kept.symm.pairing_le_pairing_coneAdd (fills.inner_digitPoint_nonneg under hS hy)
    _ = β(y, ζ a S ∔ ζ b W) := by
        rw [coneAdd_comm (ζ a S), ← fills.digitPoint_add_coneAdd under le (hS.prodMk W_given .rfl),
          sub_add_cancel]
    _ ≤ β(y, ζ a S ∔ ζ b W ∔ ζ c W) :=
        kept'.pairing_le_pairing_coneAdd (fills.inner_digitPoint_nonneg c_under W_given hy)
    _ = β(y, ζ a V ∔ ζ (b + c) W) := by
        rw [← central.coneAdd_add W_given dependsOnVar_digitPoint_comp b_under,
          ← fills.digitPoint_add_coneAdd sum_under (a_le.trans (by simp))
            (hS.prodMk W_given .rfl).swap, add_sub_cancel]
    _ = β(y, ζ a V) := by
        rw [central.pairing_add_eq hidden 𝔭.isLocalPairing_pairing on_V (hI.pair_right V) b_under,
          h.pairing_coneAdd_digitPoint_eq ht inside 𝔭.isLocalPairing_pairing hidden on_V
            (hI.pair_right V)]

section Small

variable (small : a ≤ stairs 𝔭.p n t) (hV : UniformMod (𝔭.p ^ n) V)
include small hV

/-- **Periodicity.** Let the sheets have a Frobenius permutation. Let the weights `a j μ` be at most
`(n - j) μ` and vanish unless `μ ∈ (t, p t]` (`stairs`). For `V` uniform modulo `p ^ n` the local
pairings `β(y, ζ a V)` depend only on this residue: they do not change if `p ^ n T` is added to `V`,
for a random `T` that depends on finitely many sites. -/
theorem samePairing_add_smul {T} (hT : DependsOnFinite T) : ζ a V ∼ ζ a (V + 𝔭.p ^ n • T) := by
  induction n generalizing a V with
  | zero =>
    simp [eq_zero_of_isSupportedIn (isSupportedIn_of_le_stairs small), digitPoint_zero,
      BusemannPairing.SamePairing]
  | succ n periodic =>
  -- Let `b ≥ a - μ` lie one step lower, let `Y` be independent of `V`, `T`, and `Y' = Y + p ^ n T`.
  -- Then `G = V - p Y` is also `V' - p Y'`, so two shears and the hypothesis for `b` give
  -- `ζ a V ∔ ζ b Y ∼ ζ a G ∔ ζ b Y ∼ ζ a G ∔ ζ b Y' ∼ ζ a V' ∔ ζ b Y'`. Cancel the points of `b`.
  obtain ⟨b, lower, steps, gaps⟩ := exists_interlaced_le_stairs small
  have inside := isSupportedIn_of_le_stairs small
  have inside' := isSupportedIn_of_le_stairs lower
  set V' := V + 𝔭.p ^ (n + 1) • T
  obtain ⟨Y, hY, fresh⟩ := (hV.dependsOnFinite.prodMk hT).exists_uniformMod (𝔭.p ^ (n + 1)) Φ.basis
  let Y' := Y + 𝔭.p ^ n • T
  let G := V - 𝔭.p • Y
  have G_eq : V' - 𝔭.p • Y' = G := by
    simp only [V', Y', G, pow_succ]
    module
  have on_V := factorsThrough_pair_left V T
  have on_T := factorsThrough_pair_right V T
  have on_V' : V'.FactorsThrough (pair V T) := fun _ _ eq => by simp [V', on_V eq, on_T eq]
  have hY' : UniformMod _ Y' (pair V T) := hY.add (on_T.comp_left _)
  have shear : ζ a G ∔ ζ b Y ∼ ζ a V ∔ ζ b Y :=
    samePairing_shear ht inside steps gaps (hV.prodMk hY on_V)
  have shear' : ζ a G ∔ ζ b Y' ∼ ζ a V' ∔ ζ b Y' :=
    G_eq ▸ samePairing_shear ht inside steps gaps ((hV.add_smul_self hT).prodMk hY' on_V')
  have same : ζ b Y ∼ ζ b Y' := periodic lower (hY.unconditional.pow_mono n.le_succ)
  -- The point `ζ a G` may be added to both sides, as its pairings with them do not exceed the inner
  -- products: the pairings are at most zero, since `G` is uniform given `Y`.
  have hG : UniformMod _ G Y :=
    (hV.of_independent fresh.of_pair_left.symm).sub (.comp_left .rfl _)
  have nonpos : β(ζ a G, ζ b Y) ≤ 0 := by
    grw [𝔭.pairing_le_inner_red, inner_comm, h.inner_red_digitPoint_eq_zero ht inside hG]
  have nonneg {U} (hU : DependsOnFinite U) : 0 ≤ ⟪ζ a G, ζ b U⟫ :=
    (isPeriodSum_period 𝔭.prime_p ht _).inner_digitPoint_nonneg inside hG
      (dependsOnVar_digitPoint_comp.isFinitelySupported hU)
  have added : ζ b Y ∔ ζ a G ∼ ζ b Y' ∔ ζ a G :=
    same.coneAdd (nonpos.trans (nonneg hY.dependsOnFinite))
      (by grw [← same _, nonpos, nonneg hY'.dependsOnFinite])
  refine h.samePairing_of_coneAdd_digitPoint ht inside' (hY.pow_mono n.le_succ)
    (hY'.pow_mono n.le_succ) (dependsOnVar_digitPoint_comp.mono on_V)
    (dependsOnVar_digitPoint_comp.mono on_V') ?_
  calc ζ a V ∔ ζ b Y
    _ ∼ ζ a G ∔ ζ b Y := shear.symm
    _ ∼ ζ a G ∔ ζ b Y' := by simpa only [coneAdd_comm (ζ a G)] using added
    _ ∼ ζ a V' ∔ ζ b Y' := shear'

/-- Under the hypotheses of `samePairing_add_smul`, `V` may be replaced by the vector whose
coordinates in the basis of `Φ` are the least residues modulo `p ^ n` (`coordMod` takes
residues, `boxRep` lifts them). -/
theorem samePairing_boxRep :
    ζ a V ∼ ζ a (boxRep Φ.basis ∘ coordMod Φ.basis (𝔭.p ^ n) ∘ V) := fun y => by
  rw [h.samePairing_add_smul ht small (uniformMod_boxRep _ hV.uniform hV.independent)
    (hV.dependsOnFinite.comp (boxDiv Φ.basis _)) y, boxRep_add_smul_boxDiv_comp]

end Small

/-- **The local pairing with the residue class bounds the products with digits.** Let the profile
`b` give the weight `R min(μ, top)` to the `r` lowest digits over `(t, p t]`, where `R top ≤ s`. Put
`n = R + r`. Let `V` be uniform modulo `p ^ n`, and let `F` be the information point of the residue
`V mod p ^ n`, whose squared norm is the entropy (`info`). Then `⟪y, ζ b V⟫ ≤ β(y, s F)` for all `y`
that are centered (`IsCentered`) and depend on finitely many sites. The profile `b` lies below the
stairs `(n - j) μ`. -/
theorem inner_digitPoint_le_pairing_info {R : ℕ} {top : ℝ≥0}
    (hV : UniformMod (𝔭.p ^ (R + r)) V) (hs : R * top ≤ s) {y : X} [IsCentered y]
    (hy : IsFinitelySupported y) : ⟪y, ζ (((R : ℝ≥0) • Profile.ramp top) • 𝛉 r) V⟫ ≤
      β(y, s • info X (coordMod Φ.basis (𝔭.p ^ (R + r)) ∘ V)) := by
  -- Replace `V` by its remainder `A`, and raise the weights to the constant `s`.
  set n := R + r
  set b := ((R : ℝ≥0) • Profile.ramp top) • 𝛉 r
  let A := boxRep Φ.basis ∘ coordMod Φ.basis (𝔭.p ^ n) ∘ V
  have small : b ≤ stairs 𝔭.p n t := fun k => le_def.2 fun j μ => by
    -- On the digits `j < r` we have `R ≤ n - j`.
    by_cases mem : j < r ∧ μ ∈ Ioc t (𝔭.p * t)
    · simpa [b, window_apply, stairs_apply, mem, -mem_Ioc] using!
        mul_le_mul' (Nat.cast_le.2 (show R ≤ n - j by omega)) (min_le_left μ.toNNReal top)
    · simp [b, window_apply, mem, -mem_Ioc]
  have inside := isSupportedIn_of_le_stairs small
  have above : b ≤ s • 𝛉 n := fun k => (inside k).le_smul fun j μ =>
    mul_le_mul' (hs.trans' (mul_le_mul_right (min_le_right ..) _)) (window_le_one _ _ _ j μ)
  have fills := isPeriodSum_period 𝔭.prime_p ht n
  calc ⟪y, ζ b V⟫ ≤ β(y, ζ b V) := 𝔭.pairing.inner_le_pairing ..
    _ = β(y, ζ b A) := h.samePairing_boxRep ht small hV y
    _ ≤ β(y, ζ (s • 𝛉 n) A) := h.pairing_mono ht inside fills
        (fills.isSupportedIn_of_le le_rfl) above (uniformMod_boxRep _ hV.uniform hV.independent) hy
    _ = _ := by rw [digitPoint_smul, fills.digitPoint_eq_info hV.uniform]

/-- **A lower bound for the pairing with the residue class.** Let the weights `a j μ` vanish unless
`j < r ≤ n` and `μ ∈ (t, t']`, `t' ≤ p t`. Let `V` be uniform modulo `p ^ n`, `ζ a V` the point of
`X` that weighs the digits `j` of `V` by `a j`, and `F` the information point of `V mod p ^ n`
(`info`). For `s ≥ n t'` the local pairing `β(ζ a V, s F)` is at least `(n - r) ∑ ∫ a dμ`. With
`p = Q` this gives the term of `Q` in `index_inequality`. -/
theorem mul_lebesgueWeight_le_pairing_info (hV : UniformMod (𝔭.p ^ n) V) {t' : ℝ≥0}
    (inside : ∀ k, (a k).IsSupportedIn (window r t t'))
    (short : t' ≤ 𝔭.p * t) (hr : r ≤ n) (hs : n * t' ≤ s) :
    (n - r) * ∑ k, lebesgueWeight (a k) ≤
      β(ζ a V, s • info X (coordMod Φ.basis (𝔭.p ^ n) ∘ V)) := by
  -- Write `n = R + r`. Test with the profile `b = R e`, where `e` is `μ` on the support of `a`.
  obtain ⟨R, rfl⟩ := Nat.exists_eq_add_of_le' hr
  let e := Profile.ramp t' • 𝛉 r
  let b := ((R : ℝ≥0) • Profile.ramp t') • 𝛉 r
  have value (k j μ) (ne : a k j μ ≠ 0) : (e k j μ : ℝ) = μ := by
    -- The window is one there, and the ramp equals `μ` as `μ ≤ t'`.
    have one : window r t (𝔭.p * t) j μ = 1 :=
      (inside k).mono le_rfl le_rfl short ne
    simpa [e, one] using (inside k).ramp_eq ht j μ ne
  calc _ = R * profileInner a e := by
        simp [profileInner, fun k => logInner_eq_lebesgueWeight (value k)]
    _ = profileInner a b := by simp [b, e, profileInner_smul_right]
    _ = ⟪ζ a V, ζ b V⟫ := ((isPeriodSum_period 𝔭.prime_p ht _).inner_digitPoint_eq_profileInner
        (fun k => (inside k).mono hr le_rfl short)
        (fun _ => isSupportedIn_smul_window hr _) hV).symm
    _ ≤ _ := h.inner_digitPoint_le_pairing_info ht hV (by grw [← hs, ← R.le_add_right r])
        (dependsOnVar_digitPoint_comp.isFinitelySupported hV.dependsOnFinite)

end IsFrobenius

end FiltrationCone.SplittingHoms
