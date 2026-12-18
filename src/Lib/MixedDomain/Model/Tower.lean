import Lib.Hermitian.Model.TowerProduct
import Lib.Theta.Estimates.MonomialNulls
import Lib.MixedDomain.Model.FibreMarking
import Lib.MixedDomain.Reduction.WeaklySpecial
import Lib.MixedDomain.Analytic.Holomorphic
import Lib.MixedDomain.Slice.Basic
import Lib.Hermitian.Adele.Marking
import Lib.Optimal.Special

/-!
# Theta towers: projective embeddings of mixed Shimura varieties

This file embeds a connected mixed Shimura variety in projective space by theta functions. The mixed
domain has points `(y, v, s)`, with `y` in a hermitian domain (the pure point), `v ∈ V_ℝ` and
`s ∈ W_ℂ`. A theta tower (`ThetaTower`) consists of theta coordinates on the fibres and a compatible
model of the pure Shimura variety with the Galois action on its congruence covers. The theta
coordinates come in blocks called kinds: the kind `none` embeds the abelian fibre, and the kind
`some k` adds the `k`-th toric coordinate.

The products `θ` of theta coordinates and coordinates of the pure model separate exactly the orbits
of an arithmetic group `Γ` (`proportional_iff`). The map to projective space is semiproper off a
boundary cut out by monomials (`isBoundary`) and is an immersion (`isLocalEmbedding`), so the domain
covers its image (`isUniformization`). Each property follows from the same property of the pure
model and of the theta functions on a fibre. `Lib.MixedDomain.Model.QuasiProjective` deduces that
the image is quasi-projective.

Reference: Pink, *Arithmetical compactification of mixed Shimura varieties*, 1990, 3.3, 9.24, as
cited in Gao, *Mixed Ax–Schanuel for the universal abelian varieties*, arXiv 1806.01408, §2.4;
Lefschetz's theorem.
-/

open Matrix MvPolynomial Set Topology
open scoped Pointwise

noncomputable section

namespace PolarizedMixedDatum

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (M : PolarizedMixedDatum n α β)

/-- A model of the pure Shimura variety with the Galois action on its congruence covers, compatible
with the principally polarised tori `τ y` of the datum: Galois conjugation and the arithmetic group
of the model lift to the tori, and these degenerate only at the cusps. The universal abelian variety
over Siegel space is an example. -/
structure ThetaTower where
  /-- The model of the pure Shimura variety, with the Galois action on its congruence covers. -/
  pureTower : M.pure.CongruenceTower
  /-- If an automorphism `σ` of `ℂ` takes `y` to `y'` in the pure tower, it takes the theta values
  at torsion points over `y` to those over `y'`, along a profinite matrix `g` (a marking). -/
  exists_isMarking {σ y y' u} : pureTower.Marking σ y y' u → ∃ g, M.IsMarking σ y y' g
  /-- The level is a multiple of `32`, so that the theta functions of level four are invariant. -/
  dvd_level : 2 * 4 ^ 2 ∣ pureTower.M.val
  /-- Each element of the pure arithmetic group lifts to an automorphism that acts on `V_ℤ` by a
  matrix congruent to `1` modulo the level `pureTower.M`. -/
  exists_aut : ∀ γ ∈ pureTower.Γ,
    ∃ a : M.Aut, a.γ = γ ∧ a.g.1.map ((↑) : ℤ → ZMod pureTower.M) = 1
  /-- The theta nulls are monomials in the coordinates of the pure point, and the tori degenerate
  only at the cusps. -/
  hasMonomialNulls : SiegelSpace.HasMonomialNulls M.τ pureTower.θ pureTower.boundary

namespace ThetaTower

variable {M} (𝒯 : M.ThetaTower)

/-- The arithmetic group of the mixed Shimura variety: the automorphisms whose action on `𝔢` lies in
the arithmetic group of the pure model and whose action on `V_ℤ` is `1` modulo the level of that
model. -/
def Γ : Subgroup M.Aut :=
  𝒯.pureTower.Γ.comap (.mk' Aut.γ Aut.γ_mul) ⊓
    (symplecticGroup.congruenceSubgroup α 𝒯.pureTower.M).comap (.mk' Aut.g Aut.g_mul)

/-- The homogeneous coordinates of the mixed Shimura variety: the products of a theta coordinate and
a coordinate of the pure model (the Segre product). -/
def θ (p : M.Point) (c : (Option β × ThetaChar α 4) × 𝒯.pureTower.κ) : ℂ :=
  M.thetaCoord p c.1 * 𝒯.pureTower.θ p.y c.2

variable {𝒯} {p q p' : M.Point} {a : M.Aut} {σ : ℂ ≃+* ℂ} {y y' : Fin n → ℝ}

/-! ### The group -/

/-- The matrix by which an element of `Γ` acts on `𝔢` lies in the pure arithmetic group. -/
theorem γ_mem_pure (ha : a ∈ 𝒯.Γ) : a.γ ∈ 𝒯.pureTower.Γ := ha.left

theorem intTranslation_mem_Γ (l : α ⊕ α → ℤ) (m : β → ℤ) : M.intTranslation l m ∈ 𝒯.Γ :=
  𝒯.Γ.one_mem

/-- The matrices of an element of the arithmetic group of a theta tower on `𝔢` and on `V` are `1`
modulo every divisor `L` of the level. -/
theorem map_γ_eq_one_and_map_g_eq_one {L : ℕ} (ha : a ∈ 𝒯.Γ) (dvd : L ∣ 𝒯.pureTower.M) :
    a.γ.1.1.map ((↑) : ℤ → ZMod L) = 1 ∧ a.g.1.map ((↑) : ℤ → ZMod L) = 1 :=
  have ⟨hγ, level⟩ := ha
  ⟨map_intCast_eq_one_of_dvd dvd (𝒯.pureTower.le_congruenceSubgroup_M hγ),
    map_intCast_eq_one_of_dvd dvd level⟩

/-- Every element of the pure arithmetic group has a lift to `Γ`. -/
theorem exists_mem_Γ {γ} (hγ : γ ∈ 𝒯.pureTower.Γ) : ∃ a ∈ 𝒯.Γ, a.γ = γ := by
  obtain ⟨a, rfl, level⟩ := 𝒯.exists_aut γ hγ
  exact ⟨a, ⟨hγ, level⟩, rfl⟩

/-- For every element `γ` of the pure arithmetic group, some element of `Γ` moves `p` to a point
`(γ y, v, s)` with `‖v‖ ≤ 2` and `|Re s_k| ≤ 1` for all `k`. -/
theorem exists_smul_mem_box {γ} (hγ : γ ∈ 𝒯.pureTower.Γ) (p : M.Point) :
    ∃ a ∈ 𝒯.Γ, (a • p).y = γ • p.y ∧ ‖(a • p).v‖ ≤ 2 ∧
      ∀ k, |((a • p).s k).re| ≤ 1 := by
  obtain ⟨a, ha, rfl⟩ := exists_mem_Γ hγ
  obtain ⟨l, m, box⟩ := exists_intTranslation_smul_mem_box (a • p)
  exact ⟨_, mul_mem (intTranslation_mem_Γ l m) ha, by rwa [mul_smul]⟩

/-- If the pure point of `p` has a translate in the Siegel set with parameter `b ≥ 2`, then `p` has
a translate by `Γ` over this Siegel set with `‖v‖ ≤ b` and `|Re s_k| ≤ b` for all `k`. -/
theorem exists_smul_mem_reducedSet {b : ℕ} (two_le : 2 ≤ b)
    (pure : ∃ γ ∈ 𝒯.pureTower.Γ, γ • p.y ∈ M.pure.siegelSet 1 b) :
    ∃ a ∈ 𝒯.Γ, a • p ∈ M.reducedSet b := by
  obtain ⟨γ, hγ, mem⟩ := pure
  obtain ⟨a, ha, y_eq, v_le, re_le⟩ := exists_smul_mem_box hγ p
  exact ⟨a, ha, by rwa [y_eq], v_le.trans (mod_cast two_le),
    fun k ↦ (re_le k).trans (mod_cast one_le_two.trans two_le)⟩

/-- **Mahler's criterion for the mixed domain.** Let the dimension `n` of `𝔢` be at most `σ.dim r`,
and let `p = (y, v, s)` be a point such that `y` has a translate in the Siegel set of size `σ r`.
Let nonzero integral vectors have squared Hodge norm at least `1 / σ r` at `y`, and let `Im s` have
norm at most `σ r`. Then `p` has a translate of norm at most `σ (r + 20)`. -/
theorem exists_norm_smul_le_of_isThick {σ : GrowthScale} {r} (dim_le : n ≤ σ.dim r)
    (reduced : ∃ γ ∈ 𝒯.pureTower.Γ, γ • p.y ∈ M.pure.siegelSet 1 (σ r))
    (thick : M.pure.IsThick (σ r) p.y) (im_le : ‖Complex.im ∘ p.s‖ ≤ σ r) :
    ∃ a ∈ 𝒯.Γ, ‖a • p‖ ≤ σ (r + 20) := by
  -- Take a translate over the Siegel set with bounded `v` and `Re s`. It has the `Im s` and the
  -- thickness of `p`, and a thick point of the pure Siegel set is bounded.
  obtain ⟨a, ha, pure, v_le, re_le⟩ := exists_smul_mem_reducedSet (σ.two_le r) reduced
  have y_mem : (a • p).y ∈ M.pure.domainNormLE (σ (r + 20)) :=
    (thick.act_of_mem_aut a.γ).mem_domainNormLE_of_mem_siegelSet_one pure dim_le
  have s_le : ‖(a • p).s‖ ≤ σ r + σ r := by
    grw [Point.norm_s_le (by positivity) re_le, a.im_s_smul, im_le]
  exact ⟨a, ha, Point.norm_le_iff.2 ⟨y_mem.2, v_le.trans (by small), s_le.trans (by small)⟩⟩

open SiegelSpace in
/-- The symplectic matrix by which an automorphism `a` acts on `V` carries the period matrix at
`p.y` to that at `(a • p).y`. -/
theorem _root_.PolarizedMixedDatum.Aut.τ_smul (a : M.Aut) (hp : p ∈ M.domain) :
    M.τ (a • p).y = a.g • M.τ p.y := by
  refine eq_smul_of_isComplexTorusHom ?_
  rw [IsComplexTorusHom, M.complexStructure_eq hp,
    M.complexStructure_eq ((a.smul_mem_domain_iff p).2 hp)]
  simp [a.map_mul_rep]

/-- An element of `Γ` that fixes the pure point of a point of the domain acts trivially on `𝔢` and
on `V`, so it is a translation. -/
theorem γ_eq_one_of_y_smul_eq (ha : a ∈ 𝒯.Γ) (hp : p ∈ M.domain) (fixed : (a • p).y = p.y) :
    a.γ = 1 ∧ a.g = 1 := by
  -- Both linear parts are integral isometries of Hodge forms, of level four.
  obtain ⟨hγ, level⟩ := map_γ_eq_one_and_map_g_eq_one ha 𝒯.pureTower.four_dvd
  have γ_one : a.γ = 1 := HermitianDatum.eq_one_of_act_eq (Nat.le_succ 3) hγ hp fixed
  have isometry : (M.fibreHodgeForm p.y).gramCols a.g.1 = M.fibreHodgeForm p.y := by
    simpa [γ_one] using! a.fibreHodgeForm_equivariant p.y
  exact ⟨γ_one, Subtype.ext
    ((posDef_fibreHodgeForm hp).eq_one_of_isometry_of_map_eq_one (Nat.le_succ 3) level isometry)⟩

/-- The group `Γ` acts freely on the domain. -/
theorem eq_one_of_smul_eq (ha : a ∈ 𝒯.Γ) (hp : p ∈ M.domain) (fixed : a • p = p) : a = 1 := by
  obtain ⟨γ_eq, g_eq⟩ := γ_eq_one_of_y_smul_eq ha hp (congrArg Point.y fixed)
  have l_eq : a.l = 0 := by simpa [g_eq, funext_iff] using congrArg Point.v fixed
  have m_eq : a.m = 0 := by simpa [l_eq, funext_iff] using congrArg Point.s fixed
  exact Aut.ext γ_eq g_eq l_eq m_eq

/-! ### The coordinates -/

theorem coord_ne_zero : M.thetaCoord p ≠ 0 := by
  obtain ⟨c, hc⟩ := M.exists_coord_ne_zero p none
  exact Function.ne_iff.mpr ⟨(none, c), hc⟩

theorem isHolomorphic_θ (c) : M.IsHolomorphic (𝒯.θ · c) :=
  (M.isHolomorphic_coord c.1).mul (isHolomorphic_comp_y (𝒯.pureTower.isHolomorphic c.2))

theorem isHolomorphic_eval (F) : M.IsHolomorphic fun p => eval (𝒯.θ p) F :=
  ChartedSet.isHolomorphic_eval isHolomorphic_θ F

theorem θ_ne_zero (hp : p ∈ M.domain) : 𝒯.θ p ≠ 0 :=
  segreProduct_ne_zero.mpr ⟨coord_ne_zero, 𝒯.pureTower.ne_zero p.y hp⟩

/-- At every point of the domain some coordinate `θ` of the kind `none` is nonzero. -/
theorem exists_θ_none_ne_zero (hp : p ∈ M.domain) : ∃ c i, 𝒯.θ p ((none, c), i) ≠ 0 :=
  have ⟨c, hc⟩ := M.exists_coord_ne_zero p none
  have ⟨i, hi⟩ := Function.ne_iff.1 (𝒯.pureTower.ne_zero p.y hp)
  ⟨c, i, mul_ne_zero hc hi⟩

/-- An automorphism `σ` of `ℂ` carries the image of `p` under `θ` to that of `p'` if and only if it
does so both for the unitary theta coordinates and for the coordinates of the pure model. -/
theorem proportional_comp_θ_iff (hp : p ∈ M.domain) :
    Proportional (σ ∘ 𝒯.θ p) (𝒯.θ p') ↔
      Proportional (σ ∘ M.unitaryCoord p) (M.unitaryCoord p') ∧
        Proportional (σ ∘ 𝒯.pureTower.θ p.y) (𝒯.pureTower.θ p'.y) := by
  rw [← proportional_comp_coord_iff,
    ← proportional_segreProduct_iff (by simpa [Function.ne_iff] using coord_ne_zero)
      (by simpa [Function.ne_iff] using 𝒯.pureTower.ne_zero p.y hp), ← comp_segreProduct]
  rfl

/-- The unitary theta coordinates are invariant under `Γ`, up to a common factor. -/
theorem proportional_unitaryCoord_smul (ha : a ∈ 𝒯.Γ) (hp : p ∈ M.domain) :
    Proportional (M.unitaryCoord p) (M.unitaryCoord (a • p)) := by
  -- `a` is an integral translation times its linear part. The linear part is a symplectic matrix
  -- congruent to `1` modulo `32`, so it scales all theta functions by one multiplier.
  have congruence : a.g ∈ symplecticGroup.congruenceSubgroup α (2 * 4 ^ 2) :=
    (map_γ_eq_one_and_map_g_eq_one ha 𝒯.dvd_level).2
  let τ := M.τ p.y
  let κ := τ.thetaMultiplier a.g
  have theta (x) : τ.unitaryThetaVector 4 x =
      κ • (a.g • τ).unitaryThetaVector 4 (a.g.1.map (↑) *ᵥ x) :=
    τ.unitaryThetaVector_smul (congruenceSubgroup_le_thetaNullStabilizer congruence) x
  -- The linear part moves the period matrix and the points of the torus by `a.g`, and it fixes `s`.
  let q := a.linearPart • p
  have τ_eq : M.τ q.y = a.g • τ := a.linearPart.τ_smul hp
  have moved (o) : M.torusPoint o q = a.g.1.map (↑) *ᵥ M.torusPoint o p := by
    simp [q, torusPoint_apply, Aut.linearPart, ← map_mul_intCast, (a.commute_ε o).eq]
  have s_eq : q.s = p.s := by simp [q, Aut.linearPart, Function.comp_def, ← Pi.zero_def]
  have linear : M.unitaryCoord p = κ • M.unitaryCoord q := by
    ext ⟨o, c⟩
    rw [Pi.smul_apply, unitaryCoord, unitaryCoord, τ_eq, moved, s_eq, theta]
    simp [mul_left_comm κ]
  -- The translation multiplies the unitary coordinates by an exponential.
  rw [a.eq_intTranslation_mul_linearPart, mul_smul]
  exact (Proportional.symm ⟨κ, τ.thetaMultiplier_ne_zero a.g, linear⟩).trans
    ⟨_, Complex.exp_ne_zero _, M.unitaryCoord_intTranslation_smul ..⟩

/-- The map `θ` to projective space is invariant under `Γ`. -/
theorem proportional_θ_smul (ha : a ∈ 𝒯.Γ) (hp : p ∈ M.domain) :
    Proportional (𝒯.θ p) (𝒯.θ (a • p)) := by
  have pure : Proportional (𝒯.pureTower.θ p.y) (𝒯.pureTower.θ (a • p).y) :=
    (𝒯.pureTower.proportional_iff _ hp _ ((a.smul_mem_domain_iff p).mpr hp)).mpr
      ⟨a.γ, γ_mem_pure ha, rfl⟩
  exact (proportional_comp_θ_iff (σ := .refl ℂ) hp).2 ⟨proportional_unitaryCoord_smul ha hp, pure⟩

/-- **Separation.** Two points of the domain have the same image in projective space if and only if
they lie in one orbit of `Γ`. -/
theorem proportional_iff (hp : p ∈ M.domain) (hq : q ∈ M.domain) :
    Proportional (𝒯.θ p) (𝒯.θ q) ↔ ∃ a ∈ 𝒯.Γ, q = a • p := by
  refine ⟨fun proportional => ?_, fun ⟨a, ha, q_eq⟩ => q_eq ▸ proportional_θ_smul ha hp⟩
  -- The pure model gives an element `a` that moves `p` to the fibre of `q`; separate there.
  obtain ⟨fibre, base⟩ := (proportional_comp_θ_iff (σ := .refl ℂ) hp).1 proportional
  obtain ⟨_, hγ, y_eq⟩ := (𝒯.pureTower.proportional_iff p.y hp q.y hq).1 base
  obtain ⟨a, ha, rfl⟩ := exists_mem_Γ hγ
  obtain ⟨l, m, q_eq⟩ := M.exists_eq_intTranslation_smul (p := a • p) y_eq
    ((proportional_unitaryCoord_smul ha hp).symm.trans fibre)
  exact ⟨_, mul_mem (intTranslation_mem_Γ l m) ha, by rw [mul_smul, q_eq]⟩

/-- **Local embedding.** The coordinates `θ` embed the domain locally in projective space. -/
theorem isLocalEmbedding : ChartedSet.IsLocalEmbedding M.domain Point.coord 𝒯.θ where
  isHolomorphic := isHolomorphic_θ
  ne_zero _ := θ_ne_zero
  immersion {_ _ _ f _ z v} hf hz stationary := by
    -- The Segre map is an immersion, so both factors of `θ ∘ f` are stationary in projective space.
    let F := M.thetaCoord ∘ f
    let F' := 𝒯.pureTower.θ ∘ Point.y ∘ f
    have hF : DifferentiableAt ℂ F z := differentiableAt_pi.2 fun c =>
      ((M.isHolomorphic_coord c).analyticOnNhd_comp hf z hz).differentiableAt
    have hF' : DifferentiableAt ℂ F' z :=
      (hf.pure.analyticOnNhd_pi 𝒯.pureTower.isLocalEmbedding.isHolomorphic z hz).differentiableAt
    have F'_ne : F' z ≠ 0 := 𝒯.pureTower.ne_zero _ (hf.mapsTo hz)
    obtain ⟨fibre, base⟩ : fderiv ℂ F z v ∈ ℂ ∙ F z ∧ fderiv ℂ F' z v ∈ ℂ ∙ F' z :=
      fderiv_mem_span_of_segreProduct hF hF' coord_ne_zero F'_ne stationary
    -- So the pure point does not move: the velocity of `f` is vertical.
    have df : HasFDerivAt f (fderiv ℝ f z) z :=
      (hf.analyticOnNhd z hz).differentiableAt.hasFDerivAt
    have pure_still : fderiv ℝ (Point.y ∘ f) z v = 0 :=
      𝒯.pureTower.isLocalEmbedding.immersion hf.pure hz base
    have vertical : (fderiv ℝ f z v).y = 0 :=
      (Point.y.toLinearMap.fderiv_comp_apply (hf.analyticOnNhd z hz) v).symm.trans pure_still
    -- By the chain rule the theta coordinates are stationary along it, so it vanishes.
    obtain ⟨L, hL⟩ : DifferentiableWithinAt ℝ M.thetaCoord M.domain (f z) :=
      differentiableWithinAt_pi.2 fun c =>
        (M.isHolomorphic_coord c).differentiableOn _ (hf.mapsTo hz)
    have dF : HasFDerivAt F (L ∘L fderiv ℝ f z) z :=
      hL.comp_hasFDerivAt z df (hf.eventually_mem z hz)
    have chain_rule : L (fderiv ℝ f z v) = fderiv ℂ F z v :=
      DFunLike.congr_fun (dF.unique (hF.hasFDerivAt.restrictScalars ℝ)) v
    exact M.eq_zero_of_fderiv_coord_mem_span (hf.mapsTo hz) hL vertical (by rwa [chain_rule])

/-- Each element of the arithmetic group `Γ` acts continuously on the mixed domain. -/
instance : ContinuousConstSMul 𝒯.Γ M.domain :=
  ⟨fun a => (a.1.continuous_const_smul.comp continuous_subtype_val).subtype_mk _⟩

@[simp] theorem coe_smul (a : 𝒯.Γ) (p : M.domain) : (a • p).1 = a.1 • p.1 := rfl

/-! ### Points far from the boundary -/

variable {R : ℝ}

open Real in
/-- A lower bound for a large theta coordinate at `p = (y, v, s)`, which matches the upper bound
`norm_thetaCoord_le_exp_mul`. Let `y` be far from the cusps: the variables of some boundary monomial
are at least `exp (-R)` times the largest coordinate of `y`. Let the theta coordinate `c` be at
least `exp (-R)` times the largest one. Then for each kind `o` its modulus is at least
`exp (-R - 2 g (R + 2))` times `exp (Re logFactor p - 2 π Im χ_o s) max |θ|`. Here `g` is the
dimension of the tori, `max |θ|` (`thetaMax`) bounds the unitary theta functions on the torus of
`y`, and `χ_o s` is `0` or minus a coordinate of `s` (`character`). -/
theorem exp_mul_thetaMax_le
    (far : IsFarFromZeroLocus 𝒯.pureTower.boundary (𝒯.pureTower.θ p.y) R) {c}
    (chart : InChart (M.thetaCoord p) c (Metric.closedBall 0 R.exp)) (o) :
    exp ((M.logFactor p).re + 2 * π * -(character ℂ o p.s).im) * (M.τ p.y).thetaMax ≤
      exp (R + 2 * Fintype.card α * (R + 2)) * ‖M.thetaCoord p c‖ := by
  -- A ratio of two theta nulls is a product of `g` affine coordinates, each at most `exp R`.
  set g := Fintype.card α
  have prod_mem (t : α → ℂ) (le : ∀ l, t l ∈ Metric.closedBall 0 R.exp) :
      ∏ l, t l ∈ Metric.closedBall 0 (g * R).exp := by
    simp only [mem_closedBall_zero_iff] at le ⊢
    grw [norm_prod, le, Finset.prod_const, exp_nat_mul, Finset.card_univ]
  -- Each class modulo two has a large theta null. So the vector `ϑ` of the theta functions at the
  -- point of kind `o` is not much smaller than `max |θ|`.
  have nulls : IsFarFromZeroLocus (cuspSupports α 4) ((M.τ p.y).thetaNull 4) (g * R) :=
    exists_mem_cuspSupports_iff.2 <| by
      simpa only [InChart, SiegelSpace.thetaNull_raiseLevel _ dvd_rfl] using
        𝒯.hasMonomialNulls.exists_inChart far prod_mem
  let ϑ := (M.τ p.y).unitaryThetaVector 4 (M.torusPoint o p)
  set Y := 2 * g * (R + 2)
  have large : (M.τ p.y).thetaMax ≤ exp Y * ‖ϑ‖ := by
    have exponent_le : 4 * (g + g * R / 3) ≤ Y := by
      linarith [mul_nonneg g.cast_nonneg chart.nonneg]
    grw [SiegelSpace.thetaMax_le_of_isFarFromZeroLocus dvd_rfl nulls, exponent_le]
  -- The coordinates of kind `o` form the vector `exp (logFactor) exp (2 π i χ_o s) ϑ`.
  set ℓ := (M.logFactor p).re + 2 * π * -(character ℂ o p.s).im
  have kind : exp ℓ * ‖ϑ‖ ≤ ‖M.thetaCoord p‖ := by
    have le : ‖(M.logFactor p).exp • (2 * π * .I * character ℂ o p.s).exp • ϑ‖ ≤ ‖M.thetaCoord p‖ :=
      pi_norm_comp_le (M.thetaCoord p) (o, ·)
    simpa [ℓ, norm_smul, Complex.norm_exp, exp_add, mul_assoc] using le
  -- The coordinate `c` is at least `exp (-R)` times the largest.
  calc _ ≤ exp Y * (exp ℓ * ‖ϑ‖) := by grw [large, mul_left_comm]
    _ ≤ exp Y * (exp R * ‖M.thetaCoord p c‖) := by grw [kind, (inChart_closedBall.1 chart).2]
    _ = _ := by rw [← mul_assoc, ← exp_add, add_comm]

variable (α β) in
/-- The sets of theta coordinates that contain a coordinate from every block. A theta coordinate has
an index `(o, c)`, where `c` is a characteristic of level four and `o`, called its *kind*, names the
block: the block `none` embeds the abelian fibre, and for each index `k : β` of a basis of `W` the
block `some k` adds the `k`-th toric coordinate. The monomials with these supports vanish
simultaneously exactly where a whole block vanishes; this defines the part of the boundary that lies
along the fibres. -/
def kindSupports : Set (Finset (Option β × ThetaChar α 4)) := {A | ∀ o, ∃ c, (o, c) ∈ A}

variable (𝒯) in
/-- The supports of the monomials that cut out the boundary, where a whole block of theta
coordinates vanishes (`kindSupports`) or the point of the hermitian domain goes to a cusp. -/
def boundary : Set (Finset ((Option β × ThetaChar α 4) × 𝒯.pureTower.κ)) :=
  image2 (· ×ˢ ·) (kindSupports α β) 𝒯.pureTower.boundary

variable (𝒯) in
/-- All coordinates of `p` in some boundary monomial are at least `exp (-R)` times the largest
coordinate; roughly, `p` has distance at least `exp (-R)` from the boundary. -/
abbrev IsFarFromBoundary (p : M.Point) (R : ℝ) : Prop := IsFarFromZeroLocus 𝒯.boundary (𝒯.θ p) R

/-- If the vector `x` has a nonzero coordinate of every kind, then some boundary monomial does not
vanish at its Segre product with the coordinates of a point of the pure domain. -/
theorem isOffZeroLocus_segreProduct (hy : y ∈ M.pure.domain) {x : Option β × ThetaChar α 4 → ℂ}
    (ne : ∀ o, ∃ c, x (o, c) ≠ 0) :
    IsOffZeroLocus 𝒯.boundary (segreProduct x (𝒯.pureTower.θ y)) := by
  classical
  have kinds : IsOffZeroLocus (kindSupports α β) x :=
    ⟨.filter (x · ≠ 0) .univ, by simpa [kindSupports]⟩
  exact kinds.segreProduct (𝒯.pureTower.isBoundary.isOffZeroLocus y hy)

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem nonempty_of_mem_kindSupports : ∀ A ∈ kindSupports α β, A.Nonempty := fun _ hA =>
  (hA none).elim fun _ mem => ⟨_, mem⟩

/-- Let all affine coordinates of `θ p` lie in `P` in the charts of some boundary monomial. Then
every kind has a theta coordinate in whose chart all theta coordinates lie in `P`, and the pure
point satisfies the same condition as `θ p` for the boundary of the pure model. -/
theorem inChart_and_isOffZeroLocus {P} (off : IsOffZeroLocus 𝒯.boundary (𝒯.θ p) P) :
    (∀ o, ∃ c, InChart (M.thetaCoord p) (o, c) P) ∧
      IsOffZeroLocus 𝒯.pureTower.boundary (𝒯.pureTower.θ p.y) P :=
  (off.of_segreProduct nonempty_of_mem_kindSupports 𝒯.pureTower.isBoundary.nonempty).imp_left
    fun ⟨_, hA, charts⟩ o => (hA o).imp fun _ => charts _

open Real in
/-- If `p = (y, v, s)` has distance at least `exp (-R)` from the boundary, the imaginary part of
`s ∈ W_ℂ` has norm at most `R + 2 g (R + 2)`, where `g` is the dimension of the tori. -/
theorem IsFarFromBoundary.norm_im_s_le (far : 𝒯.IsFarFromBoundary p R) :
    ‖Complex.im ∘ p.s‖ ≤ R + 2 * Fintype.card α * (R + 2) := by
  -- Each kind `o'` has a large coordinate. Compare its lower bound for the kind `o` with its upper
  -- bound.
  obtain ⟨kinds, cusps⟩ := inChart_and_isOffZeroLocus far
  set E := R + 2 * Fintype.card α * (R + 2)
  let ℓ (o) := (M.logFactor p).re + 2 * π * -(character ℂ o p.s).im
  have close (o o') : ℓ o - ℓ o' ≤ E := by
    obtain ⟨c, chart⟩ := kinds o'
    have bounds : exp (ℓ o) * (M.τ p.y).thetaMax ≤ exp E * (exp (ℓ o') * (M.τ p.y).thetaMax) := by
      grw [exp_mul_thetaMax_le cusps chart, norm_thetaCoord_le_exp_mul]
    simpa [← mul_assoc, ← exp_add, (M.τ p.y).thetaMax_pos] using bounds
  -- The characters of the kinds `some k` and `none` differ by `s k`.
  refine (pi_norm_le_iff_of_nonneg (by simpa using close none none)).2 fun k => ?_
  calc |(p.s k).im| ≤ |2 * π * (p.s k).im| := by
        grw [abs_mul, abs_of_pos two_pi_pos, ← two_le_pi]
        linarith [abs_nonneg (p.s k).im]
    _ ≤ E := abs_le'.2 ⟨by simpa [ℓ] using close k none, by simpa [ℓ] using close none k⟩

/-! ### Properness -/

variable (𝒯) in
/-- **The boundary of the image.** The monomials of `𝒯.boundary` have no common zero on the domain,
and the coordinates `θ` are semiproper at each vector `x` where one of these monomials is nonzero:
near `x` the cone over the image is the cone over the image of a compact set. -/
theorem isBoundary : IsBoundary 𝒯.θ M.domain 𝒯.boundary where
  isOffZeroLocus p hp := isOffZeroLocus_segreProduct hp (M.exists_coord_ne_zero p)
  isSemiproperAt x off := by
    -- Near `x` the vectors are at distance `exp (-R)` from the boundary. A row `c` of `x` is off
    -- the pure boundary, so a compact set `K₀` serves for the pure model there.
    obtain ⟨R, near : ∀ᶠ w in 𝓝 x, IsFarFromZeroLocus 𝒯.boundary w R⟩ :=
      off.exists_eventually_isFarFromZeroLocus
    obtain ⟨c, -, -, row⟩ :=
      off.exists_column_and_row nonempty_of_mem_kindSupports 𝒯.pureTower.isBoundary.nonempty
    let θ₀ := 𝒯.pureTower.θ
    have pure : IsSemiproperAt θ₀ M.pure.domain (x ∘ (c, ·)) :=
      𝒯.pureTower.isBoundary.isSemiproperAt _ row
    obtain ⟨K₀, subset, compact₀, near_row⟩ := pure.exists_isCompact
    -- The compact set `K` consists of the points over `K₀` with small `v` and `s`.
    let C := 1 + (R + 2 * Fintype.card α * (R + 2))
    let K : Set M.Point := K₀ ×ˢ Metric.closedBall 0 2 ×ˢ Metric.closedBall 0 C
    have compact : IsCompact K :=
      compact₀.prod ((isCompact_closedBall ..).prod (isCompact_closedBall ..))
    refine ⟨fun zero => pure.point_ne_zero (by simp [zero]), K, fun _ hq => subset hq.1, compact,
      ?_⟩
    -- Let `w` be near `x` and a multiple of `θ p`. Move the pure point into `K₀`, and then make `v`
    -- and `s` small.
    filter_upwards [near, (Pi.continuous_precomp (c, ·)).continuousAt.eventually near_row]
      with w w_far in_K₀ p hp line
    have far : 𝒯.IsFarFromBoundary p R := w_far.of_mem_span line
    obtain ⟨y, hy, same⟩ : θ₀ p.y ∈ coneOver θ₀ K₀ :=
      in_K₀ p.y hp ((column_and_row_mem_span line).2 c)
    obtain ⟨γ, hγ, rfl⟩ := (𝒯.pureTower.proportional_iff _ hp y (subset hy)).1 same.symm
    obtain ⟨a, ha, y_eq, v_le, re_le⟩ := exists_smul_mem_box hγ p
    have s_le : ‖(a • p).s‖ ≤ C := by
      grw [Point.norm_s_le zero_le_one re_le, a.im_s_smul, far.norm_im_s_le]
    have mem_K : a • p ∈ K :=
      ⟨mem_of_eq_of_mem y_eq hy, mem_closedBall_zero_iff.2 v_le, mem_closedBall_zero_iff.2 s_le⟩
    exact ⟨a • p, mem_K, (proportional_θ_smul ha hp).symm⟩

/-- **The coordinates uniformize their image**: the local embedding `θ` is semiproper on the cone
over its image, its fibres are the orbits of `Γ`, and `Γ` acts freely. -/
theorem isUniformization : IsUniformization 𝒯.Γ fun p : M.domain => 𝒯.θ p :=
  𝒯.isLocalEmbedding.isUniformization
    (fun x hx => 𝒯.isBoundary.isSemiproperAt x (𝒯.isBoundary.isOffZeroLocus_of_mem hx))
    (fun p q => (proportional_iff p.2 q.2).trans (by simp [Subtype.ext_iff]))
    fun p a fixed => Subtype.ext (eq_one_of_smul_eq a.2 p.2 congr($fixed))

end ThetaTower

end PolarizedMixedDatum
