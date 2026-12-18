import Lib.Complex.Holomorphic.Osgood
import Lib.Hodge.Variation.Elliptic
import Lib.Hodge.Variation.Higgs
import Lib.Hodge.Variation.Perturbation

/-!
# Linear deformations of a differential

This file shows that the connected base of a family of differentials with Kähler identities and
nilpotent Higgs field has a negatively curved pseudometric. The operators act on the Schwartz
functions from a Euclidean space to a Hermitian space of finite dimension. A *linear deformation*
(`IsDeformation`) is a family `D_(t + v) = D_t + [P_t, x(v)]`, here over a finite-dimensional
complex space `B`, where the `x(v)` are commuting normal operators that commute with `D_t` and are
nilpotent on cohomology, and `P_t` commutes with their adjoints and is related to `D_t` as `∂` to
`∂̄` on a Kähler manifold. At a point `s` let `H` project onto the harmonic space, the kernel of
`D_s + D_s*`. Analysis enters by one hypothesis: the `D_t + D_t'*` are globally elliptic,
uniformly near `(s, s)`. Then the harmonic space has finite dimension, the *resolvents*
`R(t, t') = (D_t + D_t'* + H)⁻¹` exist near `(s, s)`, and their values are continuous
(`eventually_isUnit`).

The harmonic spaces form a bundle, and the action of `x(v)` on them is a Higgs field `θ`. In the
frame given by `R(t, s)` it is the derivative of a holomorphic matrix, and the curvature is
`[θ*, θ]` (the `tt*` equations, `isNormalHiggsFrame`). This gives a negatively curved pseudometric
whose null vectors are the `v` with `θ v = 0` (`exists_isNegativelyCurved`).
`Lib.Hodge.LandauGinzburg.HodgeMetric` applies this to `∂̄ + dF ∧`.

Reference: Fan, Schrödinger equations, deformation theory and tt*-geometry, arXiv 1107.1290,
Theorems 3.51–3.53, 4.14; Simpson, Constructing variations of Hodge structure, 1988.
-/

open Filter Topology Adjointable Matrix SeveralVariables
open scoped InnerProductSpace Matrix.Norms.Frobenius

attribute [local instance] LieRing.ofAssociativeRing

variable {B S n : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup S]

/-- Let `Φ t' - Φ t = Λ t t' (t' - t)` for `t` near `s` and `t'` near `t`, where the complex linear
maps `Λ t t'` are continuous in `t'` at `t`. Then `Λ t t v` is analytic in `(t, v)` at `t = s`. -/
theorem analyticAt_of_sub_eq [NormedSpace ℂ S] [CompleteSpace S] [FiniteDimensional ℂ B] {Φ : B → S}
    {Λ : B → B → B →ₗ[ℂ] S} {s : B} (continuous : ∀ᶠ t in 𝓝 s, ∀ v, ContinuousAt (Λ t · v) t)
    (eq : ∀ᶠ t in 𝓝 s, ∀ᶠ t' in 𝓝 t, Φ t' - Φ t = Λ t t' (t' - t)) (v : B) :
    AnalyticAt ℂ (fun p : B × B ↦ Λ p.1 p.1 p.2) (s, v) := by
  -- The map `Λ t t` is the derivative of `Φ` at `t`, as the error is `(Λ t t' - Λ t t) (t' - t)`.
  let L (t t') := (Λ t t').toContinuousLinearMap
  have derivative : ∀ᶠ t in 𝓝 s, HasFDerivAt Φ (L t t) t := by
    filter_upwards [continuous, eq] with t continuous eq
    refine .of_isLittleO (.of_bound fun ε hε ↦ ?_)
    have near : ∀ᶠ t' in 𝓝 t, ‖L t t' - L t t‖ < ε :=
      ((continuousAt_clm_apply (f := L t)).2 continuous).eventually (eventually_norm_sub_lt _ hε)
    filter_upwards [eq, near] with t' eq near
    simpa [eq, L] using (L t t' - L t t).le_of_opNorm_le near.le (t' - t)
  -- So `Φ` is analytic, and so is its derivative.
  have analytic : AnalyticAt ℂ (fderiv ℂ Φ) s := (analyticAt_iff_eventually_differentiableAt.2
    (derivative.mono fun _ ↦ (·.differentiableAt))).fderiv
  have value : AnalyticAt ℂ (fun p : B × B ↦ fderiv ℂ Φ p.1 p.2) (s, v) :=
    ((ContinuousLinearMap.id ℂ _).analyticAt_bilinear _).comp₂
      (analytic.comp_of_eq analyticAt_fst rfl) analyticAt_snd
  exact value.congr <| (continuousAt_fst.eventually derivative).mono fun p h ↦ by simp [h.fderiv, L]

/-- Let `K (t, v)` be continuous at `t = s` and quadratic in `v` for real factors. Then
`K (t, v) = K (s, v) + ‖v‖² r(t)` for `v = t - s`, where `r` tends to zero at `s`. -/
theorem exists_eq_add_smul_of_quadratic [NormedSpace ℝ S] [ProperSpace B] {K : B × B → S} {s : B}
    (continuous : ∀ v, ContinuousAt K (s, v))
    (quadratic : ∀ t v (r : ℝ), K (t, r • v) = r ^ 2 • K (t, v)) : ∃ r : B → S,
      ContinuousAt r s ∧ r s = 0 ∧ ∀ t, K (t, t - s) = K (s, t - s) + ‖t - s‖ ^ 2 • r t := by
  -- Put `r t = δ (t, u t)`, where `u t` is the direction of `t - s`. The identity holds because `K`
  -- is quadratic and `‖t - s‖ • u t = t - s`; it remains to prove that `r` is continuous at `s`.
  let δ (x : B × B) := K x - K (s, x.2)
  let u (t) := NormedSpace.normalize (t - s)
  refine ⟨fun t ↦ δ (t, u t), fun W hW ↦ ?_, by simp [δ], by simp [δ, u, smul_sub, ← quadratic]⟩
  -- On the compact unit ball `δ (t, v)` tends to zero uniformly in `v`, and `u t` lies in this
  -- ball.
  have near (v) (_ : v ∈ Metric.closedBall (0 : B) 1) : ∀ᶠ x in 𝓝 (s, v), δ x ∈ W :=
    (continuous v).sub ((continuous v).comp (f := fun x : B × B ↦ (s, x.2)) (by fun_prop))
      (by simpa [δ] using hW)
  exact ((isCompact_closedBall 0 1).eventually_forall_of_forall_eventually
    (P := fun t v ↦ δ (t, v) ∈ W) near).mono fun t all ↦ all _ <| by
      simpa [u, NormedSpace.normalize, norm_smul] using inv_mul_le_one

namespace Hodge

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

local notation "𝒮" => SchwartzL2 E V

/-! ### Deformations and their resolvents -/

/-- A linear deformation: a family of differentials `D t`, elliptic for `t` in the open set `O`,
with `D (t + v) = D t + [P t, x v]` for Kähler partners `P t` and commuting normal operators `x v`.
So `D t` is the differential whose cohomology is the fibre at `t`, and the action of `x v` on
cohomology is the Higgs field in the direction `v`. The model is `D = ∂̄ + dF ∧` with the partner
`P = ∂ + dF̄ ∧`, where the polynomial `F` is the parameter and `x v` is multiplication by the
polynomial `v`. -/
structure IsDeformation (D P : B → Adjointable 𝒮) (x : B →ₗ[ℂ] Adjointable 𝒮) (O : Set B) :
    Prop where
  mul_self t : D t * D t = 0
  /-- The Kähler identities: `P² = 0`, the Laplacians of `P` and `D` agree, and `P` anticommutes
  with `D` and `D*`. -/
  isKahlerPartner t : IsKahlerPartner (D t) (P t)
  /-- The differential moves linearly, by the commutator of its partner with `x`. -/
  D_add t v : D (t + v) = D t + ⁅P t, x v⁆
  /-- The operators `x v` commute with each other. -/
  commute v w : Commute (x v) (x w)
  normal v : IsStarNormal (x v)
  /-- `x v` commutes with `D t`, so it acts on the cohomology of `D t`. -/
  commute_D t v : Commute (D t) (x v)
  /-- The adjoint of `x v` commutes with `P t`. -/
  commute_P_star t v : Commute (P t) (star (x v))
  isOpen : IsOpen O
  /-- The operators `D t + (D t')*` are globally elliptic, uniformly for `t` and `t'` near a point
  of `O`. -/
  isElliptic {s} : s ∈ O → ∃ N ∈ 𝓝 (s, s),
    SchwartzL2.IsElliptic (N.domRestrict fun p ↦ D p.1 + star (D p.2))
  /-- `x v` is nilpotent on cohomology. -/
  nilpotent : ∀ t ∈ O, ∀ v, ∃ N : ℕ, ∀ u, D t u = 0 → (x v ^ N) u ∈ Set.range (D t)

namespace IsDeformation

variable [FiniteDimensional ℂ B] [Fintype n] [DecidableEq n]
  {D P : B → Adjointable (SchwartzL2 E V)} {x : B →ₗ[ℂ] Adjointable (SchwartzL2 E V)} {O : Set B}
  (𝒟 : IsDeformation D P x O) {s : B} (hs : s ∈ O)
include 𝒟 hs

omit [FiniteDimensional ℂ B] in
/-- At a point of `O` the harmonic space has finite dimension: it is the kernel of a globally
elliptic operator. -/
theorem finiteDimensional_harmonic : FiniteDimensional ℂ (D s).harmonic := by
  obtain ⟨N, hN, elliptic⟩ := 𝒟.isElliptic hs
  rw [← ker_add_star (𝒟.mul_self s)]
  exact (elliptic.finiteDimensional ⟨_, mem_of_mem_nhds hN⟩ :)

/-- **The Hodge theorem with parameters.** Let `H` project onto the harmonic space at a point `s` of
`O`. For `t` and `t'` near `s` the operators `D t + (D t')* + H` have inverses `R (t, t')`, and
`R (t, t') w` is continuous in `t`, `t'` and `w`. -/
theorem eventually_isUnit : ∀ᶠ p in 𝓝 (s, s), IsUnit (D p.1 + star (D p.2) + (D s).harmonicProj) ∧
    ∀ w, ContinuousAt (fun (p, w) ↦ (D s).resolvent (D p.1) (D p.2) w) (p, w) := by
  -- Exchanging `t` and `t'` gives the adjoint. All these operators are bounded below, so onto.
  obtain ⟨N, hN, hD⟩ := 𝒟.isElliptic hs
  let o : N := ⟨_, mem_of_mem_nhds hN⟩
  let M (p : B × B) := D p.1 + star (D p.2) + (D s).harmonicProj
  have adjoint (p) : star (M p) = M p.swap := by simp [M, add_comm (D _)]
  have swap := continuous_swap.tendsto (s, s)
  have := 𝒟.finiteDimensional_harmonic hs
  -- As `D` is affine, with the linear part `t ↦ [P 0, x t]`, the values of `M` are continuous.
  obtain ⟨D₀, affine⟩ : ∃ D₀, ∀ t, D t = D₀ + ⁅P 0, x t⁆ :=
    ⟨D 0, fun t ↦ by rw [← 𝒟.D_add, zero_add]⟩
  have continuous (w) : Continuous (M · w) := by
    have ⟨left, right⟩ : Continuous (⁅P 0, x ·⁆ w) ∧ Continuous fun t ↦ star ⁅P 0, x t⁆ w :=
      continuous_apply_and_star (LieAlgebra.ad ℂ _ (P 0) ∘ₗ x) w
    simp only [M, affine, star_add]
    exact ((continuous_const.add left.fst').add (continuous_const.add right.snd')).add
      continuous_const
  obtain ⟨C, below⟩ : ∃ C, ∀ᶠ p in 𝓝 (s, s), ∀ u, ‖u‖ ≤ C * ‖M p u‖ := by
    -- The neighbourhoods of `(s, s)` are those of the point `o` of the parameter space `N`.
    rw [← nhdsWithin_eq_nhds.2 hN, ← map_nhds_subtype_val o]
    refine hD.exists_norm_le o (injective_add_harmonicProj (𝒟.mul_self s) :) fun w ↦ ?_
    simpa only [← adjoint] using!
      ((continuous w).comp' continuous_swap).continuousOn.domRestrict.continuousAt
  have onto : ∀ᶠ p in 𝓝 (s, s), Function.Surjective (M p) := by
    filter_upwards [hN, swap.eventually below] with p hp below
    exact hD.surjective_add_harmonicProj ⟨p, hp⟩ (C := C) (by rwa [← adjoint] at below)
  have units : ∀ᶠ p in 𝓝 (s, s), IsUnit (M p) := by
    filter_upwards [onto, swap.eventually onto] with p left right
    exact isUnit_of_surjective left (by rwa [adjoint])
  -- The lower bound is uniform, so the inverses are continuous.
  filter_upwards [units, (units.and below).eventually_nhds] with p unit near
  exact ⟨unit, continuousAt_inverse_apply (M := M) near fun u ↦ (continuous u).continuousAt⟩

/-- The Hodge theorem at the points of `O`. -/
theorem isFredholmComplex : IsFredholmComplex (D s) :=
  have := 𝒟.finiteDimensional_harmonic hs
  ⟨𝒟.mul_self s, (𝒟.eventually_isUnit hs).self_of_nhds.1⟩

/-- For `t` near a point `s` of `O`, the differential `D t` is `D s + [P s, x (t - s)]`, both are
Fredholm complexes, and `R (t, s)` exists. -/
theorem eventually_isKahlerPerturbation :
    ∀ᶠ t in 𝓝 s, IsKahlerPerturbation (D s) (D t) (P s) (x (t - s)) := by
  filter_upwards [(Continuous.prodMk_left s).continuousAt.eventually (𝒟.eventually_isUnit hs),
    𝒟.isOpen.mem_nhds hs] with t mixed ht
  exact ⟨𝒟.isFredholmComplex hs, 𝒟.isFredholmComplex ht, 𝒟.isKahlerPartner s,
    by rw [← 𝒟.D_add, add_sub_cancel], mixed.1⟩

/-! ### The frame given by the resolvent

The operator `R (t, s)` carries the cohomology at `s` to the cohomology at `t`. -/

variable {b : B → n → SchwartzL2 E V} (hb : ∀ t ∈ O, IsHarmonicBasis (D t) (b t))
include hb

/-- The Higgs field is holomorphic. Carry an orthonormal basis of the harmonic space at `s` to a
frame at `t` by the resolvent `R (t, s)`, followed by the harmonic projection at `t`. In this frame
the matrix of the action of `x v` on the harmonic space at `t` is analytic in `(t, v)` at
`t = s`. -/
theorem analyticAt_higgsMatrix (v : B) :
    letI U t := matrix (b t) (b s) ((D s).resolvent (D t) (D s))
    AnalyticAt ℂ (fun p : B × B ↦ (U p.1)⁻¹ * matrix (b p.1) (b p.1) (x p.2) * U p.1) (s, v) := by
  -- It is `Λ t t v`, where `Λ t t' v` is the matrix of `R t' x(v) R t`. These are the slopes of the
  -- matrix `Φ t` of `x (t - s) R t`.
  let R (t) := (D s).resolvent (D t) (D s)
  let Λ (t t') := matrix (b s) (b s) ∘ₗ .mulLeftRight ℂ (R t', R t) ∘ₗ x
  have near := 𝒟.eventually_isKahlerPerturbation hs
  have continuous : ∀ᶠ t in 𝓝 s, ∀ v, ContinuousAt (Λ t · v) t := by
    -- The entries are `⟪b i, R t' w⟫` with `w = x v (R t (b j))` fixed.
    filter_upwards [(Continuous.prodMk_left s).continuousAt.eventually (𝒟.eventually_isUnit hs)]
      with t ht v
    exact continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ continuousAt_const.inner <|
      (ht.2 _).comp (f := fun t' ↦ ((t', s), x v (R t (b s j)))) (by fun_prop)
  let Φ (t) := matrix (b s) (b s) (x (t - s) * R t)
  have slope : ∀ᶠ t in 𝓝 s, ∀ᶠ t' in 𝓝 t, Φ t' - Φ t = Λ t t' (t' - t) := by
    -- The resolvent identity, with `x (t' - s) - x (t - s) = x (t' - t)`.
    filter_upwards [near.eventually_nhds] with t near
    filter_upwards [near] with t' hV
    simpa [Λ, Φ] using near.self_of_nhds.matrix_mul_resolvent_sub (hb s hs) hV
  refine (analyticAt_of_sub_eq continuous slope v).congr ?_
  filter_upwards [continuousAt_fst.eventually (near.and (𝒟.isOpen.mem_nhds hs))]
    with (t, v) ⟨hV, ht⟩
  let U := matrix (b t) (b s) (R t)
  calc Λ t t v = matrix (b s) (b s) (R t * x v * R t) := by simp [Λ]
    _ = U⁻¹ * matrix (b t) (b t) (x v) * U :=
      (hV.matrix_conj_eq (hb s hs) (hb t ht) (𝒟.commute_D ..)).symm

/-- **The `tt*` equations.** Let the parameter space `B` have finite dimension. Carry an orthonormal
basis of the harmonic space at `s` to a frame at `t` by the resolvent `R (t, s)`, followed by the
harmonic projection at `t`. This is a normal frame for the action `θ v` of `x v`: in it `θ` is
analytic, and the curvature at `s` is `[θ*, θ]`. -/
theorem isNormalHiggsFrame : IsNormalHiggsFrame (fun t ↦ matrix (b t) (b t) ∘ₗ x) s
    (fun t ↦ matrix (b t) (b s) ((D s).resolvent (D t) (D s))) := by
  -- By `conjTranspose_mul_self_eq_one_sub` the Gram matrix at `t` is `1 - X a⁻¹`, where `X` is made
  -- of the resolvents at `t`, of `V = [P s, x (t - s)]` and of `V' = V*`. Let `K (t, v)` be `X a⁻¹`
  -- with a free vector `v` in place of `t - s`.
  have h := 𝒟.isFredholmComplex hs
  have basis := hb s hs
  let R (p : B × B) := (D s).resolvent (D p.1) (D p.2)
  let V (v) := ⁅P s, x v⁆
  let V' (v) := star (V v)
  let a (t) := matrix (b s) (b s) (R (t, s) * R (t, t))
  let K : B × B → _ := fun (t, v) ↦ matrix (b s) (b s)
    ((V v * R (t, s) - V' v * R (s, t)) * R (t, t) * (V v + V' v)) * (a t)⁻¹
  let U (t) := matrix (b t) (b s) ((D s).resolvent (D t) (D s))
  have gram : ∀ᶠ t in 𝓝 s, (U t)ᴴ * U t = 1 - K (t, t - s) := by
    filter_upwards [𝒟.eventually_isKahlerPerturbation hs, 𝒟.isOpen.mem_nhds hs,
      continuous_diag.continuousAt.eventually (𝒟.eventually_isUnit hs)] with t hV ht diagonal
    simpa only [star_resolvent] using!
      hV.conjTranspose_mul_self_eq_one_sub basis (hb t ht) diagonal.1
  have quadratic (t v) (r : ℝ) : K (t, r • v) = r ^ 2 • K (t, v) := by
    simp [K, V, V', ← Complex.coe_smul, ← smul_add, ← smul_sub, smul_smul, sq]
  -- At the centre all resolvents are `L`, and the Kähler identities give the commutator.
  obtain ⟨orthonormal, a_self⟩ : U s = 1 ∧ a s = 1 := by
    simp [U, a, R, ← basis.matrix_one, ← Matrix.ext_iff, h.parametrix_eq_self, basis.mem]
  let θ (v) := matrix (b s) (b s) (x v)
  have eq_lie (v) : K (s, v) = ⁅(θ v)ᴴ, θ v⁆ := by
    simpa only [K, a_self, inv_one, mul_one, sub_mul] using!
      (𝒟.isKahlerPartner s).matrix_eq_lie_conjTranspose h basis (𝒟.normal v) (𝒟.commute_P_star s v)
  have continuous (v) : ContinuousAt K (s, v) := by
    -- The operators are unbounded; what is continuous is their value on a vector `w`.
    have hR (w) : ContinuousAt (fun p : _ × 𝒮 ↦ R p.1 p.2) ((s, s), w) :=
      (𝒟.eventually_isUnit hs).self_of_nhds.2 w
    obtain ⟨hV, hV'⟩ : (∀ w, Continuous (V · w)) ∧ ∀ w, Continuous (V' · w) :=
      forall_and.1 (continuous_apply_and_star (LieAlgebra.ad ℂ _ (P s) ∘ₗ x))
    have ha : ContinuousAt a s := continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ by
      change ContinuousAt (fun t ↦ ⟪b s i, R (t, s) (R (t, t) (b s j))⟫_ℂ) s
      fun_prop
    have inverse : ContinuousAt (a ·)⁻¹ s := (continuousAt_matrix_inv _ (by simp [a_self])).comp ha
    refine .mul (continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ ?_) inverse.fst'
    -- In each entry `⟪b i, ⋯⟫` move the leading factor `V` or `V'`, which is unbounded, to the
    -- left.
    have adjoint (v) : star (V v) = V' v ∧ star (V' v) = V v := ⟨rfl, star_star _⟩
    suffices ContinuousAt (fun (t, v) ↦ let w := R (t, t) (V v (b s j) + V' v (b s j))
        ⟪V' v (b s i), R (t, s) w⟫_ℂ - ⟪V v (b s i), R (s, t) w⟫_ℂ) (s, v) by
      simpa [← inner_star_left (V _), ← inner_star_left (V' _), adjoint, sub_add_sub_comm]
    fun_prop
  -- Replace `K (t, t - s)` by `K (s, t - s) = [θ*, θ]`, with an error `‖t - s‖² r(t)` of higher
  -- order.
  have := FiniteDimensional.proper ℂ B
  obtain ⟨r, hr, zero, eq⟩ := exists_eq_add_smul_of_quadratic continuous quadratic
  refine { orthonormal, gram := ⟨r, hr, zero, ?_⟩, analyticAt := 𝒟.analyticAt_higgsMatrix hs hb }
  filter_upwards [gram] with t gram
  calc (U t)ᴴ * U t = 1 - (K (s, t - s) + ‖t - s‖ ^ 2 • r t) := by rw [gram, eq]
    _ = 1 - ⁅(θ (t - s))ᴴ, θ (t - s)⁆ - ‖t - s‖ ^ 2 • r t := by rw [eq_lie, sub_sub]

omit hs hb

/-! ### The Hodge metric -/

/-- If `O` is connected, then the harmonic spaces at its points have orthonormal bases of one and
the same size `r`. -/
theorem exists_isHarmonicBasis (conn : IsPreconnected O) :
    ∃ (r : ℕ) (b : B → Fin r → 𝒮), ∀ t ∈ O, IsHarmonicBasis (D t) (b t) := by
  -- The dimension of the harmonic space is locally constant.
  let r (t : B) : ℕ := Module.finrank ℂ (D t).harmonic
  have continuousOn_r : ContinuousOn r O := continuousOn_of_forall_continuousAt fun s hs ↦
    EventuallyEq.continuousAt (y := r s)
      ((𝒟.eventually_isKahlerPerturbation hs).mono fun _ hV ↦ hV.finrank_harmonic_eq)
  obtain rfl | ⟨s, hs⟩ := O.eq_empty_or_nonempty
  · exact ⟨0, 0, by simp⟩
  have exists_basis (t : B) (ht : t ∈ O) :
      ∃ b : Fin (r s) → 𝒮, IsHarmonicBasis (D t) b :=
    conn.constant continuousOn_r ht hs ▸ (𝒟.isFredholmComplex ht).exists_isHarmonicBasis
  choose! b hb using exists_basis
  exact ⟨_, b, hb⟩

/-- **The Hodge metric of a deformation.** If the base `O` of a linear deformation, open in a
finite-dimensional space `B`, is connected, it carries a negatively curved pseudometric in which a
tangent vector `v` at `t` has length zero if and only if `x v` acts as zero on the cohomology of
`D t`. The proof takes a multiple of the norm of the Higgs field. -/
theorem exists_isNegativelyCurved (conn : IsPreconnected O) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W) (θ : B → B →ₗ[ℂ] W),
      IsNegativelyCurved θ O ∧
      ∀ t ∈ O, ∀ v, θ t v = 0 ↔ ∀ u, D t u = 0 → x v u ∈ Set.range (D t) := by
  -- The Higgs field `θ t v` is the matrix of `x v`; these matrices are nilpotent and commute.
  obtain ⟨r, b, hb⟩ := 𝒟.exists_isHarmonicBasis conn
  let θ (t : B) := matrix (b t) (b t) ∘ₗ x
  have nilpotent (t) (ht : t ∈ O) (v : B) : IsNilpotent (θ t v) := by
    have h := 𝒟.isFredholmComplex ht
    refine (𝒟.nilpotent t ht v).imp fun N hN ↦ ?_
    rwa [← (hb t ht).matrix_eq_zero_iff h ((𝒟.commute_D t v).pow_right N),
      (hb t ht).matrix_pow h (𝒟.commute_D t v)] at hN
  have commute (t) (ht : t ∈ O) (v w : B) : Commute (θ t v) (θ t w) := by
    have mul (v w) : matrix (b t) (b t) (x v * x w) = θ t v * θ t w :=
      (hb t ht).matrix_mul_of_commute (𝒟.isFredholmComplex ht) (𝒟.commute_D ..) (𝒟.commute_D ..)
    rw [commute_iff_eq, ← mul, ← mul, (𝒟.commute v w).eq]
  -- At each point the resolvent gives a normal frame.
  obtain ⟨c, ne, curved⟩ :=
    Matrix.exists_isNegativelyCurved_smul_higgsField commute nilpotent fun t ht ↦
      ⟨_, 𝒟.isNormalHiggsFrame ht hb⟩
  refine ⟨_, _, _, c • θ, curved, fun t ht v ↦ (smul_eq_zero_iff_right ne).trans ?_⟩
  exact (hb t ht).matrix_eq_zero_iff (𝒟.isFredholmComplex ht) (𝒟.commute_D t v)

end IsDeformation

end Hodge

