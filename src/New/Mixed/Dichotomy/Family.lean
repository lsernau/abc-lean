import New.Mixed.Dichotomy.LevelCovers
import New.Mixed.Dichotomy.LevelLattice
import New.Shimura.GaloisOrbit.SmallSlice

/-!
# Degenerating families of pairs in a mixed domain

If the field of a point `p` of a mixed Shimura variety is much ramified, the dichotomy gives an
algebraic family of pairs of points through some `(p, p')` that degenerates at a puncture of its
base. This file prepares such families for `DegenerationDescends`. The family is a pair of
equivariant maps from the universal cover of the base to the domain, and the puncture is the centre
of a disc in the base. There are two cases. Either `p'` is a Galois conjugate of `p`, and the pair
tends to the diagonal: the two points meet off the boundary, like `1 + √z` and `1 - √z` in `𝔾ₘ` at
`z = 0`. Or the first point tends to the boundary, like a Tate curve, and is compared with itself.

There are two main results. Each point of the pair is a period map of algebraic growth
(`periodMap`), so the theorem of the fixed part applies to it. And if the first point `(y, v, s)`
tends to the boundary while its local monodromy acts trivially on the pure domain, then this
monodromy is a nontrivial translation of `s` (`exists_turn_eq_translation`), like `s ↦ s + 1` around
`0` in `𝔾ₘ`. For the proof, `y` is periodic in the parameter `u` of the upper half-plane, so it
extends over the puncture. Subtracting `u κ` from `s`, for a suitable `κ ∈ W_ℤ`, gives all kinds
(blocks) of theta coordinates the same order of vanishing. The map so changed extends over the
puncture and has no monodromy. So the given map has the monodromy `s ↦ s + κ`, and `κ ≠ 0` because
it does not extend.
-/

open Matrix Set Size Complex Filter Topology Function.Periodic

noncomputable section

namespace PolarizedMixedDatum.ThetaTower

open UniformizedModel UniformizedModel.PairChart FamilyThroughPair Degeneration
open scoped UpperHalfPlane

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β} {𝒯 : M.ThetaTower} {d X Z : ℕ} {x : Bool → M.domain}
  {C : 𝒯.uniformizedModel.PairChart x} {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z}
  {R : C.FamilyThroughPair 𝓜}

/-! ### The two points as period maps

* `x` is the pair of points, with `p = x false` and `p' = x true`. The affine chart `C`
  (`PairChart`) contains both, and the flag `C.diagonal` holds in the first case above.
* The base `𝓜` (`SmallVarietyThrough`) is a variety of dimension `d` through the pair. The number
  `X` bounds its degree and height, and the pair satisfies no further equation of size `Z`.
* The family `R` (`FamilyThroughPair`) lives on the universal cover `R.Y` of an open part of the
  base, with deck group `R.G` and local coordinates `R.p.sheet q` near a member `q`. Its two
  maps to the domain are `R.point false` and `R.point true`.
* `𝔡` (`Degeneration`) is a punctured disc in the base. Its lift to the upper half-plane is the
  *branch* `𝔡.branch`, and `𝔡.turn ∈ Γ` is the monodromy of the first point around the puncture.
* `ExtendsOverPuncture F f` says that `f u = F (exp (2 π i u))` on the upper half-plane, with `F`
  continuous on the unit disc. -/

/-- A lift `f` on the algebraic family `R`, such as a point of the pairs, as a mixed period map: a
holomorphic map from the covering of the base to the domain, equivariant for its monodromy and of
algebraic growth. In this form the theorem of the fixed part applies to it:
differences of values of the Hodge cocharacter act through the span of the monodromy. The growth
condition (`MixedPeriodMap`) bounds `Im s` by `O(r)` and `v` by `O(√r)` modulo `F⁰ V`, where `r` is
at most `log |Θ|`, for a holomorphic `Θ` without zeros, plus a term of logarithmic growth on the
base. -/
def periodMap (f : 𝒯.uniformizedModel.Lift R.toCover) : R.p.MixedPeriodMap R.group M :=
  mixedPeriodMap f.map_smul
    (fun q ↦ 𝒯.isLocalEmbedding.isHolomorphicMap
      (f.isHolomorphicOn (R.p.isHolomorphicAt_sheet q)))
    f.exists_forall_θ_ne_zero
    fun c c' ↦ (isPolyBounded_self.pow _).of_le
      (.of_forall (f.norm_θ_div_le_exhaustion_pow · c c'))

@[simp] theorem periodMap_apply (f : 𝒯.uniformizedModel.Lift R.toCover) (q : R.Y) :
    periodMap f q = f q := rfl

/-! ### Branches at the toric boundary -/

/-- Translations by vectors of `W_ℤ` are central, so the conjugates of their powers are translations
by multiples. -/
theorem _root_.PolarizedMixedDatum.conj_translation_zero_pow (a : M.Aut) (m) (k : ℕ) :
    a * M.intTranslation 0 m ^ k * a⁻¹ = M.intTranslation 0 (k • m) := by
  have central : a * M.intTranslation 0 m = M.intTranslation 0 m * a := by
    ext1 <;> simp [intTranslation, Aut.γ_mul, Aut.g_mul, Aut.l_mul, Aut.m_mul, add_comm]
  rw [← conj_pow, central, mul_inv_cancel_right]
  induction k with
  | zero => exact congrArg (M.intTranslation 0) (zero_smul ℕ m).symm
  | succ k ih =>
    rw [pow_succ, ih]
    ext1 <;> simp [intTranslation, Aut.γ_mul, Aut.g_mul, Aut.l_mul, Aut.m_mul, add_mul]

/-- A branch extends if its pure point and its theta coordinates do, with no kind vanishing. Let `f`
be a continuous map from the upper half-plane, with coordinate `u`, to the mixed domain. Suppose
that its image in the pure domain extends over the puncture to `y` (`pure`), and that its theta
coordinates are proportional to continuous functions `a` of `exp (2 π i u)` on the unit disc
(`theta`). Let the block `a o` of each kind `o` be nonzero at the centre. Then `f` extends over the
puncture. -/
theorem exists_extendsOverPuncture {f : ℍ → M.domain} {y : ℂ → M.pure.domain}
    (pure : ExtendsOverPuncture y (𝒯.toPureModel.toFun ∘ f)) (continuous : Continuous f)
    {a : Option β → ℂ → ThetaChar α 4 → ℂ} (disc : ∀ o, ContinuousOn (a o) (Metric.ball 0 1))
    (theta : ∀ u, Proportional (M.thetaCoord (f u)) fun i => a i.1 (qParam 1 u) i.2)
    (a_ne : ∀ o, a o 0 ≠ 0) : ∃ F, ExtendsOverPuncture F f := by
  -- Each coordinate is the product of a theta coordinate and a coordinate of the base. So the
  -- coordinates extend to a disc `w`.
  have base : ContinuousOn (fun q => 𝒯.pureTower.θ (y q)) (Metric.ball 0 1) :=
    (pure.comp 𝒯.pureTower.toUniformizedModel.continuous_θ).continuousOn
  let w (q) := segreProduct (fun i : _ × _ => a i.1 q i.2) (𝒯.pureTower.θ (y q))
  have product : ContinuousOn w (Metric.ball 0 1) := by fun_prop [segreProduct]
  have above (u : ℍ) : Proportional (𝒯.θ (f u)) (w (qParam 1 u)) :=
    (theta u).segreProduct (by simpa only [pure.apply_qParam] using! .rfl)
  -- Its centre lies off the boundary, as that of `y` does and no block vanishes.
  exact 𝒯.uniformizedModel.exists_extendsOverPuncture continuous ⟨product, fun _ => rfl⟩ above
    (isOffZeroLocus_segreProduct (y 0).2 fun o => Function.ne_iff.1 (a_ne o))

/-- **Toric degeneration has toric monodromy.** Let the first point `R.point false` of a
degenerating family of pairs tend to the boundary (`¬ C.diagonal`). If its monodromy `𝔡.turn` around
the puncture acts trivially on the pure domain, then it is not `1` and is a translation `s ↦ s + m`
of the toric fibre `W_ℂ`. In `DegenerationDescends` such translations give the direction of a weakly
special subdomain through the first point. -/
theorem exists_turn_eq_translation {𝔡 : R.Degeneration} (trivial : 𝔡.turn.1.γ = 1)
    (boundary : ¬ C.diagonal) : 𝔡.turn ≠ 1 ∧ ∃ m, 𝔡.turn.1 = M.intTranslation 0 m := by
  -- Along the branch `f` the theta coordinates of kind `o`, times a common factor `t`, are affine
  -- coordinates `F o` of the model, so holomorphic on the disc.
  let f := R.point false ∘ 𝔡.branch
  let F (o q c) := 𝔡.disc q false ((o, c), C.i₀.2)
  let t (u : ℍ) := 𝒯.pureTower.θ (f u).1.y C.i₀.2 / 𝒯.θ (f u) C.i₀
  have t_ne (u) : t u ≠ 0 :=
    div_ne_zero (right_ne_zero_of_mul (R.θ_ne_zero false _)) (R.θ_ne_zero false _)
  have value (u : ℍ) (o c) : F o (qParam 1 u) c = M.thetaCoord (f u) (o, c) * t u :=
    congr($((𝔡.extendsOverPuncture false).apply_qParam u) _).trans (mul_div_assoc ..)
  have holomorphic (o) : DifferentiableOn ℂ (F o) (Metric.ball 0 1) := by
    have affine := 𝔡.differentiableOn false
    fun_prop
  -- They have an order `ν o` at the centre, with leading coefficients `a o 0`.
  have exists_order (o) : ∃ (ν : ℕ) (a : ℂ → _), a 0 ≠ 0 ∧ ContinuousOn a (Metric.ball 0 1) ∧
      ∀ q, F o q = q ^ ν • a q :=
    exists_eq_pow_smul (holomorphic o)
      fun u => by simpa [funext_iff, value, t_ne] using M.exists_coord_ne_zero (f u) o
  choose ν a a_ne disc order using exists_order
  -- Move `f` back along `κ`. On the new branch `g` all kinds have the same order.
  let κ (k : β) : ℤ := ν none - ν (some k)
  let g (u : ℍ) : M.domain := ⟨.mk (f u).1.y (f u).1.v ((f u).1.s - (u : ℂ) • (↑) ∘ κ), (f u).2⟩
  have coord_eq (u : ℍ) (o c) : M.thetaCoord (f u) (o, c) =
      qParam 1 u ^ ν o / qParam 1 u ^ ν none * M.thetaCoord (g u) (o, c) := by
    -- The translation multiplies the coordinates of kind `o` by `q ^ (ν o - ν none)`.
    have character_eq : character ℂ o ((f u).1.s - (g u).1.s) = u * (ν o - ν none) := by
      cases o <;> simp [g, κ]
    rw [M.coord_eq_exp_mul (p := g u) (q := f u) rfl rfl, character_eq]
    simp only [qParam, ← exp_nat_mul, ← exp_sub]
    push_cast
    ring_nf
  have theta (u : ℍ) : Proportional (M.thetaCoord (g u)) fun i => a i.1 (qParam 1 u) i.2 := by
    refine ⟨t u / qParam 1 u ^ ν none, by simp [qParam_ne_zero, t_ne], ?_⟩
    ext ⟨o, c⟩
    calc a o (qParam 1 u) c = F o (qParam 1 u) c / qParam 1 u ^ ν o := by
          simp [order, qParam_ne_zero]
      _ = t u / qParam 1 u ^ ν none * M.thetaCoord (g u) (o, c) := by
          rw [value, coord_eq]
          field [qParam_ne_zero]
  -- The branch `g` is continuous, and its image in `X` is periodic, so extends. So `g` extends.
  have continuous : Continuous g := .subtype_mk (by fun_prop [Point.mk]) _
  have branch : M.IsHolomorphicMap (f <| UpperHalfPlane.ofComplex ·) {u | 0 < u.im} :=
    𝒯.isLocalEmbedding.isHolomorphicMap ((R.point false).isHolomorphicOn 𝔡.isHolomorphicAt)
  obtain ⟨y, pure⟩ : ∃ y, ExtendsOverPuncture y (𝒯.toPureModel ∘ f) :=
    ChartedSet.IsHolomorphicMap.exists_extendsOverPuncture (by exact branch.pure)
      (by simp [f, 𝔡.point_vadd_one, toPureModel_smul, trivial])
  obtain ⟨G, extension⟩ : ∃ G, ExtendsOverPuncture G g :=
    𝒯.exists_extendsOverPuncture (by exact pure) continuous disc theta a_ne
  -- Hence the monodromy of `g` is trivial. It is that of `f` followed by the translation by `-κ`.
  let T : 𝒯.Γ := ⟨_, intTranslation_mem_Γ 0 κ⟩
  have monodromy (u) : g ((1 : ℝ) +ᵥ u) = (T⁻¹ * 𝔡.turn) • g u := by
    rw [mul_smul, eq_inv_smul_iff]
    ext <;> simp [g, f, T, 𝔡.point_vadd_one, intTranslation, -Subgroup.mk_smul]
    ring
  have shift_eq : T = 𝔡.turn :=
    inv_mul_eq_one.1 (𝒯.uniformizedModel.monodromy_eq_one extension monodromy)
  refine ⟨fun one => ?_, κ, by rw [← shift_eq]⟩
  -- If `κ = 0`, then `g = f`, but `f` does not extend.
  have zero : κ = 0 := congr($(shift_eq.trans one).1.m)
  have same : g = f := by ext <;> simp [g, zero]
  exact boundary ((𝔡.exists_extendsOverPuncture_iff false).1 ⟨G, by rwa [same] at extension⟩)

end PolarizedMixedDatum.ThetaTower
