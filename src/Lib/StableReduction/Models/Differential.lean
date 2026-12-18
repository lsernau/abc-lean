import Lib.Curve.Residue.Repartition
import Lib.StableReduction.Models.Disc
import Lib.Valuation.Derivation.Algebraic

/-!
# Norms and reductions of differentials at a Gauss point

This file shows that the norm and the reduction of a differential at a Gauss point are compatible
with `d`. Here `L / K` is a function field of one variable, `K` is algebraically closed with a
valuation ring `W`, and `V` is a Gauss point (constant reduction): a valuation ring of `L` over `W`
with transcendental residue extension. If the reduction `z̄` of `z ∈ V` is separating, that is,
`dz̄ ≠ 0`, then the form `x dz` has norm `|x|` and, if `x ∈ V`, reduction `x̄ dz̄`.

Then `|dx| ≤ |x|` (`formNorm_diff_le`), and `dx` reduces to `dx̄` for `x ∈ V` (`redForm_diff`). This
follows from Taylor's formula on a residue disc, the set of places that specialise to a smooth point
of a model. If `dx ≠ 0`, then over a disc in the `x`-line `|dx|` is at least the radius up to a
factor for wild ramification (`IsGauss.factorial_mul_le_formNorm`). These facts are used for
the dualising sheaf (`Stability.Dualising`) and to construct semistable models
(`Stability.Existence`).

Reference: Temkin, Metrization of differential pluriforms on Berkovich analytic spaces, 2016, Cor.
8.1.4, Lemma 8.2.2; Serre, Local Fields, 1979, III §6; Cohen, Temkin, Trushin, Morphisms of
Berkovich curves and the different function, 2016, arXiv 1408.2949, Theorem 4.2.6(i).
-/

open IsLocalRing Module FunctionField IntermediateField WithZero

noncomputable section

namespace Curve

variable {K L : Type*} [Field K] {W : ValuationSubring K} [Field L] [Algebra K L]
  [IsFunctionField K L] {V : ConstantReduction W L}
  {z x : L} {θ ω : Ω[L⁄K]}

variable [IsAlgClosed K]

namespace ConstantReduction

/-! ### Functions with a separating reduction -/

variable (V) in
/-- At every Gauss point some function has a separating reduction, so the chosen function
`V.separatingLift` has. -/
theorem isSeparating_red_separatingLift :
    IsSeparating (ResidueField W) (V.red V.separatingLift) := by
  obtain ⟨t, separating⟩ :=
    IsFunctionField.exists_isSeparating (k := ResidueField W) (K := V.Residue)
  obtain ⟨z, rfl⟩ := residue_surjective t
  exact Classical.epsilon_spec (p := fun z ↦ IsSeparating _ (V.red z))
    ⟨z, by rwa [V.red_of_mem z.2]⟩

end ConstantReduction

namespace IsSeparating

variable (hz : IsSeparating (ResidueField W) (V.red z))
include hz

/-- A derivation is bounded on `V` by its values on the constants and at one function `z` with a
separating reduction. Precisely, let the derivation `a` of `L` restrict to the derivation `d` of
`K`. If `|d(w)| < γ` for all `w ∈ W` and `|a(z)| < γ`, then `|a(x)| < γ` for all `x ∈ V`. -/
theorem norm_apply_lt_of_extends {d : Derivation ℤ K K} {a : Derivation ℤ L L} (ha : a.Extends d)
    {γ : W.ValueGroup} (constants : ∀ w ∈ W, W.valuation (d w) < γ) (small : V.norm (a z) < γ)
    (hx : x ∈ V.ring) : V.norm (a x) < γ := by
  -- Apply `a` to Taylor's formula `x = w + u g` at the centre `Q` of a general residue disc, whose
  -- coordinate is `u = z - v`. There `|a x|` and `|a z|` are the sizes of the values at `Q`.
  obtain ⟨M, hV⟩ := V.exists_model_mem_components
  obtain ⟨P, ⟨v, Q, disc⟩, x_mem, size_x, size_z⟩ :=
    ((M.eventually_exists_isResidueDisc hV hz).and <| (M.eventually_mem_point hV hx).and <|
      (M.eventually_valuation_value_eq hV (a x)).and
        (M.eventually_valuation_value_eq hV (a z))).exists
  obtain ⟨az_mem, size⟩ : a z ∈ Q.ring ∧ W.valuation (Q.value (a z)) = V.norm (a z) :=
    size_z Q disc.sp_eq
  set u := z - algebraMap W L v
  obtain ⟨w, g, hg, taylor : x = algebraMap W L w + u * g⟩ :=
    disc.exists_eq_algebraMap_add_coord_mul x_mem
  have slope : a u = a z - algebraMap K L (d v) := by
    simp [u, IsScalarTower.algebraMap_apply W K L, ha _]
  have leibniz : a x = algebraMap K L (d w) + u * a g + a u * g := by
    simp [taylor, IsScalarTower.algebraMap_apply W K L, ha _, add_assoc, mul_comm g]
  -- At `Q` the function `u` vanishes, `a u` and `a g` are regular, and `g` has its value in `W`.
  have g_mem : g ∈ Q.ring := Model.sp_eq_point_iff.1 disc.sp_eq hg
  have value_mem : Q.value g ∈ W := Model.value_mem_of_mem_sp (disc.sp_eq.ge hg)
  have zero : Q.1 u < 1 := disc.valuation_lt_one
  have au_mem : a u ∈ Q.ring := slope ▸ sub_mem az_mem (Q.algebraMap_mem_ring _)
  have ag_mem : a g ∈ Q.ring :=
    Q.valuation_apply_le_one a (by simp [ha _, Q.algebraMap_mem_ring]) disc.ord_eq_one au_mem g_mem
  have value : Q.value (a x) = d w + (Q.value (a z) - d v) * Q.value g := by
    rw [leibniz, map_add, Q.value_mul Q.deg_eq_one au_mem g_mem, slope]
    simp [Q.value_mul Q.deg_eq_one zero.le ag_mem, Q.value_eq_zero zero]
  -- Both terms are smaller than `γ`.
  have slope_lt : W.valuation (Q.value (a z) - d v) < γ :=
    W.valuation.map_sub_lt (size.trans_lt small) (constants v v.2)
  rw [← (size_x Q disc.sp_eq).2, value]
  refine W.valuation.map_add_lt (constants w w.2) ?_
  grw [map_mul, W.valuation_le_one ⟨_, value_mem⟩, mul_one, slope_lt]

/-- A function with a separating reduction has a nonzero differential. -/
theorem diff_ne_zero_of_red : diff K z ≠ 0 := by
  obtain ⟨M, hV⟩ := V.exists_model_mem_components
  obtain ⟨_, v, Q, disc⟩ := (M.eventually_exists_isResidueDisc hV hz).exists
  simpa [diff_sub_algebraMap] using disc.diff_ne_zero

/-- If `z` has a separating reduction at `V`, then `d/dz` maps `V` into itself. -/
theorem derivation_mem (hx : x ∈ V.ring) : derivation K z x ∈ V.ring := by
  -- Otherwise `γ = |dx/dz|` exceeds `|dz/dz| = 1`, which gives `γ < γ`.
  by_contra notMem
  have large : 1 < V.norm (derivation K z x) := by simpa [← V.norm_le_one_iff] using notMem
  have small : V.norm (derivation K z z) < V.norm (derivation K z x) := by
    simpa [derivation_self hz.diff_ne_zero_of_red]
  have lift : ((derivation K z).restrictScalars ℤ).Extends (0 : Derivation ℤ K K) := by
    simp [Derivation.Extends]
  exact (hz.norm_apply_lt_of_extends lift (by simpa using fun _ _ ↦ zero_lt_one.trans large)
    small hx).false

/-- If `z` has a separating reduction at `V`, then `|dx/dz| ≤ |x|` for every function `x`. -/
theorem norm_derivation_le (x : L) : V.norm (derivation K z x) ≤ V.norm x := by
  obtain ⟨c, u, unit, rfl⟩ := V.exists_eq_smul x
  grw [Derivation.map_smul, V.norm_smul, V.norm_smul, V.norm_eq_one_iff.2 unit,
    V.norm_le_one_iff.2 (hz.derivation_mem unit.mem)]

/-- If `z` has a separating reduction at `V` and `x ∈ V`, then `dx/dz` reduces to `dx̄/dz̄`. -/
theorem red_derivation (hx : x ∈ V.ring) :
    V.red (derivation K z x) = derivation (ResidueField W) (V.red z) (V.red x) := by
  -- As `d/dz` preserves `V` and its maximal ideal, it induces a derivation `δ` of the residue
  -- field.
  let D := derivation K z
  let d := (D.restrictScalars W).restrictSubalgebra V.ring fun _ ↦ hz.derivation_mem
  let ρ := IsScalarTower.toAlgHom W V.ring V.Residue
  have zero_iff {y} : ρ y = 0 ↔ V.norm y < 1 := by
    simp [ρ, ← V.red_eq_zero_iff_norm_lt_one, V.red_of_mem]
  have small (y) (zero : ρ y = 0) : ρ (d y) = 0 :=
    zero_iff.2 ((hz.norm_derivation_le y).trans_lt (zero_iff.1 zero))
  let δ₀ := Derivation.liftOfSurjective (f := ρ) residue_surjective small
  let δ := δ₀.extendScalars (ResidueField W) (residue_surjective.forall.2 δ₀.map_algebraMap)
  have δ_red {y} (hy : y ∈ V.ring) : δ (V.red y) = V.red (D y) := by
    rw [V.red_of_mem hy, V.red_of_mem (hz.derivation_mem hy)]
    exact Derivation.liftOfSurjective_apply _ small ⟨y, hy⟩
  rw [← δ_red hx, apply_eq_derivation_mul_apply hz.diff_ne_zero δ, δ_red hz.mem_ring,
    derivation_self hz.diff_ne_zero_of_red, V.red.map_one, mul_one]

end IsSeparating

namespace ConstantReduction

/-! ### Norms and reductions of differentials -/

variable (V) in
theorem formNorm_smul (x : L) (ω : Ω[L⁄K]) : V.formNorm (x • ω) = V.norm x * V.formNorm ω := by
  rw [formNorm, formNorm, formRatio_smul_left, map_mul]

variable (V) in
/-- At a Gauss point, `|dx| ≤ |x|` for every function `x`. -/
theorem formNorm_diff_le (x : L) : V.formNorm (diff K x) ≤ V.norm x :=
  V.isSeparating_red_separatingLift.norm_derivation_le x

variable (V) in
/-- The `j`-th derivative of `f` with respect to `x` satisfies `|dʲf/dxʲ| |dx|ʲ ≤ |f|`. -/
theorem norm_iterate_derivation_mul_le (hx : diff K x ≠ 0) (j : ℕ) (f : L) :
    V.norm ((derivation K x)^[j] f) * V.formNorm (diff K x) ^ j ≤ V.norm f := by
  have step (g) : V.norm (derivation K x g) * V.formNorm (diff K x) ≤ V.norm g := by
    grw [← formNorm_smul, derivation_smul_diff hx, V.formNorm_diff_le]
  induction j with
  | zero => simp
  | succ j ih => grw [Function.iterate_succ_apply', pow_succ', ← mul_assoc, step, ih]

theorem formNorm_diff_le_one (hx : x ∈ V.ring) : V.formNorm (diff K x) ≤ 1 :=
  (V.formNorm_diff_le x).trans (V.norm_le_one_iff.2 hx)

theorem formNorm_smul_le_one (hx : x ∈ V.ring) (hω : V.formNorm ω ≤ 1) :
    V.formNorm (x • ω) ≤ 1 := by
  grw [V.formNorm_smul, V.norm_le_one_iff.2 hx, hω, mul_one]

@[simp] theorem formNorm_zero : V.formNorm 0 = 0 := by simpa using V.formNorm_smul 0 0

theorem ne_zero_of_formNorm_eq_one (hθ : V.formNorm θ = 1) : θ ≠ 0 :=
  fun zero ↦ by simp [zero] at hθ

/-- If the form `θ` has norm one, then the function `ω / θ` has the norm of `ω`. -/
theorem norm_formRatio (hθ : V.formNorm θ = 1) (ω : Ω[L⁄K]) :
    V.norm (formRatio ω θ) = V.formNorm ω := by
  simpa [hθ, formRatio_smul_cancel (ne_zero_of_formNorm_eq_one hθ)] using
    (V.formNorm_smul (formRatio ω θ) θ).symm

/-- The reduction of a form is nonzero if and only if the form has norm one. (A form of norm greater
than one has reduction zero by convention.) -/
theorem redForm_ne_zero_iff : V.redForm ω ≠ 0 ↔ V.formNorm ω = 1 := by
  rw [redForm, smul_ne_zero_iff_left V.isSeparating_red_separatingLift.diff_ne_zero,
    red_ne_zero_iff, formNorm, norm_eq_one_iff]

@[simp] theorem redForm_zero : V.redForm 0 = 0 := by
  simpa using redForm_ne_zero_iff (V := V) (ω := 0)

/-- Reduction commutes with the product of an integral function and a form of norm at most one. -/
theorem redForm_smul (hx : x ∈ V.ring) (hω : V.formNorm ω ≤ 1) :
    V.redForm (x • ω) = V.red x • V.redForm ω := by
  rw [redForm, redForm, formRatio_smul_left, V.red.map_mul hx (V.norm_le_one_iff.1 hω), mul_smul]

/-- If `|θ| = 1` and `|ω| ≤ 1`, then `ω / θ` reduces to the ratio of the reductions of `ω` and
`θ`. -/
theorem red_formRatio (hθ : V.formNorm θ = 1) (hω : V.formNorm ω ≤ 1) :
    V.red (formRatio ω θ) = formRatio (V.redForm ω) (V.redForm θ) := by
  rw [← formRatio_smul_self (redForm_ne_zero_iff.2 hθ) (V.red _),
    ← redForm_smul (by rwa [← norm_le_one_iff, norm_formRatio hθ]) hθ.le,
    formRatio_smul_cancel (ne_zero_of_formNorm_eq_one hθ)]

/-- If `ω` and `θ` have norm one, then on a branch the order of the reduction of `ω / θ` is the
difference of the orders of their reductions. -/
theorem _root_.Curve.Branch.redValuation_formRatio {b : Branch W L} (hθ : b.1.formNorm θ = 1)
    (hω : b.1.formNorm ω = 1) : b.redValuation (formRatio ω θ) =
      exp (b.2.ordForm (b.1.redForm θ) - b.2.ordForm (b.1.redForm ω)) := by
  rw [Branch.redValuation, red_formRatio hθ hω.le,
    b.2.valuation_formRatio (redForm_ne_zero_iff.2 hω) (redForm_ne_zero_iff.2 hθ)]

/-- Reduction commutes with `d`: for `x ∈ V` the form `dx` reduces to `dx̄`. -/
theorem redForm_diff (hx : x ∈ V.ring) :
    V.redForm (diff K x) = diff (ResidueField W) (V.red x) := by
  have parameter := V.isSeparating_red_separatingLift
  rw [redForm, ← derivation_apply, parameter.red_derivation hx,
    derivation_smul_diff parameter.diff_ne_zero]

/-- For `x, z ∈ V` the form `x dz` reduces to `x̄ dz̄`. -/
theorem redForm_smul_diff (hx : x ∈ V.ring) (hz : z ∈ V.ring) :
    V.redForm (x • diff K z) = V.red x • diff (ResidueField W) (V.red z) := by
  rw [redForm_smul hx (formNorm_diff_le_one hz), redForm_diff hz]

/-- For a unit `x` the form `dx / x` reduces to `dx̄ / x̄`. -/
theorem redForm_inv_smul_diff (unit : IsUnitIn V.ring x) :
    V.redForm (x⁻¹ • diff K x) = (V.red x)⁻¹ • diff (ResidueField W) (V.red x) := by
  rw [redForm_smul_diff unit.inv_mem unit.mem, red_inv]

/-- The differential of a function with a separating reduction has norm one. -/
theorem _root_.Curve.IsSeparating.formNorm_diff (hz : IsSeparating (ResidueField W) (V.red z)) :
    V.formNorm (diff K z) = 1 :=
  redForm_ne_zero_iff.1 ((redForm_diff hz.mem_ring).trans_ne hz.diff_ne_zero)

/-- A vector field `D` that maps the ring of `V` into itself has `|D x| ≤ |dx|`. -/
theorem norm_apply_le_formNorm {D : Derivation K L L} (keeps : ∀ u ∈ V.ring, D u ∈ V.ring) (x : L) :
    V.norm (D x) ≤ V.formNorm (diff K x) := by
  -- We have `D x = (dx / dz) D z` for the function `z` that defines the norm, and `D z` is
  -- integral.
  have hz := V.isSeparating_red_separatingLift
  rw [apply_eq_derivation_mul_apply hz.diff_ne_zero_of_red D x, map_mul]
  exact mul_le_of_le_one_right' (V.norm_le_one_iff.2 (keeps _ hz.mem_ring))

/-- If `x ∈ V` and `V` is not a Gauss point of `x`, so that `x` reduces to a constant, then
`|dx| < 1`. -/
theorem formNorm_diff_lt_one (mem : x ∈ V.ring) (constant : ¬V.IsGauss x) :
    V.formNorm (diff K x) < 1 :=
  (formNorm_diff_le_one mem).lt_of_ne fun one ↦ constant <|
    transcendental_of_diff_ne_zero (redForm_diff mem ▸ redForm_ne_zero_iff.2 one)

variable (V x) in
/-- A logarithmic form `dx / x` has norm at most one. -/
theorem formNorm_inv_smul_diff_le_one : V.formNorm (x⁻¹ • diff K x) ≤ 1 := by
  grw [V.formNorm_smul, map_inv₀, V.formNorm_diff_le, inv_mul_le_one]

/-- A form `c du / u` with `c ∈ V` has norm at most one at `V`. -/
theorem _root_.Curve.IsIntegralLogForm.formNorm_le_one (h : IsIntegralLogForm V.ring ω) :
    V.formNorm ω ≤ 1 := by
  obtain ⟨c, hc, u, rfl⟩ := h
  exact formNorm_smul_le_one hc (V.formNorm_inv_smul_diff_le_one u)

variable (V) in
/-- The norm of `x ωⁿ` does not change when it is written as a multiple of `θⁿ`, for `θ ≠ 0`. -/
theorem norm_mul_formRatio_pow {θ : Ω[L⁄K]} {n : ℕ} (hθ : θ ≠ 0) (ω : Ω[L⁄K]) :
    V.norm (x * formRatio ω θ ^ n) * V.formNorm θ ^ n = V.norm x * V.formNorm ω ^ n := by
  rw [map_mul, map_pow, mul_assoc, ← mul_pow, ← formNorm_smul, formRatio_smul_cancel hθ]

/-- An integral multiple `x ωⁿ` of `θⁿ`, where `θ = c du / u` with `c ∈ V`, has norm at most one
at `V`. -/
theorem _root_.Curve.IsIntegralLogForm.norm_mul_pow_le_one {θ : Ω[L⁄K]} {n : ℕ}
    (h : IsIntegralLogForm V.ring θ) (hθ : θ ≠ 0) (mem : x * formRatio ω θ ^ n ∈ V.ring) :
    V.norm x * V.formNorm ω ^ n ≤ 1 := by
  rw [← V.norm_mul_formRatio_pow hθ]
  exact mul_le_one' (V.norm_le_one_iff.2 mem) (pow_le_one' h.formNorm_le_one n)

/-- In residue characteristic zero a function has a separating reduction at each of its Gauss
points. -/
theorem IsGauss.isSeparating_red [CharZero (ResidueField W)] (hz : V.IsGauss z) :
    IsSeparating (ResidueField W) (V.red z) :=
  isSeparating_of_tame hz

/-- **A bound for wild ramification.** If `dx ≠ 0`, then at a Gauss point of `(x - a) / ρ` we have
`|d!| |ρ| ≤ |dx|`, where `d = [L : K(x)]` and `|dx|` is the norm of the form `dx` at `V`. -/
theorem IsGauss.factorial_mul_le_formNorm {a ρ : K} (hV : V.IsGauss (discCoordinate x a ρ))
    (hx : diff K x ≠ 0) :
    W.valuation (finrank K⟮x⟯ L).factorial * W.valuation ρ ≤ V.formNorm (diff K x) := by
  -- The derivation `D = ρ d/dx` takes the coordinate `z` to `1`, so it does not increase norms on
  -- `K(z) = K(x)`.
  obtain ⟨-, finite, separable⟩ := isSeparating_iff_diff_ne_zero.2 hx
  have ne : algebraMap K L ρ ≠ 0 := by simpa using hV.radius_ne_zero
  set z := discCoordinate x a ρ
  have x_eq : x = z * algebraMap K L ρ + algebraMap K L a := by simp [z, discCoordinate, ne]
  have field_eq : K⟮x⟯ = K⟮z⟯ := by
    rw [x_eq, adjoin_simple_add_algebraMap, adjoin_simple_mul_algebraMap _ _ hV.radius_ne_zero]
  let D := ρ • derivation K x
  have one : D z = 1 := by
    simpa [D, derivation_self hx, Algebra.smul_def] using congr(derivation K x $x_eq).symm
  have base (u : K⟮x⟯) : V.ring.valuation (D u) ≤ V.ring.valuation u :=
    hV.isGaussFamily.derivation_le (by simp [one]) (by simp [← field_eq])
  -- So the field `d! D` keeps the ring of `V`.
  set d := finrank K⟮x⟯ L
  have keeps (u) (hu : u ∈ V.ring) : ((d.factorial : K) • D) u ∈ V.ring := by
    simpa [Algebra.smul_def] using V.ring.factorial_mul_derivation_mem D base hu
  simpa [D, derivation_self hx, V.norm_smul] using norm_apply_le_formNorm keeps x

end ConstantReduction

/-! ### Functions that are separating on the components of a model -/

namespace Model

variable {M : Model W L} {f : L}

variable (M) in
/-- Some function has a separating reduction on all components of `M` at once. -/
theorem exists_isSeparatingOnComponents : ∃ f, M.IsSeparatingOnComponents f := by
  obtain ⟨f, lifts⟩ := M.exists_forall_red_eq fun V ↦ V.red V.separatingLift
  exact ⟨f, fun V hV ↦ (lifts V hV).2 ▸ V.isSeparating_red_separatingLift⟩

theorem IsSeparatingOnComponents.diff_ne_zero (hf : M.IsSeparatingOnComponents f) : diff K f ≠ 0 :=
  let ⟨V, hV⟩ := M.components_nonempty
  (hf V hV).diff_ne_zero_of_red

theorem IsSeparatingOnComponents.transcendental (hf : M.IsSeparatingOnComponents f) :
    Transcendental K f :=
  transcendental_of_diff_ne_zero hf.diff_ne_zero

variable [CharZero (ResidueField W)]

/-- In residue characteristic zero, if `M` is the normalisation along `f`, then `f` has a
separating reduction on every component of `M`. -/
theorem IsNormalizationAlong.isSeparatingOnComponents (hf : M.IsNormalizationAlong f) :
    M.IsSeparatingOnComponents f :=
  fun _ hV ↦ (hf.mem_components_iff.1 hV).isSeparating_red

end Model

end Curve
