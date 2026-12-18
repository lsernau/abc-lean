import Lib.Curve.CanonicalNorm.Basic
import Lib.Curve.Residue.Repartition
import Lib.StableReduction.Stability.Existence

/-!
# Cauchy's estimate on a curve over a valued field

This file bounds sums of residues on a curve over a nonarchimedean field, as Cauchy's estimate
bounds a contour integral. Let `F / k` be a function field, `k` algebraically closed with a
valuation ring `W`. Take a model of the curve over `W` whose special fibre has only nodes
(`Model.IsNodal`). Each component `V` of that fibre is a valuation of `F` (a *Gauss point*), so
gives differentials a norm. Let `ω` be a differential and `α` a *repartition* (adele), which has a
function `α P` at each place `P`.

Choose a differential `y_V` for each `V`. At each closed point of the fibre, let some differential
have the same poles and principal parts as `α ω` above the point, and let it be at distance `< 1`
from `y_V` on each `V` through the point. Then the sum of the residues of `α ω` lies in the maximal
ideal of `W` (`Model.IsNodal.valuation_residueSum_lt_one`). By Tate's formula it is a trace, which a
maximum principle bounds (as `Lib.CurveFamily.Mumford.Local` also needs). For a cover `x` of the
line with `(deg x)!` a unit of `W`, this bounds the residues above its branch values
(`IsBranchSet.valuation_residuePairing_lt_one`), for the canonical class inequality in
`New.Curves.CanonicalClass`.
-/

open Finset IsLocalRing Module IntermediateField WithZero

noncomputable section

namespace Curve

variable {k F σ : Type*} [Field k] [Field F] [Algebra k F] [IsFunctionField k F] {x η : F}
  {b : σ → k} {P : Place k F} {n : ℕ}

/-! ### Repartitions above finitely many points -/

section Class

variable [Fintype σ]

variable (x b) in
/-- The repartition (adele) that equals the function `h i` at the places where `x = b i`, for each
`i`, and zero at all other places; the `b i` are meant to be distinct. Its residue pairing with `η`
is the sum over `i` of the residues of `η (h i) dx` above `b i`. -/
def repartitionAbove : (σ → F) →ₗ[F] repartitions k F :=
  ∑ i, .smulRight (.proj i) (Repartition.oneOn (fibre k x (b i)))

/-- If the `b i` are distinct, the component of `repartitionAbove x b h` at a place above `b i` is
`h i`. -/
theorem repartitionAbove_apply_of_mem (h : σ → F) (injective : b.Injective) {i : σ}
    (hP : P ∈ fibre k x (b i)) : (repartitionAbove x b h).1 P = h i := by
  classical
  have mem_iff (j) : P ∈ fibre k x (b j) ↔ i = j :=
    ⟨fun hj ↦ injective (fibre.unique hP hj), (· ▸ hP)⟩
  simp [repartitionAbove, mem_iff]

/-- For constants `u i`, the residue pairing of `η` with their repartition above the `b i` is the
branch pairing: the sum of `u i` times the residues of `η dx` above `b i`. -/
theorem residuePairing_repartitionAbove_comp (u : σ → k) :
    residuePairing x (repartitionAbove x b (algebraMap k F ∘ u)) = branchPairing x b u := by
  ext η
  simp [residuePairing, repartitionAbove, branchPairing_eq_sum, fibreResidue]

end Class

variable [IsAlgClosed k]

/-! ### Cauchy's estimate on a nodal model -/

namespace Model

variable {W : ValuationSubring k} {M : Model W F} {α : repartitions k F}

/-- **The maximum principle for a function with given polar parts.** Let `N` have no nonzero section
on the special fibre, let the function `g` have the polar parts of `α` modulo `N`, and take a
function `y V` for each component `V`. Suppose that for each closed point `p` some function `t` has
the polar parts of `α` modulo `N` at the places that specialise to `p`, and that `t - y V` has norm
less than one on each component `V` through `p`. Then `g - y V` has norm less than one on `V`, for
every component `V`. -/
theorem HasNoFibreSection.norm_sub_lt_one {N : Divisor k F} (hN : M.HasNoFibreSection N) {g : F}
    (bounded : Repartition.principal g - α ∈ N.boundedRepartitions)
    (y : ConstantReduction W F → F) (close : ∀ p, (M.branchesAt p).Nonempty → ∃ t,
      (∀ Q, M.sp Q = p → Q.1 (α.1 Q - t) ≤ exp (N Q)) ∧
        ∀ c ∈ M.branchesAt p, c.1.norm (t - y c.1) < 1) :
    ∀ V ∈ M.components, V.norm (g - y V) < 1 := fun V hV ↦ by
  -- Above `p` the poles of `g - t p = (g - α) + (α - t p)` are bounded by `N`, so the maximum
  -- principle bounds `g - y V` by its difference from some `g - t p`.
  choose! t polar small using close
  have poles (Q : Place k F) : Q.1 (g - t (M.sp Q)) ≤ exp (N Q) := by
    simpa using Q.1.map_add_le (bounded Q) (polar _ (M.exists_point_eq_sp Q) Q rfl)
  obtain ⟨p, c, hc, largest⟩ := hN.exists_norm_le_norm_sub (s := (g - t ·)) poles (g - y ·) hV
  calc V.norm (g - y V) ≤ c.1.norm (g - y c.1 - (g - t p)) := largest
    _ = c.1.norm (t p - y c.1) := by rw [sub_sub_sub_cancel_left]
    _ < 1 := small p ⟨c, hc⟩ c hc

/-- **Cauchy's estimate** on a nodal model. Let `α` be a repartition, `ω` a differential and `y V` a
differential for each component `V`. Suppose that at each closed point `p` some differential `t` has
the polar parts of `α ω` at the places that specialise to `p`, and that `t - y V` has norm less than
one on each component `V` through `p`. Then the sum of the residues of `α ω` lies in the maximal
ideal of `W`. -/
theorem IsNodal.valuation_residueSum_lt_one (hM : M.IsNodal) {ω : Ω[F⁄k]}
    (y : ConstantReduction W F → Ω[F⁄k]) (close : ∀ p, (M.branchesAt p).Nonempty → ∃ t : Ω[F⁄k],
      (∀ Q, M.sp Q = p → 0 ≤ Q.ordForm (α.1 Q • ω - t)) ∧
        ∀ c ∈ M.branchesAt p, c.1.formNorm (t - y c.1) < 1) :
    W.valuation (residueSum ω α) < 1 := by
  -- Write all differentials as multiples of one `df`, which has norm one on all components.
  obtain ⟨f, hf⟩ := M.exists_isSeparatingOnComponents
  have df_ne := hf.diff_ne_zero
  have onto : Function.Surjective (· • diff k f : F → _) := exists_smul_eq_of_ne_zero df_ne
  choose! t polar small using close
  obtain ⟨u, rfl⟩ := onto ω
  obtain ⟨y, rfl⟩ := onto.comp_left y
  obtain ⟨t, rfl⟩ := onto.comp_left t
  -- The repartition `β` that is `t p` above `p` differs from `u α` by some `r` with `r df` regular.
  -- So it gives the same residues.
  replace polar (Q : Place k F) : Q.1 (u * α.1 Q - t (M.sp Q)) ≤ exp (divForm (diff k f) Q) := by
    simpa [smul_smul, ← sub_smul, Q.ordForm_smul_nonneg_iff df_ne, mul_comm u] using
      polar _ (M.exists_point_eq_sp Q) Q rfl
  let r : repartitions k F := ⟨_, (divForm (diff k f)).mem_repartitions polar⟩
  let β := u • α - r
  have same : residueSum (diff k f) (u • α) = residueSum (diff k f) β := by
    rw [map_sub, (mem_approximable_iff df_ne (α := r)).1 (Submodule.mem_sup_left polar), sub_zero]
  -- By Tate's formula their sum is a trace, for an operator `π` along a divisor without cohomology.
  obtain ⟨Q₀⟩ : Nonempty (Place k F) := inferInstance
  obtain ⟨N, -, top, hN, -⟩ := hM.exists_le_without_cohomology hf
    (D := divForm (diff k f) + .single Q₀ 1) (by simpa using M.hasNoFibreSection_neg_single Q₀)
  obtain ⟨π, hπ, -⟩ := N.exists_isMittagLefflerOperator
  rw [map_smul, Repartition.smul_dual_apply, same, hπ.residueSum_diff, Valuation.map_neg]
  -- The bound for traces applies, as `‖π (ψ β) - ψ y V‖ < 1` on `V` for each integral `ψ`.
  have approx {ψ} (integral : ∀ V ∈ M.components, ψ ∈ V.ring) :
      ∀ V ∈ M.components, V.norm (π (ψ • β) - ψ * y V) < 1 := by
    refine hN.norm_sub_lt_one (hπ _ (top.ge trivial)) _ fun p hp ↦
      ⟨ψ * t p, by simp +contextual [β, r], fun c hc ↦ ?_⟩
    rw [← mul_sub]
    exact c.1.norm_mul_lt_one (integral _ hc.1)
      (by simpa [← sub_smul, c.1.formNorm_smul, (hf _ hc.1).formNorm_diff] using small p hp c hc)
  -- Take `ψ = f φ` and `ψ = φ`. In the commutator the terms with `y V` cancel.
  refine M.valuation_finiteRankTrace_lt_one
    (fun _ ↦ hπ.commutator_mem (top.ge trivial) (top.ge trivial)) fun φ hφ V hV ↦ ?_
  have mem := (mem_sections.1 hφ).2
  simpa [mul_smul, mul_sub, mul_assoc] using V.norm.map_sub_lt
    (approx (fun V hV ↦ mul_mem (hf V hV).mem_ring (mem V hV)) V hV)
    (V.norm_mul_lt_one (hf V hV).mem_ring (approx mem V hV))

/-- **Cauchy's estimate with logarithmic poles.** Let `M` be semistable for the marks `T`. Let `α`
be a repartition, `ω` a differential and `y V` a differential for each component `V`. Suppose that
at each closed point some differential `t` has the polar parts of `α ω` at the places above the
point, and that the functions `(t - y V) / θ` vanish on the branches through the point, for a
generator `θ` of the dualising sheaf with poles along `T`. Then the sum of the residues of `α ω`
lies in the maximal ideal of `W`. -/
theorem IsSemistable.valuation_residueSum_lt_one {T : Finset (Place k F)} (hM : M.IsSemistable T)
    {ω : Ω[F⁄k]} (y : ConstantReduction W F → Ω[F⁄k])
    (close : ∀ p, (M.branchesAt p).Nonempty → ∃ t θ, M.IsDualisingGeneratorAt T p θ ∧
      (∀ Q, M.sp Q = p → 0 ≤ Q.ordForm (α.1 Q • ω - t)) ∧
        ∀ a ∈ M.branchesAt p, a.ring.valuation (formRatio (t - y a.1) θ) < 1) :
    W.valuation (residueSum ω α) < 1 := by
  -- These functions are congruent to one function `g` that vanishes at the marks. The form
  -- `g θ` has no pole above the point. Subtract it from `t`.
  apply hM.isNodal.valuation_residueSum_lt_one y
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨t, θ, hθ, polar, zero⟩ := close _ ⟨c, hc, rfl⟩
  obtain ⟨g, hg, near⟩ := hθ.sectionsHaveSimplePoles.exists_norm_sub_lt_one
    (z := fun V ↦ formRatio (t - y V) θ) zero
  have regular (Q) (hQ : M.sp Q = M.point c) : 0 ≤ Q.ordForm (g • θ) := by
    rw [Q.ordForm_smul_nonneg_iff hθ.ne_zero, hθ.ordForm_eq Q (sp_eq_point_iff.1 hQ)]
    exact hg.le Q hQ
  refine ⟨t - g • θ, fun Q hQ ↦ ?_, fun a ha ↦ ?_⟩
  · simp only [← sub_add, ← Place.mem_formsOn_ring_iff] at polar regular ⊢
    exact add_mem (polar Q hQ) (regular Q hQ)
  · calc a.1.formNorm (t - g • θ - y a.1)
      _ = a.1.formNorm ((formRatio (t - y a.1) θ - g) • θ) := by
        rw [sub_right_comm, sub_smul, formRatio_smul_cancel hθ.ne_zero]
      _ = a.1.norm (formRatio (t - y a.1) θ - g) := by
        rw [a.1.formNorm_smul, hθ.formNorm_eq_one_of_mem ha, mul_one]
      _ < 1 := near a ha

end Model

/-! ### The model of the tree

Here the `b i` are a *branch set* of `x`: distinct constants that include its finite branch values.
In the two estimates there are at least two of them. The discs of centre `b i` and radius
`|b j - b i|` form a tree under inclusion. The components of the *model of the tree* (`treeModel`),
also called its *vertices*, are the Gauss points above these discs. -/

namespace IsBranchSet

variable [Fintype σ] (hb : IsBranchSet x b) {H : σ → F}
  (degree : ∀ i (P : Place k F), P.1 (H i) ≤ max 1 (P.1 x) ^ n)
include hb degree

/-- Away from the other branch values, the single function `H i` can replace the repartition `α`
that is `H l` above `b l` and zero elsewhere. Precisely, let `x` be tame (`IsTame`), let the `H l`
have no worse poles than `xⁿ`, and let `x` take at the place `P` none of the values `b l` other than
`b i`. Then `(α P - H i - s (x - b i)ⁿ) (d/dx)ⁿ` is regular at `P`, for each constant `s`. -/
theorem valuation_repartitionAbove_sub_le_pow [IsTame k x] {i : σ}
    (off : ∀ l, P ∈ fibre k x (b l) → b l = b i) (s : k) :
    P.1 ((repartitionAbove x b H).1 P - (H i + s • (x - algebraMap k F (b i)) ^ n)) ≤
      exp (-P.ordForm (diff k x)) ^ n := by
  -- As `z d/dx` is regular, it suffices that the difference to `H i` times `(d/dx)ⁿ` is.
  set z := x - algebraMap k F (b i)
  set τ := exp (-P.ordForm (diff k x))
  have z_le : P.1 z ≤ τ := hb.valuation_sub_le off
  suffices P.1 ((repartitionAbove x b H).1 P - H i) ≤ τ ^ n by
    grw [← sub_sub, P.1.map_sub, P.valuation_smul_le, map_pow, z_le, this, max_self]
  by_cases! above : ∃ l, P ∈ fibre k x (b l)
  · -- Above `b i` the difference is zero.
    obtain ⟨l, hl⟩ := above
    obtain rfl := hb.injective (off l hl)
    simp [repartitionAbove_apply_of_mem _ hb.injective hl]
  · -- Elsewhere `α` is zero, and `d/dx` and `x d/dx` are regular.
    calc _ = P.1 (H i) := by simp [repartitionAbove, above]
      _ ≤ max 1 (P.1 x) ^ n := degree i P
      _ ≤ τ ^ n := by grw [hb.max_le above]

variable [Nontrivial σ]

variable {W : ValuationSubring k} (tame : W.valuation (finrank k⟮x⟯ F).factorial = 1)
  (hη : η ∈ canonicalBall W x (n + 1))
include tame hη

/-- **Cauchy's estimate for the residues above a branch set.** Let `|·|` be the valuation of `W`,
with `|(deg x)!| = 1`. Let `η (dx)^(n + 1)` be regular and of absolute value at most one at each
Gauss point, and let the `H i` have no worse poles than `xⁿ`. Put `z i = x - b i`. For each radius
`ρ` let a constant `s ρ` be given such that the reductions of `s ρ η (dx)^(n + 1)` have no pole of
order `n + 1`. Suppose that the functions `H i + s ρ (z i)ⁿ` and `H j + s ρ (z j)ⁿ` differ by less
than `ρⁿ` at each Gauss point, whenever `ρ > 0` bounds `|z i|` there and `|b i - b j|`. Then the sum
over `i` of the residues of `η (H i) dx` above `b i` has absolute value less than one. -/
theorem valuation_residuePairing_lt_one (s : W.ValueGroup → k)
    (simple : ∀ ρ, HasNoPoleOfOrder W x (n + 1) (s ρ • η)) :
    letI z (i) := x - algebraMap k F (b i)
    (∀ i j (V : ConstantReduction W F), ∀ ρ > 0, W.valuation (b i - b j) ≤ ρ → V.norm (z i) ≤ ρ →
      V.norm (H i + s ρ • z i ^ n - (H j + s ρ • z j ^ n)) < ρ ^ n) →
    W.valuation (residuePairing x (repartitionAbove x b H) η) < 1 := fun jump ↦ by
  -- The radius of the Gauss point `V` is `ρ V = |dx|`. Let `b (j V)` lie at this distance from
  -- `x`, if some `b l` does. Apply Cauchy's estimate on the model of the tree to the forms
  -- `η (G V (j V)) dx`.
  have := NeZero.mk (W.ne_zero_of_valuation_eq_one tame)
  have hx := hb.diff_ne_zero
  set M := hb.treeModel W
  let z (i) := x - algebraMap k F (b i)
  let ρ (V : ConstantReduction W F) := V.formNorm (diff k x)
  choose! j at_radius using fun V (h : ∃ l, V.norm (z l) = ρ V) ↦ h
  let G (V i) := H i + s (ρ V) • z i ^ n
  apply (hb.isSemistable_treeModel tame).valuation_residueSum_lt_one
    (α := η • repartitionAbove x b H) fun V ↦ (η * G V (j V)) • diff k x
  -- At a point let `b i` be nearest to `x`. Then `θ = dx / z i` generates, and `q θ^(n + 1)` is the
  -- given form. Take the form `η (G c i) dx` of one vertex `c` through the point.
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨i, nearest⟩ := hb.exists_nearest W c.ring
  have ne : z i ≠ 0 := sub_algebraMap_ne_zero_of_transcendental hb.transcendental _
  let θ := (z i)⁻¹ • diff k x
  have hθ : M.IsDualisingGeneratorAt hb.marks (M.point c) θ :=
    hb.isDualisingGeneratorAt tame nearest
  have ratio : formRatio (diff k x) θ = z i := by
    rw [← inv_formRatio hθ.ne_zero hx, formRatio_smul_self hx, inv_inv]
  let q := η * z i ^ (n + 1)
  refine ⟨(η * G c.1 i) • diff k x, θ, hθ, fun Q hQ ↦ ?_, fun a ha ↦ ?_⟩
  · -- Above the point `η (dx)^(n + 1)` and `(α - G c i) (d/dx)ⁿ` are regular.
    have off (l) (above : Q ∈ fibre k x (b l)) : b l = b i :=
      hb.eq_of_div_mem above (Model.sp_eq_point_iff.1 hQ (nearest l))
    rw [← sub_smul, Q.ordForm_smul_nonneg_iff hx]
    change Q.1 (η * (repartitionAbove x b H).1 Q - η * G c.1 i) ≤ exp (Q.ordForm (diff k x))
    grw [← mul_sub, map_mul, mem_pluricanonical_iff.1 hη.1,
      hb.valuation_repartitionAbove_sub_le_pow degree off]
    simp [← exp_nsmul, ← exp_add, add_mul]
  -- On another vertex `V` through the point the centre and the constant change.
  set V := a.1
  have one : V.formNorm θ = 1 := hθ.formNorm_eq_one_of_mem ha
  let J := (G V i - G V (j V)) / z i ^ n
  have change : (η * G c.1 i - η * G V (j V)) * formRatio (diff k x) θ =
      q * J + (s (ρ c.1) • q - s (ρ V) • q) := by
    simp only [ratio, q, J, G, Algebra.smul_def]
    field [ne]
  rw [← sub_smul, formRatio_smul_left, change]
  refine a.ring.valuation.map_add_lt ?centre ?constant
  case centre =>
    -- As `θ = dx / z i` has norm one, `b i` lies at the distance `ρ V`, and `q` is integral.
    have radius : V.norm (z i) = ρ V := by rw [← ratio, V.norm_formRatio one]
    have pos : 0 < ρ V := radius ▸ V.norm.pos_iff.2 ne
    have inside : W.valuation (b i - b (j V)) ≤ ρ V := by
      simpa [z, ← map_sub, V.norm_algebraMap] using
        V.norm.map_sub_le (at_radius V ⟨i, radius⟩).le radius.le
    have integral : q ∈ V.ring := by simpa [q, radius, ← V.norm_le_one_iff] using hη.2 V
    have small : V.norm J < 1 := by
      rw [map_div₀, map_pow, radius, div_lt_one₀ (pow_pos pos n)]
      exact jump i (j V) V _ pos inside radius.le
    exact a.valuation_lt_one_of_component_lt_one (V.norm_mul_lt_one integral small)
  case constant =>
    obtain rfl | other := eq_or_ne a c
    · simp [V]
    · -- A point on two branches is a node. There `θ` has a simple pole, so all `s r q` vanish.
      have node : M.point c ∈ M.nodes := ⟨a, ha, c, ⟨hc, rfl⟩, other⟩
      rw [← ha.2] at hθ node
      have pole : a.2.ordForm (V.redForm θ) = -1 :=
        (hθ.ordForm_redForm ha.1).trans (ite_eq_left (.inl node))
      have small (r) : a.ring.valuation (s r • q) < 1 := by
        simpa only [ratio, smul_mul_assoc] using simple r a θ one pole
      exact a.ring.valuation.map_sub_lt (small _) (small _)

/-- In the setting of `valuation_residuePairing_lt_one` suppose that `|H i - H j| ≤ C ρⁿ` at each
Gauss point with `|x - b i| ≤ ρ`, whenever `|b i - b j| ≤ ρ`. Then the sum over `i` of the residues
of `η (H i) dx` above `b i` has absolute value at most `C`. -/
theorem valuation_residuePairing_le {C : W.ValueGroup}
    (jump : ∀ i j (V : ConstantReduction W F) {ρ}, W.valuation (b i - b j) ≤ ρ →
      V.norm (x - algebraMap k F (b i)) ≤ ρ → V.norm (H i - H j) ≤ C * ρ ^ n) :
    W.valuation (residuePairing x (repartitionAbove x b H) η) ≤ C := by
  -- Otherwise divide the `H i` by the sum `r`.
  set r := residuePairing x (repartitionAbove x b H) η
  by_contra! large
  have pos : 0 < W.valuation r := large.pos
  suffices W.valuation (residuePairing x (repartitionAbove x b (r⁻¹ • H)) η) < 1 by
    simp [r, inv_mul_cancel₀ pos.ne'] at this
  refine hb.valuation_residuePairing_lt_one (fun i P ↦ (P.valuation_smul_le ..).trans (degree i P))
    tame hη 0 (by simp [HasNoPoleOfOrder]) fun i j V ρ ρ_pos near radius ↦ ?_
  calc _ = (W.valuation r)⁻¹ * V.norm (H i - H j) := by simp [← smul_sub, V.norm_smul]
    _ ≤ (W.valuation r)⁻¹ * C * ρ ^ n := by grw [jump i j V near radius, mul_assoc]
    _ < ρ ^ n := mul_lt_of_lt_one_left (pow_pos ρ_pos n) ((inv_mul_lt_one₀ pos).2 large)

end IsBranchSet

end Curve
