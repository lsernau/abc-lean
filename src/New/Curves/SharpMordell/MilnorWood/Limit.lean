import Lib.BDivisor.Arc
import Lib.BDivisor.Metric
import Lib.Analysis.Sequence.ProbabilityDistribution
import Lib.Complex.Holomorphic.VanishingConditions
import Lib.Complex.Multivalued.Germ
import Lib.Complex.Multivalued.Model
import Lib.InnerProduct.GramDet
import New.Curves.SharpMordell.MilnorWood.Curve

/-!
# Square summable sections as limits of sections on finite quotients

This file produces the maps to which the `L²` Milnor–Wood inequality is applied, as limits of
sections on finite covers (Kazhdan's argument, known). The latter come from the Riemann–Roch spaces
of a divisor on the covers (`MilnorWood.MeromorphicLevels`); `MilnorWood.CliffordSeveri` uses the
limit.

Let `F / k` be a function field, `k ⊆ ℂ`, with an affine model `M` that is finite étale over an open
part of affine space (`EtaleModel`), and `D` a b-divisor, the orders of pole allowed along arcs. For
a homomorphism `q` from the fundamental group of `M` to `Q`, a *section* of `D` is here an
equivariant holomorphic map from the universal cover to `ℓ²(Q)` that grows slowly and whose poles
`D` bounds (`sections`). Fix a homomorphism `ρ` to a group `G`. If the sections have
dimension at least `c #Q`, `c > 0`, on finite quotients `Q` that approximate `G`
(`HasManySections`), then `D` bounds the poles of an equivariant holomorphic `Φ ≠ 0` with values in
`ℓ²(G)` (`HasManySections.exists_ne_zero`). Also `D` may be lowered at a point at a controlled loss
(`HasManySections.exists_blowUp`).

The values on a finite set `T` above one fibre of `M` over `ℂ^σ` bound all sections, for every `q`
(Bernstein–Walsh inequality, Schwarz lemma). Counting dimensions gives a section that is at most one
on `T` with a coordinate bounded below there. Centre at this coordinate and apply Montel's theorem.

Reference: Kazhdan's argument: Milne, Kazhdan's theorem on arithmetic varieties, 2001, Prop 3.12(c)
(L² canonical forms; here ℓ²-valued sections with poles and zeros).
-/

open Asymptotics Complex Filter Function FunctionField CartierBDivisor Module Set Topology
open scoped lp Real

variable {k F σ : Type} [Field k] [Algebra k ℂ] [Field F] [Algebra k F] {D : CartierBDivisor k F}
  [Fintype σ] {ξ : σ → F} {M : EtaleModel k ξ}

/-- A map to `ℓ²` of a finite set is `O(g)` if its coordinates are. -/
theorem lp.isBigO_of_forall {α ι : Type} [Fintype ι] {l : Filter α} {Φ : α → ℓ²(ι, ℂ)} {g : α → ℝ}
    (h : ∀ i, (Φ · i) =O[l] g) : Φ =O[l] g :=
  let J := (lpPiLpₗᵢ (fun _ : ι ↦ ℂ) ℂ).toContinuousLinearEquiv.trans (EuclideanSpace.equiv ι ℂ)
  (J.isBigO_comp_rev ..).trans (isBigO_pi.2 h)

/-!
### Sections with bounded poles

The model has the regular functions `M.ring`, the complex points `M.Point`, and coordinates `ξ`
indexed by `σ`, which give the map `M.etale.domain : M.Point → ℂ^σ`. Its universal cover `B` has
the space `B.Y` and the fundamental group `B.group`. The projection `B.Y → M.Point` is written
`B`, so `B z a` is the value of `a ∈ M.ring` below `z`. The composite `B.Y → ℂ^σ` is `B.p`, and
`B.p.sheet z` is its local inverse at `z`. An arc `c` has the points `c.point s`, `s → 0`. The
predicate `IsArcLift B c.point h τ` says that `τ ζ` lies above `c.point (exp ζ)` for `re ζ` small
and that `τ (ζ + 2πi) = h • τ ζ`.
-/

namespace ComplexPoint.Cover

variable {B : M.Cover} {Q : Type} [Group Q] {q : B.group →* Q}

variable (B) in
/-- The b-divisor `D` *bounds the poles* of the map `f` on the universal cover: on each lift of an
arc with valuation `v` and parameter `s = exp ζ → 0` it is `O(|s| ^ (-D v))`. A regular function
that is a section of `D` is an example. -/
def HasPolesLE {V : Type} [Norm V] (f : B.Y → V) (D : CartierBDivisor k F) : Prop :=
  ∀ ⦃c : ComplexPoint.Arc M.ring⦄ ⦃h : B.group⦄ ⦃τ⦄, IsArcLift B c.point h τ →
    (f ∘ τ) =O[atBot.comap re] (‖exp ·‖ ^ (-D c.valuation))

variable (B) in
/-- The *analytic sections* of `D` for `q`, called sections in this file: the equivariant
holomorphic maps to `ℓ²(Q)` (`IsHolomorphicSection`) that *grow slowly*, `O(√(1 + ‖ξ‖))`, and whose
poles `D` bounds. Slow growth imitates a pole of at most half the divisor of poles of `ξ`. If `Q` is
the group of a Galois cover and `2 D` is at most the divisor of poles of `ξ`, the vectors of
conjugates of the rational sections of `D` on the cover are examples
(`ell_le_finrank_sections`). -/
noncomputable def sections (q : B.group →* Q) (D : CartierBDivisor k F) :
    Submodule ℂ (B.Y → ℓ²(Q, ℂ)) where
  carrier := {Φ | B.p.IsHolomorphicSection q Φ ∧ (Φ =O[⊤] fun y ↦ √(1 + ‖B.p y‖)) ∧
    B.HasPolesLE Φ D}
  add_mem' := fun ⟨hΦ, slow, poles⟩ ⟨hΨ, slow', poles'⟩ ↦ ⟨⟨hΦ.1.add hΨ.1, by simp [hΦ.2, hΨ.2]⟩,
    slow.add slow', fun _ _ _ lift ↦ (poles lift).add (poles' lift)⟩
  zero_mem' := ⟨⟨RiemannDomain.holomorphic_const 0, by simp⟩, isBigO_zero ..,
    fun _ _ _ _ ↦ isBigO_zero ..⟩
  smul_mem' c _ := fun ⟨hΦ, slow, poles⟩ ↦
    ⟨⟨(RiemannDomain.holomorphic_const c).smul hΦ.1, by simp [hΦ.2]⟩,
      slow.const_smul_left c, fun _ _ _ lift ↦ (poles lift).const_smul_left c⟩

/-- **A zero lowers the bound for the poles.** If `D` bounds the poles of a map that is `O(‖g‖ ^ t)`
for a family `g` of regular functions, then so does `min (D, t [g])`. Here `[g]` is the hyperplane
divisor of `g`, which is negative at the common zeros of `g`. -/
theorem HasPolesLE.inf_nsmul {V α : Type} [Norm V] [Fintype α] {Φ : B.Y → V}
    (poles : B.HasPolesLE Φ D) {g : α → M.ring} {t : ℕ} (bound : Φ =O[⊤] (‖B · ∘ g‖ ^ t)) :
    B.HasPolesLE Φ (D ⊓ t • hyperplaneDivisor k (g · : α → F)) := by
  intro γ _ τ lift
  let H := hyperplaneDivisor k (g · : α → F)
  have size : (fun ζ ↦ B (τ ζ) ∘ g) =O[atBot.comap re] (‖exp ·‖ ^ (-H γ.valuation)) :=
    isBigO_pi.2 fun b ↦ γ.isBigO_rpow lift.lifts (mem_sections_hyperplaneDivisor b)
  rw [inf_apply, min_def]
  split
  · exact poles lift
  · calc (Φ ∘ τ) =O[_] fun ζ ↦ (‖exp ζ‖ ^ (-H γ.valuation)) ^ t :=
          (bound.comp_tendsto tendsto_top).trans (size.norm_left.pow t)
      _ = _ := by simp [H, ← Real.rpow_mul_natCast, mul_comm]

/-- **A bound for the poles is uniform.** Let `f s` be sections of `D` with values in `ℓ²(Q s)`
whose norms are at most one continuous function `h`. Then `D` bounds the poles of each map `Φ`
whose norm is at most the supremum of their norms. -/
theorem HasPolesLE.of_le_iSup {ι V : Type} [Nonempty ι] [Norm V] {Q : ι → Type} [∀ s, Group (Q s)]
    {q : ∀ s, B.group →* Q s} {f : ∀ s, _ → ℓ²(Q s, ℂ)} (mem : ∀ s, f s ∈ B.sections (q s) D)
    {h : C(B.Y, ℝ)} (le : ∀ s z, ‖f s z‖ ≤ h z)
    {Φ : B.Y → V} (Φ_le : ∀ z, ‖Φ z‖ ≤ ⨆ s, ‖f s z‖) : B.HasPolesLE Φ D := by
  -- On a line `re ζ = a` far to the left all norms are at most the bound `C` for `h` on one period.
  intro γ g τ lift
  choose hf _ poles using mem
  obtain ⟨a, -, holomorphic : ∀ ⦃ζ : ℂ⦄, ζ.re ≤ a → B.p.IsHolomorphicAt τ ζ⟩ :=
    (atBot_basis.comap re).eventually_iff.1 <|
      (lift.map continuous_id B.branch.2.symm fun _ ↦ rfl).eventually_isHolomorphicAt
        fun i ↦ (γ.represents (M.coord i)).meromorphicAt
  have periodic (s) : HasPeriodicNorm (f s ∘ τ) a := (hf s).hasPeriodicNorm lift.turn holomorphic
  let bound (t : ℝ) := h (τ (a + t * Complex.I))
  obtain ⟨C, le_C⟩ : BddAbove (bound '' .Icc 0 (2 * π)) :=
    have := lift.continuous
    isCompact_Icc.bddAbove_image (Continuous.continuousOn (by fun_prop))
  have line (s) : ∀ w, w.re = a → ‖f s (τ w)‖ ≤ C :=
    (periodic s).norm_le_of_period (ζ := a) fun t ht ↦ (le ..).trans (le_C ⟨t, ht, rfl⟩)
  -- This bounds all `f s` to the left of the line, hence also `Φ`.
  refine .of_const_mul_right (c := C * rexp (D γ.valuation * a)) (.of_norm_eventuallyLE ?_)
  filter_upwards [tendsto_comap.eventually_le_atBot a] with ζ hζ
  calc ‖Φ (τ ζ)‖ ≤ ⨆ s, ‖f s (τ ζ)‖ := Φ_le _
    _ ≤ C * rexp (D γ.valuation * a) * ‖exp ζ‖ ^ (-D γ.valuation) :=
        ciSup_le fun s ↦ (periodic s).norm_le_mul_rpow (poles s lift) (line s) hζ

/-! ### Sampling and counting -/

variable (B) in
/-- **Sampling.** Finitely many points of the universal cover control all analytic sections
(`sections`). There are a finite set `T` and a continuous `h` such that a section of norm at most
`C` on `T` has norm at most `C h`. The point is that `T` and `h` depend neither on the homomorphism
`q` nor on `D`. -/
theorem exists_finset_norm_le : ∃ T : Finset B.Y, T.Nonempty ∧ ∃ h : C(B.Y, ℝ),
    ∀ {Q : Type} [Group Q] {q : B.group →* Q} {D C}, ∀ Φ ∈ B.sections q D,
      (∀ y ∈ T, ‖Φ y‖ ≤ C) → ∀ z, ‖Φ z‖ ≤ C * h z := by
  -- The exponent of growth is below one, so a bound on a whole fibre over `ℂ^σ` is enough.
  classical
  obtain ⟨o⟩ : Nonempty B.Y := inferInstance
  obtain ⟨h, bound⟩ :=
    B.p.exists_norm_le_mul_of_fibre (δ := 1 / 2) (n := 1) (by norm_num) (by norm_num) o
  -- Take one point above each point of the fibre of the model, on which the norm is a function.
  let T := (finite_fiber M.finiteEtale (B.p o)).toFinset.image (surjInv B.surjective)
  have mem (γ : deck B.p) : surjInv B.surjective (B (γ • o)) ∈ T :=
    Finset.mem_image_of_mem _ (by simp [B.branch.apply_eq])
  refine ⟨T, ⟨_, mem 1⟩, h, fun {_ _ _ _ C} Φ ⟨hΦ, slow, _⟩ le ↦ ?_⟩
  have fibre (γ : deck B.p) : ‖Φ (γ • o)‖ ≤ C :=
    (B.factorsThrough (‖Φ ·‖) hΦ.norm_smul (surjInv_eq ..).symm).trans_le (le _ (mem γ))
  -- The Schwarz lemma is used to first order: `Φ - Φ y` vanishes at each point `y` of the fibre.
  have order (γ : deck B.p) :
      VanishesToOrder (fun η ↦ Φ (γ • B.p.sheet o η) - Φ (γ • o)) (B.p o) 1 := by
    simpa [VanishesToOrder] using (B.p.holomorphic_comp_smul hΦ.1 γ o).differentiableAt.isBigO_sub
  exact bound hΦ.1 (by simpa only [Real.sqrt_eq_rpow] using slow) fibre order

/-- **Counting.** Let a finite set `T` control a space `V` of maps to `ℓ²(Q)`: a member of norm at
most `C` on `T` has norm at most `C h`. Then `V` has finite dimension, and some member of norm at
most `h` has a coordinate of size at least `dim V / (#T #Q)` on `T`. This keeps a limit of such
maps from being zero. -/
theorem _root_.Submodule.finite_and_exists_finrank_le_mul_norm {Y Q : Type} [Fintype Q] [Nonempty Q]
    {V : Submodule ℂ (Y → ℓ²(Q, ℂ))} {T : Finset Y} (ne : T.Nonempty) {h : Y → ℝ}
    (controls : ∀ {C}, ∀ Φ ∈ V, (∀ y ∈ T, ‖Φ y‖ ≤ C) → ∀ z, ‖Φ z‖ ≤ C * h z) :
    Module.Finite ℂ V ∧ ∃ Φ ∈ V, (∀ z, ‖Φ z‖ ≤ h z) ∧
      ∃ i, ∃ y : T, (finrank ℂ V : ℝ) ≤ T.card * ‖Φ y i‖ * Fintype.card Q := by
  -- The values on `T` embed `V` in a Euclidean space, since their norm bounds the map.
  let v : V →ₗ[ℂ] EuclideanSpace ℂ (T × Q) :=
    { toFun Φ := .toLp 2 fun x ↦ Φ.1 x.1 x.2, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have bound {C} (Φ : V) (le : ‖v Φ‖ ≤ C) : ∀ z, ‖Φ.1 z‖ ≤ C * h z :=
    controls _ Φ.2 fun y hy ↦
      calc ‖Φ.1 y‖ = √(∑ i, ‖v Φ (⟨y, hy⟩, i)‖ ^ 2) :=
            (equiv_lpPiLp_norm _).symm.trans (EuclideanSpace.norm_eq _)
        _ ≤ C := by
            grw [← le, EuclideanSpace.norm_eq, Fintype.sum_prod_type,
              ← Finset.single_le_sum (fun _ _ ↦ by positivity) (Finset.mem_univ ⟨y, hy⟩)]
  have injective : Injective v :=
    (injective_iff_map_eq_zero v).2 fun Φ zero ↦ Subtype.ext <| funext <| by
      simpa using bound Φ (norm_le_zero_iff.2 zero)
  -- Take a short vector with a large coordinate.
  have := ne.to_subtype
  obtain ⟨_, ⟨Φ, rfl⟩, short, ⟨y, i⟩, large⟩ := v.range.exists_finrank_le_card_mul_norm
  refine ⟨.of_injective v injective, Φ, Φ.2, by simpa using bound Φ short, i, y, ?_⟩
  simpa [LinearMap.finrank_range_of_inj injective, mul_right_comm] using! large

variable [Fintype Q]

instance : Module.Finite ℂ (B.sections q D) :=
  have ⟨_, ne, _, controls⟩ := B.exists_finset_norm_le
  (Submodule.finite_and_exists_finrank_le_mul_norm ne controls).1

variable {n : ℕ} {ξ : Fin n → F} {M : EtaleModel k ξ} {B : M.Cover} {q : B.group →* Q}

/-- Vanishing to order `t` at a point imposes at most `#Q * C(t + n - 1, n)` linear conditions on
sections, in dimension `n`: one for each coordinate and each monomial of degree below `t`. So this
number bounds the loss of dimension from `D` to `D'`, if the sections of `D` with such a zero are
sections of `D'`. -/
theorem finrank_le_add_of_vanishesToOrder {D' z t} (mem : ∀ Φ ∈ B.sections q D,
      VanishesToOrder (Φ ∘ B.p.sheet z) (B.p z) t → Φ ∈ B.sections q D') :
    finrank ℂ (B.sections q D) ≤
      finrank ℂ (B.sections q D') + Fintype.card Q * (t + n - 1).choose n := by
  -- A map vanishes at `z` if its coordinates `g i` on the sheet through `z` do.
  set V := B.sections q D
  set W := B.sections q D'
  let g (i : Q) : (_ → ℓ²(Q, ℂ)) →ₗ[ℂ] _ :=
    { toFun Φ x := Φ (B.p.sheet z x) i, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have analytic (i Φ) (hΦ : Φ ∈ V) : AnalyticAt ℂ (g i Φ) (B.p z) :=
    ((lp.evalCLM ℂ (fun _ ↦ ℂ) 2 i).analyticAt _).comp (hΦ.1.holomorphic _)
  have vanishes (Φ) (hΦ : Φ ∈ V) (zeros : ∀ i, VanishesToOrder (g i Φ) (B.p z) t) : W.mkQ Φ = 0 :=
    (Submodule.Quotient.mk_eq_zero W).2 (mem Φ hΦ (lp.isBigO_of_forall zeros))
  -- So the image of `V` modulo `W` has at most this dimension.
  refine finrank_le_of_rank_le ?_
  calc Module.rank ℂ V = Module.rank ℂ ↥(V ⊓ W) + Module.rank ℂ (V.map W.mkQ) := by
        rw [← W.mkQ.rank_map_add_rank_inf_ker V, W.ker_mkQ, add_comm]
    _ ≤ _ := by
        grw [rank_map_le_mul_choose_of_vanishesToOrder g analytic vanishes,
          Submodule.rank_mono inf_le_right, ← finrank_eq_rank, Nat.cast_add, Fintype.card_fin]

/-! ### The limit -/

variable {G : Type} [Group G] {ρ : B.group →* G} {c : ℝ}

variable (B ρ) in
/-- The b-divisor `D` has *many sections* for `ρ : π₁ → G`, with density `c`: for each finite
`T ⊆ G` there is a homomorphism `q` from `G` to a finite group `Q` that is injective on `T`, and for
which the analytic sections of `D` have dimension at least `c #Q`. As `T` grows, the groups `Q`
approximate `G`, and the slow growth allows a limit of the maps. -/
def HasManySections (D : CartierBDivisor k F) (c : ℝ) : Prop :=
  ∀ T : Finset G, ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (q : G →* Q), Set.InjOn q T ∧
    c * Fintype.card Q ≤ finrank ℂ (B.sections (q.comp ρ) D)

namespace HasManySections

variable (many : B.HasManySections ρ D c)
include many

/-- **Limit sections** (Kazhdan's argument). If `D` has many sections with a density `c > 0`
(`HasManySections`), there is an equivariant holomorphic map `Φ ≠ 0` from the universal cover to
`ℓ²(G)` whose poles `D` bounds. It is a limit of sections for finite quotients of `G` that separate
more and more elements. -/
theorem exists_ne_zero (pos : 0 < c) :
    ∃ Φ ≠ 0, B.p.IsHolomorphicSection ρ Φ ∧ B.HasPolesLE Φ D := by
  -- Take sections `f S` of norm at most `h`, with a large coordinate `i S` on a finite set `T`.
  classical
  choose Q _ _ q injOn large using many
  obtain ⟨T, ne, h, controls⟩ := B.exists_finset_norm_le
  choose f mem le i mass using fun S ↦ (Submodule.finite_and_exists_finrank_le_mul_norm
    (V := B.sections ((q S).comp ρ) D) ne controls).2
  replace mass (S) : ∃ y : T, c ≤ T.card * ‖f S y (i S)‖ :=
    (mass S).imp fun y le ↦ le_of_mul_le_mul_right ((large S).trans le) (by positivity)
  have hf (S) : B.p.IsHolomorphicSection ((q S).comp ρ) (f S) := (mem S).1
  -- The supremum of their norms is locally bounded.
  have bounded (z) : (𝓝 z).IsBoundedUnder (· ≤ ·) (⨆ S, ‖f S ·‖) :=
    (h.continuous.tendsto z).isBoundedUnder_le.mono_le (.of_forall fun w ↦ ciSup_le (le · w))
  -- Centre them at `i S`. For `g ∈ S` the `u S z g` are distinct coordinates of `f S z`.
  let u (S z g) := f S z (q S g * i S)
  have hu (g S) : B.p.Holomorphic (u S · g) :=
    fun z ↦ ((lp.evalCLM ℂ (fun _ ↦ ℂ) 2 _).analyticAt _).comp ((hf S).1 z)
  have sum_le (S₀) : ∀ᶠ S in atTop, ∀ z, √(∑ g ∈ S₀, ‖u S z g‖ ^ 2) ≤ ⨆ S, ‖f S z‖ := by
    filter_upwards [eventually_ge_atTop S₀] with S subset z
    have distinct : InjOn (q S · * i S) S₀ := by simpa [InjOn] using (injOn S).mono subset
    calc _ = √(∑ j ∈ S₀.image (q S · * i S), ‖f S z j‖ ^ 2) := by rw [Finset.sum_image distinct]
      _ ≤ ‖f S z‖ := Real.sqrt_le_iff.2
          ⟨norm_nonneg _, by simpa using lp.sum_rpow_le_norm_rpow (by simp) (f S z) _⟩
      _ ≤ _ := le_ciSup ⟨_, forall_mem_range.2 (le · z)⟩ S
  -- So they have a limit `Φ` as `S` grows along an ultrafilter, by Montel's theorem.
  -- Its norm is at most the supremum, so `D` bounds its poles.
  let 𝒰 : Ultrafilter (Finset G) := .of atTop
  obtain ⟨Φ, hΦ, lim : ∀ g z, Tendsto (u · z g) 𝒰 (𝓝 (Φ z g)), norm_le⟩ :=
    B.p.exists_holomorphic_lp bounded hu (Ultrafilter.of_le _ <| sum_le ·)
  refine ⟨Φ, ?_, ⟨hΦ, fun γ g z ↦ ?_⟩, .of_le_iSup mem le norm_le⟩
  · -- At one point of `T` the lower bound holds for almost all `S`. It passes to the limit.
    obtain ⟨y, mass⟩ := 𝒰.eventually_exists_iff.1 (.of_forall mass)
    have mass_limit : c ≤ T.card * ‖Φ y 1‖ :=
      ge_of_tendsto ((lim ..).norm.const_mul _) (by simpa [u] using! mass)
    rintro rfl
    simp [pos.not_ge] at mass_limit
  · -- So does the rule for the deck transformations.
    have moved (S) : u S (γ • z) (ρ γ * g) = u S z g := by
      simpa [u, mul_assoc] using (hf S).smul_apply γ _ z
    exact tendsto_nhds_unique (lim ..) (by simpa only [moved] using lim g z)

/-- **Blowing up a point.** Let `D` have many sections with density `c`, on a model of dimension
`n > 0`. Let `χ` be a `k`-point of the model and `t > 0`. Then there is a nonzero family `g` of
regular functions that vanish at `χ` such that `min (D, t [g])` has many sections with density
`c - (t + n - 1).choose n`. The loss is the number of monomials of degree below `t` in `n`
variables: the conditions on each coordinate of a map for a zero of order `t` above `χ`. -/
theorem exists_blowUp [NeZero n] (χ : M.ring →ₐ[k] k) {t : ℕ} (ht : t ≠ 0) :
    ∃ (α : Type) (_ : Fintype α) (g : α → M.ring), (g · : α → F) ≠ 0 ∧ (∀ a, χ (g a) = 0) ∧
      B.HasManySections ρ (D ⊓ t • hyperplaneDivisor k (g · : α → F))
        (c - (t + n - 1).choose n) := by
  -- Let `z` lie above `χ`. Take a family `g` whose norm measures the distance from `χ`.
  obtain ⟨z, above⟩ := B.surjective ((Algebra.ofId k ℂ).comp χ)
  obtain ⟨α, _, g, ne, vanishes, global⟩ := M.exists_family_vanishing_only_at above.symm
  refine ⟨α, ‹_›, g, ne, vanishes, fun T ↦ ?_⟩
  obtain ⟨Q, _, _, q, injOn, large⟩ := many T
  refine ⟨Q, _, ‹_›, q, injOn, ?_⟩
  -- Count the conditions for a zero. It is then enough that a section `Φ` of `D` with a zero of
  -- order `t` at `z` is `O(‖g‖ ^ t)`.
  suffices finrank ℂ (B.sections (q.comp ρ) D) ≤
      finrank ℂ (B.sections (q.comp ρ) (D ⊓ t • hyperplaneDivisor k (g · : α → F))) +
        Fintype.card Q * (t + n - 1).choose n by
    grw [sub_mul, sub_le_iff_le_add, large, mul_comm]
    exact_mod_cast this
  refine B.finrank_le_add_of_vanishesToOrder (z := z) fun Φ ⟨hΦ, slow, poles⟩ zero ↦ ?_
  suffices bound : Φ =O[⊤] (‖B · ∘ g‖ ^ t) from ⟨hΦ, slow, poles.inf_nsmul bound⟩
  -- Its norm is a function `f` on the model, with a zero of order `t` at `χ` and growth of
  -- degree at most `t`. Both bounds descend from the cover, where `B.p` gives the coordinates `p`.
  set p := M.etale.domain
  have coord (y) : p (B y) = B.p y := B.branch.apply_eq y
  obtain ⟨f, hf : (‖Φ ·‖) = f ∘ B⟩ :=
    (factorsThrough_iff _).1 (B.factorsThrough (‖Φ ·‖) hΦ.norm_smul)
  have near : f =O[𝓝 (B z)] (‖p · - p (B z)‖ ^ t) := by
    have on_cover : Φ =O[𝓝 z] (‖B.p · - B.p z‖ ^ t) :=
      (zero.comp_tendsto (B.p.continuous.tendsto z)).congr'
        ((B.p.eventually_sheet_apply z).mono fun _ ↦ congrArg Φ) .rfl
    rw [← B.branch.isLocalHomeomorph.map_nhds_eq, isBigO_map, ← hf]
    simpa only [Function.comp_def, coord] using on_cover.norm_left
  have far : f =O[⊤] fun x ↦ (1 + ‖p x‖) ^ t := by
    have on_cover : Φ =O[⊤] fun y ↦ (1 + ‖B.p y‖) ^ t := slow.trans <| .of_norm_le fun y ↦
      calc ‖√(1 + ‖B.p y‖)‖ ≤ 1 + ‖B.p y‖ := by simp [abs_of_nonneg, Real.sqrt_le_self_iff]
        _ ≤ (1 + ‖B.p y‖) ^ t := le_self_pow₀ (by simp) ht
    rw [← B.surjective.filter_map_top, isBigO_map, ← hf]
    simpa only [Function.comp_def, coord] using on_cover.norm_left
  have on_model : f =O[⊤] (‖· ∘ g‖ ^ t) := global near far
  rw [← isBigO_norm_left, hf]
  exact on_model.comp_tendsto tendsto_top

end HasManySections

end ComplexPoint.Cover
