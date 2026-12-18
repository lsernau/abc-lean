import Lib.Padic.Field.Generic
import Lib.PowerSeries.Adic

/-!
# A maximum principle on the `p`-adic disc for constructions that commute with ultraproducts

This file carries a constraint on values from the boundary of the `p`-adic unit disc to all its
points, in analogy with the known maximum modulus principle for bounded analytic functions. Let
`F`, `K`, `L` be complete algebraically closed fields over `ℚ_p`, with valuation rings `F°`, `K°`,
`L°` (norm at most one). A *point* of a ring `R` is a ring map `R → K°`. A point `e : F°⟦X⟧ → K°`
of the disc over `F` lies on the *rim* if `e X` is a unit; its *constants* are the image of `F°`.

Attach to each point `e` a set `Val K e` of finite tuples in `K°`, its *values*, in a *natural* way:
compatibly with ultraproducts of the fields `K` (`IsNatural`). If all entries have norm less than
one and the values on the rim come from a closed set `T` of tuples in `F°`, then so do all values
(`IsNatural.mem_image_of_isClosed`). The idea: off the rim a deformation increases the distance of
an element to the constants (`IsMovable.exists_limit`). So entries of values are constants, and each
nonempty closed and open set of points, such as those with a value in a given ball of constants,
meets the rim (`exists_isUnit_X`). A property that passes from rims to centres of discs passes from
the Gauss points of a polydisc to its centre (`centre_of_forall_gaussPoint`). Read by
`Crystalline.MaximumPrincipleBdR` and `Crystalline.Main`.
-/

open Filter Topology

noncomputable section

namespace CompleteField

open IsUltrametricDist Metric PowerSeries

variable {p : ℕ} {R ι : Type} [CommRing R] {F K L : CompleteField p} {e : F.ring⟦X⟧ →+* K.ring}
  {V V' : CompleteField p → Type}

/-! ### Natural constructions -/

variable (V) in
/-- A notion of limit for families of elements of sets `V K`, one set for each complete field `K`.
For each embedding `π` of an ultraproduct of fields `K s` in a field `L` (`Limit`) it says when
`b ∈ V L` is a limit of a family `c s ∈ V (K s)`. For tuples in `K°` the limit is the image of the
family under `π`, entry by entry. It is a parameter of `IsNatural`. -/
abbrev Convergence : Type 1 :=
  ∀ {I} {𝒰 : Ultrafilter I} {K L}, Limit 𝒰 K L → (∀ s, V (K s)) → V L → Prop

/-- Let a set `Val K x ⊆ V K` of *values* be given for each complete field `K` and each point
`x : R → K°`. Given an embedding `π` of an ultraproduct of fields `K s` in `L`, points `x s` over
the `K s` have the limit point `f ↦ lim x s f` over `L`. We call `Val` *natural* if each family of
values at the `x s` tends to a value at the limit point, and each value there arises so. This takes
the place of analyticity in the maximum principle. The model is the set of values of a bounded
analytic function on the fibre over `x` of a finite cover; the simplest case is
`Val K x = {x f}` for a fixed `f ∈ R`, with `V K = K°`. -/
structure IsNatural (Tends : Convergence V) (Val : ∀ K, (R →+* K.ring) → Set (V K)) : Prop where
  /-- A family of values at the points `x s` has a limit, which is a value at the limit point. -/
  exists_limit {I} {𝒰 : Ultrafilter I} {K L} (π : Limit 𝒰 K L) {x} {c : ∀ s, V (K s)} :
    (∀ s, c s ∈ Val _ (x s)) → ∃ b ∈ Val L (π.ring.comp (.pi x)), Tends π c b
  /-- Each value at the limit point is the limit of a family of values at the points `x s`. -/
  exists_converges {I} {𝒰 : Ultrafilter I} {K L} (π : Limit 𝒰 K L) {x b} :
    b ∈ Val L (π.ring.comp (.pi x)) → ∃ c, (∀ s, c s ∈ Val _ (x s)) ∧ Tends π c b

section

variable {Tends : Convergence V} {Val} (h : IsNatural (R := R) Tends Val)
include h

/-- Naturality passes along a ring map `ℓ : R → S`: the sets of values at the points `e ∘ ℓ` of `R`
are natural in the point `e` of `S`. -/
theorem IsNatural.comp {S : Type} [CommRing S] (ℓ : R →+* S) :
    IsNatural Tends fun K e ↦ Val K (e.comp ℓ) :=
  ⟨fun π ↦ h.exists_limit π, fun π ↦ h.exists_converges π (x := fun _ ↦ .comp _ ℓ)⟩

/-- Naturality passes to the image under a correspondence `Φ`, which may depend on the point. Let
each value at `x` be related to some element (`total`), and let `Φ` be continuous: if `c s` tends to
`b` for `Tends`, then elements related to the `c s` tend for `Tends'` to each element related to
`b`. Then the sets of elements related to some value are natural for `Tends'`. -/
theorem IsNatural.image (Tends' : Convergence V') {Φ : ∀ {K}, (R →+* K.ring) → V K → V' K → Prop}
    (total : ∀ K x, ∀ c ∈ Val K x, ∃ y, Φ x c y)
    (continuous : ∀ {I} {𝒰 : Ultrafilter I} {K L} (π : Limit 𝒰 K L) x c b (y : ∀ s, V' (K s)) z,
      Tends π c b → (∀ s, Φ (x s) (c s) (y s)) → Φ (π.ring.comp (.pi x)) b z → Tends' π y z) :
    IsNatural Tends' fun K x ↦ {y | ∃ c ∈ Val K x, Φ x c y} where
  exists_limit π x y mem := by
    choose c mem partner using mem
    obtain ⟨b, hb, tends⟩ := h.exists_limit π mem
    obtain ⟨z, hz⟩ := total _ _ b hb
    exact ⟨z, ⟨b, hb, hz⟩, continuous π x c b y z tends partner hz⟩
  exists_converges π x z := fun ⟨b, hb, hz⟩ ↦ by
    obtain ⟨c, mem, tends⟩ := h.exists_converges π hb
    choose y partner using fun s ↦ total _ _ _ (mem s)
    exact ⟨y, fun s ↦ ⟨_, mem s, partner s⟩, continuous π x c b y z tends partner hz⟩

end

/-! ### Points of the disc -/

/-- The distance of `y` to the image of `ι` is the greatest lower bound of the `‖y - ι a‖`. -/
theorem le_infDist_range {ι : R →+* K.ring} {y r} :
    r ≤ infDist y (.range ι) ↔ ∀ a, r ≤ ‖y - ι a‖ := by
  simp only [le_infDist (Set.range_nonempty ι), Set.forall_mem_range, dist_eq_norm]

theorem infDist_range_le_norm (ι : R →+* K.ring) (y) : infDist y (.range ι) ≤ ‖y‖ := by
  simpa using le_infDist_range (ι := ι).1 le_rfl 0

/-- If `y` is nearer to `x` than the set `S` is, then `x` and `y` have the same distance to `S`. -/
theorem infDist_eq_of_norm_sub_lt {x y : K.ring} {S} (near : ‖x - y‖ < infDist x S) :
    infDist y S = infDist x S := by
  -- They have the same distance to each `z ∈ S`, as `‖x - y‖ < ‖x - z‖`.
  simp only [infDist_eq_iInf (s := S), dist_eq_norm]
  refine iInf_congr fun z ↦ norm_eq_of_norm_sub_lt ?_
  simpa [norm_sub_rev y, dist_eq_norm] using near.trans_le (infDist_le_dist_of_mem z.2)

/-- For an embedding `j : F° → K°` and an element `y` of norm less than one there is exactly one
point `F°⟦X⟧ → K°` that restricts to `j` and takes `X` to `y`. -/
theorem existsUnique_point (j : F.ring →+* K.ring) {y : K.ring} (small : ‖y‖ < 1) :
    ∃! e : F.ring⟦X⟧ →+* K.ring, e.comp C = j ∧ e X = y := by
  have := NormedField.isAdicComplete_span small
  simpa [Unique.forall_iff] using! MvPowerSeries.existsUnique_eval (I := .span {y}) j
    fun _ : Unit ↦ Ideal.mem_span_singleton_self y

/-- Let `e` be a point with `‖e X‖ < 1` whose restriction to `F°` is the limit of embeddings `j s`
and whose coordinate `e X` is the limit of elements `y s`. Then `e` is the limit of points `e' s`
that restrict to `j s` and have the coordinate `y s` for `𝒰`-almost all `s`. This lifts a
deformation of the constants and the coordinate to a deformation of the point. -/
theorem exists_eq_comp_pi {I} {𝒰 : Ultrafilter I} {K'} (π : Limit 𝒰 K' K) (j) {y}
    (inside : ‖e X‖ < 1) (constants : e.comp C = π.ring.comp (.pi j))
    (coordinate : π.ring y = e X) : ∃ e', e = π.ring.comp (.pi e') ∧
      (fun s ↦ (e' s).comp C) = j ∧ ∀ᶠ s in 𝒰, e' s X = y s := by
  -- Take the centre of the disc where `y s` is not small.
  have point (s) : ∃ e' : F.ring⟦X⟧ →+* _, e'.comp C = j s ∧ (‖y s‖ < 1 → e' X = y s) := by
    by_cases small : ‖y s‖ < 1
    · simpa only [small, true_imp_iff] using (existsUnique_point (j s) small).exists
    · exact ⟨(j s).comp constantCoeff, rfl, (absurd · small)⟩
  choose e' constants' coordinate' using point
  obtain rfl := funext constants'
  have agree : ∀ᶠ s in 𝒰, e' s X = y s :=
    ((π.tendsto y).eventually_lt_const (by rwa [coordinate])).mono coordinate'
  -- The limit of these points has the same constants and the same coordinate as `e`.
  have limit : π.ring.comp (.pi e') X = e X := (π.congr agree).trans coordinate
  exact ⟨e', (existsUnique_point _ inside).unique ⟨constants, rfl⟩ ⟨rfl, limit⟩, rfl, agree⟩

variable [Fact p.Prime]

theorem isometry (f : K.ring →+* L.ring) : Isometry f :=
  AddMonoidHomClass.isometry_of_norm f (norm_apply f)

/-- An embedding `f` of valuation rings preserves the distance to the image of `ι`. -/
theorem infDist_range_comp (f : K.ring →+* L.ring) (ι : R →+* K.ring) (y) :
    infDist (f y) (.range (f.comp ι)) = infDist y (.range ι) := by
  rw [f.coe_comp, Set.range_comp, infDist_image (isometry f)]

/-- The constants of a point form a closed set. -/
theorem isClosed_range (j : F.ring →+* K.ring) : IsClosed (Set.range j) :=
  have : CompleteSpace F.ring := (isClosed_le continuous_norm continuous_const).completeSpace_coe
  (isometry j).isClosedEmbedding.isClosed_range

/-- If the limit of constants `j s (t s)` is the constant given by `t'`, then `t s` tends to
`t'`. -/
theorem Limit.tendsto_of_eq {I} {𝒰 : Ultrafilter I} {K'} (π : Limit 𝒰 K' K)
    {j : ∀ s, F.ring →+* (K' s).ring} {t t'} (eq : (π.ring fun s ↦ j s (t s)) = π.ring (j · t')) :
    Tendsto t 𝒰 (𝓝 t') := tendsto_iff_norm_sub_tendsto_zero.2 <| by
  simpa only [eq, sub_self, norm_zero, ← map_sub (j _), norm_apply] using
    π.tendsto_sub (fun s ↦ j s (t s)) (j · t')

/-- A point `e` off the rim factors through a point `e₁` over a subfield `K₁` of `K` (in the
proof, the completed algebraic closure of `F(e X)`) in which the coordinate `e₁ X` and a dense set
of elements of `K₁°` are *movable* (`IsMovable`): embeddings over `F` take such an element to each
element of an extension with the same distances to the constants. -/
theorem exists_comp_eq_of_not_isUnit (off : ¬IsUnit (e X)) :
    ∃ (K₁ : CompleteField p) (e₁ : _ →+* K₁.ring) (f : _ →+* _), f.comp e₁ = e ∧ ‖e₁ X‖ < 1 ∧
      IsMovable (e₁.comp C) (e₁ X) ∧ Dense {g | IsMovable (e₁.comp C) g} := by
  have inside : ‖e X‖ < 1 := LE.le.lt_of_ne (e X).2 (isUnit_iff.not.1 off)
  obtain ⟨K₁, i, y, f, constants, coordinate, movable, dense⟩ :=
    exists_dense_isMovable (e.comp C) (e X)
  have small : ‖y‖ < 1 := by rwa [← norm_apply f, coordinate]
  -- Let `e₁` be the point over `K₁` with the constants `i` and the coordinate `y`.
  obtain ⟨e₁, rfl, rfl⟩ : ∃ e₁ : _ →+* K₁.ring, e₁.comp C = i ∧ e₁ X = y :=
    (existsUnique_point i small).exists
  -- A point off the rim is determined by its constants and its coordinate.
  have factors : f.comp e₁ = e :=
    (existsUnique_point (e.comp C) inside).unique ⟨constants, coordinate⟩ ⟨rfl, rfl⟩
  exact ⟨K₁, e₁, f, factors, small, movable, dense⟩

/-- **Deformation.** A movable element is, after an embedding, a limit of elements that are farther
from the constants. Let `g ∈ K°` have distance less than one to the image of `ι : F° → K°`, and let
it be conjugate over `F` to each element of an extension with the same distances to the elements of
this image (`IsMovable`). Then there are fields `K' n` with embeddings `ι' n` of `F°` and elements
`g' n` that are farther from the image of `ι' n` than `g` is from that of `ι`, and a field `L` that
receives `K` by `σ` and the ultraproduct of the `K' n` by `π`, such that `σ ∘ ι` and `σ g` are
the limits of the `ι' n` and the `g' n`. Moreover each element of `L` of norm less than one is the
limit of a family, so that the coordinate of a point off the rim is a limit too. -/
theorem IsMovable.exists_limit {ι : F.ring →+* K.ring} {g} (movable : IsMovable ι g)
    (small : infDist g (.range ι) < 1) :
    ∃ (K' : _) (L : CompleteField p) (π : Limit (.of atTop) K' L) (σ : K.ring →+* L.ring)
      (ι' g' : _), (∀ x, ‖x‖ < 1 → ∃ y, π.ring y = x) ∧ σ.comp ι = π.ring.comp (.pi ι') ∧
        σ g = π.ring g' ∧ ∀ n : ℕ, infDist g (.range ι) < infDist (g' n) (.range (ι' n)) := by
  -- Add to `g` Gauss points `a n` over `K` (`‖a n - b‖ = max (r n) ‖b‖` for `b ∈ K°`) whose radii
  -- `r n` decrease to the distance of `g` to the constants.
  obtain ⟨r, -, between, radii⟩ := exists_seq_strictAnti_tendsto' small
  choose K' j a gauss using fun n ↦
    K.exists_norm_sub_eq_max (infDist_nonneg.trans_lt (between n).1) (between n).2.le
  let g' (n) := a n + j n g
  have moved (n b) : ‖g' n - j n (ι b)‖ = max (r n) ‖g - ι b‖ := by
    rw [norm_sub_rev g, ← gauss, map_sub, sub_sub_eq_add_sub]
  -- The limit has the same distances to the constants as `g`, so some `σ` takes `g` to it.
  have far (b) : infDist g (.range ι) ≤ ‖g - ι b‖ := le_infDist_range.1 le_rfl b
  have same (b) : Tendsto (fun n ↦ ‖g' n - j n (ι b)‖) atTop (𝓝 ‖g - ι b‖) := by
    simpa only [moved, max_eq_right (far b)] using radii.max (tendsto_const_nhds (x := ‖g - ι b‖))
  obtain ⟨L, π, onto⟩ := CompleteField.exists_limit (.of atTop) K'
  obtain ⟨σ, constants, limit⟩ := movable (π.ring.comp (.pi j)) fun b ↦
    tendsto_nhds_unique (π.tendsto_sub g' _) ((same b).mono_left (Ultrafilter.of_le _))
  exact ⟨K', L, π, σ, (j · |>.comp ι), g', onto, constants, limit, fun n ↦ (between n).1.trans_le
    (le_infDist_range.2 fun b ↦ (le_max_left ..).trans_eq (moved n b).symm)⟩

/-- A point `e` on the rim, where `e X` is a unit, takes each power series with a unit among its
coefficients to a unit. -/
theorem isUnit_of_isUnit_X_of_isUnit_coeff (rim : IsUnit (e X)) {n f} (unit : IsUnit (coeff n f)) :
    IsUnit (e f) := by
  induction n generalizing f with
  | zero => exact (isUnit_iff_constantCoeff.2 (by simpa using unit)).map e
  | succ n ih =>
    -- As `f - f(0) = X g` is a unit at `e`, so is `f` or `f(0)`.
    have sum : IsUnit (e f + -e (C (constantCoeff f))) := by
      rw [← sub_eq_add_neg, ← map_sub, sub_eq_of_eq_add (eq_X_mul_shift_add_const f), map_mul]
      exact rim.mul (ih (by simpa))
    obtain unit | unit := IsLocalRing.isUnit_or_isUnit_of_isUnit_add sum
    · exact unit
    · exact (isUnit_iff_constantCoeff.2 (.of_map (e.comp C) _ ((IsUnit.neg_iff _).1 unit))).map e

/-- **From discs to polydiscs.** Let `P` be a property of points of `R`. For each *arc*
`ℓ : R → F°⟦X⟧`, over any field `F`, let `P` hold at the centre `X = 0` if it holds at all points
where `X` is a unit. Let `τ : R → F°⟦X₁, …, X_d⟧` be a polydisc. If `P` holds at its *Gauss points*,
those that take each series with a unit among its coefficients to a unit, then it holds at its
centre. -/
theorem centre_of_forall_gaussPoint {P : ∀ K : CompleteField p, (R →+* K.ring) → Prop}
    (arc : ∀ F (ℓ : R →+* F.ring⟦X⟧), (∀ K e, IsUnit (e X) → P K (.comp e ℓ)) →
      P F (constantCoeff.comp ℓ)) {d} (τ : R →+* MvPowerSeries (Fin d) F.ring)
    (gauss : ∀ K e, (∀ f α, IsUnit (f.coeff α) → IsUnit (e f)) → P K (.comp e τ)) :
    P F (MvPowerSeries.constantCoeff.comp τ) := by
  induction d with
  | zero => exact gauss _ _ fun f α ↦ by simp [Subsingleton.elim α 0]
  | succ d ih =>
    -- Expand in the first variable. The centre is the centre of the face where it is zero.
    let ℓ := (MvPowerSeries.finSuccEquiv F.ring d).toRingHom
    have centre : MvPowerSeries.constantCoeff =
        .comp MvPowerSeries.constantCoeff (constantCoeff.comp ℓ) :=
      RingHom.ext fun f ↦ by simpa using! (f.coeff_coeff_finSuccEquiv (k := 0) (x := 0)).symm
    refine centre ▸ ih ((constantCoeff.comp ℓ).comp τ) fun K e units ↦ ?_
    -- A Gauss point `e` of the face is the centre of an arc `ℓ'` whose rim points are Gauss points.
    let ℓ' := (PowerSeries.map e).comp ℓ
    have unit (f) (α : Fin _ →₀ ℕ) (unit : IsUnit (f.coeff α)) : IsUnit (coeff (α 0) (ℓ' f)) :=
      units _ α.tail (by rwa [← α.cons_tail, ← f.coeff_coeff_finSuccEquiv] at unit)
    exact arc K (ℓ'.comp τ) fun L e' rim ↦
      gauss L (e'.comp ℓ') fun f α hf ↦ isUnit_of_isUnit_X_of_isUnit_coeff rim (unit f α hf)

/-! ### The maximum principle -/

/-- For each point `e : F°⟦X⟧ → K°` of the disc let a set `A K e ⊆ K°` be given. Let the limit
(`Limit`) of each family `y s ∈ A _ (e s)` lie in the set at the limit of the points `e s`, and
let one of the sets be nonempty. Then some `y ∈ A K e` has the largest distance to the constants
`e(F°)` of its point, among all `K`, `e` and `y`. The proofs below contradict this maximum by a
deformation. -/
theorem exists_farthest_from_constants
    {A : ∀ K : CompleteField p, (F.ring⟦X⟧ →+* K.ring) → Set K.ring}
    (closed : ∀ {I} {𝒰 : Ultrafilter I} {K L} (π : Limit 𝒰 K L) e y, (∀ s, y s ∈ A _ (e s)) →
      π.ring y ∈ A L (π.ring.comp (.pi e))) {y} (mem : y ∈ A K e) :
    ∃ K e, ∃ y ∈ A K e, ∀ K' e', ∀ y' ∈ A K' e',
      infDist y' (.range (e'.comp C)) ≤ infDist y (.range (e.comp C)) := by
  -- For each distance `δ` that occurs take a member `y δ`, and pass to the limit as `δ` grows.
  let D := {δ | ∃ K e, ∃ y ∈ A K e, infDist y (.range (e.comp C)) = δ}
  have : Nonempty D := ⟨_, K, e, y, mem, rfl⟩
  choose K e y mem eq using fun δ : D ↦ δ.2
  obtain ⟨L, π, -⟩ := exists_limit (.of atTop) K
  refine ⟨L, _, _, closed π e y mem, fun K' e' y' mem' ↦ le_infDist_range.2 fun a ↦ ?_⟩
  -- Once `δ` exceeds the distance of `y'`, so does the distance of `y δ` to the constant `a`.
  have far : ∀ᶠ δ in atTop, infDist y' (.range (e'.comp C)) ≤ ‖y δ - e δ (C a)‖ := by
    filter_upwards [eventually_ge_atTop ⟨_, K', e', y', mem', rfl⟩] with δ (le : _ ≤ δ.1)
    exact le_infDist_range.1 (le.trans_eq (eq δ).symm) a
  exact ge_of_tendsto (π.tendsto_sub ..) (far.filter_mono (Ultrafilter.of_le _))

/-- **Nonempty closed and open sets meet the rim.** Let a property `U` of the points of the disc be
closed (it holds at the limit of a family if it holds at all members) and open (if it holds at the
limit of a family along `𝒰`, it holds at `𝒰`-almost all members). If it holds at some point, then
it holds at a point, over some field, where `X` is a unit. -/
theorem exists_isUnit_X {U : ∀ K : CompleteField p, (F.ring⟦X⟧ →+* K.ring) → Prop}
    (closed : ∀ {I} {𝒰 : Ultrafilter I} {K L} (π : Limit 𝒰 K L) e,
      (∀ s, U _ (e s)) → U L (π.ring.comp (.pi e)))
    (isOpen : ∀ {I} {𝒰 : Ultrafilter I} {K L} (π : Limit 𝒰 K L) e,
      U L (π.ring.comp (.pi e)) → ∀ᶠ s in 𝒰, U _ (e s))
    (mem : U K e) : ∃ K e, U K e ∧ IsUnit (e X) := by
  -- Take a point whose coordinate has the largest distance `d` to the constants, and suppose that
  -- it is off the rim.
  let d {K : CompleteField p} (e : F.ring⟦X⟧ →+* K.ring) := infDist (e X) (.range (e.comp C))
  obtain ⟨K, e, mem, greatest⟩ : ∃ K e, U K e ∧ ∀ K' e', U K' e' → d e' ≤ d e := by
    obtain ⟨K, e, _, ⟨rfl, mem⟩, greatest⟩ := exists_farthest_from_constants
      (A := fun K e ↦ {y | y = e X ∧ U K e}) (mem := ⟨rfl, mem⟩) fun π e y mem ↦
        ⟨congrArg π.ring (funext (mem · |>.1)), closed π e (mem · |>.2)⟩
    exact ⟨K, e, mem, fun _ _ mem' ↦ greatest _ _ _ ⟨rfl, mem'⟩⟩
  by_contra! off
  -- It is the image of a point `e₁` whose coordinate is movable, so the limit of a family with the
  -- one member `e₁`. The distance is the same for `e₁`.
  obtain ⟨K₁, e₁, f, rfl, inside, movable, -⟩ := exists_comp_eq_of_not_isUnit (off K e mem)
  replace mem : U K₁ e₁ := isOpen (.ofHom f) (fun _ ↦ e₁) mem
  have isometric : d (f.comp e₁) = d e₁ := infDist_range_comp f (e₁.comp C) _
  -- So an image `σ e₁` is a limit of points `e' n` whose coordinates `g' n` are farther away.
  obtain ⟨K', L, π, σ, j, g', -, constants, limit,
      farther : ∀ n, d e₁ < infDist (g' n) (.range (j n))⟩ :=
    IsMovable.exists_limit movable ((infDist_range_le_norm ..).trans_lt inside)
  obtain ⟨e', point, rfl, agree⟩ :=
    exists_eq_comp_pi (e := σ.comp e₁) π j (by simpa) constants limit.symm
  -- The property `U` passes to `σ e₁`, and from this limit to some `e' n`.
  have image : U L (π.ring.comp (.pi e')) :=
    point ▸ closed (.ofHom σ) (fun _ ↦ e₁) fun _ ↦ mem
  obtain ⟨n, same, mem'⟩ := (agree.and (isOpen π e' image)).exists
  have larger : d e₁ < d (e' n) := by simpa only [d, same] using farther n
  exact larger.not_ge ((greatest _ _ mem').trans_eq isometric)

variable {Val : ∀ K : CompleteField p, (F.ring⟦X⟧ →+* K.ring) → Set (ι → K.ring)}
  {T : Set (ι → F.ring)} {c : ι → K.ring}

namespace IsNatural

variable (h : IsNatural (V := (ι → ·.ring)) (fun π a b ↦ (fun i ↦ π.ring (a · i)) = b) Val)
  (mem : c ∈ Val K e) (small : ∀ K e, ∀ c ∈ Val K e, ∀ i, ‖c i‖ < 1)
  (rim : ∀ K e, IsUnit (e X) → Val K e ⊆ (e.comp C ∘ ·) '' T)
include h mem small rim

/-- **Values are constants.** Let the sets `Val K e` of tuples in `K°`, given for the points
`e : F°⟦X⟧ → K°` of the disc, be compatible with ultraproducts (`IsNatural`). Let all entries have
norm less than one, and come from `F°` whenever `e X` is a unit. Then each entry `c i` of a member
`c` of any `Val K e` is the image of an element of `F°`. -/
theorem entry_mem_range_constants (i) : c i ∈ Set.range (e.comp C) := by
  -- Else it has a positive distance to the constants, which form a closed set. Take a value whose
  -- entry is farthest from them. Its point is off the rim.
  by_contra out
  rw [(isClosed_range _).notMem_iff_infDist_pos (Set.range_nonempty _)] at out
  obtain ⟨K, e, _, ⟨c, farthest, rfl⟩, greatest⟩ := exists_farthest_from_constants
    (A := ((· i) '' Val · ·)) (mem := ⟨c, mem, rfl⟩) fun π e y mem ↦ by
      choose c mem eq using mem
      obtain ⟨_, value, rfl⟩ := h.exists_limit π mem
      exact ⟨_, value, congrArg π.ring (funext eq)⟩
  have pos : 0 < infDist (c i) (.range (e.comp C)) :=
    out.trans_le (greatest _ _ _ ⟨_, mem, rfl⟩)
  have off : ¬IsUnit (e X) := fun unit ↦ by
    obtain ⟨t, -, rfl⟩ := rim K e unit farthest
    exact pos.ne' (infDist_zero_of_mem ⟨t i, rfl⟩)
  -- The point comes from `e₁` over a field where movable elements are dense. It is the limit of a
  -- family with the one member `e₁`, so the value comes from a value `c₁` at `e₁`.
  obtain ⟨K₁, e₁, f, rfl, inside, -, dense⟩ := exists_comp_eq_of_not_isUnit off
  obtain ⟨c₁, mem₁, rfl⟩ : ∃ c₁ ∈ Val K₁ e₁, f ∘ c₁ = c :=
    have ⟨c₁, mem₁, eq⟩ := h.exists_converges (.ofHom f) (x := fun _ ↦ e₁) farthest
    ⟨c₁ (), mem₁ (), eq⟩
  simp only [Function.comp, RingHom.comp_assoc _ _ f, infDist_range_comp] at pos greatest
  -- A movable element `g` near the entry has the same distance `δ` to the constants. An image `σ g`
  -- is a limit of elements `g' n` that are farther.
  set δ := infDist (c₁ i) (.range (e₁.comp C))
  obtain ⟨g, movable, close⟩ : ∃ g, IsMovable (e₁.comp C) g ∧ ‖c₁ i - g‖ < δ := by
    simpa only [dist_eq_norm] using! dense.exists_dist_lt (c₁ i) pos
  have same : infDist g (.range (e₁.comp C)) = δ := infDist_eq_of_norm_sub_lt close
  have lt_one : δ < 1 := (infDist_range_le_norm ..).trans_lt (small _ _ c₁ mem₁ i)
  obtain ⟨K', L, π, σ, j, g', onto, constants, limit : σ g = π.ring g', farther⟩ :=
    IsMovable.exists_limit movable (same.trans_lt lt_one)
  replace farther (n) : δ < infDist (g' n) (.range (j n)) := same ▸ farther n
  -- The point `σ e₁` and its value `σ c₁` are limits of points `e' n` and values `c' n`.
  obtain ⟨y, coordinate : π.ring y = _⟩ := onto (σ (e₁ X)) (by simpa)
  obtain ⟨e', point, rfl, -⟩ :=
    exists_eq_comp_pi (e := σ.comp e₁) π j (by simpa) constants coordinate
  obtain ⟨_, value : _ ∈ Val L (σ.comp e₁), rfl : σ ∘ c₁ = _⟩ :=
    h.exists_limit (.ofHom σ) fun _ ↦ mem₁
  obtain ⟨c', mem', tends : (fun i ↦ π.ring (c' · i)) = _⟩ := h.exists_converges π (point ▸ value)
  -- Some entry `c' n i` is near `g' n`, so as far from the constants.
  obtain ⟨n, close'⟩ : ∃ n, ‖g' n - c' n i‖ < δ :=
    ((π.tendsto_sub ..).eventually_lt_const <| by
      simpa [congrFun tends i, ← limit, ← norm_apply σ, norm_sub_rev] using close).exists
  have farther' : δ < infDist (c' n i) (.range ((e' n).comp C)) :=
    (farther n).trans_eq (infDist_eq_of_norm_sub_lt (close'.trans (farther n))).symm
  exact farther'.not_ge (greatest _ (e' n) _ ⟨c' n, mem' n, rfl⟩)

/-- **The maximum principle.** Let the sets `Val K e` of finite tuples in `K°`, given for the points
`e : F°⟦X⟧ → K°` of the disc, be compatible with ultraproducts (`IsNatural`), and let all entries
have norm less than one. If their members are images of members of a closed set `T` of tuples in
`F°` whenever `e X` is a unit, then so is each member `c` of any `Val K e`. -/
theorem mem_image_of_isClosed [Finite ι] (closed : IsClosed T) : c ∈ (e.comp C ∘ ·) '' T := by
  have constant {K e c} (mem : c ∈ Val K e) : ∃ t, e.comp C ∘ t = c := by
    choose t eq using h.entry_mem_range_constants mem small rim
    exact ⟨t, funext eq⟩
  -- Let `c` be the image of `t`. It suffices that each ball `B` about `t` meets `T`. The points
  -- with a value from `B` form a set `U` that is closed and open, as `B` is. So `U` meets the rim.
  obtain ⟨t, rfl⟩ := constant mem
  have := Fintype.ofFinite ι
  refine ⟨t, closed.closure_subset (Metric.mem_closure_iff.2 fun ε pos ↦ ?_), rfl⟩
  have ball := isClopen_ball t ε
  let U (K e) := ∃ b ∈ Metric.ball t ε, e.comp C ∘ b ∈ Val K e
  suffices ∃ K e, U K e ∧ IsUnit (e X) by
    obtain ⟨K, e, ⟨b, near, mem⟩, unit⟩ := this
    -- The image of `b` is the image of a member of `T`, and embeddings are injective.
    exact ⟨b, (isometry _).injective.comp_left.mem_set_image.1 (rim K e unit mem), mem_ball'.1 near⟩
  refine exists_isUnit_X (fun π e mem ↦ ?_) (fun π e ⟨b, near, mem⟩ ↦ ?_)
    ⟨t, Metric.mem_ball_self pos, mem⟩
  · -- It is closed: values from tuples `b s` have a limit, which comes from the limit of the `b s`.
    choose b near mem using mem
    obtain ⟨_, value, limit⟩ := h.exists_limit π mem
    obtain ⟨b', rfl⟩ := constant value
    have tends := tendsto_pi_nhds.2 fun i ↦ π.tendsto_of_eq (congrFun limit i)
    exact ⟨b', ball.1.mem_of_tendsto tends (.of_forall near), value⟩
  · -- It is open: the value from `b` is a limit of values, which come from tuples that tend to `b`.
    obtain ⟨c', mem', limit⟩ := h.exists_converges π mem
    choose b' eq using fun s ↦ constant (mem' s)
    obtain rfl := funext eq
    have tends := tendsto_pi_nhds.2 fun i ↦ π.tendsto_of_eq (congrFun limit i)
    filter_upwards [tends (ball.2.mem_nhds near)] with s near' using ⟨b' s, near', mem' s⟩

end IsNatural

end CompleteField
