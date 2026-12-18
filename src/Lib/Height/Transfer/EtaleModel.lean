import Lib.BDivisor.MaximumPrinciple
import Lib.Elimination.Root.Sign
import Lib.Definable.SmallSet
import Lib.Height.Transfer.Generic

/-!
# Étale models through an algebraic point, and the transfer to heights

This file turns inequalities of degrees on curves into inequalities of heights at an algebraic point
`z` of a variety `X` of bounded size, at which all functions up to a much larger size are defined
(`IsGenericAtLevel`). Size means degree and logarithmic length. It is bounded by the values
`𝒮 s = ack 5 s` of a fixed fast-growing sequence (`Size.𝒮`), and `s` is called the level.

If the point lies in a constructible set `A` of bounded size, then `X` has an affine model, finite
étale over an open set of affine space, whose complex points all lie in `A`
(`IsGenericAtLevel.exists_etaleModel`). Let `[S]` and `[T]` be the hyperplane divisors of two tuples
of functions. Suppose that for each point of the universal cover some `F`, not zero there, has
`log |F|` plurisubharmonic and `|F| ‖T‖ ^ b ≤ C ‖S‖ ^ a` everywhere. This gives `a [S] - b [T]`
degree at least zero on all curves through the generic point
(`isNonnegOnMovableCurves_of_mul_norm_le`). Then `(b - 2) h(z) ≤ a h(S(z))` up to a constant, if `T`
lists the coordinates, both tuples have an entry `1`, and `a`, `b` and the size of the entries of
`S` are bounded (the *height transfer theorem*, `IsGenericAtLevel.mul_absLogHeight_le`).
Arakelov's inequality and the key formula, in `Lib.Theta`, are both proved by these two steps;
`IsSmallConstructible.absLogHeight_le_of_degree_le` is the second on a constructible set.

Reference: folklore (Weil's height machine); Ben Yaacov, Hrushovski, *Globally valued function
fields: existential closure*, 2022, Thm 2.1.
-/

open MvPolynomial Set Size NumberField Real FunctionField CartierBDivisor

/-- If `g` is a holomorphic multiple `c f` of a map `f` with an entry `1`, then the factor `c` is
an entry of `g`, so is holomorphic. -/
theorem RiemannDomain.Holomorphic.exists_eq_smul {X E κ : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype κ] {p : RiemannDomain X E} {f g : X → κ → ℂ}
    (hg : p.Holomorphic g) (same : ∀ x, Proportional (f x) (g x)) {i} (one : ∀ x, f x i = 1) :
    ∃ c : X → ℂ, p.Holomorphic c ∧ (∀ x, c x ≠ 0) ∧ ∀ x, g x = c x • f x := by
  choose c ne eq using same
  exact ⟨c, fun x ↦ by simpa [eq, one] using! analyticAt_pi_iff.1 (hg x) i, ne, eq⟩

/-- **An inequality of norms gives one of degrees on curves.** Let `N` be a smooth affine variety
with function field `K` and étale coordinates `ξ`, and `S`, `T` tuples of regular functions on it,
each with an entry `1`. Let `B` be the universal cover of the complex points, with space `B.Y`, so
that `B y ∘ S` is the value of `S` below `y`. On it let `S'`, `T'` be holomorphic homogeneous
coordinates of the same two maps to projective space. For each point `y₀` let there be a function
`F` on all of `B.Y`, not zero at `y₀`, with `log |F|` plurisubharmonic and
`|F| ‖T'‖ ^ b ≤ C ‖S'‖ ^ a` everywhere (`weight`). Then `b deg T ≤ a deg S` on all curves through
the generic point. -/
theorem EtaleModel.isNonnegOnMovableCurves_of_mul_norm_le {K α β : Type} [Field K]
    [Algebra AlgebraicNumber K] [Fintype α] [Fintype β] {n : ℕ}
    {ξ : Fin n → K} {N : EtaleModel AlgebraicNumber ξ} {B : N.Cover}
    {S : α → N.ring} {T : β → N.ring} {i₀ : α} {j₀ : β} (S_one : S i₀ = 1) (T_one : T j₀ = 1)
    {S' : B.Y → α → ℂ} {T' : B.Y → β → ℂ} (hS : B.p.Holomorphic S') (hT : B.p.Holomorphic T')
    (same_S : ∀ y, Proportional (B y ∘ S) (S' y)) (same_T : ∀ y, Proportional (B y ∘ T) (T' y))
    {a b : ℕ}
    (weight : ∀ y₀ : B.Y, ∃ (F : B.Y → ℂ) (C : ℝ),
      B.p.Plurisubharmonic (fun y ↦ ENNReal.log ‖F y‖ₑ) ∧
      F y₀ ≠ 0 ∧
      ∀ y, ‖F y‖ * ‖T' y‖ ^ b ≤ C * ‖S' y‖ ^ a) :
    (a • hyperplaneDivisor AlgebraicNumber (S · : α → K) -
      b • hyperplaneDivisor AlgebraicNumber (T · : β → K)).IsNonnegOnMovableCurves := by
  -- Take the weight `F` of a point `y₀` above an embedding of the function field in `ℂ`.
  obtain ⟨φ⟩ := N.denseRange_genericPoint.nonempty
  obtain ⟨y₀, above⟩ := B.surjective (N.genericPoint φ)
  obtain ⟨F, C, subharmonic, ne, bound⟩ := weight y₀
  -- Write `S' = s S` and `T' = t T` with holomorphic factors.
  obtain ⟨s, hs, s_ne, S_eq : ∀ y, S' y = s y • B y ∘ S⟩ :=
    hS.exists_eq_smul same_S (i := i₀) (by simp [S_one])
  obtain ⟨t, ht, t_ne, T_eq : ∀ y, T' y = t y • B y ∘ T⟩ :=
    hT.exists_eq_smul same_T (i := j₀) (by simp [T_one])
  -- Apply the maximum principle to `w = log ‖F‖ + log |u|`, where `u = t ^ b / s ^ a`.
  let u (y) := t y ^ b / s y ^ a
  let w (y) := ENNReal.log ‖F y‖ₑ + ENNReal.log ‖u y‖ₑ
  have hw : B.p.Plurisubharmonic w := fun y ↦
    (subharmonic y).add_log_enorm (((ht y).pow b).div ((hs y).pow a) (pow_ne_zero a (s_ne _)))
  have le (y) : ‖F y‖ * ‖u y‖ * ‖B y ∘ T‖ ^ b ≤ C * ‖B y ∘ S‖ ^ a := by
    have pos := norm_pos_iff.2 (s_ne y)
    simpa [u, S_eq, T_eq, norm_smul, mul_pow, field, mul_comm C] using bound y
  have isBigO : (fun y ↦ ‖F y‖ * ‖u y‖ * ‖B y ∘ T‖ ^ b) =O[⊤] (‖B · ∘ S‖ ^ a) :=
    .of_bound C (by simpa using le)
  obtain ⟨c, w_le⟩ : ∃ c : ℝ, ∀ y,
      w y + b * ENNReal.log ‖B y ∘ T‖ₑ ≤ a * ENNReal.log ‖B y ∘ S‖ₑ + c := by
    simpa [w, ENNReal.log_mul_add, ENNReal.log_pow] using isBigO.exists_log_enorm_le
  have finite : w y₀ ≠ ⊥ := by simp [w, u, ne, s_ne, t_ne]
  have S_potential := IsPotential.intro S (Function.ne_iff.2 ⟨i₀, by simp [S_one]⟩)
  have T_potential := IsPotential.intro T (Function.ne_iff.2 ⟨j₀, by simp [T_one]⟩)
  exact (S_potential.nsmul a).isNonnegOnMovableCurves (T_potential.nsmul b) hw w_le above finite

namespace FunctionField.AffineModel.IsGenericAtLevel

variable {κ L : Type} [Fintype κ] [Field L] [Algebra AlgebraicNumber L]
  {𝔠 : Finset AlgebraicNumber} {s t : ℕ}
  {X : AffineModel AlgebraicNumber L κ 𝔠} {z : Specialization L AlgebraicNumber}
  (hom : IsAlgHomOn AlgebraicNumber z z.domain)
include hom

/-- **Height transfer theorem**: an inequality of degrees on curves gives one of heights at a point.
A function on the variety `X` has *level* `s` if it has an equation of degree and logarithmic height
at most `𝒮 s` over the transcendence basis of `X` and constants of height at most `H ≥ 1`. Let
`𝒮 s` bound the number of coordinates and constants together. Let all
functions of level `s + 1010` be defined at the point `z`. Let the coordinates `x` and a tuple `S`
of functions have level `s` and an entry `1`, and let `[x]`, `[S]` be their hyperplane divisors. If
`a, b ≤ 𝒮 s` and `a [S] - b [x]` has degree at least zero on all curves through the generic point,
then `(b - 2) h(x(z)) ≤ a h(S(z)) + 𝒮 (s + 781) H`. -/
theorem mul_absLogHeight_le (tame : X.IsGenericAtLevel 𝒮 s (s + 1010) z)
    {H : ℝ} (one_le : 1 ≤ H) (low : ∀ c ∈ 𝔠, absLogHeight₁ c ≤ H)
    {α : Type} [Fintype α] {S : α → L} (hS : ∀ i, S i ∈ X.smallFunctions 𝒮 s) {i₀ j₀}
    (S_one : S i₀ = 1) (x_one : X.x j₀ = 1)
    {a b : ℕ} (ha : a ≤ 𝒮 s) (hb : b ≤ 𝒮 s)
    (curves : (a • hyperplaneDivisor _ S -
      b • hyperplaneDivisor AlgebraicNumber X.x).IsNonnegOnMovableCurves) :
    (b - 2) * absLogHeight (z ∘ X.x) ≤ a * absLogHeight (z ∘ S) + 𝒮 (s + 781) * H := by
  -- Apply the transfer theorem to the powers `S ^ a` and `x ^ b`.
  rw [← hyperplaneDivisor_pow, ← hyperplaneDivisor_pow] at curves
  have values : ∀ c ∈ algebraMap AlgebraicNumber L '' 𝔠, absLogHeight₁ (z c) ≤ H := by
    simpa only [forall_mem_image, hom.map_algebraMap] using! low
  have transfer : b * absLogHeight (z ∘ X.x) ≤
      a * absLogHeight (z ∘ S) + 2 * affineAbsLogHeight (z ∘ X.x) + 𝒮 (s + 781) * H := by
    simpa only [Function.comp_def, Pi.pow_apply, tame.map_pow (hS _), tame.map_pow (tame.x_mem _),
      absLogHeight_pow] using absLogHeight_le_of_isNonnegOnMovableCurves
        ⟨i₀, by simp [S_one]⟩ ⟨j₀, by simp [x_one]⟩ curves
        (fun i ↦ pow_mem_smallPolyRoots (hS i) ha)
        (fun j ↦ pow_mem_smallPolyRoots (tame.x_mem j) hb) one_le values (tame.mono le_self_add)
  -- As one coordinate is `1`, the affine height of the point is at most its projective height.
  have affine_le : affineAbsLogHeight (z ∘ X.x) ≤ absLogHeight (z ∘ X.x) := by
    simpa [x_one] using! affineAbsLogHeight_div_le_absLogHeight (z ∘ X.x) id j₀
  linarith

/-- **An étale model inside a constructible set.** Let `𝒮 s` bound the degrees and logarithmic
heights of the polynomials that define the set `A ⊆ ℂⁿ`, of the algebraic numbers that occur in
them, and of the equations of the coordinates of `X` over its transcendence basis and constants.
Let it also bound the number of coordinates and constants together.
Let all functions with an equation of size
`𝒮 t`, `t ≥ s + 30`, be defined at the point `z ∈ A` of `X`. Then `X` has an affine model `N`, étale
over the affine space of its transcendence basis, whose complex points all lie in `A`. -/
theorem exists_etaleModel (tame : X.IsGenericAtLevel 𝒮 s t z) {A : Set (κ → ℂ)}
    (hA : IsSmallConstructible (𝒮 s) A) (le : s + 30 ≤ t)
    (mem : algebraMap _ ℂ ∘ z ∘ X.x ∈ A) :
      ∃ (N : EtaleModel AlgebraicNumber X.parameters) (x : κ → N.ring),
      (x · : κ → L) = X.x ∧ ∀ q : N.Point, q ∘ x ∈ A := by
  -- Take a model `N` on which the finitely many small functions are regular.
  let k := AlgebraicNumber
  have : Algebra.EssFiniteType k L := X.fg
  have : Finite (X.smallFunctions 𝒮 (s + 30)) := X.finite_smallFunctions
  obtain ⟨N, regular⟩ :=
    EtaleModel.exists_of_isTranscendenceBasis X.basis (X.smallFunctions 𝒮 (s + 30))
  let x (c) : N.ring := ⟨X.x c, regular (by small [tame.x_mem])⟩
  refine ⟨N, x, rfl, fun q ↦ ?_⟩
  -- The constants in the definition of `A` are small algebraic numbers.
  have constants : smallPolyRoots (𝒮 s) ∅ ⊆ algebraMap k ℂ '' smallPolyRoots (𝒮 s) 𝔠 :=
    fun c small ↦ by
    lift c to k using smallPolyRoots_subset_algebraicClosure small
    exact ⟨c, smallPolyRoots_mono le_rfl (empty_subset _)
      ((Size.map_mem_smallPolyRoots_iff (algebraMap k ℂ).injective).1 (by simpa)), rfl⟩
  -- The small functions lie in the ring `R` of the functions that are defined both at `z` and at
  -- the complex point `q` of `N`.
  let R := N.ring ⊓ hom.subalgebra
  have defined : X.smallFunctions 𝒮 (s + 30) ⊆ R := fun _ ha ↦ ⟨regular ha, tame.mem_domain ha⟩
  let atZ : R →ₐ[k] ℂ := (Algebra.ofId k ℂ).comp (hom.toAlgHom inter_subset_right)
  let atQ : R →ₐ[k] ℂ := q.comp (R.inclusion inf_le_left)
  let xR (c) : R := ⟨X.x c, defined (by small [tame.x_mem])⟩
  -- Two points at which all small functions are defined lie in the same small constructible sets.
  have transfer : atZ ∘ xR ∈ A → atQ ∘ xR ∈ A :=
    tame.comp_mem absorbs_id (.mono hA le_rfl constants) atZ atQ defined rfl
  exact transfer mem

end FunctionField.AffineModel.IsGenericAtLevel

/-- **From degrees to heights on a constructible set.** Let the set `A` of complex vectors be a
Boolean combination of zero sets of polynomials over algebraic numbers, and let `e` select some of
the coordinates. The hypothesis `degrees` concerns each smooth affine variety `N` (`EtaleModel`,
with function field `K` and étale coordinates `ξ`) and each tuple `x` of regular functions that maps
`N` into `A` and has `x (e i) = 1`: the maps `x` and `x ∘ e` to projective space have
`deg x ≤ w deg (x ∘ e)` on curves through the generic point. Then for each `n` the algebraic points
`p ∈ A` with `p (e i) = 1` have heights
`h(p) ≤ (w + 1 / (n + 1)) h(p ∘ e) + C`. If `𝒮 s` bounds `n`, the sum of `w` and the number of
coordinates, and the degrees and heights of the equations of `A` and of the algebraic numbers that
occur in them, one may take `C = 𝒮 (𝒮 (s + 20))`; the offset is generous. -/
theorem Size.IsSmallConstructible.absLogHeight_le_of_degree_le {κ α : Type} [Fintype κ] [Fintype α]
    {s w n : ℕ} {A : Set (κ → ℂ)} (hA : IsSmallConstructible (𝒮 s) A)
    (data_le : Fintype.card κ + w ≤ 𝒮 s) {e : α → κ} {i : α}
    (degrees : ∀ {K : Type} [Field K] [Algebra AlgebraicNumber K] {m : ℕ} {ξ : Fin m → K}
        {N : EtaleModel AlgebraicNumber ξ} {x : κ → N.ring},
      (∀ q : N.Point, q ∘ x ∈ A) → x (e i) = 1 →
      (w • hyperplaneDivisor AlgebraicNumber (x <| e · : α → K) -
        hyperplaneDivisor AlgebraicNumber (x · : κ → K)).IsNonnegOnMovableCurves)
    (n_le : n ≤ 𝒮 s) {p : κ → AlgebraicNumber} (mem : algebraMap _ ℂ ∘ p ∈ A) (one : p (e i) = 1) :
    absLogHeight p ≤ (w + 1 / (n + 1 : ℝ)) * absLogHeight (p ∘ e) + 𝒮 (𝒮 (s + 20)) := by
  -- The point is a general point `z` of a variety `X` over no further constants. Its level `r` is
  -- found in a number of steps proportional to the number of coordinates.
  have absorbs := absorbs_id
  have card_le : Nat.card κ ≤ 𝒮 s := Nat.card_eq_fintype_card.trans_le (by omega)
  obtain ⟨r, ⟨lower : s + 10 ≤ r, upper : r ≤ s + 10 + 1130 * Nat.card κ⟩, K, _, _, X, z,
      general : X.IsGenericAtLevel 𝒮 r (r + 1010) z, (rfl : z ∘ X.x = p), hom⟩ :=
    AffineModel.exists_isGenericAtLevel_comp_eq AlgebraicNumber absorbs
      (s := s + 10) (by small) (c := 1010) p
  have x_one : X.x (e i) = 1 := general.x_eq_one one
  -- Some étale model `N` of `X` lies in `A`, so `deg x ≤ w deg (x ∘ e)` on curves.
  obtain ⟨N, x, x_eq : (x · : κ → K) = X.x, inside : ∀ q : N.Point, q ∘ x ∈ A⟩ :=
    general.exists_etaleModel hom (hA.mono (𝒮.mono (by omega))) (by omega) mem
  let D := hyperplaneDivisor AlgebraicNumber X.x
  let D' := hyperplaneDivisor AlgebraicNumber (X.x ∘ e)
  have curves : (w • D' - D).IsNonnegOnMovableCurves := by
    simpa only [D, D', ← x_eq] using! degrees inside (Subtype.ext ((congrFun x_eq _).trans x_one))
  -- Multiply this by `c + 2`, for `c` so large that `(c + 2) w / c ≤ w + 1 / (n + 1)`.
  obtain ⟨c, hc⟩ : ∃ c, c = (2 * w + 1) * (n + 1) := ⟨_, rfl⟩
  have multiple : (((c + 2) * w) • D' - (c + 2) • D).IsNonnegOnMovableCurves := by
    simpa [smul_sub, smul_smul] using curves.nsmul (c + 2)
  -- All numbers involved are at most `𝒮 (s + 10) ≤ 𝒮 r`, as the transfer theorem requires.
  have w_le : w ≤ 𝒮 s := by omega
  have add_le : c + 2 ≤ 𝒮 (s + 5) := hc ▸ by small
  have mul_le : (c + 2) * w ≤ 𝒮 (s + 10) := by small
  -- Transfer the inequality to `z`. It costs the constant `𝒮 (r + 781)`, which is at most `C`.
  set h := absLogHeight (z ∘ X.x)
  set h' := absLogHeight ((z ∘ X.x) ∘ e)
  set C : ℝ := ↑(𝒮 (𝒮 (s + 20)))
  have transfer : c * h ≤ (c + 2) * w * h' + 𝒮 (r + 781) := by
    simpa using! general.mul_absLogHeight_le hom (one_le := le_rfl) (low := nofun)
      (hS := fun _ ↦ general.x_mem _) (S_one := x_one) (x_one := x_one)
      (ha := by small) (hb := by small) (curves := multiple)
  have level_le : r + 781 ≤ 𝒮 (s + 20) := by
    grw [upper]
    small
  have cost_le : 𝒮 (r + 781) ≤ C := Nat.cast_le.2 (𝒮.mono level_le)
  -- Divide by `c ≥ 1`.
  have one_le : (1 : ℝ) ≤ c := mod_cast Nat.one_le_iff_ne_zero.2 (hc ▸ by positivity)
  have nonneg : 0 ≤ h' := absLogHeight_nonneg _
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le one_le)
  calc c * h ≤ (c + 2) * w * h' + C := by linear_combination transfer + cost_le
    _ ≤ (c * w + (2 * w + 1)) * h' + c * C := by linear_combination nonneg + C * one_le
    _ = c * ((w + 1 / (n + 1 : ℝ)) * h' + C) := by
        push_cast [hc]
        field
