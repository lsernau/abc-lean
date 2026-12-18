import Lib.Theta.NullCone.Frame
import Lib.Theta.NullCone.Uniformization
import Lib.Height.Transfer.EtaleModel
import Lib.Elimination.Derivation.Jacobian
import Lib.Height.Ratio
import Lib.Height.TangentSpace

/-!
# Arakelov's inequality on the cone of theta nulls

This file proves Arakelov's inequality: on a subvariety of the moduli space of abelian varieties of
dimension `g`, the Hodge class `λ` is at most about `g / 2` times the canonical class `K`.

The subvariety, of dimension `m`, is mapped to projective space by the vector `y` of theta constants
(theta nulls) of a highly divisible level `M`. Wedge products of `m` of the forms
`y_b dy_c - y_c dy_b` are forms of top degree; their coefficients make up a second vector `J`
(`jacobianMinor`). With brackets for hyperplane classes, `λ = 2 [y]` and `K = [J] - 2 m [y]`.

On every curve through the generic point, `(4 - ε) deg λ ≤ 2 g deg K`, where `ε = 1 / (2 (n + 1))`
if `M` is large in dimension `g + n` (`AffineModel.arakelov_inequality_on_curves`). The proof
is the maximum principle for the Bergman density, a power of the Bergman volume times
`(det Im τ)²`, whose logarithm is subharmonic on discs and whose
growth is bounded by `J`. By the height transfer theorem the inequality passes, with `3 ε` for `ε`
and an error term, to the heights of `y` and `J` at an algebraic point that is general enough on a
subvariety with small equations (`Size.CanonicalClassHeightLE.mul_absLogHeight_le`); this is used in
`New.Abelian.ThetaBound.Szpiro` and `New.Abelian.ThetaBound.Main`.

Classically `K` comes with the boundary added. A high level makes the boundary small against `λ`,
as the level cover ramifies to high order along it: on the modular curve `X(M)`, `K` plus the cusps
is `2 λ`, and the cusps have degree `(12 / M) deg λ`. This is the source of `ε`. In the proof, `J`
bounds the Bergman volume only up to a factor that grows at the boundary, slowly if a high power of
two divides `M`; a small power of a cusp form cancels it (`Lib.Theta.NullCone.Frame`,
`exists_bergmanDensity_pow_mul_prod_le`).

Reference: Cadorel, *Subvarieties of quotients of bounded symmetric domains*, 2022, Theorem 2, Prop.
1.4; Brunebarbe, *A strong hyperbolicity property of locally symmetric varieties*, 2020, Prop. 7.2
(numbers of the arXiv versions); for curves, Faltings, 1983.
-/

open Matrix NumberField SiegelSpace Size
open FunctionField.CartierBDivisor (hyperplaneDivisor)

local notation "ℚ̄" => AlgebraicNumber

variable {K : Type} [Field K] [Algebra ℚ̄ K] {𝔠 : Finset ℚ̄} {t : ℕ} {A H : ℝ}

/-! ### The minors of the partial derivatives

The variety `X` over `ℚ̄` has the function field `K`, coordinates `x` and a transcendence basis
among them. A function has *index* `t` if it has an equation of degree and logarithmic height at
most `𝒮 t` over this basis and the finite set of constants `𝔠`, where `𝒮 t = ack 5 t` is a fixed
fast-growing sequence (`Size.𝒮`). The variety has index `t` if its coordinates have and if, with the
constants, they number at most `𝒮.dim t` (`IsSmallModel`). A point `z` is *generic up to index* `t`
if all functions of index `t` are defined at it (`IsGenericAtLevel`). Other files say *level* for
this index, as that name does; in this file the word is kept for the level `M` of theta
constants. -/

namespace FunctionField.AffineModel

variable {κ : Type} [Fintype κ] {X : AffineModel ℚ̄ K κ 𝔠} {z : Specialization K ℚ̄}

variable (X) in
/-- The vector `J` of a variety with coordinates `x` and dimension `m`: the determinants of `m`
forms `x_b dx_c - x_c dx_b` on the partial derivatives along the transcendence basis. So its entries
are the coefficients of forms of top degree. -/
noncomputable def jacobianMinor : (Fin X.n → κ × κ) → K := frameMinor X.x (X.D · ∘ X.x)

/-- In the chart `x a = 1` the minor of the transcendence basis is one. -/
theorem jacobianMinor_basisIndex {a : κ} (one : X.x a = 1) :
    X.jacobianMinor (a, X.basisIndex ·) = 1 := by
  have dual (r b) : X.D r (X.x (X.basisIndex b)) = if r = b then 1 else 0 :=
    X.basis.1.partials_apply r b
  exact (congrArg det (Matrix.ext (by simpa [wedge_apply, one]))).trans det_one

/-- Let `N` be an affine model of `X`, étale over the space of the transcendence basis, on which the
coordinates are regular functions `y`. Then the minors are regular functions `J` too, and their
values at a complex point are the minors of the frame of the complex partial derivatives of `y`. -/
theorem exists_regular_jacobianMinor {N : EtaleModel ℚ̄ X.parameters}
    {y : κ → N.ring} (y_eq : (y · : _ → K) = X.x) :
    ∃ J : _ → N.ring, (J · : _ → K) = X.jacobianMinor ∧ ∀ x : N.Point,
      frameMinor (x ∘ y) (fun r ↦ N.etale.domain.fderiv ℂ (· ∘ y) x (Pi.single r 1)) =
        x ∘ J := by
  -- The partial derivatives restrict to derivations `D` of the ring of `N`. Form the minors there,
  -- and map them to `K` and to `ℂ`.
  let D := partials ℚ̄ N.coord
  have hD : ∀ r a, D r a = X.D r a := N.coe_partials
  have in_field (r) : N.ring.val ∘ D r ∘ y = X.D r ∘ X.x := funext fun c ↦ by simp [hD, ← y_eq]
  have at_point (x : N.Point) (r) :
      N.etale.domain.fderiv ℂ (· ∘ y) x (Pi.single r 1) = x ∘ D r ∘ y := by
    rw [N.fderiv_comp, Fintype.sum_single_smul, one_smul]
  refine ⟨frameMinor y (D · ∘ y), ?_, fun x ↦ ?_⟩
  · exact (frameMinor_map N.ring.val ..).symm.trans (congrArg₂ frameMinor y_eq (funext in_field))
  · simpa only [at_point] using! frameMinor_map x.toRingHom y (D · ∘ y)

/-- If the coordinates and the constants number at most `𝒮.dim t`, and the coordinates have
equations of degree and logarithmic height at most `𝒮 t` over the transcendence basis and the
constants, then the minors have such equations of size `𝒮 (t + 90)`. -/
theorem IsSmallModel.jacobianMinor_mem (hX : X.IsSmallModel 𝒮 t) (I) :
    X.jacobianMinor I ∈ X.smallFunctions 𝒮 (t + 90) := by
  -- Differentiating costs 30 steps, forming `x_b D x_c - x_c D x_b` at most 47, a determinant 13.
  have absorbs := absorbs_id
  have deriv_mem (r c) : X.D r (X.x c) ∈ X.smallFunctions 𝒮 (t + 30) :=
    X.basis.apply_mem_smallPolyRoots (hX.x_mem c) r
  have entry_mem (r b c) :
      X.x b * X.D r (X.x c) - X.x c * X.D r (X.x b) ∈ X.smallFunctions 𝒮 (t + 77) := by
    small [hX.x_mem, deriv_mem]
  exact det_mem_smallPolyRoots (by small [hX.n_le]) fun r b ↦ entry_mem r (I b).1 (I b).2

/-- The value of `J` (`jacobianMinor`) at a general point is given by a tangent frame. Let `X` have
index `t`, and let the `ℚ̄`-point `z` be generic up to the far higher index `t + 1200`, the margin
that Arakelov's inequality has at hand. Let the vectors `v` be tangent at `x(z)` to the small
equations of `X` and dual to the transcendence basis. Then `J(z)` lists the determinants of the
forms `x_b dx_c - x_c dx_b` on `v`. -/
theorem IsGenericAtLevel.comp_jacobianMinor (tame : X.IsGenericAtLevel 𝒮 t (t + 1200) z)
    (hom : IsAlgHomOn ℚ̄ z z.domain) {v : Fin X.n → κ → ℚ̄}
    (tangent : ∀ r, v r ∈ relationTangentSpace (𝒮 (t + 2)) (z ∘ X.x) 𝔠)
    (dual : ∀ r b, v r (X.basisIndex b) = if r = b then 1 else 0) :
    z ∘ X.jacobianMinor = frameMinor (z ∘ X.x) v := by
  -- By the chain rule the tangent vectors `v` are the values of the partial derivatives.
  obtain rfl : v = fun r c ↦ z (X.D r (X.x c)) := by
    funext r c
    calc v r c = ∑ b, v r (X.basisIndex b) * z (X.D b (X.x c)) :=
        X.basis.apply_eq_sum_of_mem_relationTangentSpace rfl (fun _ ↦ (tame.mem_domain ·))
          (by simpa [Set.image_image, hom.map_algebraMap] using tangent r) (tame.x_mem c)
      _ = z (X.D r (X.x c)) := by simp [dual]
  -- Form the minors in the domain of `z`, on which `z` is a ring homomorphism.
  let x (c) : z.domain := ⟨X.x c, tame.mem_domain (tame.x_mem c)⟩
  let u (r c) : z.domain :=
    ⟨X.D r (X.x c), tame.mem_domain (X.basis.apply_mem_smallPolyRoots (tame.x_mem c) r)⟩
  have minors : X.jacobianMinor = (↑) ∘ frameMinor x u := frameMinor_map z.domain.subtype x u
  rw [minors]
  exact (frameMinor_map z.toRingHom x u).symm

end FunctionField.AffineModel

/-! ### Arakelov's inequality -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M n : ℕ} [NeZero M] {a : ThetaChar ι M}
  (large : largeThetaLevel (Fintype.card ι + n) ∣ M)
include large

local notation "g" => Fintype.card ι

namespace FunctionField.AffineModel

variable {X : AffineModel ℚ̄ K (ThetaChar ι M) 𝔠} {z : Specialization K ℚ̄}

/-- **Arakelov's inequality** on curves: on a variety that is immersed in the moduli space of
abelian varieties, the Hodge class is at most `g / 2 + g / (2 (8 n + 7))` times the canonical class,
a factor that tends to `g / 2` as the level grows with `n`.

Let the coordinates `y` of an `m`-fold `X`, scaled so that the coordinate `y a` is `1`, map a smooth
affine model `N`, étale over the space of the transcendence basis, to the cone of theta constants
of genus `g = #ι` and level `M`. The level is a multiple of the power of six
`largeThetaLevel (g + n)`, where a larger `n ∈ ℕ` gives a sharper result. Then the degrees of the
hyperplane classes of the maps `y` and `J` (`jacobianMinor`) to projective space satisfy
`(8 n + 7) deg y ≤ 2 g (n + 1) (deg J - 2 m deg y)` on the generic fibre of every fibration of `X`
in curves (`IsNonnegOnMovableCurves`). Here `2 deg y` is the degree of the Hodge class, and the last
bracket that of the canonical class. -/
theorem arakelov_inequality_on_curves (one : X.x a = 1) {N : EtaleModel ℚ̄ X.parameters}
    {y : ThetaChar ι M → N.ring}
    (y_eq : (y · : _ → K) = X.x) (cone : ∀ x : N.Point, x ∘ y ∈ thetaNullCone ι M) :
    ((2 * g * (n + 1)) • hyperplaneDivisor ℚ̄ X.jacobianMinor -
      (2 * g * (n + 1) * (2 * X.n) + (8 * n + 7)) • hyperplaneDivisor ℚ̄
        X.x).IsNonnegOnMovableCurves := by
  -- On the universal cover `B` of `N` write `θ(τ) = c y`, with `τ` and `c = θ_a(τ)` holomorphic.
  obtain ⟨B⟩ : Nonempty N.Cover := inferInstance
  obtain ⟨τ, hτ, lift⟩ := B.p.exists_proportional_thetaNull
    ((largeThetaLevel_dvd_of_le le_self_add).trans large) (B.holomorphic_comp y) fun _ ↦ cone _
  have y_one : y a = 1 := Subtype.ext ((congrFun y_eq a).trans one)
  obtain ⟨c, hc, c_ne, eq_smul : ∀ x, (τ x).thetaNull M = c x • B x ∘ y⟩ :=
    (hτ.thetaNull M).exists_eq_smul lift (i := a) (by simp [y_one])
  -- The minors `J'` of `θ(τ)` are `c ^ (2 m) J`. One entry of `J` is `1`.
  let J' (x) := frameMinor ((τ x).thetaNull M) fun r ↦
    B.p.fderiv ℂ (τ · |>.thetaNull M) x (Pi.single r 1)
  obtain ⟨J, J_eq, minor⟩ := exists_regular_jacobianMinor y_eq
  have minors : J' = fun x ↦ (c x ^ 2) ^ X.n • B x ∘ J := funext fun x ↦ by
    simpa only [J', eq_smul, B.branch.fderiv_comp (· ∘ y), minor,
      Fintype.card_fin] using
      B.p.frameMinor_smul hc (B.holomorphic_comp y) x
  have hJ' : B.p.Holomorphic J' :=
    minors ▸ .smul (fun x ↦ ((hc x).pow 2).pow X.n) (B.holomorphic_comp J)
  have same (x) : Proportional (B x ∘ J) (J' x) := ⟨_, by simp [c_ne], congrFun minors x⟩
  have J_one : J (a, X.basisIndex ·) = 1 :=
    Subtype.ext ((congrFun J_eq _).trans (jacobianMinor_basisIndex one))
  have J'_ne (x) : J' x ≠ 0 :=
    (same x).ne_zero (Function.ne_iff.2 ⟨(a, X.basisIndex ·), by simp [J_one]⟩)
  -- A plurisubharmonic weight `log |F|`, finite at a given point, compares `‖θ‖` with `‖J'‖`.
  set j := 2 * g * (n + 1)
  set b := j * (2 * X.n) + (8 * n + 7)
  have weight (x₀) : ∃ (F : B.Y → ℂ) (C : ℝ),
      B.p.Plurisubharmonic (ENNReal.log ‖F ·‖ₑ) ∧ F x₀ ≠ 0 ∧
        ∀ x, ‖F x‖ * ‖(τ x).thetaNull M‖ ^ (4 ^ g * b) ≤ C * ‖J' x‖ ^ (4 ^ g * j) := by
    simpa only [j, b, Fintype.card_fin, mul_left_comm] using
      exists_plurisubharmonic_mul_norm_le hτ large x₀ (J'_ne x₀)
  -- As `J'` and `θ(τ)` are holomorphic lifts of `J` and `y`, the maximum principle gives the claim
  -- multiplied by `4 ^ g`.
  refine .of_nsmul (m := 4 ^ g) ?_ (by positivity)
  simpa only [smul_sub, smul_smul, J_eq, y_eq] using
    N.isNonnegOnMovableCurves_of_mul_norm_le J_one y_one hJ' (hτ.thetaNull M) same lift weight

/-- **Arakelov's inequality at a general point**: the inequality on curves holds for the heights at
a general point `z` of the `m`-fold `X`, in the form
`(8 n + 5) h(y) ≤ 2 g (n + 1) (h(J) - 2 m h(y)) + C`. The coordinates `y` of `z`, in the chart
`y a = 1`, are theta constants in genus `g` of a level `M` that `largeThetaLevel (g + n)` divides,
for any `n ∈ ℕ`. The vector `J` lists the values of forms of top degree (`jacobianMinor`), so
`h(J) - 2 m h(y)` is a height for the canonical class. The term `𝒮 t` bounds `M` and the degrees
and logarithmic heights of the equations of `X`, and `H ≥ 1` bounds the heights of the constants in
them. The margin `1200` in the genericity of `z` and the error `C = 𝒮 (t + 971) H` come from the
height transfer theorem at the index `t + 190`. -/
theorem IsGenericAtLevel.arakelov_inequality (tame : X.IsGenericAtLevel 𝒮 t (t + 1200) z)
    (hom : IsAlgHomOn ℚ̄ z z.domain) (one_le : 1 ≤ H) (low : ∀ c ∈ 𝔠, absLogHeight₁ c ≤ H)
    (hM : M ≤ 𝒮 t) (one : X.x a = 1)
    (mem : algebraMap ℚ̄ ℂ ∘ z ∘ X.x ∈ thetaNullCone ι M) :
    (8 * n + 5) * absLogHeight (z ∘ X.x) ≤ 2 * g * (n + 1) *
      (absLogHeight (z ∘ X.jacobianMinor) - 2 * X.n * absLogHeight (z ∘ X.x)) +
        𝒮 (t + 971) * H := by
  -- The cone is constructible, with small equations. So `X` has an étale model in the cone, and the
  -- inequality without error term holds on its curves.
  have absorbs := absorbs_id
  have data_le : g + n ≤ 𝒮 t := (le_of_largeThetaLevel_dvd large).trans hM
  obtain ⟨N, y, y_eq, cone⟩ :=
    (tame.mono (t.le_add_right 150)).exists_etaleModel hom (isSmallConstructible_thetaNullCone
      (four_dvd_of_largeThetaLevel_dvd large) absorbs (by omega) hM) (by omega) mem
  have curves := arakelov_inequality_on_curves large one y_eq cone
  -- Transfer it to the point. The minors and the two weights have index `t + 190`, and the transfer
  -- theorem adds 781 steps.
  have transfer : (2 * g * (n + 1) * (2 * X.n) + (8 * n + 7) - 2) * absLogHeight (z ∘ X.x) ≤
      2 * g * (n + 1) * absLogHeight (z ∘ X.jacobianMinor) + 𝒮 (t + 971) * H :=
    mod_cast (tame.mono le_self_add).mul_absLogHeight_le hom one_le low
      (fun I ↦ by small [tame.jacobianMinor_mem I]) (jacobianMinor_basisIndex one) one
      (by small) (by small [tame.n_le]) curves
  linear_combination transfer

end FunctionField.AffineModel

open FunctionField AffineModel in
/-- **Arakelov's inequality at a point over a number field**: `(8 n + 5) h(y) ≤ 2 g (n + 1) A + C`.
Here `y`, with `y a = 1`, lists the theta constants in genus `g` of a level `M` divisible by
`largeThetaLevel (g + n)`, so that `2 h(y)` is a height for the Hodge class; and `A` bounds the
height of `y` for the canonical class of an `m`-fold through `y` (`canonical`).

The variety is given by small equations, of degree and logarithmic height at most `𝒮 t`, which make
each coordinate algebraic over the `m` coordinates `y ∘ e` and a set `S` of numbers of height at
most `H ≥ 1` (`root`). The point is general on it: `y ∘ e` has no equation over `S`, even of the far
larger size `𝒮 (t + 1330)` (`free`). The level `M` is at most `𝒮 t` too (`hM`). The error is
`C = 𝒮 (t + 981) H`, where `𝒮 s = ack 5 s` is a value of Ackermann's function; the offsets of the
index pay for the steps of elimination. -/
theorem Size.CanonicalClassHeightLE.mul_absLogHeight_le {L : Type} [Field L] [NumberField L]
    {i : L →+* ℂ} {y : ThetaChar ι M → L} (hy : i ∘ y ∈ thetaNullCone ι M) (ha : y a = 1)
    (hM : M ≤ 𝒮 t) {S : Set L} (one_le : 1 ≤ H) (low : S ⊆ numbersOfHeightLE L H)
    {m : ℕ} {e : Fin m → ThetaChar ι M}
    (root : ∀ c, y c ∈ smallPolyRoots (𝒮 t) (S ∪ .range (y ∘ e)))
    (free : ¬HasSmallRelation (𝒮 (t + 1330)) S (y ∘ e))
    (canonical : CanonicalClassHeightLE y S (𝒮 (t + 12)) A e) :
    (8 * n + 5) * absLogHeight y ≤ 2 * g * (n + 1) * A + 𝒮 (t + 981) * H := by
  -- Read the data in `ℚ̄`. A set `𝔠` of few constants is enough; counting it and the `M ^ (2 g)`
  -- coordinates costs ten steps of the index.
  have absorbs := absorbs_id
  let φ : L →+* ℚ̄ := i.codRestrict _ fun c ↦
    mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic c).algHom i.toRatAlgHom)
  replace root (c) : φ (y c) ∈ smallPolyRoots (𝒮 t) (id '' (φ '' S) ∪ .range (φ ∘ y ∘ e)) := by
    simpa [Set.image_union, ← Set.range_comp] using
      (map_mem_smallPolyRoots_iff φ.injective).2 (root c)
  obtain ⟨𝔠, subset, card_le, root_𝔠⟩ := exists_finset_forall_mem_smallPolyRoots root
  have g_le : g ≤ 𝒮 t := le_self_add.trans ((le_of_largeThetaLevel_dvd large).trans hM)
  have few : Nat.card (ThetaChar ι M) + 𝔠.card ≤ 𝒮.dim (t + 10) := by
    grw [card_le, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
    small
  replace free : ¬HasSmallRelation (𝒮 (t + 1330)) 𝔠 (φ ∘ y ∘ e) :=
    mt (·.mono le_rfl subset) ((hasSmallRelation_map_iff φ.injective).not.2 free)
  replace low : ↑𝔠 ⊆ numbersOfHeightLE ℚ̄ H := subset.trans (by simpa using! low)
  -- Spread `y` out to a general point `z` of a small variety `X` with parameters indexed by `e`,
  -- at the cost of `120` steps.
  obtain ⟨K, _, _, X, z, tame : X.IsGenericAtLevel 𝒮 (t + 10) (t + 1210) z, hom,
      value : z ∘ X.x = φ ∘ y, rfl, rfl : X.basisIndex = e⟩ :=
    exists_isGenericAtLevel_isAlgHomOn absorbs few (t := t + 1210) (y := φ ∘ y) (T := e)
      (fun c ↦ mem_smallPolyRoots_of_le (root_𝔠 c) le_self_add) (by simpa using! free)
  have one : X.x a = 1 := tame.x_eq_one ((congrFun value a).trans (by simp [ha]))
  -- The values `J(z)` are the minors of a tangent frame `v`, of height at most `2 m h(y) + A`.
  obtain ⟨v, tangent, dual, height_le⟩ := canonical
  replace tangent (r) : φ ∘ v r ∈ relationTangentSpace (𝒮 (t + 12)) (z ∘ X.x) 𝔠 :=
    value ▸ relationTangentSpace_anti le_rfl subset ((map_mem_relationTangentSpace φ).2 (tangent r))
  have minors : z ∘ X.jacobianMinor = φ ∘ frameMinor y v := by
    rw [tame.comp_jacobianMinor hom tangent (by simp [dual, apply_ite φ]), value, frameMinor_map]
  -- Apply the inequality at `z`.
  calc (8 * n + 5) * absLogHeight y
    _ ≤ 2 * g * (n + 1) * (absLogHeight (frameMinor y v) - 2 * X.n * absLogHeight y) +
        𝒮 (t + 981) * H := by
      simpa only [value, minors, Function.comp_def φ, absLogHeight_map] using
        tame.arakelov_inequality large hom one_le low (by small) one
          (by rwa [value])
    _ ≤ _ := by grw [height_le, Fintype.card_fin, add_sub_cancel_left]
