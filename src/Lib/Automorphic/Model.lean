import Lib.Automorphic.Degree.Basis
import Lib.CommAlg.Submodule.Pow
import Lib.Hermitian.Model.Image

/-!
# Models given by automorphic forms

This file defines what it means for a projective embedding of an arithmetic quotient `Γ \ X` of a
hermitian symmetric domain to be given by automorphic forms, as in the theorem of Baily and Borel. A
cusp form `β` is a *boundary form* if it decays much faster than the cusp forms of its weight and
serves as a denominator (`IsBoundaryForm`). A weight is *large* if it meets an explicit bound that
makes Poincaré series converge and its boundary forms have no common zero (`IsLargeWeight`). Cusp
forms `θ_i` *generate* if they span those of a large weight (`GeneratesForms`).

A *model* (`Model`) is a projective embedding of `Γ \ X` by holomorphic functions of polynomial
growth, with locally closed image. It is *automorphic* if its coordinates generate and it is covered
by affine charts that are étale over affine space, each the set where a boundary form among the
coordinates is not zero. The charts must also make a power of their Wronskian a product of
coordinates, up to one constant (`Model.WronskianChart`, `Model.IsAutomorphic`). Such models are
studied in `Lib.Automorphic.BailyBorel` and underlie the towers of `New.Shimura.CanonicalTower`.

Reference: Baily, Borel, Compactification of arithmetic quotients of bounded symmetric domains,
1966, §10 (as stated in Milne, Shimura varieties and moduli, 2011, Thm 4.2).
-/

open MvPolynomial

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n}

variable (D) in
/-- The cusp form `β` of weight `k` and level three is a *boundary form*: it decays faster than the
cusp forms of weight `k`, and its powers multiply the forms of each deeper level, of weight
divisible by `k`, into polynomials in cusp forms of weight `k`. -/
structure IsBoundaryForm (k : ℕ) (β : (Fin n → ℝ) → ℂ) : Prop where
  /-- `β` is a cusp form of weight `k` and level three. -/
  mem : β ∈ D.boundedForms (D.congruenceSubgroup 3) k
  /-- For some cusp forms `z_i` of weight `k` and level three, `|β| ≤ C |z| ^ 2` in the Petersson
  norms. So `β / z` tends to zero at the cusps. -/
  exists_isBigO : ∃ r, ∃ z : _ → Fin r → ℂ,
    (∀ i, (z · i) ∈ D.boundedForms (D.congruenceSubgroup 3) k) ∧
      D.peterssonNorm k β =O[.principal D.domain] (D.peterssonNorm k z · ^ 2)
  /-- If `f` is a form of weight `k j` for a subgroup `Λ` of finite index and level three, then
  `β ^ (j + 1) f` is a polynomial in cusp forms of weight `k` for `Λ`. -/
  pow_mul_mem : ∀ Λ ≤ D.congruenceSubgroup 3, Λ.FiniteIndex →
    ∀ j : ℕ, ∀ f ∈ D.automorphicForms Λ (k * j),
    D.restrict (β ^ (j + 1) * f) ∈ D.cuspFormSpace Λ k ^ (2 * j + 1)

variable {Γ : Subgroup D.aut} {k : ℕ} {κ : Type} {θ : (Fin n → ℝ) → κ → ℂ}
  {β : (Fin n → ℝ) → ℂ} [Fintype κ]

variable (D) in
/-- The weight `k` is *large*: Poincaré series of weight `k` converge, and the boundary forms of
weight `k` have no common zero. This makes the cusp forms of weight `k` embed the quotients by all
arithmetic groups of level three. -/
structure IsLargeWeight (k : ℕ) : Prop where
  /-- The bound, crude, above which Poincaré series converge fast. -/
  le_weight : 8 * (n ^ 2 + 1) ≤ k
  /-- The boundary forms have no common zero. -/
  exists_isBoundaryForm : ∀ y ∈ D.domain, ∃ β, D.IsBoundaryForm k β ∧ β y ≠ 0

theorem IsLargeWeight.pos (large : D.IsLargeWeight k) : 0 < k :=
  large.le_weight.trans_lt' (by positivity)

variable (D) in
/-- The `θ_i` span the cusp forms of a large weight `k` (`IsLargeWeight`) for an arithmetic group
`Γ` of level three. It follows that near each point they generate the forms whose weights are
divisible by `k`, and that they embed `Γ \ X` in projective space
(`Lib.Automorphic.BailyBorel.Embedding`). -/
structure GeneratesForms (Γ : Subgroup D.aut) (k : ℕ) {κ : Type} [Fintype κ]
    (θ : (Fin n → ℝ) → κ → ℂ) :
    Prop extends D.SpansCuspForms Γ k θ, D.IsLargeWeight k where
  finiteIndex : Γ.FiniteIndex
  /-- `Γ` lies in the principal congruence subgroup of level three, so it acts freely. -/
  le_congruenceSubgroup : Γ ≤ D.congruenceSubgroup 3

/-- A boundary form decays twice as fast as generators of its weight. -/
theorem GeneratesForms.isBigO_sq (hθ : D.GeneratesForms Γ k θ) (hβ : D.IsBoundaryForm k β) :
    D.peterssonNorm k β =O[.principal D.domain] (D.peterssonNorm k θ · ^ 2) := by
  -- The forms `z` that bound `β` are linear combinations of the generators.
  obtain ⟨_, z, hz, fast⟩ := hβ.exists_isBigO
  choose a eq using fun i ↦ hθ.exists_eq_sum (boundedForms_anti hθ.le_congruenceSubgroup (hz i))
  have linear : z =O[.principal D.domain] θ :=
    ((Matrix.of a).mulVecLin.toContinuousLinearMap.isBigO_comp θ _).congr'
      (fun y hy ↦ funext fun i ↦ (eq i y hy).symm) .rfl
  exact fast.trans ((linear.norm_norm.mul (Asymptotics.isBigO_refl ..)).pow 2)

omit [Fintype κ] in
/-- A function in the `j`-th power of the span of the `θ_i`, on the domain, is a homogeneous
polynomial of degree `j` in them. -/
theorem exists_eq_eval_of_mem_span_pow {j f}
    (hf : D.restrict f ∈ Submodule.span ℂ (.range fun i ↦ D.restrict (θ · i)) ^ j) :
    ∃ F : MvPolynomial κ ℂ, F.IsHomogeneous j ∧ ∀ y ∈ D.domain, f y = eval (θ y) F :=
  (Submodule.mem_span_range_pow_iff.1 hf).imp fun F ↦ .imp_right fun eq y hy ↦ by
    simpa [aeval_def, eval₂_eq, eval_eq, restrict] using congr($eq ⟨y, hy⟩).symm

/-- If `f` is a form of weight `k j` and `β` is a boundary form, then `β ^ (j + 1) f` is a
polynomial in the generators `θ`. -/
theorem GeneratesForms.exists_pow_mul_eq_eval (hθ : D.GeneratesForms Γ k θ)
    (hβ : D.IsBoundaryForm k β) (j f) (hf : f ∈ D.automorphicForms Γ (k * j)) :
      ∃ F : MvPolynomial κ ℂ,
      F.IsHomogeneous (2 * j + 1) ∧ ∀ y ∈ D.domain, β y ^ (j + 1) * f y = eval (θ y) F :=
  exists_eq_eval_of_mem_span_pow <| pow_le_pow_left' hθ.spans _
    (hβ.pow_mul_mem Γ hθ.le_congruenceSubgroup hθ.finiteIndex j f hf)

namespace Model

/-- A *Wronskian chart* of a model of weight `k`: coordinates `θ_(J 0), …, θ_(J N)`, `N = dim X`,
such that the open set `θ_(J 0) ≠ 0` of `Γ \ X` is affine, with the ring `ℂ[θ / θ_(J 0)]`, and étale
over affine space by the ratios `θ_(J i) / θ_(J 0)`. It is affine because `θ_(J 0)` is a boundary
form, provided that the coordinates generate (`GeneratesForms`). It is étale because the Wronskian
`W` of the `θ_(J i)` has no zero there, for a reason that holds over `ℤ`: up to the constant `ω`,
the power `W ^ k` is a product of coordinates that divide `θ_(J 0) ^ 2`. -/
@[ext]
structure WronskianChart (P : D.Model) (k : ℕ) (ω : ℂ) where
  /-- The indices of the coordinates. -/
  toFun : Fin (D.dim + 1) → P.κ
  /-- The first coordinate vanishes on the boundary. -/
  isBoundaryForm : D.IsBoundaryForm k (P.θ · (toFun 0))
  /-- The `k`-th power of the Wronskian is a monomial in the coordinates, of the degree given by the
  weight. Each factor `θ_u` is a unit on the chart: the inverse of `θ_u / θ_(J 0)` is again a ratio
  `θ_i / θ_(J 0)`. -/
  exists_factor : ∃ factor : Fin (D.wronskianDegree k) → P.κ,
    (∀ l, ∃ i, ∀ y ∈ D.domain, P.θ y (factor l) * P.θ y i = P.θ y (toFun 0) ^ 2) ∧
      ∀ y ∈ D.domain, D.wronskianPowers k P.θ ω y toFun = ∏ l, P.θ y (factor l)

variable {P : D.Model} {ω : ℂ}

instance : CoeFun (P.WronskianChart k ω) fun _ ↦ Fin (D.dim + 1) → P.κ := ⟨(·.toFun)⟩

/-- A chart is determined by its indices. -/
instance : Finite (P.WronskianChart k ω) :=
  .of_injective (·.toFun) fun _ _ ↦ WronskianChart.ext

/-- The indices of some coordinates whose product is the power of the Wronskian. -/
noncomputable def WronskianChart.factor (J : P.WronskianChart k ω) :
    Fin (D.wronskianDegree k) → P.κ := J.exists_factor.choose

/-- Each factor is a unit on the chart. -/
theorem WronskianChart.exists_mul_eq (J : P.WronskianChart k ω) (l) :
    ∃ i, ∀ y ∈ D.domain, P.θ y (J.factor l) * P.θ y i = P.θ y (J 0) ^ 2 :=
  J.exists_factor.choose_spec.1 l

/-- The power of the Wronskian is the product of the factors. -/
theorem WronskianChart.wronskian_pow (J : P.WronskianChart k ω) :
    ∀ y ∈ D.domain, D.wronskianPowers k P.θ ω y J = ∏ l, P.θ y (J.factor l) :=
  J.exists_factor.choose_spec.2

/-- The monomial that gives the power of the Wronskian, at the values `x` of the coordinates. -/
abbrev WronskianChart.monomial (J : P.WronskianChart k ω) {A : Type} [CommMonoid A] (x : P.κ → A) :
    A := ∏ l, x (J.factor l)

/-- A chart of positive weight is étale: its Wronskian has no zero off the first coordinate. -/
theorem WronskianChart.wronskian_ne_zero (J : P.WronskianChart k ω) (pos : 0 < k) {y}
    (hy : y ∈ D.domain) (ne : P.θ y (J 0) ≠ 0) : D.wronskians P.θ y J ≠ 0 := by
  -- The factors of its power divide the square of the first coordinate, so they are not zero.
  have factor (l) : P.θ y (J.factor l) ≠ 0 :=
    have ⟨_, eq⟩ := J.exists_mul_eq l
    left_ne_zero_of_mul ((eq y hy).trans_ne (pow_ne_zero 2 ne))
  intro zero
  simpa [wronskianPowers, zero, pos.ne', Finset.prod_eq_zero_iff, factor] using
    (J.wronskian_pow y hy).symm

/-- A constant `ω` whose Wronskian charts cover the quotient, if there is one. It compares the forms
of weight `k` with the `k`-th powers of algebraic volume forms. -/
def wronskianFactor (P : D.Model) (k : ℕ) : ℂ :=
  Classical.epsilon fun ω ↦ ∀ y ∈ D.domain, ∃ J : P.WronskianChart k ω, P.θ y (J 0) ≠ 0

/-- The atlas of the model, as a type: its members are the Wronskian charts whose constant `ω` is
`wronskianFactor`. -/
abbrev Atlas (P : D.Model) (k : ℕ) : Type := P.WronskianChart k (P.wronskianFactor k)

/-- The model `P` is *automorphic* of weight `k`: its coordinates are nonzero cusp forms that span
those of the large weight `k` (`GeneratesForms`), and it is covered by affine étale charts on which
`ω W ^ k` is a product of coordinates, with one constant `ω` for all (`WronskianChart`). -/
structure IsAutomorphic (P : D.Model) (k : ℕ) : Prop extends D.GeneratesForms P.Γ k P.θ where
  /-- No coordinate vanishes identically on the domain. -/
  restrict_ne_zero : ∀ i, D.restrict (P.θ · i) ≠ 0
  /-- For some constant `ω`, each point lies in a chart. -/
  exists_cover : ∃ ω, ∀ y ∈ D.domain, ∃ J : P.WronskianChart k ω, P.θ y (J 0) ≠ 0

/-- Each point of an automorphic model lies in a chart of the atlas, whose constant is chosen so
that its charts cover, if any constant does. -/
theorem IsAutomorphic.exists_wronskianChart (hP : P.IsAutomorphic k) :
    ∀ y ∈ D.domain, ∃ J : P.Atlas k, P.θ y (J 0) ≠ 0 :=
  Classical.epsilon_spec hP.exists_cover

end Model

end HermitianDatum
