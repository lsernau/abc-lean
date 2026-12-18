import Lib.CommAlg.Etale.UnramifiedNormal
import Lib.NodalModel.Node.Defs

/-!
# The Morse lemma and the structure of nodes

This file shows that a nodal curve is étale locally `x y = b` at each singular point. Let `B` be an
affine complete intersection curve over a Dedekind domain `A` that is nodal: its singular locus is
unramified over `A`. Let `q` be a singular point, and let `π` be a uniformiser at the prime under
`q`. Then at `q` the curve is étale locally `x y = b` at the origin, with `b` zero or a power of
`π` (`IsNodal.exists_isNodeAt`). `Lib.NodalModel.Node.Ideal` draws the consequences for the
fibres.

Eliminating variables reduces this to a curve `g = 0` on a surface `S` with étale coordinates, at a
critical point where the Hessian of `g` does not vanish (`exists_isNodeAt_of_hessian_ne_zero`).
There the partial derivatives of `g` are coordinates, so the critical locus is étale over `A`, and
on it `g` is a unit times some `b`. Differentiating this congruence shows that `v g + u b` is a
quadratic form in the partial derivatives, for units `u` and `v`. The form splits on an étale
neighbourhood. Comparing Hessians at the point (`sq_mul_hessian_eq`) shows that the discriminant of
the form does not vanish, and that its two factors are coordinates.

Reference: The Stacks project, Algebraic Curves §53.20, Lemma 53.20.12; Semistable Reduction, Lemma
55.14.2; SGA 7 XV.
-/

open Algebra IsLocalRing
open FunctionField (jacobian partials)

noncomputable section

/-- A uniformiser `π` at a prime `p` of a Dedekind domain generates `p` locally: it generates `p L`
in each ring `L` where the elements outside `p` become units. -/
theorem Ideal.map_eq_span_singleton_of_notMem_sq {A L : Type*} [CommRing A] [IsDedekindDomain A]
    [CommRing L] {p : Ideal A} {π : A} (mem : π ∈ p) (notMem : π ∉ p ^ 2)
    (f : A →+* L) (unit : ∀ e ∉ p, IsUnit (f e)) : p.map f = Ideal.span {f π} := by
  -- Write `(π) = p J`. Then `J ⊈ p`, so `J L = L`.
  obtain ⟨J, factors⟩ : p ∣ Ideal.span {π} := Ideal.dvd_span_singleton.2 mem
  rw [← Ideal.span_singleton_le_iff_mem, factors, sq] at notMem
  obtain ⟨e, he, off⟩ := IsConcreteLE.not_le_iff_exists.1 (mt Ideal.mul_mono_right notMem)
  have top : J.map f = ⊤ := Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ he) (unit e off)
  simpa [Ideal.map_mul, Ideal.map_span, top] using congrArg (Ideal.map f) factors.symm

/-- Let `Z` be étale over a Dedekind domain `A`, let the prime `q` lie over `p`, and let `π`
generate the maximal ideal `p A_p` of `A_p`. Then each `r` in `Z` satisfies `s r = w b`, where `s`
and `w` lie outside `q` and `b` is zero or a power of `π`. -/
theorem Algebra.Etale.exists_locally_associated_zero_or_pow {A Z : Type*} [CommRing A]
    [IsDedekindDomain A] [CommRing Z] [Algebra A Z] [Etale A Z] (q : Ideal Z) [q.IsPrime] (r : Z)
    {p : Ideal A} [p.IsPrime] [q.LiesOver p] {π : A}
    (hπ : p.map (algebraMap A (Localization.AtPrime p)) = .span {algebraMap A _ π}) :
    ∃ b ∈ insert 0 (Set.range (π ^ ·)), ∃ s w, s ∉ q ∧ w ∉ q ∧ s * r = w * algebraMap A Z b := by
  -- The prime `p` generates the maximal ideal of the local ring `L` at the point, so `π` does.
  let L := Localization.AtPrime q
  let := Localization.AtPrime.algebraOfLiesOver p q
  have max_eq : maximalIdeal L = Ideal.span {algebraMap A L π} := by
    rw [← IsUnramifiedAt.map_eq A p q, IsScalarTower.algebraMap_eq A (Localization.AtPrime p) L,
      ← Ideal.map_map, hπ, Ideal.map_span, Set.image_singleton, RingHom.comp_apply]
  -- So the Noetherian domain `L` is a discrete valuation ring or a field.
  have : IsNoetherianRing L := EssFiniteType.isNoetherianRing A L
  have : IsDomain L := (isDomain_and_isIntegrallyClosed A q).1
  obtain ⟨b, hb, u, hu⟩ : ∃ b ∈ insert 0 (Set.range (π ^ ·)),
      Associated (algebraMap A L b) (algebraMap Z L r) := by
    obtain zero | ne := eq_or_ne (Ideal.span {algebraMap Z L r}) ⊥
    · simp_all
    obtain ⟨n, power⟩ := exists_maximalIdeal_pow_eq_of_principal L ⟨_, max_eq⟩ _ ne
    rw [max_eq, Ideal.span_singleton_pow, ← map_pow] at power
    exact ⟨_, .inr ⟨n, rfl⟩, Ideal.span_singleton_eq_span_singleton.1 power.symm⟩
  -- Clear denominators in `r = b u` with the unit `u = w / s`.
  obtain ⟨⟨w, s⟩, fraction⟩ := IsLocalization.mk'_surjective q.primeCompl u.1
  have hw : w ∈ q.primeCompl :=
    (IsLocalization.AtPrime.isUnit_mk'_iff L q w s).1 (by simp [fraction])
  obtain ⟨t, cleared⟩ : ∃ t : q.primeCompl, t * (r * s) = t * (algebraMap A Z b * w) := by
    rw [← IsLocalization.eq_iff_exists _ L]
    simp [← hu, ← fraction, mul_assoc, IsScalarTower.algebraMap_apply A Z L]
  exact ⟨b, hb, t * s, t * w, (t * s).2, mul_mem t.2 hw, by linear_combination cleared⟩

variable {A S B k : Type} [CommRing A] [CommRing S] [CommRing B] [Algebra A S] [Algebra A B]
  [Field k] [Algebra A k]

theorem AlgHom.under_ker (ρ : B →ₐ[A] k) : (RingHom.ker ρ).under A = RingHom.ker (algebraMap A k) :=
  Ideal.ext (by simp)

/-- A prime ideal is the kernel of the map to an algebraic closure of its residue field. -/
theorem Ideal.ker_algebraMap_algebraicClosure (P : Ideal A) [P.IsPrime] :
    RingHom.ker (algebraMap A (AlgebraicClosure P.ResidueField)) = P :=
  Ideal.ext (by simp [IsScalarTower.algebraMap_apply A P.ResidueField (AlgebraicClosure _)])

variable (A) in
/-- A prime ideal is the kernel of a geometric point. -/
theorem Ideal.exists_algHom_ker_eq (q : Ideal B) [q.IsPrime] :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : Algebra A k) (ρ : B →ₐ[A] k),
    RingHom.ker ρ = q :=
  ⟨AlgebraicClosure q.ResidueField, _, inferInstance, _, IsScalarTower.toAlgHom ..,
    q.ker_algebraMap_algebraicClosure⟩

/-- Let `p` be the kernel of the map from `A` to a field `k`. Then the residue field of `p` embeds
in `k` over `A`. -/
theorem Ideal.nonempty_algHom_of_ker_eq {p : Ideal A} [p.IsPrime]
    (ker_eq : RingHom.ker (algebraMap A k) = p) : Nonempty (p.ResidueField →ₐ[A] k) :=
  ⟨ResidueField.liftₐ p (ofId A k) ker_eq.ge fun _ ha ↦ Ne.isUnit (mt (ker_eq.le ·) ha)⟩

namespace Curve

/-! ### The Morse lemma -/

open Polynomial in
/-- If the discriminant `β² - 4 α γ` and `w` do not vanish at a geometric point `ρ`, then on an
étale neighbourhood of `ρ` the polynomial `X² - β X + α γ` has a root `τ` such that `τ w` is a
unit. -/
theorem exists_etale_quadratic_root_of_discr_ne_zero [IsAlgClosed k] (ρ : S →ₐ[A] k) {α β γ w : S}
    (discr : discrim (ρ α) (ρ β) (ρ γ) ≠ 0) (hw : ρ w ≠ 0) :
    ∃ (T : CommAlgCat.{0} A) (φ : S →ₐ[A] T) (σ : T →ₐ[A] k) (τ : T),
      φ.toRingHom.Etale ∧ (∀ s, σ (φ s) = ρ s) ∧ τ ^ 2 - φ β * τ + φ α * φ γ = 0 ∧
        IsUnit (τ * φ w) := by
  -- One of the roots at the point is not zero, and it is simple.
  obtain ⟨t, ht, root⟩ : ∃ t ≠ 0, t ^ 2 - ρ β * t + ρ α * ρ γ = 0 := by
    obtain ⟨t, root⟩ : ∃ t, t ^ 2 + -ρ β * t + ρ α * ρ γ = 0 := by
      simpa using IsAlgClosed.exists_root _
        ((degree_quadratic (b := -ρ β) (c := ρ α * ρ γ) one_ne_zero).trans_ne two_ne_zero)
    obtain rfl | ne := eq_or_ne t 0
    exacts [⟨ρ β, by grind [discrim]⟩, ⟨t, by grind⟩]
  have simple : 2 * t - ρ β ≠ 0 := by grind [discrim]
  -- Adjoin a root `τ`, and invert `τ w` and the derivative of the polynomial.
  let P : StandardEtalePair S :=
    { f := X ^ 2 - C β * X + C (α * γ)
      monic_f := by monicity!
      g := (C 2 * X - C β) * (X * C w)
      cond := ⟨X * C w, 0, 1, by simp [one_add_one_eq_two]⟩ }
  algebraize [ρ.toRingHom, (algebraMap S P.Ring).comp (algebraMap A S)]
  let φ := IsScalarTower.toAlgHom A S P.Ring
  have point : P.HasMap t := ⟨by simpa [P], by simpa [P, map_ofNat] using! ⟨simple, hw, ht⟩⟩
  have root' : P.X ^ 2 - φ β * P.X + φ α * φ γ = 0 := by simpa [P] using! P.hasMap_X.1
  have unit : IsUnit (P.X * φ w) :=
    isUnit_of_mul_isUnit_right (by simpa only [P, map_mul, aeval_X, aeval_C] using! P.hasMap_X.2)
  exact ⟨.of A P.Ring, φ, (P.lift t point).restrictScalars A, P.X,
    RingHom.etale_algebraMap.2 inferInstance, (P.lift t point).commutes, root', unit⟩

variable {x : Fin 2 → S} (hx : IsEtaleCoordinates A x) {g : S} {b : A}
include hx

/-- Two functions `y` on a surface whose Jacobian does not vanish at a point `ρ` are étale
coordinates on an étale neighbourhood `φ : S → T` of `ρ`, with a point `σ` above `ρ`. -/
theorem exists_isEtaleCoordinates_of_jacobian_ne_zero (ρ : S →ₐ[A] k) {y : Fin 2 → S}
    (ne : ρ (jacobian (partials A x) y) ≠ 0) :
    ∃ (T : CommAlgCat.{0} A) (φ : S →ₐ[A] T) (σ : T →ₐ[A] k),
      φ.toRingHom.Etale ∧ (∀ s, σ (φ s) = ρ s) ∧ IsEtaleCoordinates A (φ ∘ y) :=
  ⟨.of A (Localization.Away (jacobian (partials A x) y)), IsScalarTower.toAlgHom ..,
    IsLocalization.Away.liftAlgHom _ ne.isUnit,
    RingHom.etale_algebraMap.2 inferInstance, by simp,
    hx.localizationAway_jacobian y⟩

/-- The quadratic normal form in the Morse lemma. Suppose that the partial derivatives `z` of `g` in
the coordinates `x` are themselves étale coordinates, and that they vanish at the point `ρ`. Let
`s g - w b` vanish on the critical locus `z = 0`, where `s` and `w` do not vanish at `ρ`. Then
`v g + u b` is a quadratic form in `z` with coefficients in `S`, where `u` and `v` do not vanish at
`ρ`. -/
theorem exists_quadratic_sub_mul_eq_mul {z : Fin 2 → S} (hz : IsEtaleCoordinates A z)
    (gradient : ∀ i, partials A x i g = z i) {ρ : S →ₐ[A] k} (critical : ∀ i, ρ (z i) = 0) {s w : S}
    (hs : ρ s ≠ 0) (hw : ρ w ≠ 0)
    (mem : s * g - w * algebraMap A S b ∈ Ideal.span (Set.range z)) :
    ∃ u v α β γ, ρ u ≠ 0 ∧ ρ v ≠ 0 ∧
      α * z 0 ^ 2 + β * (z 0 * z 1) + γ * z 1 ^ 2 - u * algebraMap A S b = v * g := by
  -- The operator `f ↦ f - ∑ z j * ∂f / ∂z j` removes the terms that are linear in `z`. Apply it to
  -- both sides of the congruence.
  obtain ⟨c, linear : ∑ i, c i * z i = s * g - w * algebraMap A S b⟩ :=
    Ideal.mem_span_range_iff_exists_fun.1 mem
  let d := partials A z
  let m (i j) := d j (c i) - s * d j (x i)
  let u := w - ∑ j, z j * d j w
  let v := ∑ j, z j * d j s - s
  have chain (j) : d j g = ∑ i, z i * d j (x i) := by
    simpa [gradient] using hx.apply_algHom (.id A S) (d j) g
  -- The left side becomes `-∑ z i * z j * ∂ c i / ∂ z j`. By the chain rule the right side becomes
  -- `-v g - u b - s ∑ z i * z j * ∂ x i / ∂ z j`. So `∑ m i j * z i * z j - u b = v g`.
  refine ⟨u, v, m 0 0, m 0 1 + m 1 0, m 1 1, by simpa [u, critical],
    by simpa [v, critical], ?_⟩
  have euler := congr(∑ j, z j * d j $linear)
  simp [u, v, d, chain, hz.partials_apply] at euler linear ⊢
  linear_combination euler - linear

omit hx

/-! Let `P` present `B` as a curve `g = 0` on a surface `S`, and let `ρ` be a point of the curve. -/

section Plane

variable (P : CoordinatePresentation A B 2 1) {ρ : B →ₐ[A] k}
  (critical : ∀ i, ρ (P.gradient (P.relation 0) i) = 0)
  (hessian : ρ P.hessian ≠ 0)

section Neighbourhood

variable {T : Type} [CommRing T] [Algebra A T] {φ : P.Ring →ₐ[A] T} (etale : φ.toRingHom.Etale)
  {σ : T →ₐ[A] k} (above : ∀ s, σ (φ s) = ρ (P.π s))
include etale above

/-- Let `ρ` be a point of the curve `g = 0` in `S`. Suppose that on an étale neighbourhood of `ρ` in
`S` the function `y₀ y₁ - b` is a unit times `g`, for étale coordinates `y` that vanish at the
point. Then `ρ` is a node with parameter `b`. -/
theorem isNodeAt_of_isEtaleCoordinates {y : Fin 2 → T} (hy : IsEtaleCoordinates A y)
    (vanish : ∀ i, σ (y i) = 0) {c : T} (unit : IsUnit c)
    (equation : y 0 * y 1 - algebraMap A T b = c * φ (P.relation 0)) :
    IsNodeAt (RingHom.ker ρ) b := by
  -- The curve `C` cut out of `T` is étale over the given one and over `x y = b`.
  let J := Ideal.span {φ (P.relation 0)}
  let ψ := Ideal.Quotient.mkₐ A J
  have onto : Function.Surjective ψ := Ideal.Quotient.mk_surjective
  have ker_ψ : RingHom.ker ψ = J := Ideal.mk_ker
  obtain ⟨χ, etale_χ, χ_apply : ∀ s, χ (P.π s) = ψ (φ s)⟩ :=
    AlgHom.exists_etale_of_surjective etale P.surjective onto
      (by simp [ker_ψ, J, P.ker_eq, Set.range_unique, Ideal.map_span])
  let ν : MvPolynomial (Fin 2) A →ₐ[A] NodeRing b := Ideal.Quotient.mkₐ A _
  have cut_out : RingHom.ker ψ = (RingHom.ker ν).map (MvPolynomial.aeval y) := by
    rw [ker_ψ, show RingHom.ker ν = _ from Ideal.mk_ker]
    simp [J, Ideal.map_span, equation, Ideal.span_singleton_mul_left_unit unit]
  obtain ⟨χ', etale', χ'_apply : ∀ p, χ' (ν p) = ψ (MvPolynomial.aeval y p)⟩ :=
    AlgHom.exists_etale_of_surjective hy Ideal.Quotient.mk_surjective onto cut_out
  have on_curve : σ (φ (P.relation 0)) = 0 := by simp [above]
  let τ := Ideal.Quotient.liftₐ J σ ((RingHom.ker _).span_singleton_le_iff_mem.2 on_curve)
  have origin (i) : τ (χ' (ν (.X i))) = 0 := by simpa [χ'_apply] using! vanish i
  have point (s) : τ (χ (P.π s)) = ρ (P.π s) := (congrArg τ (χ_apply s)).trans (above s)
  exact ⟨{ Ring := .of A (T ⧸ J)
           fromCurve := χ
           fromNode := χ'
           prime := ⟨RingHom.ker τ, RingHom.ker_isPrime τ⟩
           etale_fromCurve := etale_χ
           etale_fromNode := etale'
           comap_prime := Ideal.ext (P.surjective.forall.2 (by simp [point]))
           coord_mem := origin }⟩

include critical

/-- **The Hessian of a quadratic form under a change of variables.** Let `ρ` be a point of the curve
`g = 0` at which `dg` vanishes, and let `σ` be a point above it on an étale neighbourhood. There let
`v g + u b`, for functions `u`, `v` and a constant `b`, be a quadratic form in two functions `y`
that vanish at `σ`, where `u` does not vanish. Then at the point `v²` times the Hessian of `g` is
minus the discriminant of the form times the square of the Jacobian of `y`. -/
theorem sq_mul_hessian_eq {y : Fin 2 → T} (vanish : ∀ i, σ (y i) = 0) {u v α β γ : T}
    (hu : σ u ≠ 0) (quadratic : α * y 0 ^ 2 + β * (y 0 * y 1) + γ * y 1 ^ 2 -
      u * algebraMap A T b = v * φ (P.relation 0)) :
    σ v ^ 2 * ρ P.hessian =
      -discrim (σ α) (σ β) (σ γ) * σ (jacobian (partials A (φ ∘ P.coord)) y) ^ 2 := by
  -- At the point `g`, `dg`, `y` and `b` vanish. There let `H` be the Hessian matrix of `g`, `J` the
  -- Jacobian matrix of `y`, and `Q` the Hessian matrix of the form.
  have constant : algebraMap A k b = 0 := by simpa [above, vanish, hu] using congr(σ $quadratic)
  let d := partials A (φ ∘ P.coord)
  let H := (ρ.comp P.π).mapMatrix
    (Derivation.jacobian (partials A P.coord) (partials A P.coord · (P.relation 0)))
  let J := σ.mapMatrix (Derivation.jacobian d y)
  let Q := !![2 * σ α, σ β; σ β, 2 * σ γ]
  have twice : σ v • H = J.transpose * Q * J := by
    -- Differentiate twice by Leibniz' rule; all other terms have a factor that vanishes.
    ext i j
    have entry := congr(σ (d j (d i $quadratic)))
    simp [H, J, Q, d, P.etale.partials_algHom (P.etale.map etale), Matrix.mul_apply, above,
      critical, vanish, constant, map_ofNat] at entry ⊢
    linear_combination -entry
  -- Take determinants. That of `Q` is minus the discriminant.
  have discr : Q.det = -discrim (σ α) (σ β) (σ γ) := by grind [Matrix.det_fin_two_of, discrim]
  calc σ v ^ 2 * ρ P.hessian = σ v ^ 2 * H.det := congr(_ * $((ρ.comp P.π).map_det _))
    _ = (σ v • H).det := by simp
    _ = Q.det * J.det ^ 2 := by grind [Matrix.det_mul, Matrix.det_transpose]
    _ = _ := by rw [discr, ← σ.map_det, jacobian]

include hessian in
/-- Let `ρ` be a geometric point of the curve `g = 0` at which `dg` vanishes and the Hessian does
not. Suppose that on an étale neighbourhood `v g + u b` is a quadratic form in two functions `z`
that vanish at the point, where `u` and `v` do not vanish. Then `ρ` is a node with parameter `b`. -/
theorem isNodeAt_of_eq_quadratic [IsAlgClosed k] {z : Fin 2 → T} (vanish : ∀ i, σ (z i) = 0)
    {u v α β γ : T} (hu : σ u ≠ 0) (hv : σ v ≠ 0)
    (quadratic : α * z 0 ^ 2 + β * (z 0 * z 1) + γ * z 1 ^ 2 - u * algebraMap A T b =
      v * φ (P.relation 0)) : IsNodeAt (RingHom.ker ρ) b := by
  -- The Hessian does not vanish, so the discriminant does not.
  have discr : discrim (σ α) (σ β) (σ γ) ≠ 0 := by
    grind [sq_mul_hessian_eq P critical etale above vanish hu quadratic]
  -- Adjoin a root `τ` of `X² - β X + α γ`, and invert `τ`, `u` and `v`.
  obtain ⟨T', φ', σ', τ, etale', above' : ∀ s, σ' (φ' s) = σ s,
      root : τ ^ 2 - φ' β * τ + φ' α * φ' γ = 0, units⟩ :=
    exists_etale_quadratic_root_of_discr_ne_zero σ discr (w := u * v) (by simp [hu, hv])
  obtain ⟨unit_τ, unit_u, unit_v⟩ : IsUnit τ ∧ IsUnit (φ' u) ∧ IsUnit (φ' v) := by
    simpa using units
  obtain ⟨e, inverse : e * (τ * φ' u) = 1⟩ := (unit_τ.mul unit_u).exists_left_inv
  -- The form times `τ` is `(τ z₀ + γ z₁) (α z₀ + τ z₁)`. Divide the second factor by `τ u`. Then
  -- the product of the factors minus `b` is `g` times the unit `c = v / u`.
  let y := ![τ * φ' (z 0) + φ' γ * φ' (z 1), e * (φ' α * φ' (z 0) + τ * φ' (z 1))]
  have y_vanish : ∀ i, σ' (y i) = 0 := by simp [y, above', vanish]
  let c := e * τ * φ' v
  have equation : y 0 * y 1 - algebraMap A _ b = c * φ' (φ (P.relation 0)) := by
    have mapped := congr(φ' $quadratic)
    simp only [y, c, Matrix.cons_val, map_sub, map_add, map_mul, map_pow, φ'.commutes] at mapped ⊢
    linear_combination e * (τ * mapped + φ' (z 0) * φ' (z 1) * root) + algebraMap A _ b * inverse
  have unit : IsUnit c := ((IsUnit.of_mul_eq_one _ inverse).mul unit_τ).mul unit_v
  -- For the form `y₀ y₁`, of discriminant one, `c²` times the Hessian is minus the square of the
  -- Jacobian of `y`. So the factors `y` are coordinates near the point.
  have composite : (φ'.comp φ).toRingHom.Etale := etale.comp etale'
  have jacobian_ne : σ' (jacobian (partials A (φ'.comp φ ∘ P.coord)) y) ≠ 0 := by
    have identity : σ' c ^ 2 * ρ P.hessian =
        -σ' (jacobian (partials A (φ'.comp φ ∘ P.coord)) y) ^ 2 := by
      simpa [discrim] using sq_mul_hessian_eq P critical composite
        (by simp [above', above]) y_vanish
        (u := 1) (v := c) (α := 0) (β := 1) (γ := 0) (by simp) (by simpa using equation)
    grind [(unit.map σ').ne_zero]
  obtain ⟨T'', ι, σ'', open_subset, above'' : ∀ t, σ'' (ι t) = σ' t, hy⟩ :=
    exists_isEtaleCoordinates_of_jacobian_ne_zero (P.etale.map composite) σ' jacobian_ne
  exact isNodeAt_of_isEtaleCoordinates P (φ := ι.comp (φ'.comp φ)) (composite.comp open_subset)
    (by simp [above'', above', above]) hy (fun i ↦ (above'' _).trans (y_vanish i)) (unit.map ι)
    (by simpa using congr(ι $equation))

end Neighbourhood

include critical hessian in
/-- **Morse lemma.** Let `g = 0` be a curve on a surface with étale coordinates over a Dedekind
domain `A`, and let `ρ` be a geometric point of it, over the prime `p`, at which `dg` vanishes and
the Hessian does not. If `ϖ` generates the maximal ideal `p A_p`, then `ρ` is a node whose
parameter is zero or a power of `ϖ`. -/
theorem exists_isNodeAt_of_hessian_ne_zero [IsAlgClosed k] [IsDedekindDomain A] {p : Ideal A}
    [p.IsPrime] [(RingHom.ker ρ).LiesOver p] {ϖ : A}
    (hϖ : p.map (algebraMap A (Localization.AtPrime p)) = .span {algebraMap A _ ϖ}) :
    ∃ b ∈ insert 0 (Set.range (ϖ ^ ·)), IsNodeAt (RingHom.ker ρ) b := by
  -- On a neighbourhood `T` of the point the gradient `z` is a system of coordinates.
  let g := P.relation 0
  obtain ⟨T, φ, σ, etale, above : ∀ s, σ (φ s) = ρ (P.π s), hz⟩ :=
    exists_isEtaleCoordinates_of_jacobian_ne_zero P.etale (ρ.comp P.π) hessian
  set z := φ ∘ fun i ↦ partials A P.coord i g
  have gradient (i) : partials A (φ ∘ P.coord) i (φ g) = z i :=
    P.etale.partials_algHom (P.etale.map etale) ..
  have vanish (i) : σ (z i) = 0 := (above _).trans (critical i)
  -- The critical locus `T / I` is étale, so on it `s g = w b` with units `s`, `w` near the point.
  let I := Ideal.span (Set.range z)
  have : Etale A (T ⧸ I) := hz.etale_of_surjective (Ideal.Quotient.mkₐ_surjective A I) Ideal.mk_ker
  let τ := Ideal.Quotient.liftₐ I σ
    ((Ideal.span_le (I := RingHom.ker σ)).2 (Set.range_subset_iff.2 vanish))
  -- The point `τ` of the critical locus lies over `p`, as `ρ` does.
  have : (RingHom.ker τ).LiesOver p :=
    ⟨by rw [τ.under_ker, ← ρ.under_ker, ← Ideal.over_def _ p]⟩
  obtain ⟨b, hb, ⟨s⟩, ⟨w⟩, hs : σ s ≠ 0, hw : σ w ≠ 0, eq⟩ :=
    Etale.exists_locally_associated_zero_or_pow (RingHom.ker τ) (φ g) hϖ
  -- So `v g + u b` is a quadratic form in `z`, where `u` and `v` do not vanish at the point.
  obtain ⟨u, v, α, β, γ, hu, hv, quadratic⟩ := exists_quadratic_sub_mul_eq_mul
    (P.etale.map etale) hz gradient vanish hs hw (Ideal.Quotient.eq.1 eq)
  exact ⟨b, hb, isNodeAt_of_eq_quadratic P critical hessian etale above vanish hu hv quadratic⟩

end Plane

/-! ### Nodes of nodal curves -/

/-- **Structure of nodes.** Let `q` be a singular point of a nodal curve over a Dedekind domain `A`,
over the prime `p`, and let `ϖ` generate the maximal ideal `p A_p`. Then `q` is a node whose
parameter is zero or a power of `ϖ`. -/
theorem IsNodal.exists_isNodeAt [IsDedekindDomain A] {δ : Derivation A B B} (hδ : IsNodal δ)
    {q : Ideal B} [q.IsPrime] (singular : singularIdeal δ ≤ q)
    {p : Ideal A} [p.IsPrime] [q.LiesOver p] {ϖ : A}
    (hϖ : p.map (algebraMap A (Localization.AtPrime p)) = .span {algebraMap A _ ϖ}) :
    ∃ b ∈ insert 0 (Set.range (ϖ ^ ·)), IsNodeAt q b := by
  -- Use induction on the number of equations.
  obtain ⟨n, P, -⟩ := hδ.isDualising
  obtain _ | n := n
  · -- One coordinate is too few at a singular point.
    simpa using hδ.isDualising.two_le_of_singular singular P
  induction n generalizing B with
  | zero =>
    -- For one equation the Morse lemma applies, at a geometric point `ρ` over `q`.
    obtain ⟨k, _, _, _, ρ, rfl⟩ := q.exists_algHom_ker_eq A
    obtain ⟨critical, hessian⟩ := hδ.hessian_notMem singular P
    exact exists_isNodeAt_of_hessian_ne_zero P critical hessian hϖ
  | succ n ih =>
    -- An open subset around the point is a nodal curve with one equation less.
    obtain ⟨s, regular, ⟨Q⟩⟩ := hδ.exists_presentation_away P q
    obtain ⟨δ', q', hδ', singular', rfl⟩ := hδ.exists_away_singular singular regular
    have : q'.asIdeal.LiesOver p := .trans _ (q'.asIdeal.under B) _
    obtain ⟨b, hb, node⟩ := ih hδ' singular' Q
    exact ⟨b, hb, node.comap (φ := IsScalarTower.toAlgHom A B _)
      (RingHom.etale_algebraMap.2 inferInstance)⟩

end Curve
