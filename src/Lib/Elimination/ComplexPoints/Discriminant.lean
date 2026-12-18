import Lib.CommAlg.IntegralExtension.DualBases
import Lib.Complex.Variety.Generic
import Lib.Complex.Variety.Irreducible
import Lib.Elimination.Tactic
import Lib.Elimination.Integral.Denominator
import Lib.Ramification.Unramified

/-!
# Discriminants and finite étale covers

This file shows that algebraic functions `g` of `t` define a finite étale cover of affine space off
a hypersurface of bounded degree and height. Functions are represented by complex numbers: `t` is a
tuple that is algebraically independent over a field `k ⊆ ℂ`, and `(t, g)` is a generic point.
An integer polynomial `h` is a *discriminant* (`IsDiscriminant`) if `h(t) ≠ 0` clears the poles of
the `g i`, of their inverses and of the inverses of their differences from their conjugates, with
bounds for its size and for the growth of the products.

If the `g i` are boundedly many and have equations of bounded degree and height, there is a
discriminant with such bounds (`exists_isDiscriminant`). Then the `g i` are integral over
`ℤ[t, 1 / h(t)]` and congruent to no other conjugate at a valuation ring that contains this ring
(`IsDiscriminant.isUnramified`). It follows that `k[t, g, 1 / h(t)]` (`regularOff`) is finite and
étale over `k[t, 1 / h(t)]` (`IsUnramified.finiteEtaleAway`), because the trace has dual bases where
there is no inertia (`Lib.CommAlg.IntegralExtension.DualBases`). The complex points of these rings
are the finite covers that carry the families in `New.Shimura.GaloisOrbit.Families`.
-/

open Set MvPolynomial IntermediateField FunctionField Topology Ramification
open scoped IntermediateField.algebraAdjoinAdjoin

namespace Size

variable {k σ ι : Type} [Field k] [Algebra k ℂ] {t : σ → ℂ} {h : MvPolynomial σ ℤ} {a : ℂ}

/-! ### Discriminants -/

section Discriminant

variable {g : ι → ℂ} {N : ℕ} {A : Set ℂ}

/-- The hypersurface `h = 0` contains the poles, zeros and branch points of the algebraic functions
`g i` of `t`, and the points where two of them meet, with explicit bounds. The model is the usual
discriminant of a polynomial times its leading and constant coefficients. Precisely, let `a` be
`g i`, `1 / g i` or `1 / (g' - g j)` for a conjugate `g'` of `g i` over `ℚ(t)`, where `1 / 0 = 0`.
Then `h(t) a` is integral over `ℤ[t]`, and when `t` is specialised to any complex point `t'`, all
values of `h(t) a` have absolute value at most `2 ^ N max (1, ‖t'‖) ^ N` (`IsIntegralOfGrowth`). -/
structure IsDiscriminant (t : σ → ℂ) (g : ι → ℂ) (h : MvPolynomial σ ℤ) (N : ℕ) : Prop where
  /-- The polynomial `h` has degree at most `N` and `ℓ¹`-norm at most `2 ^ N`. -/
  polySizeLE : PolySizeLE N h
  /-- The hypersurface `h = 0` does not contain `t`. -/
  ne : aeval t h ≠ 0
  /-- The value `h(t)` times `g i` is integral over `ℤ[t]`, with growth bound `N`. -/
  mul (i : ι) : IsIntegralOfGrowth N N t (aeval t h * g i)
  /-- The same holds for `h(t)` times the inverse of `g i`. -/
  mul_inv (i : ι) : IsIntegralOfGrowth N N t (aeval t h * (g i)⁻¹)
  /-- The same holds for `h(t)` times the inverse of the difference between a conjugate of `g i`
  over `ℚ(t)` and `g j`. -/
  sub (i j : ι) (τ : ℂ ≃+* ℂ) : (∀ a ∈ range t, τ a = a) →
    IsIntegralOfGrowth N N t (aeval t h * (τ (g i) - g j)⁻¹)

/-- A power of a discriminant `h` of size `N` clears poles. Let `a` have growth `(e, n)` over `g`
(`IsIntegralOfGrowth`): `|a|` is at most `max (1, ‖g‖) ^ n` at all valuations and at most `2 ^ e`
times this at all complex points. Then `h(t) ^ n a` has growth `(e + n N, n N)` over `t`; in
particular it is integral over `ℤ[t]`. -/
theorem IsDiscriminant.pow_mul (disc : IsDiscriminant t g h N) {e n : ℕ}
    (growth : IsIntegralOfGrowth e n g a) :
    IsIntegralOfGrowth (e + n * N) (n * N) t (aeval t h ^ n * a) := by
  -- The family `(1, g)` dominates `a` in degree `n`, so `v (1, g)` dominates `v ^ n a`.
  set v := aeval t h
  have scaled : IntegrallyDominates e n (fun o : Option ι ↦ v * o.elim 1 g) (v ^ n * a) :=
    growth.pow_mul_map (.id ℂ) v
  -- Each member of `v (1, g)` has growth `(N, N)` over `t`. Substitute these bounds `n` times.
  have cone : ∀ o : Option ι, IsIntegralOfGrowth N N t (v * o.elim 1 g)
    | none => .of_mem_smallPolyValues
      (mem_smallPolyValues_range.2 ⟨_, disc.polySizeLE, (mul_one v).symm⟩)
    | some i => disc.mul i
  exact scaled.trans cone

/-- Let at most `τ r` elements `g i` be roots of nonzero polynomials over `ℤ[t]` of total degree at
most `τ r` and `ℓ¹`-norm at most `2 ^ τ r`, for a growth scale `τ` (a rapidly increasing sequence of
bounds). Then they have a discriminant with the bound `τ (r + 20)`. -/
theorem exists_isDiscriminant [Fintype ι] {τ : GrowthScale} {r : ℕ} (card_le : Fintype.card ι ≤ τ r)
    (small : ∀ i, g i ∈ smallPolyRoots (τ r) (range t)) :
    ∃ h, IsDiscriminant t g h (τ (r + 20)) := by
  -- The `g i` are roots of one small `P`. So are their conjugates, which hence lie in the set `R`
  -- of its roots.
  classical
  obtain ⟨P, P_small, P_ne, P_root⟩ := exists_forall_isRoot_of_mem_smallPolyRoots (I := .univ)
    (fun i _ ↦ small i) (GrowthScale.mul_le card_le le_rfl)
  let R := P.roots.toFinset
  have conjugate (i) (ρ : ℂ ≃+* ℂ) (fixes : ∀ a ∈ range t, ρ a = a) : ρ (g i) ∈ R := by
    have invariant : P.map ρ = P := by
      ext n
      simpa using smallPolyValues_subset_subring (B := (ρ : ℂ →+* ℂ).eqLocus (.id ℂ)) fixes
        (polynomial_coeff_mem_smallPolyValues P_small n)
    have root : P.IsRoot (ρ (g i)) := invariant ▸ (P_root i (by simp)).map (f := (ρ : ℂ →+* ℂ))
    simp [R, P_ne, root.eq_zero]
  have R_card : R.card ≤ τ (r + 1) := by
    grw [Multiset.toFinset_card_le, P.card_roots', natDegree_le_of_mem_smallPolyValues P_small]
  have R_small (a : R) : ↑a ∈ smallPolyRoots (τ (r + 1)) (range t) :=
    ⟨P, P_small, Polynomial.mem_roots'.1 (Multiset.mem_toFinset.1 a.2)⟩
  -- Take a common denominator `h` of the `g i`, the `1 / g i` and the `1 / (a - g j)` with `a ∈ R`.
  let x : ι ⊕ ι ⊕ R × ι → ℂ
    | .inl i => g i
    | .inr (.inl i) => (g i)⁻¹
    | .inr (.inr (a, j)) => (a - g j)⁻¹
  have roots : ∀ o ∈ Finset.univ, x o ∈ smallPolyRoots (τ (r + 13)) (range t)
    | .inl i, _ => by small [small i]
    | .inr (.inl i), _ => by small [inv_mem_smallPolyRoots (small i)]
    | .inr (.inr (a, j)), _ => inv_mem_smallPolyRoots <|
      sub_mem_smallPolyRoots (R_small a) (mem_smallPolyRoots_of_le (small j) r.le_succ)
  obtain ⟨h, h_small, ne, clears⟩ :=
    exists_isIntegralOfGrowth_aeval_mul (d := τ (r + 14)) roots (by small)
  have growth (o) : IsIntegralOfGrowth (τ (r + 20)) (τ (r + 20)) t (aeval t h * x o) :=
    (clears o (by simp)).mono (by small) (by small)
  exact ⟨h,
    { polySizeLE := h_small.mono (by small)
      ne
      mul i := growth (.inl i)
      mul_inv i := growth (.inr (.inl i))
      sub i j ρ fixes := growth (.inr (.inr (⟨_, conjugate i ρ fixes⟩, j))) }⟩

variable (disc : IsDiscriminant t g h N) (hA : coordinatesOff t h ⊆ A)
include disc hA

/-- A function whose poles the discriminant `h` clears is regular off `h = 0`: it is integral over
`ℤ[A]`, for any set `A` that contains `t` and `1 / h(t)`. -/
theorem IsDiscriminant.mem_integralOver (growth : IsIntegralOfGrowth N N t (aeval t h * a)) :
    a ∈ integralOver ℤ A := by
  obtain ⟨inv_mem, coords⟩ : (aeval t h)⁻¹ ∈ integralOver ℤ A ∧ range t ⊆ integralOver ℤ A :=
    insert_subset_iff.1 (hA.trans subset_integralOver)
  simpa [disc.ne] using mul_mem inv_mem (integralOver_le coords growth.isIntegral)

/-- If `h` is a discriminant of `g`, then the `g i` generate an unramified cover, in the sense of
`IsUnramified`, of the variety with coordinates `A`, for any set `A` that contains `t` and
`1 / h(t)`. -/
theorem IsDiscriminant.isUnramified : IsUnramified A (range g) where
  subset := range_subset_iff.2 fun i ↦ disc.mem_integralOver hA (disc.mul i)
  apply_eq τ fixes U hU close := forall_mem_range.2 fun i ↦ by
    -- The difference `τ (g i) - g i` is a nonunit of `U` whose inverse lies in `U`, so it is zero.
    have nonunit : τ (g i) - g i ∈ U.nonunits := close _ ⟨i, rfl⟩
    have inv_mem : (τ (g i) - g i)⁻¹ ∈ U := integralOver_subset hU <|
      disc.mem_integralOver hA (disc.sub i i τ fun b hb ↦ fixes b (hA (.inr hb)))
    simpa [U.mem_nonunits_iff_or, inv_mem, sub_eq_zero] using nonunit

end Discriminant

/-! ### The variety off a hypersurface -/

variable {p : ι → ℂ}

variable (k t h p) in
/-- The ring `k[t, p, 1 / h(t)] ⊆ ℂ` of the functions on the variety with generic point `(t, p)`
that are regular off the hypersurface `h = 0` of `t`-space. -/
noncomputable def regularOff : Subalgebra k ℂ := Algebra.adjoin k (coordinatesOff t h ∪ range p)

instance [Finite σ] [Finite ι] : Algebra.FiniteType k (regularOff k t h p) :=
  .adjoin_of_finite (toFinite _)

namespace regularOff

/-- The coordinates `t` of the base, as elements of `k[t, p, 1 / h(t)]`. -/
def base (j : σ) : regularOff k t h p := ⟨t j, Algebra.subset_adjoin (.inl (.inr ⟨j, rfl⟩))⟩

/-- The coordinates `p`, as elements of `k[t, p, 1 / h(t)]`. -/
def coord (i : ι) : regularOff k t h p := ⟨p i, Algebra.subset_adjoin (.inr ⟨i, rfl⟩)⟩

/-- If `h(t) ≠ 0`, a complex point of `k[t, p, 1 / h(t)]` is determined by its coordinates `t` and
`p`. -/
theorem point_ext (ne : aeval t h ≠ 0) {z z' : ComplexPoint k (regularOff k t h p)}
    (above : z ∘ base = z' ∘ base) (same : z ∘ coord = z' ∘ coord) : z = z' := by
  refine AlgHom.ext_of_eq_adjoin rfl ?_
  rintro _ ((rfl | ⟨j, rfl⟩) | ⟨i, rfl⟩)
  · -- Each point takes `u = 1 / h(t)` to the inverse of its value at `h(t)`.
    set u : regularOff k t h p := ⟨_, Algebra.subset_adjoin (.inl (.inl rfl))⟩
    have value (z : ComplexPoint k (regularOff k t h p)) : z (aeval base h) = aeval (z ∘ base) h :=
      z.toRingHom.map_aeval base h
    -- The inclusion in `ℂ` is one of the points.
    have inverse : u * aeval base h = 1 :=
      Subtype.ext ((congrArg _ (value (Subalgebra.val _))).trans (inv_mul_cancel₀ ne))
    have image (z : ComplexPoint k (regularOff k t h p)) : z u = (aeval (z ∘ base) h)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← value, ← map_mul, inverse, map_one])
    change z u = z' u
    rw [image, image, above]
  · exact congrFun above j
  · exact congrFun same i

variable [Finite σ] (etale : Algebra.IsEtaleCoordinates k (base : σ → regularOff k t h p))
include etale

/-- Let `k[t, p, 1 / h(t)]` be étale over the polynomial ring `k[t]`. Then it is normal, and so
contains the elements of `k(t, p)` that are integral over `ℤ[t, 1 / h(t)]`. -/
theorem mem_of_mem_adjoin_of_mem_integralOver (rational : a ∈ adjoin k (range t ∪ range p))
    (integral : a ∈ integralOver ℤ (coordinatesOff t h)) : a ∈ regularOff k t h p := by
  set B := regularOff k t h p
  have := etale.smooth
  have normal : IsIntegrallyClosed B := .of_formallySmooth k B
  exact normal.mem_adjoin_of_isIntegral
    (adjoin.mono k _ _ (union_subset_union_left _ (subset_insert ..)) rational)
    (isIntegral_of_mem_integralOver (intCast_mem _)
      (subset_union_left.trans Algebra.subset_adjoin) integral)

/-- Let the ring `k[t, p, 1 / h(t)] ⊆ ℂ` (`regularOff`) be étale over the polynomial ring `k[t]`. A
`k`-algebra homomorphism `z` from this ring to `ℂ` that fixes the `t j` agrees on the `p i` with an
automorphism of `ℂ` over `ℚ(t)`. -/
theorem exists_conjugate_eq_comp_coord {z : ComplexPoint k (regularOff k t h p)}
    (above : z ∘ base = t) : ∃ τ : Gal(ℂ/adjoin ℚ (range t)), τ ∘ p = z ∘ coord := by
  -- The point maps a transcendence basis to independent numbers. So it is injective, and extends to
  -- an automorphism `τ` of `ℂ`.
  have := etale.smooth
  have basis := etale.isTranscendenceBasis
  have independent : AlgebraicIndependent k (z ∘ base) :=
    above.symm ▸ basis.1.map' (f := Subalgebra.val _) Subtype.val_injective
  obtain ⟨τ, eq : ∀ b : regularOff k t h p, τ b = z b⟩ :=
    ComplexPoint.exists_algEquiv (basis.injective_of_algebraicIndependent_comp independent)
  have fixes (j) : τ (t j) = t j := (eq (base j)).trans (congrFun above j)
  have fixes_field : ∀ c ∈ adjoin ℚ (range t), τ c = c :=
    (forall_mem_adjoin_smul_eq_self_iff ℚ τ).2 (forall_mem_range.2 fixes)
  exact ⟨.ofRingEquiv (f := τ.toRingEquiv) fun c ↦ fixes_field c c.2, funext fun i ↦ eq (coord i)⟩

end regularOff

open MulAction in
/-- Let `A` be a normal domain embedded in `ℂ`, and let the finite set `Φ ⊆ ℂ` be integral over `A`
and without inertia (`IsUnramified`). Then `A[Φ]` is finite and étale over `A`. -/
theorem _root_.Ramification.IsUnramified.finite_and_etale {A : Type} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Algebra A ℂ] [FaithfulSMul A ℂ] {Φ : Set ℂ} [Finite Φ]
    (cover : IsUnramified (range (algebraMap A ℂ)) Φ) :
    Module.Finite A (Algebra.adjoin A Φ) ∧ Algebra.Etale A (Algebra.adjoin A Φ) := by
  -- The ring `A[Φ]` lies in the integral closure `C` of `A`. The automorphisms over the field of
  -- fractions `K` act on `C` with the invariants `A`.
  let C := integralClosure A ℂ
  have integral (a) (ha : a ∈ Φ) : IsIntegral A a := .of_adjoin_of_forall_isIntegral (R := ℤ)
    (cover.subset ha) (forall_mem_range.2 fun _ ↦ isIntegral_algebraMap)
  let j : Algebra.adjoin A Φ →ₐ[A] C := Subalgebra.inclusion (Algebra.adjoin_le integral)
  let K := FractionRing A
  let := FractionRing.liftAlgebra A ℂ
  have : Algebra.IsInvariant A C Gal(ℂ/K) := .integralClosure K
  -- The family `Φ` has finitely many conjugates, and what fixes it fixes `A[Φ]`.
  let x : Φ → ℂ := (↑)
  have finite : (orbit Gal(ℂ/K) x).Finite :=
    finite_orbit_pi fun a ↦ (integral a a.2).isAlgebraic.finite_orbit _
  have fixed : stabilizer Gal(ℂ/K) x ≤ stabilizer _ ⇑j := fun τ hτ ↦
    have generators : ∀ a ∈ Φ, τ • a = a := fun a ha ↦ congrFun hτ ⟨a, ha⟩
    funext fun b ↦ Subtype.ext
      ((Algebra.forall_mem_adjoin_smul_eq_self_iff Φ τ).2 generators b b.2)
  -- What fixes the residues at a prime of `C` fixes `Φ`.
  have free (𝔮 : Ideal C) (_ : 𝔮.IsPrime) (τ : Gal(ℂ/K)) (close : ∀ b, τ • j b - j b ∈ 𝔮) :
      τ • ⇑j = j := by
    have fixes : ∀ a ∈ range (algebraMap A ℂ), τ a = a :=
      forall_mem_range.2 (τ.restrictScalars A).commutes
    have A_subset : range (algebraMap A ℂ) ⊆ range C.val.toRingHom :=
      range_subset_iff.2 fun r ↦ ⟨algebraMap A C r, rfl⟩
    have residues (a) (ha : a ∈ Φ) : τ a - a ∈ C.val.toRingHom '' 𝔮 :=
      ⟨_, close ⟨a, Algebra.subset_adjoin ha⟩, rfl⟩
    exact fixed <| funext fun a ↦ cover.apply_eq_of_isPrime (g := τ) 𝔮 Subtype.val_injective
      A_subset fixes residues a a.2
  exact MulSemiringAction.finite_and_etale (Subalgebra.inclusion_injective _)
    (finite_orbit_of_stabilizer_le fixed finite) free

open regularOff in
/-- **An unramified cover is finite and étale.** Let the coordinates `t` be algebraically
independent over `k` with `h(t) ≠ 0`, and let `p` generate an unramified cover of `k[t, 1 / h(t)]`.
Then `k[t, p, 1 / h(t)]` is finite and étale over this ring. -/
theorem _root_.Ramification.IsUnramified.finiteEtaleAway [Finite σ] [Finite ι]
    (cover : IsUnramified (Algebra.adjoin k (coordinatesOff t h)) (range p))
    (ne : aeval t h ≠ 0) (independent : AlgebraicIndependent k t) :
    Algebra.FiniteEtaleAway (base : σ → regularOff k t h p) (h.map (Int.castRingHom k)) := by
  -- The ring `A = k[t, 1 / h(t)]` is a localisation of `R = k[X]`, so it is normal.
  let R := MvPolynomial σ k
  let A := Algebra.adjoin k (coordinatesOff t h)
  set B := regularOff k t h p
  set Δ := h.map (Int.castRingHom k)
  let x (j) : A := ⟨t j, Algebra.subset_adjoin (.inr ⟨j, rfl⟩)⟩
  let f : R →ₐ[k] A := aeval x
  have value (P) : (f P : ℂ) = aeval t P := comp_aeval_apply _ A.val P
  have value_Δ : aeval t Δ = aeval t h := aeval_map_algebraMap k t h
  have le : A ≤ B := Algebra.adjoin_mono subset_union_left
  algebraize [f.toRingHom, (Subalgebra.inclusion le).toRingHom, (aeval base : R →ₐ[k] B).toRingHom]
  have localization : IsLocalization.Away Δ A := by
    have injective : Function.Injective f := independent.of_comp (x := x) A.val
    have generated : A = Algebra.adjoin k (insert (aeval t h)⁻¹ (range (aeval (R := k) t))) := by
      rw [← AlgHom.coe_range, ← Algebra.adjoin_range_eq_range_aeval, Algebra.adjoin_insert_adjoin]
    exact Subalgebra.isLocalization_away f injective (by rwa [value, value_Δ])
      (by simpa only [value, value_Δ] using generated)
  have etale_A : Algebra.Etale R A := .of_isLocalizationAway Δ
  have normal : IsIntegrallyClosed A := .of_formallySmooth R A
  -- Hence the unramified cover `B = A[p]` is finite and étale over `A`.
  have B_eq : (Algebra.adjoin A (range p)).restrictScalars k = B :=
    (Algebra.adjoin_union_eq_adjoin_adjoin k _ _).symm
  let e : Algebra.adjoin A (range p) ≃ₐ[A] B :=
    .ofRingEquiv (f := (Subalgebra.equivOfEq _ _ B_eq).toRingEquiv) fun _ ↦ rfl
  have unramified : IsUnramified (range (algebraMap A ℂ)) (range p) := by simpa using! cover
  obtain ⟨finite_adjoin, etale_adjoin⟩ := unramified.finite_and_etale
  have finite_B : Module.Finite A B := .equiv e.toLinearEquiv
  have etale_B : Algebra.Etale A B := .of_equiv e
  -- So `B` is étale over `R`, and `h` is a unit in it.
  have tower : IsScalarTower R A B := .of_algebraMap_eq fun P ↦
    Subtype.ext ((comp_aeval_apply _ B.val P).trans (value P).symm)
  have etale : Algebra.Etale R B := .comp R A B
  have unit : IsUnit (algebraMap R B Δ) := by
    rw [IsScalarTower.algebraMap_apply R A B]
    exact (IsLocalization.Away.algebraMap_isUnit Δ).map _
  -- A power of `h` clears the denominators of the equation of `b` over `A`.
  have integral (b : B) : ∃ n : ℕ, IsIntegral R (algebraMap R B Δ ^ n * b) := by
    obtain ⟨⟨_, n, rfl⟩, multiple : IsIntegral R (Δ ^ n • b)⟩ :=
      (IsIntegral.of_finite A b).exists_multiple_integral_of_isLocalization (.powers Δ)
    exact ⟨n, by rwa [Algebra.smul_def, map_pow] at multiple⟩
  exact ⟨RingHom.etale_algebraMap.2 etale, unit, integral⟩

end Size

