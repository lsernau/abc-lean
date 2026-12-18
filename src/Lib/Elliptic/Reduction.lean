import Definitions.AbelianVariety.Basic
import Lib.CommAlg.TorsionReduction

/-!
# The Bosma–Lenstra addition laws; `n`-torsion is unramified at good primes not dividing `n`

Let `W` be a Weierstrass curve `y² = x³ + a₂ x² + a₄ x + a₆`. An *addition law* is a triple of
polynomials in the projective coordinates of `p` and `q` whose value, over any field, is either zero
or a coordinate vector of `p + q`. The two laws of Bosma and Lenstra (`additionLaw`) form a
*complete system*: they have this property, and at each pair of points one of them is not zero
(`additionLaw_equiv_add`).

For `W` over `ℤ`, a *point over a ring* `R` is a vector in `R³` that gives a nonsingular point of
`W` in each field to which `R` maps (`PointOver`). Over a local ring two points can be subtracted,
by the law that is not zero in the residue field (`exists_toPoint_eq_sub`). Applied to local rings
of functions with values in a valuation ring (`isDefinedOver_sub`), this shows that inertia at a
prime that divides neither `n` nor the discriminant fixes the `n`-torsion
(`eq_of_isInertiaAt`). Both results are used to make the powers of `W` abelian varieties with good
reduction away from the discriminant. The sources allow `a₁, a₃ ≠ 0`, and Bosma and Lenstra also
classify all laws of bidegree `(2, 2)`.

Reference: Bosma, Lenstra, Complete systems of two addition laws for elliptic curves, J. Number
Theory 53, 1995, Theorem 2; Lenstra, Elliptic curves and number-theoretic algorithms, Proc. ICM
1986, §3; Silverman, The Arithmetic of Elliptic Curves, 2nd ed., 2009, VII.3.1, VII.4.1.
-/

open IsLocalRing Matrix

namespace WeierstrassCurve.Projective

/-! ### A complete system of two addition laws -/

section AdditionLaw

variable {R S : Type} [CommRing R] [CommRing S] (W : Projective R) (p q : Fin 3 → R)

/-- The two addition laws of bidegree `(2, 2)` of Bosma and Lenstra on
`y² = x³ + a₂ x² + a₄ x + a₆`, at the vectors `p` and `q`. The first is the chord formula, the law
of the line `Z = 0`. The second is the law of the line `Y = 0`; on the diagonal it is the doubling
formula. -/
noncomputable def additionLaw : Fin 2 → Fin 3 → R :=
  let xy := p 0 * q 1 + p 1 * q 0
  let xz := p 0 * q 2 + p 2 * q 0
  let yz := p 1 * q 2 + p 2 * q 1
  let u := W.a₂ * (p 0 * q 0) + W.a₄ * xz + 3 * W.a₆ * (p 2 * q 2)
  let v := 3 * (p 0 * q 0) + W.a₂ * xz + W.a₄ * (p 2 * q 2)
  let w := W.a₄ * (p 0 * q 0) + 3 * W.a₆ * xz + W.b₈ * (p 2 * q 2)
  ![W.addXYZ p q,
    ![xy * (p 1 * q 1 - u) - yz * w,
      (p 1 * q 1 + u) * (p 1 * q 1 - u) + v * w,
      yz * (p 1 * q 1 + u) + xy * v]]

instance (W : Projective ℤ) [W.IsCharNeTwoNF] : (W⁄R).IsCharNeTwoNF := ⟨by simp, by simp⟩

/-- For `W` over `ℤ`, the addition laws of its base changes commute with ring homomorphisms. -/
theorem comp_additionLaw (W : Projective ℤ) (f : R →+* S) (i) :
    f ∘ (W⁄R).additionLaw p q i = (W⁄S).additionLaw (f ∘ p) (f ∘ q) i := by
  fin_cases i
  · exact (baseChange_addXYZ f.toIntAlgHom ..).symm
  · simp [additionLaw, comp_fin3, b₈, map_ofNat]

variable {Ω : Type} [Field Ω] {W : Projective Ω} {p q : Fin 3 → Ω}

theorem Nonsingular.ne_zero (h : W.Nonsingular p) : p ≠ 0 :=
  fun zero ↦ Y_ne_zero_of_Z_eq_zero h (congrFun zero 2) (congrFun zero 1)

variable [W.IsCharNeTwoNF]

/-- **Bosma–Lenstra.** The two laws form a complete system: at each pair of points one of them is
not zero, and each law whose value is not zero gives a coordinate vector of the sum. -/
theorem additionLaw_equiv_add (hp : W.Nonsingular p) (hq : W.Nonsingular q) :
    (∃ i, W.additionLaw p q i ≠ 0) ∧
      ∀ i, W.additionLaw p q i ≠ 0 → W.additionLaw p q i ≈ W.add p q := by
  have ⟨on_p, on_q⟩ := And.intro hp.1 hq.1
  simp [equation_iff] at on_p on_q
  -- For distinct points the chord formula is the sum. For equal points the second law is the
  -- doubling formula.
  obtain ⟨j, sum⟩ : ∃ j, W.additionLaw p q j ≈ W.add p q := by
    obtain distinct | equal := em' (p ≈ q)
    · exact ⟨0, add_of_not_equiv distinct ▸ Setoid.refl _⟩
    rw [add_of_equiv equal]
    obtain ⟨u, rfl : u.1 • q = p⟩ := equal
    refine ⟨1, (u ^ 2)⁻¹, funext fun k ↦ ?_⟩
    fin_cases k <;>
      simp [additionLaw, dblXYZ, dblX, dblY, negY, negDblY, dblZ, Units.smul_def, field] <;> grind
  have sum_ne : W.additionLaw p q j ≠ 0 :=
    ((nonsingular_of_equiv sum).2 (nonsingular_add hp hq)).ne_zero
  -- The laws are proportional: the coordinates of their cross product are combinations of the
  -- equations at `p` and `q`.
  refine ⟨⟨j, sum_ne⟩, fun i ne ↦ Setoid.trans ?_ sum⟩
  have proportional : W.additionLaw p q i ⨯₃ W.additionLaw p q j = 0 := by
    ext k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [additionLaw, cross_apply, addXYZ, addX, addY, negY, negAddY, addZ] <;> grind
  exact (Projectivization.mk_eq_mk_iff ..).1
    ((Projectivization.mk_eq_mk_iff_crossProduct_eq_zero ne sum_ne).2 proportional)

end AdditionLaw

variable (W : Projective ℤ) (R : Type) [CommRing R]

/-- A *point of `W` over the ring `R`*: a vector in `R³` whose image under every homomorphism from
`R` to a field is a nonsingular point of the curve, in projective coordinates. Over a field this is
a coordinate vector of a nonsingular point. -/
abbrev PointOver :=
  {p : Fin 3 → R // ∀ ⦃Ω : Type⦄ [Field Ω] (r : R →+* Ω), (W⁄Ω).Nonsingular (r ∘ p)}

variable {W R}

/-- If the discriminant is a unit in `R`, then a solution of the projective equation with a unit
among its coordinates is a point over `R`: it is nonsingular in every field to which `R` maps. -/
theorem Equation.nonsingular_comp {p : Fin 3 → R} (h : (W⁄R).Equation p)
    (unit : IsUnit (W.Δ : R)) {i} (hi : IsUnit (p i)) ⦃Ω : Type⦄ [Field Ω] (r : R →+* Ω) :
    (W⁄Ω).Nonsingular (r ∘ p) := by
  have : (W⁄Ω).IsElliptic := ⟨by simpa [WeierstrassCurve.baseChange] using unit.map r⟩
  have equation : (W⁄Ω).Equation (r ∘ p) := h.baseChange r.toIntAlgHom
  obtain hZ | hZ := eq_or_ne ((r ∘ p) 2) 0
  · -- At infinity the nonzero coordinate is `Y`.
    have ne : r (p i) ≠ 0 := (hi.map r).ne_zero
    have hX := X_eq_zero_of_Z_eq_zero equation hZ
    fin_cases i <;> simp_all [nonsingular_of_Z_eq_zero]
  · rwa [nonsingular_of_Z_ne_zero hZ, ← Affine.equation_iff_nonsingular, ← equation_of_Z_ne_zero hZ]

namespace PointOver

variable (p q : W.PointOver R) {Ω : Type} [Field Ω]

/-- The point of the curve over the field `Ω` whose coordinates are the images of those of `p` under
`r`. -/
abbrev toPoint (r : R →+* Ω) : (W⁄Ω).Point := ⟨(nonsingularLift_iff _).2 (p.2 r)⟩

/-! ### Differences -/

variable [W.IsCharNeTwoNF]

/-- On a curve `y² = x³ + a₂ x² + a₄ x + a₆`, any two points over a local ring have a difference
`s` over that ring, with one coordinate equal to `1`: in every field to which `R` maps, its image
is that of `p` minus that of `q`. -/
theorem exists_toPoint_eq_sub [IsLocalRing R] : ∃ (s : W.PointOver R) (k : Fin 3), s.1 k = 1 ∧
    ∀ ⦃Ω : Type⦄ [Field Ω] (r : R →+* Ω), s.toPoint r = p.toPoint r - q.toPoint r := by
  -- In every field the two laws at `p` and `-q` are a complete system for the difference.
  let s := (W⁄R).additionLaw p ((W⁄R).neg q)
  have complete {Ω : Type} [Field Ω] (r : R →+* Ω) : (∃ i, r ∘ s i ≠ 0) ∧
      ∀ i, r ∘ s i ≠ 0 → ⟦r ∘ s i⟧ = (p.toPoint r - q.toPoint r).point := by
    have comp_neg : r ∘ (W⁄R).neg q = (W⁄Ω).neg (r ∘ q.1) := (baseChange_neg r.toIntAlgHom _).symm
    simpa only [s, comp_additionLaw, comp_neg, ← Quotient.eq_iff_equiv] using!
      additionLaw_equiv_add (p.2 r) (nonsingular_neg (q.2 r))
  -- One of them is not zero in the residue field, so it has a unit for a coordinate.
  obtain ⟨i, residual⟩ := (complete (residue R)).1
  obtain ⟨k, unit⟩ : ∃ k, IsUnit (s i k) :=
    (Function.ne_iff.1 residual).imp fun _ ↦ (residue_ne_zero_iff_isUnit _).1
  -- Then it is not zero in any field, and its quotient by the unit gives the difference.
  let u := unit.unit⁻¹
  have value {Ω : Type} [Field Ω] (r : R →+* Ω) :
      ⟦r ∘ (u.1 • s i)⟧ = (p.toPoint r - q.toPoint r).point := by
    rw [comp_smul, smul_eq _ (u.isUnit.map r)]
    exact (complete r).2 i (Function.ne_iff.2 ⟨k, (unit.map r).ne_zero⟩)
  exact ⟨⟨_, fun _ _ r ↦ (nonsingularLift_iff _).1 (value r ▸ Point.nonsingular _)⟩, k,
    unit.val_inv_mul, fun _ _ r ↦ Point.ext (value r)⟩

/-! ### Torsion -/

/-- Let the discriminant be a unit for the valuation `v`, and let `A` be a local ring of functions
on a set `I` with values in the valuation ring. If two families of points indexed by `I` have
coordinates in `A`, one of them a unit (`IsDefinedOver`), then so has their difference. -/
theorem isDefinedOver_sub {v : Valuation Ω NNReal} (unit : v W.Δ = 1) {I : Type}
    {A : Subalgebra v.valuationSubring (I → _)} [IsLocalRing A] {P Q : I → (W⁄Ω).Point}
    (hP : v.IsDefinedOver A (Point.point ∘ P)) (hQ : v.IsDefinedOver A (Point.point ∘ Q)) :
    v.IsDefinedOver A (Point.point ∘ (P - Q)) := by
  -- A family defined over `A` consists of the values of one point over `A` under the evaluations
  -- `r T`.
  let r (T) : A →+* Ω := v.valuationSubring.subtype.comp ((Pi.evalRingHom _ T).comp A.val.toRingHom)
  have Δ_unit : IsUnit (W.Δ : A) := by
    have integer := (Valuation.valuationSubring.integers v).isUnit_of_one' (x := W.Δ) unit
    simpa only [map_intCast] using integer.map (algebraMap _ A)
  have exists_point {P} (hP : v.IsDefinedOver A (Point.point ∘ P)) :
      ∃ p : W.PointOver A, ∀ T, p.toPoint (r T) = P T := by
    obtain ⟨s, represents : ∀ T, ⟦r T ∘ s⟧ = (P T).point, j, entry_unit⟩ := hP
    -- The equation holds over `A`, as it holds at every index.
    have solution (T) : (W⁄Ω).Equation (r T ∘ s) :=
      ((nonsingularLift_iff _).1 (represents T ▸ (P T).nonsingular)).1
    have equation : (W⁄A).Equation s := by
      simpa [equation_iff, Subtype.ext_iff, funext_iff, r] using solution
    exact ⟨⟨s, equation.nonsingular_comp Δ_unit entry_unit⟩, fun T ↦ Point.ext (represents T)⟩
  -- Two points over the local ring `A` have a difference `s` with a coordinate `1`.
  obtain ⟨p, hp⟩ := exists_point hP
  obtain ⟨q, hq⟩ := exists_point hQ
  obtain ⟨s, k, one, sub⟩ := p.exists_toPoint_eq_sub q
  have difference (T) : s.toPoint (r T) = P T - Q T := by rw [sub, hp, hq]
  exact ⟨s, fun T ↦ congrArg Point.point (difference T), k, by simp [one]⟩

open NumberField IsDedekindDomain AbelianVariety in
/-- **Torsion is unramified at good primes not dividing its order.** Let `w` be a prime of a
subfield `K` of `ℚ̄` that divides neither the discriminant of `W` nor `n`, and let `γ` be an
inertia element at `w`. If a point `P` over `ℚ̄`, with coordinates `p`, and its conjugate `Q` under
`γ` satisfy `n • (Q - P) = 0`, as they do when `n • P = 0`, then `Q = P`. -/
theorem eq_of_isInertiaAt (p : W.PointOver (AlgebraicClosure ℚ))
    {K : IntermediateField ℚ (AlgebraicClosure ℚ)} {w : HeightOneSpectrum (𝓞 K)}
    (good : (W.Δ : 𝓞 K) ∉ w.asIdeal) {γ} (inertia : IsInertiaAt w γ)
    {n : ℕ} (hn : (n : 𝓞 K) ∉ w.asIdeal) {P Q}
    (hP : P = p.toPoint (.id _)) (hQ : Q = p.toPoint γ.toRingHom) (torsion : n • (Q - P) = 0) :
    Q = P := by
  -- Let `v` be the valuation above `w`. The integers outside `w` are units.
  obtain ⟨_, _, e, above, inertial : ∀ z, ‖e z‖ ≤ 1 → ‖e (γ z - z)‖ < 1⟩ := inertia
  let v := NormedField.valuation.comap e
  have unit {m : ℤ} (hm : (m : 𝓞 K) ∉ w.asIdeal) : v m = 1 := by
    have one_le : 1 ≤ v m := by simpa [above, ← NNReal.coe_le_coe, v] using hm
    exact le_antisymm (intCast_mem v.integer m) one_le
  -- The coordinates `p` and `γ p` of `P` and `Q` have the same reduction.
  have same : v.SameReduction p.1 (γ ∘ p.1) :=
    v.sameReduction_of_inertial γ.toRingHom inertial (p.2 (.id _)).ne_zero .rfl
  -- Reduction is injective on `n`-torsion, because `n` and `Δ` are units.
  have period : P + n • (Q - P) = P := by rw [torsion, add_zero]
  exact Point.ext <| same.eq_of_torsion (hP ▸ rfl) (hQ ▸ rfl) (isDefinedOver_sub (unit good))
    (unit (m := n) (mod_cast hn)) (congrArg _ period)

end WeierstrassCurve.Projective.PointOver
