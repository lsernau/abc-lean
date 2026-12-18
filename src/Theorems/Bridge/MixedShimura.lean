import Definitions.Shimura.Mixed

/-!
# Two mixed Shimura varieties

This file constructs examples of the mixed Shimura data of `Definitions.Shimura.Mixed`. The datum
`torus r` gives the torus `(ℂˣ)^r`, `r ≥ 1`: we find its domain, its integral automorphisms and its
special sets. The datum `ellipticFamily` is the Heisenberg extension of that of the universal
elliptic curve: we find its domain and its dimension. `Theorems.Sanity` states the results.
-/

open Matrix Complex LieLattice GradedLieLattice MixedShimuraDatum

noncomputable section

namespace Theorems.Bridge.Mixed

variable {n : ℕ} (D : MixedShimuraDatum n)

theorem isArithmetic_aut : D.IsArithmetic D.aut := ⟨le_rfl, ⟨by simp⟩⟩

/-- If `T = ad μ` for the base point `μ` satisfies `T³ = T`, the complex dimension is the trace of
`(T² - T) / 2`, the projection to the eigenspace of `-1`. -/
theorem dim_eq_trace {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : D.ad ℂ D.base = T) (cube : T * T * T = T) :
    (D.dim : ℂ) = ((T * T).trace - T.trace) / 2 := by
  have proj : LinearMap.IsProj (LinearMap.ker (T + 1).mulVecLin)
      ((2⁻¹ : ℂ) • (T * T - T)).toLin' := by
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · simp [mulVec_sub, ← mul_assoc, cube]
    · have eigen : T *ᵥ x = -x := eq_neg_of_add_eq_zero_left (by simpa using hx)
      simp [eigen, mulVec_neg]
      module
  have dim_eq : D.dim = Module.finrank ℂ (LinearMap.ker (T + 1).mulVecLin) := by
    have rankNullity := (T + 1).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at rankNullity
    rw [dim, hT, rank]
    omega
  rw [dim_eq, ← proj.trace, trace_toLin'_eq, trace_smul, trace_sub, smul_eq_mul, inv_mul_eq_div]

/-! ### The torus -/

/-- The Lie algebra `ℤ w ⊕ ℤ^r`, where `w` is the basis vector of index `0`, the ideal `ℤ^r` is
abelian and `w` acts on it by `2`. -/
def torusLattice (r : ℕ) : LieLattice (r + 1) where
  c i := of fun j k => (if i = 0 ∧ j = k then 2 else 0) - if k = 0 ∧ j = i then 2 else 0
  alt i j k := by
    simp only [of_apply]
    grind
  jac i j := by
    ext k l
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, of_apply]
    simp [sub_mul, ite_and]
    grind

variable {r : ℕ}

theorem torus_bracket {R : Type} [CommRing R] (x y : Fin (r + 1) → R) :
    (torusLattice r).ad R x *ᵥ y = (2 * x 0) • y - (2 * y 0) • x := by
  ext k
  simp [ad, Fintype.linearCombination_apply, torusLattice, mulVec, dotProduct, Matrix.sum_apply,
    sub_mul, mul_sub, ite_and]
  ring

theorem mem_gradedPart_torus {R : Type} [Field R] {k : ℕ} {x : Fin (r + 1) → R} :
    x ∈ (torusLattice r).gradedPart (Pi.single 0 1) R k ↔
      (k : R) * x 0 = 0 ∧ ∀ i : Fin r, (2 - k) * x i.succ = 0 := by
  simp [gradedPart, torus_bracket, funext_iff, Fin.forall_fin_succ, sub_eq_zero]

theorem torus_killing {R : Type} [Field R] (x : Fin (r + 1) → R) :
    x ⬝ᵥ (torusLattice r).killing R *ᵥ Pi.single 0 1 = 4 * r * x 0 := by
  simp [killing, torusLattice, dotProduct, Fin.sum_univ_succ, trace, Matrix.mul_apply,
    (Fin.succ_ne_zero _).symm]
  ring

/-- The Lie algebra `ℚ w ⊕ ℚ^r`, for `r ≥ 1`, graded in degrees `0` and `2`. -/
abbrev torusGrading (r : ℕ) [NeZero r] : GradedLieLattice (r + 1) where
  toLieLattice := torusLattice r
  w := Pi.single 0 1
  deg := ext_iff_mulVec.2 fun x => by
    simp [← mulVec_mulVec, sub_mulVec, torus_bracket, ofNat_mulVec]
    module
  cen x _ killing s hs := by
    rw [torus_killing] at killing
    simp_all [mem_gradedPart_torus, torus_bracket, NeZero.ne r]

theorem mem_part_torus [NeZero r] {R : Type} [Field R] {k : ℕ} {x : Fin (r + 1) → R} :
    x ∈ (torusGrading r).part R k ↔ (k : R) * x 0 = 0 ∧ ∀ i : Fin r, (2 - k) * x i.succ = 0 :=
  mem_gradedPart_torus

/-- The point `-(w + z) / 2` of the domain of the torus. -/
def torusPoint (z : Fin r → ℂ) : Fin (r + 1) → ℂ := (-2⁻¹ : ℂ) • Fin.cons 1 z

theorem torusPoint_injective : Function.Injective (torusPoint (r := r)) :=
  fun z z' eq => funext fun i => by simpa [torusPoint] using congrFun eq i.succ

theorem range_torusPoint : Set.range (torusPoint (r := r)) = {μ | μ 0 = -2⁻¹} := by
  refine subset_antisymm (by simp [Set.range_subset_iff, torusPoint]) fun μ hμ => ?_
  exact ⟨-2 * Fin.tail μ, funext (Fin.cases (by simpa [torusPoint] using hμ.symm)
    (by simp [torusPoint, Fin.tail]))⟩

/-- The automorphism `w ↦ w + m` of the lattice `ℤ w ⊕ ℤ^r`. -/
def torusTranslation (m : Fin r → ℤ) : GL (Fin (r + 1)) ℤ where
  val := 1 + vecMulVec (Fin.cons 0 m) (Pi.single 0 1)
  inv := 1 - vecMulVec (Fin.cons 0 m) (Pi.single 0 1)
  val_inv := by simp [add_mul, mul_sub, vecMulVec_mul_vecMulVec]
  inv_val := by simp [mul_add, sub_mul, vecMulVec_mul_vecMulVec]

theorem torusTranslation_mulVec {R : Type} [CommRing R] (m : Fin r → ℤ) (x : Fin (r + 1) → R) :
    (torusTranslation m).1.map Int.cast *ᵥ x = x + x 0 • Fin.cons 0 fun i => (m i : R) := by
  ext i
  cases i using Fin.cases <;>
    simp [torusTranslation, mulVec, dotProduct, vecMulVec_apply, Matrix.one_apply, Pi.single_apply,
      add_mul, Finset.sum_add_distrib, mul_comm (x 0)]

theorem torusTranslation_torusPoint (m : Fin r → ℤ) (z : Fin r → ℂ) :
    (torusTranslation m).1.map Int.cast *ᵥ torusPoint z = torusPoint (z + fun i => (m i : ℂ)) := by
  rw [torusTranslation_mulVec]
  ext i
  cases i using Fin.cases <;> simp [torusPoint, mul_add, add_comm]

variable [NeZero r]

/-- The pure part of the torus is a point. -/
theorem pure_torus_iff {J : Fin (r + 1) → ℝ} : (torusGrading r).IsPure J ↔ J = 0 := by
  constructor
  · -- The element `J` is a multiple of `w` that centralises `ℝ^r`.
    rintro ⟨mem, -, -, central⟩
    have first := congrFun (central (Fin.cons 0 1) (by simp [mem_part_torus])) (Fin.succ 0)
    simp only [torus_bracket, Pi.sub_apply, Pi.smul_apply, Fin.cons_succ, Fin.cons_zero] at first
    exact funext (Fin.cases (by simpa using first) (by simpa [mem_part_torus] using mem))
  · rintro rfl
    have cast_w : (fun i => ((torusGrading r).w i : ℝ)) = Pi.single 0 1 := by
      ext i
      simp [Pi.single_apply, apply_ite]
    simp only [IsPure, cartanInvolution, cast_w, torus_killing, mem_part_torus]
    norm_num +contextual [NeZero.ne r, funext_iff, Fin.forall_fin_succ]

theorem hodgeCocharacters_torus : (torusGrading r).hodgeCocharacters = Set.range torusPoint := by
  have abelian {v} : v ∈ (torusGrading r).part ℝ 1 ↔ v = 0 := by
    norm_num [mem_part_torus, funext_iff, Fin.forall_fin_succ]
  have translate {s} (hs : s 0 = 0) : (1 + (torusLattice r).ad ℂ s) *ᵥ
      (fun i => -((torusGrading r).w i / 2 : ℂ)) = torusPoint ((-2 : ℂ) • Fin.tail s) := by
    rw [add_mulVec, torus_bracket]
    ext i
    cases i using Fin.cases <;> simp [torusPoint, hs, Fin.tail]
  ext μ
  simp only [hodgeCocharacters, pure_torus_iff, abelian]
  constructor
  · rintro ⟨_, _, s, rfl, rfl, hs, rfl⟩
    have coefficient_w : s 0 = 0 := by simpa [mem_part_torus] using hs
    exact ⟨_, by simpa using (translate coefficient_w).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨0, 0, Fin.cons 0 ((-2⁻¹ : ℂ) • z), rfl, rfl, by simp [mem_part_torus], ?_⟩
    simp [translate]

variable (r) in
/-- The datum of the torus `(ℂˣ)^r` for `r ≥ 1`, with base point `-w / 2`. -/
abbrev torus : MixedShimuraDatum (r + 1) where
  toGradedLieLattice := torusGrading r
  u := ⊥
  low := by simp [mem_part_torus]
  base := torusPoint 0
  base_mem := hodgeCocharacters_torus.ge ⟨0, rfl⟩

theorem domain_torus : (torus r).domain = Set.range torusPoint := by
  rw [domain, hodgeCocharacters_torus]
  exact (isPreconnected_range (by unfold torusPoint; fun_prop)).connectedComponentIn ⟨0, rfl⟩

theorem dim_torus : (torus r).dim = r := by
  have ad_eq : (torusLattice r).ad ℂ (torusPoint 0) = diagonal (Fin.cons 0 (-1)) := by
    refine ext_iff_mulVec.2 fun x => ?_
    rw [torus_bracket]
    refine funext (Fin.cases ?_ fun i => ?_) <;> simp [torusPoint, mulVec_diagonal, field]
  have dim_eq := dim_eq_trace (torus r) ad_eq (by simp [Fin.forall_fin_succ])
  simpa [Fin.sum_univ_succ] using dim_eq

/-- The integral automorphisms of the datum of the torus are the translations by `ℤ^r`. -/
theorem mem_aut_torus {γ : GL (Fin (r + 1)) ℤ} :
    γ ∈ (torus r).aut ↔ ∃ m, torusTranslation m = γ := by
  constructor
  · -- The columns of nonzero index are those of `1`, and the domain fixes the corner.
    rintro ⟨-, -, fix, image⟩
    have column (i) (j : Fin r) : γ i j.succ = (1 : Matrix _ _ ℤ) i j.succ := by
      have := congrFun (fix (Pi.single j.succ 1) (by simp [mem_part_torus])) i
      apply Int.cast_injective (α := ℝ)
      simpa [Matrix.one_apply, Pi.single_apply] using this
    have corner : γ 0 0 = 1 := by
      have mem := image.subset ⟨torusPoint 0, by simp [domain_torus], rfl⟩
      rw [domain_torus, range_torusPoint] at mem
      simpa [mulVec, dotProduct, Fin.sum_univ_succ, torusPoint] using mem
    refine ⟨fun i => γ i.succ 0, Units.ext (Matrix.ext fun i j => ?_)⟩
    cases j using Fin.cases <;> cases i using Fin.cases <;>
      simp [torusTranslation, vecMulVec_apply, column, corner]
  · rintro ⟨m, rfl⟩
    refine ⟨((torusTranslation m).map (Int.castRingHom ℝ)).det_ne_zero, fun x => ?_, ?_, ?_⟩
    · refine ext_iff_mulVec.2 fun y => ?_
      simp only [← mulVec_mulVec, torus_bracket]
      simp [torusTranslation_mulVec]
      module
    · simp +contextual [mem_part_torus, torusTranslation_mulVec]
    · simp only [domain_torus, ← Set.range_comp, Function.comp_def, map_map,
        ofReal_intCast, torusTranslation_torusPoint]
      exact (Equiv.addRight _).surjective.range_comp torusPoint

/-- The map `t ↦ exp (2 π i t)` from `ℂ` onto `ℂˣ`. -/
def exponentialCharacter (t : ℂ) : ℂ := exp (2 * Real.pi * I * t)

/-- The orbit of the point `z` consists of the points `z'` with the same image in `(ℂˣ)^r`. -/
theorem orbitEquivalent_torus_iff {z : Fin r → ℂ} {μ : Fin (r + 1) → ℂ} :
    (torus r).OrbitEquivalent (torus r).aut (torusPoint z) μ ↔
      ∃ z', exponentialCharacter ∘ z' = exponentialCharacter ∘ z ∧ torusPoint z' = μ := by
  have period (t t' : ℂ) : exponentialCharacter t' = exponentialCharacter t ↔ ∃ m : ℤ, t' = t + m :=
    exp_eq_exp_iff_exists_int.trans <| exists_congr fun m => by
      rw [mul_comm (m : ℂ), ← mul_add, mul_right_inj' two_pi_I_ne_zero]
  have periods (z' : Fin r → ℂ) : exponentialCharacter ∘ z' = exponentialCharacter ∘ z ↔
      ∃ m : Fin r → ℤ, z' = z + fun i => (m i : ℂ) := by
    simp [funext_iff, period, Classical.skolem]
  simp [OrbitEquivalent, mem_aut_torus, periods, Submodule.piBaseChange,
    torusTranslation_torusPoint, eq_comm (a := μ)]

theorem orbitEquivalent_torusPoint_iff {z z' : Fin r → ℂ} :
    (torus r).OrbitEquivalent (torus r).aut (torusPoint z) (torusPoint z') ↔
      exponentialCharacter ∘ z' = exponentialCharacter ∘ z := by
  simp [orbitEquivalent_torus_iff, torusPoint_injective.eq_iff]

/-- The projection from `R w ⊕ R^r` to `R^r` along `w + a`. -/
def projAlong {R : Type} [CommRing R] (a : Fin r → R) : (Fin (r + 1) → R) →ₗ[R] Fin r → R :=
  .funLeft R R Fin.succ - (LinearMap.proj 0).smulRight a

/-- The subdomain of `U = ℚ (w + a) ⊕ H` is the affine subspace `a + H_ℂ`. -/
theorem subdomain_torus {U : Submodule ℚ (Fin (r + 1) → ℚ)} {a : Fin r → ℚ}
    (ha : Fin.cons 1 a ∈ U) :
    (torus r).subdomain U = (fun h => torusPoint ((fun i => (a i : ℂ)) + h)) ''
      (U.map (projAlong a)).complexSpan := by
  set p := projAlong (fun i => (a i : ℂ)) with hp
  have image : (U.map (projAlong a)).complexSpan =
      U.complexSpan.map p := by
    simp only [Submodule.piBaseChange, Submodule.map_span, Submodule.map_coe, Set.image_image]
    congr! with x
    ext i
    simp [hp, projAlong]
  have kernel : LinearMap.ker p ≤ U.complexSpan := fun x hx => by
    have multiple : x = x 0 • algebraMap ℚ ℂ ∘ Fin.cons 1 a :=
      funext (Fin.cases (by simp) fun i => by
        simpa [hp, projAlong, sub_eq_zero] using congrFun hx i)
    rw [multiple]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ha, rfl⟩)
  have mem (h : Fin r → ℂ) :
      torusPoint ((fun i => (a i : ℂ)) + h) ∈ U.complexSpan ↔
        h ∈ (U.map (projAlong a)).complexSpan := by
    have value : p (torusPoint ((fun i => (a i : ℂ)) + h)) = (-2⁻¹ : ℂ) • h := by
      ext i
      simp [hp, projAlong, torusPoint]
      ring
    rw [← Submodule.comap_map_eq_self kernel, Submodule.mem_comap, value, image,
      Submodule.smul_mem_iff _ (by norm_num)]
  ext μ
  simp only [subdomain, domain_torus, Set.mem_image, SetLike.mem_coe, ← mem]
  constructor
  · rintro ⟨⟨z, rfl⟩, hz⟩
    exact ⟨z - (fun i => (a i : ℂ)), by simpa using hz, by simp⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨Set.mem_range_self _, hh⟩

/-- The special sets of the torus are the preimages of the torsion cosets of subtori. -/
theorem special_torus_iff {S : Set (Fin (r + 1) → ℂ)} :
    (torus r).IsSpecial (torus r).aut S ↔
      ∃ (a : Fin r → ℚ) (H : Submodule ℚ (Fin r → ℚ)),
        S = torusPoint '' {z | ∃ h ∈ H.complexSpan,
          exponentialCharacter ∘ z = exponentialCharacter ∘ ((fun i => (a i : ℂ)) + h)} := by
  have orbit (a : Fin r → ℂ) (H : Set (Fin r → ℂ)) :
      (torus r).saturation (torus r).aut ((fun h => torusPoint (a + h)) '' H) =
      torusPoint '' {z | ∃ h ∈ H, exponentialCharacter ∘ z = exponentialCharacter ∘ (a + h)} := by
    ext μ
    simp [saturation, orbitEquivalent_torus_iff]
    grind -- The two sides differ in the order of the quantifiers.
  constructor
  · -- A subspace with a nonempty subdomain is not inside `ℚ^r`, so it contains some `w + a`.
    rintro ⟨U, -, -, ⟨μ, mem_domain, mem_span⟩, rfl⟩
    obtain ⟨x, mem, ne⟩ : ∃ x ∈ U, x 0 ≠ 0 := by
      by_contra! zero
      have le : U.complexSpan ≤ LinearMap.ker (LinearMap.proj 0) :=
        Submodule.span_le.2 (Set.forall_mem_image.2 fun x hx => by simpa using zero x hx)
      rw [domain_torus, range_torusPoint] at mem_domain
      simpa [mem_domain.out] using le mem_span
    have ha : Fin.cons 1 (Fin.tail ((x 0)⁻¹ • x)) ∈ U := by
      convert U.smul_mem (x 0)⁻¹ mem
      exact funext (Fin.cases (by simp [ne]) fun _ => rfl)
    exact ⟨_, _, by rw [subdomain_torus ha, orbit]; rfl⟩
  · rintro ⟨a, H, rfl⟩
    have ha : Fin.cons 1 a ∈ H.comap (projAlong a) := by
      simp [projAlong, LinearMap.funLeft, Function.comp_def]
    have onto : Function.Surjective (projAlong a) := fun h =>
      ⟨Fin.cons 0 h, by simp [projAlong, LinearMap.funLeft, Function.comp_def]⟩
    refine ⟨H.comap (projAlong a), fun x hx y hy => ?_, bot_le, ?_, ?_⟩
    · rw [torus_bracket]
      exact sub_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)
    · rw [subdomain_torus ha]
      exact .image _ ⟨0, zero_mem _⟩
    · rw [subdomain_torus ha, orbit, Submodule.map_comap_eq_of_surjective onto]
      rfl

/-! ### The universal elliptic curve -/

open scoped UpperHalfPlane ComplexConjugate

section Elliptic

variable {R : Type} [CommRing R] (x y : Fin 7 → R)

/-- The adjoint action of an element of `𝔤𝔩₂ ⊕ R² ⊕ R`. Its coordinates are the four entries of the
matrix, row by row, the two of the vector, and that of the centre of the Heisenberg algebra. -/
def ellipticAd : Matrix (Fin 7) (Fin 7) R :=
  !![0, -x 2, x 1, 0, 0, 0, 0;
    -x 1, x 0 - x 3, 0, x 1, 0, 0, 0;
    x 2, 0, x 3 - x 0, -x 2, 0, 0, 0;
    0, x 2, -x 1, 0, 0, 0, 0;
    -x 4, -x 5, 0, 0, x 0, x 1, 0;
    0, 0, -x 4, -x 5, x 2, x 3, 0;
    -x 6, 0, 0, -x 6, -2 * x 5, 2 * x 4, x 0 + x 3]

theorem sum_smul_ellipticAd :
    ∑ i, x i • (ellipticAd (Pi.single i 1)).map (Int.cast : ℤ → R) = ellipticAd x := by
  ext i j
  simp only [Fin.sum_univ_seven, Matrix.add_apply, Matrix.smul_apply, map_apply]
  fin_cases i <;> fin_cases j <;> simp [ellipticAd] <;> ring

theorem ellipticAd_mulVec : ellipticAd x *ᵥ y =
    ![x 1 * y 2 - x 2 * y 1, (x 0 - x 3) * y 1 - x 1 * (y 0 - y 3),
      x 2 * (y 0 - y 3) - (x 0 - x 3) * y 2, x 2 * y 1 - x 1 * y 2,
      x 0 * y 4 + x 1 * y 5 - x 4 * y 0 - x 5 * y 1,
      x 2 * y 4 + x 3 * y 5 - x 4 * y 2 - x 5 * y 3,
      (x 0 + x 3) * y 6 - x 6 * (y 0 + y 3) + 2 * (x 4 * y 5 - x 5 * y 4)] := by
  ext i
  fin_cases i <;> simp [ellipticAd, mulVec, dotProduct, Fin.sum_univ_seven] <;> ring

/-- The Jacobi identity. -/
theorem ellipticAd_commutator :
    ellipticAd x * ellipticAd y - ellipticAd y * ellipticAd x = ellipticAd (ellipticAd x *ᵥ y) := by
  refine ext_iff_mulVec.2 fun z => funext fun i => ?_
  simp only [sub_mulVec, ← mulVec_mulVec, ellipticAd_mulVec, Matrix.cons_val, Pi.sub_apply]
  fin_cases i <;> simp <;> ring

/-- The Lie algebra on `𝔤𝔩₂ ⊕ ℤ² ⊕ ℤ`: the semidirect product of `𝔤𝔩₂` with the Heisenberg algebra
`ℤ² ⊕ ℤ`. -/
def ellipticLattice : LieLattice 7 where
  c i := ellipticAd (Pi.single i 1)
  alt := by decide +kernel
  jac i j := by
    rw [ellipticAd_commutator, ← sum_smul_ellipticAd, mulVec_single_one]
    rfl

theorem ad_elliptic : ellipticLattice.ad R x = ellipticAd x :=
  sum_smul_ellipticAd x

/-- The Killing form is `5 tr (A B) - tr A tr B` on `𝔤𝔩₂`, and the Heisenberg algebra `R² ⊕ R` is in
its kernel. -/
theorem elliptic_killing : x ⬝ᵥ ellipticLattice.killing R *ᵥ y =
    5 * (x 0 * y 0 + x 1 * y 2 + x 2 * y 1 + x 3 * y 3) - (x 0 + x 3) * (y 0 + y 3) := by
  have table : ∀ i j, (ellipticLattice.c i * ellipticLattice.c j).trace =
      ![![4, 0, 0, -1, 0, 0, 0],
        ![0, 0, 5, 0, 0, 0, 0],
        ![0, 5, 0, 0, 0, 0, 0],
        ![-1, 0, 0, 4, 0, 0, 0], 0, 0, 0] i j := by
    decide +kernel
  simp [killing, table, mulVec, dotProduct, Fin.sum_univ_seven]
  ring

end Elliptic

/-- The identity matrix of `𝔤𝔩₂` grades the Lie algebra. -/
theorem ellipticAd_identity {R : Type} [Field R] :
    ellipticAd (fun i => ((![1, 0, 0, 1, 0, 0, 0] i : ℚ) : R)) =
      diagonal ![0, 0, 0, 0, 1, 1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ellipticAd, one_add_one_eq_two]

theorem mem_gradedPart_elliptic {R : Type} [Field R] {k : ℕ} {x : Fin 7 → R} :
    x ∈ ellipticLattice.gradedPart ![1, 0, 0, 1, 0, 0, 0] R k ↔
      ∀ i, ![0, 0, 0, 0, 1, 1, 2] i = (k : R) ∨ x i = 0 := by
  simp only [gradedPart, Set.mem_ofPred, ad_elliptic, ellipticAd_identity, funext_iff,
    mulVec_diagonal, Pi.smul_apply, smul_eq_mul, mul_eq_mul_right_iff]

/-- The Lie algebra `𝔤𝔩₂ ⊕ ℚ² ⊕ ℚ`, graded by the identity matrix. -/
abbrev ellipticGrading : GradedLieLattice 7 where
  toLieLattice := ellipticLattice
  w := ![1, 0, 0, 1, 0, 0, 0]
  deg := by
    have identity : ellipticAd ![(1 : ℚ), 0, 0, 1, 0, 0, 0] = _ := ellipticAd_identity
    rw [ad_elliptic, identity]
    simp [← diagonal_one, ← diagonal_ofNat, funext_iff, Fin.forall_fin_succ]
  cen x _ killing s hs := by
    have trace : x 0 + x 3 = 0 := by
      simp [elliptic_killing] at killing
      linarith
    simp [mem_gradedPart_elliptic, Fin.forall_fin_succ] at hs
    simp [ad_elliptic, ellipticAd_mulVec, hs, trace]

theorem mem_part_elliptic {R : Type} [Field R] {k : ℕ} {x : Fin 7 → R} :
    x ∈ ellipticGrading.part R k ↔ ∀ i, ![0, 0, 0, 0, 1, 1, 2] i = (k : R) ∨ x i = 0 :=
  mem_gradedPart_elliptic

/-- The pure point over `τ`: half the complex structure of `ℝ²` that multiplies `(τ, 1)` by `i`. -/
def ellipticPure (τ : ℍ) : Fin 7 → ℝ :=
  (2 * τ.im)⁻¹ • ![τ.re, -(τ.re ^ 2 + τ.im ^ 2), 1, -τ.re, 0, 0, 0]

theorem pure_ellipticPure (τ : ℍ) : ellipticGrading.IsPure (ellipticPure τ) := by
  have im_pos := τ.im_pos
  simp only [IsPure, cartanInvolution, mem_part_elliptic, ad_elliptic, pow_succ, pow_zero,
    one_mul, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, elliptic_killing,
    ellipticAd_mulVec, ellipticPure]
  refine ⟨by simp [Fin.forall_fin_succ], fun x hx => ?_, ⟨Pi.single 6 1, fun v hv => ?_⟩,
    fun s hs => ?_⟩
  · -- On the traceless matrices the form is `-5 tr (Aᵀ A)`, in the basis `(Im τ, 0), (Re τ, 1)`.
    obtain ⟨h4, h5, h6⟩ : x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 := by simpa [Fin.forall_fin_succ] using hx
    refine ⟨by simp [h4, h5, h6]; grind, fun ne trace => ?_⟩
    have trace : x 3 = -x 0 := by
      simp at trace
      linarith
    have pos : 0 < 2 * (x 0 - x 2 * τ.re) ^ 2 + (x 2 * τ.im) ^ 2 +
        ((x 1 + 2 * x 0 * τ.re - x 2 * τ.re ^ 2) / τ.im) ^ 2 := by
      refine lt_of_le_of_ne' (by positivity) fun zero => ne ?_
      simp (disch := positivity) only [add_eq_zero_iff_of_nonneg] at zero
      have h2 : x 2 = 0 := by simpa [im_pos.ne'] using zero.1.2
      have h0 : x 0 = 0 := by simpa [h2] using zero.1.1
      have h1 : x 1 = 0 := by simpa [h0, h2, im_pos.ne'] using zero.2
      simp [funext_iff, Fin.forall_fin_succ, h0, h1, h2, trace, h4, h5, h6]
    convert mul_neg_of_neg_of_pos (show (-5 : ℝ) < 0 by norm_num) pos using 1
    simp [h4, h5, h6, trace]
    field
  · -- The centre of `[v, [J, v]]` is `|v₁ - τ v₂|² / Im τ`.
    obtain ⟨h0, h1, h2, h3, h6⟩ : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 6 = 0 := by
      simpa [Fin.forall_fin_succ] using hv
    refine ⟨funext fun i => by fin_cases i <;> simp [h0, h1, h2, h3, h6] <;> field, fun ne => ?_⟩
    have pos : 0 < (v 4 - τ.re * v 5) ^ 2 + (τ.im * v 5) ^ 2 := by
      refine lt_of_le_of_ne' (by positivity) fun zero => ne ?_
      simp (disch := positivity) only [add_eq_zero_iff_of_nonneg] at zero
      have h5 : v 5 = 0 := by simpa [im_pos.ne'] using zero.2
      have h4 : v 4 = 0 := by simpa [h5] using zero.1
      simp [funext_iff, Fin.forall_fin_succ, h0, h1, h2, h3, h4, h5, h6]
    convert div_pos pos im_pos using 1
    simp [h0, h1, h2, h3, h6]
    field
  · simp [Fin.forall_fin_succ] at hs
    simp [hs]

/-- A pure point is a traceless matrix `J` with `4 J² = -1`. So its lower left entry is not zero,
and if that is positive, `J` is the pure point over some `τ`. -/
theorem neg_or_eq_ellipticPure {J : Fin 7 → ℝ} (hJ : ellipticGrading.IsPure J) :
    J 2 < 0 ∨ ∃ τ, ellipticPure τ = J := by
  obtain ⟨mem, -, ⟨_, square⟩, central⟩ := hJ
  obtain ⟨h4, h5, h6⟩ : J 4 = 0 ∧ J 5 = 0 ∧ J 6 = 0 := by
    simpa [mem_part_elliptic, Fin.forall_fin_succ] using mem
  have trace := congrFun (central (Pi.single 6 1)
    (by simp [mem_part_elliptic, Fin.forall_fin_succ])) 6
  have det := congrFun (square (Pi.single 4 1)
    (by simp [mem_part_elliptic, Fin.forall_fin_succ])).1 4
  simp only [ad_elliptic, sq, smul_mulVec, ← mulVec_mulVec, ellipticAd_mulVec]
    at trace det
  simp at trace det
  have ne : J 2 ≠ 0 := fun zero => by nlinarith [sq_nonneg (J 0), zero ▸ det]
  refine ne.lt_or_gt.imp_right fun pos => ⟨⟨⟨J 0 / J 2, (2 * J 2)⁻¹⟩, by positivity⟩, ?_⟩
  simp [ellipticPure, funext_iff, Fin.forall_fin_succ]
  grind

/-- The point of the domain over `τ` with the coordinates `z` in the fibre and `s` in the centre. -/
def ellipticPoint (τ : ℍ) (z s : ℂ) : Fin 7 → ℂ :=
  (τ - conj (τ : ℂ))⁻¹ • ![conj (τ : ℂ), -(conj (τ : ℂ) * τ), 1, -τ, conj (τ : ℂ) * z, z, s]

/-- The Hodge cocharacter `-i J - w / 2` of the pure point `J` over `τ`. -/
theorem ellipticPoint_zero (τ : ℍ) :
    (fun i => -I * ellipticPure τ i - ellipticGrading.w i / 2) = ellipticPoint τ 0 0 := by
  have im_ne : (τ.im : ℂ) ≠ 0 := mod_cast τ.im_ne_zero
  have inv : (τ - conj (τ : ℂ))⁻¹ = -I / (2 * τ.im) := by simp [sub_conj, field]
  rw [ellipticPoint, inv, ← τ.re_add_im]
  ext i
  fin_cases i <;> simp [ellipticPure, field] <;> grind [I_sq]

/-- The action of a real vector `v` and a complex element `s` of the centre. -/
theorem translate_elliptic {v : Fin 7 → ℝ} {s : Fin 7 → ℂ}
    (hv : v ∈ ellipticGrading.part ℝ 1)
    (hs : s ∈ ellipticGrading.part ℂ 2) (x : Fin 7 → ℂ) :
    ((1 + ellipticLattice.ad ℂ s) * (1 + ellipticLattice.ad ℝ v +
        (2 : ℝ)⁻¹ • ellipticLattice.ad ℝ v ^ 2).map ofReal) *ᵥ x =
      ![x 0, x 1, x 2, x 3, x 4 - (x 0 * v 4 + x 1 * v 5), x 5 - (x 2 * v 4 + x 3 * v 5),
        x 6 + v 4 * (2 * x 5 - (x 2 * v 4 + x 3 * v 5)) -
          v 5 * (2 * x 4 - (x 0 * v 4 + x 1 * v 5)) - s 6 * (x 0 + x 3)] := by
  have map : (ellipticAd v).map ofRealHom = ellipticAd (ofReal ∘ v) := by
    ext i j
    simp [← sum_smul_ellipticAd v, ← sum_smul_ellipticAd (ofReal ∘ v), Matrix.sum_apply]
  have real : (1 + ellipticAd v + (2 : ℝ)⁻¹ • ellipticAd v ^ 2).map ofReal =
      1 + ellipticAd (ofReal ∘ v) + (2 : ℂ)⁻¹ • ellipticAd (ofReal ∘ v) ^ 2 := by
    rw [← map, ← Matrix.map_pow]
    ext i j
    simp [Matrix.one_apply, apply_ite]
  simp [mem_part_elliptic, Fin.forall_fin_succ] at hv hs
  rw [ad_elliptic, ad_elliptic, real]
  simp only [sq, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, ellipticAd_mulVec]
  ext i
  fin_cases i <;> simp [hv, hs, vecHead, vecTail] <;> ring

theorem ellipticPoint_mem (τ : ℍ) (z s : ℂ) :
    ellipticPoint τ z s ∈ ellipticGrading.hodgeCocharacters := by
  have im_ne := τ.im_ne_zero
  have sub_ne : τ - conj (τ : ℂ) ≠ 0 := by simpa [sub_conj] using im_ne
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, z = τ * b - a :=
    ⟨τ.re * (z.im / τ.im) - z.re, z.im / τ.im, by simp [Complex.ext_iff, field]⟩
  have hv : ![0, 0, 0, 0, a, b, 0] ∈ ellipticGrading.part ℝ 1 := by
    simp [mem_part_elliptic, Fin.forall_fin_succ]
  have hs (t) : Pi.single 6 t ∈ ellipticGrading.part ℂ 2 := by
    simp [mem_part_elliptic, Fin.forall_fin_succ]
  refine ⟨_, _, _, pure_ellipticPure τ, hv,
    hs ((s + (τ * b - a) * (conj (τ : ℂ) * b - a)) / (τ - conj (τ : ℂ))), ?_⟩
  rw [ellipticPoint_zero, translate_elliptic hv (hs _)]
  ext i
  fin_cases i <;> simp [ellipticPoint] <;> field

/-- A Hodge cocharacter lies over the lower half-plane or is a point `ellipticPoint τ z s`. -/
theorem pos_or_eq_ellipticPoint {μ : Fin 7 → ℂ} (hμ : μ ∈ ellipticGrading.hodgeCocharacters) :
    0 < (μ 2).im ∨ ∃ τ z s, ellipticPoint τ z s = μ := by
  obtain ⟨J, v, s, pure, hv, hs, rfl⟩ := hμ
  rw [translate_elliptic hv hs]
  obtain neg | ⟨τ, rfl⟩ := neg_or_eq_ellipticPure pure
  · exact .inl (by simpa using neg)
  have sub_ne : τ - conj (τ : ℂ) ≠ 0 := by simpa [sub_conj] using τ.im_ne_zero
  refine .inr ⟨τ, τ * v 5 - v 4,
    (τ - conj (τ : ℂ)) * s 6 - (τ * v 5 - v 4) * (conj (τ : ℂ) * v 5 - v 4), ?_⟩
  simp only [congrFun (ellipticPoint_zero τ)]
  ext i
  fin_cases i <;> simp [ellipticPoint] <;> field

/-- The Heisenberg extension of the datum of the universal elliptic curve: `u` is the centre of the
Heisenberg algebra, and the base point lies over `i`. -/
abbrev ellipticFamily : MixedShimuraDatum 7 where
  toGradedLieLattice := ellipticGrading
  u := ℚ ∙ Pi.single 6 1
  low := by
    intro x hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simp [mem_part_elliptic, Fin.forall_fin_succ]
  base := ellipticPoint .I 0 0
  base_mem := ellipticPoint_mem .I 0 0

theorem domain_ellipticFamily : ellipticFamily.domain = {μ | ∃ τ z s, ellipticPoint τ z s = μ} := by
  -- The imaginary part of the lower left entry does not vanish, and is negative on our points.
  have neg (τ : ℍ) (z s : ℂ) : (ellipticPoint τ z s 2).im < 0 := by
    simpa [ellipticPoint, sub_conj] using τ.im_pos
  have connected : IsPreconnected {μ | ∃ τ z s, ellipticPoint τ z s = μ} := by
    have sub_ne (τ : ℍ) : τ - conj (τ : ℂ) ≠ 0 := by simpa [sub_conj] using τ.im_ne_zero
    simpa [Set.range] using isPreconnected_range (f := fun p : ℍ × ℂ × ℂ =>
      ellipticPoint p.1 p.2.1 p.2.2) (by unfold ellipticPoint; fun_prop (disch := simp [sub_ne]))
  refine subset_antisymm (fun μ hμ => ?_) (connected.subset_connectedComponentIn ⟨_, _, _, rfl⟩ ?_)
  · refine (pos_or_eq_ellipticPoint (connectedComponentIn_subset _ _ hμ)).resolve_left fun pos => ?_
    obtain ⟨ν, hν, zero⟩ := isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn (ellipticPoint_mem .I 0 0)) hμ
      (f := fun μ => (μ 2).im) (by fun_prop) ⟨(neg _ _ _).le, pos.le⟩
    obtain pos | ⟨τ, z, s, rfl⟩ := pos_or_eq_ellipticPoint (connectedComponentIn_subset _ _ hν)
    · exact pos.ne' zero
    · exact (neg τ z s).ne zero
  · rintro _ ⟨τ, z, s, rfl⟩
    exact ellipticPoint_mem τ z s

theorem dim_ellipticFamily : ellipticFamily.dim = 3 := by
  let μ := ellipticPoint .I 0 0
  have hμ : μ = ![-1 / 2, I / 2, -I / 2, -1 / 2, 0, 0, 0] := by
    ext i
    fin_cases i <;> simp [μ, ← ellipticPoint_zero, ellipticPure, field]
  have cube : ellipticAd μ * ellipticAd μ * ellipticAd μ = ellipticAd μ := by
    refine ext_iff_mulVec.2 fun x => ?_
    simp [← mulVec_mulVec, ellipticAd_mulVec, hμ]
    grind [I_sq]
  have square : (ellipticAd μ * ellipticAd μ).trace = 4 := by
    simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_seven]
    simp [ellipticAd, hμ]
    grind [I_sq]
  have trace : (ellipticAd μ).trace = -2 := by
    simp [trace, Fin.sum_univ_seven, ellipticAd, hμ]
    norm_num
  apply Nat.cast_injective (R := ℂ)
  rw [dim_eq_trace ellipticFamily (ad_elliptic μ) cube, square, trace]
  norm_num

/-- The matrix `(tr A, vᵀ J, s; 0, A, v; 0, 0, 0)`, in blocks of sizes `1, 2, 1`, of the element
`(A, v, s)`, where `J = (0 1; -1 0)`. -/
def ellipticMatrix (x : Fin 7 → ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![x 0 + x 3, -x 5, x 4, x 6;
    0, x 0, x 1, x 4;
    0, x 2, x 3, x 5;
    0, 0, 0, 0]

theorem ellipticMatrix_bracket (x y : Fin 7 → ℚ) :
    ellipticMatrix (ellipticLattice.ad ℚ x *ᵥ y) =
      ellipticMatrix x * ellipticMatrix y - ellipticMatrix y * ellipticMatrix x := by
  ext i j
  simp only [ad_elliptic, ellipticAd_mulVec, ellipticMatrix, Matrix.cons_val,
    Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp <;> ring

end Theorems.Bridge.Mixed
