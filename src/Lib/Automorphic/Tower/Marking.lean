import Lib.Automorphic.Tower.Galois
import Lib.Hermitian.Model.Closed

/-!
# Symmetries and markings

This file describes how an automorphism `τ` of `ℂ` moves the level structures on an arithmetic
quotient of a hermitian symmetric domain. Let `R` be the ring of cusp forms over `ℚ̄` of all levels
and constants, let forms `θ` embed the quotient of level `M` in projective space, and let `ζ ∈ ℚ̄`.
The adelic closure of the rational group acts on `R`; let `K(N)` be its subgroup of elements `≡ 1`
modulo `N`.

A *symmetry* `(κ, u)` is an automorphism `κ` of `R` that fixes `ζ`, with an adelic automorphism `u`
of the Lie algebra, such that `κ` permutes the translates `x θ`, for `x` in the closure, as `u`
permutes the classes of the `x` modulo `M`. Let the datum be faithful, with embeddings like `θ` at
all levels divisible by `3` and Hecke maps that detect levels (`HasPrincipalModels`). Then the
symmetries that fix `θ` (the deck transformations of the congruence covers) are those of level `M`,
that is, with `u ≡ 1` modulo `M`. By Galois theory the symmetries that fix `ℚ̄` are the elements
of the closure (`mem_range_adelicHecke`).

A symmetry of level `M` is a *marking* of `(τ, y, y')`, for points `y`, `y'` of the domain, if
`(κ F)(y') = τ (F(y))` for all `F ∈ R`, up to scale. Then `u` is the analogue of the action of `τ`
on torsion points. A marking of `τ` at one `y` gives one at any other, after multiplication by an
element of any given `K(N)` with `M ∣ N` (`exists_isMarking_adelicHecke_mul`).
`Lib.Automorphic.Tower.Construction` builds the Galois action on all the covers from this.

Reference: Milne, Canonical models of (mixed) Shimura varieties and automorphic vector bundles,
1990, II §6; Deligne, Variétés de Shimura: interprétation modulaire, 1979.
-/

open Matrix FiniteAdele

noncomputable section

namespace HermitianDatum

open CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {P : D.Model} {k j M N : ℕ} {F : D.formRing k}
  {ζ : algebraicClosure ℚ ℂ} {τ τ' : ℂ ≃+* ℂ} {y y' y'' : D.domain}

namespace Model.IsPrincipal

variable (hP : P.IsPrincipal k M)

/-! ### Symmetries -/

variable (ζ) in
/-- The pair `p = (κ, u)` is a symmetry of the tower: `κ` is an automorphism of the ring of forms
that fixes `ζ`, and `u` an adelic automorphism of the Lie algebra, such that `κ` permutes the Hecke
translates `x θ` of the coordinates as `u` permutes the classes of the `x` modulo `M`. The matrix is
the effect of `κ` on level structures. The Hecke maps are the simplest examples. -/
structure IsSymmetry (p : RingAut (D.formRing k) × GL (Fin n) FiniteAdele) : Prop where
  /-- The automorphism `κ` fixes the constant `ζ`. -/
  zeta : p.1 (algebraMap _ _ ζ) = algebraMap _ _ ζ
  /-- The matrix `u` is an adelic automorphism of the Lie algebra. -/
  mem_autGroup : p.2 ∈ D.autGroup FiniteAdele
  /-- A family of forms and a class of matrices modulo `M` are `(x θ, x mod M)` for a Hecke map `x`
  if and only if their images under `κ` and `u` are of this form. -/
  translate_iff (η) (c : _ ⧸ FiniteAdele.congruenceSubgroup (Fin n) M) :
    (∃ x : D.adelicClosure, x • P.coord = p.1 • η ∧ ↑x.1 = p.2 • c) ↔
      ∃ x : D.adelicClosure, x • P.coord = η ∧ ↑x.1 = c

variable (ζ)

/-- The group of all symmetries (`IsSymmetry`), which combines the Hecke and Galois actions on the
ring of forms. It imitates Deligne's extension of `Gal(ℚ̄/E)` by adelic points. -/
def symmetryGroup : Subgroup (RingAut (D.formRing k) × GL (Fin n) FiniteAdele) where
  carrier := {p | hP.IsSymmetry ζ p}
  mul_mem' hp hq := ⟨by simp [hp.zeta, hq.zeta], mul_mem hp.mem_autGroup hq.mem_autGroup,
    fun _ _ ↦ by simpa only [← mul_smul] using! (hp.translate_iff ..).trans (hq.translate_iff ..)⟩
  one_mem' := ⟨rfl, one_mem _, by simp⟩
  inv_mem' {p} hp := ⟨p.1.symm_apply_eq.2 hp.zeta.symm, inv_mem hp.mem_autGroup,
    fun _ _ ↦ (hp.translate_iff ..).symm.trans (by simp)⟩

/-- The symmetries as a type. -/
def Symmetry : Type := hP.symmetryGroup ζ
deriving Group

variable {hP ζ} {p q : hP.Symmetry ζ}

namespace Symmetry

open MulSemiringAction (toRingHom)

instance : MulSemiringAction (hP.Symmetry ζ) (D.formRing k) :=
  .compHom _ ((MonoidHom.fst _ _).comp (Subgroup.subtype _))

/-- A symmetry sends constants to constants, so it acts on `ℚ̄`. -/
instance : SMul (hP.Symmetry ζ) (algebraicClosure ℚ ℂ) :=
  ⟨fun p ↦ (exists_apply_algebraMap_eq (.id _) (toRingHom _ (D.formRing k) p)).choose⟩

/-- The action on `ℚ̄` is the action on the constant forms. -/
theorem smul_algebraMap (p : hP.Symmetry ζ) (a : algebraicClosure ℚ ℂ) :
    p • algebraMap _ (D.formRing k) a = algebraMap _ _ (p • a) :=
  ((exists_apply_algebraMap_eq (.id _) (toRingHom _ _ p)).choose_spec a).symm

/-- A symmetry is semilinear over `ℚ̄`: `p • (a • F) = (p • a) • p • F`. -/
instance : SMulDistribClass (hP.Symmetry ζ) (algebraicClosure ℚ ℂ) (D.formRing k) :=
  ⟨fun p a F ↦ by simp [Algebra.smul_def, smul_algebraMap]⟩

/-- Symmetries act on `ℚ̄` by field automorphisms. -/
instance : MulSemiringAction (hP.Symmetry ζ) (algebraicClosure ℚ ℂ) :=
  mulSemiringActionOfSmulDistribClass _ (D.formRing k) _

/-- The matrix in `GL_n(𝔸_f)` by which a symmetry acts on level structures. -/
def adelicMatrix : hP.Symmetry ζ →* GL (Fin n) FiniteAdele :=
  (MonoidHom.snd _ _).comp (Subgroup.subtype _)

/-- An element of the adelic closure of the rational group as a symmetry: its action on the forms,
with its matrix. -/
def adelicHecke : D.adelicClosure →* hP.Symmetry ζ :=
  ((MulSemiringAction.toRingAut _ _).prod D.adelicClosure.subtype).codRestrict _ fun x ↦ by
    refine ⟨adelic_smul_algebraMap x ζ, adelicClosure_le_autGroup x.2, fun η c ↦ ?_⟩
    -- Write the translating element as `x y` and cancel `x`.
    refine (mul_left_surjective x).exists.trans (exists_congr fun y ↦ ?_)
    change (x * y) • P.coord = x • η ∧ x.1 • QuotientGroup.mk y.1 = x.1 • c ↔ _
    simp only [mul_smul, smul_left_cancel_iff]

variable (p)

/-- The matrix of a symmetry is an automorphism of the Lie algebra `𝔤 ⊗ 𝔸_f`. -/
theorem adelicMatrix_mem_autGroup : p.adelicMatrix ∈ D.autGroup FiniteAdele :=
  p.2.mem_autGroup

/-- On the coordinates a symmetry acts as a Hecke map that is congruent to its matrix modulo `M`. -/
theorem exists_coord_eq : ∃ x : D.adelicClosure, (∀ i, p • P.coord i = x • P.coord i) ∧
    x.1⁻¹ * p.adelicMatrix ∈ FiniteAdele.congruenceSubgroup _ M := by
  simpa [funext_iff, QuotientGroup.eq, eq_comm] using! (p.2.translate_iff ..).2 ⟨1, rfl, rfl⟩

variable {p}

/-- Symmetries preserve the grading. -/
theorem _root_.HermitianDatum.CongruenceTower.IsHomogeneous.smul (hF : IsHomogeneous j F)
    (p : hP.Symmetry ζ) : IsHomogeneous j (p • F) := by
  -- The symmetry commutes with `grading` on the constants, and on the coordinates, where it acts
  -- as a Hecke map.
  have constants (c : algebraicClosure ℚ ℂ) :
      grading (p • algebraMap _ (D.formRing k) c) = p • grading (algebraMap _ _ c) := by
    simp [smul_algebraMap, (isHomogeneous_algebraMap _).grading_eq, Polynomial.smul_C]
  obtain ⟨a, hecke, -⟩ := p.exists_coord_eq
  have coords (i) : grading (p • P.coord i) = p • grading (P.coord i) := by
    rw [(isHomogeneous_coord i).grading_eq, Polynomial.smul_monomial, hecke,
      ((isHomogeneous_coord i).adelic_smul a).grading_eq]
  -- So `grading ∘ p` and `p ∘ grading` agree on `ℚ̄[θ]`, and they differ by some `x`.
  obtain ⟨x, -, eq : ∀ F : D.formRing k, grading (p • F) = p • grading (x • F)⟩ :=
    exists_mem_congruenceSubgroup_eq_apply_smul P (χ' := grading.compSMul p)
      (χ := (toRingHom _ _ p).comp grading)
      (by simp [(isHomogeneous_coord _).grading_eq, smul_eq_zero_iff_eq, coord_ne_zero])
      constants coords
  -- Hence `p F` has one part only.
  have single : grading (p • F) = .monomial j (p • x • F) := by
    rw [eq, (hF.adelic_smul x).grading_eq, Polynomial.smul_monomial]
  have fixed : x • F = F := by simpa [single] using eval_one_grading (p • F)
  simpa [single, fixed] using isHomogeneous_coeff_grading (p • F) j

/-- Homomorphisms that are equal up to scale remain so after translation by a symmetry. -/
theorem _root_.HermitianDatum.CongruenceTower.IsScalarMultiple.compSMul {Ω : Type} [Field Ω]
    {χ χ' : D.formRing k →+* Ω} (h : IsScalarMultiple χ χ') (p : hP.Symmetry ζ) :
    IsScalarMultiple (χ.compSMul p) (χ'.compSMul p) :=
  h.imp fun _ ↦ .imp_right fun eq j _ hF ↦ eq j _ (hF.smul p)

/-- If `(p F)(z') = τ (F(z))` up to scale, then `p` acts on the constants as `τ`. -/
theorem _root_.HermitianDatum.CongruenceTower.IsScalarMultiple.smul_const_eq {z z' : D.domain × ℂˣ}
    (h : IsScalarMultiple (k := k) ((evalForm z').compSMul p) (τ.toRingHom.comp (evalForm z)))
    (a : algebraicClosure ℚ ℂ) : (p • a).1 = τ a := by
  simpa [smul_algebraMap] using! (h.apply_algebraMap a).symm

variable [h : D.HasPrincipalModels k]

/-- A symmetry fixes the coordinates if and only if its matrix is congruent to `1` modulo `M`. These
are the deck transformations of the tower over its lowest model. -/
theorem coord_eq_iff :
    (∀ i, p • P.coord i = P.coord i) ↔ p.adelicMatrix ∈ FiniteAdele.congruenceSubgroup _ M := by
  -- This is known for a Hecke map `x`. Take `x` congruent to `p`, with the same action on `θ`.
  let K := FiniteAdele.congruenceSubgroup (Fin n) M
  obtain ⟨x, coords, close : x.1⁻¹ * p.adelicMatrix ∈ K⟩ := p.exists_coord_eq
  simp only [coords, smul_coord_eq_iff_mem_congruenceSubgroup]
  change x.1 ∈ K ↔ p.adelicMatrix ∈ K
  rw [← K.mul_mem_cancel_right close, mul_inv_cancel_left]

/-- Let the denominator `N` detect the factor `L`. A symmetry that fixes the translates of the
coordinates by the Hecke maps of denominator `N` has a matrix congruent to `1` modulo `L`. -/
theorem mem_congruenceSubgroup_of_detectsLevel {L} (detects : D.DetectsLevel L N)
    (fixes : ∀ x : D.adelicClosure, HasDenominator N x.1 → ∀ i, p • x • P.coord i = x • P.coord i) :
    p.adelicMatrix ∈ FiniteAdele.congruenceSubgroup _ L :=
  -- Its conjugates by these Hecke maps fix the coordinates, so they have level `M`.
  FiniteAdele.congruenceSubgroup_anti (dvd_mul_left L M) <|
    detects.mem_congruenceSubgroup p.adelicMatrix_mem_autGroup fun x den ↦
      (coord_eq_iff (p := (adelicHecke x)⁻¹ * p * adelicHecke x)).1
        fun i ↦ inv_smul_eq_iff.2 (fixes x den i)

/-- **A symmetry that fixes the constants is a Hecke map.** Assume `HasPrincipalModels`, and let the
symmetry `p` fix all `a ∈ ℚ̄`. Then its matrix lies in the adelic closure of the rational group, and
`p` acts on the forms as this element does. -/
theorem mem_range_adelicHecke (constants : ∀ a : algebraicClosure ℚ ℂ, p • a = a) :
    p ∈ adelicHecke.range := by
  -- It agrees with a Hecke map `x` on `ℚ̄[θ]`, so with a Hecke map `x y` on all forms.
  obtain ⟨x, coords, -⟩ := p.exists_coord_eq
  obtain ⟨y, -, eq : ∀ F, p • F = (x * y) • F⟩ :=
    exists_eq_apply_mul_smul_of_injective P (χ := .id _) (χ' := toRingHom _ _ p)
      Function.injective_id (by simp [smul_algebraMap, constants]) coords
  -- Their quotient fixes all forms, so its matrix has every level `L`.
  let q := p⁻¹ * adelicHecke (x * y)
  have fixes (F : D.formRing k) : q • F = F := inv_smul_eq_iff.2 (eq F).symm
  have trivial : q.adelicMatrix = 1 := eq_one_of_forall_mem_congruenceSubgroup fun L pos ↦
    (h.exists_detectsLevel L pos).elim fun _ detects ↦
      mem_congruenceSubgroup_of_detectsLevel detects fun _ _ _ ↦ fixes _
  have one : q = 1 := Subtype.ext (Prod.ext (RingEquiv.ext fixes) trivial)
  exact ⟨x * y, (inv_mul_eq_one.1 one).symm⟩

/-- A symmetry that carries evaluation at a point over `y ∈ X` to evaluation at a point over
`y' ∈ X`, up to scale, is the Hecke map of some `g ∈ G(ℚ)` with `g y' = y`. -/
theorem exists_eq_adelicHecke_toAdelicClosure {z z' : D.domain × ℂˣ}
    (multiple : IsScalarMultiple (k := k) ((evalForm z).compSMul p) (evalForm z')) :
    ∃ g, p = adelicHecke (D.toAdelicClosure g) ∧ g.1 • z'.1.1 = z.1 := by
  -- The symmetry fixes the constants. Hence it lies in `𝒜`, where points are separated.
  have constants (a : algebraicClosure ℚ ℂ) : p • a = a :=
    Subtype.ext (IsScalarMultiple.smul_const_eq (τ := .refl ℂ) multiple a)
  obtain ⟨x, rfl⟩ := p.mem_range_adelicHecke constants
  obtain ⟨g, rfl, moves⟩ := IsScalarMultiple.exists_eq_toAdelicClosure (x := x) multiple
  exact ⟨g, rfl, moves⟩

end Symmetry

open Symmetry

/-! ### Markings -/

variable (τ y y' p) in
/-- The symmetry `p` of level `M` is a marking of `(τ, y, y')`: up to scale, `(p F)(y') = τ (F(y))`
for all forms `F`. So the automorphism `τ` of `ℂ` carries the image of `y` in the projective model
`P` to that of `y'`, and the matrix of `p` records how it moves the level structures. -/
structure Symmetry.IsMarking : Prop where
  /-- The matrix is congruent to `1` modulo `M`, so `p` fixes the coordinates. -/
  level : p.adelicMatrix ∈ FiniteAdele.congruenceSubgroup _ M
  /-- For one `c ≠ 0`, every form `F` of degree `j` satisfies `τ (F(y, 1)) = c ^ j (p F)(y', 1)`. -/
  isScalarMultiple : IsScalarMultiple (k := k) ((evalForm (y', 1)).compSMul p)
    (τ.toRingHom.comp (evalForm (y, 1)))

namespace Symmetry.IsMarking

/-- The scales do not matter: a symmetry `p` of level `M` is a marking if `(p F)(z') = τ (F(z))` up
to scale, for any points `z`, `z'` of the cone. -/
theorem of_cone (level : p.adelicMatrix ∈ FiniteAdele.congruenceSubgroup _ M)
    {z z' : D.domain × ℂˣ}
    (h : IsScalarMultiple (k := k) ((evalForm z').compSMul p) (τ.toRingHom.comp (evalForm z))) :
    p.IsMarking τ z.1 z'.1 :=
  ⟨level, ((isScalarMultiple_evalForm z'.1 1 z'.2).compSMul p).trans
    (h.trans ((isScalarMultiple_evalForm z.1 z.2 1).map _))⟩

variable (hp : p.IsMarking τ y y')
include hp

/-- If `p` marks `(τ, y, y')` and `q` marks `(τ', y', y'')`, then `q p` marks `(τ' τ, y, y'')`. -/
theorem trans (hq : q.IsMarking τ' y' y'') : (q * p).IsMarking (τ' * τ) y y'' :=
  ⟨mul_mem hq.level hp.level,
    (hq.isScalarMultiple.compSMul p).trans (hp.isScalarMultiple.map τ'.toRingHom)⟩

/-- Let `p` mark `(τ, y, y')`. If `p` carries the forms `F i = f_i X` to the coordinates `θ_i X` of
a model `Q`, then the vectors `τ (f(y))` and `θ(y')` are proportional. -/
theorem proportional {Q : D.Model} [Q.IsPrincipal k N] {F : Q.κ → D.formRing k}
    {f : (Fin n → ℝ) → Q.κ → ℂ} (values : ∀ i, HasValues (F i) 1 (f · i))
    (image : ∀ i, p • F i = Q.coord i) : Proportional (τ ∘ f y) (Q.θ y') := by
  simpa [Function.comp_def, values _ _, image, hasValues_coord _ _] using
    (hp.isScalarMultiple.proportional fun i ↦ (values i).isHomogeneous).symm

/-- **Markings that start at a given point.** Let `p` be a marking of the automorphism `τ` of `ℂ` at
one pair of points, and `N` a positive multiple of the level `M`. For every point `z` of the domain
there are a point `z'` and an adelic Hecke map `x ≡ 1` modulo `N` such that `x p` is a marking of
`(τ, z, z')`. So modulo `N` one matrix describes the action of `τ` at all points. -/
theorem exists_isMarking_adelicHecke_mul [D.HasPrincipalModels k] (pos : 0 < N) (dvd : M ∣ N)
    (z : D.domain) : ∃ z', ∃ x ∈ D.adelicClosure.level N, (adelicHecke x * p).IsMarking τ z z' := by
  -- The map `χ = τ ∘ ev_z ∘ p⁻¹` fixes the constants, and its coordinates are conjugate to those of
  -- `z`. So it is a point of the tower.
  let χ := (τ.toRingHom.comp (evalForm (k := k) (z, 1))).compSMul p⁻¹
  have constants (a : algebraicClosure ℚ ℂ) : χ (algebraMap _ _ a) = a := by
    simp [χ, smul_algebraMap, ← hp.isScalarMultiple.smul_const_eq]
  have interior : ∃ J : P.Atlas k, χ (P.coord (J 0)) ≠ 0 := by
    simpa [χ, inv_smul_eq_iff.2 (coord_eq_iff.2 hp.level _).symm]
      using exists_chart_evalForm (P := P) (z, 1)
  obtain ⟨w, x, hx, eq : ∀ F, χ F = evalForm w (x • F)⟩ :=
    exists_eq_evalForm_smul constants interior pos
  have values (F : D.formRing k) : τ (evalForm (z, 1) F) = evalForm w (x • p • F) := by
    simpa [χ] using eq (p • F)
  exact ⟨w.1, x, hx, of_cone (z := (z, 1))
    (mul_mem (FiniteAdele.congruenceSubgroup_anti dvd hx) hp.level) (.of_forall_eq values)⟩

end Symmetry.IsMarking

end Model.IsPrincipal

end HermitianDatum
