import Lib.Theta.LineBundle.Lefschetz

/-!
# Points of the theta line bundle

This file sets up multiplication, translation and division of points on the affine cone over an
abelian variety. The variety is the torus `ℝ^{2g} / ℤ^{2g}` with a period matrix `τ` indexed by a
set `ι` of `g` elements. It is embedded by the theta basis `U_i` of level four (`thetaBasis 4`):
theta functions of type `16 E` with characteristics `i / 4`, normalised so that their moduli are
periodic. A pair `(x, a) ∈ ℝ^{2g} × ℂ` stands for the point of the cone with coordinates
`exp (a) U_i(x)`. A tuple `P` of such points, indexed by a set `O`, is considered up to one common
scalar.

The pairs form a Heisenberg group, and the multiplications `(x, a) ↦ (t x, t² a)` are endomorphisms
of it. The *periods* are the pairs `(z, 2 π i m)` with `z` and `m` integral. By Lefschetz's
embedding theorem, two tuples give the same projective point if and only if they differ on the left
by periods and a common scalar (`proportional_bundleCoord_iff`). The *division points* of `P` are
the `(c P) / r` for periods `c`. They are labelled by classes of periods that depend on neither `τ`
nor `P` (`DivisionClass`). This is used in `Lib.Theta.Marking.BundlePoint` and
`Lib.MixedDomain.Theta.Coord`.
-/

open Complex Matrix Heisenberg
open scoped Real

noncomputable section

namespace SiegelSpace

/-! ### The Heisenberg group -/

/-- The Heisenberg group of the standard symplectic form `E` on `R^{2g}`, with the centre `A`: the
pairs `(x, a)` with the product `(x, a) (y, b) = (x + y, a + b + c E(x, y))`. -/
@[ext] structure HeisenbergGroup (ι R : Type) {A : Type} (c : A) where
  /-- The component `x` in `R^{2g}`. -/
  vector : ι ⊕ ι → R
  /-- The component `a` in the centre. -/
  central : A

namespace HeisenbergGroup

variable {ι R A : Type} [CommRing R] [CommRing A] [Algebra R A] {c : A}

@[simps -fullyApplied] instance : One (HeisenbergGroup ι R c) := ⟨⟨0, 0⟩⟩

@[simps -fullyApplied] instance : Inv (HeisenbergGroup ι R c) where
  inv P := ⟨-P.vector, -P.central⟩

variable [Fintype ι] [DecidableEq ι]

@[simps -fullyApplied] instance : Mul (HeisenbergGroup ι R c) where
  mul P Q := ⟨P.vector + Q.vector,
    P.central + Q.central + c * algebraMap R A (bilinForm (-J ι ℤ) P.vector Q.vector)⟩

instance : Group (HeisenbergGroup ι R c) := .ofLeftAxioms
  (fun _ _ _ => by ext <;> simp <;> ring)
  (fun _ => by ext <;> simp)
  (fun _ => by ext <;> simp [↓bilinForm_neg_J, Pi.neg_comp, dotProduct_comm])

end HeisenbergGroup

/-- A point `(x, a)`, in logarithmic form, of the affine cone over the torus `ℝ^{2g} / ℤ^{2g}`
embedded by theta functions of type `16 E`; off its vertex this cone is a line bundle minus the zero
section. The vector `x ∈ ℝ^{2g}` lifts a point of the torus, and the scalar `exp a` multiplies the
theta values at `x`. The product `η * P` is the translate of `P` by `η`, and `1` is the origin. -/
abbrev BundlePoint (ι : Type) : Type := HeisenbergGroup ι ℝ (16 * π * I)

/-- The integer coordinates `(z, m)` of a period `(z, 2 π i m)` of the cone. The constant `8` of
their group law comes from `16 π i = 2 π i · 8`. -/
abbrev BundlePeriod (ι : Type) : Type := HeisenbergGroup ι ℤ (8 : ℤ)

variable {ι O : Type} (r : ℕ) (s t : ℝ) (a : ℂ) (c k : O → BundlePeriod ι)
  (η P Q : O → BundlePoint ι)

/-! ### Scalars, multiples and periods -/

/-- The central element `(0, a)` in every entry of a tuple. It multiplies all coordinates by
`exp a`. -/
def commonScalar (_ : O) : BundlePoint ι := ⟨0, a⟩

variable [Fintype ι] [DecidableEq ι] (τ : SiegelSpace ι)

@[simp] theorem commonScalar_mul (o : O) (x : BundlePoint ι) :
    commonScalar a o * x = ⟨x.vector, a + x.central⟩ := by
  ext <;> simp [commonScalar]

/-- The multiples `(t x, t² a)` of the points `P o = (x, a)`. The square appears because
multiplication by an integer `t` pulls the theta line bundle back to its `t²`-th power. -/
def multiple : (O → BundlePoint ι) →* O → BundlePoint ι :=
  .mk' (fun P o => ⟨t • (P o).vector, t ^ 2 * (P o).central⟩) fun _ _ => by
    ext <;> simp <;> ring

@[simp] theorem multiple_one : multiple 1 P = P := by
  ext <;> simp [multiple]

@[simp] theorem multiple_multiple : multiple s (multiple t P) = multiple (s * t) P := by
  ext <;> simp [multiple, mul_pow, mul_assoc]

@[simp] theorem multiple_commonScalar :
    multiple t (commonScalar a : O → BundlePoint ι) = commonScalar (t ^ 2 * a) := by
  ext <;> simp [multiple, commonScalar]

/-- Multiplication by a natural number `n` multiplies the point of the torus by `n`. -/
theorem vector_multiple (n : ℕ) (o : O) : (multiple n P o).vector = n • (P o).vector :=
  Nat.cast_smul_eq_nsmul ..

/-- Multiplication by a natural number `n` raises the scalar `exp a` to the power `n²`. -/
theorem exp_central_multiple (n : ℕ) (o : O) :
    exp (multiple n P o).central = exp (P o).central ^ n ^ 2 := by
  simp [multiple, ← exp_nat_mul]

/-- The pairs `(z, 2 π i m)` for integers `c o = (z, m)`. They are the periods of the cone:
translation by them does not change the coordinates, as `ℤ^{2g}` is the lattice of the torus. -/
def period : (O → BundlePeriod ι) →* O → BundlePoint ι :=
  .mk' (fun c o => ⟨(↑) ∘ (c o).vector, (c o).central * (2 * π * I)⟩) fun _ _ => by
    ext <;> simp [bilinForm_intCast]
    ring

/-- The division point of the tuple `P` for the periods `c`, written `(c P) / r`: translate `P` by
`c` and take the multiple by `1 / r`. For `r > 0` its multiple by `r` has the same theta coordinates
as `P`. -/
abbrev divisionPoint : O → BundlePoint ι := multiple (r : ℝ)⁻¹ (period c * P)

/-! ### Coordinates -/

/-- The theta coordinates of level four of a tuple `P` of points of the cone. The entry at an index
`o` with `P o = (x, a)` and a characteristic `i` is `exp (a) U_i(x)`, for the member `U_i` of the
theta basis of level four. Below, `X` stands for them. -/
def bundleCoord (P : O → BundlePoint ι) (i : O × ThetaChar ι 4) : ℂ :=
  exp (P i.1).central * τ.thetaBasis 4 (P i.1).vector i.2

local notation "X" => bundleCoord τ

/-- The automorphism `σ` of `ℂ` carries the points `P o` over `τ` to the points `P' o` over `τ'`, up
to one common scalar: it maps the coordinates of level four of `P` to a nonzero multiple of those of
`P'`. -/
abbrev IsConjugateBundlePoint (σ : ℂ ≃+* ℂ) (τ τ' : SiegelSpace ι) (P P' : O → BundlePoint ι) :
    Prop :=
  Proportional (σ ∘ τ.bundleCoord P) (τ'.bundleCoord P')

/-- The coordinates of `P o = (x, a)` are proportional to the theta values at `x`. -/
theorem proportional_bundleCoord (o : O) :
    Proportional (τ.thetaBasis 4 (P o).vector) (X P ⟨o, ·⟩) :=
  ⟨exp (P o).central, exp_ne_zero _, rfl⟩

variable {τ P Q} in
/-- If `σ` carries the points `P o = (x, a)` to the points `Q o = (x', a')`, it maps the theta
values at `x` to a nonzero multiple of those at `x'`. -/
theorem IsConjugateBundlePoint.thetaBasis {σ τ'} (carries : IsConjugateBundlePoint σ τ τ' P Q) (o) :
    Proportional (σ ∘ τ.thetaBasis 4 (P o).vector) (τ'.thetaBasis 4 (Q o).vector) :=
  (((τ.proportional_bundleCoord P o).map σ).trans (carries.comp (o, ·))).trans
    (τ'.proportional_bundleCoord Q o).symm

/-- The group acts on the coordinates by twisted translations: the translate of `(x, a)` by `(y, b)`
has the coordinates `exp (b) exp (a) exp (16 π i E(y, x)) U_i(x + y)`. -/
theorem bundleCoord_mul (o i) : X (η * P) (o, i) =
    exp (η o).central * (exp (P o).central *
      twistedTranslation (4 ^ 2 • -J ι ℤ) (η o).vector (τ.thetaBasis 4 · i) (P o).vector) := by
  rw [twistedTranslation_apply, map_nsmul]
  simp [bundleCoord, exp_add, add_comm (η o).vector]
  ring_nf

@[simp] theorem bundleCoord_commonScalar_mul : X (commonScalar a * P) = exp a • X P := by
  ext
  simp [bundleCoord, exp_add, mul_assoc]

/-- The coordinates of the origin are the theta nulls. -/
theorem bundleCoord_one (i) : X (1 : O → _) i = τ.thetaNull 4 i.2 := by
  simp [bundleCoord, thetaBasis]

/-- The coordinates of level four of a point `P o` are not all zero. -/
theorem exists_bundleCoord_ne_zero (o : O) : ∃ i, X P (o, i) ≠ 0 :=
  Function.ne_iff.1 ((τ.proportional_bundleCoord P o).ne_zero (τ.thetaBasis_four_ne_zero _))

variable {η} in
/-- **Periodicity.** If `η o = (z, b)` with `z` integral, translation by `η` multiplies the
coordinates of level four of `P o` by `exp b`, as the twisted translation by `z` fixes theta
functions. -/
theorem bundleCoord_mul_of_mem_intVectors {o} (mem : (η o).vector ∈ intVectors _) (i) :
    X (η * P) (o, i) = exp (η o).central * X P (o, i) := by
  obtain ⟨z, eq : (↑) ∘ z = (η o).vector⟩ := mem
  rw [bundleCoord_mul, ← eq, bundleCoord,
    twistedTranslation_eq_self (thetaBasis_mem_thetaFunctions (by decide) i)]

/-- Translation by periods does not change the coordinates of level four. -/
@[simp] theorem bundleCoord_period_mul : X (period c * P) = X P := by
  ext ⟨o, i⟩
  rw [τ.bundleCoord_mul_of_mem_intVectors P ⟨_, rfl⟩]
  simp [period]

variable {τ P Q} in
/-- **Lefschetz's theorem on the cone.** Two tuples have proportional coordinates if and only if
they differ on the left by periods and a common scalar. The condition does not involve `τ`. -/
theorem proportional_bundleCoord_iff :
    Proportional (X P) (X Q) ↔ ∃ a c, Q = commonScalar a * period c * P := by
  constructor
  · -- Write `Q = η P`. The points of the torus differ by periods `z`, so all the scalars of `η`
    -- equal the factor `μ` between the coordinates.
    intro same
    obtain ⟨η, rfl⟩ := mul_right_surjective P Q
    have torus (o) : (η o).vector ∈ intVectors _ := by
      -- The identity of `ℂ` carries `P` to `η P`, so their theta values are proportional.
      simpa [proportional_thetaBasis_iff] using IsConjugateBundlePoint.thetaBasis (σ := 1) same o
    obtain ⟨μ, ne, eq⟩ := same
    have scale (o) : ∃ m : ℤ, (η o).central = log μ + m * (2 * π * I) := by
      obtain ⟨i, i_ne⟩ := τ.exists_bundleCoord_ne_zero P o
      rw [← exp_eq_exp_iff_exists_int, exp_log ne, ← mul_left_inj' i_ne,
        ← τ.bundleCoord_mul_of_mem_intVectors P (torus o)]
      exact congrFun eq (o, i)
    choose z torus using torus
    choose m scale using scale
    refine ⟨log μ, fun o => ⟨z o, m o⟩, congrArg (· * P) ?_⟩
    ext <;> simp [period, ← torus, scale]
  · rintro ⟨a, c, rfl⟩
    exact ⟨exp a, exp_ne_zero a, by simp [mul_assoc]⟩

/-! ### Classes of division points -/

variable (ι O) in
/-- The classes of the tuples of periods `c` that give the same division point `(c P) / r` in
projective space, for all tori and all tuples `P`. They label the division points of `P`, as
`(ℤ/r)^{2g}` labels the `r`-division points of a point of an abelian variety. -/
abbrev DivisionClass : Type := Quotient (α := O → BundlePeriod ι)
  { r c k := ∀ (τ : SiegelSpace ι) P,
      Proportional (τ.bundleCoord (divisionPoint r c P)) (τ.bundleCoord (divisionPoint r k P))
    iseqv :=
      ⟨fun _ _ _ => .rfl, fun h τ P => (h τ P).symm, fun h h' τ P => (h τ P).trans (h' τ P)⟩ }

variable {τ r c k P} in
/-- For any one torus and tuple `P`, two tuples of periods are in the same class if and only if
they give the same division point of `P`. -/
theorem DivisionClass.mk_eq_mk : (⟦c⟧ : DivisionClass ι O r) = ⟦k⟧ ↔
    Proportional (X (divisionPoint r c P)) (X (divisionPoint r k P)) := by
  refine ⟨fun eq => Quotient.exact eq τ P, fun same => Quotient.sound fun τ' P' => ?_⟩
  -- In Lefschetz's criterion `P / r` cancels on the right.
  simpa only [proportional_bundleCoord_iff, divisionPoint, map_mul, ← mul_assoc, mul_left_inj]
    using same

variable {r} in
/-- The `r`-division point of the tuple `P` with the label `a`: the point `(c P) / r` for a chosen
member `c` of the class. In projective space it does not depend on the choice. -/
def DivisionClass.divide (a : DivisionClass ι O r) (P : O → BundlePoint ι) : O → BundlePoint ι :=
  divisionPoint r a.out P

variable {r P} in
/-- The multiple by `r` of an `r`-division point of `P` has the coordinates of `P`. -/
theorem bundleCoord_multiple_divide [NeZero r] (a : DivisionClass ι O r) :
    X (multiple r (a.divide P)) = X P := by
  simp [DivisionClass.divide, NeZero.ne]

/-- The chosen member of the class of `c` gives the same division points as `c`. -/
theorem proportional_divisionPoint_out :
    Proportional (X (DivisionClass.divide (r := r) ⟦c⟧ P)) (X (divisionPoint r c P)) :=
  DivisionClass.mk_eq_mk.1 (Quotient.out_eq _)

end SiegelSpace
