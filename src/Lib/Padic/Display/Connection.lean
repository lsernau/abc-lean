import Lib.Padic.Ring.Polydisc
import Lib.Padic.Ring.EtaleChart
import Lib.Padic.Display.Basic

/-!
# Parallel transport as a Taylor series

The ring `R` has étale coordinates `t` and a flat connection on the trivial bundle of
rank `n`, given with its fundamental solution `Z`, a matrix of functions on the polydisc
`|X| ^ (p - 2) ≤ |p|` that transports the fibre at `t` to the fibre at `t + X` (`FlatChart`). A
*framed point* is a point `R → A` with a *frame*, an invertible matrix over `F = A ⊗ ℚ` that
trivialises the fibre. Let `A` be torsion free and complete for an ideal `J` with `p ∣ J ^ (p - 2)`.
Two framed points that are congruent modulo `J` are *parallel* if their frames differ by the value
of `Z`.

This is an equivalence relation (`IsParallelTransport.of_left`): it is so for power series over `ℚ`,
as `Z` solves a differential equation, so in the universal case, the ring of a polydisc. Transport
from the origin of a formal family gives its flat frame (`flatFrame`). An isomorphism of bundles is
*horizontal* if it keeps the flat frame of the Taylor expansion. It then commutes with all
transport (`IsHorizontal.exists_isParallelTransport`).
On Taylor's formula `Lib.Padic.Display.GrothendieckMessing` bases Newton's method.

Reference: Berthelot, Ogus, *Notes on Crystalline Cohomology*, 1978, 2.11, 4.8, §6; Bakker, Shankar,
Tsimerman, *Integral canonical models of exceptional Shimura varieties*, 2024, §3.1.1.
-/

open Matrix
open MvPowerSeries hiding map_injective

noncomputable section

-- `ℚ`-algebras are torsion free.
attribute [local instance] HasUniqueDiv.of_module_rat

/-- A solution of `∂ Z = Ω Z` times a constant matrix is a solution. -/
theorem Matrix.map_pderiv_mul_map_C {n σ F : Type} [Fintype n] [CommRing F] {s : σ}
    {Z Ω : Matrix n n (MvPowerSeries σ F)} (solves : Z.map (pderiv s) = Ω * Z) (c : Matrix n n F) :
    (Z * c.map C).map (pderiv s) = Ω * (Z * c.map C) := by
  have constant : (c.map C).map (pderiv s) = 0 := Matrix.ext fun _ _ ↦ pderiv_C
  rw [Derivation.matrix_map_mul, solves, constant, mul_zero, add_zero, mul_assoc]

/-- A framed point: a point of `R` with values in `A`, and an invertible matrix over `F = A ⊗ ℚ`
that identifies the fibre of the trivial bundle of rank `n` with `Fⁿ`. The fibre `Aⁿ` thus becomes a
lattice in `Fⁿ`, like the de Rham cohomology of a variety inside a fixed isocrystal. -/
@[ext]
structure Framed (n : ℕ) (R A : Type) {F : Type} [CommRing R] [CommRing A]
    [CommRing F] [Algebra A F]
    [Algebra ℚ F] [IsRationalization A F] where
  /-- The point of `Spec R` with values in `A`. -/
  x : R →+* A
  /-- The frame: the isomorphism from the fibre at the point, tensored with `ℚ`, to `Fⁿ`. -/
  h : GL (Fin n) F

variable {n dim p : ℕ} {R R' A F B E B' E' : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing F] [Algebra A F] [Algebra ℚ F] [IsRationalization A F]
  [CommRing B] [CommRing E] [Algebra B E] [Algebra ℚ E] [IsRationalization B E]
  [CommRing B'] [CommRing E'] [Algebra B' E'] [Algebra ℚ E'] [IsRationalization B' E']

namespace Framed

variable (y : Framed n R A) (g : GL (Fin n) F) (f : A →+* B)

/-- The base change of a framed point along a ring homomorphism `f : A → B`. -/
@[simps]
def map : Framed n R B := ⟨f.comp y.x, y.h.map f.rationalize⟩

/-- Invertible matrices over `F` act on framed points by changing the frame and fixing the point. -/
instance : MulAction (GL (Fin n) F) (Framed n R A) where
  smul g y := ⟨y.x, g * y.h⟩
  one_smul y := Framed.ext rfl (one_mul y.h)
  mul_smul g g' y := Framed.ext rfl (mul_assoc g g' y.h)

@[simp] theorem smul_x : (g • y).x = y.x := rfl

@[simp] theorem smul_h : (g • y).h = g * y.h := rfl

@[simp] theorem smul_mk (x : R →+* A) (h : GL (Fin n) F) : g • mk x h = mk x (g * h) := rfl

@[simp] theorem map_map (f' : B →+* B') : (y.map f).map f' = y.map (f'.comp f) :=
  Framed.ext rfl (by simp)

@[simp] theorem map_id : y.map (.id A) = y := Framed.ext rfl (by simp)

@[simp] theorem map_smul : (g • y).map f = g.map f.rationalize • y.map f := Framed.ext rfl (by simp)

/-- Base change of framed points along an injective map is injective. -/
theorem map_injective {f : A →+* B} (injective : Function.Injective f) :
    Function.Injective fun y : Framed n R A ↦ y.map f := fun _ _ eq ↦
  Framed.ext (RingHom.ext fun r ↦ injective congr(($eq).x r))
    (GeneralLinearGroup.map_injective (f.rationalize_injective injective) congr(($eq).h))

end Framed

/-! ### Flat connections -/

open polydiscRing

local notation "𝓤" => polydiscRing p (Fin dim) R
local notation "𝔪" => vars p (Fin dim) R
local notation "o" => RingHom.comp C constantCoeff

namespace EtaleChart

variable (a : EtaleChart dim R)

variable (p) in
/-- The Taylor expansion `f ↦ f(t + X)` in the coordinates `t`, as a function on the polydisc. -/
def expansion : R →+* 𝓤 := (algebraMap _ 𝓤).comp (a.taylor (.id R))

@[simp] theorem expansion_coord (i) :
    a.expansion p (a.coord i) = algebraMap R 𝓤 (a.coord i) + var p R i := by
  simp [expansion, var]

/-- The matrix `Z` of functions on the polydisc is the fundamental solution of the connection
`d - ω`. -/
structure IsFundamental (ω : Fin dim → Matrix (Fin n) (Fin n) R) (Z : GL (Fin n) 𝓤) : Prop where
  /-- `Z ≡ 1 + ∑ X s • ω s` modulo `(X) ^ 2`. -/
  sub_sum_mem (k l) : (Z.1 - 1) k l - ∑ s, var p R s * algebraMap R 𝓤 (ω s k l) ∈ 𝔪 ^ 2
  /-- `∂ Z = ω(t + X) Z`. -/
  solves (i k l) : pderiv i (Z.1 k l).1 = (((ω i).map (a.expansion p) * Z.1) k l).1

end EtaleChart

variable (n dim p R) in
/-- A ring `R` with étale coordinates and a flat connection `d - ω` on the trivial bundle of rank
`n`, so that the horizontal sections are the solutions of `v' = ω v`. It is given with its
fundamental solution, an analogue of Grothendieck's stratifications. The model is a vector bundle
with an integrable connection on a small affine open part of a smooth scheme. -/
structure FlatChart extends EtaleChart dim R where
  /-- The connection form `ω` evaluated on the `i`-th partial derivative. -/
  form : Fin dim → Matrix (Fin n) (Fin n) R
  /-- The matrix of parallel transport from `t` to `t + X`. -/
  fundamental : GL (Fin n) 𝓤
  isFundamental : toEtaleChart.IsFundamental form fundamental

namespace FlatChart

variable (a : FlatChart n dim p R) (a' : FlatChart n dim p R') {ψ : A →+* B} {J : Ideal A}
  {J' : Ideal B}

/-- The frame of a point `z` over the `ℚ`-algebra `F` is *flat* for the derivation `d`: its vectors,
the columns of `z.h⁻¹`, solve `d v = ω v` for the connection form `ω` pulled back along `z`. -/
def IsFlat (d : F → F) (z : Framed n R F) : Prop :=
  z.h⁻¹.1.map d = (∑ i, d (z.x (a.coord i)) • (a.form i).map z.x) * z.h⁻¹.1

/-- A ring map `τ` that turns `δ` into `d` takes frames that are flat for `δ` to frames that are
flat for `d`. -/
theorem IsFlat.map {a : FlatChart n dim p R} {δ d} {z : Framed n R F} (h : a.IsFlat δ z)
    {τ : F →+* E} (comm : ∀ x, d (τ x) = τ (δ x)) : a.IsFlat d (z.map τ) :=
  Matrix.ext fun i j ↦ by
    simpa [← map_inv, comm, Matrix.mul_apply, Matrix.sum_apply, -coe_units_inv] using
      congr(τ ($h i j))

/-! ### Parallel frames -/

variable {a a'} {y y' y'' : Framed n R A} {g : GL (Fin n) F}

variable (a y y') in
/-- The framed points `y` and `y'` are *parallel* modulo `J`, by default modulo `p`: a point `u` of
the polydisc with coordinates in `J` takes `t` and `t + X` to their points, and the frame of `y'` is
`y.h u(Z)⁻¹` for the fundamental solution `Z`. We also say that `y'` is a *parallel transport* of
`y`. This is the isomorphism between the fibres at congruent points that makes a flat bundle a
crystal. -/
def IsParallelTransport (J : Ideal A := .span {(p : A)}) : Prop :=
  ∃ u : 𝓤 →+* A, 𝔪 ≤ J.comap u ∧ u.comp (algebraMap R 𝓤) = y.x ∧
    y' = ⟨u.comp (a.expansion p), y.h * (a.fundamental.map u).rationalize⁻¹⟩

namespace IsParallelTransport

variable (h : a.IsParallelTransport y y' J)
include h

/-- Framed points that are parallel modulo `J` have congruent points modulo `J`. -/
theorem eqModIdeal : RingHom.EqModIdeal J y.x y'.x := by
  obtain ⟨u, le, start, rfl⟩ := h
  intro r
  -- The series `r(t + X)` has constant term `r(t)`, and `u` takes `(X)` into `J`.
  have taylor : a.expansion p r - algebraMap R 𝓤 r ∈ 𝔪 := by
    simpa [EtaleChart.expansion] using algebraMap_sub_mem (a.taylor (.id R) r)
  simpa [← start] using le taylor

/-- Parallel points stay parallel when both frames are multiplied by the same matrix. -/
theorem smul : a.IsParallelTransport (g • y) (g • y') J :=
  h.imp fun _ ⟨le, start, stop⟩ ↦ ⟨le, start, by simp [stop, mul_assoc]⟩

/-- Base change by `ψ` takes parallel points to points that are parallel modulo any ideal that
contains the increments of the coordinates. -/
theorem map_of_sub_mem (mem : ∀ i, ψ (y'.x (a.coord i) - y.x (a.coord i)) ∈ J') :
    a.IsParallelTransport (y.map ψ) (y'.map ψ) J' := by
  obtain ⟨u, -, start, rfl⟩ := h
  -- The point `ψ ∘ u` of the polydisc joins the images.
  have le : 𝔪 ≤ J'.comap (ψ.comp u) := vars_le_comap_iff.2 (by simpa [← start] using mem)
  exact ⟨ψ.comp u, le, congr(ψ.comp $start), Framed.ext rfl (by simp [GeneralLinearGroup.map_comp])⟩

/-- Base change by `ψ` takes points that are parallel modulo `J` to points that are parallel modulo
any ideal that contains `ψ(J)`. -/
theorem map_of_le (le : J ≤ J'.comap ψ) : a.IsParallelTransport (y.map ψ) (y'.map ψ) J' :=
  h.map_of_sub_mem fun _ ↦ le (h.eqModIdeal _)

/-- **Only the increments matter.** Parallel points are parallel modulo any ideal that contains the
increments of the coordinates. -/
theorem of_sub_mem {I : Ideal A} (mem : ∀ i, y'.x (a.coord i) - y.x (a.coord i) ∈ I) :
    a.IsParallelTransport y y' I := by
  simpa using h.map_of_sub_mem (ψ := .id A) mem

/-- Points that are parallel modulo `J` are parallel modulo every larger ideal. -/
theorem mono {J' : Ideal A} (le : J ≤ J') : a.IsParallelTransport y y' J' :=
  h.of_sub_mem fun _ ↦ le (h.eqModIdeal _)

omit h in
/-- Being parallel modulo `p` is preserved by base change. -/
theorem map (h : a.IsParallelTransport y y') (ψ : A →+* B) :
    a.IsParallelTransport (y.map ψ) (y'.map ψ) :=
  h.map_of_le ψ.span_natCast_le_comap

/-- Let `A` be torsion free and separated for `J`. A parallel transport modulo `J` is determined by
its coordinates, even among the transports modulo any ideal `I`. -/
theorem unique [IsAddTorsionFree A] [IsHausdorff J A] {I} (h' : a.IsParallelTransport y y'' I)
    (coords : ∀ i, y''.x (a.coord i) = y'.x (a.coord i) := by exact fun _ ↦ rfl) : y'' = y' := by
  -- The two points of the polydisc agree on the constants and on the variables.
  obtain ⟨u, le, start, rfl⟩ := h
  obtain ⟨u', -, start', rfl⟩ := h'
  have consts (r) : u' (algebraMap R 𝓤 r) = u (algebraMap R 𝓤 r) :=
    congr($(start'.trans start.symm) r)
  rw [ringHom_ext le consts (by simpa [consts] using coords)]

/-- **Taylor's formula.** Frames that are parallel modulo `J` differ by an integral matrix `T`. It
is `1` modulo `J`, and `1 + ∑ ε s • ω s` modulo `J ^ 2` for the increments `ε` of the
coordinates. -/
theorem exists_sub_sum_mem : ∃ T : GL (Fin n) A, T.rationalize = y'.h⁻¹ * y.h ∧
    ∀ i j, (T.1 - 1) i j ∈ J ∧
      (T.1 - 1 - ∑ s, (y'.x (a.coord s) - y.x (a.coord s)) • (a.form s).map y.x) i j ∈ J ^ 2 := by
  obtain ⟨u, le, start, rfl⟩ := h
  -- Apply `u` to `Z ≡ 1 + ∑ X s • ω s`: it takes `X s` to `ε s`, and `(X) ^ k` into `J ^ k`.
  have taylor := a.isFundamental.sub_sum_mem
  refine ⟨a.fundamental.map u, by simp, fun i j ↦ ⟨?_, ?_⟩⟩
  · simpa [Matrix.one_apply, apply_ite u] using le (mem_vars_of_sub_sum_mem (taylor i j))
  · simpa [← start, Matrix.sum_apply, Matrix.one_apply, apply_ite u] using
      Ideal.map_mem_pow le (taylor i j)

/-- A map that kills `J` does not see a parallel transport modulo `J`. -/
theorem map_eq_of_le_ker (le : J ≤ RingHom.ker ψ) : y'.map ψ = y.map ψ := by
  -- The image is a transport modulo `0`, so the points agree and the matrix `T` is `1`.
  have still : a.IsParallelTransport (y.map ψ) (y'.map ψ) ⊥ := h.map_of_le le
  obtain ⟨T, T_eq, law⟩ := still.exists_sub_sum_mem
  obtain rfl : T = 1 := Units.ext (sub_eq_zero.1 (Matrix.ext fun i j ↦ (law i j).1))
  exact Framed.ext (RingHom.ext fun r ↦ sub_eq_zero.1 (still.eqModIdeal r))
    (inv_mul_eq_one.1 (T_eq.symm.trans (map_one _)))

/-- A parallel transport that does not change the coordinates is trivial, being one modulo `0`. -/
theorem eq_of_coord_eq (coords : ∀ i, y'.x (a.coord i) = y.x (a.coord i)) : y' = y := by
  simpa using (h.of_sub_mem (by simp [coords])).map_eq_of_le_ker (ψ := .id A) bot_le

end IsParallelTransport

variable (a y y') in
/-- The matrix `g` for which `g • y'` is parallel to `y` modulo `J`. It exists and is unique if the
points are congruent and Taylor series converge on `J`; otherwise the value is arbitrary. -/
def transport (J : Ideal A := .span {(p : A)}) : GL (Fin n) F :=
  Classical.epsilon fun g ↦ a.IsParallelTransport y (g • y') J

section

variable [IsAddTorsionFree A] [IsAdicComplete J A] [ConvergentDividedPowers p J]

variable (a y) in
/-- A frame can be transported by any increments in `J`. -/
theorem exists_isParallelTransport_add {ε : Fin dim → A} (mem : ∀ s, ε s ∈ J) :
    ∃ y', a.IsParallelTransport y y' J ∧ ∀ s, y'.x (a.coord s) = y.x (a.coord s) + ε s := by
  obtain ⟨u, le, start, vars⟩ := exists_eval p y.x mem
  exact ⟨_, ⟨u, le, start, rfl⟩, by simp [← start, vars]⟩

variable (a) in
/-- A frame can be transported to every congruent point. -/
theorem exists_isParallelTransport {x} (congr : RingHom.EqModIdeal J y.x x) :
    ∃ h, a.IsParallelTransport y ⟨x, h⟩ J := by
  obtain ⟨y', moved, coords⟩ := a.exists_isParallelTransport_add y fun s ↦ congr (a.coord s)
  obtain rfl : y'.x = x :=
    a.eq_of_eqModIdeal (congr.symm.trans moved.eqModIdeal) (by simp [coords])
  exact ⟨_, moved⟩

/-- Every framed point is parallel to itself. -/
theorem IsParallelTransport.refl : a.IsParallelTransport y y J := by
  obtain ⟨h, moved⟩ := a.exists_isParallelTransport (J := J) (.refl y.x)
  rwa [moved.eq_of_coord_eq fun _ ↦ rfl] at moved

variable (a) in
theorem isParallelTransport_transport (congr : RingHom.EqModIdeal J y.x y'.x) :
    a.IsParallelTransport y (a.transport y y' J • y') J := by
  obtain ⟨h, parallel⟩ := a.exists_isParallelTransport congr
  rw [← inv_mul_cancel_right h y'.h] at parallel
  exact Classical.epsilon_spec (p := fun g ↦ a.IsParallelTransport y (g • y') J) ⟨_, parallel⟩

theorem IsParallelTransport.transport_eq (h : a.IsParallelTransport y (g • y') J) :
    a.transport y y' J = g :=
  mul_right_cancel congr($(h.unique (a.isParallelTransport_transport (y' := y') h.eqModIdeal)).h)

/-- Congruent points are parallel if they become so after an injective base change. -/
theorem IsParallelTransport.of_map [IsAddTorsionFree B] [IsHausdorff J' B]
    (injective : Function.Injective ψ)
    (congr : RingHom.EqModIdeal J y.x y'.x) (h : a.IsParallelTransport (y.map ψ) (y'.map ψ) J') :
    a.IsParallelTransport y y' J := by
  have moved := a.isParallelTransport_transport congr
  rwa [Framed.map_injective injective (h.unique (moved.map_of_le J.le_comap_map))] at moved

end

/-! ### Formal families -/

variable [Fact p.Prime]

section

variable {σ τ : Type} [Fintype σ] [Fintype τ] (z : Framed n R (MvPowerSeries σ F))

variable (a) in
/-- The flat frame of a formal family: transport from the origin. Two families have the same flat
frame if and only if the connections have the same matrices in their frames. -/
def flatFrame : GL (Fin n) (MvPowerSeries σ F) := a.transport (z.map o) z (idealOfVars σ F)

theorem isParallelTransport_flatFrame :
    a.IsParallelTransport (z.map o) (a.flatFrame z • z) (idealOfVars σ F) :=
  a.isParallelTransport_transport fun r ↦ by simp

theorem flatFrame_smul (g) : a.flatFrame (g • z) = g.map o * a.flatFrame z * g⁻¹ :=
  IsParallelTransport.transport_eq
    (by simpa [mul_smul] using (isParallelTransport_flatFrame z).smul (g := g.map o))

omit [IsRationalization B E] in
/-- **A transport from the origin is the flat frame.** Let `ρ` take `y'` to a formal family and `y`
to its origin. Then it takes a transport from `y` to `y'`, modulo any ideal, to the flat frame. -/
theorem IsParallelTransport.flatFrame_map {I} (h : a.IsParallelTransport y (g • y') I)
    {ρ : A →+* MvPowerSeries τ E}
    (origin : (y'.map ρ).map o = y.map ρ) : a.flatFrame (y'.map ρ) = g.map ρ.rationalize := by
  have flat := a.isParallelTransport_flatFrame (y'.map ρ)
  rw [origin] at flat
  have same : (g • y').map ρ = a.flatFrame (y'.map ρ) • y'.map ρ :=
    flat.unique (h.map_of_le I.le_comap_map)
  simpa using congr(($same).h).symm

/-- A substitution that keeps the origin carries flat frames to flat frames. -/
theorem map_flatFrame {ψ : _ →+* MvPowerSeries τ E}
    (origin : ∀ f, ψ (C f.constantCoeff) = C (ψ f).constantCoeff) :
    (a.flatFrame z).map ψ = a.flatFrame (z.map ψ) := by
  have comm : ψ.comp o = (o).comp ψ := RingHom.ext origin
  simp [(isParallelTransport_flatFrame z).flatFrame_map (ρ := ψ) (by simp [comm])]

/-- The flat frame of a family over `A⟦X⟧`, a matrix over `(A ⊗ ℚ)⟦X⟧`, commutes with base
change. -/
theorem map_flatFrame_map (j : A →+* B) {z : Framed n R (MvPowerSeries σ A)} :
    (a.flatFrame (z.map (map (algebraMap A F)))).map (map j.rationalize) =
      a.flatFrame ((z.map (map j)).map (map (algebraMap B E))) := by
  have square : (map (σ := σ) j.rationalize).comp (map (algebraMap A F)) =
      (MvPowerSeries.map (algebraMap B E)).comp (map j) := by
    ext
    simp
  rw [map_flatFrame _ (by simp), Framed.map_map, Framed.map_map, square]

@[simp] theorem map_constantCoeff_flatFrame : (a.flatFrame z).map constantCoeff = 1 := by
  have origin : (a.flatFrame z • z).map constantCoeff = (z.map o).map constantCoeff :=
    (isParallelTransport_flatFrame z).map_eq_of_le_ker le_rfl
  simpa [← RingHom.comp_assoc] using congr(($origin).h)

variable {z}

omit [Fact p.Prime] [Fintype σ] in
/-- **The differential equation of transport.** If a framed point `z` over `F⟦X⟧` is parallel to one
that does not depend on `X`, then its frame is flat for the partial derivatives. -/
theorem IsParallelTransport.isFlat {I} [IsAdicComplete I (MvPowerSeries σ F)] {y : Framed n R F}
    (h : a.IsParallelTransport (y.map C) z I) (s) : a.IsFlat (pderiv s) z := by
  -- The point `u` extends to a substitution `e` in all power series, so obeys the chain rule.
  obtain ⟨u, le, start, stop⟩ := h
  have mem : ∀ i, u (var p R i) ∈ I := vars_le_comap_iff.1 le
  obtain ⟨e, ⟨e_C, e_X⟩, -⟩ :=
    existsUnique_eval (C.comp (y.x.rationalize : Rationalization R →+* F)) mem
  replace e_C (b) : e (C b) = C (y.x.rationalize b) := congr($e_C b)
  have extension : u = e.comp (𝓤).val :=
    .symm <| ringHom_ext le (by simpa [e_C] using RingHom.congr_fun start.symm) (by simp [e_X])
  have chain (f) : pderiv s (e f) = ∑ i, pderiv s (e (X i)) * e (pderiv i f) :=
    derivation_map_eq_sum_pderiv e (by simpa [e_X]) _ (by simp [e_C]) f
  -- Apply it to the entries of `Z`, which solves `∂ Z = ω(t + X) Z`; `u` takes `t + X` to `z.x`.
  set Z := a.fundamental.1
  have coord (i) : pderiv s (z.x (a.coord i)) = pderiv s (e (X i)) := by
    simp [stop, extension, e_C]
  have solves (i j k) : e (pderiv i (Z j k).1) = ((a.form i).map z.x * Z.map u) j k := by
    simp [Z, stop, extension, a.isFundamental.solves, Matrix.mul_apply]
  have frame : (Z.map u).map (pderiv s) =
      (∑ i, pderiv s (z.x (a.coord i)) • (a.form i).map z.x) * Z.map u := by
    ext j k : 1
    simpa [extension, coord, solves, Finset.sum_mul, Matrix.sum_apply] using chain (Z j k).1
  -- The inverse frame is `u(Z)` times a constant matrix.
  have inverse : z.h⁻¹.1 = Z.map u * y.h⁻¹.1.map C := by simp [Z, stop, ← map_inv, -coe_units_inv]
  rw [IsFlat, inverse]
  exact map_pderiv_mul_map_C frame _

/-- Conversely, a frame that is flat for the partial derivatives is the transport of its value at
the origin, so `flatFrame` does not change it. -/
theorem flatFrame_eq_one (flat : ∀ s, a.IsFlat (pderiv s) z) : a.flatFrame z = 1 := by
  -- The frame `Y h` is flat too, so `h⁻¹` and `h⁻¹ Y⁻¹` solve one equation. By Leibniz' rule `Y⁻¹`
  -- is constant, and it is `1` at the origin.
  unfold IsFlat at flat
  set Y := a.flatFrame z
  have constant (s) : Y⁻¹.1.map (pderiv s) = 0 := by
    have moved : a.IsParallelTransport ((z.map constantCoeff).map C) (Y • z) (idealOfVars σ F) := by
      simpa using a.isParallelTransport_flatFrame z
    simpa [IsFlat, Derivation.matrix_map_mul, flat, mul_assoc, -coe_units_inv] using moved.isFlat s
  have origin : Y⁻¹ = (Y⁻¹.map constantCoeff).map C := GeneralLinearGroup.ext fun i j ↦
    pderiv.ext (fun s ↦ congr($(constant s) i j).trans pderiv_C.symm) rfl
  simpa [Y] using origin

/-- The cocycle rule over a `ℚ`-algebra `F` that is complete for an ideal `I`: if parallel transport
modulo `I` takes `y` to `y'` and `y` to `y''`, then it takes `y'` to `y''`. -/
private theorem IsParallelTransport.of_left_of_algebraRat {I} [IsAdicComplete I F]
    {y y' y'' : Framed n R F}
    (h : a.IsParallelTransport y y' I) (h' : a.IsParallelTransport y y'' I) :
    a.IsParallelTransport y' y'' I := by
  -- Transport `y` to the Taylor expansion `z` at `y'`, modulo the series with constant term in `I`.
  let J : Ideal (MvPowerSeries (Fin dim) F) := I.comap constantCoeff
  obtain ⟨k, moved⟩ : ∃ k, a.IsParallelTransport (y.map C) ⟨a.taylor y'.x, k⟩ J :=
    a.exists_isParallelTransport fun r ↦ by simpa [J] using h.eqModIdeal r
  set z : Framed n R _ := ⟨a.taylor y'.x, k⟩
  -- Each value of `z` is a transport of `y`, so it is determined by its coordinates.
  have substitute {e} (e_C : e.comp C = .id F) : a.IsParallelTransport y (z.map e) (J.map e) := by
    simpa [e_C] using moved.map_of_le (ψ := e) J.le_comap_map
  have origin : z.map constantCoeff = y' := h.unique (substitute constantCoeff_comp_C) (by simp [z])
  -- The frame of `z` is flat, so `z` is parallel to its origin `y'`.
  have flat : a.flatFrame z = 1 := flatFrame_eq_one moved.isFlat
  have moved' : a.IsParallelTransport (y'.map C) z (idealOfVars _ F) := by
    simpa [← origin, flat] using a.isParallelTransport_flatFrame z
  -- By Taylor's theorem a substitution `e` takes `z` to `y''`.
  obtain ⟨e, e_C, e_X, stop : e.comp z.x = y''.x⟩ :=
    a.exists_comp_taylor_eq (j := .id F) (h.eqModIdeal.symm.trans h'.eqModIdeal)
  have value : z.map e = y'' := h'.unique (substitute e_C) (by simp [stop])
  simpa [e_C, value] using moved'.map_of_le (idealOfVars_le_iff.2 e_X)

end

/-! ### The cocycle rule -/

namespace IsParallelTransport

variable [IsAddTorsionFree A] [IsAdicComplete J A] [ConvergentDividedPowers p J]
  (h : a.IsParallelTransport y y' J)
include h

/-- **The cocycle rule.** Let `A` be torsion free and complete for `J`, with `p ∣ J ^ (p - 2)`. If
parallel transport modulo `J` takes `y` to `y'` and `y` to `y''`, then it takes `y'` to `y''`. -/
theorem of_left (h' : a.IsParallelTransport y y'' J) : a.IsParallelTransport y' y'' J := by
  -- Take the polydisc over `A` in two sets of variables, and its point `w` at the increments `ε`
  -- from `y` to `y'`, `y''`.
  let σ := Fin dim ⊕ Fin dim
  let I := vars p σ A
  let ε (y' : Framed n R A) (i) := y'.x (a.coord i) - y.x (a.coord i)
  have mem : ∀ s : σ, s.elim (ε y') (ε y'') ∈ J :=
    Sum.rec (h.eqModIdeal <| a.coord ·) (h'.eqModIdeal <| a.coord ·)
  obtain ⟨w, le, w_const, w_var⟩ := exists_eval p (.id A) mem
  -- The points `y'` and `y''` are the values of the transports of `y` by either set `e` of
  -- variables.
  let y₀ := y.map (algebraMap A (polydiscRing p σ A))
  have lift (e : Fin dim → σ) {y'} (h : a.IsParallelTransport y y' J)
      (eq : ∀ i, w (var p A (e i)) = ε y' i) : ∃ z, a.IsParallelTransport y₀ z I ∧
        z.map w = y' := by
    obtain ⟨z, moved, coords⟩ :=
      a.exists_isParallelTransport_add y₀ (J := I) fun i ↦ Ideal.mem_span_range_self (x := e i)
    have value : a.IsParallelTransport y (z.map w) J := by
      simpa [y₀, w_const] using moved.map_of_le le
    exact ⟨z, moved, h.unique value
      (by simp [y₀, coords, eq, ε, ← w.comp_apply (algebraMap A _), w_const])⟩
  obtain ⟨z, moved, rfl⟩ := lift .inl h fun _ ↦ w_var _
  obtain ⟨z', moved', rfl⟩ := lift .inr h' fun _ ↦ w_var _
  -- These transports are parallel, since this is so for their power series over `A ⊗ ℚ`.
  have formal : I ≤ (idealOfVars σ _).comap (polydiscRing p σ A).val.toRingHom :=
    vars_le_comap_iff.2 (by simp)
  have across : a.IsParallelTransport z z' I :=
    .of_map Subtype.val_injective (moved.eqModIdeal.symm.trans moved'.eqModIdeal)
      ((moved.map_of_le formal).of_left_of_algebraRat (moved'.map_of_le formal))
  exact across.map_of_le le

theorem symm : a.IsParallelTransport y' y J := h.of_left refl

theorem trans (h' : a.IsParallelTransport y' y'' J) :
    a.IsParallelTransport y y'' J := h.symm.of_left h'

end IsParallelTransport

section

variable {σ : Type} [Fintype σ]

local notation "ι" => MvPowerSeries.map (σ := σ) (algebraMap A F)

omit [IsRationalization A F] in
/-- **Parallel transport modulo `p` keeps the flat frame.** Two framed points over `A⟦X⟧` that are
parallel modulo `p` have the same flat frame over `F⟦X⟧`, for every `ℚ`-algebra `F` over the
`p`-adic ring `A`; here `ι` is the map `A⟦X⟧ → F⟦X⟧`. -/
theorem IsParallelTransport.flatFrame_eq [IsPadicRing p A] {z z' : Framed n R (MvPowerSeries σ A)}
    (parallel : a.IsParallelTransport z z') : a.flatFrame (z'.map ι) = a.flatFrame (z.map ι) := by
  -- Restrict to the disc `|X| ≤ |p|` by `r : X ↦ p X`. There a series is constant modulo `p`, so
  -- `z` has a transport `G` modulo `p` from the origin. By the cocycle rule `z'` has the same.
  let r := rescale (σ := σ) fun _ ↦ (p : A)
  have constant : RingHom.EqModIdeal (.span {↑p}) o r :=
    eqModIdeal_comp_constantCoeff (RingHom.ext (by simp [r, rescale_eq_subst, subst_C])) <| by
      simp [r, rescale_eq_subst, subst_X (.smul_X _), Ideal.mem_span_singleton, smul_eq_C_mul]
  obtain ⟨G, moved⟩ : ∃ G : GL (Fin n) (Rationalization (MvPowerSeries σ A)),
      a.IsParallelTransport (z.map o) (G • z.map r) :=
        ⟨_, a.isParallelTransport_transport (constant <| z.x ·)⟩
  have moved' : a.IsParallelTransport (z'.map o) (G • z'.map r) :=
    ((parallel.map o).of_left moved).trans (parallel.map r).smul
  -- Over `F` the substitution `X ↦ X / p` undoes `r`, so it takes `G` to both flat frames.
  let ρ := (rescale fun _ ↦ (IsUnit.natCast p).unit⁻¹.1).comp ι
  have undo : ρ.comp r = ι := by
    ext
    simp [ρ, r, Finsupp.prod, ← mul_assoc, ← Finset.prod_mul_distrib, ← mul_pow]
  have origin : (o).comp ι = ρ.comp o := RingHom.ext (by simp [ρ, rescale_eq_subst, subst_C])
  have flat {z : Framed n R _} (moved : a.IsParallelTransport (z.map o) (G • z.map r)) :
      a.flatFrame (z.map ι) = G.map ρ.rationalize := by
    simpa [undo] using moved.flatFrame_map (ρ := ρ) (by simp [undo, origin])
  rw [flat moved, flat moved']

end

/-! ### Horizontal maps -/

variable {S : Type} [CommRing S] {f : R →+* S} {η : Framed n R' S}

local notation "κ" => MvPowerSeries.map (σ := Fin dim) (algebraMap S (Rationalization S))

variable (a a' f η) in
/-- Let `S` be a ring with maps `f` and `η.x` from the charts `a` and `a'`. The matrix `η.h` is an
isomorphism between the two pulled back bundles. It is *horizontal* if it respects the connections:
the Taylor expansion of `a` extends to a Taylor expansion `τ` of `S`, along which the two bundles,
identified by `η.h`, have the same flat frame over `S ⊗ ℚ`. Examples are the gauge matrix on a Hecke
correspondence and the matrix of Frobenius. -/
def IsHorizontal : Prop := ∃ τ : S →+* MvPowerSeries (Fin dim) S,
  (∀ b, constantCoeff (τ b) = b) ∧ τ.comp f = a.taylor f ∧
    a'.flatFrame ((η.map τ).map κ) = a.flatFrame ((Framed.map ⟨f, 1⟩ τ).map κ)

/-- **Horizontal maps commute with parallel transport.** Let `y'` be parallel to `y`, and `ℓ` a
point of `S` above `y`. Then there is a point `ℓ'` above `y'` such that the images in the second
chart, with the frames carried over by `η.h`, are parallel. -/
theorem IsHorizontal.exists_isParallelTransport [IsAddTorsionFree A] [IsAdicComplete J A]
    [ConvergentDividedPowers p J] (h : a.IsHorizontal a' f η)
    (parallel : a.IsParallelTransport y y' J) {ℓ : S →+* A} (below : ℓ.comp f = y.x) :
    ∃ ℓ' : S →+* A, ℓ'.comp f = y'.x ∧ a'.IsParallelTransport (y.h • η.map ℓ)
      (y'.h • η.map ℓ') J := by
  -- Read `τ` as an expansion `T` on the polydisc over `S`, with constants `c` and series `ρ`. Let
  -- `G` be the transport from `t` to `t + X` in the first bundle.
  obtain ⟨τ, origin, restriction, same⟩ := h
  let c := algebraMap S (polydiscRing p (Fin dim) S)
  let T := (algebraMap _ (polydiscRing p (Fin dim) S)).comp τ
  let ρ := (polydiscRing p (Fin dim) S).val.toRingHom
  have near : RingHom.EqModIdeal (vars p _ S) c T := fun b ↦ by
    simpa [origin] using! algebraMap_sub_mem (τ b)
  let z : Framed n R S := ⟨f, 1⟩
  obtain ⟨G, moved⟩ :
      ∃ G : GL (Fin n) _, a.IsParallelTransport (z.map c) (G • z.map T) (vars p _ S) :=
    ⟨_, a.isParallelTransport_transport (y := z.map c) (y' := z.map T) (near <| f ·)⟩
  -- Its series is the flat frame of both bundles, so `G` is the transport in the second one too.
  have start : (o).comp (ρ.comp T) = ρ.comp c := RingHom.ext fun b ↦ by
    simp [ρ, T, c, origin, MvPowerSeries.algebraMap_apply]
  have flat : a'.flatFrame (η.map (ρ.comp T)) = G.map ρ.rationalize := by
    rw [← moved.flatFrame_map (by simp [start])]
    simpa using! same
  have moved' : a'.IsParallelTransport (η.map c) (G • η.map T) (vars p _ S) :=
    .of_map (ψ := ρ) Subtype.val_injective (near <| η.x ·)
      (by simpa [start, flat] using a'.isParallelTransport_flatFrame (η.map (ρ.comp T)))
  -- Let `w` be the point of the polydisc over `ℓ` that takes the variables to the increments of the
  -- coordinates. There `T` gives a point `ℓ'`, and `G` a transport `g`.
  obtain ⟨w, le, w_const : w.comp c = ℓ, w_var⟩ :=
    exists_eval p ℓ fun i ↦ parallel.eqModIdeal (a.coord i)
  let ℓ' := w.comp T
  let g : GL (Fin n) F := G.map w.rationalize
  have source : a.IsParallelTransport y ⟨ℓ'.comp f, y.h * g⟩ J := by
    simpa [z, Framed.map, ← RingHom.comp_assoc, w_const, below] using
      (moved.map_of_le le).smul (g := y.h)
  have target : a'.IsParallelTransport (y.h • η.map ℓ) ((y.h * g) • η.map ℓ') J := by
    simpa [mul_smul, w_const] using (moved'.map_of_le le).smul (g := y.h)
  -- The end point in the first chart has the coordinates of `y'`, so it is `y'`.
  have coords (i) : T (f (a.coord i)) = c (f (a.coord i)) + var p S i := by
    simp [T, c, var, ← τ.comp_apply f, restriction]
  obtain rfl : ⟨ℓ'.comp f, y.h * g⟩ = y' :=
    parallel.unique source (by simp [ℓ', coords, w_var, ← below, ← w_const])
  exact ⟨ℓ', rfl, target⟩

/-- **The differential criterion.** Let the partial derivatives of `a` extend to commuting
derivations `δ` of a `ℚ`-algebra `F ⊇ S`, and let the Taylor coefficients `δ ^ α b / α!` of the
elements of `S` lie in `S`. The matrix `η.h` identifies the bundles of `a` and `a'`, pulled back to
`S` along `f` and `η.x`. It is horizontal if one frame `g` over `F` is flat for both connections. -/
theorem isHorizontal_of_isFlat {j : S →+* F} (injective : Function.Injective j) [Algebra B F]
    {δ : Fin dim → Derivation B F F} (comm : Derivation.IsCommuting δ)
    (dual : ∀ k l, δ k (j (f (a.coord l))) = if k = l then 1 else 0)
    (integral : ∀ b α, (Derivation.taylor δ (.id B F) (j b)).coeff α ∈ j.range) {g : GL (Fin n) F}
    (flat : ∀ i, a.IsFlat (δ i) (g • .map ⟨f, 1⟩ j))
    (flat' : ∀ i, a'.IsFlat (δ i) (g • η.map j)) : a.IsHorizontal a' f η := by
  -- The Taylor series `T` along `δ` restrict to a Taylor expansion `τ` of `S`.
  let T := (comm.taylorHom (.id B F)).toRingHom
  obtain ⟨τ, series : ∀ b, map j (τ b) = T (j b)⟩ :=
    RingHom.exists_comp_eq_of_forall_mem_range (MvPowerSeries.map_injective injective) (T.comp j)
      fun b ↦ (Classical.skolem.1 (integral b)).imp fun _ ↦ MvPowerSeries.ext
  have origin (b) : constantCoeff (τ b) = b :=
    injective (by simpa [T, Derivation.constantCoeff_taylor] using congr(constantCoeff $(series b)))
  have restriction : τ.comp f = a.taylor f := by
    rw [← RingHom.cancel_left (MvPowerSeries.map_injective injective), a.map_comp_taylor,
      ← a.taylorHom_comp comm dual]
    exact RingHom.ext (series <| f ·)
  -- In both bundles the frame `T(g)` is flat, so transport from the origin is `T(g)(0)⁻¹ T(g)`.
  have derivative : ∀ i x, pderiv i (T x) = T (δ i x) := comm.pderiv_taylor _
  have frame {R : Type} [CommRing R] {a : FlatChart n dim p R} {z : Framed n R S}
      (flat : ∀ i, a.IsFlat (δ i) (g • z.map j)) :
      (a.flatFrame ((z.map τ).map κ)).map (map j.rationalize) = ((g.map T).map o)⁻¹ * g.map T := by
    have one := flatFrame_eq_one fun i ↦ (flat i).map (derivative i)
    rw [map_flatFrame_map]
    simpa [flatFrame_smul, mul_inv_eq_one, eq_inv_mul_iff_mul_eq,
      show (map j).comp τ = T.comp j from RingHom.ext series] using one
  exact ⟨τ, origin, restriction, GeneralLinearGroup.map_injective
    (MvPowerSeries.map_injective (j.rationalize_injective injective))
    ((frame flat').trans (frame flat).symm)⟩

end FlatChart


