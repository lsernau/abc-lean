import New.Period.Display.HodgePart
import New.Period.Display.Inner

/-!
# Points over the Witt vectors and their isogenies

This file describes points of a Shimura variety modulo `p` and isogenies between them by crystals,
as Dieudonné modules describe abelian varieties over `𝔽̄_p`. Let `p` be a large split prime of good
reduction and `W = W(𝔽̄_p)`. A *framed Witt point* `t` is a `W`-point of the integral model with a
level structure away from `p` and a basis of its isocrystal, in which the crystal is a *lattice*. A
*parallel transport* of `t` is another lift of `t` modulo a `(p - 2)`-th root of `p`, to the
integers of `ℂ_p`, with the basis carried along by the connection; by Grothendieck–Messing it is
determined by its Hodge filtration, which is that of a basis *adapted* to `t` (`IsAdapted`).

An *isogeny* from `t` to `t'` (`IsIsogenous`) is a *symmetry*, a Hecke map times a deck
transformation, that is integral at `p` on the compact factors, matches isocrystals and level
structures and carries the transport of `t` with
a given filtration, with its basis, to a transport of `t'`. Transports are needed as an isogeny
modulo `p` need not lift to `t` and `t'` themselves: at a supersingular point `X₀(p)` is `x y = p`,
solved by `x = y = √p` but not in `p W`.

Isogenies that lift at one filtration compose up to inertia (`IsIsogenous.exists_trans`).
`Display.Spreading`, `Crystalline.Isogeny`, `Display.FrobeniusIsogeny` and `Display.IsogenyClass`
use the file. In other folders the word has other senses: in `Crystalline.Main` an isogeny is any
symmetry that is integral at `p` on the compact factors (`isogenyGroup`), and in `Translates` and
`Denominator` it is the adelic matrix `L.w` of a toral lift, or a Hecke map (`IsSliceIsogeny`).
-/

open Matrix MinusculeChevalleyLattice ChevalleyLattice Chart.FrobeniusStructure IsLocalRing
open WittVector (isFrobeniusLift_frobenius)

noncomputable section

namespace HermitianDatum.CongruenceTower.DeRhamPrime

variable {n m : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} [T.GoodReduction v] (e : T.DeRhamPrime v m)
  {ψ ψ' : T.Symmetry}

/-- The group of pairs of a change of the level structure away from `p` and a change of frame, an
automorphism of the split Lie algebra over `W[1/p]`. It acts on framed Witt points and on points
modulo `p`. -/
abbrev StructureGroup : Type := T.primeToPHeckeGroup p × e.hodge.autGroup v.WittField

/-- A point of the integral model over `W`, with a frame of its isocrystal and a level structure
away from `p`. The model is an abelian variety over `W` with a basis of its rational crystalline
cohomology. -/
@[ext] structure FramedWittPoint where
  /-- The affine chart in which the point lies. -/
  c : e.Chart
  /-- The point and the frame of its isocrystal. -/
  y : Framed m c.ring v.Witt
  /-- The position of the crystal in that frame: `f` carries the standard lattice to the lattice of
  the crystal, and the standard filtration to its Hodge filtration modulo `p`. -/
  f : GL (Fin m) v.WittField
  /-- The level structure away from `p`. -/
  a : T.primeToPHeckeGroup p
  /-- The matrix `f` preserves the bracket: in the frame of `y` the fibre is the split Lie
  algebra. -/
  mem : f ∈ e.hodge.autGroup v.WittField
  /-- The matrix `f` gives the lattice and the filtration of `y`, as described above. -/
  isStandardIn : c.bundle.IsStandardIn y f

variable {e}

/-- The second component of `g`, the change of frame, as a matrix over `W[1/p]`. -/
@[simp] abbrev StructureGroup.frame (g : e.StructureGroup) : GL (Fin m) v.WittField := g.2

namespace FramedWittPoint

variable (t t' : e.FramedWittPoint) {t'' : e.FramedWittPoint} {w : Framed m t.c.ring v.ring}
  {w' : Framed m t'.c.ring v.ring} {f f' : GL (Fin m) v.WittField} {u : e.hodge.Flag ℂ}

/-- A pair `(γ, g)` multiplies the level structure by `γ`, and the frame and the lattice by `g`. -/
instance : MulAction e.StructureGroup e.FramedWittPoint where
  smul g t :=
    ⟨t.c, g.frame • t.y, g.frame * t.f, g.1 * t.a, mul_mem g.2.2 t.mem, t.isStandardIn.smul _⟩
  one_smul t := FramedWittPoint.ext rfl (heq_of_eq (one_smul _ t.y)) (one_mul t.f) (one_mul t.a)
  mul_smul g g' t :=
    FramedWittPoint.ext rfl (heq_of_eq (mul_smul g.frame g'.frame t.y))
      (mul_assoc ..) (mul_assoc ..)

/-- The reduction of `t` modulo `p`, a point of the chart with values in the residue field. -/
abbrev specialFibrePoint : t.c.ring →+* v.Residue := WittVector.constantCoeff.comp t.y.x

/-- The matrix `b` of the isocrystal of `t` in its frame: Frobenius acts as `b σ`, with `σ` the
Frobenius of `W[1/p]`. -/
def matrix : GL (Fin m) v.WittField := t.c.frobeniusStructure.isocrystal WittVector.frobenius t.y

/-- The lattice of the crystal in the isocrystal, spanned by the columns of `f`. -/
abbrev lattice : v.Lattice m := t.f

/-- **The basis `f` of the lattice of a point is a Hodge frame.** Let `b σ` be the Frobenius of the
isocrystal of `t` (`matrix`). In the basis `f = t.f` its matrix `f⁻¹ b σ(f)` is `k μ(p)`, for the
Hodge cocharacter `μ` and some `k ∈ G(W)`. Here `G` is the identity component of the automorphism
group of the split Lie algebra, and `G(W)` has its elements that are invertible over `W`. -/
theorem isHodgeFrame : e.hodge.IsHodgeFrame v t.matrix t.f := by
  obtain ⟨u, display⟩ := isDisplay_isocrystal isFrobeniusLift_frobenius t.isStandardIn
  refine ⟨t.mem, Subgroup.mem_inf.2 ⟨?_, ?_⟩⟩
  · -- Both `f⁻¹ b σ(f)` and `μ(p)` lie in `G`, which is the class stabiliser for `Λ = ⊥`.
    exact mul_mem (Chart.display_mem_identityComponent t.isStandardIn)
      (inv_mem cocharacter_mem_classStabilizer)
  · -- The matrix `f⁻¹ b σ(f) μ(p)⁻¹ = u` is invertible over `W`.
    exact v.mem_generalLinear_wittIntegers_iff.2 ⟨u, eq_mul_inv_of_mul_eq display.symm⟩

/-- The image of `t` under the Frobenius `b σ` of its isocrystal: `σ` is applied to the point, the
lattice `f` becomes `b σ(f)`, and the level structure is unchanged. -/
def frobenius : e.FramedWittPoint where
  c := t.c
  y := t.matrix • t.y.map WittVector.frobenius
  f := t.matrix * v.frobeniusGL t.f
  a := t.a
  mem := by
    -- It is `f` times the display `f⁻¹ b σ(f)`.
    simpa [mul_assoc] using! mul_mem t.mem
      (isocrystal_mem_autGroup isFrobeniusLift_frobenius t.isStandardIn)
  isStandardIn := (t.isStandardIn.map (RingHom.span_natCast_le_comap _)).smul _

/-- The point `w` is a *parallel transport* of `t`, for short a *transport*: it is congruent to `t`
modulo a `(p - 2)`-th root of `p` (`dividedPowerIdeal`), where the Taylor series of the connection
converge, and these series carry the frame of `t` to that of `w`. -/
abbrev IsParallelTransport (w : Framed m t.c.ring v.ring) : Prop :=
  t.c.bundle.IsParallelTransport (t.y.map v.ofWitt) w v.dividedPowerIdeal

/-- The complex frame `f` is *adapted* to `t` modulo `I`: it gives the lattice of `t` over the
integers of `ℂ_p`, and its Hodge filtration modulo `I`. By default `I` is `dividedPowerIdeal`; then
the filtrations of these frames are those of the transports of `t` (Grothendieck–Messing). -/
abbrev IsAdapted (f : GL (Fin m) ℂ) (I : Ideal v.ring := v.dividedPowerIdeal) : Prop :=
  t.c.bundle.IsStandardIn (t.y.map v.ofWitt) f I

/-- The symmetry `ψ` is an isogeny from `t` to `t'` that lifts at the filtration `u`:
it is integral at `p` on the compact factors (`isogenyGroup`),
the isocrystals have the same matrix, `ψ` matches the level structures, and it carries the parallel
transport of `t` with this Hodge filtration, with its frame, to a parallel transport of `t'`. The
model is a quasi-isogeny of abelian varieties modulo `p` that identifies their isocrystals, and a
filtration that lifts the Hodge filtrations of both. -/
structure IsIsogenous (ψ : T.Symmetry) (u : e.hodge.Flag ℂ) : Prop where
  /-- The symmetry is integral on the factors where `μ` vanishes. -/
  mem : ψ ∈ e.isogenyGroup
  /-- It matches the level structures. -/
  a_eq : t'.a = t.a * ψ.away p
  /-- The isocrystals are equal. -/
  matrix_eq : t'.matrix = t.matrix
  /-- It carries the deformation of `t` with the filtration `u` to a deformation of `t'`. -/
  lifts : ∃ w w', t.IsParallelTransport w ∧ t'.IsParallelTransport w' ∧ w.flag e.hodge = u ∧
    t.c.IsHeckeTranslate t'.c ψ w w'

/-! ### Frames and parallel transports -/

/-- A change of frame `g` replaces `b` by the `σ`-conjugate `g b σ(g)⁻¹`. -/
theorem matrix_smul (g : e.StructureGroup) :
    (g • t).matrix = g.frame * t.matrix * (v.frobeniusGL g.frame)⁻¹ :=
  isocrystal_smul isFrobeniusLift_frobenius

/-- The image under Frobenius has the same isocrystal. -/
theorem matrix_frobenius : t.frobenius.matrix = t.matrix := by
  change t.c.frobeniusStructure.isocrystal WittVector.frobenius
    (t.matrix • t.y.map WittVector.frobenius) = _
  rw [isocrystal_smul isFrobeniusLift_frobenius, ← map_isocrystal isFrobeniusLift_frobenius rfl]
  exact mul_inv_cancel_right ..

/-- Frobenius commutes with changes of level structure and frame. -/
theorem frobenius_smul (g : e.StructureGroup) : (g • t).frobenius = g • t.frobenius := by
  have point : (g • t).matrix • (g.frame • t.y).map WittVector.frobenius =
      g.frame • t.matrix • t.y.map WittVector.frobenius := by
    rw [matrix_smul, Framed.map_smul, mul_smul, inv_smul_smul, mul_smul]
  have frame : (g • t).matrix * v.frobeniusGL (g.frame * t.f) =
      g.frame * (t.matrix * v.frobeniusGL t.f) := by
    simp [matrix_smul, mul_assoc]
  exact FramedWittPoint.ext rfl (heq_of_eq point) frame rfl

theorem isAdapted : t.IsAdapted (v.toComplexGL t.f) :=
  t.isStandardIn.map v.ofWitt.span_natCast_le_comap

variable {t t'}

/-- Each Hodge frame of the lattice of `t` also gives its Hodge filtration modulo `p`. -/
theorem isStandardIn_of_isHodgeFrame (frame : e.hodge.IsHodgeFrame v t.matrix f)
    (lattice : t.lattice = f) : t.c.bundle.IsStandardIn t.y f :=
  -- The frame gives the lattice of the crystal, and Frobenius is a display in it.
  have same : f⁻¹ * t.f ∈ e.hodge.integralAutGroup v.Witt := mem_integralAutGroup_iff.2
    ⟨mul_mem (inv_mem frame.mem) t.mem, QuotientGroup.eq.1 lattice.symm⟩
  have integral : t.c.bundle.IsStandardIn t.y f ⊤ :=
    (t.isStandardIn.mono le_top).inv_mul_mem_iff.1 (by simpa using! same)
  isStandardIn_of_isDisplay isFrobeniusLift_frobenius integral frame.isDisplay

/-- If `t'` has the isocrystal and lattice of `t`, the frame `t.f` gives the lattice of `t'` and its
Hodge filtration modulo `p`. -/
theorem isStandardIn_of_eq (matrix : t'.matrix = t.matrix) (lattice : t'.lattice = t.lattice) :
    t'.c.bundle.IsStandardIn t'.y t.f :=
  isStandardIn_of_isHodgeFrame (matrix ▸ t.isHodgeFrame) lattice

/-- Frobenius takes the lattice of `f` to that of `b σ(f)`. -/
theorem lattice_frobenius (lattice : t.lattice = f) :
    t.frobenius.lattice = t.matrix * v.frobeniusGL f :=
  QuotientGroup.eq.2 <| by
    simpa [frobenius, mul_assoc] using!
      Subring.map_mem_generalLinear (QuotientGroup.eq.1 lattice) _ v.frobenius_mem_wittIntegers

/-- A change of frame `g` takes a frame `f` adapted to `t` to the frame `g f` adapted to `g t`. -/
theorem IsAdapted.smul {f I} (hf : t.IsAdapted f I) (g : e.StructureGroup) :
    (g • t).IsAdapted (v.toComplexGL g.frame * f) I := by
  simpa only [← Framed.map_smul] using! MinusculeChevalleyLattice.Chart.IsStandardIn.smul hf
    (v.toComplexGL g.frame)

namespace IsParallelTransport

/-- A change of frame takes a parallel transport of `t` to a parallel transport of `g t`. -/
theorem smul (moved : t.IsParallelTransport w) (g : e.StructureGroup) :
    (g • t).IsParallelTransport (v.toComplexGL g.frame • w) := by
  simpa only [← Framed.map_smul] using!
    FlatChart.IsParallelTransport.smul moved (g := v.toComplexGL g.frame)

/-- For each frame `f` adapted to `t`, some `f exp V`, with `V` in the range of divided powers,
gives the lattice and the Hodge filtration of a given parallel transport. -/
theorem exists_isStandardIn (moved : t.IsParallelTransport w) {f} (hf : t.IsAdapted f) :
    ∃ V, (∀ i, V i ∈ v.dividedPowerIdeal) ∧
      t.c.bundle.IsStandardIn w (f * (e.hodge.translation V).rationalize) ⊥ :=
  (hf.of_isParallelTransport moved).exists_mul_translation (IsAdicComplete.le_jacobson _)

/-- A frame that gives the lattice and the Hodge filtration of a transport is adapted to `t`. -/
theorem isAdapted (moved : t.IsParallelTransport w) {f} (exact : t.c.bundle.IsStandardIn w f ⊥) :
    t.IsAdapted f :=
  (exact.mono bot_le).of_isParallelTransport moved.symm

/-- A parallel transport is determined by its Hodge filtration (Grothendieck–Messing). -/
theorem eq_of_flag_eq (moved : t.IsParallelTransport w) {z} (again : t.IsParallelTransport z)
    (same : z.flag e.hodge = w.flag e.hodge) : z = w :=
  (t.isAdapted.of_isParallelTransport moved).eq_of_flag_eq (moved.of_left again) same

/-- A parallel transport of `t` has the same reduction to the residue field as `t`. -/
theorem specialFibrePoint_eq (moved : t.IsParallelTransport w) :
    t.specialFibrePoint = (residue v.ring).comp w.x := by
  have small : v.dividedPowerIdeal ≤ maximalIdeal v.ring := by
    rw [← ringJacobson_eq_maximalIdeal]
    exact IsAdicComplete.le_jacobson _
  refine RingHom.ext fun _ ↦ ?_
  exact ((Ideal.Quotient.eq.2 (small (moved.eqModIdeal _))).trans (v.residue_ofWitt _)).symm

end IsParallelTransport

/-! ### Isogenies -/

namespace IsIsogenous

variable (t) in
/-- The identity is an isogeny that lifts at the filtration of the frame of `t`. -/
theorem refl : t.IsIsogenous t 1 (v.toComplexGL t.f) :=
  have ⟨_, moved, exact⟩ := t.isAdapted.exists_isParallelTransport
  ⟨one_mem _, by simp, rfl, _, _, moved, moved, exact.flag_eq, .of_mem_inertiaGroup (one_mem _)⟩

variable (h : t.IsIsogenous t' ψ u)
include h

theorem symm : t'.IsIsogenous t ψ⁻¹ u :=
  have ⟨w, w', moved, moved', filtration, link⟩ := h.lifts
  ⟨inv_mem h.mem, by simp [h.a_eq], h.matrix_eq.symm, w', w, moved', moved,
    link.flag_eq.trans filtration, link.symm⟩

/-- An isogeny from `t` to `t'` is also one from `g t` to `g t'`. -/
theorem smul (g : e.StructureGroup) :
    (g • t).IsIsogenous (g • t') ψ (v.toComplexGL g.frame • u) where
  mem := h.mem
  a_eq := congr(g.1 * $h.a_eq).trans (mul_assoc ..).symm
  matrix_eq := by simp only [matrix_smul, h.matrix_eq]
  lifts :=
    have ⟨_, _, moved, moved', filtration, link⟩ := h.lifts
    ⟨_, _, moved.smul g, moved'.smul g, congrArg (v.toComplexGL g.frame • ·) filtration,
      link.smul _⟩

/-- An isogeny that lifts at a filtration carries each parallel transport of `t` with this
filtration to a parallel transport of `t'`, as there is only one. -/
theorem exists_isParallelTransport (moved : t.IsParallelTransport w) (hw : w.flag e.hodge = u) :
    ∃ w', t'.IsParallelTransport w' ∧ t.c.IsHeckeTranslate t'.c ψ w w' := by
  obtain ⟨z, w', hz, moved', rfl, link⟩ := h.lifts
  exact ⟨w', moved', hz.eq_of_flag_eq moved hw ▸ link⟩

/-- An isogeny that lifts at a filtration links the two transports with this filtration. -/
theorem isHeckeTranslate (moved : t.IsParallelTransport w) (moved' : t'.IsParallelTransport w')
    (hw : w.flag e.hodge = u)
    (same : w'.flag e.hodge = w.flag e.hodge) : t.c.IsHeckeTranslate t'.c ψ w w' := by
  obtain ⟨z', hz', link⟩ := h.exists_isParallelTransport moved hw
  rwa [hz'.eq_of_flag_eq moved' (same.trans link.flag_eq.symm)]

/-- **Isogenies that lift at one filtration compose up to inertia.** If `ψ` from `t` to `t'` and
`ψ'` from `t'` to `t''` lift at the same filtration, then so does `ψ ι ψ'` for some `ι` in the
inertia group. Indeed `t'` has only one deformation (`IsParallelTransport`) with this filtration,
and `ι` matches the two points of the tower above it. -/
theorem exists_trans (h' : t'.IsIsogenous t'' ψ' u) :
    ∃ ι ∈ T.inertiaGroup p, t.IsIsogenous t'' (ψ * ι * ψ') u := by
  obtain ⟨w, w', moved, moved', filtration, link⟩ := h.lifts
  obtain ⟨w'', moved'', link'⟩ :=
    h'.exists_isParallelTransport moved' (link.flag_eq.trans filtration)
  obtain ⟨ι, hι, composite⟩ := link.exists_trans link'
  have inertial : ι ∈ e.isogenyGroup :=
    integralGroup_le_isogenyGroup (deckGroup_le_integralGroup hι.1)
  exact ⟨ι, hι, {
    lifts := ⟨w, w'', moved, moved'', filtration, composite⟩
    matrix_eq := h'.matrix_eq.trans h.matrix_eq
    mem := mul_mem (mul_mem h.mem inertial) h'.mem
    a_eq := by simp [h.a_eq, h'.a_eq, hι.2, mul_assoc] }⟩

end IsIsogenous

end FramedWittPoint

end HermitianDatum.CongruenceTower.DeRhamPrime
