import New.Period.Crystalline.Isogeny
import New.Period.Display.FrobeniusIsogeny

/-!
# Points modulo `p` and their isogeny classes

This file defines points modulo `p` of a Shimura variety, for the construction of CM lifts. The
model is an abelian variety over `𝔽̄_p` with a level structure away from `p` and a basis of its
rational Dieudonné module. Let `p` be a large split prime of good reduction, `W = W(𝔽̄_p)`, `G` the
adjoint group and `μ` the Hodge cocharacter. A point modulo `p` (`PointModP`) is a `W`-point of the
integral model with such data, up to the isogenies that preserve the crystal. In the basis Frobenius
is `b σ`, and the crystal is the lattice of a *Hodge frame*, an automorphism `h` of the Lie algebra
over `W[1/p]` with `h⁻¹ b σ(h) ∈ G(W) μ(p)`. Pairs `g` of a change of level structure and a change
of basis act on the points.

The point `P` is isogenous to `Q` if an isogeny between them lifts at a filtration near that of `Q`
(`IsIsogenousNear`). The lattices of Hodge frames form the affine Deligne–Lusztig set `X_μ(b)`. Each
is the lattice of a point `Q` to which `P` is isogenous (`PointModP.exists_isIsogenous`), and of
only one (`IsIsogenous.eq_of_lattice_eq`): `Q` is isogenous to the image of `P` under Frobenius, at
a filtration that depends only on the lattice, and this second isogeny determines `Q`. The model,
for Shimura varieties of Hodge type, is the map from `X_μ(b)` to the special fibre in Kisin, Mod p
points on Shimura varieties of abelian type, 2017, Prop 1.4.4; here isogenies are defined by their
lifts, with no abelian varieties.

Each filtration near the Hodge filtration of a point is that of a lift `y` in the hermitian
domain (`exists_hasLift`, used in `ToralLift.RationalLift`). The `g` whose change of level
structure lies in `T.K` act freely (`eq_of_smul_eq`), and up to them a point that is fixed by
Frobenius followed by a given such `g` is determined by a chart and a tuple in `𝔽_p`, in the proof
its projective coordinates (`exists_coloring_smul_eq`). So such points that a second change `η` also
fixes lie in finitely many orbits of the centraliser of `g` and `η` (`exists_lt_smul_eq_commute`,
used in `ToralLift.CommonTorus`).
-/

open Matrix FiniteAdele MinusculeChevalleyLattice Chart.FrobeniusStructure IsLocalRing
open WittVector (isFrobeniusLift_frobenius)

noncomputable section

namespace HermitianDatum.CongruenceTower.DeRhamPrime

variable {n m : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} [T.GoodReduction v] {e : T.DeRhamPrime v m}

/-- An isogeny `ψ` composes with every isogeny `ψ'` that keeps the lattice of its target: some
`ψ κ`, with `κ` integral at `p`, lifts where `ψ` does. -/
theorem FramedWittPoint.IsIsogenous.exists_trans_of_lattice_eq {t t' t'' : e.FramedWittPoint}
    {ψ ψ' g g'} (h : t.IsIsogenous t' ψ g) (h' : t'.IsIsogenous t'' ψ' g')
    (lattice : t''.lattice = t'.lattice) :
    ∃ κ ∈ T.integralGroup p, t.IsIsogenous t'' (ψ * κ) g := by
  -- The isogeny `ψ'` lifts at the filtrations of all moves, and it is integral.
  obtain ⟨w', -, moved', -, rfl, -⟩ := h.symm.lifts
  obtain ⟨ι, hι, composite⟩ := h.exists_trans (h'.of_lattice_eq lattice moved')
  exact ⟨ι * ψ', mul_mem (deckGroup_le_integralGroup hι.1) (h'.mem_integralGroup lattice),
    by rwa [← mul_assoc]⟩

/-- Two framed Witt points are equivalent if they are isogenous and have the same lattice. -/
instance : Setoid e.FramedWittPoint where
  r t t' := (∃ ψ u, t.IsIsogenous t' ψ u) ∧ t'.lattice = t.lattice
  iseqv :=
    { refl t := ⟨⟨1, _, .refl t⟩, rfl⟩
      symm := fun ⟨⟨_, _, h⟩, eq⟩ ↦ ⟨⟨_, _, h.symm⟩, eq.symm⟩
      trans := fun ⟨⟨_, _, h⟩, eq⟩ ⟨⟨_, _, h'⟩, eq'⟩ ↦
        ⟨⟨_, _, (h.exists_trans_of_lattice_eq h' eq').choose_spec.2⟩, eq'.trans eq⟩ }

namespace FramedWittPoint

variable {t t' s s' : e.FramedWittPoint} {N : ℕ}

/-- Equivalent points with level structures in `T.K` are isogenous by a deck transformation of the
tower. -/
theorem exists_mem_deckGroup (same : t ≈ t') (level : t.a.1 ∈ T.K) (level' : t'.a.1 ∈ T.K) :
    ∃ ψ ∈ T.deckGroup, ∃ u, t.IsIsogenous t' ψ u := by
  obtain ⟨⟨ψ, u, h⟩, lattice⟩ := same
  -- The isogeny has the lowest level away from `p`, and at `p`.
  have away : (ψ.away p).1 ∈ T.K := by
    rwa [← mul_mem_cancel_left level, ← Subgroup.coe_mul, ← h.a_eq]
  exact ⟨ψ, mem_deckGroup_of_mem_integralGroup (h.mem_integralGroup lattice) away, u, h⟩

/-! ### Isogenies that lift near the target -/

namespace IsIsogenousNear

variable (t) in
theorem refl : t.IsIsogenousNear t := ⟨1, _, isAdapted_pow t.isStandardIn, .refl t⟩

/-- Both points may be replaced by equivalent points. -/
theorem of_equiv : t.IsIsogenousNear t' → t ≈ s → t' ≈ s' → s.IsIsogenousNear s' := by
  rintro ⟨ψ, f, near, isogeny⟩ ⟨⟨_, _, first⟩, lattice⟩ ⟨⟨_, _, last⟩, lattice'⟩
  -- Go from `t` through `t'` to `s'`, then back from `s'` through `t` to `s`, always at `f`.
  obtain ⟨κ, -, target : t.IsIsogenous s' (ψ * κ) f⟩ :=
    isogeny.exists_trans_of_lattice_eq last lattice'
  obtain ⟨_, -, source : s'.IsIsogenous s _ f⟩ :=
    target.symm.exists_trans_of_lattice_eq first lattice
  -- The frame of `t'` is standard for `s'` too, and `f` is near it.
  have standard : s'.c.bundle.IsStandardIn s'.y t'.f := isStandardIn_of_eq last.matrix_eq lattice'
  have close : f⁻¹ * v.toComplexGL t'.f ∈ e.hodge.parahoric _ :=
    (isAdapted_pow t'.isStandardIn).inv_mul_mem_iff.2 near
  exact ⟨_, f, (isAdapted_pow standard).inv_mul_mem_iff.1 close, source.symm⟩

variable (h : t.IsIsogenousNear t')
include h

/-- **Uniqueness.** Two points with one lattice to which `t` is isogenous are equivalent: both are
isogenous to the image of `t` under Frobenius, at one filtration on a line from their lattice. -/
theorem equiv (h' : t.IsIsogenousNear s) (lattice : s.lattice = t'.lattice) : t' ≈ s := by
  obtain ⟨Λ⟩ := h.nonempty_line
  obtain ⟨_, first⟩ := h.exists_isIsogenous_frobenius Λ t'.isStandardIn
  obtain ⟨_, second⟩ := h'.exists_isIsogenous_frobenius Λ
    (isStandardIn_of_eq (h'.matrix_eq.trans h.matrix_eq.symm) lattice)
  obtain ⟨_, -, quotient⟩ := first.symm.exists_trans second
  exact ⟨⟨_, _, quotient⟩, lattice⟩

/-- Let `t` be isogenous to `t'`, and let each of the two lattices contain `p ^ N` times the other.
Then some isogeny between them has denominator at most `p ^ N` at `p`. -/
theorem exists_isIntegralUpToPow (within : (t'.f⁻¹ * t.f).IsIntegralUpToPow p N v.Witt) :
    ∃ ψ u, t.IsIsogenous t' ψ u ∧ (ψ.component p).IsIntegralUpToPow p N ℤ_[p] := by
  -- By existence, an isogeny with this bound leads to a point `t₁` with the frame of `t'`. By
  -- uniqueness an isogeny joins `t₁` to `t'`, which adds an integral factor `κ`.
  obtain ⟨t₁, frame, near, ψ, _, isogeny, bounded⟩ :=
    exists_isIsogenousNear (h.matrix_eq ▸ t'.isHodgeFrame) within
  have lattice : t'.lattice = t₁.lattice := congr(↑$frame.symm)
  obtain ⟨⟨_, _, same⟩, -⟩ := near.equiv h lattice
  obtain ⟨κ, hκ, composite⟩ := isogeny.exists_trans_of_lattice_eq same lattice
  exact ⟨_, _, composite, by simpa using bounded.mul (κ.isIntegralUpToPow_of_mem_integralGroup hκ)⟩

end IsIsogenousNear

end FramedWittPoint

variable (e) in
/-- Points modulo `p` of the tower with a frame of the isocrystal: framed Witt points up to
isogenies between points with the same lattice. The model is an abelian variety over the residue
field with a level structure away from `p` and a basis of its rational Dieudonné module. -/
abbrev PointModP : Type := Quotient (α := e.FramedWittPoint) inferInstance

namespace PointModP

open FramedWittPoint

variable {P Q Q' : e.PointModP} {t t' : e.FramedWittPoint} {g : e.StructureGroup}
  {h : GL (Fin m) v.WittField} {ξ : T.Point ℂ} {a : T.primeToPHeckeGroup p}

instance : MulAction e.StructureGroup e.PointModP where
  smul g := Quotient.map (g • ·) fun _ _ ⟨⟨ψ, _, h⟩, eq⟩ ↦ ⟨⟨ψ, _, h.smul g⟩, congr(g.frame • $eq)⟩
  one_smul P := P.inductionOn fun t ↦ congrArg (Quotient.mk _) (one_smul _ t)
  mul_smul g g' P := P.inductionOn fun t ↦ congrArg (Quotient.mk _) (mul_smul g g' t)

/-- The matrix `b` of the isocrystal `b σ` of any representative. -/
def matrix : e.PointModP → GL (Fin m) v.WittField :=
  Quotient.lift (·.matrix) fun _ _ ⟨⟨_, _, h⟩, _⟩ ↦ h.matrix_eq.symm

/-- The lattice of the crystal of any representative. -/
def lattice : e.PointModP → v.Lattice m :=
  Quotient.lift (·.lattice) fun _ _ same ↦ same.2.symm

/-- The image under the Frobenius `b σ`. It is well defined on classes: if `t` is isogenous to
`t'`, then `t'` is isogenous to the image of `t`, and so the image of `t` to that of `t'`
(`IsIsogenousNear.frobenius`, used twice). -/
def frobenius : e.PointModP → e.PointModP := Quotient.map (·.frobenius) fun t _ same ↦
  have h := (IsIsogenousNear.refl t).of_equiv (Setoid.refl t) same
  have ⟨ψ, _, _, isogeny⟩ := h.frobenius.1.frobenius.1
  ⟨⟨ψ, _, isogeny⟩, by rw [lattice_frobenius same.2, lattice_frobenius rfl, h.matrix_eq]⟩

/-- A change of frame `g` replaces `b` by `g b σ(g)⁻¹`. -/
theorem matrix_smul : (g • P).matrix = g.frame * P.matrix * (v.frobeniusGL g.frame)⁻¹ :=
  P.inductionOn (·.matrix_smul g)

theorem lattice_smul : (g • P).lattice = g.frame • P.lattice := P.inductionOn fun _ ↦ rfl

theorem frobenius_smul : (g • P).frobenius = g • P.frobenius :=
  P.inductionOn fun t ↦ congrArg (Quotient.mk _) (t.frobenius_smul g)

theorem matrix_frobenius : P.frobenius.matrix = P.matrix := P.inductionOn (·.matrix_frobenius)

/-- Frobenius takes the lattice of `h` to that of `b σ(h)`. -/
theorem lattice_frobenius : P.lattice = h → P.frobenius.lattice = P.matrix * v.frobeniusGL h :=
  P.inductionOn fun _ ↦ FramedWittPoint.lattice_frobenius

/-! ### Lifts -/

variable (P ξ a) in
/-- The complex point `ξ` of the tower *lifts* `P` with the level structure `a` and the Hodge
filtration `F`: some framed Witt point `t` in the class `P` has this level structure, and `ξ` lies
over a deformation `w` of `t` with this filtration, a parallel transport of `t`
(`IsParallelTransport`). -/
def HasLift (F : e.hodge.Flag ℂ) : Prop :=
  ∃ t w, ⟦t⟧ = P ∧ t.a = a ∧ t.IsParallelTransport w ∧ w.flag e.hodge = F ∧
    ξ.IsAbove w.x

/-- **Translates of lifts are lifts.** Let `ξ` lift `P`, and let the symmetry `ψ`, a Hecke map times
a deck map, be integral at `p`. Then `ξ ψ` lifts `P` with the translated level structure and the
same Hodge filtration. -/
theorem HasLift.translate {F} (lift : P.HasLift ξ a F) {ψ} (hψ : ψ ∈ T.integralGroup p) :
    P.HasLift (ξ.translate ψ) (a * ψ.away p) F := by
  obtain ⟨t, w, rfl, rfl, moved, rfl, values⟩ := lift
  -- The translate `ξ ψ` has integral values `x` on a chart `c`, so `ψ` carries `w` to `x`.
  obtain ⟨c, x : c.ring →+* v.ring, target : (ξ.translate ψ).IsAbove x⟩ :=
    Chart.exists_isAbove_translate_of_mem v.valuation_natCast_lt_one values ψ
  have joins : TranslatesTo ψ w.x x :=
    translatesTo_of_isAbove v.ring.subtype_injective values target
  -- As `t` and `w` have one reduction, `ψ` carries `t` to a point `t'` of `c` with the same
  -- crystal.
  have reduced : TranslatesTo ψ t.specialFibrePoint ((residue v.ring).comp x) :=
    moved.specialFibrePoint_eq ▸ joins.comp _
  obtain ⟨z, -, value, matrix_eq, standard⟩ :=
    Chart.exists_isValue_of_translatesTo hψ reduced t.isStandardIn
  let t' : e.FramedWittPoint := ⟨c, z, t.f, t.a * ψ.away p, t.mem, standard⟩
  -- It carries the move `w` to a move `w'` of `t'`, whose point must be `x`.
  obtain ⟨w', value', moved' : t'.IsParallelTransport w'⟩ :=
    (value.map v.ofWitt).exists_isParallelTransport moved
  obtain ⟨w₁, value₁, point : w₁.x = x⟩ := Chart.exists_isValue_overlap hψ joins
  obtain rfl : w' = w₁ := Chart.eq_of_isValue_overlap hψ value' value₁
  have link : t.c.IsHeckeTranslate c ψ w w' := value'.isHeckeTranslate
  have isogeny : t.IsIsogenous t' ψ (w.flag e.hodge) :=
    ⟨integralGroup_le_isogenyGroup hψ, rfl, matrix_eq, w, w', moved, moved', rfl, link⟩
  exact ⟨t', w', Quotient.sound ⟨⟨_, _, isogeny.symm⟩, rfl⟩, rfl, moved', link.flag_eq,
    point ▸ target⟩

/-- A change `g` of level structure and frame takes lifts of `P` to lifts of `g P`. -/
theorem HasLift.smul {F} (lift : P.HasLift ξ a F) (g : e.StructureGroup) :
    (g • P).HasLift ξ (g.1 * a) (v.toComplexGL g.frame • F) := by
  obtain ⟨t, w, rfl, rfl, moved, rfl, values⟩ := lift
  exact ⟨g • t, _, rfl, rfl, moved.smul g, rfl, values⟩

/-- **Filtrations near the Hodge filtration lift to the domain.** Let `f` be a basis of the lattice
of `t` over the integers of `ℂ_p` whose filtration is congruent to the Hodge filtration of `t`
modulo a `(p - 2)`-th root of `p` (`IsAdapted`). Then a point `y` of the domain lifts the class of
`t` with the filtration of `f` and a level structure that is `1` modulo the level of the tower. -/
theorem exists_hasLift {f} (near : t.IsAdapted f) :
    ∃ y a, a.1 ∈ T.K ∧ HasLift ⟦t⟧ (.ofCone (y, 1)) a f := by
  -- A parallel transport `w` of `t` has this filtration (Grothendieck–Messing). Let `χ` give the
  -- level structure up to the lowest level, and let `ξ` lie over `w`. Then `ξ χ` is a point `y` of
  -- the domain up to a deck transformation `κ`.
  obtain ⟨w, moved : t.IsParallelTransport w, standard : t.c.bundle.IsStandardIn w f ⊥⟩ :=
    near.exists_isParallelTransport
  obtain ⟨χ, hχ, level : (t.a * χ.away p).1 ∈ T.K⟩ :=
    e.exists_mul_away_mem_K t.a
  obtain ⟨ξ, values⟩ := t.c.exists_point_isAbove (v.ring.subtype.comp w.x)
  have const (a : T.baseRing v) : ξ.translate χ (algebraMap _ _ a) ∈ v.ring := by
    simp [χ.smul_baseRing, ← t.c.apply_const values]
  obtain ⟨y, κ, deck : κ ∈ T.deckGroup,
      multiple : ((ξ.translate χ).translate κ).IsMultiple (.ofCone (y, 1))⟩ :=
    e.exists_isMultiple_ofCone const
  -- So the integral symmetries `χ` and then `κ` translate the lift `ξ` to `y`.
  have lift : HasLift ⟦t⟧ ξ t.a f := ⟨t, w, rfl, rfl, moved, standard.flag_eq, values⟩
  obtain ⟨t', w', same, a_eq, moved', filtration, target⟩ :=
    (lift.translate hχ).translate (deckGroup_le_integralGroup deck)
  have lowest : (t.a * χ.away p * κ.away p).1 ∈ T.K :=
    mul_mem level (deckGroup_le_integralAwayGroup (p := p) deck)
  exact ⟨y, _, lowest, t', w', same, a_eq, moved', filtration, target.multiple multiple⟩

/-! ### The lowest level -/

variable (P) in
/-- Every point has a representative with a level structure in `T.K`. -/
theorem exists_mk_eq : ∃ t : e.FramedWittPoint, ⟦t⟧ = P ∧ t.a.1 ∈ T.K := by
  obtain ⟨t, rfl⟩ := P.exists_rep
  obtain ⟨_, _, level, t', _, mk_eq, rfl, -⟩ := exists_hasLift t.isAdapted
  exact ⟨t', mk_eq, level⟩

/-- **The lowest level acts freely.** If `g` and `g'` change the level structure by elements of
`T.K` and take a point to the same point, then `g = g'`. -/
theorem eq_of_smul_eq {g' : e.StructureGroup} (level : g.1.1 ∈ T.K) (level' : g'.1.1 ∈ T.K)
    (eq : g • P = g' • P) : g = g' := by
  -- A deck transformation `κ` links parallel transports `w`, `w'` of `g t` and `g' t`. They have
  -- one reduction, so `κ` is inertial.
  obtain ⟨t, rfl, lowest⟩ := P.exists_mk_eq
  obtain ⟨κ, deck, _, isogeny : (g • t).IsIsogenous (g' • t) κ _⟩ :=
    exists_mem_deckGroup (Quotient.exact eq) (mul_mem level lowest) (mul_mem level' lowest)
  obtain ⟨w, w', moved, moved', -, link⟩ := isogeny.lifts
  obtain ⟨ξ, linkAt⟩ := link.specialise v.ring.subtype
  have same : (residue v.ring).comp w'.x = (residue v.ring).comp w.x :=
    moved'.specialFibrePoint_eq.symm.trans moved.specialFibrePoint_eq
  have inertial : κ ∈ T.inertiaGroup p :=
    AffineChart.mem_of_valuation_sub_lt _ e.isEtaleTower isClosed_inertiaGroup
      linkAt.source linkAt.target deck
      fun f ↦ v.ring.residue_eq_iff_valuation_sub_lt_one.1 congr($same f)
  -- So the link is trivial, and `g t`, `g' t` have one frame and one level structure.
  obtain rfl : w' = w := link.eq_of_mem_inertiaGroup inertial
  have frame : g.frame • t.y = g'.frame • t.y :=
    Framed.map_injective v.ofWitt_injective (moved'.symm.unique moved.symm)
  have a_eq : (g • t).a = (g' • t).a := by simpa [inertial.2] using isogeny.a_eq.symm
  exact Prod.ext (mul_right_cancel a_eq) (by simpa using congr(($frame).h))

/-- **A fixed point of Frobenius has its coordinates in `𝔽_p`.** Let `g` and the level structure of
`t` be `1` modulo the level of the tower, and let Frobenius followed by `g` fix the class of `t`.
Then the reduction of `t` has coordinates in `𝔽_p` on `T.baseModel`, the variety at the bottom of
the tower. -/
theorem specialFibrePoint_coord_mem (level : g.1.1 ∈ T.K)
    (lowest : t.a.1 ∈ T.K) (fixed : g • frobenius ⟦t⟧ = ⟦t⟧) (i : T.κ) :
    t.specialFibrePoint (t.c.ratio i) ∈ (ZMod.castHom dvd_rfl v.Residue).fieldRange := by
  -- A deck transformation `κ` links a parallel transport `w` of the image `t'` of `t` to a parallel
  -- transport `w'` of `t`.
  let t' := g • t.frobenius
  obtain ⟨κ, deck, _, isogeny : t'.IsIsogenous t κ _⟩ :=
    exists_mem_deckGroup (Quotient.exact fixed) (mul_mem level lowest) lowest
  obtain ⟨w, w', moved, moved', -, link⟩ := isogeny.lifts
  obtain ⟨ξ, linkAt⟩ := link.specialise v.ring.subtype
  -- It fixes the coordinates. So those of `t` equal those of `t'`, which are their `p`-th powers.
  let θ := t.c.ratio i
  have value : w'.x θ = w.x θ := Chart.ratio_eq_of_mem_deckGroup deck linkAt.source linkAt.target i
  have same : t.specialFibrePoint θ = t'.specialFibrePoint θ := by
    rw [moved.specialFibrePoint_eq, moved'.specialFibrePoint_eq]
    exact congrArg (residue v.ring) value
  rw [ZMod.fieldRange_castHom_eq_bot, Subfield.mem_bot_iff_pow_eq_self _ p]
  exact (same.trans (WittVector.coeff_frobenius_charP ..)).symm

/-- **A point of the special fibre determines its isocrystal.** Let a deck transformation `ψ`
carry the reduction of `t` modulo `p` to that of `t'`
(`TranslatesTo`). Then their classes differ only by a change `k` of the basis of the isocrystal and
of the level structure, and the latter is the one that matches the level structures through `ψ`. -/
theorem exists_smul_eq_of_translatesTo {ψ} (deck : ψ ∈ T.deckGroup)
    (joins : TranslatesTo ψ t.specialFibrePoint t'.specialFibrePoint) :
    ∃ k : e.StructureGroup,
      k.1 = t.a * ψ.away p * t'.a⁻¹ ∧ k • (⟦t'⟧ : e.PointModP) = ⟦t⟧ := by
  -- The image `z` of `t` is congruent to the point of `t'`, so parallel to it in some frame `j`.
  have hψ : ψ ∈ T.integralGroup p := deckGroup_le_integralGroup deck
  obtain ⟨z, reduces, value, matrix_eq, standard⟩ :=
    Chart.exists_isValue_of_translatesTo hψ joins t.isStandardIn
  obtain ⟨j, parallel⟩ : ∃ j : GL (Fin m) v.WittField,
      t'.c.bundle.IsParallelTransport z (j • t'.y) :=
    ⟨_, t'.c.bundle.isParallelTransport_transport
      ((RingHom.eqModIdeal_iff_comp_eq WittVector.ker_constantCoeff).2 reduces.symm)⟩
  have integral : t.f⁻¹ * (j * t'.f) ∈ e.hodge.integralAutGroup v.Witt :=
    parahoric_le (standard.mem_of_isParallelTransport t'.isStandardIn parallel)
  obtain ⟨aut, lattice⟩ := mem_integralAutGroup_iff.1 integral
  rw [mul_mem_cancel_left (inv_mem t.mem), mul_mem_cancel_right t'.mem] at aut
  -- So `ψ` is an isogeny from `t` to `k t'`, which has the move `z` and the lattice of `t`.
  let k : e.StructureGroup := (t.a * ψ.away p * t'.a⁻¹, ⟨j, aut⟩)
  have isogeny : t.IsIsogenous (k • t') ψ _ :=
    { mem := integralGroup_le_isogenyGroup hψ
      a_eq := inv_mul_cancel_right ..
      matrix_eq := (isocrystal_eq_of_isParallelTransport isFrobeniusLift_frobenius parallel).trans
        matrix_eq
      lifts := ⟨_, _, .refl, parallel.symm.map_of_le v.ofWitt.span_natCast_le_comap, rfl,
        value.isHeckeTranslate.map v.ofWitt⟩ }
  exact ⟨k, rfl, Quotient.sound ⟨⟨_, _, isogeny.symm⟩, QuotientGroup.eq.2 lattice⟩⟩

/-- Let Frobenius followed by `g` fix two points, and let `k` take one to the other. If `g` and `k`
have the lowest level, they commute: both products take the image of the first point under
Frobenius to the second, and this level acts freely. -/
theorem commute_of_smul_eq {k : e.StructureGroup} (level : g.1.1 ∈ T.K)
    (k_level : k.1.1 ∈ T.K) (fixed : g • P.frobenius = P) (fixed' : g • Q.frobenius = Q)
    (moves : k • P = Q) : Commute k g := by
  have same : (k * g) • P.frobenius = (g * k) • P.frobenius := by
    rw [mul_smul, mul_smul, fixed, ← frobenius_smul, moves, fixed']
  exact eq_of_smul_eq (mul_mem k_level level) (mul_mem level k_level) same

/-- **The fixed points of Frobenius fall into finitely many orbits.** Let `g` change the level
structure by an element of `T.K`, and let Frobenius followed by `g` fix the points `Q i`. Then there
is a map `color` from the indices to a finite set (in the proof, a chart and the coordinates in
`𝔽_p` on the base model), such that two points with the same value differ by some `k` that changes
the level structure by an element of `T.K`. -/
theorem exists_coloring_smul_eq {ι : Type} {Q : ι → e.PointModP} (level : g.1.1 ∈ T.K)
    (fixed : ∀ i, g • (Q i).frobenius = Q i) :
    ∃ color : ι → e.Chart × (T.κ → ZMod p), ∀ i i', color i = color i' →
      ∃ k : e.StructureGroup, k.1.1 ∈ T.K ∧ k • Q i' = Q i := by
  -- Each point is some `t i` of the lowest level, with coordinates in `𝔽_p`.
  choose t mk_eq lowest using fun i ↦ (Q i).exists_mk_eq
  choose color value using fun i ↦
    specialFibrePoint_coord_mem level (lowest i) ((mk_eq i).symm ▸ fixed i)
  refine ⟨fun i ↦ ((t i).c, color i), fun i i' same ↦ ?_⟩
  -- Let charts and coordinates agree. The points also agree on the base ring, which lies in `ℤ_p`
  -- and so has only one map to `W`.
  obtain ⟨chart, same⟩ := Prod.mk.inj same
  have coords (k) :
      (t i').specialFibrePoint ((t i').c.ratio k) = (t i).specialFibrePoint ((t i).c.ratio k) :=
    (value i' k).symm.trans (same ▸ value i k)
  have const : (t i').y.x.comp (t i').c.const = (t i).y.x.comp (t i).c.const :=
    PadicPlace.integers.ringHom_ext e.mem_range_ofPadic ..
  -- So a deck transformation `ψ` carries one reduction to the other.
  obtain ⟨ψ, deck, joins⟩ := exists_translatesTo (x := (t i).specialFibrePoint)
    (x' := (t i').specialFibrePoint) (congrArg _ chart)
    (fun a ↦ congr(WittVector.constantCoeff ($const a))) coords
  obtain ⟨k, k_eq, moves⟩ := exists_smul_eq_of_translatesTo deck joins
  rw [mk_eq, mk_eq] at moves
  have ψ_level : (ψ.away p).1 ∈ T.K := deckGroup_le_integralAwayGroup (p := p) deck
  exact ⟨k, k_eq ▸ mul_mem (mul_mem (lowest i) ψ_level) (inv_mem (lowest i')), moves⟩

/-- **Finiteness up to symmetry.** Let `g` change the level structure by an element of `T.K`, and
let `η` be any change of level structure and frame. The points modulo `p` that are fixed by `η` and
by Frobenius followed by `g` lie in finitely many orbits of the common centraliser of `g` and `η`.
This is stated for a sequence `Q N` of such points: for some `N < N'` a change `z` that commutes
with `g` and `η` takes `Q N'` to `Q N`. -/
theorem exists_lt_smul_eq_commute {Q : ℕ → e.PointModP} (level : g.1.1 ∈ T.K)
    (frobenius : ∀ N, g • (Q N).frobenius = Q N) {η : e.StructureGroup}
    (symmetry : ∀ N, η • Q N = Q N) :
    ∃ N N', N < N' ∧ ∃ z, z • Q N' = Q N ∧ Commute z g ∧ Commute z η := by
  -- Sort the points by their coordinates in `𝔽_p`, into finitely many classes. Each `Q N` is the
  -- image of the representative of its class under some `k N` that is `1` modulo `T.M`. The
  -- products `η * k N` have one denominator `d`, so lie in finitely many cosets of the lowest
  -- level.
  obtain ⟨point, related⟩ := exists_coloring_smul_eq level frobenius
  choose k lowest eq using fun N ↦
    related N (point.invFun (point N)) (point.invFun_eq ⟨N, rfl⟩).symm
  obtain ⟨d, pos, denominator⟩ := exists_hasDenominator η.1.1
  have bounded (N) : HasDenominator d (η * k N).1.1 := denominator.mul_right_of_mem (lowest N).2
  obtain ⟨coset, congruent⟩ := exists_coset_coloring_of_hasDenominator pos T.M.pos bounded
  obtain ⟨N, N', later, same⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun N ↦ (point N, coset N)) fun _ ↦ trivial
  obtain ⟨same_point, same_coset⟩ := Prod.mk.inj same
  -- For two indices of one class and one coset, both `z` and `η z η⁻¹` have the lowest level and
  -- take `Q N'` to `Q N`. They are equal, as the lowest level acts freely.
  let z := k N * (k N')⁻¹
  have joins : z • Q N' = Q N := by rw [← eq N, ← eq N', same_point, mul_smul, inv_smul_smul]
  have joins' : (η * z * η⁻¹) • Q N' = Q N := by
    rw [mul_smul, mul_smul, inv_smul_eq_iff.2 (symmetry N').symm, joins, symmetry]
  have low : z.1.1 ∈ T.K := mul_mem (lowest N) (inv_mem (lowest N'))
  have low' : (η * z * η⁻¹).1.1 ∈ T.K := coe_mem_K_iff.2 <| by
    simpa [z, mul_assoc] using congruent N N' same_coset
  have conj : z = η * z * η⁻¹ := eq_of_smul_eq low low' (joins.trans joins'.symm)
  exact ⟨N, N', later, z, joins, commute_of_smul_eq level low (frobenius N') (frobenius N) joins,
    eq_mul_inv_iff_mul_eq.1 conj⟩

/-! ### Isogenous points -/

/-- The point `P` modulo `p` is *isogenous* to `Q` if a Hecke map that matches their isocrystals
carries a deformation of a representative of `P` to a deformation of a representative of `Q` modulo
`p / ϖ ^ 2`, where `ϖ ^ (p - 2) = p` (`IsIsogenousNear`). -/
def IsIsogenous : e.PointModP → e.PointModP → Prop :=
  Quotient.lift₂ IsIsogenousNear fun _ _ _ _ first last ↦ propext
    ⟨(·.of_equiv first last), (·.of_equiv (Setoid.symm first) (Setoid.symm last))⟩

namespace IsIsogenous

theorem refl : P.IsIsogenous P := P.inductionOn IsIsogenousNear.refl

theorem smul : P.IsIsogenous Q → ∀ g : e.StructureGroup, (g • P).IsIsogenous (g • Q) :=
  Quotient.inductionOn₂ P Q fun _ _ ↦ IsIsogenousNear.smul

theorem matrix_eq : P.IsIsogenous Q → Q.matrix = P.matrix :=
  Quotient.inductionOn₂ P Q fun _ _ ↦ IsIsogenousNear.matrix_eq

/-- If `P` is isogenous to `Q`, then so is `Q` to the image of `P` under Frobenius, and this image
to `Q`. -/
theorem frobenius : P.IsIsogenous Q → Q.IsIsogenous P.frobenius ∧ P.frobenius.IsIsogenous Q :=
  Quotient.inductionOn₂ P Q fun _ _ ↦ IsIsogenousNear.frobenius

/-- Two points isogenous to `P` with the same lattice are equal. -/
theorem eq_of_lattice_eq :
    P.IsIsogenous Q → P.IsIsogenous Q' → Q'.lattice = Q.lattice → Q' = Q :=
  Quotient.inductionOn₃ P Q Q' fun _ _ _ h h' lattice ↦
    (Quotient.sound (IsIsogenousNear.equiv h h' lattice)).symm

end IsIsogenous

/-- **Existence.** Let `P` have the isocrystal `b σ`. The lattice of each Hodge frame for `b` is
that of a point isogenous to `P`. This point is unique (`IsIsogenous.eq_of_lattice_eq`), as an
isogeny must match the bases of the isocrystals and the level structures. -/
theorem exists_isIsogenous : e.hodge.IsHodgeFrame v P.matrix h →
    ∃ Q, P.IsIsogenous Q ∧ Q.lattice = h := P.inductionOn fun t frame ↦ by
  obtain ⟨_, within⟩ := (h⁻¹ * t.f).exists_isIntegralUpToPow p v.Witt
  obtain ⟨t', rfl, isogenous, -⟩ := exists_isIsogenousNear frame within
  exact ⟨⟦t'⟧, isogenous, rfl⟩

end PointModP

end HermitianDatum.CongruenceTower.DeRhamPrime
