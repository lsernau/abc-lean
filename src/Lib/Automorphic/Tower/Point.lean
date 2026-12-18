import Lib.Curve.Extension.Integral
import Lib.Automorphic.Tower.Deck
import Lib.Valuation.LinearAlgebra.MaxValue

/-!
# Points of the tower

This file defines the points, with values in any field `Ω`, of the tower of all congruence covers of
a connected Shimura variety, and determines their stabilisers. Here `X = D.domain` is a hermitian
symmetric domain with group `G`, and `T` is a canonical tower (`CongruenceTower.IsCanonical`) over a
projective model of `Γ(M) \ X`, of level `M`, by modular forms `θ_i` of weight `k`; the model is
defined over `ℚ(ζ)` for an algebraic integer `ζ`. The ring of forms `R` consists of the forms over
`ℚ̄` with bounded Petersson norm, of all levels and of weights `k j`, placed in degree `j`.

A *point* is a ring homomorphism `ξ : R → Ω` that lies in one of the affine charts `θ_(J 0) ≠ 0`
of the model; points that differ by `c ^ j` in degree `j` are *multiples*. The symmetries of `R`
(`CongruenceTower.Symmetry`: Hecke and Galois actions) act by `ξ ↦ ξ ∘ ψ`. The deck group, those
that fix the `θ_i`, is simply transitive on the points with given values of `ζ` and the `θ_i`. Main
result (`IsMultiple.exists_conj_eq_hecke`): a symmetry that fixes a point up to a multiple is
conjugate under the deck group to an element of `G(ℚ)` with a fixed point in `X`. The idea: the
stabiliser depends only on `ker ξ`, which a deck transformation takes to the kernel of evaluation at
a point of the cone `X × ℂˣ`.
The action of `τ ∈ Aut ℂ` on level structures (a marking) is realised by deck
transformations (`Marking.exists_isMultiple`). `CanonicalTower.LevelCover` and
`New.Period.IntegralModel` use the results.

Reference: Milne, Introduction to Shimura varieties, 2005, Prop. 4.19, Rem. 5.30; Milne, Canonical
models of (mixed) Shimura varieties and automorphic vector bundles, 1990, II 10.2; Minkowski's lemma
for level 3.
-/

open Matrix

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [h : T.IsCanonical]

omit h in
variable (T) in
/-- An `Ω`-valued point of the affine cone over the tower: a ring homomorphism from the ring of
forms of all levels to the field `Ω` that lies in a chart.
It is a point of the lowest model together with a lift to every level. The example is `ofCone`. -/
structure Point (Ω : Type) [Field Ω] where
  /-- The values of forms at the point. -/
  toRingHom : T.formRing →+* Ω
  /-- The point lies in a chart of the lowest model, so off its boundary. -/
  exists_ne_zero : ∃ J : T.WronskianChart, toRingHom (T.coord (J 0)) ≠ 0

namespace Point

variable {Ω Ω' : Type} [Field Ω] [Field Ω'] (ξ : T.Point Ω)

instance : CoeFun (T.Point Ω) fun _ => T.formRing → Ω := ⟨fun ξ => ξ.toRingHom⟩

/-- The complex point given by a pair `(y, s)` of the cone `X × ℂˣ`: it sends the form `Σ f_j X ^ j`
to `Σ f_j(y) s ^ j`. -/
def ofCone (z : D.domain × ℂˣ) : T.Point ℂ where
  toRingHom := evalForm z
  exists_ne_zero := exists_chart_evalForm z

/-- There are a pair `z` of the cone and a deck transformation `κ` such that `F` vanishes at `ξ` if
and only if `κ F` vanishes at `z`. -/
theorem exists_eq_zero_iff : ∃ z, ∃ κ ∈ T.deckGroup, ∀ F, ξ F = 0 ↔ ofCone z (κ • F) = 0 := by
  obtain ⟨z, x, hx, zero_iff⟩ := CongruenceTower.exists_eq_zero_iff_evalForm_smul_eq_zero ξ.2
  exact ⟨z, .adelicHecke x, hx, zero_iff⟩

/-- The point `F ↦ τ (ξ F)`: the image of `ξ` under a homomorphism `τ` of fields. -/
def map (τ : Ω →+* Ω') : T.Point Ω' :=
  ⟨τ.comp ξ.toRingHom, by simpa using ξ.exists_ne_zero⟩

/-- The translate `F ↦ ξ (ψ F)` of a point by a symmetry `ψ`; this is a right action. -/
def translate (ψ : T.Symmetry) : T.Point Ω where
  toRingHom := ξ.toRingHom.compSMul ψ
  exists_ne_zero := by
    -- Up to the deck group its kernel is that of a Hecke translate of a point of the cone.
    obtain ⟨z, κ, -, zero_iff⟩ := ξ.exists_eq_zero_iff
    obtain ⟨g, κ', deck, factor⟩ := Symmetry.exists_eq_hecke_mul_deckGroup (κ * ψ)
    obtain ⟨J, ne⟩ := exists_chart_evalForm (P := T.baseModel) (coneAct T.weight g⁻¹ z)
    refine ⟨J, (zero_iff _).not.2 ?_⟩
    rw [MulSemiringAction.toRingHom_apply, ← mul_smul, factor, mul_smul,
      smul_coord_of_mem_deckGroup deck,
      Symmetry.hecke_smul]
    exact (evalForm_coneAct g⁻¹ z _).symm.trans_ne ne

/-- The points `ξ` and `ξ'` lie on one line of the cone: for some `c ≠ 0`, `ξ' F = c ^ j ξ F` for
all forms `F` of degree `j`. Such points are the same point of the projective tower. -/
def IsMultiple (ξ' : T.Point Ω) : Prop := CongruenceTower.IsScalarMultiple ξ.toRingHom ξ'.toRingHom

/-- The symmetry `ψ` is a marking of the automorphism `τ` of `Ω` at `ξ`: the conjugate `τ ∘ ξ` is a
multiple of the translate `ξ ∘ ψ`. It records how `τ` moves the level structures of the point. -/
def IsMarking (τ : Ω ≃+* Ω) (ψ : T.Symmetry) : Prop :=
  (ξ.translate ψ).IsMultiple (ξ.map τ)

/-! ### Translates and multiples -/

variable {ξ} {ξ' ξ'' : T.Point Ω} {j : ℕ} {F : T.formRing} {ψ ψ' κ : T.Symmetry}

@[ext] theorem ext (eq : ∀ F, ξ F = ξ' F) : ξ = ξ' := by
  cases ξ
  cases ξ'
  congr 1
  exact RingHom.ext eq

@[simp] theorem translate_apply : ξ.translate ψ F = ξ (ψ • F) := rfl

@[simp] theorem map_apply (τ : Ω →+* Ω') : ξ.map τ F = τ (ξ F) := rfl

@[simp] theorem translate_one : ξ.translate 1 = ξ := by
  ext F
  simp

theorem translate_mul : ξ.translate (ψ * ψ') = (ξ.translate ψ).translate ψ' := by
  ext F
  simp [mul_smul]

/-- A field in which the tower has a point has characteristic zero, as it receives `ℚ̄`. -/
theorem charZero (ξ : T.Point Ω) : CharZero Ω :=
  charZero_of_injective_ringHom
    (ξ.toRingHom.comp (algebraMap (algebraicClosure ℚ ℂ) T.formRing)).injective

theorem IsMultiple.translate (h : ξ.IsMultiple ξ') (ψ : T.Symmetry) :
    (ξ.translate ψ).IsMultiple (ξ'.translate ψ) :=
  CongruenceTower.IsScalarMultiple.compSMul h ψ

/-- At a multiple of `ξ` with `θ_b = 1`, a form `F` of degree one has the value of `F / θ_b` at
`ξ`. -/
theorem IsMultiple.apply_eq_div (h : ξ.IsMultiple ξ') {b : T.κ} (one : ξ' (T.coord b) = 1)
    (hF : IsHomogeneous 1 F) : ξ' F = ξ F / ξ (T.coord b) := by
  simpa [one] using h.div_eq hF (isHomogeneous_coord b)

/-- If a coordinate is nonzero at `ξ`, it has the value `1` at some multiple of `ξ`. -/
theorem exists_isMultiple_coord_eq_one {i : T.κ} (ne : ξ (T.coord i) ≠ 0) :
    ∃ ξ', ξ.IsMultiple ξ' ∧ ξ' (T.coord i) = 1 := by
  -- Multiply the values in degree `j` by the `j`-th power of the inverse of that coordinate.
  let g := (Polynomial.eval₂RingHom ξ.toRingHom (ξ (T.coord i))⁻¹).comp grading
  have eq (j : ℕ) (F) (hF : IsHomogeneous j F) : g F = (ξ (T.coord i))⁻¹ ^ j * ξ F := by
    simp [g, hF.grading_eq, mul_comm]
  have value (j) : g (T.coord j) = (ξ (T.coord i))⁻¹ * ξ (T.coord j) := by
    simpa using eq 1 _ (isHomogeneous_coord j)
  exact ⟨⟨g, by simpa [value, ne] using ξ.exists_ne_zero⟩, ⟨_, inv_ne_zero ne, eq⟩,
    by simp [value, ne]⟩

/-- Points with the same values on `ζ` and on the coordinates `θ_i` differ by a deck transformation.
-/
theorem exists_eq_translate (zeta : ξ' T.zetaForm = ξ T.zetaForm)
    (coords : ∀ i, ξ' (T.coord i) = ξ (T.coord i)) :
    ∃ κ ∈ T.deckGroup, ξ' = ξ.translate κ := by
  obtain ⟨κ, hκ, eq⟩ := exists_mem_deckGroup_eq_comp zeta ξ.2 coords
  exact ⟨κ, hκ, ext eq⟩

/-! ### Markings -/

variable {τ τ' : Ω ≃+* Ω}

/-- If `κ` marks `τ` at `ξ`, then `ψ⁻¹ κ ψ` marks `τ` at the translate of `ξ` by `ψ`. -/
theorem IsMarking.translate (h : ξ.IsMarking τ κ) (ψ : T.Symmetry) :
    (ξ.translate ψ).IsMarking τ (ψ⁻¹ * κ * ψ) := by
  simpa [IsMarking, ← translate_mul, mul_assoc] using! IsMultiple.translate h ψ

/-- If `κ` marks `τ`, then `τ` sends the value of a quotient `F / G` of forms of equal degree to the
value of `κ F / κ G`. -/
theorem IsMarking.map_div (h : ξ.IsMarking τ κ) {G : T.formRing} (hF : IsHomogeneous j F)
    (hG : IsHomogeneous j G) : τ (ξ F / ξ G) = ξ (κ • F) / ξ (κ • G) := by
  simpa using h.div_eq hF hG

/-! ### Points with values in a valued field -/

section Valued

variable (ξ) (O : ValuationSubring Ω)

/-- The largest valuation of the values of a family `F` of forms at a point `ξ` with values in a
valued field. For the coordinates `θ_i`, the default family, it is the norm `|ξ|` of the point. -/
def norm (F : T.κ → T.formRing := T.coord) : O.ValueGroup :=
  maxValue O.valuation fun i ↦ ξ (F i)

/-- The point reduces into a chart, so off the boundary: the first coordinate of a chart is
largest. -/
def IsIntegral : Prop := ∃ J : T.WronskianChart, O.valuation (ξ (T.coord (J 0))) = ξ.norm O

variable {ξ O}

theorem norm_le_iff {F γ} : ξ.norm O F ≤ γ ↔ ∀ i, O.valuation (ξ (F i)) ≤ γ := maxValue_le_iff

/-- Multiplying all forms of a family by `m ^ a` multiplies the largest valuation by `|m| ^ a`. -/
theorem norm_pow_mul {F} (m a : ℕ) :
    ξ.norm O (m ^ a * F ·) = O.valuation m ^ a * ξ.norm O F := by
  simpa [norm] using! maxValue_smul O.valuation ((m : Ω) ^ a) (ξ <| F ·)

theorem valuation_coord_le_norm (i : T.κ) (F : T.κ → T.formRing := T.coord) :
    O.valuation (ξ (F i)) ≤ ξ.norm O F :=
  norm_le_iff.1 le_rfl i

theorem exists_valuation_coord_eq_norm (ξ : T.Point Ω) (O : ValuationSubring Ω)
    (F : T.κ → T.formRing := T.coord) : ∃ i, O.valuation (ξ (F i)) = ξ.norm O F :=
  exists_eq_maxValue ..

theorem norm_pos : 0 < ξ.norm O := by
  obtain ⟨J, ne⟩ := ξ.exists_ne_zero
  exact (O.valuation.pos_iff.2 ne).trans_le (valuation_coord_le_norm _)

theorem norm_ne_zero : ξ.norm O ≠ 0 := norm_pos.ne'

end Valued

/-! ### Points of the domain -/

variable {y y' : D.domain} {s s' : ℂˣ}

theorem ofCone_coord (i : T.κ) : ofCone (y, s) (T.coord i) = s * T.θ y i :=
  evalForm_coord _ i

theorem ofCone_algebraMap (a : algebraicClosure ℚ ℂ) :
    ofCone (y, s) (algebraMap _ T.formRing a) = a :=
  evalForm_algebraMap _ a

/-- The points of the cone over one `y ∈ X` are multiples of each other. -/
theorem isMultiple_ofCone : (ofCone (y, s) : T.Point ℂ).IsMultiple (ofCone (y, s')) :=
  isScalarMultiple_evalForm y s s'

/-- The Hecke map of `g ∈ G(ℚ)` translates the point of `z` to the point of `g⁻¹ z`. -/
theorem translate_hecke (g : D.rationalGroup) (z : D.domain × ℂˣ) :
    (ofCone z).translate (Symmetry.hecke T g) = ofCone (coneAct T.weight g⁻¹ z) :=
  ext fun F ↦ (congrArg (evalForm z) (Symmetry.hecke_smul g F)).trans
    (evalForm_coneAct g⁻¹ z F).symm

/-- Let `τ` carry `y` to `y'` and level structures by `u ∈ Aut(𝔤 ⊗ 𝔸_f)` (a marking). Then some deck
transformation `κ` has the adelic matrix of `u`, acts on `ℚ̄` as `τ`, and translates `y'` to the
`τ`-conjugate of `y` up to a scalar. -/
theorem _root_.HermitianDatum.CongruenceTower.Marking.exists_isMultiple {τ : ℂ ≃+* ℂ} {y y' u}
    (marking : T.Marking τ y y' u) (hy : y ∈ D.domain := (T.mem_of_marking marking).1)
    (hy' : y' ∈ D.domain := (T.mem_of_marking marking).2) :
    ∃ κ ∈ T.deckGroup, (∀ a : algebraicClosure ℚ ℂ, (κ • a).1 = τ a) ∧ κ.adelicMatrix = u.1 ∧
      ((ofCone (⟨y', hy'⟩, 1)).translate κ).IsMultiple ((ofCone (⟨y, hy⟩, 1)).map τ) := by
  obtain ⟨_, _, p, ⟨level, multiple⟩, eq⟩ := h.marking_iff.1 marking
  exact ⟨p, level, multiple.smul_const_eq, eq.symm, multiple⟩

/-- Let the deck transformation `κ` translate the point `y'` of the domain to the `τ`-conjugate of
`y`, up to a scalar. Then `τ` carries `y` to `y'`, and its action on level structures (its marking)
is the adelic matrix of `κ`. -/
theorem IsMultiple.exists_marking {τ : ℂ ≃+* ℂ}
    (multiple : ((ofCone (y', s')).translate κ).IsMultiple ((ofCone (y, s)).map τ))
    (hκ : κ ∈ T.deckGroup) : ∃ u, T.Marking τ y y' u ∧ κ.adelicMatrix = u.1 :=
  ⟨⟨_, κ.adelicMatrix_mem_autGroup, hκ⟩,
    h.marking_iff.2 ⟨y.2, y'.2, κ, .of_cone hκ multiple, rfl⟩, rfl⟩

/-- **Deck transformations are markings.** The adelic matrix of a deck transformation is the action
on level structures of an automorphism of `ℂ` that fixes some point of the domain (in the proof, a
very general one). -/
theorem _root_.HermitianDatum.CongruenceTower.exists_marking_of_mem_deckGroup
    (hκ : κ ∈ T.deckGroup) :
    ∃ τ y u, T.Marking τ y y u ∧ κ.adelicMatrix = u.1 := by
  -- At such a point `ξ`, both `ξ` and `ξ ∘ κ` embed the forms in `ℂ`, so they differ by some `τ`.
  obtain ⟨⟨y, s⟩, generic⟩ := exists_injective_evalForm D T.weight
  let ξ : T.Point ℂ := ofCone (y, s)
  obtain ⟨τ, eq⟩ : ∃ τ : ℂ ≃+* ℂ, ∀ F, τ (ξ F) = ξ.translate κ F :=
    Complex.exists_ringEquiv_apply_eq_of_injective generic (generic.comp (MulAction.injective κ))
  have marks : ξ.IsMarking τ κ := IsScalarMultiple.of_forall_eq eq
  exact ⟨τ, y, marks.exists_marking hκ⟩

/-- **Complex points come from the domain.** Let `ξ` be a homomorphism from the ring of forms to `ℂ`
that lies in a chart and takes the constant form `ζ` to the number `ζ` over which the model is
defined. Then for some symmetry `κ` that fixes the coordinates `θ_i`, the translate `ξ ∘ κ` is
evaluation at a point `y ∈ X`, up to the factors `c ^ j` in degree `j` (`IsMultiple`). -/
theorem exists_isMultiple_ofCone {ξ : T.Point ℂ} (zeta : ξ T.zetaForm = T.ζ) :
    ∃ y, ∃ κ ∈ T.deckGroup, (ξ.translate κ).IsMultiple (ofCone (y, 1)) := by
  -- After a correction `κ` it fixes the constants, so it is evaluation at a point, up to level `M`.
  obtain ⟨κ, hκ, constants⟩ : ∃ κ ∈ T.deckGroup,
      ∀ a : algebraicClosure ℚ ℂ, ξ.translate κ (algebraMap _ _ a) = a := by
    have same : evalForm (D.basePoint, 1) T.zetaForm = ξ T.zetaForm :=
      (evalForm_algebraMap ..).trans zeta.symm
    simpa using! exists_mem_deckGroup_algebraMap_eq same
  obtain ⟨z, x, hx, eq : ∀ F, ξ (κ • F) = ofCone z (x • F)⟩ :=
    exists_eq_evalForm_smul constants (ξ.translate κ).2 T.M.pos
  -- Undo the adelic Hecke map `ψ` of `x`, which is a deck transformation too.
  let ψ : T.Symmetry := .adelicHecke x
  have deck : κ * ψ⁻¹ ∈ T.deckGroup := mul_mem hκ (inv_mem (x := ψ) hx)
  have moved : ξ.translate (κ * ψ⁻¹) = ofCone z := ext fun F ↦
    calc ξ ((κ * ψ⁻¹) • F)
      _ = ofCone z (ψ • ψ⁻¹ • F) := (congrArg ξ (mul_smul κ ψ⁻¹ F)).trans (eq _)
      _ = ofCone z F := by rw [smul_inv_smul]
  exact ⟨z.1, _, deck, moved ▸ isMultiple_ofCone⟩

/-! ### Stabilisers -/

/-- Let the points `ξ` and `η`, over any two fields, have the same kernel. If the translate `ξ ∘ ψ`
by a symmetry `ψ` is a multiple of `ξ`, then `η ∘ ψ` is a multiple of `η`. -/
theorem IsMultiple.translate_of_eq_zero_iff {η : T.Point Ω'} (h : ξ.IsMultiple (ξ.translate ψ))
    (ker : ∀ F, ξ F = 0 ↔ η F = 0) : η.IsMultiple (η.translate ψ) := by
  -- Let the coordinate `θ` be nonzero at both points. At `ξ` the factor is `ψ θ / θ`, so the forms
  -- `(ψ F) θ ^ j - (ψ θ) ^ j F` vanish at `ξ`. They vanish at `η` too.
  obtain ⟨c, c_ne, scale : ∀ (j : ℕ) F, _ → ξ (ψ • F) = _⟩ := h
  obtain ⟨J, ne⟩ := η.exists_ne_zero
  set θ := T.coord (J 0)
  have moved : ξ (ψ • θ) = c * ξ θ := by simpa using scale 1 θ (isHomogeneous_coord _)
  have moved_ne : η (ψ • θ) ≠ 0 := by rwa [ne_eq, ← ker, moved, mul_eq_zero_iff_left c_ne, ker]
  refine ⟨η (ψ • θ) / η θ, div_ne_zero moved_ne ne, fun (j : ℕ) F hF ↦ ?_⟩
  have relation : η (ψ • F * θ ^ j - (ψ • θ) ^ j * F) = 0 :=
    (ker _).1 (by simp [scale j F hF, moved, mul_pow, mul_right_comm])
  simpa [div_pow, ne, field, sub_eq_zero] using relation

section Fixed

variable (fixes : ξ.IsMultiple (ξ.translate ψ))
include fixes

/-- **Stabilisers of points.** A symmetry that fixes a point up to a multiple is conjugate, by a
deck transformation, to the Hecke map of some `g ∈ G(ℚ)` that fixes a point of `X`. -/
theorem IsMultiple.exists_conj_eq_hecke : ∃ κ ∈ T.deckGroup, ∃ g, ∃ y : D.domain,
    κ * ψ * κ⁻¹ = .hecke T g ∧ g.1 • y.1 = y := by
  -- The point has the same kernel as a translate `η` of a point `z` of the cone, so `ψ` fixes `η`.
  obtain ⟨z, κ, deck, ker⟩ := ξ.exists_eq_zero_iff
  let η := (ofCone z).translate κ
  have back : (η.translate ψ).IsMultiple η := (fixes.translate_of_eq_zero_iff ker).symm
  have conj_fixes : ((ofCone z).translate (κ * ψ * κ⁻¹)).IsMultiple (ofCone z) := by
    simpa only [η, ← translate_mul, mul_inv_cancel, translate_one] using back.translate κ⁻¹
  -- So the conjugate is the Hecke map of a rational element that fixes the point under `z`.
  obtain ⟨g, eq⟩ := (κ * ψ * κ⁻¹).exists_eq_adelicHecke_toAdelicClosure conj_fixes
  exact ⟨κ, deck, g, z.1, eq⟩

/-- A symmetry with matrix `≡ 1` modulo `3` that fixes a point up to a multiple is trivial
(Minkowski's lemma). -/
theorem eq_one_of_mem_congruenceGroup (level : ψ ∈ T.congruenceGroup 3) : ψ = 1 := by
  obtain ⟨κ, deck, g, y, eq, moves⟩ := fixes.exists_conj_eq_hecke
  have g_level : Symmetry.hecke T g ∈ T.congruenceGroup 3 :=
    eq ▸ FiniteAdele.conj_mem_congruenceSubgroup level deck
  obtain rfl : g = 1 := eq_one_of_ratAct_eq g_level moves
  rwa [map_one, conj_eq_one_iff] at eq

/-- A symmetry that fixes a point up to a multiple and has component `1` at one prime is trivial. -/
theorem eq_one_of_component_eq_one {l : ℕ} [Fact l.Prime] (trivial : ψ.component l = 1) :
    ψ = 1 := by
  obtain ⟨κ, -, g, -, eq, -⟩ := fixes.exists_conj_eq_hecke
  -- The rational matrix `g` is `1` over `ℚ_l`, so it is `1`.
  have one : g.1.1.map ((↑) : ℚ → ℚ_[l]) = (1 : Matrix (Fin n) (Fin n) ℚ).map (↑) := by
    simp [← Symmetry.component_hecke (T := T) g, ← eq, trivial]
  obtain rfl : g = 1 := Subtype.ext (Units.ext (map_injective Rat.cast_injective one))
  rwa [map_one, conj_eq_one_iff] at eq

end Fixed

/-- The deck group acts freely on points modulo multiples, as `3` divides its level `M`. -/
theorem eq_one_of_isMultiple (hκ : κ ∈ T.deckGroup) (fixes : ξ.IsMultiple (ξ.translate κ)) :
    κ = 1 :=
  eq_one_of_mem_congruenceGroup fixes
    (FiniteAdele.congruenceSubgroup_anti h.three_dvd hκ)

end Point

end HermitianDatum.CongruenceTower
