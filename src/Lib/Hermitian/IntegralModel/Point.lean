import Lib.Automorphic.Tower.Canonical
import Lib.Derivation.Determinant
import Lib.Derivation.Wronskian
import Lib.Curve.Extension.Integral
import Lib.Valuation.Derivation.LogDual
import Lib.Valuation.Place.Conjugate
import Lib.Field.PointSpecialization
import Lib.Valuation.Extension.Basic
import Lib.Hermitian.IntegralModel.Defs

/-!
# Points of the tower in valued fields

This file sets up sizes and integrality of points of a Shimura variety with values in a valued
field. `D` is a Lie algebra `𝔤` over `ℤ` with its hermitian domain `X`. The tower `T` is a
projective model of `Γ \ X`, with coordinates `θ_i` of weight `k`, and all its congruence covers; in
the ring of modular forms of all levels, weight `kj` is degree `j`. A point `ξ` is a ring map from
forms to a field `Ω` that lies in a chart `θ_(J 0) ≠ 0`; `O` is a valuation ring of `Ω` and `v` a
`p`-adic place of `ℂ`. A symmetry `ψ` is a Hecke map times a deck transformation, and `ξψ` is the
point `F ↦ ξ(ψF)`.

Integrality does not change if the point is rescaled or its valued field is extended
(`IsMultiple.isIntegralOver_comap_iff`). The norm `|ξ|` is the largest valuation of a `ξθ_i`; deck
transformations keep it, and it measures divisibility by powers of `p` (`IsDivisibleAt`).
A Hecke map that fixes a point `y` of `X` scales the values at `y` by powers of the factor of
automorphy. A deck map that moves `ξ` as an element of the inertia group of `O` does fixes the
residues of forms (`IsMarking.valuation_smul_sub_lt`). These facts are standard. The files
`FunctionField` and `GaussPoint` build on them.
-/

open Matrix MvPolynomial

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical]
  {p : ℕ} [Fact p.Prime] {v : PadicPlace p} {ψ κ : T.Symmetry}
  {Ω Ω' : Type} [Field Ω] [Field Ω'] {O : ValuationSubring Ω} {ξ ξ' : T.Point Ω}

namespace Point

/-- A point is integral if and only if the first coordinate of some chart is at least as large as
every coordinate. -/
theorem isIntegral_iff_forall_le : ξ.IsIntegral O ↔ ∃ J : T.WronskianChart,
    ∀ i, O.valuation (ξ (T.coord i)) ≤ O.valuation (ξ (T.coord (J 0))) := by
  simp only [IsIntegral, ← (valuation_coord_le_norm _).ge_iff_eq, norm_le_iff]

/-! ### Change of the valued field and of the scale -/

theorem IsMultiple.rfl : ξ.IsMultiple ξ := ⟨1, one_ne_zero, by simp⟩

namespace IsMultiple

variable {η : T.Point Ω'} {f : Ω' →+* Ω} (h : ξ.IsMultiple (η.map f))
include h

/-- Let `ξ` be the image of `η` under the map `f` of fields, up to a scalar. Then the values of
forms of equal degree compare at `η`, for the preimage of `O`, as they do at `ξ`. -/
theorem valuation_comap_le_iff {j F G} (hF : IsHomogeneous j F) (hG : IsHomogeneous j G) :
    (O.comap f).valuation (η F) ≤ (O.comap f).valuation (η G) ↔
      O.valuation (ξ F) ≤ O.valuation (ξ G) := by
  obtain ⟨c, hc, eq : ∀ (j : ℕ) F, _ → f (η F) = c ^ j * ξ F⟩ := h
  simpa [eq j F hF, eq j G hG, zero_lt_iff, hc] using O.isEquiv_valuation_comap f (η F) (η G)

/-- So `η` is integral for the preimage of `O` if and only if `ξ` is integral for `O`. -/
theorem isIntegral_comap_iff : η.IsIntegral (O.comap f) ↔ ξ.IsIntegral O := by
  simp only [isIntegral_iff_forall_le,
    h.valuation_comap_le_iff (isHomogeneous_coord _) (isHomogeneous_coord _)]

/-- The same holds for integral points over `v`, as the constants have degree zero. -/
theorem isIntegralOver_comap_iff : η.IsIntegralOver v (O.comap f) ↔ ξ.IsIntegralOver v O := by
  have const (a : T.baseRing v) : η (algebraMap _ _ a) ∈ O.comap f ↔ ξ (algebraMap _ _ a) ∈ O := by
    simpa using! h.valuation_comap_le_iff (isHomogeneous_algebraMap _) isHomogeneous_one
  simp only [isIntegralOver_iff, const, O.valuation_comap_lt_one_iff, map_natCast,
    h.isIntegral_comap_iff]

end IsMultiple

/-! ### Points of the domain -/

variable {y : D.domain}

/-- Let `y` be a point of the domain whose ratios of coordinates `θ_i(y) / θ_j(y)` all lie in the
valuation ring of `v`. Then evaluation of forms at `y`, the complex point `ofCone (y, 1)`, is an
integral point over `v`; in particular it reduces into a chart `θ_(J 0) ≠ 0`, off the boundary. -/
theorem isIntegralOver_ofCone (mem : HasRatiosIn v.ring (T.baseModel.θ y)) :
    (ofCone (y, 1) : T.Point ℂ).IsIntegralOver v v.ring := by
  -- Constants keep their values, and the point reduces into each chart `J` that contains it.
  set ξ : T.Point ℂ := ofCone (y, 1)
  have const (a : T.baseRing v) : ξ (algebraMap _ _ a) ∈ v.ring :=
    Set.mem_of_eq_of_mem (ofCone_algebraMap ..) a.2
  obtain ⟨J, ne⟩ := ξ.exists_ne_zero
  refine ⟨const, v.valuation_natCast_lt_one, isIntegral_iff_forall_le.2 ⟨J, fun i ↦ ?_⟩⟩
  rw [v.ring.valuation_le_iff_div_mem ne]
  simpa [ξ, ofCone_coord] using mem i (J 0)

/-! ### Norms and Jacobians -/

theorem le_norm_iff {F γ} : γ ≤ ξ.norm O F ↔ ∃ i, γ ≤ O.valuation (ξ (F i)) :=
  ⟨fun le ↦ (ξ.exists_valuation_coord_eq_norm O F).imp fun _ ↦ le.trans_eq ∘ .symm,
    fun ⟨i, le⟩ ↦ le.trans (valuation_coord_le_norm i F)⟩

/-- Deck transformations fix the coordinates, so they do not change the norm. -/
theorem norm_translate_of_mem_deckGroup (hκ : κ ∈ T.deckGroup) :
    (ξ.translate κ).norm O = ξ.norm O := by
  simp only [norm, translate_apply, smul_coord_of_mem_deckGroup hκ]

/-- If the coordinates of `ξ'` are `c` times those of `ξ`, then `|ξ'| = |c| |ξ|`. -/
theorem norm_eq_mul {c : Ω} (coords : ∀ i, ξ' (T.coord i) = c * ξ (T.coord i)) :
    ξ'.norm O = O.valuation c * ξ.norm O :=
  (congrArg _ (funext coords)).trans (maxValue_smul ..)

variable (p O ξ) in
/-- The form `F`, of degree `j`, is divisible by `p ^ a` at the point `ξ`, for the valuation of `O`:
`|ξ F| ≤ |p| ^ a |ξ| ^ j`, where `|ξ|` is the largest valuation of a coordinate. For a point of norm
one this says that `p ^ a` divides the value in `O`. -/
def IsDivisibleAt (a j : ℕ) (F : T.formRing) : Prop :=
  O.valuation (ξ F) ≤ O.valuation p ^ a * ξ.norm O ^ j

/-- If `p ^ (a + b)` divides `p ^ b F` at a point, then `p ^ a` divides `F` there. -/
theorem IsDivisibleAt.of_pow_mul {a b j F} (dvd : ξ.IsDivisibleAt p O (a + b) j (p ^ b * F)) :
    ξ.IsDivisibleAt p O a j F :=
  have := ξ.charZero
  have pos : 0 < O.valuation p ^ b := by simp [zero_lt_iff, NeZero.ne p]
  le_of_mul_le_mul_left (by simpa [IsDivisibleAt, add_comm a, pow_add, mul_assoc] using dvd) pos

/-- If the rational automorphism `g` fixes `y`, its Hecke map multiplies the value at `y` of a form
of degree `i` by `j(g, y) ^ (k i)`, with `j` the factor of automorphy and `k` the weight. -/
theorem evalForm_hecke_smul_of_fixed (g : D.rationalGroup) (fixes : g.1 • y.1 = y.1) {i}
    {F : T.formRing} (hF : IsHomogeneous i F) : evalForm (y, 1) (Symmetry.hecke T g • F) =
      (D.automorphyFactor (g.1.1.map (↑)) y ^ T.weight) ^ i * evalForm (y, 1) F := by
  -- On the cone `g` takes `(y, j(g, y)ᵏ)` to `(y, 1)`.
  let j : ℂˣ := .mk0 _ (IsRealAut.automorphyFactor_ne_zero g.2 y.2)
  have image : coneAct T.weight g (y, j ^ T.weight) = (y, 1) :=
    Prod.ext (Subtype.ext fixes) (div_self' _)
  calc _ = evalForm (y, j ^ T.weight) F := by
        rw [← image, evalForm_coneAct, Symmetry.hecke_smul, inv_smul_smul]
    _ = _ := hF.evalForm_eq ..

/-! ### Inertia -/

/-- Let the deck map `κ` move the point `ξ` as an element `τ` of inertia does. Then it fixes the
residues of the forms that are integral at `ξ`: if `F` has degree `j` and `|ξ F| ≤ |ξ| ^ j`, then
`|ξ (κ F) - ξ F| < |ξ| ^ j`. -/
theorem IsMarking.valuation_smul_sub_lt {τ j F} (marking : ξ.IsMarking τ κ)
    (inertial : τ ∈ O.inertia (Ω ≃+* Ω)) (deck : κ ∈ T.deckGroup) (hF : IsHomogeneous j F)
    (le : O.valuation (ξ F) ≤ ξ.norm O ^ j) : O.valuation (ξ (κ • F) - ξ F) < ξ.norm O ^ j := by
  -- The ratio of `F` to a power `G` of the largest coordinate is integral, so `τ` fixes its
  -- residue.
  obtain ⟨b, largest⟩ := ξ.exists_valuation_coord_eq_norm O
  let G := T.coord b ^ j
  have unit : O.valuation (ξ G) = ξ.norm O ^ j := by rw [map_pow, map_pow, largest]
  have close : O.valuation (τ (ξ F / ξ G) - ξ F / ξ G) < 1 :=
    inertial _ (O.div_mem_of_valuation_le (le.trans_eq unit.symm))
  have moved : τ (ξ F / ξ G) = ξ (κ • F) / ξ G := by
    rw [marking.map_div hF (isHomogeneous_coord_pow b j), smul_pow',
      smul_coord_of_mem_deckGroup deck]
  rwa [moved, ← sub_div, map_div₀, unit, div_lt_one₀ (pow_pos norm_pos j)] at close

end Point

end HermitianDatum.CongruenceTower
