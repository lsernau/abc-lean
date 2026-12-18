import Lib.Automorphic.Holomorphic.VanishingIdeal
import Lib.Growth.Scale
import Lib.Hermitian.IntegralModel.WronskianChart
import Lib.Hermitian.Model.GaloisLie
import Lib.Padic.Place.Liouville
import Lib.Padic.Ring.Rationalization
import New.Period.TransfersVanishing
import New.Period.JetConditions.Defs
import New.Shimura.CanonicalTower.Existence

/-!
# Liouville's inequality for a form

This is the Liouville step of the interpolation determinant in the period bound; `Determinant.Main`
applies it to a minor. Let `y` be the algebraic point under study and `x` a point isogenous to it
modulo `p`. A form of small height that vanishes to high order at Hecke images of `x` is
`p`-adically very small at `y` (`TransfersVanishing`), so it vanishes at `y` by the classical height
inequality. `T` is a tower of models of arithmetic quotients of a hermitian symmetric domain, with
coordinates `θ`; it is canonical and has good reduction at a place `v` over `p`. Let `f` be a form
of degree `m` with `|f| ≤ ‖θ‖ ^ m` at all valuations, with no denominator, and `|f| ≤ 2 ^ e ‖θ‖ ^ m`
at all complex points (`IsDominatedForm`).

Main result (`TransfersVanishing.forcesZeroAt`): if `f` vanishes to order `3 X ^ 3 (e + m + 1)` at
the points of `heckeNeighbours`, it vanishes at `y`; here `X` bounds the degree and the height of
`y` and the constant of the transfer. Idea: `f` gives a homogeneous element `F` of the ring of forms
of all levels, a function on the cone over the domain. An automorphism of `ℂ` over the field of `y`
changes the values at `y` as some deck transformation `κ` of that ring does, and the zeros of `F` at
the neighbours give `κ • F` the zeros of the same order that the transfer asks for
(`GoodReduction.inv_smul_mem_vanishingIdeal`). So all conjugates of `f(y) / θᵢ(y) ^ m` over the
field of `y` are divisible at `v` by a power `p ^ a` too high for the height of a nonzero value.
-/

open Matrix Size

namespace HermitianDatum

open FiniteAdele
open GeneralLinearGroup (toAdelic)

variable {n d : ℕ} {D : HermitianDatum n}

namespace CongruenceTower

variable {T : D.CongruenceTower} {m p N : ℕ} {f : D.holomorphic} {F : T.formRing} {x y : D.domain}

/-! ### Conjugates of a form that the coordinates dominate -/

/-- Let the tower `T` be canonical, and let `f` be a form of some level and of degree `m` with
`|f| ≤ ‖θ‖ ^ m` at all valuations and `|f| ≤ 2 ^ e ‖θ‖ ^ m` at all complex points
(`IsDominatedForm`). Then `f` comes from a homogeneous element `F` of degree `m` of the ring of
forms over `ℚ̄` of all levels (`formRing`, graded by the degree in a variable `X`, so
`F = f X ^ m`), and the coordinates `θ_i X` dominate `F` with the same `e` and `m`
(`IntegrallyDominates`). -/
theorem IsDominatedForm.exists_isHomogeneous [T.IsCanonical] {e : ℕ}
    (hf : T.IsDominatedForm e m f) : ∃ F : T.formRing,
      IsHomogeneous m F ∧ formToHolomorphic F = f ∧ IntegrallyDominates e m T.coord F := by
  -- In the polynomials over the holomorphic functions the coordinates `θ_i X` dominate `f X ^ m`.
  have coord_eq (i) :
      toPolynomial (T.coord i) = .monomial 1 (D.holomorphicComponent T.θ i) :=
    (hasValues_coord i).toPolynomial_eq (T.isHolomorphic i)
  have scaled : IntegrallyDominates e m (toPolynomial <| T.coord ·) (.monomial m f) := by
    simpa only [coord_eq, mul_one] using hf.dominates.monomial_mul 1
  -- So it is integral over the ring of forms. It has a level, and is therefore in that ring.
  have integral : IsIntegral T.formRing (Polynomial.monomial m f) :=
    scaled.isIntegral_of_forall_isIntegral fun _ ↦ isIntegral_algebraMap
  have mem : Polynomial.monomial m f ∈ D.congruenceForms T.weight :=
    mem_congruenceForms_of_isIntegral hf.hasLevel integral
  exact ⟨⟨_, mem⟩, ⟨f, rfl⟩, Polynomial.eval_monomial.trans (by simp),
    .of_map (f := toPolynomial) Subtype.val_injective scaled⟩

variable (T) in
/-- The set `Z` *forces* dominated forms *to vanish* at `y` with the slope `c`: a form of degree `m`
and logarithmic height `e` (`IsDominatedForm`) with zeros of order `c (e + m + 1)` at the points of
`Z` is zero at `y`. The model is an integer polynomial of degree `m` and height `2 ^ e` with a zero
of high order at an integer congruent to `0` modulo `p`: its constant term is divisible by a power
of `p` that exceeds it. This is all that the determinant reads of the isogeny. -/
def ForcesZeroAt (c : ℕ) (Z : Set D.domain) (y : D.domain) : Prop :=
  ∀ e m f, T.IsDominatedForm e m f →
    (∀ z ∈ Z, f ∈ D.vanishingIdeal z (c * (e + m + 1))) → f.1 y = 0

variable [Fact p.Prime] {v : PadicPlace p} {a b e X : ℕ} {w : T.K} {K : IntermediateField ℚ ℂ}

variable (T) in
/-- The *neighbours* of the Galois conjugates of `x` along the level structure `w`: the points at
which a form has to vanish for `TransfersVanishing` to apply to it. For an elliptic curve with level
structure, think of the curves joined to a conjugate of it by a `p`-power isogeny of bounded degree.
The points are the `α x'`. Here `x'` is a Galois conjugate of `x`, which enters because conjugating
a form moves its zeros, and `u₀` is its *marking*, the adelic matrix by which the automorphism of
`ℂ` moves level structures. The Hecke map `α` has denominator `b` and is congruent to `w u₀⁻¹`
modulo `N` at all primes `l ≠ p`: a congruence, not an equation, as the rational map `α` only
approximates an adelic one. The results below hold for every `N > 0`. -/
def heckeNeighbours (p b N : ℕ) [Fact p.Prime] (w : T.K) (x : Fin n → ℝ) : Set D.domain :=
  {z | ∃ φ x' u₀, T.Marking φ x x' u₀ ∧ ∃ α : GL (Fin n) ℚ, D.IsHecke b α ∧ z.1 = α • x' ∧
    FiniteAdele.away p (toAdelic α * (u₀ * w⁻¹).1) ∈ FiniteAdele.congruenceSubgroup _ N}

variable [NeZero N] [T.IsCanonical]

open Point in
/-- **Zeros at the Hecke neighbours give zeros at the images under symmetries.** Let the tower have
good reduction at a place over `p`, and let the homogeneous form `F` vanish to order `d` at the
points of `heckeNeighbours`. Let `χ` be a *symmetry* of denominator `b`: a Hecke map times a deck
transformation, that is, times an automorphism of the ring of forms that fixes the coordinates. Let
its adelic matrix be `w` away from `p`. Then `F` vanishes to order `d` at the point `χ x`, that is,
`χ⁻¹ • F` does at `x`. This is what `TransfersVanishing` asks of `F`. -/
theorem GoodReduction.inv_smul_mem_vanishingIdeal (r : T.GoodReduction v) (b_pos : 0 < b)
    (hF : IsHomogeneous m F)
    (order : ∀ z ∈ T.heckeNeighbours p b N w x, formToHolomorphic F ∈ D.vanishingIdeal z d)
    {χ : T.Symmetry} (den : HasDenominator b χ.adelicMatrix)
    (away_eq : FiniteAdele.away p χ.adelicMatrix = FiniteAdele.away p w) :
    formToHolomorphic (χ⁻¹ • F) ∈ D.vanishingIdeal x d := by
  -- A conjugate `φ ξ` of the point `ξ = χ x` fixes the constants. So it is a point `z` of the cone,
  -- translated by some `ν` of level `N M`, with `M` a level of `F`.
  let ξ := (ofCone (x, 1)).translate χ⁻¹
  obtain ⟨φ, constants : ∀ a : algebraicClosure ℚ ℂ, ξ.map (φ : ℂ →+* ℂ) (algebraMap _ _ a) = a⟩ :=
    Complex.exists_ringEquiv_apply_eq (ξ.1.comp (algebraMap (algebraicClosure ℚ ℂ) _))
      (algebraMap _ ℂ)
  obtain ⟨M, M_pos, level : HasLevel M F⟩ := exists_hasLevel F
  obtain ⟨z, ν, deep, values⟩ :=
    exists_eq_evalForm_smul constants (ξ.map (φ : ℂ →+* ℂ)).2 (mul_pos (NeZero.pos N) M_pos)
  -- With `ψ = ν χ`, the point `z` is the conjugate of `ψ x`.
  let ψ : T.Symmetry := .adelicHecke ν * χ
  have conjugate : ((ofCone (x, 1)).translate ψ⁻¹).map φ = ofCone z := Point.ext fun G ↦ by
    simpa [ξ, ψ, mul_smul, ← map_inv] using! values (ν⁻¹ • G)
  have hν : ν.1 ∈ FiniteAdele.congruenceSubgroup _ N :=
    FiniteAdele.congruenceSubgroup_anti (dvd_mul_right ..) deep
  -- Write `ψ = α κ` with `α` rational. The deck transformation `κ` marks `φ` from `x` to `α⁻¹ z`.
  obtain ⟨α, κ, deck, product⟩ := ψ.exists_eq_hecke_mul_deckGroup
  let x' := coneAct T.weight α⁻¹ z
  have moves : ((ofCone x').translate κ).IsMultiple ((ofCone (x, 1)).map φ) := by
    rw [← translate_hecke, ← translate_mul, ← product, ← conjugate]
    exact IsScalarMultiple.of_forall_eq (by simp)
  obtain ⟨u₀, marking : T.Marking φ x x'.1 u₀, κ_eq⟩ := moves.exists_marking deck
  -- So `α = ν χ u₀⁻¹ ≡ w u₀⁻¹` away from `p`, and `z = α x'` is a neighbour.
  have α_eq : toAdelic α.1 = ν.1 * χ.adelicMatrix * u₀⁻¹.1 := by
    simpa [ψ, κ_eq, eq_mul_inv_iff_mul_eq] using! congr(($product).adelicMatrix).symm
  have hecke : D.IsHecke b α.1 :=
    ⟨b_pos, α.2, α_eq ▸ (den.mul_left_of_mem hν).mul_right_of_mem u₀⁻¹.2.2⟩
  have neighbour : z.1 ∈ T.heckeNeighbours p b N w x :=
    ⟨φ, x'.1, u₀, marking, α, hecke, (smul_inv_smul ..).symm,
      by simpa [α_eq, away_eq, mul_assoc] using away_mem_congruenceSubgroup hν⟩
  -- Markings keep orders: the order passes from `z` to `ψ x`, and to `χ x` because `ν` fixes `F`.
  have fixed : (.adelicHecke ν : T.Symmetry) • F = F :=
    level ν (FiniteAdele.congruenceSubgroup_anti (dvd_mul_left ..) deep)
  have same : χ⁻¹ • F = ψ⁻¹ • F := by simp [ψ, mul_smul, inv_smul_eq_iff.2 fixed.symm]
  rw [same]
  exact smul_mem_vanishingIdeal v (φ := φ) (conjugate ▸ isMultiple_ofCone) hF (order z.1 neighbour)

variable (transfer : T.TransfersVanishing v b w x y) (b_pos : 0 < b) (r : T.GoodReduction v)
include transfer b_pos r

/-- **Zeros of high order make all conjugates of a value divisible.** Let zeros near `x` give
divisibility by `p` at `y`, at the place `v` of good reduction over `p` and with the constant `b`
(`TransfersVanishing`). Let `y` be defined over `K`. Let a form `F` of degree `m` be bounded by the
`m`-th power of the coordinates at all valuations (`IntegrallyDominates`), and let it vanish to
order `b (m + a)` at the neighbours along `u w` (`heckeNeighbours`), for each marking `u` at `y` of
an automorphism of `ℂ` over `K`; such a `u` conjugates the form. Then, for some coordinate
`θᵢ(y) ≠ 0`, every conjugate over `K` of `F(y) / θᵢ(y) ^ m` is divisible by `p ^ a` at `v`. -/
theorem TransfersVanishing.exists_conjugate_div_pow_mem_ring (hy : T.IsDefinedOver K y)
    (hF : IsHomogeneous m F) (dominates : IntegrallyDominates e m T.coord F)
    (order : ∀ u ∈ T.galoisImage K y, ∀ z ∈ T.heckeNeighbours p b N (u * w) x,
      formToHolomorphic F ∈ D.vanishingIdeal z (b * (m + a))) :
    ∃ i, T.θ y i ≠ 0 ∧ ∀ φ : Gal(ℂ/K),
      φ (evalForm (y, 1) F / T.θ y i ^ m) / p ^ a ∈ v.ring := by
  -- Take a coordinate that is largest at `v`.
  let ξ : T.Point ℂ := Point.ofCone (y, 1)
  have coord (j) : ξ (T.coord j) = T.θ y j := by simp [ξ, Point.ofCone_coord]
  obtain ⟨i, largest⟩ := ξ.exists_valuation_coord_eq_norm v.ring
  rw [coord] at largest
  refine ⟨i, fun zero ↦ ξ.norm_ne_zero (O := v.ring) (by simp [← largest, zero]), fun φ ↦ ?_⟩
  -- Let `κ` be the deck transformation given by the marking `u` of `φ` at `y`. The form `κ • F` is
  -- integral and vanishes at the neighbours of `x`, so it is divisible by `p ^ a` at `y`.
  let u := hy.markingHom φ
  obtain ⟨⟨κ, deck⟩, κ_eq : κ.adelicMatrix = u.1, moves⟩ :=
    exists_map_div_eq_of_marking (hy.marking_markingHom φ)
  have integral : κ • F ∈ T.allIntegralForms v := mem_allIntegralForms_iff.2 fun J ↦
    (dominates.map (J.ξ.translate κ).toRingHom).isIntegral_of_forall_isIntegral fun j ↦ by
      simpa [smul_coord_of_mem_deckGroup deck] using!
        isIntegral_algebraMap (x := J.coordinate v j)
  have divisible : ξ.IsDivisibleAt p v.ring a m (κ • F) := by
    refine transfer m a _ integral (hF.smul κ) fun χ den away_eq ↦ ?_
    have den' : HasDenominator b (κ⁻¹ * χ).adelicMatrix := den.mul_left_of_mem (inv_mem deck)
    simpa [mul_smul, -map_smul] using r.inv_smul_mem_vanishingIdeal b_pos hF
      (order u⁻¹ (inv_mem (hy.markingHom_mem_galoisImage φ))) den' (by simp [κ_eq, away_eq])
  -- The value of `κ • F` gives the conjugate.
  have ratio : φ (evalForm (y, 1) F / T.θ y i ^ m) = ξ (κ • F) / T.θ y i ^ m :=
    moves i hF
  rw [ratio, div_div, ← v.ring.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀
    (by simpa [Point.IsDivisibleAt, largest, mul_comm] using divisible) zero_le

/-- **Liouville's inequality for a form.** Let the tower have good reduction at the place `v` over
`p`. Let zeros of order `b (m + a)` at the neighbours of `x` give `|F(y)| ≤ |p| ^ a ‖θ(y)‖ ^ m` at
`v`, for integral forms `F` of degree `m` (`TransfersVanishing`). Let `y` be defined over `K`, and
let `X` bound `b`, `[K : ℚ]` and the height of `y`. Then the neighbours along the `u w`, for `u` in
the Galois image at `y` (`heckeNeighbours`, for any one `N > 0`), force dominated forms to vanish at
`y`, with the slope `3 X ^ 3` (`ForcesZeroAt`). -/
theorem TransfersVanishing.forcesZeroAt (b_le : b ≤ X) (hy : T.DegreeHeightLE K y X) {c}
    (le : 3 * X ^ 3 ≤ c) :
    T.ForcesZeroAt c (⋃ u ∈ T.galoisImage K y, T.heckeNeighbours p b N (u * w) x) y := by
  -- Let `f` be dominated and not zero at `y`. Its order is at least `b (m + a)`, for `a = A + 1`.
  intro e m f hf vanishes
  by_contra ne
  let A := 2 * X * (e + m * X)
  have order : b * (m + (A + 1)) ≤ c * (e + m + 1) :=
    calc _ ≤ X ^ 1 * (m + 1) + 2 * X ^ 2 * e + 2 * X ^ 3 * m := by
          grw [b_le]
          lia
      _ ≤ X ^ 3 * (m + 1) + 2 * X ^ 3 * e + 2 * X ^ 3 * m := by gcongr <;> omega
      _ ≤ _ := by grw [← le]; lia
  -- The form is given by an element `F` of the ring of forms, with the same orders. So all
  -- conjugates of some `z = F(y) / θᵢ(y) ^ m` are divisible by `p ^ a`.
  have := hy.finiteDimensional
  obtain ⟨F, hF, rfl, growth : IntegrallyDominates e m T.coord F⟩ := hf.exists_isHomogeneous
  rw [formToHolomorphic_apply] at ne
  obtain ⟨i, θ_ne, divisible⟩ := transfer.exists_conjugate_div_pow_mem_ring b_pos r
    hy.toIsDefinedOver hF growth fun u hu z hz ↦
      Ideal.pow_le_pow_right order (vanishes z (Set.mem_iUnion₂_of_mem hu hz))
  let z := evalForm (y, 1) F / T.θ y i ^ m
  have z_ne : z ≠ 0 := div_ne_zero ne (pow_ne_zero m θ_ne)
  -- But `z` has a small height, so `a ≤ A`; the factor `2` comes from `log p ≥ 1 / 2`.
  let ratio (j) := T.θ y j / T.θ y i
  have value : IntegrallyDominates e m ratio z := integrallyDominates_div growth y i
  obtain ⟨algebraic, height_le : NumberField.absLogHeight₁ z ≤
      m * NumberField.affineAbsLogHeight ratio + e * Real.log 2⟩ :=
    value.isIntegralOfGrowth.isAlgebraic_and_absLogHeight₁_le (hy.hasRatiosIn · i)
  have ratio_le : NumberField.affineAbsLogHeight ratio ≤ X :=
    (NumberField.absLogHeight_eq_affineAbsLogHeight_div θ_ne).ge.trans hy.height_le
  have half : 1 / 2 ≤ Real.log p := by
    grw [← (Fact.out : p.Prime).two_le, Nat.cast_two, ← Real.log_two_gt_d9]
    norm_num
  have liouville : (A + 1 : ℕ) * Real.log p ≤ Module.finrank ℚ K * NumberField.absLogHeight₁ z :=
    v.liouville_inequality K algebraic z_ne divisible
  have absurd : (A + 1 : ℕ) * (1 / 2 : ℝ) ≤ X * (m * X + e * 1) := by
    grw [half, liouville, height_le, ratio_le, Real.log_two_le_one, hy.finrank_le]
  push_cast [A] at absurd
  linarith

end CongruenceTower

end HermitianDatum
