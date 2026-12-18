import Lib.Hermitian.Adele.Denominator
import Lib.Hermitian.Adele.Image
import Lib.Hermitian.Datum.Subdatum
import Lib.Hermitian.Thick.Net
import Lib.Hermitian.Cusp.Descent
import Lib.Lie.Lattice.Genus

/-!
# Finiteness of the class number

This file proves that the automorphism group of a hermitian datum has finite class number, in the
form of a bound for denominators. `D` is a hermitian datum: a Lie algebra `𝔤` on `ℤⁿ` with a point
of a Hermitian symmetric domain, in the role of an adjoint Shimura datum. An adelic matrix `a` has
*denominator* `d` if `d a` and `d a⁻¹` are integral at every prime.

There is `d > 0` such that every automorphism of `𝔤` over the finite adeles, multiplied by a
suitable rational automorphism of the domain, has denominator `d`
(`exists_uniform_denominator_mod_rationalGroup`). The same holds for the automorphisms that commute
with the *marks* of a slice `X ∩ (y + U_ℝ)`, rational matrices that commute with `U`; a rational
automorphism of the domain that commutes with them preserves the slice
(`IsMarkedSlice.exists_uniform_denominator`). Such an adelic automorphism takes `𝔤` to a lattice
of the same genus, for which the slice has marks of the same size; so it has a thick point, and a
short basis there is *reduced*: the structure constants are small, and the marks lie in a fixed
finite set (`IsMarkedSlice.exists_reduced_basis_of_mem_autGroup`). Reduced bases fall into finitely
many classes. The results are used in `Lib.Hermitian.Adele.StrongApproximation` and
`New.Period.GaloisImage.Tate`.

Reference: Borel, Some finiteness properties of adele groups over number fields, 1963, Thm 5.1;
Platonov, Rapinchuk, Algebraic Groups and Number Theory, 1994.
-/

open Matrix FiniteAdele Pointwise

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ} {U : Submodule ℚ (Fin n → ℚ)}
  {σ : GrowthScale} {s X : ℕ} {M : Option (Fin n) → Matrix (Fin n) (Fin n) ℚ}

/-- An isomorphism `g` of hermitian data conjugates marks of size `X` of the slice of `U` through
`y` (`IsMarkedSlice`) to marks of the slice of `g U` through `g y`, if the new denominators are at
most `X`. -/
theorem IsMarkedSlice.map (hM : D.IsMarkedSlice U y M X) {D' : HermitianDatum n}
    {g : GL (Fin n) ℚ} (hg : D.IsMorphism D' (g.1.map (↑)))
    (den_le : ∀ j, (g.1 * M j * g⁻¹.1).den ≤ X) :
    D'.IsMarkedSlice (U.map g.1.mulVecLin) (g.1.map (↑) *ᵥ y) (g.1 * M · * g⁻¹.1) X := by
  let G := g.map (algebraMap ℚ ℝ)
  have hom : D.IsHom D'.toLieLattice G.1 := hg.isHom
  have hU' := hg.isNormalisedSubalgebra_map hM.1
  refine ⟨hU', fun j ↦ ?commute, den_le, fun j v ↦ ?norm, ?proj, ?ad⟩
  case commute =>
    rintro _ ⟨a, ha, rfl⟩
    exact (hg.isHom_rat.mulVec_mem_commutant_iff g.isUnit (g.mk_semiconjBy _)).2
      (hM.le_commutant j ha)
  case norm =>
    -- The map `g` is an isometry of the Hodge norms.
    have isometry (w) : D.hodgeNormSq y w = D'.hodgeNormSq (G.1 *ᵥ y) (G.1 *ᵥ w) :=
      (hom.hodgeNormSq_mulVec G.isUnit y w).symm
    simpa [isometry, map_mul_ratCast, mul_assoc, -coe_units_inv] using! hM.norm_le j (G⁻¹.1 *ᵥ v)
  case proj => exact hM.proj_eq ▸ LieLattice.conj_proj hg.isHom_rat U
  case ad =>
    -- Conjugation by `g` is linear and takes `ad c` to `ad (g c)`.
    obtain ⟨c, congruent, ad_mem⟩ := hM.exists_ad_mem
    refine ⟨G.1 *ᵥ c, (U.realSpan_map _).ge ⟨_, congruent, map_sub _ y c⟩, ?_⟩
    rw [hom.ad_mulVec_eq_conj c G.mul_inv]
    simpa [spanOver, ← Set.range_comp', -coe_units_inv] using!
      Submodule.apply_mem_span_image_of_mem_span (LinearMap.mulLeftRight ℝ (G.1, G⁻¹.1)) ad_mem

/-- **Every lattice of the genus has a reduced basis.** Let the discriminant of `𝔤` and the marks
`M j` of the slice of `U` through `y` be at most `σ s`, and let the rank have `3 ^ n ≤ σ.dim s`
(`DiscrLE`). There is a finite set `T` of rational
matrices such that, for each adelic automorphism `a` that commutes with the marks, the lattice
`a⁻¹ 𝔤` has a basis `β` with structure constants at most `σ (s + 40)`, and with all `β⁻¹ (M j) β`
in `T`. -/
theorem IsMarkedSlice.exists_reduced_basis_of_mem_autGroup (hM : D.IsMarkedSlice U y M (σ s))
    (disc : D.DiscrLE σ s) :
    ∃ T : Finset (Matrix (Fin n) (Fin n) ℚ), ∀ a ∈ D.autGroup FiniteAdele,
      (∀ j, Commute ((M j).map ofRat) a.1) →
      ∃ β : GL (Fin n) ℚ, a * β.toAdelic ∈ FiniteAdele.congruenceSubgroup _ 1 ∧
        (∃ L : LieLattice n, L.IsHom D.toLieLattice β.1 ∧ L.SizeLE (σ (s + 40))) ∧
        ∀ j, β⁻¹.1 * M j * β.1 ∈ T := by
  obtain ⟨T, -, mem_T⟩ :=
    exists_finset_conj_mem_of_isShortBasis (disc.mono (s.le_add_right 30)).dim_le
  refine ⟨T, fun a aut keeps ↦ ?_⟩
  -- The lattice has a basis `β` and no larger discriminant. Let `D'` be the datum in this basis.
  obtain ⟨β, level : a * β.toAdelic ∈ FiniteAdele.congruenceSubgroup _ 1, L,
      hom : L.IsHom D.toLieLattice β.1, det_le⟩ := D.isKilling.exists_isHom_det_le aut
  have inv : D.IsHom L β⁻¹.1 := hom.of_mul_eq_one β.mul_inv
  have real : D.IsHom L (β⁻¹.1.map ((↑) : ℚ → ℝ)) := inv.map (Rat.castHom ℝ)
  let D' : HermitianDatum n := ⟨L, β⁻¹.1.map (↑) *ᵥ y,
    real.mulVec_mem_periodPoints (mem_periodPoints hM.mem) (β⁻¹.map (Rat.castHom ℝ)).isUnit⟩
  have disc' : D'.DiscrLE σ s := ⟨disc.pow_le, det_le.trans disc.natAbs_det_le⟩
  -- As `a` commutes with the marks, they are the same in the bases `β` and `a β`. So they keep
  -- their denominators, and the slice is small in `D'`.
  have conj (j) :
      SemiconjBy (a * β.toAdelic).1 ((β⁻¹.1 * M j * β.1).map ofRat) ((M j).map ofRat) :=
    (keeps j).symm.semiconjBy.mul_left
      ((β⁻¹.mk_semiconjBy _).units_inv_symm_left.map ofRat.mapMatrix)
  have hM' := hM.map (D' := D') (real.isMorphism hM.mem base_mem_domain)
    fun j ↦ ((conj j).den_eq level).ge.trans (hM.den_le j)
  -- So the descent from the base point of `D'` runs along `U` (`mem`) and ends at a thick point
  -- `c.x`, at the cost of `30` levels. A basis `P` that is short there costs `8` more; in it
  -- the structure constants cost `2` more, and the marks lie in `T`. Take `β P`.
  obtain ⟨κ, thick⟩ := exists_isThick hM'.mem
  obtain ⟨c, mem, -⟩ := IsSmallSlice.exists_cuspPosition_of_isThick ⟨disc', _, hM'⟩ thick
  obtain ⟨P, hP : D'.IsShortBasis P c.x (σ (s + 38))⟩ :=
    c.isThick.exists_isShortBasis (disc'.mono le_self_add)
  obtain ⟨L', hom' : L'.IsHom L P.1, size⟩ :=
    hP.exists_isHom_structureConstants_le (disc.mono le_self_add).dim_le
  replace hM' := (hM'.of_mem_slice (c.mem_slice hM'.1 mem)).mono (σ.mono (s.le_add_right 30))
  refine ⟨β * P.toRat, ?_, ⟨L', hom.mul (hom'.map _), size⟩, fun j ↦ ?_⟩
  · rw [map_mul, ← mul_assoc]
    exact mul_mem level (toRat_toAdelic_mem_congruenceSubgroup_one P)
  · simpa [mul_assoc, -coe_units_inv] using mem_T hP (hM'.den_le j) (hM'.norm_le j)

/-- **Finiteness of the class number**, for the automorphisms that keep the marks of a slice. There
is `d > 0` such that each automorphism `a` of `𝔤` over the finite adeles that commutes with the
marks has a rational automorphism `α` that keeps the slice and makes `d a α` and `d (a α)⁻¹`
integral. -/
theorem IsMarkedSlice.exists_uniform_denominator (hM : D.IsMarkedSlice U y M X) :
    ∃ d > 0, ∀ a ∈ D.autGroup FiniteAdele, (∀ j, Commute ((M j).map ofRat) a.1) →
      ∃ α ∈ D.rationalGroup ⊓ MulAction.stabilizer _ (D.slice U y),
        HasDenominator d (a * α.toAdelic) := by
  -- Give the lattice of each `a` a reduced basis `β a`. Up to the automorphisms of the domain that
  -- keep the marks, these have finitely many representatives `β b`, of a common denominator `d`.
  let σ := Size.𝒮
  obtain ⟨s, disc, X_le⟩ := ((D.eventually_discrLE σ).and (σ.eventually_le X)).exists
  obtain ⟨T, bases⟩ := (hM.mono (mod_cast X_le)).exists_reduced_basis_of_mem_autGroup disc
  let A := {a ∈ D.autGroup FiniteAdele | ∀ j, Commute ((M j).map ofRat) a.1}
  choose! β (integral : ∀ a ∈ A, a * (β a).toAdelic ∈ FiniteAdele.congruenceSubgroup _ 1)
    (size : ∀ a ∈ A, ∃ L : LieLattice n, L.IsHom D.toLieLattice (β a).1 ∧ L.SizeLE (σ (s + 40)))
    (few : ∀ a ∈ A, ∀ j, (β a)⁻¹.1 * M j * (β a).1 ∈ T)
    using fun a (ha : a ∈ A) ↦ bases a ha.1 ha.2
  -- The structure constants are bounded and the marks in the basis `β a` lie in the finite set `T`.
  let marks (a) (j) := (β a)⁻¹.1 * M j * (β a).1
  obtain ⟨S, -, -, classes : ∀ a ∈ A, ∃ b ∈ S, ∃ γ ∈ (⊤ : Subgroup D.rationalGroup),
      γ * β a = β b ∧ marks b = marks a⟩ :=
    exists_finset_small_bases (Rat.castHom ℝ) (K := D.rationalGroup)
      (disc.mono (s.le_add_right 40)).dim_le (fun _ ↦ .rfl) ⊤ size
      fun a ha ↦ Fintype.mem_piFinset.2 (few a ha)
  obtain ⟨d, pos, den : ∀ b : S, HasDenominator d (β b)⁻¹.toAdelic⟩ :=
    exists_forall_hasDenominator fun b : S ↦ (β b)⁻¹.toAdelic
  refine ⟨d, pos, fun a aut keeps ↦ ?_⟩
  -- Let `b` represent `a`, with `β b = γ (β a)`. Then `γ` commutes with the marks.
  obtain ⟨b, hb, γ, -, basis, same⟩ := classes a ⟨aut, keeps⟩
  have commute (j) : γ.1.1 * M j = M j * γ.1.1 := by
    simpa [← basis, marks, mul_assoc, -coe_units_inv] using
      congr((β b).1 * $same j * (β a)⁻¹.1).symm
  refine ⟨γ.1⁻¹, inv_mem ⟨γ.2, hM.image_slice_eq γ.2 commute⟩, ?_⟩
  -- In `a γ⁻¹ = (a β a) (β b)⁻¹` the first factor is integral with integral inverse.
  simpa [← basis, mul_assoc] using (den ⟨b, hb⟩).mul_left_of_mem (integral a ⟨aut, keeps⟩)

variable (D) in
/-- **Finiteness of the class number.** There is `d > 0` such that, for every automorphism `a` of
`𝔤` over the finite adeles, `a α` has denominator `d` for some rational automorphism `α` of the
domain. -/
theorem exists_uniform_denominator_mod_rationalGroup : ∃ d > 0, ∀ a ∈ D.autGroup FiniteAdele,
    ∃ α : D.rationalGroup, HasDenominator d (a * α.1.toAdelic) := by
  -- The whole domain is a slice, marked by the projection onto `𝔤`, which is the identity.
  have marked : D.IsMarkedSlice ⊤ D.base (fun _ ↦ D.proj ⊤) (D.den ⊤) :=
    (isNormalisedSubalgebra_top D.base_mem_domain).isMarkedSlice (by simp)
  obtain ⟨d, pos, classes⟩ := marked.exists_uniform_denominator
  refine ⟨d, pos, fun a ha ↦ ?_⟩
  obtain ⟨α, ⟨rational, -⟩, den⟩ := classes a ha (by simp [proj_top])
  exact ⟨⟨α, rational⟩, den⟩

end HermitianDatum

