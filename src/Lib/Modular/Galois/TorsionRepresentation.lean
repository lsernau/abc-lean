import Definitions.EllipticCurve.GaloisAction
import Lib.Field.Automorphism.Complex
import Lib.Group.Dickson
import Lib.Modular.Galois.Matrix

/-!
# The Galois representation on torsion and the Fricke functions

This file compares the Galois representation on the `N`-torsion of an elliptic curve `W` over a
field `F ⊆ ℂ` with the action of `Aut(ℂ / F)` on the values of modular functions of level `N`. In
the main result `K` is the algebraic closure of `F`. A torsion basis is an isomorphism from
`(ℤ / N) ^ 2` onto the `N`-torsion.

If `W` has no complex multiplication and `τ` has the invariant `j` of `W`, each `σ` acts on the
values at `τ` through a matrix in the image `torsionImage` of `Gal(K/F)` in one torsion basis
(`exists_torsionRep`). Indeed `W(ℂ) = ℂ / (ℤ + ℤ τ)`, and the abscissae of the torsion points are,
up to an affine map over `F`, the values at `τ` of the Fricke functions `E₄ E₆ ℘ / Δ`. The result is
used in `New.Corollaries.Serre.Reduction`.

Let `F` be a number field of degree `d` and `p` a prime. An image that contains `SL₂(𝔽_p)` is
everything if `p` is unramified in `F` (`eq_top_of_ker_det_le`). For `p > 2 d` and without complex
multiplication, it contains `SL₂(𝔽_p)` if the image of an isogenous curve over its field of moduli
does (`ker_det_le_of_isIsogeny`): a power of each transvection, with exponent prime to `p`, comes
from an automorphism over `F`, and a cyclic isogeny intertwines the two Galois actions up to sign.

Reference: Shimura, Introduction to the Arithmetic Theory of Automorphic Functions, 1971, ch. 6;
Lang, Elliptic Functions, 1973, ch. 6.
-/

open UpperHalfPlane Matrix Modular ModularForm Real WeierstrassCurve.Affine
open scoped MatrixGroups Classical

namespace WeierstrassCurve

variable {F : Type} [Field F] {W : WeierstrassCurve F} {N : ℕ}

/-- The group of the matrices through which an element of the absolute Galois group acts on the
points `e v`. For a basis `e` of the `N`-torsion it is the image of the Galois representation. -/
def torsionImage (e : (Fin 2 → ZMod N) →+ W.GeometricPoint) :
    Subgroup (GL (Fin 2) (ZMod N)) where
  carrier := {A | ∃ g, ∀ v, W.galoisAction g (e v) = e (A • v)}
  one_mem' := ⟨1, fun v => by
    rw [one_smul]
    cases e v <;> rfl⟩
  mul_mem' := fun ⟨g, hg⟩ ⟨h, hh⟩ => ⟨g * h, fun v => by
    rw [mul_smul, ← hg, ← hh]
    cases e v <;> rfl⟩
  inv_mem' {A} := fun ⟨g, hg⟩ => ⟨g⁻¹, (MulAction.surjective A).forall.2 fun v => by
    rw [inv_smul_smul, ← hg]
    cases e v <;> simp [galoisAction, Point.map_some, ← Point.zero_def]⟩

variable [Algebra F ℂ] (f : AlgebraicClosure F →ₐ[F] ℂ) [NeZero N]

/-- A point of `W(ℂ)` whose conjugates under `Aut(ℂ / F)` lie in a countable set is defined over the
algebraic closure of `F`. -/
theorem mem_range_map_of_countable {T : (W.baseChange ℂ).toAffine.Point} {s} (hs : Set.Countable s)
    (mem : ∀ σ : Gal(ℂ/F), Point.map (W' := W) (σ : ℂ →ₐ[F] ℂ) T ∈ s) :
    T ∈ (Point.map (W' := W) f).range := by
  rcases T with _ | @⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  let coord (i : Fin 2) : (W.baseChange ℂ).toAffine.Point → ℂ
    | .zero => 0
    | .some x y _ => ![x, y] i
  have coord_mem (i : Fin 2) : ![x, y] i ∈ f.range := by
    have algebraic : IsAlgebraic F (![x, y] i) :=
      Complex.isAlgebraic_of_countable_conjugates (hs.image (coord i))
        fun σ => ⟨_, mem σ, by fin_cases i <;> rfl⟩
    exact algebraic.isIntegral.mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _) f
  obtain ⟨x, rfl⟩ := coord_mem 0
  obtain ⟨y, rfl⟩ := coord_mem 1
  exact ⟨.some x y ((baseChange_nonsingular (W := W) f.injective x y).1 h), rfl⟩

/-- A basis of the `N`-torsion of `W(ℂ)` is the image of a basis over the algebraic closure of
`F`. -/
theorem IsTorsionBasis.exists_map_eq {e₀ : (Fin 2 → ZMod N) →+ (W.baseChange ℂ).toAffine.Point}
    (he₀ : IsTorsionBasis e₀) :
    ∃ e, IsTorsionBasis e ∧ ∀ a, Point.map (W' := W) f (e a) = e₀ a := by
  -- The conjugates of a torsion point are among the finitely many torsion points. So the range of
  -- the map on points contains the torsion. The map is injective, so `e₀` factors through it.
  obtain ⟨injective₀, mem_range₀⟩ := he₀
  have injective := Point.map_injective (W' := W) f
  have mem (a) : e₀ a ∈ (Point.map (W' := W) f).range :=
    mem_range_map_of_countable f (Set.countable_range e₀) fun σ => mem_range₀ _ <| by
      simp only [← map_nsmul, ZModModule.char_nsmul_eq_zero, map_zero]
  let e := (AddMonoidHom.ofInjective injective).symm.toAddMonoidHom.comp (e₀.codRestrict _ mem)
  have he (a) : Point.map (W' := W) f (e a) = e₀ a :=
    AddMonoidHom.apply_ofInjective_symm injective _
  refine ⟨e, ⟨fun a b hab => injective₀ (by rw [← he, hab, he]), fun T hT => ?_⟩, he⟩
  obtain ⟨a, ha⟩ := mem_range₀ (Point.map (W' := W) f T) (by rw [← map_nsmul, hT, map_zero])
  exact ⟨a, injective ((he a).trans ha)⟩

/-- Let `τ` have no complex multiplication, and let a change of variables with the scaling `u` take
its curve to `W` over `ℂ`, so that the torsion point `a` has the abscissa `℘ₐ(τ) / u ^ 2 - b₂ / 12`.
If `σ ∈ Aut(ℂ / F)` acts on the values at `τ` of the modular functions through the matrix `M`
(`IsGaloisMatrix`), then it takes `℘ₐ(τ) / u ^ 2` to the number with the index `M a`. -/
theorem map_torsionValue_div {τ : ℍ} {C : VariableChange ℂ}
    (hC : C • weierstrassCurve τ = W.baseChange ℂ) (hτ : NonCM τ) {σ : Gal(ℂ/F)} {M : MatMod N}
    (hM : IsGaloisMatrix σ τ τ M) (a) :
    σ (torsionValue N a τ / C.u.1 ^ 2) = torsionValue N (M *ᵥ a) τ / C.u.1 ^ 2 := by
  -- They are the values of the Fricke function `E₄ E₆ ℘ₐ / Δ`, up to a factor `κ ≠ 0` in `F`.
  let κ := algebraMap F ℂ ((6 * N) ^ 2 * W.c₄ * W.c₆ / W.Δ)
  have κ_eq : κ = (6 * N) ^ 2 * (E₄ τ * E₆ τ) / discriminant τ * C.u.1 ^ 2 := by
    simp only [κ, map_div₀, map_mul, ← map_c₄, ← map_c₆, ← map_Δ]
    simp [← baseChange.eq_1, ← hC, variableChange_c₄, variableChange_c₆, variableChange_Δ,
      map_ofNat]
    field
  have κ_ne : κ ≠ 0 := by
    simp [κ_eq, NeZero.ne, discriminant_ne_zero, mul_ne_zero_iff.1 hτ.E₄_mul_E₆_ne_zero]
  obtain ⟨fricke, mem, fricke_eq⟩ :=
    (torsionForm_mem_arithmeticForms a).exists_apply_eq_mul_div 1 1 1 rfl
  have value (Y) : fricke Y τ = κ * (torsionValue N (Y *ᵥ a) τ / C.u.1 ^ 2) := by
    simp [fricke_eq, κ_eq, field, -mulVec_fin_two]
  have conj : σ (fricke 1 τ) = fricke M τ := hM _ mem
  rwa [value, value, one_mulVec, map_mul, σ.commutes, mul_right_inj' κ_ne] at conj

/-- **The Galois image on the torsion contains a Galois matrix for each automorphism.** Let `W` be
an elliptic curve over `F ⊆ ℂ` without complex multiplication, and let `τ` have the same invariant
`j`. Then `τ` has no complex multiplication, and there is a basis `e` of the `N`-torsion of `W` over
the algebraic closure such that each element of `Aut(ℂ / F)` acts on the values at `τ` of the
modular functions of level `N` through a matrix in the Galois image `torsionImage e`. -/
theorem exists_torsionRep [W.IsElliptic] (hW : ¬W.HasComplexMultiplication) {τ : ℍ}
    (j_eq : jInvariant τ = algebraMap F ℂ W.j) (N : ℕ) [NeZero N] :
    NonCM τ ∧ ∃ e : (Fin 2 → ZMod N) →+ W.GeometricPoint, IsTorsionBasis e ∧
      ∀ σ : Gal(ℂ/F), ∃ A ∈ torsionImage e, IsGaloisMatrix σ.toRingEquiv τ τ A.1 := by
  -- Over `ℂ`, `W` is isomorphic to the curve of `τ`. Take the basis whose abscissae are the scaled
  -- values of `℘`, shifted by `b₂ / 12`.
  have : (W.baseChange ℂ).IsElliptic := inferInstanceAs (W.map _).IsElliptic
  obtain ⟨C, hC⟩ := (weierstrassCurve τ).exists_variableChange_of_j_eq (W.baseChange ℂ)
    ((weierstrassCurve_j τ).trans (j_eq.trans (W.map_j _).symm))
  -- The periods of `W` are a multiple of `ℤ + ℤ τ`, so both lattices have the same multipliers.
  obtain ⟨L, periods, mem_iff⟩ := exists_isPeriodPair hC
  have hτ : NonCM τ := nonCM_of_mul_mem fun α hα => by
    by_contra! not_int
    refine hW ⟨algebraMap F ℂ, L, by simpa [baseChange] using periods.1,
      by simpa [baseChange] using periods.2, α, not_int, fun ω => ?_⟩
    obtain ⟨z, rfl⟩ := mul_left_surjective₀ (a := 2 * π * C.u.1) (by simp) ω
    simpa only [mul_left_comm α, mem_iff] using hα z
  obtain ⟨e₀, he₀, abscissa⟩ := exists_isTorsionBasis hC N
  -- It is defined over the algebraic closure `K`.
  let K := AlgebraicClosure F
  let f : K →ₐ[F] ℂ := IsAlgClosed.lift
  let _ := f.toAlgebra
  obtain ⟨e, he, map_e⟩ := he₀.exists_map_eq f
  refine ⟨hτ, e, he, fun σ => ?_⟩
  -- A Galois matrix `M` of `σ` permutes the abscissae, and so the points up to sign.
  obtain ⟨M, hM⟩ : ∃ M : MatMod N, IsGaloisMatrix σ τ τ M :=
    exists_isGaloisMatrix (by simp [j_eq]) N
  let s := Point.map (W' := W) (σ : ℂ →ₐ[F] ℂ)
  have sign (a) : s (e₀ a) = e₀ (M *ᵥ a) ∨ s (e₀ a) = -e₀ (M *ᵥ a) := by
    obtain rfl | ha := eq_or_ne a 0
    · simp
    obtain ⟨y, hy, point⟩ := abscissa a ha
    obtain ⟨y', hy', point'⟩ := abscissa (M *ᵥ a) ((smul_ne_zero_iff_ne hM.isUnit.unit).2 ha)
    rw [point, point']
    exact Point.X_eq_iff.1 (by simp [↓map_torsionValue_div hC hτ hM, baseChange, map_ofNat])
  -- So `σ` acts on the points through `A = ± M`, and so does its restriction to `K`.
  obtain ⟨A, hA, acts⟩ : ∃ A, IsGaloisMatrix σ τ τ A ∧ ∀ a, s (e₀ a) = e₀ (A *ᵥ a) := by
    obtain eq | eq := AddMonoidHom.eq_or_eq_neg (f := s.comp e₀)
      (g := e₀.comp M.mulVecLin.toAddMonoidHom) sign
    · exact ⟨M, hM, eq⟩
    · exact ⟨-M, by simpa using hM.smul (-1), by simpa only [neg_mulVec, map_neg] using! eq⟩
  have restricts (P) : Point.map f (W.galoisAction (σ.restrictNormal K) P) = s (P.map f) := by
    rw [galoisAction, Point.map_map, Point.map_map]
    exact congr(Point.map $(AlgHom.ext fun x => σ.restrictNormal_commutes K x) _)
  refine ⟨hA.isUnit.unit, ⟨σ.restrictNormal K, fun v => Point.map_injective f ?_⟩, hA⟩
  rw [restricts, map_e, map_e]
  exact acts v

end WeierstrassCurve

/-! ### Images containing `SL₂` -/

open NumberField Module

variable {F : Type} [Field F] [NumberField F] [Algebra F ℂ] {p : ℕ} [Fact p.Prime] {τ τ' : ℍ}
  {G : Subgroup (GL (Fin 2) (ZMod p))}
  (hG : ∀ σ : Gal(ℂ/F), ∃ A ∈ G, IsGaloisMatrix σ.toRingEquiv τ τ A.1)
include hG

/-- Let each element of `Aut(ℂ / F)` act on the `p`-torsion of the curve of `τ`, up to sign, through
a matrix in the group `G` (`IsGaloisMatrix`), and let `G` contain `SL₂(𝔽_p)`. If `p` does not
divide the discriminant of `F`, then `G` is `GL₂(𝔽_p)`. -/
theorem Modular.eq_top_of_ker_det_le (contains : GeneralLinearGroup.det.ker ≤ G)
    (unramified : ¬(p : ℤ) ∣ discr F) : G = ⊤ := by
  -- The determinant is the cyclotomic character, which is onto.
  refine (Subgroup.eq_top_iff' G).2 fun A => ?_
  have coprime : p.Coprime (discr F).natAbs :=
    (Nat.Prime.coprime_iff_not_dvd Fact.out).2 (mt Int.natCast_dvd.2 unramified)
  obtain ⟨σ, exponent⟩ := ProfiniteInt.exists_reduce_cyclotomic_eq
    (irreducible_cyclotomic_of_coprime_discr coprime) (ZMod.val_coe_unit_coprime A.det)
  obtain ⟨B, hB, galois⟩ := hG σ
  have det_eq : B.det = A.det := Units.ext <| galois.det_eq.trans (by simpa using exponent)
  exact (Subgroup.comap_map_eq_self contains).le ⟨B, hB, det_eq⟩

/-- Let each element of `Aut(ℂ / F)` act on the `p`-torsion of the curve of `τ`, up to sign, through
a matrix in the group `G` (`IsGaloisMatrix`), with `2 [F : ℚ] < p`. Let `τ` have no complex
multiplication and `τ'` be isogenous to it. If `galoisImage p τ'`, the Galois image over `ℚ(j τ')`
up to sign, contains `SL₂(𝔽_p)`, so does `G`. -/
theorem Modular.ker_det_le_of_isIsogeny (hτ : NonCM τ) (hF : 2 * finrank ℚ F < p)
    {X : MatInt} (hX : IsIsogeny X τ τ')
    (contains : GeneralLinearGroup.det.ker ≤ galoisImage p τ') :
    GeneralLinearGroup.det.ker ≤ G := by
  -- A cyclic isogeny `B` intertwines a power of each transvection `u` with an element of `G`.
  have prime : p.Prime := Fact.out
  obtain ⟨B, generator⟩ := hτ.exists_generatesIsogenies τ'
  have hB := generator.isIsogeny hX
  suffices ∀ i j (hij : i ≠ j), ∃ a ≠ 0, ∃ A ∈ G,
      (SpecialLinearGroup.transvection hij a).1 * reduce p B = reduce p B * A.1 from
    Dickson.ker_le_of_transvection_mul_eq (generator.reduce_ne_zero hB prime.one_lt) this
  intro i j hij
  let u := SpecialLinearGroup.transvection hij (1 : ZMod p)
  -- Let `σ` induce `u`. Some `g = σ ^ n` with `0 < n ≤ d` fixes `F`, as `Aut(ℂ / F)` has the index
  -- `d = [F : ℚ]` in `Aut ℂ`.
  obtain ⟨σ, hσ⟩ : ∃ σ, (σ, u.toGL) ∈ galoisGraph p τ' := by
    simpa using contains (x := u.toGL) (Units.ext u.2)
  have index := Complex.index_range_toRingAut F
  obtain ⟨n, pos, le, g, hg : g.toRingEquiv = σ ^ n⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero (index.trans_ne finrank_pos.ne') σ
  -- The conjugate of `B` is `± B`, so `B` intertwines `u ^ n` with `± A`. Square this.
  obtain ⟨A, hA, galois⟩ := hG g
  have power : IsGaloisMatrix g.toRingEquiv τ' τ' (u.1 ^ n) := hg ▸ pow_mem hσ n
  obtain ⟨B', hB', det_eq, comm : u.1 ^ n * reduce p B = reduce p B' * A⟩ :=
    galois.exists_isIsogeny_mul_eq power (hτ.of_isIsogeny hB) hB
  have square : (u ^ (n * 2)).1 * reduce p B = reduce p B * (A * A) := by
    obtain rfl | rfl := hτ.eq_or_eq_neg hB hB' det_eq.symm <;>
      simp [pow_mul, sq, comm, ← mul_assoc (u.1 ^ n), mul_assoc]
  -- The power `u ^ (2 n)` is the transvection with the entry `2 n`, and `0 < 2 n < p`.
  have entry_ne : ((n * 2 : ℕ) : ZMod p) ≠ 0 :=
    (ZMod.natCast_eq_zero_iff ..).not.2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  rw [Dickson.transvection_pow, mul_one] at square
  exact ⟨(n * 2 : ℕ), entry_ne, A * A, mul_mem hA hA, square⟩
