import Lib.Hermitian.SpecialPoint.TorusAtPoint
import Lib.Hermitian.Slice.Commutant
import Lib.Padic.Place.Liouville

/-!
# The vectors that a Hecke map fixes

Let `D` be a Lie algebra `𝔤` on `ℤⁿ` with its hermitian symmetric domain. A *Hecke map of
denominator `N`* is a rational automorphism `δ` that preserves the domain, with `N δ` and `N δ⁻¹`
integral. If it fixes a point `x`, it is an isometry of the Hodge norm at `x`; so its
eigenvalues `d ≠ 1` have `|d - 1| ≥ 1 / (2 N) ^ n` at each `p`-adic place
(`IsHecke.inv_le_abs_sub_one`). If `δ` and some `ad z` are polynomials in each other, the vectors
that `δ` fixes, those `a` with `ad a` commuting with `δ`, are the centraliser of the vectors `X`
with `ad X` a polynomial in `δ` (`centralizer_polynomialsIn`). Both are used in
`New.Period.ToralLift`.
-/

open Matrix Polynomial

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {x : Fin n → ℝ} {δ : GL (Fin n) ℚ}

open Complex ComplexOrder in
/-- The complex eigenvalues of a real automorphism that fixes a point have absolute value one. -/
theorem IsRealAut.norm_eq_one {g : Matrix (Fin n) (Fin n) ℝ} (hg : D.IsRealAut g)
    (hx : x ∈ D.domain) (fixed : g *ᵥ x = x) {c : ℂ} (mem : c ∈ spectrum ℂ (g.map ofReal)) :
    ‖c‖ = 1 := by
  -- It preserves the Hodge form `H` at the point. Evaluate `H` at an eigenvector `v`.
  obtain ⟨v, ne, eigen⟩ := mem_spectrum_iff_exists_mulVec_eq.1 mem
  set G := g.map ofReal
  let H := (D.hodgeForm x).map ofReal
  have isometry : Gᴴ * H * G = H := by
    have real := hg.isHom.transpose_mul_hodgeForm_mul hg.isUnit (y := x)
    ext i j
    simpa [G, H, fixed, Matrix.mul_apply] using congr(ofReal ($real i j))
  have eq : star (c • v) ⬝ᵥ H *ᵥ c • v = star v ⬝ᵥ H *ᵥ v := by
    rw [← eigen, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, isometry]
  have ne : star v ⬝ᵥ H *ᵥ v ≠ 0 := ((posDef_hodgeForm hx).map_ofReal.dotProduct_mulVec_pos ne).ne'
  simpa [mulVec_smul, ← mul_assoc, mul_conj, normSq_eq_norm_sq, ne, pow_eq_one_iff_of_nonneg,
    -ofReal_pow] using eq

open IntermediateField in
/-- **Liouville's inequality for the eigenvalues.** Let a Hecke map `δ` of denominator `N` fix the
point `x`. Its eigenvalues `d ≠ 1` have `|d - 1| ≥ 1 / (2 N) ^ n` at each `p`-adic place. -/
theorem IsHecke.inv_le_abs_sub_one {N p : ℕ} [Fact p.Prime] (hecke : D.IsHecke N δ)
    (hx : x ∈ D.domain) (fixed : δ • x = x) (v : PadicPlace p) {d : ℂ}
    (mem : d ∈ spectrum ℂ (δ.1.map ((↑) : ℚ → ℂ))) (ne : d ≠ 1) :
    ((2 * N) ^ n : ℝ)⁻¹ ≤ v.abs (d - 1) := by
  -- The eigenvalues of the integral matrix `A = N δ` are the `N e`, for those `e` of `δ`.
  obtain ⟨A, A_eq⟩ := den_dvd_iff_exists_map_intCast_eq_smul.1 hecke.den_dvd
  set g := δ.1.map ((↑) : ℚ → ℂ)
  replace A_eq : A.map (algebraMap ℤ ℂ) = (N : ℂ) • g :=
    Matrix.ext fun i j ↦ by simpa [g] using congr(($A_eq i j : ℂ))
  have N_ne : (N : ℂ) ≠ 0 := mod_cast hecke.pos.ne'
  have root_iff (e : ℂ) : A.charpoly.aeval (N * e) = 0 ↔ e ∈ spectrum ℂ g := by
    rw [← eval_map_algebraMap, ← charpoly_map, A_eq, ← IsRoot, ← mem_spectrum_iff_isRoot_charpoly]
    exact spectrum.smul_mem_smul_iff (r := .mk0 _ N_ne)
  -- So `c = N d` is an algebraic integer of degree at most `n`, with conjugates of absolute value
  -- `N`.
  let c := N * d
  have integral : IsIntegral ℤ c := ⟨_, A.charpoly_monic, (root_iff d).2 mem⟩
  have : NumberField ℚ⟮c⟯ := { to_finiteDimensional := adjoin.finiteDimensional integral.tower_top }
  have degree : Module.finrank ℚ ℚ⟮c⟯ ≤ n := by
    simpa [adjoin.finrank integral.tower_top, A.charpoly_monic.natDegree_map] using
      natDegree_le_natDegree <| minpoly.min ℚ c (A.charpoly_monic.map (algebraMap ℤ ℚ))
        (by rwa [aeval_map_algebraMap, root_iff])
  have conjugate (φ : ℂ ≃+* ℂ) : ‖φ d‖ = 1 := by
    have root : A.charpoly.aeval (N * φ d) = 0 := by
      simpa [(root_iff d).2 mem] using aeval_algHom_apply φ.toRingHom.toIntAlgHom (N * d) A.charpoly
    exact IsRealAut.norm_eq_one hecke.mem hx fixed ((root_iff _).1 root)
  -- Hence `c - N = N (d - 1)` divides a natural number `q ≤ (2 N) ^ n`.
  have small (φ : ℂ ≃+* ℂ) : ‖φ (c - N)‖ ≤ 2 * N := by
    grw [map_sub, norm_sub_le]
    simp [c, conjugate, two_mul]
  have ne : c - N ≠ 0 := by simpa [c, sub_eq_zero, N_ne]
  obtain ⟨q, pos, le : q ≤ (2 * N : ℝ) ^ Module.finrank ℚ ℚ⟮c⟯, divides⟩ :=
    (integral.sub (isIntegral_natCast N)).exists_isIntegral_natCast_div
      (sub_mem (mem_adjoin_simple_self ℚ c) (ℚ⟮c⟯.natCast_mem N)) ne small
  have one_le : (1 : ℝ) ≤ 2 * N := mod_cast by grind [hecke.pos]
  calc _ ≤ (q : ℝ)⁻¹ := by grw [← degree, ← le]
    _ ≤ v.abs q :=
        inv_le_of_inv_le₀ (v.abs.pos (mod_cast pos.ne')) (v.isPadic_abs.inv_apply_natCast_le q)
    _ ≤ v.abs (c - N) := by simpa [div_le_one, ne] using v.abs_le_one_of_isIntegral divides
    _ ≤ _ := by grw [← mul_sub_one, map_mul, v.abs_natCast_le_one, one_mul]

/-- Let `G` and `ad z` be polynomials in each other. A vector that commutes with all `X` such that
`ad X` is a polynomial in `G` commutes with `z`, so with `G`. -/
theorem centralizer_polynomialsIn_le {G : Matrix (Fin n) (Fin n) ℂ} {z}
    (eq : Algebra.adjoin ℂ {G} = Algebra.adjoin ℂ {D.ad ℂ z}) :
    (D.polynomialsIn G).centralizer ≤ D.commutant G := fun a central ↦
  have with_z : Commute (D.ad ℂ a) (D.ad ℂ z) := D.commute_ad_of_lie_eq_zero
    (Submodule.mem_centralizer_iff'.1 central z (eq.ge (D.self_mem_polynomialsIn z)))
  D.mem_commutant.2 <| Algebra.commute_of_mem_adjoin_singleton_of_commute
    (eq.le (Algebra.self_mem_adjoin_singleton ℂ _)) with_z

/-- Let `A` and `ad z`, for a rational matrix `A` and some `z ∈ 𝔤_ℂ`, be complex polynomials in each
other. Then a rational vector `a` commutes with all rational `X` such that `ad X` is a polynomial in
`A` if and only if `ad a` commutes with `A`. -/
theorem centralizer_polynomialsIn {A : Matrix (Fin n) (Fin n) ℚ} {z}
    (eq : Algebra.adjoin ℂ {A.map (↑)} = Algebra.adjoin ℂ {D.ad ℂ z}) :
    (D.polynomialsIn A).centralizer = D.commutant A := by
  refine le_antisymm ?_ D.isKilling.commutant_le_centralizer_polynomialsIn
  -- That the centraliser lies in the commutant is checked over `ℂ`.
  refine (Submodule.piBaseChange_le_piBaseChange_iff (L := ℂ)).1 fun a ha ↦ ?_
  rw [← D.centralizer_piBaseChange, D.piBaseChange_polynomialsIn] at ha
  exact D.mem_piBaseChange_commutant.2 (D.mem_commutant.1 (centralizer_polynomialsIn_le eq ha))

end HermitianDatum
