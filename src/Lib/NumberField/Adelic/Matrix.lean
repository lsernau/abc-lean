import Lib.Hermitian.Adele.Finite
import Lib.LinearAlgebra.Integral.SubringGL
import Lib.LinearAlgebra.Rank.Factorization

/-!
# The class number of `GL_n` over `ℚ`

This file proves that the group `GL_n` over `ℚ` has class number one, that is
`GL_n(𝔸) = GL_n(ℤ̂) GL_n(ℚ)` for the finite adeles `𝔸` of `ℚ` and the profinite integers `ℤ̂`
(`exists_mul_map_ofRat_eq`). For an adelic matrix `a` with `d a⁻¹` integral, the integer vectors in
the range of `d a⁻¹` over `ℤ̂` form a lattice, and a basis `ψ` of it has `a ψ / d ∈ GL_n(ℤ̂)`. This
is used in `Lib.Lie.Lattice.Genus`.

Reference: Platonov, Rapinchuk, Algebraic Groups and Number Theory, 1994; for lattices, Weil, Basic
Number Theory, 1967, ch. V §2.
-/

open FiniteAdele ProfiniteInt

namespace Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **The group `GL_n` over `ℚ` has class number one.** For every invertible matrix `a` over the
finite adeles there is `β ∈ GL_n(ℚ)` with `a β ∈ GL_n(ℤ̂)`. -/
theorem GeneralLinearGroup.exists_mul_map_ofRat_eq (a : GL κ FiniteAdele) :
    ∃ (u : GL κ ProfiniteInt) (β : GL κ ℚ), u.map ofProfinite = a * β.map ofRat := by
  -- Let `G = d a⁻¹` be integral, with inverse `b = a / d`. If `F = m b` is integral, then
  -- `G F = m`.
  let ι : Matrix κ κ _ →+* _ := ofProfinite.mapMatrix
  let e : Matrix κ κ _ →+* _ := (Int.castRingHom ProfiniteInt).mapMatrix
  have injective : Function.Injective ι := map_injective ofProfinite_injective
  obtain ⟨d, d_pos, G, hG⟩ := exists_common_denominator a⁻¹.1
  let b := (d : ℚ)⁻¹ • a.1
  have one : b * ι G = 1 := by
    simp [b, ι, ← hG, ← Nat.cast_smul_eq_nsmul ℚ, d_pos.ne', -coe_units_inv]
  obtain ⟨m, m_pos, F, hF : m • b = ι F⟩ := exists_common_denominator b
  have G_dvd : G ∣ e m := ⟨F, injective (by simp [← hF, mul_eq_one_comm.1 one, -nsmul_eq_mul])⟩
  -- Let the columns of `ψ` be a basis of the integer vectors in the range of `G`. So `ψ` and `G`
  -- divide the same integer matrices, column by column.
  obtain ⟨ψ, range_eq⟩ := exists_range_mulVecLin_eq
    (G.mulVecLin.range.toAddSubgroup.comap ((Int.castAddHom _).compLeft κ)).toIntSubmodule
  have dvd_iff {A} : ψ ∣ A ↔ G ∣ e A := by
    simp only [dvd_def, exists_eq_mul_iff_forall_col_mem, range_eq]
    rfl
  -- Write `G = A + m Z` with an integer matrix `A`. As `G` divides `m` and `A`, so does `ψ`.
  -- Hence `ψ` divides `G`.
  have := NeZero.of_pos m_pos
  obtain ⟨A, Z, G_eq⟩ : ∃ A Z, G = e A + m • Z :=
    ⟨(G.map (reduce m)).map ZMod.cast, map_reduce_eq_iff.1 (by ext; simp [e])⟩
  rw [nsmul_eq_mul, ← map_natCast e] at G_eq
  have dvd_m : ψ ∣ m := dvd_iff.2 G_dvd
  have dvd_A : ψ ∣ A := dvd_iff.2 ((dvd_add_left (G_dvd.mul_right Z)).1 G_eq.dvd)
  obtain ⟨S, hS⟩ : e ψ ∣ G :=
    G_eq ▸ (map_dvd e dvd_A).add ((map_dvd e dvd_m).mul_right Z)
  -- Let `G = ψ S` and `ψ = G R`. Then `S` is the inverse of `R = b ψ`.
  obtain ⟨R, hR⟩ : G ∣ e ψ := dvd_iff.1 dvd_rfl
  have R_eq : ι R = b * ι (e ψ) := by rw [hR, map_mul, ← mul_assoc, one, one_mul]
  have inverse : R * S = 1 := injective <| by
    rw [map_mul, R_eq, mul_assoc, ← map_mul, ← hS, one, map_one]
  let u : GL κ _ := .mkOfMulEqOne R S inverse
  -- The invertible matrix `a⁻¹ R = ψ / d` has rational entries, so it comes from `GL_n(ℚ)`.
  have rational (i j) : ofRat (ψ i j / d) = (a⁻¹.1 * ι R) i j := by
    rw [R_eq]
    simp [b, ι, e, Algebra.smul_def (A := FiniteAdele), div_eq_inv_mul]
  obtain ⟨β, hβ⟩ : ∃ β : GL κ ℚ, β.map ofRat = a⁻¹ * u.map ofProfinite :=
    exists_map_eq_of_forall_mem_range ofRat fun i j ↦ ⟨_, rational i j⟩
  exact ⟨u, β, by simp [hβ]⟩

end Matrix
