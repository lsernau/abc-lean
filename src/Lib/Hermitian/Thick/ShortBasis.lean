import Lib.Hermitian.Cusp.ShortVectors

/-!
# Short bases at thick points

This file shows that a point of a hermitian symmetric domain far from the cusps is moved far by
every element `γ ≠ 1` of a principal congruence subgroup of large level. Here `D` is a Lie algebra
on `ℤⁿ` with a domain of period points, and the *Hodge norm* at a point `y` has the square
`-B(v, θ_y v)`, for the Killing form `B` and the Cartan involution `θ_y`. The point is *thick* if
nonzero integral vectors have squared Hodge norm at least `1 / τ s`, where `τ s` is a term of an
increasing sequence (`GrowthScale`). *Small* means at most a term a fixed number of steps after
`τ s`. The rank satisfies `3 ^ n ≤ τ.dim s`, and the Killing discriminant is at most `τ s` in
absolute value (`DiscrLE`).

At a thick point the lattice has a *short basis*, in which the Hodge form and the standard form
agree up to a small factor (`IsThick.exists_isShortBasis`). In it the structure constants are
small, and so are the entries of an automorphism that moves `y` little; if that automorphism is `1`
modulo a large `M`, it is `1` (`IsShortBasis.eq_one_of_hodgeNormsComparable`). So two such
automorphisms `γ`, `δ` with `γ x` and `δ x` both near `y` are equal
(`IsThick.eq_of_hodgeNormsComparable`). Short bases are used to cover the thick points by few balls
(`Lib.Hermitian.Thick.Net`) and in reduction theory at the cusps.

Reference: Mahler, On lattice points in n-dimensional star bodies I. Existence theorems, 1946,
Theorem 2 (the qualitative compactness theorem).
-/

open Matrix

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {τ : GrowthScale} {s : ℕ} {x y : Fin n → ℝ}
  {P : GL (Fin n) ℤ} {γ δ : D.aut} {M : ℕ} {κ : ℝ}

/-- A lattice basis in which the Hodge form is bounded below is nearly orthonormal. Let `3 ^ n` be
at most `τ.dim s` and the discriminant at most `τ s` in absolute value (together, `DiscrLE`); these
are terms of two rapidly increasing sequences (`GrowthScale`). If the standard form of the basis
`P` is at most `τ s` times the Hodge form at `y`, then each is at most `τ (s + 2)` times the
other. -/
theorem isShortBasis_of_dotProduct_le (disc : D.DiscrLE τ s) (hy : y ∈ D.domain)
    (le : ∀ v, v ⬝ᵥ v ≤ τ s * D.hodgeNormSq y (P • v)) : D.IsShortBasis P y (τ (s + 2)) := by
  -- The Gram determinant of the Hodge form is the discriminant, up to sign.
  have posDef := (posDef_hodgeForm hy).gramCols P
  simp only [hodgeNormSq_act_eq_gramCols] at le
  set G := (D.hodgeForm y).gramCols P.1
  have det_le : τ s ^ Fintype.card (Fin n) * |G.det| ≤ τ (s + 2) := by
    rw [det_gramCols, LieLattice.abs_det_hodgeForm (mem_periodPoints hy)]
    small [disc.dim_le, Int.natAbs_le_iff_abs_cast_le.1 disc.natAbs_det_le]
  refine ⟨hy, posDef, .one, τ.one_le_cast _, fun v => ⟨?_, ?_⟩⟩ <;> rw [one_mulVec]
  · grw [posDef.posSemidef.dotProduct_mulVec_le_pow_mul_det (τ.one_le_cast s) le, det_le]
    exact dotProduct_self_star_nonneg v
  · grw [le, τ.mono le_self_add]
    exact posDef.posSemidef.dotProduct_mulVec_nonneg v

/-- **Short bases.** Let nonzero integral vectors have squared Hodge norm at least `1 / τ s` at `y`,
and let `3 ^ n` be at most `τ.dim s` and the discriminant of the Killing form at most `τ s` in
absolute value. Then in some basis of the lattice the Hodge form at `y` and the standard form agree
up to the factor `τ (s + 8)`. -/
theorem IsThick.exists_isShortBasis (hy : D.IsThick (τ s) y) (disc : D.DiscrLE τ s) :
    ∃ P, D.IsShortBasis P y (τ (s + 8)) :=
  (hy.exists_dotProduct_le disc.dim_le).imp fun _ le =>
    isShortBasis_of_dotProduct_le (disc.mono (s.le_add_right 6)) hy.mem fun v => (le v).trans <|
      mul_le_mul_of_nonneg_right (by small) (hodgeNormSq_nonneg hy.mem _)

/-- If `γ x` and `δ x` are within `κ` of `y`, in the sense that the Hodge norms agree up to `κ`,
then `γ δ⁻¹` moves `y` by at most `κ ^ 2`. -/
theorem HodgeNormsComparable.mul_inv_smul (near : D.HodgeNormsComparable κ y (γ • x))
    (near' : D.HodgeNormsComparable κ y (δ • x)) :
    D.HodgeNormsComparable (κ ^ 2) y ((γ * δ⁻¹) • y) := by
  have moved : D.HodgeNormsComparable κ ((γ * δ⁻¹) • δ • x) ((γ * δ⁻¹) • y) :=
    near'.symm.mulVec (isRealAut_coe _)
  rw [smul_smul, inv_mul_cancel_right] at moved
  exact sq κ ▸ near.trans moved

namespace IsShortBasis

variable (hP : D.IsShortBasis P y (τ s))
include hP

/-- The point `y` itself has coordinates of absolute value at most `τ s` in the short basis `P` if
`n ≤ τ.dim s`, since `|y|²_y ≤ n`. -/
theorem norm_act_inv_self_le (dim_le : n ≤ τ.dim s) : ‖P⁻¹ • y‖ ≤ τ s :=
  hP.norm_act_inv_le ((hodgeNormSq_self_le_rank hP.mem).trans (by small)) (by positivity) (sq _).ge

/-- Let the integral matrix `A` have operator norm at most `κ` for the Hodge norm at `y`. In the
short basis `P` its entries have absolute value at most `τ s * κ`. -/
theorem abs_entry_le_of_hodgeNormSq_mulVec_le {A : Matrix (Fin n) (Fin n) ℤ} (hκ : 0 ≤ κ)
    (hA : ∀ v, D.hodgeNormSq y (A.map (↑) *ᵥ v) ≤ κ ^ 2 * D.hodgeNormSq y v) (i j : Fin n) :
    |((P⁻¹.1 * A * P.1) i j : ℝ)| ≤ τ s * κ := by
  -- Column `j` holds the coordinates in `P` of the image `w` of column `j` of `P`.
  set w := A.map (↑) *ᵥ ((↑) ∘ P.1.col j : Fin n → ℝ)
  have short : D.hodgeNormSq y w ≤ κ ^ 2 * τ s := by grw [hA, hP.hodgeNormSq_col_le j]
  calc _ = |(P⁻¹ • w) i| := by
        simp only [w, int_smul_def, ← intCast_comp_mulVec, mul_assoc]
        rfl
    _ ≤ ‖P⁻¹ • w‖ := norm_le_pi_norm (P⁻¹ • w) i
    _ ≤ τ s * κ := hP.norm_act_inv_le short (by positivity) (le_of_eq (by ring))

/-- In a nearly orthonormal lattice basis the structure constants are bounded. Let the Hodge form at
`y` agree in the basis `P` with the standard form up to the factor `τ s`, and let the rank be at
most `τ.dim s`. Then the Lie algebra written in the basis `P`, a Lie lattice `L` that `P` maps
isomorphically onto that of `D`, has rank and structure constants at most `τ (s + 2)` in absolute
value. Here `τ` is a sequence of bounds in which each term is at least the square of the one before
(`GrowthScale`). -/
theorem exists_isHom_structureConstants_le (dim_le : n ≤ τ.dim s) :
    ∃ L : LieLattice n, L.IsHom D.toLieLattice P.1 ∧ L.SizeLE (τ (s + 2)) := by
  -- As `|[b, v]| ≤ |b| |v|`, the matrix `c` of `ad b` for a basis vector `b` has small entries.
  let c (i) := P⁻¹.1 * D.ad ℤ (P.1.col i) * P.1
  have norm_le (i v) := calc D.hodgeNormSq y ((D.ad ℤ (P.1.col i)).map (Int.castRingHom ℝ) *ᵥ v)
    _ ≤ D.hodgeNormSq y ((↑) ∘ P.1.col i) * D.hodgeNormSq y v := by
        rw [D.map_ad]
        exact D.hodgeForm_lie_le (mem_periodPoints hP.mem) ..
    _ ≤ τ s ^ 2 * D.hodgeNormSq y v := by
        grw [hP.hodgeNormSq_col_le, ← le_self_pow₀ (τ.one_le_cast s) two_ne_zero] <;>
          exact hodgeNormSq_nonneg hP.mem v
  have c_le (i j k) : (c i j k).natAbs ≤ τ (s + 2) := Int.natAbs_le_iff_abs_cast_le.2 <|
    (hP.abs_entry_le_of_hodgeNormSq_mulVec_le (by positivity) (norm_le i) j k).trans (by small)
  -- These are the structure constants of `L`.
  obtain ⟨L, c_eq : L.c = c, hom : L.IsHom D.toLieLattice P.1⟩ :=
    LieLattice.exists_isHom_of_intCast
      ((linearIndependent_cols_of_isUnit P.isUnit).restrict_scalars' ℤ)
      fun _ ↦ P.eq_inv_mul_iff_mul_eq.1 (mul_assoc ..)
  exact ⟨L, hom, GrowthScale.le_size_of_le_dim dim_le (by omega), by rwa [c_eq]⟩

/-- If `γ` is an integral automorphism and the Hodge norms at `y` and `γ y` agree up to the factor
`κ`, then in the short basis `P` the entries of `γ` have absolute value at most `τ s * κ`. -/
theorem abs_apply_le_of_hodgeNormsComparable (γ : D.aut)
    (near : D.HodgeNormsComparable κ y (γ • y)) (i j : Fin n) :
    |((P⁻¹ * γ * P).1 i j : ℝ)| ≤ τ s * κ :=
  hP.abs_entry_le_of_hodgeNormSq_mulVec_le near.pos.le
    (fun v => (near.le _).trans_eq (congrArg _ (hodgeNormSq_act γ y v))) i j

/-- Let the basis `P` be orthonormal at `y` up to the factor `τ s`, a term of a fast growing
sequence, and let `γ` lie in the principal congruence subgroup of level `M`. If the Hodge norms at
`y` and `γ y` agree up to a factor `κ` with `τ (s + 12) * κ ≤ M`, then `γ = 1`. -/
theorem eq_one_of_hodgeNormsComparable (hγ : γ ∈ D.congruenceSubgroup M)
    (near : D.HodgeNormsComparable κ y (γ • y)) (le : τ (s + 12) * κ ≤ M) : γ = 1 := by
  -- In the short basis `γ - 1` has entries that are divisible by `M` and less than `M` in size.
  let g := P⁻¹ * γ * P
  have level : g ∈ (Units.coeHom _).congruenceSubgroup M :=
    Subgroup.Normal.conj_mem' inferInstance γ.1 hγ P
  have entry_lt (i j) : (|g.1 i j| : ℝ) + 1 < M := by
    nlinarith [hP.abs_apply_le_of_hodgeNormsComparable γ near i j, near.one_le,
      show (τ s + 2 : ℝ) ≤ τ (s + 12) by small]
  have eq_one : g = 1 := Units.ext <| sub_eq_zero.1 <| Matrix.ext fun i j => by
    refine Int.eq_zero_of_abs_lt_dvd (MonoidHom.mem_congruenceSubgroup_iff.1 level i j) ?_
    show |g.1 i j - if i = j then 1 else 0| < M
    norm_cast at entry_lt
    grind
  simpa [g, mul_assoc, inv_mul_eq_one] using eq_one

end IsShortBasis

/-- **An orbit has at most one point near a thick point.** Let `y` be thick, with rank and
discriminant bounded as in `IsThick.exists_isShortBasis`, and let `γ` and `δ` lie in the principal
congruence subgroup of level `M`. If the Hodge norms at `γ x` and at `δ x` agree with those at `y`
up to a factor `κ` with `τ (s + 20) * κ ^ 2 ≤ M`, then `γ = δ`. -/
theorem IsThick.eq_of_hodgeNormsComparable (hy : D.IsThick (τ s) y) (disc : D.DiscrLE τ s)
    (hγ : γ ∈ D.congruenceSubgroup M) (hδ : δ ∈ D.congruenceSubgroup M)
    (near : D.HodgeNormsComparable κ y (γ • x)) (near' : D.HodgeNormsComparable κ y (δ • x))
    (le : τ (s + 20) * κ ^ 2 ≤ M) : γ = δ := by
  -- The quotient `γ δ⁻¹` moves `y` by at most `κ ^ 2`.
  obtain ⟨_, hP⟩ := hy.exists_isShortBasis disc
  exact mul_inv_eq_one.1 <|
    hP.eq_one_of_hodgeNormsComparable (mul_mem hγ (inv_mem hδ)) (near.mul_inv_smul near') le

end HermitianDatum
