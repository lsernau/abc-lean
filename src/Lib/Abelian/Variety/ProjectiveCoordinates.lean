import Lib.Abelian.Points
import Lib.Projective.Cone.Proportional

/-!
# Homogeneous coordinates on an embedded abelian variety

This file attaches a vector of homogeneous coordinates to each point of an abelian variety embedded
in projective space. Let `A` be an abelian variety over a field `K`. An embedding `c`
(`AbelianVariety.Embedding`) with `m` coordinates is given by the open sets
`x_j ≠ 0` of `A` (the *charts* `c.U j`) and the functions `x_i / x_j` on them (`c.s j i`). It is
asked to be injective on points over fields; it is not asked to be a closed immersion.

A point `P` with values in a field factors through some chart (`PointMem`), and its affine
coordinates in one such chart are taken as its homogeneous coordinates (`coord`). Any other chart
that contains `P` gives the same vector up to a nonzero scalar (`proportional_coord`), and two
points with proportional coordinates are equal (`eq_of_proportional_coord`). The coordinates are
used to describe the embedding by theta functions (`Lib.Abelian.Theta.Embedding`) and the variety by
polynomials (`Lib.Abelian.LogGroup.Charts`).
-/

noncomputable section

namespace AbelianVariety

namespace Embedding

variable {K : Type} [Field K] {A : AbelianVariety K} {m : ℕ} (c : Embedding A m)
  {R : Type} [Field R] {i : K →+* R} {P Q : A.points i}

/-- The affine coordinates `x_i / x_j` of a point `P` in the chart `x_j ≠ 0`. They are set to zero
if `P` does not lie in this chart. -/
abbrev affineCoord (P : A.points i) (j : Fin m) : Fin m → R :=
  pointValue P (c.U j) ∘ c.s j

/-- A vector of homogeneous coordinates of a point `P` over a field: its affine coordinates
`x_k / x_l` in some chart `x_l ≠ 0` that contains it, chosen arbitrarily. Another chart gives a
proportional vector (`proportional_coord`), so the point of projective space does not depend on the
choice. -/
def coord (P : A.points i) : Fin m → R :=
  c.affineCoord P (exists_pointMem_of_iSup_eq_top c.cover P).choose

/-- A point lies in the chart `x_j ≠ 0` if and only if its coordinate `x_j` is nonzero. -/
theorem pointMem_iff {j} : PointMem P (c.U j) ↔ c.coord P j ≠ 0 := by
  -- The chart `j` meets the chosen chart in the open set where the coordinate `x_j` is nonzero.
  have chosen := (exists_pointMem_of_iSup_eq_top c.cover P).choose_spec
  have inter : PointMem P (c.U _ ⊓ c.U j) ↔ PointMem P (c.U j) :=
    pointMem_inf.trans (and_iff_right chosen)
  rw [← inter, c.inf]
  exact pointMem_basicOpen _

/-- The affine coordinates of a point are the ratios of its homogeneous coordinates. -/
theorem affineCoord_eq_div {j} (hP : PointMem P (c.U j)) (k) :
    c.affineCoord P j k = c.coord P k / c.coord P j :=
  -- If `l` is the chosen chart, then `x_k / x_l = (x_j / x_l) (x_k / x_j)`.
  EuclideanDomain.eq_div_of_mul_eq_right (c.pointMem_iff.1 hP)
    (c.mul _ _ P j _ k hP (exists_pointMem_of_iSup_eq_top c.cover P).choose_spec).symm

/-- The affine coordinates of a point in any chart that contains it are homogeneous coordinates. -/
theorem proportional_coord {j} (hP : PointMem P (c.U j)) :
    Proportional (c.coord P) (c.affineCoord P j) :=
  funext (c.affineCoord_eq_div hP) ▸ .div (c.pointMem_iff.1 hP)

/-- The embedding is injective on points over a field: two points with proportional homogeneous
coordinates are equal. -/
theorem eq_of_proportional_coord (same : Proportional (c.coord P) (c.coord Q)) : P = Q := by
  -- Let `P` lie in the chart `j`. Then so does `Q`, and the ratios `x_k / x_j` agree.
  obtain ⟨j, hP⟩ := exists_pointMem_of_iSup_eq_top c.cover P
  have hQ : PointMem Q (c.U j) := c.pointMem_iff.2 (same.apply_ne_zero (c.pointMem_iff.1 hP))
  have eq (k) : c.affineCoord P j k = c.affineCoord Q j k := by
    rw [c.affineCoord_eq_div hP, c.affineCoord_eq_div hQ, same.div_eq]
  exact c.inj R _ P Q j hP hQ eq

end Embedding

end AbelianVariety

end
