import Lib.Hermitian.BoundedDomain.Rotation
import Lib.Hermitian.Cusp.Family
import Lib.LinearAlgebra.PositiveForm.Basic
import Lib.Hermitian.SpecialPoint.FrameAtPoint
import Lib.Hermitian.Thick.Net

/-!
# Data with a small special base point

This folder supplies the Zilber–Pink proof with equations of bounded degree and height for a Shimura
variety. In place of `q`-expansions, automorphic forms are normalised by their values at some
rational translates of one special point (`SmallTestValues`). The variety cannot be deformed
together with its Hecke correspondences (`Deformation`), so the values at the other translates are
algebraic too, with bounds: this is the main theorem, in `Main`. Cramer's rule turns the values into
equations (`Model.Values`). Read this file, `SmallTestValues`, `Main`, `Model.Size`,
`Model.Values` and `Model.Existence`; then, for the proof, `WronskianPowers`,
`SmallRelations` and `Deformation` (from its `Defs`); last the applications `SmallWronskians` and
`JetProductPolynomials` (after `JetProducts`).

This file states the standing hypothesis `HasSmallSpecialBasePoint`. The datum `D` is a Lie algebra
`𝔤 = ℤⁿ` with a base point `y₀` of its hermitian symmetric domain `X`. The points of `X` are vectors
of `𝔤_ℝ`: a point is the generator of the rotations about it. The hypothesis bounds the structure
constants, the Killing determinant, the coordinates of `y₀`, and generators of a rational torus
whose real span contains `y₀`. For `𝔰𝔩₂(ℤ)` with the basis `e, h, f`, the point `i` of the upper
half plane is `± (e - f) / 2`, the torus `𝔰𝔬₂` is spanned by `e - f`, and the determinant is `-128`.
Under the hypothesis `y₀` is far from the cusps (`isThick`), and, if the scale of bounds has
`2 ^ σ.dim r ≤ σ.dim (r + 1)` for all `r`, the powers of one small Hecke map
approximate all rotations about it (`exists_generatesRotations`).

## Glossary

* *scale* (`GrowthScale`, written `σ` or `τ`): two fast growing sequences of bounds, `σ.dim s` for
  exponents (such as the rank `n`) and `σ s` for all else, with `σ s ^ σ.dim s ≤ σ (s + 1)`; for
  example `σ.dim s = 2 ^ (s + 1)` and `σ s = 2 ^ 2 ^ (s + 1)²`. Also `σ.exp 2 s = 2 ^ σ s`.
* *small*: at most `σ (s + c)`, where `σ s` bounds the data and `c` is an absolute constant. The
  offsets `c` are generous; they only leave enough steps for each operation.
* *size* `g` of an integer polynomial: degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. The roots
  of such polynomials, algebraic numbers of bounded degree and height, form `smallPolyRoots g ∅`.
* *Hecke map* (`autDenLE`): a rational automorphism `α` of `𝔤` that preserves `X`. It has
  denominator `N` if `N α` and `N α⁻¹` are integral; `z ↦ N z` on the upper half plane has
  denominator `N`.
* *small test values* (`HasSmallTestValues`): the values of forms at enough points `w y₀`, `w` a
  Hecke map, to determine a form are algebraic, of degree and logarithmic height at most `2 ^ σ s`.
* *Wronskian*: the determinant `det (θ_i, dθ_i)` of `dim X + 1` forms of one weight; it is again a
  form.
* *constants*, *moved graph* (`HeckeCoordinates`, `IsOnMovedGraph`): the coefficients of the
  equations of a Hecke correspondence, and the solutions of these equations for other values of the
  coefficients.
* *jets* (`gradientJet`): the vectors of `𝔤_ℂ` dual to the `dt_i`, for coordinates `t` on `X`, and
  some of their derivatives; their Killing products play the part of the Schwarzian derivative.
* *boundary form* (`IsBoundaryForm`): a cusp form that decays twice as fast as the cusp forms `θ` of
  its weight, and whose powers turn all forms into polynomials in `θ`; like `Δ` for `Γ(M)`, `M ≥ 3`.
* *model of size* `g` (`Model.SizeLE`): a projective embedding of `Γ \ X` with all data at most `g`.
* *small model* (`Model.IsSmall`, in `Model.Values`): a model by cusp forms with small test values,
  covered by étale charts. It has small size if `σ r ≤ σ.dim (r + 1)` for all `r`.
-/

open Matrix Submodule

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {τ : GrowthScale} {s : ℕ} {x y : Fin n → ℝ}

/-! ### Small special points -/

variable (D τ s) in
/-- The datum has a *small special base point*: `y₀` is a special (CM) point, and the Lie algebra
over `ℤ` and `y₀` have bounded complexity, as for a quadratic point of small discriminant in the
upper half plane. The bounds are the `s`-th terms `τ.dim s ≤ τ s` of a scale (`GrowthScale`). Three
conditions are inherited from `IsSmallWithSpecialBasePoint`, which has the single bound `τ s`: the
structure constants are at most `τ s`, so are the coordinates of `y₀ ∈ 𝔤_ℝ`, and `y₀` lies in the
real span of a commutative subalgebra spanned by integer vectors with entries at most `τ s`. The
field `discrLE` adds two, for the rank and the Killing determinant; the second follows from the
others a few steps later (`IsSmallWithSpecialBasePoint.hasSmallSpecialBasePoint`). -/
structure HasSmallSpecialBasePoint : Prop extends D.IsSmallWithSpecialBasePoint (τ s) where
  /-- The rank has the smaller bound `3 ^ n ≤ τ.dim s`, so that it may occur in exponents, and the
  Killing form `B` has `|det B(e_i, e_j)| ≤ τ s`. -/
  discrLE : D.DiscrLE τ s

/-- If `3 ^ n ≤ τ.dim s`, the bound on the Killing determinant follows five steps later. -/
theorem IsSmallWithSpecialBasePoint.hasSmallSpecialBasePoint
    (hD : D.IsSmallWithSpecialBasePoint (τ s))
    (pow_le : 3 ^ n ≤ τ.dim s) : D.HasSmallSpecialBasePoint τ (s + 5) :=
  have size : D.SizeIn τ s :=
    ⟨hD.sizeLE.toSizeLE, (Nat.lt_pow_self (by norm_num)).le.trans pow_le⟩
  ⟨hD.of_le le_self_add, by small, size.natAbs_det_killing_le⟩

/-- If a term of `τ` may serve as an exponent one step later, the bounds on the rank and on the
Killing determinant both follow ten steps later. -/
theorem IsSmallWithSpecialBasePoint.hasSmallSpecialBasePoint_of_absorbs
    (hD : D.IsSmallWithSpecialBasePoint (τ s)) (hτ : τ.Absorbs id) :
    D.HasSmallSpecialBasePoint τ (s + 10) :=
  (hD.of_le (t := s + 5) le_self_add).hasSmallSpecialBasePoint (by small [hD.sizeLE.dim_le])

namespace HasSmallSpecialBasePoint

variable (small : D.HasSmallSpecialBasePoint τ s)
include small

/-- The property passes to another scale and step with larger bounds. -/
theorem of_le {τ' : GrowthScale} {s' : ℕ} (dim_le : τ.dim s ≤ τ'.dim s') (le : τ s ≤ τ' s') :
    D.HasSmallSpecialBasePoint τ' s' :=
  ⟨small.toIsSmallWithSpecialBasePoint.mono le, small.discrLE.pow_le.trans dim_le,
    small.discrLE.natAbs_det_le.trans le⟩

theorem mono {s' : ℕ} (le : s ≤ s') : D.HasSmallSpecialBasePoint τ s' :=
  small.of_le (τ.dim_mono le) (τ.mono le)

/-- The structure constants are at most `τ s`, and the rank is at most `τ.dim s`. -/
theorem sizeIn : D.SizeIn τ s := ⟨small.sizeLE.toSizeLE, small.discrLE.dim_le⟩

/-- The dimension of the domain is at most `τ.dim s`, so it may occur in exponents too. -/
theorem dim_domain_le : D.dim ≤ τ.dim s := D.dim_le_rank.trans small.discrLE.dim_le

/-- The congruence subgroup of level `3` has small index, as the rank is small. -/
theorem index_congruenceSubgroup_three_le : (D.congruenceSubgroup 3).index ≤ τ (s + 3) :=
  index_congruenceSubgroup_le (by small [small.discrLE.dim_le]) ⟨three_pos, by small⟩

/-- The base point is far from the cusps: nonzero integral vectors have squared Hodge norm at least
`1 / τ (s + 10)` there. The *Hodge form* at `y` is the positive definite form `-B(v, θ_y v)` on
`𝔤_ℝ`, where `B` is the Killing form and `θ_y = 1 + 2 (ad y)²` the Cartan involution. For `𝔰𝔩₂` at
`i` it is `4 v_e² + 8 v_h² + 4 v_f²`. -/
theorem isThick : D.IsThick (τ (s + 10)) D.base :=
  have short : D.IsShortBasis 1 D.base (τ (s + 10)) :=
    isShortBasis_one_of_mem_domainNormLE small.sizeIn ⟨base_mem_domain, small.sizeLE.norm_base_le⟩
  short.isThick

/-- There is a rational torus `U` at the base point (a commutative subalgebra that commutes with
`y₀`, `IsTorusAt`) whose real span contains `y₀`, such that the matrix of the Killing-orthogonal
projection onto its centraliser has denominator at most `τ (s + 19)`. For `𝔰𝔬₂ ⊆ 𝔰𝔩₂` the projection
sends `e` to `(e - f) / 2`, and the denominator is `2`. The bound makes the number field of the
torus small. -/
theorem exists_isTorusAt :
    ∃ U, D.IsTorusAt U D.base ∧ D.den U.centralizer ≤ τ (s + 19) ∧ D.base ∈ U.realSpan := by
  obtain ⟨U, spanned, commutative, mem⟩ := small.exists_torus
  have torus := isTorusAt_of_mem_realSpan base_mem_domain commutative mem
  exact ⟨U, torus, small.sizeIn.den_centralizer_le spanned, mem⟩

/-- **One Hecke map generates the rotations.** Let the datum have a small special base point `y₀`,
with bounds `τ.dim s` and `τ s` (`small`). There is a rational automorphism `δ` of the domain, of
denominator at most `τ (s + 200)`, that fixes `y₀` and whose powers approximate each rotation
about `y₀`. On the upper half plane `z ↦ (2 z + 1) / (2 - z)` serves: it rotates
about `i` by `(2 + i) / (2 - i)`, which is no root of unity. This makes the orbits of the Hecke maps
dense in the rigidity proof. The hypothesis `hτ` says that `2 ^ τ.dim r ≤ τ.dim (r + 1)` for all
`r`. -/
theorem exists_generatesRotations (hτ : τ.DimAbsorbs (2 ^ ·)) :
    ∃ δ ∈ D.autDenLE (τ (s + 200)), D.GeneratesRotations (δ.1.map (↑)) := by
  -- The base point lies in the real span of a small torus `𝔷`. The grading `-i y₀` is a vector `h`
  -- over a small field. Take its norm at a number `u` with independent conjugates.
  classical
  obtain ⟨𝔷, torus, den, base_mem⟩ := small.exists_isTorusAt
  -- The bounds start from the level `s + 19` of the denominator of the torus.
  have disc : D.DiscrLE τ (s + 19) := small.discrLE.mono le_self_add
  obtain ⟨K, hK, h, mem, graded, h_eq⟩ := torus.exists_isSmallNumberField hτ disc den
    (hodgeCocharacter_mem_complexSpan_iff.2 base_mem) (isBoundedGrading_hodgeCocharacter torus.mem)
    (by small)
  have := hK.numberField
  obtain ⟨u, integral, u_le, independent⟩ := hK.exists_independent
  have below : D.torusNorm h u ∈ D.autDenLE (τ (s + 200)) := autDenLE_mono (by small)
    (torus.torusNorm_mem_autDenLE_of_house_le hτ disc den hK.finrank_le mem graded integral u_le)
  have hh := graded.mem_cocharacters mem
  have fixes : D.torusNorm h u • D.base = D.base := (torus.torusNorm_fixes hh u).1
  refine ⟨D.torusNorm h u, below, below.1, fixes, fun t ↦ ?_⟩
  -- By independence and Kronecker's theorem the powers approach every rotation. The angle `-t` at
  -- the inclusion gives the axis `-t y₀` of the rotation by `t`.
  have axis : rotationAxis h (Pi.single (algebraMap K ℂ) (-t)) = -t • D.base := by
    ext
    simp [rotationAxis, h_eq, hodgeCocharacter_apply]
  rw [rotation, ← axis]
  exact torus.innerAut_mem_closure_torusNorm_pow hh independent _

end HasSmallSpecialBasePoint

end HermitianDatum
