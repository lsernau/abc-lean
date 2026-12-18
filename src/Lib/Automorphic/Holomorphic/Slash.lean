import Lib.Height.Roots
import Lib.Automorphic.Holomorphic.Ring
import Lib.Derivation.Covariant
import Lib.Complex.Holomorphic.Osgood
import Lib.Hermitian.BoundedDomain.Rotation

/-!
# The slash operator on the ring of holomorphic functions

This file lets maps between hermitian symmetric domains act on their rings of holomorphic functions.
A domain lies in its real Lie algebra, and a morphism of data acts by composition
(`IsMorphism.pullback`). The partial derivatives in the Harish-Chandra charts obey
the chain rule (`Chart.derivation_pullback`). For a real automorphism `g` with automorphy factor
`j(g, y)`, the slash operator `(F ∣ g)(y) = F(g y) / j(g, y) ^ k` of weight `k` is a linear map of
the ring (`IsRealAut.slashHom`). The Jacobian determinant of `g` is `1 / j(g, y)`
(`Chart.det_jacobian_apply`). Hence the Wronskian commutes with the slash operator
(`Chart.wronskian_slash`).

The forms of weight `k` for a group are the functions that it fixes under the slash operator and
that have *moderate growth*, that is, are bounded by a polynomial in `‖y‖` (`mem_formSpace_iff`).
`Automorphic.Meromorphic` extends the action to meromorphic functions.

Reference: Satake, Algebraic Structures of Symmetric Domains, 1980, ch. II §5; cf. Helgason,
Differential Geometry, Lie Groups, and Symmetric Spaces, 2001 ed.
-/

open Matrix Cocharacter

noncomputable section

namespace HermitianDatum

variable {n n' : ℕ} {D : HermitianDatum n} {D' : HermitianDatum n'} {g : Matrix (Fin n) (Fin n) ℝ}
  {f : (Fin n → ℝ) → ℂ} {k : ℕ}

/-- The `p`-th coordinate of a chart, as an element of the ring of holomorphic functions. -/
def Chart.coordinate (c : D.Chart) (p : Fin D.dim) : D.holomorphic :=
  ⟨(c.coord · p), restrict_mem_holomorphic.2 (c.coord_mem_growthLE p).1⟩

/-- The partial derivatives of the coordinates of a chart form the identity matrix. -/
theorem Chart.derivation_coordinate (c : D.Chart) (q p : Fin D.dim) :
    c.derivation q (c.coordinate p) = if p = q then 1 else 0 := by
  ext y
  have near : (c.coord · p) ∘ c.point =ᶠ[nhds (c.coord y)] (· p) :=
    (c.isOpen_target.eventually_mem (c.coord_mem y.2)).mono fun _ hv ↦ congrFun (c.coord_point hv) p
  rw [c.derivation_apply_eq_partialDeriv (f := (c.coord · p)) fun _ => rfl, partialDeriv,
    near.fderiv_eq, (hasFDerivAt_apply p _).fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply]
  split_ifs <;> rfl

/-! ### Pull-back -/

section Pullback

variable {α : Matrix (Fin n') (Fin n) ℝ} (hα : D.IsMorphism D' α)

/-- The image `α y` of a point under a morphism, as a point of the second domain. -/
@[simp] abbrev IsMorphism.onDomain (y : D.domain) : D'.domain := ⟨α *ᵥ y, hα.mapsTo y.2⟩

/-- Composition with a morphism, as a homomorphism between the rings of holomorphic functions. -/
def IsMorphism.pullback : D'.holomorphic →ₐ[ℂ] D.holomorphic :=
  (AlgHom.pi fun y => evalAtPoint (hα.onDomain y)).codRestrict _ fun F => by
    obtain ⟨f, hf, eq⟩ := exists_isHolomorphic_apply_eq F
    convert restrict_mem_holomorphic.2 (hf.comp_mulVec hα) using 1
    exact funext fun y => eq _

/-- The value of the pull-back of `F` at `y` is `F (α y)`. -/
theorem pullback_apply (F : D'.holomorphic) (y : D.domain) :
    (hα.pullback F).1 y = F.1 (hα.onDomain y) := rfl

/-- **Chain rule.** In charts of the two domains, `∂_q (F ∘ α) = ∑ p, (∂_p F ∘ α) ∂_q (z_p ∘ α)`,
where the `z_p` are the coordinates of the second chart. -/
theorem Chart.derivation_pullback (c : D.Chart) (c' : D'.Chart) (q : Fin D.dim)
    (F : D'.holomorphic) : c.derivation q (hα.pullback F) =
      ∑ p, hα.pullback (c'.derivation p F) * c.derivation q (hα.pullback (c'.coordinate p)) := by
  -- Let `β` be `α` read in the chart `c`, and `v` the derivative of its coordinates along `z_q`.
  ext y
  let β := α.mulVec ∘ c.point
  let v := fderiv ℂ (c'.coord ∘ β) (c.coord y) (Pi.single q 1)
  have mem := c.coord_mem y.2
  have hβ : D'.IsHolomorphicMap β c.target := c.isHolomorphicMap_point.mulVec hα
  have chain (F : D'.holomorphic) : (c.derivation q (hα.pullback F)).1 y =
      ∑ p, (hα.pullback (c'.derivation p F)).1 y * v p := by
    obtain ⟨f, hf, eq⟩ := exists_isHolomorphic_apply_eq F
    calc _ = fderiv ℂ (f ∘ β) (c.coord y) (Pi.single q 1) :=
        c.derivation_apply_eq_partialDeriv (f := f ∘ α.mulVec) (fun _ => eq _) q y
      _ = _ := by
        rw [(c'.hasFDerivAt_comp hf (hβ.eventually_mem _ mem)
          (c'.isHolomorphic_coord.analyticOnNhd_comp hβ _ mem).differentiableAt.hasFDerivAt).fderiv]
        simp [β, v, c.point_coord, pullback_apply, c'.derivation_apply_eq_partialDeriv eq]
  -- For `F = z_p` this says that `v_p` is the value of `∂_q (z_p ∘ α)`.
  simp [chain, derivation_coordinate, apply_ite, ite_apply]

/-- A morphism `α` that carries base point to base point is linear in the charts: it acts on the
coordinates by its matrix `M` in the bases of the two charts. -/
theorem Chart.pullback_coordinate (c : D.Chart) {c' : D'.Chart} (base : α *ᵥ D.base = D'.base)
    {M : Matrix _ _ ℂ} (matrix : α.map Complex.ofReal * c.basis = c'.basis * M) (p : Fin D'.dim) :
    hα.pullback (c'.coordinate p) = ∑ q, M p q • c.coordinate q := by
  ext y
  have linear : c'.coord (α *ᵥ y.1) = M *ᵥ c.coord y := c'.injective <|
    calc _ = D'.harishChandraCoord (α *ᵥ D.base) (α *ᵥ y.1) := by
          rw [c'.basis_mulVec_harishChandraCoord (hα.mapsTo y.2), base]
      _ = α.map Complex.ofReal *ᵥ D.harishChandraCoord D.base y.1 :=
        hα.harishChandraCoord_mulVec y.2 base_mem_domain
      _ = c'.basis *ᵥ M *ᵥ c.coord y := by
        rw [← c.basis_mulVec_harishChandraCoord y.2, mulVec_mulVec, matrix, mulVec_mulVec]
  simpa using! congrFun linear p

end Pullback

/-! ### Automorphisms -/

/-- The Jacobian matrix of a real automorphism `g` in a chart: that of the functions `z ∘ g`, for
the coordinates `z` of the chart. -/
def Chart.autJacobian (c : D.Chart) (hg : D.IsRealAut g) :
    Matrix (Fin D.dim) (Fin D.dim) D.holomorphic :=
  Derivation.jacobian c.derivation (hg.pullback ∘ c.coordinate)

/-- In a chart the rotation by `s` about the base point is `z ↦ e^(is) z`, so its Jacobian matrix
is the scalar `e^(is)`. -/
theorem Chart.autJacobian_rotation (c : D.Chart) (s : ℝ) :
    c.autJacobian (D.isRealAut_rotation s D.base) =
      diagonal fun _ ↦ algebraMap ℂ _ (Complex.exp (s * .I)) := by
  have linear (i) : (D.isRealAut_rotation s D.base).pullback (c.coordinate i) =
      Complex.exp (s * .I) • c.coordinate i :=
    Subtype.ext (funext fun y ↦ congrFun (c.coord_rotation s y.2) i)
  ext p q : 2
  simp [autJacobian, linear, derivation_coordinate, diagonal_apply, Algebra.smul_def]

section Jacobian

variable (c : D.Chart) (hg : D.IsRealAut g)

/-! Let `z` be the coordinate functions of a chart, `ν` its grading (`Chart.grading`) and `E` its
basis of `𝔭⁺_y` (`Chart.plusBasis`), as holomorphic functions of `y`. Composition with `g` puts
`z' = z ∘ g` for `z`. -/

local notation "ι" => algebraMap ℂ (holomorphic (D := D))
local notation "G" => Matrix.map (Matrix.map g Complex.ofReal) ι
local notation "z" => Chart.coordinate c
local notation "z'" => IsMorphism.pullback (IsRealAut.toIsMorphism hg) ∘ z

/-- Let `g` be a real automorphism and `ν(y)` the vector of the Lie algebra whose adjoint, with
eigenvalues (degrees) `-1`, `0`, `1`, grades it at `y` (`Chart.grading`). Then `ν(g y) - g ν(y)` has
degree `1` for `ν(g y)`, as a holomorphic function of `y`. Here `z` and `z' = z ∘ g` are the
coordinates of `y` and `g y`, `G` is `g` with constant functions as entries, and `tangent (-ν)` is
the part of degree `1` for `ν`. -/
theorem Chart.grading_sub_mulVec_mem_tangent :
    c.grading z' - G *ᵥ c.grading z ∈ tangent (-c.grading z') := by
  -- At `y` both are short gradings whose part of degree `1` is `𝔭⁺_(g y) = g 𝔭⁺_y`.
  let ν (x) := c.grading (c.coord x)
  have aut : D.IsAutomorphism (g.map Complex.ofReal) := hg.toIsAutomorphism.map Complex.ofRealHom
  have mem {y} (hy : y ∈ D.domain) : ν (g *ᵥ y) - g.map (↑) *ᵥ ν y ∈ tangent (-ν (g *ᵥ y)) := by
    refine D.isKilling.sub_mem_tangent_neg (c.isShort_grading _)
      (aut.isShort_mulVec (c.isShort_grading _)) ?_
    rw [aut.tangent_neg_mulVec, c.tangent_neg_grading_coord hy,
      c.tangent_neg_grading_coord (hg.mapsTo hy), (hg.isTranslate hy).2]
  -- The claim is an identity of holomorphic functions, and `mem` is its value at `y`.
  simp only [Cocharacter.mem_tangent_iff] at mem ⊢
  ext a y
  simpa [ν, D.lie_apply, grading, mulVec, dotProduct] using! congrFun (mem y.2) a

/-- **The Jacobian matrix of an automorphism.** For a real automorphism `g`, the derivative
`∂(z_p ∘ g) / ∂z_q` at `y` is `B(e_p(g y), g w_q)`. Here `B` is the Killing form, `w_q` the basis of
the chart, and `e_p(y)` the basis of `𝔭⁺_y` dual to it (`Chart.plusBasis`); `z' = z ∘ g`, and `ι`
reads numbers as constant functions. So it is the map induced by `g` on the parts of degree
`-1`. -/
theorem Chart.autJacobian_eq :
    c.autJacobian hg = (c.plusBasis z')ᵀ * D.killing D.holomorphic * (G * c.basis.map ι) := by
  -- The derivatives of `ν ∘ g - g ν` are the columns of `W J - g W`. By Griffiths transversality
  -- they are orthogonal to the `e_p ∘ g`, which are dual to the columns of `W`.
  let M := c.basis.map ι * c.autJacobian hg - G * c.basis.map ι
  have derivative (q) : c.derivation q ∘ (c.grading z' - G *ᵥ c.grading z) = M.col q := by
    ext : 1
    simp [M, grading, mulVec, dotProduct, autJacobian, Matrix.mul_apply, derivation_coordinate]
  have orthogonal : (c.plusBasis z')ᵀ * D.killing D.holomorphic * M = 0 := Matrix.ext fun p q ↦ by
    have zero := c.dotProduct_killing_comp_eq_zero _ (c.derivation q)
      (c.plusBasis_mulVec_mem_tangent _ (Pi.single p 1)) (c.grading_sub_mulVec_mem_tangent hg)
    rw [derivative, mulVec_single_one] at zero
    exact (mul_mul_apply ..).trans zero
  rwa [Matrix.mul_sub, sub_eq_zero, ← Matrix.mul_assoc, transpose_plusBasis_mul_killing_mul_basis,
    Matrix.one_mul] at orthogonal

/-- The basis `E` of `𝔭⁺_y` dual to the chart (`plusBasis`) transforms like the differentials of the
coordinates: `g E Jᵀ = E ∘ g` for the Jacobian matrix `J` of `g`. Here `G` is `g` as a matrix of
constant functions. -/
theorem Chart.mul_plusBasis_mul : G * c.plusBasis z * (c.autJacobian hg)ᵀ = c.plusBasis z' := by
  -- The bases `g E` and `g W` give the projection onto the degree `1` for `g ν`, as `E` and `W` do
  -- for `ν`.
  have aut : D.IsAutomorphism G := (hg.toIsAutomorphism.map Complex.ofRealHom).map _
  let K := D.killing D.holomorphic
  have projection : D.hodgeProj (-(G *ᵥ c.grading z)) =
      G * c.plusBasis z * (G * c.basis.map ι)ᵀ * K := aut.isUnit.mul_right_cancel <| calc
    _ = G * (c.plusBasis z * (c.basis.map ι)ᵀ * (Gᵀ * K * G)) := by
      rw [← aut.isHom.mul_hodgeProj (mulVec_neg ..), hodgeProj_neg_grading,
        aut.isHom.transpose_mul_killing_mul aut.isUnit]
    _ = _ := by simp only [transpose_mul, Matrix.mul_assoc]
  -- It fixes `E ∘ g`, since `g ν` and `ν ∘ g` have the same part of degree `1`.
  have same : tangent (-(G *ᵥ c.grading z)) = tangent (-c.grading z') :=
    (c.isShort_grading _).tangent_neg_eq_of_sub_mem (c.grading_sub_mulVec_mem_tangent hg)
  calc G * c.plusBasis z * (c.autJacobian hg)ᵀ
    _ = G * c.plusBasis z * (G * c.basis.map ι)ᵀ * K * c.plusBasis z' := by
        simp [autJacobian_eq, K, D.isSymm_killing.eq, Matrix.mul_assoc]
    _ = c.plusBasis z' := projection ▸ ext_iff_mulVec.2 fun a ↦ by
        rw [← mulVec_mulVec, D.hodgeProj_mulVec,
          tangentProj_of_mem_tangent (same.ge (c.plusBasis_mulVec_mem_tangent ..))]

end Jacobian

/-- The Jacobian determinant of a real automorphism `g`, read in a chart, is `1 / j(g, ·)`. -/
theorem Chart.det_jacobian_apply (c : D.Chart) (hg : D.IsRealAut g) (y : D.domain) :
    (c.autJacobian hg).det.1 y = (D.automorphyFactor (g.map Complex.ofReal) y)⁻¹ := by
  -- At each point `E` is the standard frame times a fixed matrix `r`, which is invertible by
  -- duality. Apply the coframe to `g E Jᵀ = E ∘ g`.
  let r := D.coframe * c.dualBasis
  let g' := g.map Complex.ofReal
  let J := (c.autJacobian hg).map (evalAtPoint y)
  have dual : c.basisᵀ * D.killing ℂ * D.hodgeFrame y * r = 1 := by
    rw [Matrix.mul_assoc, ← c.plusBasis_coord y.2]
    exact c.transpose_basis_mul_killing_mul_plusBasis (c.coord y)
  have moved : g' * c.plusBasis (c.coord y) * Jᵀ = c.plusBasis (c.coord (g *ᵥ y)) := by
    simpa only [Matrix.map_mul, map_plusBasis] using!
      congrArg (·.map (evalAtPoint y)) (c.mul_plusBasis_mul hg)
  have frames : D.coframe * (g' * D.hodgeFrame y) * r * Jᵀ = r := by
    simpa [r, plusBasis_coord, hg.mapsTo y.2, ← Matrix.mul_assoc, coframe_mul_hodgeFrame] using
      congrArg (D.coframe * ·) moved
  -- Take determinants and cancel `det r`.
  have determinants : D.automorphyFactor g' y * J.det * r.det = r.det := by
    simpa [mul_right_comm] using! congrArg det frames
  rw [mul_eq_right₀ (det_ne_zero_of_left_inverse dual)] at determinants
  exact ((evalAtPoint y).map_det _).trans (eq_inv_of_mul_eq_one_right determinants)

/-- The derivative of the action of a real automorphism `g` in a chart has the determinant
`1 / j(g, ·)`. -/
theorem Chart.det_fderiv_act (c : D.Chart) (hg : D.IsRealAut g) {z} (hz : z ∈ c.target) :
    (fderiv ℂ (c.act g) z).det = (D.automorphyFactor (g.map (↑)) (c.point z))⁻¹ := by
  -- The matrix of the derivative is the value of `autJacobian`, whose determinant is known.
  let y : D.domain := ⟨_, c.point_mem hz⟩
  have entry (p q) : fderiv ℂ (c.act g · p) z (Pi.single q 1) = (c.autJacobian hg p q).1 y := by
    rw [autJacobian, Derivation.jacobian_apply, c.derivation_apply_eq_partialDeriv
      (f := fun x ↦ c.coord (g *ᵥ x) p) fun _ ↦ rfl, partialDeriv, c.coord_point hz]
    rfl
  exact ((c.analyticOnNhd_act hg z hz).differentiableAt.det_fderiv_eq (evalAtPoint y) entry).trans
    (c.det_jacobian_apply hg y)

/-- The Jacobian determinant of a real automorphism is a unit of the ring of holomorphic functions.
Its inverse is the automorphy factor. -/
theorem Chart.isUnit_det_autJacobian (c : D.Chart) (hg : D.IsRealAut g) :
    IsUnit (c.autJacobian hg).det := by
  refine .of_mul_eq_one (D.toHolomorphic (D.automorphyFactor (g.map Complex.ofReal))) ?_
  ext y
  simp [c.det_jacobian_apply, toHolomorphic_apply (automorphyFactor_mem_growthLE _).1,
    hg.automorphyFactor_ne_zero y.2]

/-- The slash operator `F ↦ F(g y) / j(g, y) ^ k` of weight `k`, as a linear map of the ring of
holomorphic functions: composition with `g`, times the `k`-th power of the holomorphic function
`1 / j(g, ·)`. -/
def IsRealAut.slashHom (hg : D.IsRealAut g) (k : ℕ) : D.holomorphic →ₗ[ℂ] D.holomorphic :=
  D.toHolomorphic (fun y => (D.automorphyFactor (g.map Complex.ofReal) y)⁻¹) ^ k •
    hg.pullback.toLinearMap

/-- The value of `F ∣ g` at `y` is `F(g y) / j(g, y) ^ k`. -/
theorem IsRealAut.slashHom_apply (hg : D.IsRealAut g) (F : D.holomorphic) (y : D.domain) :
    (hg.slashHom k F).1 y = F.1 (hg.onDomain y) / D.automorphyFactor (g.map (↑)) y ^ k := by
  simp [slashHom, toHolomorphic_apply hg.inv_automorphyFactor_mem_growthLE.1, div_eq_inv_mul,
    pullback_apply]

/-- The translate `F ∣ g` vanishes at `y` if and only if `F` vanishes at `g y`. -/
theorem IsRealAut.slashHom_apply_eq_zero_iff (hg : D.IsRealAut g) {F : D.holomorphic}
    {y : D.domain} : (hg.slashHom k F).1 y = 0 ↔ F.1 (hg.onDomain y) = 0 := by
  simp [hg.slashHom_apply, hg.automorphyFactor_ne_zero y.2]

/-- In every chart, `F ∣ g` is `F ∘ g` times the `k`-th power of the Jacobian determinant of `g`. -/
theorem Chart.slashHom_eq (c : D.Chart) (hg : D.IsRealAut g) (F : D.holomorphic) :
    hg.slashHom k F = (c.autJacobian hg).det ^ k * hg.pullback F := by
  ext y
  simp [hg.slashHom_apply, c.det_jacobian_apply, div_eq_inv_mul, pullback_apply]

/-- The slash operator on the ring agrees with the slash operator on holomorphic functions defined
on the whole Lie algebra. -/
theorem IsRealAut.toHolomorphic_slash (hg : D.IsRealAut g) (hf : D.IsHolomorphic f) :
    D.toHolomorphic (D.slash k g f) = hg.slashHom k (D.toHolomorphic f) :=
  toHolomorphic_eq_of_forall_apply_eq fun y => by
    rw [hg.slashHom_apply, toHolomorphic_apply hf, slash]

/-! ### Wronskians -/

section Wronskian

variable (c : D.Chart) {f : Fin (D.dim + 1) → (Fin n → ℝ) → ℂ}

/-- If the elements `a_i` of the ring of holomorphic functions agree on the domain with the
functions `f_i`, then their Wronskian, the determinant of their first jets, has the values of the
Wronskian of the `f_i`. -/
theorem Chart.wronskian_apply {a : Fin (D.dim + 1) → D.holomorphic} {y : D.domain}
    (eq : ∀ i (y : D.domain), (a i).1 y = f i y) :
    (Derivation.wronskian c.derivation a).1 y = c.wronskian f y :=
  ((evalAtPoint y).map_det _).trans <| congrArg det <| Matrix.ext fun i q =>
    q.cases (by simpa using! eq i y)
      fun q => c.derivation_apply_eq_partialDeriv (eq i) q y

/-- The Wronskian of holomorphic functions is holomorphic. -/
theorem Chart.isHolomorphic_wronskian (hf : ∀ i, D.IsHolomorphic (f i)) :
    D.IsHolomorphic (c.wronskian f) := by
  -- It has the values of a determinant `W` over the ring of holomorphic functions.
  let W := Derivation.wronskian c.derivation (D.toHolomorphic ∘ f)
  have values : D.restrict (c.wronskian f) = W.1 :=
    funext fun y ↦ (c.wronskian_apply fun i ↦ toHolomorphic_apply (hf i)).symm
  rw [← restrict_mem_holomorphic, values]
  exact W.2

/-- The constant `1` and the coordinates of a chart have the Wronskian `1`. -/
theorem Chart.wronskian_homogeneousCoord {y} (hy : y ∈ D.domain) :
    c.wronskian c.homogeneousCoord y = 1 := by
  -- It is the Jacobian determinant of the coordinates.
  have jacobian : Derivation.jacobian c.derivation c.coordinate = 1 :=
    Matrix.ext fun p q ↦ c.derivation_coordinate q p
  rw [← c.wronskian_apply (a := Fin.cons 1 c.coordinate) (y := ⟨y, hy⟩)
    (Fin.cases (fun _ ↦ rfl) fun _ _ ↦ rfl), Derivation.wronskian_eq_det _ rfl]
  simp [jacobian]

/-- The chain rule for Wronskians, in any degrees `e`: composing the `a_i` with a real automorphism
`g` composes their Wronskian with `g` and multiplies it by the Jacobian determinant of `g`. -/
theorem Chart.wronskian_pullback (hg : D.IsRealAut g) (a : Fin (D.dim + 1) → D.holomorphic) (e) :
    Derivation.wronskian c.derivation (fun i => hg.pullback (a i)) e =
      hg.pullback (Derivation.wronskian c.derivation a e) * (c.autJacobian hg).det :=
  Derivation.wronskian_comp hg.pullback.toRingHom _ fun q i => c.derivation_pullback _ c q (a i)

/-- **The Wronskian commutes with the slash action.** The slash by `g` in weight `(N + 1) k + 1` of
the Wronskian of the `a_i` is the Wronskian of their slashes `a_i ∣ g` in weight `k`. -/
theorem Chart.slashHom_wronskian (hg : D.IsRealAut g) (a : Fin (D.dim + 1) → D.holomorphic) :
    hg.slashHom (D.wronskianDegree k) (Derivation.wronskian c.derivation a) =
      Derivation.wronskian c.derivation fun i => hg.slashHom k (a i) := by
  -- Each `a_i ∣ g = J ^ k (a_i ∘ g)` has the factor `J ^ k`, and the chain rule gives one more `J`.
  simp only [c.slashHom_eq, Derivation.wronskian_mul, c.wronskian_pullback hg]
  ring

/-- The same law for holomorphic functions `f_i` on the Lie algebra, at a point of the domain. -/
theorem Chart.wronskian_slash (hf : ∀ i, D.IsHolomorphic (f i)) (hg : D.IsRealAut g) {y}
    (hy : y ∈ D.domain) : c.wronskian (fun i => D.slash k g (f i)) y =
      D.slash (D.wronskianDegree k) g (c.wronskian f) y := by
  -- Read the `f_i` as elements `a_i` of the ring, and evaluate the law for them at `y`.
  let a := D.toHolomorphic ∘ f
  have values (i y) : (a i).1 y = f i y := toHolomorphic_apply (hf i) y
  have slashed (i y) : (hg.slashHom k (a i)).1 y = D.slash k g (f i) y := by
    rw [hg.slashHom_apply, values, slash]
  rw [← c.wronskian_apply (y := ⟨y, hy⟩) slashed, ← c.slashHom_wronskian, hg.slashHom_apply,
    c.wronskian_apply values, slash]

end Wronskian

/-! ### Polynomial growth -/

variable (D) in
/-- Restriction to the domain, from the functions of moderate growth (holomorphic on the domain, of
polynomial growth) to the ring of holomorphic functions. Its range is the subring of functions of
moderate growth. -/
def moderateGrowthToHolomorphic : D.moderateGrowth →ₐ[ℂ] D.holomorphic :=
  (D.restrict.comp D.moderateGrowth.val).codRestrict _ fun f => restrict_mem_holomorphic.2 f.2.1

/-- The partial derivatives of a function of moderate growth have moderate growth. -/
theorem Chart.derivation_mem_range_moderateGrowthToHolomorphic (c : D.Chart) (q : Fin D.dim)
    {F : D.holomorphic} (hF : F ∈ D.moderateGrowthToHolomorphic.range) :
    c.derivation q F ∈ D.moderateGrowthToHolomorphic.range := by
  obtain ⟨f, rfl⟩ := hF
  exact ⟨⟨_, c.partialDeriv_mem_moderateGrowth f.2 q⟩, Subtype.ext <| funext fun y =>
    (c.derivation_apply_eq_partialDeriv (fun _ => rfl) q y).symm⟩

/-- The pull-back of a function of moderate growth has moderate growth. -/
theorem pullback_mem_range {α : Matrix (Fin n') (Fin n) ℝ} (hα : D.IsMorphism D' α)
    {F : D'.holomorphic} (hF : F ∈ D'.moderateGrowthToHolomorphic.range) :
    hα.pullback F ∈ D.moderateGrowthToHolomorphic.range := by
  obtain ⟨f, rfl⟩ := hF
  exact ⟨⟨f.1 ∘ α.mulVec, hα.comp_mem_moderateGrowth f.2⟩, rfl⟩

/-- A holomorphic function is a form of weight `k` for `Λ` if and only if it has moderate growth and
the slash operator of weight `k` of every element of `Λ` fixes it. -/
theorem mem_formSpace_iff {Λ : Subgroup D.aut} {F : D.holomorphic} :
    F ∈ D.formSpace Λ k ↔ F ∈ D.moderateGrowthToHolomorphic.range ∧
      ∀ γ ∈ Λ, (isRealAut_coe γ).slashHom k F = F := by
  simp only [Subtype.ext_iff, funext_iff, IsRealAut.slashHom_apply, Subtype.forall]
  constructor
  · rintro ⟨f, hf, eq⟩
    obtain rfl : D.moderateGrowthToHolomorphic ⟨f, hf.1⟩ = F := Subtype.ext eq
    exact ⟨⟨_, rfl⟩, fun γ hγ => hf.2 ⟨γ, hγ⟩⟩
  · rintro ⟨⟨f, rfl⟩, fixed⟩
    exact ⟨f, ⟨f.2, fun γ => fixed γ γ.2⟩, rfl⟩

end HermitianDatum
