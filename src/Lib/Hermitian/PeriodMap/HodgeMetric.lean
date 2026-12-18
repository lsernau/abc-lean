import Lib.LinearAlgebra.PositiveForm.Determinant
import Lib.Hermitian.Datum.Image
import Lib.Hermitian.HodgeSystem.FixedPart
import Lib.Hermitian.ArithmeticGroup.FreeAction
import Lib.Hermitian.Slice.Direction

/-!
# The variation of Hodge structure along a holomorphic map

This file shows that a holomorphic map `β` to a hermitian symmetric domain makes the Lie algebra `𝔤`
a polarised variation of Hodge structure, in the form needed for the theorem of the fixed part. The
domain of the datum `D` lies in `𝔤 ⊗ ℝ`. The Hodge form at a point `y` is the positive definite form
`-B (x, θ x)`, where `B` is the Killing form and `θ = 1 + 2 (ad y)²` the Cartan involution.

The Hodge forms `H` along `β` are a Hodge metric: they satisfy `dH(w) = H dK(i w)`, where the
operator `K = 2 ad β` is skew and bounded (`IsHolomorphicMap.isHodgeMetricAt`). This follows from
the Cauchy–Riemann equation for `β`. The same holds for the Hodge forms of a representation of
weight one (`IsPolarizedRep.isHodgeMetricAt`), which change no faster than those of `𝔤`
(`IsPolarizedRep.isComparable`). So a holomorphic map on the universal cover of the complement of a
hypersurface in affine space, equivariant for a group of deck transformations, defines an integral
representation with an invariant Hodge metric (`hodgeSystem`). This is used for the monodromy of
subvarieties, for the Ax–Schanuel theorem and for normal functions.
-/

open Matrix Set Submodule

noncomputable section

/-- Let `U` be a space of rational matrices. An element `a` of `𝔤 ⊗ K` lies in the `K`-span of the
rational `x` with `ad x ∈ U` if and only if `ad a` lies in the `K`-span of `U`. -/
theorem LieLattice.mem_piBaseChange_comap_ad_iff {n : ℕ} (L : LieLattice n) {K : Type} [CommRing K]
    [Algebra ℚ K] {U : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ)} {a : Fin n → K} :
    a ∈ (U.comap (L.ad ℚ)).piBaseChange K ↔ L.ad K a ∈ spanOver ℚ K U := by
  -- Both spans are tested with `ℚ`-linear forms on `K`, and these commute with `ad`.
  have component (φ : K →ₗ[ℚ] ℚ) : (L.ad K a).map φ = L.ad ℚ (φ ∘ a) := by
    ext i j
    simp [ad_eq_sum, Matrix.sum_apply, mul_comm (a _), mul_comm (φ _), ← zsmul_eq_mul]
  simp only [mem_piBaseChange_iff_forall_comp_mem, mem_spanOver_iff, component]
  rfl

namespace HermitianDatum

open LieLattice

variable {n : ℕ} {D : HermitianDatum n}

section

open scoped Matrix.Norms.Operator

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {β : E → Fin n → ℝ} {s : Set E}
  (hβ : D.IsHolomorphicMap β s) {z : E} (hz : z ∈ s)
include hβ hz

/-- Along a holomorphic map `β` to the domain, the Hodge forms `H` are a Hodge metric with the
operator `K = 2 ad β`: we have `dH(w) = H dK(i w)`, and `K` is skew for `H` with `|K v|² ≤ 8 |v|²`.
The proof gives the bound `4`; the applications use `8`, which also bounds the rate at which the
forms vary on a disc (`IsNearlyHodge`). -/
theorem IsHolomorphicMap.isHodgeMetricAt :
    IsHodgeMetricAt 8 (fun w => (2 : ℝ) • D.ad ℝ (β w)) (fun w => D.hodgeForm (β w)) z := by
  have point := mem_periodPoints (hβ.mapsTo hz)
  have analytic := hβ.analyticOnNhd z hz
  let A := D.ad ℝ
  have hA : AnalyticAt ℝ A (β z) := A.analyticAt_comp analyticAt_id
  have expand (y) : D.hodgeForm y = -D.killing ℝ + ((-2 : ℝ) • D.killing ℝ) * (A y * A y) := by
    simp [A, hodgeForm, cartanInvolution, mul_add, sq, add_comm]
  let a := D.ad ℝ (β z)
  let H := D.hodgeForm (β z)
  have skew : aᵀ * H = -(H * a) := by
    rw [transpose_ad_mul_hodgeForm point, cartanInvolution_mulVec_self]
  refine .mono (k := 4) ⟨((2 : ℝ) • A).analyticAt_comp analytic, ?analyticAt_H,
    (hβ.eventually_mem z hz).mono fun _ => posDef_hodgeForm, fun w => ?fderiv_eq,
    by simp [skew, a, H], ?bounded⟩ (by simp)
  case analyticAt_H =>
    simp only [expand]
    fun_prop
  case fderiv_eq =>
    -- By the Cauchy–Riemann equation `dβ(w) = [β, v]` for the tangent vector `v = dβ(i w)`. The
    -- Hodge form moves with the point, so `dH(w) = (ad v)ᵀ H + H ad v`; and `ad v` is self-adjoint.
    let v := fderiv ℝ β z (Complex.I • w)
    have dβ : fderiv ℝ β z w = ⁅β z, v⁆ := by
      simpa [smul_smul, -lie_skew] using hβ.cauchyRiemann z hz (Complex.I • w)
    have tangent : v ∈ D.tangent (β z) :=
      mem_of_eq_of_mem (hβ.cauchyRiemann z hz w) (neg_mem lie_mem_tangent)
    have dA : fderiv ℝ (fun u => A (β u)) z w = A ⁅β z, v⁆ :=
      (A.fderiv_comp_apply analytic w).trans (congrArg A dβ)
    calc fderiv ℝ (fun u => D.hodgeForm (β u)) z w = (D.ad ℝ v)ᵀ * H + H * D.ad ℝ v := by
          -- Differentiate `H = -B - 2 B a²` with `da = [a, ad v]`; `ad v` is skew for `B`.
          simp (disch := fun_prop) only [H, expand, fderiv_matrix_add, fderiv_matrix_mul, dA]
          simp [A, ad_lie, mul_add, mul_sub, sub_mul, add_mul, ← mul_assoc,
            transpose_ad_mul_killing]
          module
      _ = H * (2 : ℝ) • D.ad ℝ v := by
          rw [transpose_ad_mul_hodgeForm_of_mem_tangent point tangent, two_smul, mul_add]
      _ = _ := congrArg _ (((2 : ℝ) • A).fderiv_comp_apply analytic _).symm
  case bounded =>
    -- The operator `1 + a²` is an orthogonal projection, so `|v|² - |a v|² = |(1 + a²) v|²`.
    have pos : H.PosSemidef := (posDef_hodgeForm (hβ.mapsTo hz)).posSemidef
    have cube : a * (a * a) = -a := by simpa [pow_succ', add_eq_zero_iff_eq_neg] using point.1
    have eq : H - aᵀ * H * a = (1 + a * a)ᵀ * H * (1 + a * a) := by
      simp [add_mul, mul_add, skew, ← mul_assoc aᵀ H, mul_assoc, cube]
    have contracts : (H - aᵀ * H * a).PosSemidef := eq ▸ pos.conjTranspose_mul_mul_same _
    norm_num [smul_smul, ← smul_sub, contracts.smul, a, H]

end

/-- If the Hodge norms at two points agree up to `c`, the Hodge forms agree up to `c²`. -/
theorem HodgeNormsComparable.isComparable {c x y} (near : D.HodgeNormsComparable c x y) :
    IsComparable (c ^ 2) (D.hodgeForm x) (D.hodgeForm y) :=
  ⟨posDef_hodgeForm near.mem, posDef_hodgeForm near.mem_right, one_le_pow₀ near.one_le,
    fun v => ⟨near.le v, near.symm.le v⟩⟩

/-! ### Representations of weight one -/

variable {κ : Type} [Fintype κ] [DecidableEq κ] {ρ : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ}
  {B : Matrix κ κ ℝ}

variable (D ρ B) in
/-- A polarised representation of weight one: `𝔤_ℝ` acts by `ρ` and keeps the bilinear form `B`, and
each point `y` of the domain gives a complex structure `2 ρ y` with the positive definite Hodge form
`B(v, ρ(y) w)`. The example is the homology of a family of abelian varieties over the domain. -/
structure IsPolarizedRep : Prop where
  map_lie x y : ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x
  skew x : (ρ x)ᵀ * B = -(B * ρ x)
  mul_self : ∀ y ∈ D.domain, ρ y * ρ y = (-1 / 4 : ℝ) • 1
  posDef : ∀ y ∈ D.domain, (B * ρ y).PosDef

namespace IsPolarizedRep

variable (h : D.IsPolarizedRep ρ B)
include h

section

open scoped Matrix.Norms.Operator

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {β : E → Fin n → ℝ} {s : Set E}
  (hβ : D.IsHolomorphicMap β s) {z : E} (hz : z ∈ s)
include hβ hz

/-- **The Cauchy–Riemann equation in weight one.** Along a holomorphic map `β` to the domain the
complex structure `j = -2 ρ β` satisfies `dj(i w) = j dj(w)`. -/
theorem map_fderiv_I_smul (w : E) :
    ρ (fderiv ℝ β z (Complex.I • w)) = (-2 : ℝ) • (ρ (β z) * ρ (fderiv ℝ β z w)) := by
  -- Let `r = ρ β`, `a = ρ dβ(w)` and `b = ρ dβ(i w)`. The equation `dβ(i w) = -[β, dβ(w)]` at `w`
  -- and at `i w` gives `b = -[r, a]` and `a = [r, b]`. As `r²` is scalar, `a` anticommutes with
  -- `r`.
  set r := ρ (β z)
  set a := ρ (fderiv ℝ β z w)
  set b := ρ (fderiv ℝ β z (Complex.I • w))
  have b_eq : b = a * r - r * a := by simp [a, b, r, hβ.cauchyRiemann z hz, h.map_lie]
  have a_eq : a = r * b - b * r := by
    simpa [smul_smul, -lie_skew, h.map_lie] using congr(-ρ $(hβ.cauchyRiemann z hz (Complex.I • w)))
  have anticommutes : r * a + a * r = 0 :=
    calc _ = r * r * b - b * (r * r) := by
          rw [a_eq]
          noncomm_ring
      _ = 0 := by simp [r, h.mul_self _ (hβ.mapsTo hz)]
  linear_combination (norm := module) b_eq + anticommutes

/-- Along a holomorphic map `β` to the domain the Hodge forms `H = B ρ(β)` of a representation of
weight one are a Hodge metric with the operator `K = 2 ρ β`: we have `dH(w) = H dK(i w)`, and `K` is
skew for `H` with `|K v|² ≤ 8 |v|²`. The proof gives the bound `1`; `8` is the bound used for
`𝔤`. -/
theorem isHodgeMetricAt :
    IsHodgeMetricAt 8 (fun u => (2 : ℝ) • ρ (β u)) (fun u => B * ρ (β u)) z := by
  have analytic := hβ.analyticOnNhd z hz
  let H := LinearMap.mulLeft ℝ B ∘ₗ ρ
  have square : ρ (β z) * ρ (β z) = (-1 / 4 : ℝ) • 1 := h.mul_self _ (hβ.mapsTo hz)
  refine .mono (k := 1) ⟨((2 : ℝ) • ρ).analyticAt_comp analytic, H.analyticAt_comp analytic,
    (hβ.eventually_mem z hz).mono fun _ => h.posDef _, fun w => ?fderiv_eq,
    by simp [← mul_assoc, h.skew], ?bounded⟩ (by simp)
  case fderiv_eq =>
    -- With `r = ρ β` we have `H dK(i w) = B r · 2 · (-2 r) dr(w) = B dr(w)`, as `4 r² = -1`.
    calc _ = B * ρ (fderiv ℝ β z w) := H.fderiv_comp_apply analytic w
      _ = B * ρ (β z) * (2 : ℝ) • ρ (fderiv ℝ β z (Complex.I • w)) := by
          norm_num [h.map_fderiv_I_smul hβ hz, mul_assoc, ← mul_assoc (ρ (β z)), square, smul_smul]
      _ = _ := congrArg _ (((2 : ℝ) • ρ).fderiv_comp_apply analytic _).symm
  case bounded =>
    -- The complex structure `K` is an isometry, so `|v|² - |K v|² = 0`.
    have isometry : ((2 : ℝ) • ρ (β z))ᵀ * (B * ρ (β z)) * (2 : ℝ) • ρ (β z) = B * ρ (β z) := by
      norm_num [← mul_assoc _ B, h.skew, mul_assoc, square, smul_smul]
    simpa only [isometry, Nat.cast_one, one_smul, sub_self] using PosSemidef.zero

end

variable {x y : Fin n → ℝ}

omit h in
variable (ρ B) in
/-- The *moment* of a vector `w` is the linear form `z ↦ B(w, ρ(z) w)` on `𝔤_ℝ`. For each
nondegenerate form `G` on `𝔤_ℝ` it is the `G`-product with a vector. -/
theorem exists_dotProduct_mulVec_eq_moment {G : Matrix (Fin n) (Fin n) ℝ} (unit : IsUnit G) (w) :
    ∃ u, ∀ z, u ⬝ᵥ G *ᵥ z = w ⬝ᵥ (B * ρ z) *ᵥ w := by
  -- The moment `ℓ` is the dot product with a vector `v`. Write `v = u G`.
  let ℓ := dotProductBilin ℝ ℝ w ∘ₗ (mulVecBilin ℝ ℝ).flip w ∘ₗ LinearMap.mulLeft ℝ B ∘ₗ ρ
  obtain ⟨v, hv⟩ := (dotProductEquiv ℝ _).surjective ℓ
  obtain ⟨u, rfl⟩ := vecMul_surjective_iff_isUnit.2 unit v
  exact ⟨u, fun z => (dotProduct_mulVec ..).trans congr($hv z)⟩

/-- The Cartan involution at `y` is the conjugation by the complex structure `-2 ρ(y)`. So it takes
the moment `z ↦ B(w, ρ(z) w)` of `w` to that of `2 ρ(y) w`. -/
theorem moment_cartanInvolution (hy : y ∈ D.domain) (w z) :
    w ⬝ᵥ (B * ρ (D.cartanInvolution y *ᵥ z)) *ᵥ w = 4 * (ρ y *ᵥ w ⬝ᵥ (B * ρ z) *ᵥ ρ y *ᵥ w) := by
  rw [← dotProduct_transpose_mul_mul_mulVec]
  simp [D.map_cartanInvolution_mulVec h.map_lie (h.mul_self y hy), ← mul_assoc, h.skew, neg_mulVec,
    smul_mulVec]

/-- Let the complex structures at `x` and `y` take proportional values at a vector `w ≠ 0`, with
the factor `a`. If the Hodge norms on `𝔤_ℝ` at `x` and `y` agree up to `c`, then `a ≤ c`. -/
theorem le_of_mulVec_eq_smul {c} (near : D.HodgeNormsComparable c x y) {w a} (ne : w ≠ 0)
    (eigen : ρ x *ᵥ w = a • ρ y *ᵥ w) : a ≤ c := by
  -- The moment `ℓ` of `w` has `ℓ θ_x = a² ℓ θ_y`.
  have hy := near.mem_right
  let θ := D.cartanInvolution
  let ℓ (z) := w ⬝ᵥ (B * ρ z) *ᵥ w
  have scales (z) : ℓ (θ x *ᵥ z) = a ^ 2 * ℓ (θ y *ᵥ z) := by
    simp only [ℓ, θ, h.moment_cartanInvolution near.mem, h.moment_cartanInvolution hy, eigen,
      mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  -- The moment is the Killing product with a vector `u`, which is not zero as `ℓ y > 0`. Its Hodge
  -- norms at `x` and `y` differ by the factor `|a|`.
  obtain ⟨u, ℓ_eq : ∀ z, u ⬝ᵥ D.killing ℝ *ᵥ z = ℓ z⟩ :=
    exists_dotProduct_mulVec_eq_moment ρ B (D.isKilling.isUnit_killing ℝ) w
  have u_ne : u ≠ 0 := fun zero =>
    ((h.posDef y hy).dotProduct_mulVec_pos ne).ne (by simpa [zero] using! ℓ_eq y)
  have factor : D.hodgeNormSq x u = a ^ 2 * D.hodgeNormSq y u := by
    simp only [hodgeNormSq_eq_neg_killing_cartanInvolution, ℓ_eq, scales, mul_neg, θ]
  exact le_of_sq_le_sq (le_of_mul_le_mul_right (factor.ge.trans (near.le u))
    ((posDef_hodgeForm hy).dotProduct_mulVec_pos u_ne)) near.pos.le

/-- If the Hodge norms on `𝔤_ℝ` at two points agree up to the factor `c`, the Hodge forms of a
representation of weight one agree up to the factor `c²`, like the Hodge forms of `𝔤_ℝ`. The proof
gives the factor `c`. -/
theorem isComparable {c} (near : D.HodgeNormsComparable c x y) :
    IsComparable (c ^ 2) (B * ρ x) (B * ρ y) := by
  suffices le : ∀ {x y}, D.HodgeNormsComparable c x y →
      ∀ v, v ⬝ᵥ (B * ρ x) *ᵥ v ≤ c * (v ⬝ᵥ (B * ρ y) *ᵥ v) from
    .mono ⟨h.posDef x near.mem, h.posDef y near.mem_right, near.one_le,
      fun v => ⟨le near v, le near.symm v⟩⟩ (le_self_pow₀ near.one_le two_ne_zero)
  -- The first form is the second times `T = (ρ y)⁻¹ ρ x`. The eigenvalues of `T` are at most `c`.
  intro x y near
  have hx := near.mem
  have hy := near.mem_right
  let T := (-4 : ℝ) • (ρ y * ρ x)
  have mul_T : ρ y * T = ρ x := by norm_num [T, ← mul_assoc, h.mul_self y hy, smul_smul]
  have adjoint : Tᵀ * (B * ρ y) = B * ρ y * T :=
    calc _ = (B * ρ y * T)ᵀ := by rw [transpose_mul _ T, (h.posDef y hy).isHermitian.isSymm]
      _ = _ := by rw [mul_assoc, mul_T, (h.posDef x hx).isHermitian.isSymm]
  rw [← mul_T, ← mul_assoc]
  refine (h.posDef y hy).form_le_of_spectrum_le adjoint fun a ha ↦ ?_
  obtain ⟨w, ne, eigen⟩ := mem_spectrum_iff_exists_mulVec_eq.1 ha
  exact h.le_of_mulVec_eq_smul near ne (by rw [← mul_T, ← mulVec_mulVec, eigen, mulVec_smul])

end IsPolarizedRep

variable (D) in
/-- The representation of the integral automorphisms of the datum by matrices over the ring `R`. -/
def autMatrix (R : Type) [CommRing R] : D.aut →* Matrix (Fin n) (Fin n) R :=
  (Int.castRingHom R).mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp D.aut.subtype)

/-- The variation of Hodge structure on `𝔤` along a `ρ`-equivariant holomorphic map `f` from a
universal cover to the domain, as a Hodge local system. Its monodromy is `ρ`, its metric at `x` is
the Hodge form of `f x`, and its operator `K` is `2 ad (f x)`. -/
def hodgeSystem {ι : Type} [Fintype ι]
    {p : UniversalCover ι} {G : Subgroup (deck p)} {f : p.Y → D.domain} {ρ : G →* D.aut}
    (equivariant : ∀ γ x, f (γ • x) = ρ γ • f x)
    (holomorphic : ∀ x, D.IsHolomorphicMap ((f ·) ∘ p.sheet x) (p.sheet x).source) :
    p.HodgeLocalSystem G (Fin n) where
  ρ := (D.autMatrix ℝ).comp ρ
  K x := (2 : ℝ) • D.ad ℝ (f x)
  H x := D.hodgeForm (f x)
  k := _
  isHodgeMetricAt x _ := (holomorphic x).isHodgeMetricAt
  invariant γ x := by
    rw [equivariant]
    exact transpose_mul_hodgeForm_act_mul (ρ γ)
  integral _ _ _ := ⟨_, rfl⟩

end HermitianDatum
