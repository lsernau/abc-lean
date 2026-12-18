import Lib.Hermitian.SpecialPoint.Basic
import Lib.Hermitian.Datum.Faithful
import Lib.GradedDatum.Grading

/-!
# The domain of a graded Shimura datum and its automorphisms

This file gives coordinates on the domain of a mixed Shimura datum and describes its automorphisms.
The datum `D` is a Lie lattice `P = P₀ ⊕ P₁ ⊕ P₂` graded by an element `w`. A point of its domain is
a Hodge cocharacter `exp (ad (v + s)) (-i J - w / 2)` in `P ⊗ ℂ`, written `(J, v, s)`, where
`v ∈ P₁` is real, `s ∈ P₂` is complex, and `J ∈ P₀` is a pure point, that is, a point of a hermitian
symmetric domain.

The unipotent radical `P₁ ⊕ P₂`, in short the radical, acts transitively on the translates of `w` by
its vectors. Hence the
exponential of a real element that centralises `P₂` is a real automorphism, that is, it keeps the
domain and fixes `P₂` pointwise (`isRealAut_innerAut`), and every real automorphism is the
exponential of an element of the radical times a graded one, which fixes `w`
(`IsRealAut.exists_eq_innerAut_mul`). Integral automorphisms permute the subdomains of subalgebras
(`smul_subdomain`). `Lib.GradedDatum.Polarization` continues from here.

Reference: Pink, Arithmetical compactification of mixed Shimura varieties, 1990, ch. 2; Gao, Towards
the André-Oort conjecture for mixed Shimura varieties, 2017 (arXiv 1310.1302), Def. 2.4, §2.2,
(4.1).
-/

open Matrix Complex Set LieLattice

namespace GradedShimuraDatum

variable {n : ℕ} {D : GradedShimuraDatum n} {Γ : Subgroup D.aut} (γ : D.aut)
  {μ s : Fin n → ℂ} {u U : Submodule ℚ (Fin n → ℚ)} {S : Set (Fin n → ℂ)}

/-! ### Real and complex vectors -/

theorem map_ofReal_proj (k : ℤ) : (D.proj ℝ k).map ofReal = D.proj ℂ k :=
  (D.isGradingElement ℝ).map_degreeProj ofRealHom k

theorem ofReal_mem_degrees {T} {x : Fin n → ℝ} (hx : x ∈ D.degrees (D.gradingElement ℝ) T) :
    ofReal ∘ x ∈ D.degrees (D.gradingElement ℂ) T :=
  (comp_mem_degrees_iff ofRealHom).2 hx

/-- A real matrix that fixes `P_k ⊗ ℝ` pointwise fixes `P_k ⊗ ℂ` pointwise. -/
theorem map_ofReal_mulVec_eq {k : ℤ} {A : Matrix (Fin n) (Fin n) ℝ}
    (fixed : ∀ x ∈ D.gradedPiece ℝ k, A *ᵥ x = x) (hs : s ∈ D.gradedPiece ℂ k) :
    A.map ofReal *ᵥ s = s := by
  simpa using! Submodule.map_mulVec_eq_of_mem_piBaseChange (A := A) (B := 1) (by simpa)
    ((piBaseChange_degrees (h := D.gradingElement ℝ) ℂ).ge hs)

/-! ### The unipotent radical -/

section Unipotent

variable {𝕜 : Type} [RCLike 𝕜] {x : Fin n → 𝕜} (hx : x ∈ D.unipotentRadicalOf 𝕜)
include hx

/-- For `x` in the radical, `exp (ad x) = 1 + ad x + (ad x)² / 2`. -/
theorem innerAut_eq_of_mem_unipotentRadicalOf :
    D.innerAut 𝕜 x = 1 + D.ad 𝕜 x + (2⁻¹ : 𝕜) • D.ad 𝕜 x ^ 2 :=
  LieLattice.innerAut_eq_of_ad_cube_eq_zero <| ext_iff_mulVec.2 fun u => by
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact lie_eq_zero_of_two_lt hx (lie_mem_degrees (U := .Ici 2) hx (lie_mem_radical hx u))

/-- For `x` in the radical, `exp (ad x) - 1` raises degrees: it maps the vectors of degrees at
least `k` to vectors of degrees at least `k + 1`. -/
theorem innerAut_mulVec_sub_mem_degreeGE {k y} (hy : y ∈ D.degreeGE (D.gradingElement 𝕜) k) :
    D.innerAut 𝕜 x *ᵥ y - y ∈ D.degreeGE (D.gradingElement 𝕜) (k + 1) :=
  innerAut_mulVec_sub_mem (fun _ => lie_mem_degrees hx) (lie_mem_degrees hx hy)

/-- For `x` in the radical, `exp (ad x)` does not change the component of degree zero of a
vector. -/
theorem proj_mul_innerAut : D.proj 𝕜 0 * D.innerAut 𝕜 x = D.proj 𝕜 0 := by
  -- The projection is a homomorphism that maps `x` to zero.
  rw [isEndomorphism_proj_zero.mul_innerAut, mem_unipotentRadicalOf_iff.1 hx, D.innerAut_zero,
    one_mul]

/-- A homomorphism of Lie algebras that vanishes on `w` does not see `exp (ad x)`, for `x` in the
radical. -/
theorem mul_innerAut_of_isHom {m} {L : LieLattice m} {M : Matrix (Fin m) (Fin n) 𝕜}
    (hom : D.IsHom L M) (w_eq : M *ᵥ D.gradingElement 𝕜 = 0) : M * D.innerAut 𝕜 x = M := by
  rw [← mul_proj_zero_of_isHom hom w_eq, Matrix.mul_assoc, proj_mul_innerAut hx]

end Unipotent

/-- For `s ∈ P₂ ⊗ ℂ`, `exp (ad s) = 1 + ad s`. -/
theorem innerAut_eq_of_mem_gradedPiece_two (hs : s ∈ D.gradedPiece ℂ 2) :
    D.innerAut ℂ s = 1 + D.ad ℂ s := ext_iff_mulVec.2 fun y => by
  have square : ⁅s, ⁅s, y⁆⁆ = 0 :=
    lie_eq_zero_of_two_lt hs (lie_mem_radical (mem_degrees_of_subset hs) y)
  simp [innerAut_mulVec_of_lie_lie_eq_zero square, add_mulVec]

/-- The exponentials of the radical `P₁ ⊕ P₂` act transitively on the coset `w + (P₁ ⊕ P₂)` of the
grading element `w`: a real vector `h` whose component in `P₀` is `w` is moved to `w` by
`exp (-ad (v + t))` for some `v ∈ P₁` and `t ∈ P₂`. -/
theorem exists_innerAut_mulVec_eq_gradingElement {h} (eq : D.proj ℝ 0 *ᵥ h = D.gradingElement ℝ) :
    ∃ v ∈ D.gradedPiece ℝ 1, ∃ t ∈ D.gradedPiece ℝ 2,
      D.innerAut ℝ (-(v + t)) *ᵥ h = D.gradingElement ℝ := by
  -- If `h = w + v + t`, then `z = v + t / 2` has `[z, h] = -v - t` and `[z, [z, h]] = 0`.
  obtain ⟨v, hv, t, ht, rfl⟩ : ∃ v ∈ D.gradedPiece ℝ 1, ∃ t ∈ D.gradedPiece ℝ 2,
      h = D.gradingElement ℝ + v + t :=
    ⟨_, proj_mulVec_mem 1 h, _, proj_mulVec_mem 2 h, eq ▸ D.eq_proj_add_proj_add_proj h⟩
  refine ⟨_, neg_mem hv, _, Submodule.smul_mem _ (-2⁻¹ : ℝ) ht, ?_⟩
  rw [innerAut_mulVec_of_lie_lie_eq_zero] <;>
    simp [lie_gradingElement_of_mem hv, lie_gradingElement_of_mem ht, lie_eq_zero_of_two_lt hv ht,
      lie_eq_zero_of_two_lt ht hv]

/-! ### Points -/

/-- An automorphism `a` maps a pure point for the grading `h` to a pure point for `a h`. -/
theorem _root_.LieLattice.IsPurePoint.mulVec {L : LieLattice n} {h J : Fin n → ℝ}
    (hJ : L.IsPurePoint h J) {a} (aut : L.IsAutomorphism a) : L.IsPurePoint (a *ᵥ h) (a *ᵥ J) := by
  -- Transport of structure: `a` maps the parts of each degree onto each other, and preserves
  -- brackets and the Killing form.
  obtain ⟨⟨g, rfl⟩, endo⟩ := aut
  have onto {k x} (hx : x ∈ L.degreePart (g.1 *ᵥ h) k) : ∃ y ∈ L.degreePart h k, g.1 *ᵥ y = x :=
    (map_degrees (g := g) endo).ge hx
  have ad_pow (m : ℕ) (y) : L.ad ℝ (g.1 *ᵥ J) ^ m *ᵥ g.1 *ᵥ y = g.1 *ᵥ L.ad ℝ J ^ m *ᵥ y := by
    rw [mulVec_mulVec, mulVec_mulVec, (SemiconjBy.pow_right (endo J) m).eq]
  obtain ⟨χ, pos⟩ := hJ.exists_polarisation
  refine ⟨endo.mulVec_mem_degrees hJ.mem, fun x hx => ?cube, fun x hx ne orthogonal => ?hodge,
    fun x hx => ?square, ⟨χ ᵥ* g⁻¹.1, fun x hx ne => ?polarisation⟩, fun x hx => ?central⟩
  -- Each condition is tested at a vector `x = a y`. Move `a` to the outside, and use the
  -- condition at `y`.
  all_goals obtain ⟨y, hy, rfl⟩ := onto hx
  -- `(ad (a J))³ (a y) = a ((ad J)³ y) = -a [J, y]`
  case cube => rw [ad_pow, hJ.cube_eq y hy, mulVec_neg, endo.mulVec_lie]
  -- The Hodge form of `a J` at `a y` is that of `J` at `y`, and `y` is orthogonal to `h`.
  case hodge =>
    rw [← dotProduct_transpose_mul_mul_mulVec, endo.transpose_mul_hodgeForm_mul g.isUnit]
    exact hJ.hodgeForm_pos y hy (by grind [mulVec_zero])
      (by rwa [endo.mulVec_dotProduct_killing _ _ g.isUnit] at orthogonal)
  -- `4 (ad (a J))² (a y) = a (4 (ad J)² y) = -a y`
  case square => rw [smul_mulVec, ad_pow, ← mulVec_smul, ← smul_mulVec, hJ.sq_eq y hy, mulVec_neg]
  -- The form `χ ∘ a⁻¹` has at `a [y, [J, y]]` the value of `χ` at `[y, [J, y]]`.
  case polarisation =>
    simpa [← endo.mulVec_lie, ← dotProduct_mulVec] using pos y hy (by grind [mulVec_zero])
  -- `[a J, a y] = a [J, y] = 0`
  case central => rw [← endo.mulVec_lie, hJ.ad_eq_zero y hy, mulVec_zero]

/-- The point `(J, 0, 0)` is the cocharacter `-i J - w / 2`. -/
theorem point_zero_zero_eq_smul_sub_gradingElement (J : Fin n → ℝ) :
    D.point J 0 0 = -I • ofReal ∘ J - (2⁻¹ : ℂ) • D.gradingElement ℂ := by
  ext i
  simp [point, div_eq_inv_mul]

theorem point_zero_zero_mem_gradedPiece {J : Fin n → ℝ} (hJ : J ∈ D.gradedPiece ℝ 0) :
    D.point J 0 0 ∈ D.gradedPiece ℂ 0 :=
  point_zero_zero_eq_smul_sub_gradingElement J ▸
    sub_mem (Submodule.smul_mem _ _ (ofReal_mem_degrees hJ))
      (Submodule.smul_mem _ _ self_mem_degreePart_zero)

/-- A real matrix `a` that fixes `w` maps the point `(J, 0, 0)` to `(a J, 0, 0)`. -/
theorem mulVec_point_zero_zero {a : Matrix (Fin n) (Fin n) ℝ}
    (w_eq : a *ᵥ D.gradingElement ℝ = D.gradingElement ℝ) (J : Fin n → ℝ) :
    a.map ofReal *ᵥ D.point J 0 0 = D.point (a *ᵥ J) 0 0 := by
  have fixed : a.map ofReal *ᵥ D.gradingElement ℂ = D.gradingElement ℂ := by
    simpa [w_eq, Function.comp_def] using (ofReal_comp_mulVec a (D.gradingElement ℝ)).symm
  simp only [point_zero_zero_eq_smul_sub_gradingElement, mulVec_sub, mulVec_smul,
    ofReal_comp_mulVec, fixed]

section Point

variable {J v : Fin n → ℝ} (hJ : D.IsPurePoint (D.gradingElement ℝ) J) (hv : v ∈ D.gradedPiece ℝ 1)
    (hs : s ∈ D.gradedPiece ℂ 2)
include hv hs

/-- **The normal form of a point.** The point `(J, v, s)` is `exp (ad (v + s))` applied to
`(J, 0, 0)`. -/
theorem point_eq_innerAut (J : Fin n → ℝ) :
    D.point J v s = D.innerAut ℂ (ofReal ∘ v + s) *ᵥ D.point J 0 0 := by
  have commute := lie_eq_zero_of_two_lt hs (ofReal_mem_degrees hv)
  rw [add_comm, LieLattice.innerAut_add_of_commute commute, ← D.map_innerAut,
    innerAut_eq_of_mem_unipotentRadicalOf (mem_degrees_of_subset hv),
      innerAut_eq_of_mem_gradedPiece_two hs]
  simp [point]

include hJ

/-- The component of degree zero of the point `(J, v, s)` is `(J, 0, 0)`. -/
theorem proj_mulVec_point : D.proj ℂ 0 *ᵥ D.point J v s = D.point J 0 0 := by
  simp [point_eq_innerAut hv hs, degreeProj_mulVec (point_zero_zero_mem_gradedPiece hJ.mem),
    proj_mul_innerAut (add_mem_radical (ofReal_mem_degrees hv) hs)]

omit hJ hv hs in
/-- For a period point `μ` and `z ∈ P₂ ⊗ ℂ` we have `[z, μ] = z`; so `exp (ad z)` acts on the period
points as the translation by `z`. -/
theorem lie_eq_left_of_mem_gradedPiece_two (hμ : μ ∈ D.periodPoints) {z}
    (hz : z ∈ D.gradedPiece ℂ 2) : ⁅z, μ⁆ = z := by
  -- The point `(J, v, s)` acts on `P₂` as its component `-i J - w / 2` of degree zero, and `J`
  -- centralises `P₂`.
  obtain ⟨J, v, s, hJ, hv, hs, rfl⟩ := hμ
  have coefficient : (↑) ∘ D.gradingCoeff ⬝ᵥ ofReal ∘ J = 0 := by
    simpa [dotProduct] using congrArg ofReal (gradingCoeff_dotProduct_of_isPurePoint hJ)
  calc _ = -⁅D.point J 0 0, z⁆ := by
        rw [← lie_skew, ← proj_mulVec_point hJ hv hs, lie_of_mem_gradedPiece_two _ hz,
          lie_of_mem_gradedPiece_two _ hz, gradingCoeff_dotProduct_proj]
    _ = (2⁻¹ : ℂ) • ⁅D.gradingElement ℂ, z⁆ := by
        simp [point_zero_zero_eq_smul_sub_gradingElement, coefficient,
          lie_of_mem_gradedPiece_two (ofReal ∘ J) hz]
    _ = z := by simp [mem_degreePart.1 hz]

/-- The component `s` acts as a translation: `(J, v, s) = exp (ad (v + t)) (J, 0, 0) + (s - t)` for
every real `t ∈ P₂`. -/
theorem point_eq_mulVec_add {t} (ht : t ∈ D.gradedPiece ℝ 2) : D.point J v s =
    (D.innerAut ℝ (v + t)).map ofReal *ᵥ D.point J 0 0 + (s - ofReal ∘ t) := by
  have complex := ofReal_mem_degrees ht
  have period : D.point J v 0 ∈ D.periodPoints := ⟨J, v, 0, hJ, hv, zero_mem _, rfl⟩
  rw [D.map_innerAut, ofReal_comp_add, ← point_eq_innerAut hv complex,
    ← lie_eq_left_of_mem_gradedPiece_two period (sub_mem hs complex)]
  simp [point, add_mul, add_mulVec, ← mulVec_mulVec]

/-- The pure part of the point `(J, v, s)` is `J`. -/
theorem purePart_point : D.purePart (D.point J v s) = J := by
  rw [purePart, ← im_comp_map_ofReal_mulVec, map_ofReal_proj, proj_mulVec_point hJ hv hs]
  simp [funext_iff, point_zero_zero_eq_smul_sub_gradingElement]

end Point

/-! ### The domain -/

variable (D) in
@[fun_prop]
theorem continuous_purePart : Continuous D.purePart := by
  unfold purePart
  fun_prop

/-- Every point of the domain is a period point: it is `(J, v, s)` for a pure point `J`, a real
`v ∈ P₁` and a complex `s ∈ P₂`. -/
theorem domain_subset_periodPoints : D.domain ⊆ D.periodPoints := connectedComponentIn_subset ..

theorem isPurePoint_purePart (hμ : μ ∈ D.domain) :
    D.IsPurePoint (D.gradingElement ℝ) (D.purePart μ) := by
  obtain ⟨J, v, s, hJ, hv, hs, rfl⟩ := domain_subset_periodPoints hμ
  rwa [purePart_point hJ hv hs]

theorem basePoint_mem : D.basePoint ∈ D.domain :=
  mem_connectedComponentIn ⟨D.base, 0, 0, D.base_mem, zero_mem _, zero_mem _, rfl⟩

/-- The component of degree zero of a point of the domain is `-i J - w / 2`, where `J` is its pure
part. -/
theorem proj_zero_mulVec (hμ : μ ∈ D.domain) : D.proj ℂ 0 *ᵥ μ = D.point (D.purePart μ) 0 0 := by
  obtain ⟨J, v, s, hJ, hv, hs, rfl⟩ := domain_subset_periodPoints hμ
  rw [purePart_point hJ hv hs, proj_mulVec_point hJ hv hs]

/-! ### Inner automorphisms -/

section RealAut

variable {a g : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}

/-- Let the automorphism `a` of the real Lie algebra fix the grading element `w` modulo the radical.
Then `a (J, 0, 0) + s` is a period point for every pure point `J` and every complex vector `s` of
degree two. -/
theorem mulVec_point_add_mem_periodPoints (aut : D.IsAutomorphism a)
    (eq : D.proj ℝ 0 *ᵥ a *ᵥ D.gradingElement ℝ = D.gradingElement ℝ) {J}
    (hJ : D.IsPurePoint (D.gradingElement ℝ) J) (hs : s ∈ D.gradedPiece ℂ 2) :
    a.map ofReal *ᵥ D.point J 0 0 + s ∈ D.periodPoints := by
  -- We have `a = exp (ad (v + t)) g`, where `g` fixes `w`. So the point is `(g J, v, s + t)`.
  obtain ⟨v, hv, t, ht, w_eq⟩ := exists_innerAut_mulVec_eq_gradingElement eq
  rw [mulVec_mulVec] at w_eq
  set g := D.innerAut ℝ (-(v + t)) * a with g_eq
  have a_eq : a = D.innerAut ℝ (v + t) * g := by rw [g_eq, ← mul_assoc, D.innerAut_mul_neg, one_mul]
  have pure : D.IsPurePoint (D.gradingElement ℝ) (g *ᵥ J) :=
    w_eq ▸ hJ.mulVec ((D.isAutomorphism_innerAut _).mul aut)
  have mem := add_mem hs (ofReal_mem_degrees ht)
  refine ⟨_, v, _, pure, hv, mem, ?_⟩
  calc a.map ofReal *ᵥ D.point J 0 0 + s
      = (D.innerAut ℝ (v + t)).map ofReal *ᵥ D.point (g *ᵥ J) 0 0 + s := by
        rw [← mulVec_point_zero_zero w_eq, mulVec_mulVec, ← map_ofReal_mul, ← a_eq]
    _ = _ := by rw [point_eq_mulVec_add pure hv mem ht, add_sub_cancel_right]

variable (central : ∀ t ∈ D.gradedPiece ℝ 2, ⁅x, t⁆ = 0)
include central

/-- If the real vector `x` centralises `P₂`, then `exp (ad x)`, followed by a translation by
`P₂ ⊗ ℂ`, keeps the period points. -/
theorem innerAut_mulVec_add_mem_periodPoints (hμ : μ ∈ D.periodPoints)
    (hs : s ∈ D.gradedPiece ℂ 2) : (D.innerAut ℝ x).map ofReal *ᵥ μ + s ∈ D.periodPoints := by
  -- Inner automorphisms keep the coset `w + (P₁ ⊕ P₂)`: on the components in `P₀` the map
  -- `exp (ad y)` acts as `exp (ad y₀)`, where `y₀` is that of `y`; and this fixes `w`.
  let w := D.gradingElement ℝ
  have keeps (y) {h} (eq : D.proj ℝ 0 *ᵥ h = w) : D.proj ℝ 0 *ᵥ D.innerAut ℝ y *ᵥ h = w := by
    rw [isEndomorphism_proj_zero.mulVec_innerAut_mulVec, eq]
    exact innerAut_mulVec_of_commute
      (lie_eq_zero_comm.1 (mem_degreePart_zero.1 (proj_mulVec_mem 0 y)))
  -- The point `μ = (J, v, z)` is `exp (ad v) (J, 0, 0) + z`, and `exp (ad x)` fixes `z`.
  obtain ⟨J, v, z, hJ, hv, hz, rfl⟩ := hμ
  have moved : (D.innerAut ℝ x).map ofReal *ᵥ D.point J v z + s =
      (D.innerAut ℝ x * D.innerAut ℝ v).map ofReal *ᵥ D.point J 0 0 + (z + s) := by
    simp [point_eq_mulVec_add hJ hv hz (zero_mem _), mulVec_add, map_ofReal_mul, add_assoc,
      map_ofReal_mulVec_eq (fun t ht => innerAut_mulVec_of_commute (central t ht)) hz]
  rw [moved]
  refine mulVec_point_add_mem_periodPoints
    ((D.isAutomorphism_innerAut x).mul (D.isAutomorphism_innerAut v)) ?_ hJ (add_mem hz hs)
  rw [← mulVec_mulVec]
  exact keeps x (keeps v (degreeProj_mulVec self_mem_degreePart_zero 0))

/-- If the real vector `x` centralises `P₂`, then `exp (ad x)`, followed by a translation by
`P₂ ⊗ ℂ`, keeps the domain. -/
theorem innerAut_mulVec_add_mem_domain (hμ : μ ∈ D.domain) (hs : s ∈ D.gradedPiece ℂ 2) :
    (D.innerAut ℝ x).map ofReal *ᵥ μ + s ∈ D.domain := by
  -- The map `f` is a path of period points that starts at `μ`.
  let f (t : ℝ) := (D.innerAut ℝ (t • x)).map ofReal *ᵥ μ + t • s
  have period (t) : f t ∈ D.periodPoints := innerAut_mulVec_add_mem_periodPoints (by simp_all)
    (domain_subset_periodPoints hμ) (Submodule.smul_of_tower_mem _ t hs)
  have continuous : Continuous f := by fun_prop
  rw [domain, connectedComponentIn_eq hμ]
  exact (isPreconnected_range continuous).subset_connectedComponentIn
    ⟨0, by simp [f, D.innerAut_zero]⟩ (range_subset_iff.2 period) ⟨1, by simp [f]⟩

/-- If the real vector `x` centralises `P₂`, then `exp (ad x)` is a real automorphism. -/
theorem isRealAut_innerAut : D.IsRealAut (D.innerAut ℝ x) := by
  -- It is onto the domain, because its inverse `exp (-ad x)` also keeps the domain.
  have maps {x} (central : ∀ t ∈ D.gradedPiece ℝ 2, ⁅x, t⁆ = 0) {μ} (hμ : μ ∈ D.domain) :
      (D.innerAut ℝ x).map ofReal *ᵥ μ ∈ D.domain := by
    simpa using innerAut_mulVec_add_mem_domain central hμ (zero_mem _)
  refine ⟨D.isAutomorphism_innerAut x, fun t ht => innerAut_mulVec_of_commute (central t ht),
    (image_subset_iff.2 fun μ => maps central).antisymm fun μ hμ => ?_⟩
  exact ⟨_, maps (x := -x) (fun t ht => by rw [neg_lie, central t ht, neg_zero]) hμ,
    by simp [← map_ofReal_mul, D.innerAut_mul_neg]⟩

omit central

/-- The domain is stable under translation by `P₂ ⊗ ℂ`. -/
theorem add_mem_domain (hμ : μ ∈ D.domain) (hs : s ∈ D.gradedPiece ℂ 2) : μ + s ∈ D.domain := by
  simpa [D.innerAut_zero] using innerAut_mulVec_add_mem_domain (x := 0) (by simp) hμ hs

/-- For a rational subspace `u` of `P₂`, the coset `μ + u ⊗ ℂ` of a point of the domain lies in the
domain. -/
theorem coset_subset_domain (hu : u ≤ D.gradedPiece ℚ 2) (hμ : μ ∈ D.domain) :
    coset u μ ⊆ D.domain :=
  fun ν hν => by simpa using add_mem_domain hμ (piBaseChange_le_gradedPiece hu hν)

/-- For real `x` in the radical `P₁ ⊕ P₂`, `exp (ad x)` is a real automorphism of the datum. -/
theorem isRealAut_innerAut_of_mem_unipotentRadicalOf (hx : x ∈ D.unipotentRadicalOf ℝ) :
    D.IsRealAut (D.innerAut ℝ x) :=
  isRealAut_innerAut fun _ ht => lie_eq_zero_of_two_lt hx ht

/-- **Levi decomposition.** Every real automorphism is `exp (ad x) g` with `x` in the radical
`P₁ ⊕ P₂` and `g` a graded automorphism. -/
theorem IsRealAut.exists_eq_innerAut_mul (ha : D.IsRealAut a) :
    ∃ x ∈ D.unipotentRadicalOf ℝ, ∃ g, D.IsGradedAut g ∧ a = D.innerAut ℝ x * g := by
  -- The component in `P₀` of the image of the base point `(J₀, 0, 0)` is some `(J, 0, 0)`. Both
  -- have the real part `-w / 2`; so the component of `a w` in `P₀` is `w`.
  have real (J) : re ∘ D.point J 0 0 = (-2⁻¹ : ℝ) • D.gradingElement ℝ := by
    simp [funext_iff, point_zero_zero_eq_smul_sub_gradingElement]
  have component : (D.proj ℝ 0).map ofReal *ᵥ a.map ofReal *ᵥ D.point D.base 0 0 = D.point _ 0 0 :=
    map_ofReal_proj 0 ▸ proj_zero_mulVec (ha.mulVec_mem_domain basePoint_mem)
  have translate : D.proj ℝ 0 *ᵥ a *ᵥ D.gradingElement ℝ = D.gradingElement ℝ := by
    simpa [re_comp_map_ofReal_mulVec, real, mulVec_neg, mulVec_smul, -mulVec_mulVec]
      using congr(re ∘ $component)
  obtain ⟨v, hv, t, ht, w_eq⟩ := exists_innerAut_mulVec_eq_gradingElement translate
  have hx := add_mem_radical hv ht
  have graded : D.IsGradedAut (D.innerAut ℝ (-(v + t)) * a) :=
    ⟨(isRealAut_innerAut_of_mem_unipotentRadicalOf (neg_mem hx)).mul ha, by rwa [← mulVec_mulVec]⟩
  exact ⟨_, hx, _, graded, by rw [← mul_assoc, D.innerAut_mul_neg, one_mul]⟩

/-! ### All automorphisms -/

/-- A real automorphism fixes `P₂ ⊗ ℂ` pointwise. -/
theorem IsRealAut.map_mulVec_eq (ha : D.IsRealAut a) (hs : s ∈ D.gradedPiece ℂ 2) :
    a.map ofReal *ᵥ s = s :=
  map_ofReal_mulVec_eq ha.mulVec_eq hs

/-- A graded automorphism commutes with the projection onto each graded piece `P_k`. -/
theorem IsGradedAut.commute_proj (hg : D.IsGradedAut g) (k : ℤ) : Commute g (D.proj ℝ k) :=
  GradedShimuraDatum.commute_proj ((hg.isHom _).trans (by rw [hg.mulVec_w])) k

/-- A graded automorphism acts on each component of a vector. -/
theorem IsGradedAut.proj_mulVec_mulVec (hg : D.IsGradedAut g) (k : ℤ) (z) :
    D.proj ℝ k *ᵥ g *ᵥ z = g *ᵥ D.proj ℝ k *ᵥ z := by
  rw [mulVec_mulVec, mulVec_mulVec, hg.commute_proj]

/-- A graded automorphism maps the pure base point to a pure point. -/
theorem IsGradedAut.isPurePoint (hg : D.IsGradedAut g) :
    D.IsPurePoint (D.gradingElement ℝ) (g *ᵥ D.base) := by
  simpa only [hg.mulVec_w] using D.base_mem.mulVec hg.toIsAutomorphism

end RealAut

/-! ### Integral automorphisms and special subvarieties -/

/-- An integral automorphism acts as the real matrix with the same entries. -/
theorem act_eq_map_mulVec : γ • μ = (γ.1.1.map ((↑) : ℤ → ℝ)).map ofReal *ᵥ μ := by
  simp [Subgroup.smul_def, int_smul_def, Function.comp_def]

theorem act_mem_domain (hμ : μ ∈ D.domain) : γ • μ ∈ D.domain :=
  realAut_smul_mem (toRealAut γ) hμ

/-- An integral automorphism commutes with the translations by `P₂ ⊗ ℂ`. -/
theorem act_add_of_mem_gradedPiece_two (hs : s ∈ D.gradedPiece ℂ 2) :
    γ • (μ + s) = γ • μ + s := by
  have fixed : γ • s = s := (act_eq_map_mulVec γ).trans (IsRealAut.map_mulVec_eq γ.2 hs)
  rw [smul_add, fixed]

/-- An integral automorphism is an automorphism of the Lie algebra over any commutative ring. -/
theorem isAutomorphism_intCast (K : Type) [CommRing K] :
    D.IsAutomorphism (γ.1.1.map ((↑) : ℤ → K)) :=
  IsAutomorphism.map ⟨γ.1.isUnit, .of_map (f := Int.castRingHom ℝ) γ.2.isHom Int.cast_injective⟩
    (Int.castRingHom K)

theorem isSubalgebra_smul (hU : U.IsSubalgebra) : (γ • U).IsSubalgebra :=
  (isAutomorphism_intCast γ ℚ).isHom.isSubalgebra_map hU

theorem complexSpan_smul : (γ • U).complexSpan = γ • U.complexSpan := by
  simp [Subgroup.smul_def, int_smul_eq_map, Submodule.piBaseChange_map, Function.comp_def]

/-- An integral automorphism `γ` maps the trace of `μ + U_ℂ` on the domain onto the trace of
`γ μ + (γ U)_ℂ`. -/
theorem smul_inter_coset : γ • (D.domain ∩ coset U μ) = D.domain ∩ coset (γ • U) (γ • μ) := by
  have domain : γ • D.domain = D.domain := by
    simpa only [← image_smul, act_eq_map_mulVec] using! γ.2.image_eq
  rw [smul_set_inter, domain, coset, coset, complexSpan_smul]
  -- The vector `ν - μ` lies in `U_ℂ` if and only if `γ ν - γ μ` lies in `γ U_ℂ`.
  refine congrArg _ (Set.ext <| (MulAction.surjective γ).forall.2 fun ν => ?_)
  rw [smul_mem_smul_set_iff, mem_ofPred, mem_ofPred, ← smul_sub]
  exact (smul_mem_smul_set_iff (a := γ)).symm

/-- An integral automorphism `γ` maps the subdomain of `U` onto the subdomain of `γ U`. -/
theorem smul_subdomain : γ • D.subdomain U = D.subdomain (γ • U) := by
  simpa [coset] using! smul_inter_coset γ (μ := 0)

/-- The domain is the union of its translates under any group of integral automorphisms. -/
theorem orbit_domain : Zariski.orbit Γ D.domain = D.domain :=
  Zariski.orbit_eq_self_iff.2 fun γ _ _ => act_mem_domain γ

end GradedShimuraDatum
