import Lib.Hermitian.BoundedDomain.Translate
import Lib.Hermitian.SymmetricSpace.Polydisc

/-!
# Distances and fixed points in a hermitian domain

This file sets up the distance on a hermitian symmetric domain that the effective estimates use. The
domain lies in its real Lie algebra `𝔤 = ℝⁿ`, with Killing form `B`. At a point `y` it has the
Cartan involution `θ_y`, the tangent space `𝔭_y = [y, 𝔤]` and the Hodge norm
`|v|²_y = -B(v, θ_y v)`. The distance of `x` and `y` is measured by the factor `κ` up to which their
Hodge norms agree (`HodgeNormsComparable`). A point `x` lies on the polydisc to which `[y, x]` is
tangent (`Polydisc.eq_point_of_lie_eq`). So the domain is the orbit `exp (ad 𝔭_y) y`
(`mem_domain_iff_exists_innerAut`), and two points have a midpoint (`exists_midpoint`). A flow
`exp (t ad b)` changes the norm at a rate that `ad b` bounds (`hodgeNormsComparable_innerAut`).

A second point is a point `(i c_j)` of a polydisc about the first (`exists_eq_point`), at the
distance `κ = max c_j`. So the number `B(y, y) - B(y, x)` bounds the distance
(`hodgeNormsComparable_of_killing_le`). With the midpoint this gives `|x|_y ≤ -B(y, x)`, so
`|B(v, x)| ≤ -|v|_y B(y, x)` for all `v` (`abs_killing_le_mul`). If `a` is near a positive multiple
of a point, each nonempty closed subset `S` of the domain has a point `m` with `B(b, [m, a]) = 0`
for all `b` whose flow through `m` stays in `S` (`exists_killing_lie_eq_zero`).

Reference: Helgason, Differential Geometry, Lie Groups, and Symmetric Spaces, 1978, ch. VI, VIII.
-/

open Matrix Topology

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {κ κ' r : ℝ} {x y z H b : Fin n → ℝ}
  {g g' : Matrix (Fin n) (Fin n) ℝ}

/-! ### The domain is an orbit -/

/-- A point `x` lies on each polydisc about `y` to which `[y, x]` is tangent: if
`[y, x] = ∑ s_j [e j, y]`, then `x` is the point `(i c_j)` of the product of half planes with
`c_j - 1 / c_j = 2 s_j`. -/
theorem Polydisc.eq_point_of_lie_eq (P : D.Polydisc y) (hx : x ∈ D.domain) {s}
    (eq : ⁅y, x⁆ = P.flatVector s) : x = P.point fun j ↦ (s j).arsinh.exp := by
  -- Both points have the same bracket with `y`.
  set c := fun j ↦ (s j).arsinh.exp
  have speeds : s = (2⁻¹ : ℝ) • (c - c⁻¹) := funext fun j ↦ by
    simp [c, ← Real.exp_neg, ← div_eq_inv_mul, ← Real.sinh_eq]
  refine eq_of_lie_eq_lie hx P.point_mem P.mem ?_
  -- Bracket the formula for the point with `y`, and use `[θ v, y] = -[v, y]`.
  rw [eq, speeds, ← lie_skew y]
  simp only [P.point_eq (c := c) fun _ ↦ Real.exp_pos _, flatVector, map_smul, map_sub, sub_lie,
    add_lie, smul_lie, lie_self,
    D.cartanInvolution_mulVec_lie_self (mem_periodPoints P.mem)]
  module

/-- If `U` is a subalgebra normalised by `y`, the slice through `y` in the direction of `U` consists
of the points `exp (ad b) y` with `b` in the intersection of `U ⊗ ℝ` and `𝔭_y`. -/
theorem IsNormalisedSubalgebra.mem_slice_iff_exists_innerAut {U}
    (hU : D.IsNormalisedSubalgebra U y) :
    x ∈ D.slice U y ↔ ∃ b ∈ U.realSpan ⊓ D.tangent y, x = D.innerAut ℝ b *ᵥ y := by
  refine ⟨fun ⟨hx, sub_mem⟩ => ?_, fun ⟨_, hb, eq⟩ => eq ▸ hU.innerAut_mulVec_mem_slice hb.1⟩
  -- The vector `[y, x] = [y, x - y]` lies in `U ⊗ ℝ`, so it is tangent to a polydisc in the slice.
  obtain ⟨P, e_mem, s, -, eq : ⁅y, x⁆ = P.flatVector s⟩ :=
    hU.exists_eq_flatVector lie_mem_tangent (by simpa using hU.ad_mem _ sub_mem)
  -- So `x` is the point `(i exp t_j)` with `t_j = arsinh s_j`, and `b` has the speeds `t_j`.
  let t j := (s j).arsinh
  have point : x = P.point fun j ↦ (t j).exp := P.eq_point_of_lie_eq hx eq
  refine ⟨P.flatVector t, ⟨?_, P.flatVector_mem_tangent _⟩, ?_⟩
  · -- It is the bracket with `y` of `∑ t_j e j ∈ U ⊗ ℝ`.
    exact Submodule.lie_mem_comm.1 (hU.ad_mem _ (Submodule.sum_smul_mem _ _ fun j _ ↦ e_mem j))
  · simpa only [Polydisc.point, Real.log_exp] using point

/-- The domain is the orbit `exp (ad 𝔭_y) y` of each of its points `y`. -/
theorem mem_domain_iff_exists_innerAut (hy : y ∈ D.domain) :
    x ∈ D.domain ↔ ∃ H ∈ D.tangent y, x = D.innerAut ℝ H *ᵥ y := by
  simpa [slice] using (isNormalisedSubalgebra_top hy).mem_slice_iff_exists_innerAut (x := x)

/-- Each point `x` of the domain is a point `(i c_j)`, with `c_j > 1`, of a polydisc about `y`. -/
theorem exists_eq_point (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    ∃ (P : D.Polydisc y) (c : P.ι → ℝ), (∀ j, 1 < c j) ∧ x = P.point c := by
  obtain ⟨P, s, pos, eq : ⁅y, x⁆ = _⟩ := exists_eq_flatVector hy lie_mem_tangent
  exact ⟨P, _, by simpa, P.eq_point_of_lie_eq hx eq⟩

/-- **Midpoints.** For points `x`, `y` of the domain there is a point `m` of the domain with
`θ_m x = y`. -/
theorem exists_midpoint (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    ∃ m ∈ D.domain, D.cartanInvolution m *ᵥ x = y := by
  -- If `y = exp (ad H) x` with `H ∈ 𝔭_x`, take `m = exp (ad H / 2) x`.
  obtain ⟨H, hH, rfl⟩ := (mem_domain_iff_exists_innerAut hx).1 hy
  refine ⟨_, (isRealAut_innerAut ((2⁻¹ : ℝ) • H)).mapsTo hx, ?_⟩
  simp [D.cartanInvolution_innerAut_mulVec (mem_periodPoints hx) (Submodule.smul_mem _ _ hH),
    ← mulVec_mulVec, D.cartanInvolution_mulVec_self]

/-! ### Real automorphisms -/

/-- A homomorphism of real Lie algebras that maps one point of the domain of `D` into the domain of
`D'` maps the whole domain into it, so is a morphism. -/
theorem _root_.LieLattice.IsHom.isMorphism {n' : ℕ} {D' : HermitianDatum n'}
    {α : Matrix (Fin n') (Fin n) ℝ} (hα : D.IsHom D'.toLieLattice α) (hy : y ∈ D.domain)
    (mem : α *ᵥ y ∈ D'.domain) : D.IsMorphism D' α := by
  refine ⟨hα, fun x hx ↦ ?_⟩
  -- The domain is an orbit of the inner automorphisms.
  obtain ⟨Z, -, rfl⟩ := (mem_domain_iff_exists_innerAut hy).mp hx
  rw [hα.mulVec_innerAut_mulVec]
  exact (isRealAut_innerAut _).mapsTo mem

/-- The inverse of an invertible morphism is a morphism, as it maps the image of the base point back
to the base point. -/
theorem IsMorphism.of_mul_eq_one {D' : HermitianDatum n} (hg : D'.IsMorphism D g)
    (inv : g * g' = 1) : D.IsMorphism D' g' :=
  (hg.isHom.of_mul_eq_one inv).isMorphism (hg.mapsTo base_mem_domain)
    (by simpa [mul_eq_one_comm.1 inv] using D'.base_mem_domain)

/-- An integral matrix that is a morphism respects the brackets on the lattices. -/
theorem IsMorphism.isHom_int {D' : HermitianDatum n} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : D'.IsMorphism D (A.map (↑))) : D'.IsHom D.toLieLattice A :=
  .of_map (f := Int.castRingHom ℝ) hA.isHom Int.cast_injective

/-- An invertible integral morphism matches the two domains. -/
theorem IsMorphism.domain_eq {D' : HermitianDatum n} {Q : GL (Fin n) ℤ}
    (hQ : D'.IsMorphism D (Q.1.map (↑))) : D'.domain = (Q • ·) ⁻¹' D.domain := by
  have inverse : D.IsMorphism D' (Q⁻¹.1.map (↑)) := hQ.of_mul_eq_one (by simp [← map_mul_intCast])
  exact subset_antisymm hQ.mapsTo fun x hx ↦ inv_smul_smul Q x ▸ inverse.mapsTo hx

/-- An automorphism of the real Lie algebra that maps one point of the domain into the domain
preserves the domain. -/
theorem isRealAut_of_mulVec_mem (hg : D.IsAutomorphism g) (hy : y ∈ D.domain)
    (mem : g *ᵥ y ∈ D.domain) : D.IsRealAut g :=
  ⟨hg, (hg.isHom.isMorphism hy mem).mapsTo⟩

/-- The Cartan involution at a point `x` of the domain, which is the geodesic symmetry about `x`,
preserves the domain. -/
theorem isRealAut_cartanInvolution (hx : x ∈ D.domain) : D.IsRealAut (D.cartanInvolution x) :=
  D.innerAut_pi_smul (mem_periodPoints hx).1 ▸ isRealAut_innerAut _

/-- The domain is symmetric: any two points are exchanged by an involution. -/
theorem exists_isRealAut_mulVec_eq (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    ∃ g, D.IsRealAut g ∧ g * g = 1 ∧ g *ᵥ x = y :=
  have ⟨_, hm, eq⟩ := exists_midpoint hx hy
  ⟨_, isRealAut_cartanInvolution hm,
    LieLattice.cartanInvolution_mul_self (mem_periodPoints hm), eq⟩

theorem isRealAut_one : D.IsRealAut 1 where
  toIsAutomorphism := D.isAutomorphism_one
  mapsTo x hx := by rwa [one_mulVec]

theorem IsRealAut.mul (hg : D.IsRealAut g) (hg' : D.IsRealAut g') : D.IsRealAut (g * g') where
  toIsAutomorphism := hg.toIsAutomorphism.mul hg'.toIsAutomorphism
  mapsTo x hx := by simpa only [mulVec_mulVec] using hg.mapsTo (hg'.mapsTo hx)

/-- The inverse of an automorphism that preserves the domain preserves the domain. -/
theorem IsRealAut.inv (hg : D.IsRealAut g) : D.IsRealAut g⁻¹ :=
  have inverse : D.IsMorphism D g⁻¹ := hg.toIsMorphism.of_mul_eq_one hg.mul_inv_cancel
  ⟨⟨isUnit_nonsing_inv_iff.mpr hg.isUnit, inverse.isHom⟩, inverse.mapsTo⟩

/-- An automorphism that maps the domain into itself maps it onto itself. -/
theorem IsRealAut.image_domain (hg : D.IsRealAut g) : g.mulVec '' D.domain = D.domain := by
  refine hg.mapsTo.image_subset.antisymm fun x hx ↦ ⟨g⁻¹ *ᵥ x, hg.inv.mapsTo hx, ?_⟩
  rw [mulVec_mulVec, hg.mul_inv_cancel, one_mulVec]

/-- An invertible integer matrix lies in the group `D.aut` if and only if it is an automorphism of
the real Lie algebra that preserves the domain. -/
theorem mem_aut_iff {γ : GL (Fin n) ℤ} : γ ∈ D.aut ↔ D.IsRealAut (γ.1.map (↑)) where
  mp hγ := ⟨.map ⟨γ.isUnit, hγ.1⟩ (Int.castRingHom ℝ), fun _ ↦ act_mem_domain ⟨γ, hγ⟩⟩
  mpr hγ := ⟨hγ.toIsMorphism.isHom_int, hγ.image_domain⟩

/-- An invertible integral matrix is an automorphism of the datum if and only if it preserves the
bracket and maps the base point into the domain. -/
theorem mem_aut_iff_act_base_mem {γ : GL (Fin n) ℤ} :
    γ ∈ D.aut ↔ D.IsEndomorphism γ.1 ∧ γ • D.base ∈ D.domain :=
  ⟨fun hγ => ⟨hγ.1, act_mem_domain ⟨γ, hγ⟩ base_mem_domain⟩, fun ⟨hγ, mem⟩ =>
    mem_aut_iff.2 <| isRealAut_of_mulVec_mem
      (.map ⟨γ.isUnit, hγ⟩ (Int.castRingHom ℝ)) base_mem_domain mem⟩

variable (D) in
/-- The real matrix of an integral automorphism. -/
abbrev realMatrix (γ : D.aut) : Matrix (Fin n) (Fin n) ℝ := γ.1.1.map (↑)

@[simp] theorem realMatrix_one : D.realMatrix 1 = 1 := by simp [realMatrix]

theorem isRealAut_coe (γ : D.aut) : D.IsRealAut (D.realMatrix γ) := mem_aut_iff.1 γ.2

/-- The action of an integral automorphism `γ` on the domain agrees with its action on the compact
dual: `γ` carries `𝔭⁺` at `y` onto `𝔭⁺` at `γ y`. -/
theorem isTranslate_act (γ : D.aut) (hy : y ∈ D.domain) :
    D.IsTranslate (γ.1.1.map (↑)) y (γ • y) := by
  simpa [aut_smul_def, Function.comp_def] using (isRealAut_coe γ).isTranslate hy

/-! ### Comparable points -/

variable (D κ x y) in
/-- The Hodge norms at the points `x` and `y` of the domain agree up to the factor `κ`. We also say
that `x` is within `κ` of `y`: their Kobayashi distance, for the disc of curvature `-1`, is at most
`log κ`. The definition asks for one inequality, and the other follows
(`HodgeNormsComparable.symm`). -/
structure HodgeNormsComparable : Prop where
  /-- The first point lies in the domain. -/
  mem : x ∈ D.domain
  /-- The second point lies in the domain. -/
  mem_right : y ∈ D.domain
  one_le : 1 ≤ κ
  /-- The Hodge norm at `x` is at most `κ` times the Hodge norm at `y`. -/
  le : ∀ v, D.hodgeNormSq x v ≤ κ ^ 2 * D.hodgeNormSq y v

/-- **Flows.** Let `Q` be the Hodge form at `y`, and let `r ≥ 0`. If `Q(v, [b, v]) ≤ r Q(v, v)` for
all `v`, then the Hodge norms at `y` and `exp (ad b) y` agree up to `exp r`. -/
theorem hodgeNormsComparable_innerAut (hy : y ∈ D.domain) (hr : 0 ≤ r)
    (le : ∀ v, v ⬝ᵥ D.hodgeForm y *ᵥ ⁅b, v⁆ ≤ r * D.hodgeNormSq y v) :
    D.HodgeNormsComparable r.exp y (D.innerAut ℝ b *ᵥ y) := by
  -- The squared norm of `w t = exp (t ad b) v` grows at most at the rate `2 r`. Apply Grönwall's
  -- inequality. The norm of `w 1` at the second point is that of `v` at `y`.
  have aut := D.isRealAut_innerAut b
  refine ⟨hy, aut.mapsTo hy, Real.one_le_exp hr,
    (mulVec_surjective_iff_isUnit.2 aut.isUnit).forall.2 fun v ↦ ?_⟩
  let w (t : ℝ) := D.innerAut ℝ (t • b) *ᵥ v
  let Q := (D.hodgeForm y).toBilin'.toContinuousBilinearMap
  have rate (t) : HasDerivAt (fun t ↦ D.hodgeNormSq y (w t))
      (2 * w t ⬝ᵥ D.hodgeForm y *ᵥ ⁅b, w t⁆) t := by
    have velocity : HasDerivAt w ⁅b, w t⁆ t := hasDerivAt_innerAut_smul_mulVec b v t
    simpa [Q, toBilin'_apply', two_mul, (D.isSymm_hodgeForm y).dotProduct_mulVec_comm (x := ⁅b, _⁆)]
      using! Q.hasDerivAt_of_bilinear (fun _ ↦ velocity) fun _ ↦ velocity
  have gronwall : D.hodgeNormSq y (w 1) ≤ gronwallBound (D.hodgeNormSq y (w 0)) (2 * r) 0 (1 - 0) :=
    le_gronwallBound_of_liminf_deriv_right_le (HasDerivAt.continuousOn fun t _ ↦ rate t)
      (fun t _ _ ↦ (rate t).hasDerivWithinAt.liminf_right_slope_le) le_rfl
      (fun t _ ↦ by linarith [le (w t)]) 1 (Set.right_mem_Icc.2 zero_le_one)
  simpa [w, gronwallBound_ε0, aut.hodgeNormSq_mulVec, ← Real.exp_nat_mul, D.innerAut_zero,
    mul_comm] using gronwall

/-- If `|b|_y ≤ r`, the Hodge norms at `y` and `exp (ad b) y` agree up to `exp r`. -/
theorem hodgeNormsComparable_innerAut_of_hodgeNormSq_le (hy : y ∈ D.domain) (hr : 0 ≤ r)
    (short : D.hodgeNormSq y b ≤ r ^ 2) : D.HodgeNormsComparable r.exp y (D.innerAut ℝ b *ᵥ y) := by
  refine hodgeNormsComparable_innerAut hy hr fun v ↦ ?_
  have nonneg := hodgeNormSq_nonneg hy v
  refine le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ D.hodgeNormSq y v * D.hodgeNormSq y ⁅b, v⁆ :=
        (posDef_hodgeForm hy).posSemidef.dotProduct_mulVec_sq_le ..
    _ ≤ D.hodgeNormSq y v * (D.hodgeNormSq y b * D.hodgeNormSq y v) := by
        grw [D.hodgeForm_lie_le (mem_periodPoints hy)]
    _ ≤ _ := by grw [short, mul_pow, mul_left_comm, ← sq]

/-- For `H ∈ 𝔭_y` and `κ ≥ 1`, the Hodge norms at `y` and `exp (ad H) y` agree up to `κ` if and only
if the eigenvalues of `ad H` are at most `log κ`. -/
theorem hodgeNormsComparable_innerAut_iff (hy : y ∈ D.domain) (hH : H ∈ D.tangent y) (hκ : 1 ≤ κ) :
    D.HodgeNormsComparable κ y (D.innerAut ℝ H *ᵥ y) ↔ ∀ a ∈ spectrum ℝ (D.ad ℝ H), a ≤ κ.log := by
  have period := mem_periodPoints hy
  have pos := one_pos.trans_le hκ
  refine ⟨fun near a ha ↦ ?_, fun le ↦ ?_⟩
  · -- The map `exp (ad H)` is an isometry between the two norms. Apply it to an eigenvector.
    obtain ⟨v, ne, eigen⟩ := mem_spectrum_iff_exists_mulVec_eq.1 ha
    have le := calc a.exp ^ 2 * D.hodgeNormSq y v
      _ = D.hodgeNormSq y (D.innerAut ℝ H *ᵥ v) := by
          rw [D.innerAut_mulVec_of_lie_eq_smul eigen, hodgeNormSq_smul_eq]
      _ ≤ κ ^ 2 * D.hodgeNormSq y v := by grw [near.le, (isRealAut_innerAut H).hodgeNormSq_mulVec]
    exact (Real.le_log_iff_exp_le pos).2 <|
      le_of_sq_le_sq (le_of_mul_le_mul_right le (period.2.dotProduct_mulVec_pos ne)) pos.le
  · -- As `ad H` is self-adjoint, its eigenvalues bound `Q(v, [H, v])`.
    rw [← Real.exp_log pos]
    refine hodgeNormsComparable_innerAut hy (Real.log_nonneg hκ) ?_
    simpa only [← mulVec_mulVec] using! period.2.form_le_of_spectrum_le
      (D.transpose_ad_mul_hodgeForm_of_mem_tangent period hH) le

/-- The Hodge norms at the centre of a polydisc and at the point `(i c_j)` agree up to `κ` if and
only if all `c_j` lie between `1 / κ` and `κ`. -/
theorem Polydisc.hodgeNormsComparable_point_iff (P : D.Polydisc y) {c} (hc : ∀ j, 0 < c j)
    (hκ : 1 ≤ κ) : D.HodgeNormsComparable κ y (P.point c) ↔ ∀ j, c j ∈ Set.Icc κ⁻¹ κ := by
  rw [point, hodgeNormsComparable_innerAut_iff P.mem (P.flatVector_mem_tangent _) hκ,
    P.forall_mem_spectrum_le_iff _ (Real.log_nonneg hκ)]
  refine forall_congr' fun j ↦ ?_
  have pos := hc j
  simp (disch := positivity) only [abs_le, ← Real.log_inv, Real.log_le_log_iff, Set.mem_Icc]

/-- If all `c_j > 1`, the Hodge norms at the centre of a polydisc and at the point `(i c_j)` agree
up to `κ` if and only if all `c_j ≤ κ`. -/
theorem Polydisc.hodgeNormsComparable_point_iff_le (P : D.Polydisc y) {c} (hc : ∀ j, 1 < c j)
    (hκ : 1 ≤ κ) : D.HodgeNormsComparable κ y (P.point c) ↔ ∀ j, c j ≤ κ :=
  (P.hodgeNormsComparable_point_iff (one_pos.trans <| hc ·) hκ).trans <|
    forall_congr' fun j ↦ and_iff_right ((inv_le_one_of_one_le₀ hκ).trans (hc j).le)

namespace HodgeNormsComparable

theorem refl (hy : y ∈ D.domain) : D.HodgeNormsComparable 1 y y := ⟨hy, hy, le_rfl, by simp⟩

variable (h : D.HodgeNormsComparable κ x y)
include h

theorem pos : 0 < κ := one_pos.trans_le h.one_le

theorem mono (le : κ ≤ κ') : D.HodgeNormsComparable κ' x y :=
  ⟨h.mem, h.mem_right, h.one_le.trans le, fun v => by
    grw [h.le, le] <;> positivity [h.pos, hodgeNormSq_nonneg h.mem_right v]⟩

/-- The triangle inequality: the factors up to which Hodge norms agree multiply. -/
theorem trans (h' : D.HodgeNormsComparable κ' y z) : D.HodgeNormsComparable (κ * κ') x z :=
  ⟨h.mem, h'.mem_right, one_le_mul_of_one_le_of_one_le h.one_le h'.one_le, fun v => by
    grw [h.le, h'.le, mul_pow, mul_assoc]⟩

/-- An automorphism of the domain preserves the factor up to which two Hodge norms agree. -/
theorem mulVec (hg : D.IsRealAut g) : D.HodgeNormsComparable κ (g *ᵥ x) (g *ᵥ y) :=
  ⟨hg.mapsTo h.mem, hg.mapsTo h.mem_right, h.one_le,
    (mulVec_surjective_iff_isUnit.2 hg.isUnit).forall.2 <| by
    simpa only [hg.hodgeNormSq_mulVec] using h.le⟩

/-- If `|v|_x ≤ κ |v|_y` for all `v`, then also `|v|_y ≤ κ |v|_x` for all `v`, as an involution
exchanges the two points. -/
theorem symm : D.HodgeNormsComparable κ y x := by
  obtain ⟨g, hg, square, rfl⟩ := exists_isRealAut_mulVec_eq h.mem h.mem_right
  simpa [square] using h.mulVec hg

/-- If the Hodge norms at `x` and `y` agree up to `κ`, then `y = exp (ad H) x` for a tangent vector
`H` with `|H|²_x ≤ n (κ - 1)²`. -/
theorem exists_eq_innerAut_mulVec :
    ∃ H ∈ D.tangent x, y = D.innerAut ℝ H *ᵥ x ∧ D.hodgeNormSq x H ≤ n * (κ - 1) ^ 2 := by
  obtain ⟨H, hH, rfl⟩ := (mem_domain_iff_exists_innerAut h.mem).1 h.mem_right
  exact ⟨H, hH, rfl, D.hodgeNormSq_le_of_forall_mem_spectrum_le (mem_periodPoints h.mem) hH
    fun a ha ↦ ((hodgeNormsComparable_innerAut_iff h.mem hH h.one_le).1 h a ha).trans
      (Real.log_le_sub_one_of_pos h.pos)⟩

/-- Let `m` be the midpoint of `x` and `y`: the point of the domain whose Cartan involution `θ_m`
takes `x` to `y`. If the Hodge norms at `x` and `y` agree up to `κ`, then those at `x` and `m` agree
up to `√κ`. -/
theorem half {m} (hm : m ∈ D.domain) (eq : D.cartanInvolution m *ᵥ x = y) :
    D.HodgeNormsComparable √κ x m := by
  -- By Cauchy–Schwarz `|v|²_m = -B(v, θ_m v) ≤ |v|_x |θ_m v|_x`, and `|θ_m v|_x ≤ κ |v|_x`.
  subst eq
  refine symm ⟨hm, h.mem, Real.one_le_sqrt.2 h.one_le, fun v ↦ ?_⟩
  have nonneg := hodgeNormSq_nonneg h.mem v
  rw [Real.sq_sqrt h.pos.le]
  refine le_of_sq_le_sq ?_ (by positivity [h.pos])
  grw [D.hodgeNormSq_eq_neg_killing_cartanInvolution m, neg_sq,
    D.killing_sq_le_hodgeNormSq_mul_hodgeNormSq (mem_periodPoints h.mem), h.le (_ *ᵥ v),
    (isRealAut_cartanInvolution hm).hodgeNormSq_mulVec]
  exact le_of_eq (by ring)

end HodgeNormsComparable

/-- The Hodge norms at `g x` and `g y` agree up to `κ` if and only if those at `x` and `y` do, for
an automorphism `g` of the domain. -/
theorem IsRealAut.hodgeNormsComparable_iff (hg : D.IsRealAut g) :
    D.HodgeNormsComparable κ (g *ᵥ x) (g *ᵥ y) ↔ D.HodgeNormsComparable κ x y :=
  ⟨fun h ↦ by simpa [hg.inv_mul_cancel] using h.mulVec hg.inv, (·.mulVec hg)⟩

/-! ### The function `-B(y, x)` -/

variable (hx : x ∈ D.domain) (hy : y ∈ D.domain)
include hx hy

/-- If `B(y, y) - B(y, x) ≤ (κ - 1)² / κ`, the Hodge norms at `y` and `x` agree up to `κ`. -/
theorem hodgeNormsComparable_of_killing_le (hκ : 1 ≤ κ)
    (le : (y ⬝ᵥ D.killing ℝ *ᵥ y - y ⬝ᵥ D.killing ℝ *ᵥ x) * κ ≤ (κ - 1) ^ 2) :
    D.HodgeNormsComparable κ y x := by
  -- On a polydisc the difference is at least each `(c - 1)² / c`, where `c = c_j > 1`.
  obtain ⟨P, c, hc, rfl⟩ := exists_eq_point hx hy
  have pos (j) : 0 < c j := one_pos.trans (hc j)
  refine (P.hodgeNormsComparable_point_iff_le hc hκ).2 fun j ↦ ?_
  have term_le : (c j - 1) ^ 2 / c j ≤ ∑ i, (c i - 1) ^ 2 / c i * P.weight i :=
    P.le_sum_mul_weight (fun i ↦ by positivity [pos i]) j
  -- So `(c - κ) (c κ - 1) = (c - 1)² κ - (κ - 1)² c ≤ 0`, and the second factor is positive.
  grw [P.killing_sub_killing pos, ← term_le, div_mul_eq_mul_div, div_le_iff₀ (pos j)] at le
  nlinarith [hc j, mul_le_mul_of_nonneg_left hκ (pos j).le]

/-- For points `x`, `y` of the domain, `|x|_y ≤ -B(y, x)`, with `B` the Killing form. -/
theorem sqrt_hodgeNormSq_le : √(D.hodgeNormSq y x) ≤ -(y ⬝ᵥ D.killing ℝ *ᵥ x) := by
  -- Let `m` be the midpoint, `β = |y|²_m = -B(y, x)` and `d = -B(y, y)`. If `y ≠ 0`, then
  -- `2 ≤ d ≤ β`.
  obtain ⟨m, hm, rfl⟩ := exists_midpoint hy hx
  obtain rfl | ne := eq_or_ne y 0
  · simp [LieLattice.hodgeNormSq]
  have β_eq := D.hodgeNormSq_eq_neg_killing_cartanInvolution m y
  set β := D.hodgeNormSq m y
  let d := -(y ⬝ᵥ D.killing ℝ *ᵥ y)
  have two_le : 2 ≤ d := by
    have even : d = 2 * D.dim := (killing_self hy).trans (mod_cast finrank_tangent hy)
    have pos : 0 < d := neg_pos.2 (D.killing_neg_of_lie_eq_zero (mem_periodPoints hy) (by simp) ne)
    rw [even] at pos ⊢
    norm_cast at pos ⊢
    omega
  have le : d ≤ β := (neg_le_abs _).trans (abs_killing_le hm y)
  -- As `(β - d) β ≤ (β - 1)²`, the point `x` is within `β` of `y`, and `m` within `√β`.
  have far : D.HodgeNormsComparable β y (D.cartanInvolution m *ᵥ y) :=
    hodgeNormsComparable_of_killing_le hx hy (by linarith) (by nlinarith)
  rw [← β_eq, Real.sqrt_le_left far.pos.le]
  calc _ ≤ √β ^ 2 * D.hodgeNormSq m (D.cartanInvolution m *ᵥ y) := (far.half hm rfl).le _
    _ = β ^ 2 := by
      rw [Real.sq_sqrt far.pos.le, D.hodgeNormSq_cartanInvolution (mem_periodPoints hm), sq]

/-- For points `x`, `y` of the domain, if `|v|_y ≤ r`, then `|B(v, x)| ≤ -r B(y, x)`. -/
theorem abs_killing_le_mul {v} (hr : 0 ≤ r) (short : D.hodgeNormSq y v ≤ r ^ 2) :
    |v ⬝ᵥ D.killing ℝ *ᵥ x| ≤ r * -(y ⬝ᵥ D.killing ℝ *ᵥ x) := by
  grw [Real.abs_le_sqrt (D.killing_sq_le_hodgeNormSq_mul_hodgeNormSq (mem_periodPoints hy) v x),
    Real.sqrt_mul' _ (hodgeNormSq_nonneg hy x), short, Real.sqrt_sq hr, sqrt_hodgeNormSq_le hx hy]

omit hy

/-! ### Fixed points -/

/-- **Critical points of a linear form.** Let `a` be near a multiple of the point `x` of the domain:
`|q x - a|_x ≤ r < q`. Then each closed subset `S ∋ y` of the domain has a point `m` with
`B(b, [m, a]) = 0` for every `b` whose flow `exp (t ad b) m` stays in `S`. Moreover `m` is not much
further from `x` than `y`: `(q + r) B(x, y) ≤ (q - r) B(x, m)`. Here `B` is the Killing form. The
proof takes for `m` a maximum of `B(a, ·)` on `S`. -/
theorem exists_killing_lie_eq_zero {a S} {q : ℝ} (hr : 0 ≤ r) (pos : 0 < q - r)
    (near : D.hodgeNormSq x (q • x - a) ≤ r ^ 2) (closed : IsClosed S) (subset : S ⊆ D.domain)
    (hy : y ∈ S) : ∃ m ∈ S, (q + r) * x ⬝ᵥ D.killing ℝ *ᵥ y ≤ (q - r) * x ⬝ᵥ D.killing ℝ *ᵥ m ∧
      ∀ b, (∀ t : ℝ, D.innerAut ℝ (t • b) *ᵥ m ∈ S) → b ⬝ᵥ D.killing ℝ *ᵥ ⁅m, a⁆ = 0 := by
  -- On the domain `f = -B(a, ·)` lies between `(q ± r) β`, where `β = -B(x, ·)`.
  let f := -(dotProductBilin ℝ ℝ a ∘ₗ (D.killing ℝ).mulVecLin).toContinuousLinearMap
  let β (z) := -(x ⬝ᵥ D.killing ℝ *ᵥ z)
  have error {z} (hz : z ∈ S) : |f z - q * β z| ≤ r * β z := by
    simpa [f, β, neg_add_eq_sub] using abs_killing_le_mul (subset hz) hx hr near
  have chain {z} (hz : z ∈ S) (le : f z ≤ f y) : (q - r) * β z ≤ (q + r) * β y := by
    linarith [le_of_abs_le (error hy), neg_le_of_abs_le (error hz)]
  -- As `|z|_x ≤ β z`, the points with `f z ≤ f y` lie in a ball, and `f` has a critical point.
  have bounded (z) (hz : z ∈ S) (le : f z ≤ f y) :
      D.hodgeNormSq x z ≤ ((q + r) * β y / (q - r)) ^ 2 := (Real.sqrt_le_iff.1 <|
    (sqrt_hodgeNormSq_le (subset hz) hx).trans ((le_div_iff₀' pos).2 (chain hz le))).2
  obtain ⟨m, hm, le, critical⟩ := D.exists_fderiv_lie_eq_zero closed hy (fun _ ↦ f.hasFDerivAt)
    ((posDef_hodgeForm hx).isCompact_setOf_dotProduct_le _) bounded
  refine ⟨m, hm, by linarith [chain hm le], fun b hb => ?_⟩
  rw [← D.killing_assoc, D.killing_comm]
  simpa [f] using critical b hb

end HermitianDatum

