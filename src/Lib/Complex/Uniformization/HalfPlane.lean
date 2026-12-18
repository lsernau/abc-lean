import Lib.Complex.Holomorphic.QParam
import Lib.Complex.Uniformization.Surface
import Lib.Group.Cusped
import Lib.Group.Macbeath

/-!
# Holomorphic maps to the half plane, and horoballs at cusps

This file collects the function theory and geometry of the upper half plane `ℍ` on which
uniformisation rests. Distances are hyperbolic, and `SL(2, ℝ)` acts by Möbius maps.

The Cayley transform to the unit disc gives Schwarz's lemma, as a property of a map from a surface
(`IsExtremalAt`), hence the Schwarz–Pick lemma (`ContMDiff.schwarz_pick`). In the case of
equality two maps differ by a Möbius map (`IsExtremalAt.exists_eq_smul_of_dist_le`), so
automorphisms are Möbius maps (`ContMDiff.exists_eq_smul`). The nome `exp (2 π i z)`
maps `ℍ` onto the punctured unit disc `𝔻*`. For a subgroup of `SL(2, ℝ)` without elliptic elements,
the horoballs of height one about the cusps are disjoint, so their complement, the thick part, is
connected. Hence if it is near the orbit of `i`, and `∞` is a cusp of width one, elements of bounded
displacement generate the group (Macbeath; `Subgroup.HasWidthOneCusp.isGeneratedWithin`). The file
is used throughout `Lib.Complex.Uniformization`.

Reference: Ahlfors, Complex Analysis, 3rd ed.; for horoballs, Beardon, The Geometry of Discrete
Groups, 1983, §5.4.
-/

open Complex hiding I
open Filter Function Matrix.SpecialLinearGroup Metric Set Topology UpperHalfPlane
open scoped ContDiff Manifold MatrixGroups Real

/-! ### Möbius maps -/

/-- The matrix `translation t` acts on the half plane as the translation by `t`. -/
@[simp] theorem Matrix.SpecialLinearGroup.translation_smul (t : ℝ) (z : ℍ) :
    translation t • z = t +ᵥ z :=
  UpperHalfPlane.ext (by simp [coe_specialLinearGroup_apply, add_comm])

namespace UpperHalfPlane

instance : ContinuousVAdd ℝ ℍ :=
  ⟨isEmbedding_coe.continuous_iff.2 (by fun_prop : Continuous fun q : ℝ × ℍ ↦ (q.1 : ℂ) + q.2)⟩

/-- The deck group of a map `p` on the half plane: the matrices `γ` with `p (γ • z) = p z` for all
`z`. For a holomorphic covering of a curve it is the Fuchsian group of the curve, lifted to
`SL(2, ℝ)`. -/
def deckGroup {α : Type*} (p : ℍ → α) : Subgroup SL(2, ℝ) where
  carrier := {γ | ∀ z, p (γ • z) = p z}
  one_mem' := by simp
  mul_mem' {γ δ} hγ hδ z := by rw [mul_smul, hγ, hδ]
  inv_mem' {γ} hγ z := by rw [← hγ, smul_inv_smul]

open scoped Pointwise in
/-- A change of the variable by `g` conjugates the deck group. -/
theorem deckGroup_eq_conj_smul {α : Type*} {F p : ℍ → α} {g : SL(2, ℝ)}
    (eq : ∀ w, F (g • w) = p w) : deckGroup F = MulAut.conj g • deckGroup p :=
  Subgroup.ext fun γ ↦ (MulAction.surjective g).forall.trans
    (by simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, deckGroup, mul_smul, ← eq])

/-- The translation by `t` moves `z` by a hyperbolic distance of at most `|t| / im z`. -/
theorem dist_vadd_le (t : ℝ) (z : ℍ) : dist (t +ᵥ z) z ≤ |t| / z.im := by
  simpa [Real.sqrt_mul_self z.im_pos.le] using dist_le_dist_coe_div_sqrt (t +ᵥ z) z

theorem coe_toSL2R_smul (w z : ℍ) : ((w.toSL2R • z : ℍ) : ℂ) = w.im * z + w.re := by
  have sq : (√w.im : ℂ) ^ 2 = w.im := mod_cast Real.sq_sqrt w.im_pos.le
  have ne : (√w.im : ℂ) ≠ 0 := mod_cast (Real.sqrt_pos.2 w.im_pos).ne'
  simp [coe_specialLinearGroup_apply, ← sq, field]

/-- If the lower left entry of `γ` has absolute value at least one, then `im (γ • z) * im z ≤ 1`. -/
theorem im_smul_mul_im_le {γ : SL(2, ℝ)} (le : 1 ≤ |γ 1 0|) (z : ℍ) : (γ • z).im * z.im ≤ 1 := by
  have im_eq : (γ • z).im = z.im / normSq (denom γ z) := by
    simpa using! im_smul_eq_div_normSq (γ : GL (Fin 2) ℝ) z
  rw [im_eq, div_mul_eq_mul_div]
  refine div_le_one_of_le₀ (le_trans ?_ (c_mul_im_sq_le_normSq_denom ..)) (normSq_nonneg _)
  simpa [← sq, mul_pow, z.im_pos]

/-- An element of `SL(2, ℝ)` is not elliptic if and only if it fixes no point or all points. -/
theorem not_isElliptic_iff {γ : SL(2, ℝ)} : ¬γ.1.IsElliptic ↔ ∀ z w : ℍ, γ • z = z → γ • w = w := by
  refine ⟨fun nonelliptic z w fixed ↦ by_contra fun moved ↦ nonelliptic ?_, fun free elliptic ↦ ?_⟩
  · exact isElliptic_of_exists_smul_eq_self (g := γ) (by simp)
      (fun central ↦ moved (forall_smul_eq_self_iff_mem_center.2 central w)) ⟨z, fixed⟩
  · -- An elliptic matrix has exactly one fixed point.
    have fixed_iff (z) : γ • z = z ↔ z = fixedPt (g := γ) elliptic :=
      gl_smul_eq_self_iff_eq_fixedPt (g := γ) (by simp) elliptic
    obtain ⟨z, ne⟩ := exists_ne (fixedPt (g := γ) elliptic)
    exact ne ((fixed_iff z).1 (free _ z ((fixed_iff _).2 rfl)))

/-- An element of `SL(2, ℝ)` that is not elliptic is conjugate to an upper triangular matrix, that
is, to one that fixes `∞`. -/
theorem exists_conj_apply_eq_zero {δ : SL(2, ℝ)} (nonelliptic : ¬δ.1.IsElliptic) :
    ∃ γ : SL(2, ℝ), (γ⁻¹ * δ * γ) 1 0 = 0 := by
  by_cases hc : δ 1 0 = 0
  · exact ⟨1, by simpa⟩
  -- A real fixed point `r` solves `c r² + (d - a) r - b = 0`. As `δ` is not elliptic, there is one.
  obtain ⟨r, root⟩ := exists_quadratic_eq_zero (b := δ 1 1 - δ 0 0) (c := -δ 0 1) hc ⟨√δ.1.discr, by
    grind [Real.mul_self_sqrt, discrim, Matrix.IsElliptic, Matrix.discr_fin_two,
      Matrix.trace_fin_two, Matrix.det_fin_two]⟩
  -- Take infinity to `r`. The lower left entry of the conjugate is then the left side of that
  -- equation.
  let γ : SL(2, ℝ) := ⟨!![r, -1; 1, 0], by simp⟩
  have entries : γ.1 = !![r, -1; 1, 0] := rfl
  refine ⟨γ, .trans ?_ root⟩
  simp [entries, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  ring

/-- If `δ` is not elliptic and moves points by arbitrarily small hyperbolic distances, then it is
conjugate to a translation. -/
theorem exists_conj_eq_translation {δ : SL(2, ℝ)} (nonelliptic : ¬δ.1.IsElliptic)
    (slow : ∀ ε > 0, ∃ z : ℍ, dist (δ • z) z ≤ ε) :
    ∃ (γ : SL(2, ℝ)) (t : ℝ), ∀ z : ℍ, δ • γ • z = γ • (t +ᵥ z) := by
  -- A conjugate of `δ` is `z ↦ a z + t`. It moves each point by at least `|log a|`, so `a = 1`.
  obtain ⟨γ, zero⟩ := exists_conj_apply_eq_zero nonelliptic
  obtain ⟨a, t, affine⟩ := exists_SL2_smul_eq_of_apply_zero_one_eq_zero _ zero
  have conjugate (z : ℍ) : δ • γ • z = γ • (t +ᵥ a • z) := by
    simpa [mul_smul, inv_smul_eq_iff] using congrFun affine z
  obtain rfl : a = 1 := Subtype.ext <| Real.eq_one_of_pos_of_log_eq_zero a.2 <|
    eq_of_forall_dist_le fun ε pos ↦ by
      obtain ⟨z, le⟩ := (MulAction.surjective γ).exists.1 (slow ε pos)
      rw [conjugate, dist_smul] at le
      simpa [Real.log_mul a.2.ne' z.im_ne_zero] using (dist_log_im_le _ _).trans le
  exact ⟨γ, t, by simpa using conjugate⟩

/-- Real Möbius maps are holomorphic on the half plane. -/
theorem contMDiff_specialLinearGroup_smul (γ : SL(2, ℝ)) : CMDiff ω fun z : ℍ ↦ γ • z :=
  contMDiff_smul (g := γ) (by simp)

/-! ### The disc -/

theorem _root_.Real.tanh_le_tanh {x y : ℝ} : Real.tanh x ≤ Real.tanh y ↔ x ≤ y := by
  rw [← Real.artanh_le_artanh_iff (Real.tanh_bijOn.mapsTo trivial) (Real.tanh_bijOn.mapsTo trivial),
    Real.artanh_tanh, Real.artanh_tanh]

open ComplexConjugate

variable (w z : ℍ)

/-- The denominator of the Cayley transform does not vanish. -/
theorem sub_conj_ne_zero : z - conj (w : ℂ) ≠ 0 :=
  ne_of_apply_ne Complex.im (by simpa using (add_pos z.im_pos w.im_pos).ne')

/-- The Cayley transform `z ↦ (z - w) / (z - conj w)`, the biholomorphic map from the half plane
onto the unit disc that takes `w` to zero. -/
noncomputable def cayley : ℂ := (z - w) / (z - conj (w : ℂ))

@[simp] theorem cayley_self : w.cayley w = 0 := by simp [cayley]

/-- The modulus of the Cayley transform centred at `w` is `tanh (ρ / 2)`, where `ρ` is the
hyperbolic distance from `w`. -/
theorem norm_cayley : ‖w.cayley z‖ = Real.tanh (dist z w / 2) := by
    simp [cayley, tanh_half_dist, dist_eq_norm]

theorem norm_cayley_le_iff {w z w' z' : ℍ} : ‖w.cayley z‖ ≤ ‖w'.cayley z'‖ ↔
    dist z w ≤ dist z' w' := by
  simp [norm_cayley, Real.tanh_le_tanh, div_le_div_iff_of_pos_right]

theorem norm_cayley_lt_one : ‖w.cayley z‖ < 1 := (w.norm_cayley z).trans_lt (Real.tanh_lt_one _)

/-- In the disc the Euclidean distance from the centre is at most half the hyperbolic one. -/
theorem norm_cayley_le : ‖w.cayley z‖ ≤ dist z w / 2 :=
  -- For `t = ‖w.cayley z‖` the hyperbolic distance is twice
  -- `artanh t = log ((1 + t) / (1 - t)) / 2 = t + t ^ 3 / 3 + ⋯`. Keep the first term.
  calc ‖w.cayley z‖ ≤ Real.artanh ‖w.cayley z‖ := by
        simpa [Real.artanh_eq_half_log, (norm_cayley_lt_one ..).le, neg_one_lt_zero.le.trans] using
          Real.sum_range_le_log_div (norm_nonneg _) (w.norm_cayley_lt_one z) 1
    _ = dist z w / 2 := by rw [norm_cayley, Real.artanh_tanh]

theorem cayley_mem_ball : w.cayley z ∈ ball 0 1 := mem_ball_zero_iff.2 (w.norm_cayley_lt_one z)

theorem cayley_injective : Injective w.cayley := fun z z' eq ↦ UpperHalfPlane.ext <| by
  grind [cayley, w.sub_conj_ne_zero z, w.sub_conj_ne_zero z', w.sub_conj_ne_zero w]

/-- The affine map that takes `i` to `w` carries one Cayley transform to the other. -/
theorem cayley_toSL2R_smul : w.cayley (w.toSL2R • z) = I.cayley z := by
  have ne : (w.im : ℂ) ≠ 0 := mod_cast w.im_ne_zero
  rw [cayley, cayley, coe_toSL2R_smul, ← mul_div_mul_left (z - _ : ℂ) _ ne]
  congr 1 <;> apply Complex.ext <;> simp <;> ring

variable {w z} in
@[simp] theorem cayley_eq_zero_iff : w.cayley z = 0 ↔ z = w :=
  w.cayley_injective.eq_iff' w.cayley_self

theorem contMDiff_cayley : CMDiff ω w.cayley :=
  (contMDiff_coe.sub contMDiff_const).div₀ (contMDiff_coe.sub contMDiff_const)
    w.sub_conj_ne_zero

/-- The only zero of the Cayley transform centred at `w` is a simple one at `w`. -/
theorem orderAt_cayley : orderAt w.cayley = indicator {w} 1 := funext fun z ↦ by
  -- The transform is `z - w` times the function `(z - conj w)⁻¹`, which has no zero.
  have numerator : CMDiff ω fun z : ℍ ↦ (z - w : ℂ) := contMDiff_coe.sub contMDiff_const
  have unit : CMDiff ω fun z : ℍ ↦ (z - conj (w : ℂ))⁻¹ :=
    (contMDiff_coe.sub contMDiff_const).inv₀ w.sub_conj_ne_zero
  calc orderAt w.cayley z
    _ = orderAt (fun z : ℍ ↦ (z - w : ℂ)) z + 0 := by
        rw [← (unit z).orderAt_eq_zero_iff.2 (inv_ne_zero (w.sub_conj_ne_zero z))]
        exact (numerator z).orderAt_mul (unit z)
    -- The chart of `ℍ` is the inclusion in `ℂ`, with the source `univ`.
    _ = _ := (add_zero _).trans (orderAt_chartAt_sub (mem_univ z))

theorem isOpenEmbedding_cayley : IsOpenEmbedding w.cayley :=
  w.contMDiff_cayley.isOpenEmbedding w.cayley_injective

/-- The image of the Cayley transform is the open unit disc. -/
theorem range_cayley : range w.cayley = ball 0 1 := by
  -- A point `u` of the disc is the image of `(w - conj w u) / (1 - u)`.
  refine (range_subset_iff.2 w.cayley_mem_ball).antisymm fun u hu ↦ ?_
  have ne : 1 - u ≠ 0 := sub_ne_zero.2 (by aesop)
  have upper : 0 < ((w - conj (w : ℂ) * u) / (1 - u)).im := by
    have lt : normSq u < 1 := by simpa [← Complex.sq_norm] using hu
    rw [div_im, ← sub_div]
    refine div_pos ?_ (Complex.normSq_pos.2 ne)
    simp
    nlinarith [w.im_pos, normSq_apply u]
  exact ⟨⟨_, upper⟩, by grind [cayley, w.sub_conj_ne_zero w]⟩

/-- For `‖c‖ = 1` some real Möbius map becomes the rotation of the disc by `c`, under the Cayley
transform centred at `i`. -/
theorem exists_cayley_smul_eq_mul {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ γ : SL(2, ℝ), ∀ z : ℍ, I.cayley (γ • z) = c * I.cayley z := by
  -- Take the rotation matrix `γ` of a number `j` with half the angle of `c`.
  obtain ⟨j, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have unit : normSq j = 1 := by simpa [← Complex.sq_norm] using hc
  let γ : SL(2, ℝ) := ⟨!![j.re, j.im; -j.im, j.re], by simpa [normSq_apply] using unit⟩
  refine ⟨γ, fun z ↦ ?_⟩
  -- Write `γ • z = p / q`, and factor `p - q i` and `p + q i`.
  let p : ℂ := γ 0 0 * z + γ 0 1
  let q : ℂ := γ 1 0 * z + γ 1 1
  have ne : q ≠ 0 := denom_ne_zero γ z
  have numerator : p - q * .I = j * (z - .I) := by apply Complex.ext <;> simp [p, q, γ] <;> ring
  have denominator : p + .I * q = j⁻¹ * (z + .I) := by
    apply Complex.ext <;> simp [p, q, γ, unit] <;> ring
  calc I.cayley (γ • z) = (p / q - .I) / (p / q + .I) := by
        simp [cayley, coe_specialLinearGroup_apply, p, q]
    _ = (p - q * .I) / (p + .I * q) := by
        rw [div_sub' ne, div_add' _ _ _ ne, div_div_div_cancel_right₀ ne]
    _ = j ^ 2 * I.cayley z := by simp [numerator, denominator, mul_div_mul_comm, cayley, sq]

end UpperHalfPlane

/-! ### The Schwarz–Pick lemma -/

variable {φ ψ : ℍ → ℍ} {w : ℍ}

section Extremal

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p q : S} {F L : S → ℍ}

variable (p F) in
/-- The holomorphic map `F` from a Riemann surface to the half plane solves Carathéodory's extremal
problem at `p`: Schwarz's lemma holds for its composite with the Cayley transform `(F p).cayley`,
which maps the half plane onto the unit disc and `F p` to zero. On a simply connected proper
subdomain of the plane it is the Riemann map. -/
structure IsExtremalAt : Prop where
  contMDiff : CMDiff ω F
  /-- The only zero of the composite is a simple one at `p`. -/
  orderAt_eq : orderAt ((F p).cayley ∘ F) = indicator {p} 1
  /-- No holomorphic map to the half plane moves a point further from the image of `p`. -/
  dist_le {L : S → ℍ} : CMDiff ω L → ∀ x, dist (L x) (L p) ≤ dist (F x) (F p)

variable (w) in
/-- **The Schwarz lemma.** The identity of the half plane is extremal at each point `w`: a
holomorphic self-map `φ` has `dist (φ z) (φ w) ≤ dist z w`. -/
theorem isExtremalAt_id : IsExtremalAt w id := by
  -- In the disc a competitor is a function `h` that fixes the centre, so `‖h u‖ ≤ ‖u‖`.
  refine ⟨contMDiff_id, w.orderAt_cayley, fun {φ} hφ z ↦ norm_cayley_le_iff.1 ?_⟩
  obtain ⟨h, hh, eq⟩ := w.contMDiff_cayley.exists_differentiableOn_comp_eq
    w.cayley_injective ((φ w).contMDiff_cayley.comp hφ)
  rw [range_cayley] at hh
  replace eq (z) : h (w.cayley z) = (φ w).cayley (φ z) := congrFun eq z
  have maps : MapsTo h (ball 0 1) (closedBall 0 1) := by
    simp [← w.range_cayley, MapsTo, eq, (norm_cayley_lt_one ..).le]
  exact eq z ▸ norm_le_norm_of_mapsTo_ball hh maps (by simpa using eq w) (norm_cayley_lt_one ..)

namespace IsExtremalAt

variable (hF : IsExtremalAt p F)
include hF

/-- An extremal map at `p` takes the value `F p` at `p` only. -/
theorem eq_of_apply_eq {x : S} (eq : F x = F p) : x = p :=
  (((F p).contMDiff_cayley.comp hF.contMDiff x).eq_zero_iff_of_orderAt
    (congrFun hF.orderAt_eq x)).1 (cayley_eq_zero_iff.2 eq)

/-- **The case of equality in Schwarz's lemma.** Let Schwarz's lemma hold for `F` at `p`
(`IsExtremalAt`). If `L` moves some point `q ≠ p` as far from the image of `p` as `F` does, then `L`
is `F` followed by a real Möbius map. -/
theorem exists_eq_smul_of_dist_le [IsManifold 𝓘(ℂ) ω S] [PreconnectedSpace S] (hL : CMDiff ω L)
    (ne : q ≠ p) (le : dist (F q) (F p) ≤ dist (L q) (L p)) :
    ∃ γ : SL(2, ℝ), ∀ x, L x = γ • F x := by
  -- The quotient `k` of the two maps to the disc is at most one off `p`, hence everywhere.
  obtain ⟨k, hk, factor : ∀ x, (L p).cayley (L x) = (F p).cayley (F x) * k x⟩ :=
    ((L p).contMDiff_cayley.comp hL).exists_eq_mul (cayley_self _)
      ((F p).contMDiff_cayley.comp hF.contMDiff) hF.orderAt_eq
  have le_one : ∀ x, ‖k x‖ ≤ 1 := (dense_compl_singleton p).induction
    (fun x (off : x ≠ p) ↦ by
      simpa [factor, mt hF.eq_of_apply_eq off] using norm_cayley_le_iff.2 (hF.dist_le hL x))
    (isClosed_le hk.continuous.norm continuous_const)
  -- It has its largest modulus at `q`, so it is a constant of modulus one.
  have one_le : 1 ≤ ‖k q‖ := by
    simpa [factor, mt hF.eq_of_apply_eq ne] using norm_cayley_le_iff.2 le
  have constant : ∀ x, k x = k q := hk.eq_of_forall_norm_le (le_one · |>.trans one_le)
  -- About `i` the rotation by `k q` is a Möbius map `ρ`. Affine maps move `F p` to `i` and
  -- `i` to `L p`.
  obtain ⟨ρ, rotates⟩ := exists_cayley_smul_eq_mul ((le_one q).antisymm one_le)
  refine ⟨(L p).toSL2R * ρ * (F p).toSL2R⁻¹, fun x ↦ (L p).cayley_injective ?_⟩
  rw [factor, constant x, mul_comm, mul_smul, mul_smul, cayley_toSL2R_smul, rotates,
    ← (F p).cayley_toSL2R_smul, smul_inv_smul]

end IsExtremalAt

end Extremal

namespace ContMDiff

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {f : S → ℂ} (hf : CMDiff ω f)
include hf

/-- A holomorphic function with positive imaginary part is a holomorphic map to the half plane. -/
theorem exists_coe_eq (upper : ∀ x, 0 < (f x).im) : ∃ F : S → ℍ, CMDiff ω F ∧ ∀ x, F x = f x :=
  contMDiff_coe.exists_comp_eq coe_injective hf (range_coe.ge <| upper ·)

/-- A holomorphic function of modulus below one is a holomorphic map to the half plane followed by
the Cayley transform centred at `w`. -/
theorem exists_cayley_eq (lt : ∀ x, ‖f x‖ < 1) (w : ℍ) :
    ∃ F : S → ℍ, CMDiff ω F ∧ ∀ x, w.cayley (F x) = f x :=
  w.contMDiff_cayley.exists_comp_eq w.cayley_injective hf (by simpa [range_cayley])

end Surface

variable (hφ : CMDiff ω φ)
include hφ

/-- **The Schwarz–Pick lemma.** A holomorphic self-map of the half plane does not increase
hyperbolic distances. -/
theorem schwarz_pick (z w : ℍ) : dist (φ z) (φ w) ≤ dist z w := (isExtremalAt_id w).dist_le hφ z

/-- **The automorphisms of the half plane.** A holomorphic self-map of the half plane with a
holomorphic left inverse is a real Möbius map. -/
theorem exists_eq_smul (hψ : CMDiff ω ψ) (inverse : ∀ z, ψ (φ z) = z) : ∃ γ : SL(2, ℝ),
    ∀ z, φ z = γ • z := by
  -- As `φ` does not decrease distances, equality holds in Schwarz's lemma.
  obtain ⟨z, ne⟩ := exists_ne UpperHalfPlane.I
  exact (isExtremalAt_id .I).exists_eq_smul_of_dist_le hφ ne
    (by simpa [inverse] using hψ.schwarz_pick (φ z) (φ .I))

end ContMDiff

/-! ### The punctured disc -/

namespace Complex

@[inherit_doc] scoped[UpperHalfPlane] notation "𝔻*" => Complex.puncturedDisc

theorem isOpen_puncturedDisc : IsOpen 𝔻* := isOpen_ball.sdiff isClosed_singleton

/-- The punctured unit disc is a punctured neighbourhood of zero. -/
theorem puncturedDisc_mem_nhdsNE : 𝔻* ∈ 𝓝[≠] 0 :=
  sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 one_pos) _

@[simp] theorem qParam_one : Periodic.qParam 1 1 = 1 := by simp [Periodic.qParam]

end Complex

namespace UpperHalfPlane

/-- The nome `q = exp (2 π i z)` of a point of the half plane: the coordinate at a cusp of width
one, and the variable of the `q`-expansions of level one. It is the square of Jacobi's nome
`exp (π i z)`. -/
noncomputable def nome (z : ℍ) : ℂ := Periodic.qParam (1 : ℕ) z

/-- The modulus of the nome is `exp (-2 π im z)`. -/
theorem norm_nome (z : ℍ) : ‖z.nome‖ = (2 * π * z.im).exp⁻¹ := by
  simp [nome, Periodic.norm_qParam, Real.exp_neg]

theorem nome_mem_puncturedDisc (z : ℍ) : z.nome ∈ 𝔻* :=
  ⟨mem_ball_zero_iff.2 (norm_qParam_lt_one 1 z), Periodic.qParam_ne_zero _⟩

/-- The nome maps the half plane onto the punctured unit disc. -/
theorem range_nome : range nome = 𝔻* := (range_subset_iff.2 nome_mem_puncturedDisc).antisymm
  fun _ hq ↦ exists_qParam_eq (by simp) hq.1 hq.2

@[simp] theorem nome_ne_zero (z : ℍ) : z.nome ≠ 0 := z.nome_mem_puncturedDisc.2

/-- The translation by `t` multiplies the nome by `exp (2 π i t)`. -/
@[simp] theorem nome_vadd (t : ℝ) (z : ℍ) : (t +ᵥ z).nome = Periodic.qParam 1 t * z.nome := by
  simp [nome, qParam_add]

theorem contMDiff_nome : CMDiff ω nome :=
  (Periodic.contDiff_qParam ω).comp_contMDiff contMDiff_coe

/-- The nome is holomorphic and not constant, so it is an open map. -/
theorem isOpenMap_nome : IsOpenMap nome :=
  have ne : ‖nome ⟨2 * Complex.I, by simp⟩‖ ≠ ‖nome .I‖ := by simp [norm_nome, im]
  contMDiff_nome.isOpenMap (not_isConst_of_apply_ne (ne_of_apply_ne _ ne))

/-- As `im z → ∞` the nome tends to zero through nonzero values. -/
theorem tendsto_nome : Tendsto nome atImInfty (𝓝[≠] 0) :=
  (Periodic.qParam_tendsto (by simp)).comp tendsto_coe_atImInfty

variable (u z : ℍ)

/-- The sum `u + z` of two points `u`, `z` of the half plane. The map `u.shift` multiplies the nome
by `u.nome`. So if a map `F` on the half plane is read as a function of the nome, `F ∘ u.shift` is
its restriction to the punctured disc of radius `‖u.nome‖ < 1`, rescaled to the unit disc. -/
def shift : ℍ := ⟨u + z, add_pos u.im_pos z.im_pos⟩

@[simp] theorem coe_shift : (u.shift z : ℂ) = u + z := rfl

@[simp] theorem shift_im : (u.shift z).im = u.im + z.im := rfl

@[simp] theorem nome_shift : (u.shift z).nome = u.nome * z.nome := qParam_add ..

end UpperHalfPlane

/-! ### Cusps and generators -/

namespace Subgroup

open scoped Pointwise

variable (Γ : Subgroup SL(2, ℝ)) {g g' : SL(2, ℝ)} {z : ℍ} {η : ℝ}

/-- The thick part of the half plane for the group `Γ`: the points whose height at each cusp is at
most `η`. A cusp is given by a *scaling matrix* `g`, one for which `g Γ g⁻¹` has a cusp of width
one at `∞`. The height of `z` at that cusp is `im (g • z)`. Only horoballs at cusps are removed; it
is the whole half plane if `Γ` has no cusp or has an elliptic element. -/
def thickPart (η : ℝ) : Set ℍ :=
  {z | ∀ g : SL(2, ℝ), (MulAut.conj g • Γ).HasWidthOneCusp → (g • z).im ≤ η}

variable {Γ}

/-- Let `g` fix `∞`. If both `Γ` and `g Γ g⁻¹` have a cusp of width one, then `g` acts as a real
translation. -/
theorem HasWidthOneCusp.exists_smul_eq_vadd (hΓ : Γ.HasWidthOneCusp)
    (hg : (MulAut.conj g • Γ).HasWidthOneCusp) (zero : g 1 0 = 0) :
    ∃ b : ℝ, ∀ z : ℍ, g • z = b +ᵥ z := by
  -- It is a translation up to a sign, which does not act.
  obtain ⟨b, rfl | rfl⟩ := hΓ.eq_translation hg zero
  · exact ⟨b, by simp⟩
  · exact ⟨b, by simp [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply, div_neg, add_comm]⟩

variable (hg : (MulAut.conj g • Γ).HasWidthOneCusp) (hg' : (MulAut.conj g' • Γ).HasWidthOneCusp)
include hg hg'

/-- **Horoballs at distinct cusps are disjoint.** If `g` and `g'` are scaling matrices and the
heights `im (g' • z)` and `im (g • z)` of some point have a product greater than one, then `g'` acts
as `g` followed by a real translation. -/
theorem exists_smul_eq_vadd_of_one_lt_im (lt : 1 < (g' • z).im * (g • z).im) :
    ∃ b : ℝ, ∀ w : ℍ, g' • w = b +ᵥ g • w := by
  -- Let `g' = γ g`. Then `γ` is a scaling matrix for `g Γ g⁻¹`.
  obtain ⟨γ, rfl⟩ := mul_right_surjective g g'
  simp only [map_mul, mul_smul] at hg' lt ⊢
  -- If its lower left entry `c` is not zero, then `|c| ≥ 1`, and `γ` would lower the point too
  -- much.
  have zero : γ 1 0 = 0 := by_contra fun ne ↦ lt.not_ge (im_smul_mul_im_le (hg.one_le hg' ne) _)
  exact (hg.exists_smul_eq_vadd hg' zero).imp fun b moves w ↦ moves _

omit hg' in
/-- A point whose height at one cusp lies between `1 / η` and `η` has height at most `η` at all
cusps. -/
theorem mem_thickPart_of_smul (mem : (g • z).im ∈ Icc η⁻¹ η) : z ∈ Γ.thickPart η := by
  -- A height `im (g' • z) > η` makes the product exceed one, so it is a height at the same cusp.
  intro g' hg'
  by_contra! lt
  have pos : 0 < η := (im_pos _).trans_le mem.2
  have one_lt : 1 < (g' • z).im * (g • z).im := by grw [← mem.1, ← lt, mul_inv_cancel₀ pos.ne']
  obtain ⟨b, translate⟩ := exists_smul_eq_vadd_of_one_lt_im hg hg' one_lt
  have im_eq : (g' • z).im = (g • z).im := by simp [translate]
  linarith [mem.2]

omit hg hg'

/-- If `Γ` has a cusp of width one at `∞`, then a point `z` above the height `η` has heights at most
`1 / η + im z` at all cusps. -/
theorem HasWidthOneCusp.mem_thickPart (hΓ : Γ.HasWidthOneCusp) (pos : 0 < η) (high : η ≤ z.im) :
    z ∈ Γ.thickPart (η⁻¹ + z.im) :=
  mem_thickPart_of_smul (g := 1) (by rwa [map_one, one_smul]) <| by
    simpa [pos.le] using (inv_le_of_inv_le₀ pos (by simp [z.im_pos.le])).trans high

variable (Γ) in
/-- **The thick part is connected** (or empty), for horoballs of height one. -/
theorem isPreconnected_thickPart : IsPreconnected (Γ.thickPart 1) := by
  -- The thick part is a retract of the half plane: each point has a nearest thick point `r z`. In a
  -- horoball it is the foot of the perpendicular on the horocycle.
  let foot (g : SL(2, ℝ)) (z : ℍ) := g⁻¹ • ((g • z).re +ᵥ I)
  have nearest (z) : ∃ w ∈ Γ.thickPart 1, (∀ x ∈ Γ.thickPart 1, dist z w ≤ dist z x) ∧
      ∀ g : SL(2, ℝ), (MulAut.conj g • Γ).HasWidthOneCusp → 1 < (g • z).im → foot g z = w := by
    by_cases hz : z ∈ Γ.thickPart 1
    · exact ⟨z, hz, by simp, fun g hg lt ↦ absurd (hz g hg) lt.not_ge⟩
    obtain ⟨g, hg, lt⟩ := by simpa [thickPart] using hz
    refine ⟨foot g z, mem_thickPart_of_smul hg (by simp [foot]), fun x hx ↦ ?_, fun g' hg' lt' ↦ ?_⟩
    · calc dist z (foot g z) = (g • z).im.log := by
            simp [← dist_smul g z, foot, UpperHalfPlane.dist_of_re_eq, (Real.log_pos lt).le]
        _ ≤ (g • z).im.log - (g • x).im.log :=
          (le_sub_self_iff _).2 (Real.log_nonpos (im_pos _).le (hx g hg))
        _ ≤ dist z x := (le_abs_self _).trans ((dist_log_im_le ..).trans_eq (dist_smul ..))
    · obtain ⟨b, same⟩ := exists_smul_eq_vadd_of_one_lt_im hg hg' (one_lt_mul_of_lt_of_le lt' lt.le)
      simp [foot, inv_smul_eq_iff (g := g'), same, add_vadd]
  choose r mem le eq using nearest
  have fixes {z} (hz : z ∈ Γ.thickPart 1) : r z = z := by simpa [eq_comm] using le z z hz
  have range_eq : range r = Γ.thickPart 1 :=
    (range_subset_iff.2 mem).antisymm fun z hz ↦ ⟨z, fixes hz⟩
  -- It depends continuously on the point: near a thick point it moves little, and feet are
  -- continuous.
  refine range_eq ▸ isPreconnected_range (continuous_iff_continuousAt.2 fun z ↦ ?_)
  by_cases hz : z ∈ Γ.thickPart 1
  · rw [ContinuousAt, fixes hz]
    exact tendsto_id.congr_dist
      (squeeze_zero (by simp) (le · z hz) (tendsto_iff_dist_tendsto_zero.1 tendsto_id))
  · obtain ⟨g, hg, lt⟩ := by simpa [thickPart] using hz
    have height : ContinuousAt (fun w : ℍ ↦ (g • w).im) z := by fun_prop
    exact .congr (f := foot g) (by fun_prop) ((height.eventually_const_lt lt).mono (eq · g hg))

/-- **Short elements generate** (as in the Švarc–Milnor lemma). Let the group `Γ` have a cusp of
width one at `∞`. If each thick point is closer than `R / 2` to the orbit of `√-1`, then
the elements that move `√-1` by at most `R` generate `Γ`. -/
theorem HasWidthOneCusp.isGeneratedWithin (hΓ : Γ.HasWidthOneCusp) {R : ℝ}
    (dense : ∀ z ∈ Γ.thickPart 1, ∃ δ ∈ Γ, dist z (δ • I) < R / 2) : Γ.IsGeneratedWithin R := by
  -- Apply Macbeath's theorem to the thick part, which contains the orbit.
  have thick (δ : Γ) : δ.1 • I ∈ Γ.thickPart 1 :=
    mem_thickPart_of_smul (g := δ.1⁻¹) (by rwa [conj_smul_eq_self_of_mem (inv_mem δ.2)]) (by simp)
  intro γ hγ
  refine mem_of_isPreconnected (N := (closure _).subgroupOf Γ) (g := ⟨γ, hγ⟩) (r := R / 2) (·.1 • I)
    Γ.isPreconnected_thickPart (by simpa using dense)
    (fun α β lt ↦ subset_closure ⟨(α⁻¹ * β).2, ?_⟩) (thick 1) (thick _)
  calc dist ((α.1⁻¹ * β) • I) I = dist (α.1 • I) (β.1 • I) := by
        rw [← dist_smul α.1, smul_smul, mul_inv_cancel_left, dist_comm]
    _ ≤ R := by linarith

end Subgroup
