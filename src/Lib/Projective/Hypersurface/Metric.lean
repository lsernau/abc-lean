import Lib.Complex.Multivalued.Growth
import Lib.Complex.Curvature.Volume
import Lib.Hodge.LandauGinzburg.HodgeMetric
import Lib.Projective.Hypersurface.Isomorphism

/-!
# The Hodge metric at places of good reduction

This file shows that the volume form of the Hodge metric on a family of hypersurfaces has no pole at
a place of good reduction. The family is a smooth form `F` of degree `d ≥ 3` over a field `K`, with
a transcendence basis `τ` and an embedding `f : K → ℂ`. The metric gives a tangent vector `v` at a
smooth complex form `x` the length `‖θ x v‖`. It is negatively curved, and null exactly along the
orbits of `GL_n` (`IsModuliMetric`).

The volume is *bounded near* a valuation ring `V₀` of `ℂ` if finitely many algebraic forms `c dτ`
dominate it and take integral values on given derivations, at all valuation rings close to `V₀` in
the patch topology (`IsVolumeBoundedNear`). Let a translate `H = F ∘ h` over `K` be smooth over
`V₀`. Then this holds for the logarithmic derivations and for those that are integral on a complex
translate that is also smooth over `V₀` (`isVolumeBoundedNear_of_isSmoothOver`, used in
`exists_isLogRegularAbove`). Indeed, by the Ahlfors–Schwarz lemma the coefficients of `dH`, reduced
modulo the tangent space of the orbit, bound the metric, and by the chain rule their values are
integral.

Reference: Brunebarbe–Cadorel, Hyperbolicity of varieties supporting a variation of Hodge structure,
2020, arXiv Prop. 2.4; Griffiths–Schmid, Locally homogeneous complex manifolds, 1969, Thm 9.1.
-/

open Filter MvPolynomial Set FunctionField Topology

namespace Hypersurface

open LandauGinzburg Form Matrix

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {n d p : ℕ}
  {θ : Form ℂ n d → Form ℂ n d →ₗ[ℂ] W}

/-- **Polynomial bound for a negatively curved metric on the smooth forms.** Let the polynomial `Δ`
vanish at all singular forms. There is `m` such that, for every invertible `g` and every form `v`,
the tangent vector `v ∘ g` at `x ∘ g` has length at most `3 * ρ ^ m * ‖v‖` whenever `Δ(x) ≠ 0`,
where `ρ = 2 + ‖x‖ + 1 / |Δ(x)|` is the exhaustion. The factor `3` is that of
`IsNegativelyCurved.ahlfors_schwarz`; it is not the sharp constant in Schwarz's lemma. -/
theorem exists_norm_pullback_le (hθ : IsNegativelyCurved θ {F | F.IsSmooth})
    {Δ : MvPolynomial (Exponent n d) ℤ} (hΔ : ∀ x : Form ℂ n d, aeval x Δ ≠ 0 → x.IsSmooth) :
    ∃ m : ℕ, ∀ (g : GL (Fin n) ℂ) (x v : Form ℂ n d), aeval x Δ ≠ 0 →
      ‖θ (x.pullback g) (v.pullback g)‖ ≤ 3 * Δ.exhaustion x ^ m * ‖v‖ := by
  -- The line `x + t v` misses `Δ = 0` for `‖t v‖ < 1 / ρ ^ m`. Apply Schwarz's lemma to this disc.
  obtain ⟨m, near⟩ := Δ.exists_exhaustion_le_two_mul
  refine ⟨m, fun g x v ne ↦ ?_⟩
  obtain rfl | v_pos := eq_zero_or_norm_pos v
  · simp
  let ρ := Δ.exhaustion x
  let γ (t : ℂ) := x.pullback g + t • v.pullback g
  have disc (t : ℂ) (ht : t ∈ Metric.ball 0 (ρ ^ m * ‖v‖)⁻¹) : (γ t).IsSmooth := by
    have short : x + t • v ∈ Metric.ball x (ρ ^ m)⁻¹ := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, ← lt_mul_inv_iff₀ v_pos]
      simpa [mul_comm] using ht
    have translate : γ t = (x + t • v).pullback g := by simp [γ]
    exact translate ▸ (hΔ _ (near ne le_rfl _ short).1).pullback g
  have schwarz : ‖θ (γ 0) (deriv γ 0)‖ ≤ 3 * (ρ ^ m * ‖v‖) :=
    hθ.ahlfors_schwarz (by positivity [Δ.exhaustion_pos x]) (by fun_prop) disc
  -- The line `γ` starts at `x ∘ g` with the velocity `v ∘ g`.
  simpa [γ, deriv_smul_const, mul_assoc] using schwarz

variable {K : Type} [Field K] [CharZero K] (hθ : IsModuliMetric θ) {τ : Fin p → K}
  (hτ : IsTranscendenceBasis ℚ τ) {f : K →ₐ[ℚ] ℂ} {V₀ : ValuationSubring ℂ}
include hθ hτ

/-- Let the translate `H = F ∘ h` over `K` be smooth over the valuation ring `V₀`. Then the volume
form of the Hodge metric on the family `F` is at most `max |c dτ|²`, for finitely many top forms
`c dτ` on `K` that, at each valuation ring `V` near `V₀`, have values in `V` on the derivations `D`
for which `D H` has coefficients in `V` modulo the tangent space of the orbit of `H`
(`IsVolumeBoundedNear`). That space is where the metric vanishes. -/
theorem isVolumeBoundedNear_of_sub_mem_orbitTangent {F : Form K n d} {h : GL (Fin n) K}
    (smooth : IsSmoothOver V₀ (f ∘ F.pullback h)) :
    IsVolumeBoundedNear θ F τ f V₀ fun V ↦ {D | ∃ ξ : Form ℂ n d, (∀ α, ξ α ∈ V) ∧
      D ∘ f ∘ F.pullback h - ξ ∈ orbitTangent (f ∘ F.pullback h)} := by
  -- Let `y` list the coefficients of `H = F ∘ h` and the inverse of a discriminant.
  set H := F.pullback h
  let ψ : K →+* ℂ := f
  obtain ⟨Δ, unit : IsUnitIn V₀ (aeval (ψ ∘ H) Δ),
      smooth_of_ne : ∀ x : Form ℂ n d, aeval x Δ ≠ 0 → x.IsSmooth⟩ :=
    smooth.exists_isUnitIn_aeval ℂ
  rw [← ψ.map_aeval] at unit
  let y (o : Option (Exponent n d)) := o.elim (aeval H Δ)⁻¹ H
  have y_mem : ∀ o, f (y o) ∈ V₀
    | none => mem_of_eq_of_mem (map_inv₀ f _) unit.inv_mem
    | some α => smooth.apply_mem () α
  have ne : aeval H Δ ≠ 0 := ne_zero_of_map unit.ne_zero
  -- Let `Q` be an integral projection along the orbit: `v ≡ Q v` modulo tangent vectors, which
  -- `Q` kills. The metric does not see them, so `D F` is as long as `(Q (D H)) ∘ h⁻¹`, which
  -- Schwarz's lemma bounds.
  obtain ⟨Q, Q_mem, projection⟩ : ∃ Q : Matrix _ _ K, (∀ α β, f (Q α β) ∈ V₀) ∧ ∀ φ : K →+* ℂ,
      (∀ w, w - Q.map φ *ᵥ w ∈ orbitTangent (φ ∘ H)) ∧
        ∀ w ∈ orbitTangent (φ ∘ H), Q.map φ *ᵥ w = 0 :=
    H.exists_integral_projection (V₀.comap ψ)
  obtain ⟨m, schwarz⟩ := exists_norm_pullback_le hθ.toIsNegativelyCurved smooth_of_ne
  have bound (φ : K →+* ℂ) (D : Derivation ℚ ℂ ℂ) : ‖θ (φ ∘ F) (D ∘ φ ∘ F)‖ ≤
      3 * (2 + ‖φ ∘ y‖ + ‖φ ∘ y‖) ^ m * ‖Q.map φ *ᵥ D ∘ φ ∘ H‖ := by
    -- The form `φ ∘ F` is the translate of `x = φ ∘ H` by `u = φ (h⁻¹)`.
    let x : Form ℂ n d := φ ∘ H
    let u := h⁻¹.map φ
    let v : Form ℂ n d := Q.map φ *ᵥ D ∘ x
    have ⟨hx, inv_le⟩ : aeval x Δ ≠ 0 ∧ ‖aeval x Δ‖⁻¹ ≤ ‖φ ∘ y‖ := by
      rw [← φ.map_aeval, ← norm_inv, ← map_inv₀, map_ne_zero]
      exact ⟨ne, norm_le_pi_norm (φ ∘ y) none⟩
    have x_le : ‖x‖ ≤ ‖φ ∘ y‖ := pi_norm_comp_le (φ ∘ y) some
    have back : φ ∘ F = x.pullback u := F.pullback_pullback_inv h ▸ comp_pullback φ h⁻¹.val
    have tangent : D ∘ x.pullback u - v.pullback u ∈ orbitTangent (x.pullback u) :=
      derivation_comp_pullback_sub_mem ((projection φ).1 (D ∘ x)) u
    have same : θ (x.pullback u) (D ∘ x.pullback u) = θ (x.pullback u) (v.pullback u) := by
      rwa [← sub_eq_zero, ← map_sub, hθ.eq_zero_iff ((smooth_of_ne x hx).pullback u)]
    calc ‖θ (φ ∘ F) (D ∘ φ ∘ F)‖ = ‖θ (x.pullback u) (v.pullback u)‖ := by rw [back, same]
      _ ≤ 3 * (2 + ‖x‖ + ‖aeval x Δ‖⁻¹) ^ m * ‖v‖ := schwarz u x v hx
      _ ≤ 3 * (2 + ‖φ ∘ y‖ + ‖φ ∘ y‖) ^ m * ‖v‖ := by gcongr
  -- So the one-forms `Q dH` bound the metric, up to a polynomial in `‖φ ∘ y‖`.
  have gauge : IsPolyBounded ⊤ (fun φ : K →ₐ[ℚ] ℂ ↦ ‖φ ∘ y‖) (· ∘ y) := isPolyBounded_self.norm
  have bounded : IsVolumeBoundedNear θ F τ f V₀ fun V ↦
      {D | ∀ α, (Q.map f *ᵥ D ∘ f ∘ H) α ∈ V} :=
    isVolumeBoundedNear_of_oneForms hτ y_mem (by fun_prop) (bound ·)
  -- Near `V₀` the matrix `Q` stays integral. It kills tangent vectors, so `Q (D H) = Q ξ`.
  have near : ∀ᶠ V in 𝓝 V₀, ∀ α β, f (Q α β) ∈ V := by
    simpa only [eventually_all] using (V₀.eventually_mem <| Q_mem · ·)
  apply bounded.mono
  filter_upwards [near] with V Q_mem_V D ⟨ξ, ξ_mem, tangent⟩ α
  have killed : Q.map f *ᵥ (D ∘ f ∘ H - ξ) = 0 := (projection ψ).2 _ tangent
  rw [mulVec_sub, sub_eq_zero] at killed
  have mem : ∑ β, f (Q α β) * ξ β ∈ V := sum_mem fun β _ ↦ mul_mem (Q_mem_V α β) (ξ_mem β)
  rwa [killed]

/-- **Good reduction bounds the volume.** Let `τ` be a transcendence basis of `K`, and embed `K` in
`ℂ` by `f`. Let the form `F` over `K`, of degree at least three, be a translate of a complex form
`G` that is smooth over the valuation ring `V₀`, and let some translate `F ∘ h` over `K` be smooth
over `V₀` too. Then the volume form of the Hodge metric `‖θ‖` on the family `F` is at most
`max |c dτ|²`, for finitely many top forms `c dτ` on `K` whose poles are limited as follows
(`IsVolumeBoundedNear`). At each valuation ring `V` near `V₀` in the patch topology, they have
values in `V` on the derivations `D` with `D z / z ∈ V` for all `z ∈ K`, and on those that map the
coefficients of `G` into `V`. -/
theorem isVolumeBoundedNear_of_isSmoothOver (hd : 3 ≤ d) {F : Form K n d} {G : Form ℂ n d}
    {g : GL (Fin n) ℂ} (eq : f ∘ F = G.pullback g) (smooth_G : IsSmoothOver V₀ G)
    {h : GL (Fin n) K} (smooth : IsSmoothOver V₀ (f ∘ F.pullback h)) :
    IsVolumeBoundedNear θ F τ f V₀ fun V ↦
      {D | (∀ z, D (f z) / f z ∈ V) ∨ ∀ α, D (G α) ∈ V} := by
  -- Let `H = F ∘ h`. It suffices that, for `V` near `V₀` and both kinds of derivations `D`, the
  -- form `D H` is integral modulo the tangent space of the orbit.
  refine (isVolumeBoundedNear_of_sub_mem_orbitTangent hθ hτ smooth).mono ?_
  set H := F.pullback h
  -- Both `H` and `G` are smooth over `V₀`, so they differ by an integral matrix `γ`.
  let ψ : K →+* ℂ := f
  let γ := g * h.map ψ
  have translate : f ∘ H = G.pullback γ :=
    (comp_pullback ψ h.val).trans (by rw [Units.val_mul, pullback_mul, ← eq]; rfl)
  have γ_mem : γ ∈ V₀.toSubring.generalLinear (Fin n) :=
    mem_generalLinear_of_isSmoothOver_pullback hd smooth_G (translate ▸ smooth)
  have near : ∀ᶠ V in 𝓝 V₀, (∀ α, f (H α) ∈ V) ∧ ∀ i j, γ i j ∈ V := by
    simp only [eventually_and, eventually_all]
    exact ⟨(V₀.eventually_mem <| smooth.apply_mem () ·), (V₀.eventually_mem <| γ_mem.1 · ·)⟩
  filter_upwards [near] with V ⟨H_mem, γ_mem⟩ D kind
  obtain logarithmic | integral := kind
  · -- A coefficient `c` of `H` lies in `V`, and `D c = (D c / c) c`. So `D H` itself is integral.
    have DH_mem (α) : D (f (H α)) ∈ V :=
      mem_of_eq_of_mem (D.div_self_mul_self _).symm (mul_mem (logarithmic _) (H_mem α))
    exact ⟨D ∘ f ∘ H, DH_mem, by simp⟩
  · -- By the chain rule `D (G ∘ γ)` is congruent to `(D G) ∘ γ`.
    have chain : D ∘ G.pullback γ - pullback γ.val (D ∘ G) ∈ orbitTangent (G.pullback γ) :=
      derivation_comp_pullback_sub_mem (by simp) γ
    exact ⟨_, pullback_mem (R := V.toSubring) integral γ_mem, by rwa [translate]⟩

end Hypersurface
