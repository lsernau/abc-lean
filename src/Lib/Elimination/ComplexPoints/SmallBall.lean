import Lib.Analysis.Calculus.MountainPass
import Lib.Elimination.Integral.Growth
import Lib.Elimination.Root.Bound
import Lib.Elimination.Tactic
import Lib.Elimination.Derivation.Tangent
import Lib.Polynomial.Norm.Exhaustion

/-!
# Balls in the components of the complement of a real hypersurface

This file shows that no component of the complement of a real hypersurface `f = 0` is very thin or
very far from the origin. Here `f` has *size `g`* (`Size.smallPolysOver g ∅ ι`): it has integer
coefficients, degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. Norms are maximum norms. Bounds are
taken from a growth scale `σ` (`GrowthScale`), where `σ.dim s ≤ σ s` and
`σ s ^ σ.dim s ≤ σ (s + 1)`.

If `f` has size `σ s` and at most `σ.dim s` variables, each component contains a ball whose centre
and inverse radius are bounded in terms of `σ` and `s`
(`Size.exists_closedBall_subset_connectedComponentIn`). The proof uses the *exhaustion*
`|f(ξ)|⁻² + ∑ |ξᵢ|²`, a proper function on the complement. It is the squared length on the
hypersurface `u f(ξ) = 1`, so its critical values, on the real or complex points, are algebraic of
bounded size, hence bounded (`Size.sum_norm_sq_lt_of_orthogonal`,
`Size.smoothExhaustion_lt_of_critical`). So each component has a point where it is bounded, and
this point is far from `f = 0` by Schwarz's lemma. The ball gives polarisations in
`Lib.GradedDatum.Polarization`.

Reference: Basu, Roy, Bounding the radii of balls meeting every connected component of
semi-algebraic sets, 2010, Theorems 2 and 4.
-/

open Metric MvPolynomial Set ComplexConjugate

variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι] {σ : GrowthScale} {s : ℕ}

/-! ### Lower bounds for a polynomial near a point -/

section

variable {k : Type} [CommRing k] [Algebra k ℂ] {h : MvPolynomial ι k} {c z : ι → ℂ}

/-- A sum of `N` signed monomials of degree at most `d` has absolute value at most `N R ^ d` at the
complex points of norm at most `R ≥ 1`. -/
theorem Size.IsSignedMonomialSum.norm_aeval_le {N d : ℕ}
    (small : IsSignedMonomialSum (C '' ∅ ∪ range X) N d h) {R : ℝ} (one_le : 1 ≤ R)
    (c_le : ‖c‖ ≤ R) : ‖aeval c h‖ ≤ N * R ^ d :=
  have value : IsSignedMonomialSum (range c) N d (aeval c h) :=
    small.map_of_degree_one _ (by simp [of_mem])
  value.seminorm_le_mul_pow (NormedField.toAbsoluteValue ℂ) (by simp) one_le
    (forall_mem_range.2 fun i ↦ (norm_le_pi_norm c i).trans c_le)

/-- A polynomial that is not tiny at a bounded point is not tiny nearby. Let `h` be an integer
polynomial of size `σ s`, regarded over a ring that maps to `ℂ`, and let `2 + ‖c‖ + 1 / |h(c)|` be
at most `2 ^ σ s`, with `h(c) ≠ 0`. Then the closed ball of radius `1 / 2 ^ σ (s + 4)` around `c`
misses `h = 0`, and this function is at most `2 * 2 ^ σ s` there. -/
theorem Size.exhaustion_le_of_mem_closedBall (small : h ∈ smallPolysOver (σ s) ∅ ι)
    (ne : aeval c h ≠ 0) (le : h.exhaustion c ≤ 2 ^ σ s)
    (hz : z ∈ closedBall c (2 ^ σ (s + 4))⁻¹) : aeval z h ≠ 0 ∧ h.exhaustion z ≤ 2 * 2 ^ σ s := by
  have growth (ζ : ι → ℂ) (ζ_le : ‖ζ‖ ≤ 2 ^ σ s) : ‖aeval ζ h‖ ≤ (2 ^ σ s) ^ (σ s + 1) := by
    simpa [pow_succ'] using small.norm_aeval_le (by bound) ζ_le
  -- The closed ball lies in the open ball to which Schwarz's lemma applies.
  have radius : (2 ^ σ (s + 4) : ℝ)⁻¹ < ((2 ^ σ s) ^ (σ s + 1 + 3))⁻¹ := by
    gcongr
    exact_mod_cast (by small : (2 ^ σ s) ^ (σ s + 1 + 3) + 1 ≤ 2 ^ σ (s + 4))
  exact exhaustion_le_two_mul ne le growth (closedBall_subset_ball radius hz)

end

/-! ### Critical values of the exhaustion -/

/-- **Critical values of the distance are bounded.** Let the real or complex point `x` have at most
`σ.dim s` coordinates. If it is orthogonal, for the real inner product, to the tangent space of the
integer polynomials of size `σ (s + 6)` that vanish at `x`, then `∑ |xᵢ|² < 2 ^ σ (s + 21)`. -/
theorem Size.sum_norm_sq_lt_of_orthogonal {x : ι → 𝕜} (card : Fintype.card ι ≤ σ.dim s)
    (orthogonal : ∀ a ∈ relationTangentSpace (σ (s + 6)) x, ∑ i, inner ℝ (x i) (a i) = 0) :
    ∑ i, ‖x i‖ ^ 2 < 2 ^ σ (s + 21) := by
  -- The sum is the value of `P = ∑ Xᵢ Yᵢ` at `(x, x̄)`. By Cauchy's bound, it is enough that this
  -- is a small root, and by Sard's lemma, that `P` does not move along any tangent vector `(a, b)`.
  let P : MvPolynomial (ι ⊕ ι) 𝕜 := ∑ i, X (.inl i) * X (.inr i)
  suffices root : eval (Sum.elim x (conj ∘ x)) P ∈ smallPolyRoots (σ (s + 19)) ∅ by
    simpa [P, RCLike.mul_conj, sq] using
      (RCLike.re_le_norm _).trans_lt (norm_lt_two_pow_of_mem_smallPolyRoots root)
  refine eval_mem_smallPolyRoots_of_critical (s := s + 5) (by small) (by small) fun v tangent => ?_
  let a := v ∘ .inl
  let b := v ∘ .inr
  -- A tangent vector at `x` and its multiple by `i` are orthogonal to `x`.
  have hermitian {u} (hu : u ∈ relationTangentSpace (σ (s + 6)) x) : ∑ i, u i * conj (x i) = 0 :=
    RCLike.ext (by simpa [real_inner_eq_re_inner 𝕜] using orthogonal u hu) <| by
      simpa [real_inner_eq_re_inner 𝕜, mul_assoc, RCLike.I_mul_re, -RCLike.mul_re, -RCLike.mul_im]
        using orthogonal _ (Submodule.smul_mem _ RCLike.I hu)
  -- Both `a` and the conjugate of `b` are tangent at `x`.
  have a_tangent : a ∈ relationTangentSpace (σ (s + 6)) x :=
    comp_mem_relationTangentSpace tangent .inl
  have b_tangent : conj ∘ b ∈ relationTangentSpace (σ (s + 6)) x :=
    (map_mem_relationTangentSpace (starRingEnd 𝕜) (S := ∅)).1 <| by
      simpa [Function.comp_def, b] using comp_mem_relationTangentSpace tangent .inr
  simpa [P, derivAlong_mul, Finset.sum_add_distrib, a, b, mul_comm] using
    congr($(hermitian a_tangent) + conj $(hermitian b_tangent))

/-- **The critical values of the exhaustion are bounded.** Let `h` be an integer polynomial of size
`σ s` in at most `σ.dim s` variables, regarded over `ℝ` or `ℂ`. Off `h = 0`, the critical values
of `|h(ξ)|⁻² + ∑ |ξᵢ|²` are less than `2 ^ σ (s + 22)`. -/
theorem Size.smoothExhaustion_lt_of_critical {h : MvPolynomial ι 𝕜} {ξ : ι → 𝕜}
    (small : h ∈ smallPolysOver (σ s) ∅ ι) (card : Fintype.card ι ≤ σ.dim s) (ne : eval ξ h ≠ 0)
    (critical : HasFDerivAt h.smoothExhaustion (0 : _ →L[ℝ] ℝ) ξ) :
    h.smoothExhaustion ξ < 2 ^ σ (s + 22) := by
  -- The exhaustion at `z` is the squared length of the point `x z = (1 / h(z), z)` of the small
  -- hypersurface `P = 0`.
  let x (z : ι → 𝕜) (o : Option ι) : 𝕜 := o.elim (eval z h)⁻¹ z
  have length (z) : h.smoothExhaustion z = ∑ o, ‖x z o‖ ^ 2 := by simp [smoothExhaustion, x]
  let P : MvPolynomial (Option ι) 𝕜 := X none * rename some h - 1
  -- A tangent vector `a` at `x ξ` is the velocity of the image of a line, so orthogonal to `x ξ`.
  have orthogonal (a) (tangent : a ∈ relationTangentSpace (σ (s + 7)) (x ξ)) :
      ∑ o, inner ℝ (x ξ o) (a o) = 0 := by
    let v := a ∘ some
    have kept : a none * eval ξ h + (eval ξ h)⁻¹ * derivAlong ξ v h = 0 := by
      simpa [P, derivAlong_mul, derivAlong_rename, eval_rename, x, Function.comp_def] using!
        tangent P (by small [rename_mem_smallPolysOver small some])
          (by simp [P, eval_rename, x, Function.comp_def, ne])
    have slope : a none = -derivAlong ξ v h / eval ξ h ^ 2 := by grind
    have along : HasLineDerivAt ℝ (eval · h) (derivAlong ξ v h) ξ v := by
      simpa using ((h.hasFDerivAt_aeval ξ).restrictScalars ℝ).hasLineDerivAt v
    have velocity : ∀ o, HasLineDerivAt ℝ (x · o) (a o) ξ v
      | none => by simpa [slope, x] using! along.fun_inv (by simpa using ne)
      | some i => (hasFDerivAt_apply (𝕜 := ℝ) i ξ).hasLineDerivAt v
    have derivative : HasLineDerivAt ℝ h.smoothExhaustion (2 * ∑ o, inner ℝ (x ξ o) (a o)) ξ v := by
      simpa [HasLineDerivAt, length, Finset.mul_sum, -Fintype.sum_option] using
        HasDerivAt.fun_sum (u := .univ) fun o _ => (velocity o).norm_sq
    simpa [-Fintype.sum_option] using derivative.unique (critical.hasLineDerivAt v)
  exact (length ξ).trans_lt (sum_norm_sq_lt_of_orthogonal (s := s + 1) (by small) orthogonal)

/-! ### Balls in a component -/

/-- **Every component contains a ball.** Let `h` have size `σ s` and at most `σ.dim s` variables.
Each connected component of the real points off `h = 0` contains a closed ball of radius
`1 / 2 ^ σ (s + 28)` whose centre has norm at most `2 ^ σ (s + 22)`. -/
theorem Size.exists_closedBall_subset_connectedComponentIn {h : MvPolynomial ι ℝ}
    (small : h ∈ smallPolysOver (σ s) ∅ ι) (card : Fintype.card ι ≤ σ.dim s) {t : ι → ℝ}
    (ne : eval t h ≠ 0) :
    ∃ x, ‖x‖ ≤ 2 ^ σ (s + 22) ∧
      closedBall x (2 ^ σ (s + 28))⁻¹ ⊆ connectedComponentIn {y | eval y h ≠ 0} t := by
  -- The exhaustion is smooth and proper, with bounded critical values. So it is bounded at a point
  -- `x` of the component.
  obtain ⟨x, mem, low : h.smoothExhaustion x ≤ 2 ^ σ (s + 22)⟩ :=
    h.contDiffOn_smoothExhaustion.exists_mem_connectedComponentIn h.isOpen_eval_ne_zero
      (fun _ => smoothExhaustion_lt_of_critical small card)
      h.isCompact_smoothExhaustion_le ne
  obtain ⟨inv_le, norm_le⟩ := norm_le_of_smoothExhaustion_le (by bound) low
  -- A ball around `x` misses the hypersurface, even among the complex points, in which `j` embeds
  -- the real points.
  let j (y : ι → ℝ) (i) := Complex.ofRealAm (y i)
  have isometry : Isometry j := Complex.isometry_ofReal.postcomp_pi
  have value (y) : aeval (j y) h = eval y h := (comp_aeval_apply y Complex.ofRealAm h).symm
  have off : aeval (j x) h ≠ 0 := by simpa [value] using connectedComponentIn_subset _ _ mem
  have bounded : h.exhaustion (j x) ≤ 2 ^ σ (s + 24) := by
    grw [exhaustion, value, Complex.norm_real, isometry.norm_map_of_map_zero rfl, inv_le, norm_le]
    exact_mod_cast (by small)
  have ball_subset : closedBall x (2 ^ σ (s + 28))⁻¹ ⊆ {y | eval y h ≠ 0} := fun y hy => by
    have off_y : aeval (j y) h ≠ 0 := (exhaustion_le_of_mem_closedBall (by small) off bounded
      (isometry.mapsTo_closedBall _ _ hy)).1
    simpa [value] using off_y
  refine ⟨x, norm_le, ?_⟩
  rw [connectedComponentIn_eq mem]
  exact (convex_closedBall _ _).isPreconnected.subset_connectedComponentIn (by simp) ball_subset
