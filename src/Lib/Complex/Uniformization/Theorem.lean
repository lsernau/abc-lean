import Lib.Complex.Uniformization.GreenLimit

/-!
# The uniformisation theorem

This file proves the uniformisation theorem for a Hausdorff Riemann surface `S` that carries a
holomorphic function that is not constant, as the universal cover of a smooth affine curve does: if
`S` is simply connected, it is biholomorphic to the upper half plane `ℍ` or to `ℂ`
(`ContMDiff.uniformization`).

If such a function is bounded, Green's function `G` at a point gives a holomorphic map to the unit
disc of modulus `exp (-G)`. Schwarz's lemma holds for it (`IsExtremalAt`). The case of equality
makes it injective, and Harnack's inequality makes its image closed, so it is onto
(`ContMDiff.exists_bijective`). Otherwise bounded functions are constant. For each point there is
a holomorphic function `f` whose only zero is a simple one at that point and whose modulus is at
least one outside a compact set (`ContMDiff.exists_green_limit`); this modulus is a limit of
rescaled functions `exp (-G)` for compact parts. A bounded function is built from two such `f` if
one takes a value twice, and from a logarithm if `f` omits a value. So `f` is bijective
(`ContMDiff.exists_bijective_of_liouville`). The result is applied to universal covers in
`Lib.Complex.Uniformization.Covering`.

Reference: Koebe, Poincaré 1907; Ahlfors, Conformal Invariants, 1973, ch. 10.
-/

open Complex Filter Function Set Topology
open UpperHalfPlane hiding I
open scoped ContDiff Manifold

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    [T2Space S] {p q : S}
  {f g : S → ℂ} {F G : S → ℍ}

/-! ### The hyperbolic case -/

variable (p) in
/-- Let a simply connected Hausdorff surface carry a bounded holomorphic function that is not
constant. Then for each point `p` some holomorphic map to the half plane is *extremal*
(`IsExtremalAt`): read as a map to the unit disc that vanishes at `p`, it obeys Schwarz's lemma
against all such maps. -/
theorem ContMDiff.exists_isExtremalAt [SimplyConnectedSpace S] (hg : CMDiff ω g)
    (bounded : Bornology.IsBounded (range g)) (varies : ¬g.IsConst) :
    ∃ F, IsExtremalAt p F := by
  -- The supremum `u ≤ 1` of Perron's method is the modulus of a function `f`.
  let u := green p univ
  have := hg.noncompactSpace varies
  have locally (s) : ∃ V ∈ 𝓝 s, IsModulusOn p u V :=
    have ⟨K, near, _, perron⟩ := hg.exists_isModulusOn_green p s varies
    ⟨_, interior_mem_nhds.2 near, perron univ (subset_univ K) (by simpa)⟩
  obtain ⟨f, hf, order, norm_eq : ∀ x, ‖f x‖ = u x⟩ := exists_orderAt_eq_norm_eq locally
  have zero : f p = 0 := ((hf p).eq_zero_iff_of_orderAt (congrFun order p)).2 rfl
  -- By the maximum principle `|f| < 1`. Let `F` be the corresponding map to the half plane.
  have le (x) : ‖f x‖ ≤ 1 := (norm_eq x).trans_le green_le_one
  have lt (x) : ‖f x‖ < 1 := not_le.1 fun ge ↦ by
    norm_num [← hf.eq_of_forall_norm_le (le · |>.trans ge) p, zero] at ge
  obtain ⟨F, hF, eq : ∀ x, cayley .I (F x) = f x⟩ := hf.exists_cayley_eq lt .I
  have base : F p = .I := cayley_eq_zero_iff.1 ((eq p).trans zero)
  refine ⟨F, hF, ?_, fun {L} hL x ↦ norm_cayley_le_iff.1 ?_⟩
  · rwa [base, show cayley .I ∘ F = f from funext eq]
  -- A competitor lies below `u`.
  have le_one (y) : ‖(L p).cayley (L y)‖ ≤ 1 := (norm_cayley_lt_one ..).le
  have member : IsPerron p univ (min ‖(L p).cayley <| L ·‖ 1) :=
    ((L p).contMDiff_cayley.comp hL).isPerron_min_norm (cayley_self _) fun y _ ↦ le_one y
  simpa [base, eq, norm_eq, le_one] using member.le_green (s := x)

namespace IsExtremalAt

variable (hF : IsExtremalAt p F)
include hF

omit [T2Space S]

/-- **Heins' argument** for injectivity. On a connected surface let Schwarz's lemma hold for `F` at
`p` and for some map `G` at `q` (`IsExtremalAt`). Then `F` takes the value `F q` at `q` only. -/
theorem eq_of_isExtremalAt [PreconnectedSpace S] (hG : IsExtremalAt q G) {x : S} (eq : F x = F q) :
    x = q := by
  obtain rfl | ne := eq_or_ne p q
  · exact hF.eq_of_apply_eq eq
  -- The map `F` moves `p` and `q` as far apart as `G` does. So they differ by a Möbius map.
  have le : dist (G p) (G q) ≤ dist (F p) (F q) := by
    simpa only [dist_comm] using hF.dist_le hG.contMDiff q
  obtain ⟨γ, moves : ∀ y, F y = γ • G y⟩ :=
    hG.exists_eq_smul_of_dist_le hF.contMDiff ne le
  exact hG.eq_of_apply_eq (by simpa [moves] using eq)

omit [IsManifold 𝓘(ℂ) ω S] in
/-- On a simply connected surface, a map `F` to the half plane for which Schwarz's lemma holds at
`p` (`hF : IsExtremalAt p F`) has a closed image. -/
theorem isClosed_range [SimplyConnectedSpace S] : IsClosed (range F) := by
  -- Let `F` omit `a`. By Harnack's inequality `1 / a.cayley` has a continuous bound on the image.
  refine isClosed_of_closure_subset fun a ha ↦ by_contra fun omits ↦ ?_
  have pos (x) : 0 < ‖a.cayley (F x)‖ := by simpa using fun eq ↦ omits ⟨x, eq⟩
  let bound (z : ℍ) : ℝ := ‖a.cayley (F p)‖⁻¹ ^ Real.exp (dist z (F p))
  have continuous : Continuous bound :=
    (Real.continuous_const_rpow (inv_pos.2 (pos p)).ne').comp (by fun_prop)
  have far (x) : 1 ≤ bound (F x) * ‖a.cayley (F x)‖ := by
    rw [← inv_le_iff_one_le_mul₀ (pos x)]
    simpa using hF.harnack_inequality
      ((a.contMDiff_cayley.comp hF.contMDiff).inv₀ (by simpa using pos))
      (by simp [one_lt_inv₀ (pos _), norm_cayley_lt_one]) x
  -- This passes to the closure, but fails at `a`.
  have at_a : 1 ≤ bound a * ‖a.cayley a‖ := closure_minimal (range_subset_iff.2 far)
    (isClosed_le continuous_const (continuous.mul a.contMDiff_cayley.continuous.norm)) ha
  norm_num at at_a

end IsExtremalAt

/-- **The hyperbolic case.** A simply connected Hausdorff surface with a bounded holomorphic
function that is not constant is biholomorphic to the half plane. -/
theorem ContMDiff.exists_bijective [SimplyConnectedSpace S] (hf : CMDiff ω f)
    (bounded : Bornology.IsBounded (range f)) (varies : ¬f.IsConst) :
    ∃ F : S → ℍ, CMDiff ω F ∧ Bijective F := by
  -- Each point has an extremal map. The one at a point `p` is injective, so its image is open as
  -- well as closed.
  choose F hF using fun s ↦ hf.exists_isExtremalAt s bounded varies
  obtain ⟨p⟩ : Nonempty S := inferInstance
  have injective : Injective (F p) := fun _ s ↦ (hF p).eq_of_isExtremalAt (hF s)
  have clopen : IsClopen (range (F p)) :=
    ⟨(hF p).isClosed_range, ((hF p).contMDiff.isOpenEmbedding injective).isOpen_range⟩
  exact ⟨F p, (hF p).contMDiff, injective, range_eq_univ.1 (clopen.eq_univ ⟨_, p, rfl⟩)⟩

/-! ### The parabolic case -/

section

variable (liouville : ∀ {k : S → ℂ}, CMDiff ω k → Bornology.IsBounded (range k) → k.IsConst)
include liouville

omit [T2Space S] in
/-- Suppose that bounded holomorphic functions are constant. For each point `a` let `f a` be a
holomorphic function with one simple zero, at `a`, and of modulus at least one near infinity. Then
each of these functions is injective. -/
theorem injective_of_liouville [PreconnectedSpace S] {f : S → S → ℂ} (hf : ∀ a, CMDiff ω (f a))
    (order : ∀ a, orderAt (f a) = indicator {a} 1)
    (one_le : ∀ a, ∀ᶠ x in cocompact S, 1 ≤ ‖f a x‖) (p : S) : Injective (f p) := by
  -- Let `f p` take the same value at `x ≠ q`. Then `p ≠ q`, as `f p` has one zero.
  intro x q eq
  by_contra off
  have zero (a y) : f a y = 0 ↔ y = a :=
    (hf a y).eq_zero_iff_of_orderAt (congrFun (order a) y)
  have ne : p ≠ q := by grind [zero p q, zero p x]
  -- The quotients `j = (f p - f p q) / f q` and `k = (f q - f q p) / f p` are holomorphic.
  have divide (a b) : ∃ k : S → ℂ, CMDiff ω k ∧ ∀ y, f a y - f a b = f b y * k y :=
    ((hf a).sub contMDiff_const).exists_eq_mul (sub_self _) (hf b) (order b)
  obtain ⟨j, hj, j_eq⟩ := divide p q
  obtain ⟨k, hk, k_eq⟩ := divide q p
  -- Their product `(1 - f p q / f p) (1 - f q p / f q)` is bounded near infinity, so it is
  -- constant.
  have bounded : ∀ᶠ y in cocompact S, ‖j y * k y‖ ≤ (1 + ‖f p q‖) * (1 + ‖f q p‖) := by
    filter_upwards [one_le p, one_le q] with y p_ge q_ge
    have product : j y * k y = (1 - f p q / f p y) * (1 - f q p / f q y) := by
      grind [j_eq y, k_eq y, norm_pos_iff]
    grw [product, norm_mul, norm_sub_le, norm_sub_le, norm_div, norm_div, ← p_ge, ← q_ge]
    simp
  have constant (y) : j y * k y = j x * k x := liouville (hj.mul hk)
    ((hj.mul hk).continuous.isBounded_range_iff_isBigO.2 (.of_bound _ (by simpa using bounded))) y x
  -- It vanishes at `x`, but not at a point `y` near `p`: a function `f a` has different values at
  -- `a` and at `b ≠ a`, so it is not constant.
  have vanishes : j x = 0 := by simpa [eq, zero, off] using j_eq x
  have apart {a b} (ne : a ≠ b) : ∀ᶠ y in 𝓝[≠] p, f a y ≠ f a b :=
    have differs : f a a ≠ f a b := by grind [zero a a, zero a b]
    (hf a).eventually_ne (not_isConst_of_apply_ne differs) _ p
  obtain ⟨y, p_off, q_off⟩ := ((apart ne).and (apart ne.symm)).exists
  grind [j_eq y, k_eq y, constant y]

omit [IsManifold 𝓘(ℂ) ω S] [T2Space S] in
/-- If the bounded holomorphic functions are constant, then a holomorphic function that is not
constant has a dense image. -/
theorem ContMDiff.denseRange_of_liouville (hf : CMDiff ω f) (varies : ¬f.IsConst) :
    DenseRange f := by
  -- If `f` stays away from `c`, then `1 / (c - f)` is bounded.
  refine Metric.denseRange_iff.2 fun c ε pos ↦ ?_
  by_contra! far
  simp only [dist_eq_norm] at far
  have constant : IsConst fun x ↦ (c - f x)⁻¹ :=
    liouville ((contMDiff_const.sub hf).inv₀ fun x ↦ norm_pos_iff.1 (pos.trans_le (far x)))
      (isBounded_iff_forall_norm_le.2
        ⟨ε⁻¹, forall_mem_range.2 fun x ↦ (norm_inv _).trans_le (inv_anti₀ pos (far x))⟩)
  exact varies fun x y ↦ by simpa using constant x y

omit [IsManifold 𝓘(ℂ) ω S] [T2Space S] in
/-- Suppose that the bounded holomorphic functions on a simply connected surface are constant. Then
an injective holomorphic function on it omits no value. -/
theorem ContMDiff.surjective_of_liouville [SimplyConnectedSpace S] (hf : CMDiff ω f)
    (injective : Injective f) : Surjective f := fun a ↦ by
  -- Let `f` omit `a`, and write `f - a = exp ℓ`.
  by_contra! omits
  obtain ⟨ℓ, hℓ, ℓ_eq : ∀ x, exp (ℓ x) = f x - a⟩ :=
    (hf.sub contMDiff_const).exists_exp_eq (sub_ne_zero.2 <| omits ·)
  have ℓ_injective : Injective ℓ := fun x y eq ↦ injective (by grind [ℓ_eq x, ℓ_eq y])
  -- The dense image of `ℓ + 2 π i` meets the open image of `ℓ`, although `f` is injective.
  obtain ⟨p⟩ : Nonempty S := inferInstance
  obtain ⟨q, ne⟩ := Eventually.exists (self_mem_nhdsWithin : ∀ᶠ q in 𝓝[≠] p, q ≠ p)
  have dense : DenseRange (ℓ · + 2 * Real.pi * I) :=
    (hℓ.add contMDiff_const).denseRange_of_liouville liouville
      fun constant ↦ ne (ℓ_injective (add_right_cancel (constant q p)))
  obtain ⟨x, y, eq : ℓ y = ℓ x + 2 * Real.pi * I⟩ :=
    dense.exists_mem_open (hℓ.isOpenEmbedding ℓ_injective).isOpen_range ⟨_, p, rfl⟩
  obtain rfl : x = y := injective (by simpa [eq, exp_add, ℓ_eq] using ℓ_eq y)
  simp at eq

/-- **The parabolic case.** Suppose that on a simply connected Hausdorff surface the bounded
holomorphic functions are constant, but some holomorphic function is not. Then the surface is
biholomorphic to the plane. -/
theorem ContMDiff.exists_bijective_of_liouville [SimplyConnectedSpace S] (hg : CMDiff ω g)
    (varies : ¬g.IsConst) : ∃ f : S → ℂ, CMDiff ω f ∧ Bijective f := by
  -- The limit of Green's functions with the pole `s` is the modulus of a function `f s`.
  choose f hf order one_le using fun s ↦ hg.exists_green_limit s varies
  -- The function `f p` is a bijection.
  obtain ⟨p⟩ : Nonempty S := inferInstance
  have injective : Injective (f p) := injective_of_liouville liouville hf order one_le p
  exact ⟨f p, hf p, injective, (hf p).surjective_of_liouville liouville injective⟩

end

/-! ### The theorem -/

/-- **The uniformisation theorem**, for surfaces with a holomorphic function that is not constant:
such a simply connected Hausdorff Riemann surface has a holomorphic bijection to the half plane or
to the plane. -/
theorem ContMDiff.uniformization [SimplyConnectedSpace S] (hf : CMDiff ω f)
    (varies : ¬f.IsConst) :
    (∃ F : S → ℍ, CMDiff ω F ∧ Bijective F) ∨ ∃ F : S → ℂ, CMDiff ω F ∧ Bijective F :=
  or_iff_not_imp_left.2 fun parabolic ↦ hf.exists_bijective_of_liouville
    (fun hk bounded ↦ by_contra (parabolic <| hk.exists_bijective bounded ·)) varies
