import New.Shimura.ZilberPink.Counting.ControlledArea

/-!
# Adjoining solutions of differential equations

This file enlarges Khovanskii chains, the families of functions on which the point count for
Zilber–Pink rests. In such a chain `𝒢` on `E`, as in a Pfaffian chain, differentiation raises
degrees by at most the *degree* `d`, and systems of degree `D ≥ d + 2` have at most `D ^ C` regular
solutions, where `C` depends on the *format* `c` and the number of variables. `adjoin 𝒢 φ` adds the
coordinates of `φ`, and `comap` pulls `𝒢` back.

Main result (`adjoin_of_linearSystem`): an invertible solution of `dG = G Ω`, with `Ω` polynomial in
`𝒢`, can be adjoined if `(x, P) ↦ G x * P` is *controlled* near `1` (`IsControlled`; see
`ControlledSolution`). Some condition is needed: a rotation matrix solves such a system, and `sin`,
`cos` lie in no chain. Antiderivatives and inverses need none (`adjoin_of_root`), as in Khovanskii's
theorem on Pfaffian chains.

The idea (`adjoin_of_leaves`): for a constant `n` near `1`, on the *leaf* `G x * P = n` the matrix
`G x` is the root `u` of `u * P = n`. So a system in `G` becomes a polynomial system on every leaf,
with as many solutions. By control and the area formula this number is small on average over `n`, so
on some leaf (`ControlledArea`).
-/

open Set Function Module Metric

namespace Khovanskii

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝒢 : FunctionFamily E} {c d : ℕ}

section Leaves

variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] {φ : E → A}
  (chain : IsKhovanskiiChain 𝒢 d c)
include chain

/-- **Adjunction along leaves.** A map `φ : E → A` can be adjoined to a Khovanskii chain `𝒢` if it
is given by the same implicit equation on every *leaf* of a controlled foliation of `E × B`, where
`B` is a space of auxiliary unknowns. Precisely, let the chain have degree `d` and format `c`, and
let all polynomials below have degree at most `d`. Let `dφ` be polynomial in `𝒢` and `φ`. Let the
leaves, the fibres of `Φ`, have polynomial tangent spaces (`HasPolyFibers`), and let `Φ` be
controlled near `o` with bound `d` (`IsControlled`). For each `n` near `o` let the leaf `Φ = n` hold
the graph of a differentiable simple root `b x`, and let `φ x` be a simple root `u` of
`p ((x, u), b x) = t`, where `dp` is polynomial and only `t` depends on `n`. Then the degree `d`
stays and the format `c` grows by the number `dim A + dim B` of new unknowns and by `30`, a crude
count of the arithmetic operations in the bound. The model is `φ = G` with `dG = G Ω`, the leaves
`G x * b = n` and the equation `u * b = n`. -/
theorem IsKhovanskiiChain.adjoin_of_leaves {Φ : E × B → B} {p : (E × A) × B → A} {o : B}
    (closed : HasPolyDeriv (adjoin 𝒢 φ) d φ)
    (leaves : HasPolyFibers (Khovanskii.comap (.fst ..) 𝒢) d Φ)
    (control : IsControlled (Khovanskii.comap (.fst ..) 𝒢) d o Φ)
    (hp : HasPolyDeriv (Khovanskii.comap (.fst ..) (Khovanskii.comap (.fst ..) 𝒢)) d p)
    (roots : ∀ n ∈ ball o 2⁻¹, ∃ b t, Differentiable ℝ b ∧ ∀ x,
      b x ∈ regularFiber (Φ ⟨x, ·⟩) n ∧ φ x ∈ regularFiber (fun u => p ((x, u), b x)) t) :
    IsKhovanskiiChain (adjoin 𝒢 φ) d (c + finrank ℝ A + finrank ℝ B + 30) := by
  -- Count the regular solutions of a system `H (x, φ x) = y` of degree `σ r`, with `x` in a space
  -- `X` over `E`. At the later level `s` the scale bounds the number of new unknowns too.
  refine ⟨chain.1.adjoin closed, fun X _ _ _ π onto σ r hd dim_X H₀ hH₀ y => ?_⟩
  let s := r + finrank ℝ A + finrank ℝ B
  replace hd : d ≤ σ s := σ.le_size_of_level_le hd (by omega)
  obtain ⟨H, hH, rfl : H₀ = fun x => H (x, φ (π x))⟩ := hH₀.exists_eq_comp_graph
  -- On the space of the `((x, u), b)` the equations `f = (p, H)` have a polynomial derivative.
  let ρ := (π ∘L .fst ℝ X A).prodMap (.id ℝ B)
  let 𝒢' := Khovanskii.comap ρ (Khovanskii.comap (.fst ..) 𝒢)
  have chain' : IsKhovanskiiChain 𝒢' d c := (chain.comap _ Prod.fst_surjective).comap ρ
    ((onto.comp Prod.fst_surjective).prodMap surjective_id)
  let f : (X × A) × B → A × X := fun ((x, u), b) => (p ((π x, u), b), H (x, u))
  have hf₁ : HasPolyDeriv 𝒢' d fun z => (f z).1 := by
    simpa only [𝒢', comap_comap] using! hp.comap ((π.prodMap (.id ℝ A)).prodMap (.id ℝ B))
  have hf₂ : IsPoly 𝒢' (σ r) fun z => (f z).2 := by
    simpa only [𝒢', comap_comap] using! hH.comap (.fst ℝ (X × A) B)
  have hf : HasPolyDeriv 𝒢' (σ (s + 1)) f :=
    (hf₁.mono (by small)).prodMk ((hf₂.hasPolyDeriv chain'.1).mono (by small))
  -- So on some leaf `Φ = n` all systems `f = const` have few solutions. Rolle's argument raises the
  -- degree to less than `σ (s + 10)`.
  set m := finrank ℝ ((X × A) × B) with hm
  have m_le : m ≤ σ.dim (s + 1) := by
    simpa [m, add_assoc] using σ.add_le_dim (σ.le_dim_of_level_le dim_X (by omega))
      (σ.le_dim_of_le_add_two (by omega))
  have bezout (H : _ → (X × A) × B) (hH : IsPoly 𝒢' (σ (s + 10)) H) (y) :
      (regularFiber H y).encard ≤ σ (s + 10 + c) :=
    chain'.encard_regularFiber_le (hα := by small) (dim := by small) hH y
  obtain ⟨n, near, few⟩ : ∃ n ∈ ball o 2⁻¹, ∀ ty,
      (regularFiber (fun z => (Φ (ρ z), f z)) (n, ty)).encard ≤
        (σ (s + 10 + c) * (2 * σ (s + 10) ^ 3 * m) ^ m : ℕ) :=
    ((leaves.comap ρ).mono (by small)).exists_forall_encard_regularFiber_le
      (chain'.1.mono (by small)) hf ((control.comap ρ).mono (by small)) hm.symm bezout
      (square := by simp [m, add_comm]) (degree := by small)
  -- The solutions lift to this leaf: first `u = φ x` becomes an unknown, then `b`.
  obtain ⟨b, t, hb, root⟩ := roots n near
  have on_leaf : Differentiable ℝ fun z : X × A => f (z, b (π z.1)) :=
    hf.1.comp (differentiable_id.prodMk (by fun_prop))
  calc (regularFiber (fun x => H (x, φ (π x))) y).encard
    _ ≤ (regularFiber (fun z : X × A => f (z, b (π z.1))) (t, y)).encard :=
        encard_regularFiber_le_of_simple_root (closed.1.comp π.differentiable) on_leaf.fst
          on_leaf.snd fun x => (root (π x)).2
    _ ≤ (regularFiber (fun z => (Φ (ρ z), f z)) (n, t, y)).encard :=
        encard_regularFiber_le_of_simple_root (by fun_prop) (leaves.comap ρ).differentiable hf.1
          fun z => (root (π z.1)).1
    _ ≤ σ (s + c + 30) := (few (t, y)).trans (Nat.cast_le.2 (by small))
    _ ≤ _ := Nat.cast_le.2 (σ.mono (by omega))

/-- **Khovanskii's theorem for roots and antiderivatives.** Let `𝒢` be a Khovanskii chain of degree
`d` and format `c`, and let `φ x` be a simple root `u` of `p (x, u) = t`. Let `dp` be polynomial in
`𝒢` and `u`, and `dφ` in `𝒢` and `φ`, both of degree at most `d`. Then `𝒢` with `φ : E → A` is a
Khovanskii chain of degree `d` and format `c + dim A + 30`. Khovanskii's theorem needs no equation
`p`: it adjoins a real function `φ` with `dφ = P (x, φ)` to a Pfaffian chain. -/
theorem IsKhovanskiiChain.adjoin_of_root {p : E × A → A} {t}
    (closed : HasPolyDeriv (adjoin 𝒢 φ) d φ) (hp : HasPolyDeriv (Khovanskii.comap (.fst ..) 𝒢) d p)
    (root : ∀ x, φ x ∈ regularFiber (p ⟨x, ·⟩) t) :
    IsKhovanskiiChain (adjoin 𝒢 φ) d (c + finrank ℝ A + 30) := by
  -- The whole space is the only leaf: `Φ` is constant, with values in the zero space.
  let Φ (_ : E × Unit) := ()
  have leaves : HasPolyFibers (Khovanskii.comap (.fst ..) 𝒢) d Φ :=
    { contDiff := contDiff_const, exists_isPoly := ⟨0, .const 0, by simp⟩ }
  have control : IsControlled (Khovanskii.comap (.fst ..) 𝒢) d () Φ :=
    .comp (ψ := 0) (g := id) (by simp [finrank_zero_of_subsingleton]) (.const _) rfl
      (near := fun _ _ => ⟨by simp, 0, by simp, hasFDerivAt_const () _⟩)
  have leaf (x) : () ∈ regularFiber (Φ ⟨x, ·⟩) () := ⟨rfl, bijective_of_subsingleton _⟩
  simpa [finrank_zero_of_subsingleton] using chain.adjoin_of_leaves closed leaves control
    (hp.comap (.fst ℝ (E × A) Unit))
    (roots := fun _ _ => ⟨0, t, differentiable_const _, fun x => ⟨leaf x, root x⟩⟩)

/-- An antiderivative `φ` of a polynomial, such as the logarithm of a polynomial whose inverse is
polynomial, can be adjoined to a Khovanskii chain: it is the root of `u - φ x = 0`. -/
theorem IsKhovanskiiChain.adjoin_of_hasPolyDeriv (hφ : HasPolyDeriv 𝒢 d φ) :
    IsKhovanskiiChain (adjoin 𝒢 φ) d (c + finrank ℝ A + 30) := by
  have graph : HasPolyDeriv (Khovanskii.comap (.fst ..) 𝒢) d fun z : E × A => (z, φ z.1) :=
    hasPolyDeriv_id.prodMk (hφ.comap _)
  refine chain.adjoin_of_root (p := fun z => z.2 - φ z.1) (hφ.of_subset (subset_adjoin φ))
    (graph.map (.snd ℝ E A ∘L .fst .. - .snd ..)) fun x => ⟨sub_self _, ?simple⟩
  -- The root is simple, as the derivative of `u - φ x` in `u` is the identity.
  rw [(hasFDerivAt_sub_const (φ x)).fderiv]
  exact bijective_id

end Leaves

variable [FiniteDimensional ℝ E] {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A] {G : E → A}

omit [FiniteDimensional ℝ A] in
/-- For a unit `a` the root `b` of `a * b = n` is simple. -/
theorem mem_regularFiber_mul {a b n : A} (ha : IsUnit a) (eq : a * b = n) :
    b ∈ regularFiber (a * ·) n :=
  mem_regularFiber_of_bijective (.mul ℝ A a) (IsUnit.isUnit_iff_mulLeft_bijective.1 ha) eq

/-- Inverses can be adjoined. Let `𝒢` be a Khovanskii chain of degree `d` and format `c`, let `r` be
a polynomial of degree at most `e` in `𝒢` and the coordinates, with values in an algebra `A`, and
let `r x * φ x = 1`. Then `𝒢` with `φ` is a chain of degree `2 + e + d` and format
`c + dim A + 30` (as in `adjoin_of_root`); the `2` counts the factors `φ` in `dφ = -φ (dr) φ`. -/
theorem IsKhovanskiiChain.adjoin_inverse (chain : IsKhovanskiiChain 𝒢 d c) {r φ : E → A} {e}
    (hr : IsPoly 𝒢 e r) (inverse : ∀ x, r x * φ x = 1) :
    IsKhovanskiiChain (adjoin 𝒢 φ) (2 + (e + d)) (c + finrank ℝ A + 30) :=
  -- By the quotient rule `dφ` is polynomial. The equation `r x * u = 1` is polynomial (`product`),
  -- and its root is simple as `r x` is a unit.
  have := IsArtinianRing.of_finite ℝ A
  have closed : HasPolyDeriv (adjoin 𝒢 φ) (2 + (e + d)) φ :=
    ((hr.hasPolyDeriv chain.1).of_subset (subset_adjoin φ)).inverse inverse
  have product : HasPolyDeriv _ (e + 1 + d) fun z : E × A => r z.1 * z.2 :=
    ((hr.comap _).mul (isPoly_linear (.snd ℝ E A))).hasPolyDeriv (chain.1.comap (.fst ..))
  (chain.mono (by omega) le_rfl).adjoin_of_root closed (product.mono (by omega)) fun x =>
    mem_regularFiber_mul (.of_mul_eq_one _ (inverse x)) (inverse x)

theorem isUnit_of_norm_sub_one_le {a : A} (near : ‖a - 1‖ ≤ 2⁻¹) : IsUnit a := by
  simpa using isUnit_one_sub_of_norm_lt_one (x := 1 - a) (by linarith [norm_sub_rev 1 a])

/-- **Adjoining a solution of a linear system.** A Khovanskii chain `𝒢` stays one when the
coordinates of an invertible solution `G` of `dG = G Ω` are added. Let `𝒢` and `Ω` have degree `d`,
and `𝒢` format `c`. Let `G x * P`, with `P` a further variable, be controlled near `1` with bound
`d`. Then the new chain has degree `d + 2` and format `c + 2 dim A + 30`. -/
theorem IsKhovanskiiChain.adjoin_of_linearSystem (chain : IsKhovanskiiChain 𝒢 d c)
    {Ω : E → E →L[ℝ] A} (system : ∀ x, HasFDerivAt G (G x • Ω x) x) (unit : ∀ x, IsUnit (G x))
    (hΩ : IsPoly 𝒢 d Ω)
    (control : IsControlled (Khovanskii.comap (.fst ..) 𝒢) d 1 fun z : E × A => G z.1 * z.2) :
    IsKhovanskiiChain (adjoin 𝒢 G) (d + 2) (c + finrank ℝ A + finrank ℝ A + 30) := by
  -- Apply `adjoin_of_leaves` with the leaves `Φ = G x * P = n` and the equation `u * P = n`. First,
  -- `dG = G Ω` and the derivative of `u * P` are polynomial.
  let Φ (z : E × A) := G z.1 * z.2
  have closed : HasPolyDeriv (adjoin 𝒢 G) (d + 2) G := .of_hasFDerivAt system
    (((isPoly_adjoin G).smul (hΩ.of_subset (subset_adjoin G))).mono (by omega))
  have product : HasPolyDeriv _ (1 + 1 + d) fun z : (E × A) × A => z.1.2 * z.2 :=
    ((isPoly_linear .id).fst.snd.mul (isPoly_linear .id).snd).hasPolyDeriv
      ((chain.1.comap (.fst ..)).comap (.fst ..))
  replace chain : IsKhovanskiiChain 𝒢 (d + 2) c := chain.mono le_self_add le_rfl
  -- The tangent spaces of the leaves are the kernels of the polynomial form `ω = dP + Ω P`.
  have leaves : HasPolyFibers (Khovanskii.comap (.fst ..) 𝒢) (d + 2) Φ := by
    have smooth : ContDiff ℝ 1 G := closed.contDiff (chain.1.adjoin closed)
    let ω (z : E × A) := .snd ℝ E A + MulOpposite.op z.2 • Ω z.1 ∘L .fst ℝ E A
    have poly_ω (ξ) : IsPoly (Khovanskii.comap (.fst ..) 𝒢) (d + 1) fun z => ω z ξ :=
      (IsPolyIn.const ξ.2).add
        (((isPolyIn_clm_iff.1 hΩ ξ.1).comap _).mul (isPoly_linear (.snd ℝ E A)))
    have dΦ (z ξ) : fderiv ℝ Φ z ξ = G z.1 * ω z ξ := by
      have product : HasFDerivAt Φ _ z :=
        ((system _).comp z hasFDerivAt_fst).fun_mul' hasFDerivAt_snd
      simp [ω, product.fderiv, mul_add, mul_assoc]
    exact ⟨by fun_prop, ω, (isPolyIn_clm_iff.2 poly_ω).mono (by omega),
      fun z ξ => by rw [dΦ, (unit _).mul_right_eq_zero]⟩
  refine chain.adjoin_of_leaves closed leaves (control.mono le_self_add) (product.mono (by omega))
    fun n near => ?_
  -- On the leaf `n` we have `P = G⁻¹ n`. Both equations are linear, with the invertible factors `G`
  -- and `P`.
  let P (x) := Ring.inverse (G x) * n
  have solves (x) : G x * P x = n := Ring.mul_inverse_cancel_left _ _ (unit x)
  have unit_P (x) : IsUnit (P x) :=
    (unit x).ringInverse.mul (isUnit_of_norm_sub_one_le (mem_ball_iff_norm.1 near).le)
  refine ⟨P, n, (closed.1.inverse unit).mul_const n, fun x => ⟨?_, ?_⟩⟩
  · exact mem_regularFiber_mul (unit x) (solves x)
  · exact mem_regularFiber_of_bijective ((ContinuousLinearMap.mul ℝ A).flip (P x))
      (IsUnit.isUnit_iff_mulRight_bijective.1 (unit_P x)) (solves x)

end Khovanskii
