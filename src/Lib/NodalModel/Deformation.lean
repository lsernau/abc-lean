import Lib.NodalModel.Node.Ideal

/-!
# Flat deformations of smooth points and of nodes

This file passes from a smooth point or a node of one fibre of a flat family to a neighbourhood in
the family. Let `B = S/I` be flat over `A`, where `S` is étale over a polynomial ring
(`CoordinatePresentation`), and let `q` be a point of a fibre `k ⊗[A] B`. If `B` has more
equations than the fibre needs near `q`, then one can be dropped
(`exists_fewer_equations_of_fibre`). This is clear if an equation can be solved for a coordinate. So
let the equations be critical: all their partial derivatives vanish at `q`.

An étale neighbourhood of `q` in the fibre is `T / J` with `J = I T`, in the same coordinates. Let
`𝔪` be the ideal of the point. If `T / J` is smooth over a variety with `m` equations, then
`J / 𝔪 J` has `m` generators (`exists_mem_span_sup_mul_of_critical`). A smooth point needs no
equation (the variety is a point), and a node the one equation `x y = 0`. If there are more
equations, they satisfy a relation with a coefficient that does not vanish at `q`
(`exists_relation_of_card_le`). By flatness it lifts to `S` (`exists_sum_mul_eq_zero`), and an
equation can be dropped near `q` (`exists_presentation_of_isSmoothAt`,
`IsNodeAt.exists_presentation`). Near a node of a fibre a hypersurface is a nodal curve
(`IsNodeAt.exists_away_isNodal`), as it is a plane curve with invertible Hessian.
`Lib.NodalModel.Fibre` deduces that a model with nodal fibres is locally a nodal curve.

Reference: The Stacks project, Algebraic Curves §53.20, Lemmas 53.20.1, 53.20.5, 53.20.11; Deligne,
Mumford, The irreducibility of the space of curves of given genus, 1969, §1.
-/

open Algebra Algebra.TensorProduct IsLocalRing MvPolynomial
open FunctionField (partials)
open scoped TensorProduct Pointwise

noncomputable section

namespace Curve

variable {A B k L : Type} [CommRing A] [CommRing B] [Field k] [CommRing L] [Algebra A B]
  [Algebra A k] [Algebra k L] {n m : ℕ}

/-! ### Equations over a field -/

section Field

variable {T : Type*} [CommRing T] [Algebra k T]

/-- **Critical equations.** Let `L = T/J` be smooth over `R = k[X] / (h)`, where `T` has étale
coordinates, and let `𝔪` be the preimage in `T` of an ideal `𝔭` of `L`. There are members `g r` of
`J`, one for each equation `h r`, such that every `f ∈ J` whose partial derivatives lie in `𝔪` lies
in `(g) + 𝔪 J`. -/
theorem exists_mem_span_sup_mul_of_critical {ι κ μ R : Type*} [Fintype ι] [CommRing R] [Algebra k R]
    {u : ι → T} (hu : IsEtaleCoordinates k u) {ϖ : T →ₐ[k] L} (onto : Function.Surjective ϖ)
    (Q : Presentation k R κ μ) {ψ : R →ₐ[k] L} (smooth : ψ.toRingHom.Smooth) (𝔭 : Ideal L) :
    ∃ g : μ → T, (∀ r, ϖ (g r) = 0) ∧ ∀ f, ϖ f = 0 → (∀ i, ϖ (partials k u i f) ∈ 𝔭) →
      f ∈ Ideal.span (.range g) ⊔ 𝔭.comap ϖ * RingHom.ker ϖ := by
  -- Lift the generators of `R` to `x j ∈ T`. Put `g = h(x)` and `I = (g) + 𝔪 J`.
  choose x hx using fun j ↦ onto (ψ (Q.val j))
  have lifts (s) : ϖ (aeval (R := k) x s) = ψ (aeval Q.val s) := by simp [comp_aeval_apply, hx]
  let g (r) := aeval x (Q.relation r)
  have g_mem (r) : ϖ (g r) = 0 := by simp [g, lifts]
  refine ⟨g, g_mem, fun f zero critical ↦ ?_⟩
  set I := Ideal.span (.range g) ⊔ 𝔭.comap ϖ * RingHom.ker ϖ
  have I_le : I ≤ RingHom.ker ϖ :=
    sup_le (Ideal.span_le.2 (Set.range_subset_iff.2 g_mem)) Ideal.mul_le_right
  -- The kernel of `q : T / I → L` is killed by `𝔪`, so it has square zero.
  let p := Ideal.Quotient.mkₐ k I
  let q := Ideal.Quotient.liftₐ I ϖ I_le
  have kills {t} (ht : ϖ t ∈ 𝔭) : ∀ e, q e = 0 → p t * e = 0 := by
    rintro ⟨e⟩ he
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.mul_mem_mul ht he))
  have square : RingHom.ker q ^ 2 = ⊥ := by
    rw [sq, eq_bot_iff, Ideal.mul_le]
    rintro ⟨t⟩ (ht : ϖ t = 0)
    exact kills (by simp [ht])
  -- The `x j` satisfy the equations `h` modulo `I`, so they make `T / I` an algebra over `R`.
  have root (r) : p (g r) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left Ideal.mem_span_range_self)
  have equations : Q.ker ≤ RingHom.ker (p.comp (aeval x)) :=
    Q.span_range_relation_eq_ker ▸ Ideal.span_le.2 (Set.range_subset_iff.2 root)
  obtain ⟨a, value⟩ : ∃ a : R →ₐ[k] T ⧸ I, ∀ s, a (aeval Q.val s) = p (aeval x s) :=
    ⟨_, AlgHom.liftOfSurjective_apply _ Q.aeval_val_surjective _
      (Q.ker_eq_ker_aeval_val ▸ equations)⟩
  algebraize [a.toRingHom, ψ.toRingHom]
  let q' : (T ⧸ I) →ₐ[R] L :=
    ⟨q, Q.aeval_val_surjective.forall.2 fun s ↦ (congrArg q (value s)).trans (lifts s)⟩
  -- As `L` is smooth over `R`, the map `q` has a section `σ`. Then `D t = t - σ (q t)` is a
  -- derivation with values in the kernel, and by the chain rule it kills `f`.
  obtain ⟨σ, splits⟩ : ∃ σ : L →ₐ[R] T ⧸ I, q'.comp σ = .id R L :=
    ⟨_, FormallySmooth.comp_liftOfSurjective _ q'
      (Ideal.Quotient.lift_surjective_of_surjective I I_le onto) ⟨2, square⟩⟩
  let D := (derivationOfSectionOfKerSqZero q' square σ splits).restrictScalars k
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  calc p f = p f - σ (ϖ f) := by rw [zero, map_zero, sub_zero]
    _ = ∑ i, p (partials k u i f) * D (p (u i)) := by
      simpa using! congrArg Subtype.val (hu.apply_algHom p D f)
    _ = 0 := Finset.sum_eq_zero fun i _ ↦ kills (critical i) _ (D _).2

/-- Let `f₀, …, fₘ` generate the ideal `J`, and let `𝔪` be a prime ideal. If the `f l` lie in
`(g) + 𝔪 J` for at most `m` members `g r` of `J`, then they satisfy a relation in which some
coefficient lies outside `𝔪`. -/
theorem exists_relation_of_card_le (𝔪 : Ideal T) [𝔪.IsPrime] {f : Fin (m + 1) → T} {J : Ideal T}
    (hJ : J = Ideal.span (.range f)) {μ : Type*} [Fintype μ] {g : μ → T} (mem : ∀ r, g r ∈ J)
    (fewer : Fintype.card μ ≤ m) (span : ∀ l, f l ∈ Ideal.span (.range g) ⊔ 𝔪 * J) :
    ∃ (c : _ → T) (j : _), c j ∉ 𝔪 ∧ ∑ l, c l * f l = 0 := by
  -- Write `f l = ∑ a l r * g r + e l`. Modulo `𝔪` the `a l` are `m + 1` vectors in rank at most
  -- `m`, so they are dependent. The same combination of the `f l` lies in `𝔪 J`.
  simp only [Submodule.mem_sup, Ideal.mem_span_range_iff_exists_fun, exists_exists_eq_and] at span
  choose a e small eq using span
  have dependent : ¬LinearIndependent (T ⧸ 𝔪) fun l r ↦ Ideal.Quotient.mk 𝔪 (a l r) :=
    mt (·.fintype_card_le_finrank) (by simpa [Nat.lt_succ_iff])
  obtain ⟨v, vanish, j, hj⟩ : ∃ v : _ → T, (∀ r, ∑ l, v l * a l r ∈ 𝔪) ∧ ∃ j, v j ∉ 𝔪 := by
    -- Lift the coefficients of a dependence from `T / 𝔪` to `T`.
    simpa [Ideal.Quotient.mk_surjective.comp_left.exists, funext_iff,
      ← Ideal.Quotient.eq_zero_iff_mem] using Fintype.not_linearIndependent_iff.1 dependent
  have error : ∑ l, v l * f l ∈ 𝔪 * J := by
    have regroup : ∑ l, v l * f l = ∑ r, (∑ l, v l * a l r) * g r + ∑ l, v l * e l := by
      simp [← eq, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc,
        Finset.sum_comm (γ := μ)]
    rw [regroup]
    exact add_mem (sum_mem fun r _ ↦ Ideal.mul_mem_mul (vanish r) (mem r))
      (sum_mem fun l _ ↦ Ideal.mul_mem_left _ _ (small l))
  -- Absorb the error in the coefficients: correct them by members `d l` of `𝔪`.
  subst hJ
  obtain ⟨d, small : ∀ l, d l ∈ 𝔪, hd⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum ..).1 error
  refine ⟨v - d, j, mt (𝔪.sub_mem_iff_left (small j)).1 hj, ?_⟩
  simpa [d.sum_fintype, sub_mul, sub_eq_zero] using hd.symm

end Field

/-! ### Equations of a flat family -/

section Flat

variable [Module.Flat A B] (P : CoordinatePresentation A B n (m + 1))
include P

open _root_.TensorProduct in
/-- **Relations lift from the fibre.** Let `B = S/(f)` be flat over `A`, and let `T` be flat over
the fibre `k ⊗[A] S`. If the `f l` satisfy in `T` a relation whose `j`-th coefficient lies
outside the ideal `𝔪`, then they satisfy such a relation in `S`. -/
theorem exists_sum_mul_eq_zero {T : Type} [CommRing T] [Algebra k T]
    {χ : k ⊗[A] P.Ring →ₐ[k] T} (flat : χ.toRingHom.Flat) {𝔪 : Ideal T} {c : _ → T} {j}
    (ne : c j ∉ 𝔪) (zero : ∑ l, c l * χ (1 ⊗ₜ P.relation l) = 0) :
    ∃ s : _ → P.Ring, χ (1 ⊗ₜ s j) ∉ 𝔪 ∧ ∑ l, s l * P.relation l = 0 := by
  -- As `B` is flat, the base change of `I = (f)` to the fibre `F` embeds in `F`.
  let F := k ⊗[A] P.Ring
  let := rightAlgebra (R := A) (A := k) (B := P.Ring)
  algebraize [χ.toRingHom, P.π.toRingHom, χ.toRingHom.comp (algebraMap P.Ring F)]
  let I := RingHom.ker (algebraMap P.Ring B)
  let e := (kerTensorProductMapIdToAlgHomEquiv A P.Ring B k P.surjective).symm
  let μ : F ⊗[P.Ring] I →ₗ[F] F := Submodule.subtype _ ∘ₗ e.toLinearMap
  have injective : Function.Injective μ := Subtype.val_injective.comp e.injective
  have factor : μ = AlgebraTensorModule.rid P.Ring F F ∘ₗ I.subtype.baseChange F := by
    ext z
    exact (congrArg (1 ⊗ₜ ·) (one_mul _)).trans (mul_one _).symm
  have fibre : Function.Injective (I.subtype.baseChange F) := by simpa [factor] using injective
  -- As `T` is flat over `F`, the base change of `I` to `T` embeds in `T`.
  have twice : Function.Injective ((I.subtype.baseChange F).baseChange T) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ fibre
  have embeds : Function.Injective (I.subtype.baseChange T) := by
    simpa [LinearMap.baseChange_baseChange] using twice
  -- So the relation is a combination of relations `s · t` in `S`. Some `s j t` is not in `𝔪`.
  rw [show I = Submodule.span P.Ring (.range P.relation) from P.ker_eq] at embeds
  have vanishes : ∑ l, P.relation l ⊗ₜ[P.Ring] c l = 0 :=
    (TensorProduct.lid ..).injective (by simpa [Algebra.smul_def, mul_comm] using! zero)
  obtain ⟨_, s, z, c_eq : ∀ l, c l = ∑ t, χ (1 ⊗ₜ s l t) * z t, relation⟩ :=
    vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective _
      ((LinearMap.lTensor_inj_iff_rTensor_inj ..).1 embeds) vanishes
  obtain ⟨t, s_ne⟩ : ∃ t, χ (1 ⊗ₜ s j t) ∉ 𝔪 := by
    contrapose! ne
    exact c_eq j ▸ sum_mem fun t _ ↦ 𝔪.mul_mem_right _ (ne t)
  exact ⟨(s · t), s_ne, relation t⟩

/-- **Dropping an equation.** Let `B` be flat over `A`, with a presentation by `m + 1` equations.
Let `L` be étale over a fibre `k ⊗[A] B`, and smooth over an algebra `R` with at most `m` equations.
Then `B[1/s]` has a presentation by `m` equations, for some `s` that does not vanish at a given
point `𝔭` of `L`. -/
theorem exists_fewer_equations_of_fibre {φ : k ⊗[A] B →ₐ[k] L} (etale : φ.toRingHom.Etale)
    (𝔭 : Ideal L) [𝔭.IsPrime] {κ μ R : Type} [Fintype μ] [CommRing R] [Algebra k R]
    (Q : Presentation k R κ μ) (fewer : Fintype.card μ ≤ m) {ψ : R →ₐ[k] L}
    (hψ : ψ.toRingHom.Smooth) :
    ∃ s, φ (1 ⊗ₜ s) ∉ 𝔭 ∧ ∃ n, Nonempty (CoordinatePresentation A (Localization.Away s) n m) := by
  -- An equation with a nonzero partial derivative at the point can be solved for a coordinate.
  by_cases! critical : ∃ j i, φ (1 ⊗ₜ P.gradient (P.relation j) i) ∉ 𝔭
  · obtain ⟨j, i, regular⟩ := critical
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
    exact ⟨_, regular, n, P.nonempty_away j i⟩
  -- Otherwise write `L = T/J`. Modulo `𝔪 J` the equations lie in an ideal `(g)` with few
  -- generators.
  obtain ⟨T, _, _, χ, ϖ, hχ, flat, onto, ker_eq, comm⟩ := P.exists_lift etale
  obtain ⟨g, mem, span⟩ := exists_mem_span_sup_mul_of_critical hχ onto Q hψ 𝔭
  -- There are more equations than generators. This gives a relation, which lifts.
  obtain ⟨c, j, ne, relation : ∑ l, c l * χ (P.relation l) = 0⟩ :=
    exists_relation_of_card_le (𝔭.comap ϖ) ker_eq mem fewer fun l ↦ span _ (by simp [comm])
      (by simpa [P.etale.partials_algHom hχ, comm] using critical l)
  obtain ⟨s, hs, zero⟩ := exists_sum_mul_eq_zero P flat ne (by simpa using relation)
  exact ⟨P.π (s j), by simpa [comm] using hs, n, P.nonempty_away_of_sum_eq_zero zero j⟩

/-- **Deformation of a smooth point.** Let `B` be flat and given by `m + 1` equations. Near a smooth
point `q` of a fibre, `m` equations are enough. -/
theorem exists_presentation_of_isSmoothAt [FinitePresentation A B] (q : Ideal (k ⊗[A] B))
    [q.IsPrime] [IsSmoothAt k q] :
    ∃ s : B, 1 ⊗ₜ s ∉ q ∧ ∃ n, Nonempty (CoordinatePresentation A (Localization.Away s) n m) := by
  -- The point `q` comes from a point `𝔭` of an open neighbourhood `L` that is smooth over `k`,
  -- which needs no equation.
  obtain ⟨r, hr, smooth⟩ := IsSmoothAt.exists_notMem_smooth k q
  let L := Localization.Away r
  let φ := IsScalarTower.toAlgHom k (k ⊗[A] B) L
  obtain ⟨𝔭, h𝔭⟩ := (PrimeSpectrum.localization_away_comap_range L r).ge
    (show ⟨q, ‹_›⟩ ∈ PrimeSpectrum.basicOpen r from hr)
  obtain rfl : 𝔭.asIdeal.comap φ = q := congr(($h𝔭).asIdeal)
  exact exists_fewer_equations_of_fibre P (φ := φ) (RingHom.etale_algebraMap.2 inferInstance) _
    (.id k) m.zero_le (ψ := ofId k L) (RingHom.smooth_algebraMap.2 smooth)

/-- **Deformation of a node.** Let `B` be flat and given by `m + 1 ≥ 2` equations. Near a node `q`
of a fibre, `m` equations are enough. -/
theorem IsNodeAt.exists_presentation {q : Ideal (k ⊗[A] B)} (h : IsNodeAt q (0 : k))
    (one_le : 1 ≤ m) :
    ∃ s : B, 1 ⊗ₜ s ∉ q ∧ ∃ n, Nonempty (CoordinatePresentation A (Localization.Away s) n m) := by
  -- A neighbourhood of the node is étale over the standard node `x y = 0`.
  obtain ⟨N⟩ := h
  obtain ⟨-, smooth : N.fromNode.toRingHom.Smooth⟩ :=
    (RingHom.etale_iff_formallyUnramified_and_smooth _).1 N.etale_fromNode
  -- The standard node has two generators and one equation.
  let Q : Presentation k (NodeRing (0 : k)) (Fin 2) (Fin 1) :=
    { toGenerators := .naive
      relation := ![X 0 * X 1]
      span_range_relation_eq_ker := by rw [Generators.ker_naive]; simp }
  rw [← N.comap_prime]
  exact exists_fewer_equations_of_fibre P N.etale_fromCurve N.prime.asIdeal Q one_le smooth

end Flat

/-- Let `B` be a hypersurface: `P` presents it by one equation `g = 0` in a space with étale
coordinates. Let `q` be a node `x y = 0` of a fibre. Then for some `s` that does not vanish at `q`,
the ring `B[1/s]` is a nodal curve, with a dualising derivation `δ`. -/
theorem IsNodeAt.exists_away_isNodal {q : Ideal (k ⊗[A] B)} (h : IsNodeAt q (0 : k))
    (P : CoordinatePresentation A B n 1) :
    ∃ s : B, 1 ⊗ₜ s ∉ q ∧ ∃ δ : Derivation A (Localization.Away s) _, IsNodal δ := by
  -- A neighbourhood of the node is a hypersurface `T/(g)`. It is nodal, and singular at the marked
  -- point. So `2 ≤ n ≤ 1 + 1`, and the Hessian of `g` does not vanish.
  set g := P.relation 0
  obtain ⟨N⟩ := h
  obtain ⟨T, _, _, χ, ϖ, hχ, -, onto, ker_eq, comm⟩ := P.exists_lift N.etale_fromCurve
  obtain ⟨δ, hδ : IsNodal δ, ideal_eq⟩ := NodeRing.exists_isNodal N.etale_fromNode
  have singular : singularIdeal δ ≤ N.prime.asIdeal :=
    ideal_eq.trans_le (Ideal.span_le.2 (Set.range_subset_iff.2 N.coord_mem))
  let Q : CoordinatePresentation k _ n 1 := ⟨T, _, hχ, ϖ, onto, _, ker_eq⟩
  have := N.prime.nontrivial
  obtain rfl : n = 2 :=
    (hδ.le_succ Q).antisymm (hδ.isDualising.two_le_of_singular singular Q)
  have hessian : 1 ⊗ₜ P.hessian ∉ q := by
    have above : ϖ (Algebra.hessian k (χ ∘ P.coord) (χ g)) ∉ N.prime.asIdeal :=
      (hδ.hessian_notMem singular Q).2
    rwa [P.etale.hessian_algHom hχ, comm, ← Ideal.mem_comap, N.comap_prime] at above
  -- Where it is invertible, it generates the unit ideal, so the plane curve is nodal.
  let φ := IsScalarTower.toAlgHom A B (Localization.Away P.hessian)
  obtain ⟨γ, inverse⟩ : ∃ γ, γ * φ P.hessian = 1 :=
    (IsLocalization.Away.algebraMap_isUnit P.hessian).exists_left_inv
  obtain ⟨δ', hδ' : IsNodal δ', -⟩ := exists_isNodal_plane P (φ := φ)
    (RingHom.etale_algebraMap.2 inferInstance) (fun _ ↦ rfl) (α := 0) (β := 0) (γ := γ)
    (by simpa using inverse)
  exact ⟨P.hessian, hessian, δ', hδ'⟩

end Curve
