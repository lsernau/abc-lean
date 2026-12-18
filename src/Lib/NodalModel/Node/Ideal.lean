import Lib.CommAlg.Generators
import Lib.CommAlg.Smooth.Normal
import Lib.NodalModel.Node.Morse
import Lib.Valuation.Extension.Basic
import Lib.Valuation.Place.Chevalley

/-!
# The singular ideal at a node

This file relates the parameter of a node to the singular locus of the curve. Let `B` be an affine
complete intersection curve over a ring `A`, with dualising (Jacobian) derivation `δ`. The values of
`δ` generate the singular ideal, and the curve is nodal if the singular locus is unramified over
`A`. A node with parameter `b` is a prime `q` at which the curve is étale locally `x y = b` at the
origin.

Near a node the singular ideal is `(x, y)`. By Hensel's lemma a node lifts to points with
`x = y = ±√b` in a valuation ring. So a node of a nodal curve has lifts at which `√b` divides the
singular ideal (`IsNodeAt.exists_two_lifts_singular_mod_sqrt`). Hence `b` divides each other
parameter there, and over a Dedekind domain the exponent of a parameter `π ^ m`, with `π` a
uniformiser, is unique (`IsNodeAt.exponent_le`). The curve `x y = 0` is reduced, so the fibres are
reduced (`IsNodal.isReduced`). Hence, on an integral nodal curve with smooth generic fibre over a
Dedekind domain, a rational function that is regular off the nodes is regular
(`IsNodal.mem_of_le_radical`). These results are used in `Lib.NodalModel.Fibre`, `Deformation` and
`Scheme`.

Reference: The Stacks project, Semistable Reduction, Lemma 55.14.2; Algebraic Curves §53.20.
-/

open Algebra TensorProduct
open FunctionField (jacobian_fin_two partials_X)

noncomputable section

namespace Curve

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {q : Ideal B} {b : A}
  {δ : Derivation A B B}

/-- **Hensel's lemma.** Let `f : P → B` be étale, and let `W` be a valuation ring of an
algebraically closed field, with a local map `π : W → k`. A `k`-point `x` of `B` above the reduction
of a `W`-point `g` of `P` lifts to exactly one `W`-point of `B` above `g`. -/
theorem _root_.AlgHom.existsUnique_lift_of_etale {P Ω k : Type} [CommRing P] [Field Ω]
    [IsAlgClosed Ω] [Field k]
    {W : ValuationSubring Ω} [Algebra A P] [Algebra A W] [Algebra A k] {f : P →ₐ[A] B}
    (etale : f.toRingHom.Etale) {π : W →ₐ[A] k} [IsLocalHom π.toRingHom] {g : P →ₐ[A] W}
    {x : B →ₐ[A] k} (comm : x.comp f = π.comp g) :
      ∃! y : B →ₐ[A] W, y.comp f = g ∧ π.comp y = x := by
  algebraize [f.toRingHom, g.toRingHom, π.toRingHom, π.toRingHom.comp g.toRingHom]
  refine existsUnique_of_exists_of_unique ?_ fun y y' ⟨above, lifts⟩ ⟨above', lifts'⟩ ↦ ?unique
  case unique =>
    -- The two lifts are maps over `P` that agree in `k`, and `B` is unramified over `P`.
    have eq : (⟨y, AlgHom.congr_fun above⟩ : B →ₐ[P] W) = ⟨y', AlgHom.congr_fun above'⟩ :=
      FormallyUnramified.algHom_ext_of_isLocalRing fun s unit ↦ (unit.map π).ne_zero
        ((RingHom.sub_mem_ker_iff π).2 congr($(lifts.trans lifts'.symm) s))
    exact AlgHom.ext fun s ↦ congr($eq s)
  -- Near the point, `B` is obtained by adjoining a root of a monic polynomial `Q.f` and inverting
  -- the value of `Q.g`.
  obtain ⟨t, ht : x t ≠ 0, ⟨⟨Q⟩⟩⟩ := IsEtaleAt.exists_isStandardEtale (R := P) (RingHom.ker x)
  let x' : Localization.Away t →ₐ[P] k :=
    IsLocalization.Away.liftAlgHom t (f := ⟨x, AlgHom.congr_fun comm⟩) ht.isUnit
  obtain ⟨root, unit⟩ : Q.HasMap (x' Q.x) := Q.hasMap.map x'
  -- The polynomial splits over `W`, so one of its roots `w` reduces to the given root.
  obtain ⟨w, hw, reduces : algebraMap W k w = x' Q.x⟩ := W.exists_isRoot_map_eq
    (Q.monic_f.map (algebraMap P W)) _ ((Polynomial.eval₂_map ..).trans root)
  -- The root `w` gives a `W`-point `y` of the open set, which reduces to `x`.
  rw [← reduces, Polynomial.aeval_algebraMap_apply] at unit
  have lift : Q.HasMap w := ⟨(Polynomial.eval_map ..).symm.trans hw, .of_map π.toRingHom _ unit⟩
  let y := (Q.lift w lift).comp Q.equivRing.toAlgHom
  have above : (IsScalarTower.toAlgHom P W k).comp y = x' := Q.hom_ext (by simpa [y])
  let y' := y.comp (IsScalarTower.toAlgHom P B _)
  have lifts (s : B) : π (y' s) = x s :=
    congr($above (algebraMap B _ s)).trans (IsLocalization.lift_eq ..)
  exact ⟨y'.restrictScalars A, AlgHom.ext y'.commutes, AlgHom.ext lifts⟩

variable (A) in
/-- Let the domain `A` map to an algebraically closed field `k`. This map extends to a local map `π`
on a valuation ring `T ⊇ A` of the algebraic closure of the fraction field. -/
theorem exists_valuationSubring_isLocalHom [IsDomain A] (k : Type) [Field k] [IsAlgClosed k]
    [Algebra A k] : ∃ (T : ValuationSubring (AlgebraicClosure (FractionRing A))) (_ : Algebra A T)
      (π : T →ₐ[A] k), FaithfulSMul A T ∧ IsLocalHom π.toRingHom := by
  let Ω := AlgebraicClosure (FractionRing A)
  have : FaithfulSMul A Ω := .trans A (FractionRing A) Ω
  obtain ⟨T, ψ, π, isLocalHom, restricts, value⟩ :=
    (algebraMap A Ω).exists_valuationSubring_comp_eq (algebraMap A k) (by simp +contextual)
  have injective : Function.Injective ψ :=
    fun a a' eq ↦ FaithfulSMul.algebraMap_injective A Ω (by simp [← restricts, eq])
  let := ψ.toAlgebra
  exact ⟨T, _, ⟨π, RingHom.congr_fun value⟩,
    (faithfulSMul_iff_algebraMap_injective ..).2 injective, isLocalHom⟩

/-! ### Geometric singular points -/

/-- A nodal curve has finitely many singular points with values in a given field. -/
theorem IsNodal.finite_singular (hδ : IsNodal δ) (K : Type) [Field K] [Algebra A K] :
    {ρ : B →ₐ[A] K | singularIdeal δ ≤ RingHom.ker ρ}.Finite := by
  have := hδ.isDualising.finitePresentation
  have := hδ.unramified
  have := FormallyUnramified.finite_algHom A (B ⧸ singularIdeal δ) K
  refine (Set.finite_range fun σ : B ⧸ singularIdeal δ →ₐ[A] K ↦
    σ.comp (Ideal.Quotient.mkₐ A _)).subset fun ρ hρ ↦ ?_
  exact ⟨Ideal.Quotient.liftₐ _ ρ hρ, rfl⟩

/-! ### The curve `x y = b` and neighbourhoods of a node -/

namespace NodeRing

variable {Z : Type*} [CommRing Z] [Algebra A Z]

/-- A point of the curve `x y = b` is determined by its two coordinates. -/
theorem algHom_ext_iff {f g : NodeRing b →ₐ[A] Z} : f = g ↔ ∀ j, f (coord b j) = g (coord b j) :=
  ⟨by simp_all, fun eq ↦ Ideal.Quotient.algHom_ext A (MvPolynomial.algHom_ext eq)⟩

/-- If `c² = b`, the curve `x y = b` passes through `(c, c)`. -/
theorem exists_algHom_coord_eq {c : Z} (hc : c * c = algebraMap A Z b) :
    ∃ ρ : NodeRing b →ₐ[A] Z, ∀ j, ρ (coord b j) = c :=
  ⟨Ideal.Quotient.liftₐ _ (MvPolynomial.aeval fun _ ↦ c)
    ((RingHom.ker _).span_singleton_le_iff_mem.2 (by simp [hc])), MvPolynomial.aeval_X _⟩

/-- A curve that is étale over `x y = b` is a nodal curve with the singular ideal `(x, y)`. -/
theorem exists_isNodal {ψ : NodeRing b →ₐ[A] B} (etale : ψ.toRingHom.Etale) :
    ∃ δ : Derivation A B B, IsNodal δ ∧ singularIdeal δ = .span (.range (ψ ∘ coord b)) := by
  -- The plane curve `x y = b` has the Hessian `-1`, and its gradient `(y, x)` lists the coordinates
  -- in reverse order.
  let P : CoordinatePresentation A (NodeRing b) 2 1 :=
    { Ring := .of A (MvPolynomial (Fin 2) A)
      coord := .X
      etale := isEtaleCoordinates_X
      π := Ideal.Quotient.mkₐ A _
      surjective := Ideal.Quotient.mkₐ_surjective A _
      relation _ := .X 0 * .X 1 - .C b
      ker_eq := Ideal.mk_ker.trans (by simp) }
  have gradient_eq : ∀ i, ψ (P.gradient (P.relation 0) i) = ψ (coord b i.rev) := by
    simp [P, CoordinatePresentation.gradient, partials_X]
  have hessian_eq : P.hessian = -1 := by
    simp [P, CoordinatePresentation.hessian, hessian, partials_X, jacobian_fin_two]
  obtain ⟨δ, hδ, -, ideal_eq⟩ := exists_isNodal_plane P etale (z := (ψ ∘ coord b) ∘ Fin.rev)
    gradient_eq 0 0 (-1) (by simp [hessian_eq])
  exact ⟨δ, hδ, by rwa [Fin.rev_surjective.range_comp] at ideal_eq⟩

end NodeRing

namespace NodeNeighbourhood

variable (N : NodeNeighbourhood q b)

/-- The coordinates `x` and `y` of the standard node, pulled back to the neighbourhood. -/
abbrev coord (j : Fin 2) : N.Ring := N.fromNode (NodeRing.coord b j)

/-- The equation `x y = b` holds on the neighbourhood. -/
theorem coord_mul_coord : N.coord 0 * N.coord 1 = algebraMap A N.Ring b := by
  rw [← map_mul, ← N.fromNode.commutes]
  exact congrArg N.fromNode (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _))

/-- **Near a node the singular ideal is `(x, y)`.** On the neighbourhood, the singular ideal of a
nodal curve (the values of its derivation `δ`) generates the ideal of the coordinates. -/
theorem map_singularIdeal (hδ : IsNodal δ) :
    (singularIdeal δ).map N.fromCurve = .span (.range N.coord) := by
  -- The derivations that come from the curve and from `x y = b` have the same singular ideal.
  obtain ⟨_, curve, from_curve, -⟩ :=
    hδ.isDualising.exists_extension (N.etale_fromCurve.liftEquiv A)
  obtain ⟨_, node, from_node⟩ := NodeRing.exists_isNodal N.etale_fromNode
  rwa [← from_curve, curve.singularIdeal_eq node.isDualising]

/-- A geometric point `ρ` of the curve at a node extends to a geometric point of the neighbourhood
at which `x` and `y` vanish. -/
theorem exists_algHom {k : Type} [Field k] [IsAlgClosed k] [Algebra A k] {ρ : B →ₐ[A] k}
    (N : NodeNeighbourhood (RingHom.ker ρ) b) :
    ∃ τ : N.Ring →ₐ[A] k, (∀ z, τ (N.fromCurve z) = ρ z) ∧ ∀ j, τ (N.coord j) = 0 := by
  -- The residue field of the node embeds in `k`.
  have etale := N.etale_fromCurve
  algebraize [N.fromCurve.toRingHom, ρ.toRingHom]
  let p := N.prime.asIdeal.under B
  obtain ⟨ι⟩ : Nonempty (p.ResidueField →ₐ[B] k) := p.nonempty_algHom_of_ker_eq N.comap_prime.symm
  algebraize [ι.toRingHom]
  -- The residue field of the marked point is finite over it, since the neighbourhood is unramified
  -- over the curve. So it embeds in `k` too.
  let := Localization.AtPrime.algebraOfLiesOver p N.prime.asIdeal
  let σ : N.prime.asIdeal.ResidueField →ₐ[p.ResidueField] k := IsAlgClosed.lift
  let τ := (σ.restrictScalars B).comp (IsScalarTower.toAlgHom B N.Ring _)
  exact ⟨τ.restrictScalars A, τ.commutes, by simpa [τ] using N.coord_mem⟩

end NodeNeighbourhood

/-! ### The parameter of a node -/

namespace IsNodeAt

/-- The parameter of a node lies in the prime of `A` under the node. -/
theorem mem_under (h : IsNodeAt q b) : b ∈ q.under A := by
  obtain ⟨N⟩ := h
  have mem : N.coord 0 * N.coord 1 ∈ N.prime.asIdeal := Ideal.mul_mem_left _ _ (N.coord_mem 1)
  exact N.comap_prime.le (by simpa [N.coord_mul_coord] using mem)

/-- A node lies in the singular locus. -/
theorem singularIdeal_le (h : IsNodeAt q b) (hδ : IsNodal δ) : singularIdeal δ ≤ q := by
  obtain ⟨N⟩ := h
  rw [← N.comap_prime, ← Ideal.map_le_iff_le_comap, N.map_singularIdeal hδ]
  exact Ideal.span_le.2 (Set.range_subset_iff.2 N.coord_mem)

open MvPolynomial in
/-- The local ring of a curve over a field at a node `x y = 0` is reduced. -/
theorem isReduced {k : Type} [Field k] [Algebra k B] [q.IsPrime] (h : IsNodeAt q (0 : k)) :
    IsReduced (Localization.AtPrime q) := by
  -- The curve `x y = 0` is reduced, so its étale neighbourhood `N` is reduced too.
  obtain ⟨N⟩ := h
  have squarefree : Squarefree (X 0 * X 1 - C 0 : MvPolynomial (Fin 2) k) := by
    simp [squarefree_mul_iff, prime_X.squarefree, prime_X.irreducible.isRelPrime_iff_not_dvd]
  have : IsReduced (NodeRing (0 : k)) := (Ideal.isRadical_iff_quotient_reduced _).1
    (isRadical_iff_span_singleton.1 squarefree.isRadical)
  have : IsReduced N.Ring := N.etale_fromNode.isReduced (minimalPrimes.finite_of_isNoetherianRing _)
  -- The local ring of `N` is faithfully flat over the local ring at `q`, so contains it.
  have etale := N.etale_fromCurve
  algebraize [N.fromCurve.toRingHom]
  have : N.prime.asIdeal.LiesOver q := ⟨N.comap_prime.symm⟩
  let := Localization.AtPrime.algebraOfLiesOver q N.prime.asIdeal
  exact isReduced_of_injective _
    (FaithfulSMul.algebraMap_injective _ (Localization.AtPrime N.prime.asIdeal))

section Lifts

variable {Ω k : Type} [Field Ω] [IsAlgClosed Ω] {T : ValuationSubring Ω} [Field k] [IsAlgClosed k]
  [Algebra A T] [Algebra A k] {ρ : B →ₐ[A] k} (h : IsNodeAt (RingHom.ker ρ) b) (hδ : IsNodal δ)
  (π : T →ₐ[A] k) [IsLocalHom π.toRingHom]
include h hδ π

/-- **A node lifts to two nearby points.** Let a nodal curve be étale locally `x y = b` at the
`k`-point `ρ`, with `k` algebraically closed. Let `T` be a valuation ring of an algebraically closed
field, with a local map `π : T → k`. There are a root `γ² = b` in `T` and two `T`-points `χ true`
and `χ false`, possibly equal, used to evaluate forms near the node; the proof takes `x = y = ±γ`.
They (1) reduce to `ρ` and (2) are singular modulo `γ`: there `γ` divides all elements of the
singular ideal. (3) The sum of the two values of a function is fixed by inertia, that is, by the
`A`-endomorphisms of `T` trivial on `k`. -/
theorem exists_two_lifts_singular_mod_sqrt :
    ∃ (γ : T) (χ : Bool → B →ₐ[A] T), γ * γ = algebraMap A T b ∧ (∀ j z, π (χ j z) = ρ z) ∧
      (∀ j, ∀ t ∈ singularIdeal δ, γ ∣ χ j t) ∧
        ∀ σ : T →ₐ[A] T, π.comp σ = π → ∀ z, σ (χ true z + χ false z) = χ true z + χ false z := by
  obtain ⟨γ, hγ⟩ : ∃ γ : T, γ * γ = algebraMap A T b := by
    have splits := T.splits_of_monic (Polynomial.monic_X_pow_sub_C (algebraMap A T b) two_ne_zero)
    simpa [← sq, sub_eq_zero] using
      splits.exists_eval_eq_zero (by simp [Polynomial.degree_X_pow_sub_C])
  have small {c : T} (hc : c * c = algebraMap A T b) : π c = 0 :=
    mul_self_eq_zero.1 (by simpa [← map_mul, hc] using h.mem_under)
  -- Extend the point to a point `τ` of the neighbourhood. It lies above the origin of `x y = b`,
  -- which is the reduction of each point `o = (c, c)`. By Hensel's lemma `τ` has exactly one lift
  -- above `o`.
  obtain ⟨N⟩ := h
  obtain ⟨τ, extends_ρ, origin⟩ := N.exists_algHom
  have lift (c : T) (hc : c * c = algebraMap A T b) :
      ∃! y : N.Ring →ₐ[A] T, (∀ i, y (N.coord i) = c) ∧ π.comp y = τ := by
    obtain ⟨o, o_coord⟩ := NodeRing.exists_algHom_coord_eq hc
    have reduces : τ.comp N.fromNode = π.comp o := by
      simp [NodeRing.algHom_ext_iff, origin, o_coord, small hc]
    -- To lie above `o` is to have both coordinates equal to `c`.
    simpa only [NodeRing.algHom_ext_iff, o_coord] using!
      AlgHom.existsUnique_lift_of_etale N.etale_fromNode reduces
  choose y spec unique using fun j ↦ lift (cond j γ (-γ)) (by cases j <;> simpa)
  obtain ⟨coord, lifts⟩ := forall_and.1 spec
  refine ⟨γ, fun j ↦ (y j).comp N.fromCurve, hγ, fun j z ↦ congr($(lifts j) _).trans (extends_ρ z),
    fun j ↦ ?singular, fun σ hσ z ↦ ?permutes⟩
  case singular =>
    -- The singular ideal is `(x, y)`, and both coordinates are `±γ`.
    have le : (singularIdeal δ).map N.fromCurve ≤ (Ideal.span {γ}).comap (y j) := by
      cases j <;> simp [N.map_singularIdeal hδ, Ideal.span_le, Set.range_subset_iff, coord]
    exact fun t ht ↦ Ideal.mem_span_singleton.1 (le (Ideal.mem_map_of_mem _ ht))
  case permutes =>
    -- As `σ γ = ±γ`, the image of a lift lies above one of the two points, so it is the lift there.
    have image (j j') (eq : σ (cond j γ (-γ)) = cond j' γ (-γ)) : ∀ t, σ (y j t) = y j' t :=
      AlgHom.congr_fun <| unique j' (σ.comp (y j))
        ⟨by simpa [coord] using eq, by rw [← AlgHom.comp_assoc, hσ, lifts]⟩
    obtain fixes | swaps : σ γ = γ ∨ σ γ = -γ :=
      mul_self_eq_mul_self_iff.1 (by rw [← map_mul, hγ, σ.commutes])
    · simp [image true true fixes, image false false (by simpa)]
    · simp [image true false swaps, image false true (by simp [swaps]), add_comm]

/-- In the same setting, if the nodal curve is étale locally `x y = b` and also `x y = b'` at the
point `ρ`, then `b` divides `b'` in the valuation ring `T`. So the parameter of a node is unique up
to a unit of `T`. -/
theorem algebraMap_dvd {b' : A} (h' : IsNodeAt (RingHom.ker ρ) b') :
    algebraMap A T b ∣ algebraMap A T b' := by
  -- By Hensel's lemma the point `x = y = γ` lifts to a point `y` of the second neighbourhood.
  obtain ⟨γ, χ, root, reduces, singular, -⟩ := h.exists_two_lifts_singular_mod_sqrt hδ π
  obtain ⟨N⟩ := h'
  obtain ⟨τ, extends_ρ, -⟩ := N.exists_algHom
  obtain ⟨y, ⟨lifts : y.comp N.fromCurve = χ true, -⟩, -⟩ := AlgHom.existsUnique_lift_of_etale
    N.etale_fromCurve (AlgHom.ext fun z ↦ (extends_ρ z).trans (reduces true z).symm)
  -- There `γ` divides the singular ideal, so both coordinates.
  have le : (singularIdeal δ).map N.fromCurve ≤ (Ideal.span {γ}).comap y :=
    Ideal.map_le_of_le_comap fun t ht ↦ by
      simpa [← lifts, Ideal.mem_span_singleton] using singular true t ht
  have dvd (j) : γ ∣ y (N.coord j) :=
    Ideal.mem_span_singleton.1 (le ((N.map_singularIdeal hδ).ge Ideal.mem_span_range_self))
  calc _ = γ * γ := root.symm
    _ ∣ y (N.coord 0) * y (N.coord 1) := mul_dvd_mul (dvd 0) (dvd 1)
    _ = _ := by rw [← map_mul, N.coord_mul_coord, y.commutes]

end Lifts

variable [q.IsPrime] (hδ : IsNodal δ)
include hδ

/-- If a nodal curve over a domain has a node `x y = 0`, its singular ideal contains no constant but
zero. -/
theorem under_singularIdeal_eq_bot [IsDomain A] (h : IsNodeAt q (0 : A)) :
    (singularIdeal δ).under A = ⊥ := by
  -- The node lifts to a singular point `x = y = 0` with values in a domain `T ⊇ A`.
  obtain ⟨k, _, _, _, ρ, rfl⟩ := q.exists_algHom_ker_eq A
  obtain ⟨T, _, π, _, _⟩ := exists_valuationSubring_isLocalHom A k
  obtain ⟨γ, χ, root, -, singular, -⟩ := h.exists_two_lifts_singular_mod_sqrt hδ π
  obtain rfl : γ = 0 := by simpa using root
  -- There `γ = 0` divides the singular ideal, so a constant `c` in it is zero in `T ⊇ A`.
  refine eq_bot_iff.2 fun c mem ↦ ?_
  have zero : algebraMap A T c = 0 := by simpa using singular true (algebraMap A B c) mem
  simpa using zero

/-- Over a Dedekind domain let `q` be a node of a nodal curve with the parameters `ϖ ^ m` and
`ϖ' ^ m'`, where `ϖ'` is not in the square of the prime `p` under `q`. Then `m ≤ m'`. By symmetry
the thickness of a node is unique. -/
theorem exponent_le [IsDedekindDomain A] {ϖ ϖ' : A} {m m' : ℕ} (h : IsNodeAt q (ϖ ^ m))
    (h' : IsNodeAt q (ϖ' ^ m')) (notMem : ϖ' ∉ q.under A ^ 2) : m ≤ m' := by
  -- Both `ϖ` and `ϖ'` lie in `p`, so `ϖ'` is a uniformiser.
  have hϖ : ϖ ∈ q.under A := Ideal.IsPrime.mem_of_pow_mem inferInstance m h.mem_under
  have mem : ϖ' ∈ q.under A := Ideal.IsPrime.mem_of_pow_mem inferInstance m' h'.mem_under
  -- In a valuation ring `T ⊇ A` above `p` it divides `ϖ`, and it is neither zero nor a unit.
  obtain ⟨k, _, _, _, ρ, rfl⟩ := q.exists_algHom_ker_eq A
  obtain ⟨T, _, π, _, _⟩ := exists_valuationSubring_isLocalHom A k
  let ι := algebraMap A T
  have generates : ((RingHom.ker ρ).under A).map ι = Ideal.span {ι ϖ'} :=
    Ideal.map_eq_span_singleton_of_notMem_sq mem notMem ι
      fun r off ↦ .of_map π.toRingHom _ (by simpa [ι] using off)
  have divides : ι ϖ' ∣ ι ϖ := Ideal.mem_span_singleton.1 (generates.le (Ideal.mem_map_of_mem ι hϖ))
  have nonunit : ¬IsUnit (ι ϖ') := fun unit ↦ (unit.map π).ne_zero (by simpa [ι] using mem)
  have ne : ι ϖ' ≠ 0 := fun zero ↦ notMem (by simp_all [ι])
  rw [← pow_dvd_pow_iff ne nonunit]
  calc ι ϖ' ^ m ∣ ι ϖ ^ m := pow_dvd_pow_of_dvd divides m
    _ ∣ ι ϖ' ^ m' := by simpa using h.algebraMap_dvd hδ π h'

end IsNodeAt

/-! ### The fibres of a nodal curve -/

section Fibre

variable (hδ : IsNodal δ) (k : Type) [Field k] [Algebra A k]
include hδ

/-- Each point of a fibre of a nodal curve is smooth or is a node with parameter `0`. -/
theorem IsNodal.isSmoothAt_or_isNodeAt (Q : PrimeSpectrum (k ⊗[A] B)) :
    IsSmoothAt k Q.asIdeal ∨ IsNodeAt Q.asIdeal (0 : k) := by
  obtain ⟨δ', hδ', -⟩ := hδ.baseChange k
  rw [hδ'.isSmoothAt_iff, ← imp_iff_not_or]
  intro singular
  have under_eq : Q.asIdeal.under k = ⊥ := Ideal.eq_bot_of_prime _
  obtain ⟨b, -, node⟩ :=
    hδ'.exists_isNodeAt singular (p := Q.asIdeal.under k) (ϖ := 0) (by simp [under_eq])
  rwa [show b = 0 from under_eq.le node.mem_under] at node

/-- **The fibres of a nodal curve are reduced**: `k ⊗[A] B` is reduced for each field `k` over
`A`. -/
theorem IsNodal.isReduced : IsReduced (k ⊗[A] B) := by
  -- The local rings at smooth points are domains, and those at nodes are reduced.
  have := hδ.isDualising.finitePresentation
  refine isReduced_ofLocalizationMaximal _ fun q _ ↦ ?_
  obtain smooth | node : IsSmoothAt k q ∨ IsNodeAt q (0 : k) :=
    hδ.isSmoothAt_or_isNodeAt k ⟨q, inferInstance⟩
  · have := (FormallySmooth.isDomain_and_isIntegrallyClosed k (Localization.AtPrime q)).1
    infer_instance
  · exact node.isReduced

end Fibre

/-- **The smooth points are dense in the fibres of a nodal curve.** Let the constant `π` in the
maximal ideal `p` divide the products of `z` with all members of the singular ideal. Then `z` is
zero on the fibre over `p`. -/
theorem IsNodal.mem_map_of_forall_mul_eq (hδ : IsNodal δ) {p : Ideal A} [p.IsMaximal] {π : A}
    (hπ : π ∈ p) {z : B} (dvd : ∀ f ∈ singularIdeal δ, ∃ w, z * f = π • w) :
    z ∈ p.map (algebraMap A B) := by
  -- The fibre is reduced, so it is enough that `z` vanishes at each of its points `q`.
  let := Ideal.Quotient.field p
  have := hδ.isReduced (A ⧸ p)
  have radical : (p.map (algebraMap A B)).IsRadical := (Ideal.isRadical_iff_quotient_reduced _).2
    (isReduced_of_injective _ (TensorProduct.quotIdealMapEquivQuotTensor B p).injective)
  rw [← radical.radical, Ideal.radical_eq_sInf, Ideal.mem_sInf]
  intro q ⟨le, prime⟩
  replace hπ : algebraMap A B π ∈ q := le (Ideal.mem_map_of_mem _ hπ)
  -- Some tangent vector `D` at `q` has `D f ≠ 0` for a member `f` of the singular ideal.
  obtain ⟨D, f, hf, ne⟩ := hδ.exists_derivation_apply_ne_zero q
  obtain ⟨w, eq⟩ := dvd f hf
  have mem : z * f ∈ q := by simpa [eq, Algebra.smul_def] using q.mul_mem_right w hπ
  -- If `f` vanishes at `q`, then `z D f = D (z f) = π D w = 0` there.
  refine (prime.mem_or_mem mem).elim id fun mem ↦ ?_
  have leibniz : z • D f + f • D z = algebraMap A B π • D w := by simp [← D.leibniz, eq]
  simpa [Algebra.smul_def (R := B), q.algebraMap_residueField_eq_zero.2 mem,
    q.algebraMap_residueField_eq_zero.2 hπ, ne] using leibniz

/-- A nonzero ideal `p` of a Dedekind domain can be cancelled: if `p g ⊆ p N` for a submodule `N` of
a module without torsion, then `g ∈ N`. -/
theorem _root_.Submodule.mem_of_forall_smul_mem_smul {R M : Type*} [CommRing R] [IsDedekindDomain R]
    [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M] (N : Submodule R M) {p : Ideal R}
    (ne : p ≠ ⊥) {g : M} (le : ∀ π ∈ p, π • g ∈ p • N) : g ∈ N := by
  -- Let `p I = (a)` with `a ≠ 0`. Then `a g ∈ I p N = a N`.
  obtain ⟨a, ha, a_ne⟩ := p.ne_bot_iff.1 ne
  obtain ⟨I, factors : .span {a} = I * p⟩ := exists_eq_mul_left_of_dvd (p.dvd_span_singleton.2 ha)
  have multiple {c} (hc : c ∈ I * p) : c • g ∈ (I * p) • N := Submodule.mul_induction_on hc
    (fun e he π hπ ↦ by simpa only [mul_smul] using Submodule.smul_mem_smul he (le π hπ))
    (by simp +contextual [add_smul, add_mem])
  obtain ⟨w, hw, eq⟩ : ∃ w ∈ N, a • w = a • g := by
    simpa [← factors, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
      using multiple (factors.le (Ideal.mem_span_singleton_self a))
  rwa [← smul_right_injective M a_ne eq]

/-- **Hartogs' lemma at the nodes.** Let the nodal curve `B` over a Dedekind domain `R` lie in a
field `K`. Let its singular ideal, generated by the values of the dualising derivation `δ`, contain
a nonzero constant, so that the generic fibre is smooth. Let `φ ∈ K` be regular at all smooth
points: the ideal of its denominators has its zeros in the singular locus. Then `φ ∈ B`. -/
theorem IsNodal.mem_of_le_radical {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [FaithfulSMul R K] {B : Subalgebra R K} {δ : Derivation R B B} (hδ : IsNodal δ)
    (generic : (singularIdeal δ).under R ≠ ⊥) {φ : K}
    (smooth : singularIdeal δ ≤ ((1 : Submodule B K).colon {φ}).radical) : φ ∈ B := by
  -- Otherwise a prime `P` that is minimal over this ideal is the ideal of denominators of some `g`.
  have := hδ.isDualising.finitePresentation
  have : IsNoetherianRing B := FiniteType.isNoetherianRing R B
  by_contra off
  obtain ⟨P, minimal⟩ :=
    ((1 : Submodule B K).colon {φ}).nonempty_minimalPrimes (by simpa [Ideal.ne_top_iff_one])
  obtain ⟨g, P_eq⟩ := Submodule.exists_eq_colon_of_mem_minimalPrimes minimal
  have mem_iff {a} : a ∈ P ↔ ∃ w : B, w = a * g := by simp [P_eq, Subalgebra.smul_def]
  -- It is a singular point, so it lies over a prime `p ≠ 0`.
  have prime := minimal.isPrime
  have singular : singularIdeal δ ≤ P := smooth.trans (prime.radical_le_iff.2 minimal.le)
  let p := P.under R
  have ne : p ≠ ⊥ := ne_bot_of_le_ne_bot generic (Ideal.comap_mono singular)
  have := Ideal.IsPrime.isMaximal inferInstance ne
  -- For `π ∈ p` the function `z = π g` is regular, and `π` divides its products with the singular
  -- ideal. So it is zero on the fibre, that is, `p g ⊆ p B`.
  have vanishes (π) (hπ : π ∈ p) : π • g ∈ p • B.toSubmodule := by
    obtain ⟨z, z_eq : z = algebraMap R K π * g⟩ := mem_iff.1 hπ
    have dvd (f) (hf : f ∈ singularIdeal δ) : ∃ w, z * f = π • w := (mem_iff.1 (singular hf)).imp
      fun w eq ↦ Subtype.ext (by simp [eq, z_eq, Algebra.smul_def, mul_assoc, mul_comm g])
    have mem : z ∈ p • (⊤ : Submodule R B) := by simpa using hδ.mem_map_of_forall_mul_eq hπ dvd
    rw [Algebra.smul_def π, ← z_eq]
    exact (Submodule.mem_smul_top_iff p B.toSubmodule z).1 mem
  -- Cancel `p`. So `g` is regular, and `1` is a denominator.
  have regular : g ∈ B := B.toSubmodule.mem_of_forall_smul_mem_smul ne vanishes
  exact prime.one_notMem (mem_iff.2 ⟨⟨g, regular⟩, by simp⟩)

end Curve
