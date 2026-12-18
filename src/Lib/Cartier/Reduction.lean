import Lib.NumberField.Place.ValuationRing
import Lib.Field.LinearDisjointness.FibrePower
import Lib.Elimination.Ideal.Relation
import Lib.Cartier.Degree
import Lib.Cartier.Ultraproduct

/-!
# Reduction of a function field modulo almost all primes

This file reduces a function field `L / k` of characteristic zero modulo primes, so that arguments
in characteristic `p` apply to it. "Almost all primes" refers to a fixed nonprincipal ultrafilter. A
reduction is an almost homomorphism to fields of characteristic `p`: a family of maps, one for each
`p`, that respect any given sum or product for almost all `p`.

Every function field has a reduction (`exists_reduction`): send a transcendence basis to the
variables in separable closures of fields `κ_p(X)`, whose ultraproduct is algebraically closed. A
subspace of finite dimension reduces to the span of the reductions of its generators
(`IsAlmostAlgHom.Reduces`). In étale coordinates `z`, each finite set of functions lies in such a
subspace `H` for which, modulo `p`, a member of `H^(N p)` is a sum of terms `a^p z^α` with `αᵢ < p`
and `a ∈ H^(N + 1)` (`IsAlmostAlgHom.exists_reduces_pow_le_pthExpansions`). So for each `N` the
`a` lie in the span of one finite set (`IsAlmostAlgHom.exists_finite_affineForms_pow_le`).
The later files of `Lib.Cartier` use this to bound the poles of images under the Cartier operator.
If `k` is itself the ultraproduct of the fields modulo `p` (`exists_reductionOfConstants_onto`),
then any subspaces of the spans modulo `p` of a fixed finite set are the reductions of one subspace
(`IsAlmostAlgHom.exists_reduces_of_le_span`).

Reference: Schoutens, The Use of Ultraproducts in Commutative Algebra, 2010, Ch. 4; cf. Deuring,
Reduktion algebraischer Funktionenkörper nach Primdivisoren des Konstantenkörpers, 1942.
-/

open Filter FunctionField IntermediateField Module MvPolynomial Set Ultrafilter.Ultraproduct

namespace Cartier

/-! ### Reduction of the constants -/

/-- A reduction of the field of constants `k` modulo almost all primes: for each prime `p` an
algebraically closed field `κ p` of characteristic `p`, and an embedding of `k` in the ultraproduct
of these fields. It extends the reduction of a rational number modulo the primes that do not divide
its denominator. -/
structure ReductionOfConstants (k : Type) [Field k] where
  /-- The field of constants in characteristic `p`. -/
  κ : Nat.Primes → Type
  [field : ∀ p, Field (κ p)]
  [charP : ∀ p : Nat.Primes, CharP (κ p) p]
  [isAlgClosed : ∀ p, IsAlgClosed (κ p)]
  /-- A constant goes to the class of its reductions. -/
  constHom : k →+* primeUltrafilter.Product κ

attribute [instance] ReductionOfConstants.field ReductionOfConstants.charP
  ReductionOfConstants.isAlgClosed

variable {k L : Type} [Field k] [Field L] [Algebra k L]

variable (k) in
open Cardinal in
/-- Every field of characteristic zero has a reduction modulo almost all primes, to fields that have
no more elements than it has. -/
theorem exists_reductionOfConstants_mk_le [CharZero k] :
    ∃ c : ReductionOfConstants k, ∀ p, #(c.κ p) ≤ #k := by
  -- Take for `κ p` the algebraic closure of a rational function field over `𝔽_p` whose variables
  -- are a transcendence basis of `k` over `ℚ`.
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ k
  let F (p : Nat.Primes) := FractionRing (MvPolynomial s (ZMod p))
  obtain ⟨_, hom, -⟩ := exists_isAlmostAlgHom_apply_eq (Rat.castHom _) hs
    fun p => algebraicIndependent_X_algebraicClosure s (ZMod p)
  refine ⟨{ κ p := AlgebraicClosure (F p), constHom := hom.toUltraproduct }, fun p ↦ ?_⟩
  grw [Algebra.IsAlgebraic.cardinalMk_le_max (F p), FractionRing.cardinalMk, cardinalMk_le_max]
  simp [mk_set_le, natCast_le_aleph0.trans]

variable (k) in
/-- Every field of characteristic zero has a reduction modulo almost all primes. -/
theorem nonempty_reductionOfConstants [CharZero k] : Nonempty (ReductionOfConstants k) :=
  (exists_reductionOfConstants_mk_le k).nonempty

/-- A field that has a reduction modulo almost all primes has characteristic zero. -/
theorem ReductionOfConstants.charZero (c : ReductionOfConstants k) : CharZero k :=
  c.constHom.charZero

/-! ### Reduction of equations and of finite-dimensional spaces -/

namespace IsAlmostAlgHom

open Submodule

variable {ι A : Type} [CommRing A] {B : Nat.Primes → Type} [∀ p, CommRing (B p)] {r : ∀ p, A → B p}

section Scalars

variable {k : Type} [CommRing k] [Algebra k A] {κ : Nat.Primes → Type} [∀ p, CommRing (κ p)]
  [∀ p, Algebra (κ p) (B p)] {ρ : k → primeUltrafilter.Product κ}

/-- Finitely many almost algebra homomorphisms give one to the product rings. -/
theorem pi [Finite ι] {r : ι → ∀ p, A → B p} (h : ∀ i, IsAlmostAlgHom ρ (r i)) :
    IsAlmostAlgHom ρ fun p a i ↦ r i p a where
  map_one := by simpa [funext_iff] using fun i ↦ (h i).map_one
  map_mul a b := by simpa [funext_iff] using fun i ↦ (h i).map_mul a b
  map_add a b := by simpa [funext_iff] using fun i ↦ (h i).map_add a b
  commutes a := by
    obtain ⟨t, ht⟩ := classOf_surjective _ (ρ a)
    simpa [← ht, classOf_eq_iff, funext_iff] using fun i ↦ (h i).commutes a

variable (h : IsAlmostAlgHom ρ r) {V W : Submodule k A} {V' W' : ∀ p, Submodule (κ p) (B p)}

/-- The submodule `V` *reduces to* the submodules `V' p`: it is spanned by a finite set whose
reductions span `V' p` for almost all `p`. Like the reduction of a lattice, this respects products
and inclusions. -/
def Reduces (_ : IsAlmostAlgHom ρ r) (V : Submodule k A) (V' : ∀ p, Submodule (κ p) (B p)) : Prop :=
  ∃ T : Set A, T.Finite ∧ V = span k T ∧ ∀ᶠ p in primeUltrafilter, V' p = span (κ p) (r p '' T)

/-- The span of a finite set reduces to the spans of its reductions. -/
theorem reduces_span {T : Set A} (hT : T.Finite) :
    h.Reduces (span k T) fun p => span (κ p) (r p '' T) :=
  ⟨T, hT, rfl, .of_forall fun _ ↦ rfl⟩

variable {h}

open Pointwise in
/-- If `V` and `W` reduce to the `V' p` and `W' p`, then `V * W`, the span of the products of their
members, reduces to the `V' p * W' p`. -/
theorem Reduces.mul (hV : h.Reduces V V') (hW : h.Reduces W W') :
    h.Reduces (V * W) fun p => V' p * W' p := by
  obtain ⟨S, hS, rfl, red_S⟩ := hV
  obtain ⟨T, hT, rfl, red_T⟩ := hW
  refine ⟨S * T, hS.mul hT, span_mul_span .., ?_⟩
  filter_upwards [red_S, red_T, hS.eventually_all.2 fun a _ ↦ hT.eventually_all.2 fun b _ ↦
    h.map_mul a b] with p red_S red_T mul
  have products : r p '' (S * T) = r p '' S * r p '' T := by
    simpa only [← image2_mul, image_image2, image2_image_left, image2_image_right]
      using image2_congr mul
  rw [red_S, red_T, span_mul_span, products]

theorem Reduces.pow (hV : h.Reduces V V') (n : ℕ) : h.Reduces (V ^ n) fun p => V' p ^ n := by
  induction n with
  | zero =>
    exact ⟨{1}, finite_singleton 1, one_eq_span,
      h.map_one.mono fun p one ↦ by simp [one, one_eq_span]⟩
  | succ n ih => exact ih.mul hV

/-- If `V` reduces to the `V' p`, each of its members reduces into `V' p` for almost all `p`. -/
theorem Reduces.eventually_mem (hV : h.Reduces V V') {a : A} (ha : a ∈ V) :
    ∀ᶠ p in primeUltrafilter, r p a ∈ V' p := by
  obtain ⟨T, -, rfl, red_T⟩ := hV
  induction ha using span_induction with
  | mem a ha => exact red_T.mono fun _ eq ↦ eq.ge (subset_span (mem_image_of_mem _ ha))
  | zero => exact h.map_zero.mono (by simp +contextual)
  | add a b _ _ ha hb =>
    filter_upwards [ha, hb, h.map_add a b] with p ha hb eq using eq ▸ add_mem ha hb
  | smul t a _ ha =>
    filter_upwards [ha, h.map_algebraMap t, h.map_mul (algebraMap k A t) a] with p mem ⟨s, eq⟩ mul
    simpa only [Algebra.smul_def, mul, eq] using (V' p).smul_mem s mem

/-- An inclusion of two submodules holds for their reductions, for almost all `p`. -/
theorem Reduces.le (hV : h.Reduces V V') (hW : h.Reduces W W') (le : V ≤ W) :
    ∀ᶠ p in primeUltrafilter, V' p ≤ W' p := by
  obtain ⟨T, hT, rfl, red_T⟩ := hV
  filter_upwards [red_T, hT.eventually_all.2 fun _ ha ↦ hW.eventually_mem (span_le.1 le ha)]
    with p red_T mem
  exact red_T.trans_le (span_le.2 (image_subset_iff.2 mem))

end Scalars

variable [Algebra k A]

/-- The span of `1` and a finite set reduces to the spans of `1` and the reductions of that set. -/
theorem reduces_affineForms {κ : Nat.Primes → Type} [∀ p, Field (κ p)] [∀ p, Algebra (κ p) (B p)]
    {ρ : k → primeUltrafilter.Product κ} (h : IsAlmostAlgHom ρ r) {T : Set A} (hT : T.Finite) :
    h.Reduces (affineForms k T) fun p => affineForms (κ p) (r p '' T) :=
  ⟨_, hT.insert 1, rfl,
    h.map_one.mono fun p one => by simp only [image_insert_eq, one, affineForms]⟩

variable {c : ReductionOfConstants k} [∀ p, Algebra (c.κ p) (B p)] (h : IsAlmostAlgHom c.constHom r)
include h

/-- If `f p` lies in the span of the reductions of a finite set `T` for almost all `p`, then the
class of `f` lies in the span of the image of `T` over the ultraproduct of the scalars. -/
theorem classOf_mem_span {T : Set A} (hT : T.Finite) {f : ∀ p, B p}
    (hf : ∀ᶠ p in primeUltrafilter, f p ∈ span (c.κ p) (r p '' T)) : primeUltrafilter.classOf f ∈
      span (primeUltrafilter.Product c.κ) (h.toUltraproduct '' T) := by
  -- Take the classes of the coordinates `a` of `f`.
  have := hT.fintype
  simp only [Fintype.mem_span_image_iff_exists_fun, skolem] at hf ⊢
  obtain ⟨a, ha⟩ := hf
  exact ⟨fun t ↦ primeUltrafilter.classOf (a · t),
    by simpa [← h.classOf_eq_toUltraproduct, ← _root_.map_sum, classOf_eq_iff] using ha⟩

variable {h} in
/-- If `V` reduces to the `V' p`, then for almost all `p` the dimension of `V' p` is at most that
of `V`. -/
theorem Reduces.finrank_le {V V'} (hV : h.Reduces V V') :
    ∀ᶠ p in primeUltrafilter, finrank (c.κ p) (V' p) ≤ finrank k V := by
  -- The reductions of a basis `w` of `V` span `V' p`.
  obtain ⟨T, hT, rfl, -⟩ := id hV
  have := FiniteDimensional.span_of_finite k hT
  obtain ⟨w, -, spans, -⟩ := exists_fun_fin_finrank_span_eq k T
  filter_upwards [hV.le (h.reduces_span (finite_range w)) spans.ge] with p le
  rw [← range_comp] at le
  have := FiniteDimensional.span_of_finite (c.κ p) (finite_range (r p ∘ w))
  simpa using (Submodule.finrank_mono le).trans (finrank_range_le_card _)

/-- **Subspaces modulo `p` lift.** Let `k` map onto the ultraproduct of the fields of constants
`κ p`, and let `T` be finite. Any subspaces `V' p` of the spans of the reductions of `T` are the
reductions of one subspace of `A`. -/
theorem exists_reduces_of_le_span (onto : Function.Surjective c.constHom) {T : Set A}
    (hT : T.Finite) {V' : ∀ p, Submodule (c.κ p) (B p)} (le : ∀ p, V' p ≤ span (c.κ p) (r p '' T)) :
    ∃ V, h.Reduces V V' := by
  -- A projection `π p` onto `V' p` takes the reductions of `T` to generators of `V' p`.
  choose W compl using fun p ↦ (V' p).exists_isCompl
  let π (p) := (V' p).projection (W p) (compl p)
  have spans (p) : (span (c.κ p) (r p '' T)).map (π p) = V' p :=
    le_antisymm (map_le_iff_le_comap.2 fun x _ ↦ projection_apply_mem ..)
      fun x hx ↦ ⟨x, le p hx, projection_apply_of_mem_left _ hx⟩
  -- These generators are combinations of the reductions of `T`. Lift their coefficients to `k`.
  have lifts (t : A) : ∃ g, ∀ᶠ p in primeUltrafilter, r p g = π p (r p t) := by
    have := hT.fintype
    have mem (p) : π p (r p t) ∈ span (c.κ p) (r p '' T) := le p (projection_apply_mem ..)
    obtain ⟨a, combination⟩ :=
      (Fintype.mem_span_image_iff_exists_fun _).1 (h.classOf_mem_span hT (.of_forall mem))
    obtain ⟨b, rfl⟩ := onto.comp_left a
    refine ⟨∑ s, b s • s.1, h.eventually_eq_iff.2 ?_⟩
    simp [← combination, Algebra.smul_def, ← h.commutes, h.classOf_eq_toUltraproduct]
  choose g hg using lifts
  refine ⟨_, g '' T, hT.image g, rfl, (hT.eventually_all.2 fun t _ ↦ hg t).mono fun p eq ↦ ?_⟩
  rw [← spans, map_span, image_image, image_image, image_congr eq]

/-! ### Division of degrees -/

/-- **Simple roots reduce.** Let `x` be a zero of `P`, and let `w` be the inverse of `∂P/∂Xᵢ (x)`.
For all large `N` and almost all `p` the same holds for the reductions of `x` and `w` and some
polynomial `Q` modulo `p` of degree at most `N`. -/
theorem eventually_exists_simple_root {P : MvPolynomial ι k} {x : ι → A} {i : ι} {w : A}
    (root : P.aeval x = 0) (inverse : w * (P.pderiv i).aeval x = 1) :
    ∀ᶠ N in atTop, ∀ᶠ p in primeUltrafilter, ∃ Q : MvPolynomial ι (c.κ p), Q.totalDegree ≤ N ∧
      Q.aeval (r p ∘ x) = 0 ∧ r p w * (Q.pderiv i).aeval (r p ∘ x) = 1 := by
  -- Lift the coefficients of `P` to families of constants modulo the primes. In the ultraproduct
  -- the value of `P` is the class of the values of the terms of such a lift `Q`.
  let values (Q : MvPolynomial ι (∀ p, c.κ p)) (p) :=
    (Q.map (Pi.evalRingHom c.κ p)).aeval (r p <| x ·)
  have value {P Q : MvPolynomial ι _} (lifts : Q.map primeUltrafilter.classOf = P.map c.constHom) :
      primeUltrafilter.classOf (values Q) = h.toUltraproduct (P.aeval x) := by
    rw [← aeval_map_classOf, lifts]
    clear lifts
    induction P using MvPolynomial.induction_on <;>
      simp_all [← h.commutes, h.classOf_eq_toUltraproduct]
  obtain ⟨Q, lifts⟩ := map_surjective _ (classOf_surjective primeUltrafilter) (P.map c.constHom)
  have slope : (Q.pderiv i).map primeUltrafilter.classOf = (P.pderiv i).map c.constHom := by
    rw [← pderiv_map, ← pderiv_map, lifts]
  -- So both equations hold for the classes, hence for almost all terms.
  have roots : primeUltrafilter.classOf (values Q) = 0 := by simp [value lifts, root]
  have inverses : h.toUltraproduct w * primeUltrafilter.classOf (values (Q.pderiv i)) = 1 := by
    simpa [value slope] using congrArg h.toUltraproduct inverse
  filter_upwards [eventually_ge_atTop Q.totalDegree] with N large
  filter_upwards [classOf_eq_iff.1 roots, classOf_eq_iff.1 inverses] with p root inverse
  exact ⟨_, (totalDegree_map_le ..).trans large, root, by rwa [pderiv_map]⟩

variable [∀ p : Nat.Primes, ExpChar (B p) p] [Fintype ι] [DecidableEq ι] {A' : Type} [CommRing A']
  [Algebra k A'] [IsLocalRing A'] [Algebra.EssFiniteType k A'] (f : A' →ₐ[k] A) {z : ι → A'}
  (hA : span A' (range fun i ↦ KaehlerDifferential.D k A' (z i)) = ⊤)
  {T : Set A} (hT : T.Finite) (subset : T ⊆ range f)
include hA hT subset

/-- **Degrees are divided by `p`, uniformly in `p`.** Let the maps `r p` reduce the `k`-algebra `A`
modulo the primes. Let `f : A' → A` be a map from a local ring, essentially of finite type over `k`,
whose differentials are generated by those of a finite family `z`, and let `T` be a finite subset of
the image. Then some subspace `H` of `A'` reduces to spaces `H' p` (`Reduces`) that, for almost all
`p`, contain `1` and the reductions of `T` and have this property: each polynomial of degree at most
`N p` in members of `H' p` is a sum `∑ a_α^p z^α` (`pthExpansions`), with `αᵢ < p` and `a_α` of
degree at most `N + 1`. -/
theorem exists_reduces_pow_le_pthExpansions :
    ∃ H H', (h.comp_algHom f).Reduces H H' ∧ ∀ᶠ p : Nat.Primes in primeUltrafilter,
      affineForms (c.κ p) (r p '' T) ≤ H' p ∧
        ∀ N : ℕ, H' p ^ (N * p) ≤ pthExpansions p (H' p ^ (N + 1)) (r p ∘ f ∘ z) := by
  -- Let `y = (θ, z)` be a zero of `P` and `w = 1 / P'(y)`. Reduce `A'` by `s`.
  obtain ⟨T, -, finite, rfl⟩ := hT.exists_subset_finite_image_eq (subset.trans_eq image_univ.symm)
  obtain ⟨y, P, w, rfl, root, inverse, large⟩ := exists_simple_root hA (finite.insert 1)
  let s (p) := r p ∘ f
  have hs : IsAlmostAlgHom c.constHom s := h.comp_algHom f
  -- Modulo `p` the point is still a simple zero, of a polynomial of degree at most `d`. Take `d` so
  -- large that the space `H d` of `w g(y)` with `g` of degree at most `d` contains `1` and `T`.
  let H (d : ℕ) := (k ∙ w) * affineForms k (range y) ^ d
  obtain ⟨d, holds : insert 1 T ⊆ ↑(H d),
      simple : ∀ᶠ p in primeUltrafilter, ∃ Q : MvPolynomial _ (c.κ p), Q.totalDegree ≤ d ∧
        Q.aeval (s p ∘ y) = 0 ∧ s p w * (Q.pderiv none).aeval (s p ∘ y) = 1⟩ :=
    (large.and (hs.eventually_exists_simple_root root inverse)).exists
  -- The reduction `H'` of `H d` is the space of the same kind modulo `p`.
  let H' (p) := (c.κ p ∙ s p w) * affineForms (c.κ p) (range (s p ∘ y)) ^ d
  have reduces : hs.Reduces (H d) H' := by
    simpa only [← range_comp, image_singleton] using (hs.reduces_span (finite_singleton w)).mul
      ((hs.reduces_affineForms (finite_range y)).pow d)
  have contains : ∀ᶠ p in primeUltrafilter, affineForms (c.κ p) (s p '' T) ≤ H' p :=
    (hs.reduces_affineForms finite).le reduces (span_le.2 holds)
  -- In such a space degrees are divided by `p`.
  refine ⟨_, H', reduces, ?_⟩
  filter_upwards [simple, contains] with p ⟨Q, degree_Q, root_Q, inverse_Q⟩ contains
  exact ⟨by rwa [← image_comp], fun _ ↦
    pow_le_pthExpansions (y := s p ∘ y) degree_Q root_Q inverse_Q rfl⟩

/-- **Coefficients of polynomials of degree `O(p)` are bounded.** Let the `dzᵢ` generate the
differentials of the local ring `A'`, essentially of finite type over `k`, and let `T` be a finite
subset of its image under `f`. For each `N` there is a finite subset `S` of the image such that,
for almost all `p`, the polynomials of degree at most `N p` in `T` are sums `∑ a_α^p z^α` with
`αᵢ < p` and `a_α` in the span of the reduction of `S`. -/
theorem exists_finite_affineForms_pow_le (N : ℕ) :
    ∃ S ⊆ range f, S.Finite ∧ ∀ᶠ p : Nat.Primes in primeUltrafilter,
      affineForms (c.κ p) (r p '' T) ^ (N * p) ≤
        pthExpansions p (span (c.κ p) (r p '' S)) (r p ∘ f ∘ z) := by
  -- The coefficients lie in the reduction of the fixed space `H ^ (N + 1)`. Let `S` span it.
  obtain ⟨H, H', reduces, divides⟩ := h.exists_reduces_pow_le_pthExpansions f hA hT subset
  obtain ⟨S, hS, -, spans⟩ := reduces.pow (N + 1)
  refine ⟨f '' S, image_subset_range .., hS.image f, ?_⟩
  filter_upwards [divides, spans] with p ⟨holds, divides⟩ spans
  grw [holds, divides, spans, image_image]

end IsAlmostAlgHom

open Cardinal in
/-- **Lefschetz principle.** An algebraically closed field of characteristic zero with as
many elements as `ℂ` maps onto an ultraproduct of algebraically closed fields `κ p` of
characteristic `p`: each family of scalars `a p ∈ κ p` is, for almost all `p`, the reduction of one
element of `k`. -/
theorem exists_reductionOfConstants_onto (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (card : #k = 𝔠) :
    ∃ c : ReductionOfConstants k, Function.Surjective c.constHom := by
  -- Reduce `k` to fields with at most `𝔠` elements. Their ultraproduct `Ω` contains `k`, and is no
  -- larger.
  obtain ⟨c, small⟩ := exists_reductionOfConstants_mk_le k
  let Ω := primeUltrafilter.Product c.κ
  have lower : #k ≤ #Ω := mk_le_of_injective c.constHom.injective
  have upper : #Ω ≤ #k :=
    calc #Ω ≤ #(∀ p, c.κ p) := mk_le_of_surjective (classOf_surjective _)
      _ ≤ prod fun _ : Nat.Primes ↦ #k := (mk_pi c.κ).trans_le (prod_le_prod _ _ small)
      _ = #k := by simp [card]
  -- So it is isomorphic to `k`, by Steinitz's theorem.
  obtain ⟨e⟩ : Nonempty (k ≃+* Ω) := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (card ▸ aleph0_lt_continuum) (Cardinal.eq.1 (lower.antisymm upper))
  exact ⟨{ c with constHom := e.toRingHom }, e.surjective⟩

/-! ### Reduction of a function field -/

/-- A reduction of a function field `L / k` modulo almost all primes: a reduction of its constants,
and an almost homomorphism above it to fields `Λ p` of characteristic `p` that takes some
transcendence basis to separating transcendence bases. It takes the place of spreading out a variety
and passing to its fibres modulo `p`; the `Λ p` need not be finitely generated. -/
structure Reduction (k L : Type) [Field k] [Field L] [Algebra k L]
    extends ReductionOfConstants k where
  /-- The field `L` is finitely generated over `k`. -/
  fg : Algebra.EssFiniteType k L
  /-- The field of functions in characteristic `p`. -/
  Λ : Nat.Primes → Type
  [fieldΛ : ∀ p, Field (Λ p)]
  [algebra : ∀ p, Algebra (κ p) (Λ p)]
  /-- The reduction of a function modulo `p`. -/
  red : ∀ p, L → Λ p
  /-- The reduction is an almost homomorphism that represents `constHom` on the constants. -/
  hom : IsAlmostAlgHom constHom red
  /-- Some transcendence basis reduces to a separating transcendence basis for almost all `p`. -/
  exists_isSeparable : ∃ (ι : Type) (_ : Finite ι) (z : ι → L), IsTranscendenceBasis k z ∧
    ∀ᶠ p in primeUltrafilter, AlgebraicIndependent (κ p) (red p ∘ z) ∧
      Algebra.IsSeparable (adjoin (κ p) (range (red p ∘ z))) (Λ p)

attribute [instance] Reduction.fieldΛ Reduction.algebra

/-- **Every function field has a reduction** over a given reduction of its constants. It can be
chosen so that a given transcendence basis reduces to separating transcendence bases. -/
theorem exists_reduction (c : ReductionOfConstants k) (fg : Algebra.EssFiniteType k L)
    {ι : Type} [Finite ι] {z : ι → L} (hz : IsTranscendenceBasis k z) :
    ∃ R : Reduction k L, R.toReductionOfConstants = c ∧ ∀ᶠ p in primeUltrafilter,
      AlgebraicIndependent (R.κ p) (R.red p ∘ z) ∧
        Algebra.IsSeparable (adjoin (R.κ p) (range (R.red p ∘ z))) (R.Λ p) := by
  -- Let `Λ p` be the separable closure of the rational function field over `κ p` in variables `x`.
  let F (p) := FractionRing (MvPolynomial ι (c.κ p))
  let Λ (p) := SeparableClosure (F p)
  let x (p) : ι → Λ p := algebraMap (F p) _ ∘ algebraMap (MvPolynomial ι (c.κ p)) _ ∘ X
  have value (p) (P : MvPolynomial ι (c.κ p)) :
      aeval (x p) P = algebraMap (F p) _ (algebraMap _ _ P) := by simp [x, aeval_algebraMap_apply]
  have independent (p) : AlgebraicIndependent (c.κ p) (x p) :=
    algebraicIndependent_iff.2 (by simp [value])
  have separable (p) : Algebra.IsSeparable (adjoin (c.κ p) (range (x p))) (Λ p) :=
    .of_equiv_equiv (independent p).aevalEquivField.toRingEquiv (.refl _) <|
      IsFractionRing.ringHom_ext (A := MvPolynomial ι (c.κ p)) (by simp [value, F])
  -- As `Λ p` has characteristic `p`, their ultraproduct is algebraically closed. So the reduction
  -- of `k` extends with `z ↦ x`.
  have := isAlgClosed_ultraproduct (Λ := Λ)
  obtain ⟨red, hom, values⟩ := exists_isAlmostAlgHom_apply_eq c.constHom hz independent
  have separating : ∀ᶠ p in primeUltrafilter, AlgebraicIndependent (c.κ p) (red p ∘ z) ∧
      Algebra.IsSeparable (adjoin (c.κ p) (range (red p ∘ z))) (Λ p) := by
    filter_upwards [eventually_all.2 values] with p eq
    rw [show red p ∘ z = x p from funext eq]
    exact ⟨independent p, separable p⟩
  exact ⟨{ c with fg, Λ, red, hom, exists_isSeparable := ⟨ι, ‹_›, z, hz, separating⟩ },
    rfl, separating⟩

/-- Every function field of characteristic zero has a reduction. -/
theorem nonempty_reduction [CharZero k] (fg : Algebra.EssFiniteType k L) :
    Nonempty (Reduction k L) :=
  have ⟨c⟩ := nonempty_reductionOfConstants k
  have ⟨_, basis⟩ := exists_finset_isTranscendenceBasis k L
  (exists_reduction c fg basis).nonempty

end Cartier
