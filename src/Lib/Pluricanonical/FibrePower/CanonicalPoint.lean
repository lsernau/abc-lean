import Lib.Elimination.Specialization.GenericUpTo
import Lib.Pluricanonical.SmallForms
import Lib.Pluricanonical.Birational
import Lib.Projective.Invariants.GeneralPosition

/-!
# Pluricanonical generic points and effective bounds in Severi's theorem

This file defines pluricanonical generic points and bounds the equations of a dominant map onto a
variety of general type, in terms of the equations of the source and of an index `l` for which the
`l`-canonical map is generically finite.

Let `K ⊆ L` be function fields over `k`, of characteristic zero, and let the `l`-canonical system of
`K` be *big*: it defines a generically finite map. Then some `m`-canonical map is birational, and we
call the generic point of its image a *pluricanonical generic point*. The boundedness step of
Severi's finiteness theorem (`HasBigPluricanonicalSystem.effective_severi`) gives generators of `K`
whose equations, and whose expressions in the generators of `L`, are bounded in terms of `l` and the
equations of `L`. In the proof the generators are `dim K + 1` ratios of `m`-canonical forms, and up
to a common factor these forms are polynomials of bounded degree in the generators of `L`. The
theorem is used in `New.GeneralType.UniformBounds.Theorem`.

Bounds are terms of a sequence `σ` with `ack 4 (σ s) ≤ σ.dim (s + 1)` (Ackermann's function), where
`σ.dim s ≤ σ s` bounds numbers of variables; numerals as in `σ (s + 1450)` only leave room for
the estimates. A function has *level* `s`, or is *small*, if it is a root of a nonzero polynomial of
degree and logarithmic height at most `σ s` over a transcendence basis and a chosen set of elements
of `k`, the *constants* (`smallPolyRoots`). In `effective_severi` the constants are all of `k`.

Reference: Hacon, McKernan, Boundedness of pluricanonical maps of varieties of general type, 2006,
Cor. 1.2, 1.4 in arXiv math/0504327 (Severi–Iitaka, after Maehara 1983).
-/

namespace FunctionField

open IntermediateField MvPolynomial Set FunctionField Size

variable {k K : Type} [Field k] [Field K] [Algebra k K] {σ : GrowthScale} {s l m r : ℕ}
  {x : Fin r → K}

/-! ### Canonical points -/

variable (k) in
/-- A *pluricanonical generic point*: the functions `x` generate `K / k`, include `1` and are
proportional to a basis of the regular `m`-canonical forms, `m > 0`. So the `m`-canonical map is
birational, and `x` are homogeneous coordinates of the generic point of its image. An example with
`m = 1` is given by the ratios of a basis of the regular differentials on a curve of genus at least
three that is not hyperelliptic. -/
structure IsPluricanonicalGenericPoint (m : ℕ) (x : Fin r → K) : Prop where
  pos : 0 < m
  /-- The functions `x` generate `K` over `k`. -/
  adjoin_eq_top : adjoin k (range x) = ⊤
  /-- One of the homogeneous coordinates is `1`. -/
  one_mem : 1 ∈ range x
  linearIndependent : LinearIndependent k x
  /-- For every transcendence basis `z` there is a function `q` such that the `q xᵢ (dz)^m` span the
  regular `m`-canonical forms. -/
  exists_span_eq {n : ℕ} {z : Fin n → K} (hz : IsTranscendenceBasis k z) :
    ∃ q ≠ (0 : K), Submodule.span k (range (q • x)) = pluriforms k z m

theorem IsPluricanonicalGenericPoint.fg (h : IsPluricanonicalGenericPoint k m x) :
    Algebra.EssFiniteType k K :=
  .of_adjoin_eq_top (finite_range x) h.adjoin_eq_top

variable [CharZero k]

/-- If the `m`-canonical system is birational, the ratios of a basis `ψ` by one of its members are a
pluricanonical generic point. -/
theorem IsPluricanonicalGenericPoint.of_span_eq (pos : 0 < m) {n : ℕ} {y : Fin n → K}
    (hy : IsTranscendenceBasis k y) (birational : IsBirationalSystem k (pluriforms k y m : Set K))
    {ψ : Fin r → K} (free : LinearIndependent k ψ)
    (spans : Submodule.span k (range ψ) = pluriforms k y m) (b) :
    IsPluricanonicalGenericPoint k m (ψ · / ψ b) := by
  have ne := free.ne_zero b
  refine
    { pos
      adjoin_eq_top := (birational.of_subset_span spans.ge).adjoin_div_eq_top ne
      one_mem := ⟨b, div_self ne⟩
      linearIndependent := .of_comp (.mulRight k (ψ b)) (by simpa [Function.comp_def, ne])
      exists_span_eq {_ z} hz := ?_ }
  -- A change of coordinates multiplies the forms by a power of the Jacobian `J`.
  obtain ⟨J, J_ne, change⟩ := hy.exists_mul_pow_mem_pluriforms_iff hz
  have image : (pluriforms k y m).map (.mulLeft k (J ^ m)) = pluriforms k z m := by
    ext f
    obtain ⟨f, rfl⟩ := mul_right_surjective₀ (pow_ne_zero m J_ne) f
    simp [change, J_ne, mul_comm (J ^ m)]
  refine ⟨J ^ m * ψ b, by simp [J_ne, ne], ?_⟩
  rw [← image, ← spans, Submodule.map_span, ← range_comp]
  simp [Function.comp_def, Pi.smul_def, mul_assoc, mul_div_cancel₀, ne]

/-! ### Severi's theorem -/

variable {L ν : Type} [Field L] [Algebra k L] [Fintype ν] (hσ : σ.Absorbs (ack 4)) (j : K →ₐ[k] L)
include hσ

/-- Up to a common factor, the pluricanonical forms of a subfield are polynomials of bounded degree;
this is the main step of Severi's theorem. Let `j` embed `K` in `L`, whose coordinates `X` have
*level* `s`: equations of degree and logarithmic height at most `σ s`, the `s`-th term of a rapidly
growing sequence. Let `m ≤ σ s`. Then there is `φ ≠ 0` in `L` such that `φ * j f` is a
polynomial over `k` of degree at most `σ (s + 1307)` in the coordinates, for every regular form
`f (dw)^m` of `K`. The numerals only leave room for the estimates. -/
theorem exists_mul_map_mem_smallPolyValues {𝔠 : Finset k} {X : AffineModel k L ν 𝔠}
    (hX : X.IsSmallModel σ s) (hm : m ≤ σ s) {w : Fin r → K} (hw : IsTranscendenceBasis k w) :
    ∃ φ ≠ (0 : L), ∀ f ∈ pluriforms k w m,
      φ * j f ∈ smallPolyValues (σ (s + 1307)) (algebraMap k L '' univ ∪ range X.x) := by
  -- The form `dw` has a value `φ ≠ 0` on some fields `D = x ∂/∂x` of the parameters of `X`.
  have absorbs := hσ.id_of_ack
  have free : AlgebraicIndependent k (j ∘ w) := hw.1.map' j.injective
  obtain ⟨I, ne⟩ := X.basis.exists_jacobian_ne_zero free
  set D := logPartials k X.parameters ∘ I
  set φ := jacobian D (j ∘ w)
  -- It suffices to bound the poles of the values `φ ^ m * j f` of the forms by small functions.
  obtain ⟨a, -, a_ne, clears⟩ :=
    (hX.mono (t := s + 1260) le_self_add).exists_mul_mem_smallPolyValues absorbs
  refine ⟨a * φ ^ m, mul_ne_zero a_ne (pow_ne_zero m ne), fun f hf ↦ ?_⟩
  refine mul_assoc a _ _ ▸ clears _ fun O hO ↦ ?_
  -- At `O` the value `φ` is a multiple of a small function `c l` times a value `J l` of `dw` on the
  -- vector fields `u ∂/∂u`, for a small transcendence basis `u` chosen to test regularity at
  -- `O`.
  obtain ⟨u, frame, tests⟩ :=
    hX.exists_isSmallLogFrame_mem_of_isDivisorial hσ hO (Δ := ∅) (by simp [HasPolesAlong])
  let c (l : Fin r → Fin X.n) := ∏ i, D i (u (l i)) / u (l i)
  let J (l : Fin r → Fin X.n) := jacobian (logPartials k u ∘ l) (j ∘ w)
  have expansion : φ = ∑ l, c l * J l := frame.basis.jacobian_eq_sum_logPartials D _
  obtain ⟨l, b, eq⟩ : ∃ l, ∃ b : O, b * (c l * J l) = φ := by
    -- Not all terms of the expansion are smaller than their sum.
    simp only [← O.valuation_le_iff]
    by_contra! lt
    exact (O.valuation.map_sum_lt (by simpa) fun l _ ↦ lt l).ne' (congrArg _ expansion)
  have power : c l ^ m ∈ X.smallFunctions σ (s + 1260) := by
    have derivative (i) : D i (u (l i)) ∈ X.smallFunctions σ (s + 1140) :=
      mul_mem_smallPolyRoots (by small [hX.x_mem])
        (X.basis.apply_mem_smallPolyRoots (frame.mem_smallFunctions _) _)
    have few : r ≤ σ s := by simpa using hX.card_le_of_algebraicIndependent free
    small [frame.mem_smallFunctions]
  -- The value of the form on `u ∂/∂u` is regular on the divisors `V` that these fields preserve,
  -- hence at `O`.
  have regular : j f * J l ^ m ∈ O := tests _ fun V hV tangent ↦
    map_mem_formsAt (X.fg.of_algHom j) hw j hV.isOver hf _ fun _ ↦ tangent _
  have product : φ ^ m * j f = b ^ m * (j f * J l ^ m) * c l ^ m := by
    rw [show φ = b * (c l * J l) from eq.symm]
    ring
  exact product ▸ Submodule.smul_mem _ (b ^ m * ⟨_, regular⟩) (Submodule.subset_span power)

/-- **The boundedness step of Severi's theorem**, in effective form: a dominant map from a given
variety to one of general type has bounded degree, in suitable coordinates on the target and in
terms of the index `l` below. The classical finiteness of such maps is not proved here. Bounds are
terms of a fast growing sequence `σ`. Let `L = k(w)`, where `σ.dim s` bounds the number of the `w`
and `σ s` their degrees over a transcendence basis (`IsSmallFamily`). Let `j` embed `K` in `L`, and
let the `l`-canonical map of `K` be generically finite, with `l ≤ σ s`. Then `K` has generators `y`
whose images are quotients `Pₐ(w) / P₀(w)` of polynomials over `k`, with one denominator. The
degrees of these polynomials, the number of the `y` and their degrees over a transcendence basis are
at most `σ (s + 1450)`; the offset is a crude count of steps. -/
theorem _root_.FunctionField.HasBigPluricanonicalSystem.effective_severi
    (big : HasBigPluricanonicalSystem k K l) (hl : l ≤ σ s) (card : Fintype.card ν ≤ σ s)
    {w : ν → L} (top : adjoin k (range w) = ⊤)
    (small : IsSmallFamily σ s (univ : Set k) (range w)) :
    ∃ (μ : Type) (_ : Fintype μ) (y : μ → K), Fintype.card μ ≤ σ (s + 1450) ∧
      adjoin k (range y) = ⊤ ∧ IsSmallFamily σ (s + 1450) (univ : Set k) (range y) ∧
      ∃ P : Option μ → MvPolynomial ν k, (∀ o, (P o).totalDegree ≤ σ (s + 1450)) ∧
        aeval w (P none) ≠ 0 ∧ j ∘ y = fun a ↦ aeval w (P (some a)) / aeval w (P none) := by
  -- The `m`-canonical system `V` is birational. So the quotients `W` of its members by one of them,
  -- `e ≠ 0`, generate `K`, and `W` contains `n + 1` generators `y`.
  have absorbs := hσ.id_of_ack
  obtain ⟨n, z, hz⟩ := exists_isTranscendenceBasis_fin big.fg
  let m := (n + 2) * l + 1
  let V := pluriforms k z m
  obtain ⟨⟨e, he : e ∈ V, e_ne⟩, birational : IsBirationalSystem k (V : Set K)⟩ :=
    big.exists_ne_zero_and_isBirationalSystem hz
  let W := V.comap (.mulLeft k e)
  have generates : adjoin k (W : Set K) = ⊤ :=
    eq_top_mono (fieldOfRatios_le_adjoin e_ne) birational
  let μ := Option (Fin n)
  obtain ⟨y : μ → K, mem : range y ⊆ W, y_top, -⟩ :=
    hz.exists_adjoin_range_eq_top big.fg generates
  -- The dimension `n` is small, hence so is `m`.
  obtain ⟨_, X, rfl, hX : X.IsSmallModel σ (s + 70)⟩ := small.exists_isSmallModel absorbs top card
  have n_le : n ≤ σ (s + 70) := by
    simpa using hX.card_le_of_algebraicIndependent (hz.1.map' j.injective)
  have few : Fintype.card μ ≤ σ (s + 71) := by simpa [μ] using by small
  -- A factor `φ` takes the forms `e` and `e * y a` to polynomials `P` of small degree, so `y`
  -- consists of quotients.
  let G := algebraMap k L '' univ ∪ range X.x
  obtain ⟨φ, ne, polynomial : ∀ f ∈ V, φ * j f ∈ smallPolyValues (σ (s + 1387)) G⟩ :=
    exists_mul_map_mem_smallPolyValues hσ j (hX.mono (t := s + 80) (by omega)) (m := m)
      (by small) hz
  let f (o : Option μ) := o.elim e (e * y ·)
  have form : ∀ o, f o ∈ V := Option.rec he fun a ↦ mem ⟨a, rfl⟩
  choose P size value using fun o ↦ mem_smallPolyValues_iff_exists_aeval.1 (polynomial _ (form o))
  have ratio : j ∘ y = fun a ↦ φ * j (f (some a)) / (φ * j (f none)) :=
    funext (by simp [f, ← mul_assoc, ne, e_ne])
  -- Quotients of small polynomials are small roots, so they form a small family with `w = X.x`.
  have root (o) : φ * j (f o) ∈ smallPolyRoots (σ (s + 1390)) G :=
    mem_smallPolyRoots_of_le (mem_smallPolyRoots_of_mem_smallPolyValues (polynomial _ (form o)))
      (by omega)
  have quotient : range (j ∘ y) ⊆ smallPolyRoots (σ (s + 1400)) G := by
    rw [ratio]
    exact range_subset_iff.2 fun a ↦ div_mem_smallPolyRoots (root _) (root _)
  have joint : IsSmallFamily σ (s + 1410) (univ : Set k) (range X.x ∪ range (j ∘ y)) :=
    (small.mono (by omega) subset_rfl subset_rfl).union_smallPolyRoots (finite_range _) (by small)
      quotient
  have family : IsSmallFamily σ (s + 1450) (univ : Set k) (range y) :=
    .of_image j (joint.mono (by omega) subset_rfl (by simp [range_comp]))
  have degree (o) : (P o).totalDegree ≤ σ (s + 1450) :=
    (totalDegree_le_of_mem_smallPolysOver (size o)).trans (by small)
  exact ⟨μ, inferInstance, y, by small, y_top, family, P, degree,
    by simp [value, f, ne, e_ne], by simpa only [value] using ratio⟩

end FunctionField
