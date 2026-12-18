import Lib.Scheme.SmoothProper.TopForm
import New.Vojta.Inequality.Scheme.FrameLemma
import New.Vojta.Inequality.LogJacobianBound

/-!
# Frames of small functions, and the exceptional set

This file prepares what `Scheme.Main` needs to deduce Vojta's inequality
`h_K + h_D ≤ N⁽¹⁾ + ε h_A + ⋯` from the log Jacobian bound (`LogJacobianBound`): finitely many
functions to apply the bound to, and a proper closed set off which they have values. Let `V` be a
smooth proper variety over a number field `k`, with function field `V.K` and divisors `K`
(canonical), `D` (reduced, normal crossings) and `A` (big). They come with a presentation
`Δ : Presentation K D A g` (`Definitions.Variety.Presentation`):

* affine charts `Δ.atlas.U i`, `i ≤ Δ.q`, with coordinates `t i j`, and a transcendence basis `τ`;
* a top form `φ dτ` with divisor `K`, and equations `κ i`, `h i`, `a i` of `K`, `D`, `A` on chart
  `i`;
* sections `Δ.σ l` of `Δ.m A` with independent ratios, through which `h_A` bounds the height of `τ`.

All are roots over `τ` of integer polynomials of size `g` (degree at most `g`, `ℓ¹`-norm at most
`2 ^ g`). *Small functions* (`smallFunctions`) are such roots for a larger size; only "bounded
in terms of `g`" matters. Main result, `exists_small_frames`: one finite set `Φ` of small functions
has, at each valuation ring over `ℚ`, two tuples (frames): units `z` such that
`φ dτ / κ` is an integral multiple of `dlog z₁ ∧ ⋯ ∧ dlog zₙ`, and `u` that does the same for
`φ dτ / (κ h)`. At the origin of `ℙ¹` with `D = {0}`, take `z = 1 + t` and `u = t`. The exceptional
set of size `e` (`Δ.exceptional e`) is closed and proper. Off it the point is *generic up to `e`*
(`IsGenericUpTo`): the roots of size `e` over `τ` are regular.
-/

open AlgebraicGeometry Module Set FunctionField NumberField Real Size
open GrowthScale (slowest)
open Scheme (IsUnitAt)

namespace SmoothProperVariety

/-- A bound for the degrees and logarithmic heights of the equations of all functions in the proof
of Vojta's inequality, if those of the variety are at most `g`. It is the term `t = 100 g + 350` of
the doubly exponential sequence `slowest t = 2 ^ 2 ^ (t ^ 2 + t)`. The functions use the terms up
to `100 g + 130` (`Presentation.smallFunctions`); the rest is room to count them
(`Presentation.exists_small_frames`, `exists_approximatesPlace`). -/
abbrev maxSize (g : ℕ) : ℕ := slowest (100 * g + 350)

namespace Presentation

variable {k : Type} [Field k] [NumberField k] {V : SmoothProperVariety k} {K D A : V.Divisor}
  {g : ℕ} (Δ : Presentation K D A g) {s : ℕ}

include Δ in
/-- The dimension of `V` is at most the size `g` of the data. -/
theorem dim_le : V.dim ≤ g :=
  calc V.dim ≤ Δ.s := Fin.le_of_injective _ Δ.atlas.independent.injective.of_comp
    _ ≤ g := le_of_add_le_right Δ.size.1

/-- The small functions of level `s`: the roots in the function field of the nonzero polynomials of
size `slowest t`, `t = 100 g + s`, over the transcendence basis `τ` of the atlas. They are
the functions whose values at a point the proof controls. A sum, product, quotient or derivative of
algebraic functions raises `t` by a bounded amount. The summand `100 g` makes room for derivatives
of order `dim V ≤ g`, and the proof uses the levels `0` (the functions in `Δ`), `20` (frames), `75`
(their Jacobians) and `130` (their products and quotients). -/
noncomputable abbrev smallFunctions (s : ℕ) : Set V.K :=
  smallPolyRoots (slowest (100 * g + s)) (range Δ.atlas.τ)

/-- A function that is algebraic of size `g` over `τ`, as all functions listed in `Δ` are, is a root
of size `slowest s` for `s ≥ g`. In particular it is small of each level. -/
theorem mem_smallPolyRoots {f : V.K} (hf : IsAlgebraicOfSize g Δ.atlas.τ f)
    (le : g ≤ s := by omega) : f ∈ smallPolyRoots (slowest s) (range Δ.atlas.τ) :=
  smallPolyRoots_mono (le.trans (slowest.strictMono.id_le s)) subset_rfl
    ((exceptional_optionElim_iff Δ.atlas.independent).1 hf)

/-! ### The functions of the frames -/

/-- The functions from which `LogFrame.exists_valuation_jacobian_le` draws its frames are few and of
bounded size, on all charts together. One set `Φ` of at most `maxSize g` functions of level `20`
(`smallFunctions`) has the following property. Let `t` be the coordinates of a chart `i`, and let
`z` be a transcendence basis whose members are among the `t j` and `1 + t j`. Then `Φ` contains `z`
and the partial derivatives along `z`, of order at most `dim V`, of the equation `h i` of `D`. -/
theorem exists_small_candidates :
    ∃ Φ ⊆ Δ.smallFunctions 20, Φ.ncard ≤ maxSize g ∧
      ∀ i (z : Fin V.dim → V.K), (∀ l, ∃ j, z l = Δ.atlas.t i j ∨ z l = 1 + Δ.atlas.t i j) →
        IsTranscendenceBasis k z → range z ∪ Derivation.jets (partials k z) {Δ.h i} V.dim ⊆ Φ := by
  -- A chart `i` and a choice `J` among its `2 s` functions `t j`, `1 + t j` give a tuple `z`. Take
  -- the union of the sets `W` of the claim over the pairs `B` for which `z` is a basis.
  classical
  let t (i) : Fin Δ.s ⊕ Fin Δ.s → V.K := Sum.elim (Δ.atlas.t i) (1 + Δ.atlas.t i ·)
  let z (p : Fin (Δ.q + 1) × (Fin V.dim → Fin Δ.s ⊕ Fin Δ.s)) := t p.1 ∘ p.2
  let B := {p // IsTranscendenceBasis k (z p)}
  let W (p : B) := range (z p) ∪ Derivation.jets (partials k (z p)) {Δ.h p.val.1} V.dim
  have dim_le := Δ.dim_le
  obtain ⟨card_le : Δ.q + Δ.s ≤ g, t_size⟩ := Δ.size
  choose _ hh _ using Δ.equations
  have z_small (p l) : z p l ∈ smallPolyRoots (slowest (g + 20)) (range Δ.atlas.τ) := by
    cases eq : p.2 l <;>
      simpa [z, t, eq] using by small [fun i j ↦ Δ.mem_smallPolyRoots (t_size i j) le_rfl]
  have dim : V.dim ≤ slowest.dim (g + 20) :=
    GrowthScale.le_dim_of_le_two_pow V.dim.lt_two_pow_self.le (by omega)
  -- Each derivative costs `50` terms of the scale.
  have jets_small (p : B) : Derivation.jets (partials k (z p)) {Δ.h p.val.1} V.dim ⊆
      smallPolyRoots (slowest (g + 20 + 50 * V.dim)) (range Δ.atlas.τ) :=
    p.2.jets_subset_smallPolyRoots Δ.atlas.isTranscendenceBasis.1 (by simpa) (z_small p)
      (Δ.mem_smallPolyRoots (hh p.val.1).2) _
  -- A pair has `dim V` functions `z l` and at most `(dim V + 1) ^ dim V` derivatives.
  have W_le (p) : (W p).ncard ≤ V.dim + (V.dim + 1) ^ V.dim := by
    grw [ncard_union_le, ncard_range_le_card, ncard_def,
      ENat.toNat_le_of_le_natCast (Derivation.encard_jets_le _ _), Fintype.card_fin]
  refine ⟨⋃ p, W p, iUnion_subset fun p ↦ ?_, ?_, ?_⟩
  · -- The derivatives end below the level `20`, as `g + 20 + 50 dim V ≤ 100 g + 20`.
    exact union_subset (by small) (by small [jets_small p])
  · -- There are at most `(q + 1) (2 s) ^ dim V` pairs.
    calc (⋃ p, W p).ncard
      _ ≤ Fintype.card B * (V.dim + (V.dim + 1) ^ V.dim) := by
        grw [ncard_iUnion_le_of_fintype, W_le]
        simp
      _ ≤ (Δ.q + 1) * (Δ.s + Δ.s) ^ V.dim * (V.dim + (V.dim + 1) ^ V.dim) := by
        grw [Fintype.card_subtype_le]
        simp
      _ ≤ maxSize g := by
        -- This is at most of order `g ^ (3 g)`, far below a double exponential.
        small
  · -- Each member of the basis `u` is one of the functions `t i`, so `u` comes from a pair.
    intro i u among basis
    choose J eq using fun l ↦ show ∃ j, u l = t i j by simpa [t, exists_or] using among l
    obtain rfl : u = z (i, J) := funext eq
    exact subset_iUnion W ⟨(i, J), basis⟩

/-- **Finitely many logarithmic forms bound the canonical forms at all valuation rings over `ℚ`.**
Let `φ dτ` be the top form with divisor `K` and `κᵢ`, `hᵢ` the equations of `K`, `D` on the chart
`i`. For a tuple `u` of `n = dim V` functions (a frame) put `j(u) = dlog u₁ ∧ ⋯ ∧ dlog uₙ / dτ`.
There is a set `Φ` of at most `maxSize g` small functions of level `20` such that each valuation
ring `O` over `ℚ` contains the coordinates of some chart `i` and has frames `z` of units and `u`
from `Φ` with `|φ| ≤ |κᵢ j(z)|` and `|j(z)| ≤ |hᵢ j(u)|`. The form `dlog z` has no pole, as the
`z l` are units; the first bound alone serves far from `D`. Near `D` both together give
`|φ| ≤ |κᵢ hᵢ j(u)|`, with the small factor `hᵢ`, while the log Jacobian bound allows `j(u)` a
simple pole. -/
theorem exists_small_frames (crossings : D.IsNormalCrossings) :
    ∃ Φ ⊆ Δ.smallFunctions 20, Φ.ncard ≤ maxSize g ∧
      ∀ O : ValuationSubring V.K, O.IsOver ℚ → ∃ i z u, (∀ j, Δ.atlas.t i j ∈ O) ∧
        (∀ l, z l ∈ Φ) ∧ (∀ l, u l ∈ Φ) ∧ (∀ l, O.valuation (z l) = 1) ∧
          O.valuation Δ.φ ≤ O.valuation (Δ.κ i * logJacobian (partials k Δ.atlas.τ) z) ∧
          O.valuation (logJacobian (partials k Δ.atlas.τ) z) ≤
            O.valuation (Δ.h i * logJacobian (partials k Δ.atlas.τ) u) := by
  obtain ⟨Φ, small, few, candidates⟩ := Δ.exists_small_candidates
  refine ⟨Φ, small, few, fun O isOver ↦ ?_⟩
  -- By properness `O` lies above a closed point `x`. Translate étale coordinates into units `z`.
  obtain ⟨i, x, hx, closed, hO⟩ := Δ.atlas.exists_localRing_le isOver
  obtain ⟨I, hI⟩ := (Δ.atlas.coordinates i).exists_isLocalCoordinates_localRing hx
  choose z shift units using fun l ↦ O.exists_valuation_add_eq_one (hO (hI.mem l))
  have hz : FunctionField.IsLocalCoordinates (localRing x) z := hI.of_eq_or_eq_one_add shift
  have subset : range z ∪ Derivation.jets (partials k z) {Δ.h i} V.dim ⊆ Φ :=
    candidates i z (fun l ↦ ⟨I l, shift l⟩) hz.basis
  -- The form `dz`, a unit times `dlog z`, bounds `φ dτ / κ`.
  let d := partials k Δ.atlas.τ
  obtain ⟨⟨hκ, -⟩, ⟨hh, -⟩, -⟩ := Δ.equations i
  have log_eq : O.valuation (logJacobian d z) = O.valuation (jacobian d z) := by
    simp [logJacobian_eq_jacobian_div_prod, units]
  have regular : O.valuation Δ.φ ≤ O.valuation (Δ.κ i * jacobian d z) :=
    valuation_le_mul_jacobian hz hO Δ.atlas.isTranscendenceBasis Δ.form.1 hκ hx
  -- By the frame lemma some `dlog u` bounds `dz / h`.
  obtain ⟨_, normal⟩ := crossings.exists_hasNormalCrossings closed hh hx
  obtain ⟨u, hu, frame : O.valuation (jacobian d z) ≤ O.valuation (Δ.h i * logJacobian d u)⟩ :=
    LogFrame.exists_valuation_jacobian_le hz normal hO d
  exact ⟨i, z, u, fun j ↦ hO ((Δ.atlas.coordinates i).apply_mem_localRing hx j),
    fun l ↦ subset (.inl ⟨l, rfl⟩), fun l ↦ subset (hu l), units,
    by rwa [map_mul, log_eq, ← map_mul], log_eq.trans_le frame⟩

/-! ### The exceptional set

The set `Δ.exceptional e` is the union of the supports of `K`, `D` and `A`, the complements of the
charts, and the points where some nonzero integer polynomial of size `e` in `τ` is not a unit. -/

/-- The exceptional set of size `e` is closed: it is a finite union of closed sets, since there are
only finitely many integer polynomials of size `e` in `dim V` variables. -/
theorem isClosed_exceptional (e : ℕ) : IsClosed (Δ.exceptional e) := by
  have finite : {H : MvPolynomial (Fin V.dim) ℤ | H ≠ 0 ∧ PolySizeLE e H}.Finite :=
    finite_setOf_polySizeLE.subset fun _ ↦ And.right
  have nonunits (f : V.K) : IsClosed {x | ¬ IsUnitAt x f} :=
    (isOpen_setOf_isUnitIn f).isClosed_compl
  have supports : IsClosed (K.support ∪ D.support ∪ A.support) :=
    (K.isClosed_support.union D.isClosed_support).union A.isClosed_support
  -- The parts with a quantifier are finite unions, over the charts and over the polynomials.
  have charts : IsClosed {x | ∃ i, x ∉ (Δ.atlas.U i).1} :=
    ofPred_exists _ ▸ isClosed_iUnion_of_finite fun i ↦ (Δ.atlas.U i).1.isOpen.isClosed_compl
  have polynomials : IsClosed {x | ∃ H ≠ 0, PolySizeLE e H ∧ ¬ IsUnitAt x (H.aeval Δ.atlas.τ)} := by
    simp only [← and_assoc, ← exists_prop (a := _ ∧ _), ofPred_exists]
    exact finite.isClosed_biUnion fun _ _ ↦ nonunits _
  exact supports.union (charts.union polynomials)

/-- The exceptional set is proper for each bound `e` on the size (degree and height) of the
polynomials in its definition: it does not contain the generic point, where every nonzero function
is a unit. -/
theorem exceptional_ne_univ (e : ℕ) : Δ.exceptional e ≠ univ := by
  have unit {f : V.K} (ne : f ≠ 0) : IsUnitAt (genericPoint V.X) f :=
    ⟨ne, localRing_genericPoint.ge trivial, localRing_genericPoint.ge trivial⟩
  have off_support (E : V.Divisor) : genericPoint V.X ∉ E.support :=
    not_not_intro (unit (E.eqn_ne_zero _))
  have in_chart (i) : genericPoint V.X ∈ (Δ.atlas.U i).1 :=
    genericPoint_mem (Δ.nonempty i).choose_spec
  have independent : AlgebraicIndependent ℤ Δ.atlas.τ :=
    Δ.atlas.independent.restrictScalars (RingHom.injective_int _)
  have polynomials (H) (ne : H ≠ 0) := unit (mt (independent.eq_zero_of_aeval_eq_zero H) ne)
  -- These facts exclude the parts of `exceptional` one by one.
  refine (ne_univ_iff_exists_notMem _).2 ⟨genericPoint V.X, ?_⟩
  simp +contextual [exceptional, off_support, in_chart, polynomials]

variable {Δ} {x : V.X} {e e' : ℕ} {f : V.K} {F : Type} [Field F] [Algebra k F] {P : V.Point F}

/-- The exceptional set grows with its size. -/
theorem notMem_exceptional_of_le (hx : x ∉ Δ.exceptional e') (le : e ≤ e') :
    x ∉ Δ.exceptional e :=
  notMem_subset (union_subset_union_right _ <| union_subset_union_right _ fun _ ↦
    Exists.imp fun _ ↦ And.imp_right <| And.imp_left (PolySizeLE.mono · le)) hx

section OffExceptionalSet

variable (hx : x ∉ Δ.exceptional e)
include hx

/-- Off the exceptional set a point is off the three divisors; here the canonical divisor `K`. -/
theorem notMem_support_canonical : x ∉ K.support := by simp_all [exceptional]

theorem notMem_support_boundary : x ∉ D.support := by simp_all [exceptional]

theorem notMem_support_big : x ∉ A.support := by simp_all [exceptional]

theorem mem_chart (i : Fin (Δ.q + 1)) : x ∈ (Δ.atlas.U i).1 := by simp_all [exceptional]

/-- Nonzero integer polynomials of size `e` in `τ` are units off the exceptional set. -/
theorem isUnitIn_aeval {H : MvPolynomial (Fin V.dim) ℤ} (ne : H ≠ 0) (size : PolySizeLE e H) :
    IsUnitIn (localRing x) (H.aeval Δ.atlas.τ) :=
  show IsUnitAt x _ by simp_all [exceptional]

end OffExceptionalSet

/-- A point off `Δ.exceptional e` is generic up to size `e`. That is, let a function `f` satisfy an
equation over the transcendence basis `τ` of the atlas: a nonzero integer polynomial in `f` and `τ`
of degree at most `e` and `ℓ¹`-norm at most `2 ^ e`. Then `f` is regular at the point. -/
theorem isGenericUpTo (hP : P.pt ∉ Δ.exceptional e) :
    P.specialization.IsGenericUpTo e (range Δ.atlas.τ) := by
  -- The local ring is smooth over `k`, hence normal, so it suffices that a root `f` lies in each
  -- valuation ring `O` above it.
  intro f hf
  have : FaithfulSMul k (localRing P.pt) := .tower_bot k _ V.K
  have normal : IsIntegrallyClosed (localRing P.pt) := .of_formallySmooth k _
  suffices IsIntegral (localRing P.pt) f by simpa using! IsIntegrallyClosed.isIntegral_iff.1 this
  rw [isIntegral_iff_forall_mem_valuationSubring]
  intro O hO
  -- The nonzero coefficients of the equation of `f`, polynomials in `τ`, are units of `O`.
  have unit (a) (ha : a ∈ smallPolyValues e (range Δ.atlas.τ)) (ne : a ≠ 0) :
      O.valuation a = 1 := by
    obtain ⟨H, size, rfl⟩ := mem_smallPolyValues_range.1 ha
    exact (isUnitIn_aeval hP (ne_zero_of_map ne) size).valuation_eq_one (Subtype.forall.1 hO)
  exact smallPolyRoots_subset_valuationSubring unit hf

/-- Off the exceptional set of size `maxSize g`, the largest size of a function in the proof,
every root over `τ` of at most this size, such as a small function, is regular and so has a value.
-/
theorem mem_domain (H : P.pt ∉ Δ.exceptional (maxSize g))
    (hf : f ∈ smallPolyRoots e (range Δ.atlas.τ)) (le : e ≤ maxSize g := by small) :
    f ∈ P.specialization.domain :=
  isGenericUpTo (notMem_exceptional_of_le H le) hf

/-- A nonzero function of size `g`, as all functions listed in `Δ` are, is a unit at a point off the
exceptional set: it and its inverse are small, so regular. -/
theorem isUnitIn_of_isAlgebraicOfSize (H : P.pt ∉ Δ.exceptional (maxSize g))
    (hf : IsAlgebraicOfSize g Δ.atlas.τ f) (ne : f ≠ 0) : IsUnitIn (localRing P.pt) f :=
  have small : f ∈ Δ.smallFunctions 0 := Δ.mem_smallPolyRoots hf
  ⟨ne, mem_domain H small, mem_domain H (inv_mem_smallPolyRoots small)⟩

end Presentation

end SmoothProperVariety
