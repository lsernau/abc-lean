import Lib.Elimination.Variety.Bezout
import New.Shimura.ZilberPink.Counting.Hypersurface

/-!
# Counting points with integral parameters

This file proves a bound of Pila–Wilkie type for integral points, polynomial in `log T` as in
Wilkie's conjecture, in the form that `Incidence` uses to count optimal points. It is
*semi-rational*: only a parameter `w` is integral, not the point `p`. Main result
(`IsTameLimit.card_le_of_isConfinedTo`): at most `(d log T) ^ O(1)` points `p` of `V` solve a
polynomial system `R (w, p) = 0` of degree `d` with `w` integral of size at most `T`, provided
that `p` cannot move in `V` while `w` runs along an algebraic curve (`IsConfinedTo`).

The set `V` need not be restricted sub-Pfaffian: the points form a *tame limit* in `V` of degree `d`
(`IsTameLimit`), that is, they are covered by `d` Pfaffian-like sets of degree `d` that avoid a
given compact set outside `V`. The *format* bounds the number of variables of these sets.

The main step is the theorem with blocks (`exists_share_common_zero_of_isConfinedTo`): there is a
*share*, a subfamily of proportion `(d log T) ^ (-O(1))`, whose points solve each other's equations.
It lowers the dimension of a variety that contains the parameters: unless a share lies on a
component on which their equations vanish, general hyperplanes cut the variety in curves over which
`V` is countable near the points, so by `Hypersurface` a share lies on a smaller variety. In the
growth scale `σ` (see `ControlledArea`) one step allows a power, `σ s` bounds `d` and `log₂ T`, and
`σ.DimAbsorbs (2 ^ ·)` says that `2 ^ σ.dim r ≤ σ.dim (r + 1)`, which affects only the exponents.

Reference: Habegger, Pila, O-minimality and certain atypical intersections, 2014, Cor. 7.2;
effective in Binyamini, Jones, Schmidt, Thomas, 2023, Cor. 4.6; polylog: Binyamini, Novikov, Zak,
Wilkie's conjecture for Pfaffian structures, 2022, Thm 2.
-/

open Set Module Filter Topology MvPolynomial

namespace Khovanskii

variable {E Λ A : Type} [Fintype Λ] [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : GrowthScale}
  {s m n : ℕ} {I : Finset A}

/-! ### Blocks

In this section `V` is a subset of a vector space `E`, and a linear map `x` gives each point `z` of
`E` its *parameter* `x z ∈ ℝ ^ Λ`. A finite family of points is written `pt p`, with indices
`p ∈ I`. The blocks of `pt p` are the zero sets of real polynomials `F p i` in the parameter, with
`i` in a countable index type `κ p`. A variety is given by an ideal `g` of real polynomials; its
dimension (`ZerosDimLE`) is that of its complex points. A *curve* is a set `C` of real points whose
Zariski closure has dimension at most one. -/

section Blocks

variable {x : E →ₗ[ℝ] Λ → ℝ} {V : Set E} {pt : A → E} {κ : A → Type}
  {F : ∀ p, κ p → MvPolynomial Λ ℝ} {g : Ideal (MvPolynomial Λ ℝ)}

variable (x V) in
/-- Let each point `z` have the *parameter* `x z` in `ℝ ^ Λ`. The point `p` is *confined* in `V` to
the sets `S i` if near `p` the parameters of points of `V` can run along an algebraic curve only
inside one of the `S i`. Precisely, the parameter of `p` lies in one of the `S i`, and an algebraic
curve that contains the parameters of uncountably many points of `V` in every neighbourhood of `p`
meets one of the `S i` in an infinite set; an equation of that `S i` then vanishes on a component of
the curve. This is the hypothesis of the Pila–Wilkie count. The `S i` are called *blocks*, after the
semialgebraic pieces of a definable set that hold its rational points in Pila's counting theorem.

For an example let `x` be the identity of the plane, and let `V` be a line together with the graph
of `exp`. An algebraic curve meets the graph in a countable set, so only the line matters. A point
`p` of the line is confined to the line but not to `{p}`, while `p = (0, 1)` is confined to `{p}` if
it is off the line. In the semi-rational count `V` consists of the solutions `(v, z)` of an
equation, the parameter is `v`, and the one block consists of the `v` that go with the given
point. -/
structure IsConfinedTo {κ : Type} (p : E) (S : κ → Set (Λ → ℝ)) : Prop where
  /-- The parameter of `p` lies in one of the sets. -/
  mem : ∃ i, x p ∈ S i
  /-- If uncountably many points of `V` in every neighbourhood of `p` have their parameters on the
  curve `C`, then the curve meets some `S i` in an infinite set. -/
  infinite : ∀ C : Set (Λ → ℝ), ZerosDimLE (vanishingIdeal ℝ C) 1 →
    (∃ᶠ z in 𝓝 p ⊓ cocountable, z ∈ V ∧ x z ∈ C) → ∃ i, (S i ∩ C).Infinite

/-- Near a confined point only countably many points of `V` have the same parameter. -/
theorem IsConfinedTo.eventually_notMem {κ : Type} {S : κ → Set (Λ → ℝ)} {p}
    (confined : IsConfinedTo x V p S) : ∀ᶠ z in 𝓝 p ⊓ cocountable, x z = x p → z ∉ V := by
  -- Otherwise take the one point `x p` as the curve: it would be infinite.
  by_contra! many
  have point : ZerosDimLE (vanishingIdeal ℝ {x p}) 1 :=
    zerosDimLE_of_X_sub_C_mem (a := x p) (by simp)
  obtain ⟨_, infinite⟩ := confined.infinite {x p} point (many.mono fun _ => And.symm)
  exact infinite (.inter_of_right (finite_singleton _) _)

variable [FiniteDimensional ℝ E]

/-- A general linear projection has countable fibres near confined points. For each `p ∈ I` take a
point `pt p` and countably many polynomials `F p i` in the parameter, such that every algebraic
curve along which the parameters of points of `V` can vary near `pt p` meets some `F p i = 0`
infinitely often (`IsConfinedTo`). Let the set `g = 0` have dimension at most `m + 1`, and let no
`F p i` vanish on an irreducible component of it through the parameter of `pt p`. Then there is one
linear map `π` to `ℝ ^ m` such that, for each `p`, only countably many points of `V` near `pt p`
have a parameter that solves `g = 0` and has the same image under `π` as that of `pt p`. -/
theorem exists_countable_fibers_of_isConfinedTo [∀ p, Countable (κ p)]
    (confined : ∀ p ∈ I, IsConfinedTo x V (pt p) fun i => {v | eval v (F p i) = 0})
    (dim : ZerosDimLE g (m + 1)) (notMem : ∀ p ∈ I, ∀ q ∈ g.minimalPrimes,
      x (pt p) ∈ zeroLocus ℝ q → ∀ i, F p i ∉ q) :
    ∃ π : (Λ → ℝ) →ₗ[ℝ] Fin m → ℝ, ∀ p ∈ I, ∀ᶠ z in 𝓝 (pt p) ⊓ cocountable,
      π (x z) = π (x (pt p)) → ¬(z ∈ V ∧ x z ∈ zeroLocus ℝ g) := by
  -- Take `π` general for the components `q` and their intersections with the `F p i = 0`.
  let M := g.minimalPrimes
  have : Finite M := (Ideal.finite_minimalPrimes_of_isNoetherianRing ..).to_subtype
  obtain ⟨π, general⟩ := exists_linearMap_zerosDimLE_fiber (ι := Σ p : I, M × Option (κ p)) m
    (fun ⟨p, q, i⟩ => i.elim q fun i => q ⊔ .span {F p i}) fun l => x (pt l.1)
  refine ⟨π, fun p hp => ?_⟩
  let fibre (J : Ideal (MvPolynomial Λ ℝ)) := {v ∈ zeroLocus ℝ J | π v = π (x (pt p))}
  -- If uncountably many points of `V` near `pt p` lie over the fibre, this holds on one component.
  by_contra! many
  obtain ⟨q, many⟩ : ∃ q : M, ∃ᶠ z in 𝓝 (pt p) ⊓ cocountable, z ∈ V ∧ x z ∈ fibre q :=
    frequently_exists.1 <| many.mono fun z ⟨same, in_V, zero⟩ =>
      have ⟨_, minimal, special⟩ := exists_ker_mem_minimalPrimes zero
      ⟨⟨_, minimal⟩, in_V, special, same⟩
  have := q.2.isPrime
  have q_dim : ZerosDimLE q.1 (m + 1) := dim.mono q.2.le
  -- Its fibre is a curve, which then has infinitely many zeros of some `F p i`.
  have curve : ZerosDimLE (vanishingIdeal ℝ (fibre q)) 1 := general ⟨⟨p, hp⟩, q, none⟩ 1 q_dim
  obtain ⟨i, infinite⟩ : ∃ i, ({v | eval v (F p i) = 0} ∩ fibre q).Infinite :=
    (confined p hp).infinite (fibre q) curve many
  -- But the component is closed, so passes through the point, and `F p i` does not vanish on it.
  -- So the zeros of `F p i` on it have dimension at most `m`, and their fibre is finite.
  have through : x (pt p) ∈ zeroLocus ℝ q.1 := fun G hG =>
    tendsto_nhds_unique_of_frequently_eq
      (tendsto_inf_left (G.continuous_eval.comp x.continuous_of_finiteDimensional).continuousAt)
      tendsto_const_nhds (many.mono fun _ ⟨_, zero, _⟩ => zero G hG)
  have cut_dim : ZerosDimLE (q.1 ⊔ .span {F p i}) m := q_dim.sup_span <| by
    simp [Ideal.minimalPrimes_eq_subsingleton_self, notMem p hp q q.2 through]
  have finite : (fibre (q ⊔ .span {F p i})).Finite :=
    (general ⟨⟨p, hp⟩, q, some i⟩ 0 cut_dim).finite.subset (zeroLocus_vanishingIdeal_le _)
  exact infinite <| finite.subset fun v ⟨root, zero, same⟩ =>
    ⟨mem_zeroLocus_sup_span.2 ⟨zero, root⟩, same⟩

variable [∀ p, Countable (κ p)] {w : A → Λ → ℤ}
  (tame : IsTameLimit (σ s) (σ.dim s) (pt '' I) V)
  (integral : ∀ p, x (pt p) = Int.cast ∘ w p) (bounded : ∀ p ∈ I, ‖w p‖ ≤ 2 ^ σ s)
  (hσ : σ.DimAbsorbs (2 ^ ·)) (card : Fintype.card Λ ≤ σ.dim s)
include tame integral bounded hσ card

/-- If the integral vectors `x (pt p) = w p`, the *parameters* of finitely many points, lie on a
variety of dimension `n` and small degree, then many of them solve one of the given equations
`F p i = 0`; the proof is an induction on `n`. Precisely, let the points `pt p`, `p ∈ I`, form a
tame limit in `V` (`IsTameLimit`, the substitute for a definable set) of degree `σ s` in at most
`σ.dim s` variables, where `σ` is a fast growing sequence of bounds. Let the parameters have at most
`σ.dim s` coordinates, each at most `2 ^ σ s`. Let each point have countably many equations `F p i`,
one of which holds at its parameter, such that every algebraic curve along which the parameter can
vary near the point contains
infinitely many solutions of one of them (`IsConfinedTo`). Suppose that the polynomials of degree at
most `σ (s + 12)` that vanish at all the parameters define a variety of dimension at most
`n ≤ σ.dim s`. Then there is a subfamily, of proportion `1 / σ (s + 36) ^ (n + 1)`, in which each
`p` has an equation `F p i` that holds at all parameters of the subfamily. The numerals are
crude. -/
theorem IsTameLimit.exists_share_common_zero_of_zerosDimLE
    (confined : ∀ p ∈ I, IsConfinedTo x V (pt p) fun i => {v | eval v (F p i) = 0})
    (hn : n ≤ σ.dim s) (small : ZerosDimLE (.span {G : MvPolynomial Λ ℝ |
      G.totalDegree ≤ σ (s + 12) ∧ ∀ p ∈ I, eval (x (pt p)) G = 0}) n) :
    ∃ I', IsShare (σ (s + 36) ^ (n + 1)) I' I ∧
      ∀ p ∈ I', ∃ i, ∀ p' ∈ I', eval (x (pt p')) (F p i) = 0 := by
  -- Either many parameters lie on a component of the variety on which their equations vanish, or
  -- many lie on a variety of smaller dimension.
  induction n using Nat.strong_induction_on generalizing I with | _ n ih => ?_
  obtain rfl | nonempty := I.eq_empty_or_nonempty
  · exact ⟨∅, ⟨le_rfl, zero_le⟩, by simp⟩
  -- Let the variety have the equations `𝓔` and the components `q ∈ M`.
  let a (p) := x (pt p)
  set 𝓔 := {G : MvPolynomial Λ ℝ | G.totalDegree ≤ σ (s + 12) ∧ ∀ p ∈ I, eval (a p) G = 0}
  have degree : ∀ G ∈ 𝓔, G.totalDegree ≤ σ (s + 12) := fun _ => And.left
  let g := Ideal.span 𝓔
  have zero (p) (hp : p ∈ I) : a p ∈ zeroLocus ℝ g := (zeroLocus_span 𝓔).ge fun _ hG => hG.2 p hp
  let M := g.minimalPrimes
  obtain ⟨I₁, share₁, vanishes | cuts⟩ := exists_isShare_two_forall_or_forall_not I
    fun p => ∃ q ∈ M, a p ∈ zeroLocus ℝ q ∧ ∃ i, F p i ∈ q
  · -- For half of the points some `F p i` vanishes on a component through `a p`. By Bézout's
    -- theorem a share has one and the same component, so `F p i` vanishes at all its parameters.
    have few : M.encard ≤ σ (s + 24) :=
      Size.encard_minimalPrimes_le_of_totalDegree_le (by small) degree
    obtain ⟨q, -, I₂, share₂ : IsShare (σ (s + 24)) I₂ I₁,
        same : ∀ p ∈ I₂, a p ∈ zeroLocus ℝ q ∧ ∃ i, F p i ∈ q⟩ :=
      exists_share_common_label_of_cover vanishes (share₁.nonempty nonempty) few
    replace share₂ : IsShare (σ (s + 36)) I₂ I := (share₂.trans share₁).mono (by small)
    refine ⟨I₂, share₂.mono (Nat.le_pow n.succ_pos), fun p hp => ?_⟩
    obtain ⟨i, in_q⟩ := (same p hp).2
    exact ⟨i, fun p' hp' => (same p' hp').1 _ in_q⟩
  -- Otherwise, for half of the points no `F p i` vanishes on a component through `a p`.
  push Not at cuts
  have subset := share₁.subset
  obtain ⟨p, hp⟩ := share₁.nonempty nonempty
  obtain _ | m := n
  · -- In dimension zero the point `a p` is a component, and some `F p i` vanishes at it.
    obtain ⟨i, root⟩ := (confined p (subset hp)).mem
    have point : RingHom.ker (aeval (a p)) ∈ M := small.ker_mem (zero p (subset hp)) zero_le
    exact absurd root (cuts p hp _ point (fun _ => id) i)
  -- In the part of `V` over the variety the points form a tame limit again, and have countable
  -- fibres under a projection to `ℝ ^ m`.
  let Y := x ⁻¹' zeroLocus ℝ g
  have cut : IsTameLimit (σ (s + 12 + 2)) (σ.dim s + 1) (pt '' I ∩ Y) (V ∩ Y) :=
    (tame.mono (by small) le_rfl).inter_zeroLocus x degree
  have in_Y : pt '' I₁ ⊆ pt '' I ∩ Y :=
    forall_mem_image.2 fun p hp => ⟨⟨p, subset hp, rfl⟩, zero p (subset hp)⟩
  have tame_Y : IsTameLimit (σ (s + 14)) (σ.dim (s + 14)) (pt '' I₁) (V ∩ Y) :=
    (cut.mono le_rfl (by small)).of_subset in_Y subset_rfl
  obtain ⟨π, countable : ∀ p ∈ I₁, ∀ᶠ z in 𝓝 (pt p) ⊓ cocountable,
      π (x z) = π (a p) → z ∉ V ∩ Y⟩ :=
    exists_countable_fibers_of_isConfinedTo (confined · <| subset ·) small cuts
  -- So a share `I₂` lies on a variety of dimension `m` (`Hypersurface`, at the level `s + 14`), and
  -- the induction hypothesis applies to it.
  obtain ⟨I₂, share₂, lower⟩ : ∃ I₂, IsShare (σ (s + 35)) I₂ I₁ ∧
      ZerosDimLE (.span {G | G.totalDegree ≤ σ (s + 12) ∧ ∀ p ∈ I₂, eval (a p) G = 0}) m :=
    tame_Y.exists_isShare_zerosDimLE hσ (dim := by omega) (π ∘ₗ x) (nonempty := ⟨p, hp⟩) countable
      x card integral (bounded · <| subset ·)
  replace share₂ : IsShare (σ (s + 36)) I₂ I := (share₂.trans share₁).mono (by small)
  obtain ⟨I₃, share₃ : IsShare (σ (s + 36) ^ (m + 1)) I₃ I₂, common⟩ :=
    ih m m.lt_succ_self (tame.of_subset (image_mono share₂.subset) subset_rfl)
      (bounded · <| share₂.subset ·) (confined · <| share₂.subset ·) (by omega) lower
  exact ⟨I₃, (share₃.trans share₂).mono (pow_succ' ..).ge, common⟩

/-- **A count of Pila–Wilkie type with blocks**: of finitely many points with integral parameters
at most `T`, a proportion `(log T) ^ (-O(1))` has its parameters on one algebraic set of a given
kind. The points `pt p` form a tame limit in `V` of degree `σ s`, and their parameters `w p`
are integral and at most `2 ^ σ s`. Each point has countably many real algebraic sets `S p i`, of
any degree, in place of Pila's blocks: one of them contains its parameter, and if uncountably many
points of `V` near it have their parameters on an algebraic curve, infinitely many points of the
curve lie in one of them (`IsConfinedTo`). Then in a subfamily `I'` of proportion `1 / σ (s + 40)`
each point has a set that holds all parameters of `I'`. Here `σ.dim s` bounds the format and the
number of parameters, and one step of `σ.dim` absorbs `2 ^ ·` (`hσ`). The count of Hecke translates
in `Period.Translates.SliceIsogeny.SliceCount` also uses this form. -/
theorem IsTameLimit.exists_share_common_zero_of_isConfinedTo {S : ∀ p, κ p → Set (Λ → ℝ)}
    (algebraic : ∀ p i, ∃ F : MvPolynomial Λ ℝ, S p i = {v | eval v F = 0})
    (confined : ∀ p ∈ I, IsConfinedTo x V (pt p) (S p)) :
    ∃ I', IsShare (σ (s + 40)) I' I ∧ ∀ p ∈ I', ∃ i, ∀ p' ∈ I', x (pt p') ∈ S p i := by
  choose F eq using algebraic
  obtain rfl : S = fun p i => {v | eval v (F p i) = 0} := funext₂ eq
  -- Start the descent at the dimension of the space.
  obtain ⟨I', share : IsShare (σ (s + 36) ^ (Fintype.card Λ + 1)) I' I, common⟩ :=
    tame.exists_share_common_zero_of_zerosDimLE integral bounded hσ card confined card
      fun _ _ _ ξ _ => pointDim_le_fintypeCard ξ
  exact ⟨I', share.mono (by small), common⟩

end Blocks

/-! ### The count -/

/-- **A semi-rational bound of Pila–Wilkie type**, the main theorem. Let the finite set `P`
be a tame limit in `V` of degree `σ s` (`IsTameLimit`), and let `R` be a polynomial map of degree
at most `σ s`. Let each `p ∈ P` solve `R (w p, p) = 0` with `w p` integral of size `T ≤ 2 ^ σ s`.
Suppose that `p` cannot move with the parameter (`IsConfinedTo`): if `v` runs on an algebraic curve
and `R (v, z) = 0` has uncountably many solutions with `z ∈ V` in every neighbourhood of `(w p, p)`,
then it has infinitely many with `z = p`. (In `confined` the one block is the set of `v` with
`R (v, p) = 0`.) Then `|P| ≤ σ (s + 43)`. On a scale whose steps are powers this is a power of
the bound `σ s` for `log₂ T` and the degrees.
The exponent is a tower of exponentials in the dimensions, so their bounds `σ.dim` have to grow like
such towers (`hσ`). -/
theorem IsTameLimit.card_le_of_isConfinedTo [FiniteDimensional ℝ E] {V : Set E} {P : Finset E}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {R : (Λ → ℝ) × E → W} {w : E → Λ → ℤ}
    (tame : IsTameLimit (σ s) (σ.dim s) P V) (hσ : σ.DimAbsorbs (2 ^ ·)) (poly : IsPoly ∅ (σ s) R)
    (card : Fintype.card Λ ≤ σ.dim s) (bounded : ∀ p ∈ P, ‖w p‖ ≤ 2 ^ σ s)
    (confined : ∀ p ∈ P, IsConfinedTo (.fst ..) {z | z.2 ∈ V ∧ R z = 0} (Int.cast ∘ w p, p)
      fun () => {v | R (v, p) = 0}) :
    P.card ≤ σ (s + 43) := by
  -- The pairs `(a p, p)`, where `a p` is `w p` as a real vector, form a tame limit. So the points
  -- of a share `P'` solve each other's equations.
  let a (p) : Λ → ℝ := Int.cast ∘ w p
  -- To get the pairs, add the unknown `v` to the point `x`, impose `R (v, x) = 0` and swap.
  let swap : E × (Λ → ℝ) →ₗ[ℝ] (Λ → ℝ) × E := (LinearEquiv.prodComm ..).toLinearMap
  have zeros : IsTameLimit (σ (s + 2)) (σ.dim s + Fintype.card Λ + 1)
      {z | z.2 ∈ P ∧ R z = 0} {z | z.2 ∈ V ∧ R z = 0} := by
    simpa [swap, image_swap_eq_preimage_swap] using!
      tame.image_inter swap (by simpa using poly.comp_of_empty (isPoly_linear swap))
  have root (p) (hp : p ∈ P) : R (a p, p) = 0 := (confined p hp).mem.choose_spec
  have pairs : IsTameLimit (σ (s + 2)) (σ.dim (s + 2)) ((fun p => (a p, p)) '' P)
      {z | z.2 ∈ V ∧ R z = 0} :=
    (zeros.mono le_rfl (by small)).of_subset
      (forall_mem_image.2 fun p hp => ⟨hp, root p hp⟩) subset_rfl
  have partial_poly (p) : IsPoly ∅ (σ s) fun v => R (v, p) := by
    simpa using poly.comp_of_empty ((isPoly_linear .id).prodMk (IsPolyIn.const p))
  replace bounded (p) (hp : p ∈ P) : ‖w p‖ ≤ 2 ^ σ (s + 2) :=
    (bounded p hp).trans (mod_cast by small)
  obtain ⟨P', share, solves⟩ : ∃ P', IsShare (σ (s + 42)) P' P ∧
      ∀ p ∈ P', ∀ p' ∈ P', R (a p', p) = 0 := by
    simpa using pairs.exists_share_common_zero_of_isConfinedTo (fun _ => rfl) bounded hσ
      (card := by small) (fun p _ => (partial_poly p).exists_setOf_eq_zero_eq) confined
  -- So `P'` is a tame limit in the solutions in `V` of the system `R (a p', x) = 0`, `p' ∈ P'`.
  let system (x : E) (p' : P') := R (a p', x)
  have poly_system : IsPoly ∅ (σ s) system := isPolyIn_pi_iff.2 fun p' => by
    simpa using poly.comp_of_empty ((IsPolyIn.const (a p')).prodMk (isPoly_linear .id))
  have solutions : IsTameLimit (σ (s + 2)) (σ.dim s + 1) P' {x ∈ V | system x = 0} :=
    (tame.inter poly_system).of_subset
      (fun p hp => ⟨share.subset hp, funext fun p' => solves p hp p' p'.2⟩) subset_rfl
  -- Near `p` these solutions are countable, as those of the one system `R (a p, x) = 0` are.
  have countable (p) (hp : p ∈ P') : ∀ᶠ x in 𝓝 p ⊓ cocountable, ¬(x ∈ V ∧ system x = 0) :=
    have pair : Tendsto (a p, ·) (𝓝 p ⊓ cocountable) (𝓝 (a p, p) ⊓ cocountable) :=
      (Continuous.prodMk_right _).continuousAt.tendsto.inf
        (Prod.mk_right_injective _).tendsto_cocountable
    (pair.eventually (confined p (share.subset hp)).eventually_notMem).mono
      fun _ off ⟨in_V, solution⟩ => off rfl ⟨in_V, congrFun solution ⟨p, hp⟩⟩
  have few : P'.card ≤ σ (s + 16) := solutions.card_le_of_countable hσ (by small) countable
  exact share.card_le.trans (by small)

end Khovanskii
