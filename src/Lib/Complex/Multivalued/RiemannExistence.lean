import Lib.Complex.Variety.EtaleModelExistence
import Lib.Topology.MovingPoints
import Lib.Complex.Multivalued.Galois
import Lib.Complex.Multivalued.Line
import Lib.Complex.Multivalued.Transfer
import Lib.Complex.Variety.Generic

/-!
# The Riemann existence theorem

This file shows that finite covers of a hypersurface complement are defined by algebraic functions.
Let `p : Y → ℂ^σ ∖ {Δ = 0}` be the universal covering. A holomorphic function on `Y` has
*moderate growth* if it grows at most polynomially in `‖p‖` and `1 / |Δ(p)|`. Each subgroup `H` of
finite index in the deck group is the stabiliser of such a function
(`UniversalCover.riemann_existence`), which is algebraic by Liouville's theorem.
`ComplexPoint.Cover.riemann_existence_galois` is the form for Galois covers of a variety that is
finite and étale over `ℂ^σ ∖ {Δ = 0}`, used in
`New.Curves.SharpMordell.MilnorWood.AlgebraicTower`. The equivalence of finite covers with finite
étale algebras is not proved here.

Take a field `k` and a point `v` whose coordinates are a transcendence basis of `ℂ` over `k`. Take
the line `ℓ` from `v`, at `t = 0`, to a point over `k`, at `t = 1`. By the case of one variable the
part of `Y / H` over it has a function with the same distinct values over both ends. The
coefficients `N` of its equation are polynomials in `t`, with ends in `k`
(`exists_curve_same_monodromy`). Adjoin to `k[v]` their coefficients, the branch points and the
inverses of the differences of these points, `0` and `1`. Along a loop in the complex points of this
ring the branch points never meet, so the loop of `(N 0, v)` can be pushed into the curve `(N, ℓ)`
(`exists_spreading_out_homotopicRel`). As `N 0` stays, the roots are not permuted. So the loop of
`v` acts through `H`, and this algebraic cover dominates `Y / H`.

Reference: Grothendieck, Raynaud, Revêtements étales et groupe fondamental (SGA 1), 1971, XII Thm
5.1, Thm 5.4 (Grauert–Remmert).
-/

open ComplexPoint Filter MvPolynomial Set Topology
open Function hiding eval
open scoped Polynomial

local notation "I" => unitInterval

variable {k ι : Type} [Field k] [Algebra k ℂ] [Fintype ι]

/-! ### Algebraic covers -/

/-- **A generically finite map is a covering off a hypersurface.** Let `z` be a transcendence basis
of a domain `A` of finite type over `k ⊆ ℂ`. The values of `z` map the complex points of `A` to
`ℂ^ι`, and this map is a covering over the set where some polynomial `D ≠ 0` does not vanish. -/
theorem IsTranscendenceBasis.exists_isCoveringMapOn {A : Type} [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] {z : ι → A} (hz : IsTranscendenceBasis k z) :
    ∃ D ≠ (0 : MvPolynomial ι k),
      IsCoveringMapOn (fun x : ComplexPoint k A ↦ x ∘ z) {ξ | aeval ξ D ≠ 0} := by
  -- The points of the finite étale algebra `B = A[1/D]` form a covering.
  obtain ⟨D, ne, -, finiteEtale⟩ := hz.exists_finiteEtaleAway one_ne_zero
  let B := Localization.Away (aeval z D)
  let U := {ξ : ι → ℂ | aeval ξ D ≠ 0}
  have covering : IsCoveringMapOn (fun x : ComplexPoint k B ↦ x ∘ algebraMap A B ∘ z) U :=
    isCoveringMapOn (finiteEtale B)
  -- They are the points of `A` over `U`.
  let π (x : ComplexPoint k A) := x ∘ z
  have subset : π ⁻¹' U ⊆ range (AlgHom.domRestrict A : ComplexPoint k B → _) := by
    simp [π, U, range_domRestrict_away (aeval z D), comp_aeval_apply, comp_def]
  let e := (isEmbedding_domRestrict (.powers (aeval z D))).homeomorphOfSubsetRange subset
  have restricted : IsCoveringMap (U.restrictPreimage π) :=
    (IsCoveringMap.comp_homeomorph_iff e).1 covering.isCoveringMap_restrictPreimage
  have isOpen : IsOpen U := isOpen_ne_fun (continuous_aeval D) continuous_const
  exact ⟨D, ne_zero_of_map ne,
    .of_isCoveringMap_restrictPreimage U isOpen (isOpen.preimage (by fun_prop)) restricted⟩

variable (ι) in
/-- **Symmetric polynomials that define a covering.** Some symmetric polynomials `Ψ` (in the proof
the elementary ones, so the coefficients of an equation in terms of its roots) define a covering
`ℂ^ι → ℂ^n` off a hypersurface `D = 0` over `ℚ`. For some distinct numbers `a i` the point `Ψ a`
lies off this hypersurface. -/
theorem exists_isSymmetric_isCoveringMapOn :
    ∃ (n : ℕ) (Ψ : Fin n → MvPolynomial ι ℚ) (D : MvPolynomial (Fin n) ℚ),
    (∀ l, (Ψ l).IsSymmetric) ∧
      IsCoveringMapOn (fun x : ι → ℂ ↦ aeval x ∘ Ψ) {ξ | aeval ξ D ≠ 0} ∧
      ∃ a : ι → ℂ, a.Injective ∧ aeval (aeval a ∘ Ψ) D ≠ 0 := by
  -- The elementary symmetric polynomials are a transcendence basis of the polynomial ring.
  let Ψ (l : Fin (Fintype.card ι)) := esymm ι ℚ (l + 1)
  have independent : AlgebraicIndependent ℚ Ψ := fun P Q eq ↦
    esymmAlgHom_injective ℚ le_rfl (Subtype.ext (by simpa only [esymmAlgHom_apply] using eq))
  obtain ⟨D, ne, covering⟩ :=
    (independent.isTranscendenceBasis_of_trdeg_le_of_finite (by simp)).exists_isCoveringMapOn
  -- Take algebraically independent numbers `a`. The values `Ψ a` are independent too.
  obtain ⟨a, free : AlgebraicIndependent ℚ a⟩ := (dense_setOf_algebraicIndependent ℚ ι).nonempty
  exact ⟨_, Ψ, D, fun _ ↦ esymm_isSymmetric ι ℚ _,
    covering.comp_homeomorph (isHomeomorph_aeval ℚ ι).homeomorph, a, free.injective,
    mt ((independent.map' free).eq_zero_of_aeval_eq_zero D) ne⟩

/-! ### Families of curves -/

/-- A polynomial `D` evaluated along a polynomial curve `N`, at the parameter `t`. -/
theorem MvPolynomial.polynomial_eval_aeval {κ : Type*} (N : κ → ℂ[X]) (t : ℂ)
    (D : MvPolynomial κ k) : (D.aeval N).eval t = D.aeval (Polynomial.eval t ∘ N) :=
  comp_aeval_apply N ((Polynomial.aeval t).restrictScalars k) D

/-- **Roots specialise.** Let all complex roots of a polynomial `Q` over a ring `B ⊆ ℂ` lie in `B`.
If the image of `Q` under a homomorphism `m` is not zero, its roots are images of roots of `Q`. -/
theorem Polynomial.exists_isRoot_apply_eq {B : Subalgebra k ℂ} {Q : B[X]}
    (roots : {t | (Q.map B.val.toRingHom).IsRoot t} ⊆ B) {m : B →+* ℂ} (ne : Q.map m ≠ 0) {t : ℂ}
    (zero : (Q.map m).IsRoot t) : ∃ r : B, (Q.map B.val.toRingHom).IsRoot r ∧ m r = t := by
  have splits : Q.Splits := .of_splits_map_of_injective (i := B.val.toRingHom) Subtype.val_injective
    (IsAlgClosed.splits _) fun t mem ↦ ⟨⟨t, roots (isRoot_of_mem_roots mem)⟩, rfl⟩
  obtain ⟨r, root, rfl⟩ : ∃ r ∈ Q.roots, m r = t := by
    rwa [← Multiset.mem_map, ← splits.roots_map_of_ne_zero ne, mem_roots ne]
  exact ⟨r, (isRoot_of_mem_roots root).map _, rfl⟩

open Polynomial Pointwise in
/-- **Spreading out a curve.** Let `t ↦ N(t)` be a polynomial curve in `ℂ^κ` with both ends off a
hypersurface `D = 0`. Here `D` and the end `N(1) = a` are defined over `k`. There is a finite set
`T` such that the following holds for each ring `B ⊆ ℂ` over `k` that contains `T`. Write `n` for
`N(0)` as a point over `B`. Let a complex point of `B` run through a loop `μ` based at the inclusion
`B → ℂ`. Then the value of `n` runs through a loop `f` that is homotopic, off `D = 0` and with fixed
ends, to the image `g` under `N` of a loop `s` at `0` in the parameter line `ℂ`. So `f` acts on each
covering of the set `D ≠ 0` like a loop on the curve. -/
theorem exists_spreading_out_homotopicRel {κ : Type} [Finite κ] {N : κ → ℂ[X]} {a : κ → k}
    (finish : eval 1 ∘ N = algebraMap k ℂ ∘ a) {D : MvPolynomial κ k}
    (start_off : D.aeval (eval 0 ∘ N) ≠ 0) (finish_off : D.aeval (eval 1 ∘ N) ≠ 0) :
    ∃ T : Set ℂ, T.Finite ∧ ∀ B : Subalgebra k ℂ, T ⊆ B → ∀ n : κ → B, B.val ∘ n = eval 0 ∘ N →
      ∀ μ : Path B.val B.val,
        ∃ (s : Path (0 : ℂ) 0) (f g : C(I, {ξ : κ → ℂ | D.aeval ξ ≠ 0})),
          f.HomotopicRel g {0, 1} ∧ ∀ r, f r = μ r ∘ n ∧ g r = eval (s r) ∘ N := by
  -- The curve meets `D = 0` at the finitely many roots `R` of `D (N)`. Let `B` contain them and the
  -- coefficients of `N`, and keep them apart from each other and from `0` and `1`.
  let R := {t : ℂ | (D.aeval N).IsRoot t}
  rw [← polynomial_eval_aeval] at start_off finish_off
  have hR : R.Finite := finite_setOfPred_isRoot (ne_zero_of_map (f := evalRingHom 0) start_off)
  let S := R ∪ {0, 1}
  have hS : S.Finite := hR.union (toFinite _)
  let T := (⋃ j, (N j).coeffs) ∪ (R ∪ (S - S)⁻¹)
  have hT : T.Finite := (finite_iUnion (by simp)).union (hR.union (hS.sub hS).inv)
  refine ⟨T, hT, fun B subset n n_eq μ ↦ ?_⟩
  obtain ⟨coeffs, roots, inverses⟩ : (∀ j, ↑(N j).coeffs ⊆ (B : Set ℂ)) ∧ R ⊆ B ∧
      (S - S)⁻¹ ⊆ B := by
    simpa [T] using subset
  let J : Set B := (↑) ⁻¹' S
  have distinct (m : B →ₐ[k] ℂ) : InjOn m J := fun x hx y hy eq ↦ by
    by_contra ne
    have unit : IsUnit (x - y) := Submonoid.isUnit_iff_and.2
      ⟨by simpa [sub_eq_zero], inverses (inv_mem_inv.2 (sub_mem_sub hx hy))⟩
    simpa [eq] using unit.map m
  -- Then `N` is a curve `P` over `B`, from `n` to `a`. Each point `m` maps it to a curve that ends
  -- at `a`.
  let P (j) : B[X] := (N j).toSubring B.toSubring (coeffs j)
  let curve (m : B →ₐ[k] ℂ) (j) := (P j).map m.toRingHom
  have at_inclusion : curve B.val = N := funext fun j ↦ map_toSubring ..
  have at_zero (m) : eval 0 ∘ curve m = m ∘ n := by
    ext j
    have start : (P j).eval 0 = n j :=
      Subtype.ext (by simpa [← at_inclusion, curve] using (congrFun n_eq j).symm)
    simp [curve, start]
  have at_one (m) : eval 1 ∘ curve m = algebraMap k ℂ ∘ a := by
    ext j
    have rational : (P j).eval 1 = algebraMap k B (a j) :=
      Subtype.ext (by simpa [← at_inclusion, curve] using congrFun finish j)
    simp [curve, rational]
  -- This curve meets `D = 0` at the roots of the image of `D (P)`, so only at the values of `R`.
  have value (m : B →ₐ[k] ℂ) : (D.aeval P).map m.toRingHom = D.aeval (curve m) :=
    comp_aeval_apply P (mapAlgHom m) D
  have meets (m : B →ₐ[k] ℂ) (t : ℂ) (zero : D.aeval (eval t ∘ curve m) = 0) :
      ∃ r : B, ↑r ∈ R ∧ m r = t := by
    have same_end : ((D.aeval P).map m.toRingHom).eval 1 = (D.aeval N).eval 1 := by
      simp only [value, polynomial_eval_aeval, at_one, finish]
    have ne : (D.aeval P).map m.toRingHom ≠ 0 :=
      ne_zero_of_map (f := evalRingHom 1) (same_end.trans_ne finish_off)
    rw [← polynomial_eval_aeval, ← value] at zero
    simpa only [value, at_inclusion] using!
      exists_isRoot_apply_eq (by rwa [value, at_inclusion]) ne zero
  -- Along the loop `μ` the values of the roots, `0` and `1` stay apart. So a path `t (τ, ·)` from
  -- `0` to `1` moves along and avoids the values of the roots.
  have : Finite J := hS.preimage Subtype.val_injective.injOn
  have moving : Continuous fun τ (r : J) ↦ μ τ r :=
    continuous_pi fun r ↦ (ComplexPoint.continuous_apply r.1).comp μ.continuous
  obtain ⟨t, t_zero : ∀ τ, t (τ, 0) = μ τ 0, t_one : ∀ τ, t (τ, 1) = μ τ 1, avoids⟩ :=
    Complex.exists_moving_path moving (fun τ ↦ (distinct (μ τ)).injective)
      (J := {r | (r : ℂ) ∈ R}) (i₀ := ⟨0, by simp [J, S]⟩) (i₁ := ⟨1, by simp [J, S]⟩)
      start_off finish_off
  have off (η) (zero : D.aeval (eval (t η) ∘ curve (μ η.1)) = 0) : False :=
    have ⟨r, root, eq⟩ := meets _ _ zero
    avoids η ⟨⟨r, .inl root⟩, root, eq⟩
  -- The curves form a family. The first one is `N`, and the curve of `m` starts at the value of
  -- `n`.
  have family : Continuous fun η : ComplexPoint k B × ℂ ↦ Polynomial.eval η.2 ∘ curve η.1 :=
    continuous_pi fun j ↦ by
      simp only [curve, comp_apply, Polynomial.eval_map, eval₂_eq_sum_range]
      exact continuous_finsetSum _ fun i _ ↦
        (ComplexPoint.continuous_apply _).fst'.mul (continuous_snd.pow i)
  simpa only [at_inclusion, at_zero] using family.exists_homotopicRel_of_family at_one μ
    (by simpa using t_zero) (by simpa using t_one) (U := {ξ | D.aeval ξ ≠ 0}) off

namespace UniversalCover

variable {σ κ : Type}

/-! ### The cover over a line -/

/-- **The equation of a finite cover of the line.** Let the deck group permute a finite set `S`, and
let `y₀`, `y₁` lie over `0`, `1`. There is a continuous map `T : Y → ℂ^S` whose coordinates are
permuted like `S`, with a given value `a` at both points, such that symmetric polynomials `Ψ` in
the coordinates are polynomials `N` on the line. If `S` is the fibre of a finite cover, `T` lists
the values of a function on it, and the elementary `Ψ` give the coefficients of its equation. -/
theorem exists_equation_of_action (c : UniversalCover Unit) {S : Type} [Fintype S]
    [MulAction (deck c) S] {y₀ y₁ : c.Y} (hy₀ : c y₀ = 0) (hy₁ : c y₁ = 1) (a : S → ℂ)
    {Ψ : κ → MvPolynomial S k} (symmetric : ∀ l, (Ψ l).IsSymmetric) :
    ∃ (T : C(c.Y, S → ℂ)) (N : κ → ℂ[X]), (∀ (γ : deck c) s y, T (γ • y) (γ • s) = T y s) ∧
      T y₀ = a ∧ T y₁ = a ∧ ∀ y, aeval (T y) ∘ Ψ = Polynomial.eval (c y ()) ∘ N := by
  -- Join functions of polynomial growth with the values `a` at `y₀` and at `y₁`.
  obtain ⟨f₀, permutes₀, value₀⟩ := c.riemann_existence_one_variable y₀ a
  obtain ⟨f₁, permutes₁, value₁⟩ := c.riemann_existence_one_variable y₁ a
  let t : c.toRiemannDomain.moderateGrowth c :=
    ⟨(c · ()), c.holomorphic_proj.map (.proj ()), isPolyBounded_self.apply ()⟩
  let f (s) := (1 - t) * f₀ s + t * f₁ s
  let T : C(c.Y, S → ℂ) := ⟨fun y s ↦ (f s).1 y,
    continuous_pi fun s ↦ (f s).2.1.continuous⟩
  have permutes (γ : deck c) (s y) : T (γ • y) (γ • s) = T y s := by
    simp [T, f, t, permutes₀, permutes₁]
  -- Their symmetric functions are single valued, so polynomials by Liouville's theorem.
  have value (l y) : (aeval f (Ψ l)).1 y = aeval (T y) (Ψ l) :=
    comp_aeval_apply f ((Subalgebra.eval y).restrictScalars k) _
  have invariant (l) (γ : deck c) (y) : (aeval f (Ψ l)).1 (γ • y) = (aeval f (Ψ l)).1 y := by
    rw [value, value, ← congrArg (aeval _) (symmetric l (MulAction.toPerm γ)), aeval_rename]
    simp [comp_def, permutes]
  choose holomorphic m growth using fun l ↦ (aeval f (Ψ l)).2
  choose P _ (P_eq : ∀ l y, (aeval f (Ψ l)).1 y = eval (c y) (P l)) using
    fun l ↦ c.exists_eq_eval (holomorphic l) (growth l) (invariant l)
  refine ⟨T, fun l ↦ aeval (fun _ ↦ .X) (P l), permutes, ?_, ?_, fun y ↦ ?_⟩ <;> ext
  · simp [T, f, t, hy₀, value₀]
  · simp [T, f, t, hy₁, value₁]
  · simp [← value, P_eq, polynomial_eval_aeval, comp_def]

/-- Let a polynomial curve `ℓ` start in the base of `p`. The parameters at which it lies in this
base are the base of a universal covering of the line. -/
theorem exists_universalCover_curve (p : UniversalCover σ) (ℓ : σ → ℂ[X])
    (start : Polynomial.eval 0 ∘ ℓ ∈ p.base) :
    ∃ c : UniversalCover Unit, ∀ t, t ∈ c.base ↔ Polynomial.eval (t ()) ∘ ℓ ∈ p.base := by
  let δ := (aeval ℓ p.discr).toMvPolynomial ()
  have δ_eq (t) : eval t δ = eval (Polynomial.eval (t ()) ∘ ℓ) p.discr :=
    (eval_toMvPolynomial ..).trans (polynomial_eval_aeval ..)
  obtain ⟨c, c_eq⟩ := exists_universalCover (ne_zero_of_map ((δ_eq 0).trans_ne start))
  exact ⟨c, by simp [c_eq, δ_eq]⟩

/-- **Over a line a finite cover has the monodromy of an equation.** Let the deck group permute a
finite set `S`, the fibre of a finite cover, and let `x`, `x₁` be points of the cover. Let `Ψ` be
symmetric polynomials in variables indexed by `S`, such as the coefficients of an equation in terms
of its roots, and let `a` be values of these variables. There is a polynomial curve `M = (N, ℓ)`
from `(Ψ a, p x)` to `(Ψ a, p x₁)` such that each loop `t` at `0` with `ℓ ∘ t` in the base permutes
the roots of the equation `N` as it permutes the fibre: for some `γ` the loop `ℓ ∘ t` lifts to a
path `β` from `x` to `γ x`, and `N ∘ t` lifts through `Ψ` to a path `u` from `a` to the `a'` with
`a' (γ s) = a s`. In the statement a pair of points of `ℂ^κ` and `ℂ^σ` is written `Sum.elim`, the
line `ℓ` is `M ∘ .inr`, and the last clause says `M (t r) = (Ψ (u r), p (β r))` for all `r`. -/
theorem exists_curve_same_monodromy (p : UniversalCover σ) {S : Type} [Fintype S]
    [MulAction (deck p) S] (x x₁ : p.Y) {Ψ : κ → MvPolynomial S k}
    (symmetric : ∀ l, (Ψ l).IsSymmetric) (a : S → ℂ) :
    ∃ M : κ ⊕ σ → ℂ[X],
      Polynomial.eval 0 ∘ M = Sum.elim (aeval a ∘ Ψ) (p x) ∧
      Polynomial.eval 1 ∘ M = Sum.elim (aeval a ∘ Ψ) (p x₁) ∧
      ∀ t : Path (0 : ℂ) 0, (∀ r, Polynomial.eval (t r) ∘ M ∘ .inr ∈ p.base) →
        ∃ (γ : deck p) (β : Path x (γ • x)) (a' : S → ℂ) (u : Path a a'),
          (∀ s, a' (γ • s) = a s) ∧
          ∀ r, Polynomial.eval (t r) ∘ M = Sum.elim (aeval (u r) ∘ Ψ) (p (β r)) := by
  -- Let `ℓ` be the line from `p x` to `p x₁`. Map the universal covering `c` of its part in the
  -- base to `Y`, by `i`. Its group acts on `S` through `ρ`.
  obtain ⟨ℓ, start, finish⟩ :
      ∃ ℓ : σ → ℂ[X], p x = Polynomial.eval 0 ∘ ℓ ∧ p x₁ = Polynomial.eval 1 ∘ ℓ :=
    ⟨fun l ↦ .C (p x l) + .X * .C (p x₁ l - p x l), by simp [comp_def], by simp [comp_def]⟩
  have hx : Polynomial.eval 0 ∘ ℓ ∈ p.base := start ▸ p.eval_discr_ne_zero x
  obtain ⟨c, on_curve : ∀ t, t ∈ c.base ↔ Polynomial.eval (t ()) ∘ ℓ ∈ p.base⟩ :=
    p.exists_universalCover_curve ℓ hx
  obtain ⟨y, hy : c y = 0⟩ := c.range_eq.ge ((on_curve 0).2 hx)
  obtain ⟨y₁, hy₁ : c y₁ = 1⟩ := c.range_eq.ge ((on_curve 1).2 (finish ▸ p.eval_discr_ne_zero x₁))
  obtain ⟨i, ρ, i_y, above, moves⟩ : ∃ (i : C(c.Y, p.Y)) (ρ : deck c →* deck p), i y = x ∧
      (∀ y, p (i y) = Polynomial.eval (c y ()) ∘ ℓ) ∧ ∀ γ y, i (γ • y) = ρ γ • i y :=
    p.exists_map c (g := fun t l ↦ (ℓ l).eval (t ())) (by fun_prop)
      (fun y ↦ (on_curve _).1 (c.eval_discr_ne_zero y)) (start.trans (hy ▸ rfl))
  let := MulAction.compHom S ρ
  -- Take the equation `N` of this action, with the list `T` of its roots.
  obtain ⟨T, N, permutes, T_y, T_y₁, N_eq⟩ : ∃ (T : C(c.Y, S → ℂ)) (N : κ → ℂ[X]),
      (∀ γ s y, T (γ • y) (ρ γ • s) = T y s) ∧ T y = a ∧ T y₁ = a ∧
        ∀ y, aeval (T y) ∘ Ψ = Polynomial.eval (c y ()) ∘ N :=
    c.exists_equation_of_action hy hy₁ a symmetric
  refine ⟨Sum.elim N ℓ, by simp [Sum.comp_elim, ← T_y, N_eq, hy, start],
    by simp [Sum.comp_elim, ← T_y₁, N_eq, hy₁, finish], fun t mem ↦ ?_⟩
  -- Lift the loop `t` to a path `g` from `y` to some `γ y`.
  obtain ⟨γ, g, lifts⟩ : ∃ (γ : deck c) (g : Path y (γ • y)), ∀ r, c (g r) () = t r := by
    obtain ⟨g, lifts, g_zero⟩ := c.isCoveringMap.exists_path_lifts
      ⟨fun r ↦ ⟨fun _ ↦ t r, (on_curve _).2 (mem r)⟩, by fun_prop⟩ y (by ext; simp [hy])
    replace lifts (r) : c (g r) () = t r := congr(($lifts r).1 ())
    obtain ⟨γ, g_one⟩ : ∃ γ : deck c, γ • y = g 1 := c.exists_smul_eq (by ext; simp [lifts, hy])
    exact ⟨γ, ⟨g, g_zero, g_one.symm⟩, lifts⟩
  -- The paths `i ∘ g` and `T ∘ g` lie over `ℓ ∘ t` and `N ∘ t`.
  subst i_y T_y
  let β : Path (i y) (ρ γ • i y) := (g.map i.continuous).cast rfl (moves γ y).symm
  refine ⟨ρ γ, β, T (γ • y), g.map T.continuous, (permutes γ · y), fun r ↦ ?_⟩
  simp [β, above, N_eq, lifts, Sum.comp_elim]

/-! ### The theorem -/

/-- **Riemann existence theorem.** Each subgroup `H` of finite index in the fundamental group of
`ℂ^σ ∖ {Δ = 0}` is the stabiliser of a function of moderate growth (holomorphic, of polynomial
growth in `‖p‖` and `1 / |Δ(p)|`) on the universal cover. -/
theorem riemann_existence [Fintype σ] {p : UniversalCover σ} (H : Subgroup (deck p))
    [H.FiniteIndex] :
    ∃ f : p.holomorphic, f.1 ∈ p.moderateGrowth ∧ MulAction.stabilizer (deck p) f = H := by
  -- Take an equation with distinct roots `a`, one for each coset of `H`, and coefficients `b`; the
  -- map `Ψ` from roots to coefficients is a covering off `D = 0`. Take a point `x₁` of the cover.
  -- Let `v` be generic over a field `k` that defines `c = (b, p x₁)` and the discriminant.
  have := Fintype.ofFinite (deck p ⧸ H)
  obtain ⟨_, Ψ, D, symmetric, covering, a, injective, off⟩ :=
    exists_isSymmetric_isCoveringMapOn (deck p ⧸ H)
  let b := aeval a ∘ Ψ
  obtain ⟨x₁⟩ : Nonempty p.Y := inferInstance
  obtain ⟨k, subset, -, -, v, basis⟩ := Complex.exists_subfield_isTranscendenceBasis σ
    (p.discr.coeffs.countable_toSet.union (countable_range (Sum.elim b (p x₁))))
  let c (l) : k := ⟨Sum.elim b (p x₁) l, subset (.inr ⟨l, rfl⟩)⟩
  obtain ⟨Δ, Δ_eq⟩ : ∃ Δ : MvPolynomial σ k, Δ.map (algebraMap k ℂ) = p.discr :=
    mem_range_map_iff_coeffs_subset.2 fun r hr ↦ ⟨⟨r, subset (.inl hr)⟩, rfl⟩
  have ne : Δ ≠ 0 := ne_zero_of_map (Δ_eq ▸ p.discr_ne_zero)
  have hv : v ∈ p.base := (base_eq Δ_eq.symm).ge (mt (basis.1.eq_zero_of_aeval_eq_zero Δ) ne)
  -- Write `v = p x`. Along a curve `M = (N, ℓ)` from `(b, p x)` to `c` the cosets of `H` over `ℓ`
  -- move like the roots of the equation `N`.
  obtain ⟨x, rfl : p x = v⟩ := p.range_eq.ge hv
  obtain ⟨M, start : Polynomial.eval 0 ∘ M = Sum.elim b (p x),
      finish : Polynomial.eval 1 ∘ M = Sum.elim b (p x₁), monodromy⟩ :=
    p.exists_curve_same_monodromy x x₁ symmetric a
  -- Both ends lie off the hypersurface `E = D Δ`. Spread the curve out over a ring `B` that
  -- is finite and étale over `k[p x]` with a polynomial inverted; there `(b, p x)` is `n = (b, z)`.
  let E : MvPolynomial (_ ⊕ σ) k := (D.map (algebraMap ℚ k)).rename .inl * Δ.rename .inr
  have off_iff {η : _ → ℂ} : aeval η E ≠ 0 ↔ aeval (η ∘ .inl) D ≠ 0 ∧ η ∘ .inr ∈ p.base := by
    simp only [E, map_mul, aeval_rename, aeval_map_algebraMap, mul_ne_zero_iff, base_eq Δ_eq.symm,
      mem_ofPred_eq]
  have off_ends (y) : aeval (Sum.elim b (p y)) E ≠ 0 := off_iff.2 ⟨off, p.eval_discr_ne_zero y⟩
  obtain ⟨T, hT, push⟩ := exists_spreading_out_homotopicRel (a := c) finish
    (start ▸ off_ends x) (finish ▸ off_ends x₁)
  obtain ⟨B, z, _, z_eq : B.val ∘ z = p x, contains, etale⟩ :=
    basis.exists_subalgebra_finiteEtaleAway hT
  let n := Sum.elim (algebraMap k B ∘ c ∘ .inl) z
  have n_eq : B.val ∘ n = Polynomial.eval 0 ∘ M := by
    rw [start, ← z_eq, Sum.comp_elim]
    rfl
  -- Let a path `β` from `x` to `γ x` lie over a loop `μ` of points of `B`. Push `μ` into the curve,
  -- to a loop `t` with the monodromy `γ'`: this gives loops `f`, `g` that are homotopic off
  -- `E = 0`.
  refine exists_stabilizer_eq_of_dominated etale z_eq
    fun γ β μ (above : ∀ r, p (β r) = μ r ∘ z) ↦ ?_
  obtain ⟨t, f, g, homotopic : f.HomotopicRel g {0, 1}, sides⟩ := push B contains n n_eq μ
  -- Here `f` is the value of `(b, z)` along `μ`, and `g = M ∘ t`. The loop `ℓ ∘ t` lifts to a path
  -- `β'` from `x` to `γ' x`, and `N ∘ t` lifts to a path `u` of roots from `a` to `a'`.
  obtain ⟨γ', β', a', u, permuted : ∀ s, a' (γ' • s) = a s, lifts⟩ :=
    monodromy t fun r ↦ by simpa [comp_def, sides] using (off_iff.1 (g r).2).2
  have f_eq (r) : (f r).1 = Sum.elim b (p (β r)) := by
    ext (l | l) <;> simp [sides, n, c, above, Subfield.algebraMap_ofSubfield]
  have g_eq (r) : (g r).1 = Sum.elim (aeval (u r) ∘ Ψ) (p (β' r)) :=
    (sides r).2.trans (lifts r)
  -- The loop `ℓ ∘ t` is homotopic to `p ∘ β`, so `γ = γ'`.
  have same : γ • x = γ' • x := p.isCoveringMapOn.eq_of_homotopicRel homotopic (π := (· ∘ .inr))
    (by fun_prop) (fun _ off ↦ (off_iff.1 off).2) β β' (by simp [f_eq]) (by simp [g_eq])
  obtain rfl : γ = γ' := IsCancelSMul.right_cancel _ _ x same
  -- The loop `N ∘ t` is homotopic to a constant, so `γ` fixes the distinct numbers `a`.
  obtain rfl : a = a' := covering.eq_of_homotopicRel homotopic (π := (· ∘ .inl))
    (by fun_prop) (fun _ off ↦ (off_iff.1 off).1) (.refl a) u (by simp [f_eq, b]) (by simp [g_eq])
  exact (MulAction.stabilizer_quotient H).le (injective (permuted _))

end UniversalCover

/-- **Riemann existence for Galois covers.** Let `N` be a normal subgroup of finite index in the
fundamental group of the complex points of `A`, finite étale over `k[z, 1 / Δ]`. It is the
group that fixes finitely many holomorphic functions `t i` on the universal cover, which are all the
roots of a polynomial whose coefficients are complex linear combinations of elements of `A`. -/
theorem ComplexPoint.Cover.riemann_existence_galois {σ A : Type} [Fintype σ] [CommRing A]
    [Algebra k A]
    {z : σ → A} {Δ : MvPolynomial σ k} (B : Cover z Δ) (N : FiniteIndexNormalSubgroup B.group) :
    ∃ (J : Type) (_ : Fintype J) (t : J → B.p.holomorphic),
      (∀ h, (∀ i, h • t i = t i) ↔ h ∈ N) ∧
        ∀ l, (∏ i, (Polynomial.X - Polynomial.C (t i))).coeff l ∈ Submodule.span ℂ
          (range (algebraMap A B.p.holomorphic)) := by
  -- Take the orbit `J` of a function `f` whose stabiliser is `N`.
  have : (N.1.map B.group.subtype).FiniteIndex :=
    ⟨by simp [Subgroup.index_map_subtype, Subgroup.FiniteIndex.index_ne_zero]⟩
  obtain ⟨f, moderate, stabilizer_eq⟩ := B.p.riemann_existence (N.1.map B.group.subtype)
  replace stabilizer_eq : MulAction.stabilizer B.group f = N.1 := by
    rw [← MulAction.stabilizer_subgroupOf, stabilizer_eq]
    exact Subgroup.comap_map_eq_self_of_injective B.group.subtype_injective _
  let J := MulAction.orbit B.group f
  have : Finite J := MulAction.finite_orbit_iff.2 (stabilizer_eq ▸ N.isFiniteIndex')
  have := Fintype.ofFinite J
  -- As `N` is normal, it fixes all translates.
  have fixes (h : B.group) : (∀ i : J, h • i.1 = i) ↔ h ∈ N.1 := by
    refine ⟨fun all ↦ stabilizer_eq.le (all ⟨f, MulAction.mem_orbit_self f⟩), ?_⟩
    rintro mem ⟨_, γ, rfl⟩
    exact smul_mem_fixedPoints_of_normal γ (fun n : N.1 ↦ stabilizer_eq.ge n.2) ⟨h, mem⟩
  refine ⟨J, ‹_›, (↑), fixes, fun l ↦ ?_⟩
  -- The coefficients of the product are moderate and invariant, so they are regular.
  let S := B.p.moderateGrowth.toSubring.comap B.p.holomorphic.val.toRingHom
  have translates : J ⊆ S :=
    range_subset_iff.2 fun γ ↦ B.p.comp_smul_mem_moderateGrowth moderate γ⁻¹
  obtain ⟨mem, invariant⟩ := MulAction.coeff_prod_X_sub_C_orbit_mem translates l
  exact B.mem_span_of_invariant mem invariant
