import Lib.Polynomial.Multivariate.TotalDegree
import Lib.Abelian.LogGroup.Basic
import Lib.Elimination.Ideal.ProjectiveNullstellensatz

/-!
# Cosets cut out in bounded degree

This file shows that every coset inside a complete subvariety of a commutative group variety, such
as a closed subvariety of an abelian variety, lies in a coset, still inside it, that has equations
of bounded degree. Let `θ` embed an abelian group `A` in a projective space of dimension at most `d`
over an algebraically closed field `E`. Let `V ⊆ A` have equations that define `θ V` in the whole
projective space, and a complete system of subtraction laws (polynomials that give coordinates of
`P - Q` for `P, Q ∈ V`), all of degree at most `d`. A set is *cut out in degree `e`* if it is the
common zero set, in projective space, of the polynomials of degree at most `e` that vanish on it
(`IsCutOut`).

A coset `P + H ⊆ V` lies in a coset `P + H' ⊆ V` that is cut out, with `H'`, in a degree that
depends only on `d` (`IsCutOut.exists_coset`). The subgroup `H'` is the intersection of the sets
`V - w` and `w - V` over all `w` with `w + H ⊆ V`, whose equations come from elimination.
`Lib.Abelian.LogGroup.Abelian` applies this to the cosets in the effective Faltings theorem.

Reference: Bombieri and Zannier, *Heights of algebraic points on subvarieties of abelian varieties*,
1996, Lemma 2 and its proof.
-/

open MvPolynomial
open scoped LinearAlgebra.Projectivization Pointwise

namespace Projectivization

variable {k E ι κ A : Type} [Field k] [Field E] [Algebra k E] {θ : A ↪ ℙ E (ι → E)} {V : Set A}
  {d : ℕ}

/-! ### Sets cut out in bounded degree -/

variable (θ) in
/-- The affine cone over the set `S`, embedded in projective space by `θ`, without its vertex: all
vectors of homogeneous coordinates of points of `S`. -/
abbrev cone (S : Set A) : Set (ι → E) := {y | ∃ b ∈ S, (θ b).HasCoordinates y}

variable (θ) in
/-- The set `S` is cut out in degree `e`: every nonzero common zero of the polynomials of degree at
most `e` that vanish on the cone over `S` (a point of its closure up to degree `e`) lies in the
cone. -/
def IsCutOut (e : ℕ) (S : Set A) : Prop :=
  ∀ a ≠ 0, Uniform.IsDenseUpToDegree E e a (cone θ S) → a ∈ cone θ S

theorem IsCutOut.mono {e e' : ℕ} {S : Set A} (h : IsCutOut θ e S) (le : e ≤ e') : IsCutOut θ e' S :=
  fun a ha dense => h a ha (dense.mono le subset_rfl)

/-- The intersection of a nonempty family of sets cut out in degree `e` is cut out in degree `e`. -/
theorem IsCutOut.iInter [Nonempty κ] {e : ℕ} {S : κ → Set A} (h : ∀ i, IsCutOut θ e (S i)) :
    IsCutOut θ e (⋂ i, S i) := by
  -- A solution `a` of the equations gives a point of each set, and these points coincide.
  intro a ha dense
  choose b mem has using fun i => h i a ha (dense.mono le_rfl (by grind [Set.mem_iInter]))
  obtain ⟨j⟩ := ‹Nonempty κ›
  exact ⟨b j, Set.mem_iInter.2 fun i => θ.injective ((has i).ext (has j)) ▸ mem i, has j⟩

theorem IsCutOut.inter {e : ℕ} {S T : Set A} (hS : IsCutOut θ e S) (hT : IsCutOut θ e T) :
    IsCutOut θ e (S ∩ T) := by
  rw [Set.inter_eq_iInter]
  exact .iInter (by simp [hS, hT])

/-- If `V` is the zero set in projective space of equations of degree at most `d`, it is cut out in
degree `d`. -/
theorem IsCutOut.of_equations {ρ : κ → MvPolynomial ι k} (degree : ∀ i, (ρ i).totalDegree ≤ d)
    (zero_iff : ∀ y ≠ 0, (∀ i, aeval y (ρ i) = 0) ↔ y ∈ cone θ V) : IsCutOut θ d V := by
  -- Each equation `f`, read over `E`, vanishes on the cone and has degree at most `d`.
  refine fun a ha dense => (zero_iff a ha).1 fun i => ?_
  let f := (ρ i).map (algebraMap k E)
  have same (y : ι → E) : aeval y f = aeval y (ρ i) := aeval_map_algebraMap ..
  have vanishes : f ∈ vanishingIdeal E (cone θ V) := fun y ⟨Q, hQ, has⟩ =>
    (same y).trans ((zero_iff y has.ne_zero).2 ⟨Q, hQ, has⟩ i)
  rw [← same]
  exact dense f vanishes ((totalDegree_map_le ..).trans (degree i))

/-- Over an infinite field, a set cut out in degree `e` is the common zero set of a family of
homogeneous polynomials of degree at most `e`. -/
theorem IsCutOut.exists_forms [Infinite E] {e : ℕ} {S : Set A} (h : IsCutOut θ e S) :
    ∃ (μ : Type) (τ : μ → MvPolynomial ι E), (∀ i, ∃ d, (τ i).IsHomogeneous d) ∧
      (∀ i, (τ i).totalDegree ≤ e) ∧ ∀ a ≠ 0, (∀ i, eval a (τ i) = 0) ↔ a ∈ cone θ S := by
  -- Take the set `I` of all forms of degree at most `e` that vanish on the cone over `S`.
  let I := {p : MvPolynomial ι E | (∃ d, p.IsHomogeneous d) ∧ p.totalDegree ≤ e ∧
    ∀ y ∈ cone θ S, eval y p = 0}
  refine ⟨I, (↑), by grind, by grind, fun a ha => ⟨fun zero => ?_, by grind⟩⟩
  -- A common zero `a` of `I` has to be a zero of each equation `p` of degree at most `e`.
  refine h a ha fun p vanishes degree => ?_
  -- The cone is stable under scalars, so the homogeneous components of `p` vanish on it too.
  have component (n) (hn : n ≤ p.totalDegree) : homogeneousComponent n p ∈ I := by
    have form : (homogeneousComponent n p).IsHomogeneous n := homogeneousComponent_isHomogeneous n p
    refine ⟨⟨n, form⟩, by grw [form.totalDegree_le, hn, degree], fun y ⟨b, hb, has⟩ => ?_⟩
    exact eval_homogeneousComponent_eq_zero_of_smul (fun t ht => vanishes _ ⟨b, hb, has.smul ht⟩) n
  rw [← p.sum_homogeneousComponent, map_sum]
  exact Finset.sum_eq_zero fun n hn => zero ⟨_, component n (Finset.mem_range_succ_iff.1 hn)⟩

/-! ### Maps given by polynomials -/

/-- A nonzero vector `x` gives coordinates of `p` if and only if its `2 × 2` minors with each vector
of a complete system for `p` vanish. -/
theorem IsCompleteSystem.hasCoordinates_iff {p : ℙ E (ι → E)} {v : κ → ι → E} {x : ι → E}
    (h : p.IsCompleteSystem v) (hx : x ≠ 0) :
    p.HasCoordinates x ↔ ∀ j i l, x i * v j l = x l * v j i := by
  -- The minors with coordinates `y` of `p` vanish if and only if `x` is a multiple of `y`.
  have minors_iff {y} (hy : p.HasCoordinates y) :
      p.HasCoordinates x ↔ ∀ i l, x i * y l = x l * y i := by
    rw [← Pi.exists_eq_smul_iff_forall_mul_eq hy.ne_zero]
    constructor
    · exact fun has ↦ (hy.proportional has).imp fun _ ↦ And.right
    · rintro ⟨t, rfl⟩
      exact hy.smul (left_ne_zero_of_smul hx)
  -- Apply this to each nonzero `v j`, and conversely to one of them.
  constructor
  · intro has j
    by_cases! zero : ∀ l, v j l = 0
    · simp [zero]
    · obtain ⟨l, ne⟩ := zero
      exact (minors_iff (h.has j l ne)).1 has
  · intro minors
    obtain ⟨j, l, ne⟩ := h.exists_ne_zero
    exact (minors_iff (h.has j l ne)).2 (minors j)

variable (θ) in
/-- On `V`, in the coordinates of the embedding `θ`, the map `φ` is given by vectors of polynomials
`u j` of degree at most `d`: at each `Q ∈ V` some `u j` is nonzero, and each such `u j` gives
coordinates of `φ Q`. So is a morphism to projective space given by several formulas that together
cover its domain. -/
def HasFormulaOn (V : Set A) (φ : A → A) (d : ℕ) : Prop :=
  ∃ (κ : Type) (u : κ → ι → MvPolynomial ι E), (∀ j l, (u j l).totalDegree ≤ d) ∧
    ∀ Q ∈ V, ∀ y, (θ Q).HasCoordinates y → (θ (φ Q)).IsCompleteSystem fun j l => eval y (u j l)

section Formula

variable {φ : A → A}

/-- Let `E` be algebraically closed, let there be `n` coordinates, and let `V` be cut out in degree
`d`. The image of `V` under a map given by formulas of degree at most `d` is cut out in degree `eⁿ`,
for each `e > ((n + 1) (d + 2))ⁿ⁺¹`. This is the bound that elimination gives. -/
theorem HasFormulaOn.isCutOut_image [Fintype ι] [IsAlgClosed E] (h : HasFormulaOn θ V φ d)
    (hV : IsCutOut θ d V) {e : ℕ}
    (he : ((Fintype.card ι + 1) * (d + 2)) ^ (Fintype.card ι + 1) < e) :
    IsCutOut θ (e ^ Fintype.card ι) (φ '' V) := by
  -- Eliminate `y` from the equations `τ` of `V` and the minors of `a` and `u j y`. As polynomials
  -- `F` in `y` they have coefficients of degree at most `1` in `a`.
  intro a₀ ha₀ dense
  obtain ⟨κ, u, u_le, complete⟩ := h
  obtain ⟨μ, τ, -, τ_le, on_V⟩ := hV.exists_forms
  let lift := MvPolynomial.map (σ := ι) (C (σ := ι) (R := E))
  let F : μ ⊕ κ × ι × ι → _ :=
    Sum.elim (lift ∘ τ) fun (j, i, l) => C (X i) * lift (u j l) - C (X l) * lift (u j i)
  have zero_iff (a y) : (∀ p, eval₂ (eval a) y (F p) = 0) ↔
      (∀ i, eval y (τ i) = 0) ∧ ∀ j i l, a i * eval y (u j l) = a l * eval y (u j i) := by
    simp [F, lift, eval₂_map, show (eval a).comp C = .id E from RingHom.ext eval_C, sub_eq_zero]
  obtain ⟨y, hy, zero⟩ : ∃ y ≠ 0, ∀ p, eval₂ (eval a₀) y (F p) = 0 := by
    refine exists_common_zero_of_projection_equations he ?degree ?linear (dense.mono le_rfl ?image)
    case degree =>
      rintro (i | ⟨j, i, l⟩)
      · exact (totalDegree_map_le ..).trans (τ_le i)
      · exact (totalDegree_sub ..).trans <| by
          simp [lift, (totalDegree_mul ..).trans, (totalDegree_map_le ..).trans, u_le]
    case linear =>
      simp [F, lift, coeff_map, (totalDegree_sub ..).trans, (totalDegree_mul ..).trans]
    case image =>
      -- At coordinates `a` of `φ Q` all coordinates of `Q` are common zeros.
      rintro a ⟨_, ⟨Q, hQ, rfl⟩, ha⟩
      have has := (θ Q).hasCoordinates_rep
      refine ⟨_, has.ne_zero, fun t ht => (zero_iff ..).2 ⟨?_, ?_⟩⟩
      · exact (on_V _ (has.smul ht).ne_zero).2 ⟨Q, hQ, has.smul ht⟩
      · exact ((complete Q hQ _ (has.smul ht)).hasCoordinates_iff ha.ne_zero).1 ha
  -- The common zero `y` gives coordinates of a point `Q` of `V`, and `a₀` gives those of `φ Q`.
  obtain ⟨roots, minors⟩ := (zero_iff a₀ y).1 zero
  obtain ⟨Q, hQ, has⟩ := (on_V y hy).1 roots
  exact ⟨_, ⟨Q, hQ, rfl⟩, ((complete Q hQ y has).hasCoordinates_iff ha₀).2 minors⟩

/-- Let `V` be cut out in degree `d`, and `φ` given on `V` by formulas of degree at most `d`. The
preimage in `V` of a set cut out in degree `e` is cut out in degree `(e + 1) * d`. -/
theorem HasFormulaOn.isCutOut_preimage (h : HasFormulaOn θ V φ d) (hV : IsCutOut θ d V) {e : ℕ}
    {S : Set A} (hS : IsCutOut θ e S) : IsCutOut θ ((e + 1) * d) (V ∩ φ ⁻¹' S) := by
  -- The vector `a` gives a point `P ∈ V`, and some `u j l` does not vanish there.
  intro a ha dense
  obtain ⟨κ, u, u_le, complete⟩ := h
  obtain ⟨P, hP, hPa⟩ := hV a ha (dense.mono (Nat.le_mul_of_pos_left d e.succ_pos) (by grind))
  obtain ⟨j, l, hl⟩ := (complete P hP a hPa).exists_ne_zero
  have has : (θ (φ P)).HasCoordinates fun l => eval a (u j l) :=
    (complete P hP a hPa).has j l hl
  -- The map `u j` takes the cone over the preimage into the cone over `S` and the hyperplane
  -- `X l = 0`. So for an equation `p` of `S` the product `p * X l` vanishes at `u j a`, and
  -- `φ P ∈ S`.
  obtain ⟨b, hb, hba⟩ := hS _ has.ne_zero fun p vanishes degree => by
    have product : aeval (fun l => eval a (u j l)) (p * X l) = 0 := by
      refine dense.polynomialImage (u_le j) le_rfl _ ?_ (by grw [totalDegree_mul, degree]; simp)
      rintro _ ⟨y, ⟨Q, hQ, hy⟩, rfl⟩
      rw [map_mul, aeval_X, mul_eq_zero, or_iff_not_imp_right]
      exact fun ne => vanishes _ ⟨φ Q, hQ.2, (complete Q hQ.1 y hy).has j l ne⟩
    simpa [hl] using product
  exact ⟨P, ⟨hP, by rwa [Set.mem_preimage, θ.injective (has.ext hba)]⟩, hPa⟩

end Formula

/-! ### Cosets -/

variable [AddCommGroup A]

/-- Let the vectors of polynomials `law j`, of degree at most `d`, be a complete system of
subtraction laws on `V`: at each pair `P, Q ∈ V` some law is nonzero, and each such law gives
coordinates of `P - Q`, which need not lie in `V`. Substituting a point `w ∈ V` gives formulas of
degree at most `d` for the maps `Q ↦ Q - w` and `Q ↦ w - Q` on `V`. -/
theorem hasFormulaOn_sub {law : κ → ι → MvPolynomial (ι ⊕ ι) k}
    (complete : ∀ P ∈ V, ∀ Q ∈ V, ∀ x y, (θ P).HasCoordinates x → (θ Q).HasCoordinates y →
      (θ (P - Q)).IsCompleteSystem fun j l => aeval (Sum.elim x y) (law j l))
    (hd : ∀ j l, (law j l).totalDegree ≤ d) {w : A} (hw : w ∈ V) :
    HasFormulaOn θ V (· - w) d ∧ HasFormulaOn θ V (w - ·) d := by
  -- In the laws substitute coordinates `c` of `w`, as constants, for one of the two points, and the
  -- variables `X` for the other. A substitution of degree at most `1` does not raise the degree.
  have substitute {φ : A → A} (s) (linear : ∀ i, totalDegree (s i) ≤ 1)
      (laws : ∀ Q ∈ V, ∀ y, (θ Q).HasCoordinates y →
        (θ (φ Q)).IsCompleteSystem fun j l => aeval (eval y ∘ s) (law j l)) :
      HasFormulaOn θ V φ d := by
    refine ⟨κ, fun j l => aeval s (law j l), fun j l => ?_, ?_⟩
    · grw [totalDegree_aeval_le_mul linear, hd, mul_one]
    · -- Evaluation at `y` commutes with the substitution.
      simpa only [eval_aeval_eq_aeval_eval] using! laws
  let c := (θ w).rep
  have has : (θ w).HasCoordinates c := hasCoordinates_rep _
  constructor
  · refine substitute (Sum.elim X (C ∘ c)) (by simp) fun Q hQ y hy => ?_
    simpa [↓Sum.comp_elim, Function.comp_def] using complete Q hQ w hw y c hy has
  · refine substitute (Sum.elim (C ∘ c) X) (by simp) fun Q hQ y hy => ?_
    simpa [↓Sum.comp_elim, Function.comp_def] using complete w hw Q hQ c y has hy

/-- For `n ≤ d + 1` some `e > ((n + 1) (d + 2))ⁿ⁺¹` has `(eⁿ + 1) (d + 1) ≤ (d + 2) ^ (2 (d + 2)²)`.
This compares the degrees that elimination gives with the one in the effective Faltings theorem. -/
theorem exists_eliminationDegree_le {n : ℕ} (hn : n ≤ d + 1) : ∃ e > ((n + 1) * (d + 2)) ^ (n + 1),
    (e ^ n + 1) * (d + 1) ≤ (d + 2) ^ (2 * (d + 2) ^ 2) := by
  -- Both factors are at most `d + 2`, so take a power of `d + 2` and compare the exponents.
  have step (k) : (d + 2) ^ k < (d + 2) ^ (k + 1) := Nat.pow_lt_pow_succ (by omega)
  have degree : ((n + 1) * (d + 2)) ^ (n + 1) ≤ (d + 2) ^ (2 * (n + 1)) := by
    rw [pow_mul, sq]
    gcongr (?_ * _) ^ _
    omega
  have exponents : (2 * n + 3) * n + 2 ≤ 2 * (d + 2) ^ 2 := by nlinarith
  refine ⟨(d + 2) ^ (2 * n + 3), degree.trans_lt (step _), ?_⟩
  calc (((d + 2) ^ (2 * n + 3)) ^ n + 1) * (d + 1)
    _ ≤ (d + 2) ^ ((2 * n + 3) * n + 2) := by
      rw [← pow_mul, pow_succ]
      exact Nat.mul_le_mul (step _) (by omega)
    _ ≤ (d + 2) ^ (2 * (d + 2) ^ 2) := Nat.pow_le_pow_right (by omega) exponents

/-- **Cosets of bounded degree.** Let the abelian group `A` be embedded in a projective space of
dimension at most `d` over an algebraically closed field. Let `V ⊆ A` be cut out in degree `d`, and
for each `w ∈ V` let the maps `Q ↦ Q - w` and `Q ↦ w - Q` be given on `V` by formulas of degree at
most `d` (`sub`). If `P + H ⊆ V` for a subgroup `H`, there is a subgroup `H' ≥ H` with `P + H' ⊆ V`
such that `H'` and `P + H'` are cut out in degree `(d + 2) ^ (2 * (d + 2) ^ 2)`. -/
theorem IsCutOut.exists_coset [Fintype ι] [IsAlgClosed E] (hV : IsCutOut θ d V)
    (card_le : Fintype.card ι ≤ d + 1)
    (sub : ∀ w ∈ V, HasFormulaOn θ V (· - w) d ∧ HasFormulaOn θ V (w - ·) d)
    {P : A} {H : AddSubgroup A} (hH : ∀ b ∈ H, P + b ∈ V) :
    ∃ H' : AddSubgroup A, H ≤ H' ∧ (∀ b ∈ H', P + b ∈ V) ∧
      IsCutOut θ ((d + 2) ^ (2 * (d + 2) ^ 2)) (H' : Set A) ∧
      IsCutOut θ ((d + 2) ^ (2 * (d + 2) ^ 2)) ((P + ·) '' H') := by
  -- Let `H'` be the stabiliser of the set `W` of the `w` with `w + H ⊆ V`. It is an intersection of
  -- images of `V`, and `P + H'` is its preimage in `V` under the translation by `-P`.
  let W := {w | ∀ h ∈ H, w + h ∈ V}
  let H' := AddAction.stabilizer A W
  have subset (w) (hw : w ∈ W) : w ∈ V := by simpa using hw 0 H.zero_mem
  have stable (w) (hw : w ∈ W) (h) (hh : h ∈ H) : w + h ∈ W :=
    fun _ hh' => add_assoc w .. ▸ hw _ (add_mem hh hh')
  -- A translate of `W` inside `V` lies in `W`: apply the condition at the points of `w + H`.
  have translate_iff (b) : b +ᵥ W ⊆ W ↔ ∀ w ∈ W, w + b ∈ V := by
    rw [Set.vadd_set_subset_iff]
    refine ⟨fun inside w hw => subset _ (by simpa [add_comm] using inside hw), ?_⟩
    intro inside w hw h hh
    simpa [add_rotate b] using inside _ (stable w hw h hh)
  -- The set `W` is fixed by `b` if and only if both `b` and `-b` translate it into itself.
  have mem_iff (b) : b ∈ H' ↔ (∀ w ∈ W, w + b ∈ V) ∧ ∀ w ∈ W, w + -b ∈ V := by
    simp [H', subset_antisymm_iff, Set.subset_vadd_set_iff, translate_iff]
  have inside (b) (hb : b ∈ H') : P + b ∈ V := ((mem_iff b).1 hb).1 P hH
  have coset_eq : (P + ·) '' H' = V ∩ (· - P) ⁻¹' H' := by
    ext Q
    simpa [neg_add_eq_sub] using inside (Q - P)
  obtain ⟨e, large, stated⟩ := exists_eliminationDegree_le card_le
  have cutOut : IsCutOut θ (e ^ Fintype.card ι) (H' : Set A) := by
    have eq_iInter : ↑H' = ⋂ w : W, (· - w.1) '' V ∩ (w.1 - ·) '' V := by
      simp [Set.ext_iff, mem_iff, Set.image_sub_left, Set.image_sub_right, ← sub_eq_add_neg,
        add_comm, forall_and]
    have : Nonempty W := ⟨P, hH⟩
    refine eq_iInter ▸ .iInter fun ⟨w, hw⟩ => .inter ?_ ?_
    · exact (sub w (subset w hw)).1.isCutOut_image hV large
    · exact (sub w (subset w hw)).2.isCutOut_image hV large
  have coset_cutOut : IsCutOut θ ((e ^ Fintype.card ι + 1) * d) ((P + ·) '' H') := coset_eq ▸
    (sub P (subset P hH)).1.isCutOut_preimage hV cutOut
  have le : H ≤ H' := fun h hh =>
    (mem_iff h).2 ⟨fun w hw => hw h hh, fun w hw => hw _ (neg_mem hh)⟩
  exact ⟨H', le, inside, cutOut.mono (by lia), coset_cutOut.mono (by lia)⟩

end Projectivization
