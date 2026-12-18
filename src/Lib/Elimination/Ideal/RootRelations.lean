import Lib.Elimination.Specialization.GenericUpTo
import Lib.Field.Automorphism.Steinitz

/-!
# Linear relations between algebraic functions of bounded degree and height

This file bounds the heights of the linear relations between algebraic functions over a field `k` of
characteristic zero. An element has *size* `g` over a set if it is the value there of an integer
polynomial of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`, and a root of size `g` is a root of
a nonzero such polynomial. *Small* means of size `σ (s + c)`, for a fast growing sequence `σ` and a
numeral `c`. A *small family* (`IsSmallFamily`) is a set `W` of boundedly many small roots over
constants `S ⊆ k` and independent parameters: the generic point of a small variety.

The points of this variety whose coordinates are small roots over `S` are dense up to a small degree
(`IsSmallFamily.exists_placeOver_mapsTo_smallPolyRoots`), and their conjugates over `k` are such
points too. So the coefficients of a linear relation between small polynomials in `W`
(`definingConstants`) solve a linear system in the values at these points, and by Cramer's rule are
small over few small roots
(`IsSmallFamily.exists_finset_mem_smallPolyRoots_of_mem_definingConstants`). If sizes may
serve as exponents one level up (`σ.Absorbs id`), they are small roots
(`IsSmallFamily.definingConstants_subset`). For `k = ℚ` and
`S = ∅` they have small height, so are small fractions on any scale
(`IsSmallFamily.definingConstants_subset_smallFractions`).

This turns bounds for degrees into bounds for heights: an equation of bounded degree is a linear
relation between boundedly many monomials (`IsSmallFamily.exists_mul_mem_smallPolyValues`).

Reference: cf. Weil, Foundations of Algebraic Geometry, 1946, chapter I (fields of definition).
-/

open MvPolynomial Set FunctionField

namespace Size

variable {k K ι ρ : Type*} [Field k] [Field K] [Algebra k K] {σ : GrowthScale} {s t g : ℕ}
  {S : Set k} {W Y : Set K} {a : K}

/-- Let the constants `S` and the algebraically independent elements `τ` number at most `σ.dim s`
together. Then the roots of the nonzero polynomials of size `σ s` over them form a small family of
level `s + 7`. The hypothesis `hσ` on the scale serves to bound their number. -/
theorem isSmallFamily_smallPolyRoots {ι : Type*} [Fintype ι] {τ : ι → K} (hσ : σ.Absorbs id)
    (hτ : AlgebraicIndependent k τ) [Finite S] (card : S.ncard + Fintype.card ι ≤ σ.dim s) :
    IsSmallFamily σ (s + 7) S (smallPolyRoots (σ s) (algebraMap k K '' S ∪ range τ)) := by
  have few : (algebraMap k K '' S ∪ range τ).ncard ≤ σ.dim s := by
    grw [ncard_union_le, ncard_image_le, ncard_range_le_card, card]
  -- Over few elements there are few roots.
  obtain ⟨finite, count : _ ≤ σ (s + 6)⟩ :=
    ncard_le_of_subset_smallPolyRoots hσ (toFinite _) few subset_rfl
  have parameters : Fintype.card ι ≤ σ.dim (s + 7) := by small [le_of_add_le_right card]
  exact .of_algebraicIndependent hτ parameters finite (hσ.le_dim_succ_of_le_size count)
    (smallPolyRoots_mono (σ.mono le_self_add) subset_rfl)

/-! ### Small points are dense -/

section Points

/-- **A place takes roots to roots.** Let a place be finite on `B`, and let `a` be a root of a
polynomial of size `g` over `B` whose leading coefficient has a nonzero value. Then `a` has a value,
which is a root of a nonzero polynomial of size `g` over the values of `B`. -/
theorem _root_.FunctionField.PlaceOver.mem_smallPolyRoots {L : Type*} [Field L] [Algebra k L]
    (π : PlaceOver k K L) {B : Set K} (hB : B ⊆ π.ring) {P} (small : P ∈ smallUnivariatePolys g B)
    (leading : π.toSpecialization P.leadingCoeff ≠ 0) (root : P.IsRoot a) :
    a ∈ π.ring ∧ π.toSpecialization a ∈ smallPolyRoots g (π.toSpecialization '' B) := by
  -- The coefficients lie in the ring of the place and the leading one is a unit, so `a` is
  -- integral.
  have mem : a ∈ π.ring := π.ring.mem_of_root_of_valuation_leadingCoeff_eq_one (φ := .id K)
    (fun i ↦ smallPolyValues_subset_subring hB (polynomial_coeff_mem_smallPolyValues small i))
    (π.valuation_eq_one_iff_toSpecialization_ne_zero.2 leading) root
  exact ⟨mem, π.toSpecialization.map_mem_smallPolyRoots hB mem small leading root⟩

variable [CharZero k]

/-- The places take their values in the algebraic closure `Ω` of `k`. -/
local notation "Ω" => AlgebraicClosure k

/-- **The small points of a variety are dense up to a small degree**: a function of small degree
does not vanish at all of them. *Size* means degree and logarithmic height; the increasing sequences
`σ` and `σ.dim` bound sizes and counts. Let `W` be the coordinates of the generic point: at most
`σ.dim s` roots of polynomials of size `σ s` over `S` and independent parameters (`IsSmallFamily`).
Let `a ≠ 0` have size `σ t` over all of `k` and `W`, where `s ≤ t`. Then `a` has a nonzero value at
some place that is finite on `S` and `W`, and takes `W` to a small point, with coordinates that are
roots of polynomials of size `σ (t + 15)` over `S`. Most of the offset pays for an equation of
`1 / a` over the parameters. -/
theorem IsSmallFamily.exists_placeOver_mapsTo_smallPolyRoots (h : IsSmallFamily σ s S W)
    (le : s ≤ t) (ha : a ∈ smallPolyValues (σ t) (algebraMap k K '' univ ∪ W)) (ne : a ≠ 0) :
    ∃ π : PlaceOver k K Ω, π.toSpecialization a ≠ 0 ∧ algebraMap k K '' S ∪ W ⊆ π.ring ∧
      MapsTo π.toSpecialization W (smallPolyRoots (σ (t + 15)) (algebraMap k Ω '' S)) := by
  -- Over the parameters `b`, let `P` be a common equation of `W` and `Q` an equation of `1 / a`.
  obtain ⟨l, b, free, few, roots⟩ := h.exists_parameters
  let B (U) := algebraMap k K '' U ∪ range b
  have subset : B S ⊆ B univ := by grind
  lift W to Finset K using h.finite
  have card : W.card ≤ σ.dim s := by simpa using h.ncard_le
  obtain ⟨P, P_small, P_ne, P_root : ∀ w ∈ W, P.IsRoot w⟩ :=
    exists_forall_isRoot_of_mem_smallPolyRoots (x := id) (d := σ (t + 12)) roots (by small)
  have root : a ∈ smallPolyRoots (σ (t + 10)) (B univ) :=
    mem_smallPolyRoots_trans h.finite (by small) (mem_smallPolyRoots_of_mem_smallPolyValues ha)
      (roots.trans (smallPolyRoots_mono (σ.mono le) subset))
  obtain ⟨Q, Q_small, Q_ne, Q_root : Q.IsRoot a⁻¹⟩ := inv_mem_smallPolyRoots root
  -- The product `H(b)` of the leading coefficients is not zero at some point `n` of a small grid.
  have P_lead : P.leadingCoeff ∈ smallPolyValues (σ (t + 12)) (B univ) :=
    smallPolyValues_mono le_rfl subset (polynomial_coeff_mem_smallPolyValues P_small _)
  have Q_lead : Q.leadingCoeff ∈ smallPolyValues (σ (t + 12)) (B univ) :=
    polynomial_coeff_mem_smallPolyValues Q_small _
  obtain ⟨H, degree, eq : aeval b H = P.leadingCoeff * Q.leadingCoeff⟩ :=
    mem_smallPolyValues_iff_exists_aeval.1 (mul_mem_smallPolyValues P_lead Q_lead)
  obtain ⟨n, n_le : ∀ i, n i ≤ σ (t + 13), off⟩ := exists_eval_add_natCast_ne_zero
    (ne_zero_of_map (eq.trans_ne (by simp [P_ne, Q_ne])))
    (totalDegree_le_of_mem_smallPolysOver degree) Nat.cast_injective.injOn 0
  -- Take a place `π` over `n`, with the values `z`. It is finite on polynomials in `b`.
  obtain ⟨π, over_n⟩ := (free.specializesOver (algebraMap k Ω ∘ (n ·))).exists_placeOver
  obtain ⟨b_mem, b_value⟩ := forall_and.1 over_n
  let z := π.toSpecialization
  have regular {U} {Y : Set K} (hY : Y ⊆ π.ring) : algebraMap k K '' U ∪ Y ⊆ π.ring :=
    union_subset (image_subset_iff.2 fun c _ ↦ π.algebraMap_mem c) hY
  have on_B {U} : B U ⊆ π.ring := regular (range_subset_iff.2 b_mem)
  -- The value `H(n)` of `H(b)` is not zero, so neither are those of its two factors.
  have product : z (aeval b H) ≠ 0 := by
    rw [π.toSpecialization_aeval b_mem, funext (f := z ∘ b) b_value, Ne,
      aeval_algebraMap_eq_zero_iff]
    simpa using off
  have leading : z P.leadingCoeff ≠ 0 ∧ z Q.leadingCoeff ≠ 0 := by
    rwa [eq, z.map_mul (P_lead.mem_of_subset on_B) (Q_lead.mem_of_subset on_B), mul_ne_zero_iff]
      at product
  -- It takes `W` to roots of `P(n, X)`, and is finite at `a` and `1 / a`.
  choose finite (value : ∀ w ∈ W, z w ∈ smallPolyRoots (σ (t + 12)) (z '' B S)) using
    fun w hw ↦ π.mem_smallPolyRoots on_B P_small leading.1 (P_root w hw)
  have inverse : a⁻¹ ∈ π.ring := (π.mem_smallPolyRoots on_B Q_small leading.2 Q_root).1
  refine ⟨π, z.map_ne_zero (ha.mem_of_subset (regular finite)) inverse ne, regular finite,
    fun w hw ↦ ?_⟩
  -- The values of `S` and `b` are small over `S`.
  refine mem_smallPolyRoots_of_subset_smallPolyValues
    (mem_smallPolyRoots_of_le (value w hw) (by omega)) ?_
  rintro _ ⟨_, ⟨c, hc, rfl⟩ | ⟨i, rfl⟩, rfl⟩ <;> simpa [z, b_value] using by small

/-- **The coefficients of linear relations are small over few small roots.** *Size* means degree and
logarithmic height, and `σ` is a fast growing sequence of bounds. Let `W` be boundedly many roots of
polynomials of size `σ s` over `S` and independent parameters (`IsSmallFamily`). Consider vectors
whose entries are integer polynomials of size `σ t` in `S` and `W`, where `s ≤ t`. Let one of them
be a linear combination over `k` of at most `σ t` independent ones, and let `c` be a coefficient
(`definingConstants`). Then `c` is a root of a nonzero polynomial of size `σ (t + 5)` over `S` and a
set `T` of at most `σ (t + 1)` elements of the algebraic closure of `k`, each a root of one of size
`σ (t + 17)` over `S`. -/
theorem IsSmallFamily.exists_finset_mem_smallPolyRoots_of_mem_definingConstants
    (h : IsSmallFamily σ s S W) (le : s ≤ t) {c : k} (hc : c ∈ definingConstants k (σ t)
      {f : ρ → K | ∀ r, f r ∈ smallPolyValues (σ t) (algebraMap k K '' S ∪ W)}) :
    ∃ T : Finset Ω, T.card ≤ σ (t + 1) ∧ ↑T ⊆ smallPolyRoots (σ (t + 17)) (algebraMap k Ω '' S) ∧
      algebraMap k Ω c ∈ smallPolyRoots (σ (t + 5)) (algebraMap k Ω '' S ∪ T) := by
  -- Evaluate the `v j` at the places `Z` that take `W` to the small roots `R`.
  classical
  obtain ⟨m, hm, v, c, hv, free, hw, i, rfl⟩ := hc
  lift W to Finset K using h.finite
  set B := algebraMap k K '' S ∪ W
  set R := smallPolyRoots (σ (t + 17)) (algebraMap k Ω '' S)
  let Z := {π : PlaceOver k K Ω | B ⊆ π.ring ∧ MapsTo π.toSpecialization W R}
  let z (π : Z) := π.1.toSpecialization
  have linear (π r) (e : Fin m → k) : ∑ j, e j • z π (v j r) = z π (∑ j, e j • v j r) :=
    (π.1.isAlgHomOn.map_sum_smul e fun j _ ↦ (hv j r).mem_of_subset π.2.left).symm
  -- As these places are dense, the values are still independent over `k`.
  have values : LinearIndependent k fun j (p : Z × ρ) ↦ z p.1 (v j p.2) := by
    rw [Fintype.linearIndependent_iff] at free ⊢
    refine fun e zero ↦ free e (funext fun r ↦ by_contra fun ne ↦ ?_)
    have low : ∑ j, e j • v j r ∈ smallPolyValues (σ (t + 2)) (algebraMap k K '' univ ∪ W) := by
      simp only [Algebra.smul_def]
      small [fun j ↦ smallPolyValues_mono le_rfl
        (show B ⊆ algebraMap k K '' univ ∪ W by grind) (hv j r)]
    obtain ⟨π, off, mem⟩ :=
      h.exists_placeOver_mapsTo_smallPolyRoots (by omega) low (by simpa using ne)
    exact off (by simpa [linear] using congrFun zero (⟨π, mem⟩, r))
  -- By Artin's lemma their conjugates are independent over `Ω`. So some minor is not zero.
  obtain ⟨J, det_ne⟩ := linearIndependent_iff_exists_det_ne_zero.1
    (FixedPoints.linearIndependent_smul_pi (G := Gal(Ω/k)) values)
  obtain ⟨g, π, r, minor⟩ : ∃ (g : Fin m → Gal(Ω/k)) (π : Fin m → Z) (r : Fin m → ρ),
      LinearIndependent Ω fun j l ↦ g l (z (π l) (v j (r l))) :=
    ⟨_, _, _, Matrix.linearIndependent_rows_of_det_ne_zero det_ne⟩
  -- It involves `m` conjugates `y l` of places. Let `T` consist of their values on `W`.
  let y (l x) := g l (z (π l) x)
  let T := Finset.univ.image₂ y W
  have few : T.card ≤ σ (t + 1) :=
    (Finset.card_image₂_le ..).trans (by small [(ncard_coe_finset W).ge.trans h.ncard_le])
  have roots : ↑T ⊆ R := Finset.forall_mem_image₂.2 fun l _ w hw ↦
    map_mem_smallPolyRoots (g l).toRingHom.injective (by simp [image_image]) ((π l).2.right hw)
  -- The values of small polynomials are small over `S` and `T`. Apply Cramer's rule.
  have entry (l) {x} (hx : x ∈ smallPolyValues (σ t) B) :
      y l x ∈ smallPolyValues (σ t) (algebraMap k Ω '' S ∪ T) := by
    refine map_mem_smallPolyValues _ ?_ ((z _).map_mem_smallPolyValues (π l).2.left hx)
    rintro _ ⟨_, ⟨c, hc, rfl⟩ | mem, rfl⟩
    · exact .inl ⟨c, hc, by simp [z]⟩
    · exact .inr (Finset.mem_image₂_of_mem (Finset.mem_univ l) mem)
  have right (l) : ∑ j, algebraMap k Ω (c j) * y l (v j (r l)) ∈
      smallPolyValues (σ t) (algebraMap k Ω '' S ∪ T) := by
    simpa [y, ← linear, Algebra.smul_def (A := Ω)] using entry l (hw _)
  exact ⟨T, few, roots,
    mem_smallPolyRoots_of_linearIndependent (by simpa) minor (fun j l ↦ entry l (hv j _)) right i⟩

end Points

/-! ### Small linear relations -/

/-- The constants of definition of a subset of `V'` are among those of the vectors with one entry in
`V'`. -/
theorem _root_.definingConstants_subset_pi {n : ℕ} {V V' : Set K} (subset : V ⊆ V') :
    definingConstants k n V ⊆ definingConstants k n {f : Unit → K | ∀ r, f r ∈ V'} := by
  -- Keep the coefficients `c`, and read each `v i` as a vector `w i` with one entry.
  rintro _ ⟨m, hm, v, c, hv, free, sum_mem, mem⟩
  let w (i) (_ : Unit) := v i
  have sum_entry (r) : (∑ i, c i • w i) r ∈ V' := by simpa [w] using subset sum_mem
  exact ⟨m, hm, w, c, fun i _ ↦ subset (hv i), .of_comp (.proj ()) free, sum_entry, mem⟩

section Absorbs

variable [CharZero k] (h : IsSmallFamily σ s S W) (hσ : σ.Absorbs id) (le : s ≤ t)
include h hσ le

/-- **The constants of definition of a small family are small.** Let `σ` grow fast (`σ.Absorbs id`)
and let `W` be a small family of level `s ≤ t` over `S`. Consider vectors whose entries have size
`σ t` over `S` and `W`. The coefficients that express one by at most `σ t` independent ones are
roots of size `σ (t + 28)` over `S`. -/
theorem IsSmallFamily.definingConstants_pi_subset : definingConstants k (σ t)
    {f : ρ → K | ∀ r, f r ∈ smallPolyValues (σ t) (algebraMap k K '' S ∪ W)} ⊆
      smallPolyRoots (σ (t + 28)) S := fun c hc ↦ by
  -- Such a coefficient is small over `S` and small roots `T` over `S`.
  obtain ⟨T, -, roots, root⟩ := h.exists_finset_mem_smallPolyRoots_of_mem_definingConstants le hc
  exact (map_mem_smallPolyRoots_iff (algebraMap k (AlgebraicClosure k)).injective).1 <|
    mem_smallPolyRoots_of_subset_smallPolyRoots hσ root (union_subset (by small) roots)

/-- The case of one entry: a set of elements of size `σ t` over `S` and `W` has constants of
definition that are roots of size `σ r` over `S`, for `r ≥ t + 28`. -/
theorem IsSmallFamily.definingConstants_subset {V : Set K} {r : ℕ}
    (hV : V ⊆ smallPolyValues (σ t) (algebraMap k K '' S ∪ W)) (large : t + 28 ≤ r := by omega) :
    definingConstants k (σ t) V ⊆ smallPolyRoots (σ r) S :=
  (definingConstants_subset_pi hV).trans <|
    subset_smallPolyRoots_of_le (h.definingConstants_pi_subset hσ le) large

/-- Let `σ` grow fast (`σ.Absorbs id`) and let `W` be a small family of level `s ≤ t` over `S`. The
linear relations over `k` among at most `σ t` integer polynomials of size (degree and logarithmic
height) `σ t` in `W` are spanned by those whose coefficients are roots of size `σ r` over `S`, for
`r ≥ t + 38`. -/
theorem IsSmallFamily.hasSmallLinearRelations {r : ℕ} (large : t + 38 ≤ r := by omega) :
    HasSmallLinearRelations (σ t) (smallPolyRoots (σ r) S) (smallPolyValues (σ t) W) := by
  -- They are spanned by relations that are small over the constants of definition, small roots `U`.
  let U := smallPolyRoots (σ (t + 28)) S
  have constants : definingConstants k (σ t) (smallPolyValues (σ t) W) ⊆ U :=
    h.definingConstants_subset hσ le (smallPolyValues_mono le_rfl subset_union_right)
  have over_U : HasSmallLinearRelations (σ t) (smallPolyValues (σ (t + 3)) U) _ :=
    .of_definingConstants_subset le_rfl (constants.trans (by small))
  refine over_U.mono (fun c hc ↦ ?_) le_rfl
  exact mem_smallPolyRoots_of_subset_smallPolyRoots hσ
    (mem_smallPolyRoots_of_mem_smallPolyValues hc) le_rfl

end Absorbs

/-- **A solvable small system has a small solution.** *Size* means degree and logarithmic height,
and the bounds `σ` grow fast. Let the coefficients and the right sides of a linear system have
equations of size `σ s` over at most `σ.dim s` independent parameters `u`. Let it have at most `σ s`
unknowns. If it has a solution in `k`, then it has one in algebraic numbers with equations of size
`σ (s + 63)`. -/
theorem exists_sum_smul_eq_of_sum_smul_eq [CharZero k] {τ : Type*} [Fintype ι] [Fintype τ]
    {u : τ → K} (hu : AlgebraicIndependent k u) (few : Fintype.card τ ≤ σ.dim s) (hσ : σ.Absorbs id)
    (card : Fintype.card ι ≤ σ s) {v : ι → ρ → K} {b : ρ → K}
    (small : ∀ i a, v i a ∈ smallPolyRoots (σ s) (range u))
    (right : ∀ a, b a ∈ smallPolyRoots (σ s) (range u)) {c : ι → k}
    (eq : ∀ a, ∑ i, c i • v i a = b a) :
    ∃ e : ι → k, (∀ i, e i ∈ smallPolyRoots (σ (s + 63)) ∅) ∧ ∀ a, ∑ i, e i • v i a = b a := by
  -- The roots `W` of this size are a small family. So the vectors over `W` have small constants of
  -- definition, and the system has a solution in these.
  set W := smallPolyRoots (σ s) (range u)
  have family : IsSmallFamily σ (s + 7) (∅ : Set k) W := by
    simpa using isSmallFamily_smallPolyRoots (S := ∅) hσ hu (by simpa)
  let V := {f : ρ → K | ∀ a, f a ∈ smallPolyValues (σ (s + 7)) (algebraMap k K '' ∅ ∪ W)}
  have constants : definingConstants k (σ (s + 7)) V ⊆ smallPolyRoots (σ (s + 63)) ∅ := by
    small [family.definingConstants_pi_subset (ρ := ρ) hσ le_rfl]
  have member {f} (hf : ∀ a, f a ∈ W) : f ∈ V := fun a ↦ mem_smallPolyValues_of_mem (.inr (hf a))
  have solvable : b ∈ Submodule.span k (range v) :=
    (Submodule.mem_span_range_iff_exists_fun k).2 ⟨c, by simpa [funext_iff]⟩
  simpa [funext_iff] using exists_sum_smul_eq_of_definingConstants_subset constants
    zero_mem_smallPolyRoots (by small) (member <| small ·) (member right) solvable

open NumberField in
/-- **Over `ℚ` the coefficients of linear relations are small fractions**, however slowly the bounds
`σ` grow. *Size* means degree and logarithmic height. Let `W` be boundedly many roots of integer
polynomials of size `σ s` in independent parameters (`IsSmallFamily`), and `s ≤ t`. Write an integer
polynomial of size `σ t` in `W` as a rational combination of at most `σ t` linearly independent such
polynomials. Then the coefficients have numerators and denominators at most `2 ^ σ (t + 26)`. -/
theorem IsSmallFamily.definingConstants_subset_smallFractions [CharZero K]
    (h : IsSmallFamily σ s (∅ : Set ℚ) W) (le : s ≤ t) :
    definingConstants ℚ (σ t) (smallPolyValues (σ t) W) ⊆ smallFractions (σ (t + 26)) ∅ := by
  -- Such a number is small over few numbers of small height, so it has small height.
  intro c hc
  obtain ⟨T, card, roots, root⟩ := h.exists_finset_mem_smallPolyRoots_of_mem_definingConstants le
    (definingConstants_subset_pi (by simp) hc)
  simp only [image_empty, empty_union] at roots root
  have height := calc Real.log (max c.num.natAbs c.den)
    _ = absLogHeight₁ (c : AlgebraicClosure ℚ) := (absLogHeight₁_ratCast c).symm
    _ ≤ 2 * σ (t + 5) * (T.card + 1) * (2 * σ (t + 17)) :=
      absLogHeight₁_le_card_mul_of_mem_smallPolyRoots root (by linarith [σ.one_le_cast (t + 17)])
        fun _ hx ↦ absLogHeight₁_le_of_mem_smallPolyRoots_empty (roots hx)
    _ ≤ σ (t + 24) := by small
  have bound : max c.num.natAbs c.den ≤ 2 ^ σ (t + 26) :=
    mod_cast (Real.le_exp_of_log_le height).trans (Real.exp_le_two_pow (by small))
  exact smallFractions_eq_div.ge ⟨_, intCast_mem_smallPolyValues (le_of_max_le_left bound),
    _, natCast_mem_smallPolyValues_of_le_two_pow (le_of_max_le_right bound), c.num_div_den⟩

/-! ### From degrees to heights -/

/-- Let `Y` be part of a small family of level `s ≤ t` (`IsSmallFamily`), so that it has at most
`σ.dim s` members. An element of size (degree and logarithmic height) `σ t` over all of `k` and `Y`
is a `k`-linear combination of at most `σ (t + 2)` integer polynomials of size `σ t` in `Y`. The
proof takes monomials. -/
theorem IsSmallFamily.exists_mem_span_smallPolyValues (h : IsSmallFamily σ s S W) (le : s ≤ t)
    (hY : Y ⊆ W) (ha : a ∈ smallPolyValues (σ t) (algebraMap k K '' univ ∪ Y)) :
    ∃ n ≤ σ (t + 2), ∃ v : Fin n → K,
      (∀ j, v j ∈ smallPolyValues (σ t) Y) ∧ a ∈ Submodule.span k (range v) := by
  obtain ⟨l, card, y, rfl⟩ := h.finite.exists_le_range_eq h.ncard_le hY
  obtain ⟨P, hP, rfl⟩ := mem_smallPolyValues_iff_exists_aeval.1 ha
  have degree := totalDegree_le_of_mem_smallPolysOver hP
  have few : P.support.card ≤ σ (t + 2) := card_support_le_of_totalDegree_le (by small) degree
  -- Number the monomials of `P` by `e`, and let `v` be their values.
  let e := P.support.equivFin.symm
  let v (j) := aeval y (monomial (e j).1 (1 : k))
  have values : MapsTo (aeval y).toLinearMap (basisMonomials _ k '' P.support) (range v) :=
    forall_mem_image.2 fun m hm ↦ ⟨e.symm ⟨m, hm⟩, by simp [v]⟩
  exact ⟨_, few, v, fun j ↦ aeval_monomial_mem_smallPolyValues degree (e j).2,
    Submodule.mapsTo_span values ((basisMonomials _ k).mem_span_repr_support P)⟩

/-- **Degree first, then height.** Let `Y` be part of a small family `W` of level `s ≤ t` over `S`,
and let `a` be an integer polynomial of size (degree and logarithmic height) `σ t` in `S` and `W`.
If `a` has size `σ t` over all of `k` and `Y`, which bounds its degree in `Y` but not its
coefficients, then it is an integer polynomial of size `σ (t + 4)` in `Y` and the roots of size
`σ r` over `S`, for `r ≥ t + 30`. The bounds `σ` grow fast. -/
theorem IsSmallFamily.mem_smallPolyValues_smallPolyRoots [CharZero k] {r : ℕ}
    (h : IsSmallFamily σ s S W) (hσ : σ.Absorbs id) (hY : Y ⊆ W)
    (small : a ∈ smallPolyValues (σ t) (algebraMap k K '' S ∪ W))
    (ha : a ∈ smallPolyValues (σ t) (algebraMap k K '' univ ∪ Y))
    (le : s ≤ t ∧ t + 30 ≤ r := by omega) :
    a ∈ smallPolyValues (σ (t + 4)) (algebraMap k K '' smallPolyRoots (σ r) S ∪ Y) := by
  -- Write `a` in few monomials, with constants of definition as coefficients.
  obtain ⟨n, few, v, mem, spanned⟩ := h.exists_mem_span_smallPolyValues le.1 hY ha
  obtain ⟨c, constant : ∀ j, c j ∈ smallPolyRoots (σ r) S, rfl : ∑ j, c j • v j = a⟩ :=
    exists_sum_smul_eq_of_definingConstants_subset
      (h.definingConstants_subset hσ (by omega) le_rfl le.2) zero_mem_smallPolyRoots (by simpa)
      (hv := by small) (hw := by small) spanned
  simp only [Algebra.smul_def]
  small

/-- **Over `ℚ` a bound for the degree gives one for the height**, however slowly the bounds `σ`
grow. *Size* means degree and logarithmic height. Let `a` and `Y` be boundedly many roots of
integer polynomials of size `σ s` in independent parameters (`IsSmallFamily`). Let `s ≤ t`, and let
`a` have size `σ t` over all of `ℚ` and `Y`, which bounds its degree in `Y` but not its
coefficients. Then `d a` is an integer polynomial of size `σ (t + 32)` in `Y`, for a positive
integer `d ≤ 2 ^ σ (t + 30)`. -/
theorem IsSmallFamily.exists_mul_mem_smallPolyValues [CharZero K]
    (h : IsSmallFamily σ s (∅ : Set ℚ) (insert a Y)) (le : s ≤ t)
    (ha : a ∈ smallPolyValues (σ t) (algebraMap ℚ K '' univ ∪ Y)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2 ^ σ (t + 30) ∧ d * a ∈ smallPolyValues (σ (t + 32)) Y := by
  -- Write `a` in few monomials `v j`, with small fractions as coefficients.
  have subset := subset_insert a Y
  obtain ⟨n, few, v, small, spanned⟩ := h.exists_mem_span_smallPolyValues le subset ha
  obtain ⟨c, fractions : ∀ j, c j ∈ smallFractions (σ (t + 28)) ∅, rfl : ∑ j, c j • v j = a⟩ :=
    exists_sum_smul_eq_of_definingConstants_subset
      (h.definingConstants_subset_smallFractions (t := t + 2) (by omega)) (by small) (by simpa)
      (hv := by small) (hw := by small) spanned
  obtain ⟨_, integer, unit, clears⟩ :=
    exists_common_denom (I := .univ) (g' := σ (t + 30)) (fun j _ ↦ fractions j) (by small)
  obtain ⟨d, d_le, rfl⟩ := mem_smallPolyValues_empty.1 integer
  have numerators (j) : algebraMap ℚ K (d * c j) ∈ smallPolyValues (σ (t + 30)) Y :=
    map_mem_smallPolyValues _ (mapsTo_empty ..) (clears j (by simp))
  have eq : d * ∑ j, c j • v j = ∑ j, algebraMap ℚ K (d * c j) * v j := by
    simp [Finset.mul_sum, Algebra.smul_def, mul_assoc]
  have multiple : d * ∑ j, c j • v j ∈ smallPolyValues (σ (t + 32)) Y := by
    rw [eq]
    small
  -- Change the sign of the common denominator `d` if it is negative.
  refine ⟨d.natAbs, by simpa using unit.ne_zero, d_le, ?_⟩
  obtain ⟨N, rfl | rfl⟩ := d.eq_nat_or_neg
  · simpa using multiple
  · simpa using neg_mem_smallPolyValues multiple

/-! ### Minimal equations -/

/-- **The minimal equation is small.** Let `σ` grow fast (`hσ`), and let `w` have at most `σ.dim s`
coordinates. Suppose that all but one are algebraically independent over `k`, and that the remaining
one has an equation of size (degree and logarithmic height) `σ s` over these and `S ⊆ k`. Then the
relations of `w` over `k` are the multiples of an irreducible polynomial of total degree at most
`σ s`, whose coefficients have equations of size `σ (s + 40)` over `S`. -/
theorem exists_small_irreducible_relation [CharZero k] {κ : Type*} [Fintype ι] [Fintype κ]
    (hσ : σ.Absorbs id) {w : ι → K} (card : Fintype.card ι ≤ σ.dim s) {e : Option κ ≃ ι}
    (free : AlgebraicIndependent k (w ∘ e ∘ some))
    (small : w (e none) ∈ smallPolyRoots (σ s) (algebraMap k K '' S ∪ range (w ∘ e ∘ some))) :
    ∃ Q : MvPolynomial ι k, Irreducible Q ∧ Q.totalDegree ≤ σ s ∧
      (∀ m, Q.coeff m ∈ smallPolyRoots (σ (s + 40)) S) ∧ ∀ P, aeval w P = 0 ↔ Q ∣ P := by
  -- A prime equation `Q` divides a small equation `P`, so it has small degree.
  have relation : HasSmallRelation (σ s) (algebraMap k K '' S) (w ∘ e) :=
    hasSmallRelation_optionElim_iff.2 (.inr small)
  obtain ⟨P, ne, degree, root⟩ := (relation.of_comp e.injective).exists_totalDegree_le
  obtain ⟨Q, prime, minimal : ∀ P, aeval w P = 0 ↔ Q ∣ P⟩ :=
    free.exists_prime_forall_aeval_eq_zero_iff_dvd
      (fun independent ↦ ne (independent.eq_zero_of_aeval_eq_zero P root)) e
  replace degree : Q.totalDegree ≤ σ s :=
    (totalDegree_le_of_dvd_of_isDomain ((minimal P).1 root) ne).trans degree
  -- It is a linear relation among few monomials, so it has a small constant multiple.
  have family : IsSmallFamily σ s S (range w) := .of_algebraicIndependent free
    ((Fintype.card_le_of_injective _ free.injective.of_comp).trans card) (finite_range w) (by small)
    (range_subset_iff.2 <| e.surjective.forall.2 <|
      Option.rec small fun j ↦ mem_smallPolyRoots_of_mem (.inr ⟨j, rfl⟩))
  obtain ⟨c, c_ne, coeff_mem⟩ :=
    (family.hasSmallLinearRelations hσ le_self_add le_rfl).exists_coeff_C_mul_mem
      (aeval w).toLinearMap prime.ne_zero (card_support_le_of_totalDegree_le card degree)
      (fun _ ↦ aeval_monomial_mem_smallPolyValues (degree.trans (by small))) minimal
  have associated : Associated Q (C c * Q) := associated_unit_mul_right _ _ (c_ne.isUnit.map C)
  exact ⟨C c * Q, associated.irreducible prime.irreducible, (totalDegree_mul ..).trans (by simpa),
    coeff_mem, fun P ↦ (minimal P).trans associated.dvd_iff_dvd_left⟩

end Size
