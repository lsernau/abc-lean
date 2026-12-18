import Lib.LinearAlgebra.Subspace.EchelonBasis
import New.Corollaries.ManyTermAbc.Flag
import New.Vojta.TangentVectors.Main

/-!
# Enlarging an osculating space

This file is the middle step of the abc inequality for many terms (`Flag` has the plan and the
glossary): an osculating space, which imitates a span of `x, x', …`, can be enlarged until it is the
hyperplane `H` of sum zero. Let `x` have `n + 1` nonzero coordinates in a number field `F`, sum zero
and no vanishing proper subsum. Let `ℓ ≥ 0` be a threshold for heights, which is also the length of
short vectors, and let `S` be a finite set of primes outside which all `x i` have the same order.
The height `L` that one derivative may add is at least `(n + 1) ℓ` and `N_S + ℓ + n + 1`. Let
`V ∋ x` be maximal among the osculating subspaces of `H`. Then every map `V → H` that has the bounds
of a derivative (`ActsLikeDerivative`) preserves `V` (`le_comap_of_maximal`). Let `e` list the
entries of all reduced echelon bases of `V`.

* If all entries have height at most `ℓ`, then `V = H` (`eq_sumZero_of_height_le`). Suppose `V ≠ H`,
  and let `c` be the coefficients of a linear equation of `V` that fails on `H`. Coordinatewise
  multiplication by `c` maps `V` into `H` and has the bounds of a derivative, so it preserves `V`.
  Then `c` is constant, as otherwise a polynomial in `c` cuts a vanishing subsum out of `x`; and a
  constant `c` gives an equation that holds on `H`.
* The other case cannot occur once `ℓ` exceeds an error term and a small share of `h(x) + N_S`.
  There the short tangent theorem (`exists_ne_zero_isShort`, applied in the main file) gives a
  *short log tangent vector* `u ≠ 0`: it is tangent to the small relations of `e`, and `u / e` is
  bounded like a logarithmic derivative (`IsShort`). The map that sends each basis vector to its
  variation under `u` has the bounds of a derivative, so it preserves `V`. As `u` vanishes at the
  pivots, `u = 0` (`eq_zero_of_isShort`).
-/

open Set Real Module Submodule NumberField IsDedekindDomain AdelicNorm LogTangent Size

namespace VanishingSum

variable {F ι : Type} [Field F] [Fintype ι] {x : ι → F} {V : Submodule F (ι → F)} {ℓ L : ℝ}
  {n : ℕ}

variable (F ι) in
/-- The hyperplane `H` of vectors whose coordinates have sum zero. -/
def sumZero : Submodule F (ι → F) := LinearMap.ker (∑ i, LinearMap.proj i : (ι → F) →ₗ[F] F)

@[simp] theorem mem_sumZero : x ∈ sumZero F ι ↔ ∑ i, x i = 0 := by
  simp [sumZero]

/-- In `n + 1` coordinates all echelon bases of `V` together have at most `(n + 5) ^ (n + 5)`
entries. -/
theorem card_echelonBasis_prod_le (card_eq : Fintype.card ι = n + 1) :
    Fintype.card (EchelonBasis V × Fin (finrank F V) × ι) ≤ (n + 5) ^ (n + 5) :=
  have rank_le : finrank F V ≤ n + 1 := card_eq ▸ V.finrank_le_card
  calc _ ≤ (n + 1) ^ finrank F V * (finrank F V * (n + 1)) := by
        grw [Fintype.card_prod, Fintype.card_le_of_injective _ EchelonBasis.pivot_injective]
        simp [card_eq]
    _ ≤ (n + 5) ^ (n + 3) * ((n + 5) * (n + 5)) := by gcongr <;> omega
    _ = _ := by ring

/-!
### Multiplication maps and endomorphisms of tangent vectors

The first map is coordinatewise multiplication by a vector `c`; the second, `endOfTangentVector`,
comes from a tangent vector `u` at `echelonPoint V`. An integer polynomial has *size* `g` if its
degree is at most `g` and the absolute values of its coefficients sum to at most `2 ^ g`
(`PolySizeLE`). The hypothesis `tangent` says that `u` is tangent to the *small relations* of the
entries, those of size `card ι + 3`. This size covers the relations that are used: the changes from
one echelon basis to another, the coordinate sum of each row, and the entries that are zero.
-/

variable (mem : x ∈ V) (subsum : ∀ I : Finset ι, I.Nonempty → I ≠ .univ → ∑ i ∈ I, x i ≠ 0)

include mem subsum in
/-- Let `V` consist of vectors with sum zero, among them `x` with no vanishing proper subsum. If
coordinatewise multiplication by `c` maps `V` into itself, then all coordinates of `c` are equal. -/
theorem apply_eq_of_le_comap (le : V ≤ sumZero F ι) {c : ι → F}
    (stable : V ≤ V.comap (.mulLeft F c)) (i j : ι) :
    c i = c j := by
  -- A polynomial in `c` preserves `V` too, and one leaves only the terms of `x` where `c = c j`.
  classical
  obtain ⟨P, hP⟩ :=
    (Polynomial.exists_eval_eq_iff c fun k ↦ if c k = c j then 1 else 0).2 (by simp +contextual)
  have vanishes : ∑ k with c k = c j, x k = 0 := by
    simpa [Finset.sum_filter, hP] using le (P.aeval_apply_smul_mem_of_le_comap' mem c stable)
  by_contra ne
  exact subsum _ ⟨j, by simp⟩ (fun eq ↦ ne (by simpa using eq.ge (Finset.mem_univ i))) vanishes

variable {u : EchelonBasis V × Fin (finrank F V) × ι → F} (b b' : EchelonBasis V)

variable (u) in
/-- The *endomorphism of a tangent vector* `u` at `echelonPoint V`: the map
`y ↦ ∑ a, y (pivot a) • u (b, a, ·)`, which takes the row `a` of the basis `b` to its derivative
`u (b, a, ·)`. It represents `u` in the tangent space `Hom (V, F ^ ι ⧸ V)` of the Grassmannian. -/
noncomputable def endOfTangentVector : End F (ι → F) :=
  ∑ a, (LinearMap.proj (b.pivot a)).smulRight fun i ↦ u (b, a, i)

omit [Fintype ι] in
theorem endOfTangentVector_row (a) : endOfTangentVector u b (b.row a) = fun i ↦ u (b, a, i) := by
  simp [endOfTangentVector, b.row_pivot]

variable (tangent : u ∈ relationTangentSpace (Fintype.card ι + 3) (echelonPoint V))

include tangent in
open MvPolynomial in
/-- Change of the echelon basis. Let `u` be tangent to the relations of size `card ι + 3` of the
echelon entries. On the row `a` of `b`, the maps `endOfTangentVector u b` and
`endOfTangentVector u b'` differ by the combination of the rows of `b'` whose coefficients are the
entries of `u (b, a, ·)` at the pivots of `b'`. -/
theorem endOfTangentVector_sub_apply (a : Fin (finrank F V)) :
    (endOfTangentVector u b - endOfTangentVector u b') (b.row a) =
      ∑ a', u (b, a, b'.pivot a') • b'.row a' := by
  -- Differentiate the expansion `P` of the row in the basis `b'` by Leibniz's rule.
  ext i
  let P : MvPolynomial _ ℤ := ∑ a', X (b, a, b'.pivot a') * X (b', a', i)
  have size : PolySizeLE (1 + 1 + _) P :=
    mem_smallPolyValues_range_X.1 <| sum_mem_smallPolyValues_add_card fun a' _ ↦
    mul_mem_smallPolyValues_add (mem_smallPolyValues_self le_rfl ⟨_,
      rfl⟩) (mem_smallPolyValues_self le_rfl ⟨_, rfl⟩)
  have value : echelonPoint V (b, a, i) = aeval (echelonPoint V ∘ id) P := by
    simpa [P, echelonPoint] using congrFun (b'.eq_sum _ (b.mem a)) i
  have leibniz : u (b, a, i) =
      ∑ a', (u (b, a, b'.pivot a') * b'.row a' i + b.row a (b'.pivot a') * u (b', a', i)) := by
    simpa [P, derivAlong_mul] using!
      apply_eq_derivAlong_of_lt tangent size
        (by simpa using by linarith [V.finrank_le_card]) value
  rw [LinearMap.sub_apply, endOfTangentVector_row, Pi.sub_apply, leibniz]
  simp [endOfTangentVector, Finset.sum_add_distrib]

include tangent in
/-- Modulo `V` the map does not depend on the echelon basis. -/
theorem le_comap_endOfTangentVector_sub :
    V ≤ V.comap (endOfTangentVector u b - endOfTangentVector u b') :=
  b.le_iff.2 fun a ↦ mem_comap.2 <| by
    rw [endOfTangentVector_sub_apply b b' tangent]
    exact b'.sum_smul_mem _

/-! ### Bounds at the places -/

variable [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} (hx : ∀ i, x i ≠ 0) (hℓ : 0 ≤ ℓ)
  (finite : S.Finite) (equal : ∀ v ∉ S, ∀ i j, v.valuation F (x i) = v.valuation F (x j))
  (hL : truncatedCount S + (ℓ + Fintype.card ι) ≤ L) (short : IsShort (echelonPoint V) ℓ u)
include hx hℓ

include tangent finite equal hL short in
/-- A tangent vector `u` to the Grassmannian at `V` with at most simple poles is bounded like a
derivative. Let `u` be tangent to the small relations of the entries `e` of all echelon bases of `V`
(`tangent`), with `u / e` bounded like a logarithmic derivative at the primes and by `exp ℓ` at
infinity (`IsShort`). Let all `x i` have the same order at the primes outside `S`. Consider the map
`V → F ^ ι ⧸ V` that sends each row of `b` to its variation under `u` (`endOfTangentVector`). Its
log operator norms, for the norm `max |y i / x i|`, have mean at most `N_S + ℓ + card ι ≤ L`. Here
`N_S = ∑_{v ∈ S} log N v / [F : ℚ]` pays for a simple pole at each prime of `S`, and `card ι` for
the sum over the rows at infinity. -/
theorem actsLikeDerivative_endOfTangentVector :
    ActsLikeDerivative x L V (endOfTangentVector u b) := by
  -- The factor is `exp σ = 1 / |π|` at the primes of `S` and `exp (ℓ + card ι)` at infinity.
  let σ := (Place.finite '' S).indicator Place.valueGroupStep
  have poles : IsEffectiveOfDegreeLE (truncatedCount S) σ :=
    isEffectiveOfDegreeLE_indicator_valueGroupStep finite
  refine ⟨σ + fun w : Place F ↦ (ℓ + Fintype.card ι) * w.arch,
    (poles.add (isEffectiveOfDegreeLE_arch.const_mul (by positivity))).mono (by simpa),
    fun w y hy ↦ ?_⟩
  -- At a place take an echelon basis `b'`, with rows `e` and pivots `p`, that is integral for the
  -- box of `x`: `|e a i| ≤ |x i| / |x (p a)|`. The change of the basis changes the image by a
  -- vector of `V`.
  have pos (i) : 0 < w.abs (x i) := w.abs.pos (hx i)
  obtain ⟨b', integral⟩ := V.exists_echelonBasis_entry_le_weight_div w.abs pos
  let p := b'.pivot
  set B := weightedSupNorm x w y
  refine ⟨(endOfTangentVector u b' - endOfTangentVector u b) y,
    le_comap_endOfTangentVector_sub b' b tangent hy,
    (weightedSupNorm_le_iff hx).2 fun i ↦ ?_⟩
  -- The derivatives `u = e · (u / e)` of the entries satisfy the same bound, up to the factor `ρ`.
  let ρ := exp (σ w) * exp (w.arch * ℓ)
  let ξ := u / echelonPoint V
  have entry_le (a) : w.abs (u (b', a, i)) ≤ w.abs (x i) / w.abs (x (p a)) * ρ := by
    have cancel : b'.row a i * ξ (b', a, i) = u (b', a, i) :=
      mul_div_cancel_of_imp' (apply_eq_zero_of_eq_zero tangent (by omega) (b', a, i))
    rw [← cancel]
    by_cases! paid : w.valueGroupStep = σ w
    · -- On `S` and at infinity use that `u / e` has at most a simple pole.
      have simple_pole : w.abs (ξ (b', a, i)) ≤ ρ := by
        grw [abs_le_exp_valueGroupStep_mul_logTangentNorm, short w, paid]
      grw [map_mul, simple_pole, integral]
    -- At a prime `v ∉ S` all `x j` have one size. So `e` is integral, and its derivative has no
    -- pole.
    obtain ⟨v, rfl, hv⟩ : ∃ v, w = .finite v ∧ v ∉ S := by
      cases w <;> simp_all [σ, indicator]
    have one : (Place.finite v).abs (x i) / (Place.finite v).abs (x (p a)) = 1 := by
      simp [div_eq_one_iff_eq (pos _).ne', le_antisymm_iff, Place.abs_finite_le_iff, equal v hv _ i]
    calc _ ≤ logTangentNorm (echelonPoint V) (.finite v) ξ :=
          abs_mul_le_logTangentNorm (l := (b', a, i)) ((integral a i).trans_eq one)
      _ ≤ _ := by simpa [one, ρ, σ, hv] using short (.finite v)
  have term_le (a) := calc w.abs (y (p a) * u (b', a, i))
    _ ≤ w.abs (x (p a)) * B * (w.abs (x i) / w.abs (x (p a)) * ρ) := by
        grw [map_mul, entry_le, abs_le_mul_weightedSupNorm hx (p a)]
    _ = w.abs (x i) * (ρ * B) := by field [(pos _).ne']
  -- Add up the terms.
  calc _ = w.abs (∑ a, y (p a) * u (b', a, i)) := by simp [p, endOfTangentVector]
    _ ≤ finrank F V ^ w.arch * (w.abs (x i) * (ρ * B)) := by
        simpa using w.abs.sum_le_card_pow_arch_mul (s := .univ)
          (by positivity [pos i]) fun a _ ↦ term_le a
    _ ≤ w.abs (x i) * (exp (σ w + (ℓ + Fintype.card ι) * w.arch) * B) := by
        grw [V.finrank_le_card, w.natCast_pow_arch_le, add_mul, exp_add, exp_add, mul_comm ℓ]
        exact le_of_eq (by ring)

/-!
### Maximal osculating spaces

The two theorems below assume that `x` has nonzero coordinates (`hx`), that `0 ≤ ℓ` (`hℓ`) and that
`V` is a maximal osculating subspace of `H` (`maximal`).
-/

variable (maximal : Maximal (fun W ↦ W ≤ sumZero F ι ∧ IsOsculating x L W) V)
include maximal

include mem subsum in
/-- **The case of small height.** Let `x` have `n + 1` nonzero coordinates and no vanishing proper
subsum. Let `V ∋ x` be maximal among the subspaces of the hyperplane `H` of sum zero that are
osculating (`IsOsculating`: like a span of `x, x', …`, where one derivative may add the height
`L ≥ (n + 1) ℓ`), with `ℓ ≥ 0`. If the entries of all reduced echelon bases of `V` have height at
most `ℓ`, then `V = H`. The height `L` allows for multiplication by `n + 1` numbers of height at
most `ℓ`. -/
theorem eq_sumZero_of_height_le (room : Fintype.card ι * ℓ ≤ L)
    (low : ∀ l, absLogHeight₁ (echelonPoint V l) ≤ ℓ) : V = sumZero F ι := by
  -- Let `y` have sum zero. Suppose that it violates the equation `c` of `V` that gives a coordinate
  -- `l` by those at the pivots.
  classical
  obtain ⟨b⟩ := V.nonempty_echelonBasis
  refine maximal.prop.1.antisymm fun y hy ↦ ?_
  suffices ∑ a, y (b.pivot a) • b.row a = y from this ▸ b.sum_smul_mem _
  ext l
  by_contra violates
  let c : ι → F := ∑ a, Pi.single (b.pivot a) (b.row a l) - Pi.single l 1
  have equation (v : ι → F) : c ⬝ᵥ v = (∑ a, v (b.pivot a) • b.row a) l - v l := by
    simp [c, sum_dotProduct, mul_comm]
  have inside : V ≤ (sumZero F ι).comap (.mulLeft F c) := fun v hv ↦
    mem_sumZero.2 ((equation v).trans (by rw [← b.eq_sum v hv, sub_self]))
  -- Its coefficients are `0`, `-1` or entries of the basis. Their heights bound them at each place.
  have injective : b.pivot.Injective := fun a _ eq ↦ by
    simpa [b.row_pivot] using congrArg (b.row a) eq.symm
  have outside (a) : b.pivot a ≠ l := fun eq ↦ violates (by simp [← eq, b.row_pivot])
  have height_le (i) : absLogHeight₁ (c i) ≤ ℓ := by
    by_cases! pivot : ∃ a, i = b.pivot a
    · obtain ⟨a, rfl⟩ := pivot
      simpa [c, Pi.single_apply, injective.eq_iff, outside] using! low (b, a, l)
    · simpa [c, Pi.single_apply, pivot, apply_ite absLogHeight₁] using hℓ
  obtain ⟨β, cost, bound⟩ := exists_isEffectiveOfDegreeLE_abs_le c
  have sum_le : affineAbsLogHeight c ≤ L := by
    grw [affineAbsLogHeight_le_sum, height_le]
    simpa
  have norm_le (w v) : weightedSupNorm x w (c * v) ≤ exp (β w) * weightedSupNorm x w v :=
    (weightedSupNorm_le_iff hx).2 fun i ↦ by
      grw [mul_left_comm, ← abs_le_mul_weightedSupNorm hx, ← bound w i, ← map_mul, Pi.mul_apply]
  -- So multiplication by `c` preserves `V`, and `c` is a multiple of the equation `∑ i, y i = 0`.
  have stable : V ≤ V.comap (.mulLeft F c) := le_comap_of_maximal maximal inside
    ⟨β, cost.mono sum_le, fun w v _ ↦ ⟨0, zero_mem _, by simpa using norm_le w v⟩⟩
  have scalar (i) : c i = c l := apply_eq_of_le_comap mem subsum maximal.prop.1 stable i l
  have satisfies : c ⬝ᵥ y = 0 := by simp [dotProduct, scalar, ← Finset.mul_sum, mem_sumZero.1 hy]
  exact violates (by rwa [equation, sub_eq_zero] at satisfies)

include tangent finite equal hL short in
open MvPolynomial in
/-- **No short log tangent vector at a maximal osculating space.** Let `x` have nonzero coordinates,
of the same order at each prime outside `S`. Let `V` be maximal among the subspaces of the
hyperplane `H` of sum zero that are osculating (`IsOsculating`), where one derivative may add
`L ≥ N_S + ℓ + card ι`, with `N_S = ∑_{v ∈ S} log N v / [F : ℚ]`. Let `u` be tangent to the
relations of size `card ι + 3` among the echelon entries `e` of `V` (`tangent`). Let it be short
(`short`): at each prime `u l / e l - θ · ord (e l)` is integral for some `θ` with at most a simple
pole, and `|u l / e l| ≤ exp ℓ` at infinity. Then `u = 0`. Indeed `endOfTangentVector u b` preserves
`V` by maximality, so the variation of a row lies in `V`; and it vanishes at the pivots, where the
entries are `0` or `1`. -/
theorem eq_zero_of_isShort : u = 0 := by
  ext ⟨b, a, i⟩
  -- The sum `P` of a row vanishes, so its derivative does.
  have inside : V ≤ (sumZero F ι).comap (endOfTangentVector u b) := by
    refine b.le_iff.2 fun a' ↦ ?_
    let P : MvPolynomial _ ℤ := ∑ j : ι, X (b, a', j)
    have size : PolySizeLE (Fintype.card ι + 3) P :=
      mem_smallPolyValues_range_X.1 <| add_comm 3 _ ▸
      sum_mem_smallPolyValues_add_card fun j _ ↦ mem_smallPolyValues_self (by omega) ⟨_, rfl⟩
    have value : aeval (echelonPoint V) P = 0 := by
      simpa [P] using! mem_sumZero.1 (maximal.prop.1 (b.mem a'))
    simpa [endOfTangentVector_row, P] using! mem_relationTangentSpace.1 tangent P size value
  -- So the map preserves `V`. The derivative of a row, being in `V`, is the combination of the rows
  -- with its entries at the pivots. This is the difference of the map of `b` with itself, so zero.
  have stable : V ≤ V.comap (endOfTangentVector u b) := le_comap_of_maximal maximal inside
    (actsLikeDerivative_endOfTangentVector b tangent hx hℓ finite equal hL short)
  have mem : (fun i ↦ u (b, a, i)) ∈ V := by simpa [endOfTangentVector_row] using stable (b.mem a)
  calc u (b, a, i) = (∑ a', u (b, a, b.pivot a') • b.row a') i := congrFun (b.eq_sum _ mem) i
    _ = 0 := by
      rw [← endOfTangentVector_sub_apply b b tangent, sub_self, LinearMap.zero_apply, Pi.zero_apply]

end VanishingSum
