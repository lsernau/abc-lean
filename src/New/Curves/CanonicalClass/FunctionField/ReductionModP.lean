import Lib.GeometricField.Reduction
import Lib.CurveFamily.HodgeBundle
import New.Curves.CanonicalClass.Cover.Volume

/-!
# Reduction of a cover modulo almost all primes

The slope inequality, the height bound for moduli and the canonical class inequality over
`Ω = ℂ(t)^alg` come from bounds with Hodge degrees in fixed weights, which are proved in
characteristic `p` and then carried back (`FunctionField.KappaBound`);
this file reduces the curve for that purpose. The curve is a cover of the line (`BranchedCover`),
given by formulas in finitely many numbers, like `y² = ∏ (x - b i)`. The reduction
(`GeometricField.red`) consists of maps `red p` from `Ω` to `Ω k`, the algebraic closure of `k(t)`
for an algebraically closed field `k = ConstantsMod p` of characteristic `p`. Like the reductions
of `ℤ[1/6, t]`, the maps respect each given sum and product for *almost all* `p`; here this means
for `p` in a set of a fixed ultrafilter (`primeUltrafilter`). A place `v` of `Ω` and a place `w` of
`Ω k` *agree* on a set `B` (`Place.Agree B v w`) if `|a|_v = |red p a|_w` for all `a ∈ B`.

For almost all `p` finitely many numbers satisfy the same small equations as their reductions
(`eventually_sameSmallRelationsAt`). There are two main results. Places that agree on a large finite
set give all small formulas the same absolute values (`exists_eventually_isClose`); so local bounds
pass. The same formulas in the reductions of the numbers define a *copy* of the cover, and the
degrees of the Hodge bundles of the copies tend to those of the cover along the ultrafilter
(`exists_eventually_isCopy`).
-/

open Filter Set Curve Cartier GeometricField NormedLattice Real Size

namespace CanonicalClass

/-! The *size* of a formula (degree at most `g`, coefficients of `ℓ¹`-norm at most `2 ^ g`) is
bounded by a term `g = 𝒮 s` of a fast growing sequence (glossary in `Cover.Defs`).
Shifts of the index, such as `s + 1300`, only count steps of elimination. The set
`graphOn (red p) T` consists of the pairs `(a, red p a)` for `a ∈ T`; it makes the reductions
the partners of the constants, in the sense of `Cover.Copy`. -/

/-- Let `T` be finite. For almost all `p`, reduction commutes with all integer polynomials `P` of
size `g` at once: for all tuples `a` from `T`, the reduction of `P a` is the value of `P` at the
reductions of `a`. The set of the values `P a` is `smallPolyValues g T`. -/
theorem eventually_smallPolyValues_graph_subset {T : Set Ω} (hT : T.Finite) (g : ℕ) :
    ∀ᶠ p in primeUltrafilter,
      smallPolyValues g (graphOn (red p) T) ⊆ graphOn (red p) (smallPolyValues g T) := by
  -- Number the members of `T`. There are finitely many such polynomials in as many variables.
  obtain ⟨n, x, rfl⟩ := hT.fin_embedding
  filter_upwards [finite_setOf_polySizeLE.eventually_all.2 fun P _ ↦ red_hom.map_aeval x P]
    with p commutes a ha
  -- A member is a pair of values of a polynomial `P`, at `x` and at the reductions of `x`.
  rw [graphOn, ← range_comp] at ha
  obtain ⟨P, hP, rfl⟩ := smallPolyValues_pairs.le ha
  exact ⟨P.aeval x, hP.aeval_mem x, Prod.ext rfl (commutes P hP)⟩

/-- For almost all `p` a finite set `T ⊆ Ω` satisfies the same integer equations of size `𝒮 t` as
its reduction (`SameSmallRelationsAt`). -/
theorem eventually_sameSmallRelationsAt {T : Set Ω} (hT : T.Finite) (t : ℕ) :
    ∀ᶠ p in primeUltrafilter, SameSmallRelationsAt 𝒮 (graphOn (red p) T) t := by
  -- For almost all `p`, reduction commutes with the small polynomials and keeps their zeros.
  filter_upwards [eventually_smallPolyValues_graph_subset hT (𝒮 t),
    (ncard_smallPolyValues_le hT).1.eventually_all.2 fun a _ ↦ red_hom.eventually_eq_zero_iff a]
    with p values zero_iff
  refine ⟨absorbs_id, hT.image _, fun _ mem ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := values mem
  exact zero_iff a ha

/-- Let `T ⊆ Ω` be finite and `t` a level, which names the bound `𝒮 t` for degree and height in the
fast growing sequence `Size.𝒮`. There is a finite set `B`, depending on `T` and `t`, such that for
almost all primes `p` the following holds. A place `v` of `Ω` and a place `w` modulo `p` that agree
on `B` are `ε`-close at level `t` for all `ε > 0` (`IsClose`): a quotient of integer polynomials of
size `𝒮 t` has the same absolute value at `T` and at its reduction, up to the factor `exp ε`. -/
theorem exists_eventually_isClose {T : Set Ω} (hT : T.Finite) (t : ℕ) :
    ∃ B : Set Ω, B.Finite ∧ ∀ᶠ p in primeUltrafilter,
      ∀ v w, Place.Agree B v w → ∀ ε > 0, IsClose t ε (graphOn (red p) T) v.abs w.abs := by
  -- Take for `B` the values at `T` of the integer polynomials of size `𝒮 t`.
  refine ⟨_, (ncard_smallPolyValues_le (g := 𝒮 t) hT).1, ?_⟩
  filter_upwards
    [eventually_smallPolyValues_graph_subset hT (𝒮 t), eventually_sameSmallRelationsAt hT t]
    with p values alike v w agree ε pos
  refine { alike with
    pos
    nontrivial := ⟨v.isNontrivial, w.isNontrivial⟩
    isNonarchimedean_or_map_two := ⟨.inl v.isNonarchimedean, .inl w.isNonarchimedean⟩
    trivial_on_nat := .inl fun _ hm ↦ v.abs_natCast (mod_cast hm)
    le {z z'} same := ?_ }
  -- The two fractions are `a / b` and `red a / red b`, for values `a`, `b` of small polynomials on
  -- `T`. These have the sizes of their reductions.
  obtain ⟨_, num_mem, _, den_mem, rfl, rfl⟩ := same.exists_mem_smallPolyValues_eq_div alike
  obtain ⟨a, ha, rfl⟩ := values num_mem
  obtain ⟨b, hb, rfl⟩ := values den_mem
  calc w.abs (red p a / red p b) = v.abs (a / b) := by
        rw [map_div₀, map_div₀, agree a ha, agree b hb]
    _ ≤ exp ε * v.abs (a / b) := le_mul_of_one_le_left (v.abs.nonneg _) (one_le_exp pos.le)

namespace BranchedCover

variable {F : Type} [Field F] [Algebra Ω F] [IsFunctionField Ω F] {N g : ℕ}
  {C : BranchedCover Ω F N g} {T : Set Ω}

variable (C T) in
/-- The cover `C` has a reduction modulo `p` on which the direct image of `ωˡ` has the degree `d l`,
for each `l`. Write the plane equation of `C` as an integer polynomial in members of `T`, of degree
and logarithmic height at most `𝒮 s`. The reduction is a cover in characteristic `p` given by the
same polynomial in the reductions of these members (a *copy*, `IsFreimanCopy`), like
`y² = ∏ (x - b i)` with the `b i` read modulo `p`. The members and their reductions satisfy the same
integer equations up to the far larger bound `𝒮 (s + 1300)`, so that residues and moduli of the two
covers correspond. -/
def HasCopyMod (s : ℕ) (p : Nat.Primes) (d : ℕ → ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Algebra (Ω (ConstantsMod p)) K)
    (_ : IsFunctionField (Ω (ConstantsMod p)) K) (C' : BranchedCover (Ω (ConstantsMod p)) K N g),
    hodgeDegree (ConstantsMod p) C'.x = d ∧ IsFreimanCopy s (s + 1300) (graphOn (red p) T) C C'

variable (hT : T.Finite)
include hT

open IntermediateField Module in
/-- **Hodge degrees converge.** Let `l` be any weight. For almost all `p` let `d p l` be the degree
of the direct image of `ωˡ` on a copy of `C` modulo `p` (`HasCopyMod`). Then `d p l` tends to this
degree on `C`. The proof takes a basis in weight `l`, and more constants and a higher level to hold
it. -/
theorem tendsto_hodgeDegree {s : ℕ} {d : Nat.Primes → ℕ → ℝ}
    (copies : ∀ᶠ p in primeUltrafilter, C.HasCopyMod T s p (d p)) (l : ℕ) :
    Tendsto (d · l) primeUltrafilter (nhds (hodgeDegree ℂ C.x l)) := by
  -- Minus the degree is that of `log V`, for the volume `V` of a basis `φ`. On a copy it is that of
  -- `log V'`, for the partners `φ'` of the `φ i`, and `V = V'` at places that agree on a large set.
  -- As there is a copy, the plane equation is small. So the `φ i` are small fractions over a finite
  -- set `Z` of constants.
  obtain ⟨_, _, _, _, _, _, -, some_copy⟩ := copies.exists
  obtain ⟨r, φ, basis⟩ := exists_isPluricanonicalBasis Ω C.x l
  obtain ⟨Z, -,
      over_Z : ∀ i, φ i ∈ smallFractions (𝒮 (s + l + 15)) (planeGenerators (Z : Set Ω) C.x C.y)⟩ :=
    some_copy.exists_forall_basis_mem_smallFractions (u := s + l)
      (le_add_self.trans 𝒮.strictMono.le_apply) basis
  let V (v : GeometricField.Place) := wedgeNorm Ω (canonicalNorm v.abs C.x l) φ
  -- Reduce `Z` along with `T`, at a level `t` above all numbers in sight. The margin `1300` of
  -- `HasCopyMod` also leaves room for copying a basis and comparing volumes.
  let T' := T ∪ Z
  have hT' : T'.Finite := hT.union Z.finite_toSet
  let t := s + l + 15 + T'.ncard
  have large : t ≤ 𝒮 t := 𝒮.strictMono.le_apply
  have weight : l ≤ 𝒮 t := by omega
  obtain ⟨B, finite, eventually_close⟩ := exists_eventually_isClose hT' (t + 1300)
  suffices ∀ᶠ p in primeUltrafilter, ∃ ψ, (places (ConstantsMod p)).HasDegree ψ (-d p l) ∧
      ∀ v w, Place.Agree B v w → ψ w = log (V v) from tendsto_neg_iff.1
    (tendsto_degree finite (basis.hasDegree_log_wedgeNorm C.transcendental) this)
  filter_upwards [eventually_sameSmallRelationsAt hT' (t + 1300), eventually_close, copies]
    with p alike close ⟨K, _, _, _, C', degree_eq, copy⟩
  -- A copy over `T` is one over `T'`. The partners of the `φ i` are a basis.
  have copy' : IsFreimanCopy t (t + 1300) (graphOn (red p) T') C C' :=
    copy.mono (image_mono subset_union_left) ((ncard_image_le hT').trans (by omega)) alike
  obtain ⟨φ', basis', same⟩ :=
    copy'.exists_isPluricanonicalBasis weight (by grind [graphOn]) over_Z basis
  have rank : r ≤ 𝒮 (t + 5) := copy'.rank_le weight basis
  let V' (w : GeometricField.Place (ConstantsMod p)) :=
    wedgeNorm (Ω (ConstantsMod p)) (canonicalNorm w.abs C'.x l) φ'
  -- Places that agree are `δ`-close for each `δ > 0`, so each volume is at most `exp O(δ)` times
  -- the other.
  have volume_eq (v w) (agree : Place.Agree B v w) : V v = V' w := by
    have near (δ) (hδ : 0 < δ) :
        C.IsCloseFreimanCopy C' t (t + 1300) δ (graphOn (red p) T') v.abs w.abs :=
      { copy', close v w agree δ hδ with }
    have le (δ) (hδ : 0 < δ) : V v ≤ exp (r * (10 * (9 * δ))) * V' w :=
      (near δ hδ).wedgeNorm_canonicalNorm_le rank basis.mem same w.isNonarchimedean weight
    have ge (δ) (hδ : 0 < δ) : V' w ≤ exp (r * (10 * (9 * δ))) * V v :=
      (near δ hδ).symm.wedgeNorm_canonicalNorm_le rank basis'.mem (same · |>.symm)
        v.isNonarchimedean weight
    -- Let `δ` tend to zero.
    exact le_antisymm (by simpa using le_apply_zero le) (by simpa using le_apply_zero ge)
  exact ⟨fun w ↦ log (V' w), degree_eq ▸ basis'.hasDegree_log_wedgeNorm C'.transcendental,
    fun v w agree ↦ by rw [volume_eq v w agree]⟩

variable (C) in
/-- **Reduction of a cover.** Each finite set `T` of constants lies in a finite set `T'` with this
property. For almost all `p` the equation of `C`, read in the reductions of the members of `T'`,
defines a copy (`HasCopyMod`, at a level `t` above any given `s`). Its Hodge degrees `d p l` tend to
the Hodge degree of `C` in each weight `l`. -/
theorem exists_eventually_isCopy (s : ℕ) :
    ∃ T' ⊇ T, T'.Finite ∧ ∃ t ≥ s, ∃ d : Nat.Primes → ℕ → ℝ,
    (∀ l, Tendsto (d · l) primeUltrafilter (nhds (hodgeDegree ℂ C.x l))) ∧
      ∀ᶠ p in primeUltrafilter, C.HasCopyMod T' t p (d p) := by
  -- Add the `b i` and the coefficients of the plane equation `E`, over which `E` is small.
  obtain ⟨E, hE⟩ := exists_isIrreducibleEquation C.transcendental C.y
  let T' := T ∪ range C.b ∪ E.coeffs
  have hT' : T'.Finite := (hT.union (finite_range _)).union E.coeffs.finite_toSet
  let m := s + T'.ncard + E.totalDegree
  have large : m ≤ 𝒮 m := 𝒮.strictMono.le_apply
  -- It suffices to find a copy for almost all `p`, as the Hodge degrees of any copies converge.
  suffices copies : ∀ᶠ p in primeUltrafilter, ∃ d, C.HasCopyMod T' (m + 2) p d by
    obtain ⟨d, copies⟩ := copies.choice
    exact ⟨T', by grind, hT', _, by omega, d, tendsto_hodgeDegree hT' copies, copies⟩
  -- The equation is small over its coefficients. The constants are few, each has its reduction as
  -- a partner, and the two sides satisfy the same equations, up to the margin `1300` of levels
  -- that `HasCopyMod` asks for.
  have small_E : E ∈ smallPolysOver (𝒮 (m + 2)) E.coeffs (Fin 2) :=
    mem_smallPolysOver_coeffs (d := 𝒮 m) (by omega) (by small)
  have few : T'.ncard ≤ 𝒮 (m + 2) := by small [show T'.ncard ≤ 𝒮 m by omega]
  filter_upwards [eventually_sameSmallRelationsAt hT' (m + 2 + 1300)] with p alike
  have paired : range C.b ∪ E.coeffs ⊆ Prod.fst '' graphOn (red p) T' := by grind [graphOn]
  -- So the equation, read in the partners, defines a cover `C'` over a function field `K`.
  obtain ⟨K, _, _, _, C', copy⟩ :=
    C.exists_isFreimanCopy ⟨E, small_E, hE, C.adjoin_eq_top⟩ paired alike
      ((ncard_image_le hT').trans few)
  exact ⟨_, K, _, _, ‹_›, C', rfl, copy⟩

end BranchedCover

end CanonicalClass
