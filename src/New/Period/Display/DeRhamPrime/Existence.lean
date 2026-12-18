import Lib.Hermitian.Datum.Faithful
import New.Period.Display.DeRhamPrime.SplitPoint

/-!
# Existence of de Rham primes

The study of points modulo `p` needs a prime at which the Shimura variety and its de Rham bundle
have good integral models; this file gives an explicit sufficient condition. Let `𝔤` be a Lie
algebra on `ℤⁿ` with hermitian domain `X` and base point `y₀`, `𝔤'` the sum of its noncompact
factors and `T` the canonical projective models of the congruence quotients of `X`. The de Rham
bundle is flat with fibre `𝔤'`, the adjoint analogue of `H¹_dR` of abelian varieties. A *de Rham
prime* (`DeRhamPrime`) is a large prime of good reduction with three properties. (1) `𝔤` and its
direct factor `𝔤'` split over `ℤ_p`. (2) Near each interior point modulo `p`, some covariant
derivatives of the differentials of the coordinates are an integral basis of the bundle, as `ω, ∇ω`
are on a modular curve. (3) All ratios of the coordinates of `y₀` lie in `ℤ_p`, and its fibre is
split over `ℤ_p`.

**Main result** (`IsSmall.exists_deRhamPrime`), an effective form of a known result (good
reduction and (2) are known for almost all primes). Let `𝔤` be quasi-split at all primes, and let
the level of `T` be deep and its field of definition large, as `IsSmall` asks.
If `ℤ_p` contains all algebraic numbers of degree and
height up to a bound set by `𝔤` and the level, equations and field of `T`, then `p` is a de Rham
prime. Each required object exists over `ℂ` and solves equations of bounded size, so it has a form
with algebraic entries of bounded size, in `ℤ_p`. This is done here for the projection `𝔤 → 𝔤'`; see
`Basis` for (2), `SplitPoint` for (3). Used in `Display.HasReductionAt`.

Reference: Bakker, Shankar, Tsimerman, Integral canonical models of exceptional Shimura varieties,
2024 (arXiv 2405.12392), Prop 7.1; idem, 2025 (arXiv 2511.18206), Conditions 4.1 (almost all primes,
N not explicit).
-/

open Matrix MvPowerSeries Size

noncomputable section

/-- The coordinates of a Hodge cocharacter are `0` or `± 1`. -/
theorem MinusculeChevalleyLattice.natAbs_coweight_le_one {n d : ℕ}
    (H : MinusculeChevalleyLattice n d) (j) : (H.coweight ℤ H.μ j).natAbs ≤ 1 :=
  H.natAbs_coweight_le (fun a ↦ by simpa using H.mem_minuscule (H.simpleRoot a)) j

/-- **A Hodge projection descends from `ℂ` to `ℤ_p`.** Let `H`, `H'` be split Lie lattices. Over `ℂ`
let `E` project `H` onto `H'` as a direct factor, with an inclusion `S` that takes the cocharacter
`μ` of `H'` to that of `H`. Then there is such a pair over `ℤ_p`, under these bounds. On the scale
`σ` each size is at most the next exponent bound, `σ t ≤ σ.dim (t + 1)` (`Absorbs id`); `H` has
dimension at most `σ s`; and `ℤ_p` contains the roots of all nonzero integer polynomials of degree
at most `g = σ (s + 82)` and `ℓ¹`-norm at most `2 ^ g`. Some complex pair has such roots as entries,
which fixes the level `s + 82`. -/
theorem LieLattice.IsHodgeProjection.exists_padicInt {n m d s p : ℕ}
    {H : MinusculeChevalleyLattice n d} {H' : MinusculeChevalleyLattice m d} {E S}
    (h : H.IsHodgeProjection H' (H.coweight ℂ H.μ) E S) {σ : GrowthScale} (hσ : σ.Absorbs id)
    (n_le : n ≤ σ s) [Fact p.Prime] {v : PadicPlace p}
    (split : v.SplitsSmallPolynomials (σ (s + 82))) :
    ∃ E S, H.IsHodgeProjection H' (H.coweight ℤ_[p] H.μ) E S := by
  -- The ranks, the structure constants and the coordinates of the coweights are small.
  have m_le : m ≤ σ s := h.dim_le.trans n_le
  obtain ⟨-, H_le⟩ : H.SizeLE (σ (s + 2)) := H.sizeLE_dim_add_three.mono (by small)
  obtain ⟨-, H'_le⟩ : H'.SizeLE (σ (s + 2)) := H'.sizeLE_dim_add_three.mono (by small)
  have μ_le (j) := (H.natAbs_coweight_le_one j).trans (σ.one_le s)
  have μ'_le (j) := (H'.natAbs_coweight_le_one j).trans (σ.one_le s)
  -- So the entries of the pairs of matrices form a small constructible set. Take a small point `x`.
  let P {K : Type} (x : Fin m × Fin n ⊕ Fin n × Fin m → K) := of fun a i ↦ x (.inl (a, i))
  let Q {K : Type} (x : Fin m × Fin n ⊕ Fin n × Fin m → K) := of fun i a ↦ x (.inr (i, a))
  have determined : IsConstructibleOfSize (σ (s + 40)) ∅
      {x : _ → ℂ | H.IsHodgeProjection H' (H.coweight ℂ H.μ) (P x) (Q x)} := by
    -- The four conditions are formulas in the entries and the structure constants.
    refine .of_agree hσ Set.finite_empty ?_
    simp only [P, Q, isHodgeProjection_iff, isDirectFactor_iff, isHom_iff_forall_col,
      mem_centroid_iff, ad_eq_sum, ← ChevalleyLattice.comp_coweight (Int.castRingHom ℂ),
      Int.coe_castRingHom]
    corresponds
  obtain ⟨x, hx : H.IsHodgeProjection H' (H.coweight ℂ H.μ) (P x) (Q x),
      root : ∀ i, x i ∈ smallPolyRoots (σ (s + 82)) ∅⟩ :=
    determined.exists_mem_smallPolyRoots Set.finite_empty hσ (by simpa using by small)
      ⟨Sum.elim E.uncurry S.uncurry, h⟩
  -- Its entries `y` are `p`-adic integers.
  let f := v.ofPadic.comp PadicInt.Coe.ringHom
  choose y eq using fun i ↦ v.mem_padicInt_iff.1 (split (root i))
  obtain rfl : f ∘ y = x := funext eq
  have injective : Function.Injective f := v.ofPadic.injective.comp Subtype.val_injective
  rw [← H.comp_coweight f] at hx
  exact ⟨P y, Q y, (isHodgeProjection_map_iff injective).1 hx⟩

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ : GrowthScale} {s : ℕ}

/-- **Split primes are de Rham primes.** Let `𝔤` be quasi-split at all primes, and let the level,
equations and field of definition of the canonical tower `T` have size at most `σ s`
(`IsSmall`, which also asks that the level be a multiple of a large factorial and that the field
contain the algebraic numbers of small size).
If `ℤ_p` contains all roots of integer polynomials of degree and logarithmic height at
most `σ (s + 10 ^ 9)`, then `v` is a place of good reduction and `p` is a de Rham prime, for some
dimension `m` of `𝔤'`. The numeral `10 ^ 9` is a round number above the steps
used in the proof. -/
theorem IsSmall.exists_deRhamPrime [T.IsCanonical] (hT : T.IsSmall σ s)
    {p : ℕ} [Fact p.Prime] {v : PadicPlace p} (split : v.SplitsSmallPolynomials (σ (s + 10 ^ 9))) :
    ∃ (_ : T.GoodReduction v) (m : ℕ), Nonempty (T.DeRhamPrime v m) := by
  -- Take a split prime `e`, a split form `H` of `𝔤'`, and a projection over `ℤ_p` from that of `𝔤`
  -- to `H`. The offsets added to `s` only have to suit the lemmas called and to stay below
  -- `10 ^ 9`.
  have hσ := hT.absorbs.id_of_ack
  have n_le : n ≤ σ s := hT.isSmallWithSpecialBasePoint.sizeLE.dim_le
  obtain ⟨r, ⟨e⟩⟩ := hT.exists_splitPrime split
  obtain ⟨m, H, noncompact, frames⟩ := D.exists_hodgeFrame
  obtain ⟨E, S, frame : D.IsHodgeProjection H (hodgeCocharacter D.base) E S⟩ :=
    frames D.basePoint
  let Q := e.splitIso.rationalize.map v.ofPadic
  have hom : e.IsHom D.toLieLattice Q⁻¹.1 :=
    e.isHom_inv.map v.ofPadic
  obtain ⟨proj, incl, isHodgeProjection : e.IsHodgeProjection H (e.coweight ℤ_[p] e.μ) proj incl⟩ :=
    (frame.mul hom (Q.inv_mulVec_eq_iff.2 e.mulVec_hodgeCocharacter)).exists_padicInt hσ n_le
      (split.mono (by omega))
  -- The bound on the characteristic for `H` and the weight are small, and `p` exceeds every small
  -- number.
  have bound_le : H.characteristicBound ≤ σ (s + 11) :=
    H.characteristicBound_le_of_le_dim (frame.dim_le.trans hT.isSmall_baseModel.discrLE.dim_le)
  have weight_le : 4 * n ^ 2 * T.weight ≤ σ (s + 11) := by small [hT.isSmall_baseModel.weight_le]
  -- The base point is split: the ratios of its coordinates are small, so the small roots over them
  -- lie in `ℤ_p`.
  have ratios : HasRatiosIn (smallPolyRoots (σ (s + 10 ^ 4)) ∅) (T.baseModel.θ D.base) := by
    simpa [basePoint, Point.ofCone_coord] using!
      hT.hasRatiosIn_smallPolyRoots (g := 1) le_rfl (one_mem_autDenLE (σ.one_le s))
  have isSplitAt : T.IsSplitAt v H D.basePoint :=
    hT.isSplitAt frame ratios fun _ root ↦
      split (mem_smallPolyRoots_of_subset_smallPolyRoots hσ root subset_rfl)
  exact ⟨r, m, ⟨{
    toSplitPrime := e, hodge := H, noncompact, proj, incl, isHodgeProjection
    isSplitAt
    exists_hodgeFrame := frames
    exists_isAbove := hT.exists_jetChart (split.lt_prime (by omega)) noncompact frames
    characteristicBound_lt := bound_le.trans_lt (split.lt_prime (by omega))
    weight_lt := weight_le.trans_lt (split.lt_prime (by omega)) }⟩⟩

end HermitianDatum.CongruenceTower
