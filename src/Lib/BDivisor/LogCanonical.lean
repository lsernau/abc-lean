import Lib.BDivisor.Model
import Lib.BDivisor.Duality
import Lib.Birational.BaseChange
import Lib.Complex.Variety.EtaleModelExistence
import Lib.Pluricanonical.Transport
import Lib.Resolution.LogExtension
import Lib.Valuation.Gauss.ValuationRing

/-!
# Sections of multiples of the log canonical divisor

Let `K / k` be a function field of dimension `n` in characteristic zero, `z` a transcendence basis,
and `Δ` a set of valuation rings, the boundary. In the expression `K + Δ` the letter `K` means the
canonical divisor: the coefficient of `K + Δ` at a prime divisor is the order of `dz`, plus one on
`Δ`. This file studies the functions with poles at most `m (K + Δ) + X` at all prime divisors, for a
b-divisor `X` (a `ℚ`-Cartier divisor on some model). Over a larger field of constants they are
linear combinations of such functions over `k` (`logCanonicalSections_subset_span`). If each
member of `Δ` is a pole of one of finitely many functions, it is enough to test the
poles on one projective model (`exists_sections_hull_subset`). Both results are used for the
positivity of `K + Δ` in `New.Curves.SharpMordell.MilnorWood.Pseudoeffective`. For
`MilnorWood.Halving` the file also proves one half of the local Riemann–Hurwitz formula,
`ord_O dz + 1 ≤ e (ord_P dz + 1)`, for a prime divisor `O` over `P` with the ramification index `e`
(`canonicalOrder_add_one_le`).
-/

open Set

namespace FunctionField

open CartierBDivisor

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {z : Fin n → K}
  {Δ : Set (ValuationSubring K)} {X : CartierBDivisor k K} {c : ℝ}

variable (z Δ) in
/-- The sections of `m (K + Δ) + X`: at the valuation `w = exp (-ord)` of each prime divisor, the
order `log (w f)` of the pole is at most the coefficient of `X` plus `m` times the order of `dz` as
a form with logarithmic poles along `Δ`. The class `K + Δ` need not be a Cartier b-divisor. -/
def logCanonicalSections (m : ℕ) (X : CartierBDivisor k K) : Set K :=
  {f | ∀ O, IsDivisorial k O → (O.realValuation k).1 f ≤
    Real.exp (m * logCanonicalOrder k z Δ O + X (O.realValuation k))}

/-- The product of a section of `H` and one of `m (K + Δ) + X - H` is a section of
`m (K + Δ) + X`. -/
theorem mul_mem_logCanonicalSections {m : ℕ} {H : CartierBDivisor k K} {s f : K}
    (hs : s ∈ H.sections)
    (hf : f ∈ logCanonicalSections z Δ m (X - H)) : s * f ∈ logCanonicalSections z Δ m X := by
  intro O prime
  rw [map_mul, NNReal.coe_mul]
  grw [mem_sections.1 hs, hf O prime]
  simp [← Real.exp_add, add_sub_assoc']

/-- **Rounding.** A number below the order of `dz` plus one, and an integer if `O ∉ Δ`, is at most
the coefficient of `K + Δ`. -/
theorem le_logCanonicalOrder_of_lt {O} (lt : c < canonicalOrder k z O + 1)
    (integral : O ∉ Δ → c ∈ (⊥ : Subring ℝ)) : c ≤ logCanonicalOrder k z Δ O := by
  by_cases on : O ∈ Δ
  · simpa [logCanonicalOrder_of_mem on] using lt.le
  obtain ⟨x, rfl : (x : ℝ) = c⟩ := Subring.mem_bot.1 (integral on)
  have le : x ≤ canonicalOrder k z O := Int.lt_add_one_iff.1 (mod_cast lt)
  simpa [logCanonicalOrder, on] using le

section Coordinates

variable [CharZero k] [Algebra.EssFiniteType k K] (hz : IsTranscendenceBasis k z) {m : ℕ}
include hz

/-- At a prime divisor, the top form `dz = dz₁ ∧ ⋯ ∧ dzₙ` has a pole of order at most `2 n` times
the largest order of a pole of the coordinates `z i`. -/
theorem neg_canonicalOrder_le_mul_coeff {O : ValuationSubring K} (hO : IsDivisorial k O) :
    -canonicalOrder k z O ≤ 2 * n * poleDivisor k z (O.realValuation k) := by
  -- Let `x a` be largest at `O` among `1` and the `z i`. Then `dz / x a ^ (2 n)` is regular.
  have := hO.isDiscreteValuationRing
  let x (a : Option (Fin n)) := a.elim 1 z
  obtain ⟨a, ne, largest⟩ := exists_ne_zero_forall_map_le (O.realValuation k).1 (c := x)
    (Function.ne_iff.2 ⟨none, one_ne_zero⟩)
  have cancels (b) : (x a)⁻¹ * x b ∈ O := by
    rw [← valuationSubring_realValuation hO.isOver]
    simpa [inv_mul_le_one₀, pos_iff_ne_zero, ne] using largest b
  have regular : (x a)⁻¹ ^ (2 * n) ∈ formsAt k ∅ O z 1 := by
    simpa using pow_mem_formsAt (u := z) (by simpa [x] using cancels none) (cancels <| some ·)
  have order : 2 * n * ord O (x a) ≤ canonicalOrder k z O := by
    simpa [logCanonicalOrder, ne] using! (mem_formsAt_iff_neg_ord_le ‹_› hz hO).1 regular
  rw [poleDivisor, hyperplaneDivisor_realValuation hO.isOver largest, mul_neg, neg_le_neg_iff]
  exact mod_cast order

/-- **One half of the local Riemann–Hurwitz formula**, in characteristic zero. Let `L / K` be
finite, let the valuation ring `O` of `L` lie over a prime divisor `P` of `K` with the ramification
index `e`. Then
`ord_O dz + 1 ≤ e (ord_P dz + 1)` for the top form `dz` of a transcendence basis `z` of `K`. -/
theorem canonicalOrder_add_one_le {L : Type} [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] {O : ValuationSubring L} {P : ValuationSubring K}
    {e : ℕ} (hP : IsDivisorial k P) (index : HasRamificationIndex O P e) :
    canonicalOrder k (algebraMap K L ∘ z) O + 1 ≤ e * (canonicalOrder k z P + 1) := by
  -- Let `f ∈ K` have a pole of order `c = ord_O dz + 1` at `P`, so of order `e c` at `O`. Then the
  -- form `f (dz)^e` is logarithmic at `O`.
  have hO : IsDivisorial k O := hP.of_liesOver index.liesOver
  have := hP.isDiscreteValuationRing
  obtain ⟨rfl, -, ord_eq⟩ := index
  set P := O.comap (algebraMap K L)
  set c := canonicalOrder k (algebraMap K L ∘ z) O + 1
  obtain ⟨f, ne, order⟩ := exists_ord_eq P (-c)
  have above : algebraMap K L f ∈ formsAt k univ O (algebraMap K L ∘ z) e :=
    (mem_formsAt_iff_neg_ord_le (.comp k K L) hz.algebraMap_comp hO).2 fun _ ↦ by
      rw [ord_eq, order, mul_neg, neg_neg, logCanonicalOrder_of_mem trivial]
  -- Logarithmic vector fields extend to `L`, so the form is logarithmic at `P`. This bounds `c`.
  have below : f ∈ formsAt k univ P z e := fun δ tangent ↦ by
    obtain ⟨D, log, value⟩ := exists_logarithmic_jacobian_eq (z := z) hO.isOver tangent
    simpa [P, value] using above D log
  simpa [order, logCanonicalOrder] using (mem_formsAt_iff_neg_ord_le ‹_› hz hP).1 below ne

/-- At a prime divisor `O` some form `g (dz)^m` with at most logarithmic poles (`IsLogFormAt`) has
the largest pole that `m (K + Δ)` allows. So sections can be tested on vector fields tangent to
`Δ`. -/
theorem exists_isLogFormAt_eq_exp {O : ValuationSubring K} (hO : IsDivisorial k O) (m : ℕ) :
    ∃ g, (O.realValuation k).1 g = Real.exp (m * logCanonicalOrder k z Δ O) ∧
      IsLogFormAt (partials k z) Δ O m g := by
  -- Take `g` with a pole of exactly the order allowed.
  have := hO.isDiscreteValuationRing
  obtain ⟨g, ne, order⟩ := exists_ord_eq O (-(m * logCanonicalOrder k z Δ O))
  have log : Real.log ((O.realValuation k).1 g) = m * logCanonicalOrder k z Δ O := by
    simp [log_realValuation hO.isOver, order]
  refine ⟨g, by rw [← log, Real.exp_log (by simp [pos_iff_ne_zero, ne])], ?_⟩
  -- A form is logarithmic (1) if and only if its pole has at most this order (3).
  exact ((isLogFormAt_tfae ‹_› hz hO).out 1 3).2 fun _ ↦ by simp [order]

/-- **Flat base change.** Let the function field `K' / k'` be a base change of `K / k`: it is
generated by `k'` and `K`, and has the same dimension. Its boundary consists of the valuation rings
whose restriction to `K` lies in `Δ`, and `K` itself is not in `Δ`. Then the sections of
`m (K + Δ) + X` on `K'` are `k'`-linear combinations of sections on `K`. -/
theorem logCanonicalSections_subset_span {k' K' : Type} [Field k'] [Field K'] [Algebra k k']
    [Algebra k' K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K']
    (baseChange : IsFieldBaseChange k' (IsScalarTower.toAlgHom k K K')) (proper : ⊤ ∉ Δ) :
    logCanonicalSections (algebraMap K K' ∘ z) {E | E.comap (algebraMap K K') ∈ Δ} m
        (pullback k' K' X) ⊆
      Submodule.span k' (algebraMap K K' '' logCanonicalSections z Δ m X) := by
  -- Let `B O` be the largest pole allowed at a prime divisor `O` of `K`, and `u` local coordinates
  -- with a uniformizer `u i`. It is enough that `u i ^ B O * g` lies in `A = k'[O]`.
  intro g hg
  let j := IsScalarTower.toAlgHom k K K'
  have hz' : IsTranscendenceBasis k' (algebraMap K K' ∘ z) := baseChange.isTranscendenceBasis hz
  let b (O) : ℝ := m * logCanonicalOrder k z Δ O + X (O.realValuation k)
  let B (O) := ⌊b O⌋
  obtain rfl | ne := eq_or_ne g 0
  · exact zero_mem _
  change g ∈ Submodule.span k' (j '' _)
  refine mem_span_of_forall_isDivisorial baseChange
    (S := fun O ↦ {f | (O.realValuation k).1 f ≤ Real.exp (b O)}) fun O hO ↦ ?_
  have : CharZero k' := Algebra.charZero_of_charZero k k'
  have := hO.isDiscreteValuationRing
  obtain ⟨u, i, hu, hπ : ord O (u i) = 1, -⟩ := hO.exists_isLocalCoordinates hz.trdeg_eq_fintypeCard
  let A := Algebra.adjoin k' (j '' O)
  have stalk (c) (mem : u i ^ B O * c ∈ O) : (O.realValuation k).1 c ≤ Real.exp (b O) := by
    simpa [realValuation_le_exp_iff hO.isOver, zpow_mul_mem_iff hπ, B, Int.le_floor] using mem
  suffices j (u i ^ B O) * g ∈ A from
    ⟨u i ^ B O, zpow_ne_zero _ (hu.basis.1.ne_zero i), stalk, this⟩
  have chart : IsLocalCoordinates A (j ∘ u) := hu.baseChange baseChange
  -- These are coordinates on `A`. So we test at the primes `E` of `A`, where `du` has order zero.
  refine chart.mem_of_forall_isDiscreteValuationRing fun E eq _ ↦ ?_
  have hE : IsDivisorial k' E := chart.isDivisorial eq
  have le : O ≤ E.comap (algebraMap K K') :=
    fun a ha ↦ eq.le (le_localAt A E (Algebra.subset_adjoin ⟨a, ha, rfl⟩))
  -- If orders at `E` are `e` times those at `O`, then so are the order of `dz` and the coefficient
  -- of `X`. This bounds the pole of `g`.
  classical
  have pole_le {e : ℕ} (ord_eq : ∀ a, ord E (j a) = e * ord O a) : -ord E g ≤
      m * (e * canonicalOrder k z O + if E.comap (algebraMap K K') ∈ Δ then 1 else 0 : ℤ) +
        e * X (O.realValuation k) := by
    -- At `O` and at `E` the order of `dz` is that of the pole of the Jacobian `du / dz`.
    have canonical : e * canonicalOrder k z O = canonicalOrder k' (algebraMap K K' ∘ z) E :=
      neg_inj.1 <| calc
        _ = e * ord O (jacobian (partials k z) u) := by rw [hu.ord_jacobian_eq hz, mul_neg]
        _ = ord E (jacobian (partials k' (j ∘ z)) (j ∘ u)) := by
          rw [jacobian_hom_comp (hz.partials_algHom (j := j) hz'.1), ord_eq]
        _ = _ := (chart.valuationSubring eq).ord_jacobian_eq hz'
    rw [canonical, ← pullback_realValuation hE.isOver hO.isOver ord_eq]
    exact (realValuation_le_exp_iff hE.isOver).1 (hg E hE) ne
  obtain rfl | trivial := ValuationSubring.eq_self_or_eq_top_of_le le
  · -- `E` lies over `O` and is unramified, so `e = 1`.
    have uniformizer : ord E (j (u i)) = 1 := (chart.valuationSubring eq).ord_eq_one
      ((E.valuation_comap_lt_one_iff _).1 (valuation_lt_one_of_ord_eq_one hπ)).ne
    obtain ⟨e, -, -, ord_eq : ∀ a, ord E (j a) = e * _⟩ :=
      exists_hasRamificationIndex_comap (K := K) E
    obtain rfl : e = 1 := by simpa [uniformizer, hπ] using (ord_eq (u i)).symm
    have bound : -ord E g ≤ B (E.comap (algebraMap K K')) :=
      Int.le_floor.2 (by simpa [b, logCanonicalOrder] using pole_le ord_eq)
    rw [map_zpow₀, zpow_mul_mem_iff uniformizer]
    exact fun _ ↦ bound
  · -- `E` is trivial on `K`, so `e = 0` and `g` is regular.
    have all : E.IsOver K := E.comap_eq_top_iff.1 trivial
    have regular : 0 ≤ ord E g := by
      simpa [trivial, proper] using pole_le (e := 0) (by simpa using! all.ord_algebraMap)
    exact mul_mem (all _) (ord_nonneg_iff.1 regular)

end Coordinates

/-! ### From one model to all prime divisors -/

section Model

variable [CharZero k] [HasDimension k K n] (hz : IsTranscendenceBasis k z)
  (bounded : ∃ S : Finset K, HasPolesAlong ↑S Δ)
include hz bounded

/-- Let `z` be a transcendence basis, and let each member of the boundary `Δ` be a pole of one of
finitely many functions, so that `Δ` has finitely many primes on a model. On each projective model
some b-divisor `κ` has at all primes the coefficients of the log canonical divisor
`div (dz) + Δ`. -/
theorem ProjectiveModel.exists_trace_eq_logCanonicalOrder (M : ProjectiveModel k K) :
    ∃ κ, ∀ O, M.trace κ O = logCanonicalOrder k z Δ O := by
  -- The map `z` is generically étale: `z` are coordinates on the ring of an étale model `R` that
  -- contains the coordinates of `M`. So this ring is normal.
  obtain ⟨S, bounded⟩ := bounded
  have : Finite M.coords := M.finite
  obtain ⟨R, subset⟩ := EtaleModel.exists_of_isTranscendenceBasis hz M.coords
  obtain ⟨G, generates⟩ : R.ring.FG := R.ring.fg_iff_finiteType.2 inferInstance
  have span : Submodule.span R.ring (range (KaehlerDifferential.D k R.ring ∘ R.coord)) = ⊤ :=
    R.etale.coe_basis ▸ R.etale.basis.span_eq
  have chart : IsLocalCoordinates R.ring z :=
    { independent := hz.1, mem := R.coord_mem, span_eq_top := span }
  have := chart.isIntegrallyClosed
  suffices zero : ∀ᶠ O : M.primes in .cofinite, logCanonicalOrder k z Δ O = 0 from
    M.exists_trace_eq_intCast (Filter.eventually_cofinite.1 zero)
  -- At almost all primes the generators `G` of `R` and the given functions `S` are regular.
  filter_upwards [G.eventually_all.2 fun f _ ↦ M.eventually_mem f,
    S.eventually_all.2 fun f _ ↦ M.eventually_mem f] with O hG hS
  -- Such a prime is a local ring of `R`.
  have regular : (R.ring : Set K) ⊆ O.1 :=
    generates ▸ (adjoin_subset_iff (M.isDivisorial O).isOver).2 hG
  have eq : (localAt R.ring O.1 : Set K) = O.1 :=
    M.coe_localAt_eq O (inter_subset_left.trans subset) regular
  -- So `z` are coordinates at `O`, and their Jacobian with respect to themselves is `1`.
  have order : ord O.1 (jacobian (partials k z) z) = -canonicalOrder k z O.1 :=
    (chart.valuationSubring eq).ord_jacobian_eq hz
  simpa [logCanonicalOrder, bounded O hS, hz.jacobian_self] using order

/-- **Poles can be tested on one model.** Write `K_Δ = div (dz) + Δ`, and let finitely many
functions have poles at all members of `Δ`. Given a b-divisor `X` and `m`, there is a projective
model, on which `K_Δ` is the trace of a b-divisor `κ`, with this property: a function with poles at
most `m K_Δ + X` at its primes (a section of `M.hull (m • κ + X)`) has such poles at every prime
divisor. -/
theorem exists_sections_hull_subset (X : CartierBDivisor k K) (m : ℕ) :
    ∃ (M : ProjectiveModel k K) (κ : CartierBDivisor k K),
      (∀ O, M.trace κ O = logCanonicalOrder k z Δ O) ∧
      ↑(M.hull (m • κ + X)).sections ⊆ logCanonicalSections z Δ m X := by
  -- The functions with the allowed poles on a model `M` are the sections of a b-divisor `Y M`.
  choose κ hκ using ProjectiveModel.exists_trace_eq_logCanonicalOrder hz bounded
  let Y (M : ProjectiveModel k K) := M.hull (m • κ M + X)
  have coeff_eq (M : ProjectiveModel k K) (O : M.primes) :
      M.trace (Y M) O = m * logCanonicalOrder k z Δ O + M.trace X O := by
    simp [Y, hκ]
  -- Take `M` with the fewest sections. A prime divisor `O` lies on a higher model `M'`, whose
  -- sections are among those of `M`, hence the same.
  obtain ⟨M, least⟩ := exists_minimalFor_of_wellFoundedLT _ (fun M ↦ (Y M).ell)
    (ProjectiveModel.exists_subset_coords finite_empty)
  refine ⟨M, κ M, hκ M, fun g hg O hO ↦ ?_⟩
  obtain ⟨-, -, u, free⟩ := (isDivisorial_iff HasDimension.trdeg_eq).1 hO
  obtain ⟨M', subset : M.coords ∪ range u ⊆ M'.coords⟩ :=
    ProjectiveModel.exists_subset_coords (k := k) (M.finite.union (finite_range u))
  rw [union_subset_iff] at subset
  have trace_eq : M.trace (Y M') = M.trace (Y M) :=
    funext fun V ↦ (coeff_eq M' ⟨V, M.primes_mono subset.1 V.2⟩).trans (coeff_eq M V).symm
  have shrinks : (Y M').sections ≤ (Y M).sections := by
    simpa using M.sections_le_hull (X := m • κ M + X) (l := 1) (by simp [trace_eq, Y])
  have same : (Y M').sections = (Y M).sections :=
    Submodule.eq_of_le_of_finrank_le shrinks (least.le (empty_subset _))
  let P : M'.primes := ⟨O, hO, u, subset.2, free⟩
  have pole : (O.realValuation k).1 g ≤ Real.exp (M'.trace (Y M') P) := same.ge hg _
  rwa [coeff_eq] at pole

end Model

end FunctionField


