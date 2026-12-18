import Lib.Birational.Canonical
import Lib.Birational.Dimension
import Lib.CommAlg.Affine.GenericPoint
import Lib.PowerSeries.Bounded
import Lib.Projective.ZariskiMain
import Lib.Valuation.Place.SpecializationExtension

/-!
# Prime divisors on models, and adjunction

Let `K / k` be a function field of dimension `n`. A function with a pole at a valuation ring of
`K / k` that has a centre on a given model has a pole at a prime divisor whose centre on that model
has codimension one (`exists_isGaussFamily_notMem`). The file applies this to the normal projective
models given by finitely many generators of `K` (`ProjectiveModel`), and to adjunction in
characteristic zero.

Let `B`, with fraction field `K`, be a localisation of a finitely generated `k`-algebra. Let `η` be
a rational `n`-form such that `du₁ ∧ ⋯ ∧ duₙ ∈ B η` whenever the `uᵢ` lie in `B`; the residue form
of a complete intersection is an example. Then an `m`-canonical form without poles on the prime
divisors whose valuation rings contain `B` is `η ^ m` times a function integral over `B`
(`adjunction`). A pole would lie on a prime divisor that is a local ring of the normalisation of
`B`, so a derivation that preserves `B` preserves it (Seidenberg's lemma); apply this to
`a ↦ da ∧ du₂ ∧ ⋯ ∧ duₙ / η`. `Lib.Pluricanonical.FibrePower.Diagonal` applies this to fibre powers;
`Lib.BDivisor.Model` and `Lib.Pluricanonical.Rigidity` use the models, and
`Lib.Complex.Germ.Curve` uses their consequence `exists_isDivisorial_notMem`.
-/

open IntermediateField Set

variable {k K σ : Type} [Field k] [Field K] [Algebra k K] {U O : ValuationSubring K} {S : Set K}
  {f : K}

namespace FunctionField

/-- **Poles have codimension one.** Let a finite set `S` generate a function field of dimension `n`
over `k`, and let the valuation ring `U` contain `k` and `S`. A function with a pole at `U` has a
pole at a prime divisor that contains the local ring of `k[S]` at the centre of `U` and in which
`n - 1` members of `S` have algebraically independent residues over `k`. -/
theorem exists_isGaussFamily_notMem {n : ℕ} (hn : Algebra.trdeg k K = n)
    (finite : S.Finite) (top : adjoin k S = ⊤) (hU : U.IsOver k) (subset : S ⊆ U) (pole : f ∉ U) :
    ∃ O, IsDivisorial k O ∧ (localAt (Algebra.adjoin k S) U : Set K) ⊆ O ∧ f ∉ O ∧
      ∃ u : Fin (n - 1) → K, range u ⊆ S ∧ O.valuation.IsGaussFamily k u := by
  -- Regard `f` as a map to the line, whose function field is `L`. The generic fibre has dimension
  -- at least `n - 1`.
  have := finite.to_subtype
  let L := adjoin k (range fun _ : Unit ↦ f)
  have dim := calc n
    _ = pointDim k ((↑) : S → K) := by
      rw [pointDim, Subtype.range_coe, top, topEquiv.trdeg_eq, hn, Cardinal.toNat_natCast]
    _ ≤ pointDim k (Sum.elim (fun _ : Unit ↦ f) ((↑) : S → K)) := pointDim_mono (by simp)
    _ ≤ pointDim L ((↑) : S → K) + 1 := by
      grw [pointDim_sum_elim, pointDim_le_fintypeCard, Fintype.card_unit, add_comm]
  -- So has the fibre over the point at infinity, which is given by `U ∩ L`.
  obtain ⟨O, above, near, u, mem, gauss⟩ :=
    exists_isGaussFamily_subset (k := L) hU finite subset (ι := Fin (n - 1)) (by simpa using dim)
  have f_mem : f ∈ L := subset_adjoin _ _ ⟨(), rfl⟩
  have notMem : f ∉ O := mt (above.le (x := ⟨f, f_mem⟩)) pole
  have divisor : IsDivisorial k O := (isDivisorial_iff hn).2
    ⟨.of_subalgebra_subset near, fun top ↦ notMem (by simp [top]), u, gauss.restrictScalars k⟩
  exact ⟨O, divisor, near, notMem, u, mem, gauss.restrictScalars k⟩

/-! ### Projective models -/

variable (k K) in
/-- A normal projective model of the function field `K / k`: the normalisation of the image of `K`
in `(ℙ¹)^W`, for a finite set `W` of generators that is closed under inversion. The *chart* at a
valuation ring `U` is the affine open set where the members of `W ∩ U` are regular. -/
structure ProjectiveModel where
  /-- The set `W` of coordinates. -/
  coords : Set K
  /-- There are finitely many coordinates. -/
  finite : coords.Finite
  /-- The inverse of a coordinate is a coordinate. -/
  inv_mem : ∀ a ∈ coords, a⁻¹ ∈ coords
  /-- The coordinates generate the field `K` over `k`. -/
  adjoin_eq_top : adjoin k coords = ⊤

namespace ProjectiveModel

/-- Each finite set of functions is part of the coordinates of a model. -/
theorem exists_subset_coords [Algebra.EssFiniteType k K] (finite : S.Finite) :
    ∃ M : ProjectiveModel k K, S ⊆ M.coords := by
  obtain ⟨W, top⟩ := IntermediateField.fg_top k K
  replace finite := finite.union W.finite_toSet
  exact ⟨⟨_, finite.union finite.inv, by simp +contextual [or_imp],
    top_unique (top.ge.trans (adjoin.mono _ _ _ (by grind)))⟩, by grind⟩

variable (M : ProjectiveModel k K)

variable (U) in
/-- The coordinates that lie in a valuation ring `U` generate `K`. -/
theorem adjoin_inter_eq_top : adjoin k (M.coords ∩ U) = ⊤ := by
  refine eq_top_mono (adjoin_le_iff.2 fun a ha ↦ ?_) M.adjoin_eq_top
  obtain mem | mem := U.mem_or_inv_mem a
  · exact subset_adjoin _ _ ⟨ha, mem⟩
  · exact inv_mem_iff.1 (subset_adjoin k _ ⟨M.inv_mem a ha, mem⟩)

variable {n : ℕ}

/-- The prime divisors of the model, in dimension `n`: the prime divisors `O` of `K / k` at which
`n - 1` coordinates have algebraically independent residues, so that the centre of `O` has
codimension one. -/
def primes [HasDimension k K n] : Set (ValuationSubring K) :=
  {O | IsDivisorial k O ∧ ∃ u : Fin (n - 1) → K, range u ⊆ M.coords ∧ O.valuation.IsGaussFamily k u}

variable [HasDimension k K n]

theorem primes_mono {M' : ProjectiveModel k K} (subset : M.coords ⊆ M'.coords) :
    M.primes ⊆ M'.primes :=
  fun _ ⟨hO, u, mem, free⟩ ↦ ⟨hO, u, mem.trans subset, free⟩

/-- A prime of the model is a prime divisor of `K / k`. -/
theorem isDivisorial (O : M.primes) : IsDivisorial k O.1 := O.2.1

/-- A function with a pole at a valuation ring `U ⊇ k` has a pole at a prime of the model that meets
the chart at `U`, that is, contains the coordinates in `U`. -/
theorem exists_mem_primes_notMem (hU : U.IsOver k) (pole : f ∉ U) :
    ∃ O : M.primes, M.coords ∩ U ⊆ O.1 ∧ f ∉ O.1 :=
  have ⟨O, hO, near, notMem, u, mem, free⟩ := exists_isGaussFamily_notMem
    HasDimension.trdeg_eq (M.finite.inter_of_left U) (M.adjoin_inter_eq_top U) hU
    inter_subset_right pole
  ⟨⟨O, hO, u, mem.trans inter_subset_left, free⟩, subset_localAt_adjoin.trans near, notMem⟩

/-- A prime `O` of the model is the local ring, at its centre, of each normal subalgebra of `O` that
contains the coordinates in `O`. -/
theorem coe_localAt_eq (O : M.primes) {R : Subalgebra k K} [IsIntegrallyClosedIn R K]
    (coords : M.coords ∩ O.1 ⊆ R) (le : (R : Set K) ⊆ O.1) : (localAt R O.1 : Set K) = O.1 := by
  -- The local ring is normal and contains `n - 1` functions `u` with independent residues.
  obtain ⟨V, hV, u, subset, free⟩ := O
  have := R.isFractionRing_of_adjoin_eq_top (M.adjoin_inter_eq_top V) coords
  have mem (i) : u i ∈ localAt R V :=
    le_localAt _ _ (coords ⟨subset ⟨i, rfl⟩, V.mem_of_valuation_le_one _ (free.le_one i)⟩)
  exact (dominates_localAt le).coe_eq_of_trdeg_le mem free
    (trdeg_le_card_add_one HasDimension.trdeg_eq)

end ProjectiveModel

/-- A function with a pole at a valuation ring `U ⊇ k` has a pole at a prime divisor that contains a
given finite subset of `U`. -/
theorem exists_isDivisorial_notMem [Algebra.EssFiniteType k K] (hU : U.IsOver k) (pole : f ∉ U)
    (finite : S.Finite) (subset : S ⊆ U) : ∃ O, IsDivisorial k O ∧ S ⊆ O ∧ f ∉ O := by
  -- Take a prime of a model whose coordinates include `S`.
  obtain ⟨n, _⟩ := exists_hasDimension k K
  obtain ⟨M, le⟩ := ProjectiveModel.exists_subset_coords (k := k) finite
  obtain ⟨O, near, pole⟩ := M.exists_mem_primes_notMem hU pole
  exact ⟨O, M.isDivisorial O, (subset_inter le subset).trans near, pole⟩

/-! ### Adjunction -/

variable [CharZero k] [Fintype σ] {z : σ → K} {B : Subalgebra k K}
  (top : adjoin k (B : Set K) = ⊤)
include top

/-- **Seidenberg's lemma at a discrete valuation.** Let `k` have characteristic zero, and let `B` be
a `k`-algebra with fraction field
`K`. A derivation of `K` that preserves `B` maps the normalisation of `B` into every discrete
valuation ring `O ⊇ B`. -/
theorem apply_mem_of_isIntegral [IsDiscreteValuationRing O] (contains : (B : Set K) ⊆ O)
    {F : Type} [Field F] [Algebra F K] {δ : Derivation F K K} (stable : ∀ a ∈ B, δ a ∈ B) {s : K}
    (integral : IsIntegral B s) : δ s ∈ O := by
  -- The Taylor series of the members of `B` are integral, and the powers of `s` have a common
  -- denominator in `B`.
  have : CharZero K := Algebra.charZero_of_charZero k K
  have taylor (b : B) : δ.taylorSeries (.id F K) b ∈ O.discreteValuation.boundedSeries 1 := by
    intro n
    have coefficient : (n.factorial : k)⁻¹ • δ^[n] b ∈ B :=
      B.smul_mem (MapsTo.iterate stable n b.2) _
    simpa [δ.coeff_taylorSeries, Algebra.smul_def, inv_mul_eq_div] using
      discreteValuation_le_one (contains coefficient)
  have : IsFractionRing B K := B.isFractionRing_of_adjoin_eq_top top subset_rfl
  have seidenberg : O.discreteValuation (δ s) ≤ 1 :=
    δ.valuation_apply_le_of_isAlmostIntegral taylor integral.isAlmostIntegral
  exact discreteValuation_le_one_iff.1 seidenberg

variable [Algebra.EssFiniteType k B] (subset : (B : Set K) ⊆ U)
include subset

/-- Let `k` have characteristic zero, and let `B` be a localisation of the ring of an affine model
of `K / k`. A function with a pole at a
valuation ring that contains `B` has a pole at a prime divisor `O ⊇ B` such that every derivation
that preserves `B` preserves `O`, and `O` has local coordinates `z` of which all but one lie in `B`.
The proof takes an `O` whose centre has codimension one. -/
theorem exists_isLocalCoordinates_notMem (hn : Algebra.trdeg k K = Fintype.card σ) (pole : f ∉ U) :
    ∃ (O : ValuationSubring K) (hO : IsDivisorial k O), f ∉ O ∧ (B : Set K) ⊆ O ∧
      (∀ {F : Type} [Field F] [Algebra F K] (δ : Derivation F K K),
        (∀ a ∈ B, δ a ∈ B) → ∀ a ∈ O, δ a ∈ O) ∧
      ∃ (z : σ → K) (i : σ), IsLocalCoordinates hO.isOver.toSubalgebra z ∧ ∀ j ≠ i, z j ∈ B := by
  -- The ring `B` consists of fractions in a finite subset `S`, with units as denominators.
  obtain ⟨S, finite, inside, fractions⟩ :
      ∃ S : Set K, S.Finite ∧ S ⊆ B ∧ B ≤ localAt (Algebra.adjoin k S) U := by
    obtain ⟨S, fractions⟩ := (Algebra.essFiniteType_iff k B).1 ‹_›
    refine ⟨B.val '' S, toFinite _, image_subset_iff.2 fun a _ ↦ a.2, fun a ha ↦ ?_⟩
    obtain ⟨s, hs, unit, mem⟩ := fractions ⟨a, ha⟩
    have value : U.valuation s = 1 :=
      U.valuation_unit (unit.map (B.val.toRingHom.codRestrict U (subset ·.2))).unit
    rw [← B.val.map_adjoin]
    exact ⟨s, ⟨s, hs, rfl⟩, value, _, mem, mul_comm ..⟩
  have generates : adjoin k S = ⊤ :=
    have le := algebra_adjoin_le_adjoin k S
    eq_top_mono (adjoin_le_iff.2 <| subset_trans fractions <|
      localAt_subset le fun _ mem _ ↦ inv_mem (le mem)) top
  -- So there is a pole at a divisor `O` at which all coordinates but one are members `u` of `S`.
  have fg : Algebra.EssFiniteType k K := .of_adjoin_eq_top finite generates
  obtain ⟨O, hO, near, notMem : f ∉ O, u, mem : range u ⊆ S, free⟩ :=
    exists_isGaussFamily_notMem hn finite generates (.of_subalgebra_subset subset)
      (inside.trans subset) pole
  obtain ⟨z, i, hz, -, others : ∀ j ≠ i, z j ∈ range u⟩ :=
    hO.exists_isLocalCoordinates_of_isGaussFamily hn free
  have contains : (B : Set K) ⊆ O := subset_trans fractions near
  -- The local ring of the normalisation `N` contains the `u`, so it is `O`.
  let N := integralOver k (B : Set K)
  have hN : (N : Set K) ⊆ O := O.integralOver_subset hO.isOver contains
  have : IsFractionRing N K := N.isFractionRing_of_adjoin_eq_top top subset_integralOver
  have u_mem (l) : u l ∈ N := subset_integralOver (inside (mem ⟨l, rfl⟩))
  have eq : (localAt N O : Set K) = O := (dominates_localAt hN).coe_eq_of_trdeg_le
    (le_localAt N O <| u_mem ·) free (trdeg_le_card_add_one hn)
  -- The derivations of `B` map `N` into `O` by Seidenberg's lemma, so they preserve `O`.
  have := hO.isDiscreteValuationRing
  refine ⟨O, hO, notMem, contains, fun δ stable _ ↦ derivation_mem_of_localAt_eq eq fun s hs ↦ ?_,
    z, i, hz, fun j ne ↦ inside (mem (others j ne))⟩
  have integral : IsIntegral B s := isIntegral_of_mem_integralOver B.algebraMap_mem subset_rfl hs
  exact apply_mem_of_isIntegral top contains stable integral

/-- **Adjunction.** Let `k` have characteristic zero.
Let `B` be a localisation of the ring of an affine model of `K / k`, not
necessarily normal. Write `du` for `du₁ ∧ ⋯ ∧ duₙ`, let `z` be coordinates, and put `η = dz / c`, so
that `du / η = c det (∂u/∂z)`. Suppose that `du / η` lies in `B` whenever the functions `u` do. If
`f (dz)^m` has no pole on the prime divisors whose valuation rings contain `B`, then the quotient
`f (dz)^m / η^m = f c^m` lies in each valuation ring `U` that contains `B`, so it is integral over
`B`. -/
theorem adjunction [DecidableEq σ] (hz : IsTranscendenceBasis k z) {c : K} {m : ℕ}
    (divides : ∀ u, (∀ l, u l ∈ B) → c * jacobian (partials k z) u ∈ B)
    (regular : ∀ O, IsDivisorial k O → (B : Set K) ⊆ O → f ∈ formsAt k ∅ O z m) :
    f * c ^ m ∈ U := by
  -- A pole would lie on a divisor `O` with local coordinates `v`, all but `v i` in `B`.
  by_contra pole
  obtain ⟨O, hO, notMem, inside : (B : Set K) ⊆ O, preserves, v, i, hv, others⟩ :=
    exists_isLocalCoordinates_notMem top subset hz.trdeg_eq_fintypeCard pole
  set D := partials k z
  -- The derivation `δ a = da ∧ ⋀ dvₗ / η` preserves `B`, so `O`. Its value at `v i` is `dv / η`.
  let δ := (c * jacobian D v) • partials k v i
  have stable (a) (ha : a ∈ B) : δ a ∈ B := by
    have value : c * jacobian D (Function.update v i a) = δ a := by
      rw [hv.basis.jacobian_chain_rule D, jacobian_update hv.basis.1.partials_apply, ← mul_assoc]
      rfl
    exact value ▸ divides _ (by grind)
  have quotient : c * jacobian D v ∈ O := by
    simpa [δ, hv.basis.1.partials_apply] using preserves δ stable _ (hv.mem i)
  -- The form is a regular multiple of `(dv)^m`, so of `η^m`.
  have coefficient : f * jacobian (partials k v) z ^ m ∈ O :=
    hv.mem_formsAt_iff.1 (regular O hO inside)
  have product := calc f * c ^ m
    _ = f * (c * jacobian D z) ^ m := by rw [hz.jacobian_self, mul_one]
    _ = f * jacobian (partials k v) z ^ m * (c * jacobian D v) ^ m := by
      rw [hv.basis.jacobian_chain_rule D z]
      ring
  exact notMem (product ▸ mul_mem coefficient (pow_mem quotient m))

end FunctionField
