import Lib.Curve.Extension.Integral
import Lib.Derivation.Jacobian
import Lib.Valuation.Extension.Basic
import Lib.Valuation.Place.ResIndependent
import Lib.Valuation.Discrete.Order
import Lib.Valuation.IntegralClosure.HeightOne

/-!
# Divisorial valuations

This file constructs divisorial valuations and proves that they are discrete. A valuation ring
`E ≠ K` of a field `K / k` is divisorial (`IsDivisorial`) if it contains a field `F ⊇ k` over which
`K` has transcendence degree at most one. The model is the local ring of a prime divisor on a normal
variety. In transcendence degree `n` it is equivalent that `E` contains `k` and a Gauss
family of `n - 1` elements, that is, their residues are algebraically independent over `k`.

If `K` is finitely generated of characteristic zero, then `E` is a discrete valuation ring
(`IsDivisorial.isDiscreteValuationRing`): it is the local ring of a point of the curve `K / F`
(`exists_place_ring_eq`). Orders along divisors in `Lib.Birational` rest on this. A prime divisor of
such a field extends to a finite extension, with a ramification index (`HasRamificationIndex`).

Reference: Zariski, Samuel, Commutative Algebra II, 1960, ch. VI; Kuhlmann, Elimination of
ramification I, 2010, Lemma 2.5 and Corollary 2.6.
-/

namespace FunctionField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {ι : Type*} {n : ℕ}
  {E : ValuationSubring K}

/-! ### Independent residues -/

theorem _root_.IntermediateField.trdeg_le (F : IntermediateField k K) :
    Algebra.trdeg F K ≤ Algebra.trdeg k K :=
  le_add_self.trans (trdeg_add_eq k F).le

/-- In transcendence degree `n`, a family of `n - 1` elements has at most one member fewer than a
transcendence basis. -/
theorem trdeg_le_card_add_one (hn : Algebra.trdeg k K = n) :
    Algebra.trdeg k K ≤ Fintype.card (Fin (n - 1)) + 1 := by
  rw [hn, Fintype.card_fin]
  exact_mod_cast le_tsub_add

/-- Every place of a curve `K / F` is divisorial over each subfield `k` of `F`. -/
theorem IsDivisorial.of_curve (F : Type*) [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] (hE : E.IsOver F) (ne_top : E ≠ ⊤) (curve : Algebra.trdeg F K ≤ 1) :
    IsDivisorial k E :=
  ⟨ne_top, .restrictScalars k (⊥ : IntermediateField F K), fun ⟨_, c, eq⟩ ↦ eq ▸ hE c,
    (IntermediateField.trdeg_le ⊥).trans curve⟩

/-- A valuation ring that is divisorial over `F` is divisorial over each subfield `k` of `F`. -/
theorem IsDivisorial.restrictScalars {F : Type*} [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] (hE : IsDivisorial F E) : IsDivisorial k E :=
  have ⟨F', constants, curve⟩ := hE.exists_curve
  ⟨hE.ne_top, F'.restrictScalars k, constants, curve⟩

/-- In transcendence degree at most `n + 1`, a valuation ring `E ≠ K` over `k` with `n` independent
residues is divisorial. -/
theorem isDivisorial_of_isGaussFamily [Fintype ι] {u : ι → K} (hE : E.IsOver k) (ne_top : E ≠ ⊤)
    (hu : E.valuation.IsGaussFamily k u) (dim : Algebra.trdeg k K ≤ Fintype.card ι + 1) :
    IsDivisorial k E :=
  ⟨ne_top, _, hu.isOver_adjoin hE, hu.algebraicIndependent.trdeg_adjoin_le_one dim⟩

/-- In transcendence degree `n`, the divisorial valuation rings are the valuation rings `E ≠ K` over
`k` with `n - 1` independent residues. -/
theorem isDivisorial_iff (hn : Algebra.trdeg k K = n) : IsDivisorial k E ↔
    E.IsOver k ∧ E ≠ ⊤ ∧ ∃ u : Fin (n - 1) → K, E.valuation.IsGaussFamily k u := by
  refine ⟨fun divisor ↦ ?_, fun ⟨hE, ne_top, u, hu⟩ ↦ ?_⟩
  · -- The field `F ⊆ E` has `n - 1` independent elements. A nonzero polynomial in them is a nonzero
    -- element of `F`, so a unit of `E`.
    obtain ⟨F, constants, curve⟩ := divisor.exists_curve
    have tower : n ≤ Algebra.trdeg k F + 1 := by grw [← hn, ← curve, trdeg_add_eq]
    have base : (n - 1 : ℕ) ≤ Algebra.trdeg k F := by cases n <;> simp_all
    obtain ⟨t, ht⟩ := Algebra.exists_algebraicIndependent_of_le_trdeg base
    refine ⟨divisor.isOver, divisor.ne_top, algebraMap F K ∘ t,
      divisor.isOver.isGaussFamily_iff.2 fun P hP ↦ ?_⟩
    rw [MvPolynomial.aeval_algebraMap_apply]
    exact constants.valuation_algebraMap (mt (ht.eq_zero_of_aeval_eq_zero P) hP)
  · exact isDivisorial_of_isGaussFamily hE ne_top hu (trdeg_le_card_add_one hn)

/-- Each member of a transcendence basis is a transcendence basis over the field of the other
members. -/
theorem _root_.IsTranscendenceBasis.adjoin_ne {z : ι → K} (hz : IsTranscendenceBasis k z) (i : ι) :
    IsTranscendenceBasis (IntermediateField.adjoin k (.range fun j : {j // j ≠ i} ↦ z j))
      fun _ : Unit ↦ z i := by
  classical
  let e := (Equiv.optionEquivSumPUnit _).symm.trans (Equiv.optionSubtypeNe i)
  have split :
      IsTranscendenceBasis k (Sum.elim (fun j : {j // j ≠ i} ↦ z j) fun _ : Unit ↦ z i) := by
    convert hz.comp_equiv e
    ext (j | j) <;> simp [e]
  exact split.adjoin_of_sumElim.2

/-! ### Divisorial valuation rings are discrete -/

/-- Let `K / k` be finitely generated of characteristic zero, and of transcendence degree at most
one over a field `F ⊇ k`. If a valuation ring `E ≠ K` contains `F`, then `K / F` is the function
field of a curve, and `E` is the ring of one of its places. -/
theorem exists_place_ring_eq [CharZero k] [Algebra.EssFiniteType k K] {F : IntermediateField k K}
    (hE : E.IsOver F) (ne_top : E ≠ ⊤) (curve : Algebra.trdeg F K ≤ 1) :
    ∃ (_ : Curve.IsFunctionField F K) (P : Curve.Place F K), P.ring = E := by
  have := Algebra.charZero_of_charZero k F
  have := Algebra.EssFiniteType.of_comp k F K
  obtain ⟨a, pole⟩ : ∃ a, a ∉ E := by simpa [eq_top_iff, IsConcreteLE.le_iff] using ne_top
  have : Algebra.Transcendental F K := ⟨a, fun ha ↦ pole (hE.mem_of_isIntegral ha.isIntegral)⟩
  have : Curve.IsFunctionField F K :=
    .of_trdeg_eq_one (curve.antisymm (Cardinal.one_le_iff_pos.2 (trdeg_pos F K)))
  exact ⟨this, (Curve.eq_top_or_exists_ring_eq E hE).resolve_left ne_top⟩

/-- **A divisorial valuation ring of a finitely generated field of characteristic zero is
discrete.** -/
theorem IsDivisorial.isDiscreteValuationRing [CharZero k] [Algebra.EssFiniteType k K]
    (hE : IsDivisorial k E) : IsDiscreteValuationRing E := by
  obtain ⟨F, constants, curve⟩ := hE.exists_curve
  obtain ⟨_, P, rfl⟩ := exists_place_ring_eq constants hE.ne_top curve
  infer_instance

open IntermediateField in
/-- A field of positive transcendence degree has a divisorial valuation ring. -/
theorem _root_.IsTranscendenceBasis.exists_isDivisorial {z : ι → K}
    (hz : IsTranscendenceBasis k z) (i : ι) : ∃ E : ValuationSubring K, IsDivisorial k E := by
  -- Take a pole of `z i` over the field `F` of the other members.
  let F := adjoin k (.range fun j : {j // j ≠ i} ↦ z j)
  have basis : IsTranscendenceBasis F fun _ : Unit ↦ z i := hz.adjoin_ne i
  obtain ⟨E, constants, pole⟩ : ∃ E : ValuationSubring K, E.IsOver F ∧ z i ∉ E := by
    simpa [isIntegral_iff_forall_mem_valuationSubring] using
      mt IsIntegral.isAlgebraic (basis.1.transcendental ())
  exact ⟨E, fun top ↦ pole (by simp [top]), F, constants, by simp [basis.trdeg_eq_fintypeCard]⟩

/-! ### Algebraic extensions -/

/-- If `K / F` is algebraic, a valuation ring of `K` above a prime divisor of `F` is a prime divisor
of `K`. -/
theorem IsDivisorial.of_liesOver {F K : Type} [Field F] [Field K] [Algebra k F] [Algebra k K]
    [Algebra F K] [IsScalarTower k F K] [Algebra.IsAlgebraic F K] {E : ValuationSubring K}
    {P : ValuationSubring F} (hP : IsDivisorial k P) (above : E.LiesOver P) : IsDivisorial k E := by
  subst above
  obtain ⟨F₀, constants, curve⟩ := hP.exists_curve
  have ne_top : E ≠ ⊤ := fun top ↦ hP.ne_top (top ▸ rfl)
  have dim : Algebra.trdeg F₀ K ≤ 1 := by
    rwa [← trdeg_add_eq F₀ F, trdeg_eq_zero (R := F), add_zero]
  exact .of_curve F₀ constants ne_top dim

/-! ### The ramification index -/

section Ramification

variable {L : Type*} [Field L] [Algebra K L]

/-- The valuation ring `O` of `L` lies over the valuation ring `P` of `K` with the ramification
index `e > 0`: it multiplies the orders of the elements of `K` by `e`. It is meant for
discrete rings: if `O` lies over a `P` that is not discrete, it holds for every `e > 0`. -/
structure HasRamificationIndex (O : ValuationSubring L) (P : ValuationSubring K) (e : ℕ) :
    Prop where
  /-- The ring `O` lies over `P`. -/
  liesOver : O.LiesOver P
  pos : 0 < e
  /-- Orders are multiplied by `e`. -/
  ord_eq (a : K) : ord O (algebraMap K L a) = e * ord P a

/-- If a valuation ring `O` of `L` and its restriction to `K` are both discrete, then `O` has a
ramification index over the restriction. -/
theorem exists_hasRamificationIndex_comap (O : ValuationSubring L) [IsDiscreteValuationRing O]
    [IsDiscreteValuationRing (O.comap (algebraMap K L))] :
    ∃ e, HasRamificationIndex O (O.comap (algebraMap K L)) e := by
  -- The index `e` is the order at `O` of a uniformiser `π` of the restriction `P`.
  let j := algebraMap K L
  let P := O.comap j
  obtain ⟨π, -, hπ : ord P π = 1⟩ := exists_ord_eq P 1
  have equiv : P.discreteValuation.IsEquiv (O.discreteValuation.comap j) :=
    (P.isEquiv_discreteValuation.trans (O.isEquiv_valuation_comap j)).trans
      (O.isEquiv_discreteValuation.comap j).symm
  have pos : 0 < ord O (j π) := equiv.ord_pos hπ
  have ord_eq (a) : ord O (j a) = ord O (j π) * ord P a := equiv.ord_eq_mul hπ a
  lift ord O (j π) to ℕ using pos.le with e
  exact ⟨e, rfl, mod_cast pos, ord_eq⟩

end Ramification

/-- If `K / k` is finitely generated of characteristic zero and `L / K` is finite, a prime divisor
`P` of `K` lies below a valuation ring `O` of `L` with a ramification index `e`. This ring is a
prime divisor of `L` by `IsDivisorial.of_liesOver`. -/
theorem IsDivisorial.exists_hasRamificationIndex {K L : Type} [Field K] [Field L] [Algebra k K]
    [Algebra K L] [Algebra k L] [IsScalarTower k K L] [FiniteDimensional K L] [CharZero k]
    [Algebra.EssFiniteType k K] {P : ValuationSubring K} (hP : IsDivisorial k P) :
    ∃ (O : ValuationSubring L) (e : ℕ), HasRamificationIndex O P e := by
  obtain ⟨O, rfl⟩ := P.exists_liesOver (L := L)
  have : Algebra.EssFiniteType k L := .comp k K L
  have := hP.isDiscreteValuationRing
  have := (hP.of_liesOver rfl).isDiscreteValuationRing
  exact ⟨O, exists_hasRamificationIndex_comap O⟩

end FunctionField

