import Lib.Birational.Canonical

/-!
# Logarithmic pluricanonical forms

This file compares three descriptions of the sections of `m (K + Δ)`. Let `K / k` be a function
field of dimension `n` in characteristic zero, and `Δ`, the boundary, a set of valuation rings. A
function `f` stands for the form `f (dz)^m`, where `z` is a transcendence basis. The form is
logarithmic at a valuation ring `O` (`IsLogFormAt`) if it is an `O`-multiple of some
`(dlog u₁ ∧ ⋯ ∧ dlog uₙ)^m`, with units `uᵢ` if `O ∉ Δ`.

At a prime divisor this is equivalent to a bound on the order of the pole, and to membership in
`formsAt`, which means regular values on the vector fields tangent to `Δ` (`isLogFormAt_tfae`): one
form `dlog u` generates `K + Δ` there, and the fields `u ∂/∂u` are tangent. So forms pull back
under embeddings of fields (`IsDivisorial.map_mem_formsAt`). The comparison is used in
`Lib.Pluricanonical.Transport` among others.

Reference: Iitaka, Algebraic Geometry, 1982, §11.1.
-/

namespace FunctionField

open Set

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n m : ℕ}

variable {Δ : Set (ValuationSubring K)} {O : ValuationSubring K} {f : K}

variable [CharZero k] (fg : Algebra.EssFiniteType k K)
include fg

section Coordinates

variable {σ : Type} [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}

variable {L : Type} [Field L] [Algebra k L] {j : K →ₐ[k] L} {U : ValuationSubring L}

omit fg [CharZero k] in
/-- Let `j` embed `K` in `L`, let `U` be a valuation ring of `L`, and let the form `f (dz)^m` be
logarithmic at the restriction of `U` to `K`. If `c` cancels the poles at `U` of the coefficients of
all forms `dlog u`, with units `u` if `U` does not lie above the boundary, then `c ^ m` cancels the
pole of `f`. -/
theorem IsLogFormAt.map_mul_pow_mem
    (hf : IsLogFormAt D Δ (U.comap j.toRingHom) m f) {c : L}
    (cancels : ∀ u, (U.comap j.toRingHom ∉ Δ → ∀ i, U.valuation (j (u i)) = 1) →
      c * j (logJacobian D u) ∈ U) : j f * c ^ m ∈ U := by
  obtain ⟨u, ne, mem : j (f / logJacobian D u ^ m) ∈ U, units⟩ := hf
  have frame : c * j (logJacobian D u) ∈ U :=
    cancels u fun off i ↦ (U.valuation_comap_eq_one_iff _).1 (units off i)
  simpa [mul_pow, mul_comm c, ← mul_assoc, ne] using mul_mem mem (pow_mem frame m)

omit fg in
/-- **Values of a logarithmic form.** Let `j` embed `K` in `L`, let `U` be a valuation ring of `L`,
and let the form `f (dz)^m` be logarithmic at the restriction of `U` to `K`. Let `δ` be vector
fields on `L` that are tangent at `U` to the preimage of the boundary, tested on the functions of
`K`. Then the value of the form on `δ` lies in `U`, as do those of the forms `dlog u`. -/
theorem IsLogFormAt.map_mul_jacobian_pow_mem
    (hf : IsLogFormAt (partials k z) Δ (U.comap j.toRingHom) m f)
    (hz : IsTranscendenceBasis k z) {δ : σ → Derivation k L L}
    (log : ∀ l, IsTangentAt {V | V.comap j.toRingHom ∈ Δ} U (δ l) (range j)) :
    j f * jacobian δ (j ∘ z) ^ m ∈ U :=
  hf.map_mul_pow_mem fun u units ↦
    hz.logJacobian_map j δ u ▸ logJacobian_mem fun l i ↦ log l _ ⟨_, rfl⟩ (units · i)

omit fg in
/-- A regular multiple of some `(dlog u)^m`, with units `u` off the boundary, has regular values on
the vector fields tangent to the boundary. -/
theorem IsLogFormAt.mem_formsAt (hf : IsLogFormAt (partials k z) Δ O m f)
    (hz : IsTranscendenceBasis k z) : f ∈ formsAt k Δ O z m :=
  fun _ tangent ↦ hf.map_mul_jacobian_pow_mem (j := .id k K) hz
    fun l ↦ (tangent l).mono id (subset_univ _)

/-- To test a form `f (dτ)^m`, with `τ` algebraically independent, it suffices to use the tangent
vector fields on which `dτ` does not vanish. -/
theorem mem_pluriforms_of_jacobian_ne_zero {τ : σ → K} (free : AlgebraicIndependent k τ)
    (regular : ∀ O, IsDivisorial k O → ∀ δ : σ → Derivation k K K, (∀ i, IsTangentAt Δ O (δ i)) →
      jacobian δ τ ≠ 0 → f * jacobian δ τ ^ m ∈ O) : f ∈ pluriforms k τ m Δ := by
  intro O hO δ tangent
  obtain rfl | pos := m.eq_zero_or_pos
  · -- The value is `f` on all fields. The fields `u ∂/∂u` of logarithmic coordinates are tangent
    -- and span all derivations, so `dτ ≠ 0` on some of them.
    obtain ⟨_, y, hy⟩ := exists_isTranscendenceBasis_fin fg
    obtain ⟨u, hu, -, fields, -⟩ := hO.exists_forall_isTangentAt hy Δ
    obtain ⟨I, ne⟩ := hu.exists_jacobian_ne_zero free
    simpa using regular O hO _ (fields <| I ·) ne
  · by_cases zero : jacobian δ τ = 0
    · simp [zero, pos.ne']
    · exact regular O hO δ tangent zero

variable (hz : IsTranscendenceBasis k z)
include hz

/-- **The sections of `m (K + Δ)` at a prime divisor `O`.** For a form `f (dz)^m` the following are
equivalent: it is logarithmic at `O`; its values on vector fields tangent to the boundary lie in
`O`; it has a pole of order at most `m` if `O ∈ Δ`, and no pole if `O ∉ Δ`. -/
theorem isLogFormAt_tfae (hO : IsDivisorial k O) : List.TFAE
    [IsLogFormAt (partials k z) Δ O m f, f ∈ formsAt k Δ O z m,
      f ≠ 0 → -ord O f ≤ m * logCanonicalOrder k z Δ O] := by
  -- Let `dlog u = J dz` generate `K + Δ` at `O`. The last condition says that `f / J ^ m` is
  -- regular.
  have := hO.isDiscreteValuationRing
  obtain ⟨u, hu, units, tangent, ord_eq⟩ := hO.exists_forall_isTangentAt hz Δ
  have ne : logJacobian (partials k z) u ≠ 0 := hz.logJacobian_ne_zero_of_isTranscendenceBasis hu
  have order : f / logJacobian (partials k z) u ^ m ∈ O ↔
      (f ≠ 0 → -ord O f ≤ m * logCanonicalOrder k z Δ O) := by
    simp [div_mem_iff_ord_le (pow_ne_zero m ne), ord_eq, neg_le]
  rw [← order]
  tfae_have 1 → 2 := (·.mem_formsAt hz)
  tfae_have 2 → 3 := fun regular ↦ by
    -- This quotient is the value on the tangent fields `u ∂/∂u`.
    rw [hz.div_logJacobian_pow hu]
    exact regular _ tangent
  tfae_have 3 → 1 := (⟨u, ne, ·, units⟩)
  tfae_finish

/-- The form `f (dz)^m` has regular values on the vector fields tangent to the boundary at a prime
divisor if and only if it is a section of `m (K + Δ)` there. -/
theorem mem_formsAt_iff_neg_ord_le (hO : IsDivisorial k O) :
    f ∈ formsAt k Δ O z m ↔ (f ≠ 0 → -ord O f ≤ m * logCanonicalOrder k z Δ O) :=
  (isLogFormAt_tfae fg hz hO).out 2 3

/-- At a pole of `dz`, the coefficient `f` of a section `f dz` of `K + Δ` is regular. -/
theorem mem_of_mem_formsAt_of_pole (hO : IsDivisorial k O) (pole : 1 ∉ formsAt k ∅ O z 1)
    (hf : f ∈ formsAt k Δ O z 1) : f ∈ O := by
  -- The order of `dz` is negative, so the coefficient of `K + Δ` is at most zero.
  have := hO.isDiscreteValuationRing
  rw [mem_formsAt_iff_neg_ord_le fg hz hO] at pole hf
  have negative : canonicalOrder k z O < 0 := by simpa [logCanonicalOrder] using pole
  have nonpos : logCanonicalOrder k z Δ O ≤ 0 := by grind [logCanonicalOrder]
  obtain rfl | ne := eq_or_ne f 0
  · exact O.zero_mem
  · exact ord_nonneg_iff.1 (by grind)

/-- **A regular form has no residue.** A form `f (dz)^m` with `m > 0` that is regular at a prime
divisor `O` equals `b (dlog v₁ ∧ ⋯ ∧ dlog vₙ)^m` for some functions `v` and a function `b` that
vanishes at `O`. -/
theorem exists_eq_mul_logJacobian_pow (hO : IsDivisorial k O) (hf : f ∈ formsAt k ∅ O z m)
    (hm : 0 < m) : ∃ v b, O.valuation b < 1 ∧ f = b * logJacobian (partials k z) v ^ m := by
  -- Let `dlog v` have a simple pole at `O`. Then the quotient by `(dlog v)^m` has order at least
  -- `m`.
  have := hO.isDiscreteValuationRing
  obtain ⟨v, hv, -, -, ord_eq⟩ := hO.exists_forall_isTangentAt hz univ
  have ne := pow_ne_zero m (hz.logJacobian_ne_zero_of_isTranscendenceBasis hv)
  refine ⟨v, _, (valuation_div_lt_one_iff ne).2 fun f_ne ↦ ?_, (div_mul_cancel₀ f ne).symm⟩
  have regular : -ord O f ≤ m * canonicalOrder k z O := by
    simpa [logCanonicalOrder] using (mem_formsAt_iff_neg_ord_le fg hz hO).1 hf f_ne
  simp only [Valuation.ord_pow, ord_eq, logCanonicalOrder_of_mem (Δ := univ) trivial]
  linarith

omit fg in
/-- The value of `dlog u` on vector fields `D` is that of `dz` times the coefficient of `dlog u`. -/
theorem _root_.IsTranscendenceBasis.logJacobian_chain_rule (D : σ → Derivation k K K) (u) :
    logJacobian D u = jacobian D z * logJacobian (partials k z) u :=
  hz.logJacobian_map (.id k K) D u

omit fg in
/-- The form `dlog u` is a section of `K + Δ` at `O`, provided the `uᵢ` are units of `O` when
`O ∉ Δ`. -/
theorem logJacobian_mem_formsAt {u : σ → K} (units : O ∉ Δ → ∀ l, O.valuation (u l) = 1) :
    logJacobian (partials k z) u ∈ formsAt k Δ O z 1 := fun δ tangent ↦ by
  rw [pow_one, mul_comm, ← hz.logJacobian_chain_rule]
  exact logJacobian_mem fun l i ↦ tangent l _ trivial (units · i)

omit fg hz [CharZero k] in
/-- A combination, with coefficients in `O`, of products of `m` sections of `K + Δ` at `O` is a
section of `m (K + Δ)` there. -/
theorem sum_mul_prod_mem_formsAt {α : Type*} [Fintype α] {c : α → K} (hc : ∀ a, c a ∈ O)
    {J : α → Fin m → K} (hJ : ∀ a e, J a e ∈ formsAt k Δ O z 1) :
    ∑ a, c a * ∏ e, J a e ∈ formsAt k Δ O z m := by
  refine sum_mem fun a _ ↦ Submodule.smul_mem _ (⟨_, hc a⟩ : O) fun δ tangent ↦ ?_
  have values : ∏ e, J a e * jacobian δ z ^ 1 ∈ O := prod_mem fun e _ ↦ hJ a e δ tangent
  simpa [Finset.prod_mul_distrib] using values

omit fg
variable [fg : Algebra.EssFiniteType k L] (hU : IsDivisorial k U)
  (form : IsDivisorial k (U.comap j.toRingHom) → f ∈ formsAt k Δ (U.comap j.toRingHom) z m)
include hU form

/-- Let `j` embed `K` in the function field `L`, and let `U` be a prime divisor of `L`. Its
restriction to `K` is all of `K` or a prime divisor. So the form `f (dz)^m` is logarithmic there
provided that, in the second case, it is a section of `m (K + Δ)` there. -/
theorem IsDivisorial.isLogFormAt_comap :
    IsLogFormAt (partials k z) Δ (U.comap j.toRingHom) m f := by
  set O := U.comap j.toRingHom
  by_cases top : O = ⊤
  · -- All nonzero functions are units of `O = K`, so the form is a multiple of `(dlog z)^m`.
    have all (a) : a ∈ O := by simp [top]
    exact ⟨z, hz.logJacobian_ne_zero_of_isTranscendenceBasis hz, all _, fun _ i ↦
      ValuationSubring.IsOver.valuation_algebraMap (k := K) all (hz.1.ne_zero i)⟩
  · have divisor := hU.comap_algHom j top
    have log_iff : IsLogFormAt (partials k z) Δ O m f ↔ f ∈ formsAt k Δ O z m :=
      (isLogFormAt_tfae (fg.of_algHom j) hz divisor).out 1 2
    exact log_iff.2 (form divisor)

/-- **Pull-back at a prime divisor.** Let `j` embed `K` in the function field `L`, and let `O` be
the restriction to `K` of a prime divisor `U` of `L`, which belongs to the boundary `Δ'` if `O`
belongs to `Δ`. If `f (dz)^m` is a section of `m (K + Δ)` at `O`, or `O` is no prime divisor, then
its pull-back has regular values on the vector fields tangent to `Δ'` at `U`, over any field of
constants `F ⊇ k`. -/
theorem IsDivisorial.map_mem_formsAt {F : Type} [Field F] [Algebra k F] [Algebra F L]
    [IsScalarTower k F L] {Δ' : Set (ValuationSubring L)} (on : U.comap j.toRingHom ∈ Δ → U ∈ Δ') :
    j f ∈ formsAt F Δ' U (j ∘ z) m :=
  fun δ tangent ↦ (hU.isLogFormAt_comap hz form).map_mul_jacobian_pow_mem hz
    (δ := (δ · |>.restrictScalars k)) fun l ↦ (tangent l).mono on (subset_univ _)

end Coordinates

variable {z : Fin n → K} {D : Fin n → Derivation k K K} (hz : IsTranscendenceBasis k z)
include hz

/-- In dimension zero the linear system `|m (K + Δ)|` is big for every `m`. -/
theorem _root_.IsTranscendenceBasis.hasBigPluricanonicalSystem_of_dim_eq_zero (hn : n = 0) :
    HasBigPluricanonicalSystem k K m Δ :=
  .of_forall_mem fg hz hz fun i ↦ absurd i.pos hn.not_gt

end FunctionField
