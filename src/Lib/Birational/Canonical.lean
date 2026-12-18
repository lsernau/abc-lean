import Lib.Birational.LinearSystem
import Lib.Field.Adjoin
import Lib.Field.LinearDisjointness.RegularExtension
import Lib.Valuation.ZariskiRiemann.Chart
import Lib.Birational.LocalCoordinates
import Lib.Valuation.Divisorial.Tower

/-!
# Pluricanonical forms of a function field and of a pair

This file defines pluricanonical systems, with or without a boundary, without choosing a model. Let
`K / k` be a finitely generated field extension, of characteristic zero in the main results, with a
transcendence basis `z`. Prime divisors are the divisorial valuation rings, and a boundary `Δ` is a
set of valuation rings. In `m K` and `K + Δ` the letter `K` stands for the canonical divisor; its
coefficient at `O` is the order of `dz = dz₁ ∧ ⋯ ∧ dzₙ` there (`canonicalOrder`), which local
coordinates compute (`IsLocalCoordinates.ord_jacobian_eq`).

The sections of `m (K + Δ)` are the forms `f (dz)^m` with regular values, at every prime divisor, on
the vector fields tangent to `Δ` (`pluriforms`). At a prime divisor this is a bound on the order of
the pole, and it agrees with the test by forms `dlog u` (`IsLogFormAt`); see `isLogFormAt_tfae` in
`Lib.Pluricanonical.Logarithmic`. The pair is of log general type if, for some `m`, the field is
algebraic over the ratios of these sections (`IsOfLogGeneralType`). A change of coordinates
multiplies all forms by one power of the Jacobian, so this can be tested in any coordinates
(`HasBigPluricanonicalSystem.of_isAlgebraic`). The files of `Lib.Pluricanonical` after `Basic`
build on these notions.

Reference: Iitaka, Algebraic Geometry, 1982, ch. 11.
-/

namespace FunctionField

open IntermediateField Set Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {σ τ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]

variable (k) in
/-- The order of vanishing at `O` of the top form `dz` of the coordinates `z`: the coefficient of
`O` in the canonical divisor of `dz`. As `du = det (∂u/∂z) · dz`, it is minus the least order of
a nonzero Jacobian of functions `u` in `O`; local coordinates attain this least order. -/
noncomputable def canonicalOrder (z : σ → K) (O : ValuationSubring K) : ℤ :=
  -sInf {e | ∃ u : σ → K, (∀ i, u i ∈ O) ∧ jacobian (partials k z) u ≠ 0 ∧
    e = ord O (jacobian (partials k z) u)}

variable (k) in
open Classical in
/-- The coefficient of `K + Δ` at the prime divisor `O`: the order of `dz` there, plus one if `O`
lies in the boundary `Δ`. -/
noncomputable def logCanonicalOrder (z : σ → K) (Δ : Set (ValuationSubring K))
    (O : ValuationSubring K) : ℤ :=
  canonicalOrder k z O + if O ∈ Δ then 1 else 0

/-- The derivation `δ` is tangent to the boundary `Δ` at `O`: the logarithmic derivative `δ u / u`
lies in `O` for all units `u` of `O`, and for all functions `u` if `O ∈ Δ`. For example, `x ∂/∂x` is
tangent to the boundary `x = 0` and `∂/∂x` is not. At a prime divisor `O` these are the logarithmic
vector fields `Der(-log Δ)` of Saito: they preserve `O`, and its maximal ideal if `O ∈ Δ`. The test
can be limited to the functions `u` of a set `T`, such as a subfield or the functions of bounded
degree and height. -/
def IsTangentAt (Δ : Set (ValuationSubring K)) (O : ValuationSubring K)
    (δ : Derivation k K K) (T : Set K := univ) : Prop :=
  ∀ u ∈ T, (O ∉ Δ → O.valuation u = 1) → δ u / u ∈ O

/-- On the boundary tangent means logarithmic: all `δ u / u` lie in `O`. -/
theorem IsTangentAt.logDeriv_mem {Δ : Set (ValuationSubring K)} {O : ValuationSubring K}
    {δ : Derivation k K K} (h : IsTangentAt Δ O δ) (u : K) (boundary : O ∈ Δ := by trivial) :
    δ u / u ∈ O :=
  h u trivial (absurd boundary)

/-- Tangency passes to a smaller boundary and to fewer test functions. -/
theorem IsTangentAt.mono {Δ Δ' : Set (ValuationSubring K)} {O : ValuationSubring K}
    {δ : Derivation k K K} {T T' : Set K} (h : IsTangentAt Δ O δ T) (on : O ∈ Δ' → O ∈ Δ)
    (le : T' ⊆ T) : IsTangentAt Δ' O δ T' :=
  fun u hu unit ↦ h u (le hu) (unit ∘ mt on)

variable (k) in
/-- The coefficients `g` of the forms `g (dτ)^m` whose values on the vector fields tangent to the
boundary `Δ` at `O` lie in `O`. If `τ` is a transcendence basis and `O` a prime divisor, this is the
stalk of `m (K + Δ)` at `O`. As in `IsTangentAt`, tangency can be tested on a set `T` only. -/
def formsAt (Δ : Set (ValuationSubring K)) (O : ValuationSubring K) (τ : σ → K) (m : ℕ)
    (T : Set K := univ) : Submodule O K where
  carrier := {g | ∀ δ : σ → Derivation k K K, (∀ s, IsTangentAt Δ O (δ s) T) →
    g * jacobian δ τ ^ m ∈ O}
  zero_mem' := by simp
  add_mem' hf hg δ hδ := by simpa [add_mul] using add_mem (hf δ hδ) (hg δ hδ)
  smul_mem' a _ hf δ hδ := mem_of_eq_of_mem (mul_assoc ..) (mul_mem a.2 (hf δ hδ))

variable (k) in
/-- The coefficients `g` of the forms `g (dτ)^m` that take regular values, at every prime divisor,
on the vector fields tangent to the boundary `Δ`, which is empty by default. If `τ` is a
transcendence basis, this is the space `H⁰(m (K + Δ))`, tested on all models at once. For a smooth
projective `X` and a reduced normal crossings divisor `D` it is `H⁰(X, m (K_X + D))` if `Δ` is the
set of all valuation rings centred on `D`, and can be smaller if `Δ` has only the components. -/
def pluriforms (τ : σ → K) (m : ℕ) (Δ : Set (ValuationSubring K) := ∅) : Submodule k K where
  carrier := {g | ∀ O, IsDivisorial k O → g ∈ formsAt k Δ O τ m}
  zero_mem' := by simp
  add_mem' := by simp +contextual [add_mem]
  smul_mem' c g hg O hO := Algebra.smul_def c g ▸ smul_mem _ ⟨_, hO.isOver c⟩ (hg O hO)

variable (k) in
/-- The space `H⁰(m K + c H)`, where `H` is the divisor of poles of the functions `x`: at each prime
divisor, if `γ` and all `γ xᵢ` are regular, then so is the form `γ^c f (dz)^m`. -/
def twistedPluriforms (z : σ → K) (m c : ℕ) (x : ι → K) : Submodule k K where
  carrier := {f | ∀ O, IsDivisorial k O →
    ∀ γ ∈ O, (∀ i, γ * x i ∈ O) → γ ^ c * f ∈ formsAt k ∅ O z m}
  zero_mem' := by simp
  add_mem' := by simp +contextual [mul_add, add_mem]
  smul_mem' a f hf O hO γ hγ hx := by
    simpa [Algebra.smul_def, mul_left_comm] using! smul_mem _ ⟨_, hO.isOver a⟩ (hf O hO γ hγ hx)

variable (k) in
/-- The functions `τ` are *algebraic over the ratios of the forms* `g (dτ)^m` of `pluriforms`. For
algebraically independent `τ` this says that the line spanned by `dτ`, saturated in the logarithmic
forms, has enough sections in its `m`-th power to determine `τ` up to finitely many choices. The
model case is that of the moduli `τ` of a family that degenerates along `Δ`. -/
def IsAlgebraicOverFormRatios (m : ℕ) (Δ : Set (ValuationSubring K)) (τ : σ → K) : Prop :=
  ∀ i, IsAlgebraic (fieldOfRatios k (pluriforms k τ m Δ : Set K)) (τ i)

variable (k K) in
/-- The linear system `|m (K + Δ)|` is big: it defines a generically finite map, that is, the
finitely generated field `K` is algebraic over the ratios of its sections. The default boundary is
empty. -/
structure HasBigPluricanonicalSystem (m : ℕ) (Δ : Set (ValuationSubring K) := ∅) : Prop where
  /-- The field `K` is finitely generated over `k`. -/
  fg : Algebra.EssFiniteType k K
  /-- For every transcendence basis `z`, the field `K` is algebraic over the ratios of the sections
  `g (dz)^m`. -/
  isAlgebraic {σ : Type} [Fintype σ] [DecidableEq σ] {z : σ → K} (hz : IsTranscendenceBasis k z) :
    Algebra.IsAlgebraic (fieldOfRatios k (pluriforms k z m Δ : Set K)) K

variable (k K) in
/-- The pair is of log general type: `K + Δ` is big, that is, some linear system `|m (K + Δ)|`
defines a generically finite map. For the default empty boundary this is general type. This is the
form in coordinates of `IsLogGeneralType` (`isLogGeneralType_iff`). -/
def IsOfLogGeneralType (Δ : Set (ValuationSubring K) := ∅) : Prop :=
  ∃ m, HasBigPluricanonicalSystem k K m Δ

theorem IsOfLogGeneralType.fg (big : IsOfLogGeneralType k K) :
    Algebra.EssFiniteType k K := big.choose_spec.fg

variable {z : σ → K} {O : ValuationSubring K}
  {Δ : Set (ValuationSubring K)} {m : ℕ}

/-! ### Orders and products -/

theorem logCanonicalOrder_of_mem (h : O ∈ Δ) :
    logCanonicalOrder k z Δ O = canonicalOrder k z O + 1 := by
  simp [logCanonicalOrder, h]

/-- A larger boundary allows more forms at `O`. -/
theorem formsAt_mono {Δ' : Set (ValuationSubring K)} (on : O ∈ Δ → O ∈ Δ') :
    formsAt k Δ O z m ≤ formsAt k Δ' O z m :=
  fun _ hf δ tangent ↦ hf δ fun s ↦ (tangent s).mono on subset_rfl

/-- A larger boundary allows more forms. -/
theorem pluriforms_mono {Δ' : Set (ValuationSubring K)} (le : Δ ⊆ Δ') :
    pluriforms k z m Δ ≤ pluriforms k z m Δ' :=
  fun _ hf O hO ↦ formsAt_mono (@le O) (hf O hO)

/-- The forms do not depend on the numbering of the coordinates. -/
theorem formsAt_comp_equiv (e : τ ≃ σ) : formsAt k Δ O (z ∘ e) m = formsAt k Δ O z m := by
  simp only [formsAt, (e.injective.surjective_comp_right (γ := Derivation k K K)).forall,
    jacobian_comp_equiv, Function.comp_apply, e.surjective.forall]

/-- The sections of `m (K + Δ)` do not depend on the numbering of the coordinates. -/
theorem pluriforms_comp_equiv (e : τ ≃ σ) : pluriforms k (z ∘ e) m Δ = pluriforms k z m Δ := by
  simp only [pluriforms, formsAt_comp_equiv]

/-- The sections of `m K + c H` do not depend on the numbering of the coordinates. -/
theorem twistedPluriforms_comp_equiv (e : τ ≃ σ) {x : ι → K} {c : ℕ} :
    twistedPluriforms k (z ∘ e) m c x = twistedPluriforms k z m c x := by
  simp only [twistedPluriforms, formsAt_comp_equiv]

/-- The space `H⁰(m K + c H)` grows with `c`. -/
theorem twistedPluriforms_mono {x : ι → K} {c c' : ℕ} (le : c ≤ c') :
    twistedPluriforms k z m c x ≤ twistedPluriforms k z m c' x := by
  intro f hf O hO γ hγ hx
  rw [← pow_sub_mul_pow γ le, mul_assoc]
  exact smul_mem _ ⟨_, pow_mem hγ (c' - c)⟩ (hf O hO γ hγ hx)

/-! ### Tangent vector fields and changes of coordinates -/

section

variable {δ : Derivation k K K} {T : Set K} (h : IsTangentAt Δ O δ T) {a w : K}
include h

/-- A derivation that is tangent to the boundary at `O` maps `O` into itself. For `a ∈ O` the test
on `a` and `1 + a` suffices, since one of them is a unit. -/
theorem IsTangentAt.apply_mem (ha : a ∈ O) (tested : {a, 1 + a} ⊆ T := by simp) : δ a ∈ O := by
  obtain ⟨u, shift, unit⟩ := O.exists_valuation_add_eq_one ha
  have derivative : δ u = δ a := by obtain rfl | rfl := shift <;> simp
  simpa [unit, derivative] using O.logDeriv_mem_iff.1 (h u (tested shift) fun _ ↦ unit)

/-- A tangent derivation at most doubles the order of a pole: if `w ∈ O` clears the pole of `a`,
then `w ^ 2` clears that of its derivative. The test on four functions suffices. -/
theorem IsTangentAt.sq_mul_apply_mem (tested : {a, 1 + a} ∪ {a⁻¹, 1 + a⁻¹} ⊆ T) (hw : w ∈ O)
    (clears : w * a ∈ O) : w ^ 2 * δ a ∈ O := by
  obtain (mem : a ∈ O) | (mem : a⁻¹ ∈ O) := O.mem_or_inv_mem a
  · exact mul_mem (pow_mem hw 2) (h.apply_mem mem (subset_union_left.trans tested))
  · have inverse : δ a = -a ^ 2 * δ a⁻¹ := by simpa using δ.leibniz_inv a⁻¹
    simpa [inverse, mul_pow, mul_assoc] using
      mul_mem (pow_mem clears 2) (h.apply_mem mem (subset_union_right.trans tested))

end

/-- For the empty boundary, a derivation is tangent at `O` if and only if it maps `O` into
itself. -/
theorem isTangentAt_empty_iff {δ : Derivation k K K} : IsTangentAt ∅ O δ ↔ ∀ a ∈ O, δ a ∈ O := by
  refine ⟨fun h _ ↦ (h.apply_mem ·), fun keeps a _ unit ↦ ?_⟩
  rw [O.logDeriv_mem_iff, unit id, O.valuation_le_one_iff]
  exact keeps a (O.mem_of_valuation_le_one a (unit id).le)

/-- A form `a (du)^m`, with coefficient `a` and functions `u` in `O`, is regular at `O`. -/
theorem mem_formsAt_of_mem {a : K} (ha : a ∈ O) {u : σ → K} (hu : ∀ l, u l ∈ O) :
    a ∈ formsAt k Δ O u m :=
  fun _ tangent ↦ mul_mem ha (pow_mem (jacobian_mem fun i l ↦ (tangent l).apply_mem (hu i)) m)

/-- The form `du` has at most `2 n` times the poles of the `n` functions `u`: if `γ` and the `γ uᵢ`
are regular, then so is `γ^(2 n) du`. -/
theorem pow_mem_formsAt {γ : K} (hγ : γ ∈ O) {u : σ → K} (hu : ∀ i, γ * u i ∈ O) :
    γ ^ (2 * Fintype.card σ) ∈ formsAt k Δ O u 1 := by
  intro δ tangent
  have entry (i s) : (γ ^ 2 • δ s) (u i) ∈ O :=
    (tangent s).sq_mul_apply_mem (subset_univ _) hγ (hu i)
  simpa [jacobian_smul, pow_mul] using jacobian_mem entry

variable [CharZero k]

/-- **The order of `dz`.** If `v` are étale coordinates on the discrete valuation ring `O`, the
Jacobian `dv / dz` has order opposite to that of `dz`. In other words `dv` has neither zero nor
pole. -/
theorem IsLocalCoordinates.ord_jacobian_eq [IsDiscreteValuationRing O] {hO : O.IsOver k} {v : σ → K}
    (hv : IsLocalCoordinates hO.toSubalgebra v) (hz : IsTranscendenceBasis k z) :
    ord O (jacobian (partials k z) v) = -canonicalOrder k z O := by
  have ne : jacobian (partials k z) v ≠ 0 := (hz.jacobian_ne_zero_iff _).2 hv.basis
  rw [canonicalOrder, neg_neg, eq_comm]
  refine IsLeast.csInf_eq ⟨⟨v, hv.mem, ne, rfl⟩, ?_⟩
  rintro _ ⟨u, huO, hu, rfl⟩
  -- By the chain rule, `du / dv` is the Jacobian of `u` in the coordinates `v`, which is regular.
  refine (div_mem_iff_ord_le ne).1 ?_ hu
  rw [hv.basis.jacobian_chain_rule _ u, mul_div_cancel_left₀ _ ne]
  exact jacobian_mem fun j l ↦ hv.partials_mem l (huO j)

section

variable [IsDiscreteValuationRing O] {hO : O.IsOver k} {u : ι → K}
  (hu : IsLocalCoordinates hO.toSubalgebra u) (off : (∀ j, O.valuation (u j) = 1) → O ∉ Δ)
include hu off

/-- Let `u` be étale coordinates on the discrete valuation ring `O`, and let `O` be off the boundary
if all `u j` are units. A derivation that maps `k` into `O` and is logarithmic on the `u j` is
tangent to the boundary at `O`. -/
theorem IsLocalCoordinates.isTangentAt {R : Type} [Field R] [Algebra R K] {δ : Derivation R K K}
    (constants : ∀ c, δ (algebraMap k K c) ∈ O) (log : ∀ j, δ (u j) / u j ∈ O) :
    IsTangentAt Δ O δ :=
  fun _ _ unit ↦ hu.div_mem_of_isDerivationMod (isDerivationMod δ) constants log (unit ∘ off)

/-- In particular the fields `u ∂/∂u` are tangent to the boundary at `O`. -/
theorem IsLocalCoordinates.isTangentAt_logPartials (i : ι) : IsTangentAt Δ O (logPartials k u i) :=
  hu.isTangentAt off (by simp) (hu.basis.logPartials_div_self_mem O i)

end

/-- **Logarithmic coordinates.** At a prime divisor `O` there is a transcendence basis `u`, made of
units if `O ∉ Δ`, such that the vector fields `u ∂/∂u` are tangent to the boundary and
`dlog u = dlog u₁ ∧ ⋯ ∧ dlog uₙ` generates the logarithmic top forms at `O`. The last property is
stated for given coordinates `z`: the order of `dlog u / dz` is minus the log canonical order of
`dz`. -/
theorem IsDivisorial.exists_forall_isTangentAt (hO : IsDivisorial k O)
    [Algebra.EssFiniteType k K] (hz : IsTranscendenceBasis k z) (Δ : Set (ValuationSubring K)) :
    ∃ u : σ → K, IsTranscendenceBasis k u ∧
      (O ∉ Δ → ∀ j, O.valuation (u j) = 1) ∧ (∀ j, IsTangentAt Δ O (logPartials k u j)) ∧
      ord O (logJacobian (partials k z) u) = -logCanonicalOrder k z Δ O := by
  -- Take local coordinates `u` whose product is a uniformizer if `O ∈ Δ`. If `O ∉ Δ`, make them
  -- units by adding `0` or `1`.
  classical
  have := hO.isDiscreteValuationRing
  obtain ⟨u, hu, units, order⟩ : ∃ u : σ → K, IsLocalCoordinates hO.isOver.toSubalgebra u ∧
      (O ∉ Δ ↔ ∀ j, O.valuation (u j) = 1) ∧ ∑ j, ord O (u j) = if O ∈ Δ then 1 else 0 := by
    obtain ⟨v, i, hv, hπ : ord O (v i) = 1, others : ∀ j ≠ i, O.valuation (v j) = 1⟩ :=
      hO.exists_isLocalCoordinates hz.trdeg_eq_fintypeCard
    split_ifs with on
    · have vanishes : O.valuation (v i) ≠ 1 := (valuation_lt_one_of_ord_eq_one hπ).ne
      exact ⟨v, hv, iff_of_false (· on) (vanishes <| · i),
        (Fintype.sum_eq_single i fun j ne ↦ ord_eq_zero (others j ne)).trans hπ⟩
    · choose u shift unit using fun j ↦ O.exists_valuation_add_eq_one (hv.mem j)
      exact ⟨u, hv.of_eq_or_eq_one_add shift, by simp [on, unit], by simp [ord_eq_zero, unit]⟩
  refine ⟨u, hu.basis, units.1, hu.isTangentAt_logPartials units.2, ?_⟩
  -- The form `dlog u` is `du` over the product of the `u j`.
  have ne := hu.basis.1.ne_zero
  calc ord O (logJacobian (partials k z) u)
    _ = ord O (jacobian (partials k z) u) - ∑ j, ord O (u j) := by
        simp [logJacobian_eq_jacobian_div_prod, Valuation.ord_div, Valuation.ord_prod,
          (hz.jacobian_ne_zero_iff _).2 hu.basis, Finset.prod_ne_zero_iff, ne]
    _ = -logCanonicalOrder k z Δ O := by
        rw [hu.ord_jacobian_eq hz, order, logCanonicalOrder, neg_add']

/-- **Chain rule.** In the coordinates `z` the form `f (du)^m` has the coefficient `f (∂u/∂z)^m`. -/
theorem _root_.IsTranscendenceBasis.mul_jacobian_pow_mem_formsAt_iff
    (hz : IsTranscendenceBasis k z) {f : K} {u : σ → K} :
    f * jacobian (partials k z) u ^ m ∈ formsAt k Δ O z m ↔ f ∈ formsAt k Δ O u m :=
  forall₂_congr fun δ _ ↦ by rw [hz.jacobian_chain_rule δ u, mul_pow, mul_right_comm, mul_assoc]

/-- **Change of coordinates.** For two transcendence bases `z` and `z'` there is `J ≠ 0` such that,
for all `Δ`, `m` and `f`, the form `f (dz)^m` is a section of `m (K + Δ)` if and only if
`f J^m (dz')^m` is. In the proof `J` is the Jacobian, with `dz = J dz'`, so that these are the same
form. -/
theorem _root_.IsTranscendenceBasis.exists_mul_pow_mem_pluriforms_iff {z' : τ → K}
    (hz : IsTranscendenceBasis k z) (hz' : IsTranscendenceBasis k z') :
    ∃ J ≠ (0 : K), ∀ {Δ m f}, f * J ^ m ∈ pluriforms k z' m Δ ↔ f ∈ pluriforms k z m Δ := by
  -- Number both bases alike, and use the chain rule at each divisor `O`.
  obtain ⟨e⟩ : Nonempty (τ ≃ σ) := Cardinal.eq.1 (hz'.cardinalMk_eq hz)
  refine ⟨jacobian (partials k z') (z ∘ e),
    (hz'.jacobian_ne_zero_iff _).2 (hz.comp_equiv e), forall₂_congr fun O _ ↦ ?_⟩
  rw [hz'.mul_jacobian_pow_mem_formsAt_iff, formsAt_comp_equiv]

/-- A form `a (du)^m`, with coefficient `a` and functions `u` in `O`, is regular at `O`. In the
coordinates `z` its coefficient is `a (∂u/∂z)^m`. -/
theorem mul_jacobian_pow_mem_formsAt (hz : IsTranscendenceBasis k z) {a : K} (ha : a ∈ O)
    {u : σ → K} (hu : ∀ l, u l ∈ O) : a * jacobian (partials k z) u ^ m ∈ formsAt k Δ O z m :=
  hz.mul_jacobian_pow_mem_formsAt_iff.2 (mem_formsAt_of_mem ha hu)

/-- For étale coordinates `w` on `O`, a form `f (dz)^m` is regular at `O` if and only if its
coefficient with respect to `(dw)^m`, the value on the fields `∂/∂w`, lies in `O`. -/
theorem IsLocalCoordinates.mem_formsAt_iff {f : K} {hO : O.IsOver k} {w : σ → K}
    (hw : IsLocalCoordinates hO.toSubalgebra w) :
    f ∈ formsAt k ∅ O z m ↔ f * jacobian (partials k w) z ^ m ∈ O :=
  -- The fields `∂/∂w` preserve `O`. Conversely, `dw` is regular at `O`.
  ⟨(· _ fun l ↦ isTangentAt_empty_iff.2 fun _ ↦ hw.partials_mem l),
    fun hf ↦ hw.basis.mul_jacobian_pow_mem_formsAt_iff.1 (mem_formsAt_of_mem hf hw.mem)⟩

/-! ### Big pluricanonical systems -/

variable (fg : Algebra.EssFiniteType k K) (hz : IsTranscendenceBasis k z)
include fg hz

/-- **Bigness can be tested in any coordinates.** Let `z` be one transcendence basis. If `K` is
algebraic over the ratios of the sections `g (dz)^m`, then `|m (K + Δ)|` is big. -/
theorem HasBigPluricanonicalSystem.of_isAlgebraic
    (algebraic : Algebra.IsAlgebraic (fieldOfRatios k (pluriforms k z m Δ : Set K)) K) :
    HasBigPluricanonicalSystem k K m Δ := by
  -- In other coordinates `z'` the forms are multiplied by a power of the Jacobian, so their ratios
  -- do not change.
  refine ⟨fg, fun {τ _ _ z'} hz' ↦ ?_⟩
  obtain ⟨J, ne, change⟩ := hz.exists_mul_pow_mem_pluriforms_iff hz'
  exact isAlgebraic_of_le (fieldOfRatios_le_of_mul_mem (pow_ne_zero m ne) fun _ ↦ change.2)

/-- If the ratios of the sections of `m (K + Δ)` generate a field that contains a transcendence
basis `y`, then `|m (K + Δ)|` is big. -/
theorem HasBigPluricanonicalSystem.of_forall_mem {y : ι → K} (basis : IsTranscendenceBasis k y)
    (mem : ∀ i, y i ∈ fieldOfRatios k (pluriforms k z m Δ : Set K)) :
    HasBigPluricanonicalSystem k K m Δ :=
  .of_isAlgebraic fg hz (basis.isAlgebraic_iff.2 fun i ↦ .of_mem (mem i))

/-- If `m (K + Δ)` has a section `g ≠ 0` whose multiples `g yᵢ` by a transcendence basis `y` are
sections too, then `|m (K + Δ)|` is big. -/
theorem HasBigPluricanonicalSystem.of_mul_mem {g : K} (g_ne : g ≠ 0) {y : ι → K}
    (basis : IsTranscendenceBasis k y)
    (mem : ∀ a ∈ insert 1 (range y), g * a ∈ pluriforms k z m Δ) :
    HasBigPluricanonicalSystem k K m Δ :=
  .of_forall_mem fg hz basis fun i ↦ adjoin_le_fieldOfRatios g_ne mem (subset_adjoin k _ ⟨i, rfl⟩)

omit fg [CharZero k] in
/-- If `|m (K + Δ)|` is big, it has a section `g ≠ 0` whose multiples `g yᵢ` by some transcendence
basis `y` are sections too. -/
theorem HasBigPluricanonicalSystem.exists_mul_mem (big : HasBigPluricanonicalSystem k K m Δ) :
    ∃ (y : σ → K) (g : K), IsTranscendenceBasis k y ∧
    g ≠ 0 ∧ ∀ a ∈ insert 1 (range y), g * a ∈ pluriforms k z m Δ := by
  -- Some form `g` is not zero: the form `1` in dimension zero, and otherwise a member of a
  -- transcendence basis among the forms.
  obtain ⟨g, hg, ne⟩ : ∃ g ∈ pluriforms k z m Δ, g ≠ 0 := by
    obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty σ
    · exact ⟨1, fun _ _ _ _ ↦ by simp [jacobian], one_ne_zero⟩
    obtain ⟨y, basis, mem⟩ := hz.exists_forall_mul_mem one_ne_zero (big.isAlgebraic hz)
    exact ⟨1 * y i, mem i, by simpa using basis.1.ne_zero i⟩
  obtain ⟨y, basis, mem⟩ := hz.exists_forall_mul_mem ne (big.isAlgebraic hz)
  exact ⟨y, g, basis, ne, by simpa using! And.intro hg mem⟩

omit fg hz in
/-- If `|m (K + Δ)|` is big, it has sections `g (dy)^m ≠ 0` and `g yᵢ (dy)^m` for some transcendence
basis `y`. -/
theorem HasBigPluricanonicalSystem.exists_mul_mem_self (big : HasBigPluricanonicalSystem k K m Δ) :
    ∃ (n : ℕ) (y : Fin n → K) (g : K), IsTranscendenceBasis k y ∧
    g ≠ 0 ∧ ∀ a ∈ insert 1 (range y), g * a ∈ pluriforms k y m Δ := by
  -- Pass from any coordinates `z` to `y`, which multiplies the forms by a power of the Jacobian.
  obtain ⟨n, z, hz⟩ := exists_isTranscendenceBasis_fin big.fg
  obtain ⟨y, g, hy, ne, mem⟩ := big.exists_mul_mem hz
  obtain ⟨J, J_ne, change⟩ := hz.exists_mul_pow_mem_pluriforms_iff hy
  refine ⟨n, y, g * J ^ m, hy, mul_ne_zero ne (pow_ne_zero m J_ne), fun a ha ↦ ?_⟩
  rw [mul_right_comm]
  exact change.2 (mem a ha)

end FunctionField
