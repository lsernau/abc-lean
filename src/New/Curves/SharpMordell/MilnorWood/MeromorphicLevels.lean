import New.Curves.SharpMordell.MilnorWood.AlgebraicTower
import Lib.BDivisor.SeshadriTower
import New.Curves.SharpMordell.MilnorWood.Variety

/-!
# The levels of a tower as fields of meromorphic functions

This file turns the sections of a divisor on finite covers, in any dimension, into the holomorphic
maps to Hilbert spaces that the `L²` Milnor–Wood inequality (`MilnorWood.Variety`) asks for. Let
`K / k` be a function field, `k ⊆ ℂ`; divisors have a real coefficient at each valuation. An
*algebraic monodromy tower*, or *tower*, `A` (`AlgebraicMonodromyTower`) consists of a monodromy
`ρ : π₁(M) → G` on a model `M` of `K` and a Galois extension `Ω / K` of meromorphic functions on the
universal cover, fixed by the kernel of `ρ` and no other loop. Its *Euler class* `ψ` lists the
translation numbers of the loops round the boundary `Δ`, and its *levels* `E` are the finite Galois
extensions of `K` in `Ω`. On `ℂˣ` with `G = ℤ` one has `ψ = r div x`, `Δ = {0, ∞}` and
`E = K(x ^ (1 / d))`. The first result is for `MilnorWood.Pseudoeffective`, the second for
`MilnorWood.CliffordSeveri`.
* `isGenericallyLarge`: if `ℂ / k` has infinite transcendence degree and a big divisor is positive
  only where `ψ ≠ 0`, then the tower stays infinite over each subvariety of positive dimension
  through a very general point (Kollár's generically large fundamental group). This makes Seshadri
  constants large on high levels.
* `exists_hasManySections`: if `k` is algebraically closed and `h⁰(E, N) ≥ c [E : K]` for
  arbitrarily large levels `E`, then on each level some monodromy with the Euler class `ψ` has many
  equivariant holomorphic maps to `ℓ²` of finite groups whose poles `N` bounds.

Both pull the tower back to another variety (`exists_comap`). If its function field contains `Ω`,
the monodromy there is trivial, so `ψ` vanishes. Over a level the conjugates of a section are the
coordinates of a map.
-/

open Filter Function FunctionField CartierBDivisor Module
open scoped Cardinal

namespace FunctionField.AlgebraicMonodromyTower

variable {k K k' F : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {ψ : CartierBDivisor k K}
  {Δ : Set (ValuationSubring K)} (A : AlgebraicMonodromyTower ψ Δ) [Field k'] [Algebra k' ℂ]
      [Field F]
  [Algebra k' F] [Algebra K F]

/-- **The tower pulls back to each variety over `K`.** Let `F ⊇ K` be a function field over an
algebraically closed field `k' ⊆ ℂ`, with a model `M'` that maps to the model of the tower. Then
`M'` carries an ordered monodromy with the pulled-back Euler class and boundary (in the proof, the
pull-back of that of the tower), and `Ω` embeds in the meromorphic functions on the universal cover
of `M'`, where again it is fixed by the loops with trivial monodromy and by no others. The embedding
`χ` can be chosen to extend a given embedding `ι` in `F` of a normal subextension `L` of `Ω`. This
is used with `L = Ω`, over larger constants `k'`, and for a level `L = F`. -/
theorem exists_comap [IsAlgClosed k'] [Algebra k k'] [Algebra k F] [IsScalarTower k k' ℂ]
    [IsScalarTower k k' F] [IsScalarTower k K F] {σ' : Type} [Fintype σ'] {ξ' : σ' → F}
    {M' : EtaleModel k' ξ'} (le : Set.MapsTo (algebraMap K F) A.model.ring M'.ring)
    {L : Type} [Field L] [Algebra K L] [Normal K L] [Algebra L A.Ω] [IsScalarTower K L A.Ω]
    (ι : L →ₐ[K] F) :
    ∃ (A' : OrderedMonodromy M' (pullback k' F ψ) {O | O.comap (algebraMap K F) ∈ Δ})
      (χ : A.Ω →+* A'.p.Meromorphic), (∀ a, χ (algebraMap L _ a) = algebraMap F _ (ι a)) ∧
        ∀ h, (∀ x, h • χ x = χ x) ↔ A'.ρ h = 1 := by
  -- The pull-back `θ` of holomorphic functions gives an embedding `χ` of `Ω` over `K`.
  obtain ⟨A', π, θ, ρ_eq_one, regular, smul_θ, -⟩ := A.monodromy.exists_comap le
  algebraize [(algebraMap F A'.p.Meromorphic).comp (algebraMap K F)]
  obtain ⟨χ, pulled : ∀ h, (∀ x, h • χ x = χ x) ↔ ∀ x, π h • A.φ x = A.φ x⟩ :=
    A.monodromy.exists_algHom_comap A.φ ⟨θ.toRingHom, regular⟩ smul_θ
  -- On `L` it differs from `ι` by an automorphism `s`. Extend `s` to `Ω` and take `χ ∘ s`, which
  -- has the same image as `χ`.
  obtain ⟨s, differs⟩ := Normal.exists_algEquiv_comp_eq K (χ.toRingHom.comp (algebraMap L _))
    ((algebraMap F _).comp ι.toRingHom) (by ext; simp [← IsScalarTower.algebraMap_apply])
  refine ⟨A', χ.toRingHom.comp (s.liftNormal A.Ω), by simpa using differs, fun h ↦ ?_⟩
  rw [ρ_eq_one, ← A.fixes_iff, ← pulled]
  exact ((s.liftNormal A.Ω).surjective.forall (p := fun x ↦ h • χ x = χ x)).symm

omit [Algebra k ℂ] in
/-- A section of a b-divisor with no positive coefficient at a prime divisor is a constant. -/
theorem _root_.FunctionField.CartierBDivisor.isAlgebraic_of_coeff_nonpos [CharZero k]
    [Algebra.EssFiniteType k K] {H : CartierBDivisor k K}
    (nonpos : ∀ O, IsDivisorial k O → H (O.realValuation k) ≤ 0) {f : K} (hf : f ∈ H.sections) :
    IsAlgebraic k f := by
  -- Otherwise `f` has a pole at a valuation ring, so at a prime divisor `O`.
  refine (isIntegral_iff_forall_mem_valuationSubring.2 fun U hU ↦ ?_).isAlgebraic
  by_contra pole
  obtain ⟨O, hO, -, pole⟩ :=
    exists_isDivisorial_notMem hU pole Set.finite_empty (Set.empty_subset _)
  have := hO.isDiscreteValuationRing
  rw [← valuationSubring_realValuation hO.isOver] at pole
  exact pole ((hf _).trans (Real.exp_le_one_iff.2 (nonpos O hO)))

-- The field `ℂ` has room for generic points: each field of finite transcendence degree over `k`
-- embeds in it.
variable [room : Fact (ℵ₀ ≤ Algebra.trdeg k ℂ)]

/-- **The tower is generically large.** Let `ℂ / k` have infinite transcendence degree, and let some
big divisor `H` be `≤ 0` wherever the Euler class `ψ` vanishes; for a curve this says that `ψ ≠ 0`.
Then the tower stays infinite over each variety of positive dimension through a very general point:
if `Ω` embeds in the function field of a variety over larger constants, the members of `K` are
constant on it (`IsGenericallyLarge`). -/
theorem isGenericallyLarge {H : CartierBDivisor k K} (big : H.IsBig)
    (support : ∀ v, ψ v = 0 → H v ≤ 0) :
    IsGenericallyLarge k K A.Ω := by
  -- Let `z` embed `Ω` in a function field `F / C`. Embed `C` in `ℂ`, with room to spare.
  intro C _ _ _ _ F _ _ _ _ _ z a
  let := (z.comp (IsScalarTower.toAlgHom k K A.Ω)).toAlgebra
  have finite : Algebra.trdeg k C < ℵ₀ := trdeg_lt_aleph0 k C
  obtain ⟨φ⟩ : Nonempty (C →ₐ[k] ℂ) := nonempty_algHom_of_trdeg_le (finite.le.trans room.out)
  let := φ.toAlgebra
  have tower : Algebra.trdeg k C + Algebra.trdeg C ℂ = Algebra.trdeg k ℂ := trdeg_add_eq k C
  have : Fact (ℵ₀ ≤ Algebra.trdeg C ℂ) :=
    ⟨le_of_not_gt fun lt ↦ (Cardinal.add_lt_aleph0 finite lt).not_ge (room.out.trans tower.ge)⟩
  -- The monodromy over `F` is trivial, as all loops fix `F` and hence `Ω`.
  obtain ⟨r, _⟩ := exists_hasDimension C F
  obtain ⟨ξ, hξ⟩ := HasDimension.exists_isTranscendenceBasis C F
  obtain ⟨M', -, ring_le⟩ := A.model.ring.exists_etaleModel hξ ∅
  obtain ⟨A', χ, (χ_eq : ∀ x, χ x = algebraMap F _ (z x)), fixes_iff⟩ :=
    A.exists_comap ring_le (L := A.Ω) ⟨z, fun _ ↦ rfl⟩
  have eq_one (h) : A'.ρ h = 1 := (fixes_iff h).1 fun x ↦ by rw [χ_eq, smul_algebraMap]
  -- So `ψ` vanishes at all prime divisors of `F`, and the sections of the multiples of `H` are
  -- constant on `F`.
  have zero (O) (hO : IsDivisorial C O) : pullback C F ψ (O.realValuation C) = 0 := by
    obtain ⟨h, turns, -⟩ := A'.exists_hasTranslationNumber hO
    rw [eq_one] at turns
    exact turns.eq_zero
  have := A.model.fg_field
  have algebraic {m : ℕ} {f} (hf : f ∈ (m • H).sections) : IsAlgebraic C (algebraMap K F f) :=
    isAlgebraic_of_coeff_nonpos (fun O hO ↦ nsmul_nonpos (support _ (zero O hO)) m)
      (algebraMap_mem_sections_pullback hf)
  -- Some multiple has sections `s ≠ 0` and `a s`, and `a` is their quotient.
  obtain ⟨m, s, s_ne, as_mem, s_mem⟩ :
      ∃ (m : ℕ) (s : K), s ≠ 0 ∧ a * s ∈ (m • H).sections ∧ s ∈ (m • H).sections := by
    simpa [and_comm] using big.exists_mul_mem_sections_nsmul ![a]
  change IsAlgebraic C (algebraMap K F a)
  rw [← mul_inv_cancel_right₀ s_ne a, map_mul, map_inv₀]
  exact (algebraic as_mem).mul (algebraic s_mem).inv

omit room in
/-- **From algebraic to analytic sections.** Let `k` be algebraically closed, let `N` have at least
`c [E : K]` independent sections on arbitrarily large levels `E`, and let `F` be a level. Then some
model of `F` carries an ordered monodromy, with the pull-back of `ψ` as its Euler class, that has
many sections (`HasManySections`): each finite part of its group maps injectively to a finite group
`Q` with `c [F : K] #Q` independent equivariant holomorphic maps to `ℓ²(Q)` whose poles are bounded
by `N`. The proof takes the pull-back of the monodromy of the tower, and `Q = Gal(E / F)` for a
large level `E`. For `F = K = k(x)`, `E = k(u)` with `u ^ d = x` and `N = ∞`, the section `u ^ j`,
`0 ≤ j ≤ d`, gives the map `(ζ ^ j u ^ j)_ζ`, where `ζ` runs over the `d`-th roots of unity. -/
theorem exists_hasManySections [IsAlgClosed k] (F : A.Level) {n : ℕ} [HasDimension k F n]
    {N : CartierBDivisor k K} {c : ℝ}
    (many : ∃ᶠ E : A.Level in atTop, c * finrank K E ≤ (pullback k E N).ell) :
    ∃ (ξ : Fin n → F) (M' : EtaleModel k ξ) (Δ' : _)
      (A' : OrderedMonodromy M' (pullback k F ψ) Δ'),
      A'.HasManySections A'.ρ (pullback k F N) (c * finrank K F) := by
  -- Take a model whose coordinates have at least the poles `2 N`.
  obtain ⟨ξ, hξ, le⟩ := exists_isTranscendenceBasis_le_poleDivisor (2 • pullback k F N)
  obtain ⟨M', -, ring_le⟩ := A.model.ring.exists_etaleModel hξ ∅
  -- The loops of this model act on `Ω` over `F`, so the image of the monodromy lies in
  -- `Gal(Ω / F)`.
  obtain ⟨A', χ, commutes, fixes_iff⟩ := A.exists_comap ring_le (.id K F)
  obtain ⟨κ, injective, smul_χ : ∀ h x, χ (κ (A'.ρ.rangeRestrict h) x) = h • χ x⟩ :=
    AlgHom.exists_injective_apply_eq_smul (K := F) ⟨χ, commutes⟩ fixes_iff
  refine ⟨ξ, M', _, A'.rangeRestrict, fun T ↦ ?_⟩
  -- Take a level `E ⊇ F` with many sections on which the members of `T` act differently.
  have separates : ∀ᶠ E : A.Level in atTop, Set.InjOn (fun g (x : E) ↦ κ g x) T :=
    FiniteGaloisIntermediateField.eventually_injOn (DFunLike.coe_injective.comp injective) T
  choose E large F_le injOn using
    (many.and_eventually ((eventually_ge_atTop F).and separates)).exists
  let := (IntermediateField.inclusion F_le).toAlgebra
  have : IsScalarTower k F E := .of_algebraMap_eq' rfl
  have : IsScalarTower F E A.Ω := .of_algebraMap_eq' rfl
  have : Free F E := .of_divisionRing ..
  have : FiniteDimensional F E := .right K ..
  have : IsGalois F E := .tower_top_of_isGalois K ..
  -- Restrict `κ` and `χ` to `E`, and use the vectors of conjugates, indexed by `Q = Gal(E / F)`.
  let q := (AlgEquiv.restrictNormalHom E).comp κ
  have q_eq (g x) : (q g x).1 = κ g x := (κ g).restrictNormal_commutes E x
  let φ : E →ₐ[F] A'.p.Meromorphic := ⟨χ.comp E.1.val, commutes⟩
  have compat (h x) : φ (q.comp A'.ρ.rangeRestrict h x) = h • φ x :=
    (congrArg χ (q_eq _ x)).trans (smul_χ h x)
  have distinct : Set.InjOn q T :=
    Set.InjOn.of_comp (g := fun σ (x : E) ↦ (σ x).1) (by simpa only [comp_def, q_eq] using injOn)
  have count : c * finrank K F * Fintype.card Gal(E/F) ≤ (pullback k E (pullback k F N)).ell := by
    rwa [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, mul_assoc, ← Nat.cast_mul,
      finrank_mul_finrank]
  exact ⟨_, _, _, q, distinct, count.trans (Nat.cast_le.2 (A'.ell_le_finrank_sections compat le))⟩

end FunctionField.AlgebraicMonodromyTower
