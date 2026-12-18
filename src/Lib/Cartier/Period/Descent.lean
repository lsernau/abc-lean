import Lib.Cartier.Order
import Lib.Cartier.Period.Cocycle
import Lib.Pluricanonical.Moduli.ViehwegZuo

/-!
# From Frobenius pullbacks to tensors in characteristic zero

This file passes from characteristic `p` to zero for the Viehweg–Zuo sheaf of
`Lib.Cartier.Period.LeadingPart`. Here `E ⊆ K ⊆ L` are function fields over `ℚ`, with `E` and `K`
algebraically closed in `L`, and `τ` are coordinates of `E`. A
*tensor* is a combination of products `duᵢ ⊗ ⋯ ⊗ duⱼ`, and `dτ` is the wedge of all `dτᵢ`. A tensor
is *logarithmic* if at each prime divisor it takes regular values on the vector fields tangent to a
given divisor, the boundary `Δ`. We compute in the ultraproduct of the reductions `R` of `L` modulo
the primes `p`. There the *internal ring* `S°` of a set `S` consists of the polynomials of degree
`O(p)` in `S`, and the members of its `L`-span have *bounded poles* on (or above) `S`.

Let `s ≠ 0` be a tensor in the Frobenius pullbacks of the differentials of `K` with bounded poles
above `E`. Suppose that `s ⊗ (dτ)^p` and its multiples by certain powers of the `τᵢ^p` have bounded
poles on tangent fields. Then for some tensor `π ≠ 0` in the `dτᵢ`, the tensor `π ⊗ (dτ)²` and its
multiples by the `τᵢ` are logarithmic (`hasViehwegZuoSheaf_of_mem_boundedPoleRing`). A coefficient
over the constants of `L / E`, the members of the ultraproduct that the derivations over `E` kill,
moves `s` to `E°` and keeps the bounds (`exists_mem_internalRingOf_keeping_boundedPoles`). The
Cartier operator then moves it to characteristic zero. At each divisor that does not contain `E`,
almost all multipliers in `τ` remove the bounded poles (`multipliers`), and almost all serve all
these divisors, as the images lie in a space of finite dimension.
The result `π` involves only the `dτᵢ`, since its values on the
fields that preserve `E` lie in `E`.

Reference: Katz, Nilpotent connections and the monodromy theorem, 1970, Thm 5.1.
-/

open Filter FunctionField Set Submodule

namespace Cartier.Reduction

variable {K L I σ : Type} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  {R : Reduction ℚ L} {x : R.Ultraproduct} {O : ValuationSubring K} {q : ℕ}

/-! ### Coefficients over the constants

The *constants* of `L / K` are the members of the ultraproduct that the derivations over `K`
kill. -/

/-- On the generic fibre of `L / K`, a function with bounded poles is a combination over `L` of
constants. -/
theorem boundedPoleRing_le_adjoin_constants :
    R.boundedPoleRing (range (algebraMap K L)) ≤ Algebra.adjoin L (R.constants K) :=
  Algebra.adjoin_mono fun _ hr ↦ mem_constants_of_mem_internalRing subset_rfl hr

variable [IsIntegrallyClosedIn K L]

variable (R K) in
open IntermediateField in
/-- The field `L` of functions is linearly disjoint over `K` from the constants of `L / K`. -/
theorem linearDisjoint_adjoin_constants :
    (adjoin K (range (algebraMap L R.Ultraproduct))).LinearDisjoint (R.constants K) :=
  have disjoint : (IsScalarTower.toAlgHom K L _).fieldRange.LinearDisjoint (R.constants K) :=
    linearDisjoint_iff'.2 (Subalgebra.LinearDisjoint.symm (R.linearDisjoint_constants K))
  disjoint.of_le_left (adjoin_le_iff.2 subset_rfl)

/-- If a combination over `L` of constants has bounded poles on `S`, it is a combination of
constants with bounded poles on `S`. -/
theorem mem_span_of_mem_adjoin_constants (mem : x ∈ Algebra.adjoin L (R.constants K : Set _))
    {S : Set L} (hx : x ∈ R.boundedPoleRing S) :
    x ∈ span L (algebraMap (R.constants K) _ '' {b | b.1 ∈ R.boundedPoleRing S}) := by
  -- Write `x = ∑ aⱼ bⱼ`. The vectors `a` that give bounded poles are stable under differentiation,
  -- so they are spanned by vectors `e` over `K`. These give constants.
  obtain ⟨_, a, b, rfl⟩ := mem_span_set'.1 ((Algebra.adjoin_coe_eq_span L (R.constants K)).le mem)
  let Φ := Fintype.linearCombination L fun j ↦ (b j).1
  let V := (R.boundedPoleRing S).toSubmodule.comap Φ
  have derivative (δ : Derivation K L L) (v) : R.extend δ (Φ v) = Φ (δ ∘ v) := by
    simp [Φ, Fintype.linearCombination_apply, Algebra.smul_def, (b _).2 δ, mul_comm]
  have stable (δ : Derivation K L L) (v) (hv : v ∈ V) : δ ∘ v ∈ V := by
    simpa [V, derivative] using extend_mem_boundedPoleRing δ hv
  have constant (e) : Φ (algebraMap K L ∘ e) ∈ R.constants K :=
    fun δ ↦ by simp [derivative, Function.comp_def, ← Pi.zero_def]
  set W := span L (algebraMap (R.constants K) R.Ultraproduct '' _)
  have le : V ≤ W.comap Φ :=
    le_of_forall_derivation stable fun e he ↦ subset_span ⟨⟨_, constant e⟩, he, rfl⟩
  exact le hx

/-- **Coefficients over the constants do not raise poles.** Let `C` be the field of constants of
`L / K`, and let `x` be outside the `C`-span of `T ⊆ L`. Expand in a basis over `C` that contains a
basis of `L / K`, chosen so that members of `T` in it span the `K`-span of `T`. Some coefficient `ρ`
vanishes on `T` and not at `x`, and on each combination over `L` of constants it has bounded poles
wherever the combination has. -/
theorem exists_coefficient {T : Set L} (notMem : x ∉ span (R.constants K) (algebraMap L _ '' T)) :
    ∃ ρ : Module.Dual (R.constants K) R.Ultraproduct, ρ x ≠ 0 ∧
      (∀ t ∈ T, ρ (algebraMap L _ t) = 0) ∧ ∀ y ∈ Algebra.adjoin L (R.constants K : Set _),
        ∀ S : Set L, y ∈ R.boundedPoleRing S → (ρ y).1 ∈ R.boundedPoleRing S := by
  obtain ⟨ρ, ne, kills, values⟩ :=
    exists_dual_apply_ne_zero (R.linearDisjoint_adjoin_constants K) notMem
  refine ⟨ρ, ne, kills, fun y hy S bounded ↦ ?_⟩
  -- The constants with bounded poles on `S` form a space `N` over `K`, and `y` lies in its
  -- `L`-span.
  let N := ((R.boundedPoleRing S).restrictScalars K).comap (R.constants K).val
  exact (span_eq N.toSubmodule).le (values _ _ (mem_span_of_mem_adjoin_constants hy bounded))

/-- **A function with bounded poles that is constant on the fibres comes from the base.** Let `x` in
the ultraproduct be a combination over `L` of polynomials, of degree linear in `p`, in members of a
valuation ring `O` of `K`. If the derivations of `L / K` kill `x`, it is one such polynomial times a
member of `K`. -/
theorem exists_smul_eq_of_mem_constants (constant : x ∈ R.constants K)
    (hx : x ∈ R.boundedPoleRing (algebraMap K L '' O)) :
    ∃ a : K, ∃ y ∈ R.internalRing (algebraMap K L '' O), a • y = x := by
  -- The constants `C` are linearly disjoint from `L`, so the coefficients can be taken in `K`.
  let C := R.constants K
  set A := R.internalRing (algebraMap K L '' O)
  have combination : x ∈ span L (algebraMap C _ '' {r | r.1 ∈ A}) := by
    refine span_mono (fun r hr ↦ ?_) (mem_span_of_mem_boundedPoleRing hx)
    exact ⟨⟨r, mem_constants_of_mem_internalRing (image_subset_range ..) hr⟩, hr, rfl⟩
  have rational : ⟨x, constant⟩ ∈ span K {r : C | r.1 ∈ A} :=
    mem_span_of_algebraMap_mem_span (R.linearDisjoint_adjoin_constants K) combination
  -- A common denominator `d` moves them into `O`.
  obtain ⟨d, mem⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors O) K _ _ rational
  have integral {y} (hy : y ∈ span O {r : C | r.1 ∈ A}) : y.1 ∈ A := span_induction (fun _ ↦ id)
    (zero_mem _) (fun _ _ _ _ ↦ add_mem) (fun a _ _ ↦ smul_mem_internalRing ⟨a, a.2, rfl⟩) hy
  exact ⟨(d : K)⁻¹, _, integral mem, inv_smul_smul₀ (by simp) x⟩

/-- A constant of `L / K` with bounded poles on the generic fibre is a polynomial of degree `O(p)`
in members of `K`. -/
theorem mem_internalRingOf_of_mem_constants (constant : x ∈ R.constants K)
    (hx : x ∈ R.boundedPoleRing (range (algebraMap K L))) : x ∈ R.internalRingOf K := by
  rw [internalRingOf]
  rw [← image_univ] at hx ⊢
  obtain ⟨a, r, hr, rfl⟩ := exists_smul_eq_of_mem_constants (O := ⊤) constant hx
  exact smul_mem_internalRing ⟨a, trivial, rfl⟩ hr

/-! ### The Cartier operator of the moduli -/

variable [Fintype I] [Fintype σ] [DecidableEq σ] {E : IntermediateField ℚ K} {τ : σ → E}
  (hτ : IsTranscendenceBasis ℚ τ)
include hτ

/-- **The Cartier operator `Φ` of the base `E` removes poles of bounded order at a divisor of `K`.**
Let `O` be a prime divisor of `K` that does not contain `E`. Let the `sᵢ` be polynomials of degree
`O(p)` in `E`, let `uᵢ ∈ K`, and let the poles of `∑ uᵢ^p sᵢ` above `O` have an order that is
bounded independently of `p` (`boundedPoleRing`). Then `∑ uᵢ Φ (sᵢ w)` is regular at `O`, up to a
fixed factor, for almost all multipliers `w` in the coordinates `τ` (`multipliers`). The factor is
`β^(#τ + 1) det (vⱼ τᵢ)`, where the vector fields `v` preserve `O`, and `β` and all `β τᵢ` lie in
`O`. Regular means: in the span of `O` over the constants modulo `p`. -/
theorem eventually_sum_smul_cartier_mem (hO : IsDivisorial ℚ O) (pole : ¬O.IsOver E)
    {v : σ → Derivation ℚ K K} (hv : ∀ i, ∀ a ∈ O, v i a ∈ O) {β : K} (hβ : β ∈ O)
    (cancels : ∀ l, β * τ l ∈ O) {u : I → K} {s : I → R.Ultraproduct}
    (mem : ∀ i, s i ∈ R.internalRingOf E)
    (bounded : ∑ i, R.frob (u i) * s i ∈ R.boundedPoleRing (algebraMap K L '' O)) :
    ∀ᶠ w in R.multipliers τ,
      ∑ i, (β ^ (Fintype.card σ + 1) * jacobian v (τ ·) * u i) •
        R.cartier (algebraMap E L ∘ τ) (s i * w) ∈ R.constantSpan (algebraMap K L '' O) := by
  -- Take coordinates `ζ` of `K / E` in `O` whose partial derivatives preserve `O`.
  classical
  have := R.fg.tower_bot K
  obtain ⟨_, ζ, hζ, ζ_mem, regular⟩ := hO.exists_forall_partials_mem E
  -- The fields `V = (v, ∂/∂ζ)` preserve `O`, and `J = dτ(v)` is the value of `dτ ∧ dζ` on them.
  -- Write `t` for `τ` in `K`.
  let V := Sum.elim v fun j ↦ (partials E ζ j).restrictScalars ℚ
  have tangent (j) : IsTangentAt ∅ O (V j) := isTangentAt_empty_iff.2 (j.rec hv regular)
  set t : σ → K := (τ ·)
  set J := jacobian v t
  have value := calc jacobian V (Sum.elim t ζ)
    _ = J * jacobian (partials E ζ) ζ := jacobian_sumElim_of_apply_eq_zero
      (fun i j ↦ (partials E ζ j).map_algebraMap (τ i)) _
    _ = J := by rw [hζ.jacobian_self, mul_one]
  -- The sum is constant on the fibres of `L / K`. Write it as `a y` with `a ∈ K` and `y ∈ O°`, and
  -- put `Z = ζ^(p - 1)`. As `O` does not contain `E`, the multipliers remove any pole of `a`.
  have constant : ∑ i, R.frob (u i) * s i ∈ R.constants K := sum_mem fun i _ ↦
    mul_mem (R.extend_frob · _) (mem_constants_of_mem_internalRing
      (by simp [range_subset_iff, IsScalarTower.algebraMap_apply E K L]) (mem i))
  obtain ⟨a, y, hy, product⟩ := exists_smul_eq_of_mem_constants constant bounded
  let Z := ∏ j, R.pow (· - 1) (ζ j)
  have hZ : Z ∈ R.internalRing (algebraMap K L '' O) :=
    prod_pow_pred_mem_internalRing fun j ↦ mem_image_of_mem _ (ζ_mem j)
  have basis : IsTranscendenceBasis ℚ (Sum.elim t ζ) := hτ.sumElim_algebraMap hζ
  have bound : ∀ᶠ w in R.multipliers τ,
      (β ^ (Fintype.card σ + 1) * jacobian V (Sum.elim t ζ)) •
        R.cartier (algebraMap K L ∘ Sum.elim t ζ) (a • (y * Z) * w) ∈
          R.constantSpan (algebraMap K L '' O) :=
    eventually_smul_cartier_mem_constantSpan basis hO hτ tangent hβ cancels
      pole.elim (mul_mem hy hZ) (smul_smul _ a (y * Z))
  -- The operator `Ψ` for `(t, ζ)` takes `uᵢ^p sᵢ w Z` to `uᵢ Φ (sᵢ w)`.
  have image : algebraMap K L ∘ t = algebraMap E L ∘ τ := rfl
  have independent := basis.1.algebraMap_comp (L := L)
  rw [Sum.comp_elim, image] at independent bound
  filter_upwards [bound, eventually_mem_internalRing τ] with w bound hw
  set Ψ := R.cartier (Sum.elim (algebraMap E L ∘ τ) (algebraMap K L ∘ ζ))
  have term (i) :
      Ψ (R.frob (u i) * (s i * w * Z)) = u i • R.cartier (algebraMap E L ∘ τ) (s i * w) := by
    rw [cartier_frob_mul, cartier_sumElim_mul_prod_pow hτ (mul_mem (mem i) hw) independent]
  have expansion : a • (y * Z) * w = ∑ i, R.frob (u i) * (s i * w * Z) := by
    simp only [← smul_mul_assoc, product, Finset.sum_mul, mul_assoc, mul_comm Z]
  simpa only [expansion, map_sum, term, value, Finset.smul_sum, smul_smul] using bound

variable [IsIntegrallyClosedIn E L] {s : I → R.Ultraproduct} {i₀ : I} (ne : s i₀ ≠ 0)
include ne

omit [IsIntegrallyClosedIn K L] in
/-- **From Cartier images to a vector in characteristic zero.** Let `Φ` be the Cartier operator for
the coordinates `τ` of `E`, and `s` a vector of polynomials of degree `O(p)` in `E`. Some vector `π`
over `K`, nonzero at a given index where `s` is, inherits the linear conditions on the vectors
`Φ (s w)`. Precisely, let `b` be a vector over `K`, and `S ⊆ K` a space over the algebraic numbers
in `E`. If `∑ bᵢ Φ (sᵢ w)` lies in the span of `S` over the constants modulo `p`, for almost all
multipliers `w` in `τ` (`multipliers`), then `∑ bᵢ πᵢ ∈ S`. -/
theorem exists_coeffs_mem_of_cartier_mem
    (mem : ∀ i, s i ∈ R.internalRingOf E) :
    ∃ π : I → K, π i₀ ≠ 0 ∧ ∀ (b : I → K) (S : Submodule (algebraicClosure ℚ E) K),
      (∀ᶠ w in R.multipliers τ, ∑ i, b i • R.cartier (algebraMap E L ∘ τ) (s i * w) ∈
        R.constantSpan (algebraMap K L '' S)) → ∑ i, b i * π i ∈ S := by
  -- The vectors `a w` of the images of the `sᵢ w` lie in a space of finite dimension. So almost all
  -- of them obey all linear conditions that hold for almost all multipliers. Take one that is not
  -- zero.
  let a (w i) := R.cartier (algebraMap E L ∘ τ) (s i * w)
  choose V _ fg finite using fun i ↦ exists_fg_eventually_cartier_mem hτ (mem i) τ
  have inside : ∀ᶠ w in R.multipliers τ, a w ∈ pi univ V := by simpa using finite
  obtain ⟨w, a_ne : a w i₀ ≠ 0,
      all : ∀ G : Submodule _ _, (∀ᶠ w' in R.multipliers τ, a w' ∈ G) → a w ∈ G⟩ :=
    ((frequently_cartier_mul_ne_zero hτ (mem i₀) ne).and_eventually
      ((fg_pi fg).eventually_forall_mem inside)).exists
  -- The constants are linearly disjoint from `K` over the field `F` of these numbers. So some
  -- `K`-linear `ρ` turns combinations over the constants into combinations over `F`.
  let F := algebraicClosure ℚ E
  have := IsIntegrallyClosedIn.trans F E L
  obtain ⟨ρ, ρ_ne, -, values : ∀ S : Set K, ∀ y ∈ span _ (algebraMap K _ '' S), ρ y ∈ span F S⟩ :=
    exists_dual_apply_ne_zero (T := ∅) (x := a w i₀)
      ((R.linearDisjoint_internalConstants F).of_le_right' K) (by simpa)
  refine ⟨ρ ∘ a w, ρ_ne, fun b S bound ↦ ?_⟩
  -- The hypothesis is a linear condition on the vectors, so `a w` obeys it.
  let ℓ := dotProductBilin R.InternalConstants R.InternalConstants (algebraMap K R.Ultraproduct ∘ b)
  have value (y) : ℓ y = ∑ i, b i • y i := by simp [ℓ, dotProduct, Algebra.smul_def]
  have obeys : ℓ (a w) ∈ R.constantSpan (algebraMap K L '' S) :=
    all (.comap ℓ (R.constantSpan _)) (by simpa only [Submodule.mem_comap, value])
  rw [constantSpan, image_image] at obeys
  simpa [value] using values S _ obeys

omit [IsIntegrallyClosedIn K L] [Fintype σ] [DecidableEq σ] hτ in
/-- **A coefficient moves a vector to the base `E` and keeps its bounds on poles.** Let the `sᵢ` be
combinations over `L` of members of `E°`, the ring of the classes of polynomials in `E` whose degree
is at most a constant times `p` (`internalRingOf`). There are `s'ᵢ ∈ E°`, nonzero at a given index
where `s` is, with this property: for `uᵢ ∈ K` and `S ⊆ L`, if `∑ uᵢ^p sᵢ` is a combination over `L`
of members of `S°` (`boundedPoleRing`), so is `∑ uᵢ^p s'ᵢ`. -/
theorem exists_mem_internalRingOf_keeping_boundedPoles
    (mem : ∀ i, s i ∈ R.boundedPoleRing (range (algebraMap E L))) :
    ∃ s' : I → R.Ultraproduct, s' i₀ ≠ 0 ∧ (∀ i, s' i ∈ R.internalRingOf E) ∧
      ∀ (u : I → K) (S : Set L), ∑ i, R.frob (u i) * s i ∈ R.boundedPoleRing S →
        ∑ i, R.frob (u i) * s' i ∈ R.boundedPoleRing S := by
  -- Take a coefficient `κ s` over the constants `C` of `L / E`.
  let C := R.constants E
  obtain ⟨κ, κ_ne, -, keeps : ∀ y ∈ Algebra.adjoin L (C : Set _), ∀ S : Set L,
      y ∈ R.boundedPoleRing S → (κ y).1 ∈ R.boundedPoleRing S⟩ :=
    exists_coefficient (K := E) (T := ∅) (x := s i₀) (by simpa)
  have combination (i) : s i ∈ Algebra.adjoin L (C : Set _) :=
    boundedPoleRing_le_adjoin_constants (mem i)
  refine ⟨(κ <| s ·), by simpa, fun i ↦ mem_internalRingOf_of_mem_constants (κ _).2
    (keeps _ (combination i) _ (mem i)), fun u S bounded ↦ ?_⟩
  -- The `p`-th powers `e` are constants, over which `κ` is linear.
  let e (i) : C := ⟨R.frob (u i), (R.extend_frob · _)⟩
  simpa [e] using keeps (∑ i, e i • s i)
    (sum_mem fun i _ ↦ mul_mem (Algebra.subset_adjoin (e i).2) (combination i)) S bounded

variable (τ) in
/-- The function `y ∈ K` is regular, up to a fixed factor, where the member `x` of the ultraproduct
has bounded poles: above the base `E`, whose coordinates are `τ`, and above the prime divisors of
`K` that do not contain `E`. Here `x` has *bounded poles above* `S ⊆ K` if it is a combination over
`L` of polynomials of degree `O(p)` in `S` (`boundedPoleRing`). For example, this holds for `y = 0`
and every `x`. -/
structure RegularWhereBounded (x : R.Ultraproduct) (y : K) : Prop where
  /-- If `x` has bounded poles above `E`, then `y ∈ E`. -/
  mem_base (bounded : x ∈ R.boundedPoleRing (algebraMap K L '' E)) : y ∈ E
  /-- If `x` has bounded poles above `O`, then `β^(#τ + 1) det (vⱼ τᵢ) y ∈ O`, where the vector
  fields `vⱼ` preserve `O`, and `β` cancels the poles of `τ`: it and all `β τᵢ` lie in `O`. -/
  mul_mem {O : ValuationSubring K} (hO : IsDivisorial ℚ O) (pole : ¬O.IsOver E)
    (bounded : x ∈ R.boundedPoleRing (algebraMap K L '' O))
    {v : σ → Derivation ℚ K K} (hv : ∀ i, ∀ a ∈ O, v i a ∈ O)
    {β : K} (hβ : β ∈ O) (cancels : ∀ i, β * τ i ∈ O) :
    β ^ (Fintype.card σ + 1) * jacobian v (τ ·) * y ∈ O

/-- **Bounds on poles modulo `p` give regularity in characteristic zero, up to a factor.** A family
`s` with bounded poles above `E` descends to a family `π` in `K`, nonzero at a given index `i₀`
where `s` is, such that for all `uᵢ ∈ K` the sum `∑ uᵢ πᵢ` is regular up to this factor where
`∑ uᵢ^p sᵢ` has bounded poles (`RegularWhereBounded`). That is, it lies in `E` if the poles are
bounded above `E`; if they are bounded above a prime divisor that does not contain `E`, then it is
regular there after multiplication by `β^(#τ + 1) det (vⱼ τᵢ)`. -/
theorem exists_coeffs_regular_of_boundedPoles
    (mem : ∀ i, s i ∈ R.boundedPoleRing (algebraMap K L '' E)) :
    ∃ π : I → K, π i₀ ≠ 0 ∧
      ∀ u : I → K, RegularWhereBounded τ (∑ i, R.frob (u i) * s i) (∑ i, u i * π i) := by
  -- Replace `s` by a vector `s'` in `E°` with the same bounds. Let `π` inherit the linear
  -- conditions on the images of the `s' w` under the operator `Φ`.
  have image : algebraMap K L '' E = range (algebraMap E L) := image_eq_range ..
  rw [image] at mem
  obtain ⟨s', s'_ne, internal, keeps⟩ :=
    exists_mem_internalRingOf_keeping_boundedPoles (K := K) ne mem
  let Φ := R.cartier (algebraMap E L ∘ τ)
  obtain ⟨π, π_ne, descends : ∀ (b : I → K) (S : Submodule _ K),
      (∀ᶠ w in _, ∑ i, b i • Φ (s' i * w) ∈ R.constantSpan (algebraMap K L '' S)) →
        ∑ i, b i * π i ∈ S⟩ := exists_coeffs_mem_of_cartier_mem hτ s'_ne internal
  refine ⟨π, π_ne, fun u ↦ ⟨fun bounded ↦ ?_, fun {O} hO pole bounded v hv β hβ cancels ↦ ?_⟩⟩
  · -- The sum `x` for `s'` is a constant of `L / E`, so it lies in `E°`.
    let x := ∑ i, R.frob (u i) * s' i
    have constant : x ∈ R.constants E := sum_mem fun i _ ↦
      mul_mem (R.extend_frob · _) (mem_constants_of_mem_internalRing subset_rfl (internal i))
    have hx : x ∈ R.internalRingOf E :=
      mem_internalRingOf_of_mem_constants constant (image ▸ keeps u _ bounded)
    -- The operator takes `E°` to combinations of members of `E`.
    have images : ∀ᶠ w in R.multipliers τ,
        ∑ i, u i • Φ (s' i * w) ∈ R.constantSpan (algebraMap K L '' E) := by
      obtain ⟨U, le, -, inside⟩ := exists_fg_eventually_cartier_mem hτ hx τ
      filter_upwards [inside] with w (hw : Φ (x * w) ∈ U)
      simpa only [Φ, x, Finset.sum_mul, mul_assoc, map_sum, cartier_frob_mul, image] using le hw
    exact descends u { E.toAddSubmonoid with smul_mem' a _ := mul_mem a.1.2 } images
  -- The operator removes bounded poles above `O`.
  have regular : ∑ i, β ^ (Fintype.card σ + 1) * jacobian v (τ ·) * u i * π i ∈ O :=
    descends _ hO.extendScalars.isOver.toSubalgebra.toSubmodule
      (eventually_sum_smul_cartier_mem hτ hO pole hv hβ cancels internal (keeps u _ bounded))
  simpa only [Finset.mul_sum, mul_assoc] using regular

omit ne

/-! ### Tensors -/

variable {ι : Type} [Fintype ι] {ζ : ι → K} (hζ : IsTranscendenceBasis E ζ) {u : σ ⊕ ι → K}
  (hu : u = Sum.elim (τ · : σ → K) ζ)
include hζ hu

omit [IsIntegrallyClosedIn K L] [IsIntegrallyClosedIn E L] [Fintype σ] [Fintype ι] in
/-- Let `u = (τ, ζ)` consist of transcendence bases of `E` and of `K / E`. The vector field
`g ∂/∂uⱼ` preserves `E` if `uⱼ` is one of the `ζ`, or if `g ∈ E`. -/
theorem smul_partials_mem {j : σ ⊕ ι} [DecidableEq ι] {g : K} (hg : j.isLeft → g ∈ E) (b : E) :
    (g • partials ℚ u j) b ∈ E := by
  -- The `dτᵢ` span the differentials of `E`, so it is enough to test the field on the `τᵢ`.
  have basis : IsTranscendenceBasis ℚ u := hu ▸ hτ.sumElim_algebraMap hζ
  have coordinate (i) : (g • partials ℚ u j) (u (.inl i)) ∈ E := by
    -- The value is `g` if `uⱼ = τᵢ`, and `0` if not.
    by_cases eq : j = .inl i
    · simpa [basis.1.partials_apply, eq] using hg (by simp [eq])
    · simp [basis.1.partials_apply, eq]
  subst hu
  exact Derivation.map_mem_of_span_eq_top _ hτ.span_range_kaehlerDifferential_eq_top
    (algebraMap E K) (stable := fun b _ ↦ E.mul_mem b.2) (const_mem := by simp [-eq_ratCast])
    coordinate b

omit [IsIntegrallyClosedIn K L] [IsIntegrallyClosedIn E L] in
/-- **A tensor that preserves `E` involves only the `dτᵢ`.** Let `u = (τ, ζ)` consist of
transcendence bases of `E` and of `K / E`. Let `π ≠ 0` be a tensor of degree `q` in the `duᵢ` whose
values on the vector fields that preserve `E` lie in `E`. Then `π` is a tensor `π' ≠ 0` in the `dτᵢ`
alone, with coefficients in `E`. -/
theorem exists_tensor_on_base {π : (Fin q → σ ⊕ ι) → K} (ne : π ≠ 0)
    (values : ∀ v : Fin q → Derivation ℚ K K, (∀ r (b : E), v r b ∈ E) →
      ∑ I, (∏ r, v r (u (I r))) * π I ∈ E) :
    ∃ π' ≠ (0 : (Fin q → σ) → K), (∀ ψ, π' ψ ∈ E) ∧
      ∀ y : (Fin q → σ ⊕ ι) → K, ∑ I, y I * π I = ∑ ψ, y (.inl ∘ ψ) * π' ψ := by
  -- Test `π` on fields `g r ∂/∂u_(I r)`, on which only the term `I` remains.
  classical
  have basis : IsTranscendenceBasis ℚ u := hu ▸ hτ.sumElim_algebraMap hζ
  have multiple (I) (g : Fin q → K) (hg : ∀ r, (I r).isLeft → g r ∈ E) :
      (∏ r, g r) * π I ∈ E := by
    simpa [basis.1.partials_apply, Finset.prod_ite_zero, ← funext_iff] using
      values _ fun r ↦ smul_partials_mem hτ hζ hu (hg r)
  -- If `I` involves `ζ j`, all multiples of `π I` lie in `E`, but `ζ j` does not. So `π I = 0`.
  have zero (I) (hI : I ∉ range (Sum.inl ∘ ·)) : π I = 0 := by
    obtain ⟨r, j, eq⟩ : ∃ r j, I r = .inr j := by
      simpa [eq_comm (b := I), ← range_subset_range_iff_exists_comp, range_subset_iff, range_inl,
        Sum.isRight_iff] using hI
    by_contra ne
    have mem : ζ j / π I * π I ∈ E := by
      simpa using multiple I (Pi.mulSingle r (ζ j / π I)) fun r' left ↦ by
        simp [show r' ≠ r by grind]
    exact hζ.1.transcendental j (.of_mem (by simpa [ne] using mem))
  obtain ⟨I₀, π_ne⟩ := Function.ne_iff.1 ne
  obtain ⟨ψ₀, rfl⟩ := not_imp_comm.1 (zero I₀) π_ne
  refine ⟨(π <| .inl ∘ ·), Function.ne_iff.2 ⟨ψ₀, π_ne⟩,
    fun ψ ↦ by simpa using multiple _ 1 (by simp), fun y ↦ .symm ?_⟩
  exact Fintype.sum_of_injective _ Sum.inl_injective.comp_left _ _ (by simp +contextual [zero])
    fun _ ↦ rfl

/-- **Descent along Frobenius**: a tensor modulo almost all primes `p` gives a tensor in
characteristic zero. Let `u = (τ, ζ)` consist of coordinates of `E` and of `K / E`. Let `s ≠ 0` be a
tensor of degree `q` in the `duᵢ` with coefficients in the ultraproduct of the reductions; its value
on vector fields `v r` is `∑ I, (∏ r, v r (u (I r)))^p s I`. Let the values on the fields that
preserve `E` have poles of an order bounded independently of `p` above `E` (`boundedPoleRing`;
hypothesis `generic`). At each prime divisor `O` of `K` let the same hold for the values of
`a^((#τ + 2) p) s ⊗ (dτ)^p` on fields tangent to the boundary `Δ` (hypothesis `bounded`). There `s`
is evaluated on the fields `η`, and `dτ` on the fields `v`, with value `jacobian v τ`. The factor
`a` is `1` or any `τᵢ`; its power cancels the poles that the Cartier operator leaves. Then for some
tensor `π ≠ 0` of degree `q` in the `dτᵢ` alone, the tensor `π ⊗ (dτ)²` and its multiples by the
`τᵢ` are regular on such fields (`HasViehwegZuoSheaf`). -/
theorem hasViehwegZuoSheaf_of_mem_boundedPoleRing {s : (Fin q → σ ⊕ ι) → R.Ultraproduct}
    (ne : s ≠ 0)
    (generic : ∀ v : Fin q → Derivation ℚ K K, (∀ r (b : E), v r b ∈ E) →
      ∑ I, R.frob (∏ r, v r (u (I r))) * s I ∈ R.boundedPoleRing (algebraMap K L '' E))
    {Δ : Set (ValuationSubring K)}
    (bounded : ∀ O : ValuationSubring K, IsDivisorial ℚ O →
      ∀ v : σ → Derivation ℚ K K, (∀ i, IsTangentAt Δ O (v i)) →
      ∀ η : Fin q → Derivation ℚ K K, (∀ r, IsTangentAt Δ O (η r)) →
      ∀ a ∈ insert 1 (range (τ · : σ → K)),
        ∑ I, R.frob (a ^ (Fintype.card σ + 2) * jacobian v (τ ·) * ∏ r, η r (u (I r))) * s I ∈
          R.boundedPoleRing (algebraMap K L '' O)) :
    HasViehwegZuoSheaf ℚ Δ (τ ·) q := by
  -- The coefficients of `s` are its values on the coordinate fields, which preserve `E`.
  classical
  have basis : IsTranscendenceBasis ℚ u := hu ▸ hτ.sumElim_algebraMap hζ
  have mem (I) : s I ∈ R.boundedPoleRing (algebraMap K L '' E) := by
    simpa [basis.1.partials_apply, Finset.prod_ite_zero, ← funext_iff, apply_ite, -map_prod] using
      generic _ fun r ↦ smul_partials_mem hτ hζ hu (j := I r) fun _ ↦ one_mem E
  -- Descend `s`. The result is a tensor `π` in the `dt`, where `t` is `τ` read in `K`.
  set t : σ → K := (τ ·)
  obtain ⟨I₀, s_ne⟩ := Function.ne_iff.1 ne
  obtain ⟨π₀, π₀_ne, descends⟩ := exists_coeffs_regular_of_boundedPoles hτ s_ne mem
  obtain ⟨π, π_ne, π_mem, on_base⟩ := exists_tensor_on_base hτ hζ hu
    (Function.ne_iff.2 ⟨I₀, π₀_ne⟩) fun v preserves ↦ (descends _).mem_base (generic v preserves)
  -- Test `a π ⊗ dt ⊗ dt` at `O`.
  refine ⟨π, π_ne, fun a ha O hO η hη v tangent ↦ ?_⟩
  set J := jacobian v t
  have regular (i) : ∀ b ∈ O, v i b ∈ O := fun _ hb ↦ (tangent i).apply_mem hb
  by_cases base : O.IsOver E
  · -- If `O` contains `E`, all factors are regular: the coefficients of `π` lie in `E`.
    have π_mem (ψ) : π ψ ∈ O := base ⟨_, π_mem ψ⟩
    have t_mem (i) : t i ∈ O := base (τ i)
    have a_mem : a ∈ O := insert_subset O.one_mem (range_subset_iff.2 t_mem) ha
    have J_mem : J ∈ O := jacobian_mem fun i _ ↦ regular _ _ (t_mem i)
    exact mul_mem (mul_mem a_mem (sum_mem fun ψ _ ↦ mul_mem (π_mem ψ)
      (prod_mem fun r _ ↦ (hη r).apply_mem (t_mem _)))) (pow_mem J_mem 2)
  -- Let `β` be the member of `1, t` with the largest pole.
  obtain ⟨⟨β, hβ⟩, β_ne : β ≠ 0, largest⟩ := exists_inChart (ι := ↥(insert 1 (range t))) (x := (↑))
    (Function.ne_iff.2 ⟨⟨1, mem_insert ..⟩, one_ne_zero⟩) O
  let y (I : Fin q → σ ⊕ ι) := β ^ (Fintype.card σ + 2) * J * ∏ r, η r (u (I r))
  -- Descent leaves one factor `β`, whose pole is at least that of `a`.
  have value : β⁻¹ ^ (Fintype.card σ + 1) * J * ∑ I, y I * π₀ I ∈ O :=
    (descends y).mul_mem hO base (bounded O hO v tangent η hη β hβ) regular
      (by simpa using largest ⟨1, mem_insert ..⟩)
      fun i ↦ inv_mul_eq_div β _ ▸ largest ⟨t i, by simp⟩
  -- The claimed value is this one times `a / β`.
  rw [on_base] at value
  convert mul_mem value (largest ⟨a, ha⟩) using 1
  simp only [y, hu, inv_pow, Finset.mul_sum, Finset.sum_mul, Function.comp, Sum.elim_inl]
  exact Finset.sum_congr rfl fun ψ _ ↦ by field

end Cartier.Reduction
