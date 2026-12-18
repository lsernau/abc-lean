import Lib.Cartier.Period.Descent
import Lib.Cartier.Period.Primitive

/-!
# The Viehweg–Zuo sheaf from the period of Frobenius

This file shows that a pluricanonical form on the fibres of a family gives a logarithmic tensor on
the base, the main step in the theorem of Viehweg and Zuo (there by Hodge theory);
`Lib.Pluricanonical.Moduli.Theorem` uses it. Here `E ⊆ K ⊆ L` are function fields over `ℚ`, each
algebraically closed in the next. The family `L / K` has `n` coordinates `z` and a form
`ω = f (dz)^m ≠ 0`; `E` has coordinates `τ` with top form `dτ`, and `Δ` is a boundary divisor of
`K`. Let `a` be `1` or any `τᵢ`. Suppose that `ω` is *defined over* `E`: it behaves above `E` as a
logarithmic form (`HasBoundedPrimitives`). On vector fields tangent to `Δ`, let
`(a^(#τ + 2) dτ)^m ⊗ ω` do so above each prime divisor of `K`. Then for some tensor `π ≠ 0` of
degree at most `n` in the `dτᵢ`, each `a π ⊗ (dτ)²` is regular on these fields
(`arakelov_inequality`).

Modulo almost all `p`, any `n` lifts of Frobenius give the pullback of `dz`, times `n! / pⁿ`, as a
Čech–de Rham cocycle. Put `φ = f^((p-1)/m)`. A function has *bounded poles* if it lies in the
`L`-span of the ring `O°` of polynomials of degree `O(p)` in the regular functions `O`. The global
`n`-form of a primitive `b` with `φ b` of bounded poles is a *period* (`HasPeriod`). It is not
exact. Modulo the forms `dy` with `φ y` of bounded poles it is linear in the cocycle, hence affine
in each lift (modulo all exact forms it does not depend on the lifts).
Lifts differ by vector fields, so its last nonzero iterated difference, the *leading part*, is a
tensor; this descends to `π`.

Reference: Viehweg–Zuo, Base spaces of non-isotrivial families of smooth minimal models, 2002, Thm
1.4; Popa–Schnell, Viehweg's hyperbolicity conjecture for families with maximal variation, 2017, Thm
B.
-/

open Filter Function FunctionField Set Cech

/-! ### Linear algebra -/

/-- Let `A` be a subring of a field `F`. An `A`-linear map `g` to `F` factors through each linear
map `f` whose kernel it kills. -/
theorem LinearMap.exists_comp_eq_of_ker_le {A F G M : Type} [CommRing A] [Field F] [Algebra A F]
    [FaithfulSMul A F] [AddCommGroup G] [Module A G] [AddCommGroup M] [Module A M]
    {f : G →ₗ[A] M} {g : G →ₗ[A] F} (le : f.ker ≤ g.ker) : ∃ ℓ : M →ₗ[A] F, ∀ x, ℓ (f x) = g x := by
  -- By Baer's criterion `F` is an injective module: a linear form `g` on an ideal that contains
  -- `a ≠ 0` is the multiplication by `g a / a`.
  have baer : Module.Baer A F := fun I g ↦ by
    obtain rfl | ⟨a, ha, ne⟩ := (eq_or_ne I ⊥).imp_right I.ne_bot_iff.1
    · exact ⟨0, by simp [Subsingleton.elim g 0]⟩
    refine ⟨.toSpanSingleton A F (g ⟨a, ha⟩ / algebraMap A F a), fun x hx ↦ ?_⟩
    have cross : x • g ⟨a, ha⟩ = a • g ⟨x, hx⟩ := by simp [← map_smul, mul_comm]
    simp [← smul_div_assoc, cross, Algebra.smul_def a, ne]
  -- The quotient by the kernel of `f` embeds in `M`, so the form induced by `g` extends.
  obtain ⟨ℓ, extension⟩ := baer.extension_property (f.ker.liftQ f le_rfl)
    (ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ rfl)) (f.ker.liftQ g le)
  exact ⟨ℓ, fun x ↦ congr($extension (f.ker.mkQ x))⟩

/-- **The leading part of a multilinear map on an affine space.** Let `p` be an affine map, and let
the multilinear map `Θ` be nonzero on some `n` points `p x`. Then there is a multilinear map `Ψ ≠ 0`
in `q ≤ n` vectors with this property: if `Θ` maps all tuples from `p X` into a subgroup `P`, and
`x ∈ X`, then `Ψ` maps all tuples from `X - x` into `P`. In the proof `Ψ` is the last nonzero
iterated difference of `Θ ∘ p`. -/
theorem MultilinearMap.exists_leadingPart {A V Y M : Type} [CommRing A] [AddCommGroup V]
    [Module A V] [AddCommGroup Y] [Module A Y] [AddCommGroup M] [Module A M] {n : ℕ}
    (Θ : (Fin n → Y) →ₘₗ[A] M) (p : V →ᵃ[A] Y) (ne : ∃ x, Θ (p ∘ x) ≠ 0) :
    ∃ q ≤ n, ∃ Ψ : (Fin q → V) →ₘₗ[A] M, Ψ ≠ 0 ∧ ∀ (P : AddSubgroup M) (X : Set V),
      (∀ y, (∀ r, y r ∈ X) → Θ (p ∘ y) ∈ P) → ∀ x ∈ X, ∀ v, (∀ r, x + v r ∈ X) → Ψ v ∈ P := by
  induction n generalizing M with
  | zero =>
    obtain ⟨y, ne⟩ := ne
    exact ⟨0, le_rfl, .constOfIsEmpty _ _ (Θ (p ∘ y)), fun zero ↦ ne congr($zero y),
      fun P X mem _ _ _ _ ↦ mem y finZeroElim⟩
  | succ n ih =>
    -- In the last point the map is a linear map `d` plus a constant `c`.
    let d := (LinearMap.lcomp A M p.linear).compMultilinearMap Θ.curryRight
    let c := (LinearMap.applyₗ (p 0)).compMultilinearMap Θ.curryRight
    have snoc (y a) : Θ (p ∘ Fin.snoc y a) = d (p ∘ y) a + c (p ∘ y) := by
      rw [Fin.comp_snoc, ← curryRight_apply, show p a = p.linear a + p 0 from congrFun p.decomp a]
      exact map_add ..
    by_cases! zero : ∀ y, d (p ∘ y) = 0
    · -- If the linear map vanishes, the last point does not matter.
      obtain ⟨y, ne⟩ := ne
      have c_ne : c (p ∘ Fin.init y) ≠ 0 := by
        rwa [← Fin.snoc_init_self y, snoc, zero, LinearMap.zero_apply, zero_add] at ne
      obtain ⟨q, le, Ψ, Ψ_ne, leading⟩ := ih c ⟨_, c_ne⟩
      refine ⟨q, by omega, Ψ, Ψ_ne, fun P X mem x hx ↦ leading P X (fun y hy ↦ ?_) x hx⟩
      simpa [snoc, zero] using mem (Fin.snoc y x) (by simp [Fin.forall_fin_succ', hx, hy])
    -- Otherwise take the leading part of `d`. The value of `d` on a vector `a` is the difference of
    -- the values of `Θ` at `x + a` and at `x`.
    obtain ⟨q, le, Ψ, Ψ_ne, leading⟩ := ih d zero
    refine ⟨q + 1, by omega, Ψ.uncurryRight,
      fun zero ↦ Ψ_ne (by rw [← curry_uncurryRight (M := fun _ ↦ V) Ψ, zero]; rfl),
      fun P X mem x hx v hv ↦ ?_⟩
    let a := v (Fin.last q)
    have difference (y) (hy : ∀ r, y r ∈ X) : d (p ∘ y) a ∈ P := by
      simpa [snoc] using sub_mem
        (mem (Fin.snoc y (x + a)) (by simp [Fin.forall_fin_succ', a, hv, hy]))
        (mem (Fin.snoc y x) (by simp [Fin.forall_fin_succ', hx, hy]))
    exact leading (P.comap (LinearMap.applyₗ (R := A) a).toAddMonoidHom) X difference x hx _ fun r ↦
      hv r.castSucc

namespace Cartier

variable {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]
  {R : Reduction ℚ L} {n m : ℕ}
  {z : Fin n → L} {σ : Type} [Fintype σ] [DecidableEq σ] {f : L}

namespace Reduction

/-! ### Periods -/

variable (hz : IsTranscendenceBasis K z) (hm : 0 < m) (hf : f ≠ 0)

omit [DecidableEq σ] in
/-- **The pullbacks are affine in the values of the lift.** Let `u` be coordinates of `K`. The
pullbacks of the `dzⱼ` by a lift `β` are an affine function of the values `β uᵢ`, over the internal
ring of `K`. The proof takes for its linear part the Frobenius pullback of the Kodaira–Spencer
cocycle: the differences of the local lifts of `∂/∂uᵢ` that kill the coordinates of the charts. -/
theorem exists_affineMap_frobeniusPullback {u : σ → K}
    (hu : IsTranscendenceBasis ℚ u) :
    ∃ p : (σ → R.internalRingOf K) →ᵃ[R.internalRingOf K] (Fin n → _),
      ∀ β : R.FrobeniusLift K, frobeniusPullback z β ∘ z = p fun i ↦ ⟨_, β.apply_mem (u i)⟩ := by
  -- Compare `β` to a lift `δ` that kills `u`. Let `w B s` be the partial derivatives in the
  -- coordinates of `L / ℚ` that consist of `u` and those of the chart `B`.
  obtain ⟨δ, kills⟩ := FrobeniusLift.exists_apply_eq R hu 0
  let w (B : RelativeChart K L n) := partials ℚ (Sum.elim (algebraMap K L ∘ u) B.coord)
  let Q (s j) := oneCochain (R.frame K z) (fun B ↦ R.frob (w B (.inl s) (z j)), 0)
  refine ⟨.const _ _ (frobeniusPullback z δ ∘ z) + (Fintype.linearCombination _ Q).toAffineMap,
    fun β ↦ ?_⟩
  let x (s) : R.constants K := ⟨_, mem_constants_of_mem_internalRing subset_rfl (β.apply_mem (u s))⟩
  show frobeniusPullback z β ∘ z = frobeniusPullback z δ ∘ z + ∑ s, x s • Q s
  -- On a chart both local lifts kill the coordinates, so only the derivatives in `u` remain.
  have local_lift (B : RelativeChart K L n) (a) :
      β.onChart B.basis a = δ.onChart B.basis a + ∑ s, R.frob (w B (.inl s) a) * x s := by
    simpa [x, kills] using (δ.onChart B.basis).apply_eq_add_sum
      (hu.sumElim_algebraMap B.basis) (β.onChart B.basis).toPDerivation a
  -- The `x s` are constants, over which `oneCochain` is linear.
  ext1 j
  simp only [Q, frobeniusPullback, comp, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    ← map_smul, ← map_sum, ← map_add]
  congr 1
  ext <;> simp [local_lift, Prod.fst_sum, Prod.snd_sum, mul_comm, IntermediateField.smul_def]

include hz hm hf

/-- **The period is linear in the cocycle**, up to some exact forms. Work in the ultraproduct of the
reductions of `L` modulo the primes `p`, and put `φ = f^((p-1)/m)`. A period `η dz` of a Čech–de
Rham cochain `γ` is the global top form of a primitive `b` of `γ` such that `φ b` has poles of
bounded order (`HasPeriod`), here on the valuation rings that contain `K`. Let the form `ρ` on the
ultraproduct be linear over the kernel of the derivations of `L / K` (`constants`), and let it
vanish on the `a ∈ L` for which `(a / φ) dz` is exact. Then `ρ (φ η)` depends only on `γ`: it is
`Θ γ`, for one map `Θ` that is linear over the ring `K°` of the polynomials in members of `K` whose
degree is at most a constant times `p` (`internalRingOf`). -/
theorem exists_linearMap_eq_period {ρ : Module.Dual (R.constants K) R.Ultraproduct}
    (kills : ∀ a ∈ R.exactCoeffs K m z f, ρ (algebraMap L _ a) = 0) :
    ∃ Θ : Cochain R.Ultraproduct _ n →ₗ[R.internalRingOf K] R.Ultraproduct,
      ∀ {γ η}, R.HasPeriod K z (R.powPredDiv m f) (range (algebraMap K L)) γ η →
        Θ γ = ρ (R.powPredDiv m f * η) := by
  -- The members of `A = K°` are constants, so `ρ` and the map `ℓ y = ρ (φ y)` are linear over `A`.
  let φ := R.powPredDiv m f
  let A := R.internalRingOf K
  have constant (a : A) : a.1 ∈ R.constants K := mem_constants_of_mem_internalRing subset_rfl a.2
  let ρ' : R.Ultraproduct →ₗ[A] R.Ultraproduct :=
    { toFun y := ρ y
      map_add' := by simp
      map_smul' a y := congrArg _ (ρ.map_smul ⟨a, constant a⟩ y) }
  let ℓ := ρ' ∘ₗ .mulLeft A φ
  -- It kills the derivatives: their products with `φ` are combinations over `A` of exact
  -- coefficients.
  have exact : R.internalSpan (R.exactCoeffs K m z f) (range (algebraMap K L)) ≤ ρ'.ker :=
    Submodule.span_le.2 (forall_mem_image.2 fun a ha ↦ congrArg Subtype.val (kills a ha))
  have derivative (i y) (hy : φ * y ∈ R.boundedPoleRing (range (algebraMap K L))) :
      ℓ (R.extend (partials K z i) y) = 0 :=
    exact (powPredDiv_mul_extend_mem hm hf i hy)
  -- The pairs of a cochain and a period form a module `G`. As `ℓ` kills the periods of `0`, its
  -- value on the period factors through the cochain.
  let G : Submodule A (_ × R.Ultraproduct) :=
    { carrier := {x | R.HasPeriod K z φ (range (algebraMap K L)) x.1 x.2}
      zero_mem' := .zero
      add_mem' := .add
      smul_mem' a _ h :=
        h.smul (constant a) (mem_boundedPoleRing_of_mem_internalRing a.2) (mul_comm ..) }
  have unique : (.fst .. ∘ₗ G.subtype).ker ≤ (ℓ ∘ₗ .snd .. ∘ₗ G.subtype).ker := by
    rintro ⟨⟨_, η⟩, h⟩ rfl
    simpa using h.sub_mem hz .zero hm hf subset_rfl (N := ℓ.toAddMonoidHom.ker) derivative
  obtain ⟨Θ, value⟩ := LinearMap.exists_comp_eq_of_ker_le unique
  exact ⟨Θ, fun h ↦ value ⟨(_, _), h⟩⟩

/-! ### The period as a function of the lifts -/

variable [IsIntegrallyClosedIn K L] {β₀ : Fin n → R.FrobeniusLift K} {η₀ : R.Ultraproduct}
  (period₀ : R.HasPeriod K z (R.powPredDiv m f) (range (algebraMap K L)) (frobeniusCocycle z β₀) η₀)
include period₀

/-- **The period as a function on the base.** Let `K` be algebraically closed in `L`, and let the
cocycle of some lifts `β₀` of Frobenius have a period on the generic fibre. Then some linear form
`Θ` on cochains (in the proof, a coordinate of the period) is not zero on the cocycle of `β₀`, and
has bounded poles where the period has: if a cocycle `γ` has a period for the form `f (a dz)^m`
above `S ⊆ K`, then `a^p Θ γ` has bounded poles above `S`. -/
theorem exists_linearMap_frobeniusCocycle_boundedPoles :
    ∃ Θ : Cochain R.Ultraproduct _ n →ₗ[R.internalRingOf K] R.Ultraproduct,
      Θ (frobeniusCocycle z β₀) ≠ 0 ∧ ∀ {S a γ η},
        R.HasPeriod K z (R.powPredDiv m (algebraMap K L a ^ m * f)) (algebraMap K L '' S) γ η →
          R.frob a * Θ γ ∈ R.boundedPoleRing (algebraMap K L '' S) := by
  -- As `η₀` is not exact, some coefficient `ρ` kills the exact coefficients, but not `φ η₀`.
  set φ := R.powPredDiv m f
  let X := (exactTopForms (R.frame K z)).comap (.mulRight _ φ⁻¹)
  have le : .span _ (algebraMap L _ '' R.exactCoeffs K m z f) ≤ X :=
    Submodule.span_le.2 (image_subset_iff.2 fun _ ↦ id)
  have outside : φ * η₀ ∉ X := by
    simpa [X, show φ ≠ 0 from powPredDiv_ne_zero hf, mul_comm φ] using
      period₀.notMem_exactTopForms hz
  obtain ⟨ρ, ne, kills, keeps⟩ := exists_coefficient (mt (le ·) outside)
  obtain ⟨Θ, value⟩ := exists_linearMap_eq_period hz hm hf kills
  refine ⟨Θ, by simpa [value period₀], fun {S a γ η} period ↦ ?_⟩
  -- For the form `f (dz)^m` the cocycle `a^p γ` has the period `a^p η`.
  have multiple : R.HasPeriod K z φ (algebraMap K L '' S) (R.frob a • γ) (R.frob a * η) :=
    period.smul (R.extend_frob · a) (algebraMap_mem _ (algebraMap K L a)) <| by
      rw [← frob_algebraMap (L := L) a, R.frob_eq_smul_powPredDiv_pow hm, Algebra.smul_def]
      simp only [map_mul, map_pow]
      ring
  have generic := multiple.mono (image_subset_range ..)
  have eq : R.frob a * Θ γ = ρ (φ * (R.frob a * η)) :=
    (Θ.map_smul ⟨R.frob a, frob_mem_internalRing (mem_range_self a)⟩ γ).symm.trans (value generic)
  -- The coefficient has bounded poles where `φ a^p η` has.
  rw [eq]
  exact keeps _ (boundedPoleRing_le_adjoin_constants generic.mul_mem_boundedPoleRing) _
    multiple.mul_mem_boundedPoleRing

/-- **A period on the generic fibre gives, modulo almost all `p`, a tensor on the base with bounded
poles.** Let `K` be algebraically closed in `L`, and let the cocycle of some lifts of Frobenius have
a period on the generic fibre, for the pluricanonical form `f (dz)^m ≠ 0` (the standing hypothesis
`period₀`). For coordinates `u` of `K`, the tensor has coefficients `s ≠ 0` and takes `l ≤ n` vector
fields `v r` to the *value* `∑ J, (∏ r, v r (u (J r)))^p s J`; `R.frob` is the `p`-th power. Take
sets `S, U ⊆ K` and `a ∈ K` with three properties, in the order of the statement.
* The form `f (a dz)^m` has bounded primitives above `S`, with test functions `U`.
* Some lift `δ` of Frobenius on `K` is logarithmic on `U`: `δ.log b = δb / b^p` has bounded poles
  above `S` for `b ∈ U`.
* The fields are logarithmic on `U`: `v r b / b ∈ S` for `b ∈ U`.

Then `a^p` times the value has bounded poles above `S`. -/
theorem exists_multilinear_boundedPoles {u : σ → K} (hu : IsTranscendenceBasis ℚ u) :
    ∃ l ≤ n, ∃ s : (Fin l → σ) → R.Ultraproduct, s ≠ 0 ∧ ∀ ⦃S U : Set K⦄ ⦃a : K⦄,
      R.HasBoundedPrimitives K z m (algebraMap K L a ^ m * f) S U →
        ∀ δ : R.FrobeniusLift K, (∀ b ∈ U, δ.log b ∈ R.boundedPoleRing (algebraMap K L '' S)) →
        ∀ v : Fin l → Derivation ℚ K K, (∀ r, ∀ b ∈ U, v r b / b ∈ S) →
          ∑ J, R.frob (a * ∏ r, v r (u (J r))) * s J ∈ R.boundedPoleRing (algebraMap K L '' S) := by
  -- The period is affine in the values of each lift on `u`, and a logarithmic field is a
  -- difference of two logarithmic lifts. So the leading part of the period has bounded poles on it.
  let A := R.internalRingOf K
  let values (β : R.FrobeniusLift K) (i) : A := ⟨_, β.apply_mem (u i)⟩
  obtain ⟨Θ, ne, bounded⟩ := exists_linearMap_frobeniusCocycle_boundedPoles hz hm hf period₀
  -- The period is a multilinear function `T` of the pullbacks by the lifts, which are an affine
  -- function `p` of their values. Take its leading part `Ψ`, with the coefficients `s`.
  obtain ⟨p, affine⟩ := exists_affineMap_frobeniusPullback (R := R) (z := z) hu
  let T := Θ.compMultilinearMap (alternatingProduct.restrictScalars A)
  have period (β) : Θ (frobeniusCocycle z β) = T (p ∘ values ∘ β) :=
    congrArg T (funext fun r ↦ affine (β r))
  obtain ⟨l, le, Ψ, Ψ_ne, leading⟩ :=
    T.exists_leadingPart p ⟨values ∘ β₀, period β₀ ▸ ne⟩
  let s (J : Fin l → σ) := Ψ fun r ↦ Pi.single (J r) 1
  have expansion (y) : Ψ y = ∑ J, (∏ r, y r (J r)) • s J := by
    conv_lhs => rw [funext fun r ↦ pi_eq_sum_univ' (y r)]
    simp [Ψ.map_sum, Ψ.map_smul_univ, s]
  refine ⟨l, le, s, fun zero ↦ Ψ_ne (by ext; simp [expansion, zero]),
    fun S U a form δ log v tangent ↦ ?_⟩
  -- Let `X` be the set of the values of the lifts that are logarithmic on `U`, such as `δ`, and let
  -- `y r` be the values of the pullback of `v r`. The lift `δ + v r` is again logarithmic.
  set B := R.boundedPoleRing (algebraMap K L '' S)
  let X := values '' {β | ∀ b ∈ U, β.log b ∈ B}
  let y (r i) : A := ⟨R.frob (v r (u i)), frob_mem_internalRing (mem_range_self _)⟩
  have moved (r) : values δ + y r ∈ X := by
    have on_K (b) : δ.move (v r) 1 b ∈ A := by
      simpa using add_mem (δ.apply_mem b) (frob_mem_internalRing (mem_range_self _))
    have log_add (b) : (δ.move (v r) 1).log b = δ.log b + R.frob (v r b / b) := by
      simp [PDerivation.log, add_div]
    refine ⟨⟨_, on_K⟩, fun b hb ↦ ?_, by ext; simp [values, y]⟩
    exact log_add b ▸ add_mem (log b hb) (mem_boundedPoleRing_of_mem_internalRing
      (frob_mem_internalRing ⟨_, tangent r b hb, rfl⟩))
  -- On `X` the period lies in the group `P` of the `h` such that `a^p h` has bounded poles.
  let P := B.toSubring.toAddSubgroup.comap (.mulLeft (R.frob a))
  have poles (g : Fin n → σ → A) (hg : ∀ r, g r ∈ X) : T (p ∘ g) ∈ P := by
    choose β logarithmic eq using hg
    obtain rfl : values ∘ β = g := funext eq
    obtain rfl | ne := eq_or_ne a 0
    · simp [P]
    obtain ⟨η, hη⟩ := form (by simp [ne, hf]) β logarithmic
    exact period β ▸ bounded hη
  have value : R.frob a * Ψ y ∈ B := leading P X poles (values δ) ⟨δ, log, rfl⟩ y moved
  have expanded : R.frob a * Ψ y = ∑ J, R.frob (a * ∏ r, v r (u (J r))) * s J := by
    simp [expansion, y, Finset.mul_sum, mul_assoc, Subalgebra.smul_def]
  exact expanded ▸ value

end Reduction

/-! ### Descent to the base -/

variable {E : IntermediateField ℚ K} {τ : σ → E} (hτ : IsTranscendenceBasis ℚ τ)
include hτ

open Reduction in
/-- **The Viehweg–Zuo sheaf of one form.** Positivity of the pluricanonical forms of the fibres
gives logarithmic tensors on the base. Let `E` be algebraically closed in `K`, and `K` in `L`.
Reduce modulo almost all primes. Let `f (dz)^m ≠ 0` be defined over `E`, that is, behave above `E`
as a logarithmic form (`generic`, see `HasBoundedPrimitives`). Let the twisted form
`f (a^(#τ + 2) dτ(v) dz)^m` do so above each prime divisor `O` of `K` (`forms`). Here `v` is a tuple
of vector fields tangent to `Δ` at `O`, `dτ(v)` is `jacobian v τ`, and `a` is `1` or any `τᵢ`; the
test functions `b` are those of `IsTangentAt`: all of `K` if `O ∈ Δ`, else the units of `O`. Then
for some multilinear form `π ≠ 0` of degree at most `n` in the `dτᵢ`, the tensor `π ⊗ (dτ)²` and its
multiples by the `τᵢ` are regular on vector fields tangent to `Δ` (`HasViehwegZuoSheaf`). The
factors `a` cancel the poles that arise in the descent along Frobenius. -/
theorem arakelov_inequality [IsIntegrallyClosedIn E K] [IsIntegrallyClosedIn K L]
    (hz : IsTranscendenceBasis K z) (hm : 0 < m) (hf : f ≠ 0)
    (generic : R.HasBoundedPrimitives K z m f E E) {Δ : Set (ValuationSubring K)}
    (forms : ∀ O : ValuationSubring K, IsDivisorial ℚ O →
      ∀ v : σ → Derivation ℚ K K, (∀ i, IsTangentAt Δ O (v i)) →
      ∀ a ∈ insert 1 (range (τ · : σ → K)),
        R.HasBoundedPrimitives K z m
          (algebraMap K L (a ^ (Fintype.card σ + 2) * jacobian v (τ ·)) ^ m * f)
          O {b | O ∉ Δ → O.valuation b = 1}) :
    ∃ l ≤ n, HasViehwegZuoSheaf ℚ Δ (τ ·) l := by
  -- Take coordinates `u = (τ, ζ)` of `K`, and extend a lift `β` on `E` to a lift `δ` on `K`. It is
  -- logarithmic on `E`.
  classical
  have := R.fg.tower_bot K
  have := Algebra.EssFiniteType.of_comp ℚ E K
  obtain ⟨ζ, hζ⟩ := exists_finset_isTranscendenceBasis E K
  let u := Sum.elim (τ · : σ → K) ((↑) : ζ → K)
  have hu : IsTranscendenceBasis ℚ u := hτ.sumElim_algebraMap hζ
  obtain ⟨β, -⟩ := FrobeniusLift.exists_apply_eq R hτ 0
  let δ := β.onChart hζ
  have log (b) (hb : b ∈ E) : δ.log b ∈ R.boundedPoleRing (algebraMap K L '' E) := by
    rw [image_eq_range]
    exact mem_of_eq_of_mem (β.log_onChart hζ ⟨b, hb⟩) (β.log_mem ⟨b, hb⟩)
  -- Take the leading part `s` of the period. Above `S`, where `f (a dz)^m` has bounded primitives
  -- and some lift is logarithmic, `a s` has bounded poles on logarithmic fields (`poles`). First
  -- let `S = E` and `a = 1`.
  obtain ⟨η, period⟩ := generic hf (fun _ ↦ δ) fun _ ↦ log
  obtain ⟨l, le, s, s_ne, poles⟩ :=
    exists_multilinear_boundedPoles hz hm hf (period.mono (image_subset_range ..)) hu
  have := IsIntegrallyClosedIn.trans E K L
  have above_E (v : Fin l → Derivation ℚ K K) (preserves : ∀ r (b : E), v r b ∈ E) :
      ∑ J, R.frob (∏ r, v r (u (J r))) * s J ∈ R.boundedPoleRing (algebraMap K L '' E) := by
    simpa only [one_mul] using poles (a := 1) (by simpa using generic) δ log v
      fun r b hb ↦ div_mem (preserves r ⟨b, hb⟩) hb
  -- The tensor descends along Frobenius if also, at each prime divisor `O`, its multiple by
  -- `c = a^(#τ + 2) dτ(v)` has bounded poles on the fields `w` tangent to `Δ`.
  refine ⟨l, le, R.hasViehwegZuoSheaf_of_mem_boundedPoleRing hτ hζ rfl s_ne above_E
    fun O hO v v_tangent w w_tangent a ha ↦ ?_⟩
  let c := a ^ (Fintype.card σ + 2) * jacobian v (τ ·)
  show ∑ J, R.frob (c * ∏ r, w r (u (J r))) * s J ∈ R.boundedPoleRing (algebraMap K L '' O)
  -- Some lift is logarithmic at `O` on all functions, so this is `poles` for `S = O`.
  obtain ⟨δ', log' : ∀ b, δ'.log b ∈ R.boundedPoleRing (algebraMap K L '' O)⟩ :=
    FrobeniusLift.exists_forall_log_mem R hO
  exact poles (forms O hO v v_tangent a ha) δ' (fun b _ ↦ log' b) w (w_tangent · · trivial)

end Cartier
