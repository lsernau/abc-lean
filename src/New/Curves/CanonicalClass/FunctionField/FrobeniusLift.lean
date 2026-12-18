import Lib.Cartier.Period.Lift
import Lib.Resolution.LogExtension
import Lib.GeometricField.LogDerivation
import Lib.GeometricField.Reduction
import New.Curves.CanonicalClass.FunctionField.PairingDegrees

/-!
# Logarithmic lifts of Frobenius on the base curve

This file supplies a hypothesis of the main theorem of `FunctionField.PairingDegrees`: modulo `p`,
each place has a lift of Frobenius on the branch values `b i` whose obstruction on the curve is
integral. Let `Ω = ℂ(t)^alg`, with `d/dt` (`Curve.derivation`). The reduction (`GeometricField.red`)
maps `Ω` to fields `k(t)^alg` of characteristic `p`, as one reduces a finitely generated subring. It
respects each sum and product for *almost all* `p`, that is, on a set in the nonprincipal
ultrafilter `primeUltrafilter`. A `p`-derivation `δ` encodes the lift `a ↦ a^p + p δ a`; adding a
multiple of the map `a ↦ (da/dt)^p` gives another. The lift is *logarithmic* at a place
(`IsLogFrobeniusLift`) if there `(b i - b j)^p` divides `δ (b i - b j)`.

Main result (`eventually_exists_isLogFrobeniusLift`): let `db/dt` lie in the span of *log tangent
vectors* `u a`, vectors of velocities of the `b i`. For almost all `p` there are values
`y i = δ (b i)` that become logarithmic at any given place when a combination of the `(u a)^p` is
added. Idea: start with a `δ` that vanishes on a transcendence basis of `ℂ`. At a given place one
function tests whether a lift is logarithmic, like a local parameter of which each `b i - b j` is a
power times a unit. Add the multiple of `a ↦ (da/dt)^p` that makes `δ` vanish on this function.
-/

open Filter Set Cartier FunctionField GeometricField WittVector Ultrafilter.Ultraproduct

namespace CanonicalClass

/-- **A `p`-derivation that can be made logarithmic along any family of places.** The reduction maps
`Ω` to the ultraproduct of the fields `k(t)^alg`, `k = ConstantsMod p` of characteristic `p`. A
`p`-derivation `δ` (`PDerivation`) encodes a lift `a ↦ a^p + p δ a` of Frobenius, and takes its
values in this ultraproduct. Some `δ₀` has the following property. For a finite set `T` and a place
`w p` modulo each `p` there is an `m` in the ultraproduct such that `δ a = δ₀ a + m (da/dt)^p`
is *logarithmic* on `T`: for `a ∈ T` the quotient `δ a / a^p` is integral at almost all `w p`. -/
theorem exists_pDerivation_logarithmic :
    ∃ δ₀ : PDerivation red_hom.toUltraproduct,
      ∀ (T : Finset Ω) (w : ∀ p, Place (ConstantsMod p)), ∃ m, ∀ a ∈ T,
        (δ₀.move (Curve.derivation ℂ gen) m).log a ∈
          primeUltrafilter.ultraproductSubring fun p ↦ (w p).ring := by
  -- Take `δ₀` that vanishes on a transcendence basis `s` of `ℂ`, and let `O` be the ring of the
  -- limit `v` of the `w p`. There is a transcendental `z` such that a derivation that is
  -- logarithmic at `O` on the constants and on `z` is so on `T`. Choose `m` so that
  -- `δ a = δ₀ a + m (da/dt)^p` vanishes at `a = z`.
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  obtain ⟨δ₀, on_s : ∀ i : s, δ₀ (algebraMap ℂ Ω i) = 0⟩ :=
    exists_pDerivation_apply_eq red_hom.toUltraproduct hs.1.algebraMap_comp 0
  refine ⟨δ₀, fun T w ↦ ?_⟩
  set A := primeUltrafilter.ultraproductSubring fun p ↦ (w p).ring
  set D := Curve.derivation ℂ (gen : Ω)
  let φ := frob red_hom.toUltraproduct
  obtain ⟨v, limit⟩ := exists_forall_eventually_mem_ring w
  let O := v.ring
  have above : O.IsOver ℂ := v.abs_algebraMap_le_one
  obtain ⟨z, independent, frame⟩ := exists_algebraicIndependent_logDeriv_mem (E := ℂ) above T
    isTranscendenceBasis_gen.1 fun a _ ↦ isTranscendenceBasis_gen.isAlgebraic.isAlgebraic a
  let m := -δ₀ (z ()) / φ (D (z ()))
  let δ := δ₀.move D m
  have kills : δ (z ()) = 0 := by
    simp [δ, m, φ, D, derivation_gen_ne_zero (independent.transcendental ())]
  -- Members of `O` have integral reductions. So on `O` the carries lie in `A`, and `δ` is a
  -- derivation modulo `A`.
  have frob_mem {a} (ha : a ∈ O) : φ a ∈ A :=
    Ultrafilter.classOf_mem_ultraproductSubring.2 ((limit ha).mono fun _ ↦ (pow_mem · _))
  have carry_mem {a b} (ha : a ∈ O) (hb : b ∈ O) :
      Cartier.carry (red_hom.toUltraproduct a) (red_hom.toUltraproduct b) ∈ A := by
    refine Ultrafilter.classOf_mem_ultraproductSubring.2 ?_
    filter_upwards [limit ha, limit hb] with p ha hb
    simpa using! valuation_carry_le (p := p) (w p).valuation ha hb
  have derivation : IsDerivationMod O φ A.toAddSubgroup δ :=
    { mul_mem a ha _ := A.mul_mem _ _ (frob_mem ha)
      sub_mem a ha b hb := mem_of_eq_of_mem (by simp [δ.apply_add]) (carry_mem ha hb)
      leibniz := δ.apply_mul }
  -- Modulo `A` it vanishes on `s`, hence on all constants. So it is logarithmic on `T`.
  have on_constants : ∀ c : ℂ, δ (algebraMap ℂ Ω c) ∈ A :=
    derivation.apply_mem_of_isTranscendenceBasis hs _ above (by simp [δ, on_s])
  refine ⟨m, frame (δ := δ) derivation (fun c ↦ ?_) (by simp [kills])⟩
  exact derivation.div_mem_of_inv_mem (by simpa using above c⁻¹) (on_constants c)

/-- **Logarithmic lifts of Frobenius exist.** Let `b` be a finite family in `Ω = ℂ(t)^alg` whose
velocity `db/dt` is a linear combination of vectors `u a`, and reduce `b` and `u` modulo `p`
(`red p`). A lift `x ↦ x^p + p δ x` of Frobenius is logarithmic at a place `w` modulo `p` if there
`(b i - b j)^p` divides `δ (b i - b j)` (`IsLogFrobeniusLift`). For almost all `p` there is one
vector `y` such that at each `w` some `y + ∑ a, z a (u a)^p`, read as the values `δ (b i)`, meets
this condition. Only the coefficients `z` depend on `w`. -/
theorem eventually_exists_isLogFrobeniusLift {σ ι : Type} [Finite σ] [Fintype ι]
    {b : σ → Ω} {u : ι → σ → Ω}
    (velocity : Curve.derivation ℂ gen ∘ b ∈ Submodule.span Ω (range u)) :
    ∀ᶠ p in primeUltrafilter, ∃ y, ∀ w : Place (ConstantsMod p), ∃ z : ι → Ω (ConstantsMod p),
      IsLogFrobeniusLift w p (red p ∘ b) (y + ∑ a, z a • (red p ∘ u a) ^ p.1) := by
  -- Let `y` be the values of `δ₀` on `b`. It suffices to treat one family of places `w p`: if the
  -- claim failed for almost all `p`, choose for each of them a place where it fails.
  classical
  obtain ⟨δ₀, move⟩ := exists_pDerivation_logarithmic
  choose y hy using fun i ↦ classOf_surjective _ (δ₀ (b i))
  refine .mono (Ultrafilter.eventually_forall_iff_forall_pi_eventually.2 fun w ↦ ?_)
    fun p lifts ↦ Exists.intro (y · p) lifts
  -- Move `δ₀` to a `δ` that is logarithmic on the differences of the points.
  let φ := frob red_hom.toUltraproduct
  have power (a) : φ a = primeUltrafilter.classOf fun p : Nat.Primes ↦ red p a ^ (p : ℕ) := rfl
  obtain ⟨m, logarithmic⟩ := move (finite_range fun q : σ × σ ↦ b q.1 - b q.2).toFinset w
  let δ := δ₀.move (Curve.derivation ℂ gen) m
  -- The velocity is `∑ e a * u a`, so the move takes `y` to `y'`, along the `u a ^ p`.
  obtain ⟨e, he⟩ : ∃ e : ι → Ω, ∀ i, Curve.derivation ℂ gen (b i) = ∑ a, e a * u a i := by
    simpa [Submodule.mem_span_range_iff_exists_fun, funext_iff, eq_comm] using velocity
  choose z hz using fun a ↦ classOf_surjective _ (m * φ (e a))
  let y' (i) := y i + ∑ a, z a * fun p : Nat.Primes ↦ red p (u a i) ^ (p : ℕ)
  have moved (i) : primeUltrafilter.classOf (y' i) = δ (b i) :=
    calc _ = δ₀ (b i) + ∑ a, m * φ (e a) * φ (u a i) := by simp [y', hy, hz, ← power]
      _ = δ₀ (b i) + m * φ (∑ a, e a * u a i) := by simp [Finset.mul_sum, mul_assoc]
      _ = δ (b i) := by simp [δ, φ, he]
  -- There are finitely many pairs `i`, `j`, so it suffices to treat one.
  suffices ∀ᶠ p in primeUltrafilter, IsLogFrobeniusLift (w p) p (red p ∘ b) (y' · p) from
    this.mono fun p lift ↦ ⟨(z · p), fun i j ↦ by simpa [y'] using! lift i j⟩
  refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
  -- Up to the carry, the two values differ by `δ t`, where `t = b i - b j`. This is an integral
  -- multiple of `t ^ p` in the ultraproduct, hence for almost all `p`.
  obtain ⟨t, eq⟩ : ∃ t, b i = t + b j := ⟨_, (sub_add_cancel ..).symm⟩
  let A := primeUltrafilter.ultraproductSubring fun p ↦ (w p).ring
  have integral : δ.log t ∈ A := logarithmic t (by simp [← sub_eq_iff_eq_add.2 eq])
  have multiple : A.valuation (δ t) ≤ A.valuation (φ t) :=
    (A.valuation_le_iff ..).2 ⟨⟨_, integral⟩, (mul_comm ..).trans (δ.mul_log t)⟩
  have value : δ t = primeUltrafilter.classOf
      (y' i - y' j - fun p : Nat.Primes ↦ carry p (red p t) (red p (b j))) := by
    simp only [map_sub, moved, eq, δ.apply_add, ← red_hom.classOf_eq_toUltraproduct, carry_classOf]
    ring
  rw [value, power] at multiple
  filter_upwards [(Ultrafilter.valuation_classOf_le_iff _).1 multiple, red_hom.map_add t (b j)]
    with p le sum
  simpa [eq, sum] using! le

end CanonicalClass

