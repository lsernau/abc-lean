import Lib.Padic.Ring.Frobenius
import Lib.WittJet.Teichmuller

/-!
# The Witt vectors of a perfect field as a `p`-adic ring

This file collects the facts on the ring of Witt vectors `W(k)` that make it a base ring for
`p`-adic geometry. Here `k` is a perfect field of characteristic `p`. The ring `W(k)` is `p`-torsion
free and `p`-adically complete (`IsPadicRing`), and the Frobenius of `W(k)` is the `p`-th power map
modulo `p`. Maps from `W(k)` to a `p`-adic ring are determined on Teichmüller lifts
(`WittVector.ringHom_ext`).

The main result is that the fixed ring of Frobenius is `ℤ_p` (`WittVector.frobenius_eq_self_iff`).
Indeed Frobenius raises each component to the `p`-th power, so the fixed vectors are those with
components in `𝔽_p`. The file is used throughout `Lib.Padic`.

Reference: Serre, Local Fields, 1979.
-/

open IsLocalRing

noncomputable section

instance {p : ℕ} {k : Type} [Fact p.Prime] [CommRing k] [CharP k p] [PerfectRing k p] :
    IsPadicRing p (WittVector p k) :=
  .of_isRegular (isRightRegular_iff_isRegular.1
    (isRightRegular_iff_left_eq_zero_of_mul.2 WittVector.eq_zero_of_p_mul_eq_zero)) inferInstance

variable {p : ℕ} {k K A : Type} [Fact p.Prime] [Field k] [CharP k p] [CommRing A]

/-! ### Reduction modulo `p` -/

namespace WittVector

section Perfect

variable {k : Type} [CommRing k]

/-- Frobenius commutes with the map of Witt vectors induced by a ring homomorphism. -/
theorem frobenius_map [CommRing K] (ι : k →+* K) (w : WittVector p k) :
    frobenius (map ι w) = map ι (frobenius w) := ((frobenius_isPoly p).map ι w).symm

theorem frobenius_comp_map [CommRing K] (ι : k →+* K) :
    frobenius.comp (map ι) = (map (p := p) ι).comp frobenius := RingHom.ext (frobenius_map ι)

/-- A Witt vector over `K` comes from `W(k)` if and only if all its components come from `k`. -/
theorem mem_range_map_iff [CommRing K] {ι : k →+* K} {w : WittVector p K} :
    w ∈ (map ι).range ↔ ∀ n, w.coeff n ∈ ι.range := by
  refine ⟨fun ⟨a, eq⟩ n ↦ ⟨a.coeff n, congr(coeff $eq n)⟩, fun mem ↦ ?_⟩
  choose a ha using mem
  exact ⟨mk p a, ext ha⟩

variable [CharP k p] [PerfectRing k p]

/-- The Frobenius of `W(k)` is the `p`-th power map modulo `p`. -/
theorem isFrobeniusLift_frobenius :
    (frobenius : WittVector p k →+* WittVector p k).IsFrobeniusLift p := fun a ↦
  natCast_dvd_sub_iff.2 ((coeff_frobenius_charP p a 0).trans (pow_coeff_zero a p).symm)

/-- Maps from the Witt vectors of a perfect ring to a `p`-adically separated ring that agree on
Teichmüller lifts are equal. -/
protected theorem ringHom_ext [IsHausdorff (.span {(p : A)}) A] {f g : WittVector p k →+* A}
    (eq : ∀ x, f (teichmuller p x) = g (teichmuller p x)) : f = g :=
  RingHom.ext_of_natCast_dvd_sub fun a ↦ ⟨_, eq (a.coeff 0), natCast_dvd_sub_iff.2 rfl⟩

instance [IsDomain k] : IsReduced (WittVector p k ⧸ Ideal.span {(p : WittVector p k)}) :=
  isReduced_of_injective _ (quotientPEquiv (p := p) (k := k)).injective

end Perfect

/-! ### The fixed points of Frobenius -/

/-- A Witt vector over a domain of characteristic `p` is fixed by Frobenius if and only if it lies
in `ℤ_p = W(𝔽_p)`. -/
theorem frobenius_eq_self_iff {k : Type} [CommRing k] [IsDomain k] [CharP k p]
    {w : WittVector p k} : frobenius w = w ↔ w ∈ (ofPadicInt p k).range := by
  let ι : ZMod p →+* k := ZMod.castHom dvd_rfl k
  have fixed_iff (a : k) : a ^ p = a ↔ a ∈ ι.range := by
    simp_rw [RingHom.mem_range, ← (IsFractionRing.injective k (FractionRing k)).eq_iff,
      ZMod.intCast_surjective.exists]
    simp [← Subfield.mem_bot_iff_pow_eq_self, mem_bot_iff_intCast p]
  calc frobenius w = w ↔ ∀ n, w.coeff n ∈ ι.range := by
        simp only [WittVector.ext_iff, coeff_frobenius_charP, fixed_iff]
    _ ↔ w ∈ (map ι).range := mem_range_map_iff.symm
    _ ↔ w ∈ (ofPadicInt p k).range := (equiv p).symm.surjective.exists

variable [PerfectRing k p]

/-- Frobenius multiplies each Witt vector by a unit, as it fixes the uniformiser `p`. -/
theorem associated_frobenius (e : WittVector p k) : Associated (frobenius e) e := by
  obtain rfl | ne := eq_or_ne e 0
  · simp
  obtain ⟨n, power⟩ := IsDiscreteValuationRing.associated_pow_irreducible ne (irreducible p)
  exact .trans (by simpa using power.map frobenius) power.symm

/-- If `k` is algebraically closed, so is the residue field of `W(k)`: it is `W(k) / p ≃ k`. -/
instance isAlgClosed_residueField [IsAlgClosed k] : IsAlgClosed (ResidueField (WittVector p k)) :=
  .of_ringEquiv k _ <| quotientPEquiv.symm.trans
    (Ideal.quotEquivOfEq (irreducible p).maximalIdeal_eq.symm)

instance : CharZero (WittVector p k) :=
  have : HasUniqueDiv (WittVector p k) := IsAddTorsionFree.hasUniqueDiv
  .of_hasUniqueDiv _ (WittVector p k)

end WittVector

/-- There is at most one ring homomorphism from `ℤ_p` to a `p`-adic ring. -/
instance [IsPadicRing p A] : Subsingleton (ℤ_[p] →+* A) where
  allEq _ _ := RingHom.ext_of_natCast_dvd_sub fun z ↦
    ⟨z.appr 1, by simp, by simpa [Ideal.mem_span_singleton] using z.appr_spec 1⟩
