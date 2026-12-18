import Definitions.EllipticCurve.GaloisAction
import New.Corollaries.Serre.Explicit

/-!
# Serre's uniformity question

Let `E` be an elliptic curve over a number field `F`, without complex multiplication. By Serre's
open image theorem the absolute Galois group of `F` acts on the group `E[p]` of the `p`-torsion
points through all of its automorphisms, for all large primes `p`. Here the threshold depends on
`F` alone (`serre_uniformity`). It is explicit, and for the image to contain `SL₂(𝔽_p)` it depends
on the degree alone (`serre_uniformity_explicit`).
-/

open NumberField Module Matrix
open scoped Classical AddSubgroup

namespace Theorems

/-- **Serre's uniformity question** (1972). For a number field `F` there is a bound `B` such that,
for every elliptic curve `E` over `F` without complex multiplication and every prime `p > B`, every
automorphism of the group `E[p]` is induced by an element of the absolute Galois group of `F`.
That `E[p]` is isomorphic to `𝔽_p ^ 2` is part of `serre_uniformity_explicit`. -/
theorem serre_uniformity (F : Type) [Field F] [NumberField F] :
    ∃ B : ℕ, ∀ (E : WeierstrassCurve F) [E.IsElliptic], ¬E.HasComplexMultiplication →
      ∀ p : ℕ, p.Prime → B < p → ∀ φ : AddAut E.GeometricPoint[p],
        ∃ σ : Gal(AlgebraicClosure F/F), ∀ P, E.galoisAction σ P.1 = φ P := by
  -- Take the explicit threshold, raised above the primes that divide the discriminant.
  obtain ⟨b, hb⟩ : ∃ b : ℕ, 145 ≤ b := ⟨_, le_rfl⟩
  refine ⟨max (2 ^ 2 ^ b * finrank ℚ F ^ 4) (discr F).natAbs, fun E _ not_cm p prime large ↦ ?_⟩
  obtain ⟨threshold_lt, discr_lt⟩ := max_lt_iff.1 large
  exact (Serre.hasLargeImage not_cm hb prime threshold_lt).exists_galoisAction_eq fun dvd ↦
    discr_lt.not_ge (Int.natAbs_le_of_dvd_ne_zero dvd (discr_ne_zero F))

/-- **Serre uniformity in the degree, with an explicit threshold.** Let `E` be an elliptic curve
without complex multiplication over a number field `F` of degree `d`, and let
`p > 2 ^ 2 ^ 145 * d ^ 4` be a prime. Then `E[p]` has a basis `e` of two points in which the image
of the absolute Galois group contains `SL₂(𝔽_p)`, and is `GL₂(𝔽_p)` if `p` does not divide the
discriminant of `F`. Some such condition is needed: the determinant is the cyclotomic character. -/
theorem serre_uniformity_explicit {F : Type} [Field F] [NumberField F] (E : WeierstrassCurve F)
    [E.IsElliptic] (not_cm : ¬E.HasComplexMultiplication) {p : ℕ} (prime : p.Prime)
    (large : 2 ^ 2 ^ 145 * finrank ℚ F ^ 4 < p) :
    ∃ e : (Fin 2 → ZMod p) ≃+ E.GeometricPoint[p],
      ∀ g : GL (Fin 2) (ZMod p), g.1.det = 1 ∨ ¬(p : ℤ) ∣ discr F →
        ∃ σ : Gal(AlgebraicClosure F/F), ∀ v, E.galoisAction σ (e v) = e (g.1 *ᵥ v) :=
  (Serre.hasLargeImage not_cm le_rfl prime large).exists_addEquiv

/-- **Serre uniformity over `ℚ`, with an explicit threshold.** For an elliptic curve `E` over `ℚ`
without complex multiplication and a prime `p > 2 ^ 2 ^ 145`, every automorphism of the group
`E[p]` is induced by an element of the absolute Galois group. Serre asked whether
`p > 37` suffices; that is not decided here. -/
theorem serre_uniformity_rat (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (not_cm : ¬E.HasComplexMultiplication) {p : ℕ} (prime : p.Prime) (large : 2 ^ 2 ^ 145 < p)
    (φ : AddAut E.GeometricPoint[p]) :
    ∃ σ : Gal(AlgebraicClosure ℚ/ℚ), ∀ P, E.galoisAction σ P.1 = φ P := by
  have unramified : ¬(p : ℤ) ∣ discr ℚ := discr_rat ▸ mod_cast prime.not_dvd_one
  have image {b : ℕ} (hb : 145 ≤ b) (lt : 2 ^ 2 ^ b < p) : Serre.HasLargeImage E p :=
    Serre.hasLargeImage not_cm hb prime (by simpa)
  exact (image le_rfl large).exists_galoisAction_eq unramified φ

end Theorems
