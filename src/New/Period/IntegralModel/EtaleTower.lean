import Lib.Padic.Ring.EtaleChart
import New.Period.IntegralModel.Component
import New.Period.IntegralModel.Different
import Lib.Hermitian.IntegralModel.Purity

/-!
# The tower of levels prime to `p` is étale

This file shows that the covers of level prime to `p` of a Shimura variety are étale over its smooth
integral model at `p` once they are unramified at its generic point modulo `p` (`IsEtaleTower`), as
for the modular curves `Y(N)` with `p ∤ N` (known). Let `Λ` be the valuation ring of the field of
definition at a place of good reduction. The ring of an affine chart consists of the functions of
level prime to `p` that are regular on its generic fibre and integral at all Gauss places (those
over the generic point modulo `p`).

Main result (`AffineChart.formallyEtale`): under `IsEtaleTower` the ring of a chart is formally
étale over the polynomial ring `Λ[t]` in its affine coordinates. The hypothesis is proved at split
primes in `Frobenius.Rigidity`, and `Frobenius.Main` states the result without it.

Idea: for the model itself this is its smoothness. The compact Galois group over it
(`deckGroup`) acts freely modulo the group of the levels at `p`, by purity of the branch locus
(`Lib.Hermitian.IntegralModel.Purity`). So affine charts have étale coordinates
(`AffineChart.etaleChart`), on which `New.Period.Display` builds crystals.

Reference: free action gives an étale cover: Grothendieck, Raynaud, SGA 1, 1971, V Cor 2.3, 2.4
(finite groups); tower: Bakker, Shankar, Tsimerman, Integral canonical models of exceptional Shimura
varieties, 2024, §6.0.1.
-/

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} [r : T.GoodReduction v]

namespace AffineChart

open MvPolynomial

variable (c : T.AffineChart v (T.inertiaGroup p)) (etale : T.IsEtaleTower v)
include etale

/-- **The tower of levels prime to `p` is étale**: the ring of a chart of level prime to `p` is
formally étale over that of the model itself. -/
theorem formallyEtale_inclusion : (Subring.inclusion c.chartRing_le).FormallyEtale := by
  -- The compact Galois group `K` acts. By purity, what fixes a point `y` lies in the inertia group,
  -- so acts trivially on the ring.
  let K := T.deckGroup
  have free (L : Type) [Field L] (y : c.ring →+* L) (κ : K) (fixes : ∀ a, y (κ • a) = y a)
      (a : c.ring) : κ • a = a :=
    Subtype.ext ((mem_ring.1 a.2).2 κ (c.mem_of_apply_smul_eq etale isClosed_inertiaGroup fixes))
  -- The invariants are polynomials over powers of `δ`.
  have fraction (a) (ha : a ∈ c.ring) (invariant : ∀ κ : K, κ • a = a) :
      ∃ m : ℕ, c.δ ^ m * a ∈ c.J.chartRing v := by
    obtain ⟨m, polynomial⟩ := mem_functions.1 (c.ring_le_functions ha)
    have mem : c.δ ^ m * a ∈ c.ring := mul_mem (pow_mem (c.chartRing_le c.δ.2) m) ha
    refine ⟨m, c.mem_chartRing (mem_ring.1 mem).1 polynomial fun κ ↦ ?_⟩
    rw [smul_mul', smul_pow', invariant, Subgroup.smul_def, c.J.smul_chartRing κ.2]
  exact Subring.formallyEtale_of_inertia_eq_bot FunctionField.isLocallyConstant_smul free _
    (fun κ ↦ c.J.smul_chartRing κ.2) c.isUnit_δ fraction

/-- So it is formally étale over the polynomial ring over `Λ` in the affine coordinates. -/
theorem formallyEtale : (eval₂Hom c.const c.coord).FormallyEtale := by
  have lowest : (eval₂Hom (algebraMap (T.baseRing v) (c.J.chartRing v)) _).FormallyEtale :=
    (r.etale c.J).formallyEtale
  simpa using! lowest.comp (c.formallyEtale_inclusion etale)

/-- A ring of functions that contains the ring of the chart and is formally étale over the model
itself is formally étale over the ring of the chart. -/
theorem formallyEtale_of_le {S} {le : c.ring ≤ S}
    (lowest : (Subring.inclusion (c.chartRing_le.trans le)).FormallyEtale) :
    (Subring.inclusion le).FormallyEtale :=
  .of_comp (c.formallyEtale_inclusion etale).formallyUnramified lowest

/-- **The affine coordinates are étale.** If the levels prime to `p` are unramified at the generic
point modulo `p` (`IsEtaleTower`), then the affine coordinates of a chart of these levels make its
ring formally étale over the polynomial ring over `ℤ` (`EtaleChart`). The base `ℤ` can replace `Λ`,
as `Λ` is unramified at `p`, so formally étale over `ℤ`. -/
def etaleChart : EtaleChart D.dim c.ring where
  coord := c.coord
  formallyEtale := by
    -- The map `ℤ[t] → Λ[t]` is a base change of `ℤ → Λ`, so it is formally étale.
    have := PadicPlace.integers.formallyEtale r.unramified
    let σ := Fin D.dim
    have base (R : Type) [CommRing R] [Algebra.FormallyEtale ℤ R] :
        (map (σ := σ) (algebraMap ℤ R)).FormallyEtale :=
      let : Algebra (MvPolynomial σ ℤ) (MvPolynomial σ R) := algebraMvPolynomial
      RingHom.formallyEtale_algebraMap.2 (.of_equiv (Algebra.IsPushout.equiv ℤ _ R _))
    convert (base _).comp (c.formallyEtale etale)
    ext <;> simp

end AffineChart

end HermitianDatum.CongruenceTower
