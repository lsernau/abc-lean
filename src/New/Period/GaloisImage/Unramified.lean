import New.Period.AlgebraicPoint.SplittingExtension
import New.Period.AlgebraicPoint.Continuity
import New.Period.SplitPrimes.FrobeniusDensity
import New.Period.AlgebraicPoint.Height

/-!
# Unramifiedness of the Galois action at a point

The folder `GaloisImage` shows, for the step Large orbits, that the `l`-adic Galois image at an
algebraic point `y` of a Shimura variety is large enough to stand in for the Mumford–Tate group.
These results are known for abelian varieties, but here no abelian variety is at hand. `Tate` proves
the analogues of Tate's conjecture and of semisimplicity. `CompatibleSystem` and `Frobenius` give
regular Frobenius elements at small primes. `AdjointCover` reduces to points whose
Mumford–Tate algebra has no centraliser, and `HodgeTate.Main` finds the Hodge cocharacters,
projected to the derived Mumford–Tate algebra and up to
conjugacy, in the Galois Lie algebra. Read this file, `Functoriality`, `Tate`, `CompatibleSystem`,
`AdjointCover`, `Frobenius`, `HodgeTate`. Then `Hull` and `Envelope` define algebras that contain
the derived Mumford–Tate algebra and stand in for it; `ShortGrading` is pure Lie algebra.

Let `𝔤` be the Lie algebra, quasi-split at every prime, of an adjoint Shimura datum `D` with a
lattice, and `T` a canonical tower of models with bounded data (`IsBoundedQuasiSplit`). An element
of `Aut(ℂ/k)`, for a field of definition `k` of `y`, moves level structures at `y` by an
automorphism of `𝔤 ⊗ 𝔸_f`, its *marking*. This file shows that, for a prime `l` such as `2` that is
below all bounds for the tower, inertia acts trivially on `𝔤 ⊗ ℤ_l` outside a set of
places whose mass (`OutsideFewPlaces`) is bounded by the tower and the degree and height of `y`
(`outsideFewPlaces_unramified`). Indeed the height bounds the primes at which `y` reduces to the
boundary, and at the other large primes the covers of `l`-power level are unramified at `y`. This is
the hypothesis of the density theorem (`SplitPrimes.FrobeniusDensity`) as `Frobenius` applies it.

Reference: unramified almost everywhere: Liu, Zhu, Rigidity and a Riemann-Hilbert correspondence for
p-adic local systems, 2017, Thm 1.2; Klevdal, Patrikis, Compatibility of canonical l-adic local
systems on adjoint Shimura varieties, 2023, Thm 1.1.
-/

open Matrix Module NumberField IntermediateField FiniteAdele

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale} {s : ℕ}
  {k k' : IntermediateField ℚ ℂ} {y : Fin n → ℝ}

namespace CongruenceTower

/-- **The `l`-adic Galois representation is unramified outside a small mass.** Let `𝔤` be
quasi-split at all primes, and let the tower be canonical, with level and equations bounded by `σ s`
(`IsBoundedQuasiSplit`). Let `τ s` bound the degree of a field of definition `k` of `y` and the
height of `y`. Here `σ` and `τ` are fast-growing sequences (`GrowthScale`) with the same bounds for
exponents, so `τ` also bounds the tower (`IsBoundedQuasiSplit.size_le`). One may think of
`τ (s + 10 ^ 7)` as a power of `τ s` whose exponent depends on the tower; the offset is not sharp.
Let the prime `l` be at most each term of `σ`, as `2` is. Outside a set of places of mass at most
`τ (s + 10 ^ 7)`, inertia acts trivially on `𝔤 ⊗ ℤ_l`.

Inertia may be taken over any field of definition `k'` of `y`, related to `k` or not. The
representation of `Aut(ℂ/k')` is `(T.padic l).comp defined.markingHom`, the component at `l` of the
marking. -/
theorem outsideFewPlaces_unramified (hT : T.IsBoundedQuasiSplit σ τ s)
    (hy : T.DegreeHeightLE k y (τ s)) (defined : T.IsDefinedOver k' y) {l} [Fact l.Prime]
    (le : ∀ t, l ≤ σ t) : OutsideFewPlaces (τ (s + 10 ^ 7))
      (·.v.ring.inertia Gal(ℂ/k') ≤ ((T.padic l).comp defined.markingHom).ker) := by
  -- Exclude the primes at which `y` reduces to the boundary, and the small ones.
  have := hT.toIsCanonical
  let ξ : T.Point ℂ := .ofCone (⟨y, hy.mem⟩, 1)
  have integral : OutsideFewPlaces (τ (s + 10)) fun w ↦ ξ.IsIntegralOver w.v w.v.ring := by
    have := hy.finiteDimensional
    refine (hy.hasRatiosIn.outsideFewPlaces_apply_le_one.trans_le ?_).mono fun w le_one ↦
      Point.isIntegralOver_ofCone fun i j ↦ w.v.mem_ring_iff.2 (le_one (i, j))
    grw [hy.height_le, hT.sizeLE_baseModel.card_le]
    small [hy.finrank_le, hT.size_le s]
  have large : OutsideFewPlaces (τ (s + 10 ^ 6 + 2)) (σ (s + 10 ^ 6) < ·.l) :=
    (OutsideFewPlaces.natCast_lt _).trans_le (by small [hT.size_le (s + 10 ^ 6)])
  refine ((integral.and large).trans_le (by norm_num only; small)).mono ?_
  rintro w ⟨integral, large⟩ φ inertial
  -- The level `M` of the tower is deep enough that the levels `l ^ j` are unramified at `w`.
  obtain ⟨t, -, hD, -, dvd⟩ := hT.exists_factorial_dvd
  obtain ⟨r, detects : D.DetectsLevel l r, deep⟩ :=
    hT.exists_detectsLevel_dvd hD dvd ⟨NeZero.pos l, le _⟩
  have unramified : T.HasInertiaIn w.v (Symmetry.component l).ker :=
    hT.hasInertiaIn_ker large detects deep
  -- The marking of `φ` is a deck map `κ` in inertia at the integral point `ξ`.
  obtain ⟨κ, deck, -, adele_eq, marks : ξ.IsMarking φ.toRingEquiv κ⟩ :=
    (defined.marking_markingHom φ).exists_isMultiple
  have trivial : localPart l (defined.markingHom φ).1 = 1 :=
    adele_eq ▸ unramified integral inertial deck marks
  exact trivial

end CongruenceTower

end HermitianDatum

