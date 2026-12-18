import New.Period.ToralLift.Main
import New.Period.GaloisImage.Frobenius
import New.Period.GaloisImage.HodgeTate.AtPrime

/-!
# The Hodge–Tate cocharacter at every place

This file places a conjugate of the Hodge cocharacter, projected to `[mt, mt]`, in the Lie algebra
of the `l`-adic Galois image for every prime `l`. Let `𝔤` be the Lie algebra of a datum `D` (the
analogue of an adjoint Shimura datum with a lattice), with a tower `T` of congruence covers. Let `y`
be an algebraic point with Mumford–Tate algebra `mt`. At a place `ℂ ≃ ℂ_l`, `𝔤_l ⊆ 𝔤_ℂ` is the
complex span of the Lie algebra of the `l`-adic Galois image at `y`, and `𝔰_l = [𝔤_l, 𝔤_l]`.

Under inner automorphisms of `[mt, mt]_ℂ`, the projection to `[mt, mt]_ℂ` of each conjugate
`φ (-i y)`, `φ ∈ Aut ℂ`, of the Hodge cocharacter is conjugate into each `𝔰_l`
(`CongruenceTower.exists_hodgeTate_cocharacter_conj_mem`). First let `𝔤` be quasi-split at every
prime, `T` canonical with equations of bounded size (`IsSmall`), and let `mt` have zero
centraliser. Then `𝔤_l` is
semisimple and its own normaliser. At a prime where `y` reduces to a point over the prime field, the
Sen operator of inertia keeps `𝔤_l`, so a conjugate of `-i y` normalises it and lies in it. The
tori of the logarithms of one regular Frobenius element are conjugate at any two other primes
(`GaloisImage.CompatibleSystem`), and this carries the conjugate from one prime to another.
Any `y` is matched with such a point by a homomorphism onto `[mt, mt]_ℂ` (`AdjointCover`). Read by
`Denominator.Envelope.Existence` and `Extras.MumfordTate`.

Reference: Sen, Lie algebras of Galois groups arising from Hodge-Tate modules, 1973, with Liu, Zhu,
Rigidity and a Riemann-Hilbert correspondence for p-adic local systems, 2017, Cor 4.9; Cartan
subalgebras: Pink, l-adic algebraic monodromy groups, cocharacters, and the Mumford-Tate conjecture,
1998, Cor 3.8 with Patrikis, Compatibility of canonical l-adic local systems on Shimura varieties
II, 2025, Thm 1.1, Cor 1.2.
-/

open Matrix MulAction Submodule

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ : GrowthScale} {s p l : ℕ}
    [Fact p.Prime]
  [Fact l.Prime] {v : PadicPlace p} {v' : PadicPlace l} {k : IntermediateField ℚ ℂ}
  {y : Fin n → ℝ} {h : Fin n → ℂ}

namespace CongruenceTower

/-- **The Hodge–Tate cocharacter at a place of reduction to an `𝔽_p`-point.** Let `y` have good
reduction at `v` to a point over `𝔽_p` (`HasReductionAt`). Then a conjugate of the Hodge cocharacter
`-i y` under the inner automorphisms of `𝔤_ℂ` normalises the Lie algebra of the `p`-adic Galois
image at `y`, read in `𝔤_ℂ` by `v` (`galoisLieAlgebraAt`). Sen's theorem would put it in that
algebra. -/
theorem HasReductionAt.exists_mem_normalizer_mem_orbit {u} (reduces : T.HasReductionAt v y u) :
    ∃ h ∈ (T.galoisLieAlgebraAt v y).normalizer,
      h ∈ orbit (D.elementaryGroup (R := ℂ) ⊤) (hodgeCocharacter y) := by
  obtain ⟨_, r, m, e : T.DeRhamPrime v m, hy, -⟩ := reduces.exists_primeFieldPoint
  lift y to D.domain using hy
  -- Inertia acts through markings `κ`, and `ad h` is a linear combination of the `κ τ - 1`.
  choose κ inertial marking using e.exists_isMarking reduces.hasRatiosIn
  let A (τ) : Matrix _ _ ℂ := ((κ τ).component p).1.map v.ofPadic
  obtain ⟨h, conj, sen : D.ad ℂ h ∈ span ℂ (.range fun τ ↦ A τ - 1)⟩ :=
    e.exists_ad_mem_span reduces.hasRatiosIn inertial marking
  -- Each `κ τ` is an element `w` of the Galois image, so keeps `𝔤_p` and its complex span.
  have keeps (τ) : ∀ x ∈ T.galoisLieAlgebraAt v y, A τ *ᵥ x ∈ T.galoisLieAlgebraAt v y := by
    obtain ⟨w, marks, eq⟩ := (marking τ).exists_marking (inertial τ).1
    have component : (κ τ).component p = T.padic p w := congrArg (FiniteAdele.localPart p) eq
    let := v.ofPadic.toAlgebra
    exact fun _ ↦ map_mulVec_mem_piBaseChange fun _ ↦
      component ▸ padic_mulVec_mem_galoisLieAlgebra marks.mem_galoisImage
  -- So do the `κ τ - 1`, and with them `ad h`.
  have normalizes : ∀ x ∈ T.galoisLieAlgebraAt v y, D.ad ℂ h *ᵥ x ∈ T.galoisLieAlgebraAt v y := by
    refine mulVec_mem_of_mem_adjoin (Algebra.span_le_adjoin _ _ sen) ?_
    rintro _ ⟨τ, rfl⟩ x hx
    simpa [sub_mulVec] using sub_mem (keeps τ x hx) hx
  -- The element `h` is conjugate to the Hodge cocharacter of the base point, so to that of `y`.
  exact ⟨h, normalizes, mem_orbit_trans conj (hodgeCocharacter_mem_orbit y.2 D.base_mem_domain)⟩

/-! ### Points whose Mumford–Tate algebra has zero centraliser `D.stabilizer y` -/

section

variable (hT : T.IsSmall σ s) (hy : T.IsDefinedOver k y) (free : D.stabilizer y = ⊥)
include hT hy free

/-- In a small tower (`hT`), let `y` be defined over a number field (`hy`) and commute with no
nonzero rational vector (`free`). Then its Galois Lie algebra is its own normaliser in `𝔤_ℂ`. -/
theorem normalizer_galoisLieAlgebraAt_le :
    (T.galoisLieAlgebraAt v y).normalizer ≤ T.galoisLieAlgebraAt v y := by
  have h𝔤 := isSemisimpleSubalgebra_galoisLieAlgebraAt (v := v) hT hy free
  rw [LieLattice.normalizer_eq_sup_centralizer h𝔤.nondegenerate h𝔤.ad_mem,
    centralizer_galoisLieAlgebraAt_eq_bot hT hy free, sup_bot_eq]

variable (v') in
/-- **Independence of the place.** Let the tower be small (`hT`), let `y` be defined over the number
field `k` (`hy`), and let its Mumford–Tate algebra have zero centraliser in `𝔤` (`free`). Let `v`,
`v'` be places of `ℂ` over primes `p`, `l`. Each `h` in the Galois Lie algebra at `v`
(`galoisLieAlgebraAt`) with `ad h` semisimple is conjugate, under the inner automorphisms of `𝔤_ℂ`
(`elementaryGroup`), to an element of the Galois Lie algebra at `v'`. -/
theorem exists_mem_galoisLieAlgebraAt_mem_orbit (mem : h ∈ T.galoisLieAlgebraAt v y)
    (semisimple : Module.End.IsSemisimple (D.ad ℂ h).mulVecLin) :
    ∃ h' ∈ T.galoisLieAlgebraAt v' y, h' ∈ orbit (D.elementaryGroup (R := ℂ) ⊤) h := by
  -- Move `h` by `g₁` into the Cartan subalgebra through `log u`, for a regular Frobenius element
  -- `u`.
  obtain ⟨L, u, ⟨⟨w, reduces⟩, regular, -⟩, large⟩ := hT.exists_lt_isRegularFrobenius hy (p + l)
  have at_v : D.IsRegularIn (T.galoisLieAlgebraAt v y) (T.logAt v u) := regular p v (by omega)
  have h𝔤 := isSemisimpleSubalgebra_galoisLieAlgebraAt (v := v) hT hy free
  have cartan := at_v.isCartanIn_of_isIdeal h𝔤 ⟨le_rfl, h𝔤.ad_mem⟩
  obtain ⟨g₁, hg₁, toral : g₁.1 *ᵥ h ∈ T.galoisLieAlgebraAt v y ⊓ D.kerAd (T.logAt v u)⟩ :=
    cartan.exists_mulVec_mem h𝔤 mem semisimple
  -- There it is a polynomial in `log u`, and so is a conjugate at `v'`, which normalises the
  -- algebra.
  obtain ⟨h', polynomial : D.ad ℂ h' ∈ Algebra.adjoin ℂ {D.ad ℂ (T.logAt v' u)}, conj⟩ :=
    reduces.exists_mem_polynomialsIn_logAt_mem_orbit (by omega) (by omega) v v'
      (at_v.ad_mem_adjoin toral)
  refine ⟨h', normalizer_galoisLieAlgebraAt_le hT hy free ?_,
    mem_orbit_trans conj ⟨⟨g₁, LieLattice.elementaryGroup_mono le_top hg₁⟩, rfl⟩⟩
  exact mulVec_mem_of_mem_adjoin_singleton polynomial
    ((isSemisimpleSubalgebra_galoisLieAlgebraAt hT hy free).ad_mem _
      (regular l v' (by omega)).mem)

variable (v) in
/-- Let the tower be small (`hT`), let `y` be defined over the number field `k` (`hy`), and let its
Mumford–Tate algebra have zero centraliser in `𝔤` (`free`). For each `φ ∈ Aut ℂ` and each place `v`,
an inner automorphism of `𝔤_ℂ` takes `φ (-i y)`, the conjugate of the Hodge cocharacter `-i y`,
into the Galois Lie algebra at `v` (`galoisLieAlgebraAt`). -/
theorem exists_mem_galoisLieAlgebraAt_mem_orbit_comp (φ : ℂ ≃+* ℂ) : ∃ h ∈ T.galoisLieAlgebraAt v y,
    h ∈ orbit (D.elementaryGroup (R := ℂ) ⊤) (φ ∘ hodgeCocharacter y) := by
  -- At a place `v'` of good reduction a conjugate `b` of `-i y` normalises the algebra, so lies in
  -- it. It is a short grading (degrees `-1, 0, 1`), so semisimple.
  obtain ⟨L, u, ⟨⟨v', reduces⟩, -⟩, -⟩ := hT.exists_lt_isRegularFrobenius hy 0
  obtain ⟨b, normalizes, conj⟩ := reduces.exists_mem_normalizer_mem_orbit
  have short : D.IsBoundedGrading 1 b := by
    obtain ⟨g, rfl⟩ := conj
    exact (isBoundedGrading_hodgeCocharacter hy.mem).map (D.elementaryGroup_le_autGroup g.2)
  -- So a conjugate `h = g (-i y)` lies in the algebra at the place `v ∘ φ`.
  obtain ⟨h, mem, moves⟩ := exists_mem_galoisLieAlgebraAt_mem_orbit (φ.trans v) hT hy free
    (normalizer_galoisLieAlgebraAt_le hT hy free normalizes) short.isSemisimple_ad
  obtain ⟨⟨g, hg⟩, eq : g.1 *ᵥ hodgeCocharacter y = h⟩ := mem_orbit_trans moves conj
  -- Then `φ h = (φ g) (φ (-i y))` lies in the algebra at `v`.
  refine ⟨φ ∘ h, comp_mem_galoisLieAlgebraAt (fun _ ↦ φ.apply_symm_apply _) mem,
    ⟨g.map φ.toRingHom, D.map_mem_elementaryGroup _ (fun _ _ ↦ trivial) hg⟩, ?_⟩
  exact eq ▸ (φ.toRingHom.comp_mulVec ..).symm

end

/-! ### Any point, through a cover -/

variable (v) in
/-- **The Hodge–Tate cocharacter.** Let `y` be defined over a number field (`hy`), in any tower. Let
`mt` be its Mumford–Tate algebra and `-i y` its Hodge cocharacter.
For each `φ ∈ Aut ℂ`, the orthogonal projection of `φ (-i y)` to `[mt, mt]_ℂ` is
conjugate, under inner automorphisms of `[mt, mt]_ℂ`, into the derived Galois Lie algebra at any
place, as a Hodge–Tate cocharacter is. -/
theorem exists_hodgeTate_cocharacter_conj_mem (hy : T.IsDefinedOver k y) (φ : ℂ ≃+* ℂ) :
    ∃ g ∈ D.elementaryGroup (D.derivedMumfordTateAlgebra y).complexSpan, g.1 *ᵥ
      D.proj (D.derivedMumfordTateAlgebra y).complexSpan *ᵥ φ ∘ hodgeCocharacter y ∈
        T.derivedGaloisLieAlgebra v y := by
  -- In a cover a conjugate `h` of `x = φ (-i y')` lies in the Galois Lie algebra.
  obtain ⟨C⟩ := nonempty_adjointCover hy
  let x := φ ∘ hodgeCocharacter C.point
  obtain ⟨h, mem : h ∈ C.congruenceTower.galoisLieAlgebraAt v C.point, conj⟩ :=
    exists_mem_galoisLieAlgebraAt_mem_orbit_comp v C.isSmall C.isDefinedOver C.stabilizer_eq_bot φ
  -- The image of `C.hom` lies in `[mt, mt]_ℂ`, so an inner automorphism `G` of this algebra takes
  -- the image of `x`, which is the projection, to the image of `h`.
  obtain ⟨⟨G, hG⟩, moves : G.1 *ᵥ C.hom *ᵥ x = C.hom *ᵥ h⟩ :=
    C.isHom.mulVec_mem_orbit C.datum.isKilling conj (LinearMap.map_le_range.trans C.range_le)
  refine ⟨G, hG, ?_⟩
  rw [← C.mulVec_comp, moves, ← C.map_galoisLieAlgebraAt]
  exact mem_map_of_mem mem

end CongruenceTower

end HermitianDatum
