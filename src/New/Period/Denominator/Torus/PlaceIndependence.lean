import New.Period.Denominator.Torus.AdaptedLift

/-!
# The parts of a torus in the ideals of the envelope do not depend on the place

In the period bound a grading of a rational torus is chosen at one place and then needed at all
places; this file shows that its position does not change. `Λ` (`AdaptedLift`) is a point isogenous
to `y` modulo a prime `p` and fixed by a rational torus `𝔷`. At each place `v` not over `p` the
isogeny (`Λ.transport v`) maps `𝔷_ℂ` onto a Cartan subalgebra of `V_ℂ`. Here `V` is the sum of its
centre and a rational semisimple algebra `M ⊇ [mt, mt]`, the envelope (`IsEnvelope`).
The other notation is that of `Denominator.CrudeDenominator`.

Main result (`centralizerAt_eq`): whether the image of `ρ ∈ 𝔷_ℂ` commutes with a simple ideal `𝔢` of
`M_ℂ` does not depend on `v`. For `M = 𝔰𝔩₂ × 𝔰𝔩₂` this says that a change of place does not exchange
the two factors. If the image commutes with `𝔢` at `v`, it does at the places over small primes
whose `ℤ_l` contains certain numbers (`smallSplitFilter`). The space of such `ρ` (`centralizerAt`)
has the same dimension at all places, as the tori are conjugate, so it is the same space. Hence the
component of `ρ` in `𝔢` comes at all places from one element of the torus
(`exists_transport_eq_proj`, used in `Parabolic.PreservedParabolic`).
-/

open Matrix Matrix.GeneralLinearGroup Submodule Filter Module

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale} {s : ℕ}
    {y : Fin n → ℝ}
  {l : ℕ} [Fact l.Prime] {v : PadicPlace l}

namespace CongruenceTower.AdaptedLift

variable {k : IntermediateField ℚ ℂ} {M V : Submodule ℚ (Fin n → ℚ)}
  {Λ : T.AdaptedLift σ τ s k y M V} {l' : ℕ} [Fact l'.Prime] {v' : PadicPlace l'}
  {ρ : Fin n → ℂ} (l_ne : l ≠ Λ.p) (l'_ne : l' ≠ Λ.p) {𝔢 : Submodule ℂ (Fin n → ℂ)}
  (ideal : D.IsSimpleIdeal M.complexSpan 𝔢)

include l_ne l'_ne ideal

/-- The space of the elements of the torus whose images commute with `𝔢` (`centralizerAt`) has at
most the dimension at `v` that it has at `v'`, as the images of the torus are conjugate. -/
theorem finrank_centralizerAt_le :
    finrank ℂ (Λ.centralizerAt v 𝔢) ≤ finrank ℂ (Λ.centralizerAt v' 𝔢) := by
  -- An inner map `g` of `M` carries the torus at `v` onto that at `v'` and keeps the centraliser of
  -- `𝔢`.
  obtain ⟨g, hg, maps : (Λ.torusAt v).map g.1.mulVecLin = Λ.torusAt v'⟩ :=
    Λ.exists_map_eq (Λ.isCartanIn_torusAt v l_ne) (Λ.isCartanIn_torusAt v' l'_ne)
  have keeps : 𝔢.centralizer.map g.1.mulVecLin = 𝔢.centralizer := D.map_eq_of_mem_elementaryGroup hg
    (ideal.normalizes.trans normalizer_le_normalizer_centralizer)
  -- The isogeny at a place maps the space onto the part of the torus there that commutes with `𝔢`.
  calc _ = finrank ℂ ↥(Λ.torusAt v ⊓ 𝔢.centralizer) := by
        rw [map_inf_eq_map_inf_comap]
        exact ((v.actionAt Λ.w).toLin.toLinearEquiv.finrank_map_eq _).symm
    _ = finrank ℂ ((Λ.torusAt v ⊓ 𝔢.centralizer).map g.1.mulVecLin) :=
        (g.toLin.toLinearEquiv.finrank_map_eq _).symm
    _ ≤ _ := by
        grw [finrank_mono (map_inf_le _), maps, keeps, map_inf_eq_map_inf_comap, finrank_map_le]

/-- **Independence of the place.** The elements of the torus whose images commute with the simple
ideal `𝔢` are the same at all places not over `p`. -/
theorem centralizerAt_eq : Λ.centralizerAt v 𝔢 = Λ.centralizerAt v' 𝔢 := by
  -- The space at a place `v₀` lies in the spaces at the small split places `w` (`smallSplitFilter`)
  -- and has their dimension. Compare both places with one `w`.
  have near {r} [Fact r.Prime] {v₀ : PadicPlace r} (off : r ≠ Λ.p) :
      ∀ᶠ w in σ.smallSplitFilter, Λ.centralizerAt v₀ 𝔢 = Λ.centralizerAt w.v 𝔢 := by
    filter_upwards [σ.eventually_ne_smallSplitFilter Λ.p,
      Λ.isAdapted.eventually_centralizerAt_le (v := v₀) Λ.isBoundedQuasiSplit.toIsSmall
      Λ.degreeHeightLE.1 ideal off (Λ.derivedGaloisLieAlgebra_le.trans ideal.normalizes)
      ideal.not_le_centralizer ideal.le] with w off' le
    exact eq_of_le_of_finrank_le le (finrank_centralizerAt_le off' off ideal)
  obtain ⟨w, eq, eq'⟩ := ((near l_ne).and (near l'_ne)).exists
  rw [eq, eq']

omit l'_ne in
/-- Off `p` the image `C` of the torus is the orthogonal sum of its parts in `𝔢` and in `Z(𝔢)`: the
Killing projections of `x ∈ C` onto `C ∩ Z(𝔢)` and onto `𝔢` add up to `x`. -/
theorem proj_inf_centralizer {x} (hx : x ∈ Λ.torusAt v) :
    D.proj (Λ.torusAt v ⊓ 𝔢.centralizer) *ᵥ x = x - D.proj 𝔢 *ᵥ x := by
  -- The projection `π a` onto `𝔢` of `a ∈ C` commutes with the Cartan subalgebra `C`, so lies in
  -- it. Hence `a - π a` lies in `K = C ∩ Z(𝔢)`, while `π a` is orthogonal to `K`.
  let K := Λ.torusAt v ⊓ 𝔢.centralizer
  have cartan := Λ.isCartanIn_torusAt v l_ne
  have normal : Λ.torusAt v ≤ 𝔢.normalizer := Λ.isAdapted.torusAt_le_normalizer v l_ne ideal
  have part {a} (ha : a ∈ Λ.torusAt v) : D.proj 𝔢 *ᵥ a ∈ Λ.torusAt v := cartan.inf_centralizer.le
    ⟨Λ.envelope_le (ideal.le (orthogonalProj_mem a)),
      D.proj_mem_centralizer normal (cartan.le_centralizer ha)⟩
  have rest {a} (ha : a ∈ Λ.torusAt v) : a - D.proj 𝔢 *ᵥ a ∈ K :=
    ⟨sub_mem ha (part ha), ideal.sub_proj_mem_centralizer (normal ha)⟩
  have perp (a) {c} (hc : c ∈ K) : (D.proj 𝔢 *ᵥ a) ⬝ᵥ D.killing ℂ *ᵥ c = 0 :=
    D.mem_killingPerp.1 (ideal.toIsSemisimpleSubalgebra.centralizer_le_killingPerp hc.2) _
      (orthogonalProj_mem a)
  -- The Killing form is nondegenerate on `C`, the centraliser of a semisimple element, hence on
  -- `K`.
  obtain ⟨X, hX, torus⟩ := Λ.exists_isRegularIn v l_ne
  have on_torus : (D.killing ℂ).NondegenerateOn (Λ.torusAt v) :=
    torus ▸ D.isKilling.nondegenerateOn_inf_kerAd Λ.nondegenerateOn_sup hX.isSemisimple
      (galoisLieAlgebraAt_le_normalizer Λ.isNormalisedSubalgebra_sup hX.mem)
  have regular : (D.killing ℂ).NondegenerateOn K := by
    refine disjoint_def.2 fun c hc orthogonal ↦
      on_torus.le_bot ⟨hc.1, D.mem_killingPerp.2 fun a ha ↦ ?_⟩
    simpa [sub_dotProduct, perp a hc] using D.mem_killingPerp.1 orthogonal _ (rest ha)
  refine regular.orthogonalProj_eq_iff.2 ⟨rest hx, D.mem_killingPerp.2 fun c hc ↦ ?_⟩
  rw [sub_sub_cancel, D.killing_comm, perp x hc]

omit l_ne l'_ne in
/-- **The component in an ideal does not depend on the place.** Let `ρ` lie in the torus `𝔷_ℂ` of
the lift. There is one `b ∈ 𝔷_ℂ` such that at each place not over `p` the image of `b` under the
isogeny (`Λ.transport`) is the Killing projection of the image of `ρ` onto the simple ideal `𝔢`. -/
theorem exists_transport_eq_proj (mem : ρ ∈ Λ.𝔷.complexSpan) : ∃ b ∈ Λ.𝔷.complexSpan,
    ∀ {r} [Fact r.Prime] {w : PadicPlace r}, r ≠ Λ.p →
      Λ.transport w b = D.proj 𝔢 *ᵥ Λ.transport w ρ := by
  -- It is `ρ` minus its projection onto the space `K` of the elements that commute with `𝔢`, which
  -- is the same at all places.
  obtain ⟨⟨l, v⟩, l_ne : l ≠ Λ.p⟩ := PadicPlace.WithPrime.exists_ne Λ.p
  let K := Λ.centralizerAt v 𝔢
  refine ⟨ρ - D.proj K *ᵥ ρ, sub_mem mem (orthogonalProj_mem (U := K) ρ).1, fun {r} _ w off ↦ ?_⟩
  -- The isogeny `g` at `w` maps `K` onto the part of the torus there that commutes with `𝔢`.
  let g := w.actionAt Λ.w
  have image : K.map g.1.mulVecLin = Λ.torusAt w ⊓ 𝔢.centralizer := by
    rw [map_inf_eq_map_inf_comap, show K = Λ.centralizerAt w 𝔢 from centralizerAt_eq l_ne off ideal]
  calc g.1 *ᵥ (ρ - D.proj K *ᵥ ρ)
    _ = g.1 *ᵥ ρ - D.proj (K.map g.1.mulVecLin) *ᵥ g.1 *ᵥ ρ := by
      simp [← D.conj_proj (actionAt_mem_autGroup w Λ.w), ConjAct.units_smul_def, mulVec_sub, g]
    _ = D.proj 𝔢 *ᵥ g.1 *ᵥ ρ := by
      rw [image, proj_inf_centralizer off ideal (x := g.1 *ᵥ ρ) ⟨ρ, mem, rfl⟩, sub_sub_cancel]

end CongruenceTower.AdaptedLift

end HermitianDatum
