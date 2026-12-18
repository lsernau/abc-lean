import Lib.Hermitian.IntegralModel.GoodReduction
import Lib.Hermitian.IntegralModel.AffineChart

/-!
# Purity of the branch locus

This file shows that ramification at `p` in the tower of congruence covers of a Shimura variety is
detected at the generic point of the special fibre. The lowest level has projective coordinates
`θ_i` and the coordinate ring `𝒜` at a `p`-adic place `v`, where it has integral special fibre
and smooth interior (`GoodReduction`). The Galois group of the tower over `𝒜` is
`K = deckGroup`, and `H` is a closed subgroup that meets `K` in a normal subgroup. A Gauss place is
a valuation ring of the function field of the tower over the generic point of the special fibre.

If `H` contains the inertia groups of the Gauss places (`IsEtaleTower`), then `K / H` acts freely on
the points of each affine chart of level `H` (`AffineChart.mem_of_apply_smul_eq`), a case of the
known purity theorem. Expand the ring in Taylor series in étale coordinates. The coefficients are
integral at the Gauss places, so they have values at every point of the chart modulo `p`. What fixes
the point fixes the series there, and these are the residues at a Gauss place. The file `EtaleTower`
uses this.

Reference: Zariski, On the purity of the branch locus of algebraic functions, 1958; Nagata, On the
purity of branch loci in regular local rings, 1959; Grothendieck, Raynaud, SGA 1, 1971.
-/

open MvPowerSeries IsLocalRing MulSemiringAction

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} {ψ κ : T.Symmetry} {F : T.formRing}

/-! ### Galois levels -/

/-- The symmetries that have base level at `p` normalise `inertiaGroup`. -/
theorem conj_mem_inertiaGroup (hψ : ψ ∈ T.integralGroup p) (hκ : κ ∈ T.inertiaGroup p) :
    ψ⁻¹ * κ * ψ ∈ T.inertiaGroup p :=
  have integral : ψ⁻¹ * κ * ψ ∈ T.integralGroup p :=
    mul_mem (mul_mem (inv_mem hψ) (deckGroup_le_integralGroup hκ.1)) hψ
  mem_inertiaGroup_of_mem_integralGroup integral (by simp [hκ.2])

/-- The Galois group of the tower over the levels prime to `p` is normal in its Galois group `K`
over the lowest level, as it is the kernel of the component away from `p`. -/
instance : ((T.inertiaGroup p).subgroupOf T.deckGroup).Normal where
  conj_mem κ hκ γ := ⟨(γ * κ * γ⁻¹).2, by simp [show κ.1.away p = 1 from hκ.2]⟩

variable {H : Subgroup T.Symmetry} [normal : (H.subgroupOf T.deckGroup).Normal]

variable (T v) in
/-- The level `H` is unramified over the generic point of the special fibre: `H` contains the
inertia group of every Gauss place. By default this is said of the levels prime to `p`. By purity
their charts are then formally étale over affine space (`AffineChart.formallyEtale`). -/
def IsEtaleTower (H := T.inertiaGroup p) : Prop :=
  ∀ ⦃V⦄, T.IsGaussPlace v V → T.placeInertia V ≤ H

/-! ### Affine charts -/

variable [T.GoodReduction v]

namespace AffineChart

variable (c : T.AffineChart v H)

/-- The deck group normalises `H`, so it acts on the ring of the chart of level `H`. -/
instance : IsInvariantSubring T.deckGroup c.ring where
  smul_mem ψ a ha := mem_ring.2 ⟨c.smul_mem_integers ψ.2 ha.1, fun κ hκ ↦ by
    simpa [mul_smul, inv_smul_eq_iff] using!
      (mem_ring.1 ha).2 _ (normal.conj_mem' ⟨κ, c.le hκ⟩ hκ ψ)⟩

theorem isLocallyConstant_smul (a : c.ring) :
    IsLocallyConstant fun κ : T.deckGroup ↦ κ • a :=
  .desc _ Subtype.val (FunctionField.isLocallyConstant_smul a.1) Subtype.val_injective

variable (etale : T.IsEtaleTower v H) {ψ : T.deckGroup}
include etale

omit normal in
/-- If `H` contains inertia at the Gauss places, the Taylor coefficients `∂ ^ α f / α!` of a
function on the chart are functions on the chart. -/
theorem coeff_taylor_mem (f : c.ring) (α) : coeff α (taylor c.J f) ∈ c.ring := by
  -- They are regular, integral at each Gauss place, where inertia fixes `f`, and of the level of
  -- `f`.
  obtain ⟨integral, level⟩ := mem_ring.1 f.2
  have regular : coeff α (taylor c.J f) ∈ c.functions :=
    CongruenceTower.coeff_taylor_mem
      (v := v) c.formallyEtale_functions.formallyUnramified integral.1 α
  have bounded (V) (place : T.IsGaussPlace v V) : coeff α (taylor c.J f) ∈ V :=
    place.coeff_taylor_mem (fun κ ↦ level κ (etale place κ.2))
      ((mem_integers.1 integral).2 V place) α
  have fixed (κ) (hκ : κ ∈ H) : κ • coeff α (taylor c.J f) = coeff α (taylor c.J f) := by
    rw [← coeff_taylor_smul c.J (c.le hκ), level κ hκ]
  exact mem_ring.2 ⟨mem_integers.2 ⟨regular, bounded⟩, fixed⟩

/-- **From a point modulo `p` to the generic point.** Let the level `H` of the chart `c` contain the
inertia groups of the Gauss places (`IsEtaleTower`), so that its ring holds the Taylor coefficients
of its members. If `ψ` in the Galois group `K` fixes a point `y` of the chart in characteristic `p`,
it fixes the residues of the functions on the chart at some Gauss place. -/
theorem exists_isGauss_of_apply_smul_eq {k : Type} [Field k] (special : (p : k) = 0)
    {y : c.ring →+* k} (fixes : ∀ f, y (ψ • f) = y f) :
    ∃ V, T.IsGaussPlace v V ∧ ∀ f ∈ c.ring, V.valuation (ψ.1 • f - f) < 1 := by
  -- Restrict the Taylor expansion of the function field to a map `E` on the ring of the chart.
  have injective : Function.Injective (map (σ := Fin D.dim) c.ring.subtype) :=
    c.ring.subtype_injective.comp_left
  obtain ⟨E, value : ∀ f, map c.ring.subtype (E f) = taylor c.J f.1⟩ :=
    RingHom.exists_comp_eq_of_forall_mem_range injective ((taylor c.J).comp c.ring.subtype)
      fun f ↦ mem_withCoeffsIn.2 (c.coeff_taylor_mem etale f)
  have coords (i) : E (c.coord i) = C (c.coord i) + X i :=
    injective (by simpa [value] using! taylor_chartCoord c.J i)
  -- It commutes with `ψ`, so `ψ` fixes the Taylor series `s` at `y`.
  have coeff_eq (f α) : (coeff α (E f)).1 = coeff α (taylor c.J f.1) := congr(coeff α $(value f))
  have equivariant (f α) : (coeff α (E (ψ • f))).1 = ψ.1 • (coeff α (E f)).1 := by
    simpa only [coeff_eq] using! coeff_taylor_smul c.J ψ.2 f.1 α
  let s := (map y).comp E
  have same (f) : s (ψ • f) = s f := MvPowerSeries.ext fun α ↦
    (congrArg y (Subtype.ext (equivariant f α))).trans (fixes (coeff α (E f)))
  -- The kernel of `s` lies over the generic point, so it is the centre of a Gauss place.
  have := RingHom.ker_isPrime s
  obtain ⟨V, chart, lt_iff : ∀ f : c.ring, V.valuation f < 1 ↔ s f = 0⟩ :=
    (isGenericIdeal_ker special (s := s) (a := y ∘ c.coord) (by simp [s, coords])).exists_isGauss
  have small (f : c.ring) : V.valuation (ψ • f - f).1 < 1 := (lt_iff _).2 (by simp [same])
  exact ⟨V, chart, fun f hf ↦ small ⟨f, hf⟩⟩

/-- **Purity.** Let `H` be closed and contain inertia at the Gauss places. Then `K / H` acts freely
on the chart of level `H`: an element `ψ` of the Galois group `K` that fixes a point `y` lies in
`H`. -/
theorem mem_of_apply_smul_eq (closed : IsClosed (H : Set T.Symmetry)) {k : Type} [Field k]
    {y : c.ring →+* k} (fixes : ∀ f, y (ψ • f) = y f) : ψ.1 ∈ H := by
  -- In characteristic zero the action on points is free. In characteristic `p` the ring contains
  -- the Taylor coefficients of its members, so `ψ` fixes the Taylor series at `y`.
  -- Then it fixes a generic point of the special fibre,
  -- and so lies in the product of `H` and an inertia group, which is `H`.
  obtain special | nonzero := eq_zero_or_neZero (p : k)
  swap
  · -- If `p ≠ 0` in `k`, then `y` gives the values at some point `η`, and also at `η ψ`.
    let j := algebraMap k (AlgebraicClosure k)
    have := NeZero.nat_of_injective (n := p) j.injective
    obtain ⟨η, values⟩ := c.exists_point_isAbove (j.comp y)
    have values' : (η.translate ψ).IsAbove (j.comp y) :=
      fun f ↦ smul_mem_evaluationGraph_iff.1 (by simpa [fixes] using! values (ψ • f))
    obtain ⟨κ, hκ, multiple : (η.translate κ).IsMultiple (η.translate ψ)⟩ :=
      exists_isMultiple values closed values'
    have one : κ⁻¹ * ψ = 1 := (η.translate κ).eq_one_of_isMultiple
      (mul_mem (inv_mem (c.le hκ)) ψ.2) (by simpa [← Point.translate_mul] using multiple)
    rwa [← inv_mul_eq_one.1 one]
  -- If `p = 0` in `k`, then `ψ` fixes the residues of the functions on the chart at a Gauss place
  -- `V`, and so those of all functions `a` of level `H` that are integral over `V ∩ K₀`.
  obtain ⟨V, chart, residues⟩ := c.exists_isGauss_of_apply_smul_eq etale special fixes
  let K := T.deckGroup
  let K₀ := FixedPoints.subfield K T.FunctionField
  have close (a) (ha : a ∈ V.fixedIntegralClosure K₀ (H.subgroupOf K)) :
      V.valuation (ψ • a - a) < 1 := by
    -- Let `a g` be the function of a form, with `g` prime to `p`. It lies in the ring of the chart.
    obtain ⟨g, not_dvd, polynomial⟩ := exists_not_dvd_mul_mem v c.J a
    have bounded (V') (place : T.IsGaussPlace v V') : a * g ∈ V' :=
      mul_mem (V'.mem_of_isIntegral_comap (chart.comap_eq place ▸ ha.1)) (place.chartRing_le g.2)
    have integral : a * g ∈ c.integers := mem_integers.2 ⟨c.range_le_functions polynomial, bounded⟩
    have level (κ) (hκ : κ ∈ H) : κ • (a * g) = a * g := by
      have fixed : κ • a = a := ha.2 ⟨⟨κ, c.le hκ⟩, hκ⟩
      rw [smul_mul', c.J.smul_chartRing (c.le hκ), fixed]
    -- So `(ψ a - a) g` is small, and `g` is a unit at `V`.
    have small : V.valuation ((ψ.1 • a - a) * g) < 1 := by
      simpa [sub_mul, c.J.smul_chartRing ψ.2] using residues _ (mem_ring.2 ⟨integral, level⟩)
    simpa [chart.valuation_eq_one not_dvd] using! small
  -- Inertia at `V` lies in `H`, hence so does `ψ`.
  exact V.mem_of_inertia_le FunctionField.isLocallyConstant_smul
    (closed.preimage continuous_subtype_val) (fun κ hκ ↦ etale chart ⟨κ.2, hκ⟩) close

/-- **The deck group, modulo `H`, acts freely on the reduction of a chart.** Let `H` be closed and
contain inertia at the Gauss places, and let `O` be a valuation ring. Let `x` give the values in `O`
of the functions on the chart at `η`, and `x'` the values at its translate by a deck map `κ`. If
they have the same residues, then `κ` lies in `H`. -/
theorem mem_of_valuation_sub_lt (closed : IsClosed (H : Set T.Symmetry)) {Ω : Type} [Field Ω]
    {O : ValuationSubring Ω} {η : T.Point Ω} {x : c.ring →+* O}
    {x' : c.ring →+* Ω} (h : η.IsAbove x)
    (h' : (η.translate κ).IsAbove x') (deck : κ ∈ T.deckGroup)
    (close : ∀ f, O.valuation (x' f - x f) < 1) : κ ∈ H := by
  -- The value of `f` at `η κ` is that of `κ f` at `η`.
  let ψ : T.deckGroup := ⟨κ, deck⟩
  have moved (f) : x (ψ • f) = x' f :=
    evaluationGraph.unique (smul_mem_evaluationGraph_iff.1 (h (ψ • f))) (h' f)
  exact c.mem_of_apply_smul_eq etale closed (y := (residue O).comp x) (ψ := ψ)
    fun f ↦ O.residue_eq_iff_valuation_sub_lt_one.2 (by simpa only [moved] using close f)

end AffineChart

/-- If `H` is closed and contains inertia at the Gauss places, it contains inertia at every integral
point over `v`, one whose reduction lies off the boundary. -/
theorem IsEtaleTower.hasInertiaIn (h : T.IsEtaleTower v H)
    (closed : IsClosed (H : Set T.Symmetry)) :
    T.HasInertiaIn v H := by
  -- Let `x` give the values at `ξ` on a chart of level `H ⊓ K`. Those at `ξ κ` are the `τ (x f)`,
  -- with the same residues.
  intro _ _ O ξ above τ κ inertial deck marking
  let K := T.deckGroup
  have : ((H ⊓ K).subgroupOf K).Normal := by rwa [Subgroup.inf_subgroupOf_right]
  have etale : T.IsEtaleTower v (H ⊓ K) := fun _ chart ↦ le_inf (h chart) inf_le_left
  obtain ⟨c, x, values : ξ.IsAbove x⟩ := exists_isAbove (H := H ⊓ K) inf_le_right above
  have close (f) : O.valuation (τ (x f) - x f) < 1 := inertial _ (x f).2
  -- By purity a deck map that keeps the residues lies in the level of the chart.
  have mem : κ ∈ H ⊓ K := c.mem_of_valuation_sub_lt etale (closed.inter isClosed_deckGroup)
    values (values.translate_of_isMarking marking) deck close
  exact mem.1

end HermitianDatum.CongruenceTower
