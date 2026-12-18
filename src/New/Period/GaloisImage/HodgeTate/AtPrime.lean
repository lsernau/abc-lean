import Lib.Padic.Period.HodgeTate
import Lib.Hermitian.Model.GaloisLie
import New.Period.Crystalline.Isogeny

/-!
# Inertia and the Hodge cocharacter at a split prime

This file finds a conjugate of the Hodge cocharacter in the algebra that inertia generates on the
Lie algebra at a point of a Shimura variety. Let `𝔤` be the Lie algebra of a
datum `D` (the analogue of an adjoint Shimura datum with a lattice) and `T` its canonical tower of
congruence covers. Let `v : ℂ ≃ ℂ_p` be a place of good reduction, also for the flat bundle
(`DeRhamPrime`, so `p > 15`), and let `y` be a point with coordinates in `ℤ_p`.

Inertia acts on `𝔤 ⊗ ℚ_p` through markings, the deck maps of the tower that move `y` as the field
automorphism does. On the noncompact factors this is the action on a period frame, as the tower is
crystalline. On the compact factors it is trivial. So, for a conjugate `h` of `μ`, `ad h` is a
linear combination of the matrices `g - 1` for `g` in the image of inertia
(`DeRhamPrime.exists_ad_mem_span`). Classically the action is Hodge–Tate with the Sen operator
`-ad h`; only this consequence is stated here. Read by `HodgeTate.Main`.

Reference: Liu, Zhu, Rigidity and a Riemann-Hilbert correspondence for p-adic local systems, 2017,
Thm 1.2-1.3, Cor 4.9, Rem 4.1(i); Sen, Lie algebras of Galois groups arising from Hodge-Tate
modules, 1973.
-/

open Matrix MulAction PadicPlace ChevalleyLattice MinusculeChevalleyLattice Submodule

namespace HermitianDatum.CongruenceTower

variable {n p : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [Fact p.Prime]
    {v : PadicPlace p}
  {y : D.domain} [T.IsCanonical] [T.GoodReduction v]

/-- **Inertia is trivial on the compact factors.** Let `p` be a prime of good reduction at which
`𝔤 ⊗ ℤ_p` is split, with the Hodge cocharacter `μ` (`SplitPrime`). Let `ξ` be a point of the tower
that is integral over `v` in a valued field, and let a deck map move `ξ` as an element of the
inertia group of this field does. Then its component at `p` fixes each vector of the simple factors
of `𝔤 ⊗ ℚ_p` on which `μ` vanishes (`HasInertiaIn`, `fixingCompact`). -/
theorem SplitPrime.hasInertiaIn_fixingCompact (e : T.SplitPrime v) :
    T.HasInertiaIn v ((e.fixingCompact ℚ_[p]).comap e.localComponent) := by
  -- The symmetries whose component fixes the compact factors form a subgroup `N`. It is closed,
  -- as the conditions `a ψ_p a⁻¹ x = x` are, where `a` is the isomorphism onto the split form.
  set N := (e.fixingCompact ℚ_[p]).comap e.localComponent
  have closed : IsClosed N.carrier := by
    let a : GL _ ℚ_[p] := e.splitIso.rationalize
    have := continuous_component (T := T) p
    have eq : N.carrier = ⋂ x : e.toMinusculeChevalleyLattice.compactPart ℚ_[p] e.μ,
        {ψ | (a.1 * (ψ.component p).1 * a⁻¹.1) *ᵥ x.1 = x} :=
      Set.ofPred_forall _
    exact eq ▸ isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) continuous_const
  -- It is normal, as all components permute the compact factors.
  have : N.Normal := ⟨fun κ hκ γ ↦ by
    simpa [N] using conj_mem_fixingCompact _ (e.localComponent_mem_conjClassStabilizer γ) _ hκ⟩
  -- At a Gauss place `V` the Frobenius elements (canonical lifts) lie in `N`, and the elements of
  -- inertia are quotients of them. Purity extends this from the Gauss places to all points.
  have frobenius {V β} (lift : e.IsCanonicalLift V β) : β ∈ N := lift.mem_fixingCompact
  have etale : T.IsEtaleTower v N := fun V gauss ↦ e.placeInertia_le gauss fun _ ↦ frobenius
  exact etale.hasInertiaIn closed

namespace DeRhamPrime

variable {m : ℕ} (e : T.DeRhamPrime v m)
  (mem : HasRatiosIn v.padicInt (T.baseModel.θ y))
  {κ : v.inertia → T.Symmetry} (inertial : ∀ τ, κ τ ∈ T.inertiaGroup p)
  (marking : ∀ τ, (Point.ofCone (y, 1)).IsMarking τ.1 (κ τ))
include e mem inertial marking

local notation "ι" => PadicPlace.ofPadic v

/-- **A conjugate of `μ` in the span of inertia, on the noncompact factors.** Let the point `y` of
the hermitian domain have coordinates in `ℤ_p`, so that inertia fixes its image in the Shimura
variety at the base of the tower `T`. For `τ` in inertia, let the deck map `κ τ` be trivial away
from `p` (`inertiaGroup`) and take the point of `T` over `y` to its conjugate by `τ` (`IsMarking`).
Then, for a conjugate `h` of `μ`, the matrix `ad h` is a linear combination of the matrices
`κ τ - 1` on the noncompact factors of `𝔤 ⊗ ℚ_p` (`hodgeComponent`). -/
theorem exists_ad_mem_span_hodgeComponent :
    ∃ h ∈ orbit (e.hodge.elementaryGroup (R := ℂ) ⊤) (e.hodge.coweight ℂ e.hodge.μ),
      e.hodge.ad ℂ h ∈ span ℂ (.range fun τ ↦ (e.hodgeComponent (κ τ)).1.map ι - 1) := by
  -- The point lies over some `z` over `W`, in a standard frame.
  obtain ⟨c, x, values⟩ := e.exists_isAbove_witt mem
  obtain ⟨z, rfl, standard⟩ := Chart.exists_isStandardIn_witt x
  -- Take a flat frame `F` at the point. It transports `z` to another lift of the same point, which
  -- keeps the filtration modulo `ξ`. So its matrix is a period frame for the standard filtration,
  -- and inertia moves it by the markings.
  obtain ⟨F, parallel⟩ := Chart.FlatFrame.exists_isParallelTransport_lift (y := z) values
  have filtered := Chart.PeriodPoint.mem_filtered_of_isParallelTransport
    (by simpa using standard.map bot_le) (F.map_lift ▸ parallel)
  have frame : e.hodge.IsPeriodFrame _ _ 1 F.matrix :=
    (F.isPeriodFrame standard).of_mem_filtered (by simpa using filtered)
  exact frame.exists_ad_mem_span fun τ ↦
    F.map_matrix_of_isMarking (inertial τ) (marking τ)

/-- **Inertia acts through the noncompact factors.** Let `y` have coordinates in `ℤ_p`, and let
the deck map `κ τ` be trivial away from `p` and move the point over `y` as the element `τ` of
inertia does. Then `𝔤_ℂ` has a projection `E` onto its noncompact factors, with the inclusion `S`,
such that the matrix `κ τ - 1` on `𝔤_ℂ` is the extension by zero of the matrix `κ τ - 1` on these
factors. -/
theorem exists_isHodgeProjection_mul_sub_one_mul :
    ∃ E S, D.IsHodgeProjection e.hodge (hodgeCocharacter D.base) E S ∧
      ∀ τ, S * ((e.hodgeComponent (κ τ)).1.map ι - 1) * E = ((κ τ).component p).1.map ι - 1 := by
  -- The markings fix the compact factors.
  have compact (τ) : e.localComponent (κ τ) ∈ e.fixingCompact ℚ_[p] :=
    e.hasInertiaIn_fixingCompact (Point.isIntegralOver_ofCone fun b i ↦ (mem b i).1)
      τ.2.mem_inertia (inertial τ).1 (marking τ)
  -- Let `E` project the split form onto the noncompact factors, with the inclusion `S`.
  obtain ⟨E, S, proj, extension⟩ : ∃ E S,
      e.IsHodgeProjection e.hodge (e.coweight _ e.μ) E S ∧
        ∀ τ, S * ((e.hodgeComponent (κ τ)).1 - 1) * E = (e.localComponent (κ τ)).1 - 1 :=
    ⟨_, _, e.isHodgeProjection_padic, fun τ ↦
      e.isHodgeProjection_padic.mul_restrict_sub_one_mul e.compactPart_hodge ⟨_, _⟩ (compact τ)⟩
  -- Return to `𝔤` by the isomorphism `a` onto the split form.
  let a := e.splitIso.rationalize
  refine ⟨E.map ι * a.1.map ι, a⁻¹.1.map ι * S.map ι,
    ((LieLattice.isHodgeProjection_map_iff (ι).injective).2 proj).mul (P := a.map ι)
      ((e.isHom.map _).map _) (e.mulVec_hodgeCocharacter.trans (comp_coweight ..).symm), fun τ ↦ ?_⟩
  -- Conjugate by `a`, then extend the scalars to `ℂ`.
  have conj : a⁻¹.1 * (e.localComponent (κ τ)).1 * a.1 = ((κ τ).component p).1 := by
    simp [show e.localComponent (κ τ) = a * (κ τ).component p * a⁻¹ from rfl, mul_assoc]
  have padic : a⁻¹.1 * (S * ((e.hodgeComponent (κ τ)).1 - 1) * E) * a.1 =
      ((κ τ).component p).1 - 1 := by
    simp [extension, ← conj, mul_sub, sub_mul]
  simpa [Matrix.map_sub, Matrix.mul_assoc] using congr(($padic).map ι)

/-- **A conjugate of `μ` in the span of inertia.** Let `y` have coordinates in `ℤ_p`, and let the
deck map `κ τ` be trivial away from `p` and move the point over `y` as the element `τ` of inertia
does. Then, for a conjugate `h` of the Hodge cocharacter, `ad h` is a linear combination of the
matrices `κ τ - 1` on `𝔤 ⊗ ℚ_p`. So it keeps each subspace that they keep. Classically `-ad h` is
the Sen operator. -/
theorem exists_ad_mem_span :
    ∃ h ∈ orbit (D.elementaryGroup (R := ℂ) ⊤) (hodgeCocharacter D.base),
      D.ad ℂ h ∈ span ℂ (.range fun τ ↦ ((κ τ).component p).1.map ι - 1) := by
  -- Take the element `h` for the noncompact factors. Their inclusion `S` takes `μ` to the Hodge
  -- cocharacter.
  obtain ⟨h, conj, sen⟩ := e.exists_ad_mem_span_hodgeComponent mem inertial marking
  obtain ⟨E, S, proj, extension⟩ := e.exists_isHodgeProjection_mul_sub_one_mul mem inertial marking
  refine ⟨S *ᵥ h, ?_, ?_⟩
  · rw [← proj.mulVec_coweight]
    exact proj.isHom_inclusion.mulVec_mem_orbit e.hodge.isKilling conj le_top
  · -- The extension by zero is linear, and takes `ad h` to `ad (S h)`.
    let extend := mulRightLinearMap _ ℂ E ∘ₗ mulLeftLinearMap _ ℂ S
    rw [proj.ad_inclusion]
    simpa [extend, ← Set.range_comp', extension] using apply_mem_span_image_of_mem_span extend sen

end DeRhamPrime

end HermitianDatum.CongruenceTower
