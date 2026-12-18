import Lib.Complex.Germ.Place
import Lib.Topology.Ultralimit
import Lib.Valuation.Inertia.Basic
import Lib.Valuation.ZariskiRiemann.Ultraproduct

/-!
# Finite numbers in an ultrapower of `ℂ`

This file expresses limits of complex numbers as residues in a valued field. Let `𝒰` be an
ultrafilter on a set `κ`. The ultrapower of `ℂ` is the field of families `κ → ℂ` up to equality
along `𝒰`. The classes of the families that are bounded along `𝒰`, the *finite numbers*, form a
valuation ring (`finiteNumbers`). Its maximal ideal consists of the families that tend to zero, so
its residue field is `ℂ` and the residue of a family is its limit (`residue_eq_iff`). So the limit
is a place of the ultrapower (`limit`).

Evaluation at nonzero points `s i → 0` embeds the field of meromorphic germs at `0` in the
ultrapower, and a germ becomes finite if and only if it is holomorphic
(`meromorphicGerms.exists_ringHom_ultrapower`). In
`New.Curves.SharpMordell.PointedCurve.Monodromy.FuchsianGroup` this is used to apply the reduction
theory of curves over valued fields to limits of complex curves.
-/

open Filter IsLocalRing Topology Ultrafilter.Ultraproduct

noncomputable section

namespace Ultrafilter

variable {κ : Type} (𝒰 : Ultrafilter κ) {a : κ → ℂ} {c : ℂ}

variable {𝒰} in
/-- A class is finite if and only if the family has a limit. -/
theorem classOf_mem_finiteNumbers : 𝒰.classOf a ∈ 𝒰.finiteNumbers ↔ ∃ c, Tendsto a 𝒰 (𝓝 c) :=
  classOf_mem_finiteNumbers_iff_norm_le.trans ⟨fun ⟨_, le⟩ ↦ ⟨_, 𝒰.tendsto_limUnder_of_norm_le le⟩,
    fun ⟨_, lim⟩ ↦ lim.norm.isBoundedUnder_le⟩

/-- The embedding of `ℂ` in the residue field of the finite numbers that sends a number to the
residue of the class of the constant family. It is bijective (`toResidueField_bijective`). -/
def toResidueField : ℂ →+* ResidueField (𝒰.finiteNumbers (K := fun _ ↦ ℂ)) :=
  (residue _).comp <| (𝒰.classOf.comp (Pi.constRingHom κ ℂ)).codRestrict _ fun c ↦
    classOf_mem_finiteNumbers.2 ⟨c, tendsto_const_nhds⟩

variable {𝒰}

/-- A class is not finite if and only if the family tends to infinity. -/
theorem classOf_notMem_finiteNumbers :
    𝒰.classOf a ∉ 𝒰.finiteNumbers ↔ Tendsto a 𝒰 (Bornology.cobounded ℂ) := by
  simp [classOf_mem_finiteNumbers_iff_norm_le, ← tendsto_norm_atTop_iff_cobounded,
    atTop_basis_Ioi.tendsto_right_iff]

/-- The class of a family lies in the maximal ideal of the finite numbers if and only if the family
tends to zero along `𝒰`. -/
theorem valuation_classOf_lt_one_iff :
    𝒰.finiteNumbers.valuation (𝒰.classOf a) < 1 ↔ Tendsto a 𝒰 (𝓝 0) :=
  -- Either the class is zero, or its inverse tends to infinity.
  calc _ ↔ (∀ᶠ i in 𝒰, a i = 0) ∨ Tendsto a⁻¹ 𝒰 (Bornology.cobounded ℂ) := by
        rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
          classOf_eq_zero_iff, ← classOf_inv, classOf_notMem_finiteNumbers]
    _ ↔ Tendsto a 𝒰 (pure 0) ∨ Tendsto a 𝒰 (𝓝[≠] 0) :=
        or_congr tendsto_pure.symm ⟨fun lim ↦ inv_inv a ▸ tendsto_inv₀_cobounded'.comp lim,
          tendsto_inv₀_nhdsNE_zero.comp⟩
    _ ↔ Tendsto a 𝒰 (pure 0 ⊔ 𝓝[≠] 0) := (𝒰.map a).le_sup_iff.symm
    _ ↔ _ := by rw [pure_sup_nhdsNE]

/-- The residue of a finite number is the limit of its family: the class of `a` has the residue `c`
if and only if `a` tends to `c` along `𝒰`. -/
theorem residue_eq_iff {b : 𝒰.finiteNumbers (K := fun _ ↦ ℂ)} (eq : b = 𝒰.classOf a) :
    residue _ b = 𝒰.toResidueField c ↔ Tendsto a 𝒰 (𝓝 c) := by
  rw [toResidueField, RingHom.comp_apply, ValuationSubring.residue_eq_iff_valuation_sub_lt_one, eq,
    ← tendsto_sub_nhds_zero_iff]
  exact valuation_classOf_lt_one_iff

/-- Every residue of a finite number is the residue of a constant. So the residue field is `ℂ`. -/
theorem toResidueField_bijective : Function.Bijective 𝒰.toResidueField :=
  ⟨RingHom.injective _, residue_surjective.forall.2 fun b ↦
    have ⟨_, eq⟩ := classOf_surjective 𝒰 b.1
    (classOf_mem_finiteNumbers.1 (eq ▸ b.2)).imp fun _ lim ↦ ((residue_eq_iff eq.symm).2 lim).symm⟩

variable (𝒰) in
/-- The limit along `𝒰` as a place of the ultrapower: the residue of a finite number, read in
`ℂ`. -/
def limit : FunctionField.PlaceOver ℤ (𝒰.Product fun _ ↦ ℂ) ℂ where
  ring := 𝒰.finiteNumbers
  hom := (RingEquiv.ofBijective _ toResidueField_bijective).symm.toRingHom.comp (residue _)
  algebraMap_mem := by simp
  hom_algebraMap := map_intCast _

/-- **Convergence as specialization.** A family of numbers tends to `c` along `𝒰` if and only if its
class lies in the valuation ring of the place `limit` (is bounded along `𝒰`) and has there the value
`c`. -/
theorem tendsto_iff_limit : Tendsto a 𝒰 (𝓝 c) ↔
    𝒰.classOf a ∈ 𝒰.limit.ring ∧ 𝒰.limit.toSpecialization (𝒰.classOf a) = c := by
  -- A convergent family is finite, and residues are limits.
  rw [← and_iff_right_of_imp fun lim ↦ classOf_mem_finiteNumbers.2 ⟨c, lim⟩]
  refine and_congr_right fun mem ↦ ?_
  rw [𝒰.limit.toSpecialization_of_mem mem, ← residue_eq_iff (b := ⟨_, mem⟩) rfl]
  exact (RingEquiv.ofBijective _ toResidueField_bijective).symm_apply_eq.symm

/-- A family of points tends to `x` along `𝒰` if and only if the classes of its coordinates are
finite and have the coordinates of `x` as values. -/
theorem tendsto_pi_iff_limit {ι : Type*} {y : ι → κ → ℂ} {x : ι → ℂ} :
    Tendsto (fun p i ↦ y i p) 𝒰 (𝓝 x) ↔
      (∀ i, 𝒰.classOf (y i) ∈ 𝒰.limit.ring) ∧ 𝒰.limit.toSpecialization ∘ 𝒰.classOf ∘ y = x := by
  simp [tendsto_pi_nhds, tendsto_iff_limit, forall_and, funext_iff]

end Ultrafilter

open LaurentSeries meromorphicGerms in
/-- Let the points `s i` tend to `0` along `𝒰` through nonzero values. Evaluation at these points is
a ring homomorphism `ρ` from the field of meromorphic germs at `0` to the ultrapower of `ℂ`: a germ
`φ` goes to the class of the sums of its series at the `s i`. And `ρ φ` is a finite number if and
only if the germ `φ` is holomorphic. -/
theorem meromorphicGerms.exists_ringHom_ultrapower {κ : Type} {𝒰 : Ultrafilter κ} {s : κ → ℂ}
    (hs : Tendsto s 𝒰 (𝓝[≠] 0)) : ∃ ρ : meromorphicGerms →+* 𝒰.Product fun _ ↦ ℂ,
      𝒰.finiteNumbers.comap ρ = holomorphic ∧ ∀ φ, ρ φ = 𝒰.classOf (φ.val.eval ∘ s) := by
  -- Each function `g` that represents `φ` agrees with the sum near `0`, so it has the same class.
  -- Sums and products of such functions represent the sums and products of the germs.
  have eq (φ : meromorphicGerms) {g} (hg : φ.val.HasSumNearZero g) :
      𝒰.classOf (φ.val.eval ∘ s) = 𝒰.classOf (g ∘ s) :=
    classOf_eq_iff.2 (hs hg.eval_eq)
  let ρ : meromorphicGerms →+* 𝒰.Product fun _ ↦ ℂ := .mk'
    { toFun φ := 𝒰.classOf (φ.val.eval ∘ s)
      map_one' := eq 1 (g := fun _ ↦ 1) (by simpa using hasSumNearZero_const 1)
      map_mul' φ ψ := eq (φ * ψ) ((hasSumNearZero_val φ).mul (hasSumNearZero_val ψ)) }
    fun φ ψ ↦ eq (φ + ψ) ((hasSumNearZero_val φ).add (hasSumNearZero_val ψ))
  -- Holomorphic germs become finite, and `1 / s` does not. A discrete valuation ring is maximal.
  have finite : holomorphic ≤ 𝒰.finiteNumbers.comap ρ := fun φ hφ ↦
    Ultrafilter.classOf_mem_finiteNumbers.2
      ⟨_, ((hasSumNearZero_val φ).tendsto_coeff_zero (mem_holomorphic_iff.1 hφ)).comp hs⟩
  have pole : ρ param⁻¹ ∉ 𝒰.finiteNumbers := by
    rw [show ρ param⁻¹ = _ from eq _ (hasSumNearZero_single 1 1).inv]
    simpa [Ultrafilter.classOf_notMem_finiteNumbers] using! tendsto_inv₀_nhdsNE_zero.comp hs
  exact ⟨ρ, (holomorphic.eq_of_le_of_ne_top finite fun top ↦ pole (top.ge trivial)).symm,
    fun _ ↦ rfl⟩
