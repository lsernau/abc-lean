import Lib.Curve.Defs
import Lib.Valuation.Place.Composite
import Lib.Valuation.Basic
import Lib.Valuation.Gauss.Family

/-!
# Constant reductions

This file defines Deuring's constant reductions, which describe a component of the special fibre of
a model of a curve by its valuation ring in the function field.

Let `K/F` be a field extension (in use, the function field of a curve) and `O` a valuation ring of
`F` of any rank. A constant reduction, or Gauss point (`ConstantReduction`), is a valuation ring `V`
of `K` with `V ∩ F = O` whose residue field `K̄` is transcendental over that of `O`. The reduction
map `red : K → K̄` is a homomorphism of `O`-algebras on `V` (`isAlgHomOn_red`). It
commutes with division by units. The models of `Lib.StableReduction` are described by their
constant reductions.

Reference: Deuring, Reduktion algebraischer Funktionenkörper nach Primdivisoren des
Konstantenkörpers, 1942; Green, Roquette, An introduction to Deuring's theory of constant
reductions, 2021, §2.
-/

open IsLocalRing Module

noncomputable section

namespace Curve

variable {F : Type*} [Field F] (O : ValuationSubring F) (K : Type*) [Field K] [Algebra F K]

/-- A constant reduction, or Gauss point, of `K/F` over `O`: a valuation ring of `K` that meets `F`
in `O` and contains an element whose residue is transcendental over the residue field of `O`. For a
curve it is the local ring of a normal model at the generic point of a component of the special
fibre. The simplest example is the Gauss valuation `|∑ aᵢ zⁱ| = max |aᵢ|` of `F(z)`. -/
@[ext]
structure ConstantReduction where
  /-- The valuation ring of `K`: the functions that are integral at the Gauss point. -/
  ring : ValuationSubring K
  /-- The ring meets `F` in `O`. -/
  liesOver : ring.LiesOver O
  /-- Some `z` in the ring has a transcendental residue: the value of a polynomial in `z` is the
  largest value of a coefficient. -/
  exists_isGaussFamily : ∃ z, ring.valuation.IsGaussFamily F fun _ : Unit ↦ z

namespace ConstantReduction

variable {O K} (V : ConstantReduction O K) {f g : K}

theorem algebraMap_mem_iff (a : F) : algebraMap F K a ∈ V.ring ↔ a ∈ O :=
  SetLike.ext_iff.1 V.liesOver a

instance : Algebra O V.ring :=
  ((algebraMap O K).codRestrict V.ring fun a ↦ (V.algebraMap_mem_iff a).2 a.2).toAlgebra

instance : IsScalarTower O V.ring K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance : IsLocalHom (algebraMap O V.ring) := by
  obtain ⟨W, rfl, _⟩ := V
  exact ⟨fun a unit ↦ (ValuationSubring.valuation_eq_one_iff _ a).2 <|
    (W.valuation_comap_eq_one_iff _).2 ((W.valuation_eq_one_iff _).1 unit)⟩

/-- The residue field `K̄` of `V`, an extension of the residue field of `O`. For a curve it is the
function field of a component of the special fibre. -/
abbrev Residue : Type _ := ResidueField V.ring

/-- The reduction of functions, a ring homomorphism on `V`. The reduction `f̄ ∈ K̄` of `f` is its
residue class if `f ∈ V`, and zero if `f ∉ V`. -/
def red : FunctionField.Specialization K V.Residue := V.ring.place.toSpecialization

@[simp] theorem mem_domain_red {f : K} : f ∈ V.red.domain ↔ f ∈ V.ring := .rfl

theorem red_of_mem {f : K} (hf : f ∈ V.ring) : V.red f = residue V.ring ⟨f, hf⟩ :=
  dite_eq_left hf

/-- On `V` the reduction is a homomorphism of `O`-algebras. -/
theorem isAlgHomOn_red : IsAlgHomOn O V.red V.ring where
  __ := IsRingHomOn.of_ringHom (residue V.ring) fun f ↦ V.red_of_mem f.2
  algebraMap_mem a := (algebraMap O V.ring a).2
  map_algebraMap a := V.red_of_mem (algebraMap O V.ring a).2

@[simp]
theorem red_algebraMap (a : O) :
    V.red (algebraMap O K a) = algebraMap (ResidueField O) V.Residue (residue O a) :=
  V.isAlgHomOn_red.map_algebraMap a

variable {V}

/-- The reduction of an `O`-linear combination of members of `V` is the combination of their
reductions with the reduced coefficients. -/
theorem red_sum_smul {ι : Type*} {s : Finset ι} (a : ι → O) {f : ι → K}
    (hf : ∀ i ∈ s, f i ∈ V.ring) :
    V.red (∑ i ∈ s, a i • f i) = ∑ i ∈ s, residue O (a i) • V.red (f i) := by
  simp only [V.isAlgHomOn_red.map_sum_smul a hf, ← ResidueField.algebraMap_eq, algebraMap_smul]

theorem red_zpow (hf : IsUnitIn V.ring f) (n : ℤ) : V.red (f ^ n) = V.red f ^ n :=
  V.isAlgHomOn_red.map_zpow hf.mem hf.inv_mem n

theorem red_div (hf : f ∈ V.ring) (hg : IsUnitIn V.ring g) : V.red (f / g) = V.red f / V.red g :=
  V.isAlgHomOn_red.map_div hf hg.mem hg.inv_mem

/-- A function has non-zero reduction if and only if it is a unit of `V`. -/
theorem red_ne_zero_iff : V.red f ≠ 0 ↔ IsUnitIn V.ring f :=
  V.ring.place.valuation_eq_one_iff_toSpecialization_ne_zero.symm.trans
    V.ring.valuation_eq_one_iff_isUnitIn

/-- The reduction commutes with inverses. If `f` is not a unit of `V`, both sides are zero. -/
theorem red_inv : V.red f⁻¹ = (V.red f)⁻¹ :=
  V.ring.place.toSpecialization_inv f

end ConstantReduction

end Curve
