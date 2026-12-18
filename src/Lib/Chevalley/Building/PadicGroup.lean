import Lib.Chevalley.Group.CocharacterConjugacy
import Lib.Chevalley.Group.Conjugacy
import Lib.Chevalley.Building.Valued
import Lib.Padic.Exponential.Matrix
import Lib.Padic.Ring.Rationalization
import Lib.Valuation.LinearAlgebra.CongruenceSubgroup
import Lib.Valuation.NormedField

/-!
# A split group over `ℚ_p` and its vertices

This file sets up the `p`-adic points of the group of a minuscule Chevalley lattice and their action
on cosets. Let `H` be such a lattice (a split semisimple Lie algebra over `ℤ` with a Chevalley
basis and a minuscule cocharacter `μ`), and `G` the group of the automorphisms that preserve the
conjugacy class of `μ` (`conjClassStabilizer`). A *vertex* is a coset of `G(ℤ_p)` in `GL_n(ℚ_p)`;
the cosets in `G(ℚ_p)` form one orbit of hyperspecial vertices of the Bruhat–Tits building. Some
results assume that the prime `p` exceeds `H.characteristicBound`, through the hypothesis
`IsLargeCharacteristic`.

An element whose conjugates by the nonnegative powers of `ν(p)` lie in `G(ℤ_p)` lies in the
parabolic subgroup of the cocharacter `ν` (`mem_parabolic_of_conj_mem`). Hence an element whose
conjugates by the inner automorphisms that keep weights modulo a subgroup `Λ` lie in `G(ℤ_p)` fixes
the weight spaces for `Λ` pointwise (`mulVec_eq_self_of_forall_conj_mem`). These results serve the
study of Frobenius elements in `New.Period.IntegralModel.Frobenius`;
`Lib.Chevalley.Building.Neighbour` treats adjacent vertices.
-/

open Matrix
open NormedField (unitBall)

noncomputable section

variable {n d p : ℕ} [Fact p.Prime]

/-- Over a Hausdorff topological ring, the automorphism group of a Lie lattice is closed in
`GL_n`. -/
theorem LieLattice.isClosed_autGroup (L : LieLattice n) (R : Type) [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] :
    IsClosed (L.autGroup R : Set (GL (Fin n) R)) := by
  change IsClosed {g : GL (Fin n) R | ∀ v, g.1 * L.ad R v = L.ad R (g.1 *ᵥ v) * g.1}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun v ↦ isClosed_eq (by fun_prop) (by fun_prop)

/-! ### Vertices -/

/-- If `p` exceeds the characteristic bound of `H`, then every `p`-adic ring `A` has large
characteristic: the positive integers up to the bound are prime to `p`, so units of `A`. -/
theorem ChevalleyLattice.isLargeCharacteristic_of_lt {H : ChevalleyLattice n} (A : Type)
    [CommRing A] [IsPadicRing p A] (lt : H.characteristicBound < p) : H.IsLargeCharacteristic A :=
  IsAdicComplete.isUnit_of_isCoprime (Nat.Prime.coprime_factorial_of_lt Fact.out lt).cast

variable {H : MinusculeChevalleyLattice n d} {ν : Fin H.rank → ℤ} {g : GL (Fin n) ℚ_[p]}

namespace MinusculeChevalleyLattice

variable (H p) in
/-- The group `G(ℤ_p)` of the automorphisms over `ℤ_p` that preserve the conjugacy class of the
Hodge cocharacter, as a subgroup of `GL_n(ℚ_p)`. -/
def padicIntegralGroup : Subgroup (GL (Fin n) ℚ_[p]) := (H.conjClassStabilizer ℤ_[p]).mapRat

variable (H p) in
/-- The group `M(ℤ_p)` of the integral points of the Levi subgroup `M`, the centraliser of the Hodge
cocharacter, as a subgroup of `GL_n(ℚ_p)`. For `GL_n` these are the block diagonal matrices that are
invertible over `ℤ_p`. -/
abbrev padicIntegralLevi : Subgroup (GL (Fin n) ℚ_[p]) :=
  H.padicIntegralGroup p ⊓ H.levi ℚ_[p] H.μ

variable (H p) in
/-- The vertices: the cosets `g G(ℤ_p)` in `GL_n(ℚ_p)`. Those with `g ∈ G(ℚ_p)` form one orbit of
hyperspecial vertices of the Bruhat–Tits building; the other cosets are admitted so that every
invertible matrix acts. For `G = GL_n` the analogous cosets are the lattices in `ℚ_pⁿ`. -/
abbrev Vertex : Type := GL (Fin n) ℚ_[p] ⧸ H.padicIntegralGroup p

/-- The group `G(ℤ_p)` lies in `G(ℚ_p)`. -/
theorem padicIntegralGroup_le_conjClassStabilizer :
    H.padicIntegralGroup p ≤ H.conjClassStabilizer ℚ_[p] :=
  Subgroup.map_le_iff_le_comap.2 fun _ ↦ H.map_mem_classStabilizer _

/-- The group `G(ℤ_p)` lies in `GL_n(ℤ_p)`. -/
theorem padicIntegralGroup_le_generalLinear :
    H.padicIntegralGroup p ≤ (PadicInt.subring p).generalLinear (Fin n) :=
  fun _ ⟨u, _, eq⟩ ↦ eq ▸ Subring.map_subtype_mem_generalLinear u

end MinusculeChevalleyLattice

namespace ChevalleyLattice.IsLargeCharacteristic

open MinusculeChevalleyLattice

variable (good : H.IsLargeCharacteristic ℤ_[p])
include good

/-! ### The integral points -/

/-- An element of `G(ℚ_p)` lies in `G(ℤ_p)` if and only if its entries lie in `ℤ_p`. -/
theorem mem_padicIntegralGroup_iff (hg : g ∈ H.conjClassStabilizer ℚ_[p]) :
    g ∈ H.padicIntegralGroup p ↔ ∀ i j, g.1 i j ∈ (algebraMap ℤ_[p] ℚ_[p]).range :=
  good.mem_map_classStabilizer_iff (IsFractionRing.injective ..) hg

/-- An element of `G(ℚ_p)` whose entries have absolute value at most `1` lies in `G(ℤ_p)`. -/
theorem mem_padicIntegralGroup (hg : g ∈ H.conjClassStabilizer ℚ_[p]) (le : ∀ i j, ‖g.1 i j‖ ≤ 1) :
    g ∈ H.padicIntegralGroup p :=
  (good.mem_padicIntegralGroup_iff hg).2 fun i j ↦ ⟨⟨_, le i j⟩, rfl⟩

/-- Every element of `G(ℚ_p)` is a product `u ν(p) b`, where `u` is a product of exponentials of
nilpotent elements, `ν` is a cocharacter, and `b ∈ G(ℤ_p)` centralises the Hodge cocharacter. -/
theorem exists_eq_mul_cocharacterAtPrime_mul (hg : g ∈ H.conjClassStabilizer ℚ_[p]) :
    ∃ u ∈ H.elementaryGroup ⊤, ∃ ν, ∃ b ∈ H.padicIntegralLevi p,
      g = u * H.cocharacterAtPrime p ν * b := by
  -- Write `g = a m` with `a` elementary and `m` centralising `μ`. By the Iwasawa decomposition of
  -- the Levi subgroup some `m⁻¹ u s` is integral, with `u` unipotent and `s` in the torus. Up to
  -- an integral factor, `s` is some `ν(p)`.
  have : IsDiscreteValuationRing (unitBall ℚ_[p]) :=
    inferInstanceAs (IsDiscreteValuationRing ℤ_[p])
  have hO : H.IsLargeCharacteristic (unitBall ℚ_[p]) := good
  let U := (unitBall ℚ_[p]).toSubring.generalLinear (Fin n)
  obtain ⟨a, ha, m, levi, rfl⟩ :=
    exists_elementaryGroup_mul_levi_eq H.isLargeCharacteristic_of_charZero hg
  obtain ⟨u, hu, s, hs, iwasawa : m⁻¹ * u * s ∈ U⟩ := hO.iwasawa_decomposition
    (hO.hasSelfDualLattice (inv_mem levi).1) (inv_mem levi).2 isRegular_one
  obtain ⟨ν, _, order : (H.cocharacterAtPrime p ν)⁻¹ * s ∈ U⟩ :=
    hO.exists_inv_cocharacter_mul_mem (ϖ := (IsUnit.natCast p).unit) hs
      fun _ ↦ (unitBall ℚ_[p]).exists_valuation_eq_zpow (ϖ := p) PadicInt.irreducible_p
  let b := (H.cocharacterAtPrime p ν)⁻¹ * (u⁻¹ * m)
  have integral : b ∈ U := by simpa [b, mul_assoc] using mul_mem order (inv_mem iwasawa)
  have central : b ∈ H.levi ℚ_[p] H.μ := mul_mem (inv_mem cocharacter_mem_gradedAut)
    (mul_mem (inv_mem (unipotentRadical_le_gradedAut hu)) levi)
  exact ⟨a * u, mul_mem ha (H.elementaryGroup_mono le_top hu), ν, b,
    ⟨good.mem_padicIntegralGroup (gradedAut_le_classStabilizer central) integral.1, central⟩,
    by simp [b, mul_assoc]⟩

omit good in
/-- Let `Λ` be a group of weights and `𝔤_Λ` the sum of its weight spaces. In large characteristic, a
submodule contains `𝔤_Λ` if it contains the conjugates of the coweights under the inner
automorphisms that keep the grading of `𝔤` by the classes of weights modulo `Λ`. -/
theorem weightSpace_le_of_mulVec_coweight_mem {R : Type} [CommRing R]
    (hR : H.IsLargeCharacteristic R) {Λ : AddSubgroup (Fin H.rank → ℤ)}
    {V : Submodule R (Fin n → R)}
    (mem : ∀ u ∈ H.identityComponent R ⊓ H.gradedAut R Λ, ∀ ν, u.1 *ᵥ H.coweight R ν ∈ V) :
    H.weightSpace R Λ ≤ V := by
  have coweight_mem (ν) : H.coweight R ν ∈ V := by simpa using mem 1 (one_mem _) ν
  refine weightSpace_le_of_single_mem fun i hi ↦ ?_
  obtain root | ⟨a, rfl⟩ := (ne_or_eq (H.wt i) 0).imp_right (H.wt_eq_zero_iff i).1
  · -- Some unipotent `u` moves the sum `h` of the fundamental coweights to `h + eᵢ`.
    obtain ⟨u, hu, moves⟩ := hR.exists_mulVec_coweight_one_eq
      (single_mem_nilradical (ν := H.coroot i) hi (by simp [degree_coroot_self root]) 1)
    rw [← V.add_mem_iff_right (coweight_mem 1), ← moves]
    exact mem u (unipotentRadical_le_inf hu) 1
  · simpa only [single_ω] using coweight_mem _

end ChevalleyLattice.IsLargeCharacteristic

/-! ### Elements whose conjugates stay integral -/

namespace MinusculeChevalleyLattice

open ChevalleyLattice

/-- If `ν(p)ʲ g ν(p)⁻ʲ` lies in `G(ℤ_p)` for all `j ≥ 0`, then `g` is an integral point of the
parabolic subgroup of `ν`. -/
theorem mem_parabolic_of_conj_mem
    (mem : ∀ j : ℕ, H.cocharacterAtPrime p ν ^ j * g * (H.cocharacterAtPrime p ν ^ j)⁻¹ ∈
      H.padicIntegralGroup p) :
    g ∈ (H.parabolic ℤ_[p] ν).mapRat := by
  -- An entry of `g` that lowers the degree is divisible by all powers of `p`.
  obtain ⟨u, hu, rfl⟩ : g ∈ H.padicIntegralGroup p := by simpa using mem 0
  refine ⟨u, ⟨hu.1, fun i k lt ↦
    IsHausdorff.eq_zero_of_forall_pow_dvd (π := (p : ℤ_[p])) fun j : ℕ ↦ ?_⟩, rfl⟩
  obtain ⟨w, -, eq⟩ := mem j
  rw [← map_pow] at eq
  have modulo : H.MapsFiltration ν ν u (.span {(p : ℤ_[p]) ^ j}) := .of_conj_mem_range
    (IsFractionRing.injective ..) (by simp) fun i k ↦ ⟨w i k, congr(($eq).1 i k)⟩
  exact Ideal.mem_span_singleton.1 (modulo i k lt)

/-- Let `m⁻¹ g m ∈ G(ℤ_p)` for all inner automorphisms `m` that keep the grading of `𝔤` by the
classes of weights modulo `Λ`. Then `g` fixes the weight spaces with weights in `Λ`. -/
theorem mulVec_eq_self_of_forall_conj_mem {Λ : AddSubgroup (Fin H.rank → ℤ)}
    (mem : ∀ m ∈ H.identityComponent ℚ_[p] ⊓ H.gradedAut ℚ_[p] Λ,
      m⁻¹ * g * m ∈ H.padicIntegralGroup p) :
    ∀ x ∈ H.weightSpace ℚ_[p] Λ, g.1 *ᵥ x = x := by
  -- It is enough that `g` fixes the conjugates `m ν` of the coweights.
  have hF : H.IsLargeCharacteristic ℚ_[p] := H.isLargeCharacteristic_of_charZero
  refine hF.weightSpace_le_of_mulVec_coweight_mem (V := g.1.mulVecLin.fixedSubmodule)
    fun m hm ν ↦ ?_
  -- The element `m⁻¹ g m` stays integral when the torus conjugates it, so it is parabolic.
  have parabolic (ν) : m⁻¹ * g * m ∈ H.parabolic ℚ_[p] ν := by
    refine Subgroup.map_le_iff_le_comap.2 (fun _ ↦ map_mem_parabolic _)
      (mem_parabolic_of_conj_mem fun j : ℕ ↦ ?_)
    have ht : (H.cocharacterAtPrime p ν ^ j)⁻¹ ∈ H.torus ℚ_[p] :=
      inv_mem (pow_mem (cocharacter_mem_torus _) j)
    simpa [mul_assoc] using mem _ (mul_mem hm (torus_le_inf ht))
  -- It lies in the parabolic subgroups of `ν` and `-ν`, so it fixes `ν`.
  have fixes : (m⁻¹ * g * m).1 *ᵥ H.coweight _ ν = H.coweight _ ν :=
    (mem_levi_iff.1 (parabolic_inf_parabolic_neg.le ⟨parabolic ν, parabolic (-ν)⟩)).2
  simpa [mul_assoc, -coe_units_inv] using congr(m.1 *ᵥ $fixes)

end MinusculeChevalleyLattice
