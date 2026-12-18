import Lib.Lie.TorusNorm.Denominator
import Lib.Lie.Root.SubalgebraRoots
import Lib.Lie.Subalgebra.Reductive
import Lib.Lie.Subalgebra.Simple
import Lib.Lie.Automorphism.InnerGroup
import Lib.Lie.Padic.NearIdentity

/-!
# Conjugacy of the Hodge cocharacters

This file shows that the points of a hermitian symmetric domain define a single conjugacy class of
cocharacters over `ℂ`. A point `y` is an element of the real Lie algebra, and its Hodge cocharacter
is the element `-i y` of the complex one. An automorphism is *elementary* if it is a product of
exponentials `exp (ad Z)` with `ad Z` nilpotent.

Two points of the domain differ by an automorphism `exp (ad H)`, which is elementary over `ℂ`. So
their Hodge cocharacters are conjugate under the elementary group (`hodgeCocharacter_mem_orbit`).
The conjugacy is used in `New.Period`.

Reference: Milne, Introduction to Shimura varieties, 2017, §12 (the class `c(X)`, before Def. 12.2).
-/

open Matrix MulAction

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ}

/-- **Conjugacy of the Hodge cocharacters.** For two points `y`, `y'` of the domain, `-i y` is
carried to `-i y'` by a product of exponentials of nilpotent elements of the complex Lie algebra. -/
theorem hodgeCocharacter_mem_orbit {y' : Fin n → ℝ} (hy : y ∈ D.domain) (hy' : y' ∈ D.domain) :
    hodgeCocharacter y' ∈ orbit (D.elementaryGroup (R := ℂ) ⊤) (hodgeCocharacter y) := by
  obtain ⟨H, -, rfl⟩ := (mem_domain_iff_exists_innerAut hy).1 hy'
  have aut := D.isAutomorphism_innerAut H
  have top : D.IsSemisimpleSubalgebra (K := ℂ) ⊤ := D.isKilling.isSemisimpleSubalgebra_top
  -- The exponential that carries `y` to `y'` is inner on `𝔤_ℂ`, so it is elementary.
  have inner : GeneralLinearGroup.map Complex.ofRealHom aut.isUnit.unit ∈ top.innerGroup :=
    D.isKilling.map_mem_innerGroup_of_exp_eq aut.isHom rfl _ top
      (by simp [Submodule.mem_transporter']) (by simp)
  exact ⟨⟨_, top.innerGroup_le_of_eq_top rfl inner⟩, (LieLattice.hodgeCocharacter_mulVec ..).symm⟩

end HermitianDatum
