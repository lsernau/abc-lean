import Lib.Hermitian.Datum.Image
import Lib.Hermitian.Slice.SpecialPoint
import Lib.Optimal.ArithmeticQuotient.Hermitian

/-!
# Special points of a pure Shimura datum

The orbit of a point of the domain is a special subvariety in the sense of
`Definitions.Shimura.Pure` if and only if the point lies in the real span of a commutative rational
subalgebra (`special_orbit_iff`). Classically, this subalgebra can be taken to be the Lie algebra of
a rational torus; that is not proved here.
-/

open Matrix HermitianDatum

namespace Theorems.Bridge

variable {n : ℕ} {J : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)}

/-- A commutative rational subalgebra commutes with the points of its real span. -/
theorem le_stabilizer {D : HermitianDatum n} {U : Submodule ℚ (Fin n → ℚ)}
    (commutative : ∀ x ∈ U, ∀ y ∈ U, ⁅x, y⁆ = 0) (mem : J ∈ U.realSpan) : U ≤ D.stabilizer J :=
  le_trans (fun y hy ↦ Submodule.mem_centralizer_iff.2 fun x hx ↦ commutative x hx y hy)
    (centralizer_le_stabilizer mem)

/-- **Special points come from commutative rational subalgebras.** The orbit of a point `J` of the
domain under a group `Γ` of integral automorphisms is special if and only if `J` lies in the real
span of a commutative rational subalgebra. -/
theorem special_orbit_iff (D : HermitianDatum n) (le : Γ ≤ D.aut) (hJ : J ∈ D.domain) :
    D.IsSpecial Γ (Γ.translates {J}) ↔
      ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ⁅x, y⁆ = 0) ∧ J ∈ U.realSpan := by
  constructor
  · -- The subdomain of `U` has a point `x` on a torus `C`, and `J` is a translate of `x`.
    rintro ⟨U, hU : U.IsSubalgebra, ⟨y, hy : y ∈ D.subdomain U⟩, orbit⟩
    obtain ⟨x, hx, C, torus, cartan⟩ :=
      (isNormalisedSubalgebra_of_mem_realSpan hy.1 hU hy.2).exists_mem_slice_isTorusAt
    rw [slice_eq_subdomain hy.2] at hx
    obtain ⟨γ, hγ, _, rfl, moved⟩ := orbit.ge ⟨1, Γ.one_mem, x, hx, (one_smul D.aut x).symm⟩
    let δ : D.aut := ⟨γ, le hγ⟩⁻¹
    obtain rfl : δ • x = _ := inv_smul_eq_iff.2 moved
    refine ⟨δ • C, ?_,
      smul_mem_realSpan_smul_iff.2 (torus.mem_realSpan cartan hx.2)⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have commute : ⁅a, b⁆ = 0 := Submodule.mem_centralizer_iff.1 (torus.le_centralizer hb) a ha
    simp [int_smul_def, ← (isMorphism_of_mem_aut δ.2).isHom_rat.mulVec_lie, commute]
  · -- A commutative `U` commutes with `J`, so `J` is the only point of its subdomain.
    rintro ⟨U, commutative, mem⟩
    have point : D.subdomain U = {J} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨hJ, mem⟩, fun x hx ↦ ?_⟩
      exact eq_of_mem_slice_of_le_stabilizer hJ (le_stabilizer commutative mem)
        ((slice_eq_subdomain mem).ge hx)
    refine ⟨U, fun x hx y hy ↦ ?_, by simp [point], by rw [point]⟩
    exact Set.mem_of_eq_of_mem (commutative x hx y hy) U.zero_mem

end Theorems.Bridge
