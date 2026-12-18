import Lib.Curve.Extension.Isomorphism
import Lib.Curve.Residue.Branch

/-!
# The residue pairing of repartitions with pluricanonical forms

This file states Serre duality in terms of a coordinate. Let `F` be a function field of one variable
over a field `Ω`, and `x` a function with `dx ≠ 0`. A repartition (an adele) `α` pairs with a
function `η` by `∑ res_P (η α_P dx)` (`residuePairing`). For perfect `Ω`, the class of `α` in
`H¹((1 - n) div dx)` is zero if and only if `α` pairs to zero with every `η` for which `η (dx)ⁿ` is
regular (`forall_residuePairing_eq_zero_iff`). For `n = 2` this is the duality between the vector
fields `α_P d/dx` and the quadratic differentials. For algebraically closed `Ω` and tame `x`
(`m! ≠ 0` in `Ω`, for `m` the degree of `x`), the case `n = 0` expresses the sum
`fibreResidue x c η` of the residues of `η dx` at the places above `x = c` by the existence of a
differential with prescribed poles, that is, by valuations alone (`fibreResidue_eq_iff`).

Used for the Cartier operator (`Lib.Cartier.Curve`), for corrected traces
(`Lib.Curve.Residue.CommutatorTrace`) and in `New.Curves.CanonicalClass`.

Reference: Serre duality by repartitions: Tate, Residues of differentials on curves, Ann. ENS 1968,
§4, Thm 5 and Corollary (a sketch); Serre, Groupes algébriques et corps de classes, 1959, ch. II.
-/

open IntermediateField Module WithZero FunctionField

noncomputable section

namespace Curve

open Repartition

variable {Ω F : Type*} [Field Ω] [Field F] [Algebra Ω F]

variable {x : F} [IsFunctionField Ω F]

/-- **Serre duality.** Let `Ω` be perfect and `dx ≠ 0`. A repartition `α` pairs to zero with every
`η` for which `η (dx)ⁿ` is regular if and only if its class in `H¹((1 - n) div dx)` is zero. -/
theorem forall_residuePairing_eq_zero_iff [PerfectField Ω] (hx : diff Ω x ≠ 0)
    {α : repartitions Ω F} {n : ℕ} : (∀ η ∈ pluricanonical Ω x n, residuePairing x α η = 0) ↔
      α ∈ ((1 - n : ℤ) • divForm (diff Ω x)).approximable := by
  simpa [sub_smul, residuePairing] using
    (mem_approximable_sub_iff hx (D := n • divForm (diff Ω x))).symm

/-- For perfect `Ω` and `dx ≠ 0`, repartitions separate functions from finite-dimensional spaces:
`η` lies in such a space `V` if it pairs to zero with each repartition that kills `V`. -/
theorem mem_of_forall_residuePairing_eq_zero [PerfectField Ω] (hx : diff Ω x ≠ 0)
    {V : Submodule Ω F} [FiniteDimensional Ω V] {η : F} (zero : ∀ α : repartitions Ω F,
      (∀ φ ∈ V, residuePairing x α φ = 0) → residuePairing x α η = 0) : η ∈ V := by
  -- The pairing embeds `V` in a dual space, where it is its own double annihilator.
  let ι := (residuePairing (Ω := Ω) x).flip
  have injective : Function.Injective ι := smul_left_injective F (residueSum_ne_zero hx)
  rw [← V.comap_map_eq_of_injective injective,
    ← Subspace.dualCoannihilator_dualAnnihilator_eq (W := V.map ι)]
  simpa [ι] using zero

variable [IsAlgClosed Ω] {η : F} {c r : Ω}

/-- Let `Ω` be algebraically closed. For a nonzero differential `ω`, the class of a repartition `α`
in `H¹(div ω)` is zero if and only if the residues of the `α_P ω` add up to zero. -/
theorem mem_approximable_iff {ω : Ω[F⁄Ω]} (hω : ω ≠ 0) {α : repartitions Ω F} :
    α ∈ (divForm ω).approximable ↔ residueSum ω α = 0 := by
  -- By duality it is enough to pair with the forms `c ω` for `c` without poles, that is, constant.
  rw [← sub_zero (divForm _), mem_approximable_sub_iff hω]
  refine ⟨fun h ↦ by simpa using h 1 (by simp [Divisor.mem_sections]), fun zero c regular ↦ ?_⟩
  obtain ⟨c, rfl⟩ := exists_algebraMap_eq_of_valuation_le_one (k := Ω) regular
  simp [zero]

variable (hx : Transcendental Ω x)
include hx

/-- Let `Ω` be algebraically closed and `x` nonconstant. The residues of `dx / (x - c)` at the
places above `c` add up to the degree `[F : Ω(x)]`, as an element of `Ω`. They are the orders of
`x - c` at these places. -/
theorem fibreResidue_inv_sub : fibreResidue x c (x - algebraMap Ω F c)⁻¹ = finrank Ω⟮x⟯ F := by
  classical
  set y := x - algebraMap Ω F c
  have mem_iff (P) : P ∈ fibre Ω x c ↔ 0 < P.ord y :=
    P.valuation_lt_one_iff (sub_algebraMap_ne_zero_of_transcendental hx c)
  have zeros : (div Ω y).filter (· ∈ fibre Ω x c) = (div Ω y)⁺ := Finsupp.ext fun P ↦ by
    simp [posPart_def, Finsupp.filter_apply, mem_iff, max_def_lt']
  calc fibreResidue x c y⁻¹ = ∑ᶠ P ∈ fibre Ω x c, P.res (y⁻¹ • diff Ω y) := by
        simp [fibreResidue, residuePairing, residueSum_smul_oneOn, y]
    _ = (div Ω y)⁺.deg := by rw [finsum_res_inv_smul_diff, zeros]
    _ = _ := by rw [deg_posPart_div_sub_algebraMap, Int.cast_natCast]

/-- Let `Ω` be algebraically closed and `x` tame of degree `m`, that is, `m! ≠ 0` in `Ω`. The
residues of `η dx` at the places above `c` add up to `r` if and only if some differential `h dx` has
the same polar parts as `η dx - (r / m) dx / (x - c)` above `c` and is regular at all other
places. -/
theorem fibreResidue_eq_iff [IsTame Ω x] :
    fibreResidue x c η = r ↔ ∃ h, principal h -
      (η - (r / finrank Ω⟮x⟯ F) • (x - algebraMap Ω F c)⁻¹) • oneOn (fibre Ω x c) ∈
        (divForm (diff Ω x)).boundedRepartitions := by
  set g := η - (r / finrank Ω⟮x⟯ F) • (x - algebraMap Ω F c)⁻¹
  calc _ ↔ fibreResidue x c g = 0 := by
        simp [g, fibreResidue_inv_sub hx, sub_eq_zero, IsTame.cast_finrank_ne_zero hx]
    _ ↔ g • oneOn (fibre Ω x c) ∈ (divForm (diff Ω x)).approximable := by
      simp [mem_approximable_iff hx.diff_ne_zero, fibreResidue, residuePairing]
    _ ↔ _ := Divisor.mem_approximable

/-- Let `Ω` be algebraically closed of characteristic zero, and `J` an automorphism of `F` that
fixes `x` and acts on the constants by `γ`. The sum of the residues of `J η dx` above `γ c` is the
image under `γ` of the sum of the residues of `η dx` above `c`. -/
theorem fibreResidue_map_ringEquiv [CharZero Ω] {γ : Ω ≃+* Ω}
    {J : F ≃+* F} (const : ∀ a, J (algebraMap Ω F a) = algebraMap Ω F (γ a))
    (fixes : J x = x) : fibreResidue x (γ c) (J η) = γ (fibreResidue x c η) := by
  -- `J` permutes the places. It preserves valuations, fibres and the orders of `dx`.
  obtain ⟨e, valuation : ∀ P f, (e P).1 (J f) = P.1 f⟩ := Place.exists_equiv γ J const
  have mem_iff (P) : P ∈ fibre Ω x c ↔ e P ∈ fibre Ω x (γ c) := by
    simp [mem_fibre, ← valuation P, fixes, const]
  have order (P : Place Ω F) : P.ordForm (diff Ω x) = (e P).ordForm (diff Ω x) := by
    have same (a) : P.ord (x - algebraMap Ω F a) = (e P).ord (x - algebraMap Ω F (γ a)) :=
      P.1.ord_congr (by simp [← valuation P, fixes, const])
    have ne := P.ord_sub_value_ne_zero hx
    rw [P.ordForm_diff_of_tame ne, same,
      (e P).ordForm_diff_of_tame ((same _).symm.trans_ne ne)]
  -- Some `h dx` has the polar parts that characterise the sum of the residues. Apply `J`.
  obtain ⟨h, polar⟩ := (fibreResidue_eq_iff hx (c := c) (η := η)).1 rfl
  refine (fibreResidue_eq_iff hx).2 ⟨J h, e.surjective.forall.2 fun P ↦ ?_⟩
  by_cases hP : P ∈ fibre Ω x c <;>
    simpa [hP, ← mem_iff, ← valuation P, order P, Algebra.smul_def, fixes, const] using polar P

end Curve
