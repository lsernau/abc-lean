import New.Period.IntegralModel.Frobenius.Rigidity
import New.Period.IntegralModel.Frobenius.ExtremalNeighbour
import New.Period.IntegralModel.GoodPrimes.Main
import Lib.Hermitian.IntegralModel.Order

/-!
# Hecke maps of bounded denominator change norms by bounded powers of `p`

This file proves an analogue for Hecke maps of the local form of Faltings's isogeny lemma.
Classically, an isogeny of exponent `p ^ j` changes the `p`-adic size of modular forms by at most
`p ^ O(j)`. `T` is the tower of congruence covers of a Shimura variety for a Lie algebra `𝔤` of rank
`n` over `ℤ`, with projective coordinates `θ_i` of weight `k` on its lowest level; `v` is a place of
good reduction over `p` where the levels prime to `p` are unramified (`IsEtaleTower`). *Symmetries*
of the ring of forms are Hecke maps times *deck maps*, which fix the `θ_i`. A *point* `ξ` maps forms
to a valued field, with norm `|ξ| = max |ξ θ_i|` and translates `ξψ : F ↦ ξ(ψF)`; it is *integral*
if it reduces into the model.

Let `ψ` have denominator `p ^ j` at `p` (`IsIntegralUpToPow` for its component at `p`), and
`c = 2 n² j k`. At an integral point `|p| ^ c |ξψ| ≤ |ξ|` (`pow_mul_norm_le`). For `ψθ` has at most
`p ^ (2 n² j)` conjugates under inertia, so `p ^ c ψθ` is integral by the bound of `Different`.
Hence, if a form `F` of degree `i` is divisible by `p ^ (a + c i)` at `ξψ`, then `ψF` is divisible
by `p ^ a` at `ξ` (`isDivisibleAt_smul`). By a last lemma, at a split prime a complex point over
`v` is, up to scaling and a deck map, a point of the domain. Read in `PrimeToPHecke` (the case
`j = 0`) and `Display`.

Reference: local form of the isogeny lemma: Faltings, Endlichkeitssätze für abelsche Varietäten über
Zahlkörpern, 1983, Lemma 5.
-/

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} {Ω : Type} [Field Ω] {O : ValuationSubring Ω}
  {ξ : T.Point Ω} {ψ : T.Symmetry} {F : T.formRing} {i j : ℕ}

open Matrix.GeneralLinearGroup

/-- A symmetry of the lowest level at `p` has denominator `p ^ 0` there. -/
theorem Symmetry.isIntegralUpToPow_of_mem_integralGroup (hψ : ψ ∈ T.integralGroup p) :
    (ψ.component p).IsIntegralUpToPow p 0 ℤ_[p] :=
  isIntegralUpToPow_padicInt_iff.2 (by simpa using hψ.1)

section Bounded

variable [r : T.GoodReduction v] (h : T.IsEtaleTower v)
  (hψ : (ψ.component p).IsIntegralUpToPow p j ℤ_[p])
include r hψ

open FiniteAdele in
/-- Let `ψ` have denominator `p ^ j` at `p`, and let `I` be a subgroup of `inertiaGroup`, the deck
maps that are trivial away from `p`. The tuple `(ψ θ_i)_i` has at most
`p ^ (2 n² j)` conjugates under `I`, a bound for the number of lattices of rank `n` and denominator
`p ^ j`. -/
theorem encard_orbit_smul_coord_le_pow {I : Subgroup T.Symmetry}
    (le : I ≤ T.inertiaGroup p) :
    (MulAction.orbit I (ψ • T.coord)).encard ≤ p ^ (2 * n ^ 2 * j) := by
  -- Let `a` agree with `ψ` at `p` and be trivial elsewhere.
  have pos : 0 < p ^ j := pow_pos (NeZero.pos p) j
  let a := placeAt p (Symmetry.component p ψ)
  have ha : HasDenominator (p ^ j) a :=
    hasDenominator_placeAt pos (by simpa using! isIntegralUpToPow_padicInt_iff.1 hψ)
  have denominator (η : I) : HasDenominator (p ^ j) (η.1.adelicMatrix * a) :=
    ha.mul_left_of_mem (le η.2).1
  -- If `η a` and `η' a` span the same lattice, then `ψ⁻¹ η⁻¹ η' ψ` is integral at `p` and trivial
  -- elsewhere. So it is a deck map, and `η⁻¹ η'` fixes `ψ θ`.
  have smul_eq (η η' : I) (same : (η.1.adelicMatrix * a)⁻¹ *
      (η'.1.adelicMatrix * a) ∈ FiniteAdele.congruenceSubgroup _ 1) :
      η • ψ • T.coord = η' • ψ • T.coord := by
    have deck : ψ⁻¹ * (η⁻¹ * η') * ψ ∈ T.deckGroup := by
      refine (mem_inertiaGroup_of_mem_integralGroup
        (Symmetry.mem_integralGroup_of_norm_le_one r.not_dvd_level ?_)
        (by simp [(le η.2).2, (le η'.2).2])).1
      simpa [a, mul_assoc] using! norm_le_one_of_mem_congruenceSubgroup same p
    simpa [mul_smul, eq_inv_smul_iff] using! (conj_mem_deckGroup_iff.1 deck).symm
  refine (encard_range_le_of_hasDenominator pos one_pos denominator smul_eq).trans_eq ?_
  norm_cast
  ring

namespace IsEtaleTower

include h

/-- If `F` is an integral form of degree `i` and `ψ` has denominator `p ^ j` at `p`, then `p ^ (2 n²
j k i) ψ F` is an integral form, `k` the weight of the coordinates. -/
theorem pow_mul_smul_mem_allIntegralForms (mem : F ∈ T.allIntegralForms v)
    (hF : IsHomogeneous i F) :
    p ^ (2 * n ^ 2 * j * T.weight * i) * ψ • F ∈ T.allIntegralForms v := by
  -- The translates of the coordinates have few conjugates at Gauss points.
  refine pow_mul_smul_mem_of_not_dvd_index (fun {O} chart ↦ ?_) mem hF
  exact MulAction.not_dvd_index_stabilizer (MulAction.mem_orbit _) <|
    (encard_orbit_smul_coord_le_pow (v := v) hψ (h chart)).trans_lt
      (mod_cast Nat.pow_lt_pow_succ (Fact.out : p.Prime).one_lt)

/-- For an integral point `ξ` over `v` and `ψ` of denominator `p ^ j` at `p` one has
`|p| ^ (2 n² j k) |ξψ| ≤ |ξ|`, `k` the weight of the coordinates. -/
theorem pow_mul_norm_le (above : ξ.IsIntegralOver v O) :
    O.valuation p ^ (2 * n ^ 2 * j * T.weight) * (ξ.translate ψ).norm O ≤ ξ.norm O :=
  above.pow_mul_norm_le (fun l ↦ (isHomogeneous_coord l).smul ψ) fun l ↦ by
    simpa using h.pow_mul_smul_mem_allIntegralForms hψ (coord_mem_allIntegralForms l)
      (isHomogeneous_coord l)

/-- **Divisibility passes from a translate to the point**, at a bounded loss. Let `ξ` be a
point integral over `v`, and `c = 2 n² j k`. If `F`, in degree `i`, is divisible by `p ^ (a + c i)`
at `ξψ`, then `ψ F` is divisible by `p ^ a` at `ξ`, that is `|ξ (ψ F)| ≤ |p| ^ a |ξ| ^ i`. -/
theorem isDivisibleAt_smul (above : ξ.IsIntegralOver v O) {a : ℕ}
    (dvd : (ξ.translate ψ).IsDivisibleAt p O (a + 2 * n ^ 2 * j * T.weight * i) i F) :
    ξ.IsDivisibleAt p O a i (ψ • F) := by
  set c := 2 * n ^ 2 * j * T.weight
  calc O.valuation (ξ (ψ • F)) ≤ O.valuation p ^ (a + c * i) * (ξ.translate ψ).norm O ^ i := dvd
    _ = O.valuation p ^ a * (O.valuation p ^ c * (ξ.translate ψ).norm O) ^ i := by
      rw [pow_add, pow_mul, mul_pow, mul_assoc]
    _ ≤ O.valuation p ^ a * ξ.norm O ^ i := by grw [h.pow_mul_norm_le hψ above]

end IsEtaleTower

end Bounded

/-- At a split prime a deck map translates each complex point of the tower at which the base ring
has values integral at `v` to a point `y` of the symmetric domain, up to scaling the coordinates. -/
theorem SplitFrame.exists_isMultiple_ofCone (e : T.SplitFrame v) {ξ : T.Point ℂ}
    (mem : ∀ a : T.baseRing v, ξ (algebraMap _ _ a) ∈ v.ring) :
    ∃ y, ∃ κ ∈ T.deckGroup, (ξ.translate κ).IsMultiple (.ofCone (y, 1)) := by
  -- The base ring lies in `ℤ_p`, so has only one map to the valuation ring. Hence `ξ` keeps `ζ`.
  have same : (ξ.toRingHom.comp (algebraMap _ _)).codRestrict _ mem = algebraMap _ v.ring :=
    PadicPlace.integers.ringHom_ext e.mem_range_ofPadic ..
  obtain ⟨ζ, form, value⟩ := T.exists_algebraMap_eq_zetaForm v
  have zeta : ξ T.zetaForm = T.ζ := form ▸ congr(($same ζ).1).trans value
  exact ξ.exists_isMultiple_ofCone zeta

end HermitianDatum.CongruenceTower
