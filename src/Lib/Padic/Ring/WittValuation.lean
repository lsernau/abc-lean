import Lib.Padic.Ring.Rationalization
import Lib.Valuation.AbsoluteValue.Real

/-!
# Frobenius equations over the Witt vectors of a valuation ring

This file shows that the solutions of a Frobenius equation with integral coefficients are integral.
Let `R` be a perfect valuation ring of characteristic `p` with the fraction field `K`, and let `φ`
be the Frobenius of the ring of Witt vectors `W(K)`. If a square matrix `c` over `W(K)` satisfies
`φ(c) = M c M'`, with `M` and `M'` over `W(R)`, then `c` has entries in `W(R)`
(`WittVector.mem_range_of_map_frobenius_eq`).

Otherwise take the first index at which a Witt component of an entry of `c` is not in `R`, and let
`x` be such a component of largest absolute value. Multiplication by a Teichmüller representative
that divides the components of this index by `x` makes `c` integral up to this index. By the
equation it does the same for `φ(c)`, which is absurd, as `x ^ p / x` is not in `R`. The result is
used for Lang's theorem in `Lib.Chevalley.Witt.Lang` and for Fontaine's period rings in
`Lib.Padic.Period`.

Reference: de Jong, Homomorphisms of Barsotti-Tate groups and crystals in positive characteristic,
1998, Thm 9.1 (first step), as in Kedlaya, Notes on isocrystals, 2016, Rem 5.5.
-/

open RingHom

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
  {O : ValuationSubring K}

/-- In characteristic `p` a Witt vector is a unit if its first component is. -/
instance {R : Type} [CommRing R] [CharP R p] :
    IsLocalHom (WittVector.constantCoeff (p := p) (R := R)) :=
  ⟨fun _ unit ↦ (WittVector.mkUnit unit.unit_spec.symm).isUnit⟩

/-- A local homomorphism in characteristic `p` induces a local homomorphism of Witt vectors. -/
instance {R S : Type} [CommRing R] [CommRing S] [CharP R p] (π : R →+* S) [IsLocalHom π] :
    IsLocalHom (WittVector.map (p := p) π) :=
  ⟨fun x unit ↦ isUnit_of_map_unit (π.comp WittVector.constantCoeff) x
    (unit.map WittVector.constantCoeff)⟩

/-- A valuation ring of a perfect field is perfect. -/
instance : PerfectRing O p := .ofSurjective O p fun a ↦ by
  obtain ⟨b, hb⟩ := surjective_frobenius K p a
  refine ⟨⟨b, (O.valuation_le_one_iff b).1 ?_⟩, Subtype.ext hb⟩
  rw [← pow_le_one_iff (NeZero.ne p), ← map_pow, ← frobenius_def, hb]
  exact O.valuation_le_one a

/-- The fraction field of a perfect domain is perfect. -/
instance {R : Type} [CommRing R] [IsDomain R] [CharP R p] [PerfectRing R p] :
    PerfectRing (FractionRing R) p := .ofSurjective _ p fun x ↦ by
  obtain ⟨a, b, -, rfl⟩ :=
    (surjective_frobenius R p).exists₂.1 (IsFractionRing.div_surjective (A := R) x)
  exact ⟨algebraMap R _ a / algebraMap R _ b, by simp [frobenius_def]⟩

namespace WittVector

variable {R n : Type} [CommRing R] [IsDomain R] [ValuationRing R] [Algebra R K] [IsFractionRing R K]
  [CharP R p] [PerfectRing R p] [Fintype n] [DecidableEq n]

local notation "ι" => map (p := p) (algebraMap R K)
local notation "𝕄" => Subring.matrix (n := n) (RingHom.range ι)

omit [PerfectRing K p] in
/-- Let `R` be a perfect valuation ring with the fraction field `K`, and `c` a square matrix over
`W(K)` whose image under Frobenius is `M c M'`, with matrices `M`, `M'` over `W(R)`. Then `c` has
entries in `W(R)`. -/
theorem mem_range_of_map_frobenius_eq {c M M' : Matrix n n (WittVector p K)} (hM : M ∈ 𝕄)
    (hM' : M' ∈ 𝕄) (eq : c.map frobenius = M * c * M') : c ∈ 𝕄 := by
  let v := ValuationRing.valuation R K
  have integral {x} : v x ≤ 1 ↔ x ∈ (algebraMap R K).range := ValuationRing.mem_integer_iff ..
  suffices components : ∀ m i j, v ((c i j).coeff m) ≤ 1 from
    fun i j ↦ mem_range_map_iff.2 fun m ↦ integral.1 (components m i j)
  -- Let `m` be the first index with a component outside `R`, and `x` the largest of index `m`.
  intro m i j
  induction m using Nat.strong_induction_on generalizing i j with | _ m ih
  have : Nonempty n := ⟨i⟩
  obtain ⟨⟨r, s⟩, largest⟩ := Finite.exists_max fun q : n × n ↦ v ((c q.1 q.2).coeff m)
  set x := (c r s).coeff m
  refine (largest (i, j)).trans (le_of_not_gt fun pole : 1 < v x ↦ ?_)
  -- The vectors whose components up to the index `m` lie in `R` form a ring `S`.
  let S := coeffSubring p (m + 1) (algebraMap R K).range
  have mem_iff {w} : w ∈ S ↔ ∀ d ≤ m, v (w.coeff d) ≤ 1 := by
    simp only [S, mem_coeffSubring, integral, Nat.lt_succ_iff]
  have constants {N} (mem : N ∈ 𝕄) : N ∈ S.matrix :=
    fun k l ↦ mem_coeffSubring.2 fun d _ ↦ mem_range_map_iff.1 (mem k l) d
  -- For `t ^ p ^ m = 1 / x` the matrix `[t] c` lies over `S`, and hence so does `[t] φ(c)`.
  obtain ⟨t, small, ht⟩ : ∃ t, v t ≤ 1 ∧ t ^ p ^ m = x⁻¹ := by
    obtain ⟨t, ht⟩ := (iterateFrobeniusEquiv R p m).surjective.exists.1
      (integral.1 ((map_inv₀ v x).trans_le (inv_le_one_of_one_le₀ pole.le)))
    exact ⟨_, integral.2 ⟨t, rfl⟩, (map_pow ..).symm.trans ht⟩
  have scaled : teichmuller p t • c ∈ S.matrix := fun k l ↦ mem_iff.2 fun d le ↦ by
    rw [Matrix.smul_apply, smul_eq_mul, coeff_teichmuller_mul, map_mul]
    obtain lt | rfl := le.lt_or_eq
    · grw [map_pow, small, ih d lt, one_pow, one_mul]
    · grw [ht, map_inv₀, largest (k, l), inv_mul_le_one]
  have image : teichmuller p t • c.map frobenius ∈ S.matrix := by
    simpa [eq] using mul_mem (mul_mem (constants hM) scaled) (constants hM')
  -- Its component of index `m` is `x ^ p / x`, which is not in `R`.
  have power : v x ^ p ≤ v x := by
    simpa [coeff_teichmuller_mul, coeff_frobenius_charP, ht, inv_mul_le_one₀ pole.pos] using
      mem_iff.1 (image r s) m le_rfl
  exact (lt_self_pow₀ pole (Fact.out : p.Prime).one_lt).not_ge power

/-- Let `R` be a perfect valuation ring, let `ω`, `a`, `x`, `w` lie in `W(R)`, and let `ω` be
nonzero modulo `p`. If `φ(ω) = x ω` and `φ(a) = w x a` for the Frobenius `φ`, then `a = ω c` for
some `c` in `W(R)` with `φ(c) = w c`. -/
theorem exists_eq_mul_of_frobenius_eq {ω a x w : WittVector p R} (ne : constantCoeff ω ≠ 0)
    (hω : frobenius ω = x * ω) (ha : frobenius a = w * x * a) :
    ∃ c, a = ω * c ∧ frobenius c = w * c := by
  -- The quotient `c` lies in `W(K)`, for the fraction field `K`, and `φ(c) = w c`.
  let j := algebraMap R (FractionRing R)
  have unit : IsUnit (map j ω) := isUnit_of_coeff_zero_ne_zero _ (by simpa [j] using ne)
  obtain ⟨c, eq⟩ := unit.dvd (a := map j a)
  have eigen : frobenius c = map j w * c := (unit.map frobenius).mul_left_cancel <| by
    rw [← map_mul, ← eq, frobenius_map, frobenius_map, ha, hω, map_mul, map_mul, map_mul, eq]
    ring
  -- This equation of `1 × 1` matrices has integral coefficients, so `c` lies in `W(R)`.
  obtain ⟨c, rfl⟩ : c ∈ (map j).range :=
    mem_range_of_map_frobenius_eq (c := .of fun _ _ : Unit ↦ c) (M := .of fun _ _ ↦ map j w)
      (fun _ _ ↦ ⟨w, rfl⟩) (one_mem _) (Matrix.ext (by simp [eigen, Matrix.mul_apply])) () ()
  simp only [frobenius_map, ← map_mul, (map_injective j (IsFractionRing.injective ..)).eq_iff] at *
  exact ⟨c, eq, eigen⟩

end WittVector
