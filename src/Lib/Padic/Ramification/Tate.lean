import Lib.Padic.Exponential.Logarithm
import Lib.Padic.Interpolation
import Lib.Padic.Ramification.TameField

/-!
# Tate's theorem on eigenvectors of inertia in `ℂ_p`

This file proves that a character of inertia with values in `ℤ_pˣ` has finite image if it has an
eigenvector in `ℂ_p` (`PadicPlace.finiteIndex_ker_of_smul_eq_mul`). Here `ℂ` is identified with
`ℂ_p` by a place `v`, and inertia consists of the isometric automorphisms that fix all residues. The
nonzero powers of the cyclotomic character have infinite image, so no eigenvector
(`eq_zero_of_smul_mul_eq`). This is used in `Lib.Padic.Period.Invariant` and
`Lib.Padic.Period.HodgeTate`.

A subgroup of finite index translates the logarithm of a multiple of an eigenvector by the
logarithms of the eigenvalues. But it translates no number by `p`-adic integers other than zero
(`eq_zero_of_smul_sub_eq`): by Ax's lemma such a number is an invariant plus an integer, and inertia
moves no integer by a unit.

Reference: Tate, p-divisible groups, 1967, §3.
-/

open MulAction

namespace PadicPlace

variable {p : ℕ} [Fact p.Prime] {v : PadicPlace p} {x y : ℂ}

/-- **Tate's theorem, additive form.** If a subgroup of finite index in inertia translates a number
`y` by `p`-adic integers `ℓ τ`, then these are zero. -/
theorem eq_zero_of_smul_sub_eq {J : Subgroup v.inertia} [J.FiniteIndex] {ℓ : J → ℤ_[p]}
    (moves : ∀ τ, τ • y - y = v.ofPadic (ℓ τ)) (τ : J) : ℓ τ = 0 := by
  -- Among these integers some `c = ℓ γ` divides all. If it is not zero, divide by it.
  obtain ⟨γ, dvd⟩ := PadicInt.exists_forall_dvd ℓ
  suffices zero : ℓ γ = 0 by simpa [zero] using dvd τ
  by_contra ne
  let c := v.ofPadic (ℓ γ)
  have c_ne : c ≠ 0 := by simpa [c]
  have quotient (τ : J) : τ • (y / c) - y / c = v.ofPadic (ℓ τ) / c := by
    have fixed : τ • c = c := apply_ofPadic_of_isometry (abs_inertia_smul τ.1) _
    rw [smul_div₀', fixed, ← sub_div, moves]
  -- By Ax's lemma `y / c` is an invariant plus an integer. But `γ` moves it by `1`,
  -- whereas inertia moves no integer by a unit.
  obtain ⟨a, ha, integral⟩ := exists_abs_sub_le_one (J := J) (x := y / c) fun τ ↦
    mem_padicInt_iff.2 <| (dvd τ).imp fun s eq ↦ by
      simp [quotient, eq, c, mul_div_cancel_left₀ _ c_ne]
  set z := a - y / c
  have shift : γ • z - z = -1 := by
    rw [smul_sub, ha γ, sub_sub_sub_cancel_left, ← neg_sub, quotient, div_self c_ne]
  have small : v.abs (γ • z - z ^ p ^ 0) < 1 := γ.1.2.abs_sub_lt z integral
  simp [shift] at small

open Padic NormedSpace

/-- Inertia commutes with the logarithm of `ℂ_p`, since it acts by isometries. -/
theorem hasPadicLog_smul (log : HasPadicLog p (v x) (v y)) (τ : v.inertia) :
    HasPadicLog p (v (τ • x)) (v (τ • y)) := by
  let f := (v.symm.trans τ.1).trans v
  have isometry : Isometry f := AddMonoidHomClass.isometry_of_norm _ fun b ↦ by
    simpa [abs_apply] using! abs_inertia_smul τ (v.symm b)
  simpa [f] using! log.map (f := f.toRingHom) isometry.continuous

variable {G : Subgroup v.inertia} [G.FiniteIndex]

/-- **Tate's theorem.** Let `a` be a character of inertia with values in `ℤ_pˣ`. If a subgroup of
finite index acts on some `x ≠ 0` through `a`, then `a` has finite image. -/
theorem finiteIndex_ker_of_smul_eq_mul {a : v.inertia →* ℤ_[p]ˣ} (ne : x ≠ 0)
    (eigen : ∀ τ ∈ G, τ • x = v.ofPadic (a τ).1 * x) : a.ker.FiniteIndex := by
  -- The number `u = z x` is near `1` for some algebraic `z`, so it has a logarithm `y`.
  obtain ⟨z, hz, close : v.abs (x⁻¹ - z) < 1 / p / v.abs x⟩ :=
    v.exists_isIntegral_abs_sub_lt x⁻¹ (div_pos (one_div_prime_pos (p := p)) (v.abs.pos ne))
  let u := z * x
  have near : v.abs (u - 1) < 1 / p := by
    rwa [lt_div_iff₀ (v.abs.pos ne), ← map_mul, sub_mul, inv_mul_cancel₀ ne, v.abs.map_sub] at close
  obtain ⟨y, log⟩ : ∃ y, HasPadicLog p (v u) (v y) := v.surjective.exists.1 <|
    exists_hasPadicLog_of_pow one_pos (by simpa [abs_apply] using near)
  -- The `τ` in `G` that fix `z` form a group `J`, which acts on `u` through `a`.
  have := (finite_orbit_iff (G := v.inertia)).1 (hz.isAlgebraic.finite_orbit _)
  let J := G ⊓ stabilizer v.inertia z
  replace eigen (τ : J) : τ.1 • u = v.ofPadic (a τ).1 * u := by
    obtain ⟨τ, mem, fixes : τ • z = z⟩ := τ
    rw [smul_mul', eigen τ mem, fixes, mul_left_comm]
  -- The number `(a τ - 1) u = τ (u - 1) - (u - 1)` is small and `u` is a unit, so `a τ` is near
  -- `1`. Hence `a τ = exp (s τ)` for a small `s τ`.
  have unit : v.abs u = 1 := by
    simpa using abs_eq_of_abs_sub_lt (x := 1) (by grw [near, one_div_prime_lt_one, map_one])
  have congruent (τ : J) : ‖((a τ).1 : ℚ_[p]) - 1‖ < 1 / p :=
    calc _ = v.abs (τ.1 • (u - 1) - (u - 1)) := by
          simp [smul_sub, eigen, ← sub_one_mul, unit, ← abs_ofPadic (v := v)]
      _ < 1 / p := v.isPadic_abs.isNonarchimedean.abs_sub_lt (by rwa [abs_inertia_smul]) near
  choose s small exp_s using fun τ ↦ exists_exp_eq (congruent τ)
  -- The logarithm of `τ u = (a τ) u` is `s τ + y`. It is also `τ y`.
  have moves (τ : J) : τ • y - y = v.ofPadic (s τ) := by
    have product : HasPadicLog p (v (τ.1 • u)) (v (v.ofPadic (s τ) + y)) := by
      have scalar := (hasPadicLog_exp (small τ)).map (continuous_algebraMap _ ℂ_[p])
      simpa [eigen, exp_s, apply_ofPadic] using scalar.mul_of_commute log (.all ..)
    exact sub_eq_of_eq_add (v.injective ((hasPadicLog_smul log τ.1).unique product))
  -- So `s = 0`, and the kernel of `a` contains `J`.
  have integral (τ) : ‖s τ‖ ≤ 1 := by grw [small, one_div_prime_lt_one]
  have zero (τ) : s τ = 0 :=
    congrArg Subtype.val (eq_zero_of_smul_sub_eq (ℓ := fun τ ↦ ⟨_, integral τ⟩) moves τ)
  exact Subgroup.finiteIndex_of_le (H := J) fun τ mem ↦
    Units.ext <| Subtype.ext <| by simpa [zero] using (exp_s ⟨τ, mem⟩).symm

variable (v) in
/-- The `p`-adic cyclotomic character of inertia. -/
noncomputable abbrev cyclotomic : v.inertia →* ℤ_[p]ˣ :=
  (cyclotomicCharacter ℂ p).comp v.inertia.subtype

local notation "χ" => cyclotomic v

open IsLocalRing in
/-- The `p`-adic cyclotomic character has infinite image on inertia. -/
theorem not_finiteIndex_ker_cyclotomic : ¬(χ).ker.FiniteIndex := fun _ ↦ by
  -- Let the kernel have a finite index `e`. It fixes a primitive root of unity `ζ` of order
  -- `p ^ (e + 1)`, which is congruent to `1`. So `p` divides `(ζ - 1) ^ e`.
  let e := (χ).ker.index
  have prime : p.Prime := Fact.out
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ (p ^ (e + 1))
  have fixed : ζ ∈ FixedPoints.subfield (χ).ker ℂ := fun τ ↦ by
    have value : cyclotomicCharacter ℂ p τ = 1 := τ.2
    have := Fact.mk (one_lt_pow₀ prime.one_lt e.succ_ne_zero)
    simpa [value, ZMod.val_one] using! cyclotomicCharacter.spec p τ ζ hζ.pow_eq_one
  lift ζ to v.ring using (map_eq_one_of_pow_eq_one v.abs (NeZero.ne _) hζ.pow_eq_one).le
  rw [IsPrimitiveRoot.coe_submonoidClass_iff] at hζ
  have congruent : residue _ ζ = residue _ 1 :=
    iterateFrobenius_inj _ p (e + 1) (by simp [iterateFrobenius_def, ← map_pow, hζ.pow_eq_one])
  have lt : v.abs (ζ - 1) < 1 := residue_eq_residue_iff.1 congruent
  have small : ↑p ∣ (ζ - 1) ^ e :=
    dvd_iff_abs_le.2 (by simpa using abs_pow_index_le (sub_mem fixed (one_mem _)) lt)
  -- Then `p (ζ - 1)` divides `ζ ^ p ^ e - 1`. But this divides `p`.
  have power : p * (ζ - 1) ∣ ζ ^ p ^ e - 1 := by
    simpa using natCast_mul_dvd_add_one_pow_sub_one prime small
  have dvd : ζ ^ p ^ e - 1 ∣ p :=
    (hζ.pow (NeZero.pos _) (pow_succ p e)).sub_one_dvd_natCast prime.one_lt
  exact lt.not_ge (by simpa [prime.ne_zero] using dvd_iff_abs_le.1 (power.trans dvd))

/-- The nonzero powers of the cyclotomic character have infinite image on inertia. -/
theorem not_finiteIndex_ker_cyclotomic_zpow {n : ℤ} (ne : n ≠ 0) : ¬(χ ^ n).ker.FiniteIndex := by
  -- Otherwise a power `χ ^ N` is trivial. So the values of `χ` are roots of unity, finite in
  -- number.
  intro finite
  let N := (χ ^ n).ker.index * n.natAbs
  have : NeZero N := ⟨mul_ne_zero finite.index_ne_zero (by omega)⟩
  have roots : (χ).range ≤ rootsOfUnity N ℤ_[p] := Set.range_subset_iff.2 fun τ ↦ by
    simpa [N, pow_mul] using (χ ^ n).ker.pow_index_mem τ
  have : Finite (χ).range := .of_injective _ (Subgroup.inclusion_injective roots)
  exact not_finiteIndex_ker_cyclotomic (Subgroup.finiteIndex_ker χ)

/-- **The Tate twists `ℂ_p(n)`, `n ≠ 0`, have no invariants.** Let `χ` be the cyclotomic character,
and let `i ≠ j`. If `τ(x) χ(τ) ^ j = χ(τ) ^ i x` for all `τ` in a subgroup of finite index in
inertia, then `x = 0`. -/
theorem eq_zero_of_smul_mul_eq {i j : ℤ} (ne : i ≠ j)
    (eigen : ∀ τ ∈ G, τ • x * v.ofPadic (χ τ).1 ^ j = v.ofPadic (χ τ).1 ^ i * x) : x = 0 := by
  -- Otherwise `x` is an eigenvector for `χ ^ (i - j)`.
  by_contra nonzero
  refine not_finiteIndex_ker_cyclotomic_zpow (v := v) (sub_ne_zero.2 ne) <|
    finiteIndex_ker_of_smul_eq_mul (G := G) nonzero fun τ hτ ↦ ?_
  have cast : ((χ τ ^ (i - j)).1 : ℚ_[p]) = (χ τ).1 ^ (i - j) := 
    map_zpow (PadicInt.Coe.ringHom.toMonoidHom.comp (Units.coeHom _)) ..
  rw [MonoidHom.zpow_apply, cast]
  simpa [zpow_sub₀, div_mul_eq_mul_div, eq_div_iff, zpow_ne_zero] using eigen τ hτ

end PadicPlace
