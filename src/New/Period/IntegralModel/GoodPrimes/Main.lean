import Lib.ClassField.Generator
import Lib.Hermitian.IntegralModel.GaussPoint
import Lib.Hermitian.IntegralModel.Integrality
import Lib.Hermitian.SliceConjugation.Stable
import Lib.Hermitian.SpecialPoint.NormCocharacter
import Lib.Hermitian.SymmetricSpace.HodgeFrame
import Lib.LinearAlgebra.Small.Span
import New.Period.IntegralModel.Component
import New.Period.IntegralModel.Different
import New.Period.IntegralModel.GoodPrimes.AwayFromBoundary
import New.Period.IntegralModel.GoodPrimes.Fibre
import New.Shimura.CanonicalTower.Existence

/-!
# Large primes have good reduction, and are split if small numbers are `p`-adic

This file bounds the primes of bad reduction of a Shimura variety. Setting: `T` is a canonical tower
(the congruence covers of an arithmetic quotient, the *lowest model*) over a Hermitian datum `D` (a
Lie algebra `𝔤` over `ℤ` with a base point of its symmetric domain). The modular forms `θ_i` embed
the lowest model in projective space, and `Λ` is the valuation ring of the field of definition at a
`p`-adic place `v` of `ℂ`. The tower is assumed *small* (`IsSmall`): `𝔤` is quasi-split at every
prime, the data are bounded by a term `σ s` of a fast increasing sequence, and the lowest level `M`
is *deep*, a multiple of a large factorial. *Size* `g` means degree at most `g` and height about
`2 ^ g` at most; *small* means of size `σ (s + c)`, and *large* above `σ (s + c)`, for explicit
constants `c`.

Every large `p` is *good* (`IsSmall.goodReduction`): the model over `Λ` is smooth off the boundary
with integral special fibre, the levels `l ^ j` are unramified for the primes `l` for which `M` is
deep enough (`IsSmall.hasInertiaIn_ker`), and Hecke maps keep points off the boundary; each property
comes from small equations, which reduce well. Without a bound on `p` this is known, by spreading
out and the theory of integral canonical models. If `ℤ_p` contains the small numbers, `p` is *split*
(`IsSmall.exists_splitPrime`; `SplitPrime` does not record the torus): `𝔤` and a maximal torus
fixing the base point split over `ℤ_p`, and norms of a generator of a prime over `p` give rational
points of the torus of every valuation at `p`, close to `1` elsewhere. This serves
`Display.DeRhamPrime`. Read `Small`, `Smooth`, `Fibre`, `AwayFromBoundary`, then this file.

Reference: Bakker, Shankar, Tsimerman, Integral canonical models of exceptional Shimura varieties,
2024, Thm 1.3, Lemma 5.1; Madapusi, Youcis 2026, Thm D, Rem 1.1.8 (no control on p); Klevdal,
Patrikis 2023, Thm 1.3(1).
-/

open Matrix NumberField Size

namespace HermitianDatum.FrameAtPoint

variable {n : ℕ} {D : HermitianDatum n} (F : D.FrameAtPoint)

/-- The *minuscule Chevalley lattice* of a frame `F` at the base point (a complex isomorphism of `𝔤`
with a split Lie algebra that takes a maximal torus through the base point to the standard one): its
Chevalley lattice with the minuscule cocharacter `μ` given by the Hodge cocharacter of the base
point. It is the target of the splitting of `𝔤 ⊗ ℤ_p` at a split prime. -/
@[instance_reducible]
noncomputable def minusculeChevalleyLattice : MinusculeChevalleyLattice n D.dim :=
  minusculeChevalleyLatticeOfFrame F.toFrame Submodule.isIdeal_top F.coweight_eq

/-- Let a matrix be diagonal in the frame, and let its entries have the absolute values of those of
`μ(p)` at the place `v`. Its factor of automorphy at the base point is its determinant on `𝔭⁺`,
which the roots of degree one span. So this factor has the absolute value of `p ^ dim`. -/
theorem valuation_automorphyFactor {p : ℕ} [Fact p.Prime] {v : PadicPlace p} {c : Fin n → ℂ}
    (size : ∀ i, v.abs (c i) = v.abs p ^ F.H.degree F.μ i) :
    v.ring.valuation (D.automorphyFactor (conjDiagonal F.P c) D.base) =
      v.ring.valuation (p : ℂ) ^ D.dim := by
  -- The columns of `B` are the root vectors of degree one. They are a basis of `𝔭⁺`, of
  -- eigenvectors.
  let r := F.minusculeChevalleyLattice.opposite.tangentRoot
  let B := F.P.1.submatrix id r
  have degree (a) : F.H.degree F.μ (r a) = 1 :=
    F.minusculeChevalleyLattice.degree_opposite_tangentRoot a
  have mem (a) : B.col a ∈ D.pPlus D.base := by
    simpa [mem_pPlus, ← F.coweight_eq, degree] using! F.coweight_lie_col F.μ (r a)
  have free : LinearIndependent ℂ B.col := (mulVec_injective_iff.1 F.injective).comp r r.injective
  have frame : D.frameBundle.IsFrame D.base B := by
    refine ⟨base_mem_domain, ad_mul_eq_smul_iff.2 fun v ↦ ?_, ?_⟩
    · simpa [mulVec_eq_sum] using! sum_mem fun a _ ↦ (D.pPlus _).smul_mem (v a) (mem a)
    · simpa using! LinearIndependent.rank_matrix (M := Bᵀ) free
  have acts : conjDiagonal F.P c * B = B * diagonal (c ∘ r) := Matrix.ext fun i a ↦ by
    simpa [B, mul_comm] using! congr($(conjDiagonal_mulVec_col F.P c (r a)) i)
  -- So the factor is the product of `dim` eigenvalues, each with the absolute value of `p`.
  have entry (a) : v.ring.valuation (c (r a)) = v.ring.valuation (p : ℂ) :=
    v.ring_valuation_eq_iff.2 (by simp [size, degree])
  rw [automorphyFactor_eq_det frame acts, det_diagonal]
  simp [entry]

/-- **Rational points of the torus with given valuations.** Let the scale `σ` grow so fast that
each term may serve as an exponent at the next level (`hσ`). Let the matrix `F.P` of the
Chevalley basis and its inverse have entries of size `σ (s + 290)`, let `0 < m ≤ σ (s + 2410)`, and
let `ℤ_p` contain all numbers of size `σ (s + 10 ^ 9)`. For each cocharacter `ν` some rational `N`
fixes the base point and is diagonal in the basis, with entries of the absolute values of those of
`ν(p)` at `v`, and is one modulo `m` at all primes `q ≠ p`. -/
theorem SizeLE.exists_eq_conjDiagonal_of_splits {F : D.FrameAtPoint} {σ : GrowthScale} {s p m : ℕ}
    [Fact p.Prime] {v : PadicPlace p} (size : F.SizeLE (σ (s + 290))) (hσ : σ.Absorbs id)
    (split : v.SplitsSmallPolynomials (σ (s + 10 ^ 9))) (pos : 0 < m) (le : m ≤ σ (s + 2410))
    (ν : Fin F.H.rank → ℤ) :
    ∃ (N : D.rationalGroup) (c : Fin n → ℂ), N.1 • D.base = D.base ∧
      N.1.1.map (↑) = conjDiagonal F.P c ∧ (∀ i, v.abs (c i) = v.abs p ^ F.H.degree ν i) ∧
      ∀ (q) [Fact q.Prime], q ≠ p →
        (padicAbs q).matrixNorm (N.1.1.map (↑) - 1) ≤ ‖(m : ℚ_[q])‖ := by
  -- The frame is defined over a small field `L`, and `d` clears its denominators. Take a generator
  -- `π ≡ 1` modulo `m d ^ 2` of the prime of `L` below `v`, and let `N` be the norm of `ν(π)`.
  let d := (σ (s + 300)).factorial
  obtain ⟨L, small : L.IsSmallNumberField σ (s + 310),
      roots_subset : smallPolyRoots (σ (s + 290)) ∅ ⊆ (L : Set ℂ)⟩ :=
    IntermediateField.exists_isSmallNumberField_smallPolyRoots_subset hσ (s + 290)
  have := small.numberField
  have modulus_le : m * d ^ 2 ≤ σ (s + 3000) := by
    unfold d
    small [hσ]
  obtain ⟨π, hπ⟩ : ∃ π : Lˣ, IsPrimeGeneratorOneMod v (m * d ^ 2) π :=
    exists_isPrimeGeneratorOneMod hσ (hm := modulus_le) (pos := by positivity)
      (hE := small.mono (by omega)) (split := split.mono (by omega))
  exact size.exists_eq_conjDiagonal_abs_eq (hπ := hπ) (large := by small)
    (mem := fun i j ↦ roots_subset (size.frame i j)) ν

end HermitianDatum.FrameAtPoint

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {σ : GrowthScale}
  {s t : ℕ} {p : ℕ} [Fact p.Prime] {v : PadicPlace p}

namespace IsSmall

variable (hT : T.IsSmall σ s)
include hT

/-! ### Good primes -/

section

variable (large : σ (s + 10 ^ 6) < p)
include large

open FiniteAdele in
/-- **A large prime `p` does not ramify in the levels `l ^ j`.** Let `σ s` bound the level `M` and
the equations of the tower (`IsSmall`), and let `v` be a place over a prime `p > σ (s + 10 ^ 6)`, a
round bound for the denominators in the proof. Let `3 q² ∣ M`, and let `q` detect the prime `l`
(`DetectsLevel`): for each `L` and each prime `r`, an automorphism of `𝔤 ⊗ ℚ_r` is `1` modulo `L l`
if its commutators with the Hecke maps at `r` of denominator `q` are `1` modulo `L`. Then inertia at
a point over `v` that reduces off the boundary has `l`-adic component `1`. -/
theorem hasInertiaIn_ker {l q : ℕ} [Fact l.Prime] (detects : D.DetectsLevel l q)
    (deep : q ^ 2 * 3 ∣ T.M.val) : T.HasInertiaIn v (Symmetry.component l).ker := by
  intro Ω _ O ξ h
  -- The translates of denominator `q` are integral away from a factorial `N`, which is a unit at
  -- `p`.
  have q_le : q ≤ σ s := by nlinarith [Nat.le_of_dvd T.M.pos deep, hT.level_le]
  have good := hT.hasIntegralTranslates detects.1 q_le
  set N := (σ (s + 3200)).factorial
  have unit : O.valuation N = 1 :=
    (O.valuation.map_natCast_eq_one_iff Fact.out h.valuation_prime_lt_one).2
      ((Fact.out : p.Prime).dvd_factorial.not.2 ((σ.mono (by omega)).trans_lt large).not_ge)
  -- An iterated Hecke translate `G` is integral over `ℤ[θ]`, so inertia fixes its residue.
  refine fun τ κ inertial deck marking ↦
    eq_one_of_forall_mem_padicCongruenceSubgroup (M := T.M) fun j ↦ ?_
  have keeps {k G} (hG : IsIteratedHeckeTranslate q N k G) :
      O.valuation (ξ (κ • G) - ξ G) < ξ.norm O ^ 2 ^ k :=
    marking.valuation_smul_sub_lt inertial deck hG.isHomogeneous
      (ξ.valuation_le_norm_pow O (good.integrallyDominates_of_isIteratedHeckeTranslate hG))
  -- Congruent translates are equal, so `κ` fixes them. They detect the level `M l ^ j`.
  have fixes {k F} (hF : IsIteratedHeckeTranslate q N k F) : κ • F = F :=
    good.smul_eq_self_of_valuation_sub_lt unit deep hF deck h.isIntegral fun _ _ ↦ keeps
  have level : κ ∈ T.congruenceGroup (T.M * l ^ j) :=
    mem_congruenceGroup_of_smul_eq detects good.pos fun _ _ ↦ fixes
  exact mem_congruenceSubgroup_iff_localPart.1 level l

/-- **At a large prime the translates of integral points are integral.** Let `σ s` bound the data of
a tower of deep level (`IsSmall`), and let `σ (s + 10 ^ 6) < p`. If a point `ξ` over the place `v`
reduces off the boundary, so does its translate by each symmetry. -/
theorem isIntegral_translate {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {ξ : T.Point Ω}
    (h : ξ.IsIntegralOver v O) (ψ : T.Symmetry) : (ξ.translate ψ).IsIntegral O := by
  -- Inertia is trivial at the primes up to `σ (t + 450)`, and symmetries whose denominator is its
  -- factorial move points away from the boundary.
  obtain ⟨t, le : t + 15000 ≤ s, hD, weight, level⟩ := hT.exists_factorial_dvd
  have q_le : (σ (t + 450)).factorial ≤ σ s :=
    (show _ ≤ σ (t + 460) by small [hT.absorbs.id_of_ack]).trans (σ.mono (by omega))
  have unramified (l) [prime : Fact l.Prime] (dvd : l ∣ (σ (t + 450)).factorial) :
      T.HasInertiaIn v (Symmetry.component l).ker :=
    have ⟨_, detects, deep⟩ :=
      hT.exists_detectsLevel_dvd hD level ⟨prime.out.pos, prime.out.dvd_factorial.1 dvd⟩
    hT.hasInertiaIn_ker large detects deep
  exact h.isIntegral_translate (σ (t + 450)).factorial_pos unramified
    (fun lt ↦ hT.exists_hasDenominator_div_lt hD.sizeLE weight q_le large lt) ψ

/-- **At a deep level all primes above an explicit bound have good reduction.** Let `𝔤` be
quasi-split, let the lowest level be a multiple of a large factorial, and let `σ s` bound this level
and the equations of the tower (`IsSmall`). If `σ (s + 10 ^ 6) < p`, the tower has good reduction at
each place `v` over `p` (`GoodReduction`). -/
theorem goodReduction (v : PadicPlace p) : T.GoodReduction v where
  unramified := hT.adjoin_le_inertiaField large
  not_dvd_level := Nat.not_dvd_of_pos_of_lt T.M.pos
    (hT.level_le.trans_lt ((σ.mono le_self_add).trans_lt large))
  etale J := hT.isEtaleCoordinates J large
  isGaussPlace := hT.isGaussPlace large
  not_isUnit := hT.not_isUnit large
  isIntegral_translate _ _ _ _ := hT.isIntegral_translate large

end

/-! ### Split primes -/

omit [T.IsCanonical] in
/-- **A splitting of `𝔤` over `ℂ` of small height is defined over `ℤ_p`.** Let `σ s` bound the data
of the tower (`IsSmall`). Let `F` (a
`HermitianDatum.FrameAtPoint`) identify `𝔤 ⊗ ℂ` by the matrix `F.P⁻¹` with the span of a Chevalley
lattice `H`. Size `g` means: a root of a nonzero integer polynomial of degree at most `g` and
`ℓ¹`-norm at most `2 ^ g`. Let `F.P` and `F.P⁻¹` have entries of size `σ (s + 290)`, and let `ℤ_p`,
embedded in `ℂ` by `v`, contain all numbers of size `σ (s + 10 ^ 9)`. Then `F.P⁻¹` has entries in
`ℤ_p` and is an isomorphism `e` of `𝔤 ⊗ ℤ_p` with `H ⊗ ℤ_p` (a `CongruenceTower.SplitFrame`). -/
theorem exists_congruenceTower_frameAtPoint {F : D.FrameAtPoint} (size : F.SizeLE (σ (s + 290)))
    (split : v.SplitsSmallPolynomials (σ (s + 10 ^ 9))) :
    ∃ e : T.SplitFrame v, e.toMinusculeChevalleyLattice = F.minusculeChevalleyLattice ∧
      e.splitIso.rationalize.map v.ofPadic = F.P⁻¹ := by
  -- The entries of the frame and of its inverse are small, hence come from matrices over `ℤ_p`.
  set ι := v.ofPadic.comp (algebraMap ℤ_[p] ℚ_[p])
  have injective : Function.Injective ι := v.ofPadic.injective.comp Subtype.val_injective
  have integral : F.P⁻¹ ∈ ι.range.generalLinear (Fin n) :=
    ⟨fun i j ↦ v.mem_padicInt_iff.1 (split.mono (by omega) (size.frame_inv i j)),
      fun i j ↦ v.mem_padicInt_iff.1 (split.mono (by omega) (size.frame i j))⟩
  obtain ⟨A, A_eq⟩ := (Subring.mem_generalLinear_range_iff injective).1 integral
  have isHom : D.IsHom F.H.toLieLattice F.P⁻¹.1 := F.isHom.of_mul_eq_one F.P.mul_inv
  have value : F.P⁻¹.1 *ᵥ hodgeCocharacter D.base = F.H.coweight ℂ F.μ :=
    F.P.inv_mulVec_eq_iff.2 F.coweight_eq
  rw [← A_eq] at isHom value
  exact ⟨{
    toMinusculeChevalleyLattice := F.minusculeChevalleyLattice, splitIso := A
    isLargeCharacteristic :=
      ChevalleyLattice.isLargeCharacteristic_of_lt _
        ((F.H.characteristicBound_le_of_le_dim hT.isSmall_baseModel.discrLE.dim_le).trans_lt
          (split.lt_prime (by omega)))
    isHom := (LieLattice.isHom_map_iff ι injective).1 isHom
    mulVec_hodgeCocharacter := value
    ζ_mem := v.padicInt_le_range (split.mono (by omega) hT.ζ_mem_smallPolyRoots) },
    rfl, A_eq⟩

/-- **If `ℤ_p` contains all small algebraic numbers, `p` is a split prime of good reduction.** Let
`𝔤` be quasi-split at every prime, let `σ s` bound the data of a tower of deep level (`IsSmall`),
and let `ℤ_p` contain all numbers of size `σ (s + 10 ^ 9)`, a round bound for all sizes in the
proof. Then the variety has good reduction at `v`, and `v` carries the data of a `SplitPrime`. In
the proof `𝔤` and a rational maximal torus that fixes the base point split over `ℤ_p`, for each
cocharacter `ν` some rational point of the torus is `ν(p)` times a unit at `p` and close to one at
all other primes, and the test maps are the Hecke maps of small denominator. The structure does not
record the torus. -/
theorem exists_splitPrime (split : v.SplitsSmallPolynomials (σ (s + 10 ^ 9))) :
    ∃ _ : T.GoodReduction v, Nonempty (T.SplitPrime v) := by
  -- Take the good reduction `r`, a small frame `F` over `ℂ` and the frame `e` over `ℤ_p` that it
  -- gives. The test maps are the Hecke maps of denominator at most `B`. The number `d = B!` clears
  -- their denominators.
  have hσ : σ.Absorbs id := hT.absorbs.id_of_ack
  obtain ⟨F, size⟩ : ∃ F : D.FrameAtPoint, F.SizeLE (σ (s + 290)) :=
    hT.isSmallWithSpecialBasePoint.exists_frameAtPoint hσ
  have r := hT.goodReduction (split.lt_prime (by omega)) v
  obtain ⟨⟨_, A, large, isHom, value, ζ_mem⟩, rfl, E_eq⟩ :=
    hT.exists_congruenceTower_frameAtPoint size split
  let e : T.SplitFrame v := ⟨F.minusculeChevalleyLattice, A, large, isHom, value, ζ_mem⟩
  let B := σ (s + 2400)
  let d := B.factorial
  -- Let `γ ν` be the Hecke map of the rational point `N ν` of the torus that is `ν(p)` times a unit
  -- at `p` and one modulo `M d ^ 2` at the other primes.
  have modulus_le : T.M * (σ (s + 2400)).factorial ^ 2 ≤ σ (s + 2410) := by
    small [hT.level_le, hσ]
  choose N c fixes diagonal abs_eq near using
    size.exists_eq_conjDiagonal_of_splits hσ split (by positivity) modulus_le
  let γ (ν : Fin F.H.rank → ℤ) : T.Symmetry := Symmetry.hecke T (N ν)
  have valuation (ν) : (e.cocharacterAtPrime p ν)⁻¹ * e.localComponent (γ ν) ∈
      e.padicIntegralLevi p :=
    e.inv_mul_localComponent_hecke_mem E_eq (diagonal ν) (abs_eq ν)
  have jacobian : v.ring.valuation (D.automorphyFactor ((N e.μ).1.1.map (↑)) D.base) =
      v.ring.valuation p ^ D.dim := by
    rw [← F.valuation_automorphyFactor (abs_eq _), ← diagonal]
    rfl
  -- Away from `p` it is one modulo `M d ^ 2`. So its conjugates by the test maps are one modulo
  -- `M`.
  have close (ν) {q : ℕ} [Fact q.Prime] (ne : q ≠ p) :
      Symmetry.component q (γ ν) ∈ padicCongruenceSubgroup q (T.M * d ^ 2) := by
    rw [Symmetry.component_mem_padicCongruenceSubgroup_iff, Symmetry.component_hecke]
    exact near ν q ne
  have conj_mem (ν) (g : D.rationalGroup) (small : g.1 ∈ D.autDenLE B) :
      (Symmetry.hecke T g)⁻¹ * γ ν * .hecke T g ∈ T.integralAwayGroup p := by
    refine mem_integralAwayGroup_iff.2 fun q _ ne ↦ ?_
    have hg : D.IsHecke d g.1 := isHecke_factorial small
    simpa [integralGroup] using conj_mem_padicCongruenceSubgroup_of_mul_sq
      (g := Symmetry.component q (.hecke T g)⁻¹) hg.pos (hg.hasDenominator.inv q) (close ν ne)
  -- The forms to be tested have degree at most `σ (s + 400)`. So the translates of the base point
  -- by the Hecke maps of denominator at most `B = σ (s + 400 + 2000)` detect them modulo `p`.
  have degree :
      D.dim * (σ (s + 300) * (n * (2 * (D.dim * T.weight) + 1) + 2)) ≤ σ (s + 400) := by
    small [hT.isSmall_baseModel.weight_le,
      D.dim_le_rank.trans hT.isSmallWithSpecialBasePoint.sizeLE.dim_le,
      hT.isSmallWithSpecialBasePoint.sizeLE.dim_le]
  exact ⟨r, ⟨{
    toSplitFrame := e
    testMaps := Symmetry.hecke T '' {g | g.1 ∈ D.autDenLE B}
    one_mem_test := ⟨1, one_mem_autDenLE (σ.one_le _), map_one _⟩
    mem_integralGroup_of_mem_test := Set.forall_mem_image.2 fun g small ↦
      r.hecke_mem_integralGroup (split.lt_prime (by omega)) small
    -- The ratios of the coordinates of the test points are small, so lie in `ℤ_p`.
    hasRatiosIn := Set.forall_mem_image.2 fun g small i j ↦
      split.mono (by omega) (hT.hasRatiosIn_smallPolyRoots le_self_add small i j)
    -- With this constant, `degree` bounds the degree of the forms to be tested.
    hilbertBound := σ (s + 300)
    not_linearIndependent := hT.not_linearIndependent
    valuation_lt_of_forall_test chart le vanishes :=
      (hT.mono le_self_add).valuation_lt_of_forall_hecke (split.lt_prime (by omega))
        chart (le.trans degree) (Set.forall_mem_image.1 vanishes)
    torusHecke := γ
    inv_mul_localComponent_mem := valuation
    conj_mem ν := Set.forall_mem_image.2 (conj_mem ν)
    exists_basePoint_smul_eq := ⟨_, by rw [pow_mul, ← jacobian, ← map_pow],
      fun _ _ ↦ Point.evalForm_hecke_smul_of_fixed _ (y := D.basePoint) (fixes e.μ)⟩ }⟩⟩

end IsSmall

end HermitianDatum.CongruenceTower
