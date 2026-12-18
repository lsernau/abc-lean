import New.Corollaries.Serre.Hyperplanes
import New.Corollaries.Serre.Conjugates

/-!
# Congruent isogenies of degree one beside a small isogeny

This file is a step of the discriminant bound for Serre uniformity (`RootDiscriminant`). It treats
one case of `IsCongruentIsogeny`, which is defined in `Conjugates`: degree one, from a conjugate
that also has a small isogeny to `P`. Let `P` be a point of small image at `p` (`SmallImagePoint`),
`M` its bad modulus, and `O` a valuation ring of `ℂ` in which `M` is a unit. A point of the modular
curve `Y(M)` is a pair of a matrix modulo `M` and a point `τ ∈ ℍ`; a bare `τ` has the matrix `1`,
and `≡` means equal reduction at `O`. Isogenies are integer matrices, and `adj` gives the dual. Let
`Q` be a conjugate of `P` (`j Q` is conjugate to `j P`), and `Z` the cyclic isogeny from `Q` to `P`,
of degree prime to `p` and at most `p ^ 2`. Let `X ∈ SL₂(ℤ)` and `R = X Q`: the curve of `Q` with
another level structure, such that `R` is a Galois conjugate of `P` on `Y(M)`, `R ≡ P` and
`λ R ≠ λ P` (`IsCongruentIsogeny`).

The auxiliary function that vanishes at the `R` must not vanish deeply at `P = Z Q`, so the
`X mod p` have to be put into spaces of matrices that do not contain `Z`. The isogeny `Y = X adj Z`
closes the triangle, from `P` to `R`. Modulo `p` its dual is `B Y`, for a matrix `B` of order
dividing twelve without the eigenvalue `1` (`IsCongruentIsogeny.hasTwistedDual`); the picture is
that `Y` reduces to an endomorphism of the reduced curve, and `B` to an automorphism. The identity
says that `B X` is the reflection of `X` in the axis `Z`, for the pairing `detPairing`. If `X` and
`Z` carry one of Dickson's lines into the same line (`CarriesLine`), then `B` has an eigenvalue `ζ`
on it. A given `ζ` is a linear condition on `X`, which fails for `Z`, as the reflection fixes `Z`.
So the `X` lie in at most `12` spaces that miss `Z` (`exists_subspaces_notMem`).
-/

open UpperHalfPlane Matrix Modular Real
open scoped Matrix.Module MatrixGroups LinearAlgebra.Projectivization

namespace Serre

/-! ### Spaces that miss the cyclic isogeny -/

/-- The matrix `Y` modulo `p` has a *twisted dual*: `adj Y = B Y` for some `B` of order dividing
twelve without the eigenvalue `1`. The picture is an endomorphism `Y` of an elliptic curve whose
dual differs from it by an automorphism `B ≠ 1`. For example, `B = -1` serves if `tr Y = 0` and `p`
is an odd prime. -/
def HasTwistedDual {p : ℕ} (Y : MatMod p) : Prop :=
  ∃ B : MatMod p, B ^ 12 = 1 ∧ (B - 1).det ≠ 0 ∧ B * Y = Y.adjugate

open Finset in
/-- **Few spaces that miss a given matrix.** Let the matrices of the space `W` all carry one line
into one line `ℓ` (`CarriesLine`), and let `W` contain the invertible matrix `Z`. Consider the
invertible `X ∈ W` such that `Y = X adj Z` has `adj Y = B Y`, for some `B` of order dividing twelve
without the eigenvalue `1` (`HasTwistedDual`). They lie in at most `12` spaces of the same kind,
none of which contains `Z`. For `B` keeps `ℓ`, and there is one space for each eigenvalue of `B` on
`ℓ`. -/
theorem exists_subspaces_notMem {p : ℕ} [Fact p.Prime] {Z : MatMod p}
    {W : Submodule (ZMod p) (MatMod p)} (carries : CarriesLine W) (Z_mem : Z ∈ W)
    (invertible : Z.det ≠ 0) :
    ∃ T : Finset (Submodule (ZMod p) (MatMod p)), #T ≤ 12 ∧ (∀ V ∈ T, CarriesLine V ∧ Z ∉ V) ∧
      ∀ X ∈ W, X.det ≠ 0 → HasTwistedDual (X * Z.adjugate) → ∃ V ∈ T, X ∈ V := by
  -- Let `W` carry the line of `v` into `ℓ`, and let `ρ(X) = ⟨X, Z⟩ Z / det Z - X` be the reflection
  -- in the axis `Z`, for the pairing `⟨X, Z⟩ = tr Y`. For each twelfth root of unity `ζ ≠ 1` take
  -- the space of the `X` with `ρ(X) v = ζ X v`. It misses `Z`, which `ρ` fixes.
  classical
  obtain ⟨k, _, _, x, ℓ, carries⟩ := carries
  let v := x.rep
  let ρ := (Z.det⁻¹ • detPairing Z).smulRight Z - .id
  let roots := (Polynomial.nthRoots 12 (1 : k)).toFinset.erase 1
  let V (ζ : k) := W ⊓ (ρ.smulRight v).eqLocus (ζ • LinearMap.id.smulRight v)
  have mem_V {ζ X} : X ∈ V ζ ↔ X ∈ W ∧ ρ X • v = ζ • X • v := .rfl
  have notMem (ζ) (hζ : ζ ∈ roots) : Z ∉ V ζ := fun mem ↦ by
    have fixed : ρ Z = Z := by simp [ρ, detPairing_apply, mul_adjugate, invertible, two_smul]
    have ne_zero : Z • v ≠ 0 := smul_ne_zero_of_det_ne_zero invertible x.rep_ne_zero
    exact ne_of_mem_erase hζ (smul_left_injective _ ne_zero (by simp [← (mem_V.1 mem).2, fixed]))
  have few : #(roots.image V) ≤ 12 := by
    grw [card_image_le, card_erase_le, Multiset.toFinset_card_le, Polynomial.card_nthRoots]
  have carries_V (ζ) : CarriesLine (V ζ) :=
    ⟨k, _, inferInstance, x, ℓ, fun X mem ↦ carries X (mem_V.1 mem).1⟩
  refine ⟨_, few, forall_mem_image.2 fun ζ hζ ↦ ⟨carries_V ζ, notMem ζ hζ⟩,
    fun X mem det_ne ⟨B, order, regular, dual⟩ ↦ ?_⟩
  -- Multiply `B Y = adj Y = tr Y - Y` on the right by `Z / det Z`.
  have reflects : B * X = ρ X := by
    simpa [ρ, detPairing_apply, adjugate_fin_two_eq_trace_smul_sub (X * _), sub_mul, mul_assoc,
      adjugate_mul, smul_sub, smul_smul, invertible] using congr(Z.det⁻¹ • ($dual * Z))
  -- Both `X` and `B X = ρ X` carry `v` into `ℓ`. So `X v` is an eigenvector of `B`.
  have ne_zero : X • v ≠ 0 := smul_ne_zero_of_det_ne_zero det_ne x.rep_ne_zero
  have line : ℓ.submodule = k ∙ X • v :=
    eq_span_singleton_of_mem_of_finrank_eq_one ℓ.finrank_submodule (carries _ mem) ne_zero
  obtain ⟨ζ, eigen⟩ : ∃ ζ : k, ζ • X • v = B • X • v := by
    have reflected : ρ X ∈ W := sub_mem (Submodule.smul_mem _ _ Z_mem) mem
    rw [← Submodule.mem_span_singleton, ← line, ← mul_smul, reflects]
    exact carries _ reflected
  have eigenvector : (Module.toModuleEnd _ _ B).HasEigenvector ζ (X • v) :=
    ⟨Module.End.mem_eigenspace_iff.2 eigen.symm, ne_zero⟩
  have root : ζ ^ 12 = 1 := smul_left_injective _ ne_zero <| by
    simp only [← eigenvector.pow_apply, ← map_pow, order, map_one, one_smul, one_apply_eq_self]
  have ne_one : ζ ≠ 1 := fun one ↦
    smul_ne_zero_of_det_ne_zero regular ne_zero (by simp [sub_smul, ← eigen, one])
  exact ⟨V ζ, mem_image_of_mem _ (by simp [roots, ne_one, root]),
    mem_V.2 ⟨mem, by rw [← reflects, mul_smul, eigen]⟩⟩

/-! ### Self-dual isogenies -/

/-- Let `Y` be a cyclic isogeny of degree `m` from `P` to `R` (no `l > 1` divides all its entries)
that is congruent to its adjugate modulo a multiple `N` of `4 m`. Then `λ(P) = λ(R)`, as `Y` lies in
`Γ(2)`. -/
theorem _root_.Modular.IsIsogeny.modularLambda_eq {Y : MatInt} {P R : ℍ} {m N : ℕ}
    (hY : IsIsogeny Y P R) (det_eq : Y.det = m) (cyclic : ∀ l > 1, reduce l Y ≠ 0) (dvd : 4 * m ∣ N)
    (self_dual : reduce N Y = reduce N Y.adjugate) : modularLambda P = modularLambda R := by
  -- Modulo any `l` with `2 l ∣ N` the matrix `Y` is a scalar, whose square is the degree.
  obtain ⟨C, hC⟩ : ∃ C, Y - Y.adjugate = (N : ℤ) • C :=
    reduce_eq_zero_iff.1 (by simp [self_dual])
  have scalar {l : ℕ} (l_dvd : 2 * l ∣ N) : ∃ a : ZMod l, reduce l Y = a • 1 ∧ a ^ 2 = m := by
    obtain ⟨k, rfl⟩ := l_dvd
    have entries : Y 0 0 = Y 1 1 + 2 * l * k * C 0 0 ∧ Y 0 1 = l * k * C 0 1 ∧
        Y 1 0 = l * k * C 1 0 := by
      simp [← Matrix.ext_iff, adjugate_fin_two, -zsmul_eq_mul] at hC
      grind
    have eq : reduce l Y = (Y 1 1 : ZMod l) • 1 := by simp [← Matrix.ext_iff, entries]
    exact ⟨_, eq, by simpa [eq, det_eq] using det_reduce (N := l) Y⟩
  -- Modulo a prime factor of `m` this scalar would be zero.
  obtain rfl : m = 1 := Nat.eq_one_iff_not_exists_prime_dvd.2 fun l hl l_dvd ↦ by
    have := Fact.mk hl
    obtain ⟨a, eq, square⟩ := scalar ((mul_dvd_mul (by norm_num) l_dvd).trans dvd)
    obtain rfl : a = 0 := by simpa [(ZMod.natCast_eq_zero_iff m l).2 l_dvd] using square
    exact cyclic l hl.one_lt (by simp [eq])
  -- Modulo `2` it is `a = a ^ 2 = 1`.
  have congruent : reduce 2 Y = 1 := by
    obtain ⟨a, eq, square⟩ := scalar (l := 2) dvd
    rw [eq, ← ZMod.pow_card a, square, Nat.cast_one, one_smul]
  exact modularLambda_eq_iff.2
    ⟨⟨Y, det_eq⟩, mem_Gamma_iff_reduce.2 congruent, isIsogeny_coe_iff.1 hY⟩

/-! ### Automorphisms of the reduced curve

The argument in steps, for the cyclic isogeny `Y = X adj Z`, of degree prime to `p`, from `P` to a
conjugate `R = σ P ≡ P` on `Y(M)`. The matrix `Y` also serves as a level structure.
* As `det Y` divides `M`, each `τ ↦ f Y (Y τ)` is a modular function over `ℤ` of level `M` with `f`.
  So `σ` carries `j R = j(Y P)` to `j T`, for the point `T = Y R` of `ℍ`.
* The isogeny `Y ^ 2` joins the central point `P` to its conjugate `T` in square degree. So
  `B T = P` for some `B ∈ SL₂(ℤ)`, and `B Y = adj Y` up to the choice of the sign of `B`.
* On `Y(M)` we have `(B Y, P) = (Y, T) ≡ (Y, R) ≡ (Y, P)`. So `B` is an automorphism of the reduced
  curve, and `B ^ 12 ≡ 1` modulo `p`.
* If `B` has the eigenvalue `1`, it fixes a point of order `p`, so acts trivially
  (`levelStructure_rigidity`). Then `Y ≡ adj Y` modulo `M`, which forces `Y ∈ Γ(2)` and
  `λ R = λ P`. -/

namespace SmallImagePoint

variable {p : ℕ} [Fact p.Prime] {S : SmallImagePoint p} {O : ValuationSubring ℂ} {Y : MatInt}

/-- Let `σ` carry the point `P` of `Y(M)`, for the bad modulus `M`, to a point `R` with the same
reduction at `O`, and let `Y` be an isogeny from `P` to `R` whose degree divides `M`. Then the dual
isogeny is `B Y` with `B ∈ SL₂(ℤ)`, and `B` is an automorphism of the reduced curve: at `P` the
level structures `B Y` and `Y` have the same reduction. -/
theorem exists_mul_eq_adjugate {σ R} (hσ : IsGaloisMatrix σ S.P R (1 : MatMod S.badModulus))
    (congruent : IsCongruent O S.badModulus (1, R) (1, S.P)) (hY : IsIsogeny Y S.P R) {m : ℕ}
    (det_eq : Y.det = m) (dvd : m ∣ S.badModulus) : ∃ B : SL(2, ℤ), B * Y = Y.adjugate ∧
      IsCongruent O S.badModulus (reduce _ B * reduce _ Y, S.P) (reduce _ Y, S.P) := by
  -- The function `j (Y τ)` is defined over `ℤ`, so `σ` carries `j R` to `j T` for `T = Y R`. The
  -- isogeny `Y ^ 2` leads from the central point `P` to its conjugate `T`. Hence `P = B T`.
  let T := moebiusAct Y R
  have hT : IsIsogeny Y R T := ⟨hY.1, rfl⟩
  have conjugate : σ.trans σ (jInvariant S.P) = jInvariant T := by
    obtain ⟨F, hF, F_eq⟩ := exists_apply_eq_moebiusAct jFunction_mem_arithmeticForms det_eq dvd
    simpa only [F_eq, hY.2, coe_jFunction, ← hσ.map_jInvariant] using! hσ F hF
  have square : IsIsogenousInDegree (Y.det ^ 2) (jInvariant S.P) (σ.trans σ (jInvariant S.P)) := by
    simpa [↓conjugate, sq] using (hT.mul hY).isIsogenousInDegree
  obtain ⟨B, smul_eq, dual⟩ : ∃ B : SL(2, ℤ), B • T = S.P ∧ B * Y = Y.adjugate := by
    obtain ⟨B, smul_eq⟩ : ∃ B : SL(2, ℤ), B • T = S.P :=
      jInvariant_eq_iff.1 (conjugate.symm.trans (S.isCentral square))
    have back : IsIsogeny (B * Y) R S.P := (isIsogeny_coe_iff.2 smul_eq).mul hT
    obtain dual | dual : B * Y = Y.adjugate ∨ B * Y = -Y.adjugate :=
      (S.nonCM.of_isIsogeny hY).eq_or_eq_neg hY.adjugate back (by simp [det_adjugate])
    · exact ⟨B, smul_eq, dual⟩
    · exact ⟨-B, by simpa, by simp [dual]⟩
  -- The functions `f Y (Y τ)` and `f Y τ` are defined over `ℤ`, so `(Y, T) ≡ (Y, R) ≡ (Y, P)`.
  have first : IsCongruent O S.badModulus (reduce _ Y, T) (reduce _ Y, R) := fun f hf ↦ by
    obtain ⟨F, hF, F_eq⟩ := exists_apply_eq_moebiusAct hf det_eq dvd
    simpa only [F_eq, hY.2] using congruent F hF
  have second : IsCongruent O S.badModulus (reduce _ Y, R) (reduce _ Y, S.P) := fun f hf ↦ by
    simpa only [one_mul] using congruent _ (hf.comp_mul_right _)
  exact ⟨B, dual, by simpa only [smul_eq] using (first.trans second).smul B⟩

variable (unit : O.valuation S.badModulus = 1)
include unit

/-- **An automorphism with the eigenvalue `1` keeps the level structure.** Let the bad modulus `M`
be a unit of the valuation ring `O`. Let `B` act as an automorphism of the reduction of the curve
`P`: the points `(B Y, P)` and `(Y, P)` of `Y(M)` are congruent at `O`, where `p ∤ det Y`. If `B`
has the eigenvalue `1` modulo `p`, then `B Y ≡ Y` modulo `M`, since `B` fixes a point of order
`p ≥ 5`. -/
theorem reduce_mul_eq_of_det_sub_one_eq_zero {B : SL(2, ℤ)}
    (near : IsCongruent O S.badModulus (reduce _ B * reduce _ Y, S.P) (reduce _ Y, S.P))
    (invertible : IsUnit (reduce p Y)) (singular : (reduce p B - 1).det = 0) :
    reduce S.badModulus B * reduce _ Y = reduce _ Y := by
  -- It fixes a point `a` of order `p` and its double. They differ even up to sign, since `p ≥ 5`.
  obtain ⟨a, a_ne, fixed⟩ : ∃ a ≠ 0, reduce p B *ᵥ a = a := by
    simpa only [sub_mulVec, one_mulVec, sub_eq_zero] using exists_mulVec_eq_zero_iff.2 singular
  have smul_ne {k : ℕ} (pos : 0 < k) (lt : k < 5) : k • a ≠ 0 := by
    simpa [← Nat.cast_smul_eq_nsmul (ZMod p), a_ne, ZMod.natCast_eq_zero_iff]
      using Nat.not_dvd_of_pos_of_lt pos (lt.trans_le S.five_le)
  have double : 2 • a ≠ 0 := smul_ne two_pos (by norm_num)
  have distinct : ¬(a = 2 • a ∨ a = -(2 • a)) := by grind [smul_ne three_pos (by norm_num)]
  obtain one | neg := levelStructure_rigidity (S.valuation_six_mul_badModulus unit)
    (S.jInvariant_mem unit) S.dvd_badModulus near invertible a_ne double distinct
    fixed (by rw [mulVec_smul, fixed])
  · exact one
  -- The other sign would give `-a = a`.
  have neg_one : reduce p B = -1 := invertible.mul_right_cancel <| by
    simpa only [map_mul, map_neg, mapMatrix_reduce, neg_one_mul] using
      congr((ZMod.castHom S.dvd_badModulus (ZMod p)).mapMatrix $neg)
  exact absurd (by simpa [neg_one, neg_mulVec, neg_eq_iff_add_eq_zero, two_smul] using fixed) double

/-- **The dual isogeny differs by an automorphism without the eigenvalue `1`.** Let the bad modulus
`M` be a unit of `O`, and let `Q` be a conjugate of `P`. Let a matrix `X` of determinant `1` carry
`Q` to a Galois conjugate `R` of the point `P` of `Y(M)` with the same reduction at `O`, but
`λ(R) ≠ λ(P)` (`IsCongruentIsogeny`). Let the cyclic isogeny from `Q` to `P` have degree prime to
`p` and at most `p ^ 2`, and the reduction `Z` modulo `p`. Then the isogeny `Y = X adj Z` from `P`
to `R` has the dual `B Y` modulo `p`, for a matrix `B` of order dividing twelve that does not have
the eigenvalue `1`. -/
theorem IsCongruentIsogeny.hasTwistedDual {Q X R Z}
    (image : S.IsCongruentIsogeny Q O X R) (det_eq : X.det = 1) (hQ : S.HasSmallIsogeny Q)
    (hZ : reduce p (S.isogenyGenerator Q) = Z) (det_ne : Z.det ≠ 0) :
    HasTwistedDual (reduce p X * Z.adjugate) := by
  -- Some automorphism carries the point `P` of `Y(M)` to `R`.
  obtain ⟨g, rfl⟩ : ∃ g : SL(2, ℤ), g = X := ⟨⟨X, det_eq⟩, rfl⟩
  obtain ⟨σ, carries⟩ : ∃ σ, IsGaloisMatrix σ S.P R (1 : MatMod S.badModulus) := by
    obtain ⟨σ, hσ⟩ := image.exists_isGaloisMatrix
    obtain ⟨W, inverse⟩ := hσ.isUnit.exists_right_inv
    exact ⟨σ.symm, by
      simpa only [inverse, isIsogeny_coe_iff.1 image.isIsogeny] using (hσ.symm inverse).smul g⟩
  -- Like `Z`, the isogeny `Y = X adj Z` from `P` to `R` is cyclic, of a degree that is prime to `p`
  -- and divides `M`.
  let Y : MatInt := g * (S.isogenyGenerator Q).adjugate
  have hY : IsIsogeny Y S.P R := image.isIsogeny.mul hQ.isIsogeny.adjugate
  have det_Y : Y.det = S.isogenyDegree Q := by
    simp [Y, det_adjugate, isogenyDegree, abs_of_pos hQ.isIsogeny.1]
  have reduce_Y : reduce p Y = reduce p g * Z.adjugate := by rw [map_mul, ← adjugate_reduce, hZ]
  have invertible : IsUnit (reduce p Y) :=
    reduce_Y ▸ (isUnit_reduce p g).mul (by simpa [isUnit_iff_isUnit_det, det_adjugate])
  have cyclic (l) (hl : 1 < l) : reduce l Y ≠ 0 := by
    rw [map_mul, Ne, (isUnit_reduce l g).mul_right_eq_zero, ← adjugate_reduce]
    exact fun zero ↦ (S.generatesIsogenies Q).reduce_ne_zero hQ.isIsogeny hl
      (by simpa [adjugate_adjugate'] using congr(adjugate $zero))
  -- Its dual is `B Y`, for an automorphism `B` of the reduced curve.
  obtain ⟨B, dual : B * Y = Y.adjugate, near⟩ := exists_mul_eq_adjugate carries image.isCongruent hY
    det_Y (dvd_of_mul_left_dvd hQ.dvd_badModulus)
  have order : reduce p B ^ 12 = 1 := near.reduce_pow_twelve_eq_one
    (S.valuation_six_mul_badModulus unit) (S.jInvariant_mem unit) S.dvd_badModulus invertible
  refine ⟨reduce p B, order, fun singular ↦ ?_,
    by rw [← reduce_Y, ← map_mul, dual, adjugate_reduce]⟩
  -- If `B` had the eigenvalue `1`, then `Y` would be its own dual modulo `M`, and `λ(P) = λ(R)`.
  have self_dual : reduce S.badModulus Y = reduce _ Y.adjugate := by
    rw [← dual, map_mul _ _ Y, reduce_mul_eq_of_det_sub_one_eq_zero unit near invertible singular]
  exact image.ne (hY.modularLambda_eq det_Y cyclic hQ.dvd_badModulus self_dual).symm

end SmallImagePoint

end Serre
