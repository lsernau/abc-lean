import New.Mixed.ThetaModel.Effective

/-!
# The theta tower of a Heisenberg datum

By Pink's reduction lemma every mixed Shimura domain embeds in that of a Heisenberg datum, as
domains of Hodge type embed in Siegel space. So Zilber–Pink needs bounded models only for these
data; this file constructs them, for `GradedShimuraDatum.SizeLE.exists_thetaModel`.
Let `𝒜` be the universal
principally polarised abelian variety of dimension `g`, pulled back to the product of Siegel space
and a hermitian symmetric domain `S`, such as a point or the upper half plane; `S` accounts for the
part of a datum that acts trivially on the abelian fibres. For the sixteenth power `ℒ` of the theta
bundle, the nonzero vectors of `ℒ ⊠ ℒ⁻¹` form a `𝔾_m`-torsor over `𝒜 × 𝒜`. On it `ϑ(x) ϑ'(y)` and
`ϑ(y) ϑ'(y)` times the vector itself are sections of one bundle, so theta functions embed it. The
Heisenberg datum with finite index set `O` (`PolarizedMixedDatum.heisenberg`) uniformises the fibre
product of copies of it indexed by `O`. A *theta tower* (`ThetaTower`) embeds an arithmetic quotient
by products of theta functions on the fibres and coordinates on the base, and records the Galois
action on the congruence covers of the base.

Main result (`exists_thetaTower_heisenberg_constantsLE`): let `S` have no compact rational factor
and be quasi-split at all primes. If `σ s` bounds `S`, a CM point of it, `g` and the datum,
for a scale `σ` (`GrowthScale`) of Ackermann type, there is a theta tower of very divisible level
whose constants (`ConstantsLE`) are at most `σ (s + 1)`. Take an effective model of a quotient of
`S` whose level is a large factorial (`exists_congruenceTower_isSmall`,
`CongruenceTower.IsSmall.isEffective`), form the Segre product with the theta nulls of the same
level on Siegel space, and add the theta functions.

Reference: Pink, Arithmetical compactification of mixed Shimura varieties, 1990, 10.5, 10.9, 10.10
(via Gao 2017, §2.3); Mumford, On the equations defining abelian varieties I–III, 1966–67 (theta
nulls: II §6).
-/

open Matrix HermitianDatum ProfiniteInt

noncomputable section

namespace PolarizedMixedDatum

variable {m : ℕ} {S : HermitianDatum m} {ι O : Type} [Fintype ι] [DecidableEq ι] [Fintype O]
  [DecidableEq O]

open Siegel in
/-- The first step: the projective embedding (`ThetaTower`) of the universal principally polarised
abelian variety of dimension `g = card ι`, pulled back to the product of Siegel space and the
hermitian domain `S`. The construction `ThetaTower.heisenberg` then keeps the base and passes to the
Heisenberg datum, whose fibres are torsors over powers of these. A theta function or null of level
`N` is one with a characteristic `c / N`, `c` integral. The levels are:
* `4`, of the theta functions that embed the fibres;
* `L = T.M`, of the tower `T` on `S` and of the theta nulls that embed a quotient of Siegel space;
  as `largeThetaLevel g = 6 ^ (32 (2 + g)²)` divides `L` (`large`), the nulls separate points
  and tangent vectors modulo their stabiliser in the group of level `2 L`, which contains that of
  level `2 L ^ 2`. The Segre product of the two has the level `gcd (2 L, L) = L`.

The fields say that Galois conjugation on the base lifts to a profinite matrix on the torsion points
of the fibres (a *marking*), that `32` divides the level, so that the theta functions of level four
are invariant, that the group of the base lifts to the family, and that the nulls of level four are
monomials in the coordinates of the base. -/
def universalThetaTower (T : S.CongruenceTower) (large : largeThetaLevel (Fintype.card ι) ∣ T.M) :
    (universalFamily S ι).ThetaTower :=
  -- Matrices of level `2 * 4 ^ 2 = 2 ^ 5` fix the theta functions of level `4`.
  have dvd : 2 * 4 ^ 2 ∣ T.M.val := two_pow_dvd_of_largeThetaLevel_dvd large (e := 5) (by lia)
  { pureTower := (tower large).prod T
    exists_isMarking marking := by
      -- The marking of the Siegel factor is conjugation by a similitude `v ≡ 1 mod 2 L`.
      obtain ⟨u, ⟨v, siegel⟩, -⟩ := marking
      exact ⟨siegel.isMarking.isUnit.unit,
        { isMarking := siegel.isMarking
          level := map_reduce_eq_one_of_dvd (dvd.mul_left 2) siegel.level
          commute := by simp [universalFamily] }⟩
    dvd_level := Nat.dvd_gcd (dvd.mul_left 2) dvd
    exists_aut := by
      -- An element of the group of the base is a pair: a symplectic `δ` that fixes the theta nulls,
      -- hence of level `2 L`, and an automorphism `ε` of `S`.
      rintro _ ⟨⟨γ, ε⟩, ⟨⟨δ, hδ, rfl⟩, -⟩, rfl⟩
      exact ⟨universalFamilyAut δ ε, rfl,
        MonoidHom.congruenceSubgroup_anti (Nat.gcd_dvd_left ..) hδ.1⟩
    hasMonomialNulls := (SiegelSpace.hasMonomialNulls_thetaNull
      (four_dvd_of_largeThetaLevel_dvd large)).segreProduct_left _ _ T.isBoundary.nonempty }

/-- **Heisenberg data have bounded theta towers.** Let `𝒜` be the universal principally polarised
abelian variety of dimension `card ι`, over the product of Siegel space and the hermitian domain
`S`, which is given by a Lie algebra on a lattice. For a finite set `O` the Heisenberg datum
uniformises a `𝔾_m ^ O`-torsor over `𝒜 ^ (O ⊕ O)`. Let `S` have no compact rational factor
(`faithful`) and be quasi-split at all primes (`split`); this gives the unipotent Hecke elements
that the effective tower on `S` needs, and holds after extending scalars to a totally real field.
Let `σ s` bound `card ι`, the Heisenberg datum, the rank and structure constants of this Lie algebra
and the base point, a CM point (`hS`). Let applying the Ackermann function `ack 9` cost one step of
`σ` (`hσ`): the tower on `S` asks for `ack 7`, and two more rows fit all its steps into one. Then
the torsor has a theta tower `𝒯` such that:
* its degrees, heights and constants of reduction theory are at most `σ (s + 1)` (`ConstantsLE`);
* its level `𝒯.pureTower.M`, modulo which its group `Γ` acts trivially on the lattice of the fibres,
  is a multiple of `(σ s)!`; so `Γ` is small enough for the rigidity argument behind
  `GradedShimuraDatum.SizeLE.exists_thetaModel`;
* `Γ` contains the principal congruence subgroup of `Sp × Aut S` of level `(σ (s + 1))!`; this
  bounds indices there. -/
theorem exists_thetaTower_heisenberg_constantsLE {σ : GrowthScale} {s : ℕ}
    (hS : S.IsSmallWithSpecialBasePoint (σ s)) (faithful : S.IsFaithful)
    (split : S.IsQuasiSplitAtAllPrimes) (hι : Fintype.card ι ≤ σ s) (hσ : σ.Absorbs (ack 9))
    (datum : ((universalFamily S ι).heisenberg O).SizeLE (σ s)) :
    ∃ 𝒯 : ((universalFamily S ι).heisenberg O).ThetaTower, 𝒯.ConstantsLE (σ (s + 1)) ∧
      (σ s).factorial ∣ 𝒯.pureTower.M.val ∧
      ∀ δ ∈ symplecticGroup.congruenceSubgroup ι (σ (s + 1)).factorial,
        ∀ ε ∈ S.congruenceSubgroup (σ (s + 1)).factorial,
          (universalFamilyAut δ ε).heisenberg O ∈ 𝒯.Γ := by
  -- We work, with crude offsets, in a slower scale `τ` whose steps all fit into one step of `σ`.
  obtain ⟨τ, t, hτ, le : σ s ≤ τ t, last⟩ := hσ.exists_between s
  have top {v} (hv : v ≤ t + 10 ^ 19) : τ v ≤ σ (s + 1) := (τ.mono hv).trans last
  replace hS := hS.mono le
  replace hι := hι.trans le
  -- Take an effective tower `T` on `S`. Its level is a factorial, large for theta functions.
  obtain ⟨T, T_level : T.M = (τ (t + 2700 + 15000)).factorial,
      T_small : T.IsSmall τ (t + 10 ^ 7)⟩ := hS.exists_congruenceTower_isSmall hτ faithful split
  have T_effective : T.IsEffective (τ (t + 10 ^ 7 + 10 ^ 7)) := T_small.isEffective
  have large : largeThetaLevel (Fintype.card ι) ∣ T.M := T_level ▸ Nat.dvd_factorial (NeZero.pos _)
    (τ.le_size_of_level_le (largeThetaLevel_le_growthScale hτ.id_of_ack hι) (by omega))
  -- The tower `𝒯` is a power of that of the universal family. Its base is an effective product and
  -- its datum is small, so it is bounded.
  let 𝒯 := (universalThetaTower T large).heisenberg O
  have pure : 𝒯.pureTower.IsEffective (τ (t + 10 ^ 8 + 100)) :=
    (Siegel.isEffective_tower large hι (hτ.of_ack_le (by norm_num)) T_level).prod
      hτ.id_of_ack (T_effective.mono (τ.mono (by omega)))
  have bounded : 𝒯.ConstantsLE (σ (s + 1)) :=
    (𝒯.constantsLE_of_isEffective hτ.id_of_ack (datum.mono (by small)) pure).mono
      (top (by omega))
  -- The level of `𝒯` is that of `T`, a multiple of `(σ s)!`.
  have divisible : (σ s).factorial ∣ T.M := T_level ▸ Nat.factorial_dvd_factorial (by small)
  -- Symplectic matrices of level `2 T.M ^ 2` fix the nulls; this number divides `(σ (s + 1))!`.
  have level_le : 2 * T.M.val ^ 2 ≤ τ (t + 10 ^ 7 + 3) := by small [T_small.level_le]
  have deep : 2 * T.M.val ^ 2 ∣ (σ (s + 1)).factorial :=
    Nat.dvd_factorial (by positivity) (level_le.trans (top (by omega)))
  have dvd : T.M.val ∣ (σ (s + 1)).factorial := ((dvd_pow_self _ two_ne_zero).mul_left 2).trans deep
  refine ⟨𝒯, bounded, Nat.dvd_gcd (divisible.mul_left 2) divisible, fun δ hδ ε hε => ?_⟩
  -- The element `a` lies in `Γ`: it acts on the base by the group of the base, on the lattice by
  -- `δ ⊗ 1 ≡ 1` modulo the level.
  let a := (universalFamilyAut δ ε).heisenberg O
  have δ_one : δ.1.map ((↑) : ℤ → ZMod 𝒯.pureTower.M) = 1 :=
    MonoidHom.congruenceSubgroup_anti ((Nat.gcd_dvd_right ..).trans dvd) hδ
  have base : a.γ ∈ 𝒯.pureTower.baseModel.Γ :=
    ⟨(Siegel.symplecticAut δ, ε),
      ⟨⟨δ, congruenceSubgroup_le_thetaNullStabilizer (MonoidHom.congruenceSubgroup_anti deep hδ),
          rfl⟩,
        T_small.group_eq.ge (congruenceSubgroup_anti dvd hε)⟩, rfl⟩
  have lattice : a.g.1.map ((↑) : ℤ → ZMod 𝒯.pureTower.M) = 1 := map_tensorOne_eq_one δ_one
  exact ⟨base, lattice⟩

end PolarizedMixedDatum

