import Lib.Chevalley.Torus.Rational
import Lib.Hermitian.Automorphism.FixedVectors
import New.Period.ToralLift.FewPoints
import New.Period.ToralLift.SelfIsogeny

/-!
# Pigeonhole for points over `𝔽_p`

This file produces the self-isogenies from which the lifts of this folder get their torus. The
argument is the one behind Tate's theorem on endomorphisms of abelian varieties over finite fields.
Take an ordinary elliptic curve over `𝔽_p` and primes `l` that split in the field of its Frobenius.
The quotients by an eigenline of Frobenius modulo `l` are curves over `𝔽_p`. There are few of these,
so two are isomorphic, and this gives a quasi-isogeny of the curve to itself of degree `l / l'`.

`B` is a point over `𝔽_p` at a large split prime of good reduction. Its descent datum `φ = (γ, b⁻¹)`
lies in the group `R.StructureGroup` of changes `g` of level structure and frame, and `γ` is the
part away from `p` of Frobenius `u` on level structures (see `SelfIsogeny`). The `g` whose adelic
matrix `g.1.1` is `1` modulo `T.M` (`T.K`, like `Γ(N)`) act freely on the points modulo `p`. `A` is
a rational matrix of bounded norm that commutes with the point, in use `0` or a projection. Here `σ`
and `τ` are sequences of bounds.

Main result (`exists_isSelfIsogeny_mem_centralizer`, used in `SmallLift`): let the tower be
quasi-split with bounded constants (`IsBoundedQuasiSplit`), and let `τ s` bound `p` and the
denominator of `A`. Let more than `τ (s + 2000)` *Hecke elements* `a i`, adelic limits of rational
automorphisms, be trivial at `2` and `p` and commute with `u` and `A`. Then some self-isogeny
commutes with `A` and equals `a i κ (a i')⁻¹` away from `p`, with `i ≠ i'` and `κ` integral. The
count of `FewPoints` puts the translates of the point by the `a i` in few orbits of the lowest
level.

Reference: Kisin, Mod p points on Shimura varieties of abelian type, 2017, Prop 2.1.5 (abelian
type); count as in Bakker, Shankar, Tsimerman, Integral canonical models of exceptional Shimura
varieties, 2024, proof of Thm 6.1.
-/

open Matrix FiniteAdele

namespace HermitianDatum.CongruenceTower.DeRhamPrime.PrimeFieldPoint

open PointModP
open Model.IsPrincipal.Symmetry (adelicHecke)

variable {n m p : ℕ} [Fact p.Prime] {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical]
  {v : PadicPlace p} [T.GoodReduction v] {R : T.DeRhamPrime v m}
  {ι : Type} {y : D.domain} {u : T.K} {B : R.PrimeFieldPoint y u}

variable {σ τ : GrowthScale} {s : ℕ} (hT : T.IsBoundedQuasiSplit σ τ s) (hp : p ≤ τ s)
  {A : Matrix (Fin n) (Fin n) ℚ} (hA : D.IsHodgeMatrix A y) (den : A.den ≤ τ s) [Fintype ι]
  {a : ι → D.adelicClosure} (at_p : ∀ i, localPart p (a i).1 = 1)
  (keeps : ∀ i, (a i).1 ∈ centralizer A) (hu : ∀ i, Commute (a i).1 u.1)

-- The part away from `p` of the Hecke element `a i`, as a change of the level structure alone.
local notation "𝐚" i:max => ((Symmetry.away p (adelicHecke (a i)), 1) : R.StructureGroup)

include hu

omit [Fintype ι] in
/-- If the `a i` commute with `u`, they commute with the descent datum `(γ, b⁻¹)`, as `γ` is the
part of `u` away from `p`. -/
theorem commute_descentDatum (i) : Commute (𝐚 i) B.descentDatum :=
  have away : Commute (away p (a i).1) B.descentDatum.1.1 := B.away_eq ▸ (hu i).map (away p)
  Commute.prod (Subtype.ext away) (.one_left _)

omit [Fintype ι] in
/-- Let the `a i` commute with `u`. Then the translates `(a i)⁻¹ P` of the point have the same
descent datum. -/
theorem smul_frobenius_inv_smul (i) :
    B.descentDatum • ((𝐚 i)⁻¹ • B.P).frobenius = (𝐚 i)⁻¹ • B.P := by
  rw [frobenius_smul, ← mul_smul, ← (commute_descentDatum hu i).inv_left.eq, mul_smul,
    B.smul_frobenius]

include hT hp hA den at_p keeps

/-- **The translates lie in few orbits of the lowest level.** Let the tower be quasi-split with
constants at most `σ s` (`IsBoundedQuasiSplit`). Let `B` be the reduction of `y` over `𝔽_p`, let the
rational matrix `A` be a Hodge class at `y` (`IsHodgeMatrix`), and let `τ s` bound `p` and the
denominator of `A`. Let the Hecke elements `a i`, trivial at `p`, commute with `A` and with
Frobenius `u` on level structures. If they are more than `τ (s + 1200)`, then for some `i ≠ i'` a
change `k` of the level structure and of the basis of the isocrystal takes `(a i')⁻¹ P` to
`(a i)⁻¹ P`, for the point `P = B.P`. Away from `p` it commutes with `A` and is `1` modulo the
lowest level `T.M` of the tower. The bound is at least the count `τ (s + 1150)` of
`FewPoints` times the number of charts and of residues of their coordinates. -/
theorem exists_smul_eq_of_lt_card (many : τ (s + 1200) < Fintype.card ι) :
    ∃ i i', i ≠ i' ∧ ∃ k : R.StructureGroup,
      k.1.1 ∈ T.K ⊓ centralizer A ∧ k • (𝐚 i')⁻¹ • B.P = (𝐚 i)⁻¹ • B.P := by
  -- Reduction commutes with Hecke elements: the symmetry of `a i` is integral at `p`, so the
  -- translate of `y` lifts `P` with the level structure `a i`, and `(a i)⁻¹ P` with the level
  -- structure `1`.
  classical
  have integral (i) : adelicHecke (a i) ∈ T.integralGroup p :=
    show localPart p (a i).1 ∈ padicCongruenceSubgroup p T.M from at_p i ▸ one_mem _
  obtain ⟨F, lift⟩ := B.hasLift
  have lifts (i) :
      ((𝐚 i)⁻¹ • B.P).HasLift ((Point.ofCone (y, 1)).translate (adelicHecke (a i))) 1 F := by
    simpa [-Prod.inv_mk] using (lift.translate (integral i)).smul (𝐚 i)⁻¹
  -- The point `t i` of a chart that represents `(a i)⁻¹ P` reduces to a point whose coordinates lie
  -- in `𝔽_p`.
  choose t w mk_eq level moved _ values using lifts
  have reduces (i) : (t i).specialFibrePoint = (IsLocalRing.residue _).comp (w i).x :=
    (moved i).specialFibrePoint_eq
  have rational (i k) : ∃ z : ZMod p, z.cast = (t i).specialFibrePoint ((t i).c.coord k) :=
    specialFibrePoint_coord_mem B.mem_K (by simp [level])
      (by rw [mk_eq, smul_frobenius_inv_smul hu]) _
  choose value value_eq using rational
  -- More than `τ (s + 1150)` indices `i ∈ I` have the same chart `c`, and the same values `z` of
  -- its coordinates.
  have := Fintype.ofFinite R.Chart
  let color (i) := ((t i).c, value i)
  have charts : Fintype.card R.Chart ≤
      Fintype.card T.κ ^ (D.dim + 1) * (D.dim + D.dim * (D.dim + 1)) ^ m := by
    simpa using Fintype.card_le_of_injective _
      (JetChart.injective (T := T) (v := v) (H := R.hodge))
  have colors : Fintype.card R.Chart * p ^ D.dim * τ (s + 1150) ≤ τ (s + 1200) := by
    grw [charts]
    small [hT.sizeLE_baseModel.card_le.trans (hT.size_le_dim s),
      D.dim_le_rank.trans hT.sizeLE_dim.dim_le,
      R.isHodgeProjection_padic.dim_le.trans hT.sizeLE_dim.dim_le]
  obtain ⟨⟨c, z⟩, card⟩ : ∃ c, τ (s + 1150) < (Finset.univ.filter fun i ↦ color i = c).card :=
    Fintype.exists_lt_card_fiber_of_mul_lt_card color (by simpa using colors.trans_lt many)
  let I := {i // (t i).c = c ∧ value i = z}
  have card_I : τ (s + 1150) < Fintype.card I := by
    simpa [I, color, Fintype.card_subtype] using card
  have residues (i : I) (k) : IsLocalRing.residue _ ((w i).x ((t i).c.coord k)) = (z k).val := by
    simp [← i.prop.right, value_eq, reduces]
  -- Some deck map `κ` that commutes with `A` joins two of these. Away from `p` it is `k`.
  obtain ⟨i, i', ne, ⟨κ, deck⟩, commute : κ.adelicMatrix ∈ centralizer A, joins⟩ :=
    Chart.exists_translatesTo_of_lt_card hT hA den (a := fun i : I ↦ a i) (keeps ·)
      (·.prop.left) (values ·) residues card_I
  obtain ⟨k, k_eq : k.1 = (t i).a * κ.away p * (t i').a⁻¹,
      moves : k • (⟦t i'⟧ : R.PointModP) = ⟦t i⟧⟩ :=
    exists_smul_eq_of_translatesTo (t := t i) (t' := t i') deck (by rwa [reduces, reduces])
  have κ_mem : (κ.away p).1 ∈ T.K ⊓ centralizer A :=
    ⟨deckGroup_le_integralAwayGroup (p := p) deck, away_mem_centralizer commute⟩
  exact ⟨i, i', Subtype.coe_ne_coe.2 ne, k, by simpa [k_eq, level] using κ_mem,
    by rwa [mk_eq, mk_eq] at moves⟩

/-- **Main result: many Hecke elements that commute with Frobenius give a self-isogeny.** Let the
tower satisfy the standing hypothesis `IsBoundedQuasiSplit` at the index `s`. Let `B` be the
reduction of `y`, let the rational matrix `A` be a Hodge class at `y` (`IsHodgeMatrix`), and let
`τ s` bound `p` and the denominator of `A`. Take more than `τ (s + 2000)` Hecke elements `a i`,
trivial at `p`, that commute with `A` and with Frobenius `u` on level structures. Let them be `1` at
the prime `2`, where a self-isogeny has to be near `1`. Then some self-isogeny commutes with `A` and
is `(a i) κ (a i')⁻¹` away from `p`, where `i ≠ i'` and `κ` has the lowest level. The bound is at
least the bound `τ (s + 1200)` for the number of orbits times the number `p ^ (2 m ^ 2)` of matrices
modulo `p ^ 2`. -/
theorem exists_isSelfIsogeny_mem_centralizer (two : ∀ i, localPart 2 (a i).1 = 1)
    (many : τ (s + 2000) < Fintype.card ι) :
    ∃ i i', i ≠ i' ∧ ∃ g, B.IsSelfIsogeny g ∧
      g.1.1 ∈ centralizer A ∧ ∃ κ : T.K, g.1.1 = (a i).1 * κ.1 * (a i').1⁻¹ := by
  -- Let `G` be the group of the changes of the lowest level that commute with `A`. The translates
  -- `(a i)⁻¹ P` lie in few orbits of `G`.
  classical
  let G : Subgroup R.StructureGroup := ((T.K ⊓ centralizer A).subgroupOf _).comap (.fst _ _)
  let orbit := (MulAction.orbitRel G R.PointModP).comap fun i ↦ (𝐚 i)⁻¹ • B.P
  have few : Fintype.card (Quotient orbit) ≤ τ (s + 1200) := by
    by_contra! many
    obtain ⟨c, c', ne : c ≠ c', k, hk, moves⟩ :=
      exists_smul_eq_of_lt_card (v := v) hT hp hA den (a := fun c : Quotient orbit ↦ a c.out)
        (at_p ·.out) (keeps ·.out) (hu ·.out) many
    exact ne (Quotient.out_equiv_out.1 ⟨⟨k, hk⟩, moves⟩)
  -- Let `k i ∈ G` join the representative of the orbit to `(a i)⁻¹ P`. Then
  -- `g i = (a i) (k i) (a (rep i))⁻¹` fixes `P` and commutes with `φ`, so its frame lies over
  -- `ℤ_p`.
  let rep (i) := (Quotient.mk orbit i).out
  choose k (moves : ∀ i, (k i).1 • (𝐚 (rep i))⁻¹ • B.P = (𝐚 i)⁻¹ • B.P) using fun i ↦
    orbit.symm (show orbit (rep i) i from Quotient.mk_out i)
  let g (i) : R.StructureGroup := 𝐚 i * k i * (𝐚 (rep i))⁻¹
  have fixes (i) : g i ∈ MulAction.stabilizer _ B.P := by simp [g, mul_smul, moves, -Prod.inv_mk]
  have central (i) : Commute (g i) B.descentDatum :=
    have with_k : Commute (k i).1 B.descentDatum := commute_of_smul_eq B.mem_K (k i).2.1
      (smul_frobenius_inv_smul hu _) (smul_frobenius_inv_smul hu _) (moves i)
    ((commute_descentDatum hu i).mul_left with_k).mul_left (commute_descentDatum hu _).inv_left
  choose j _ (j_eq : ∀ i, (j i).map (WittVector.ofPadic p _) = (g i).frame) using fun i ↦
    exists_map_ofPadic_eq_frame .refl .refl (fixes i) (central i)
  have integral (i) : (padicAbs p).IsBoundedWithInverse 1 (j i) :=
    (map_ofPadic_mem_generalLinear_iff v).1 (j_eq i ▸ B.mem_generalLinear (fixes i))
  -- Two indices have one orbit and one residue of the frame modulo `p ^ 2`.
  obtain ⟨residue, congruent⟩ : ∃ residue : ι → Fin ((1 ^ 2 * p ^ 2) ^ m ^ 2), ∀ i i',
      residue i = residue i' → j i * (j i')⁻¹ ∈ padicCongruenceSubgroup p (p ^ 2) :=
    exists_padic_coset_coloring one_pos (NeZero.pos _) (by simpa using integral)
  have colors : Fintype.card (Quotient orbit) * ((p ^ 2) ^ m) ^ m ≤ τ (s + 2000) := by
    -- Here `p ≤ τ s`, and the size `m` of the frames is at most the dimension bound of the tower.
    small [few, hp, R.isHodgeProjection_padic.dim_le.trans hT.sizeLE_dim.dim_le]
  obtain ⟨i, i', ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i ↦ (Quotient.mk orbit i, residue i))
    (by simpa [sq m, pow_mul] using colors.trans_lt many)
  obtain ⟨same_orbit, same_residue⟩ := Prod.mk.inj same
  have same_rep : rep i = rep i' := congr(($same_orbit).out)
  -- The quotient `η = g i (g i')⁻¹` is `(a i) κ (a i')⁻¹` with `κ = k i (k i')⁻¹` in `G`.
  let η := g i * (g i')⁻¹
  let κ : R.StructureGroup := k i * (k i')⁻¹
  obtain ⟨level, κ_keeps⟩ : κ.1.1 ∈ T.K ⊓ centralizer A := (k i * (k i')⁻¹).2
  -- Here `a i` is its own part away from `p`.
  have trivial (i) : Symmetry.away (T := T) p (adelicHecke (a i)) = (a i).1 :=
    away_eq_self (at_p i)
  have η_eq : η.1.1 = (a i).1 * κ.1.1 * (a i').1⁻¹ := by
    simp [η, κ, g, trivial, same_rep, mul_assoc]
  have kept : η.1.1 ∈ centralizer A :=
    η_eq ▸ mul_mem (mul_mem (keeps i) κ_keeps) (inv_mem (keeps i'))
  -- The `a i` are trivial at `2`, so there `η` is `1` modulo `T.M`, a multiple of `4`.
  have neat : localPart 2 η.1.1 ∈ padicCongruenceSubgroup 2 (2 ^ 2) := by
    simpa [η_eq, two] using localPart_two_mem level
  -- The frame of `η` is `j i (j i')⁻¹`, which is `1` modulo `p ^ 2`.
  have near : v.abs.matrixNorm ((v.toComplexGL η.frame).1 - 1) ≤ v.abs p ^ 2 := by
    have close : (padicAbs p).matrixNorm ((j i * (j i')⁻¹).1 - 1) ≤ ‖((p ^ 2 : ℕ) : ℚ_[p])‖ :=
      (congruent i i' same_residue).2
    have frame : v.toComplexGL η.frame = (j i * (j i')⁻¹).map v.ofPadic := by
      simp [η, ← v.toComplexGL_map_ofPadic, j_eq]
    rw [frame]
    simpa [Matrix.map_sub, v.isPadic_abs.apply_prime, -Units.val_mul, -map_mul] using!
      (v.matrixNorm_map_ofPadic _).trans_le close
  have self : B.IsSelfIsogeny η :=
    { smul_eq := mul_mem (fixes i) (inv_mem (fixes i'))
      congr := near
      commute := (central i).mul_left (central i').inv_left
      neat }
  exact ⟨i, i', ne, η, self, kept, ⟨_, level⟩, η_eq⟩

end HermitianDatum.CongruenceTower.DeRhamPrime.PrimeFieldPoint
