import Lib.Hermitian.ArithmeticGroup.DiagonalReduced
import New.Period.Translates.FarFromCommuting.FixedSimpleIdeal
import New.Period.Translates.SliceIsogeny.NearlyCommutes

/-!
# The two translates lemma

This is the main file of the folder `SliceIsogeny` and the transcendence argument of step 16, *Large
orbits*. `X` is the extension `𝔤 ⊗ F` of a Lie algebra to a totally real field, with the domain `𝔛`;
`y` is an algebraic point for `𝔤`, and also names its diagonal image `y ⊗ 1`. The lift `L` is a
point `x`, in use isogenous to `y`
modulo a prime, and `S` (`ToralMark`) holds a rational matrix that
commutes with `x`, the *mark*. In this file `A` is not the block `S.A` of the mark but the
projection onto `M ⊗ F`, for a subalgebra `M` that `y` normalises and that `β` below is to keep. An
invertible adelic matrix `g` is a *shift* (`IsShift`) if its lattice `g⁻¹ ℤ̂ⁿ` is that of a rational
automorphism, `A` and the Galois conjugates of the mark have a small denominator in this lattice,
and `g` and `g⁻¹` have a small denominator at the prime of the lift.

Let the term `τ s` of the growth scale bound the data, and let `u ≥ s + 100`.
Among more than `τ (u + 6000)` shifts of one denominator `0 < d ≤ 2 ^ τ s`, two are joined by a
*slice isogeny* (`exists_isSliceIsogeny`). This is a rational `β` that matches their lattices and
commutes with `A`, and whose `displacementAlgebra` nearly commutes with the mark modulo all primes
`r ≤ τ u` but a number that does not grow with `u`. That algebra is generated over the Mumford–Tate
algebra `mt` of `y` by the `β a - a`, `a ∈ [mt, mt]`, so it is zero if `mt` is abelian. The slice
occurs only in the proof, which finds `β y` in some `𝔛 ∩ (y + V_ℝ)` with `V` containing that
algebra. For a modular curve, let the mark be the projection onto the line of a CM point `x`. At
suitable `r` it excludes `𝔰𝔩₂`, so `β` fixes `[mt, mt]`. `FewLattices.Main` and
`Denominator.SmallEnvelope.SmallHull` use the lemma.
-/

open ConjAct Matrix Matrix.GeneralLinearGroup Submodule Khovanskii
open FiniteAdele hiding congruenceSubgroup

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale} {s : ℕ}
    {y : Fin n → ℝ}

variable (D y) in
/-- The least rational subalgebra that `mt` normalises and that contains the *displacements*
`β u - u` of all `u ∈ U = [mt, mt]`. If the automorphism `β` moves `y` inside a slice, this algebra
lies in the direction of the slice; unlike the direction, it is determined by `β` and `y`, so its
size can be bounded. It is zero if `β` fixes `U`. If `U` is the diagonal of `𝔰𝔩₂ × 𝔰𝔩₂` and
`β = (b, 1)` with `b ≠ 1`, it is the first factor. -/
abbrev displacementAlgebra (β : GL (Fin n) ℚ) : Submodule ℚ (Fin n → ℚ) :=
  (D.mumfordTateAlgebra y).adLieSpan ((D.derivedMumfordTateAlgebra y).map (β.1 - 1).mulVecLin)

/-- Let `α` and `β` be rational automorphisms of the domain, let the point `p` normalise the
rational subalgebra `V`, and let the slice `𝔛 ∩ (p + V_ℝ)` contain `α y` and `β y`. Then the
displacement algebra of `α⁻¹ β` at `y` lies in `α⁻¹ V`. -/
theorem IsNormalisedSubalgebra.displacementAlgebra_le {V p} (hV : D.IsNormalisedSubalgebra V p)
    {α β} (aut : α ∈ D.rationalGroup) (aut' : β ∈ D.rationalGroup) (hα : α • y ∈ D.slice V p)
    (hβ : β • y ∈ D.slice V p) : D.displacementAlgebra y (α⁻¹ * β) ≤ V.comap α.1.mulVecLin := by
  -- As `α y` normalises `V`, the point `y` normalises `V' = α⁻¹ V`. And `α⁻¹ β` moves it along
  -- `V'`.
  let V' := V.comap α.1.mulVecLin
  have hV' : D.IsNormalisedSubalgebra V' y := by
    convert (IsRealAut.toIsMorphism (inv_mem aut)).isNormalisedSubalgebra_map (hV.of_mem_slice hα)
    · exact comap_equiv_eq_map_symm (toLin α).toLinearEquiv _
    · exact (inv_smul_smul α y).symm
  have difference : α • ((α⁻¹ * β) • y - y) ∈ V.realSpan := by
    simpa [mul_smul, smul_sub] using sub_mem hβ.2 hα.2
  -- Then it moves each vector of `mt` along `V'`, so `V'` holds the displacements of `[mt, mt]`.
  have moves : D.mumfordTateAlgebra y ≤ V'.comap ((α⁻¹ * β).1 - 1).mulVecLin :=
    hV'.mumfordTateAlgebra_le_comap_sub_one (mul_mem (inv_mem aut) aut')
      (mem_piBaseChange_comap_iff.2 difference)
  -- It is also a subalgebra that `mt` normalises.
  exact adLieSpan_le hV'.isSubalgebra hV'.mumfordTateAlgebra_le_normalizer
    (map_le_iff_le_comap.2 (derivedMumfordTateAlgebra_le.trans moves))

/-- **Reduction into a Siegel set.** Let finitely many rational matrices `A i` be Hodge classes at
points `x i`, of Hodge norm at most that of the identity (`IsHodgeMatrix`), and let the term `τ s`
of the growth scale bound their denominators, and the Killing discriminant and rank as in
`DiscrLE`. There are integral
automorphisms `γ i` such that, for at least the proportion `1 / τ (s + 90)` of the `i` (`IsShare`),
the points `γ i x i` lie in one Siegel set (`siegelSet`, wider than the classical one) and the
conjugates `(γ i) (A i) (γ i)⁻¹` are one matrix `M`. The offsets `5` and `90` count steps of the
scale spent on polynomial losses. -/
theorem exists_isShare_mem_siegelSet_semiconjBy (disc : D.DiscrLE τ s) {ι : Type} [Fintype ι]
    [Nonempty ι] {A : ι → _} {x : ι → _} (hodge : ∀ i, D.IsHodgeMatrix (A i) (x i))
    (den_le : ∀ i, (A i).den ≤ τ s) :
    ∃ γ : ι → D.aut, ∃ P M I, IsShare (τ (s + 90)) I .univ ∧
      ∀ i ∈ I, γ i • x i ∈ D.siegelSet P (τ (s + 5)) ∧ SemiconjBy (toRat (γ i).1).1 (A i) M := by
  -- Let the basis `P i` reduce `x i`. Up to integral maps `γ i` there are few such bases.
  choose P reduced using fun i ↦ exists_mem_siegelSet disc.dim_le (hodge i).mem
  obtain ⟨T, card_le : T.card ≤ τ (s + 80), classes⟩ :=
    exists_finset_mul_mem_of_mem_siegelSet (Γ := ⊤) (by simp [τ.one_le]) disc
  choose γ _ mem_T using fun i ↦ classes (P i) _ (reduced i)
  -- In the basis `P i` the numerator of `A i` is small, so there it has few values.
  have num_le (i j k) : (((P i)⁻¹.1 * (A i).num * (P i).1) j k).natAbs ≤ τ (s + 15) :=
    (hodge i).natAbs_num_le (disc.mono le_self_add) (by small [den_le i]) (reduced i) j k
  obtain ⟨T', card_le' : T'.card ≤ τ (s + 20), mem_T'⟩ :=
    exists_finset_forall_conj_mem (disc.mono (s.le_add_right 15)).dim_le
  -- The conjugate of `A i` by `γ i` has this value in the basis `γ i P i`, which reduces `γ i x i`.
  have cover (i) : ∃ label ∈ (T ×ˢ T' : Set _), γ i • x i ∈ D.siegelSet label.1 (τ (s + 5)) ∧
      SemiconjBy (toRat (γ i).1).1 (A i) ((toRat label.1).1 * label.2 * (toRat label.1)⁻¹.1) :=
    ⟨_, Set.mk_mem_prod (mem_T i) (mem_T' (by small [den_le i]) (num_le i)),
      (act_mem_siegelSet_iff _).2 (reduced i),
      by simp [SemiconjBy, mul_assoc, -coe_units_inv, -val_map_apply]⟩
  -- So one basis and one value serve a fixed proportion of the indices.
  have labels : (T ×ˢ T' : Set _).encard ≤ τ (s + 90) := by simpa using mod_cast (by small)
  obtain ⟨label, -, I, share, same⟩ := exists_share_common_label_of_cover
    (fun i _ ↦ cover i) Finset.univ_nonempty labels
  exact ⟨γ, _, _, I, share, same⟩

/-- **Siegel's bound for a quotient.** Let `y` lie in the Siegel set of the standard basis, and let
two Hecke maps `a`, `a'` of denominators `e`, `e'` take it into the Siegel set of one basis `P`. Let
`n ≤ τ.dim s`, and let `τ s` be the constant of these sets. Then the numerator of `a⁻¹ a' - 1` has
entries at most `τ (s + 10) (e e')²`. -/
theorem IsHecke.natAbs_num_inv_mul_sub_one_le {e e' : ℕ} {P} {a a' : GL (Fin n) ℚ}
    (ha : D.IsHecke e a) (ha' : D.IsHecke e' a') (dim_le : n ≤ τ.dim s)
    (hy : y ∈ D.siegelSet 1 (τ s)) (reduced : a • y ∈ D.siegelSet P (τ s))
    (reduced' : a' • y ∈ D.siegelSet P (τ s)) (i j) :
    (((a⁻¹ * a').1 - 1).num i j).natAbs ≤ τ (s + 10) * (e * e') ^ 2 := by
  -- Siegel's bound: `e a⁻¹ P` and `e' P⁻¹ a'` are integer matrices with small entries.
  obtain ⟨M, M_eq, M_le⟩ :=
    ha.inv.exists_abs_num_le_of_mem_siegelSet dim_le reduced hy (inv_smul_smul ..)
  obtain ⟨M', M'_eq, M'_le⟩ := ha'.exists_abs_num_le_of_mem_siegelSet dim_le hy reduced' rfl
  -- So the integer matrix `N = M M' - e e'` is a multiple of `a⁻¹ a' - 1`, and it has small
  -- entries.
  let N := M * M' - diagonal fun _ ↦ (e * e' : ℤ)
  have multiple : N.map (↑) = ((e * e' : ℤ) : ℚ) • ((a⁻¹ * a').1 - 1) := by
    rw [Matrix.map_sub _ Int.cast_sub, map_mul_intCast, M_eq, M'_eq, smul_mul_smul_comm,
      ← Units.val_mul]
    simp [mul_assoc, smul_sub, smul_one_eq_diagonal]
  have N_le := calc (N i j).natAbs
    _ ≤ ∑ l, (M i l).natAbs * (M' l j).natAbs + e * e' := by
      simp only [N, Matrix.sub_apply, Matrix.mul_apply, diagonal_apply]
      grw [Int.natAbs_sub_le, Int.natAbs_sum_le]
      split_ifs <;> simp [Int.natAbs_mul]
    _ ≤ (n * τ (s + 5) ^ 2 + 1) * (e * e') ^ 2 := by
      grw [M_le, M'_le, Finset.sum_const, Finset.card_fin]
      lia [Nat.le_self_pow two_ne_zero (e * e')]
    _ ≤ τ (s + 10) * (e * e') ^ 2 := by
      gcongr
      small
  exact ((den_le_and_natAbs_num_le (by simp [ha.pos.ne', ha'.pos.ne']) multiple).2 i j).trans N_le

namespace CongruenceTower.ToralLift.ToralMark

variable {X : D.WeilRestriction} {L : T.ToralLift y} {M : Submodule ℚ (Fin n → ℚ)}
  {S : L.ToralMark X M} {k : IntermediateField ℚ ℂ}

variable (S τ s k) in
/-- The rational automorphism `β` is a *slice isogeny* between the adelic automorphisms `g` and
`g'`. Two conditions are the main ones: `β` matches the lattices of `g` and `g'`, and its
displacement algebra `G` nearly commutes with the mark `S.matrix` modulo all primes `r ≤ B` but
boundedly many. For a mark with one Galois conjugate `m`, integral at a large `r` that is not an
exception, `exp (ad e)` then commutes with `m` modulo `r` for all integral nilpotent `e ∈ G ⊗ ℚ_r`
(see `IsFarFromCommutingMod`). In `𝔰𝔩₂`, with `m` the projection onto the line of a CM point, this
at a suitable `r` forces `G = 0`, so that `β` fixes `[mt, mt]`.
Such maps arise by moving `y` inside a slice
`𝔛 ∩ (y + V_ℝ)` with `G ≤ V`. Here `p = L.p` is the prime of the lift. -/
structure IsSliceIsogeny (B : ℕ) (g g' : GL (Fin X.lieDim) FiniteAdele)
    (β : GL (Fin X.lieDim) ℚ) : Prop where
  /-- The map `β` respects the bracket and the domain. -/
  aut : β ∈ X.datum.rationalGroup
  /-- It takes the lattice of `g'` to that of `g`. -/
  integral : HasDenominator 1 (g * toAdelic β * g'⁻¹)
  /-- It commutes with the projection onto `M ⊗ F`. -/
  commute : Commute β.1 (tensorOne finProdFinEquiv (D.proj M))
  /-- It is `1` modulo `p²`, so that it has a `p`-adic logarithm. -/
  congr : toPadic L.p β ∈ padicCongruenceSubgroup L.p (L.p ^ 2)
  /-- The numerator of `β - 1` is bounded in terms of denominators of `g` and `g'`. -/
  natAbs_num_le : ∀ e > 0, ∀ e' > 0, HasDenominator e g → HasDenominator e' g' →
    ∀ i j, ((β.1 - 1).num i j).natAbs ≤ τ (s + 115) * (e * e') ^ 2
  /-- In any case it has entries at most `2 ^ τ (s + 220)`. -/
  natAbs_num_le_expSameDim : ∀ i j, ((β.1 - 1).num i j).natAbs ≤ τ.expSameDim (s + 220)
  /-- The primes `r ≤ B` modulo which the displacement algebra is far from commuting with the mark
  divide some `N` of small logarithm. This refers to the standard lattice; in use `N` is a multiple
  of a denominator of `g` and `g'`, so that away from `N` this is their lattice. -/
  dvd_of_isFarFromCommutingMod : ∃ N ∈ Set.Ioc 0 (2 ^ τ (s + 2 * 10 ^ 9 + 10)), ∀ r ≤ B,
    ∀ [Fact r.Prime],
      S.IsFarFromCommutingMod r τ s k (X.datum.displacementAlgebra (X.diagonalPoint y) β) → r ∣ N

/-- **Sorting the shifts.** Let the data be small (`IsSmall`) and let `y` normalise `M`.
The shifts `g i` have the lattices of rational shifts `a i` such that,
on a share `1 / τ (s + 200)` of the indices, the `a i` take `y` into one Siegel set, conjugate the
projection `A` onto `M ⊗ F` to one matrix `A'`, and are congruent modulo `p²`. -/
theorem IsSmall.exists_isShare_rational (h : S.IsSmall σ τ s k) (hM : D.IsNormalisedSubalgebra M y)
    {ι : Type} [Fintype ι] [Nonempty ι] {g : ι → _} (shift : ∀ i, S.IsShift k (g i)) :
    ∃ (a : ι → _) (P A' I : _), IsShare (τ (s + 200)) I .univ ∧
      (∀ i, a i ∈ X.datum.rationalGroup ∧ HasDenominator 1 (toAdelic (a i) * (g i)⁻¹)) ∧
      ∀ i ∈ I, a i • X.diagonalPoint y ∈ X.datum.siegelSet P (τ (s + 105)) ∧
        SemiconjBy (a i).1 (tensorOne finProdFinEquiv (D.proj M)) A' ∧
        ∀ j ∈ I, toPadic L.p ((a i)⁻¹ * a j) ∈ padicCongruenceSubgroup L.p (L.p ^ 2) := by
  -- Let `b i` be rational maps with the lattices of the `g i`. They conjugate `A` to Hodge classes
  -- at the points `b i y`, of the denominator `q ^ 3`.
  have disc := h.hasSmallSpecialBasePoint.discrLE
  choose b hb near using fun i ↦ (shift i).mem
  have den_le (i) :
      ((b i).1 * tensorOne finProdFinEquiv (D.proj M) * (b i)⁻¹.1).den ≤ τ (s + 100) :=
    have rational : S.IsShift k (toAdelic (b i)) := by simpa using (shift i).mul_left (near i)
    (Nat.le_of_dvd (pow_pos S.q_pos 3) (den_conj_dvd rational.norm_proj_le)).trans
      (by small [h.q_le])
  -- Adjust them by integral maps `γ i`. This gives one Siegel set and one `A'` on a share `I₀`.
  have hA := hM.isHodgeMatrix_proj.isHodgeMatrix_tensorOne X
  obtain ⟨γ, P, A', I₀, share₀ : IsShare (τ (s + 190)) I₀ _, on_I₀⟩ :=
    exists_isShare_mem_siegelSet_semiconjBy disc
      (fun i ↦ hA.of_semiconjBy (hb i) ((b i).mk_semiconjBy _)) den_le
  let a (i) := toRat (γ i).1 * b i
  have integral (i) : HasDenominator 1 (toAdelic (a i) * (g i)⁻¹) := by
    simpa [a, mul_assoc] using (isHecke_one_of_mem_aut (γ i).2).hasDenominator.mul (near i)
  have rational (i) : S.IsShift k (toAdelic (a i)) := by
    simpa using (shift i).mul_left (integral i)
  -- At `p` the `a i` have the denominator `q`, so they fall into few classes modulo `p²`.
  obtain ⟨I, share : IsShare ((S.q ^ 2 * L.p ^ 2) ^ X.lieDim ^ 2) I I₀, congr⟩ :=
    exists_isShare_congruent (share₀.nonempty Finset.univ_nonempty) S.q_pos
      (fun i ↦ (rational i).isBounded.inv) (pow_pos L.prime.out.pos 2)
  have ratio_le : τ (s + 190) * (S.q ^ 2 * L.p ^ 2) ^ X.lieDim ^ 2 ≤ τ (s + 200) := by
    small [h.q_le, L.p_le.trans h.size_le, disc.dim_le,
      h.isBoundedQuasiSplit.dimAbsorbs_two_pow]
  refine ⟨a, P, A', I, (share.trans share₀).mono ratio_le,
    fun i ↦ ⟨mul_mem (toRat_mem_rationalGroup_iff.2 (γ i).2) (hb i), integral i⟩, fun i hi ↦ ?_⟩
  obtain ⟨reduced, carries⟩ := on_I₀ i (share.subset hi)
  exact ⟨by simpa [a, mul_smul] using! reduced, carries.mul_left ((b i).mk_semiconjBy _),
    fun j hj ↦ by simpa using congr j hj i hi⟩

/-- **Two translates lemma.** Let `σ s` bound the constants of the tower and `τ s` the other data,
such as the degree and height of `y` over the field `k` (`IsSmall`). Let `y` normalise `M`, and let
`u ≥ s + 100`. Let the `g i` be shifts (`IsShift`) of denominator `0 < d ≤ 2 ^ τ s`: adelic
matrices with the lattices of rational automorphisms, of small denominator at `L.p` as are their
inverses, in whose lattices the Galois conjugates of the mark over `k` and the projection `A` onto
`M ⊗ F` have small denominators. Suppose that there are more than `τ (u + 6000)` of them. Then
there is a slice isogeny (`IsSliceIsogeny`) between some `g i` and `g j`, `i ≠ j`. In particular,
a rational `β` with
`(g i) β (g j)⁻¹ ∈ GL(ℤ̂)` commutes with `A`, and its displacement algebra nearly commutes with the
mark modulo the primes up to `τ u` that do not divide some positive
`N ≤ 2 ^ τ (s + 2 * 10 ^ 9 + 10)`. These are most of them if `u` is far beyond this index.

The point is that the number of shifts needed is polynomial in `τ u`, while `d` may be as large as
`2 ^ τ s`: only `log d` enters the count of integral points (`SliceCount`) and the heights in the
determinant (`DeterminantOnPowers`). Read `τ (s + c)` as a polynomial in the degree and
height of `y`, and `τ.dim (s + c)` as an exponent that depends only on the tower (`GrowthScale`).
The numerals count steps of the scale and are not sharp. -/
theorem IsSmall.exists_isSliceIsogeny (h : S.IsSmall σ τ s k) (hM : D.IsNormalisedSubalgebra M y)
    {u d} (le : s + 100 ≤ u) (hd : d ∈ Set.Ioc 0 (2 ^ τ s)) {ι : Type}
    [Fintype ι] {g : ι → _} (den : ∀ i, HasDenominator d (g i)) (shift : ∀ i, S.IsShift k (g i))
    (many : τ (u + 6000) < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ ∃ β, S.IsSliceIsogeny τ s k (τ u) (g i) (g j) β := by
  -- Make the shifts rational maps `a i`, pass to the least slice through many of the `a i y`, apply
  -- `NearlyCommutes` and put `β = (a i)⁻¹ (a j)`. The mark belongs to the lifted point `x`, as it
  -- confines the translates of `x` to small subdomains; `A` belongs to `y`, as the `a i` can be
  -- sorted by `(a i) A (a i)⁻¹`.
  have : Nonempty ι := Fintype.card_pos_iff.1 many.pos
  have hτ := h.isBoundedQuasiSplit.dimAbsorbs_two_pow
  have disc := h.hasSmallSpecialBasePoint.discrLE
  let y' := X.diagonalPoint y
  have hy' : y' ∈ X.datum.domain := (hM.isHodgeMatrix_proj.isHodgeMatrix_tensorOne X).mem
  -- On a *share* `I₀`, a fixed proportion of the indices, the rational shifts `a i` are sorted.
  obtain ⟨a, P, A', I₀, share₀ : IsShare (τ (s + 200)) I₀ _, lattice, sorted⟩ :=
    h.exists_isShare_rational hM shift
  choose aut integral using lattice
  have rational (i) : S.IsShift k (toAdelic (a i)) := by
    simpa using (shift i).mul_left (integral i)
  -- The points `a i y` lie on the slice of `⊤`, so a share `I` of them has a least slice, spanned
  -- by `V`. The ratio `ρ` is the one that `exists_dvd_or_le_of_isFarFromCommutingMod` asks for.
  let ρ := τ (u + 100 + 5000)
  obtain ⟨I, V, p, share, least : X.datum.IsLeastSlice (fun i ↦ a i • y') I V p ρ⟩ :=
    (isNormalisedSubalgebra_top hy').exists_isLeastSlice
      (fun i _ ↦ (slice_top y').ge (ratAct_mem_domain (aut i) hy'))
      (share₀.nonempty Finset.univ_nonempty) (τ.one_le _)
  rw [finrank_top, Module.finrank_fin_fun] at share
  choose reduced carries congr using fun i hi ↦ sorted i (share.subset hi)
  -- Altogether `I` is a share `1 / τ (u + 6000)` of more than `τ (u + 6000)` indices, so it has two
  -- members.
  have ratio_le : τ (s + 200) * ρ ^ X.lieDim ≤ τ (u + 6000) := by
    unfold ρ
    small [(disc.mono le).dim_le, τ.mono (show s + 200 ≤ u + 100 by omega)]
  have total : Fintype.card ι ≤ τ (u + 6000) * I.card :=
    ((share.trans share₀).mono ratio_le).card_le
  have two : 1 < I.card := lt_of_mul_lt_mul_left (by simpa using many.trans_le total) zero_le
  -- By the determinant method, `(a i)⁻¹ V` nearly commutes with the mark for some member `i`.
  have hecke {e i} (pos : 0 < e) (den : HasDenominator e (g i)) : X.datum.IsHecke e (a i) :=
    ⟨pos, aut i, by simpa using (integral i).mul den⟩
  obtain ⟨i, hi, exceptions⟩ : ∃ i ∈ I, ∀ r ≤ τ u, ∀ [Fact r.Prime],
      S.IsFarFromCommutingMod r τ s k (V.comap (a i).1.mulVecLin) →
        r ∣ d ∨ r ≤ τ (s + 2 * 10 ^ 9) :=
    h.exists_dvd_or_le_of_isFarFromCommutingMod hd.2 (fun i ↦ hecke hd.1 (den i)) rational le
      least (Finset.card_pos.1 two.pos) fun i hi ↦
        siegelSet_mono (mod_cast τ.mono (by omega)) (reduced i hi)
  -- Take any other member `j`. The slice isogeny is `β = (a i)⁻¹ (a j)`. Both maps conjugate `A` to
  -- `A'`, and they are congruent modulo `p²`.
  obtain ⟨j, hj, ne⟩ := Finset.exists_mem_ne two i
  let β := (a i)⁻¹ * a j
  -- Siegel's bound: both maps take `y` from the standard Siegel set into that of `P`.
  have base : y' ∈ X.datum.siegelSet 1 (τ (s + 105)) :=
    siegelSet_mono (mod_cast τ.mono (by omega)) <|
      X.diagonalPoint_mem_siegelSet_one h.isSmallNumberField h.mem_siegelSet_one
  have num_le (e he e' he' den den') :
      ∀ l l', ((β.1 - 1).num l l').natAbs ≤ τ (s + 115) * (e * e') ^ 2 :=
    (hecke he den).natAbs_num_inv_mul_sub_one_le (hecke he' den') (disc.mono (by omega)).dim_le base
      (reduced i hi) (reduced j hj)
  refine ⟨i, j, ne.symm, β, {
    aut := mul_mem (inv_mem (aut i)) (aut j)
    integral := by simpa [β, mul_assoc] using (integral i).inv.mul (integral j)
    commute := (carries i hi).units_inv_symm_left.mul_left (carries j hj)
    congr := congr i hi j (share.subset hj)
    natAbs_num_le := num_le
    natAbs_num_le_expSameDim l l' :=
      (num_le d hd.1 d hd.1 (den i) (den j) l l').trans (show _ ≤ 2 ^ _ by small [hd.2])
    dvd_of_isFarFromCommutingMod := ?_ }⟩
  -- The displacement algebra of `β` lies in `(a i)⁻¹ V`, and the exceptional primes divide `N`.
  have G_le : X.datum.displacementAlgebra y' β ≤ V.comap (a i).1.mulVecLin :=
    least.displacementAlgebra_le (aut i) (aut j) (least.mem_slice i hi) (least.mem_slice j hj)
  let N := d * (τ (s + 2 * 10 ^ 9)).factorial
  have N_mem : N ∈ Set.Ioc 0 (2 ^ τ (s + 2 * 10 ^ 9 + 10)) :=
    ⟨by positivity [hd.1], by unfold N; small [hd.2]⟩
  refine ⟨N, N_mem, fun r r_le prime far ↦ ?_⟩
  -- A prime divides `N` if it divides `d` or is at most `τ (s + 2 * 10 ^ 9)`.
  rw [prime.out.dvd_mul, prime.out.dvd_factorial]
  exact exceptions r r_le (far.anti G_le subset_rfl le_rfl)

end CongruenceTower.ToralLift.ToralMark

end HermitianDatum
