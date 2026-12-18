import Lib.Arithmetic.DivisorBound
import New.Period.Translates.Mark
import New.Period.Translates.SliceIsogeny.LeastSlice
import New.Period.Translates.SliceIsogeny.DeterminantOnPowers

/-!
# The algebra of the least slice nearly commutes with the mark

This file is the core of the two translates lemma (`SliceIsogeny.Main`). The *lift* `x` is a point
isogenous to `y` modulo a prime `p`, and the *mark* is a rational matrix on `𝔤 ⊗ F` that commutes
with it (`ToralMark`); think of a CM point of a modular curve and the projection onto its line. A
*shift* is an automorphism, of a large denominator `d`, that conjugates the Galois conjugates of the
mark to matrices of a small denominator `q` (`IsShift`). A *slice* is the part of the domain `𝔛` of
`𝔤 ⊗ F` in `p₀ + V_ℝ`, for a rational subalgebra `V` that `p₀` normalises.

Let the data be small (`IsSmall`), let rational shifts `a i`, with `d` at most exponential in the
data, take `y` into one Siegel set with a bounded constant, and let `V` give the least slice through
the `a i y` (`IsLeastSlice`). Then some `(a i)⁻¹ V` *nearly commutes* with the mark: among the
primes `r` of a range, it is far from commuting with the mark (`IsFarFromCommutingMod`) only modulo
small `r` and divisors of `d` (`exists_dvd_or_le_of_isFarFromCommutingMod`). Otherwise one large
`r ∤ d` is an exception for many `a i` that are congruent modulo `r`. Then the integral
automorphisms act, through their residues modulo `r`, on a space over `𝔽_r` with a subspace `W`
(`IsFarFromCommuting`, `Colour`). Zeros at the translates of `y` spread to the slice
(`LeastSlice`), whose stabiliser fixes no vector of `W` but zero. The translates of a neighbour
of `x` commute with small conjugates of the mark, and what conjugates one of these to another fixes
a nonzero vector of `W`. This contradicts `DeterminantOnPowers`.
-/

open ConjAct Khovanskii Matrix Matrix.GeneralLinearGroup Metric Set FiniteAdele IsUltrametricDist
open scoped Pointwise

noncomputable section

variable {n r : ℕ} [Fact r.Prime]

/-! ### Congruences and conjugates -/

/-- In a nonempty finite family of invertible matrices over `ℚ_r` with the denominator `N`, at
least the fraction `1 / (N² M) ^ n ^ 2` of the members (`IsShare`) have quotients `≡ 1` modulo `M`.
-/
theorem exists_isShare_congruent {ι : Type} {I : Finset ι} (nonempty : I.Nonempty)
    {f : ι → GL (Fin n) ℚ_[r]} {N M : ℕ} (N_pos : 0 < N)
    (bounded : ∀ i, (padicAbs r).IsBoundedWithInverse ‖(N : ℚ_[r])‖⁻¹ (f i)) (pos : 0 < M) :
    ∃ I', IsShare ((N ^ 2 * M) ^ n ^ 2) I' I ∧ ∀ i ∈ I', ∀ i' ∈ I',
      f i' * (f i)⁻¹ ∈ padicCongruenceSubgroup r M := by
  -- Sort the `f i` by their classes modulo `M`.
  obtain ⟨colour, same⟩ := exists_padic_coset_coloring N_pos pos bounded
  obtain ⟨_, -, I', share, eq⟩ := exists_share_common_label_of_cover (Q := .univ)
    (r := fun i c ↦ colour i = c) (K := (N ^ 2 * M) ^ n ^ 2) (by simp) nonempty (by simp)
  exact ⟨I', share, fun i hi i' hi' ↦ same i' i ((eq i' hi').trans (eq i hi).symm)⟩

namespace HermitianDatum

variable {D : HermitianDatum n}

/-- A Hecke map lies in `GL(ℤ_r)` at each prime `r` that does not divide its denominator. -/
theorem IsHecke.isBoundedWithInverse_toPadic {d : ℕ} {a : GL (Fin n) ℚ} (hecke : D.IsHecke d a)
    (not_dvd : ¬ r ∣ d) : (padicAbs r).IsBoundedWithInverse 1 (toPadic r a) := by
  simpa [Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 not_dvd)]
    using hecke.hasDenominator r

namespace CongruenceTower.ToralLift.ToralMark

/-!
### Shifts and the mark

Here `X` is the extension of scalars `𝔤 ⊗ F` to a totally real field. The lift `L` has the point
`L.x`, the prime `L.p` and the identification `L.w` of the level structures of `x` and `y`, and `S`
holds the mark `S.matrix` and the small denominator `S.q`. The point `y` is defined over the number
field `k`. The set `S.galoisOrbit k r` consists of the Galois conjugates of the mark, as `r`-adic
matrices. A Hecke map acts on `y` through its diagonal image `y ⊗ 1` (`diagonalPoint`). *Small*
means at most a term of the growth scale `τ`: read `τ (s + c)` as a polynomial in `τ s`. The offsets
`c` count steps of the proof and are not sharp.
-/

variable {T : D.CongruenceTower} {X : D.WeilRestriction} {σ τ : GrowthScale} {s : ℕ} {y : Fin n → ℝ}
  {L : T.ToralLift y} {M : Submodule ℚ (Fin n → ℚ)} {S : L.ToralMark X M}
  {k : IntermediateField ℚ ℂ} {d : ℕ}

variable (r τ s S k) in
/-- The subspace `V` is *far from commuting with the mark* `S.matrix` modulo the prime `r`: it fails
to commute with the Galois conjugates of the mark in a way that is uniform over all of them
(`IsFarFromCommuting`), with sizes at most `τ.dim (s + 10 ^ 6)`. Otherwise `V` *nearly commutes*
with the mark. Think of this as: the group of `V` commutes modulo `r` with some conjugate of the
mark, or a limit of such; that form is neither proved nor used. If the mark has a single conjugate
`m`, integral at a large `r`, this implies that `exp (ad e)` commutes with `m` modulo `r` for each
integral nilpotent `e ∈ V ⊗ ℚ_r`. For example, in `𝔰𝔩₂ × 𝔰𝔩₂` and for large `r`, the first factor
nearly commutes with the projection onto the line of a semisimple `(0, h)`; the second does not.
The determinant method bounds the primes `r`
modulo which `V` is far from commuting; `FarFromCommuting.Criterion` gives conditions on `V` and on
the conjugates of the mark under which `V` is so at split places. -/
def IsFarFromCommutingMod (V : Submodule ℚ (Fin X.lieDim → ℚ)) : Prop :=
  X.datum.IsFarFromCommuting V (S.galoisOrbit k r) (τ.dim (s + 10 ^ 6))

namespace IsSmall

variable (h : S.IsSmall σ τ s k)
include h

/-- **Hecke images of a point isogenous to `x` commute with small conjugates of the mark.** Let
`τ s` bound the data (`IsSmall`). The
point `x = L.x` commutes with the matrix `S.matrix`. Let `z` be the image of a Galois conjugate of
`x` under an isogeny of denominator `b = L.size` along `u w`, up to the level `d ^ 2 r`
(`heckeNeighbours`), with `u` in the Galois image at `y`, and let `r ≠ p`. This `u` gives a Galois
conjugate `m` of the mark, an `r`-adic matrix. Let the Hecke map `a` of denominator `d` be a shift
(`IsShift`). Then
`a z` commutes with a rational matrix `A` (`IsHodgeMatrix`) of denominator at most `τ (s + 10)`,
which is the conjugate of `m` by `δ a` for some `r`-adic `δ` of level `r`. -/
theorem exists_isHodgeMatrix_eq_conj {z u} (hu : u ∈ T.galoisImage k y)
    (hz : z ∈ T.heckeNeighbours L.p L.size (d ^ 2 * r) (u * L.w) L.x) (ne : r ≠ L.p) :
    ∃ m ∈ S.galoisOrbit k r, ∀ a, X.datum.IsHecke d a → S.IsShift k (toAdelic a) → ∃ A,
      (X.datum.IsHodgeMatrix A (a • X.diagonalPoint z) ∧ A.den ≤ τ (s + 10)) ∧
      ∃ δ ∈ padicCongruenceSubgroup r r, A.map (↑) = toConjAct (δ * toPadic r a) • m := by
  -- Let `z = α x'`, and let `A` be the mark at the conjugate `x'` of `x`. We conjugate it by
  -- `c = a α`. The map `α` is `ν u w u₀⁻¹`, where `u₀` takes the mark to `A` and `ν` is near
  -- `1` away from `p` (see `heckeNeighbours`).
  obtain ⟨φ, x', u₀, marking : T.Marking φ L.x x' u₀, α, hα : D.IsHecke L.size α, z_eq, hν⟩ := hz
  set ν := toAdelic α * (u₀ * (u * L.w)⁻¹).1
  replace hα := X.isHecke_extendHom hα
  -- Write `mark l g` for the conjugate of the mark by the part at `l` of an adelic map `g`.
  let e := X.extendHom FiniteAdele
  let mark (l) [Fact l.Prime] (g : GL (Fin X.lieDim) _) :=
    toConjAct (localPart l g) • S.matrix.map ((↑) : ℚ → ℚ_[l])
  obtain ⟨A, hodge, A_eq : ∀ (l : ℕ) [Fact l.Prime], A.map (↑) = mark l (e u₀.1)⟩ :=
    S.exists_isHodgeMatrix marking
  let m (l) [Fact l.Prime] := mark l (e (u * L.w).1)
  refine ⟨m r, ⟨u, hu, rfl⟩, fun a hecke shift ↦ ?_⟩
  have := NeZero.of_pos hecke.pos
  -- Put `δ = a ν a⁻¹`. Then `c u₀ = δ a u w`, so `c A c⁻¹` is the conjugate of `m l` by `δ a`.
  let c := a * X.extendHom ℚ α
  let δ := toAdelic a * e ν * (toAdelic a)⁻¹
  have ν_eq : e ν = toAdelic (X.extendHom ℚ α) * e (u₀ * (u * L.w)⁻¹).1 := by
    simp [ν, e, toAdelic, X.map_extendHom]
  have same : toAdelic c * e u₀.1 = δ * toAdelic a * e (u * L.w).1 := by
    simp [c, δ, ν_eq, mul_assoc]
  have conj (l : ℕ) [Fact l.Prime] := calc toConjAct (localPart l (toAdelic c)) • A.map (↑)
    _ = mark l (toAdelic c * e u₀.1) := by simp only [A_eq, mark, map_mul, mul_smul]
    _ = toConjAct (localPart l δ) • toConjAct (localPart l (toAdelic a)) • m l := by
      simp only [same, m, mark, map_mul, mul_smul]
  -- Away from `p`, conjugation by `a` lowers the level `d ^ 2 r` of `ν` to `r`.
  have near (l : ℕ) [Fact l.Prime] (off : l ≠ L.p) :
      localPart l δ ∈ padicCongruenceSubgroup l r := by
    have level : toAdelic a * e (away L.p ν) * (toAdelic a)⁻¹ ∈
        FiniteAdele.congruenceSubgroup _ r :=
      hecke.hasDenominator.conj_mem_congruenceSubgroup_of_sq_mul
        (X.extendHom_mem_adelicLevel hν :) hecke.pos
    -- At `l` the map `ν` equals its part away from `p`, also after the extension of scalars `e`.
    have extended : localPart l (e (away L.p ν)) = localPart l (e ν) := by
      simpa only [e, localPart, ← X.map_extendHom] using!
        congr(X.extendHom _ $(localPart_away_of_ne (a := ν) off))
    simpa only [δ, map_mul, extended] using mem_congruenceSubgroup_iff_localPart.1 level l
  -- So `δ` has a small denominator `b`: at `p` those of `a`, `ν` and `a⁻¹` multiply, where `ν` has
  -- that of `α`, and away from `p` it is integral.
  let b := S.q * L.size * S.q
  have ν_den : HasDenominator (L.size * 1) (e ν) :=
    ν_eq ▸ hα.hasDenominator.mul (hasDenominator_extendHom _)
  have den : HasDenominator b δ := fun l _ ↦ by
    obtain rfl | off := eq_or_ne l L.p
    · simpa [δ, b, mul_comm] using (shift.isBounded.mul (ν_den _)).mul shift.isBounded.inv
    · exact (near l off).1.mono <| (one_le_inv₀ (by simp [b, S.q_pos.ne', L.size_pos.ne'])).2
        (norm_natCast_le_one ..)
  refine ⟨c.1 * A * c⁻¹.1, ⟨?_, ?_⟩, _, near r ne, ?_⟩
  · -- The matrix `c A c⁻¹` commutes with `c x' = a z`.
    rw [z_eq, X.diagonal_mulVec_ratAct, ← mul_smul]
    exact hodge.of_semiconjBy (mul_mem hecke.mem hα.mem) (c.mk_semiconjBy A)
  · -- As `a` is a shift, `a (m l) a⁻¹` has the denominator `q`. So `c A c⁻¹` has `b q b`.
    have shifted (l : ℕ) [Fact l.Prime] : (padicAbs l).matrixNorm
        (toConjAct (localPart l (toAdelic a)) • m l) ≤ ‖(S.q : ℚ_[l])‖⁻¹ :=
      shift.norm_mark_le l _ ⟨u, hu, rfl⟩
    have dvd : (c.1 * A * c⁻¹.1).den ∣ b * S.q * b := den_conj_dvd fun l _ ↦ by
      rw [conj, Nat.cast_mul, Nat.cast_mul b, norm_mul, norm_mul, mul_inv, mul_inv]
      exact (den l).matrixNorm_conj_le (shifted l)
    calc _ ≤ b * S.q * b := Nat.le_of_dvd (by positivity [S.q_pos, L.size_pos]) dvd
      _ ≤ τ (s + 10) := by
        unfold b
        small [h.q_le, h.size_le]
  · -- At `r` it is the conjugate of `m r` by `δ a`.
    simpa only [map_mul_ratCast, localPart_toAdelic, map_mul toConjAct, mul_smul] using! conj r

/-! ### The determinant method -/

variable {ι : Type} {a : ι → GL (Fin X.lieDim) ℚ} (d_le : d ≤ 2 ^ τ s)
  (hecke : ∀ i, X.datum.IsHecke d (a i)) (shift : ∀ i, S.IsShift k (toAdelic (a i)))
include d_le hecke shift

omit d_le in
/-- **The marks at congruent Hecke images of a neighbour of `x`.** This supplies the hypothesis
`marks` of `DeterminantOnPowers`. Let `τ s < r` bound the data (`IsSmall`), let `z` be a Hecke
neighbour of `x = L.x` as in `exists_isHodgeMatrix_eq_conj`, and let the Hecke maps `a j` be shifts
(`IsShift`) with `a j ≡ a i` modulo `r` for `j ∈ I`. Then the `a j z` commute with rational matrices
`A j` of denominator at most `τ (s + 10)`. And some Galois conjugate of the mark `S.matrix` has an
integral conjugate `m₀` by `a i`, such that an integer matrix that conjugates some `A j` to some
`A j'` commutes with `m₀` modulo `r`. -/
theorem exists_isHodgeMatrix_commute_of_semiconjBy (lt : τ s < r) {I : Set ι} {i}
    (congr : ∀ j ∈ I, toPadic r (a j) * (toPadic r (a i))⁻¹ ∈ padicCongruenceSubgroup r r)
    {z u} (hu : u ∈ T.galoisImage k y)
    (hz : z ∈ T.heckeNeighbours L.p L.size (d ^ 2 * r) (u * L.w) L.x) :
    ∃ m₀ : Matrix _ _ ℤ_[r],
      m₀.map (algebraMap _ _) ∈ toConjAct (toPadic r (a i)) • S.galoisOrbit k r ∧
      ∃ A : I → Matrix _ _ ℚ, (∀ j : I,
        X.datum.IsHodgeMatrix (A j) (a j • X.diagonalPoint z) ∧ (A j).den ≤ τ (s + 10)) ∧
      ∀ (γ : GL _ ℤ) j j', SemiconjBy (toRat γ).1 (A j) (A j') →
        Commute (γ.map (Int.castRingHom _)).1 (m₀.map PadicInt.toZMod) := by
  -- Let `m` be the conjugate of the mark at `z`. Each `a j z` commutes with a small matrix `A j`,
  -- the conjugate of `m` by some `δ j (a j)` with `δ j ≡ 1`.
  have ne : r ≠ L.p := ((L.p_le.trans h.size_le).trans_lt lt).ne'
  obtain ⟨m, hm, marks⟩ := h.exists_isHodgeMatrix_eq_conj hu hz ne
  choose A hodge δ hδ conj using fun j : I ↦ marks (a j) (hecke j) (shift j)
  -- With `b = a i`, the matrix `m₀ = b m b⁻¹` has the denominator `q < r`, so it is integral.
  set b := toPadic r (a i)
  have q_unit : ‖(S.q : ℚ_[r])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 <|
    Nat.coprime_of_lt_prime S.q_pos.ne' (h.q_le.trans_lt lt) Fact.out
  have integral : (padicAbs r).matrixNorm (toConjAct b • m) ≤ 1 := by
    simpa [q_unit] using (shift i).norm_mark_le r m hm
  obtain ⟨m₀, m_eq⟩ : ∃ m₀ : Matrix _ _ ℤ_[r], toConjAct b • m = m₀.map (algebraMap _ _) :=
    ⟨fun _ _ ↦ ⟨_, ((padicAbs r).le_matrixNorm ..).trans integral⟩, rfl⟩
  refine ⟨m₀, ⟨m, hm, m_eq⟩, A, hodge, fun γ j j' moves ↦ ?_⟩
  -- The map `δ j (a j) b⁻¹ ≡ 1` takes `m₀` to `A j`. So `A j` is an integral matrix `B j` with the
  -- residue of `m₀`.
  have lift (j : I) : ∃ B : Matrix _ _ ℤ_[r], B.map (algebraMap _ ℚ_[r]) = (A j).map (↑) ∧
      B.map PadicInt.toZMod = m₀.map PadicInt.toZMod := by
    have takes : (A j).map (↑) =
        toConjAct (δ j * (toPadic r (a j) * b⁻¹)) • m₀.map (algebraMap _ ℚ_[r]) := by
      simp [conj j, ← m_eq, mul_smul]
    exact takes ▸ exists_map_toZMod_eq (mul_mem (hδ j) (congr _ j.2)) m₀
  choose B B_eq residue using lift
  -- The equation `γ (A j) = (A j') γ` holds over `ℤ_r`. Reduce it modulo `r`.
  have over_int : SemiconjBy (γ.map (Int.castRingHom ℤ_[r])).1 (B j) (B j') :=
    Matrix.map_injective (f := algebraMap _ ℚ_[r]) Subtype.val_injective <| by
      simpa [B_eq] using! (moves.map (Rat.castHom ℚ_[r]).mapMatrix).eq
  simpa [residue, Function.comp_def] using! over_int.map PadicInt.toZMod.mapMatrix

section

variable (not_dvd : ¬ r ∣ d) {I : Set ι} {i}
  (congr : ∀ j ∈ I, toPadic r (a j) * (toPadic r (a i))⁻¹ ∈ padicCongruenceSubgroup r r)
  {V p₀} (hV : X.datum.IsSliceDirection V p₀) (spreads : X.datum.ForcesVanishing 1
    (Zariski.orbit (X.datum.congruenceSubgroup r) ((fun j ↦ a j • X.diagonalPoint y) '' I))
    (X.datum.slice V p₀))
  (far : S.IsFarFromCommutingMod r τ s k (V.comap (a i).1.mulVecLin))
include not_dvd congr hV spreads far

/-- **The determinant method bounds the primes modulo which the algebra of a slice is far from
commuting with the mark.** Let `τ s` bound the data (`IsSmall`), let
`d ≤ 2 ^ τ s`, and let the prime `r ≤ 2 ^ τ s` not divide `d`. Let the Hecke maps `a i` of
denominator `d` be shifts (`IsShift`), with `a j ≡ a i` modulo `r` for `j ∈ I`. Let the slice
`𝔛 ∩ (p₀ + V_ℝ)` span `V` (`IsSliceDirection`). Suppose that a form of weight `l` vanishes on the
slice as soon as it has zeros of order `l + 1` on the orbits `Γ(r) a j y`, `j ∈ I`
(`ForcesVanishing`). If `(a i)⁻¹ V` is far from commuting with the mark modulo `r`
(`IsFarFromCommutingMod`), then `r ≤ τ (s + 10 ^ 9)`. -/
theorem le_of_isFarFromCommutingMod_of_le (r_le : r ≤ 2 ^ τ s) : r ≤ τ (s + 10 ^ 9) := by
  -- We may assume `τ s < r`. We check the hypotheses of the determinant method
  -- (`le_of_forcesVanishing`) for the maps `a j`, `j ∈ I`, at the step `t` of the scale.
  -- The facts below bear the names of these hypotheses.
  obtain small | lt := le_or_gt r (τ s)
  · exact small.trans (τ.mono le_self_add)
  rw [image_eq_range] at spreads
  let t := s + 10 ^ 6
  -- As `r ∤ d`, the map `a i` lies in `GL(ℤ_r)`. So `V` is far from commuting with the conjugates
  -- of the marks by `a i`: there is a representation `ρ` of `GL(𝔽_r)` with a subspace `W` in which
  -- the elements `g c` of the elementary group of `V` have no fixed vector, while the centraliser
  -- of each mark has one.
  obtain ⟨θ, A, _, _, ρ, W, g, card, elementary, g_free, vectors⟩ :
      X.datum.IsFarFromCommuting V (toConjAct (toPadic r (a i)) • S.galoisOrbit k r) (τ.dim t) :=
    far.conj (hecke i).mem ((hecke i).isBoundedWithInverse_toPadic not_dvd)
  -- Integral maps act through their residues `π`, and some `γ c` that keep the slice act as the
  -- `g c`. So they fix no vector of `W` but zero, and their `r`-th powers act trivially.
  let π := (GeneralLinearGroup.map (Int.castRingHom (ZMod r))).comp X.datum.aut.subtype
  have lift (c) : ∃ γ ∈ MulAction.stabilizer X.datum.aut (X.datum.slice V p₀),
      (g c).map PadicInt.toZMod = π γ :=
    hV.exists_map_eq_map_toZMod (elementary c).1
  choose γ keeps γ_eq using lift
  have free : ∀ w ∈ W, (∀ c, ρ.comp π (γ c) w = w) → w = 0 := by simpa only [γ_eq] using! g_free
  have order (c) : ρ.comp π (γ c) ^ r = 1 := by simp [← γ_eq, ← map_pow ρ, (elementary c).2]
  have level : X.datum.congruenceSubgroup r ≤ (ρ.comp π).ker :=
    fun γ hγ ↦ by simp [show π γ = 1 from Units.ext hγ]
  -- Zeros at the set `Z` of Hecke neighbours of `x` force a zero at `y`.
  have := NeZero.of_pos (hecke i).pos
  let Z := ⋃ u ∈ T.galoisImage k y, T.heckeNeighbours L.p L.size (d ^ 2 * r) (u * L.w) L.x
  obtain ⟨v, _, good, hy, transfers⟩ := L.exists_transfersVanishing
  have liouville : T.ForcesZeroAt (τ t) Z ⟨y, hy⟩ :=
    transfers.forcesZeroAt L.size_pos good h.size_le h.degreeHeightLE
      (τ.le_size_of_level_le (s := s + 10) (by small) (by omega))
  -- At `z ∈ Z` take the vector `w` of `m₀`: what commutes with `m₀` modulo `r` fixes it.
  have marks (z) (hz : z ∈ Z) : ∃ w ∈ W, w ≠ 0 ∧ ∃ A : _ → Matrix _ _ ℚ,
      (∀ j : I, X.datum.IsHodgeMatrix (A j) (a j • X.diagonalPoint z) ∧ (A j).den ≤ τ t) ∧
      ∀ (γ : X.datum.aut) j j', SemiconjBy (toRat γ.1).1 (A j) (A j') → ρ.comp π γ w = w := by
    obtain ⟨u, hu, hz⟩ := mem_iUnion₂.1 hz
    obtain ⟨m₀, hm₀, A, hodge, commute⟩ :=
      h.exists_isHodgeMatrix_commute_of_semiconjBy hecke shift lt congr hu hz
    obtain ⟨w, mem, ne, fixed⟩ := vectors m₀ hm₀
    exact ⟨w, mem, ne, A, fun j ↦ (hodge j).imp_right (·.trans (τ.mono (by omega))),
      fun γ j j' moves ↦ fixed _ (commute γ j j' moves)⟩
  -- The size conditions persist from the step `s` to `t`.
  have crude {a} (le : a ≤ 2 ^ τ s) : a ≤ 2 ^ τ t := τ.le_two_pow_of_le_two_pow le le_self_add
  have den (j : I) : a j ∈ X.datum.autDenLE (2 ^ τ t) := (hecke j).mem_autDenLE (crude d_le)
  have bound : r ≤ τ (t + 2 * 10 ^ 8 + 100) :=
    (h.isBoundedQuasiSplit.mono le_self_add).le_of_forcesVanishing
      (h.isSmallNumberField.mono le_self_add) den (crude r_le) level liouville
      ⟨self_mem_slice hV.mem, hV.mem⟩ spreads keeps order free card marks
  exact bound.trans (τ.mono (by omega))

/-- In the setting of `le_of_isFarFromCommutingMod_of_le`, each prime `r ∤ d` modulo which
`(a i)⁻¹ V` is far from commuting with the mark is at most `τ (s + 2 * 10 ^ 9)`: the condition
`r ≤ 2 ^ τ s` can be dropped. -/
theorem le_of_isFarFromCommutingMod : r ≤ τ (s + 2 * 10 ^ 9) := by
  -- Each larger scale `υ` with the exponents of `τ` and with `r ≤ 2 ^ υ s` bounds `r`.
  have bound (υ : GrowthScale) (dim_eq : υ.dim = τ.dim) (le : τ s ≤ υ s) (r_le : r ≤ 2 ^ υ s) :
      r ≤ υ (s + 10 ^ 9) :=
    (h.of_le dim_eq le).le_of_isFarFromCommutingMod_of_le (by grw [d_le, le]) hecke shift not_dvd
      congr hV spreads (by rwa [IsFarFromCommutingMod, dim_eq]) r_le
  -- This bound is a polynomial in `τ s` and `log r`, so `log r` can be dropped.
  have small : r ≤ τ (s + 10 ^ 9 + 100) :=
    GrowthScale.le_of_forall_card_divisors_le_imp_le h.isBoundedQuasiSplit.dimAbsorbs_ack_four
      fun υ dim_eq le r_le _ ↦ bound υ dim_eq le r_le
  exact small.trans (τ.mono (by omega))

end

omit [Fact r.Prime] in
/-- **The algebra of the least slice nearly commutes with the mark.** This is the main result of the
file. Let `τ s` bound the data (`IsSmall`), and let `u ≥ s + 100`. Let the Hecke
maps `a i`, `i ∈ I`, of denominator `d ≤ 2 ^ τ s` be shifts (`IsShift`) and take `y` into the Siegel
set of one basis `P` with the constant `τ (u + 100)`. Let the slice `𝔛 ∩ (p₀ + V_ℝ)` span `V`,
contain the points `a i y` and lie in each slice that contains a proportion `1 / τ (u + 5100)` of
them (`IsLeastSlice`). Then for some `i ∈ I`, each prime `r ≤ τ u` modulo which `(a i)⁻¹ V` is far
from commuting with the mark (`IsFarFromCommutingMod`) divides `d` or is at most
`τ (s + 2 * 10 ^ 9)`. -/
theorem exists_dvd_or_le_of_isFarFromCommutingMod {u} (le : s + 100 ≤ u) {I V p₀ P}
    (least : X.datum.IsLeastSlice (fun i ↦ a i • X.diagonalPoint y) I V p₀ (τ (u + 100 + 5000)))
    (nonempty : I.Nonempty)
    (reduced : ∀ i ∈ I, a i • X.diagonalPoint y ∈ X.datum.siegelSet P (τ (u + 100))) :
    ∃ i ∈ I, ∀ r ≤ τ u, ∀ [Fact r.Prime],
      S.IsFarFromCommutingMod r τ s k (V.comap (a i).1.mulVecLin) →
        r ∣ d ∨ r ≤ τ (s + 2 * 10 ^ 9) := by
  -- Otherwise one prime `r` is an exception for all `i` in a fraction `I₁` of `I` (`IsShare`).
  by_contra! each
  obtain ⟨r, r_le : r ≤ τ u, I₁, share₁, at_r⟩ := exists_share_common_label_of_cover
    (Q := Iic _) (K := τ u + 1) each nonempty (by simp [encard_Iic])
  obtain ⟨i₀, hi₀⟩ := share₁.nonempty nonempty
  obtain ⟨_, -, not_dvd, large : τ (s + 2 * 10 ^ 9) < r⟩ := at_r i₀ hi₀
  -- On a fraction `I₂` of `I₁` the shifts are congruent modulo `r`.
  have integral (i) := (hecke i).isBoundedWithInverse_toPadic not_dvd
  obtain ⟨I₂, share₂, congr⟩ :=
    exists_isShare_congruent ⟨i₀, hi₀⟩ one_pos (by simpa using integral) large.pos
  obtain ⟨i, hi⟩ := share₂.nonempty ⟨i₀, hi₀⟩
  -- Zeros on the orbits of level `r` of their points spread to the least slice, as `I₂` is a large
  -- enough fraction of `I`.
  have hτ := h.isBoundedQuasiSplit.dimAbsorbs_two_pow
  have disc := h.hasSmallSpecialBasePoint.discrLE.mono le
  have share : IsShare (τ (u + 100)) I₂ I :=
    (share₂.trans share₁).mono (by small [disc.dim_le, hτ])
  have spreads : X.datum.ForcesVanishing 1 _ (X.datum.slice V p₀) :=
    least.forcesVanishing hτ (disc.mono le_self_add)
      (τ.le_two_pow_of_le_two_pow d_le (by omega)) hecke reduced share ⟨i, hi⟩
      ⟨large.pos, by small⟩
  -- So the determinant method bounds `r`, against `large`.
  obtain ⟨_, far, -⟩ := at_r i (share₂.subset hi)
  exact large.not_ge <| h.le_of_isFarFromCommutingMod d_le hecke shift not_dvd
    (congr i hi) least.toIsSliceDirection spreads far

end IsSmall

end CongruenceTower.ToralLift.ToralMark

end HermitianDatum


