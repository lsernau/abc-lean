import New.Period.ToralLift.SelfIsogeny
import New.Period.ToralLift.SmallTorus

/-!
# A torus through Frobenius and a self-isogeny

A self-isogeny and Frobenius can be lifted together if they lie in one torus over `ℚ_p`. This file
finds such a torus, near the standard lattice: it is the centraliser of a regular vector that both
fix. `B` is a point over `𝔽_p` (`PrimeFieldPoint`) with isocrystal `b σ`, and a self-isogeny changes
its frame (basis of the isocrystal) by a matrix `j` that is `1` modulo `p²`. Both `b` and `j` are
automorphisms over `ℚ_p` of `R.hodge`, the split form of the noncompact part of `𝔤`, of dimension
`m`.

The key step is that the centraliser of `b` and `j` fixes no nilpotent `e ≠ 0`
(`eq_zero_of_isNilpotent_of_centralizer`). Otherwise the cocharacter of Morozov's grading for the
line of `e` contracts `e`. Its values at the powers of `p` give infinitely many lattices, no two of
them related by the centraliser. But they belong to isogenous points over `𝔽_p`, and two of these
are related (`PointModP.exists_lt_smul_eq_commute`). It follows that the eigenvalue `1` of each
`b ^ a * j ^ k` is semisimple, so that it fixes a regular vector and is diagonalisable
(`SmallTorus`). Some `b * j ^ i` fixes only what `b` and `j` fix (`exists_eigenbasis`), and its
regular vector gives the torus (`exists_isTorusFrame_near`, the main result).
-/

open Matrix MinusculeChevalleyLattice ChevalleyLattice
open scoped Norms.Elementwise

namespace HermitianDatum.CongruenceTower.DeRhamPrime.PrimeFieldPoint

open PointModP

variable {n m p : ℕ} [Fact p.Prime] {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical]
  {v : PadicPlace p} [T.GoodReduction v] {R : T.DeRhamPrime v m} {y : D.domain} {u : T.K}
  {B : R.PrimeFieldPoint y u}

/-- Matrices over `ℚ_p` commute if they commute over the field of fractions of the Witt vectors. -/
theorem commute_of_map_ofPadic {z z' : GL (Fin m) ℚ_[p]} {Z Z'} (commute : Commute Z Z')
    (eq : z.map (WittVector.ofPadic p v.Residue) = Z)
    (eq' : z'.map (WittVector.ofPadic p v.Residue) = Z') : Commute z z' := by
  subst eq eq'
  exact .of_map (Units.map_injective (map_injective (RingHom.injective _))) commute

/-- **Lattices over `ℚ_p` give isogenous points over `𝔽_p`.** Let `b σ` be the isocrystal of the
point `B` over `𝔽_p`. Let `h` be an automorphism of the split Lie algebra that `σ` fixes, with
`p h⁻¹ b h` integral. This says `p b M ⊆ M` for the lattice `M` spanned by `h`, the analogue of the
condition `p M ⊆ F M ⊆ M` on a Dieudonné module. Then `M` is the lattice of an isogenous point `Q`,
and Frobenius followed by the descent datum of `B` fixes `Q`. -/
theorem exists_isIsogenous_lattice_eq {h : GL (Fin m) v.WittField}
    (mem : h ∈ R.hodge.autGroup v.WittField) (rational : v.frobeniusGL h = h)
    (near : (p : v.WittField) • (h⁻¹ * B.P.matrix * h).1 ∈ v.wittIntegers.matrix) :
    ∃ Q, B.P.IsIsogenous Q ∧ Q.lattice = h ∧ B.descentDatum • Q.frobenius = Q := by
  -- It is the image under `b σ` of the lattice of `γ = b⁻¹ h`, and `p` times it lies in that
  -- lattice.
  let γ := B.P.matrix⁻¹ * h
  have hγ : γ ∈ R.hodge.autGroup _ := mul_mem (inv_mem B.matrix_mem_identityComponent).1 mem
  have image : B.P.matrix * v.frobeniusGL γ = h := by simp [γ, B.frobeniusGL_matrix, rational]
  -- So it has a Hodge frame `g`, and is the lattice of an isogenous point `Q`.
  obtain ⟨g, hg, display, same : (g : v.Lattice m) = ↑(B.P.matrix * v.frobeniusGL γ)⟩ :=
    (isLargeCharacteristic_wittIntegers R.characteristicBound_lt).exists_sigmaConj_mem
      v.irreducible_prime R.hodge.mem_minuscule R.noncompact v.frobenius_mem_wittIntegers
      B.position hγ (by rwa [image, _root_.mul_inv_rev, inv_inv])
  obtain ⟨Q, isogenous : B.P.IsIsogenous Q, lattice⟩ := exists_isIsogenous ⟨hg, display⟩
  rw [same, image] at lattice
  -- Frobenius followed by the descent datum acts on lattices by `σ`, so it fixes `Q`.
  obtain ⟨isogenous', lattice'⟩ := isIsogenous_smul_frobenius isogenous lattice
  exact ⟨Q, isogenous, lattice,
    isogenous.eq_of_lattice_eq isogenous' (by rw [lattice', lattice, rational])⟩

namespace IsSelfIsogeny

variable {η} (self : B.IsSelfIsogeny η) {b j : GL (Fin m) ℚ_[p]}
  (b_eq : b.map (WittVector.ofPadic p _) = B.P.matrix)
  (j_eq : j.map (WittVector.ofPadic p _) = η.frame)
include self

/-- The matrix `j = η.frame` by which a self-isogeny acts on the isocrystal, read as a complex
matrix through the place `v` (`toComplexGL`), lies in the identity component `G(ℂ)` of the
automorphisms of `R.hodge`. -/
theorem mem_identityComponent : v.toComplexGL η.frame ∈ R.hodge.identityComponent ℂ := by
  -- The matrix `j` is over `ℚ_p` and `1` modulo `p ^ 2`, so it is an exponential.
  obtain ⟨j, hj, j_eq⟩ := exists_map_ofPadic_eq_frame .refl .refl self.smul_eq self.commute
  rw [← j_eq, v.toComplexGL_map_ofPadic]
  have small : ‖j.1 - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
    rw [← matrixNorm_padicAbs, ← v.matrixNorm_map_ofPadic]
    simpa [Matrix.map_sub, ← j_eq, v.toComplexGL_map_ofPadic, v.isPadic_abs.apply_prime]
      using! self.congr
  have exponential : j.map v.ofPadic ∈ R.hodge.elementaryGroup ⊤ :=
    R.hodge.isKilling.map_mem_elementaryGroup hj (small.trans_lt Padic.inv_sq_lt_one_div) _
  exact R.hodge.elementaryGroup_le_identityComponent exponential

section

include b_eq j_eq

/-- **Two of the lattices are related by the centraliser.** Let `b σ` be the isocrystal of the point
`B` over `𝔽_p`, and let the self-isogeny `η` act on it by `j`. Let `p b`, `j` and `j⁻¹` map the
lattice spanned by `(τ N)⁻¹` into itself, for automorphisms `τ N` over `ℚ_p`. Then for some `N < N'`
an automorphism `z` that commutes with `b` and `j` maps the lattice of `(τ N')⁻¹` into that of
`(τ N)⁻¹`. -/
theorem exists_lt_commute_norm_le_one {τ : ℕ → GL (Fin m) ℚ_[p]}
    (hτ : ∀ N, τ N ∈ R.hodge.autGroup ℚ_[p])
    (b_le : ∀ N, ‖(p : ℚ_[p]) • (τ N * b * (τ N)⁻¹).1‖ ≤ 1)
    (j_le : ∀ N, (padicAbs p).IsBoundedWithInverse 1 (τ N * j * (τ N)⁻¹)) :
    ∃ N N', N < N' ∧ ∃ z ∈ R.hodge.autGroup ℚ_[p],
      Commute z b ∧ Commute z j ∧ ‖(τ N * z * (τ N')⁻¹).1‖ ≤ 1 := by
  -- The lattices belong to isogenous points over `𝔽_p`, and there are few of these. Let `h N` be
  -- the basis `(τ N)⁻¹`, read over the Witt vectors.
  let ω := WittVector.ofPadic p v.Residue
  let h (N) := (τ N)⁻¹.map ω
  have b_near (N) : (p : v.WittField) • ((h N)⁻¹ * B.P.matrix * h N).1 ∈ v.wittIntegers.matrix := by
    simpa [h, ← b_eq, Matrix.map_smul', -coe_units_inv] using! (map_ofPadic_mem_iff v).2 (b_le N)
  have j_integral (N) : (h N)⁻¹ * η.frame * h N ∈ v.wittIntegers.generalLinear (Fin m) := by
    simpa [h, ← j_eq] using (map_ofPadic_mem_generalLinear_iff v).2 (j_le N)
  -- So the lattice of `h N` is that of an isogenous point `Q N` over `𝔽_p`, and `η` fixes `Q N`.
  have aut (N) : h N ∈ R.hodge.autGroup _ := (inv_mem (hτ N)).map ω
  have rational (N) : v.frobeniusGL (h N) = h N := v.frobeniusGL_eq_self_iff.2 ⟨_, rfl⟩
  choose Q (isogenous : ∀ N, B.P.IsIsogenous (Q N)) (lattice : ∀ N, (Q N).lattice = h N)
    (frobenius : ∀ N, B.descentDatum • (Q N).frobenius = Q N)
    using fun N ↦ exists_isIsogenous_lattice_eq (aut N) (rational N) (b_near N)
  have symmetry (N) : η • Q N = Q N :=
    (isogenous N).smul_eq (lattice N) self.smul_eq (j_integral N)
  -- By the pigeonhole principle some `g` that commutes with the descent datum `φ` and with `η`
  -- takes one of these points to an earlier one. Its frame `z` lies over `ℚ_p`.
  obtain ⟨N, N', later, g, joins : g • Q N' = Q N, with_φ : Commute g B.descentDatum,
      with_η : Commute g η⟩ :=
    exists_lt_smul_eq_commute B.mem_K frobenius symmetry
  obtain ⟨z, hz, eq : z.map ω = g.frame⟩ :=
    exists_map_ofPadic_eq_frame (isogenous N') (isogenous N) joins with_φ
  refine ⟨N, N', later, z, hz, commute_of_map_ofPadic (commute_matrix with_φ) eq b_eq,
    commute_of_map_ofPadic congr(($with_η).frame) eq j_eq, ?_⟩
  -- It takes the one lattice to the other.
  have lattices : (h N : v.Lattice m) = ↑(g.frame * h N') := by
    rw [← lattice, ← joins, lattice_smul, lattice]
    rfl
  refine (map_ofPadic_mem_iff v).1 ?_
  simpa [h, ← eq, mul_assoc, -coe_units_inv] using! (QuotientGroup.eq.1 lattices).1

/-- **No fixed nilpotent element.** Let the isocrystal of the point be `b σ`, and let the
self-isogeny `η` act on it by `j`, for automorphisms `b` and `j` of the split Lie algebra over
`ℚ_p`. The automorphisms that commute with `b` and `j` fix no common nonzero nilpotent element.
This is Tate's argument from the finiteness of an isogeny class. -/
theorem eq_zero_of_isNilpotent_of_centralizer (hb : b ∈ R.hodge.autGroup ℚ_[p])
    (hj : j ∈ R.hodge.autGroup ℚ_[p]) {e}
    (nilpotent : IsNilpotent (R.hodge.ad ℚ_[p] e))
    (central : ∀ z ∈ R.hodge.autGroup ℚ_[p], Commute z b → Commute z j → z.1 *ᵥ e = e) : e = 0 := by
  -- Let `τ` contract `e ≠ 0`. Conjugation by its powers does not raise the norm of what fixes `e`.
  by_contra ne
  have prime : p.Prime := Fact.out
  have large : 2 * (m + 1) + (R.hodge.killing ℤ).det.natAbs < p :=
    R.characteristicBound_lt.trans_le' (by grind [characteristicBound])
  have good : ¬p ∣ (2 * (m + 1)).factorial * (R.hodge.killing ℤ).det.natAbs :=
    prime.not_dvd_mul (prime.dvd_factorial.not.2 (by omega))
      (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.2 R.hodge.isKilling) (by omega))
  have padic : (padicAbs p).IsPadic p := ⟨prime, Fact.out, Padic.norm_p⟩
  obtain ⟨τ, hτ, bounded, shrinks⟩ : ∃ τ ∈ R.hodge.autGroup ℚ_[p],
      (∀ z ∈ R.hodge.autGroup ℚ_[p], z.1 *ᵥ e = e → ∀ N : ℕ, ‖(τ ^ N * z * (τ ^ N)⁻¹).1‖ ≤ ‖z.1‖) ∧
      StrictAnti fun N : ℕ ↦ ‖(τ ^ N).1 *ᵥ e‖ :=
    (padic.hasGoodReductionUpTo m.lt_succ_self good).exists_contraction nilpotent ne
  -- As `b` and `j` commute, both fix `e`. Also `p b`, `j`, `j⁻¹` are integral; so are their
  -- conjugates.
  have commute : Commute b j := commute_of_map_ofPadic (commute_matrix self.commute).symm b_eq j_eq
  have b_le (N : ℕ) : ‖(p : ℚ_[p]) • (τ ^ N * b * (τ ^ N)⁻¹).1‖ ≤ 1 := by
    grw [norm_smul, bounded b hb (central b hb (.refl b) commute), ← norm_smul,
      ← map_ofPadic_mem_iff v]
    simpa [← b_eq, Matrix.map_smul'] using! B.smul_matrix_mem_wittIntegers
  have integral : (padicAbs p).IsBoundedWithInverse 1 j :=
    (map_ofPadic_mem_generalLinear_iff v).1 (j_eq ▸ B.mem_generalLinear self.smul_eq)
  have j_fixes : j.1 *ᵥ e = e := central j hj commute.symm (.refl j)
  have inv_fixes : j⁻¹.1 *ᵥ e = e :=
    central j⁻¹ (inv_mem hj) commute.symm.inv_left (Commute.refl j).inv_left
  simp only [← matrixNorm_padicAbs] at bounded
  have j_le (N : ℕ) : (padicAbs p).IsBoundedWithInverse 1 (τ ^ N * j * (τ ^ N)⁻¹) :=
    ⟨(bounded j hj j_fixes N).trans integral.le,
      by simpa [mul_assoc] using (bounded j⁻¹ (inv_mem hj) inv_fixes N).trans integral.inv_le⟩
  -- Hence `κ = τ ^ N z τ ^ (-N')` is integral for some `z` that fixes `e`.
  obtain ⟨N, N', later : N < N', z, hz, with_b, with_j, le⟩ :=
    self.exists_lt_commute_norm_le_one b_eq j_eq (pow_mem hτ) b_le j_le
  set κ := τ ^ N * z * (τ ^ N')⁻¹
  -- But `κ` takes `τ ^ N' e` to the longer vector `τ ^ N e`.
  refine (shrinks later).not_ge ?_
  calc ‖(τ ^ N).1 *ᵥ e‖
    _ = ‖κ.1 *ᵥ (τ ^ N').1 *ᵥ e‖ := by
        rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, ← mulVec_mulVec,
          central z hz with_b with_j]
    _ ≤ ‖(τ ^ N').1 *ᵥ e‖ := by grw [norm_mulVec_le_mul, le, one_mul]

end

/-- **Frobenius and self-isogenies are semisimple.** Let `b σ` be the isocrystal of the point `B`,
and let the self-isogeny `η` act on it by `j = η.frame`. Read as a complex matrix through `v`, each
`g = b ^ a * j ^ k` is diagonalisable. Its projection onto the eigenspace of `1` takes some vector
`z` with entries in `ℕ` to a vector `x` over `ℚ_p` whose `discriminant` has `p`-adic absolute value
at least `1`. A nonzero discriminant means that `x` is regular semisimple, so `g` fixes such a
vector. -/
theorem isDiagonalizable_and_exists_regular (a k : ℕ) :
    let g := (v.toComplexGL B.P.matrix ^ a * v.toComplexGL η.frame ^ k).1
    g.IsDiagonalizable ∧ ∃ (z : Fin m → ℕ) (x : Fin m → ℚ_[p]),
      g.eigenProj 1 *ᵥ Nat.cast ∘ z = v.ofPadic ∘ x ∧
        1 ≤ v.abs (R.hodge.discriminant (v.ofPadic ∘ x)) := by
  -- The isocrystal and the frame of `η` come from matrices `b` and `j` over `ℚ_p`.
  obtain ⟨b, hb, b_eq⟩ :=
    exists_map_ofPadic_eq B.matrix_mem_identityComponent.1 B.frobeniusGL_matrix
  obtain ⟨j, hj, j_eq⟩ := exists_map_ofPadic_eq_frame .refl .refl self.smul_eq self.commute
  -- The centraliser of `g` contains that of `b` and `j`, so fixes no nilpotent element. Hence `g`
  -- has no Jordan block at `1`.
  have no_block : (b ^ a * j ^ k).1.IsSemisimpleAtOne := by
    refine R.hodge.isKilling.isSemisimpleAtOne (fun e nilpotent central ↦ ?_)
      (mul_mem (pow_mem hb a) (pow_mem hj k))
    exact self.eq_zero_of_isNilpotent_of_centralizer b_eq j_eq hb hj nilpotent
      fun z hz with_b with_j ↦ central z hz ((with_b.pow_right a).mul_right (with_j.pow_right k))
  have inner := mul_mem (pow_mem (map_mem_identityComponent v.ofWittField
    B.matrix_mem_identityComponent) a) (pow_mem self.mem_identityComponent k)
  exact R.hodge.isDiagonalizable_and_exists_regular R.characteristicBound_lt inner
    (by simp [← b_eq, ← j_eq, v.toComplexGL_map_ofPadic, Matrix.map_pow]) no_block

/-- **One element with the common fixed space.** The matrix `b` of the isocrystal and the matrix `j`
of the self-isogeny have a common basis `P` of eigenvectors, with eigenvalues `β` and `d`. For some
`i` we have `β d ^ i = 1` exactly where `β = d = 1`; that is, `b j ^ i` fixes only what `b` and `j`
fix. -/
theorem exists_eigenbasis : ∃ P β d, (v.toComplexGL B.P.matrix).1 = conjDiagonal P β ∧
    (v.toComplexGL η.frame).1 = conjDiagonal P d ∧
      ∃ i : ℕ, ∀ s, β s * d s ^ i = 1 ↔ β s = 1 ∧ d s = 1 := by
  -- The two matrices are diagonalisable and commute.
  set b := (v.toComplexGL B.P.matrix).1
  set j := (v.toComplexGL η.frame).1
  have b_split : b.IsDiagonalizable := by
    simpa [b] using (self.isDiagonalizable_and_exists_regular 1 0).1
  have j_split : j.IsDiagonalizable := by
    simpa [j] using (self.isDiagonalizable_and_exists_regular 0 1).1
  have commute : Commute j b := ((commute_matrix self.commute).map v.toComplexGL).units_val
  obtain ⟨P, ν, eq : ∀ t, ![b, j] t = conjDiagonal P (ν t)⟩ :=
    exists_forall_eq_conjDiagonal_of_commute (A := ![b, j]) (S := .univ)
      (by simp [b_split, j_split]) (by simp [commute, commute.symm])
  -- Two exponents `i < k` give the eigenvalue `1` at the same indices. There `d` is a root of
  -- unity.
  obtain ⟨i, k, lt, same⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun i : ℕ ↦ {s | ν 0 s * ν 1 s ^ i = 1}) fun _ ↦ trivial
  refine ⟨P, ν 0, ν 1, eq 0, eq 1, i, fun s ↦ ⟨fun one ↦ ?_, by simp +contextual⟩⟩
  suffices d_one : ν 1 s = 1 by simpa [d_one] using one
  have root := calc ν 1 s ^ (k - i)
    _ = ν 0 s * ν 1 s ^ k := by rw [← pow_mul_pow_sub _ lt.le, ← mul_assoc, one, one_mul]
    _ = 1 := same.le one
  -- It is also `1` modulo `p ^ 2`.
  refine v.eq_one_of_pow_eq_one (Nat.sub_pos_of_lt lt) root <| calc v.abs (ν 1 s - 1)
    _ ≤ v.abs.matrixNorm (conjDiagonal P (ν 1 - 1)) :=
        abs_le_matrixNorm_of_mem_spectrum (by simp [-map_sub])
    _ ≤ v.abs p ^ 2 := by simpa [← eq, j] using self.congr
    _ < _ := by simpa [v.isPadic_abs.apply_prime] using Padic.inv_sq_lt_one_div (p := p)

/-- **A common torus near the standard lattice.** Let `b` be the matrix of the isocrystal and `j`
that of the self-isogeny, of size `m`. Let the product `A` of their projections onto the eigenspaces
of `1`, which projects onto the vectors fixed by both, have entries of `p`-adic absolute value at
most `p ^ e`. Then for some `ϱ ∈ G(ℂ)` the conjugate `ϱ T₀ ϱ⁻¹` of the split maximal torus
`T₀ = R.hodge.torus ℂ` is defined over `ℚ_p` (`IsTorusFrame`) and contains `j` and `b`, and the
entries of `ϱ` and `ϱ⁻¹` have absolute value at most `p ^ (m² e)`. -/
theorem exists_isTorusFrame_near {e : ℕ} (small : v.abs.matrixNorm
      ((v.toComplexGL B.P.matrix).1.eigenProj 1 * (v.toComplexGL η.frame).1.eigenProj 1) ≤ p ^ e) :
    ∃ ϱ, R.hodge.IsTorusFrame v ϱ ∧ v.inFrame ϱ η.frame ∈ R.hodge.torus ℂ ∧
      v.inFrame ϱ B.P.matrix ∈ R.hodge.torus ℂ ∧
        v.abs.IsBoundedWithInverse (p ^ (m * (e * m))) ϱ := by
  -- The matrix `A` is the projection onto the fixed vectors of some `b j ^ i`.
  obtain ⟨P, β, d, b_eq, j_eq, i, both⟩ := self.exists_eigenbasis
  let A := (conjDiagonal P (β * d ^ i)).eigenProj 1
  have product : (conjDiagonal P β).eigenProj 1 * (conjDiagonal P d).eigenProj 1 = A :=
    eigenProj_conjDiagonal_mul both
  rw [b_eq, j_eq, product] at small
  -- The torus is the centraliser of `A z = ϱ h` for an integer vector `z`.
  obtain ⟨z, x, padic, large⟩ := (self.isDiagonalizable_and_exists_regular 1 i).2
  replace padic : A *ᵥ Nat.cast ∘ z = v.ofPadic ∘ x := by simpa [A, b_eq, j_eq] using padic
  have z_le : v.abs.supNorm (Nat.cast ∘ z) ≤ 1 :=
    (v.abs.supNorm_le_iff zero_le_one).2 fun i ↦ natCast_mem v.ring (z i)
  obtain ⟨ϱ, hϱ, h, regular, image : ϱ.1 *ᵥ h = v.ofPadic ∘ x, near⟩ :=
    exists_mulVec_eq_of_one_le_abs_discriminant R.characteristicBound_lt (e := e)
      (by grw [← padic, v.abs.supNorm_mulVec_le_of_le small, z_le, mul_one]) large
  -- It contains each `g` whose eigenvalues `χ` are `1` where `β = d = 1`, as `g` fixes `A z`.
  have mem {g χ} (hg : g ∈ R.hodge.identityComponent ℂ) (eq : g.1 = conjDiagonal P χ)
      (one : ∀ s, β s = 1 → d s = 1 → χ s = 1) : ϱ⁻¹ * g * ϱ ∈ R.hodge.torus ℂ := by
    have fixes : g.1 * A = A := by
      simp only [eq, A, eigenProj, applyFun_conjDiagonal, ← map_mul]
      exact congrArg _ (funext fun s ↦ by simp +contextual [Pi.single_apply, both, one])
    exact conj_mem_torus_of_mulVec_eq hϱ hg regular (by rw [image, ← padic, mulVec_mulVec, fixes])
  exact ⟨ϱ, isTorusFrame_of_mulVec_eq hϱ regular image,
    mem self.mem_identityComponent j_eq fun _ _ d_one ↦ d_one,
    mem (map_mem_identityComponent _ B.matrix_mem_identityComponent) b_eq fun _ β_one _ ↦ β_one,
    near⟩

end IsSelfIsogeny

end HermitianDatum.CongruenceTower.DeRhamPrime.PrimeFieldPoint
