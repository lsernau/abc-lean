import Lib.Abelian.Galois.Zarhin
import New.Shimura.CMTorsion.Antilinear

/-!
# Gluing a torus to its complex conjugate

This is the main step in bounding torsion over `K ℚ^cm`, the compositum of a number field `K` with
all CM fields; the plan of the folder and its glossary are in `CMTorsion.Main`. Let `c` be complex
conjugation. If an automorphism `g` of `ℂ` and `c g c` both fix `K`, they agree on `K ℚ^cm`, and
only this is used.

Let `X` be a polarised complex torus with lattice `ℤ^κ`, in use an abelian variety over `K`. Let
`H ≤ Aut ℂ` have finite index, and let `g` and `c g c` fix `X` with its polarisation for all
`g ∈ H`, so that they act on its torsion. Let `n ℤ^κ ≤ D ≤ ℤ^κ`, and let `R` be the group of the
points `a / n`, `a ∈ D`. **Gluing lemma** (`IsRiemannForm.exists_exponent_le_of_conj_eq`):
if both actions keep `R` and agree on it, then some `N ≥ 1` kills `R`, and `N` is at most polynomial
in the index, whatever `n` is. An example is `R = ⟨P⟩` for a torsion point `P ∈ E(ℚ)` of an elliptic
curve and `H = Aut ℂ`; then the order of `P` is bounded, as in Mazur's theorem.

**Idea.** The conjugate torus `X̄` has the lattice of `X` and the opposite complex structure, and
`g` acts on it as `c g c` does on `X`. Let `L` consist of the periods `(x, y)` of `X̄ × X` with
`x ∈ D` and `x ≡ y` modulo `n`. As the two actions keep `D` and agree on it modulo `n`, the group
`H` fixes the cover `Y` with lattice `L` and the pulled-back polarisation. Its degree grows with
`n`, but Zarhin's trick makes `Y` a factor of a principally polarised torus that `H` fixes too. The
linear map `(x, y) ↦ (0, n y)` and the antilinear map `(x, y) ↦ (0, n x)` keep `L` and are congruent
modulo `n L`. By `CMTorsion.Antilinear`, applied on `Y`, a bounded multiple `N` of the linear map is
then divisible by `n`. So `(0, N x)` lies in `L` for all `x ∈ D`, that is, `N x ≡ 0` modulo `n`.
-/

open Matrix Module ProfiniteInt SiegelSpace

variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ}

/-- Let `D` be a lattice between `n ℤ^κ` and `ℤ^κ`. There is a nonsingular integer matrix `δ` with
`D ⊆ δ ℤ^κ` and the following property. Let two matrices `U` and `U'` over `ℤ̂` keep `D` and agree
on it modulo `n` (`MulVecModEq n U a a'` says `U a ≡ a'` modulo `n`). Then `δ` divides `U' δ` on
the left, and `U δ = U' δ + n W` for a matrix `W`. The proof takes for `δ` a basis of `D`. -/
theorem AddSubgroup.exists_basis_mul_eq_mul [NeZero n] (D : AddSubgroup (κ → ℤ))
    (multiple : ∀ a, n • a ∈ D) :
    ∃ δ : Matrix κ κ ℤ, δ.det ≠ 0 ∧ (∀ a ∈ D, ∃ b, δ *ᵥ b = a) ∧
      ∀ U U' : Matrix κ κ ProfiniteInt,
        (∀ a ∈ D, ∃ a' ∈ D, MulVecModEq n U a a' ∧ MulVecModEq n U' a a') →
          δ.map (↑) ∣ U' * δ.map (↑) ∧ ∃ W, U * δ.map (↑) = U' * δ.map (↑) + n • W := by
  -- A basis `δ` of `D` divides the matrices whose columns lie in `D`, such as `n`.
  obtain ⟨δ, range_eq⟩ := exists_range_mulVecLin_eq D.toIntSubmodule
  have dvd_iff {A} : δ ∣ A ↔ ∀ k, A.col k ∈ D := by
    simp only [dvd_def, exists_eq_mul_iff_forall_col_mem, range_eq]
    rfl
  have δ_dvd : δ ∣ n :=
    dvd_iff.2 fun k ↦ by simpa only [← nsmul_one] using! multiple ((1 : Matrix κ κ ℤ).col k)
  have det_ne : δ.det ≠ 0 := det_ne_zero_of_dvd_intCast (NeZero.ne (n : ℤ)) (mod_cast δ_dvd)
  refine ⟨δ, det_ne, range_eq.ge, fun U U' stable ↦ ?_⟩
  -- Let `e` read integer matrices over `ℤ̂`. Both `U` and `U'` send the column `k` of `δ` to some
  -- `a k ∈ D` modulo `n`, so `U δ ≡ U' δ ≡ A` for the matrix `A` with these columns.
  let e : Matrix κ κ ℤ →+* Matrix κ κ ProfiniteInt := (Int.castRingHom _).mapMatrix
  change e δ ∣ U' * e δ ∧ ∃ W, U * e δ = U' * e δ + n • W
  choose a mem image image' using fun k ↦ stable _ (dvd_iff.1 dvd_rfl k)
  let A := (of a)ᵀ
  have congruent {V} (image : ∀ k, MulVecModEq n V (δ.col k) (a k)) :
      ∃ C, V * e δ = e A + n • C := by
    refine map_reduce_eq_iff.1 (Matrix.ext fun i k ↦ ?_)
    simpa [e, A, Matrix.mul_apply, mulVec, dotProduct] using congrFun (image k) i
  obtain ⟨C, U_eq : U * e δ = e A + n • C⟩ := congruent image
  obtain ⟨C', U'_eq : U' * e δ = e A + n • C'⟩ := congruent image'
  rw [U_eq, U'_eq]
  refine ⟨?_, C - C', by module⟩
  -- And `δ` divides `A`, whose columns lie in `D`, and `n`.
  have dvd_A : e δ ∣ e A := map_dvd e (dvd_iff.2 mem)
  have dvd_n : e δ ∣ n := by simpa using map_dvd e δ_dvd
  simpa using dvd_A.add (dvd_n.mul_right C')

variable {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {H : Subgroup (ℂ ≃+* ℂ)} {σ : GrowthScale}
  {s d : ℕ} (hE : IsRiemannForm j E) (hσ : σ.DimAbsorbs (2 ^ ·))
  (index : H.index ∈ Set.Icc 1 (σ s)) (ack_le : ack 5 (ack 5 (d + 80)) ≤ σ.dim s)
include hE hσ index ack_le

/-- **Extension to any polarisation** of `Siegel.exists_nsmul_eq_nsmul_of_isAntilinearMod`, by
Zarhin's trick. Let each automorphism `g` in a group `H ≤ Aut ℂ` of index at most `σ s` fix the
torus with complex structure `j` and Riemann form `E`: `IsTorusMarking g j E j E U` says that `g`
carries `(j, E)` to `(j, E)` and acts on the torsion by the matrix `U`. Let the endomorphism `φ` be
congruent modulo `n` to an antilinear map. Then some `1 ≤ N ≤ σ (s + 140 d)` makes `N φ`
divisible by `n`, where `d` bounds the dimension `4 · #κ` of the Zarhin model (in this file `d` is
never a degree). The bound and the
hypotheses on the scale `σ` are those of the principal case in dimension `d`; neither `n` nor the
degree of `E` enters. -/
theorem IsRiemannForm.exists_nsmul_eq_nsmul_of_isAntilinearMod
    (card_le : 4 * Fintype.card κ ≤ d) (acts : ∀ g ∈ H, ∃ U, IsTorusMarking g j E j E U) {φ}
    (hφ : IsAntilinearMod j n φ) :
    ∃ N ∈ Set.Icc 1 (σ (s + 140 * d)), ∃ z, N • φ = n • z := by
  -- The group fixes the Zarhin model, on which this is known. The torus is a factor of it.
  obtain ⟨Z⟩ := hE.nonempty_zarhinModel
  have fixes : H ≤ Z.periodMatrix.levelStabilizer 1 := fun g hg ↦ by
    obtain ⟨U, hU⟩ := acts g hg
    obtain ⟨v, hv, -⟩ := Z.exists_isMarking hU
    exact ⟨v, hv, Subsingleton.elim ..⟩
  obtain ⟨N, hN, y, eq : N • (Z.incl * φ * Z.proj) = n • y⟩ :=
    Siegel.exists_nsmul_eq_nsmul_of_isAntilinearMod (by simpa using card_le) Z.isReduced hσ ack_le
      (Subgroup.index_mem_Icc_of_le fixes index)
      (hφ.mul_mul Z.isComplexTorusHom_incl Z.isComplexTorusHom_proj)
  refine ⟨N, hN, Z.proj * y * Z.incl, ?_⟩
  simpa [← Matrix.mul_assoc, Matrix.mul_assoc _ Z.proj, Z.proj_mul_incl, -nsmul_eq_mul] using
    congr(Z.proj * $eq * Z.incl)

/-- **Gluing lemma.** A group `R` of `n`-torsion points on which `g` and `c g c` agree, for complex
conjugation `c` and all `g` in a group `H ≤ Aut ℂ` of finite index, is killed by some `N ≥ 1` that
is bounded in terms of the index and the dimension, whatever `n` is.

The torus has the complex structure `j` and the Riemann form `E`, and `R` consists of the points
`a / n` with `a` in a lattice `D ⊇ n ℤ^κ`. By `real`, both `g` and `c g c` fix the torus, with
matrices `U` and `U'` on its torsion (`IsTorusMarking`), and `U a ≡ U' a ≡ a'` modulo `n` for some
`a' ∈ D`. If `H` has index at most `σ s` and `8 · #κ ≤ d`, then `N D ⊆ n ℤ^κ` for some
`1 ≤ N ≤ σ (s + 140 d)`. Here `σ` is a `GrowthScale` that grows fast enough for `d` (`hσ`,
`ack_le`); the bound is that of `exists_nsmul_eq_nsmul_of_isAntilinearMod` in rank `2 · #κ`. -/
theorem IsRiemannForm.exists_exponent_le_of_conj_eq [NeZero n]
    (card_le : 8 * Fintype.card κ ≤ d) {D : AddSubgroup (κ → ℤ)}
    (multiple : ∀ a, n • a ∈ D) (real : ∀ g ∈ H, ∃ U U', IsTorusMarking g j E j E U ∧
      IsTorusMarking (starRingAut * g * starRingAut) j E j E U' ∧ ∀ a ∈ D, ∃ a' ∈ D,
        MulVecModEq n U a a' ∧ MulVecModEq n U' a a') :
    ∃ N ∈ Set.Icc 1 (σ (s + 140 * d)), ∀ a ∈ D, ∃ b, N • a = n • b := by
  -- Let `δ` be a basis of `D`. The periods `(δ u, δ u + n w)` of `X̄ × X` are those of a cover `Y`,
  -- with the covering map `β` in the coordinates `(u, w)`.
  obtain ⟨δ, det_ne, spans, stable⟩ := D.exists_basis_mul_eq_mul multiple
  let β : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ := .fromBlocks δ 0 δ n
  have β_ne : β.det ≠ 0 := by simp [β, det_ne, ← diagonal_natCast, NeZero.ne n]
  have injective := (bijective_mulVec_map_intCast β_ne).1
  let j₂ := Matrix.fromBlocks (-j) 0 0 j
  obtain ⟨j₁, hβ : IsComplexTorusHom j₁ j₂ β⟩ := exists_isComplexTorusHom_of_det_ne_zero j₂ β_ne
  -- The linear map `(x, y) ↦ (0, n y)` and the antilinear map `(x, y) ↦ (0, n x)` lift to maps `φ`
  -- and `ψ` of `Y`, namely `(u, w) ↦ (0, δ u + n w)` and `(u, w) ↦ (0, δ u)`. They are congruent
  -- modulo `n`.
  let φ : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ := .fromBlocks 0 0 δ n
  let ψ : Matrix (κ ⊕ κ) (κ ⊕ κ) ℤ := .fromBlocks 0 0 δ 0
  have ⟨linear, antilinear⟩ :
      IsComplexTorusHom j₂ j₂ (.fromBlocks 0 0 0 n) ∧
        IsComplexTorusHom j₂ (-j₂) (.fromBlocks 0 0 n 0) := by
    simp [IsComplexTorusHom, j₂, fromBlocks_map, fromBlocks_multiply, fromBlocks_neg,
      Matrix.map_natCast,
      diagonal_natCast, Nat.cast_comm]
  have hφ : IsComplexTorusHom j₁ j₁ φ :=
    hβ.of_mul_left injective (by simpa [β, φ, fromBlocks_multiply] using linear.mul hβ)
  have hψ : IsComplexTorusHom j₁ (-j₁) ψ := hβ.neg_complexStructure.of_mul_left injective
    (by simpa [β, ψ, fromBlocks_multiply] using antilinear.mul hβ)
  have congruent : φ = ψ + n • .fromBlocks 0 0 0 1 := by
    simp [φ, ψ, fromBlocks_smul, fromBlocks_add]
  -- The group `H` fixes `X̄ × X`, as the marking `U'` of `c g c` on `X` is one of `g` on `X̄`. It
  -- fixes `Y` too: in the coordinates `(u, w)` it acts by `(V u, W u + U w)`. So a bounded multiple
  -- `N φ` is divisible by `n`.
  obtain ⟨N, hN, z, divides : N • φ = n • z⟩ := by
    refine ((hE.neg.fromBlocks hE).comap hβ injective).exists_nsmul_eq_nsmul_of_isAntilinearMod
      hσ index ack_le (by grind [Fintype.card_sum]) (fun g hg ↦ ?_)
      ⟨hφ, ψ, _, hψ, congruent⟩
    obtain ⟨U, U', hU, hU', agree⟩ := real g hg
    obtain ⟨⟨V, eq'⟩, W, eq⟩ := stable U U' agree
    refine ⟨.fromBlocks V 0 W U, (hU'.neg_of_conj.fromBlocks hU).comap hβ hβ ?_⟩
    simp [β, fromBlocks_map, fromBlocks_multiply, eq, eq', Matrix.map_natCast, diagonal_natCast,
      Nat.cast_comm]
  -- So `n` divides the block `N δ` of `N φ`.
  have block : N • δ = n • z.toBlocks₂₁ := congrArg toBlocks₂₁ divides
  refine ⟨N, hN, fun a mem ↦ ?_⟩
  obtain ⟨b, rfl⟩ := spans a mem
  exact ⟨z.toBlocks₂₁ *ᵥ b, by rw [← smul_mulVec, block, smul_mulVec]⟩
