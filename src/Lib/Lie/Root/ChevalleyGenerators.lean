import Mathlib

/-!
# Homomorphisms defined on Chevalley generators

This file constructs a homomorphism of Lie algebras from the images of Chevalley generators. Let `L`
be a finite-dimensional Lie algebra over an algebraically closed field of characteristic zero, with
Cartan subalgebra `H` and Chevalley generators `eᵢ`, `fᵢ`, `hᵢ` (Mathlib's `LieAlgebra.Basis`). Let
elements of a finite-dimensional Lie algebra `M` satisfy the same relations for `[e, f]`, `[h, e]`
and `[h, f]`. Then they are the images of the generators under a homomorphism
(`LieAlgebra.Basis.exists_lieHom_of_chevalley_relations`).

Finite dimension takes the place of Serre's relations. The pairs of generators generate a subalgebra
of `L × M`, and it is a graph because an ideal that meets the Cartan subalgebra in zero is zero, as
a module over the principal `𝔰𝔩₂`. This is used in `Lib.Lie.Root.ChevalleyBasis` and
`Lib.Chevalley.RootSystem.Minuscule`.

Reference: Humphreys, Introduction to Lie Algebras and Representation Theory, 1972 (isomorphism
theorem); Serre's presentation.
-/

open Matrix Module LieModule LieSubalgebra

namespace LieAlgebra.Basis

variable {K L ι : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Fintype ι] [LieRing L]
  [LieAlgebra K L] [FiniteDimensional K L] {H : LieSubalgebra K L} (b : Basis ι H)

omit [IsAlgClosed K] [FiniteDimensional K L] in
/-- Let all simple roots have the value two on `h ∈ H`. Then the eigenvectors of `ad h` for the
eigenvalues `0` and `1` lie in `H`, as the other weights have even nonzero values on `h`. -/
theorem mem_cartan_of_lie_eq_smul {h : H} (two : ∀ i, b.baseSupp i h = 2) {μ : K}
    (small : μ ∈ ({0, 1} : Set K)) {x : L} (eigen : ⁅h, x⁆ = μ • x) : x ∈ H := by
  -- Let `E S` be the sum of the generalised eigenspaces of `ad h` for the eigenvalues in `S`.
  have := b.isLieAbelian_cartan
  let E (S : Set K) := ⨆ μ ∈ S, genWeightSpaceOf L μ h
  have weight {χ : H → K} {S} (mem : χ h ∈ S) : rootSpace H χ ≤ E S :=
    le_iSup₂_of_le _ mem (genWeightSpace_le_genWeightSpaceOf L h χ)
  have roots : b.borelLower ⊔ b.borelUpper ≤ E {0, 1}ᶜ := by
    grw [borelLower_le_biSup, borelUpper_le_biSup]
    refine sup_le ?_ ?_ <;>
    · refine iSup₂_le fun n ne ↦ weight ?_
      have height : ∑ i, n i ≠ 0 := by simpa [funext_iff] using ne
      simp [two, ← Finset.sum_mul]
      norm_cast
      omega
  -- The algebra is the sum of `H` and these root spaces, and eigenspaces are independent.
  have top : H.toLieSubmodule ⊔ (b.borelLower ⊔ b.borelUpper) = ⊤ := by
    simpa [sup_assoc] using b.iSup_cartan_borelLower_borelUpper_eq_top
  have disjoint : Disjoint (E {0, 1}) (E {0, 1}ᶜ) :=
    (iSupIndep_genWeightSpaceOf K H L h).disjoint_biSup_biSup disjoint_compl_right
  have cartan : H.toLieSubmodule = E {0, 1} :=
    eq_of_le_of_inf_le_of_le_sup (b.cartan_eq.trans_le (weight (by simp)))
      (disjoint.le_bot.trans bot_le) (by grw [← roots, top, ← le_top])
  exact cartan.ge <| le_biSup (genWeightSpaceOf L · h) small <|
    (mem_genWeightSpaceOf ..).2 ⟨1, by simp [eigen]⟩

include b in
/-- Let `L` be finite-dimensional with Chevalley generators `b`, over an algebraically closed field
of characteristic zero. An ideal that meets the Cartan subalgebra in zero is zero. -/
theorem eq_bot_of_disjoint_cartan {I : LieIdeal K L}
    (disjoint : Disjoint H.toSubmodule I.toSubmodule) : I = ⊥ := by
  -- Take the `h = ∑ c i • h i` on which all simple roots have the value two. On `I` it does not
  -- have the eigenvalues `0` and `1`.
  classical
  obtain ⟨c, hc⟩ : ∃ c : ι → K, b.A.map (↑) *ᵥ c = 2 := mulVec_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 (by simpa [← Int.cast_det] using b.nondegen.det_ne_zero)) 2
  let h : H := ∑ i, c i • b.h' i
  have two (i) : b.baseSupp i h = 2 := by simpa [h, mulVec, dotProduct, mul_comm] using congr($hc i)
  have zero {x : I} {μ : K} (small : μ ∈ ({0, 1} : Set K)) (eigen : ⁅h.1, x⁆ = μ • x) : x = 0 :=
    Subtype.ext (disjoint.le_bot ⟨b.mem_cartan_of_lie_eq_smul two small congr($eigen.1), x.2⟩)
  -- It belongs to the principal `𝔰𝔩₂`-triple.
  by_contra ne
  have := (LieSubmodule.nontrivial_iff_ne_bot ..).2 ne
  obtain ⟨y, y_ne⟩ := exists_ne (0 : I)
  have bracket (j) : ⁅∑ i, b.e i, b.f j⁆ = b.h j := by
    rw [sum_lie, Fintype.sum_eq_single j (b.lie_e_f_ne · j), (b.sl2 j).lie_e_f]
  have raise (i) : ⁅h.1, b.e i⁆ = 2 • b.e i := by
    simpa [two, two_smul] using (b.baseSupp_apply_smul_e i h).symm
  have lower (i) : ⁅h.1, b.f i⁆ = -(2 • b.f i) := by
    simpa [two, two_smul] using congr(-$(b.baseSupp_apply_smul_f i h)).symm
  have triple : IsSl2Triple h.1 (∑ i, b.e i) (∑ i, c i • b.f i) :=
    { h_ne_zero eq := y_ne (zero (.inl rfl) (by simp [eq]))
      lie_e_f := by simp [lie_sum, bracket, h, h']
      lie_h_e_nsmul := by simp only [lie_sum, raise, Finset.smul_sum]
      lie_h_f_nsmul := by simp [lie_sum, lower, Finset.smul_sum, smul_comm 2] }
  -- Lower a primitive vector of weight `n` by `n / 2` steps, to the weight `0` or `1`.
  obtain ⟨μ, x, -, primitive⟩ := triple.exists_hasPrimitiveVectorWith (R := K) (M := I)
  obtain ⟨n, rfl⟩ := primitive.exists_nat
  refine primitive.pow_toEnd_f_ne_zero_of_eq_nat rfl (n.div_le_self 2)
    (zero ?_ (primitive.lie_h_pow_toEnd_f _))
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd' <;> simp [Nat.mul_add_div]

/-- **Homomorphisms from the images of Chevalley generators.** Let `L` and `M` be
finite-dimensional Lie algebras over an algebraically closed field of characteristic zero, and let
`h`, `e` and `f` in `M` satisfy the Chevalley relations for the Cartan matrix of `b`.
Then some homomorphism `L → M` maps `b.h i`, `b.e i` and `b.f i` to `h i`, `e i` and `f i` for all
`i`. -/
theorem exists_lieHom_of_chevalley_relations {M : Type*} [LieRing M] [LieAlgebra K M]
    [FiniteDimensional K M] (h e f : ι → M)
    (lie_e_f : ∀ i, ⁅e i, f i⁆ = h i) (lie_e_f_ne : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0)
    (lie_h_e : ∀ i j, ⁅h j, e i⁆ = b.A i j • e i)
    (lie_h_f : ∀ i j, ⁅h j, f i⁆ = -b.A i j • f i) :
    ∃ ρ : L →ₗ⁅K⁆ M, ∀ i, ρ (b.h i) = h i ∧ ρ (b.e i) = e i ∧ ρ (b.f i) = f i := by
  -- The pairs of generators form a basis `d` of the subalgebra `D` of the product that they
  -- generate, and `D` is the graph of the homomorphism.
  have : HasUniqueDiv L := .of_isTorsionFree K L
  let s := Set.range (Function.prod b.e e) ∪ Set.range (Function.prod b.f f)
  let D := lieSpan K (L × M) s
  let p : D →ₗ⁅K⁆ L := (LieHom.fst ..).comp D.incl
  let q : D →ₗ⁅K⁆ M := (LieHom.snd ..).comp D.incl
  have ext {x y : D} (left : p x = p y) (right : q x = q y) : x = y :=
    Subtype.ext (Prod.ext left right)
  let e' (i : ι) : D := ⟨_, subset_lieSpan (.inl ⟨i, rfl⟩)⟩
  let f' (i : ι) : D := ⟨_, subset_lieSpan (.inr ⟨i, rfl⟩)⟩
  let h' (i : ι) : D := ⟨(b.h i, h i), by
    simpa [e', f', ← (b.sl2 i).lie_e_f, ← lie_e_f] using! D.lie_mem (e' i).2 (f' i).2⟩
  have bracket (i) : ⁅e' i, f' i⁆ = h' i := ext (b.sl2 i).lie_e_f (lie_e_f i)
  have raise (i j) : ⁅h' j, e' i⁆ = b.A i j • e' i := ext (b.lie_h_e i j) (lie_h_e i j)
  have lower (i j) : ⁅h' j, f' i⁆ = -b.A i j • f' i := ext (b.lie_h_f i j) (lie_h_f i j)
  have linInd : LinearIndependent K h' := .of_comp p.toLinearMap b.linInd
  let d : Basis ι (lieSpan K D (Set.range h')) :=
    { A := b.A, nondegen := b.nondegen, e := e', f := f', h := h', linInd
      cartan_eq_lieSpan := rfl
      span_ef := by
        convert lieSpan_lieSpan_coe_preimage (R := K) (s := s)
        ext x
        simp [Subtype.ext_iff, s, e', f']
      sl2 i := ⟨linInd.ne_zero i, bracket i, by simp [raise, two_smul], by simp [lower, two_smul]⟩
      lie_h_h i j := by simp [← bracket j, leibniz_lie (h' i), raise, lower]
      lie_h_e := raise
      lie_h_f := lower
      lie_e_f_ne i j ne := ext (b.lie_e_f_ne i j ne) (lie_e_f_ne i j ne) }
  -- The projection `p` is onto, and its kernel misses the Cartan subalgebra, so is zero.
  have onto : p.range = ⊤ := top_unique <| b.span_ef.ge.trans <| lieSpan_le.2 <|
    Set.union_subset (Set.range_comp_subset_range e' p) (Set.range_comp_subset_range f' p)
  have injective : p.ker = ⊥ := d.eq_bot_of_disjoint_cartan <|
    d.coe_cartan_eq_span ▸ Submodule.range_ker_disjoint (f := p.toLinearMap) b.linInd
  -- The inverse of `p`, followed by `q`, is the homomorphism.
  let π : D ≃ₗ⁅K⁆ L := .ofBijective p ⟨p.ker_eq_bot.1 injective, p.range_eq_top.1 onto⟩
  have value (x : D) : q (π.symm (p x)) = q x := congrArg q (π.symm_apply_apply x)
  exact ⟨q.comp π.symm.toLieHom, fun i ↦ ⟨value (h' i), value (e' i), value (f' i)⟩⟩

end LieAlgebra.Basis
