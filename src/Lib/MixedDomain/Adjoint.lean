import Lib.MixedDomain.RationalSubalgebra

/-!
# The adjoint representation of a mixed datum

This file defines the integer matrices `adjointRep` by which the automorphisms of a mixed Shimura
datum `M` act on its Lie algebra. The Lie algebra is `P = ℚ w ⊕ 𝔢 ⊕ V ⊕ W`, with
`ad w` equal to `0, 0, 1, 2` on the summands. An automorphism is a linear part `(γ, g)`, invertible
integer matrices on `𝔢` and `V`, followed by a translation, the exponential of a vector of
`4 V_ℤ ⊕ W_ℤ`.

The Hodge cocharacter is equivariant for this action (`Aut.μ_smul`). Conjugation by a diagonal
matrix of powers of `q` makes an automorphism congruent to `1` modulo `q` if its linear part is
(`exists_conj_dilation_modEq_one`). The users include `Lib.MixedDomain.Hom`,
`Lib.MixedDomain.Monodromy` and `New.Mixed.Dichotomy`.

Reference: Gao, Towards the André-Oort conjecture for mixed Shimura varieties, 2017 (arXiv
1310.1302), §2.2, (4.2); Pink, Arithmetical compactification of mixed Shimura varieties, 1990, 2.15
as cited there.
-/

open Matrix Set Complex Submodule

noncomputable section

variable {n : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {M : PolarizedMixedDatum n α β}

namespace PolarizedMixedDatum

variable {R K : Type} [CommRing R] [Field K] {a : M.Aut} {l : α ⊕ α → ℤ} {m : β → ℤ} {q : ℕ}

/-- The matrix of the linear part has the same entries over every ring. -/
theorem Aut.map_linearMatrix : (a.linearMatrix ℤ).map (↑) = a.linearMatrix R := by
  simp [linearMatrix, fromBlocks_map, Function.comp_def]

variable (M R) in
/-- The adjoint action of the automorphism group on `P_R`, for any ring `R`, by matrices in the
standard basis: the linear part, followed by the exponential of `ad (4 l, m)`. The factor `4`
cancels the denominator in the series `1 + ad m + 4 ad l + 8 (ad l)²`. -/
def adjointRep : M.Aut →* Matrix M.Index M.Index R where
  toFun a :=
    let L := M.adMatrix R (.mk 0 0 ((↑) ∘ a.l) 0)
    (1 + M.adMatrix R (.mk 0 0 0 ((↑) ∘ a.m)) + 4 • L + 8 • (L * L)) * a.linearMatrix R
  map_one' := by simp
  map_mul' a b := ext_iff_mulVec.2 fun c : M.LieAlg R => by
    -- The linear part of `a` respects brackets, so it turns the series of `b` into that of
    -- `(l', b.m)`. Multiply the two series and compare the four components.
    set l : _ → R := (↑) ∘ a.l with hl
    let l' : _ → R := a.g.1.map (↑) *ᵥ (↑) ∘ b.l
    have l_eq : (↑) ∘ (a * b).l = l + l' := by
      simp [hl, l', Aut.l_mul, funext_iff, ← intCast_comp_mulVec]
    have m_eq : (↑) ∘ (a * b).m = (↑) ∘ a.m + (↑) ∘ b.m + 8 • M.pairing R l l' := by
      simp [hl, l', Aut.m_mul, funext_iff, ← intCast_comp_mulVec, ← intCast_comp_pairing]
    have moved : a.linearMatrix R *ᵥ LieAlg.mk 0 0 ((↑) ∘ b.l) 0 = LieAlg.mk 0 0 l' 0 := by
      simp [l', Aut.linearMatrix_mulVec]
    simp only [l_eq, m_eq, map_mul, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec,
      mulVec_add, mulVec_smul, adMatrix_mulVec, Aut.linearMatrix_mulVec_lie, moved]
    generalize a.linearMatrix R *ᵥ b.linearMatrix R *ᵥ c = d
    ext1 <;> simp [Aut.linearMatrix_mulVec, mulVec_add, M.pairing_rep_mulVec_comm _ l' l,
      M.pairing_swap l l', -nsmul_eq_mul] <;> module

/-- The matrix of an automorphism has the same integer entries over every ring. -/
theorem map_adjointRep (a : M.Aut) : (M.adjointRep ℤ a).map (↑) = M.adjointRep R a := by
  -- The cast respects sums and products, and it maps `ad l`, `ad m` and the linear part over `ℤ` to
  -- those over `R`.
  change (Int.castRingHom R).mapMatrix _ = _
  simp only [adjointRep, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_add, map_nsmul,
    RingHom.mapMatrix_apply, map_adMatrix, LieAlg.comp_mk]
  simp [Aut.map_linearMatrix, Function.comp_def, ← Pi.zero_def]

/-- Over a field of characteristic zero the series is the exponential of `(4 l, m)`. -/
theorem adjointRep_mulVec [CharZero K] (a : M.Aut) (c : M.LieAlg K) : M.adjointRep K a *ᵥ c =
    M.expAd ((4 : K) • (↑) ∘ a.l) ((↑) ∘ a.m) (a.linearMatrix K *ᵥ c) := by
  -- Compare the four components.
  ext1 <;> simp [adjointRep, ← mulVec_mulVec, add_mulVec, smul_mulVec, mulVec_smul, -nsmul_eq_mul]
  all_goals module

section Adjoint

variable (a) (b c : M.LieAlg ℂ)

/-- The adjoint action on `P_ℂ` preserves the bracket. -/
theorem adjointRep_mulVec_lie :
    M.adjointRep ℂ a *ᵥ ⁅b, c⁆ = ⁅M.adjointRep ℂ a *ᵥ b, M.adjointRep ℂ a *ᵥ c⁆ := by
  simp only [adjointRep_mulVec, a.linearMatrix_mulVec_lie, LieEquiv.map_lie]

theorem adjointRep_linearPart : M.adjointRep ℂ a.linearPart = a.linearMatrix ℂ := by
  -- The translation is zero, so the series `1 + ad m + 4 ad l + 8 (ad l)²` is `1`.
  simp [adjointRep, Aut.linearPart, Aut.linearMatrix, Function.comp_def, ← Pi.zero_def]

/-- **The Hodge cocharacter is equivariant**: the cocharacter of `a • p` is the image of that of `p`
under the adjoint action of `a`. -/
theorem Aut.μ_smul (p : M.Point) : (a • p).μ = M.adjointRep ℂ a *ᵥ p.μ := by
  rw [adjointRep_mulVec, p.μ_eq_expAd, expAd_linearMatrix_mulVec_expAd, Point.μ_eq_expAd]
  congr 1
  simp [linearMatrix_mulVec, mulVec_smul, ofReal_comp_intCast_mulVec, -neg_smul]

/-- The translation by `(4 l, m)` acts on `P_ℂ` by the exponential of `(4 l, m)`. -/
theorem adjointRep_intTranslation (l m) :
    M.adjointRep ℂ (M.intTranslation l m) *ᵥ b = M.expAd ((4 : ℂ) • (↑) ∘ l) ((↑) ∘ m) b := by
  simp [adjointRep_mulVec, Aut.linearMatrix_mulVec, intTranslation]

end Adjoint

/-- The action of an automorphism `a` on the part `ℤ w ⊕ 𝔢` of `P_ℤ` of degree zero for `ad w`: it
keeps the coefficient `t` of the grading element `w`, and acts on the component `x` in `𝔢` by the
automorphism `γ` of the pure datum. -/
theorem adjointRep_mulVec_degree_zero (a : M.Aut) (z : M.LieAlg ℤ) :
    LieAlg.t (M.adjointRep ℤ a *ᵥ z) = z.t ∧
      LieAlg.x (M.adjointRep ℤ a *ᵥ z) = a.γ.1.1 *ᵥ z.x := by
  -- The translation of `a` changes only the components in `V` and `W`. The linear part is left.
  simp [adjointRep, ← mulVec_mulVec, add_mulVec, smul_mulVec, Aut.linearMatrix_mulVec,
    -nsmul_eq_mul]
  rfl

/-- An automorphism with a translation of the form `(4 q l, q² m)` is congruent to `1` modulo `q` if
its linear part `(γ, g)` is. -/
theorem map_adjointRep_eq_one (hl : a.l = q • l) (hm : a.m = q ^ 2 • m)
    (pure : a.γ.1.1.map ((↑) : ℤ → ZMod q) = 1) (level : a.g.1.map ((↑) : ℤ → ZMod q) = 1) :
    (M.adjointRep ℤ a).map ((↑) : ℤ → ZMod q) = 1 := by
  rw [map_adjointRep]
  simp [adjointRep, hl, hm, Aut.linearMatrix, pure, level, Function.comp_def, ← Pi.zero_def]

variable (M) in
/-- The matrix of `t ^ ad w`. It multiplies the summands `R w ⊕ 𝔢`, `V` and `W` of `P`, of degrees
`0`, `1` and `2` for `ad w`, by `1`, `t` and `t²`, as multiplication by `t` does in the fibres.
Conjugation by it rescales translations and does not change linear parts. -/
def dilation (t : R) : Matrix M.Index M.Index R := diagonal (LieAlg.mk 1 1 (t • 1) (t ^ 2 • 1))

theorem dilation_mulVec {t : R} (c : M.LieAlg R) :
    M.dilation t *ᵥ c = LieAlg.mk c.t c.x (t • c.v) (t ^ 2 • c.s) := by
  ext <;> simp [dilation, mulVec_diagonal, LieAlg.mk, LieAlg.t, LieAlg.x, LieAlg.v, LieAlg.s]

theorem isUnit_dilation {t : K} (ne : t ≠ 0) : IsUnit (M.dilation t) := by
  simp [dilation, Pi.isUnit_iff, LieAlg.mk, ne]

/-- Conjugation by `D = dilation q` makes an automorphism `a` congruent to `1` modulo `q` if its
linear part is. Precisely, let `a` act on `𝔢` and on `V` trivially modulo `q`. Then
`D a = u D` for an integer matrix `u ≡ 1 (mod q)`. -/
theorem exists_conj_dilation_modEq_one (pure : a.γ ∈ M.pure.congruenceSubgroup q)
    (level : a.g.1.map ((↑) : ℤ → ZMod q) = 1) :
    ∃ u : Matrix M.Index M.Index ℤ, u.map ((↑) : ℤ → ZMod q) = 1 ∧
      M.dilation (q : ℤ) * M.adjointRep ℤ a = u * M.dilation (q : ℤ) := by
  -- The conjugate `u` has the same linear part, and translates by `4 q l` and `q² m`.
  let u : M.Aut := { a with l := q • a.l, m := q ^ 2 • a.m }
  refine ⟨M.adjointRep ℤ u, map_adjointRep_eq_one rfl rfl pure level,
    ext_iff_mulVec.2 fun z : M.LieAlg ℤ ↦ ?_⟩
  -- Write `a` and `u` as products and compare the four components. A factor `ad l` raises the
  -- degree for `ad w` by one, and `ad m` by two; the dilation multiplies by `q` for each degree.
  have cast {ι : Type} (x : ι → ℤ) : Int.cast ∘ x = x := rfl
  ext1 <;> simp [u, adjointRep, cast, ← mulVec_mulVec, dilation_mulVec, add_mulVec,
    Aut.linearMatrix_mulVec, smul_mulVec, mulVec_smul, -nsmul_eq_mul, -zsmul_eq_mul] <;> module

end PolarizedMixedDatum
