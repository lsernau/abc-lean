import Lib.Definable.Degeneration
import Lib.GeometricField.Place
import Lib.Hermitian.SpecialPoint.SplittingField
import New.Period.Denominator.Envelope.ResidueCharZero

/-!
# An approximate form of the theorem of Borel and Tits

Borel and Tits attach a canonical parabolic subgroup to a unipotent subgroup. Here the input is
a projection with large entries, and the result holds up to small errors. `L` is a semisimple Lie
algebra on `ℤⁿ`, `K` an algebraically closed field of characteristic zero with a nonarchimedean
absolute value `v`, and norms are sup norms. A *grading* is an element whose adjoint is
diagonalisable with integer eigenvalues, the *degrees*; the degrees of a coweight of a subalgebra
`V` are its eigenvalues on `V`. Sizes are terms `σ t` of a fast growing sequence.

Main result (`Frame.exists_coweight_of_pow_lt_matrixNorm_proj`, used in
`Envelope.OrbitNearParabolic`): the theorem of `ResidueCharZero` holds at any place, with "bounded"
for "integral". Let `W ≤ V` be semisimple and hold a regular coweight `η` of a Chevalley basis
(`Frame`) of `V`. If `η` and the Killing projection onto `V` are bounded, while that onto `W` is
very large, then some coweight lies outside `W`, and its conjugates nearly lie in a parabolic
subalgebra (`OrbitNearParabolic`). Copy Chevalley bases of `V` and `W` to a field of residue
characteristic zero, where bounded numbers become integral (`Lib.Definable.Degeneration`). The
coweight found there is a vector of integers, so makes sense over `K`. To test it on an
automorphism, copy this too.
-/

open Matrix Submodule AbsoluteValue Size Set LieLattice

variable {n m t : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K]
  {v : AbsoluteValue K ℝ} {σ : GrowthScale}

namespace LieLattice

variable [IsAlgClosed K] {V W : Submodule K (Fin n → K)}

/-! ### Copies of Chevalley bases

The set `Γ` pairs numbers of `K` with their *partners* in `K'`. Two numbers are *values of the same
rational function* at level `t` (`SameFraction`), or *correspond*, if one quotient of integer
polynomials of degree and logarithmic height at most `σ t` gives the first at the numbers and the
second at their partners. The pairs *preserve integrality* (`PreservesIntegrality`) if integral
numbers correspond to integral numbers. The tactic `corresponds` follows the sums, products and
quantifiers of a formula, at the cost of a few levels; it reads the sizes and the paired entries
from the context. Terms get some tens of levels and formulas `100`, which is generous, and adding a
matrix to `Γ` costs `11`. -/

section

variable {K' : Type} [Field K'] [IsAlgClosed K'] {Γ Δ : Set (K × K')}
  {φ' : Matrix (Fin n) (Fin m) K'} {w : AbsoluteValue K' ℝ}
  {hv : IsNonarchimedean v} {hw : IsNonarchimedean w}

omit [CharZero K] in
/-- Let `Γ` preserve integrality at a level far above the size of `L`. Then the entries of an
integral automorphism over `K` can be paired with those of an integral automorphism over `K'`, at
the cost of `11` levels. -/
theorem exists_mem_autGroup_sameFraction (size : L.SizeLE (σ t))
    (hΓ : PreservesIntegrality σ (t + 100 + 11) (v.valuationSubring hv) (w.valuationSubring hw) Γ)
    {u} (hu : u ∈ L.autGroup K) (u_le : v.matrixNorm u.1 ≤ 1) : ∃ Δ ⊇ Γ,
      PreservesIntegrality σ (t + 100) (v.valuationSubring hv) (w.valuationSubring hw) Δ ∧
      ∃ u' ∈ L.autGroup K', w.matrixNorm u'.1 ≤ 1 ∧ ∀ i j, SameFraction σ Δ 0 (u i j) (u' i j) := by
  -- Pair the entries of `u` with those of a matrix `A`. It is an injective homomorphism, as `u` is.
  obtain ⟨Δ, sub, hΔ, A, same⟩ := hΓ.exists_matrix u.1 (by small [size.dim_le])
  obtain ⟨hom : L.IsHom L A, injective : Function.Injective A.mulVec⟩ :=
    hΔ.transfer ⟨hu, mulVec_injective_of_isUnit u.isUnit⟩ (size.agree_isHom size same)
  obtain ⟨u', rfl⟩ : IsUnit A := mulVec_injective_iff_isUnit.1 injective
  have u'_le : w.matrixNorm u'.1 ≤ w 1 :=
    hΔ.supNorm_le (fun _ ↦ same _ _) .one (u_le.trans_eq v.map_one.symm)
  exact ⟨Δ, sub, hΔ, u', hom, u'_le.trans_eq w.map_one, same⟩

variable (σ t Γ φ') in
/-- The matrix `φ'` over `K'` is a *copy* of the Chevalley basis `G` over `K`. The finite set `Γ`
pairs each entry of `G` with the entry of `φ'` at the same place, and both sides of `Γ` satisfy the
same integer equations of degree and logarithmic height up to `σ (t + 100)`, while `σ t` bounds the
dimensions and structure constants. The model is the image of `G` under an embedding of fields. As
there, `φ'` is a Chevalley basis of the same type (`IsCopied.copy`). -/
structure Frame.IsCopied (G : L.Frame K V m) : Prop extends L.SizeLE (σ t) where
  /-- The Chevalley lattice of `G` has the same bound. -/
  sizeH : G.H.SizeLE (σ t)
  /-- Both sides of `Γ` satisfy the same equations. -/
  alike : SameSmallRelationsAt σ Γ (t + 100)
  /-- The entries of the two matrices are paired. -/
  same : ∀ i j, SameFraction σ Γ 0 (G.φ i j) (φ' i j)

omit [CharZero K] in
/-- Pairs that preserve integrality at a level far above the size of `L` extend to pairs that copy a
given Chevalley basis, at the cost of `11` levels. -/
theorem Frame.exists_isCopied (G : L.Frame K V m) (size : L.SizeLE (σ t)) (dim_le : n + 3 ≤ σ t)
    {u O O'} (le : t + 100 ≤ u) (hΓ : PreservesIntegrality σ (u + 11) O O' Γ) :
    ∃ Δ ⊇ Γ, PreservesIntegrality σ u O O' Δ ∧ ∃ φ', G.IsCopied t σ Δ φ' := by
  have m_le : m + 3 ≤ σ t := by grw [G.dim_le, dim_le]
  have card : n * m ≤ σ (t + 100) := by small [hΓ.absorbs]
  obtain ⟨Δ, sub, hΔ, φ', same⟩ := hΓ.exists_matrix G.φ (card.trans (σ.mono le))
  exact ⟨Δ, sub, hΔ, φ', size, G.H.sizeLE_dim_add_three.mono m_le, hΔ.of_le le, same⟩

namespace Frame.IsCopied

variable {G : L.Frame K V m} (copied : G.IsCopied t σ Γ φ') {ν μ : Fin G.H.rank → ℤ}
include copied

local notation "V'" => LinearMap.range (mulVecLin φ')

/-- The columns of `φ'` as a Chevalley basis over `K'` of their span `V'`, with the Chevalley
lattice of `G`. The coweights of both bases are indexed by the same integer vectors. -/
abbrev copy : L.Frame K' V' m :=
  have hom := copied.alike.transfer ⟨G.isHom, G.injective⟩
    (copied.agree_isHom copied.sizeH copied.same)
  ⟨G.H, _, hom.1, hom.2, rfl⟩

section

omit [CharZero K]

omit [IsAlgClosed K] [IsAlgClosed K'] in
theorem mono (sub : Γ ⊆ Δ) (alike : SameSmallRelationsAt σ Δ (t + 100)) : G.IsCopied t σ Δ φ' :=
  { copied with alike, same i j := (copied.same i j).mono sub le_rfl }

/-- For an integer vector `ν` with degrees up to `σ t`, the coordinates of the coweights `ν` of `G`
and of its copy are values of one rational function at `Γ` (`SameFraction`). -/
theorem sameFraction_coweight (le : ∀ i, |G.H.degree ν i| ≤ σ t) (i) :
    SameFraction σ Γ (t + 50) (G.coweight ν i) (copied.copy.coweight ν i) := by
  -- The coordinates in the two bases are the same small integers: entries of `ν`, or zero.
  have entry (p) : |ν p| ≤ σ t := by simpa using le (G.H.simpleRoot p)
  have integer (j) : SameFraction σ Γ t (G.H.coweight K ν j) (G.H.coweight K' ν j) := by
    rw [← G.H.comp_coweight (Int.castRingHom K), ← G.H.comp_coweight (Int.castRingHom K')]
    exact .intCast (G.H.natAbs_coweight_le entry j)
  -- Multiply by the paired matrices `φ` and `φ'`: each side is a sum of `m ≤ σ t` products.
  change SameFraction σ Γ _ (∑ j, G.φ i j * G.H.coweight K ν j) (∑ j, φ' i j * G.H.coweight K' ν j)
  have product (j) := ((copied.same i j).of_le zero_le).mul (integer j)
  exact (SameFraction.sum (by small [copied.sizeH.dim_le]) product).of_le (by omega)

/-- If the coordinates of `y ∈ V` and `y'` are values of the same rational functions, then
`y' ∈ V'`. -/
theorem mem {y y'} (hy : ∀ i, SameFraction σ Γ (t + 50) (y i) (y' i)) (mem : y ∈ V) :
    y' ∈ V' := by
  -- Transfer the formula `∃ a, φ a = y`.
  have ⟨_, ⟨m_le, _⟩, alike, same⟩ := copied
  refine alike.transfer (G.range_eq.ge mem) ?_
  simp only [LinearMap.mem_range, mulVecLin_apply]
  corresponds

/-- If the entries of `A'` are partners of those of a matrix that keeps `V`, then `A'` keeps
`V'`. -/
theorem mulVec_mem {A A'} (hA : ∀ i j, SameFraction σ Γ 0 (A i j) (A' i j))
    (keeps : ∀ x ∈ V, A *ᵥ x ∈ V) : ∀ x ∈ V', A' *ᵥ x ∈ V' := by
  -- It suffices to look at the basis vectors, the columns of `φ'`.
  refine (copied.copy.le_iff (V := comap A'.mulVecLin V')).2 fun i ↦ ?_
  -- The coordinates of their images are sums of `n ≤ σ t` products of paired entries.
  have image (j) : SameFraction σ Γ (t + 50) ((A *ᵥ G.φ.col i) j) ((A' *ᵥ φ'.col i) j) := by
    have n_le : n ≤ σ t := copied.dim_le
    have same := copied.same
    corresponds
  exact copied.mem image (keeps _ (G.col_mem_range i))

end

variable [CharZero K']

/-- The entries of the Killing projections onto `V` and `V'` are values of the same rational
functions. -/
theorem sameFraction_proj (i j) : SameFraction σ Γ (t + 50) (L.proj V i j) (L.proj V' i j) := by
  -- On both sides the projection is `φ (φᵀ B φ)⁻¹ φᵀ B` for the Killing form `B`.
  have gram {F : Type} [Field F] [CharZero F] {U} (E : L.Frame F U m) :
      L.proj U = E.φ * ((E.φᵀ * L.killing F * E.φ)⁻¹ * (E.φᵀ * L.killing F)) :=
    E.isSemisimpleSubalgebra.nondegenerate.orthogonalProj_eq_mul_inv_gram_mul E.injective E.range_eq
  rw [gram G, gram copied.copy]
  -- The entries of `φ` and of `B` correspond. So do those of products and inverses of such
  -- matrices, which have at most `σ t` rows and columns.
  have basis (i j) : SameFraction σ Γ 0 (G.φ i j) (φ' i j) := copied.same i j
  have killing (i j) : SameFraction σ Γ (t + 3) (L.killing K i j) (L.killing K' i j) :=
    .of_mem_smallPolyValues (copied.killing_apply_mem_smallPolyValues i j)
  have ⟨n_le, m_le⟩ : n ≤ σ t ∧ m ≤ σ t := ⟨copied.dim_le, copied.sizeH.dim_le⟩
  corresponds

/-- **Back from the copy.** Let Chevalley bases of `V` and `W` have copies over `K'` (`IsCopied`),
under a pairing `Γ` that takes integral numbers at `v` to integral numbers at the absolute value `w`
of `K'` (`PreservesIntegrality`). Its level exceeds the `t + 100` of the copies by `11 + 11`, the
cost of adding a vector and a matrix to `Γ`. Let the coweight `ν` have degrees up to `σ t`, and let
`ε` correspond to `ε'`. Consider the images of `ν` under the automorphisms with integral entries
that keep both algebras. If over `K'` they lie in the parabolic subalgebra of the coweight `μ` up to
an error below `|ε'|`, then over `K` they lie in it up to an error below `|ε|`
(`OrbitNearParabolic`). -/
theorem orbitNearParabolic_of_copy {m' χ'} {F : L.Frame K W m'} (hF : F.IsCopied t σ Γ χ')
    (hΓ : PreservesIntegrality σ (t + 122) (v.valuationSubring hv) (w.valuationSubring hw) Γ)
    (le : ∀ i, |G.H.degree ν i| ≤ σ t) {ε ε'} (same_ε : SameFraction σ Γ 0 ε ε')
    (near : L.OrbitNearParabolic w V' χ'.mulVecLin.range
      (copied.copy.coweight ν) (copied.copy.coweight μ) (w ε')) :
    L.OrbitNearParabolic v V W (G.coweight ν) (G.coweight μ) (v ε) := by
  -- Let `a` be the coordinates of `u ν`. Enlarge `Γ` to `Δ` by partners `a'`, `u'` of `a`, `u`.
  intro u hu u_le keeps_V keeps_W j neg
  have ⟨n_le, m_le⟩ : n ≤ σ t ∧ m ≤ σ t := ⟨copied.dim_le, copied.sizeH.dim_le⟩
  obtain ⟨a, eq : G.φ *ᵥ a = u.1 *ᵥ G.coweight ν⟩ := G.range_eq.ge (keeps_V _ (G.mulVec_mem _))
  obtain ⟨Γ₁, sub₁, hΓ₁, a', paired_a⟩ := hΓ.exists_partners a (by small)
  obtain ⟨Δ, sub, hΔ, u', hu', u'_le, same_u⟩ :=
    exists_mem_autGroup_sameFraction copied.toSizeLE hΓ₁ hu u_le
  have alike : SameSmallRelationsAt σ Δ (t + 100) := hΔ.toSameSmallRelationsAt
  have hG' : G.IsCopied t σ Δ φ' := copied.mono (sub₁.trans sub) alike
  have hF' : F.IsCopied t σ Δ χ' := hF.mono (sub₁.trans sub) alike
  -- All entries in the equation `φ a = u ν` have partners, so it holds in the copy `G'`.
  let G' := hG'.copy
  have same_φ (i i') : SameFraction σ Δ 0 (G.φ i i') (φ' i i') := hG'.same i i'
  have same_a (i) : SameFraction σ Δ 0 (a i) (a' i) := (paired_a i).mono sub le_rfl
  have same_ν (i) : SameFraction σ Δ (t + 50) (G.coweight ν i) (G'.coweight ν i) :=
    hG'.sameFraction_coweight le i
  have eq' : φ' *ᵥ a' = u'.1 *ᵥ G'.coweight ν := alike.transfer eq (by corresponds)
  -- As `u'` keeps `V'` and `W'`, the component of degree `j` is small in the copy.
  have small : w.supNorm (L.degreeProj (G'.coweight μ) j *ᵥ φ' *ᵥ a') < w ε' := by
    rw [eq']
    exact near u' hu' u'_le (hG'.mulVec_mem same_u keeps_V) (hF'.mulVec_mem same_u keeps_W) j neg
  -- Both components are `φ` applied to the coordinates of degree `j`, the others set to zero.
  have same_part (i) : SameFraction σ Δ (t + 50) ((L.degreeProj (G.coweight μ) j *ᵥ G.φ *ᵥ a) i)
      ((L.degreeProj (G'.coweight μ) j *ᵥ φ' *ᵥ a') i) := by
    rw [G.degreeProj_mulVec, G'.degreeProj_mulVec]
    unfold G'
    corresponds
  rw [← eq]
  exact hΔ.supNorm_lt same_part (same_ε.mono (sub₁.trans sub) le_rfl) small

end Frame.IsCopied

end

/-- **A pole gives a parabolic subalgebra, up to small errors.** Let `W ≤ V` be semisimple and hold
the regular coweight `η`. Let `σ t` bound the Lie lattice, `8 ^ n + 3` and the degrees of `η`, and
let `g = σ (t + 155)` be a much later term, in a scale with `σ s ≤ σ.dim (s + 1)` (`hσ`).
Let `|b|` bound `η`, the projection onto `V` and the
inverses of the integers `1, …, 2 ^ g`, while the projection onto `W` exceeds `|b| ^ g`. Then some
coweight `ν`, with degrees up to `8 ^ n`, lies outside `W`. If no wall separates `ν` from the
coweight `μ`, the conjugates of `ν` under the integral automorphisms of `L ⊗ K` that keep `V` and
`W` lie in the parabolic subalgebra of `μ`, up to an error below `1 / |b|`. The offset is `100` for
a formula and `11` for each of five extensions of the pairs. -/
theorem Frame.exists_coweight_of_pow_lt_matrixNorm_proj [Fact (IsNonarchimedean v)]
    (G : L.Frame K V m) (hσ : σ.Absorbs id)
    (size : L.SizeLE (σ t)) (dim_le : 8 ^ n + 3 ≤ σ t) (hL : L.IsKilling)
    (hW : L.IsSemisimpleSubalgebra W) (le : W ≤ V) {η} (regular : G.H.IsRegular η)
    (mem : G.coweight η ∈ W) (small : ∀ i, |G.H.degree η i| ≤ σ t) {b : K}
    (large : ∀ k : ℕ, 0 < k → k ≤ 2 ^ σ (t + 155) → (v k)⁻¹ ≤ v b)
    (η_le : v.supNorm (G.coweight η) ≤ v b) (proj_le : v.matrixNorm (L.proj V) ≤ v b)
    (pole : v b ^ σ (t + 155) < v.matrixNorm (L.proj W)) :
    ∃ ν, (∀ i, |G.H.degree ν i| ≤ 8 ^ n) ∧ G.coweight ν ∉ W ∧ ∀ μ, G.H.SameSide ν μ →
      L.OrbitNearParabolic v V W (G.coweight ν) (G.coweight μ) (v b)⁻¹ := by
  -- Let `F` be a Chevalley basis of `W`, and `c` a large entry of the projection onto `W`.
  obtain ⟨F : L.Frame K W _⟩ := hW.nonempty_frame
  obtain ⟨p, q, lt⟩ : ∃ p q, v b ^ σ (t + 155) < v (L.proj W p q) := by
    simpa [← not_le, matrixNorm_le_iff] using pole
  -- Degenerate to a place `w` of residue characteristic zero, where `b` becomes a unit and `c` does
  -- not become integral.
  obtain ⟨w⟩ : Nonempty GeometricField.Place := inferInstance
  have := Fact.mk w.isNonarchimedean
  have unit (k : ℕ) (ne : k ≠ 0) : w.abs k = 1 := w.abs_natCast (mod_cast ne)
  obtain ⟨Γ₀, b', c', hΓ₀ : PreservesIntegrality σ (t + 144) _ _ Γ₀,
      same_b : SameFraction σ Γ₀ 0 b b', same_c : SameFraction σ Γ₀ 0 (L.proj W p q) c',
      b_unit : w.abs b' = 1, c_gt : 1 < w.abs c'⟩ :=
    exists_preservesIntegrality_abs_eq_one hσ unit w.isNontrivial large lt
  -- Copy both bases, at `11` levels each. The way back needs the remaining `100 + 2 * 11`.
  have n_le : n + 3 ≤ σ t := by grw [← dim_le, ← Nat.lt_pow_self (by norm_num)]
  obtain ⟨Γ₁, sub₁, hΓ₁, φ', hG₁⟩ := G.exists_isCopied (u := t + 133) size n_le (by omega) hΓ₀
  obtain ⟨Γ, sub, hΓ, χ', hF⟩ := F.exists_isCopied (u := t + 122) size n_le (by omega) hΓ₁
  have hG : G.IsCopied t σ Γ φ' := hG₁.mono sub hF.alike
  replace same_b : SameFraction σ Γ 0 b b' := same_b.mono (sub₁.trans sub) le_rfl
  -- The hypotheses pass to the copies `W' ≤ V'`, with `|b'| = 1` for `|b|`.
  set V' := φ'.mulVecLin.range
  set W' := χ'.mulVecLin.range
  have le' : W' ≤ V' :=
    hF.copy.le_iff.2 fun i ↦ hG.mem (fun j ↦ (hF.same j i).of_le zero_le) (le (F.col_mem_range i))
  have mem' : hG.copy.coweight η ∈ W' := hF.mem (hG.sameFraction_coweight small) mem
  have η_le' : w.abs.supNorm (hG.copy.coweight η) ≤ 1 :=
    (hΓ.supNorm_le (hG.sameFraction_coweight small) same_b η_le).trans_eq b_unit
  have proj_le' : w.abs.matrixNorm (L.proj V') ≤ 1 :=
    (hΓ.supNorm_le (fun _ ↦ hG.sameFraction_proj _ _) same_b proj_le).trans_eq b_unit
  have pole' := calc 1 < w.abs c' := c_gt
    _ ≤ w.abs (L.proj W' p q) :=
      hΓ.abs_le (same_c.mono (sub₁.trans sub) zero_le) (hF.sameFraction_proj p q) le_rfl
    _ ≤ w.abs.matrixNorm (L.proj W') := le_matrixNorm p q
  -- So the theorem in residue characteristic zero gives `ν`. It is small, so passes back to `K`.
  obtain ⟨ν, ν_le : ∀ i, |G.H.degree ν i| ≤ 8 ^ n, notMem' : hG.copy.coweight ν ∉ W',
      near : ∀ μ, G.H.SameSide ν μ →
        L.OrbitNearParabolic w.abs V' W' (hG.copy.coweight ν) (hG.copy.coweight μ) 1⟩ :=
    hG.copy.exists_coweight_of_one_lt_matrixNorm_proj hF.copy.isSemisimpleSubalgebra le' unit pole'
      hL regular mem' η_le' proj_le'
  have ν_small (i) : |G.H.degree ν i| ≤ σ t := (ν_le i).trans (mod_cast le_of_add_le_left dim_le)
  refine ⟨ν, ν_le, mt (hF.mem (hG.sameFraction_coweight ν_small)) notMem', fun μ side ↦ ?_⟩
  -- The error `1 = |1 / b'|` over `K'` gives the error `|1 / b|` over `K`.
  have near' :
      L.OrbitNearParabolic w.abs V' W' (hG.copy.coweight ν) (hG.copy.coweight μ) (w.abs b'⁻¹) := by
    simpa [b_unit] using near μ side
  simpa using hG.orbitNearParabolic_of_copy hF hΓ ν_small same_b.inv near'

end LieLattice
