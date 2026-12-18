import Lib.Definable.Correspond.Basic
import Lib.Lie.Subalgebra.Generated
import New.Period.SplitPrimes.FrobeniusDensity
import New.Period.Denominator.CrudeDenominator

/-!
# Crude numbers, and crude projections onto subalgebras

The criterion of this folder (`Criterion`) holds at the primes `r` for which certain complex
matrices have entries in `ℤ_r`. To know that such primes are small one needs the degrees and heights
of the entries, and this file bounds them. Bounds are terms of a growth scale (`GrowthScale`): read
`τ (s + c)` as a polynomial in `τ s`, with exponents `τ.dim (s + c)`. A quantity is *small* if it is
at most such a term, and *crude* if at most `2` to such a term (`τ.expSameDim s = 2 ^ τ s`). An
algebraic number is called *crude* at the index `s` if it is a root of a nonzero integer polynomial
of small degree `≤ τ s` and crude `ℓ¹`-norm `≤ 2 ^ τ s`; this is `smallPolyRoots (τ s) ∅`.

The tool is quantifier elimination: what a formula in crude numbers defines has crude members, hence
members over many `ℤ_r` (`atSplitPlaces_exists_mem`). The projections onto the members of a finite
definable family of subspaces are crude (`proj_mem_smallPolyRoots_of_finite`). Two families are
used, the algebras that crude data generate (`proj_adLieSpan_mem_smallPolyRoots`) and the ideals of
a semisimple subalgebra of crude denominator (`HasCrudeDenominator.proj_mem_smallPolyRoots`). `X` is
the extension `𝔤 ⊗ F`, where `F ⊆ ℂ` is a totally real number field. Its complexification is a sum
of copies of `𝔤_ℂ`, one for each embedding of `F`. If `F` has degree at most `τ.dim s` and a small
discriminant, the projections `evalAt` to these copies are crude as well.
-/

open Matrix Submodule LieLattice Size NumberField Height

noncomputable section

/-!
Formulas are measured by a second scale `σ`. It has the exponents of `τ` (`dim_eq`), and its terms
may serve as exponents at the next index (`hσ`). The offsets `c` in `τ (s + c)` count steps of the
proof and are not sharp.
-/

variable {s : ℕ} {σ τ : GrowthScale}

/-- **Quantifiers over subspaces.** Each subspace of `ℂᵐ` is the column space of a square matrix, so
a quantifier over subspaces is one over `m * m` numbers (`Agree.forall_vector`). -/
@[corresponds]
theorem Size.Agree.forall_submodule {m G} {p p' : Submodule ℂ (Fin m → ℂ) → Prop}
    (card : m * m ≤ σ s) (h : ∀ H, G ⊆ H → ∀ Q Q' : Matrix _ (Fin m) ℂ,
      (∀ i j, SameFraction σ H 0 (Q i j) (Q' i j)) →
        Agree σ H s (p Q.mulVecLin.range) (p' Q'.mulVecLin.range)) :
    Agree σ G (s + 11) (∀ W, p W) (∀ W, p' W) := by
  have onto : Function.Surjective fun q : Fin m × Fin m → ℂ ↦ (of q.curry).mulVecLin.range :=
    .comp exists_range_mulVecLin_eq (Equiv.curry ..).surjective
  simp only [onto.forall]
  exact forall_vector (by simpa) fun H sub q q' same ↦ h H sub _ _ fun i j ↦ same (i, j)

/-- To lie in the column space of a matrix `Q` with at most `σ s` columns is the first-order
condition `∃ u, Q u = z`. -/
@[corresponds]
theorem Size.Agree.mem_range {n m G} {Q Q' : Matrix (Fin n) (Fin m) ℂ} {z z'} (m_le : m ≤ σ s)
    (hQ : ∀ i j, SameFraction σ G s (Q i j) (Q' i j)) (hz : ∀ i, SameFraction σ G s (z i) (z' i)) :
    Agree σ G (s + 20) (z ∈ Q.mulVecLin.range) (z' ∈ Q'.mulVecLin.range) := by
  change Agree σ G _ (∃ u, Q *ᵥ u = z) (∃ u, Q' *ᵥ u = z')
  corresponds

/-- **To be a grading with degrees at most `c` is a first-order condition.** Let the rank `n` of `L`
and `c` be at most `σ s`. Let `G` be a set of pairs of complex numbers, that is, two families. Let
each coordinate of `h` and `h'` be given by one quotient of integer polynomials of size `σ s` in the
two families (`SameFraction`), and likewise each structure constant. If `G` is finite, `σ` grows
fast enough and the families satisfy the same equations of size `σ (s + 40)` (the proviso of
`Agree`), then `h` is such a grading if and only if `h'` is. The offset pays for two quantifiers. -/
@[corresponds]
theorem Size.Agree.isBoundedGrading {n c : ℕ} {L : LieLattice n} {G : Set (ℂ × ℂ)}
    {h h' : Fin n → ℂ} (n_le : n ≤ σ s) (c_le : c ≤ σ s)
    (constants : ∀ i j k, SameFraction σ G s (L.c i j k) (L.c i j k))
    (same : ∀ i, SameFraction σ G s (h i) (h' i)) :
    Agree σ G (s + 40) (L.IsBoundedGrading c h) (L.IsBoundedGrading c h') := by
  -- The eigenspaces span if and only if no linear form but `0` vanishes on them.
  have formula (h : Fin n → ℂ) : L.IsBoundedGrading c h ↔ ∀ φ,
      (∀ j : ℤ, j.natAbs ≤ c → ∀ z, L.ad ℂ h *ᵥ z = (j : ℂ) • z → z ⬝ᵥ φ = 0) → φ = 0 := by
    change L.degrees h (.Icc (-c) c) = ⊤ ↔ _
    rw [← dualAnnihilator_eq_bot_iff, Submodule.eq_bot_iff, (dotProductEquiv ℂ _).surjective.forall]
    simp [degrees, dualAnnihilator_iSup_eq, mem_dualAnnihilator, dotProduct_comm, ← abs_le,
      ← Int.ofNat_le, -and_imp]
  simp only [formula, LieLattice.ad_eq_sum]
  corresponds

namespace GrowthScale.Absorbs

variable (hσ : σ.Absorbs id)
include hσ

/-- The complex span of integer vectors with entries at most `2 ^ τ s` is defined by a formula in
such integers. -/
theorem isConstructibleOfSize_complexSpan {m} (m_le : m ≤ σ s) {V : Submodule ℚ (Fin m → ℚ)}
    (crude : V.SpanSizeLE (τ.expSameDim s)) : IsConstructibleOfSize (σ (s + 30))
      (smallPolyValues (τ s) ∅) (V.complexSpan : Set (Fin m → ℂ)) := by
  -- It is the range of an integer matrix `R`.
  obtain ⟨R, R_le, rfl⟩ := crude.exists_range_eq
  have R_mem (i j) : (R i j : ℂ) ∈ smallPolyValues (τ s) ∅ := intCast_mem_smallPolyValues (R_le i j)
  have range : (R.map ((↑) : ℤ → ℚ)).mulVecLin.range.complexSpan = (R.map (↑)).mulVecLin.range := by
    simp [piBaseChange_range, Function.comp_def]
  -- Membership in it is a formula whose constants are the entries of `R`.
  rw [range]
  exact .of_agree hσ (ncard_smallPolyValues_le Set.finite_empty).1 fun G fixed z z' same ↦
    .mem_range (by small) (by corresponds) (by corresponds)

variable (dim_eq : τ.dim = σ.dim)
include dim_eq

/-- The term `σ s` is at most `τ (s + 1)`. -/
theorem size_le_of_dim_eq (s) : σ s ≤ τ (s + 1) :=
  τ.le_size_of_le_dim (dim_eq ▸ hσ.le_dim_succ_of_le_size le_rfl) le_rfl

/-- **Definable sets have integral points at split places.** Let the nonempty set `A ⊆ ℂ^ι` be
defined by equations and inequations of size `σ s`, with parameters in a finite set `S`
(`IsConstructibleOfSize`), and let `S` and `ι` together have at most `σ s` members. Let the members
of `S` be crude at the index `s` (`smallPolyRoots`). Then `A` has a point over `ℤ_l` at each
embedding of `ℚ_l` in `ℂ` for which `ℤ_l` contains a certain list of at most `τ.dim (s + 53)`
algebraic numbers of size `τ (s + 53)` (`AtSplitPlaces`). -/
theorem atSplitPlaces_exists_mem {ι : Type} [Fintype ι] {S} {A : Set (ι → ℂ)}
    (hA : IsConstructibleOfSize (σ s) S A) (finite : S.Finite)
    (card : S.ncard + Fintype.card ι ≤ σ s)
    (crude : S ⊆ smallPolyRoots (τ s) ∅) (nonempty : A.Nonempty) :
    τ.AtSplitPlaces (s + 53) fun w ↦ ∃ a ∈ A, ∀ i, a i ∈ w.v.padicInt := by
  -- Some point `x` of `A` is crude, and the list is that of its coordinates.
  obtain ⟨x, mem, root⟩ := hA.exists_mem_smallPolyRoots finite hσ card nonempty
  have x_crude (i) : x i ∈ smallPolyRoots (τ (s + 53)) ∅ :=
    mem_smallPolyRoots_trans finite (dim_eq ▸ hσ.le_dim_succ_of_le_size (by small))
      (smallPolyRoots_mono (hσ.size_le_of_dim_eq dim_eq _) subset_rfl (root i))
      (subset_smallPolyRoots_of_le crude le_self_add)
  exact (τ.atSplitPlaces_mem (dim_eq ▸ hσ.le_dim_succ_of_le_size (by small)) x_crude).mono le_rfl
    fun w padic ↦ ⟨x, mem, padic⟩

/-! From here on the ambient algebra `L` has rank at most `τ.dim s` and structure constants at
most `τ s` (`size`). -/

variable {m : ℕ} {L : LieLattice m} (size : L.SizeIn τ s)
include size

omit hσ in
/-- The rank is bounded by the scale `σ`. -/
theorem _root_.LieLattice.SizeIn.rank_le_of_dim_eq : m ≤ σ s :=
  size.rank_le.trans (dim_eq ▸ σ.dim_le_size s)

/-- **A finite definable family of subspaces is crude.** Let `𝒜` be a finite set of subspaces of a
Lie algebra of size bounded at the index `s` (`SizeIn`), and let a formula of size `σ (s + c)` in
integers up to `2 ^ τ s` define the matrices whose range lies in `𝒜`. Then the entries of the
Killing projection onto a nondegenerate member have degree and logarithmic height at most
`τ (s + c + 73)`. -/
theorem proj_mem_smallPolyRoots_of_finite {𝒜 : Set (Submodule ℂ (Fin m → ℂ))}
    (finite : 𝒜.Finite) {c}
    (definable : IsConstructibleOfSize (σ (s + c)) (smallPolyValues (τ s) ∅)
      {e : Fin m × Fin m → ℂ | (of e.curry).mulVecLin.range ∈ 𝒜}) {B} (mem : B ∈ 𝒜)
    (regular : (L.killing ℂ).NondegenerateOn B) (i j) :
    L.proj B i j ∈ smallPolyRoots (τ (s + c + 73)) ∅ := by
  -- Let `A` hold those of the matrices `P e` that project orthogonally onto their range `I e`. Such
  -- a matrix is determined by its range, so `A` is finite. It contains the projection onto `B`.
  let P (e : Fin m × Fin m → ℂ) := of fun i j ↦ e (i, j)
  let I (e) := (P e).mulVecLin.range
  let A₀ := {e | I e ∈ 𝒜}
  let A := {e ∈ A₀ | ∀ x a, P e *ᵥ x = a ↔ a ∈ I e ∧ x - a ∈ L.killingPerp (I e)}
  have determined : A.InjOn I := fun e he e' he' same ↦ by
    have eq : P e = P e' := ext_iff_mulVec.2 fun x ↦ by rw [he.2, same, ← he'.2]
    exact Function.curry_injective eq
  have few : A.Finite := .of_injOn (f := I) (fun _ he ↦ he.1) determined finite
  have proj_mem : (L.proj B).uncurry ∈ A := by
    have eq : I (L.proj B).uncurry = B := regular.range_orthogonalProj
    simp only [A, A₀, Set.mem_ofPred_eq, eq]
    exact ⟨mem, fun _ _ ↦ regular.orthogonalProj_eq_iff⟩
  -- It is definable, so its points are roots of small polynomials in the constants.
  have m_le := size.rank_le_of_dim_eq dim_eq
  have constants := (ncard_smallPolyValues_le (R := ℂ) (g := τ s) Set.finite_empty).1
  have c_mem (i j k) : (L.c i j k : ℂ) ∈ smallPolyValues (τ s) ∅ := by small [size.natAbs_le]
  replace definable : IsConstructibleOfSize (σ (s + c + 62)) (smallPolyValues (τ s) ∅) A := by
    refine .of_agree hσ constants ?_
    change IsConstructibleOfSize _ _ A₀ at definable
    -- Besides `e ∈ A₀`: `P e x = a` if and only if `a ∈ I e` and `B(y, x - a) = 0` for all
    -- `y ∈ I e`.
    simp only [A, I, P, mem_killingPerp, dotProduct_killing_mulVec_eq_trace, LieLattice.ad_eq_sum]
    corresponds
  have root : L.proj B i j ∈ smallPolyRoots (σ (s + c + 70)) (smallPolyValues (τ s) ∅) :=
    definable.mem_smallPolyRoots_of_countable constants (by simpa using by small) few.countable
      proj_mem (i, j)
  exact mem_smallPolyRoots_of_subset_smallPolyValues
    (smallPolyRoots_mono (hσ.size_le_of_dim_eq dim_eq _) le_rfl root)
    (smallPolyValues_mono (by small) le_rfl)

set_option maxHeartbeats 400000 in
-- The formula has many quantifiers, which `corresponds` eliminates one by one.
/-- **What crude data generate is crude.** Let `L` be semisimple (`IsKilling`), of rank `m` and of
size bounded at the index `s` (`SizeIn`), and let integer vectors with entries at most `2 ^ τ s`
span `U`, `B` and `Z`. Let `η` be a grading with degrees at most `8 ^ m` in the centre of the
centraliser of `Z`, and `G` the least complex subalgebra that contains `B` and that `U` and `η`
normalise. If the Killing form is nondegenerate on `G`, the entries of the projection onto `G` are
crude numbers (`smallPolyRoots`) at the index `s + 200 + 73`: `200` for the formula that defines
`G`, and `73` for `proj_mem_smallPolyRoots_of_finite`. -/
theorem proj_adLieSpan_mem_smallPolyRoots (hL : L.IsKilling) {U B Z : Submodule ℚ (Fin m → ℚ)}
    (hU : U.SpanSizeLE (τ.expSameDim s)) (hB : B.SpanSizeLE (τ.expSameDim s))
    (hZ : Z.SpanSizeLE (τ.expSameDim s)) {η G} (graded : L.IsBoundedGrading (8 ^ m) η)
    (central : η ∈ Z.complexSpan.centralizer ⊓ Z.complexSpan.centralizer.centralizer)
    (eq : (U.complexSpan ⊔ ℂ ∙ η).adLieSpan B.complexSpan = G)
    (regular : (L.killing ℂ).NondegenerateOn G) :
    ∀ i j, L.proj G i j ∈ smallPolyRoots (τ (s + 200 + 73)) ∅ := by
  -- Such gradings commute, so form a finite set `H`. Let `F η` be the algebra for `η`. It suffices
  -- to define the finite family `F '' H` by a formula in crude integers.
  let Y := Z.complexSpan.centralizer
  obtain ⟨H, -, mem_iff⟩ := hL.exists_finset_isBoundedGrading_card_le (S := Y ⊓ Y.centralizer)
    (fun a ha b hb ↦ ha.2 b hb.1) (8 ^ m)
  let F (η) := (U.complexSpan ⊔ ℂ ∙ η).adLieSpan B.complexSpan
  suffices definable : IsConstructibleOfSize (σ (s + 200)) (smallPolyValues (τ s) ∅)
      {Q : _ → ℂ | (of fun i j ↦ Q (i, j)).mulVecLin.range ∈ F '' H} from
    hσ.proj_mem_smallPolyRoots_of_finite dim_eq size (H.finite_toSet.image F) definable
      ⟨η, mem_iff.2 ⟨central, graded⟩, eq⟩ regular
  -- By `of_agree`, a set is constructible if it is given by a first-order formula whose atoms are
  -- membership in constructible sets and polynomial equations in crude integers; `corresponds`
  -- checks this by recursion on the formula. The atoms: three spans, the structure constants.
  have m_le := size.rank_le_of_dim_eq dim_eq
  replace hU := hσ.isConstructibleOfSize_complexSpan m_le hU
  replace hB := hσ.isConstructibleOfSize_complexSpan m_le hB
  replace hZ := hσ.isConstructibleOfSize_complexSpan m_le hZ
  have c_mem (i j k) : (L.c i j k : ℂ) ∈ smallPolyValues (τ s) ∅ := by small [size.natAbs_le]
  -- Here `C y` says that `y` centralises `Z`, and `N a K` that `a` normalises `K`. The algebra
  -- `F η` is the intersection of the subalgebras `K` over `B` that `U` and `η` normalise.
  let C (y) := ∀ z ∈ (Z.complexSpan : Set _), L.ad ℂ y *ᵥ z = 0
  let N (a) (K : Submodule ℂ _) := ∀ x ∈ K, L.ad ℂ a *ᵥ x ∈ K
  have formula (W) : W ∈ F '' H ↔ ∃ η,
      ((C η ∧ ∀ y, C y → L.ad ℂ η *ᵥ y = 0) ∧ L.IsBoundedGrading (8 ^ m) η) ∧ ∀ v,
      (∀ K, (∀ a ∈ K, N a K) ∧ ((∀ u ∈ (U.complexSpan : Set _), N u K) ∧ N η K) ∧
        (∀ b ∈ (B.complexSpan : Set _), b ∈ K) → v ∈ K) ↔ v ∈ W := by
    simp only [F, adLieSpan, Set.mem_image, Submodule.ext_iff (q := W), mem_sInf, sup_le_iff,
      span_singleton_le_iff_mem, Finset.mem_coe, mem_iff]
    rfl
  refine .of_agree hσ (ncard_smallPolyValues_le Set.finite_empty).1 fun _ fixed z z' same ↦ ?_
  simp only [Set.mem_ofPred_eq, formula, C, N, LieLattice.ad_eq_sum]
  corresponds

end GrowthScale.Absorbs

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {X : D.WeilRestriction}

/-- Let the field `F` have degree at most `τ.dim s` and absolute discriminant at most `τ s`.
The projection `x ⊗ a ↦ ψ(a) x` from `𝔤 ⊗ F` to the copy of `𝔤_ℂ` for the embedding `ψ` has entries
of degree and logarithmic height at most `τ (s + 12)`. -/
theorem WeilRestriction.evalAt_mem_smallPolyRoots (hX : X.F.IsSmallNumberField τ s) (ψ : X.F →+* ℂ)
    (i p) : X.evalAt ψ i p ∈ smallPolyRoots (τ (s + 12)) ∅ := by
  -- An entry is zero or a member of the integral basis, which has small conjugates.
  rw [evalAt_apply]
  split_ifs
  · exact IntermediateField.map_mem_smallPolyRoots_of_house_le (hX.mono le_self_add).finrank_le
      (RingOfIntegers.isIntegral_coe _)
      ((X.house_integralBasis_le hX _).trans (mod_cast Nat.lt_two_pow_self.le)) ψ
  · exact zero_mem_smallPolyRoots

/-- **Projections onto ideals are crude.** Let `y` satisfy the standing assumptions of the period
bound (`HasCrudeDenominator`), and let it normalise the rational semisimple subalgebra `V` of
denominator at most `2 ^ τ s`. The entries of the Killing projection onto an ideal `B` of `V_ℂ` have
degree and logarithmic height at most `τ (s + 200)`. -/
theorem CongruenceTower.HasCrudeDenominator.proj_mem_smallPolyRoots {y k V B}
    (h : T.HasCrudeDenominator y σ τ s k)
    (normal : D.IsNormalisedSubalgebra V y) (hV : D.IsSemisimpleSubalgebra V.complexSpan)
    (den : D.den V ≤ 2 ^ τ s) (ideal : IsIdeal B V.complexSpan) (i j) :
    D.proj B i j ∈ smallPolyRoots (τ (s + 200)) ∅ := by
  -- The ideals are finite in number, so it suffices to define them by a formula in crude integers.
  have hT := h.isBoundedQuasiSplit.mono (t := s + 31) le_self_add
  have hσ := hT.absorbs.id_of_ack
  let P (Q : Fin n × Fin n → ℂ) := of fun i j ↦ Q (i, j)
  suffices definable : IsConstructibleOfSize (σ (s + 31 + 96)) (smallPolyValues (τ (s + 31)) ∅)
      {Q | IsIdeal (P Q).mulVecLin.range V.complexSpan} from
    hσ.proj_mem_smallPolyRoots_of_finite hT.dim_eq h.isBoundedQuasiSplit.sizeIn
      hV.finite_ideals definable ideal (hV.of_isIdeal ideal).nondegenerate i j
  -- To be an ideal is a first-order condition.
  have formula (I : Submodule ℂ _) : IsIdeal I V.complexSpan ↔
      (∀ x ∈ I, x ∈ (V.complexSpan : Set _)) ∧
        ∀ v ∈ (V.complexSpan : Set _), ∀ x ∈ I, D.ad ℂ v *ᵥ x ∈ I := isIdeal_iff I _
  -- Its atoms are membership in the constructible set `V_ℂ` (`span`) and polynomial equations in
  -- the structure constants (`c_le`). By `of_agree` it suffices that the formula holds alike at
  -- matrices with the same small relations; `corresponds` checks this by recursion on the formula.
  have ⟨dim_le, c_le⟩ := hT.isSmallWithSpecialBasePoint.sizeLE.toSizeLE
  have span := hσ.isConstructibleOfSize_complexSpan dim_le (h.spanSizeLE_of_den_le normal den)
  refine .of_agree hσ (ncard_smallPolyValues_le Set.finite_empty).1 fun _ fixed z z' same ↦ ?_
  simp only [Set.mem_ofPred_eq, formula, P, LieLattice.ad_eq_sum]
  corresponds

end HermitianDatum

