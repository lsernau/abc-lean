import New.Period.Translates.FarFromCommuting.CrudeIdeal
import New.Period.Translates.FarFromCommuting.GraphPlucker

/-!
# From complex matrices to residues modulo split primes

This file turns a statement over `ℂ` into the property `IsFarFromCommuting` modulo a prime;
`Criterion` uses it. Let `Z` be a set of complex matrices on the Lie algebra of a Hermitian datum,
and `G` a semisimple subalgebra defined over `ℚ`. Let each space of pairs that is stable under `G`
be separated from all their graphs by one subspace (`IsApartFromGraphs`, which is stronger than
being no limit of them). Let `g t` be the exponentials of nilpotent generators `e t` of `G`, the
root vectors (`exists_nilpotent_generators`). By `GraphPlucker` there are matrices `L t` with
`∑ t, L t (g t · w - w) = w` for the tensors `w` made from the minors of the `m ∈ Z`.

Let `G` and `Z` be defined by formulas in numbers of bounded degree and logarithmic height.
Then so is the set of all `(e, L)` with nilpotent
`e t ∈ G` and this identity. So one of them consists of such numbers, and these lie in `ℤ_l` at
suitable places. There the identity can be reduced modulo `l`
(`atSplitPlaces_isFarFromCommuting_of_isApartFromGraphs`).
-/

open Matrix GeneralLinearGroup Submodule LieLattice Size Function

/-- Where `exp (ad y)` is given by its series, its `j`-th power is `exp (ad (j y))`. -/
theorem LieLattice.expAdUnit_pow {n : ℕ} {L : LieLattice n} {R : Type} [CommRing R] {y : Fin n → R}
    (unit : IsUnit ((2 * n).factorial : R)) (nilpotent : L.ad R y ^ n = 0) (j : ℕ) :
    L.expAdUnit y ^ j = L.expAdUnit ((j : R) • y) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, Nat.cast_succ, expAdUnit_add_smul unit nilpotent, one_smul]

/-- If `ad y` is nilpotent, an algebra of complex matrices that contains `exp (ad y)` contains
`ad y`. -/
theorem LieLattice.ad_mem_of_expAdUnit_mem {n : ℕ} {L : LieLattice n} {y} {S : Subalgebra ℂ _}
    (nilpotent : L.ad ℂ y ^ n = 0) (mem : (L.expAdUnit y).1 ∈ S) : L.ad ℂ y ∈ S := by
  -- If a linear form `f` kills `S`, the polynomial `p (t) = f (exp (t ad y))` has the roots
  -- `0, 1, …`.
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S.toSubmodule _).1 fun f hf ↦ ?_
  obtain ⟨p, -, linear, value⟩ :=
    exists_polynomial_expAdUnit_mul (y := 0) (by simp) ⟨n, nilpotent⟩ f
  have root (j : ℕ) : p.IsRoot j := by
    simpa [value, ← expAdUnit_pow (.natCast_factorial_of_algebra ℂ _) nilpotent] using
      (mem_dualAnnihilator f).1 hf _ (pow_mem mem j)
  have vanishes : p = 0 :=
    p.eq_zero_of_infinite_isRoot (Set.infinite_of_injective_forall_mem Nat.cast_injective root)
  simpa [vanishes] using linear.symm

/-- **Nilpotent generators.** A semisimple subalgebra `G` has at most `n` elements `e t` with
nilpotent `ad (e t)`, such that each space of pairs of vectors that is stable under their
exponentials is stable under `G`. -/
theorem LieLattice.IsSemisimpleSubalgebra.exists_nilpotent_generators {n : ℕ} {L : LieLattice n} {G}
    (hG : L.IsSemisimpleSubalgebra G) :
    ∃ (θ : Type) (_ : Fintype θ) (e : θ → Fin n → ℂ), Fintype.card θ ≤ n ∧
      (∀ t, e t ∈ G ∧ L.ad ℂ (e t) ^ n = 0) ∧ ∀ R : Submodule ℂ ((Fin n → ℂ) × (Fin n → ℂ)),
        (∀ t, ∀ u ∈ R, (L.expAdUnit (e t)).1 • u ∈ R) → ∀ ξ ∈ G, ∀ u ∈ R, L.ad ℂ ξ • u ∈ R := by
  -- Take the root vectors.
  obtain ⟨F⟩ := hG.nonempty_frame
  have nilpotent (i) (ne : F.H.wt i ≠ 0) : L.ad ℂ (F.φ.col i) ^ n = 0 :=
    (F.isNeutral_coroot ne).ad_pow_eq_zero
  refine ⟨{i // F.H.wt i ≠ 0}, inferInstance, (F.φ.col ·),
    (Fintype.card_subtype_le _).trans (by simpa using F.dim_le),
    fun t ↦ ⟨F.col_mem_range t, nilpotent t t.2⟩, fun R stable ↦ ?_⟩
  -- The matrices that keep `R` form an algebra `S`. The space `V` of the `ξ` with `ad ξ ∈ S` holds
  -- the root vectors, and their brackets, the coroots.
  let S : Subalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) :=
    { carrier := {A | ∀ u ∈ R, A • u ∈ R}
      mul_mem' hA hB u hu := by simpa [mul_smul] using hA _ (hB u hu)
      add_mem' hA hB u hu := by simpa [add_smul] using add_mem (hA u hu) (hB u hu)
      algebraMap_mem' c u hu := by simpa using R.smul_mem c hu }
  let V := S.toSubmodule.comap (L.ad ℂ)
  have root (i) (ne : F.H.wt i ≠ 0) : L.ad ℂ (F.φ.col i) ∈ S :=
    ad_mem_of_expAdUnit_mem (nilpotent i ne) (stable ⟨i, ne⟩)
  have cartan : F.cartan ≤ V := F.cartan_le_of_coroot fun i ↦ show L.ad ℂ _ ∈ S by
    by_cases zero : F.H.wt i = 0
    · simp [F.H.coroot_eq_zero zero]
    have opposite := root (F.H.oppositeRoot i) (by simpa)
    rw [← F.col_lie_opposite, ad_lie]
    exact sub_mem (mul_mem (root i zero) opposite) (mul_mem opposite (root i zero))
  -- Each basis vector of `G` lies in the Cartan subalgebra or is a root vector.
  refine show G ≤ V from F.le_iff.2 fun i ↦ ?_
  by_cases zero : F.H.wt i = 0
  · exact cartan (F.col_mem_cartan_iff.2 zero)
  · exact root i zero

/-- Over `𝔽_r` the `r`-th power of `exp (ad y)` is `exp (ad (r y)) = 1`. -/
theorem LieLattice.expAdUnit_pow_char {n r : ℕ} {L : LieLattice n} (y : Fin n → ZMod r) :
    L.expAdUnit y ^ r = 1 := by
  obtain one | ⟨unit, nilpotent⟩ := L.expAdUnit_eq_one_or y
  · simp [one]
  · simp [expAdUnit_pow unit nilpotent]

namespace Size.SameFraction

/-! The tactic `corresponds` shows that a formula defines a constructible set of bounded degree and
height: it has the same truth value at any two points that satisfy the same small equations. It
follows the terms of the formula, and needs a rule for each operation. For a set `G` of pairs in
`K × K'`, `SameFraction σ G t x x'` says that one quotient of integer polynomials gives `x` from the
first members of the pairs and `x'` from the second, provided the two families satisfy the same
small equations (`SameSmallRelationsAt`); the term `σ t` of a fast growing sequence
bounds its *size*, that is, degree and logarithmic height. -/

variable {K K' ι : Type} [Field K] [Field K'] {σ : GrowthScale} {G : Set (K × K')} {t : ℕ}

variable [Fintype ι] [DecidableEq ι] {A : Matrix ι ι K} {A' : Matrix ι ι K'}
  (card : Fintype.card ι ≤ σ t) (hA : ∀ i j, SameFraction σ G t (A i j) (A' i j))
include card hA

/-- Let the square matrices `A` over `K` and `A'` over `K'` have at most `σ t` rows, and let each
pair of entries be given by one quotient of integer polynomials of size `σ t` (`SameFraction`). For
`k ≤ σ t` the same holds for the entries of `A ^ k` and `A' ^ k`, with the size `σ (t + 8)`. -/
@[corresponds]
theorem pow_apply {k} (le : k ≤ σ t) (i j) :
    SameFraction σ G (t + 8) ((A ^ k) i j) ((A' ^ k) i j) := by
  -- The pairs of entries are the entries of the power of a matrix `M` over `K × K'`, since pairing
  -- two matrices is a ring map (Mathlib's `prodRingEquiv`).
  let M : Matrix ι ι (K × K') := of fun i j ↦ (A i j, A' i j)
  have pow_eq : ((A ^ k) i j, (A' ^ k) i j) = (M ^ k) i j :=
    congr($(map_pow (prodRingEquiv ι K K').symm (A, A') k) i j)
  have entries (k) : ∀ i j, (M ^ k) i j ∈
      smallPolyValues (k * (σ t + Fintype.card ι)) {z | SameFraction σ G t z.1 z.2} := by
    induction k with
    | zero => simp [Matrix.one_apply, ite_mem, one_mem_smallPolyValues, zero_mem_smallPolyValues]
    | succ k ih =>
      rw [pow_succ, add_one_mul, ← add_assoc]
      exact mul_apply_mem_smallPolyValues_add ih fun i j ↦ mem_smallPolyValues_of_mem (hA i j)
  refine of_mem_smallPolyValues_sameFraction ?_ le_self_add
  rw [pow_eq]
  exact smallPolyValues_mono (by small) le_rfl (entries k i j)

/-- The minors of these two matrices are given by common fractions of size `σ (t + 5)`. -/
@[corresponds]
theorem graphPlucker (J) : SameFraction σ G (t + 5) (A.graphPlucker J) (A'.graphPlucker J) := by
  refine det card fun i l ↦ ?_
  cases eq : J l
  · simpa [eq] using (hA i _).neg
  · simp only [submatrix_apply, eq, fromCols_apply_inr, Matrix.one_apply]
    corresponds

end Size.SameFraction

namespace HermitianDatum

variable {k s : ℕ} {D' : HermitianDatum k} {σ τ : GrowthScale} {V : Submodule ℚ (Fin k → ℚ)}
  {Z : Set (Matrix (Fin k) (Fin k) ℂ)}

open PadicInt Fintype in
/-- **Reduction modulo `r`.** A linear identity over `ℂ` with entries in `ℤ_r` shows that `V`
commutes modulo `r` with no integral `r`-adic `m ∈ Z`, uniformly (`IsFarFromCommuting`). Embed `ℚ_r`
in `ℂ` by `v`. The prime `r` does not divide `(2 k)!`, that is `r > 2 k`, so the series of `exp` has
coefficients in `ℤ_r`. Let the vectors `e t ∈ V_ℂ`, with nilpotent `ad (e t)`, and the matrices
`L t` have entries in `ℤ_r`, and put `g t = exp (ad (e t))`. Let `w (m, m')` list the products of
`d` minors of `m` and one of `m'` (`minorTensor`), for any fixed `d`. The identity is
`∑ t, L t (w (m, (g t) m (g t)⁻¹) - w (m, m)) = w (m, m)` for all `m ∈ Z`. The bound is any `c` that
is at least the number of the `e t` times that of the products. -/
theorem isFarFromCommuting_of_sum_mulVec_eq {r d c} [Fact r.Prime] (large : ¬ r ∣ (2 * k).factorial)
    (v : ℚ_[r] →+* ℂ) {θ : Type} [Fintype θ] {e : θ → Fin k → ℤ_[r]} {L : θ → Matrix _ _ ℤ_[r]}
    (le : card (θ × (Fin d → Fin k → Fin k ⊕ Fin k) × (Fin k → Fin k ⊕ Fin k)) ≤ c)
    (mem : ∀ t, (v <| e t ·) ∈ V.complexSpan) (nilpotent : ∀ t, D'.ad ℂ (v <| e t ·) ^ k = 0)
    (identity : ∀ m ∈ Z, ∑ t, (L t).map (v ·) *ᵥ (m.minorTensor d
      ((D'.expAdUnit (v <| e t ·)).1 * m * (D'.expAdUnit (v <| e t ·))⁻¹.1) - m.minorTensor d m) =
        m.minorTensor d m) :
    D'.IsFarFromCommuting V {m | m.map v ∈ Z} c := by
  -- The solutions `w` of `∑ t, L t (g t · w - w) = w` over `𝔽_r` form a space in which the `g t`
  -- fix only zero, and which holds the residue of `w (m, m)` for each integral `m ∈ Z`.
  -- The exponentials `g t` commute with the maps from `ℤ_r`.
  let f := v.comp (algebraMap ℤ_[r] ℚ_[r])
  have injective : Injective f := v.injective.comp Subtype.val_injective
  let g (t) := D'.expAdUnit (e t)
  have unit : IsUnit ((2 * k).factorial : ℤ_[r]) := isUnit_iff.2 <|
    Padic.norm_natCast_eq_one_iff.2 ((Fact.out : r.Prime).coprime_iff_not_dvd.2 large)
  have map_g {R} [CommRing R] (φ : ℤ_[r] →+* R) (t) : (g t).map φ = D'.expAdUnit (φ ∘ e t) :=
    map_expAdUnit_of_pow_eq_zero unit
      (map_injective injective (by simpa [Matrix.map_pow, map_ad] using! nilpotent t)) φ
  have elementary (t) : (g t).map (algebraMap _ ℚ_[r]) ∈ D'.elementaryGroup (V.piBaseChange _) := by
    rw [map_g]
    exact expAdUnit_mem_elementaryGroup ((ringHom_comp_mem_piBaseChange_iff v).1 (mem t))
  have order (t) : (g t).map toZMod ^ r = 1 := by rw [map_g, expAdUnit_pow_char]
  -- Let `W` be the space of the tensors `w` over `𝔽_r` with `∑ t, L t (g t · w - w) = w`.
  obtain ⟨ρ, hρ⟩ := exists_apply_minorTensor (Fin k) (ZMod r) d
  let W := (∑ t, ((L t).map toZMod).mulVecLin ∘ₗ (ρ ((g t).map toZMod) - 1)).eqLocus .id
  have free (w) (hw : w ∈ W) (fixed : ∀ t, ρ ((g t).map toZMod) w = w) : w = 0 := by
    simpa [W, fixed, eq_comm] using hw
  refine ⟨θ, _, _, _, ρ, W, g, le, fun t ↦ ⟨elementary t, order t⟩, free, fun m hm ↦ ?_⟩
  -- The difference of the two sides of the identity commutes with the maps
  -- from `ℤ_r`. It is zero in `ℂ`, so in `ℤ_r`, so modulo `r`.
  let defect {R} [CommRing R] (φ : ℤ_[r] →+* R) :=
    let w := (m.map φ).minorTensor d
    ∑ t, (L t).map φ *ᵥ (w (((g t).map φ).1 * m.map φ * ((g t).map φ)⁻¹.1) - w (m.map φ)) -
      w (m.map φ)
  have natural {R} [CommRing R] (φ : ℤ_[r] →+* R) : defect φ = φ ∘ defect (.id _) :=
    funext fun p ↦ by simp [defect, mulVec, dotProduct, map_minorTensor, ← map_inv, -coe_units_inv]
  have complex : defect f = 0 := by
    simpa only [defect, map_g, sub_eq_zero] using! identity (m.map f) hm
  have integral : defect (.id _) = 0 := injective.comp_left (by simp [← natural, complex])
  have residue : defect toZMod = 0 := by simp [natural toZMod, integral]
  have solves : (m.map toZMod).minorTensor d (m.map toZMod) ∈ W := by
    simpa [W, hρ, defect, sub_eq_zero, mulVec_sub] using residue
  refine ⟨_, solves, ne_iff.2 ⟨(fun _ ↦ .inr, .inr), by simp [minorTensor]⟩, fun h commute ↦ ?_⟩
  rw [hρ, commute.eq, Units.mul_inv_cancel_right]

set_option maxHeartbeats 500000 in
-- `small` and `corresponds` work through large formulas.

/-- **From `ℂ` to residues.** Let `G = V_ℂ`, with `V` rational, be a semisimple subalgebra of the
Lie algebra of a Hermitian datum `D'`, of dimension `k`, and `Z` a set of complex matrices on the
latter. Let each space of pairs of vectors that is stable under `G` be separated from all graphs of
members of `Z` by one subspace (`IsApartFromGraphs`); so `G` commutes with no member. Then modulo
suitable primes `l` the exponentials of `V` commute with no integral `l`-adic member of `Z`, for one
linear reason that serves for all members (`IsFarFromCommuting`).

Bounds come from two growth scales (`GrowthScale`) `σ` and `τ` with the same bounds `dim` for
exponents; `hσ` says `σ s ≤ σ.dim (s + 1)`, so each `σ s` may serve as an exponent one level up. Let
`S` be a set of at most `σ s - k` roots of size `τ s` (`smallPolyRoots`) that holds
the structure constants and the entries of the projection onto `G`, and let polynomials over `S` of
degree and logarithmic height at most `σ s` define `Z`. Then there are at most `τ.dim (s + 300)`
numbers of degree and logarithmic height at most `τ (s + 300)` such that the claim holds, with the
bound `τ.dim (s + 300)`, at each embedding of `ℚ_l` in `ℂ` for which `ℤ_l` contains them
(`AtSplitPlaces`). The offset `300` counts steps and is not sharp. -/
theorem atSplitPlaces_isFarFromCommuting_of_isApartFromGraphs (hσ : σ.Absorbs id)
    (dim_eq : τ.dim = σ.dim) (hG : D'.IsSemisimpleSubalgebra V.complexSpan)
    {S : Set ℂ} (finite : S.Finite) (card : S.ncard + k ≤ σ s)
    (crude : S ⊆ smallPolyRoots (τ s) ∅) (c_mem : ∀ i j l, (D'.c i j l : ℂ) ∈ S)
    (G_mem : ∀ i j, D'.proj V.complexSpan i j ∈ S)
    (hZ : IsConstructibleOfSize (σ s) S (curry ⁻¹' Z))
    (apart : ∀ R, (∀ ξ ∈ V.complexSpan, ∀ u ∈ R, D'.ad ℂ ξ • u ∈ R) → IsApartFromGraphs Z R) :
    τ.AtSplitPlaces (s + 300) fun w ↦
      D'.IsFarFromCommuting V {m | m.map w.v.ofPadic ∈ Z} (τ.dim (s + 300)) := by
  -- Let `θ` index nilpotent generators `e₀` of `G` and `ι` the minors. The Nullstellensatz needs
  -- the degree `d`.
  obtain ⟨θ, _, e₀, few : Fintype.card θ ≤ k, e₀_mem, generate⟩ :=
    hG.exists_nilpotent_generators
  let ι := Fin k → Fin k ⊕ Fin k
  have minors : Fintype.card ι ≤ σ (s + 5) := by simpa [ι] using by small
  obtain ⟨d, large⟩ : ∃ d, ((Fintype.card ι + 1) * 5) ^ (Fintype.card ι + 1) = d := exists_eq'
  have d_le : d ≤ σ (s + 20) := large ▸ by small [hσ.le_dim_succ_of_le_size minors]
  -- Let `P` index the products of `d + 1` minors.
  let P := (Fin d → ι) × ι
  have products : Fintype.card P ≤ σ (s + 24) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    small
  -- On nilpotent vectors the exponential is a polynomial `exp`.
  let exp (x) := ∑ j : Fin (2 * k), (j.1.factorial : ℂ)⁻¹ • D'.ad ℂ x ^ j.1
  have exp_eq {x} (zero : D'.ad ℂ x ^ k = 0) :
      (D'.expAdUnit x).1 = exp x ∧ (D'.expAdUnit x)⁻¹.1 = exp (-x) := by
    simp [← expAdUnit_neg, val_expAdUnit (.natCast_factorial_of_algebra ℂ _), zero,
      neg_pow (D'.ad ℂ x) k, exp, Finset.sum_range, Polynomial.aeval_truncatedExp]
  -- A list `z` indexed by `E` holds the entries of a vector `e z t` and a matrix `L z t` for each
  -- `t`. Let `𝓛` be the set of the lists with nilpotent `e z t ∈ G` and with the identity.
  let E := θ × Fin k ⊕ θ × P × P
  have entries : Fintype.card E ≤ σ (s + 40) := by unfold E; small
  let e (z : E → ℂ) (t i) := z (.inl (t, i))
  let L (z : E → ℂ) (t) : Matrix P P ℂ := of fun p q ↦ z (.inr (t, p, q))
  let M (m : Fin k × Fin k → ℂ) := of fun i j ↦ m (i, j)
  let 𝓛 := {z | (∀ t, e z t ∈ V.complexSpan ∧ D'.ad ℂ (e z t) ^ k = 0) ∧
    ∀ m ∈ curry ⁻¹' Z, ∑ t, L z t *ᵥ ((M m).minorTensor d (exp (e z t) * M m * exp (-e z t)) -
      (M m).minorTensor d (M m)) = (M m).minorTensor d (M m)}
  -- The generators give such a list, as no limit of graphs of `Z` is stable under them.
  have nonempty : 𝓛.Nonempty := by
    obtain ⟨L₀, identity⟩ := exists_sum_mulVec_minorTensor_eq (g := fun t ↦ D'.expAdUnit (e₀ t))
      (fun R stable ↦ apart R (generate R stable)) large.le
    simp only [exp_eq (e₀_mem _).2] at identity
    -- Take the list `z` with `e z t = e₀ t` and `L z t = L₀ t`.
    let z : E → ℂ := Sum.elim (fun (t, i) ↦ e₀ t i) fun (t, p, q) ↦ L₀ t p q
    exact ⟨z, e₀_mem, fun m ↦ identity (M m)⟩
  -- This set is constructible. Write `G` as the column space of its projection, and the other
  -- conditions entry by entry: polynomial equations over `S`, with at most `minors`, `products`
  -- and `entries` terms, under one quantifier over `Z`. Each operation of this formula costs
  -- `corresponds` a few levels, and `200` leaves room.
  have definable : IsConstructibleOfSize (σ (s + 200)) S 𝓛 := .of_agree hσ finite <| by
    have j_le (j : Fin (2 * k)) : j.1 ≤ σ (s + 2) := j.2.le.trans (by small)
    unfold 𝓛
    rw [← hG.nondegenerate.range_orthogonalProj]
    simp only [Set.mem_ofPred_eq, funext_iff, Finset.sum_apply, mulVec, dotProduct, Pi.sub_apply,
      minorTensor, exp, e, L, M, LieLattice.ad_eq_sum, Pi.neg_apply]
    corresponds
  -- So it has a crude member, which at split places is the image of a list `a` in `ℤ_l`.
  have budget : S.ncard + Fintype.card E ≤ σ (s + 200) := by small
  have integral : τ.AtSplitPlaces (s + 200 + 53) fun w ↦ ∃ z ∈ 𝓛, ∀ i, z i ∈ w.v.padicInt :=
    hσ.atSplitPlaces_exists_mem dim_eq definable finite budget
      (subset_smallPolyRoots_of_le crude le_self_add) nonempty
  -- Leave out the primes `l` that divide `(2 k)!`.
  have factorial_le : (2 * k).factorial ≤ 2 ^ τ (s + 200 + 53) := by
    small [hσ.size_le_of_dim_eq dim_eq s]
  refine (integral.and_not_dvd (2 * k).factorial_pos factorial_le).mono (by omega) ?_
  rintro w ⟨⟨z, ⟨mem, identity⟩, padic⟩, not_dvd : ¬ w.l ∣ (2 * k).factorial⟩
  choose a eq using fun i ↦ w.v.mem_padicInt_iff.1 (padic i)
  obtain rfl : (w.v.ofPadic <| a ·) = z := funext eq
  -- Write `exp` by `expAdUnit` again, and reduce the identity modulo `l`.
  have positions : Fintype.card (θ × P) ≤ τ.dim (s + 300) :=
    dim_eq ▸ hσ.le_dim_succ_of_le_size (by small)
  have nilpotent (t) := (mem t).2
  simp only [← exp_eq (nilpotent _)] at identity
  exact isFarFromCommuting_of_sum_mulVec_eq not_dvd w.v.ofPadic positions (mem · |>.1)
    nilpotent fun m ↦ identity m.uncurry

end HermitianDatum


