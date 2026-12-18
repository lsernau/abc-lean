import Lib.Curve.LowGenus.BrownawellMasser
import Lib.Curve.LowGenus.Fermat
import Lib.NumberField.Discriminant.Bounds
import Lib.Pluricanonical.Curve
import New.GeneralType.BigPairs.Main
import Lib.Pluricanonical.Wronskian
import New.Corollaries.FourTerm.FermatSeptic.Main

/-!
# The height of a vanishing sum of four terms

This is the main file of the folder: an abc-type inequality in four terms, from the general type
bound (`BigPairs.Main`). The last theorem, `mul_absLogHeight_le`, applies it to the terms
`uᵢ = cᵢ xᵢ ^ N`. Let `F` be a number field of degree `d`, `N = 7` or `N ≥ 9`, and `u₀ + ⋯ + u₃ = 0`
in `F` with `uᵢ + uⱼ ≠ 0` for `i ≠ j`. Main result (`absLogHeight_le`): if `N` divides the orders of
the ratios `uᵢ / uⱼ` outside a finite set `S` of primes `v`, of norms `Nm v`, then
`h(u) ≤ C (∑_{v ∈ S} log Nm v / d + (1 + log d) ^ C + log |D_F| / d)` with `C` absolute.

Let `M = N` if `N` is bounded. For large `N` let `M = 9` and add to `S` the primes where a ratio has
nonzero order; off the old `S` they are at least `N` in absolute value, so the sum grows by at most
`32 h(u) / N`, which is absorbed on the left. Adjoin `xₗ` with `xₗ ^ M = uₗ / uₒ`, `uₒ ≠ 0`. This
extension is unramified outside `S` and `M` (as in the Chevalley–Weil theorem), which bounds its
discriminant. So `x` lies on the Fermat surface `∑ xₗ ^ M = 0`, off its lines. It is a generic point
of a small subvariety, and the general type bound applies to that: its canonical map is generically
finite (`hasBigPluricanonicalSystem`). On the surface the forms come from a Wronskian of three `xₗ`,
by a lemma on function fields that is kept in `Lib.Pluricanonical.Wronskian`.
A curve has genus at least two, as the lines are the only curves of genus at most one: for `M ≥ 9`
by a Wronskian too (after Brownawell–Masser), for `M = 7` by `FermatSeptic.Main`. Neither argument
covers `M = 8`.
Constants are terms `σ s` of a growth scale (`GrowthScale`), an increasing sequence whose
offsets only count steps of the proof; *small* means of degree and height bounded by such a term.
The bound needs `σ.Absorbs (ack 6)`, so that `x ≤ σ s` implies `ack 6 x ≤ σ (s + 1)` for this row of
the Ackermann function.
-/

namespace FourTerm

/-! ### Curves of genus at most one -/

section GenusLeOne

variable {L : Type} [Field L] [Algebra (AlgebraicClosure ℚ) L]
  [Curve.IsFunctionField (AlgebraicClosure ℚ) L] {N : ℕ} {x : Fin 4 → L}
  (genus_le : Curve.genus (AlgebraicClosure ℚ) L ≤ 1) (hN : N = 7 ∨ 9 ≤ N)
  (sum_eq : ∑ i, x i ^ N = 0)
include genus_le hN sum_eq

/-- If `x₀ ^ N + ⋯ + x₃ ^ N = 0` in a function field of genus at most one over `ℚ̄`, where `N = 7`
or `N ≥ 9`, then `xᵢ` is a constant multiple of `xⱼ` for some `i ≠ j`. -/
theorem exists_smul_eq_of_genus_le_one :
    ∃ i j, i ≠ j ∧ ∃ a : AlgebraicClosure ℚ, a • x j = x i := by
  by_contra! not_multiple
  have ne_zero (i) : x i ≠ 0 := by simpa [eq_comm] using not_multiple i (i + 1) (by simp) 0
  obtain rfl | nine_le := hN
  · obtain ⟨i, j, hij, a, ha⟩ :=
      FermatSeptic.exists_algebraMap_eq_div_of_genus_le_one genus_le sum_eq
    exact not_multiple i j hij a (by simp [Algebra.smul_def, ha, ne_zero j])
  · have independent := Curve.linearIndependent_pow genus_le nine_le ne_zero not_multiple
    exact one_ne_zero (Fintype.linearIndependent_iff.1 independent 1 (by simpa using sum_eq) 0)

/-- A point of the Fermat surface of degree `N = 7` or `N ≥ 9`, off the lines and with coordinates
in a function field of genus at most one, is constant: the ratios of its coordinates are algebraic
over `ℚ̄`. -/
theorem isAlgebraic_of_genus_le_one (off_lines : ∀ i j, i ≠ j → x i ^ N + x j ^ N ≠ 0)
    (i j : Fin 4) : IsAlgebraic (AlgebraicClosure ℚ) (x i / x j) := by
  -- Two proportional terms merge into one that is not zero. This leaves a Fermat curve, so all the
  -- ratios are constant.
  obtain ⟨p, q, hpq, a, ha⟩ := exists_smul_eq_of_genus_le_one genus_le hN sum_eq
  have merged : x p ^ N + x q ^ N = (a ^ N + 1) • x q ^ N := by simp [← ha, smul_pow, add_smul]
  obtain ⟨coeff_ne, q_ne⟩ : a ^ N + 1 ≠ 0 ∧ x q ≠ 0 := by
    simpa [merged, show N ≠ 0 by omega] using off_lines p q hpq
  have ratio (l) : IsAlgebraic (AlgebraicClosure ℚ) (x l / x q) := by
    obtain rfl | rfl | ⟨m, univ_eq⟩ : l = p ∨ l = q ∨ ∃ m, Finset.univ.val = {m, l, p, q} := by
      clear * - hpq
      decide +revert
    · simpa [← ha, Algebra.smul_def, q_ne] using isAlgebraic_algebraMap (A := L) a
    · simpa [q_ne] using isAlgebraic_one
    have terms : x m ^ N + (x l ^ N + (a ^ N + 1) • x q ^ N) = 0 := by
      simpa [Finset.sum_eq_multiset_sum, univ_eq, -Fin.univ_val_map, merged] using sum_eq
    have fermat : (x l / x q) ^ N + (x m / x q) ^ N = algebraMap _ L (-(a ^ N + 1)) := by
      rw [div_pow, div_pow, ← add_div, div_eq_iff (pow_ne_zero _ q_ne), ← Algebra.smul_def]
      linear_combination (norm := module) terms
    exact Curve.isAlgebraic_of_fermat genus_le (by omega) (Nat.cast_ne_zero.2 (by omega))
      (neg_ne_zero.2 coeff_ne) fermat
  simpa [div_mul_div_cancel₀ q_ne] using (ratio i).mul (ratio j).inv

end GenusLeOne

/-! ### The subvarieties off the lines are of general type -/

open NumberField IsDedekindDomain FunctionField Size Real Matrix Set Derivation

section GeneralType

variable {K : Type} [Field K] [Algebra ℚ K] {n d N : ℕ} {x : Fin 4 → K} {o : Fin 4}
  (one : x o = 1)
include one

section Surface

variable (sum_eq : ∑ i, x i ^ (d + 1) = 0)
include sum_eq

omit one in
/-- The equation of the surface and its derivatives are one linear relation between the first jets
of the coordinates. -/
private theorem sum_smul_firstJet (D : Fin n → Derivation ℚ K K) :
    ∑ l, x l ^ d • firstJet D 1 (x l) = 0 := by
  have : CharZero K := Algebra.charZero_of_charZero ℚ K
  have derivative (q) : ∑ l, x l ^ d * D q (x l) = 0 := by
    simpa [← Finset.mul_sum, Nat.cast_add_one_ne_zero] using congr(D q $sum_eq)
  exact funext (Fin.cases (by simpa [← pow_succ] using sum_eq) (by simpa using derivative))

/-- Let `x ∈ K⁴` lie on `∑ xᵢ ^ (d + 1) = 0` with `x o = 1`, and let the `n` coordinates chosen by
`e` be a transcendence basis of `K / ℚ`. Let `y ∈ K³` list the coordinates other than `x o`. Then
`y` and its `n` partial derivatives for this basis (`partials`, collected by `firstJet`) are
linearly independent over `K`. So `n + 1 ≤ 3`, and for `n = 2` the Wronskian of `y` is not zero. -/
private theorem linearIndependent_firstJet {e : Fin n → Fin 4}
    (basis : IsTranscendenceBasis ℚ (x ∘ e)) :
    LinearIndependent K fun q i ↦ firstJet (partials ℚ (x ∘ e)) 1 (x (o.succAbove i)) q := by
  -- A vector `c` that is orthogonal to three of the jets is orthogonal to the fourth.
  refine Fintype.linearIndependent_iff.2 fun c orthogonal ↦ ?_
  have three (i) : c ⬝ᵥ firstJet (partials ℚ (x ∘ e)) 1 (x (o.succAbove i)) = 0 := by
    simpa [dotProduct] using congrFun orthogonal i
  have four : ∀ l, c ⬝ᵥ firstJet (partials ℚ (x ∘ e)) 1 (x l) = 0 := by
    refine o.forall_iff_succAbove.2 ⟨?_, three⟩
    simpa [o.sum_univ_succAbove, one, dotProduct_sum, three] using
      congr(c ⬝ᵥ $(sum_smul_firstJet sum_eq (partials ℚ (x ∘ e))))
  -- Test it on the coordinate `o` and on the basis.
  have first : c 0 = 0 := by simpa [dotProduct, Fin.sum_univ_succ, one] using four o
  have delta : ∀ r s, partials ℚ (x ∘ e) r (x (e s)) = if r = s then 1 else 0 :=
    basis.1.partials_apply
  refine Fin.cases first fun r ↦ ?_
  simpa [dotProduct, Fin.sum_univ_succ, first, delta] using four (e r)

/-- **The Fermat surface of degree `d + 1 ≥ 5` is of general type.** Let `x` be a point of it with
`x o = 1` in a finitely generated field `K / ℚ`, and let two coordinates of `x` be a transcendence
basis of `K`. Then `K` is algebraic over the ratios of regular canonical forms. The `1` is the `m`
in `|m K|`: the canonical map itself is generically finite, which is more than general type. -/
theorem hasBigPluricanonicalSystem_of_surface [fg : Algebra.EssFiniteType ℚ K] (hd : 4 ≤ d)
    {e : Fin 2 → Fin 4}
    (basis : IsTranscendenceBasis ℚ (x ∘ e)) :
    HasBigPluricanonicalSystem ℚ K 1 := by
  -- By Cramer's rule the Wronskian of the coordinates other than `x l` is `± x l ^ d * W`, where
  -- `W` is the Poincaré residue.
  let D := partials ℚ (x ∘ e)
  obtain ⟨W, cramer⟩ : ∃ W, ∀ l : Fin 4,
      (-1) ^ l.1 * wronskian D (x ∘ l.succAbove) = x l ^ d * W :=
    (exists_det_succAbove_eq (o := o) (by simp [one]) (sum_smul_firstJet sum_eq D) :)
  -- It is not zero, as the matrix without `x o` has independent columns.
  have det_ne : wronskian D (x ∘ o.succAbove) ≠ 0 :=
    (linearIndependent_firstJet one sum_eq basis).det_ne_zero ∘ (det_transpose _).trans
  have W_ne : W ≠ 0 := fun zero ↦ by simpa [zero, det_ne] using cramer o
  -- It is enough to bound `W * x p ^ 4`, for a largest coordinate `x p`, by the Wronskians of any
  -- three coordinates: at a valuation ring `O` where `c` times each of them is integral, so is `c`
  -- times `W * x p ^ 4`.
  refine basis.hasBigPluricanonicalSystem_of_wronskian fg one W_ne
    fun O c integral p ⟨p_ne, largest⟩ ↦ ?_
  suffices c * (W * x p ^ 4) ∈ O by simpa
  have bounded : c * (x p ^ d * W) ∈ O := by
    rw [← cramer, mul_left_comm]
    exact mul_mem (pow_mem (neg_mem O.one_mem) _) (integral _)
  -- As `d ≥ 4` and `1 / x p = x o / x p` is integral, the exponent may be lowered to `4`.
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 4 := Nat.exists_eq_add_of_le' hd
  have lowered : c * (W * x p ^ 4) = c * (x p ^ (k + 4) * W) * (x o / x p) ^ k := by
    simp only [one, div_pow, one_pow]
    field
  rw [lowered]
  exact mul_mem bounded (pow_mem (largest o) k)

end Surface

variable [fg : Algebra.EssFiniteType ℚ K] (hN : N = 7 ∨ 9 ≤ N) (sum_eq : ∑ i, x i ^ N = 0)
  (off_lines : ∀ i j, i ≠ j → x i ^ N + x j ^ N ≠ 0)
include hN sum_eq off_lines

/-- **A curve over `ℚ` on the Fermat surface that is no union of lines is of general
type.** Let `K / ℚ` be finitely generated with one coordinate `x (e 0)` of `x ∈ K⁴` as a
transcendence basis. Let `x o = 1` and `∑ xᵢ ^ N = 0` with `N = 7` or `N ≥ 9`, and let no
`xᵢ ^ N + xⱼ ^ N` with `i ≠ j` vanish, which excludes the lines. Then `K` is algebraic over the
ratios of regular canonical forms; the `1` is the `m` in `|m K|`. -/
theorem hasBigPluricanonicalSystem_of_curve {e : Fin 1 → Fin 4}
    (basis : IsTranscendenceBasis ℚ (x ∘ e)) : HasBigPluricanonicalSystem ℚ K 1 := by
  -- A component over `ℚ̄` has a nonconstant coordinate, so its genus is at least two.
  obtain ⟨L, _, _, _, _, j, hj⟩ := exists_isFieldBaseChange ℚ K (AlgebraicClosure ℚ)
  replace basis := hj.isTranscendenceBasis basis
  have : Algebra.EssFiniteType (AlgebraicClosure ℚ) L := hj.fg fg
  have : Curve.IsFunctionField (AlgebraicClosure ℚ) L :=
    .of_trdeg_eq_one (by simpa using basis.trdeg_eq_fintypeCard)
  have two_le : 2 ≤ Curve.genus (AlgebraicClosure ℚ) L := by
    by_contra! low
    have on_surface : ∑ i, j (x i) ^ N = 0 := by simpa using congr(j $sum_eq)
    have off : ∀ i i', i ≠ i' → j (x i) ^ N + j (x i') ^ N ≠ 0 := by
      simpa [← map_pow, ← map_add] using off_lines
    apply basis.1.transcendental 0
    simpa [one] using isAlgebraic_of_genus_le_one (by omega) hN on_surface off (e 0) o
  exact (hj.hasBigPluricanonicalSystem_iff fg).1 (Curve.hasBigPluricanonicalSystem_one two_le)

/-- **Subvarieties over `ℚ`, off the lines, are of general type.** Let `x`, with `x o = 1`, be a
point of the Fermat surface of degree `N = 7` or `N ≥ 9`, on none of its lines. If `n` of its
coordinates are a transcendence basis of the finitely generated field `K / ℚ`, then the canonical
map (`m = 1`) is generically finite. For `n = 0` the subvariety is a point, and there is nothing to
prove. -/
theorem hasBigPluricanonicalSystem {e : Fin n → Fin 4} (basis : IsTranscendenceBasis ℚ (x ∘ e)) :
    HasBigPluricanonicalSystem ℚ K 1 := by
  -- The `n + 1` columns of the first jets are independent vectors in `K³`.
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show N ≠ 0 by omega)
  have le : n + 1 ≤ 3 := by
    simpa using (linearIndependent_firstJet one sum_eq basis).fintype_card_le_finrank
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  · exact basis.hasBigPluricanonicalSystem_of_dim_eq_zero fg rfl
  · exact hasBigPluricanonicalSystem_of_curve one hN sum_eq off_lines basis
  · exact hasBigPluricanonicalSystem_of_surface one sum_eq (by omega) basis

end GeneralType

/-! ### Heights on a Fermat surface -/

variable {σ : GrowthScale} {s M N : ℕ} {F : Type} [Field F] [NumberField F] {u : Fin 4 → F}
  {S : Set (HeightOneSpectrum (𝓞 F))}

/-- **Points over a fixed number field, off the lines of a Fermat surface, have bounded height.**
Let `σ` be a growth scale (see the head of this file) whose steps outgrow the row `ack 6` of the
Ackermann function (`hσ`). Let
`x o = 1` and `∑ xᵢ ^ M = 0` with no two terms cancelling, `M = 7` or `M ≥ 9`, and `M ≤ σ s`. Then
the height of `x` is at most `b = σ (s + 4900)` times `(1 + log d) ^ b + log |D_F| / d`
(`degreeDiscrError`), where `d = [F : ℚ]`. -/
theorem absLogHeight_le_of_sum_pow_eq_zero (hσ : σ.Absorbs (ack 6)) (hM : M = 7 ∨ 9 ≤ M)
    (hMs : M ≤ σ s) {x : Fin 4 → F} {o : Fin 4} (one : x o = 1)
    (sum_eq : ∑ i, x i ^ M = 0) (off_lines : ∀ i j, i ≠ j → x i ^ M + x j ^ M ≠ 0) :
    absLogHeight x ≤ σ (s + 4900) * degreeDiscrError F (σ (s + 4900)) := by
  -- Let `x` be the point `z` of a variety `X` over `ℚ` with equations of size `σ t`, generic for
  -- the 1000 further levels that the general type bound asks for.
  have four : Nat.card (Fin 4) = 4 := Nat.card_fin 4
  obtain ⟨t, ht, K, _, _, X, z, generic, rfl : z ∘ X.x = x, -⟩ :=
    AffineModel.exists_isGenericAtLevel_comp_eq ℚ hσ.id_of_ack (s := s + 2)
      (by rw [four]; small) 1000 x
  obtain ⟨le_t, t_le⟩ : s + 2 ≤ t ∧ t ≤ s + 2 + (1000 + 120) * 4 := by rwa [four] at ht
  have defined (i) : X.x i ∈ z.domain := generic.mem_domain (generic.x_mem i)
  -- `X` lies on the surface, as a small function that vanishes at `z` is zero.
  have on_surface : ∑ i, X.x i ^ M = 0 := by
    have small : ∑ i, X.x i ^ M ∈ X.smallFunctions σ (t + 100) := by
      have size_le : M ≤ σ t := hMs.trans (σ.mono (by omega))
      rw [Fin.sum_univ_four]
      small [generic.x_mem, hσ.id_of_ack]
    have vanishes : z (∑ i, X.x i ^ M) = 0 := by
      simpa [z.map_sum, z.map_pow, pow_mem, defined] using sum_eq
    exact by_contra (generic.map_ne_zero small · (by omega) vanishes)
  -- `X` lies on no line, because its point `x` does not.
  have on_no_line (i j) (hij : i ≠ j) : X.x i ^ M + X.x j ^ M ≠ 0 := fun zero ↦
    off_lines i j hij (by simpa [z.map_add, z.map_pow, pow_mem, defined] using congr(z $zero))
  -- Hence `X` is of general type, and the general type bound applies, as `t + 20 ≤ s + 4900`.
  have big : HasBigPluricanonicalSystem ℚ K 1 :=
    hasBigPluricanonicalSystem (fg := X.fg) (generic.x_eq_one one) hM on_surface on_no_line X.basis
  exact (absLogHeight_le_affineAbsLogHeight _).trans
    (generic.affineAbsLogHeight_le_degreeDiscrError hσ big (σ.one_le t) (σ.mono (by omega)))

/-- **Four-term inequality for a bounded exponent.** Let `∑ uᵢ = 0` with no two terms cancelling,
and let `M` divide the orders of the ratios `uᵢ / uⱼ` at all primes outside `S`, where `M = 7` or
`M ≥ 9`, and `M ≤ σ s`. Then `h(u) ≤ C (R + (1 + log d) ^ C + log |D_F| / d)`, for the later term
`C = σ (s + 5000)` of the growth scale `σ` (see the head of this file). Here `R` is the sum of the
log norms of the primes in `S` over `d = [F : ℚ]`. The height bound for varieties of general type
(`BigPairs.Main`) asks that each step of `σ` outgrow the row `ack 6` of the Ackermann function
(`hσ`). -/
theorem absLogHeight_le_of_dvd_ord (hσ : σ.Absorbs (ack 6)) (hM : M = 7 ∨ 9 ≤ M) (hMs : M ≤ σ s)
    (sum_eq : ∑ i, u i = 0) (off_lines : ∀ i j, i ≠ j → u i + u j ≠ 0)
    (hS : S.Finite) (dvd : ∀ v ∉ S, ∀ i j, (M : ℤ) ∣ v.ord (u i / u j)) :
    absLogHeight u ≤ σ (s + 5000) * (truncatedCount S + degreeDiscrError F (σ (s + 5000))) := by
  -- Let `u o ≠ 0` and adjoin roots `x l` of `x l ^ M = u l / u o`. Then `h(u) = M h(x)`, the point
  -- `x` lies on the Fermat surface, and the error term of the new field `L` is under control.
  obtain ⟨o, ho⟩ : ∃ o, u o ≠ 0 := by
    by_contra! zero
    exact off_lines 0 1 (by decide) (by simp [zero])
  have pos : 0 < M := by omega
  let ι := algebraMap F (AlgebraicClosure F)
  obtain ⟨θ, one, pow_eq⟩ :
      ∃ θ : Fin 4 → AlgebraicClosure F, θ o = 1 ∧ ∀ l, θ l ^ M = ι (u l / u o) := by
    choose ρ root using fun l ↦ IsAlgClosed.exists_pow_nat_eq (ι (u l)) pos
    exact ⟨(ρ · / ρ o), div_self (ne_zero_pow pos.ne' (by simp [root, ho])),
      by simp [div_pow, root]⟩
  -- The field `L` has bounded degree `n` over `F`.
  let L := IntermediateField.adjoin F (range θ)
  have small (l) : θ l ∈ smallPolyRoots (σ (s + 12)) (.range ι) :=
    mem_smallPolyRoots_of_pow_mem_smallPolyRoots
      (mem_smallPolyRoots_of_mem ⟨_, (pow_eq l).symm⟩) pos hMs
  let n := Module.finrank F L
  obtain ⟨_, degree : n ≤ σ (s + 13)⟩ :=
    finrank_adjoin_range_le subset_rfl (by small [hσ.id_of_ack]) small
  have : NumberField L := .of_module_finite F L
  let x (l) : L := ⟨θ l, IntermediateField.subset_adjoin F _ ⟨l, rfl⟩⟩
  have power (l) : x l ^ M = algebraMap F L (u l / u o) := Subtype.ext (pow_eq l)
  -- Over `L` the roots are a point of the Fermat surface, off its lines.
  let B := σ (s + 4900)
  have surface : absLogHeight x ≤ B * degreeDiscrError L B :=
    absLogHeight_le_of_sum_pow_eq_zero hσ hM hMs (Subtype.ext one)
      (sum_eq := by simp [power, ← Finset.sum_div, ← map_sum, sum_eq])
      (off_lines := by simpa [power, ← add_div, ← map_add, ho] using off_lines)
  -- Outside `S` and `M` the field `L` is unramified, as each generator `x l` is an `M`-th root of a
  -- number of order divisible by `M`. This bounds its error term.
  have unramified : IsUnramifiedOutside F L (S ∪ primesDividing F M) := fun w off ↦
    w.ramificationIdx_eq_one_of_dvd_ord (IntermediateField.adjoin_range_coord_eq_top F _)
      (by simpa using mt .inr off)
      (forall_mem_range.2 fun l ↦ ⟨u l / u o, dvd _ (mt .inl off) l o, power l⟩)
  let A := n ^ B + M + 6 * n + 1
  have error_le : degreeDiscrError L B ≤ A * (truncatedCount S + degreeDiscrError F B) :=
    mod_cast unramified.degreeDiscrError_le hS pos.ne' B
  have constant_le : M * B * A ≤ σ (s + 5000) := by small
  calc absLogHeight u = M * absLogHeight x := by
        simp only [← absLogHeight_pow, power, absLogHeight_map, div_eq_inv_mul,
          absLogHeight_const_mul _ (inv_ne_zero ho)]
    _ ≤ (M * B * A : ℕ) * (truncatedCount S + degreeDiscrError F B) := by
        grw [surface, error_le]
        simp [mul_assoc]
    _ ≤ _ := mul_add_degreeDiscrError_mono truncatedCount_nonneg constant_le (σ.mono (by omega))

/-! ### The four-term inequality -/

/-- **Four-term inequality.** Let `N = 7` or `N ≥ 9`, `u₀ + ⋯ + u₃ = 0` and `uᵢ + uⱼ ≠ 0` for
`i ≠ j`. Let `S` be a finite set of primes outside which `N` divides all orders of the ratios
`uᵢ / uⱼ`. Then the projective height of `u` is at most
`C (∑_{v ∈ S} log Nm v / d + (1 + log d) ^ C + log |D_F| / d)`, where `Nm v` is the norm of `v`, and
`d` and `D_F` are the degree and discriminant of `F`. The constant `C = σ 11000` depends on neither
`N` nor `F`. One may take any growth scale whose steps outgrow the row `ack 6` of the Ackermann
function (`hσ`); `Theorems.four_term_height_le` takes the scale `σ s = ack 7 s`. For
`N = 8` the curves of genus at most one on the surface are not determined here. -/
theorem absLogHeight_le (hσ : σ.Absorbs (ack 6)) (hN : N = 7 ∨ 9 ≤ N)
    (sum_eq : ∑ i, u i = 0) (off_lines : ∀ i j, i ≠ j → u i + u j ≠ 0) (hS : S.Finite)
    (dvd : ∀ v ∉ S, ∀ i j, (N : ℤ) ∣ v.ord (u i / u j)) :
    absLogHeight u ≤ σ 11000 * (truncatedCount S + degreeDiscrError F (σ 11000)) := by
  -- If `N ≤ σ 6000`, apply the bound for a bounded exponent to `N`; it costs `5000` more levels.
  obtain small | large := le_total N (σ 6000)
  · exact absLogHeight_le_of_dvd_ord hσ hN small sum_eq off_lines hS dvd
  -- Otherwise, off `S` the non-zero orders are at least `N`, so they occur only at a set `T` of few
  -- primes. Off `S ∪ T` the ratios are units, and the bound applies to the exponent `9 ≤ σ 7`.
  obtain ⟨T, finite, T_le, low⟩ := exists_truncatedCount_le_natAbs_ord_lt
    (fun p : Fin 4 × Fin 4 ↦ u p.1 / u p.2) (N := N) (by omega)
  have unit (v) (hv : v ∉ S ∪ T) (i j) : v.ord (u i / u j) = 0 :=
    Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dvd v (hv ∘ .inl) i j) (low v (hv ∘ .inr) (i, j))
  let C := σ (7 + 5000)
  have ninth : absLogHeight u ≤ C * (truncatedCount (S ∪ T) + degreeDiscrError F C) :=
    absLogHeight_le_of_dvd_ord (M := 9) hσ (.inr le_rfl) (by small) sum_eq off_lines
      (hS.union finite) fun v hv i j ↦ by simp [unit v hv]
  -- The 16 ratios have height at most `h(u)` and `N ≥ 64 C`, so `T` adds at most `h(u) / 2`.
  have le_N : (64 * C : ℝ) ≤ N := mod_cast le_trans (by small) large
  have absorbed : 64 * C * truncatedCount T ≤ 32 * absLogHeight u :=
    calc _ ≤ N * truncatedCount T := by
          gcongr
          exact truncatedCount_nonneg
      _ ≤ 2 * ∑ p : Fin 4 × Fin 4, absLogHeight₁ (u p.1 / u p.2) := T_le
      _ ≤ 32 * absLogHeight u := by
        grw [absLogHeight₁_div_le_absLogHeight u]
        norm_num [← mul_assoc]
  have split : absLogHeight u ≤
      C * (truncatedCount S + degreeDiscrError F C) + C * truncatedCount T := by
    grw [ninth, truncatedCount_union_le (hS.union finite)]
    exact le_of_eq (by ring)
  calc absLogHeight u ≤ ↑(2 * C) * (truncatedCount S + degreeDiscrError F C) := by
        push_cast
        linarith
    _ ≤ _ := mul_add_degreeDiscrError_mono truncatedCount_nonneg (by small) (σ.mono (by omega))

open Height in
/-- **Four-term equation.** Let `N = 7` or `N ≥ 9`, let `c₀, …, c₃` be nonzero, and let
`∑ cᵢ xᵢ ^ N = 0` with no two terms summing to zero. Then `N h(x)` is at most `h(c⁻¹)` plus the
bound of `absLogHeight_le` for the set of primes at which two of the `cᵢ` differ in order. -/
theorem mul_absLogHeight_le (hσ : σ.Absorbs (ack 6)) (hN : N = 7 ∨ 9 ≤ N) {c x : Fin 4 → F}
    (hc : ∀ i, c i ≠ 0) (sum_eq : ∑ i, c i * x i ^ N = 0)
    (off_lines : ∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) :
    N * absLogHeight x ≤ absLogHeight c⁻¹ + σ 11000 *
      (truncatedCount
          {v : HeightOneSpectrum (𝓞 F) | ∃ i j, v.valuation F (c i) ≠ v.valuation F (c j)} +
        degreeDiscrError F (σ 11000)) := by
  -- Apply `absLogHeight_le` to the terms `uᵢ = cᵢ xᵢ ^ N`.
  let u (i : Fin 4) : F := c i * x i ^ N
  set S := {v : HeightOneSpectrum (𝓞 F) | ∃ i j, v.valuation F (c i) ≠ v.valuation F (c j)}
  have finite : S.Finite :=
    (Set.finite_iUnion fun i ↦ HeightOneSpectrum.finite_setOf_valuation_ne_one (hc i)).subset
      fun _ ⟨i, j, ne⟩ ↦ Set.mem_iUnion.2
        (not_forall.1 fun units ↦ ne ((units i).trans (units j).symm))
  have dvd (v) (hv : v ∉ S) (i j) : (N : ℤ) ∣ v.ord (u i / u j) := by
    -- Outside `S` the ratio `uᵢ / uⱼ` has the valuation of `(xᵢ / xⱼ) ^ N`.
    have equal : v.valuation F (c i) = v.valuation F (c j) := not_not.mp fun ne ↦ hv ⟨i, j, ne⟩
    have same : v.valuation F (u i / u j) = v.valuation F ((x i / x j) ^ N) := by
      simp [u, equal, div_pow, mul_div_mul_left, hc j]
    simp [Valuation.ord_congr _ same]
  have relative : N * logHeight x ≤ logHeight c⁻¹ + logHeight u :=
    calc N * logHeight x = logHeight (x ^ N) := (logHeight_pow x N).symm
      _ = logHeight (c⁻¹ * u) := congrArg logHeight (funext fun i ↦ by simp [u, hc i])
      _ ≤ logHeight c⁻¹ + logHeight u := logHeight_mul_le _ _
  grw [← absLogHeight_le hσ hN (u := u) sum_eq off_lines finite dvd]
  simp only [absLogHeight_eq_logHeight_div_finrank]
  grw [← mul_div_assoc, relative, add_div]

end FourTerm
