import Lib.Hermitian.Adele.StrongApproximation
import Lib.Valuation.AbsoluteValue.NormedAlgClosed

/-!
# Cocharacters of gradings, and regular gradings

This file studies gradings of the Lie algebra `𝔤` of a Lie lattice `L` over a field `K`
of characteristic zero. A grading is an element `h` with `ad h` diagonalisable with integer
eigenvalues, called degrees. Its cocharacter sends `u` to the automorphism that is `uᵏ` in degree
`k`. It is regular if its centraliser is commutative; if `𝔤` is semisimple, its part of nonnegative
degree is then a Borel subalgebra.

If `𝔤` is split semisimple of dimension `n`, the value of such a cocharacter at a `(9 n)!`-th power
is a product of exponentials of nilpotent elements
(`Frame.gradingCocharacter_pow_mem_elementaryGroup`),
because `h` is conjugate to a coweight. For a regular grading, brackets in the part of nonnegative
degree have positive degree (`IsRegularGrading.lie_mem_degreeGE`), and regularity does not depend on
the field. This is used for `p`-adic Borel subalgebras (`Lib.Lie.Padic.Borel`) and quasi-split
forms.

Reference: Steinberg, Lectures on Chevalley Groups, 1967 (coroot values are elementary); Borel,
Tits, Groupes réductifs, 1965 (quasi-split groups).
-/

open Matrix

namespace LieLattice

variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K] {h a : Fin n → K}
  {g : GL (Fin n) K} {u : Kˣ}

/-! ### Grading elements -/

/-- Let `𝔤` be split, with a Chevalley basis `F`. Let `ad h` be diagonalisable with integer
eigenvalues, and let `c` be a `(9 n)!`-th power. The automorphism that is `cᵏ` on the `k`-eigenspace
is a product of automorphisms `exp (ad y)` with `ad y` nilpotent. -/
theorem Frame.gradingCocharacter_pow_mem_elementaryGroup (F : L.Frame K)
    (split : L.IsGradingElement h) :
    L.gradingCocharacter h (u ^ (9 * n).factorial) ∈ L.elementaryGroup ⊤ := by
  -- The grading is a coweight `ν` of a conjugate frame `G`. The value of `ν` at such a power is
  -- elementary, and the frame carries it to an elementary `e`.
  obtain ⟨g, hg, ν, rfl⟩ := F.exists_eq_conj_coweight (s := h) trivial split (by simp)
  let G := F.conj hg
  obtain ⟨e, he, lifts⟩ := G.exists_elementary (G.H.cocharacter_pow_mem_elementaryGroup ν u)
  replace lifts : e * G.P = G.P * G.H.cocharacter ν (u ^ (9 * n).factorial) := Units.ext lifts
  rwa [gradingCocharacter_coweight, ← lifts, mul_inv_cancel_right]

/-- In a semisimple Lie algebra, an automorphism that commutes with a matrix `A` fixes `h` if `ad h`
is a polynomial in `A`. -/
theorem IsKilling.mulVec_eq_of_ad_mem_adjoin (hL : L.IsKilling)
    (hg : g ∈ L.autGroup K) {A : Matrix (Fin n) (Fin n) K} (commute : Commute g.1 A)
    (mem : L.ad K h ∈ Algebra.adjoin K {A}) : g.1 *ᵥ h = h :=
  hL.ad_injective K <| g.mul_left_inj.1 <|
    (hg h).symm.trans (Algebra.commute_of_mem_adjoin_singleton_of_commute mem commute)

/-! ### Regular gradings -/

variable (L) in
/-- `h` is a regular grading: `ad h` is diagonalisable with integer eigenvalues, and the centraliser
of `h` is commutative. In a semisimple `𝔤` the part of nonnegative degree is then a Borel
subalgebra. The sum of the fundamental coweights is an example. -/
@[mk_iff] structure IsRegularGrading (h : Fin n → K) : Prop where
  /-- `ad h` is diagonalisable with integer eigenvalues. -/
  split : L.IsGradingElement h
  /-- The centraliser of `h` is commutative. -/
  commute : L.kerAd h ≤ (L.kerAd h).centralizer

/-- The sum of the fundamental coweights of a frame (a Chevalley basis) of `𝔤` is a regular
grading. -/
theorem Frame.isRegularGrading_coweight_one (F : L.Frame K) :
    L.IsRegularGrading (F.coweight 1) :=
  ⟨isGradingElement_coweight 1,
    by simpa [← isRegular_iff.1 F.H.isRegular_one] using F.isCartanIn.le_centralizer⟩

omit [CharZero K]

/-- For a regular grading, the bracket of two elements of the part of nonnegative degree lies in the
part of positive degree. -/
theorem IsRegularGrading.lie_mem_degreeGE {h a b : Fin n → K} (split : L.IsRegularGrading h)
    (ha : a ∈ L.degreeGE h 0) (hb : b ∈ L.degreeGE h 0) : ⁅a, b⁆ ∈ L.degreeGE h 1 := by
  -- By bilinearity, take `x` and `y` homogeneous of degrees `i, j ≥ 0`.
  refine apply_mem_of_mem_degrees (M := Fin n → K) (LieAlgebra.ad K (Fin n → K)) ha hb
    fun j (hj : 0 ≤ j) i (hi : 0 ≤ i) x hx y hy ↦ (?_ : ⁅x, y⁆ ∈ _)
  obtain ⟨rfl, rfl⟩ | pos : i = 0 ∧ j = 0 ∨ 1 ≤ i + j := by omega
  · -- Both lie in the centraliser of `h`, which is commutative.
    have commute : ⁅x, y⁆ = 0 := split.commute (by simpa using hx) y (by simpa using hy)
    simp [commute]
  · -- The bracket has degree `i + j`.
    exact lie_mem_degrees (mem_degreePart.2 hx) (mem_degreePart.2 hy)

/-- Whether an element is a regular grading does not depend on the field, as centralisers commute
with extension of scalars. -/
theorem isRegularGrading_comp_iff {E : Type} [Field E] (φ : K →+* E) :
    L.IsRegularGrading (φ ∘ a) ↔ L.IsRegularGrading a := by
  let := φ.toAlgebra
  have span : L.kerAd (φ ∘ a) = (L.kerAd a).piBaseChange E := by
    rw [Submodule.piBaseChange_ker, map_ad, φ.algebraMap_toAlgebra]
  simp only [isRegularGrading_iff, isGradingElement_comp_iff, span, centralizer_piBaseChange,
    Submodule.piBaseChange_le_piBaseChange_iff]

/-- The negative of a regular grading is a regular grading. -/
theorem IsRegularGrading.neg (split : L.IsRegularGrading a) : L.IsRegularGrading (-a) :=
  ⟨split.split.neg, by simpa [kerAd] using split.commute⟩

end LieLattice

