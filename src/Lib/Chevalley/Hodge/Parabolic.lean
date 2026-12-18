import Lib.Chevalley.Group.Component

/-!
# The Hodge filtration and the big cell of the flag variety

This file sets up coordinates on the big cell of the flag variety of a minuscule cocharacter `μ`,
over a commutative ring `A`. A `MinusculeChevalleyLattice` is a split semisimple Lie algebra over
`ℤ` with such a `μ`, which grades it as `𝔤 = 𝔤₋₁ + 𝔤₀ + 𝔤₁`. The parabolic subgroup `P` of `μ` is
the stabiliser of the *Hodge filtration* `𝔤₁ ⊆ 𝔤₀ + 𝔤₁ ⊆ 𝔤`, its elements are called *filtered*, and
that of `-μ` is the *opposite* parabolic subgroup. The *tangent space* is `𝔤₋₁ = A ^ d`, a
*translation* is `exp (ad Z)` for `Z` in it, and the *Hasse invariant* of a matrix is its minor on
`𝔤₋₁`.

Assume *large characteristic*: the integers from `1` to a bound depending on `𝔤` are units of `A`.
Then the Hasse invariant of an automorphism `g` is a unit if and only if `g exp Z` lies in `P` for
some `Z` (`exists_mul_translation_mem_filtered_iff`). Indeed `exp Z` moves the coweight `μ` to
`μ + Z`, so `Z` solves a linear system whose determinant is the Hasse invariant. These coordinates
are used for the neighbours of a vertex in the Bruhat–Tits building and for displays.

Reference: cf. Demazure–Grothendieck, Schémas en groupes (SGA 3), Exp. XXII, Prop. 4.1.2 (big cell
of G); Steinberg, Lectures on Chevalley Groups, 1967.
-/

open Matrix ChevalleyLattice

noncomputable section

variable {n d : ℕ} {A B : Type} [CommRing A] [CommRing B] {g g' q : GL (Fin n) A}
  {Y Z : Fin d → A} {v : Fin n → A} {J : Ideal A} {i : Fin n}

theorem LieLattice.map_mem_autGroup {L : LieLattice n} (f : A →+* B) (hg : g ∈ L.autGroup A) :
    g.map f ∈ L.autGroup B :=
  IsHom.map hg f

/-! ### Minuscule Chevalley lattices -/

/-- A *minuscule Chevalley lattice*: a Chevalley lattice of dimension `n` and rank `l` with a
minuscule cocharacter `μ`, which grades it in the degrees `-1`, `0` and `1`. The part of degree `-1`
has rank `d`, the dimension of the flag variety. The standard example is `𝔰𝔭_{2g}` with the
cocharacter of the Siegel upper half space, where `d = g (g + 1) / 2`. -/
structure MinusculeChevalleyLattice (n : ℕ) (d : outParam ℕ) extends ChevalleyLattice n where
  /-- The Hodge cocharacter, given by its pairings with the simple roots. -/
  μ : Fin rank → ℤ
  /-- The cocharacter is minuscule: all degrees are `0` or `± 1`. -/
  mem_minuscule : μ ∈ toChevalleyLattice.minuscule
  /-- Exactly `d` basis vectors have the degree `-1`. -/
  card_eq : (Finset.univ.filter fun i ↦ toChevalleyLattice.degree μ i = -1).card = d

attribute [class] MinusculeChevalleyLattice

namespace MinusculeChevalleyLattice

@[reducible] instance [H : MinusculeChevalleyLattice n d] : ChevalleyLattice n :=
  H.toChevalleyLattice

variable (H : MinusculeChevalleyLattice n d)

theorem degree_cases (i : Fin n) :
    H.degree H.μ i = -1 ∨ H.degree H.μ i = 0 ∨ H.degree H.μ i = 1 := by
  grind [H.mem_minuscule i]

/-- The same Chevalley lattice with `μ` replaced by `-μ`. Its tangent space is the part `𝔤₁` of
degree one for `μ`. -/
abbrev opposite : MinusculeChevalleyLattice n d where
  toChevalleyLattice := H.toChevalleyLattice
  μ := -H.μ
  mem_minuscule := neg_mem_minuscule H.mem_minuscule
  card_eq := (Finset.card_equiv (H.oppositeRoot_involutive.toPerm _) (by simp)).trans H.card_eq

/-- A bracket on `Aⁿ` is *filtered* if `[Fʳ, Fˢ] ⊆ Fʳ⁺ˢ`, where `Fʳ` is spanned by the basis vectors
of degree at least `r`. The bracket of `𝔤` is filtered. -/
def IsFilteredBracket (c : StructureConstants n A) : Prop :=
  ∀ ⦃k i j⦄, H.degree H.μ i < H.degree H.μ k + H.degree H.μ j → c k i j = 0

/-- A bracket on `Aⁿ` is *split* if some triangular matrix is an isomorphism from it to `𝔤_A`: with
the filtration by degrees it is `𝔤_A` with its Hodge filtration. -/
def IsSplitBracket (c : StructureConstants n A) : Prop :=
  ∃ Q ∈ H.triangularMod H.μ (⊥ : Ideal A), Q • c = H.table A

/-- The *flags* in `Aⁿ` of the type of the Hodge filtration. The matrix `g` gives the flag whose
step `Fᵏ` is spanned by the columns of degree at least `k`, and two matrices give the same flag if
and only if they differ by a triangular matrix. -/
abbrev Flag (A : Type) [CommRing A] : Type := GL (Fin n) A ⧸ H.triangularMod H.μ (⊥ : Ideal A)

/-- The part `𝔤₋₁` of degree `-1` for `μ`: the tangent space of the flag variety at the Hodge
filtration. -/
abbrev tangent (A : Type) [CommRing A] : Submodule A (Fin n → A) :=
  H.weightSpace A {w | w ⬝ᵥ H.μ = -1}

/-- The increasing enumeration of the `d` basis vectors of degree `-1`, the tangent roots. They form
a basis of the tangent space. -/
def tangentRoot : Fin d ↪o Fin n := Finset.orderEmbOfFin _ H.card_eq

/-- The vector of `𝔤₋₁` with given coordinates in the basis `tangentRoot`. -/
def tangentVector :
    (Fin d → A) →ₗ[A] (Fin n → A) := Function.ExtendByZero.linearMap A A H.tangentRoot

/-- The automorphism `exp (ad Z)` of the tangent vector with coordinates `Z`. In large
characteristic these act simply transitively, as translations, on the big cell of the flag
variety. -/
def translation (Z : Fin d → A) : GL (Fin n) A := H.expAdUnit (H.tangentVector Z)

/-- The `d × d` submatrix whose rows and columns are the tangent roots. For a filtered automorphism
it is the matrix of the action on `𝔤 / (𝔤₀ + 𝔤₁)`. -/
abbrev tangentBlock (M : Matrix (Fin n) (Fin n) A) : Matrix (Fin d) (Fin d) A :=
  M.submatrix H.tangentRoot H.tangentRoot

/-- The translate by `c` of the big cell of the flag variety: the flags `c exp (Y) P`, for `Y` a
tangent vector. For `PGL₂` over a field of large characteristic it is the projective line without
one point. -/
abbrev flagCell (c : GL (Fin n) A) : Set (H.Flag A) :=
  .range fun Y : Fin d → A ↦ ↑(c * H.translation Y)

/-- The coordinates of the component of degree `-1` of `g μ`, where `μ` is viewed in the Cartan
subalgebra. The opposite parabolic subgroup acts affinely on `μ + 𝔤₋₁`, with this translation
part. -/
def translationPart (g : GL (Fin n) A) : Fin d → A := (g.1 *ᵥ H.coweight A H.μ) ∘ H.tangentRoot

/-- The Hasse invariant of a matrix: the determinant of its block on the tangent space. For an
automorphism `g` in large characteristic, it is a unit exactly if the flag `g⁻¹ P` lies in the big
cell. It imitates the Hasse invariant of an abelian variety, which is nonzero exactly in the
ordinary case. -/
def hasseInvariant (M : Matrix (Fin n) (Fin n) A) : A := (H.tangentBlock M).det

variable {H}

/-- The tangent roots are exactly the basis vectors of degree `-1`. -/
theorem mem_range_tangentRoot : i ∈ Set.range H.tangentRoot ↔ H.degree H.μ i = -1 := by
  rw [tangentRoot, Finset.range_orderEmbOfFin]
  simp

@[simp] theorem degree_tangentRoot (a : Fin d) :
    H.degree H.μ (H.tangentRoot a) = -1 := mem_range_tangentRoot.1 ⟨a, rfl⟩

@[simp] theorem degree_opposite_tangentRoot (a : Fin d) :
    H.degree H.μ (H.opposite.tangentRoot a) = 1 :=
  neg_injective (degree_neg.symm.trans (H.opposite.degree_tangentRoot a))

/-- The parts of degree `-1` and `1` both have rank `d`, so `2 d ≤ n`. -/
theorem two_mul_dim_tangent_le_dim (H : MinusculeChevalleyLattice n d) : 2 * d ≤ n := by
  have injective : (Sum.elim H.tangentRoot H.opposite.tangentRoot).Injective :=
    H.tangentRoot.injective.sumElim H.opposite.tangentRoot.injective fun _ _ ↦ ne_of_apply_ne
      (H.degree H.μ) (by simp)
  simpa [two_mul] using Fintype.card_le_of_injective _ injective

/-- If `f` vanishes on the basis vectors of nonnegative degree, its sum is that over the tangent
roots. -/
theorem sum_tangentRoot {f : Fin n → A} (zero : ∀ i, 0 ≤ H.degree H.μ i → f i = 0) :
    ∑ a, f (H.tangentRoot a) = ∑ i, f i :=
  Fintype.sum_of_injective _ H.tangentRoot.injective _ _
    (fun i hi ↦ zero i (by grind [mem_range_tangentRoot, H.degree_cases i])) fun _ ↦ rfl

/-- A bracket over a product of rings is split if it is split over each factor. -/
theorem IsSplitBracket.pi {ι : Type} {R : ι → Type} [∀ i, CommRing (R i)]
    {c : StructureConstants n (∀ i, R i)}
    (split : ∀ i, H.IsSplitBracket (c.map (Pi.evalRingHom R i))) : H.IsSplitBracket c := by
  -- The triangular isomorphisms `Q i` to the split algebra over the factors form one matrix `Q`.
  choose Q upper lie using split
  obtain ⟨Q, rfl⟩ := (GeneralLinearGroup.piEquiv R).surjective Q
  replace lie (i) : (Q • c).map (Pi.evalRingHom R i) = (H.table _).map (Pi.evalRingHom R i) := by
    rw [StructureConstants.map_smul, LieLattice.map_table]
    exact lie i
  -- Both properties hold entry by entry, in each factor.
  have triangular : Q ∈ H.triangularMod H.μ ⊥ := fun a b lt ↦ funext fun i ↦ upper i a b lt
  exact ⟨Q, triangular, funext fun k ↦ Matrix.ext fun a b ↦ funext fun i ↦ congr($(lie i) k a b)⟩

/-- A split bracket is filtered. -/
theorem IsSplitBracket.isFilteredBracket {c : StructureConstants n A} (split : H.IsSplitBracket c) :
    H.IsFilteredBracket c := fun k i j lt ↦ by
  -- The bracket of two basis vectors is `Q⁻¹ [Q e_k, Q e_j]`, and both maps keep the filtration.
  obtain ⟨Q, upper, lie⟩ := split
  obtain rfl := eq_inv_smul_iff.2 lie
  let F (r) := H.weightSpace A {w | r ≤ w ⬝ᵥ H.μ}
  have column (j) : Q.1.col j ∈ F (H.degree H.μ j) := fun i hi ↦ upper i j (not_le.1 hi)
  have bracket : ⁅Q.1.col k, Q.1.col j⁆ ∈ F (H.degree H.μ k + H.degree H.μ j) :=
    lie_mem_weightSpace (by grind [add_dotProduct]) (column k) (column j)
  have back : Q⁻¹.1 *ᵥ ⁅Q.1.col k, Q.1.col j⁆ ∈ F (H.degree H.μ k + H.degree H.μ j) :=
    mulVec_mem_weightSpace_of_apply_eq_zero
      (fun a b ha hb ↦ inv_mem upper a b ((not_le.1 ha).trans_le hb)) bracket
  calc (Q⁻¹ • H.table A) k i j
      = (Q⁻¹.1 *ᵥ ⁅Q.1.col k, Q.1.col j⁆) i := congrFun₂ (mul_assoc Q⁻¹.1 ..) i j
    _ = 0 := back i lt.not_ge

/-- In large characteristic let `g` carry the bracket of `𝔤` to a filtered bracket. If `g` preserves
`F⁰ = 𝔤₀ + 𝔤₁`, it preserves `F¹ = 𝔤₁` too, so it is triangular: no entry lowers the degree. -/
theorem IsFilteredBracket.mem_triangularMod (filtered : H.IsFilteredBracket (g • H.table A))
    (hA : H.IsLargeCharacteristic A)
    (zero : ∀ a j, -1 < H.degree H.μ j → g.1 (H.tangentRoot a) j = 0) :
    g ∈ H.triangularMod H.μ ⊥ := by
  -- For the Killing form `B` of the new bracket `F¹` is orthogonal to `F⁰`, as a map that raises
  -- the degree has trace zero.
  set c := g • H.table A
  let B := c.killing
  have perp (i j) (pos : 0 < H.degree H.μ i + H.degree H.μ j) : B i j = 0 := by
    have diagonal (k) : (c i * c j) k k = 0 := mul_apply_eq_zero fun b ↦
      (lt_or_ge ..).imp (filtered ·) fun _ ↦ filtered (by omega)
    simp [B, StructureConstants.killing, LieLattice.traceForm, trace, diagonal]
  have stable (i j) (hi : H.degree H.μ i < 0) (hj : 0 ≤ H.degree H.μ j) : g.1 i j = 0 := by
    obtain ⟨a, rfl⟩ := mem_range_tangentRoot.2 (by grind [H.degree_cases i] : H.degree H.μ i = -1)
    exact zero a j hj
  -- The columns of degree one of `g⁻¹` are orthogonal to `F⁰`. So `g⁻¹` and `g` preserve `F¹`.
  have adjoint : H.killing A * g⁻¹.1 = g.1ᵀ * B := by
    rw [← H.killing_table, ← (H.table A).transpose_mul_killing_smul_mul g, g.mul_inv_cancel_right]
  have product (i j) (hi : 0 ≤ H.degree H.μ i) (hj : 0 < H.degree H.μ j) : (g.1ᵀ * B) i j = 0 :=
    mul_apply_eq_zero fun k ↦ (lt_or_ge (H.degree H.μ k) 0).imp (stable k i · hi)
      fun _ ↦ perp k j (by omega)
  have column (j) (hj : 0 < H.degree H.μ j) : g⁻¹.1.col j ∈ H.weightSpace A {w | 0 < w ⬝ᵥ H.μ} :=
    hA.killing_mulVec_mem_weightSpace_iff.1 fun i hi ↦
      (congrFun₂ adjoint i j).trans (product i j (by simpa [degree] using hi) hj)
  have orthogonal : g ∈ GeneralLinearGroup.netSubgroup ⊥
      (¬0 < H.degree H.μ · ∧ 0 < H.degree H.μ ·) (by tauto) (by tauto) :=
    inv_mem_iff.1 fun i j h ↦ column j h.2 i h.1
  -- An entry that lowers the degree starts in degree `1`, or goes from degree `0` to degree `-1`.
  intro i j lt
  by_cases hj : 0 < H.degree H.μ j
  · exact orthogonal i j ⟨by grind [H.degree_cases j], hj⟩
  · exact stable i j (by omega) (by grind [H.degree_cases i])

/-- The steps `F¹` and `F⁰` of the Hodge filtration are orthogonal for the Killing form. -/
theorem killing_eq_zero_of_pos {j} (pos : 0 < H.degree H.μ i + H.degree H.μ j) :
    H.killing A i j = 0 :=
  killing_eq_zero fun opposite ↦ by simp [degree, ← add_dotProduct, opposite] at pos

/-- A matrix that is triangular modulo `J` stays so under a ring map `f`, modulo any ideal that
contains `f(J)`. -/
theorem map_mem_triangularMod {f : A →+* B} {J' : Ideal B} (le : J ≤ J'.comap f)
    (hg : g ∈ H.triangularMod H.μ J) : g.map f ∈ H.triangularMod H.μ J' :=
  MapsFiltration.map hg f J' le

/-- Matrices that give one flag still do so after a change of rings. -/
theorem Flag.map_eq (f : A →+* B) (same : (g : H.Flag A) = g') :
    (g.map f : H.Flag B) = g'.map f :=
  QuotientGroup.eq.2
    (by simpa using map_mem_triangularMod (f := f) bot_le (QuotientGroup.eq.1 same))

/-- Matrices that differ by a filtered automorphism give one flag. -/
theorem Flag.eq_of_mem_filtered (mem : g⁻¹ * g' ∈ H.parabolic A H.μ) : (g : H.Flag A) = g' :=
  QuotientGroup.eq.2 mem.2

/-- A matrix that is congruent to `1` modulo `J` is triangular modulo `J`. -/
theorem mem_triangularMod_of_sub_one_mem (near : ∀ i j, (g.1 - 1) i j ∈ J) :
    g ∈ H.triangularMod H.μ J :=
  fun i j lt ↦ by simpa [one_apply_ne (ne_of_apply_ne _ lt.ne)] using near i j

/-! ### Tangent vectors -/

@[simp] theorem tangentVector_tangentRoot (a : Fin d) :
    H.tangentVector Z (H.tangentRoot a) = Z a := H.tangentRoot.injective.extend_apply ..

theorem tangentVector_mem_tangent : H.tangentVector Z ∈ H.tangent A :=
  fun _ hi ↦ Function.extend_apply' _ _ _ (mem_range_tangentRoot.not.2 hi)

/-- If the coordinates `Z a` lie in a set that contains zero, so do all entries of the tangent
vector. -/
theorem tangentVector_apply_mem {S : Type} [SetLike S A] [ZeroMemClass S A] {s : S}
    (mem : ∀ a, Z a ∈ s) (i) :
    H.tangentVector Z i ∈ s := by
  obtain ⟨a, rfl⟩ | other := em (i ∈ Set.range H.tangentRoot)
  · simp [mem]
  · simp [tangentVector, Function.extend_apply' _ _ _ other]

/-- A vector of `𝔤₋₁` is the tangent vector of its coordinates at the tangent roots. -/
theorem tangentVector_comp_tangentRoot (hv : v ∈ H.tangent A) :
    H.tangentVector (v ∘ H.tangentRoot) = v := by
  ext i
  by_cases hi : H.degree H.μ i = -1
  · obtain ⟨a, rfl⟩ := mem_range_tangentRoot.2 hi
    exact tangentVector_tangentRoot a
  · rw [hv i hi, tangentVector_mem_tangent i hi]

theorem comp_tangentVector (f : A →+* B) : f ∘ H.tangentVector Z = H.tangentVector (f ∘ Z) :=
  funext fun i ↦ by simp [tangentVector, Function.apply_extend f]

theorem tangentVector_single (a : Fin d) (t : A) :
    H.tangentVector (Pi.single a t) = Pi.single (H.tangentRoot a) t :=
  H.tangentRoot.injective.extend_single a t

/-- The product of a matrix with a tangent vector involves only the columns at the tangent roots. -/
theorem mulVec_tangentVector_eq_submatrix_mulVec {m : Type} (M : Matrix m (Fin n) A) :
    M *ᵥ H.tangentVector Z = M.submatrix id H.tangentRoot *ᵥ Z := by
  -- Both sides are additive in `Z`.
  induction Z using Pi.single_induction <;> simp [tangentVector_single, mulVec_add, funext_iff, *]

/-- The tangent block of `M` gives the part of degree `-1` of the image of a tangent vector. -/
theorem tangentBlock_mulVec (M : Matrix (Fin n) (Fin n) A) :
    H.tangentBlock M *ᵥ Z = (M *ᵥ H.tangentVector Z) ∘ H.tangentRoot := by
  rw [mulVec_tangentVector_eq_submatrix_mulVec]
  rfl

/-- An element of the opposite parabolic subgroup preserves `𝔤₋₁` and acts on it by its tangent
block. -/
theorem mulVec_tangentVector (hq : q ∈ H.parabolic A (-H.μ)) :
    q.1 *ᵥ H.tangentVector Z = H.tangentVector (H.tangentBlock q.1 *ᵥ Z) := by
  have mem : q.1 *ᵥ H.tangentVector Z ∈ H.tangent A := mulVec_mem_weightSpace_of_apply_eq_zero
    (fun i j (hi : H.degree H.μ i ≠ -1) (hj : H.degree H.μ j = -1) ↦
      hq.2 i j (by grind [degree_neg, H.degree_cases i])) tangentVector_mem_tangent
  rw [tangentBlock_mulVec, tangentVector_comp_tangentRoot mem]

/-- Tangent vectors commute, since there is no degree `-2`. -/
@[simp] theorem tangentVector_lie_tangentVector :
    ⁅H.tangentVector Y, H.tangentVector Z⁆ = 0 := by
  have mem : ⁅H.tangentVector Y, H.tangentVector Z⁆ ∈ H.weightSpace A {w | w ⬝ᵥ H.μ = -2} :=
    lie_mem_weightSpace
      (fun α hα β hβ ↦ by simp_all) tangentVector_mem_tangent tangentVector_mem_tangent
  exact funext fun i ↦ mem i fun (eq : H.degree H.μ i = -2) ↦ by grind [H.degree_cases i]

/-- The vectors `⁅v, μ⁆` and `v` have the same component of degree `-1`. -/
theorem lie_coweight_apply (v : Fin n → A) (a : Fin d) :
    ⁅v, H.coweight A H.μ⁆ (H.tangentRoot a) = v (H.tangentRoot a) := by
  simp [← lie_skew v, -lie_skew, coweight_lie_apply]

@[simp] theorem coweight_tangentRoot (a : Fin d) : H.coweight A H.μ (H.tangentRoot a) = 0 :=
  coweight_apply_eq_zero (wt_ne_zero_of_degree_ne_zero ((degree_tangentRoot a).trans_ne (by simp)))

/-! ### Translations -/

theorem ad_tangentVector_pow : H.ad A (H.tangentVector Z) ^ n = 0 :=
  ad_pow_eq_zero_of_mem_nilradical (ν := -H.μ) (Λ := ⊤)
    (weightSpace_mono (by simp +contextual) tangentVector_mem_tangent)

/-- Translations lie in the opposite parabolic subgroup. -/
theorem translation_mem_parabolic_neg : H.translation Z ∈ H.parabolic A (-H.μ) :=
  elementaryGroup_le_parabolic <| H.expAdUnit_mem_elementaryGroup
    (H.weightSpace_mono (by simp +contextual) H.tangentVector_mem_tangent)

/-- Translations lie in every class stabiliser, such as the identity component. -/
theorem translation_mem_classStabilizer {Λ} : H.translation Z ∈ H.classStabilizer A Λ :=
  identityComponent_le_classStabilizer <|
    H.elementaryGroup_le_identityComponent (H.expAdUnit_mem_elementaryGroup Submodule.mem_top)

/-- The exponential of a vector of degree one preserves the Hodge filtration. -/
theorem opposite_translation_mem : H.opposite.translation Z ∈ H.parabolic A H.μ := by
  simpa only [neg_neg] using H.opposite.translation_mem_parabolic_neg (Z := Z)

@[simp] theorem translation_zero : H.translation (0 : Fin d → A) = 1 := by simp [translation]

theorem translation_neg : H.translation (-Z) = (H.translation Z)⁻¹ := by
  rw [translation, map_neg, H.expAdUnit_neg, translation]

/-- An element `q` of the opposite parabolic subgroup conjugates the translation by `Z` to the
translation by the image of `Z` under the tangent block of `q`. -/
theorem mul_translation_eq_translation_mul (hq : q ∈ H.parabolic A (-H.μ)) :
    q * H.translation Z = H.translation (H.tangentBlock q.1 *ᵥ Z) * q := by
  rw [← mul_inv_eq_iff_eq_mul, translation, H.conj_expAdUnit hq.1, mulVec_tangentVector hq,
    translation]

section Translation

variable (hA : H.IsLargeCharacteristic A)
include hA

theorem translation_add : H.translation (Z + Y) = H.translation Z * H.translation Y := by
  simp only [translation, map_add]
  exact H.expAdUnit_add hA.isUnit_factorial_two_mul ad_tangentVector_pow ad_tangentVector_pow
    (by rw [← map_add, ad_tangentVector_pow]) tangentVector_lie_tangentVector

theorem inv_translation_mul_translation :
    (H.translation Y)⁻¹ * H.translation Z = H.translation (Z - Y) := by
  rw [← translation_neg, ← translation_add hA, neg_add_eq_sub]

theorem map_translation (f : A →+* B) : (H.translation Z).map f = H.translation (f ∘ Z) := by
  rw [translation, H.map_expAdUnit_of_pow_eq_zero hA.isUnit_factorial_two_mul ad_tangentVector_pow,
    comp_tangentVector, translation]

/-- In large characteristic, the translation by `Z` moves the coweight `μ` to `μ + Z`. -/
theorem translation_mulVec_coweight :
    (H.translation Z).1 *ᵥ H.coweight A H.μ = H.coweight A H.μ + H.tangentVector Z := by
  have mem : ⁅H.tangentVector Z, H.coweight A H.μ⁆ ∈ H.tangent A := lie_mem_weightSpace
    (by simp +contextual) tangentVector_mem_tangent (coweight_mem_weightSpace_zero _)
  have bracket : ⁅H.tangentVector Z, H.coweight A H.μ⁆ = H.tangentVector Z := by
    rw [← tangentVector_comp_tangentRoot mem]
    simp [Function.comp_def, lie_coweight_apply]
  -- The next bracket vanishes, so the series has two terms.
  simp [translation, H.expAdUnit_mulVec_of_cube hA.isUnit_factorial_two_mul ad_tangentVector_pow,
    bracket]

theorem translationPart_translation : H.translationPart (H.translation Z) = Z := by
  simp [translationPart, translation_mulVec_coweight hA, Function.comp_def]

/-- In large characteristic, the translation part of `g exp Z` is that of `g` plus the tangent block
of `g` applied to `Z`. -/
theorem translationPart_mul_translation :
    H.translationPart (g * H.translation Z) = H.translationPart g + H.tangentBlock g.1 *ᵥ Z := by
  rw [translationPart, Units.val_mul, ← mulVec_mulVec, translation_mulVec_coweight hA, mulVec_add,
    tangentBlock_mulVec]
  rfl

end Translation

/-! ### The Hasse invariant -/

theorem map_hasseInvariant (f : A →+* B) (M : Matrix (Fin n) (Fin n) A) :
    H.hasseInvariant (M.map f) = f (H.hasseInvariant M) :=
  (f.map_det _).symm

@[simp] theorem tangentBlock_one :
    H.tangentBlock (1 : Matrix (Fin n) (Fin n) A) = 1 := submatrix_one _ H.tangentRoot.injective

@[simp] theorem hasseInvariant_one : H.hasseInvariant (1 : Matrix (Fin n) (Fin n) A) = 1 := by
    simp [hasseInvariant]

/-- The element `μ(t)` acts on the tangent space as the scalar `t⁻¹`. -/
theorem tangentBlock_cocharacter (t : Aˣ) : H.tangentBlock (H.cocharacter H.μ t).1 = t⁻¹.1 • 1 := by
  simp [val_cocharacter, submatrix_diagonal _ _ H.tangentRoot.injective, smul_one_eq_diagonal]

/-- The tangent block of `q M` is the product of the tangent blocks if `q` is triangular. -/
theorem tangentBlock_mul_left (hq : q ∈ H.triangularMod H.μ ⊥) (M : Matrix (Fin n) (Fin n) A) :
    H.tangentBlock (q.1 * M) = H.tangentBlock q.1 * H.tangentBlock M := Matrix.ext fun a _ ↦
  (H.sum_tangentRoot fun k nonneg ↦ mul_eq_zero_of_left (hq (H.tangentRoot a) k (by simpa)) _).symm

/-- The tangent block of `M q` is the product of the tangent blocks if `q` lies in the opposite
parabolic subgroup. -/
theorem tangentBlock_mul_right (hq : q ∈ H.parabolic A (-H.μ)) (M : Matrix (Fin n) (Fin n) A) :
    H.tangentBlock (M * q.1) = H.tangentBlock M * H.tangentBlock q.1 :=
  ext_iff_mulVec.2 fun Z ↦ by
    rw [← mulVec_mulVec, tangentBlock_mulVec M, ← mulVec_tangentVector hq, tangentBlock_mulVec,
      mulVec_mulVec]

/-- The Hasse invariant of `q M` is the product of the Hasse invariants if `q` is triangular. -/
theorem hasseInvariant_mul_left (hq : q ∈ H.triangularMod H.μ ⊥) (M : Matrix (Fin n) (Fin n) A) :
    H.hasseInvariant (q.1 * M) = H.hasseInvariant q.1 * H.hasseInvariant M := by
  simp only [hasseInvariant, tangentBlock_mul_left hq, det_mul]

/-- The Hasse invariant of `M q` is the product of the Hasse invariants if `q` lies in the opposite
parabolic subgroup. -/
theorem hasseInvariant_mul_right (hq : q ∈ H.parabolic A (-H.μ)) (M : Matrix (Fin n) (Fin n) A) :
    H.hasseInvariant (M * q.1) = H.hasseInvariant M * H.hasseInvariant q.1 := by
  simp only [hasseInvariant, tangentBlock_mul_right hq, det_mul]

/-- The Hasse invariant of an element of the opposite parabolic subgroup is a unit. -/
theorem isUnit_hasseInvariant_of_mem_opposite (hq : q ∈ H.parabolic A (-H.μ)) :
    IsUnit (H.hasseInvariant q.1) :=
  .of_mul_eq_one_right (H.hasseInvariant q⁻¹.1) (by simp [← hasseInvariant_mul_right hq])

/-- Right multiplication by the opposite parabolic subgroup does not change whether the Hasse
invariant is a unit. -/
theorem isUnit_hasseInvariant_mul_iff (hq : q ∈ H.parabolic A (-H.μ))
    {M : Matrix (Fin n) (Fin n) A} :
    IsUnit (H.hasseInvariant (M * q.1)) ↔ IsUnit (H.hasseInvariant M) := by
  rw [hasseInvariant_mul_right hq, IsUnit.mul_iff,
    and_iff_left (isUnit_hasseInvariant_of_mem_opposite hq)]

/-- The Hasse invariant of a matrix that is triangular modulo an ideal in the Jacobson radical is a
unit. -/
theorem isUnit_hasseInvariant_of_mem_triangularMod (le : J ≤ Ring.jacobson A)
    (hq : q ∈ H.triangularMod H.μ J) : IsUnit (H.hasseInvariant q.1) := by
  have := isLocalHom_of_le_jacobson le
  let π := Ideal.Quotient.mk J
  have reduced : q.map π ∈ H.triangularMod H.μ ⊥ := map_mem_triangularMod J.mk_ker.ge hq
  -- Modulo `J` its inverse is the Hasse invariant of `q⁻¹`.
  refine .of_map π _ (.of_mul_eq_one (H.hasseInvariant (q.map π)⁻¹.1) ?_)
  rw [← map_hasseInvariant, ← GeneralLinearGroup.val_map_apply, ← hasseInvariant_mul_left reduced,
    Units.mul_inv, hasseInvariant_one]

/-! ### The big cell -/

theorem translationPart_map (f : A →+* B) :
    H.translationPart (g.map f) = f ∘ H.translationPart g := by
  rw [translationPart, ← comp_mulVec_coweight]
  rfl

/-- A linear form `w` that vanishes modulo `J` on the basis vectors of nonnegative degree does so on
each vector whose part of degree `-1` vanishes modulo `J`. -/
theorem dotProduct_mem {w : Fin n → A} (hw : ∀ k, -1 < H.degree H.μ k → w k ∈ J)
    (hv : ∀ a, v (H.tangentRoot a) ∈ J) : w ⬝ᵥ v ∈ J := J.sum_mem (t := .univ) fun k _ ↦ by
  obtain ⟨a, rfl⟩ | other := em (k ∈ Set.range H.tangentRoot)
  · exact J.mul_mem_left _ (hv a)
  · exact J.mul_mem_right _ (hw k (by grind [mem_range_tangentRoot, H.degree_cases k]))

/-- If `q` is triangular modulo `J`, the part of degree `-1` of `q μ` has its entries in `J`. -/
theorem translationPart_mem (hq : q ∈ H.triangularMod H.μ J) (a) : H.translationPart q a ∈ J :=
  dotProduct_mem (w := q.1 _) (by simpa using hq (H.tangentRoot a)) (by simp)

variable (hA : H.IsLargeCharacteristic A)
include hA

/-- **The image of `μ` detects the filtration.** In large characteristic let `g` carry the bracket
of `𝔤` to a filtered bracket, and let its Hasse invariant, the minor on `𝔤₋₁`, be a unit. If the
image of the coweight `μ ∈ 𝔤` has no component of degree `-1` (`translationPart`), `g` is
triangular. -/
theorem IsFilteredBracket.mem_triangularMod_of_translationPart_eq_zero
    (filtered : H.IsFilteredBracket (g • H.table A)) (unit : IsUnit (H.hasseInvariant g.1))
    (zero : H.translationPart g = 0) : g ∈ H.triangularMod H.μ ⊥ := by
  -- The vector `v = g μ` lies in the subalgebra `F⁰`, so `M = ad v = g (ad μ) g⁻¹` preserves `F⁰`.
  refine filtered.mem_triangularMod hA fun a j hj ↦ ?_
  let v := g.1 *ᵥ H.coweight A H.μ
  let M := (g • H.table A).adjoint v
  have eq : g.1 * H.ad A (H.coweight A H.μ) = M * g.1 := (H.table A).mul_adjoint _ rfl
  have keeps (a k) (nonneg : 0 ≤ H.degree H.μ k) : M (H.tangentRoot a) k = 0 :=
    calc _ = ((g • H.table A) · (H.tangentRoot a) k) ⬝ᵥ v := by
          simp [M, StructureConstants.adjoint_apply, Matrix.sum_apply, dotProduct, mul_comm]
      _ = 0 := dotProduct_mem (J := ⊥) (fun _ _ ↦ filtered (by grind [degree_tangentRoot]))
          (congrFun zero)
  -- It acts on `𝔤 / F⁰` by a matrix `X`, and the tangent part of a column of `g` is an eigenvector
  -- of `X` for the degree of the column. The invertible block forces `X = -1`, so the tangent parts
  -- of the other columns vanish.
  let X := H.tangentBlock M
  have eigen (a j) : (X * g.1.submatrix H.tangentRoot id) a j =
      g.1 (H.tangentRoot a) j * H.degree H.μ j :=
    calc _ = (M * g.1) (H.tangentRoot a) j :=
          H.sum_tangentRoot fun k hk ↦ mul_eq_zero_of_left (keeps a k hk) (g.1 k j)
      _ = _ := by simp [← eq, ad_coweight]
  have X_eq : X = -1 := ((isUnit_iff_isUnit_det _).2 unit).mul_right_cancel <|
    Matrix.ext fun a b ↦ (eigen a (H.tangentRoot b)).trans (by simp)
  have entry : g.1 (H.tangentRoot a) j * (H.degree H.μ j + 1) = 0 := by
    simp [mul_add, ← eigen, X_eq]
  obtain zero | one := (H.degree_cases j).resolve_left hj.ne'
  · simpa [zero] using entry
  · simpa [one, one_add_one_eq_two, hA.isUnit_two.mul_left_eq_zero] using entry

/-- In large characteristic let `g` carry the bracket of `𝔤` to a filtered bracket. If its Hasse
invariant is a unit, then `g exp Z` is triangular for some tangent vector `Z`. -/
theorem IsFilteredBracket.exists_mul_translation_mem
    (filtered : H.IsFilteredBracket (g • H.table A)) (unit : IsUnit (H.hasseInvariant g.1)) :
    ∃ Z, g * H.translation Z ∈ H.triangularMod H.μ ⊥ := by
  -- Choose `Z` so that the translation part of `g exp Z` vanishes.
  obtain ⟨Z, solves : H.tangentBlock g.1 *ᵥ Z = -H.translationPart g⟩ :=
    mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 unit) _
  have opposite : H.translation Z ∈ H.parabolic A (-H.μ) := translation_mem_parabolic_neg
  refine ⟨Z, mem_triangularMod_of_translationPart_eq_zero hA ?_
    ((isUnit_hasseInvariant_mul_iff opposite).2 unit) ?_⟩
  · rwa [mul_smul, LieLattice.smul_table_eq_iff.2 opposite.1]
  · rw [translationPart_mul_translation hA, solves, add_neg_cancel]

/-- **The big cell.** In large characteristic, the Hasse invariant of an automorphism `g` is a unit
if and only if `g exp Z` is filtered for some tangent vector `Z`. -/
theorem exists_mul_translation_mem_filtered_iff (hg : g ∈ H.autGroup A) :
    (∃ Z, g * H.translation Z ∈ H.parabolic A H.μ) ↔ IsUnit (H.hasseInvariant g.1) := by
  constructor
  · -- The invariant of the filtered `g exp Z` is a unit, and `exp Z` does not affect this.
    rintro ⟨Z, -, upper : g * H.translation Z ∈ H.triangularMod H.μ ⊥⟩
    have unit : IsUnit (H.hasseInvariant (g * H.translation Z).1) :=
      isUnit_hasseInvariant_of_mem_triangularMod bot_le upper
    exact (isUnit_hasseInvariant_mul_iff translation_mem_parabolic_neg).1 unit
  · -- The automorphism `g` fixes the bracket, which is split, hence filtered.
    intro unit
    have filtered : H.IsFilteredBracket (g • H.table A) := IsSplitBracket.isFilteredBracket
      ⟨1, one_mem _, by simpa using LieLattice.smul_table_eq_iff.2 hg⟩
    obtain ⟨Z, upper⟩ := filtered.exists_mul_translation_mem hA unit
    exact ⟨Z, mul_mem hg translation_mem_parabolic_neg.1, upper⟩

/-! ### Consequences of the big cell -/

open IsLocalRing in
/-- **Two big cells meet.** Over a local ring of large characteristic with infinite residue field,
let `g` be a product of exponentials of nilpotent elements with weights in `Λ`. Then both `x` and
`x g` lie in the big cell, for some automorphism `x` of the Lie algebra graded by the weights modulo
the subgroup `Λ`. -/
theorem exists_mul_translation_mem_filtered_and [IsLocalRing A] [Infinite (ResidueField A)]
    {Λ : AddSubgroup (Fin H.rank → ℤ)} (hg : g ∈ H.elementaryGroup (H.weightSpace A Λ)) :
    ∃ x ∈ H.gradedAut A Λ, (∃ Z, x * H.translation Z ∈ H.parabolic A H.μ) ∧
      ∃ Z, x * g * H.translation Z ∈ H.parabolic A H.μ := by
  -- The Hasse invariant is the principal minor on the set `S` of tangent roots. Take `x` for which
  -- the minors of `x` and `x g` are units.
  let S : Finset (Fin n) := {i | H.degree H.μ i = -1}
  have minor (M : Matrix _ _ A) : H.hasseInvariant M = M.principalMinor S :=
    det_submatrix_equiv_self (S.orderIsoOfFin H.card_eq).toEquiv (M.submatrix (↑) (↑))
  have cell {y} (aut : y ∈ H.autGroup A) (unit : IsUnit (y.1.principalMinor S)) :
      ∃ Z, y * H.translation Z ∈ H.parabolic A H.μ :=
    (exists_mul_translation_mem_filtered_iff hA aut).2 (by rwa [minor])
  obtain ⟨x, hx, units⟩ := exists_isUnit_principalMinor hg
  exact ⟨x, hx, cell hx.1 (units S).1,
    cell (mul_mem hx (elementaryGroup_le_gradedAut hg)).1 (units S).2⟩

/-- In large characteristic, the exponential of a nilpotent vector with entries in `J` is filtered
modulo `J`, as it is the identity modulo `J`. -/
theorem expAdUnit_mem_filtered {y} (nilpotent : H.ad A y ^ n = 0) (hy : ∀ i, y i ∈ J) :
    H.expAdUnit y ∈ H.parabolic A H.μ J := by
  have zero : Ideal.Quotient.mk J ∘ y = 0 := funext fun i ↦ Ideal.Quotient.eq_zero_iff_mem.2 (hy i)
  refine (map_mem_parabolic_iff J.mk_ker H.expAdUnit_mem_autGroup).1 ?_
  simp [H.map_expAdUnit_of_pow_eq_zero hA.isUnit_factorial_two_mul nilpotent, zero]

/-- In large characteristic, the translation by `Z` is filtered modulo `J` if and only if the
coordinates of `Z` lie in `J`. -/
theorem translation_mem_filtered_iff : H.translation Z ∈ H.parabolic A H.μ J ↔ ∀ a, Z a ∈ J :=
  ⟨fun mem ↦ translationPart_translation hA (Z := Z) ▸ translationPart_mem mem.2,
    fun mem ↦ expAdUnit_mem_filtered hA ad_tangentVector_pow (tangentVector_apply_mem mem)⟩

/-- **Levi decomposition.** In large characteristic, an element `q` of the opposite parabolic
subgroup is `exp (ad Z) m` with `m` in the Levi subgroup. -/
theorem exists_translation_mul_eq (hq : q ∈ H.parabolic A (-H.μ)) :
    ∃ Z, ∃ m ∈ H.levi A H.μ, H.translation Z * m = q := by
  -- As `q⁻¹` lies in the big cell, some `q⁻¹ exp (ad Z)` lies in both parabolic subgroups.
  have inverse : q⁻¹ ∈ H.parabolic A (-H.μ) := inv_mem hq
  obtain ⟨Z, filtered⟩ := (exists_mul_translation_mem_filtered_iff hA inverse.1).2
    (isUnit_hasseInvariant_of_mem_opposite inverse)
  have levi : q⁻¹ * H.translation Z ∈ H.levi A H.μ :=
    parabolic_inf_parabolic_neg.le ⟨filtered, mul_mem inverse translation_mem_parabolic_neg⟩
  exact ⟨Z, _, inv_mem levi, by simp⟩

/-- In large characteristic, if `g` is filtered modulo an ideal `J` in the Jacobson radical, then
`g exp Z` is filtered for some tangent vector `Z` with coordinates in `J`. -/
theorem exists_mul_translation_mem_of_mem_filtered (le : J ≤ Ring.jacobson A)
    (hg : g ∈ H.parabolic A H.μ J) :
    ∃ Z, (∀ a, Z a ∈ J) ∧ g * H.translation Z ∈ H.parabolic A H.μ := by
  obtain ⟨Z, moved⟩ := (exists_mul_translation_mem_filtered_iff hA hg.1).2
    (isUnit_hasseInvariant_of_mem_triangularMod le hg.2)
  exact ⟨Z, (translation_mem_filtered_iff hA).1
    ((mul_mem_cancel_left hg).1 (parabolic_bot_le moved)), moved⟩

/-- In large characteristic, a flag `c exp (Y) P` determines the tangent vector `Y`. -/
theorem mk_mul_translation_injective (c : GL (Fin n) A) :
    Function.Injective fun Y : Fin d → A ↦ (↑(c * H.translation Y) : H.Flag A) := by
  intro Y Z same
  have triangular : H.translation (Z - Y) ∈ H.triangularMod H.μ ⊥ := by
    simpa [← inv_translation_mul_translation hA, mul_assoc] using QuotientGroup.eq.1 same
  simpa [translationPart_translation hA, sub_eq_zero, funext_iff, eq_comm] using
    translationPart_mem triangular

/-- For `A` of large characteristic, the coordinates on the big cell commute with ring maps: if
`g exp Y` and `g' exp Z` are filtered and `g` and `g'` have the same image under `f`, then so have
`Y` and `Z`. -/
theorem comp_eq_of_map_eq {f : A →+* B} (same : g.map f = g'.map f)
    (left : g * H.translation Y ∈ H.parabolic A H.μ)
    (right : g' * H.translation Z ∈ H.parabolic A H.μ) : f ∘ Y = f ∘ Z :=
  mk_mul_translation_injective (hA.map f) (g.map f) <| Flag.eq_of_mem_filtered <| by
    simpa [same, map_translation hA] using map_mem_parabolic f (mul_mem (inv_mem left) right)

/-- The Levi subgroup acts linearly on the flags `exp Z P`, for tangent vectors `Z`. Let `Y`, `Z`
lie over `A` of large characteristic, and let `f : A → B`. If `r` over `B` takes `exp Z P` to
`exp Y P`, it takes `Z` to `Y`. -/
theorem mulVec_tangentVector_eq_of_flag_eq (f : A →+* B) {r} (hr : r ∈ H.levi B H.μ)
    (same : ((H.translation Y).map f : H.Flag B) = ↑(r * (H.translation Z).map f)) :
    r.1 *ᵥ f ∘ H.tangentVector Z = f ∘ H.tangentVector Y := by
  -- As `r exp Z = exp (r Z) r`, the translations by `r Z` and by `Y` give one flag.
  rw [map_translation hA, map_translation hA,
    mul_translation_eq_translation_mul (levi_le_parabolic_neg hr),
    QuotientGroup.mk_mul_of_mem _ (levi_le_parabolic hr).2] at same
  have eq : f ∘ Y = H.tangentBlock r.1 *ᵥ f ∘ Z :=
    mk_mul_translation_injective (hA.map f) 1 (by simpa)
  simp only [comp_tangentVector, mulVec_tangentVector (levi_le_parabolic_neg hr), eq]

end MinusculeChevalleyLattice
