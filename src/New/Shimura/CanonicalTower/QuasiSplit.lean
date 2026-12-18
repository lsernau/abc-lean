import New.Shimura.CanonicalTower.Existence
import New.Shimura.SmallForms.SmallBase
import Lib.Chevalley.Witt.QuasiSplit
import Lib.Elimination.Specialization.Reduction
import Lib.Lie.Automorphism.FixedVectors
import Lib.Hermitian.Datum.Extension
import Lib.Hermitian.SpecialPoint.TorusAtPoint
import Lib.Hermitian.Datum.FaithfulPart
import Lib.Hermitian.SpecialPoint.SplittingField
import Lib.Lie.Root.SplitElement
import Lib.Lie.Semisimple.Jordan
import Lib.Padic.Place.Decomposition
import Lib.Hermitian.SliceConjugation.Graph

/-!
# Quasi-split Weil restrictions from totally real fields

Canonical towers need a datum that is quasi-split at all primes; this file gets one by the known
device of Piatetski-Shapiro and Borovoi, with bounds. A *datum* is a Lie algebra `𝔤` on `ℤⁿ` with a
point of its hermitian domain. For a totally real number field `F ⊂ ℂ`, the extension `𝔤 ⊗ F` viewed
over `ℚ`, the *Weil restriction* (`WeilRestriction`), is again a datum. A *regular grading* is an
`h` with `ad h` diagonalisable with integer eigenvalues and commutative centraliser; it gives a
Borel subalgebra, and *quasi-split at all primes* means that each `𝔤 ⊗ ℚ_l` has one. *Small* means
at most `σ (s + c)`, in a scale (`GrowthScale`) of which one step allows applying the Ackermann
function `ack 7`.

**Main results.** A small datum with a small CM base point has a small Weil restriction `𝔤 ⊗ F` that
is quasi-split at all primes (`exists_weilRestriction_isQuasiSplitAtAllPrimes`). So it maps to a
datum with a small tower (`exists_isMorphism_congruenceTower_isSmall`); the proof extends its part
without compact rational factor.

**Idea.** At large `l` a small Chevalley basis is unramified, so `𝔤` is quasi-split by Lang's
theorem. For small `l` take `c = √(1 - 4 l)`, which lies in `ℚ_l` by Hensel's lemma for
`x² - x + l`. Let `K` contain these `c` and the entries of a regular cocharacter `h` of a torus
through the base point. All conjugates of both are purely imaginary, so `c h` is totally real, a
rational vector of `𝔤 ⊗ F`. Divided by `c` over `ℚ_l`, its components are conjugates of `h` up to
sign; so it is a regular grading.

Reference: Milne, Kazhdan's theorem on arithmetic varieties, 2001, intro, (0.3b) and the
Piatetski-Shapiro-Borovoi embedding.
-/

open Matrix NumberField Module.End Submodule

namespace HermitianDatum

variable {n l : ℕ} [Fact l.Prime] {D : HermitianDatum n} {σ : GrowthScale} {s : ℕ}

/-! ### Properties that pass to a Weil restriction -/

namespace WeilRestriction

variable (E : D.WeilRestriction)

section Size

variable (small : D.HasSmallSpecialBasePoint σ s) (hF : E.F.IsSmallNumberField σ s)
    (hσ : σ.DimAbsorbs (2 ^ ·))
include hF

/-- Let `F` have degree at most `σ.dim s`, the bound of the scale for exponents, and discriminant at
most `σ s`. An integer of `F` with small conjugates has small coordinates in the integral basis. -/
theorem natAbs_repr_le {x : 𝓞 E.F} (hx : house (x : E.F) ≤ σ (s + 11)) (a) :
    (E.integralBasis.repr x a).natAbs ≤ σ (s + 16) :=
  Int.natAbs_le_iff_abs_cast_le.2 <|
    (abs_repr_le_of_house_le (fun b ↦ by small [E.house_integralBasis_le hF b]) hx a).trans
      (by small [hF.finrank_le])

/-- Let `F` have degree at most `σ.dim s` and discriminant at most `σ s`. The entries of the integer
matrix of the diagonal embedding `x ↦ x ⊗ 1` are zero or coordinates of `1`, so at most `σ (s + 16)`
in absolute value. -/
theorem natAbs_diagonal_le (p i) : (E.diagonal ℤ p i).natAbs ≤ σ (s + 16) := by
  rw [diagonal, of_apply, Module.Basis.piFin_repr, Pi.single_apply]
  split_ifs
  · exact E.natAbs_repr_le hF (x := 1) (by simp [house, σ.one_le]) _
  · simp

include small hσ in
/-- **Weil restriction from a small field keeps a datum small.** Let `σ s` bound the structure
constants of `𝔤`, its special base point and the generators of a torus through it
(`IsSmallWithSpecialBasePoint`). Let also `σ.dim s` bound `3 ^ n`, `n` the rank of `𝔤`, and `σ s`
the discriminant of its Killing form; together this is `HasSmallSpecialBasePoint`. Let the same two
terms bound the degree and discriminant of `F`. Then the base point of `𝔤 ⊗ F` is special, and
`𝔤 ⊗ F` has the same bounds with `s + 25` in place of `s`. The hypothesis `hσ`, that
`2 ^ σ.dim t ≤ σ.dim (t + 1)`, serves to bound the rank of `𝔤 ⊗ F`, a product of two numbers at most
`σ.dim s`. -/
theorem hasSmallSpecialBasePoint : E.datum.HasSmallSpecialBasePoint σ (s + 25) := by
  -- The structure constants of `𝔤 ⊗ F` are products of those of `𝔤` and those of `F`.
  have dim_le : E.lieDim ≤ σ.dim (s + 12) := by small [small.discrLE.dim_le, hF.finrank_le]
  have product (a b) : house (↑(E.integralBasis a * E.integralBasis b) : E.F) ≤ σ (s + 11) := by
    push_cast
    grw [house_mul_le, E.house_integralBasis_le hF a, E.house_integralBasis_le hF b]
    · small
    · exact house_nonneg _
  have constant_le (p q r) : ((D.baseChange E.integralBasis).c p q r).natAbs ≤ σ (s + 18) := by
    rw [LieLattice.c_baseChange, Int.natAbs_mul]
    small [small.sizeLE.natAbs_le, E.natAbs_repr_le hF (product p.modNat r.modNat)]
  -- The base point is the image of that of `𝔤` under the diagonal map, a homomorphism with small
  -- integer entries. So it is special and small.
  have entry_le (p i) : (E.diagonal ℤ p i).natAbs ≤ σ (s + 18) := by
    small [E.natAbs_diagonal_le hF]
  have pointed : E.datum.IsSmallWithSpecialBasePoint (σ (s + 20)) :=
    (small.mono le_self_add).of_isHom (dim_le := by small [small.discrLE.dim_le])
      ⟨by small, constant_le⟩ (by simpa using E.isHom_diagonal ℚ)
      (by simp [base_eq_diagonal_mulVec]) entry_le
  exact pointed.hasSmallSpecialBasePoint (by small)

end Size

/-- If no nonzero rational element of `𝔤` commutes with all points of the domain, the same is true
of `𝔤 ⊗ F`. -/
theorem isFaithful (faithful : D.IsFaithful) : E.datum.IsFaithful := by
  -- What commutes with the domain of `𝔤 ⊗ F` commutes with the diagonal, as the domain of `𝔤`
  -- satisfies no rational linear equation.
  intro x commute
  have zero : E.datum.ad ℚ x * E.diagonal ℚ = 0 := by
    refine faithful.eq_zero_of_forall_mem_domain_mulVec_eq_zero fun y hy ↦ ?_
    have bracket : ⁅(↑) ∘ x, E.diagonal ℝ *ᵥ y⁆ = 0 :=
      lie_eq_zero_comm.1 (commute _ (E.mapsTo_diagonal hy))
    simpa [map_mul_ratCast, ← mulVec_mulVec, ← Rat.coe_castHom, E.datum.map_ad] using bracket
  exact E.centralizer_range_diagonal_eq_bot.le
    (mem_centralizer_iff'.2 (by simp [zero, ← ad_mulVec]))

/-- Let `K` be any field embedded in `ℂ`. The algebra `𝔤 ⊗ F ⊗ ℂ` is a product of copies of `𝔤_ℂ`,
one for each embedding of `F`. A vector of `𝔤 ⊗ F ⊗ K` is a regular grading if each of its
components is one. -/
theorem isRegularGrading {K : Type} [Field K] (κ : K →+* ℂ) {h : Fin E.lieDim → K}
    (regular : ∀ φ, D.IsRegularGrading (E.component κ φ h)) :
    E.datum.IsRegularGrading h := by
  refine ⟨E.isGradingElement κ fun φ ↦ (regular φ).split, fun x ↦ ?_⟩
  -- A bracket vanishes if and only if all its components do.
  simp only [Submodule.mem_centralizer_iff', LieLattice.mem_kerAd, E.lie_eq_zero_iff κ]
  exact fun hx z hz σ ↦ (regular _).commute (hx σ) _ (hz σ)

/-- The diagonal image of a regular grading of `𝔤 ⊗ ℚ_l` is a regular grading of the extension. -/
theorem isRegularGrading_diagonal_mulVec {h : Fin n → ℚ_[l]} (split : D.IsRegularGrading h) :
    E.datum.IsRegularGrading (E.diagonal ℚ_[l] *ᵥ h) :=
  have ⟨v⟩ : Nonempty (PadicPlace l) := inferInstance
  E.isRegularGrading v.ofPadic fun _ ↦ by
    simpa only [component_diagonal_mulVec, D.isRegularGrading_comp_iff]

/-- If `𝔤` is quasi-split at all primes, so is `𝔤 ⊗ F`. -/
theorem isQuasiSplitAtAllPrimes (good : D.IsQuasiSplitAtAllPrimes) :
    E.datum.IsQuasiSplitAtAllPrimes :=
  fun l _ ↦ (good l).elim fun _ split ↦ ⟨_, E.isRegularGrading_diagonal_mulVec split⟩

end WeilRestriction

/-! ### Regular gradings at all primes -/

/-- Let the rank of `𝔤` be at most `σ.dim s`, and let the matrix of a Chevalley basis of `𝔤_ℂ`
adapted to a rational maximal torus through the base point (`FrameAtPoint`), and the inverse matrix,
have small algebraic entries (size `σ s`), in a scale with `σ s ≤ σ.dim (s + 1)`. Then `𝔤` has a
regular grading over `ℚ_l` for each prime `l > σ (s + 14)`: at such a prime the entries are integral
and unramified. -/
theorem FrameAtPoint.SizeLE.exists_isRegularGrading {P : D.FrameAtPoint} (size : P.SizeLE (σ s))
    (hσ : σ.Absorbs id) (hn : n ≤ σ.dim s) (large : σ (s + 14) < l) :
    ∃ h : Fin n → ℚ_[l], D.IsRegularGrading h := by
  -- At a prime `14` steps up, small numbers are integral and fixed by inertia, so they are Witt
  -- vectors. So the frame comes from an isomorphism `Q` over `W`, and Lang's theorem applies.
  obtain ⟨v⟩ : Nonempty (PadicPlace l) := inferInstance
  have witt {a} (ha : a ∈ Size.smallPolyRoots (σ s) ∅) : a ∈ v.wittEmbedding.range := by
    lift a to v.ring using v.mem_ring_of_mem_smallPolyRoots hσ large ha
    obtain ⟨w, eq⟩ := v.mem_range_ofWitt (v.mem_inertiaField_of_mem_smallPolyRoots hσ large ha)
    exact ⟨w, congrArg Subtype.val eq⟩
  have unramified : P.P ∈ v.wittEmbedding.range.generalLinear _ :=
    ⟨fun i j ↦ witt (size.frame i j), fun i j ↦ witt (size.frame_inv i j)⟩
  obtain ⟨Q, eq⟩ := (Subring.mem_generalLinear_range_iff v.wittEmbedding_injective).1 unramified
  have hom : P.H.IsHom D.toLieLattice (Q.map v.wittEmbedding).1 := eq ▸ P.isHom
  have bound_le : P.H.characteristicBound ≤ σ (s + 14) :=
    (P.H.characteristicBound_le_of_le_dim hn).trans (σ.mono (by omega))
  exact LieLattice.exists_isRegularGrading_of_witt
    (ChevalleyLattice.isLargeCharacteristic_of_lt v.Witt (bound_le.trans_lt large))
    (hom.of_map v.wittEmbedding_injective)

/-- Let `F` be the totally real field of the extension `E`, and let `h` be a regular grading of
`𝔤_ℂ` (`IsRegularGrading`). Let a field `K`, embedded in `ℂ` by `κ`, contain a square root `c ≠ 0`
of an integer `m`. If the entries of `κ c • h` lie in `F`, then `𝔤 ⊗ F`, viewed over `ℚ`, has a
regular grading over `K`. It is used with `K = ℚ_l` for the small primes `l`. -/
theorem WeilRestriction.exists_isRegularGrading (E : D.WeilRestriction) {h : Fin n → ℂ}
    (split : D.IsRegularGrading h) {K : Type} [Field K] {κ : K →+* ℂ} {c} {m : ℤ}
    (ne : c ≠ 0) (sq_eq : κ c ^ 2 = m) (real : ∀ i, κ c * h i ∈ E.F) :
    ∃ h' : Fin E.lieDim → K, E.datum.IsRegularGrading h' := by
  -- The vector `c h` is the first component of a rational vector `t`.
  obtain ⟨t, t_eq⟩ := E.exists_evalAt_mulVec_eq fun i ↦ ⟨κ c * h i, real i⟩
  let h' : Fin E.lieDim → K := c⁻¹ • (↑) ∘ t
  -- The components of `t / c` are `± φ h`, and these are regular gradings.
  refine ⟨h', E.isRegularGrading κ fun φ ↦ ?_⟩
  have value : E.component κ φ h' = (φ (κ c) / κ c) • φ ∘ h := by
    rw [component_apply, show κ ∘ h' = (κ c)⁻¹ • (↑) ∘ t from funext (by simp [h']), mulVec_smul,
      t_eq]
    ext
    simp [div_eq_inv_mul, mul_assoc]
  have square : φ (κ c) ^ 2 = κ c ^ 2 := by rw [← map_pow φ, sq_eq, map_intCast]
  have conjugate : D.IsRegularGrading (φ ∘ h) := (D.isRegularGrading_comp_iff φ.toRingHom).2 split
  rw [value]
  obtain eq | eq : φ (κ c) = κ c ∨ φ (κ c) = -κ c := sq_eq_sq_iff_eq_or_eq_neg.1 square
  · simpa [eq, ne] using conjugate
  · simpa [eq, ne] using conjugate.neg

/-- **Quasi-split Weil restriction.** Let the rank and structure constants of `D`, its base point
and the generators of a rational torus through it be at most `σ s`, in a scale so fast that one
step allows applying the Ackermann function `ack 7` (more than the degree of `F` requires). Then
some Weil restriction `𝔤 ⊗ F` is quasi-split at all primes and satisfies the same bounds with
`σ (s + 400)`. The diagonal embedding is a rational matrix of size `σ (s + 400)`, and `F` contains
all totally real roots of nonzero integer polynomials of size `σ s`, that is, of degree at most
`σ s` and `ℓ¹` norm at most `2 ^ σ s`. -/
theorem IsSmallWithSpecialBasePoint.exists_weilRestriction_isQuasiSplitAtAllPrimes
    (hD : D.IsSmallWithSpecialBasePoint (σ s)) (hσ : σ.Absorbs (ack 7)) :
    ∃ E : D.WeilRestriction, Size.smallPolyRoots (σ s) ∅ ∩ Complex.totallyReal ⊆ (E.F : Set ℂ) ∧
      (E.diagonal ℚ).RatSizeLE (σ (s + 400)) ∧ E.datum.IsSmallWithSpecialBasePoint (σ (s + 400)) ∧
      E.datum.IsQuasiSplitAtAllPrimes := by
  -- Take a Chevalley basis `P` adapted to a maximal torus at the base point (`FrameAtPoint`), and a
  -- small field `K` that contains all numbers of a somewhat larger size. Each lemma costs a fixed
  -- number of steps: the frame `290`, the primes that may ramify in it and their roots `50`, the
  -- field `20`; in all `360`.
  have absorbs : σ.Absorbs id := hσ.id_of_ack
  obtain ⟨P, size : P.SizeLE (σ (s + 290))⟩ := hD.exists_frameAtPoint absorbs
  have two_pow : σ.DimAbsorbs (2 ^ ·) := hσ.dimAbsorbs.two_pow_of_ack
  obtain ⟨K, small : K.IsSmallNumberField σ (s + 360), roots⟩ :=
    IntermediateField.exists_isSmallNumberField_smallPolyRoots_subset absorbs (s + 340)
  have := small.numberField
  have subset {t} (le : t ≤ s + 340) : Size.smallPolyRoots (σ t) ∅ ⊆ (K : Set ℂ) :=
    (Size.smallPolyRoots_mono (σ.mono le) subset_rfl).trans roots
  let E : D.WeilRestriction := ⟨K ⊓ Complex.totallyReal, inf_le_right⟩
  -- With `𝔤` and `F` bounded at `s + 360`, the extension takes `25` more steps and the
  -- diagonal `18`. Both stay below `s + 400`.
  have base : D.HasSmallSpecialBasePoint σ (s + 360) :=
    (hD.hasSmallSpecialBasePoint_of_absorbs absorbs).mono (by omega)
  have small_F : E.F.IsSmallNumberField σ (s + 360) := small.of_le inf_le_left
  have extension : E.datum.HasSmallSpecialBasePoint σ (s + 360 + 25) :=
    E.hasSmallSpecialBasePoint base small_F two_pow
  have diagonal : (E.diagonal ℚ).RatSizeLE (σ (s + 360 + 18)) := by
    rw [← E.map_intCast_diagonal]
    small [E.natAbs_diagonal_le small_F]
  refine ⟨E, Set.inter_subset_inter_left _ (subset le_self_add), diagonal.mono (σ.mono (by omega)),
    extension.toIsSmallWithSpecialBasePoint.of_le (by omega), fun l _ ↦ ?_⟩
  -- At the large primes `𝔤` itself is quasi-split.
  obtain large | le := lt_or_ge (σ (s + 290 + 14)) l
  · obtain ⟨h, split⟩ := size.exists_isRegularGrading absorbs (by small [hD.sizeLE.dim_le]) large
    exact ⟨_, E.isRegularGrading_diagonal_mulVec split⟩
  -- At the others `1 - 4 l` has an `l`-adic root `c`. It is small, as is the regular cocharacter of
  -- the frame.
  obtain ⟨v⟩ : Nonempty (PadicPlace l) := inferInstance
  obtain ⟨c, ne, sq_eq : v.ofPadic c ^ 2 = 1 - 4 * l, c_imaginary⟩ :=
    v.exists_sq_eq_one_sub_four_mul
  have imaginary : ∀ i, (P.coweight 1 i).IsTotallyImaginary :=
    P.isTorusAt.isTotallyImaginary_of_mem_cocharacters (P.coweight_mem_cocharacters 1)
  have mem : ∀ i, P.coweight 1 i ∈ K :=
    P.coweight_apply_mem (fun i j ↦ subset (by omega) (size.frame i j)) 1
  have root_mem : v.ofPadic c ∈ K := by
    -- A square root costs `12` steps, and `K` contains the numbers of size `σ (s + 340)`.
    have sq_mem : v.ofPadic c ^ 2 ∈ Size.smallPolyRoots (σ (s + 328)) ∅ := by
      rw [sq_eq]
      small
    exact subset le_rfl
      (Size.mem_smallPolyRoots_of_pow_mem_smallPolyRoots sq_mem two_pos (by small))
  -- Both are purely imaginary, so their products are totally real.
  have real (i) : v.ofPadic c * P.coweight 1 i ∈ E.F :=
    ⟨mul_mem root_mem (mem i), c_imaginary.mul_mem_totallyReal (imaginary i)⟩
  exact E.exists_isRegularGrading P.isRegularGrading_coweight_one (m := 1 - 4 * l) ne
    (mod_cast sq_eq) real

/-- **Every datum maps to one with a small tower.** Let the Lie algebra of `D` have size `σ s`, in a
scale where one step allows applying `ack 7`, and put `t = s + 1000 + 10 ^ 7`. There is a morphism
`α`, a rational homomorphism of Lie algebras that maps domain to domain, from `D` to a datum `D'`
with a canonical tower `T` that is small with the bound `σ t` (`CongruenceTower.IsSmall`). The graph
of `α` has denominator at most `σ t`, and its kernel commutes with the points of the domain. -/
theorem exists_isMorphism_congruenceTower_isSmall (size : D.toLieLattice.SizeLE (σ s))
    (hσ : σ.Absorbs (ack 7)) :
    ∃ (m : ℕ) (D' : HermitianDatum m) (T : D'.CongruenceTower) (α : Matrix (Fin m) (Fin n) ℚ),
      T.IsSmall σ (s + 1000 + 10 ^ 7) ∧ D.IsMorphism D' (α.map (↑)) ∧
      (D.prod D').den (graphOn ⊤ α) ≤ σ (s + 1000 + 10 ^ 7) ∧
      ∀ y ∈ D.domain, α.mulVecLin.ker ≤ D.stabilizer y := by
  -- Project to the noncompact part and extend scalars.
  have absorbs := hσ.id_of_ack
  obtain ⟨_, D', π, φ, part, pointed, π_small, -⟩ := exists_isFaithfulPart size absorbs
  have hπ := part.isMorphism
  obtain ⟨E, -, diagonal, pointed', split⟩ :=
    pointed.exists_weilRestriction_isQuasiSplitAtAllPrimes hσ
  let α := E.diagonal ℚ * π
  have hα : D.IsMorphism E.datum (α.map (↑)) := by
    rw [map_mul_ratCast, E.map_ratCast_diagonal]
    exact ⟨(E.isHom_diagonal ℝ).mul hπ.isHom,
      fun _ hy ↦ by simpa using E.mapsTo_diagonal (hπ.mapsTo hy)⟩
  have small : (E.diagonal ℚ * π).RatSizeLE (σ (s + 979)) := by small [pointed.sizeLE.dim_le]
  have den := den_graphOn_le absorbs (size.mono (by small))
    (pointed'.sizeLE.toSizeLE.mono (by small)) small
  have fixes (y) (hy : y ∈ D.domain) : α.mulVecLin.ker ≤ D.stabilizer y := fun a zero =>
    mem_stabilizer_iff.2 <|
      part.lie_eq_zero hy (E.injective_diagonal (by simpa [α] using zero))
  -- The extension is faithful and quasi-split at all primes, so it has a tower.
  obtain ⟨T, -, hT⟩ :=
    (pointed'.of_le (show _ ≤ s + 1000 by omega)).exists_congruenceTower_isSmall hσ
    (E.isFaithful part.isFaithful) split
  exact ⟨_, E.datum, T, α, hT, hα, den.trans (σ.mono le_self_add), fixes⟩

end HermitianDatum
