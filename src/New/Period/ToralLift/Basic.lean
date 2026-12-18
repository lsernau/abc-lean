import Lib.Hermitian.SpecialPoint.FrameAtPoint
import Lib.Hermitian.Automorphism.FixedVectors
import Lib.Lie.Root.RegularGrading
import New.Period.SplitPrimes.FrobeniusDensity
import New.Period.AlgebraicPoint.Continuity

/-!
# Lifts with a rational torus

This folder gives the step Large orbits a substitute for CM lifts. The model is Deuring's theorem:
an elliptic curve over a finite field lifts to one with complex multiplication. In the same way, if
a point `y` of a Shimura variety reduces to a point over `𝔽_p`, that reduction is isogenous to the
reduction of a point `x` that a rational torus of small denominator fixes. The theorems state two
consequences of the isogeny, for a bounded quasi-split tower (`IsBoundedQuasiSplit`) and a large
split prime `p` of good reduction (`HasReductionAt`). Through the
isogeny this one torus contains the logarithm of Frobenius at `y` for all `l ≠ p`. And forms with
zeros of high order at Hecke translates of `x` are `p`-adically small at `y`, so the translates of
`x` and of `y` can be compared. Read `FewPoints`, `SelfIsogeny`, `Pigeonhole` (endomorphisms modulo
`p`), `SmallTorus`, `CommonTorus` (a torus at `p`), `RationalLift`, this file, `SmallLift`, and
`Main`, which has the main theorem `HasReductionAt.exists_logAt_mem_torusAt`. The words for points
modulo `p` are listed in `New.Period.TransfersVanishing`.

This file defines such a lift: see `ToralLift` in the last section, which can be read first. Its
*size* bounds `p` and the denominators of the torus and of the isogeny. Main result
(`ToralLift.atSplitPlaces_cocharacters_mem_padicInt`): for such a tower, the torus of a lift splits
over `ℤ_l` for many primes `l` that are polynomial in a bound `τ s` for the logarithm of its size.
The earlier sections hold lemmas on split places, which `SmallLift` and the folder `Denominator`
use.
-/

open Matrix Submodule

/-- Let `𝔤` be split over `ℚ_l`, and let `l` be prime to the Killing discriminant and exceed
`2 · 8 ^ n` (`HasGoodReductionUpTo`). Let the grading `ν` be defined over `ℤ_l`, with
degrees at most `8 ^ n`. The value `t = ν(c)` of its cocharacter (it acts by `c ^ j` in degree `j`)
at some `c` with `|c| < 1` is a product of unipotent elements `exp (ad y)` over `ℚ_l`, with the
denominator `l ^ e` for each `e ≥ (9 n)! 8 ^ n`. It imitates the Hecke operator `diag(l, 1)` at `l`.
In the proof `c = l ^ (9 n)!`; the factorial makes the cocharacter a sum of multiples of coroots. -/
theorem LieLattice.Frame.exists_map_eq_gradingCocharacter {n l : ℕ} [Fact l.Prime]
    {L : LieLattice n} {w : PadicPlace l} {ν} (G : L.Frame ℚ_[l])
    (good : L.HasGoodReductionUpTo w.abs (8 ^ n) 1)
    (graded : L.IsBoundedGrading (8 ^ n) ν) (integral : ∀ i, ν i ∈ w.padicInt) {e}
    (he : (9 * n).factorial * 8 ^ n ≤ e) :
    ∃ c : ℂˣ, w.abs c < 1 ∧
      (∃ t ∈ L.elementaryGroup ⊤, t.map w.ofPadic = L.gradingCocharacter ν c) ∧
      w.abs.IsBoundedWithInverse (w.abs (l ^ e : ℕ))⁻¹ (L.gradingCocharacter ν c) := by
  -- Write `ν` as a vector `h` over `ℚ_l`.
  choose h eq using fun i ↦ RingHom.mem_range.1 (integral i).2
  obtain rfl : w.ofPadic ∘ h = ν := funext eq
  have grading : L.IsBoundedGrading (8 ^ n) h := (L.isGradingElement_comp_iff _).1 graded
  let c₀ := unitOfInvertible (l : ℚ_[l]) ^ (9 * n).factorial
  let c : ℂˣ := c₀.map w.ofPadic
  have lt_one : w.abs c < 1 := by
    simpa [c, c₀] using pow_lt_one₀ (w.abs.nonneg l) w.isPadic_abs.apply_prime_lt_one
      (Nat.factorial_ne_zero _)
  have elementary : L.gradingCocharacter h c₀ ∈ L.elementaryGroup ⊤ :=
    G.gradingCocharacter_pow_mem_elementaryGroup grading.univ
  refine ⟨c, lt_one, ⟨_, elementary, grading.map_gradingCocharacter w.ofPadic c₀⟩, ?_⟩
  -- The degrees are at most `8 ^ n` and the reduction is good, so `c ^ 8 ^ n` is a denominator. It
  -- divides `l ^ e`.
  have c_le : w.abs c ≤ (w.abs c)⁻¹ := lt_one.le.trans ((one_le_inv₀ (by simp)).2 lt_one.le)
  refine .mono ?_ (w.inv_abs_le_of_dvd (pow_dvd_pow l he) (NeZero.pos _))
  simpa [c, c₀, pow_mul] using good.isBoundedWithInverse_gradingCocharacter
    ((w.abs.supNorm_le_iff zero_le_one).2 fun i ↦ (integral i).1) graded le_rfl c_le le_rfl

namespace HermitianDatum

variable {n l : ℕ} [Fact l.Prime] {D : HermitianDatum n} {T : D.CongruenceTower}
  {σ τ : GrowthScale} {s : ℕ} {y : Fin n → ℝ} {w : PadicPlace l}

/-!
### Split places

`D` is a Lie algebra `𝔤` on `ℤⁿ` with its hermitian domain, and `T` the tower of its congruence
quotients, like the modular curves `X(N)`. A *place* over `l` is an isomorphism `ℂ ≃ ℂ_l`. A
property holds *at split places* (`AtSplitPlaces`) if it holds at each place whose copy of `ℤ_l`
contains certain algebraic numbers, bounded in number, degree and height. There `w` ranges over the
pairs of a prime `w.l` and a place `w.v` over it. Many small primes have such a place
(`AtSplitPlaces.exists_many`).

Bounds are terms of a `GrowthScale`: `τ.dim s` bounds exponents and `τ s` other quantities. Read
`τ (s + c)` as polynomial in `τ s`; the numerals `c` are only bookkeeping. There are two tiers of
bounds. The numbers that define split places have degree and *logarithmic* height at most `τ s`, and
the primes found are polynomial in `τ s`. So a denominator may be as large as `2 ^ τ s`.
-/

namespace CongruenceTower

/-- At split places `𝔤` has good reduction. Let `σ s` bound the level, equations and field of
definition of `T` (`IsBoundedQuasiSplit`). At split places `l` is prime to the Killing discriminant
and exceeds `2 · 8 ^ n`, twice the bound for the degrees of the gradings in use; this is what
`HasGoodReductionUpTo _ (8 ^ n) 1` says. -/
theorem IsBoundedQuasiSplit.atSplitPlaces_hasGoodReductionUpTo (hT : T.IsBoundedQuasiSplit σ τ s) :
    τ.AtSplitPlaces (s + 400) fun w ↦ D.HasGoodReductionUpTo w.v.abs (8 ^ n) 1 := by
  -- Exclude the primes that divide `q = (2 · 8 ^ n)! · disc`.
  let q := (2 * 8 ^ n).factorial * (D.killing ℤ).det.natAbs
  have q_pos : 0 < q := by positivity [D.isKilling.det_ne_zero]
  have q_le : q ≤ 2 ^ τ (s + 380) := by
    unfold q
    small [hT.discrLE.natAbs_det_le, hT.sizeLE_dim.dim_le, hT.dimAbsorbs_two_pow]
  exact (τ.atSplitPlaces_not_dvd q_pos q_le).mono (by omega) fun w not_dvd ↦
    w.v.isPadic_abs.hasGoodReductionUpTo (Nat.lt_pow_self (by omega)) not_dvd

/-- **Hecke operators at split places.** At a split place over `l` let the grading `ν` be defined
over `ℤ_l`, with degrees at most `8 ^ n`. Then the value `t = ν(c)` of its cocharacter at some `c`
with `|c| < 1` is a product of unipotent elements over `ℚ_l` with the denominator `l ^ e`, for each
`e ≥ τ.dim (s + 80)`. -/
theorem IsBoundedQuasiSplit.atSplitPlaces_exists_map_eq_gradingCocharacter
    (hT : T.IsBoundedQuasiSplit σ τ s) {e} (he : τ.dim (s + 80) ≤ e) :
    τ.AtSplitPlaces (s + 401) fun w ↦ ∀ ν, D.IsBoundedGrading (8 ^ n) ν →
      (∀ i, ν i ∈ w.v.padicInt) → ∃ c : ℂˣ, w.v.abs c < 1 ∧
        (∃ t ∈ D.elementaryGroup ⊤, t.map w.v.ofPadic = D.gradingCocharacter ν c) ∧
        w.v.abs.IsBoundedWithInverse (w.v.abs (w.l ^ e : ℕ))⁻¹ (D.gradingCocharacter ν c) := by
  have n_le := hT.sizeLE_dim.dim_le
  have absorbs := hT.dimAbsorbs_two_pow
  -- The entries of a Chevalley basis `F` over `ℂ` are roots of small size.
  obtain ⟨F, size : F.SizeLE (σ (s + 290))⟩ :=
    hT.isSmallWithSpecialBasePoint.exists_frameAtPoint hT.absorbs.id_of_ack
  have few : Fintype.card (Fin n × Fin n) ≤ τ.dim (s + 380) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    small
  have entries : τ.AtSplitPlaces (s + 380) fun w ↦ ∀ c, F.P.1.uncurry c ∈ w.v.padicInt :=
    τ.atSplitPlaces_mem few fun c ↦
      Size.smallPolyRoots_mono (by small [hT.size_le (s + 290)]) subset_rfl (size.frame ..)
  -- Take a place `w` of good reduction whose copy of `ℤ_l` contains these entries.
  refine (entries.and hT.atSplitPlaces_hasGoodReductionUpTo).mono (by omega) ?_
  rintro ⟨l, w⟩ ⟨split, good⟩ ν graded integral
  -- There the basis `F` is defined over `ℚ_l`.
  have rational (i j) : F.P.1 i j ∈ w.ofPadic.range := (split (i, j)).2
  obtain ⟨P, eq : P.map w.ofPadic = F.P⟩ :=
    GeneralLinearGroup.exists_map_eq_of_forall_mem_range _ rational
  have complex : F.H.IsHom D.toLieLattice (P.map w.ofPadic).1 := eq ▸ F.isHom
  have hom : F.H.IsHom D.toLieLattice P.1 :=
    (LieLattice.isHom_map_iff _ w.ofPadic.injective).1 complex
  -- The exponent `e` is large enough for the local lemma.
  have exponent_le : (9 * n).factorial * 8 ^ n ≤ τ.dim (s + 80) := by
    grw [Nat.factorial_le_pow]
    small
  exact hom.frame.exists_map_eq_gradingCocharacter good graded integral (exponent_le.trans he)

/-- For a marking `u` (an automorphism of `𝔤 ⊗ 𝔸_f` by which Galois acts on level structures), `ad`
of the logarithm of its `l`-component is a polynomial in that component. -/
theorem logAt_mem_polynomialsIn (u : T.K) : T.logAt w u ∈ D.polynomialsIn (w.actionAt u).1 := by
  simpa using! ad_logAt_mem_adjoin_pow one_pos

/-!
### Lifts

A *marking* is the automorphism of `𝔤 ⊗ 𝔸_f` by which an automorphism of `ℂ` moves the level
structures at a point, as Galois acts on the Tate modules of an elliptic curve. Markings lie in the
group `T.K`. A lift `L` has a marking `L.w` as a component. Outside the structure `ToralLift` a bare
`w` is a place, so `w.actionAt L.w` is the action of that marking at the place `w`.

Related notions: a `RationalLift` is the earlier stage, with rational forms of an endomorphism and
of a power of Frobenius in place of the torus. `AdaptedLift` (in `Denominator.Torus`) adds an
envelope and makes the torus a centraliser of a regular element; `IsAdapted` is a weaker property.
-/

variable (T y) in
/-- A *toral lift* of `y` at a prime `p`: a point `x` fixed by a rational torus
`𝔷`, whose reduction is thought of as isogenous to that of `y`. So `x` lifts an isogenous point, not
the reduction of `y` itself. The structure does not record the isogeny. Two of its consequences
stand for it: the marking `w` by which it identifies `𝔤 ⊗ ℚ_l` at `x` and `y` for `l ≠ p`, and the
transfer of vanishing from `x` to `y`. Only this transfer ties `w` to `x` and `y`; the theorems that
produce lifts also say what `w` does to the torus (`torusAt`). Its `size` bounds `p` and the
denominators of the torus and of the isogeny. The torus need not be maximal, so `x` need not be a
special point. The model case is the canonical lift `x` of the ordinary reduction of an elliptic
curve `y`, with its complex multiplication; there `w` compares the Tate modules of `x` and `y`
through that of the common reduction. -/
structure ToralLift where
  /-- The prime of reduction. -/
  p : ℕ
  [prime : Fact p.Prime]
  /-- The lifted point of the domain. -/
  x : Fin n → ℝ
  /-- The automorphism of `𝔤 ⊗ 𝔸_f` by which the isogeny acts away from `p`. -/
  w : T.K
  /-- The Lie algebra of the torus. -/
  𝔷 : Submodule ℚ (Fin n → ℚ)
  /-- `x` lies in the domain, and `𝔷` is commutative and commutes with `x`. -/
  isTorusAt : D.IsTorusAt 𝔷 x
  /-- The torus is algebraic: with `a` it contains each `z` such that `ad z` is a polynomial in
  `ad a`. -/
  polynomialsIn_le : ∀ a ∈ 𝔷.complexSpan, D.polynomialsIn (D.ad ℂ a) ≤ 𝔷.complexSpan
  /-- `w` is the marking of an automorphism `φ` of `ℂ` at a point `z` that `φ` fixes. This point
  need not be related to `x` or `y`. Only properties common to all markings are used, mainly that
  `w` is an inner automorphism at every place (`Marking.actionAt_mem_elementaryGroup`). -/
  exists_marking : ∃ φ z, T.Marking φ z z w
  /-- The *size* of the lift: one common denominator for the torus and the isogeny. -/
  size : ℕ
  size_pos : 0 < size
  /-- The size is a multiple of `p` and of the denominator of the cocharacters of the torus. -/
  dvd_size : p * D.cocharacterDen 𝔷 ∣ size
  /-- The tower is canonical, `x` and `y` lie in the domain, and zeros transfer from `x` to `y` at a
  place `v` of good reduction over `p` (`TransfersVanishing`), with the size `b` as constant. Take
  the images of `x` under the symmetries of the tower whose adelic matrix `g` equals `w` away from
  `p` and has `b g`, `b g⁻¹` integral. Let an integral form `F` of degree `i` vanish to order
  `b (i + a)` at them. Then `|F(y)| ≤ |p| ^ a |y| ^ i` at `v`, where `|y|` is the largest absolute
  value of a coordinate of `y`. -/
  exists_transfersVanishing : ∃ (v : PadicPlace p) (_ : T.IsCanonical) (_ : T.GoodReduction v)
    (hy : y ∈ D.domain), T.TransfersVanishing v size w ⟨x, isTorusAt.mem⟩ ⟨y, hy⟩

attribute [instance] ToralLift.prime

namespace ToralLift

variable (L : T.ToralLift y)

theorem p_le : L.p ≤ L.size := Nat.le_of_dvd L.size_pos (dvd_of_mul_right_dvd L.dvd_size)

/-- The size bounds the denominator of the Killing-orthogonal projection onto the centraliser of the
torus, which is a factor of `cocharacterDen`. -/
theorem den_centralizer_le : D.den L.𝔷.centralizer ≤ L.size :=
  Nat.le_of_dvd L.size_pos (dvd_of_mul_left_dvd (dvd_of_mul_left_dvd L.dvd_size))

variable (w) in
/-- The image of a vector `h ∈ 𝔤_ℂ` under the `l`-component of the marking `L.w`, with `ℚ_l ⊆ ℂ` by
the place `w`. For `l ≠ p` this is how the isogeny carries vectors from `x` to `y`. -/
noncomputable abbrev transport (h : Fin n → ℂ) : Fin n → ℂ := (w.actionAt L.w).1 *ᵥ h

variable (w) in
/-- The *torus at the place* `w` over `l`: the image of `𝔷 ⊗ ℂ` under the `l`-component of the
marking `L.w`, which the embedding `ℚ_l → ℂ` of the place makes a complex matrix. It is the torus of
`x` carried to `y` by the isogeny, where it is compared with the logarithm of Frobenius. -/
noncomputable abbrev torusAt : Submodule ℂ (Fin n → ℂ) :=
  L.𝔷.complexSpan.map (w.actionAt L.w).1.mulVecLin

variable (w) in
/-- The *centraliser* of `Q` at `w`: the elements of the torus whose images at `w` commute with
`Q`. -/
noncomputable abbrev centralizerAt (Q : Submodule ℂ (Fin n → ℂ)) : Submodule ℂ (Fin n → ℂ) :=
  L.𝔷.complexSpan ⊓ Q.centralizer.comap (w.actionAt L.w).1.mulVecLin

/-- The dimension of the torus at a place does not depend on the place. -/
theorem finrank_torusAt : Module.finrank ℂ (L.torusAt w) = Module.finrank ℂ L.𝔷.complexSpan :=
  (w.actionAt L.w).toLin.toLinearEquiv.finrank_map_eq _

/-- The torus at a place consists of semisimple elements. -/
theorem isSemisimple : ∀ a ∈ L.torusAt w, Module.End.IsSemisimple (D.ad ℂ a).mulVecLin :=
  Set.forall_mem_image.2 fun a ha ↦
    D.isSemisimple_ad_mulVec (actionAt_mem_autGroup w L.w) (L.isTorusAt.isSemisimple a ha)

/-- With `a` the image of the torus contains each `z` such that `ad z` is a polynomial in `ad a`. -/
theorem polynomialsIn_le_torusAt : ∀ a ∈ L.torusAt w, D.polynomialsIn (D.ad ℂ a) ≤ L.torusAt w :=
  have aut := actionAt_mem_autGroup w L.w
  Set.forall_mem_image.2 fun a ha ↦
    (D.map_polynomialsIn aut (aut a)).ge.trans (map_mono (L.polynomialsIn_le a ha))

/-- The size clears the denominator of a cocharacter `ν` of the torus (`ad ν` is diagonalisable with
integer eigenvalues), and of its image under `κ ∈ T.K`, which is an isometry at `w`. -/
theorem supNorm_actionAt_le (κ : T.K) {ν} (hν : ν ∈ D.cocharacters L.𝔷.complexSpan) :
    w.abs.supNorm ((w.actionAt κ).1 *ᵥ ν) ≤ (w.abs L.size)⁻¹ :=
  (isBoundedWithInverse_actionAt w κ).supNorm_mulVec_eq.trans_le <|
    (L.isTorusAt.supNorm_le_inv_abs_of_mem_cocharacters w hν).trans
      (w.inv_abs_le_of_dvd (dvd_of_mul_left_dvd L.dvd_size) L.size_pos)

/-- With `a` the centraliser of `Q` at `w` contains each `z` such that `ad z` is a polynomial in
`ad a`. -/
theorem polynomialsIn_le_centralizerAt {Q a} (ha : a ∈ L.centralizerAt w Q) :
    D.polynomialsIn (D.ad ℂ a) ≤ L.centralizerAt w Q := fun z hz ↦
  -- The image of `z` acts by a polynomial in the image of `a`, so kills what the latter kills.
  have aut := actionAt_mem_autGroup w L.w
  ⟨L.polynomialsIn_le a ha.1 hz, fun x hx ↦
    D.kerAd_le_of_mem_adjoin ((D.map_polynomialsIn aut (aut a)).le ⟨z, hz, rfl⟩) (ha.2 x hx)⟩

/-- Let `a` lie in the torus at `w`. A cocharacter that acts by a polynomial in `ad a` lies in the
torus too, so the size clears its denominator. -/
theorem supNorm_le_of_mem_torusAt {a} (ha : a ∈ L.torusAt w) :
    ∀ ν ∈ D.cocharacters (D.polynomialsIn (D.ad ℂ a)), w.abs.supNorm ν ≤ (w.abs L.size)⁻¹ := by
  -- It is the image of a cocharacter `ν₀` of `𝔷`.
  intro ν hν
  have mem : ν ∈ D.cocharacters (L.torusAt w) := ⟨L.polynomialsIn_le_torusAt a ha hν.1, hν.2⟩
  obtain ⟨ν₀, mem₀, rfl⟩ := D.exists_mem_cocharacters (actionAt_mem_autGroup w L.w) mem
  exact L.supNorm_actionAt_le L.w mem₀

/-- For a bounded quasi-split tower, if `τ s` bounds the size of the lift, the splitting field of
its torus has degree at most `τ.dim (s + 41)` and discriminant at most `τ (s + 41)`. -/
theorem isSmallNumberField_splittingField (hT : T.IsBoundedQuasiSplit σ τ s) (le : L.size ≤ τ s) :
    (D.splittingField L.𝔷).IsSmallNumberField τ (s + 41) :=
  L.isTorusAt.isSmallNumberField_splittingField hT.dimAbsorbs_two_pow hT.discrLE
    (by small [L.den_centralizer_le.trans le])

/-- **The torus of a lift splits over `ℤ_l` for many small `l`.** If the tower satisfies the
standing hypothesis `IsBoundedQuasiSplit` and the size of the lift is at most `2 ^ τ s`, the
cocharacters of its torus at `w` (the `ν` with `ad ν` diagonalisable with integer eigenvalues) are
defined over `ℤ_l` at split places `w`. Indeed they are the images under the marking of the
cocharacters of `𝔷`, and these lie in a field of bounded degree whose discriminant has a logarithm
polynomial in `τ s`. So the primes that split the torus can be taken polynomial in the logarithm of
the size (`AtSplitPlaces.exists_many`). -/
theorem atSplitPlaces_cocharacters_mem_padicInt (hT : T.IsBoundedQuasiSplit σ τ s)
    (le : L.size ≤ 2 ^ τ s) :
    τ.AtSplitPlaces (s + 101) fun w ↦
      ∀ ν ∈ D.cocharacters (L.torusAt w.v), ∀ i, ν i ∈ w.v.padicInt := by
  -- Take the field of the cocharacters of `𝔷`, and the primes off the size.
  have small : (D.splittingField L.𝔷).IsSmallNumberField τ.expSameDim (s + 41) :=
    L.isSmallNumberField_splittingField { hT with } le
  refine (small.atSplitPlaces_mem_range.and_not_dvd L.size_pos (by small)).mono (by omega) ?_
  -- A cocharacter `ν` is the image of a cocharacter `ν₀` of `𝔷`. The size is a unit at `w`, so `ν`
  -- is integral there.
  rintro ⟨l, w⟩ ⟨split, not_dvd⟩ ν hν
  obtain ⟨ν₀, mem, rfl⟩ := D.exists_mem_cocharacters (actionAt_mem_autGroup w L.w) hν
  have integral : w.abs.supNorm ((w.actionAt L.w).1 *ᵥ ν₀) ≤ 1 := by
    simpa only [w.isPadic_abs.apply_natCast_eq_one_iff.2 not_dvd, inv_one] using
      L.supNorm_actionAt_le (w := w) L.w mem
  -- The matrix and `ν₀` have entries in `ℚ_l`.
  have rational (i) : ((w.actionAt L.w).1 *ᵥ ν₀) i ∈ w.ofPadic.range := by
    rw [mulVec, dotProduct]
    exact sum_mem fun j _ ↦ mul_mem ⟨_, rfl⟩ (split _ (apply_mem_splittingField mem j))
  exact fun i ↦ ⟨(w.abs.le_supNorm i).trans integral, rational i⟩

end ToralLift

end CongruenceTower

end HermitianDatum
