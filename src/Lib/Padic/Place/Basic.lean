import Lib.NumberField.Place.AbsoluteValue
import Lib.NumberField.Place.ValuationRing
import Lib.Height.Absolute
import Lib.Valuation.Inertia.Lift

/-!
# Places of `ℂ` over a prime

This file gives `ℂ` a `p`-adic absolute value and constructs Frobenius and inertia elements in
`Aut(ℂ)`. A place `v` of `ℂ` over the prime `p` (`PadicPlace p`) is a field isomorphism `ℂ ≃ ℂ_p`.
It gives `ℂ` an absolute value `v.abs`, a valuation ring `v.ring`, a residue field `v.Residue` and
copies `v.ofPadic` of `ℚ_p` and `v.padicInt` of `ℤ_p`. A Frobenius element of exponent `f`
(`IsFrobeniusPow`) is an automorphism of `ℂ` that raises residues to the power `p ^ f`; it preserves
`v.abs`. For `f = 0` it is an inertia element.

Let `ι` and `ι'` embed a field in `ℂ` over `K`, with `ι' x ≡ ι x ^ p ^ f` modulo the maximal ideal
whenever `ι x` is integral. Then `ι' = τ ∘ ι` for a Frobenius element `τ` of exponent `f` over `K`
(`exists_isFrobeniusPow_apply_eq`). The proof extends the embeddings to an algebraic closure, whose
image is dense, and defines `τ` by continuity. Every prime of a number field in `ℂ` is induced by a
place (`exists_liesOver`), so later files treat finite primes through places of `ℂ`.
-/

open IsLocalRing

noncomputable section

/-- The norm of an ultrametric normed field over `ℚ_p`, such as `ℚ̄_p` or `ℂ_p`, is a `p`-adic
absolute value: it is nonarchimedean, with `|p| = 1 / p`. -/
theorem NormedField.isPadic (p : ℕ) [Fact p.Prime] {F : Type*} [NormedField F]
    [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F] : (toAbsoluteValue F).IsPadic p where
  prime := Fact.out
  isNonarchimedean := IsUltrametricDist.isNonarchimedean_norm
  apply_prime := by simpa using! norm_algebraMap' F (p : ℚ_[p])

/-! ### The field `ℂ_p` -/

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime]

/-- Every algebraically closed subfield of `ℂ_p` is dense. -/
theorem denseRange_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    (ι : K →+* ℂ_[p]) : DenseRange ι := by
  -- Its closure `C` is algebraically closed and contains `ℚ_p`, so it contains the algebraic
  -- closure of `ℚ_p`, which is dense.
  have closed := ι.fieldRange.isClosed_topologicalClosure
  have padic_mem (a : ℚ_[p]) : algebraMap ℚ_[p] ℂ_[p] a ∈ ι.fieldRange.topologicalClosure :=
    (Padic.denseRange_ratCast p).induction_on a (closed.preimage (continuous_algebraMap _ _))
      fun q ↦ by simp
  let C : IntermediateField ℚ_[p] ℂ_[p] := Subfield.toIntermediateField _ padic_mem
  let : Algebra K C := (ι.codRestrict C fun x ↦ subset_closure ⟨x, rfl⟩).toAlgebra
  have dense : DenseRange (algebraMap K C) := by
    rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
    rfl
  have : CompleteSpace C := closed.completeSpace_coe
  have : IsAlgClosed C := .of_denseRange dense
  have algebraic_mem (a : PadicAlgCl p) : (a : ℂ_[p]) ∈ C := by
    have integral : IsIntegral ℚ_[p] (a : ℂ_[p]) := (Algebra.IsIntegral.isIntegral a).algebraMap
    exact integral.mem_intermediateField_of_minpoly_splits (IsAlgClosed.splits _)
  exact fun z ↦ UniformSpace.Completion.denseRange_coe.induction_on z closed algebraic_mem

variable (p) in
open Cardinal in
/-- `ℂ_p` has the cardinality of the continuum. -/
theorem cardinalMk_eq : #ℂ_[p] = 𝔠 := by
  -- The algebraic numbers are dense, so this complete space is an image of the space of sequences.
  let ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ_[p] := IsAlgClosed.lift
  have := (denseRange_of_isAlgClosed ι.toRingHom).separableSpace'
  obtain ⟨_, -, onto⟩ := PolishSpace.exists_nat_nat_continuous_surjective ℂ_[p]
  exact ((mk_le_of_surjective onto).trans (by simp)).antisymm
    (continuum_le_cardinal_of_nontriviallyNormedField ℂ_[p])

end PadicComplex

/-! ### Places -/

/-- A place of `ℂ` over the prime `p`: a field isomorphism from `ℂ` to `ℂ_p`, the completed
algebraic closure of `ℚ_p`. It puts compatible `p`-adic absolute values on all subfields of `ℂ` at
once. -/
abbrev PadicPlace (p : ℕ) [Fact p.Prime] : Type := ℂ ≃+* ℂ_[p]

namespace PadicPlace

variable {p : ℕ} [Fact p.Prime] (v : PadicPlace p)

/-- The `p`-adic absolute value on `ℂ` given by the place, normalised by `|p| = 1 / p`. -/
def abs : AbsoluteValue ℂ ℝ :=
  (NormedField.toAbsoluteValue ℂ_[p]).comp (f := v.toRingHom) v.injective

/-- The embedding of `ℚ_p` into `ℂ` given by the place: the inclusion in `ℂ_p`, followed by the
inverse of `v`. -/
def ofPadic : ℚ_[p] →+* ℂ := v.symm.toRingHom.comp (algebraMap ℚ_[p] ℂ_[p])

theorem abs_apply (a : ℂ) : v.abs a = ‖v a‖ := rfl

variable {v} in
theorem apply_ofPadic (a : ℚ_[p]) : v (v.ofPadic a) = algebraMap ℚ_[p] ℂ_[p] a :=
  v.apply_symm_apply _

variable {v} in
/-- The embedding of `ℚ_p` into `ℂ` is an isometry for the absolute value of the place. -/
theorem abs_ofPadic (a : ℚ_[p]) : v.abs (v.ofPadic a) = ‖a‖ := by
  rw [abs_apply, apply_ofPadic, norm_algebraMap']

/-- The absolute value of the place is nonarchimedean, with `|p| = 1 / p`. -/
theorem isPadic_abs : v.abs.IsPadic p := (NormedField.isPadic p).comp _

variable {v} in
/-- **Equal absolute values match the copies of `ℚ_p`.** Let two embeddings `φ` and `ι` of a field
in `ℂ` induce the same absolute value from the places `v` and `w`. If `ι a` is the `p`-adic number
`t` at `w`, then `φ a` is `t` at `v`. -/
theorem apply_eq_ofPadic {w : PadicPlace p} {K : Type*} [Field K] {φ ι : K →+* ℂ}
    (same : ∀ a, v.abs (φ a) = w.abs (ι a)) {a : K} {t : ℚ_[p]} (eq : w.ofPadic t = ι a) :
    φ a = v.ofPadic t := by
  -- Otherwise a rational `x` close to `t` is closer to both numbers than they are to each other.
  by_contra ne
  obtain ⟨x, close⟩ := Padic.rat_dense p t (v.abs.pos (sub_ne_zero.2 ne))
  have image : v.abs (φ a - x) = ‖t - x‖ := by simpa [← w.abs_ofPadic, eq] using same (a - x)
  have near : v.abs (v.ofPadic t - x) = ‖t - x‖ := by simp [← v.abs_ofPadic]
  simpa using v.isPadic_abs.isNonarchimedean.abs_sub_lt (image.trans_lt close) (near.trans_lt close)

variable {v} in
/-- An isometry from the place `w` to the place `v` matches their copies of `ℚ_p`. For `w = v` it
fixes the copy of `ℚ_p` pointwise. -/
theorem apply_ofPadic_of_isometry {w : PadicPlace p} {τ : ℂ ≃+* ℂ}
    (isometry : ∀ a, v.abs (τ a) = w.abs a) (a : ℚ_[p]) : τ (w.ofPadic a) = v.ofPadic a :=
  apply_eq_ofPadic (φ := τ.toRingHom) (ι := .id ℂ) isometry rfl

/-- Let `K` be a field in `ℂ`. An embedding of `K` that keeps the absolute values at the place `v`
fixes each element of `K` in the copy of `ℚ_p`. -/
theorem apply_eq_of_mem_range_ofPadic {K F : Type*} [Field K] [Algebra K ℂ] [FunLike F K ℂ]
    [RingHomClass F K ℂ] {φ : F} (isometry : ∀ a, v.abs (φ a) = v.abs (algebraMap K ℂ a)) {z : K}
    (mem : algebraMap K ℂ z ∈ v.ofPadic.range) : φ z = algebraMap K ℂ z :=
  mem.elim fun _ eq ↦ (apply_eq_ofPadic (φ := (φ : K →+* ℂ)) isometry eq).trans eq

/-- The absolute value of the place, as a valuation with values in `ℝ≥0`. -/
abbrev valuation : Valuation ℂ NNReal := v.abs.toValuation v.isPadic_abs.isNonarchimedean

instance : Fact (IsNonarchimedean v.abs) := ⟨v.isPadic_abs.isNonarchimedean⟩

/-- The valuation ring of the place: the complex numbers of absolute value at most `1`. Its elements
are called integral at the place. -/
def ring : ValuationSubring ℂ := v.abs.valuationSubring v.isPadic_abs.isNonarchimedean

theorem mem_ring_iff {a : ℂ} : a ∈ v.ring ↔ v.abs a ≤ 1 := .rfl

/-- The copy of `ℤ_p` in `ℂ` given by the place: the integral numbers in the copy of `ℚ_p`. -/
def padicInt : Subring ℂ := v.ring.toSubring ⊓ v.ofPadic.range

variable {v} in
theorem padicInt_le_range : v.padicInt ≤ v.ofPadic.range := inf_le_right

variable {v} in
/-- The members of `padicInt` are the images of the `p`-adic integers. -/
theorem mem_padicInt_iff {a} : a ∈ v.padicInt ↔ ∃ c : ℤ_[p], v.ofPadic c = a := by
  constructor
  · rintro ⟨integral, c, rfl⟩
    exact ⟨⟨c, (abs_ofPadic c).ge.trans integral⟩, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨(abs_ofPadic _).trans_le c.2, c, rfl⟩

/-- The inverse of a natural number `N ≠ 0` is integral at the place if and only if `N` is prime to
`p`. -/
theorem inv_natCast_mem_iff {N : ℕ} (ne : N ≠ 0) : (N : ℂ)⁻¹ ∈ v.ring ↔ ¬ p ∣ N := by
  simp [mem_ring_iff, ← v.abs_ofPadic, inv_le_one₀, ne, ← Padic.norm_natCast_lt_one_iff]

variable {v} in
theorem ring_valuation_le_iff {a b : ℂ} :
    v.ring.valuation a ≤ v.ring.valuation b ↔ v.abs a ≤ v.abs b :=
  AbsoluteValue.valuation_le_valuation_iff

variable {v} in
theorem ring_valuation_eq_iff {a b : ℂ} :
    v.ring.valuation a = v.ring.valuation b ↔ v.abs a = v.abs b :=
  AbsoluteValue.valuation_eq_valuation_iff

variable {v} in
theorem ring_valuation_lt_one_iff {a : ℂ} : v.ring.valuation a < 1 ↔ v.abs a < 1 :=
  AbsoluteValue.valuation_lt_one_iff

theorem valuation_natCast_lt_one : v.ring.valuation p < 1 :=
  ring_valuation_lt_one_iff.2 v.isPadic_abs.apply_prime_lt_one

/-- The residue field of the place, an algebraic closure of `𝔽_p`. -/
abbrev Residue : Type := ResidueField v.ring

variable {v} in
/-- Two integral numbers have the same residue if and only if their distance is less than `1`. -/
theorem residue_eq_residue_iff {a b : v.ring} :
    residue v.ring a = residue v.ring b ↔ v.abs (a - b) < 1 :=
  v.ring.residue_eq_iff_valuation_sub_lt_one.trans ring_valuation_lt_one_iff

instance : CharP v.Residue p :=
  v.ring.charP_residueField Fact.out v.valuation_natCast_lt_one

/-- `ℂ` and `ℂ_p` are algebraically closed fields of characteristic zero with the cardinality of the
continuum, so they are isomorphic. -/
instance : Nonempty (PadicPlace p) :=
  IsAlgClosed.ringEquiv_of_equiv_of_charZero (by simpa using Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.1 (Cardinal.mk_complex.trans (PadicComplex.cardinalMk_eq p).symm))

variable (p) in
/-- A place of `ℂ` over the prime `p`, chosen once and for all. -/
def chosen : PadicPlace p := Classical.ofNonempty

open NumberField in
/-- For every prime `𝔭` of a number field `K` embedded in `ℂ`, some place of `ℂ` over the residue
characteristic restricts on `K` to the absolute value of `𝔭`. -/
theorem exists_liesOver {K : Type*} [Field K] [NumberField K] [Algebra K ℂ]
    (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ∃ v : PadicPlace 𝔭.p, v.abs.LiesOver (Place.finite 𝔭).abs := by
  -- Any place `v` induces this absolute value along some embedding `e`. Move `v` by an automorphism
  -- that extends `e`.
  let v := chosen 𝔭.p
  obtain ⟨e, abs_eq⟩ := (Place.isPadic_abs_finite 𝔭).exists_ringHom_apply_eq v.isPadic_abs
  obtain ⟨σ, rfl⟩ := Complex.surjective_comp (algebraMap K ℂ) e
  exact ⟨σ.trans v, ⟨AbsoluteValue.ext abs_eq⟩⟩

/-- An algebraic integer has absolute value at most `1` at every place of `ℂ` over a prime. -/
theorem abs_le_one_of_isIntegral {a : ℂ} (ha : IsIntegral ℤ a) : v.abs a ≤ 1 :=
  v.valuation.le_one_of_isIntegral ha

/-- If `N a` is an algebraic integer, then `|a| ≤ 1 / |N|` at every place of `ℂ` over a prime. -/
theorem abs_le_inv_of_isIntegral {N : ℕ} {a : ℂ} (pos : 0 < N) (ha : IsIntegral ℤ (N * a)) :
    v.abs a ≤ (v.abs N)⁻¹ := by
  simpa [← le_inv_mul_iff₀, pos.ne'] using v.abs_le_one_of_isIntegral ha

/-- **Divisibility can be read at places.** If `|r| ≤ |B|` at one place over each prime of `B`, then
`B` divides the integer `r`. -/
theorem natCast_dvd_of_forall_abs_le {B : ℕ} {r : ℤ}
    (le : ∀ (l : ℕ) [Fact l.Prime], l ∣ B → ∃ v : PadicPlace l, v.abs r ≤ v.abs B) :
    (B : ℤ) ∣ r := by
  -- Each prime power `l ^ k` in `B` divides `r`, as `|r| ≤ |B| ≤ |l ^ k|`.
  refine Int.natCast_dvd.2 ((Nat.dvd_iff_prime_pow_dvd_dvd ..).2 fun l k prime dvd ↦ ?_)
  obtain rfl | pos := k.eq_zero_or_pos
  · simp
  have := Fact.mk prime
  obtain ⟨v, le⟩ := le l ((dvd_pow_self l pos.ne').trans dvd)
  rw [← Int.natCast_dvd, Nat.cast_pow, ← Padic.norm_int_le_pow_iff_dvd]
  calc ‖(r : ℚ_[l])‖ ≤ ‖((B : ℤ) : ℚ_[l])‖ := by simpa [← v.abs_ofPadic] using le
    _ ≤ _ := (Padic.norm_int_le_pow_iff_dvd ..).2 (mod_cast dvd)

/-! ### Frobenius elements -/

/-- The automorphism `σ` of `ℂ` is a Frobenius element of exponent `f` at the place: it raises
residues to the power `p ^ f`, that is, `σ a ≡ a ^ p ^ f` modulo the maximal ideal for every
integral `a`. The case `f = 0` gives the inertia elements. -/
abbrev IsFrobeniusPow (f : ℕ) (σ : ℂ ≃+* ℂ) : Prop := v.ring.IsFrobenius (p ^ f) σ

namespace IsFrobeniusPow

variable {v} {f : ℕ} {σ : ℂ ≃+* ℂ}

/-- The congruence `σ a ≡ a ^ p ^ f` in terms of the absolute value. -/
theorem abs_sub_lt (hσ : v.IsFrobeniusPow f σ) (a : ℂ) (ha : v.abs a ≤ 1) :
    v.abs (σ a - a ^ p ^ f) < 1 :=
  ring_valuation_lt_one_iff.1 (hσ a ha)

/-- A Frobenius element is an isometry, since it preserves the unit ball. -/
theorem abs_map (hσ : v.IsFrobeniusPow f σ) (a : ℂ) : v.abs (σ a) = v.abs a :=
  v.isPadic_abs.apply_map_eq v.isPadic_abs σ.toRingHom (hσ.smul_mem_iff · |>.2) a

/-- The action of a Frobenius element on the valuation ring. -/
def ringHom (hσ : v.IsFrobeniusPow f σ) : v.ring →+* v.ring :=
  σ.toRingHom.restrict _ _ fun a ha ↦ (hσ.abs_map a).trans_le ha

/-- A Frobenius element of exponent `f` raises residues to the power `p ^ f`. -/
theorem residue_ringHom (hσ : v.IsFrobeniusPow f σ) (a : v.ring) :
    residue _ (hσ.ringHom a) = residue _ a ^ p ^ f := by
  simpa [← map_pow, residue_eq_residue_iff] using! hσ.abs_sub_lt a a.2

/-- The `m`-th power of a Frobenius element of exponent `f` has exponent `f * m`. -/
theorem pow (hσ : v.IsFrobeniusPow f σ) (m : ℕ) : v.IsFrobeniusPow (f * m) (σ ^ m) := by
  simpa only [IsFrobeniusPow, pow_mul] using ValuationSubring.IsFrobenius.pow hσ m

/-- An inertia element of the place lies in the inertia group of its valuation ring. -/
theorem mem_inertia (hσ : v.IsFrobeniusPow 0 σ) : σ ∈ v.ring.inertia (ℂ ≃+* ℂ) :=
  ValuationSubring.isFrobenius_one_iff.1 hσ

/-- A Frobenius element of exponent `f` raises the roots of unity of order prime to `p` to the power
`p ^ f`, as reduction modulo the maximal ideal is injective on them. -/
theorem apply_rootOfUnity (hσ : v.IsFrobeniusPow f σ) {n : ℕ} {ζ : ℂ} (not_dvd : ¬ p ∣ n)
    (root : ζ ^ n = 1) : σ ζ = ζ ^ p ^ f :=
  v.valuation.apply_eq_pow_of_pow hσ.abs_sub_lt
    (NNReal.eq (v.isPadic_abs.apply_natCast_eq_one_iff.2 not_dvd)) (by simp [root]) (by simp [root])

end IsFrobeniusPow

/-! ### Existence of Frobenius elements -/

omit [Fact p.Prime] in
open NormedField in
/-- **Extension of isometries.** Let `K` and `L` have `p`-adic norms, with `L` complete and
algebraically closed. Let `Ω` be algebraic over `E`, and let `f` embed it densely in `K`. If
`g : E → L` induces the same norm as `f`, then `g = τ ∘ f` on `E` for an isometry `τ` from `K` to
`L`. -/
theorem _root_.AbsoluteValue.IsPadic.exists_isometry_comp_eq {E Ω K L : Type*} [Field E] [Field Ω]
    [Algebra E Ω] [Algebra.IsAlgebraic E Ω] [NormedField K] [NormedField L] [CompleteSpace L]
    [IsAlgClosed L] (hK : (toAbsoluteValue K).IsPadic p) (hL : (toAbsoluteValue L).IsPadic p)
    {f : Ω →+* K} (dense : DenseRange f) (g : E →+* L)
    (same : ∀ a, ‖f (algebraMap E Ω a)‖ = ‖g a‖) :
    ∃ τ : K →+* L, (∀ a, ‖τ a‖ = ‖a‖) ∧ ∀ a, τ (f (algebraMap E Ω a)) = g a := by
  -- Extend `g` to an isometry `χ` on `Ω`, as the norms above a given one are conjugate.
  let := g.toAlgebra
  obtain ⟨χ, norm_eq : ∀ x, ‖χ x‖ = ‖f x‖⟩ := (hK.comp f).exists_algHom_apply_eq E hL same
  -- Extend `χ` by continuity.
  let := induced Ω K f f.injective
  have inducing : IsUniformInducing f := ⟨rfl⟩
  have uniform := (AddMonoidHomClass.isometry_of_norm χ norm_eq).uniformContinuous
  let τ := IsDenseInducing.extendRingHom (f := χ.toRingHom) inducing dense uniform
  have τ_apply (x) : τ (f x) = χ x := uniformly_extend_of_ind inducing dense uniform x
  have continuous : Continuous τ :=
    (uniformContinuous_uniformly_extend inducing dense uniform).continuous
  exact ⟨τ, fun a ↦ dense.induction_on a (isClosed_eq continuous.norm continuous_norm)
    (by simp [τ_apply, norm_eq]), fun a ↦ (τ_apply _).trans (χ.commutes a)⟩

open PadicComplex NormedField in
/-- **Conjugacy of places.** Let `ι` and `ι'` embed a field in `ℂ`. If `w` along `ι` and `v` along
`ι'` induce the same absolute value, then `ι' = τ ∘ ι` for an automorphism `τ` of `ℂ` that is an
isometry from `w` to `v`. -/
theorem exists_isometry_comp_eq {w : PadicPlace p} {K : Type*} [Field K] (ι ι' : K →+* ℂ)
    (same : ∀ x, v.abs (ι' x) = w.abs (ι x)) :
    ∃ τ : ℂ ≃+* ℂ, (∀ a, v.abs (τ a) = w.abs a) ∧ ∀ x, τ (ι x) = ι' x := by
  -- Extend `ι` to the algebraic closure of `K`, which is dense in `ℂ_p`. So an isometry `ρ` of
  -- `ℂ_p` takes one embedding of `K` in `ℂ_p` to the other.
  obtain ⟨ψ, rfl⟩ := IsAlgClosed.exists_comp_eq_of_injective (AlgebraicClosure K) ι.injective
  obtain ⟨ρ, norm_ρ, ρ_apply⟩ := (isPadic p).exists_isometry_comp_eq (isPadic p)
    (denseRange_of_isAlgClosed (w.toRingHom.comp ψ)) (v.toRingHom.comp ι')
    fun x ↦ (same x).symm
  -- The image of `ρ` is closed and dense.
  have onto (a : ℂ_[p]) : a ∈ Set.range ρ :=
    (denseRange_of_isAlgClosed ρ).induction_on a
      (AddMonoidHomClass.isometry_of_norm ρ norm_ρ).isClosedEmbedding.isClosed_range
      Set.mem_range_self
  exact ⟨(w.trans (.ofBijective ρ ⟨ρ.injective, onto⟩)).trans v.symm,
    fun a ↦ by simpa [abs_apply] using! norm_ρ _, fun x ↦ v.symm_apply_eq.2 (ρ_apply x)⟩

/-- Every algebraically closed subfield of `ℂ` is dense for the absolute value of the place. -/
theorem exists_abs_sub_lt_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] (ι : K →+* ℂ) (a : ℂ)
    {r : ℝ} (pos : 0 < r) : ∃ x, v.abs (a - ι x) < r := by
  simpa [abs_apply, dist_eq_norm] using (PadicComplex.denseRange_of_isAlgClosed
    (v.toRingHom.comp ι)).exists_dist_lt (v a) pos

/-- The algebraic numbers are dense for the absolute value of the place. -/
theorem exists_isIntegral_abs_sub_lt (a : ℂ) {r : ℝ} (pos : 0 < r) :
    ∃ y, IsIntegral ℚ y ∧ v.abs (a - y) < r := by
  have := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  obtain ⟨⟨y, algebraic⟩, close⟩ :=
    v.exists_abs_sub_lt_of_isAlgClosed (algebraMap (algebraicClosure ℚ ℂ) ℂ) a pos
  exact ⟨y, algebraic, close⟩

/-- **Existence of Frobenius and inertia elements.** Let `ι` and `ι'` embed a field `L` in `ℂ` over
`K`, with `ι' x ≡ ι x ^ p ^ f` modulo the maximal ideal whenever `ι x` is integral. Then
`ι' = τ ∘ ι` for a Frobenius element `τ` of exponent `f` that fixes `K`. -/
theorem exists_isFrobeniusPow_apply_eq {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
    (ι ι' : L →ₐ[K] ℂ) {f : ℕ}
    (congruent : ∀ x, v.abs (ι x) ≤ 1 → v.abs (ι' x - ι x ^ p ^ f) < 1) :
    ∃ τ : Gal(ℂ/K), v.IsFrobeniusPow f τ.toRingEquiv ∧ ∀ x, τ (ι x) = ι' x := by
  -- The congruence extends to embeddings `ψ, φ` of the algebraic closure `Ω` of `L`.
  have ultrametric := v.isPadic_abs.isNonarchimedean
  let O := v.ring
  have := ι.toRingHom.charZero
  let Ω := AlgebraicClosure L
  obtain ⟨ψ, rfl⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := Ω) ι
  obtain ⟨φ₀, rfl⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := Ω) ι'
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(Ω/L), ∀ x, ψ x ∈ O → O.valuation (φ₀ (σ x) - ψ x ^ p ^ f) < 1 :=
    O.exists_valuation_smul_sub_pow_lt_one (AlgEquiv.isLocallyConstant_smul L)
      (fun _ _ ↦ add_pow_char_pow ..) φ₀.toRingHom ψ.toRingHom fun (x : L) mem ↦
        ring_valuation_lt_one_iff.2 (congruent x mem)
  let φ := φ₀.comp (σ.toAlgHom.restrictScalars K)
  -- They have the same unit ball, so they differ by an isometry `τ`, which is `K`-linear.
  have same : ∀ x, v.abs (φ x) = v.abs (ψ x) :=
    v.isPadic_abs.apply_map_eq (v.isPadic_abs.comp ψ.toRingHom) φ.toRingHom
      (O.map_mem_iff_of_valuation_sub_pow_lt_one (NeZero.ne _) hσ · |>.2)
  obtain ⟨τ, abs_τ, τ_apply : ∀ x, τ (ψ x) = φ x⟩ :=
    v.exists_isometry_comp_eq ψ.toRingHom φ.toRingHom same
  have linear (c : K) : τ (algebraMap K ℂ c) = algebraMap K ℂ c := by
    simpa only [AlgHom.commutes] using τ_apply (algebraMap K Ω c)
  refine ⟨.ofRingEquiv linear, fun a ha ↦ ring_valuation_lt_one_iff.2 ?_,
    fun x ↦ by simpa [φ] using! τ_apply (algebraMap L Ω x)⟩
  -- By density `a ≡ ψ x` for some `x`, and then `τ a ≡ φ x ≡ ψ x ^ p ^ f ≡ a ^ p ^ f`.
  show v.abs (τ a - a ^ p ^ f) < 1
  obtain ⟨x, close : v.abs (a - ψ x) < 1⟩ :=
    v.exists_abs_sub_lt_of_isAlgClosed ψ.toRingHom a one_pos
  have x_le : v.abs (ψ x) ≤ 1 := by simpa using ultrametric.abs_sub_le ha close.le
  have τ_close : v.abs (τ a - φ x) < 1 := by rwa [← τ_apply, ← map_sub, abs_τ]
  have φ_close : v.abs (φ x - ψ x ^ p ^ f) < 1 := ring_valuation_lt_one_iff.1 (hσ x x_le)
  have pow_close : v.abs (a ^ p ^ f - ψ x ^ p ^ f) < 1 :=
    v.valuation.map_pow_sub_pow_lt close x_le _
  simpa using ultrametric.abs_sub_lt (ultrametric.abs_add_lt τ_close φ_close) pow_close

variable {v} in
/-- Fermat's little theorem for the copy of `ℤ_p` in `ℂ`: `|a ^ p - a| < 1`. -/
theorem abs_pow_sub_lt_one {a} (padic : a ∈ v.padicInt) : v.abs (a ^ p - a) < 1 := by
  obtain ⟨c, rfl⟩ := mem_padicInt_iff.1 padic
  have mem_ker : c ^ p - c ∈ RingHom.ker PadicInt.toZMod := by simp
  rw [PadicInt.ker_toZMod, mem_maximalIdeal, PadicInt.mem_nonunits] at mem_ker
  rwa [← map_pow, ← map_sub, abs_ofPadic]

/-- Every `p`-adic place of `ℂ` has a Frobenius element: an automorphism of `ℂ` that preserves the
absolute value and induces the `p`-th power map on the residue field. -/
theorem exists_isFrobenius : ∃ φ, v.IsFrobeniusPow 1 φ := by
  -- The identity of `ℚ_p` raises residues to the power `p`; extend it.
  let ι := v.ofPadic.toRatAlgHom
  obtain ⟨φ, frobenius, -⟩ := v.exists_isFrobeniusPow_apply_eq ι ι (f := 1) fun a le_one ↦ by
    simpa [v.abs.map_sub] using! abs_pow_sub_lt_one ⟨le_one, a, rfl⟩
  exact ⟨_, frobenius⟩

end PadicPlace
