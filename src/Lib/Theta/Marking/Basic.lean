import Lib.Theta.Marking.Torus
import Lib.Theta.Identities.Riemann
import Lib.LinearAlgebra.BaseChange.ClosedSubgroup

/-!
# Markings of principally polarised tori

This file proves a reciprocity law of Shimura's type for the values of theta functions at torsion
points, for a given marking; `Lib.Theta.Marking.Existence` shows that markings exist.
Here `τ`, `τ'` are points of Siegel space of degree `g = |ι|`, their tori are `ℝ^{2g} / ℤ^{2g}` in
the coordinates of the periods, `E = -J` is the standard symplectic form, and `U_c` is the unitary
theta function with characteristic `c`. A function `f'` is conjugate to `f` along a matrix `u` over
`ℤ̂` if `σ (f x) = f' (u x)` for rational `x`, and `u` is a marking of `σ ∈ Aut ℂ` from `τ` to `τ'`
(`IsMarking`) if it is a symplectic similitude, with the cyclotomic character of `σ` as multiplier,
along which one theta function on `τ`, of a type `n E` and not zero at the origin, has a conjugate
of this type on `τ'`.

Translates of conjugate functions by torsion points are conjugate, and those of one nonzero function
span all theta functions of its type. So `θ(M x)` has a conjugate, whose periods show that `θ` has
the conjugate `κ U_η` for a half period `η` (`IsMarking.exists_isConjugateFunction_theta`). Hence
every theta function of type `M² E`, with `M` even, has a conjugate, and markings can be composed.
`Lib.Theta.Marking.PointMap` uses this to conjugate points.

Reference: Shimura, On certain reciprocity-laws for theta functions and modular forms, 1978, Thm
3.10; cf. Mumford, Tata Lectures on Theta III, 1991, §5.
-/

open Matrix ProfiniteInt Heisenberg Complex
open scoped Real

/-- The rational vectors `a / N` and `b / N` differ by an integer vector if and only if `a ≡ b`
modulo `N`. -/
theorem div_sub_div_mem_intVectors_iff {κ : Type} {N : ℕ} [NeZero N] {a b : κ → ℤ} :
    (fun i => (a i / N : ℝ)) - (fun i => (b i / N : ℝ)) ∈ intVectors κ ↔
      ((↑) ∘ b : κ → ZMod N) = (↑) ∘ a := by
  have integral_iff (a b z : ℤ) : z = (a / N - b / N : ℝ) ↔ a - b = N * z := by
    rw [← sub_div, eq_comm, div_eq_iff (NeZero.ne _), mul_comm]
    norm_cast
  simp [funext_iff, integral_iff, ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_def, Classical.skolem]

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ σ' : ℂ ≃+* ℂ} {τ τ' τ'' : SiegelSpace ι}
  {u u' : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt} {M N : ℕ} [NeZero M] [NeZero N]
  {f f' : (ι ⊕ ι → ℝ) → ℂ}

/-- The twisted translation of type `M² E` by `b / M²`. -/
local notation "T(" b ")" => torsionTranslation (M ^ 2) b (-J ι ℤ)

/-- The quadratic form `q(a, b) = a · b`. -/
local notation "q(" k ")" => k ∘ Sum.inl ⬝ᵥ k ∘ Sum.inr

/-- The characteristic `η` of level two by which a symplectic matrix `v` modulo two shifts the
characteristic of `θ`. Its entry `t` is the value of `q` at the vector that `v` maps to the row `t`
of `-J`. For `v = (A B; C D)` these are the diagonals of `A Bᵀ` and `C Dᵀ`. -/
noncomputable def thetaShift (v : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod 2)) : ThetaChar ι 2 :=
  fun t => q((v⁻¹ *ᵥ (↑) ∘ (-J ι ℤ t)))

@[simp] theorem thetaShift_one : thetaShift (ι := ι) 1 = 0 := by
  ext (t | t) <;> simp [thetaShift, J, dotProduct]

variable (σ τ τ' u) in
/-- The matrix `u` over `ℤ̂` is a marking of `σ` from `τ` to `τ'`, for the principal polarisations.
So the torus of `τ'` is the conjugate under `σ` of the torus of `τ`, and `u` is the induced map of
Tate modules. For example, an integral symplectic matrix `γ` is a marking of the identity from `τ`
to `γ • τ` (`isMarking_one_smul`). -/
abbrev IsMarking : Prop :=
  IsTorusMarking σ τ.complexStructure (-J ι ℤ) τ'.complexStructure (-J ι ℤ) u

theorem similitude_neg_J_iff {k : ProfiniteInt} :
    uᵀ * (-J ι ℤ).map (↑) * u = k • (-J ι ℤ).map (↑) ↔ uᵀ * J ι _ * u = k • J ι _ := by
  simp [Matrix.map_neg, map_intCast_J]

/-- If one nonzero theta function of a type has a conjugate, then all have. Let `σ ∈ Aut ℂ`, let `u`
multiply the symplectic form by its cyclotomic character. Let `f ≠ 0` and `f'` be theta functions of
type `N E` on the tori of `τ` and `τ'`, with `σ (f x) = f' (u x)` for rational `x`. Then every theta
function `g` of this type on `τ` has such a conjugate `g'` of this type on `τ'`. -/
theorem exists_isConjugateFunction_of_ne_zero (similitude : uᵀ * J ι _ * u = cyclotomic σ • J ι _)
    (hf : f ∈ τ.thetaSpace N) (hf' : f' ∈ τ'.thetaSpace N) (ne : f ≠ 0)
    (conj : IsConjugateFunction σ u f f') :
    ∀ g ∈ τ.thetaSpace N, ∃ g' ∈ τ'.thetaSpace N, IsConjugateFunction σ u g g' := by
  -- Expand `g` in the translates of `f` by the points `b / N`. Conjugate the coefficients, and take
  -- the translates of `f'` by points `b' / N` with `b' ≡ u b`.
  intro g hg
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (thetaSpace_le_span_torsionTranslation hf ne hg)
  choose b' image using exists_mulVecModEq (2 * N) u
  let T (b) := torsionTranslation N b (-J ι ℤ)
  have translate (b) : IsConjugateFunction σ u (T b f) (T (b' b) f') :=
    conj.torsionTranslation (similitude_neg_J_iff.2 similitude) hf' (by simp) (image b)
  refine ⟨c.sum fun b a => σ a • T (b' b) f',
    Submodule.sum_smul_mem _ _ fun b _ => torsionTranslation_mem _ hf' (by simp),
    fun d _ _ _ congr => ?_⟩
  simp [Finsupp.sum, ← translate _ d congr, T]

/-- A criterion for markings. Let `u` multiply the symplectic form by the cyclotomic character of
`σ`, and let `θ(2 x)`, a theta function of type `4 E` on `τ`, have a conjugate of this type on `τ'`.
Then `u` is a marking of `σ` from `τ` to `τ'`. The converse is
`IsMarking.exists_mem_thetaFunctions`. -/
theorem isMarking_of_isConjugateFunction (similitude : uᵀ * J ι _ * u = cyclotomic σ • J ι _)
    (hf' : f' ∈ τ'.thetaSpace (2 ^ 2)) (conj : IsConjugateFunction σ u (τ.thetaBasis 2 · 0) f') :
    IsMarking σ τ τ' u := by
  -- All members of the theta basis have conjugates, and one is not zero at the origin.
  obtain ⟨c, origin⟩ := Function.ne_iff.1 (τ.unitaryThetaVector_ne_zero even_two (2 • 0))
  have mem := τ.thetaBasis_mem_thetaFunctions even_two
  obtain ⟨g', hg', member⟩ := exists_isConjugateFunction_of_ne_zero similitude (mem 0) hf'
    (τ.thetaBasis_ne_zero 0) conj _ (mem c)
  exact ⟨similitude_neg_J_iff.2 similitude, 2 ^ 2, by decide, _, mem c, g', hg', origin, member⟩

/-- The identity matrix is a marking of the identity of `ℂ`. -/
theorem isMarking_one (τ : SiegelSpace ι) : IsMarking 1 τ τ 1 :=
  have mem := τ.thetaBasis_mem_thetaFunctions even_two 0
  isMarking_of_isConjugateFunction (by simp) mem (.refl mem)

/-- An integral symplectic matrix `γ` is a marking of the identity from `τ` to `γ • τ`. -/
theorem isMarking_one_smul (τ : SiegelSpace ι) (γ : symplecticGroup ι ℤ) :
    IsMarking 1 τ (γ • τ) (γ.1.map (↑)) := by
  simpa [SymplecticGroup.mem_iff'.1 γ.2] using (γ • τ).isMarking_one.comap
    (V := γ.1.map (↑)) (τ.isComplexTorusHom_smul γ) (isComplexTorusHom_one _) (by simp)

namespace IsMarking

variable (hu : IsMarking σ τ τ' u)
include hu

/-- A marking multiplies the standard symplectic form by the cyclotomic character. -/
theorem similitude : uᵀ * J ι _ * u = cyclotomic σ • J ι _ := similitude_neg_J_iff.1 hu.map_form

/-- A marking is an invertible matrix over `ℤ̂`. -/
theorem isUnit : IsUnit u := IsTorusMarking.isUnit hu τ.isRiemannForm_neg_J.det_ne_zero

theorem mul_inv : u * u⁻¹ = 1 := u.mul_nonsing_inv (u.isUnit_iff_isUnit_det.1 hu.isUnit)

theorem inv_mul : u⁻¹ * u = 1 := mul_eq_one_comm.1 hu.mul_inv

/-- The inverse of a marking of `σ` from `τ` to `τ'` is a marking of `σ⁻¹` from `τ'` to `τ`. -/
theorem symm : IsMarking σ⁻¹ τ' τ u⁻¹ := IsTorusMarking.symm hu hu.mul_inv

/-- **The conjugate of `θ` is a theta function with a half-integer characteristic.** Let `u` be a
marking of `σ` from `τ` to `τ'`. Let `M` be even and `G` a theta function on `τ'` whose type (Chern
class) is `M²` times the principal polarisation, with `σ (θ_τ(M x)) = G (u x)` for rational `x`.
Then `G` is a multiple of the member `U_η(M x)` of the theta basis, for a half-integer
characteristic `η` that depends only on `u` modulo two (`thetaShift`). -/
theorem exists_eq_smul_of_isConjugateFunction_theta (even : Even M) {G}
    (hG : G ∈ τ'.thetaSpace (M ^ 2)) (conj : IsConjugateFunction σ u (τ.thetaBasis M · 0) G) :
    let η := thetaShift (u.map (reduce 2))
    ∃ κ : ℂ, G = κ • (τ'.thetaBasis M · (η.raiseLevel M)) := by
  -- Let `u` map `l` to the row `t` of `-J`. Conjugates are unique, so this row multiplies `G` by
  -- the sign `(-1) ^ q(l)`, as `l` does for `θ`. It is the eigenvalue of `U_η`.
  refine exists_eq_smul_thetaBasis even hG fun t => ?_
  obtain ⟨l, image⟩ := exists_mulVecModEq_of_isUnit hu.isUnit (2 * M ^ 2) (-J ι ℤ t)
  have shift : thetaShift (u.map (reduce 2)) t = ↑q(l) := by
    have : Invertible (u.map (reduce 2)) := (hu.isUnit.map (reduce 2).mapMatrix).invertible
    rw [thetaShift, inv_mulVec_eq_vec (image.of_dvd (dvd_mul_right 2 _)).symm]
    simp [dotProduct]
  let θ := (τ.thetaBasis M · 0)
  have moved : IsConjugateFunction σ u (T(M • l) θ) (T(M • -J ι ℤ t) G) :=
    conj.torsionTranslation hu.map_form hG (by simp) (image.nsmul M)
  have scaled : IsConjugateFunction σ u (T(M • l) θ) ((-1 : ℂ) ^ q(l) • G) := by
    simpa [θ, thetaBasis_zero, torsionTranslation_nsmul τ.theta_mem_thetaFunctions,
      -nsmul_eq_mul] using conj.smul ((-1) ^ q(l))
  rw [ThetaChar.stdAddChar_raiseLevel_two even shift]
  exact (moved.symm hu.mul_inv).left_unique (scaled.symm hu.mul_inv)
    (hG.1.twistedTranslation _).continuous (hG.1.smul _).continuous

/-- **Shimura's reciprocity law for `θ`.** Let `u` be a marking of the automorphism `σ` of `ℂ` from
`τ` to `τ'`: a symplectic similitude, with the cyclotomic character as multiplier, along which one
theta function that is not zero at the origin has a conjugate of its type on `τ'`
(`IsMarking`). Then
`σ (θ_τ(x)) = κ U_η(u x)` for all rational `x` and one `κ ≠ 0`. Here `U_η` is the unitary theta
function of `τ'` with the half-integer characteristic `η` that `u` modulo two determines
(`thetaShift`). -/
theorem exists_isConjugateFunction_theta : ∃ κ ≠ (0 : ℂ), IsConjugateFunction σ u (τ.theta · 0)
    (κ • (τ'.unitaryThetaVector 2 · (thetaShift (u.map (reduce 2))))) := by
  -- A power of the given function has the type `M² E`, `M = 2 n`. So `θ(M x)` has a conjugate `G`.
  obtain ⟨n, n_ne, f, hf, f', hf', f_ne, conj⟩ := hu.exists_isConjugateFunction
  have : NeZero n := ⟨n_ne⟩
  have even := even_two_mul n
  have power {τ : SiegelSpace ι} {f} (hf : f ∈ τ.thetaSpace n) :
      f ^ (4 * n) ∈ τ.thetaSpace ((2 * n) ^ 2) := by
    convert SetLike.pow_mem_graded (4 * n) hf using 2
    ring
  have power_ne : f ^ (4 * n) ≠ 0 := Function.ne_iff.2 ⟨0, by simp [f_ne]⟩
  have mem := τ.thetaBasis_mem_thetaFunctions even 0
  obtain ⟨G, hG, scaled : IsConjugateFunction σ u (τ.thetaBasis (2 * n) · 0) G⟩ :=
    exists_isConjugateFunction_of_ne_zero hu.similitude (power hf) (power hf') power_ne
      (conj.pow _) _ mem
  have G_ne : G ≠ 0 := fun zero => τ.thetaBasis_ne_zero 0 <|
    scaled.left_unique (by simp [zero, IsConjugateFunction]) mem.1.continuous continuous_zero
  let η := thetaShift (u.map (reduce 2))
  obtain ⟨κ, rfl⟩ : ∃ κ : ℂ, G = κ • (τ'.thetaBasis (2 * n) · (η.raiseLevel (2 * n))) :=
    hu.exists_eq_smul_of_isConjugateFunction_theta even hG scaled
  -- It remains to cancel `M`. Do so for `σ⁻¹`, where the periods of `θ` let us replace `a ≡ u⁻¹ a'`
  -- modulo `2 d²` by some `b ≡ u⁻¹ a'` modulo `2 (M d)²`. Then take the value of `G` at `a' / M d`.
  refine ⟨κ, left_ne_zero_of_smul G_ne,
    .symm (σ := σ⁻¹) (fun d _ a' a image => ?_) hu.inv_mul⟩
  obtain ⟨b, close, same⟩ := image.exists_of_dvd (N' := 2 * (2 * n * d) ^ 2) ⟨(2 * n) ^ 2, by ring⟩
  calc σ⁻¹ (κ * τ'.unitaryThetaVector 2 (a' · / d) η) = τ.theta (b · / d) 0 := by
        simpa [thetaBasis_zero, thetaBasis_raiseLevel _ even.two_dvd, Pi.mul_def, mul_div_assoc',
          mul_div_mul_left, n_ne] using scaled.symm hu.mul_inv (2 * n * d) close
    _ = τ.theta (a · / d) 0 := by rw [τ.theta_intCast_div_congr same]

/-- If `u ≡ 1` modulo two, then `θ_τ` has the conjugate `κ θ_τ'` for some `κ ≠ 0`. -/
theorem exists_isConjugateFunction_theta_of_reduce_eq_one (two : u.map (reduce 2) = 1) :
    ∃ κ ≠ (0 : ℂ), IsConjugateFunction σ u (τ.theta · 0) (κ • (τ'.theta · 0)) := by
  simpa [two, unitaryThetaVector, ThetaChar.toReal_zero, unitaryTheta_zero_left] using
    hu.exists_isConjugateFunction_theta

/-- If `σ` has a marking from `τ` to `τ'` congruent to `1` modulo `2 M²`, then it carries the theta
nulls of level `M` of `τ` to a nonzero multiple of those of `τ'`. -/
theorem proportional_thetaNull (congr : u.map (reduce (2 * M ^ 2)) = 1) :
    Proportional (τ'.thetaNull M) (σ ∘ τ.thetaNull M) :=
  have ⟨κ, ne, conj⟩ := hu.exists_isConjugateFunction_theta_of_reduce_eq_one
    (map_reduce_eq_one_of_dvd (dvd_mul_right ..) congr)
  ⟨κ, ne, funext fun c => conj M (a := fun s => (c s).val) (by simp [MulVecModEq, congr])⟩

section

variable (even : Even M)
include even

/-- **The reciprocity law for the theta basis.** Let `M` be even, let `u` be a marking of `σ` from
`τ` to `τ'`, and let `U_c`, `U'_c` be the unitary theta functions of `τ`, `τ'` with characteristic
`c / M`. For one `κ ≠ 0`, the conjugate of `U_c(M x)` under `σ` is `κ` times the twisted translate
of `U'_η(M x)` by `c' / M²`, whenever `c' ≡ u c` modulo `2 M²`. Here `η` is the half-integer
characteristic that `u` modulo two determines (`thetaShift`), written with denominator `M`. -/
theorem exists_isConjugateFunction_torsionTranslation :
    letI η := (thetaShift (u.map (reduce 2))).raiseLevel M
    ∃ κ ≠ (0 : ℂ), ∀ (c : ThetaChar ι M) ⦃c'⦄, MulVecModEq (2 * M ^ 2) u (fun s => (c s).val) c' →
      IsConjugateFunction σ u (τ.thetaBasis M · c) (κ • T(c') (τ'.thetaBasis M · η)) := by
  -- The conjugate of `θ(M x)` is `κ U'_η(M x)`. Translate these by `c / M²` and by `c' / M²`.
  obtain ⟨κ, ne, law⟩ := hu.exists_isConjugateFunction_theta
  let η := (thetaShift (u.map (reduce 2))).raiseLevel M
  have conj : IsConjugateFunction σ u (τ.thetaBasis M · 0) (κ • (τ'.thetaBasis M · η)) := by
    simpa only [η, thetaBasis_zero, thetaBasis_raiseLevel _ even.two_dvd] using! law.comp_nsmul M
  refine ⟨κ, ne, fun c c' image => ?_⟩
  rw [← τ.torsionTranslation_thetaBasis_zero, ← map_smul]
  exact conj.torsionTranslation hu.map_form
    (Submodule.smul_mem _ κ (thetaBasis_mem_thetaFunctions even η)) (by simp) image

/-- **Conjugation permutes the theta basis.** Let `M` be even, and let `U_c`, `U'_c` be the unitary
theta functions of `τ`, `τ'` with characteristic `c / M`. If `u` is a marking of `σ` from `τ` to
`τ'`, there are `κ ≠ 0`, exponents `n c` and a permutation `p` such that
`σ (U_c(M x)) = κ ζ ^ (n c) U'_{p c}(M u x)` for rational `x`, where `ζ = exp(πi / M²)`. -/
theorem exists_isConjugateFunction_thetaBasis : ∃ κ ≠ (0 : ℂ),
    ∃ (n : ThetaChar ι M → ℕ) (p : ThetaChar ι M → _), p.Surjective ∧ ∀ c, IsConjugateFunction σ u
      (τ.thetaBasis M · c) ((κ * thetaRootOfUnity M ^ n c) • (τ'.thetaBasis M · (p c))) := by
  obtain ⟨κ, ne, conj⟩ := hu.exists_isConjugateFunction_torsionTranslation even
  let η := (thetaShift (u.map (reduce 2))).raiseLevel M
  choose c' image using
    fun c : ThetaChar ι M => exists_mulVecModEq (2 * M ^ 2) u fun s => (c s).val
  choose n translate using fun c => τ'.exists_torsionTranslation_thetaBasis_eq (c' c) η
  have reduced (c) : (↑) ∘ c' c = u.map (reduce M) *ᵥ c := by
    rw [← (image c).of_dvd ⟨2 * M, by ring⟩]
    exact congrArg _ (funext (by simp))
  have onto := mulVec_surjective_iff_isUnit.2 (hu.isUnit.map (reduce M).mapMatrix)
  refine ⟨κ, ne, n, (η + u.map (reduce M) *ᵥ ·), (add_left_surjective η).comp onto, fun c => ?_⟩
  -- The conjugate of `U_c` is `κ T(c') U'_η = κ ζ ^ (n c) U'_{η + c'}`, and `c' ≡ u c` modulo `M`.
  have moved : IsConjugateFunction σ u (τ.thetaBasis M · c) (κ • T(c' c) (τ'.thetaBasis M · η)) :=
    conj c (image c)
  simpa only [translate, reduced, smul_smul] using moved

/-- Along a marking, every theta function of type `M² E`, with `M` even, has a conjugate of this
type. -/
theorem exists_mem_thetaFunctions :
    ∀ f ∈ τ.thetaSpace (M ^ 2), ∃ f' ∈ τ'.thetaSpace (M ^ 2), IsConjugateFunction σ u f f' := by
  -- The members of the theta basis have conjugates, and one nonzero function suffices.
  obtain ⟨κ, -, n, p, -, conj⟩ := hu.exists_isConjugateFunction_thetaBasis even
  exact exists_isConjugateFunction_of_ne_zero hu.similitude
    (thetaBasis_mem_thetaFunctions even 0)
    (Submodule.smul_mem _ _ (thetaBasis_mem_thetaFunctions even (p 0))) (τ.thetaBasis_ne_zero 0)
    (conj 0)

/-- If `u ≡ 1` modulo `2 M²`, for an even `M`, conjugation multiplies the theta basis of level `M`
by one factor `κ ≠ 0`. -/
theorem exists_isConjugateFunction_thetaBasis_of_reduce_eq_one
    (level : u.map (reduce (2 * M ^ 2)) = 1) : ∃ κ ≠ (0 : ℂ),
      ∀ c, IsConjugateFunction σ u (τ.thetaBasis M · c) (κ • (τ'.thetaBasis M · c)) := by
  -- Here the characteristic `η` of `u` is `0`, and `u c ≡ c`.
  obtain ⟨κ, ne, conj⟩ := hu.exists_isConjugateFunction_torsionTranslation even
  have zero : (thetaShift (u.map (reduce 2))).raiseLevel M = 0 := funext <| by
    simp [map_reduce_eq_one_of_dvd (dvd_mul_right ..) level, ThetaChar.raiseLevel]
  refine ⟨κ, ne, fun c => ?_⟩
  rw [← τ'.torsionTranslation_thetaBasis_zero, ← zero]
  exact conj c (by simp [MulVecModEq, level])

end

/-- If `u` is a marking of `σ` from `τ` to `τ'` and `u'` one of `σ'` from `τ'` to `τ''`, then `u' u`
is a marking of `σ' σ` from `τ` to `τ''`. -/
theorem trans (hu' : IsMarking σ' τ' τ'' u') : IsMarking (σ' * σ) τ τ'' (u' * u) :=
  have ⟨f', hf', first⟩ :=
    hu.exists_mem_thetaFunctions even_two _ (thetaBasis_mem_thetaFunctions even_two 0)
  have ⟨_, hf'', second⟩ := hu'.exists_mem_thetaFunctions even_two f' hf'
  isMarking_of_isConjugateFunction
    (by simp [↓pullback_mul, hu'.similitude, hu.similitude, mul_smul]) hf'' (first.trans second)

end IsMarking

end SiegelSpace


