import Lib.Theta.LineBundle.Space
import Lib.NumberField.Galois.Complex
import Lib.Hermitian.Adele.ProfiniteMatrix
import Lib.LinearAlgebra.Denominator.Basic
import Lib.GeometryOfNumbers.Minkowski

/-!
# The action of `Aut ℂ` on torsion points of complex tori

This file describes by matrices how an automorphism `σ` of `ℂ` maps the torsion points of a
polarised abelian variety to those of its conjugate variety. A variety is given as a torus
`ℝ^κ / ℤ^κ` with a complex structure `j` and an integral bilinear form `E`. Theta functions of type
`E` are the sections of a line bundle with Chern class `E`, written as functions on `ℝ^κ`
(`thetaFunctions`). The semicharacter is the trivial one, which suits forms with even entries.

Let `U` be a matrix over `ℤ̂`. A function `f'` is *conjugate* to `f` along `U` if
`σ (f (a / d)) = f' (a' / d)` whenever `U a ≡ a'` modulo `2 d²` (`IsConjugateFunction`); in short,
`σ (f x) = f' (U x)` for rational `x`. We call `U` a *marking* of `σ` from `(j, E)`
to `(j', E')` (`IsTorusMarking`) if `Uᵀ E' U = χ(σ) E`, with `χ` the cyclotomic character, and for
some `n ≥ 1` some theta function `f` of type `n E` with `f 0 ≠ 0` has a conjugate of type `n E'`.
Markings pull back along homomorphisms of tori (`IsTorusMarking.comap`), descend along isogenies
(`IsTorusMarking.of_comap`), and are compatible with sums of forms (`IsTorusMarking.add`), so with
products and powers of tori (`IsTorusMarking.fromBlocks`, `IsTorusMarking.one_kronecker`): since one
function suffices, it is enough to pull back or to multiply theta functions. If the dimension is
positive, `E' = E` is nondegenerate, and a marking is `1` modulo `N`, then `σ` fixes the `N`-th
roots of unity (`IsTorusMarking.reduce_cyclotomic_eq_one`). `Lib.Theta.Marking.Basic` derives
Shimura's reciprocity law from these notions.
-/

open Matrix ProfiniteInt Heisenberg Complex
open scoped Real Kronecker

noncomputable section

variable {κ μ : Type} [Fintype κ] [Fintype μ] {N : ℕ} [NeZero N] {σ σ' : ℂ ≃+* ℂ}
  {U U' : Matrix κ κ ProfiniteInt} {V : Matrix μ μ ProfiniteInt} {φ φ' : Matrix κ μ ℤ}
  {a a' b b' : κ → ℤ} {j j' : Matrix κ κ ℝ} {E E' F F' : Matrix κ κ ℤ}
  {f f' f'' g g' : (κ → ℝ) → ℂ}

/-- The embedding of `ℤ` in `ℤ̂`. -/
local notation "e" => (Int.cast : ℤ → ProfiniteInt)

/-! ### Rational points -/

/-- The value of a theta function at the point `a / N` depends only on `a` modulo `2 N²`. -/
theorem Heisenberg.apply_div_congr (hf : f ∈ thetaFunctions j E)
    (congr : ((↑) ∘ a : _ → ZMod (2 * N ^ 2)) = (↑) ∘ b) : f (a · / N) = f (b · / N) := by
  -- It is the value at the origin of the translate of `f(N x)` by `a / N²`.
  simpa [torsionTranslation_comp_nsmul, twistedTranslation_apply, -nsmul_eq_mul] using
    congrFun (torsionTranslation_congr (comp_nsmul_mem_thetaFunctions hf N) congr) 0

/-! ### Conjugate functions -/

variable (σ U f f') in
/-- The function `f'` is conjugate to `f` under `σ`, along `U`: one has `σ (f x) = f' (U x)` for all
rational `x = a / d`, where the vector `U a` over `ℤ̂` is replaced by any integer vector congruent
to it modulo `2 d²`. For a theta function `f'` the choice does not matter (`apply_div_congr`). The
example to have in mind is a section of a symmetric line bundle on an abelian variety and its
conjugate under `σ`, both written as theta functions, with `U` the map that `σ` induces on torsion
points. -/
def IsConjugateFunction : Prop := ∀ (d : ℕ) [NeZero d] ⦃a a'⦄,
  MulVecModEq (2 * d ^ 2) U a a' → σ (f (a · / d)) = f' (a' · / d)

namespace IsConjugateFunction

/-- A theta function is conjugate to itself under `σ = 1`, along the identity matrix. -/
theorem refl [DecidableEq κ] (hf : f ∈ thetaFunctions j E) : IsConjugateFunction 1 1 f f :=
  fun _ _ _ _ congr => apply_div_congr hf (by simpa [MulVecModEq] using congr)

/-- If `f'` is conjugate to `f` along an integer matrix `A`, and `σ ∘ f` and `f'` are continuous,
then `σ (f x) = f' (A x)` for all real `x`. -/
theorem map_eq_of_continuous {A : Matrix κ κ ℤ} (hf : IsConjugateFunction σ (A.map e) f f')
    (left : Continuous fun x => σ (f x)) (right : Continuous f') (x) :
    σ (f x) = f' (A.map (↑) *ᵥ x) := by
  -- The equation holds at the rational points, which are dense.
  have closed : IsClosed {x | σ (f x) = f' (A.map (↑) *ᵥ x)} := isClosed_eq left (by fun_prop)
  refine closed.mem_of_forall_div_mem (fun d _ a => ?_) x
  simpa [map_intCast_mulVec_div] using hf d (mulVecModEq_map_intCast _ a A)

variable (hf : IsConjugateFunction σ U f f')
include hf

theorem mul (hg : IsConjugateFunction σ U g g') : IsConjugateFunction σ U (f * g) (f' * g') :=
  fun d _ _ _ congr => by simp [hf d congr, hg d congr]

theorem pow (n : ℕ) : IsConjugateFunction σ U (f ^ n) (f' ^ n) :=
  fun d _ _ _ congr => by simp [hf d congr]

theorem smul (c : ℂ) : IsConjugateFunction σ U (c • f) (σ c • f') :=
  fun d _ _ _ congr => by simp [hf d congr]

/-- If `f'` is conjugate to `f` under `σ`, then `σ (f 0) = f' 0`. -/
theorem apply_zero : σ (f 0) = f' 0 := by
  simpa [← Pi.zero_def] using hf 1 (a := 0) (a' := 0) (by simp [MulVecModEq])

/-- Two continuous functions with the same conjugate are equal, as the rational points are dense. -/
theorem left_unique (hg : IsConjugateFunction σ U g f') (left : Continuous f)
    (right : Continuous g) : f = g := by
  refine funext ((isClosed_eq left right).mem_of_forall_div_mem fun d _ a => ?_)
  obtain ⟨a', congr⟩ := exists_mulVecModEq (2 * d ^ 2) U a
  exact σ.injective ((hf d congr).trans (hg d congr).symm)

/-- Let `f'` be conjugate to `f` along `U`, and let `U φ = φ' V` for integer matrices `φ`, `φ'`.
Then `f' ∘ φ'` is conjugate to `f ∘ φ` along `V`. -/
theorem comp (comm : U * φ.map e = φ'.map e * V) :
    IsConjugateFunction σ V (f <| φ.map (↑) *ᵥ ·) (f' <| φ'.map (↑) *ᵥ ·) :=
  fun d _ _ _ congr => by
    simpa [map_intCast_mulVec_div] using
      hf d (mul_eq_mul_iff_forall_mulVecModEq.1 comm _ _ _ congr)

/-- If `f'` is conjugate to `f`, then `f'(n x)` is conjugate to `f(n x)`. -/
theorem comp_nsmul (n : ℕ) : IsConjugateFunction σ U (f <| n • ·) (f' <| n • ·) :=
  fun d _ _ _ congr => by simpa [Pi.mul_def, mul_div_assoc] using hf d (congr.nsmul n)

/-- If `f'` is conjugate to `f` under `σ` along `U`, and `f''` to `f'` under `σ'` along `U'`, then
`f''` is conjugate to `f` under `σ' σ` along `U' U`. -/
theorem trans (hf' : IsConjugateFunction σ' U' f' f'') :
    IsConjugateFunction (σ' * σ) (U' * U) f f'' := by
  intro d _ a a'' congr
  obtain ⟨a', middle⟩ := exists_mulVecModEq (2 * d ^ 2) U a
  exact (congrArg σ' (hf d middle)).trans (hf' d (middle.mul_iff.1 congr))

/-- If `f'` is conjugate to `f` under `σ` along `U`, and `U U' = 1`, then `f` is conjugate to `f'`
under `σ⁻¹` along `U'`. -/
theorem symm [DecidableEq κ] (inverse : U * U' = 1) : IsConjugateFunction σ⁻¹ U' f' f :=
  fun d _ _ _ congr =>
    σ.symm_apply_eq.2 (hf d (congr.mul_iff.1 (by simp [MulVecModEq, inverse]))).symm

variable (similitude : Uᵀ * E'.map (↑) * U = cyclotomic σ • E.map (↑))
include similitude

omit hf in
/-- Let `U` pull the form `E'` back to `E` times the cyclotomic character. Then it respects the Weil
pairings: if `ζ ^ N = 1`, and `U a ≡ a'` and `U b ≡ b'` modulo `N`, then
`σ (ζ ^ E(a, b)) = ζ ^ E'(a', b')`. -/
theorem _root_.map_zpow_dotProduct_mulVec {ζ : ℂ} (hζ : ζ ^ N = 1)
    (ha : MulVecModEq N U a a') (hb : MulVecModEq N U b b') :
    σ (ζ ^ (a ⬝ᵥ E *ᵥ b)) = ζ ^ (a' ⬝ᵥ E' *ᵥ b') := by
  -- Modulo `N`, `E'(a', b') = E'(U a, U b) = (Uᵀ E' U)(a, b) = c E(a, b)`.
  let r : ℤ → ZMod N := (↑)
  let c := reduce N (cyclotomic σ)
  have form : (U.map (reduce N))ᵀ * E'.map r * U.map (reduce N) = c • E.map r := by
    simpa [Matrix.map_mul, transpose_map, map_smul' _ _ _ (map_mul _), Function.comp_def]
      using congr(($similitude).map (reduce N))
  have pairing : r ∘ a' ⬝ᵥ E'.map r *ᵥ r ∘ b' = c * (r ∘ a ⬝ᵥ E.map r *ᵥ r ∘ b) := by
    rw [← ha, ← hb, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, form,
      smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact map_zpow_of_reduce_cyclotomic_mul_eq σ hζ
    (by simpa [r, dotProduct, mulVec] using pairing.symm)

/-- **Translates of conjugate functions are conjugate.** Let `U` pull the skew form `E'` back to `E`
times the cyclotomic character of `σ`, let the conjugate `f'` of `f` be a theta function of type
`N E'`, and let `U b ≡ b'` modulo `2 N`. Then the twisted translate
`x ↦ exp(πi E'(b', x)) f'(x + b' / N)` is conjugate to `x ↦ exp(πi E(b, x)) f(x + b / N)`. -/
theorem torsionTranslation (hf' : f' ∈ thetaFunctions j' (N • E')) (skew : E'ᵀ = -E')
    (congr : MulVecModEq (2 * N) U b b') :
    IsConjugateFunction σ U (torsionTranslation N b E f) (torsionTranslation N b' E' f') := by
  -- The value of a translate at `a / d` is a Weil pairing times a value of `f` at a point of
  -- denominator `N d`. So take `a₁ ≡ U a` and `b₁ ≡ U b` modulo `S = 2 (N d)²` for `a'` and `b'`.
  intro d _ a a' image
  let S := 2 * (N * d) ^ 2
  obtain ⟨a₁, ha, same_a⟩ := image.exists_of_dvd (N' := S) ⟨N ^ 2, by ring⟩
  obtain ⟨b₁, hb, same_b⟩ := congr.exists_of_dvd (N' := S) ⟨N * d ^ 2, by ring⟩
  let ζ := exp (π * I / d)
  have root : ζ ^ S = 1 := by
    rw [← exp_nat_mul, exp_eq_one_iff]
    exact ⟨N ^ 2 * d, by simp [S, field]⟩
  have sum : MulVecModEq S U (N • a + d • b) (N • a₁ + d • b₁) := (ha.nsmul N).add (hb.nsmul d)
  calc σ (Heisenberg.torsionTranslation N b E f (a · / d))
    _ = σ (ζ ^ (b ⬝ᵥ E *ᵥ a)) * σ (f ((N • a + d • b) · / (N * d : ℕ))) := by
      rw [torsionTranslation_apply_div, map_mul]
    _ = ζ ^ (b₁ ⬝ᵥ E' *ᵥ a₁) * f' ((N • a₁ + d • b₁) · / (N * d : ℕ)) := by
      rw [map_zpow_dotProduct_mulVec similitude root hb ha, hf (N * d) sum]
    _ = Heisenberg.torsionTranslation N b₁ E' f' (a₁ · / d) := (torsionTranslation_apply_div d).symm
    _ = Heisenberg.torsionTranslation N b' E' f' (a' · / d) := by
      rw [apply_div_congr (torsionTranslation_mem b' hf' skew) same_a,
        torsionTranslation_congr hf' same_b]

end IsConjugateFunction

/-! ### Markings -/

/-- The matrix `U` over `ℤ̂` is a marking of `σ` from the torus with complex structure `j` and form
`E` to the torus with `j'` and `E'`: it is compatible with the forms, and one theta function has a
conjugate along it. This imitates the map that `σ` induces from the Tate module of a polarised
abelian variety to that of its conjugate. If the variety is defined over the fixed field of `σ`,
that map is the Galois action. -/
structure IsTorusMarking (σ : ℂ ≃+* ℂ) (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (j' : Matrix κ κ ℝ)
    (E' : Matrix κ κ ℤ) (U : Matrix κ κ ProfiniteInt) : Prop where
  /-- `U` pulls `E'` back to `E` times the cyclotomic character of `σ`. -/
  map_form : Uᵀ * E'.map e * U = cyclotomic σ • E.map e
  /-- For some `n ≥ 1`, some theta function of type `n E` that is not zero at the origin has a
  conjugate along `U` that is a theta function of type `n E'`. -/
  exists_isConjugateFunction : ∃ n ≠ (0 : ℕ), ∃ f ∈ thetaFunctions j (n • E),
    ∃ f' ∈ thetaFunctions j' (n • E'), f 0 ≠ 0 ∧ IsConjugateFunction σ U f f'

namespace IsTorusMarking

section

variable (hU : IsTorusMarking σ j E j' E' U)
include hU

/-- If `U` is a marking for the forms `E`, `E'` and for the forms `F`, `F'` on the same two tori, it
is one for `E + F`, `E' + F'`. -/
theorem add (hU' : IsTorusMarking σ j F j' F' U) : IsTorusMarking σ j (E + F) j' (E' + F') U := by
  -- Multiply powers of the two theta functions.
  obtain ⟨form, n, n_ne, f, hf, f', hf', f_ne, conj⟩ := hU
  obtain ⟨form', m, m_ne, g, hg, g', hg', g_ne, conj'⟩ := hU'
  have mem {j : Matrix κ κ ℝ} {E F f g} (hf : f ∈ thetaFunctions j (n • E))
      (hg : g ∈ thetaFunctions j (m • F)) :
      f ^ m * g ^ n ∈ thetaFunctions j ((n * m) • (E + F)) := by
    let A := thetaFunctions j
    simpa only [smul_add, smul_smul, mul_comm m] using SetLike.mul_mem_graded (A := A)
      (SetLike.pow_mem_graded (A := A) m hf) (SetLike.pow_mem_graded (A := A) n hg)
  exact ⟨by simp [Matrix.map_add, Matrix.mul_add, Matrix.add_mul, form, form'], n * m,
    by positivity, _, mem hf hg, _, mem hf' hg', by simp [*], (conj.pow m).mul (conj'.pow n)⟩

/-- **Markings pull back.** Let `U` be a marking of `σ` for the forms `E`, `E'`, and let
`U φ = φ' V` for homomorphisms of complex tori `φ` and `φ'`. Then `V` is a marking of `σ` between
their sources, for the forms `φᵀ E φ` and `φ'ᵀ E' φ'`. -/
theorem comap {i i'} (hφ : IsComplexTorusHom i j φ) (hφ' : IsComplexTorusHom i' j' φ')
    (comm : U * φ.map e = φ'.map e * V) : IsTorusMarking σ i (φᵀ * E * φ) i' (φ'ᵀ * E' * φ') V := by
  obtain ⟨form, n, n_ne, f, hf, f', hf', f_ne, conj⟩ := hU
  refine ⟨?_, n, n_ne, _, comp_mem_thetaFunctions_nsmul hφ hf, _,
    comp_mem_thetaFunctions_nsmul hφ' hf', by simpa, conj.comp comm⟩
  -- Pull `E'` back along `φ' V = U φ`.
  simp only [map_mul_intCast, transpose_map]
  rw [← pullback_mul, ← comm, pullback_mul, form, Matrix.mul_smul, Matrix.smul_mul]

/-- A marking stays a marking when the coordinates of both tori are renamed by a bijection `s`. -/
protected theorem submatrix (s : μ ≃ κ) : IsTorusMarking σ (j.submatrix s s) (E.submatrix s s)
    (j'.submatrix s s) (E'.submatrix s s) (U.submatrix s s) := by
  -- Pull back along the permutation matrix `p` of `s`.
  classical
  let p : Matrix κ μ ℤ := submatrix 1 id s
  have form (E : Matrix κ κ ℤ) : E.submatrix s s = pᵀ * E * p :=
    Matrix.ext (by simp [p, Matrix.mul_apply, Matrix.one_apply])
  have comm {R : Type} [CommRing R] (A : Matrix κ κ R) :
      A * p.map (Int.cast : ℤ → R) = p.map (Int.cast : ℤ → R) * A.submatrix s s :=
    Matrix.ext (by simp [p, Matrix.mul_apply, Matrix.one_apply, s.surjective.forall])
  rw [form E, form E']
  exact hU.comap (comm j) (comm j') (comm U)

/-- If `U` and `V` are markings of `σ`, their block diagonal matrix is a marking of `σ` between the
products of the tori. -/
protected theorem fromBlocks [DecidableEq κ] [DecidableEq μ] {i i' F F'}
    (hV : IsTorusMarking σ i F i' F' V) : IsTorusMarking σ (fromBlocks j 0 0 i)
      (fromBlocks E 0 0 F) (fromBlocks j' 0 0 i') (fromBlocks E' 0 0 F') (fromBlocks U 0 0 V) := by
  -- The form is the sum of the pull-backs along the two projections `p` and `q`.
  let p : Matrix κ (κ ⊕ μ) ℤ := fromCols 1 0
  let q : Matrix μ (κ ⊕ μ) ℤ := fromCols 0 1
  have form (E : Matrix κ κ ℤ) (F : Matrix μ μ ℤ) :
      fromBlocks E 0 0 F = pᵀ * E * p + qᵀ * F * q :=
    Matrix.ext (by simp [p, q, Matrix.mul_apply, Matrix.one_apply])
  rw [form E, form E']
  refine (hU.comap ?_ ?_ ?_).add (hV.comap ?_ ?_ ?_) <;>
    simp [p, q, IsComplexTorusHom, fromCols_map, fromCols_mul_fromBlocks]

/-- A marking of `σ` from `(j, E)` to `(j', E')` is also a marking of `σ` followed by complex
conjugation, from `(j, E)` to the complex conjugate torus `(-j', -E')`. -/
theorem conj_left : IsTorusMarking (starRingAut * σ) j E (-j') (-E') U := by
  obtain ⟨form, n, n_ne, f, hf, f', hf', f_ne, conj⟩ := hU
  exact ⟨by simp [Matrix.map_neg, cyclotomic_starRingAut, form], n, n_ne, f, hf, star f',
    by simpa using star_mem_thetaFunctions hf', f_ne,
    fun d _ _ _ congr => congrArg star (conj d congr)⟩

/-- The inverse of a marking of `σ` is a marking of `σ⁻¹`. -/
theorem symm [DecidableEq κ] (inverse : U * U' = 1) : IsTorusMarking σ⁻¹ j' E' j E U' := by
  obtain ⟨form, n, n_ne, f, hf, f', hf', f_ne, conj⟩ := hU
  refine ⟨?_, n, n_ne, f', hf', f, hf, by simpa [← conj.apply_zero], conj.symm inverse⟩
  -- Pull `E'` back along `U U' = 1`.
  have back : E'.map e = cyclotomic σ • (U'ᵀ * E.map e * U') := by
    simpa [inverse, form] using pullback_mul (E'.map e) U U'
  simp [back, smul_smul, ← map_mul]

end

/-- Let `c` be complex conjugation. A marking of `c σ c` from `(j, E)` to `(j', E')` is a marking of
`σ` between the complex conjugate tori `(-j, -E)` and `(-j', -E')`. -/
theorem neg_of_conj (hU : IsTorusMarking (starRingAut * σ * starRingAut) j E j' E' U) :
    IsTorusMarking σ (-j) (-E) (-j') (-E') U := by
  obtain ⟨form, n, n_ne, f, hf, f', hf', f_ne, conj⟩ := hU
  exact ⟨by simpa [Matrix.map_neg, cyclotomic_starRingAut] using form, n, n_ne,
    star f, by simpa using star_mem_thetaFunctions hf,
    star f', by simpa using star_mem_thetaFunctions hf', by simpa,
    fun d _ _ _ congr => by simpa using congrArg star (conj d congr)⟩

/-- If `U` is a marking for each pair of forms `E r`, `E' r`, it is one for their finite sums. -/
theorem sum {α : Type} (s : Finset α) {E E' : α → _}
    (hU : ∀ r, IsTorusMarking σ j (E r) j' (E' r) U) :
    IsTorusMarking σ j (∑ r ∈ s, E r) j' (∑ r ∈ s, E' r) U :=
  have zero : IsTorusMarking σ j 0 j' 0 U :=
    ⟨by simp, 1, one_ne_zero, 1, by simpa using SetLike.one_mem_graded (thetaFunctions j), 1,
      by simpa using SetLike.one_mem_graded (thetaFunctions j'), one_ne_zero,
      fun _ _ _ _ _ => map_one σ⟩
  s.sum_hom_rel (r := (IsTorusMarking σ j · j' · U)) zero fun r _ _ => (hU r).add

/-- If `U` is a marking of `σ`, the block diagonal matrix `1 ⊗ U` is a marking of `σ` between the
`I`-th powers of the tori. -/
protected theorem one_kronecker (hU : IsTorusMarking σ j E j' E' U) (I : Type) [Fintype I]
    [DecidableEq I] :
    IsTorusMarking (κ := I × κ) σ (1 ⊗ₖ j) (1 ⊗ₖ E) (1 ⊗ₖ j') (1 ⊗ₖ E') (1 ⊗ₖ U) := by
  -- The form is the sum of the pull-backs along the projections `p r` to the factors.
  classical
  let p (r : I) : Matrix κ (I × κ) ℤ := submatrix 1 (r, ·) id
  have form (E : Matrix κ κ ℤ) : 1 ⊗ₖ E = ∑ r, (p r)ᵀ * E * p r :=
    Matrix.ext (by simp [p, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, ite_and, eq_comm])
  have comm {R : Type} [CommRing R] (A : Matrix κ κ R) (r) :
      A * (p r).map (Int.cast : ℤ → R) = (p r).map (Int.cast : ℤ → R) * (1 : Matrix I I R) ⊗ₖ A :=
    Matrix.ext (by simp [p, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_and])
  rw [form E, form E']
  exact sum _ fun r => hU.comap (comm j r) (comm j' r) (comm U r)

variable (N) in
/-- For `N ≥ 1`, a matrix is a marking for the forms `N E`, `N E'` if and only if it is one for `E`,
`E'`. -/
theorem nsmul_iff : IsTorusMarking σ j (N • E) j' (N • E') U ↔ IsTorusMarking σ j E j' E' U := by
  constructor
  · rintro ⟨form, n, n_ne, pair⟩
    -- Cancel `N` in the forms; functions of type `n (N E)` have type `(n N) E`.
    have multiple : (N : ℤ) • (Uᵀ * E'.map e * U) = (N : ℤ) • cyclotomic σ • E.map e := by
      simpa [Matrix.map_smul e N (by simp), smul_comm N, -nsmul_eq_mul] using form
    exact ⟨smul_right_injective _ (NeZero.ne (N : ℤ)) multiple, n * N, by simp [n_ne, NeZero.ne],
      by simpa only [mul_smul] using pair⟩
  · -- `N E` is a sum of `N` copies of `E`.
    intro hU
    simpa [-nsmul_eq_mul] using sum (.range N) fun _ => hU

variable [DecidableEq κ]

/-- A marking from `(j, E)` to `(j', E)`, with the same nondegenerate form `E` on both sides, is
invertible over `ℤ̂`. -/
theorem isUnit (hU : IsTorusMarking σ j E j' E U) (det_ne : E.det ≠ 0) : IsUnit U := by
  -- The square of the determinant is a power of the cyclotomic character.
  have square : U.det * U.det = cyclotomic σ ^ Fintype.card κ := smul_right_injective _ det_ne <| by
    simpa [← Int.cast_det, mul_comm, mul_left_comm] using congrArg det hU.map_form
  exact (isUnit_iff_isUnit_det U).2
    (isUnit_of_mul_isUnit_left (square ▸ (isUnit_cyclotomic σ).pow _))

/-- Let `U` be a marking of `σ` (`IsTorusMarking`) between tori of positive dimension that carry the
same nondegenerate form `E`. **If `U` is `1` modulo `N`, then `σ` fixes the `N`-th roots of unity**:
its cyclotomic character is `1` modulo `N`. Classically, the values of
the Weil pairing lie in the field of the `N`-torsion points. -/
theorem reduce_cyclotomic_eq_one [Nonempty κ] (hU : IsTorusMarking σ j E j' E U)
    (det_ne : E.det ≠ 0) (level : U.map (reduce N) = 1) : reduce N (cyclotomic σ) = 1 := by
  -- Write `E = d F`, where the entries of `F` are coprime. Then `U` multiplies `F` by `χ(σ)`.
  have ne : E ≠ 0 := fun zero ↦ det_ne (by simp [zero])
  obtain ⟨d, d_ne, F, c, rfl, coprime⟩ : ∃ d ≠ (0 : ℤ), ∃ (F : Matrix κ κ ℤ) (c : κ × κ → ℤ),
      E = d • F ∧ ∑ p : κ × κ, F p.1 p.2 * c p = 1 :=
    have ⟨d, d_ne, F, c, eq, coprime⟩ :=
      Int.exists_eq_smul_dotProduct_eq_one (Function.uncurry_injective.ne ne)
    ⟨d, d_ne, F.curry, c, congrArg Function.curry eq, coprime⟩
  have form : Uᵀ * F.map e * U = cyclotomic σ • F.map e := smul_right_injective _ d_ne <| by
    simpa [Matrix.map_smul e d (by simp), smul_comm d, -zsmul_eq_mul] using hU.map_form
  -- Modulo `N` this says that `χ(σ)` fixes each entry of `F`, and `1` is a combination of these.
  have reduced : (cyclotomic σ • F.map e).map (reduce N) = (F.map e).map (reduce N) := by
    simp [← form, Matrix.map_mul, transpose_map, level]
  have one : ∑ p : κ × κ, (F p.1 p.2 * c p : ZMod N) = 1 :=
    mod_cast congrArg (Int.cast : ℤ → ZMod N) coprime
  simpa [mul_assoc, ← Finset.mul_sum, one] using congr(∑ p : κ × κ, $reduced p.1 p.2 * c p)

/-- **Markings descend along isogenies.** Let `U ψ = ψ' V` for isogenies `ψ` and `ψ'`. If `V` is a
marking of `σ` between their sources, for the forms `ψᵀ E ψ` and `ψ'ᵀ F ψ'`, then `U` is a marking
of `σ` between their targets, for `E` and `F`. -/
theorem of_comap {i i' ψ ψ' V} (hV : IsTorusMarking σ i (ψᵀ * E * ψ) i' (ψ'ᵀ * F * ψ') V)
    (hψ : IsComplexTorusHom i j ψ) (hψ' : IsComplexTorusHom i' j' ψ') (ne : ψ.det ≠ 0)
    (ne' : ψ'.det ≠ 0) (comm : U * ψ.map e = ψ'.map e * V) : IsTorusMarking σ j E j' F U := by
  -- Pull back along `d ψ⁻¹` and `d ψ'⁻¹`, where `d = det ψ det ψ'`. This gives `d² E` and `d² F`.
  have scaled (A B : Matrix κ κ ℤ) :
      (A.det • B.adjugate).map e = (A.map e).det • (B.map e).adjugate := by
    rw [map_smul' _ _ _ Int.cast_mul, Int.cast_det, map_intCast_adjugate]
  -- Multiply `U ψ = ψ' V` by both adjugates; `adj ψ' ψ' = det ψ'` and `ψ adj ψ = det ψ` over `ℤ̂`.
  have back : V * (ψ'.det • ψ.adjugate).map e = (ψ.det • ψ'.adjugate).map e * U := calc
    _ = (ψ'.map e).adjugate * (ψ'.map e * V) * (ψ.map e).adjugate := by
      simp [↓scaled, ← mul_assoc, adjugate_mul]
    _ = (ψ'.map e).adjugate * (U * ψ.map e) * (ψ.map e).adjugate := by rw [comm]
    _ = _ := by simp [↓scaled, mul_assoc, mul_adjugate]
  let d := (ψ'.det * ψ.det).natAbs
  have multiple : IsTorusMarking σ j (d ^ 2 • E) j' (d ^ 2 • F) U := by
    simpa only [pullback_smul_adjugate_pullback, mul_comm ψ.det] using
      hV.comap ((hψ.adjugate ne).smul _) ((hψ'.adjugate ne').smul _) back
  have : NeZero d := ⟨by simp [d, ne, ne']⟩
  exact (nsmul_iff _).1 multiple

end IsTorusMarking

end
