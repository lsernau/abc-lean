import Lib.Theta.LineBundle.Point
import Lib.Theta.Marking.Existence

/-!
# Conjugation of division points on the theta line bundle

This file describes how an automorphism `σ` of `ℂ` acts on multiples and division points on the
affine cone over an abelian variety, embedded by theta functions of level four. For a period matrix
`τ`, a pair `(x, a)` stands for `exp a` times the theta values at `x ∈ ℝ^{2g}`; its multiple by `r`
is `(r x, r² a)`. The *periods* `c = (z, 2 π i m)`, with `z` and `m` integral, act by translations
that fix these values. A *division point* `(c P) / r` of a tuple `P` of pairs is its translate by
`c`, multiplied by `1 / r`. Say that `σ` *carries* `P` (over `τ`) to `P'` (over `τ'`) if it maps the
coordinates of `P` to a nonzero multiple of those of `P'`. The matrix `u` over `ℤ̂` is a *marking*
(`IsMarking`), the action of `σ` on torsion points. It is assumed that `u ≡ 1` modulo `32`; then `σ`
maps the theta values of level four at torsion points `x` to a constant `κ` times those at `u x`.

If `σ` carries `P` to `P'`, it respects the values at these points of conjugate theta functions of
all types `16 n E` (`exists_map_homogeneous_eq_pow_mul`). The coordinates of `r P` and of its
translates by `r`-torsion points are such values (`isConjugateBundlePoint_divisionPoint`). So `σ`
carries `P / r` to a division point of `P'`, as in Kummer theory
(`exists_isConjugateBundlePoint_divisionPoint`), and for `σ = 1` the division points are seen to be
few (`DivisionClass.surjective_residues`). `New.Shimura.GaloisOrbit.UniformizedModel.Division`
builds level structures from this.

Reference: Shimura, On certain reciprocity-laws for theta functions and modular forms, 1978,
Thm 3.10; cf. Mumford, Tata Lectures on Theta III, 1991, §§4–5.
-/

open Matrix ProfiniteInt Complex Heisenberg
open scoped Real

noncomputable section

namespace SiegelSpace

variable {ι O : Type} [Fintype ι] {τ τ' : SiegelSpace ι} {σ : ℂ ≃+* ℂ}
  {u : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt} {r : ℕ} {P P' Q : O → BundlePoint ι}

local notation "X" => bundleCoord τ
local notation "X'" => bundleCoord τ'

/-- The Galois action on the torsion points `c / r` of the cone. A period `c o = (z, m)`, a lattice
vector with an integer, goes to the least nonnegative residues of `(g z, χ m)` modulo `N`. In use
`N = 2 r²`, the matrix `g` is the reduction of the action `u` of `σ` on torsion points of the torus,
and `χ` is the reduction of the cyclotomic character of `σ`. -/
def conjugatePeriod {N : ℕ} (g : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod N)) (χ : ZMod N)
    (c : O → BundlePeriod ι) (o : O) : BundlePeriod ι :=
  ⟨ZMod.cast ∘ (g *ᵥ (↑) ∘ (c o).vector), (χ * (c o).central).cast⟩

variable [DecidableEq ι]

/-- The type `16 E` of the theta basis of level four. -/
local notation "F" => (4 ^ 2 • -J ι ℤ)

/-- The coordinates of a division point `(c P) / r` are, up to roots of unity, homogeneous functions
of degree `r²` of the point `P / r²` of the cone. Let `P / r²` have the entry `(x, a)` and `c` the
entry `(z, m)` at the index `o`. Then the coordinate `i` is `exp (2 π i m / r²) exp (a) ^ r² f(x)`,
where `f` is the translate (`torsionTranslation`) by `z / r²` of `U_i(r ·)`, for the theta basis `U`
of level four. -/
theorem bundleCoord_divisionPoint [NeZero r] (c : O → BundlePeriod ι) (o i) :
    letI p := multiple (r ^ 2 : ℕ)⁻¹ P o
    letI f := torsionTranslation (r ^ 2) (c o).vector F fun x => τ.thetaBasis 4 (r • x) i
    X (divisionPoint r c P) (o, i) =
      exp (2 * π * I / (r ^ 2 : ℕ)) ^ (c o).central * (exp p.central ^ r ^ 2 * f p.vector) := by
  -- The point is the translate of `r (P / r²)` by `c / r`.
  have point : divisionPoint r c P =
      multiple (r : ℝ)⁻¹ (period c) * multiple r (multiple (r ^ 2 : ℕ)⁻¹ P) := by
    simp [sq (r : ℝ), NeZero.ne]
  have torsion : multiple (r : ℝ)⁻¹ (period c) o =
      ⟨((c o).vector · / r), (c o).central * (2 * π * I / (r ^ 2 : ℕ))⟩ := by
    ext <;> simp [multiple, period, field]
  rw [point, bundleCoord_mul, exp_central_multiple, vector_multiple, torsion, exp_int_mul,
    torsionTranslation_comp_nsmul (τ.thetaBasis 4 · i)]

namespace IsMarking

variable (hu : IsMarking σ τ τ' u) (level : u.map (reduce (2 * 4 ^ 2)) = 1)
include hu level

section

variable (carries : IsConjugateBundlePoint σ τ τ' P P')
include carries

/-- Let `σ` map the coordinates of `P` to a nonzero multiple of those of `P'`. If `P o = (x, a)` and
`P' o = (x', a')` are the members at an index `o`, then the point `x'` of the torus of `τ'` is a
conjugate of the point `x` of the torus of `τ` along the marking `u`. -/
theorem isConjugatePoint_vector (o) : IsConjugatePoint σ τ τ' u (P o).vector (P' o).vector :=
  (hu.isConjugatePoint_iff_proportional dvd_rfl level).2 (carries.thetaBasis o).symm

/-- **Conjugation of homogeneous functions on the cone.** A theta function `f` of type `n F`, where
`F = 16 E`, gives the function `exp (a) ^ n f(x)` of degree `n` of the point `(x, a)` of the cone.
Let `σ` carry `P` to `P'`. There are `κ, α ≠ 0` such that the theta basis `U_i` of `τ` has the
conjugates `κ U'_i`, and the following holds. If `f` has the conjugate `κ f'`, then `σ` maps the
values at `P` of the function of `f` to `κ α ^ n` times the values at `P'` of that of `f'`. -/
theorem exists_map_homogeneous_eq_pow_mul : ∃ κ ≠ (0 : ℂ), ∃ α ≠ (0 : ℂ),
    (∀ i, IsConjugateFunction σ u (τ.thetaBasis 4 · i) (κ • (τ'.thetaBasis 4 · i))) ∧
    ∀ n : ℕ, ∀ f ∈ thetaFunctions τ.complexStructure (n • F),
      ∀ f' ∈ thetaFunctions τ'.complexStructure (n • F), IsConjugateFunction σ u f (κ • f') → ∀ o,
        σ (exp (P o).central ^ n * f (P o).vector) =
          κ * α ^ n * (exp (P' o).central ^ n * f' (P' o).vector) := by
  -- Write the factor between the coordinates of `P` and `P'` as `κ α`.
  obtain ⟨κ, κ_ne, conj⟩ :=
    hu.exists_isConjugateFunction_thetaBasis_of_reduce_eq_one (by decide) level
  obtain ⟨μ, μ_ne, eq⟩ := carries.symm
  obtain ⟨α, rfl⟩ := mul_left_surjective₀ κ_ne μ
  refine ⟨κ, κ_ne, α, right_ne_zero_of_mul μ_ne, conj, fun n f hf f' hf' pair o => ?_⟩
  -- Divide out the scales `e`, `e'`: between the theta values at the points of the tori the factor
  -- is `α e' / σ e`.
  set e := exp (P o).central
  set e' := exp (P' o).central
  have scale_ne : σ e ≠ 0 := by simp [e]
  have coords (j) : σ (τ.thetaBasis 4 (P o).vector j) =
      α * e' / σ e * (κ * τ'.thetaBasis 4 (P' o).vector j) := by
    have row : σ (e * τ.thetaBasis 4 (P o).vector j) =
        κ * α * (e' * τ'.thetaBasis 4 (P' o).vector j) := congrFun eq (o, j)
    simpa [field, mul_comm, mul_left_comm] using row
  have ample : IsAmpleFamily _ _ (κ • τ'.thetaBasis 4 ·) :=
    τ'.isAmpleFamily_thetaBasis_four.mul_comp (fun _ => κ_ne) Function.surjective_id
  have value : σ (f (P o).vector) = (α * e' / σ e) ^ n * (κ * f' (P' o).vector) :=
    (hu.isConjugatePoint_vector level carries o).map_eq_pow_mul τ.isAmpleFamily_thetaBasis_four
      ample conj (funext coords) hf (Submodule.smul_mem _ κ hf') pair
  rw [map_mul, map_pow, value, div_pow, mul_pow]
  field

/-- **Conjugation of multiples.** If `σ` carries `P` to `P'`, there are `κ, α ≠ 0` such that it maps
the coordinates of `r P` to `κ α ^ r²` times those of `r P'`, for all integers `r ≥ 0`. -/
theorem exists_map_bundleCoord_multiple : ∃ κ ≠ (0 : ℂ), ∃ α ≠ (0 : ℂ), ∀ r : ℕ,
    σ ∘ X (multiple r P) = (κ * α ^ r ^ 2) • X' (multiple r P') := by
  -- The coordinates of `r P` are the functions of the `U_i(r ·)`, which have the type `16 r² E`.
  obtain ⟨κ, κ_ne, α, α_ne, conj, law⟩ := hu.exists_map_homogeneous_eq_pow_mul level carries
  refine ⟨κ, κ_ne, α, α_ne, fun r => funext fun (o, i) => ?_⟩
  have basis (τ : SiegelSpace ι) :=
    comp_nsmul_mem_thetaFunctions (τ.isAmpleFamily_thetaBasis_four.mem i) r
  simpa only [← exp_central_multiple, ← vector_multiple] using!
    law _ _ (basis τ) _ (basis τ') ((conj i).comp_nsmul r) o

/-- If `σ` carries `P` to `P'`, it carries `r P` to `r P'` for every integer `r ≥ 0`. -/
theorem isConjugateBundlePoint_multiple (r : ℕ) :
    IsConjugateBundlePoint σ τ τ' (multiple r P) (multiple r P') :=
  have ⟨κ, _, α, _, law⟩ := hu.exists_map_bundleCoord_multiple level carries
  .symm ⟨κ * α ^ r ^ 2, by positivity, law r⟩

end

variable (Q) in
/-- The automorphism `σ` carries every tuple `Q` of points of the cone for `τ` to some tuple of
points of the cone for `τ'`. -/
theorem exists_isConjugateBundlePoint : ∃ Q', IsConjugateBundlePoint σ τ τ' Q Q' := by
  -- Take conjugates `x'` on the torus. Then `σ` takes row `o` of the coordinates of `Q` to some
  -- `b o` times the theta values at `x' o`.
  choose x' torus using fun o => hu.exists_isConjugatePoint (Q o).vector
  have row (o) : Proportional (τ'.thetaBasis 4 (x' o)) (σ ∘ (X Q ⟨o, ·⟩)) :=
    ((hu.isConjugatePoint_iff_proportional dvd_rfl level).1 (torus o)).trans
      ((τ.proportional_bundleCoord Q o).map σ)
  choose b ne eq using row
  let Q' : O → BundlePoint ι := fun o => ⟨x' o, log (b o)⟩
  have coord (o i) : τ'.bundleCoord Q' (o, i) = σ (X Q (o, i)) := by
    rw [bundleCoord, exp_log (ne o)]
    exact congrFun (eq o).symm i
  exact ⟨Q', 1, one_ne_zero, funext fun (o, i) => by simp [coord]⟩

variable [NeZero r]

/-- **Conjugation of division points.** If `σ` carries `P / r²` to `P' / r²`, it carries the
division point `(c P) / r` to `(c' P') / r`, where `c'` is the image of the periods `c` modulo
`2 r²` (`conjugatePeriod`). -/
theorem isConjugateBundlePoint_divisionPoint (carries :
    IsConjugateBundlePoint σ τ τ' (multiple (r ^ 2 : ℕ)⁻¹ P) (multiple (r ^ 2 : ℕ)⁻¹ P')) (c) :
    IsConjugateBundlePoint σ τ τ' (divisionPoint r c P) (divisionPoint r
      (conjugatePeriod (u.map (reduce (2 * r ^ 2))) (reduce _ (cyclotomic σ)) c) P') := by
  -- Each coordinate is a root of unity times a function of degree `r²` of the point `P / r²`.
  set c' := conjugatePeriod (u.map (reduce (2 * r ^ 2))) (reduce _ (cyclotomic σ)) c
  obtain ⟨κ, _, α, _, conj, law⟩ := hu.exists_map_homogeneous_eq_pow_mul level carries
  refine .symm ⟨κ * α ^ r ^ 2, by positivity, funext fun (o, i) => ?_⟩
  -- These functions are translates of the `U_i(r ·)`, and are conjugate up to `κ`.
  let T (τ : SiegelSpace ι) (z) := torsionTranslation (r ^ 2) z F fun x => τ.thetaBasis 4 (r • x) i
  have skew : Fᵀ = -F := by simp [-nsmul_eq_mul]
  have basis (τ : SiegelSpace ι) :=
    comp_nsmul_mem_thetaFunctions (τ.isAmpleFamily_thetaBasis_four.mem i) r
  have mem (τ z) : T τ z ∈ thetaFunctions τ.complexStructure (r ^ 2 • F) :=
    torsionTranslation_mem z (basis τ) skew
  have translates : IsConjugateFunction σ u (T τ (c o).vector) (κ • T τ' (c' o).vector) := by
    rw [← map_smul]
    exact ((conj i).comp_nsmul r).torsionTranslation ((IsTorusMarking.nsmul_iff _).2 hu).map_form
      (Submodule.smul_mem _ κ (basis τ')) skew
      (by simp [c', conjugatePeriod, MulVecModEq, Function.comp_def])
  let value (τ z) (P : O → BundlePoint ι) :=
    exp (multiple (r ^ 2 : ℕ)⁻¹ P o).central ^ r ^ 2 * T τ z (multiple (r ^ 2 : ℕ)⁻¹ P o).vector
  have scaled : σ (value τ (c o).vector P) = κ * α ^ r ^ 2 * value τ' (c' o).vector P' :=
    law _ _ (mem ..) _ (mem ..) translates o
  -- On the root of unity `ζ` the automorphism acts through the cyclotomic character.
  let ζ := exp (2 * π * I / (r ^ 2 : ℕ))
  have order : ζ ^ (2 * r ^ 2) = 1 :=
    ((isPrimitiveRoot_exp _ (NeZero.ne _)).pow_eq_one_iff_dvd _).2 (dvd_mul_left ..)
  have power : σ (ζ ^ (c o).central) = ζ ^ (c' o).central :=
    map_zpow_of_reduce_cyclotomic_mul_eq σ order (by simp [c', conjugatePeriod])
  calc σ (X (divisionPoint r c P) (o, i))
    _ = κ * α ^ r ^ 2 * (ζ ^ (c' o).central * value τ' (c' o).vector P') := by
        rw [bundleCoord_divisionPoint, map_mul, power, scaled, mul_left_comm]
    _ = κ * α ^ r ^ 2 * X' (divisionPoint r c' P') (o, i) := by rw [bundleCoord_divisionPoint]

variable (r) in
/-- Let `P` and `P'` be tuples of points of the cones for `τ` and `τ'`, and let `σ` carry `P` to
`P'`, that is map its coordinates to a multiple of those of `P'`. Then `σ` carries `P / r` to a
division point of `P'`: the translate of `P'` by some periods `k`, multiplied by `1 / r`. Only the
class of `k` matters (`DivisionClass`). -/
theorem exists_isConjugateBundlePoint_divisionPoint (carries : IsConjugateBundlePoint σ τ τ' P P') :
    ∃ k : DivisionClass ι O r,
      IsConjugateBundlePoint σ τ τ' (multiple (r : ℝ)⁻¹ P) (k.divide P') := by
  -- For a conjugate `Q'` of `P / r` the points `P'` and `r Q'` agree in projective space. So they
  -- differ by periods `c` and a scale. Divide by `r`.
  obtain ⟨Q', image⟩ := hu.exists_isConjugateBundlePoint (multiple (r : ℝ)⁻¹ P) level
  have top : Proportional (X' P') (X' (multiple r Q')) := carries.symm.trans
    (by simpa [NeZero.ne] using hu.isConjugateBundlePoint_multiple level image r)
  obtain ⟨a, c, eq⟩ := proportional_bundleCoord_iff.1 top
  have scaled : Proportional (X' (divisionPoint r c P')) (X' Q') :=
    proportional_bundleCoord_iff.2 ⟨(r : ℝ)⁻¹ ^ 2 * a, 1,
      by simpa [NeZero.ne, mul_assoc] using congrArg (multiple (r : ℝ)⁻¹) eq⟩
  exact ⟨⟦c⟧, image.trans ((τ'.proportional_divisionPoint_out r c P').trans scaled).symm⟩

/-- Let `σ` carry each division point `(c P) / r²` of `P` to the division point `(c P') / r²` with
the same periods `c`. Then, for all natural numbers `t`, it carries each `r`-division point of the
multiple `t P` to the `r`-division point of `t P'` with the same periods. -/
theorem isConjugateBundlePoint_divisionPoint_multiple (keeps : ∀ c,
    IsConjugateBundlePoint σ τ τ' (divisionPoint (r ^ 2) c P) (divisionPoint (r ^ 2) c P'))
    (t : ℕ) (c) : IsConjugateBundlePoint σ τ τ'
      (divisionPoint r c (multiple t P)) (divisionPoint r c (multiple t P')) := by
  -- As `σ` carries `(t P) / r²` to `(t P') / r²`, it carries `(c (t P)) / r` to `(c' (t P')) / r`.
  let c' := conjugatePeriod (u.map (reduce (2 * r ^ 2))) (reduce _ (cyclotomic σ)) c
  have law (t : ℕ) : IsConjugateBundlePoint σ τ τ'
      (divisionPoint r c (multiple t P)) (divisionPoint r c' (multiple t P')) :=
    hu.isConjugateBundlePoint_divisionPoint level
      (by simpa [mul_comm] using hu.isConjugateBundlePoint_multiple level (keeps 1) t) c
  -- The case `t = 1` shows that `c'` and `c` give the same division points.
  have one : IsConjugateBundlePoint σ τ τ' (divisionPoint r c P) (divisionPoint r c P') := by
    simpa [sq, NeZero.ne] using hu.isConjugateBundlePoint_multiple level (keeps c) r
  have same : (⟦c'⟧ : DivisionClass ι O r) = ⟦c⟧ :=
    DivisionClass.mk_eq_mk.2 (.trans (.symm (by simpa using law 1)) one)
  exact (law t).trans (DivisionClass.mk_eq_mk.1 same)

end IsMarking

variable (r) [NeZero r]

/-- Each class of periods that give the same `r`-division points (`DivisionClass`) has a member
whose coordinates are least nonnegative residues modulo `2 r²`. So there are only finitely many
classes if `O` is finite. -/
theorem DivisionClass.surjective_residues : Function.Surjective
    fun c : O → (ι ⊕ ι → ZMod (2 * r ^ 2)) × ZMod (2 * r ^ 2) =>
      (⟦fun o => ⟨ZMod.cast ∘ (c o).1, (c o).2.cast⟩⟧ : DivisionClass ι O r) := by
  -- The identity of `ℂ`, with the marking `1`, carries `(c P) / r` to `(c' P) / r`. The conjugate
  -- `c'` of `c` (`conjugatePeriod`) has this form.
  rintro ⟨c⟩
  exact ⟨fun o => (_, _), Quotient.sound fun τ P =>
    (τ.isMarking_one.isConjugateBundlePoint_divisionPoint (by simp) .rfl c).symm⟩

/-- For a finite index set `O` there are finitely many classes of tuples of periods that give the
same `r`-division points in projective space. -/
instance [Finite O] : Finite (DivisionClass ι O r) :=
  .of_surjective _ (DivisionClass.surjective_residues r)

end SiegelSpace
