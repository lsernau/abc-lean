import Lib.Theta.LineBundle.Unitary

/-!
# Translation of theta functions by torsion points

This file describes the action of the finite Heisenberg group on theta functions. Let `ℝ^κ / ℤ^κ` be
a torus with a complex structure `j` and an alternating integer form `E`. The theta functions of
type `E` (`thetaFunctions`, with the semicharacter `1`) are, for even `E`, the sections of a line
bundle with Chern class `E`. The twisted translation by `y` takes `f` to
`x ↦ exp(πi E(y, x)) f(x + y)`. For the type `N E` and an integer vector `a`, the twisted
translation by `a / N` (`torsionTranslation`) preserves the theta functions, and its effect on them
depends only on `a` modulo `2 N`.

Now let the torus be that of a period matrix `τ` of genus `g`, with `E` the standard symplectic form
(matrix `-J`) and `N = M²`. For `c ∈ (ℤ/M)^{2g}` let `U_c` be the theta function with characteristic
`c / M`, normalised to have a periodic absolute value; the `U_c(M x)` are called the theta basis
(`thetaBasis`). The translations permute them up to roots of unity, and those by points `l / M`
multiply them by distinct characters of `l`, up to a common sign. `Lib.Theta.LineBundle.Space` shows
that the translations act irreducibly, and deduces that the theta basis spans if `M` is even.
-/

open Matrix Complex Heisenberg
open scoped Real

noncomputable section

/-- An integer matrix acts on the numerators of a vector with a common denominator. -/
theorem Matrix.map_intCast_mulVec_div {m n K : Type*} [Fintype n] [Field K] (A : Matrix m n ℤ)
    (l : n → ℤ) (c : K) : (A.map (↑) *ᵥ fun s => l s / c) = fun s => (A *ᵥ l) s / c := by
  ext s
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

namespace Heisenberg

variable {κ : Type} [Fintype κ] {N : ℕ} {a b : κ → ℤ} {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ}
  {f : (κ → ℝ) → ℂ}

/-- The form `n E` takes the value `n E(a, b) / (c d)` on the vectors `a / c` and `b / d`. -/
theorem bilinForm_div (n : ℕ) (a b : κ → ℤ) (c d : ℝ) :
    bilinForm (n • E) (a · / c) (b · / d) = n * (a ⬝ᵥ E *ᵥ b : ℤ) / (c * d) := by
  simp [bilinForm_apply (E := E), map_intCast_mulVec_div, dotProduct, div_mul_div_comm,
    Finset.sum_div, mul_div_assoc]

/-- For alternating `E`, the twisted translation by `u` preserves the theta functions of type `E` if
`E(u, l)` is an integer for each period `l`. -/
theorem twistedTranslation_mem_of_integral (skew : Eᵀ = -E) (hf : f ∈ thetaFunctions j E)
    {u : κ → ℝ} {n : (κ → ℤ) → ℤ} (integral : ∀ l, bilinForm E u ((↑) ∘ l) = n l) :
    twistedTranslation E u f ∈ thetaFunctions j E :=
  ⟨hf.1.twistedTranslation _, by simp [twistedTranslation_comm skew _ u, hf.2, integral]⟩

variable (N a E) in
/-- The twisted translation of type `N E` by the torsion point `a / N`: it takes `f` to
`x ↦ exp(πi E(a, x)) f(x + a / N)`. These operators give the action of the finite Heisenberg group
on the theta functions of type `N E`. -/
def torsionTranslation : Module.End ℂ ((κ → ℝ) → ℂ) := twistedTranslation (N • E) (a · / N)

variable (f) in
/-- The twisted translate of `x ↦ f(N x)` by `a / N²`, for the type `N² E`, is `x ↦ g(N x)`, where
`g` is the twisted translate of `f` by `a / N` for the type `E`. -/
theorem torsionTranslation_comp_nsmul : torsionTranslation (N ^ 2) a E (f <| N • ·) =
    (twistedTranslation E (a · / N) f <| N • ·) := by
  -- For `y = a / N²` both sides take `x` to `exp(πi N² E(y, x)) f(N x + N y)`.
  ext x
  have point : (fun s => (a s / N : ℝ)) = (N : ℝ) • fun s => (a s / (N ^ 2 : ℕ) : ℝ) :=
    funext (by simp [field])
  rw [torsionTranslation, point]
  simp [twistedTranslation_apply, ← Nat.cast_smul_eq_nsmul ℝ, sq, mul_assoc]

variable [NeZero N]

/-- If `f` is a section of `L(E, χ)`, the twisted translation of type `N² E` by `l / N = N l / N²`
multiplies `x ↦ f(N x)` by `χ l`. -/
theorem torsionTranslation_nsmul {χ} (hf : f ∈ thetaFunctions j E χ) (l : κ → ℤ) :
    torsionTranslation (N ^ 2) (N • l) E (f <| N • ·) = (χ l : ℂ) • (f <| N • ·) := by
  have period : ((N • l) · / N : _ → ℝ) = (↑) ∘ l := funext (by simp [NeZero.ne])
  rw [torsionTranslation_comp_nsmul, period, hf.2]
  rfl

/-- The value at `b / d` of the twisted translate of `f` by `a / N` is `exp(πi / d) ^ E(a, b)` times
the value of `f` at `b / d + a / N = (N b + d a) / (N d)`. -/
theorem torsionTranslation_apply_div (d : ℕ) [NeZero d] :
    torsionTranslation N a E f (b · / d) =
      exp (π * I / d) ^ (a ⬝ᵥ E *ᵥ b) * f ((N • b + d • a) · / (N * d : ℕ)) := by
  -- By `bilinForm_div` the form `N E` has the value `N E(a, b) / (N d)` on `a / N` and `b / d`.
  have phase : π * I * (N * (a ⬝ᵥ E *ᵥ b : ℤ) / (N * d) : ℝ) =
      (a ⬝ᵥ E *ᵥ b : ℤ) * (π * I / d) := by
    push_cast
    field [NeZero.ne (N : ℂ)]
  have ⟨N_ne, d_ne⟩ : N ≠ 0 ∧ d ≠ 0 := ⟨NeZero.ne N, NeZero.ne d⟩
  have point : (b · / d : κ → ℝ) + (a · / N : κ → ℝ) =
      fun s => ((N • b + d • a) s / (N * d : ℕ) : ℝ) :=
    funext (by simp [field])
  rw [torsionTranslation, twistedTranslation_apply, bilinForm_div, phase, point, exp_int_mul]

variable (hf : f ∈ thetaFunctions j (N • E))
include hf

/-- The translate by `a / N` of a theta function of type `N E` depends only on `a` modulo `2 N`. -/
theorem torsionTranslation_congr (congr : (Int.cast ∘ a : _ → ZMod (2 * N)) = Int.cast ∘ b) :
    torsionTranslation N a E f = torsionTranslation N b E f := by
  -- The points differ by a period `2 m`, whose phase is one.
  obtain ⟨m, rfl⟩ := ZMod.exists_eq_add_nsmul_of_intCast_comp_eq congr
  have N_ne := NeZero.ne N
  have form : bilinForm (N • E) ((↑) ∘ (2 • m)) (a · / N : _ → ℝ) = 2 * (m ⬝ᵥ E *ᵥ a : ℤ) := by
    simpa [Function.comp_def, two_smul, two_mul, N_ne] using bilinForm_div N (m + m) a 1 N
  calc _ = torsionTranslation N a E (twistedTranslation (N • E) ((↑) ∘ (2 • m)) f) := by
        rw [twistedTranslation_eq_self hf]
    _ = twistedTranslation (N • E) ((a · / N : _ → ℝ) + (↑) ∘ (2 • m)) f := by
        rw [torsionTranslation, twistedTranslation_twistedTranslation, form,
          exp_eq_one_iff.2 ⟨m ⬝ᵥ E *ᵥ a, by push_cast; ring⟩, one_smul]
    _ = _ := congrArg (twistedTranslation _ · f) (funext (by simp [field]))

variable (a) in
/-- For alternating `E`, translation by `a / N` preserves the theta functions of type `N E`. -/
theorem torsionTranslation_mem (skew : Eᵀ = -E) :
    torsionTranslation N a E f ∈ thetaFunctions j (N • E) :=
  twistedTranslation_mem_of_integral (n := (a ⬝ᵥ E *ᵥ ·)) (by simp [skew]) hf fun l => by
    simpa [NeZero.ne N] using! bilinForm_div N a l N 1

end Heisenberg

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] (τ : SiegelSpace ι) {M : ℕ}
  {f : (ι ⊕ ι → ℝ) → ℂ}

/-- The member of the theta basis with characteristic zero takes at `x` the value of the theta
constant with real characteristic `M x`. -/
theorem thetaBasis_zero (x) : τ.thetaBasis M x 0 = τ.theta (M • x) 0 := by
  rw [thetaBasis, unitaryThetaVector, ThetaChar.toReal_zero, unitaryTheta_zero_left]

/-- The twisted translation of type `M² E` by `b / M²`. -/
local notation "T(" b ")" => torsionTranslation (M ^ 2) b (-J ι ℤ)

/-- The member `U_c(M x)` of the theta basis is the twisted translate of `U_0(M x)` by `c / M²`,
where the entries of `c` are taken between `0` and `M - 1`. -/
theorem torsionTranslation_thetaBasis_zero (c : ThetaChar ι M) :
    T(fun s => (c s).val) (τ.thetaBasis M · 0) = (τ.thetaBasis M · c) := by
  simp only [thetaBasis_zero, torsionTranslation_comp_nsmul (τ.theta · 0),
    ← unitaryTheta_eq_twistedTranslation]
  rfl

variable [NeZero M]

/-- A characteristic of a level `N ∣ M` gives a member of the theta basis of level `M`: the unitary
theta function with this characteristic, taken at `M x`. -/
theorem thetaBasis_raiseLevel {N : ℕ} (dvd : N ∣ M) (x) (c : ThetaChar ι N) :
    τ.thetaBasis M x (c.raiseLevel M) = τ.unitaryThetaVector N (M • x) c :=
  τ.unitaryThetaVector_raiseLevel dvd _ c

/-- The twisted translation by `b / M²` takes the member `U_c(M x)` of the theta basis to
`U_{c + b}(M x)` times a power of `exp(πi / M²)`. -/
theorem exists_torsionTranslation_thetaBasis_eq (b : ι ⊕ ι → ℤ) (c : ThetaChar ι M) : ∃ k : ℕ,
    T(b) (τ.thetaBasis M · c) = thetaRootOfUnity M ^ k • (τ.thetaBasis M · (c + (↑) ∘ b)) := by
  refine (exists_twistedTranslation_unitaryThetaVector_eq b c).imp fun k law => ?_
  simp only [thetaBasis, torsionTranslation_comp_nsmul (τ.unitaryThetaVector M · c), law]
  rfl

/-- **The eigenvalues of the theta basis.** Let `l` be the row `t` of `-J`, so that `E(·, l)` is the
coordinate `t`. The twisted translation by `l / M` multiplies `U_c(M x)` by `exp(2πi c_t / M)`. -/
theorem torsionTranslation_row_thetaBasis (t) (c : ThetaChar ι M) :
    T(M • -J ι ℤ t) (τ.thetaBasis M · c) = ZMod.stdAddChar (c t) • (τ.thetaBasis M · c) := by
  -- The factor is the value at `l` of the semicharacter of `U_c`, in which the sign is one.
  simp only [thetaBasis, unitaryThetaVector, bilinForm_neg_J_row, c.stdAddChar_apply,
    torsionTranslation_nsmul (τ.unitaryTheta_mem_thetaFunctions _)]
  cases t <;> simp [J, dotProduct, mul_right_comm]

end SiegelSpace

end


