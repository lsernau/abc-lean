import Lib.Complex.AdditionFormula
import Lib.Theta.Estimates.Wronskian
import Lib.Theta.Marking.FieldOfModuli

/-!
# The addition formula for theta functions of level four

This file derives an addition formula for the projective embedding of a principally polarised
complex torus by theta functions, over its field of moduli of level `32`. Let `τ` be a point of
Siegel space. The theta function `θ_b` has level `M` if its characteristic `b` has denominator `M`.
It is taken in real coordinates and multiplied by the Gaussian factor that makes its modulus
periodic (`unitaryTheta`). The theta nulls are the values `θ_b(0)`.

For `b` of level four and `a`, `c` of level two, Riemann's relation writes `θ_b(x)² θ_a(u) θ_c(u)`
as a bilinear form in the theta functions of level four at `x + u` and `x - u`. The main result,
`SiegelSpace.exists_isAdditionFormula`, is that there is an addition formula whose factors in `u`
separate tangent vectors at `0` and whose coefficients lie in the field of moduli of level `32`. The
proof fixes `c` with `θ_c(0) ≠ 0` and divides by `θ_c(0)²`; the coefficients are then built from
roots of unity and ratios of theta nulls. `New.Mixed.Heights.Szpiro` uses the result.

Reference: Mumford, Tata Lectures on Theta I, 1983, ch. II §6; Mumford, On the equations defining
abelian varieties I, 1966, §3.
-/

open Complex Matrix

namespace SiegelSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] (τ : SiegelSpace ι)

/-- **The addition formula for the theta functions of level four.** Let `θ` be the vector of unitary
theta functions of level four. For characteristics `b` of level four and `a` of level two there are
matrices `Γ b a` and functions `F a` with `θ(x + u)ᵀ (Γ b a) θ(x - u) = 2 θ_b(x)² F a u`, and the
differentials of the `F a` at `0` have no common zero other than `0` (`IsAdditionFormula`). The
entries of `Γ b a` lie in any field `K` that contains the field of moduli of level `32`. -/
theorem exists_isAdditionFormula {K} (moduli : τ.fieldOfModuli 32 ≤ K) :
    ∃ (Γ : _ → ThetaChar ι 2 → Matrix _ _ K) (F : _),
      IsAdditionFormula (τ.unitaryThetaVector 4) (fun b a ↦ (Γ b a).map (algebraMap K ℂ)) F := by
  set θ := τ.unitaryThetaVector 4
  have analytic_θ (x) : AnalyticAt ℝ θ x := .pi fun _ ↦ τ.analyticAt_unitaryTheta ..
  obtain _ | _ := isEmpty_or_nonempty ι
  · -- In genus zero the torus is a point, and there is one theta function.
    refine ⟨1 + 1, 1, analytic_θ, fun _ _ ↦ analyticAt_const, fun b _ x u ↦ ?_,
      fun _ _ ↦ Subsingleton.elim .., 0, rfl⟩
    simp [Subsingleton.elim u 0, mulVec, dotProduct, Fintype.sum_subsingleton _ b,
      -Finset.univ_unique]
    ring
  -- Take Riemann's relation for the characteristics `(b, b, a, c)` at the points `(x, x, u, u)`,
  -- where `c` of level two has the theta null `ν ≠ 0`. On its right stand `(x + u, x - u, 0, 0)`.
  obtain ⟨c, ne : τ.thetaNull 2 c ≠ 0⟩ :=
    Function.ne_iff.1 (τ.thetaNull_ne_zero_of_even even_two)
  set ν := τ.thetaNull 2 c with value
  choose k e relation using fun (b : ThetaChar ι 4) (a : ThetaChar ι 2) ↦
    exists_prod_unitaryThetaVector_eq_sum (by decide) (c := ![b, b, a.raiseLevel 4, c.raiseLevel 4])
      (by simp [Fin.sum_univ_four, ThetaChar.parity_raiseLevel, ZModModule.add_self])
  replace relation (b a x u) : 2 ^ Fintype.card ι *
      (θ x b ^ 2 * τ.unitaryThetaVector 2 u a * τ.unitaryThetaVector 2 u c) =
        ∑ η, thetaRootOfUnity 4 ^ k b a η * (θ (x + u) (e b a η 0) * θ (x - u) (e b a η 1) *
          τ.thetaNull 4 (e b a η 2) * τ.thetaNull 4 (e b a η 3)) := by
    simpa [Fin.prod_univ_four, θ, τ.unitaryThetaVector_raiseLevel, sq] using relation b a τ x 0 u 0
  -- Divide it by `2 ^ g ν² / 2`.
  let γ (b a η) := thetaRootOfUnity 4 ^ k b a η * (2 / 2 ^ Fintype.card ι) *
    (τ.thetaNull 4 (e b a η 2) / ν) * (τ.thetaNull 4 (e b a η 3) / ν)
  let s (u) := (ν ^ 2)⁻¹ * τ.unitaryThetaVector 2 u c
  let F (a u) := s u * τ.unitaryThetaVector 2 u a
  have riemann (b a x u) : 2 * θ x b ^ 2 * F a u =
      ∑ η, γ b a η * (θ (x + u) (e b a η 0) * θ (x - u) (e b a η 1)) := by
    convert congr(2 / (2 ^ Fintype.card ι * ν ^ 2) * $(relation b a x u)) using 1
    · simp only [F, s]
      field
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun η _ ↦ by ring
  -- Each coefficient is a root of unity times a power of two, times two ratios of theta nulls.
  have root : thetaRootOfUnity 4 ∈ K := moduli (thetaRootOfUnity_mem_fieldOfModuli (M := 4))
  have ratio (d) : τ.thetaNull 4 d / ν ∈ K := by
    simpa [τ.thetaNull_raiseLevel] using!
      moduli (τ.hasRatiosIn_fieldOfModuli (M := 4) d (c.raiseLevel 4))
  have two : (2 / 2 ^ Fintype.card ι : ℂ) ∈ K := div_mem (ofNat_mem _ 2) (pow_mem (ofNat_mem _ 2) _)
  have rational (b a η) : γ b a η ∈ K :=
    mul_mem (mul_mem (mul_mem (pow_mem root _) two) (ratio _)) (ratio _)
  let Γ (b a) := ∑ η, single (e b a η 0) (e b a η 1) (⟨_, rational b a η⟩ : K)
  have analytic (a u) : AnalyticAt ℝ (F a) u :=
    (analyticAt_const.mul (τ.analyticAt_unitaryTheta ..)).mul (τ.analyticAt_unitaryTheta ..)
  -- The vector of the `F a` is `s` times the vector of theta functions of level two, and these
  -- separate tangent vectors.
  have separates (v) (stationary : ∀ a, fderiv ℝ (F a) 0 v = 0) : v = 0 := by
    have line (a) : HasDerivAt (fun t : ℝ ↦ F a (0 + t • v)) 0 0 :=
      stationary a ▸ (analytic a 0).differentiableAt.hasFDerivAt.hasLineDerivAt v
    exact τ.eq_zero_of_hasDerivAt_smul even_two (a := fun t ↦ s (0 + t • v))
      (fun _ ↦ rfl) (by simp [s, ← value, ne]) (hasDerivAt_pi.2 line) (zero_mem _)
  exact ⟨Γ, F, {
    analyticAt_left := analytic_θ
    analyticAt_right := analytic
    dotProduct_mulVec b a x u := by
      simp only [riemann, Γ, ← RingHom.mapMatrix_apply, map_sum, sum_mulVec, dotProduct_sum]
      simp [single_mulVec_eq, mul_comm, mul_left_comm]
    eq_zero := separates
    exists_eq_one := ⟨c, by simp [F, s, ← value, field]⟩ }⟩

end SiegelSpace
