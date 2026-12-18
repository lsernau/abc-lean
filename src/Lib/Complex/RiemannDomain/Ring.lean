import Lib.CommAlg.IntegralExtension.Basic
import Lib.Complex.Holomorphic.Roots
import Lib.Complex.RiemannDomain.Plurisubharmonic

/-!
# The ring of holomorphic functions on a Riemann domain

This file proves that the holomorphic functions on a connected Riemann domain form an integrally
closed domain. Here `p : Y → E` is a local homeomorphism to a complex normed space (of finite
dimension, for integral closedness), and `p.holomorphic` is the ring of holomorphic functions on
`Y`.

By the identity theorem the zeros of a nonzero function are nowhere dense
(`Analytic.dense_ne_zero`), so the ring is a domain. A fraction that is integral over the ring is
locally bounded, by Cauchy's bound for the roots of a polynomial. It therefore extends across the
zeros of its denominator by Riemann's extension theorem (`exists_holomorphic_extension`). The
results are used for the field of fractions in `Lib.Complex.RiemannDomain.Meromorphic` and for
algebraic functions on a cover in `Lib.Complex.Multivalued.FunctionField`.

Reference: Gunning, Rossi, Analytic Functions of Several Complex Variables, 1965.
-/

open Filter Polynomial Set Topology

namespace RiemannDomain

variable {Y E : Type*} [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {p : RiemannDomain Y E}

/-- A holomorphic function is continuous. -/
@[fun_prop] theorem continuous_holomorphic (f : p.holomorphic) : Continuous f.1 :=
  f.2.continuous

variable [ConnectedSpace Y]

/-- The holomorphic functions on a connected Riemann domain form an integral domain. -/
instance : IsDomain p.holomorphic :=
  have : NoZeroDivisors p.holomorphic := ⟨fun {f g} product ↦ or_iff_not_imp_right.2 fun hg ↦
    have dense := g.2.dense_ne_zero (Subtype.coe_ne_coe.2 hg)
    Subtype.ext <| (continuous_holomorphic f).ext_on dense continuous_const
      fun y hy ↦ eq_zero_of_ne_zero_of_mul_right_eq_zero hy congr(p.holomorphic.eval y $product)⟩
  NoZeroDivisors.to_isDomain _

variable [FiniteDimensional ℂ E]

/-- The ring of holomorphic functions on a connected Riemann domain of finite dimension is
integrally closed: an integral fraction satisfies Cauchy's bound for roots, so its singularities are
removable. -/
instance : IsIntegrallyClosed p.holomorphic := by
  refine .of_dvd ℂ fun a b P hb monic root ↦ ?_
  have cauchy (y : Y) (hy : b.1 y ≠ 0) :
      ‖a.1 y / b.1 y‖ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖(P.coeff i).1 y‖ := by
    have isRoot : P.eval₂ (p.holomorphic.eval y).toRingHom (a.1 y / b.1 y) = 0 := root _ hy
    simpa using Polynomial.norm_le_sum_norm_coeff _ (by simp [monic.leadingCoeff]) isRoot
  have quotient (y) (ne : b.1 y ≠ 0) : AnalyticAt ℂ ((a.1 / b.1) ∘ p.sheet y) (p y) :=
    (a.2 y).div (b.2 y) (by simpa)
  have nonzero : b.1 ≠ 0 := Subtype.coe_ne_coe.2 hb
  obtain ⟨c, hc, c_eq, -⟩ := exists_holomorphic_extension b.2 nonzero quotient (by fun_prop) cauchy
  exact Dvd.intro_left ⟨c, hc⟩ <| Subtype.ext <| (continuous_holomorphic _).ext_on
    (b.2.dense_ne_zero nonzero) (continuous_holomorphic _) fun y ne ↦ (eq_div_iff ne).1 (c_eq y ne)

end RiemannDomain
