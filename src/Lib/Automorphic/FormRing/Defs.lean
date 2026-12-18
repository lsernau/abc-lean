import Lib.Automorphic.Meromorphic.Basic
import Lib.Valuation.Divisorial.Krull
import Lib.Projective.Cone.Basic

/-!
# Polynomials with holomorphic coefficients as functions on the cone

Forms of all weights divisible by `w` are kept in one ring: a form `F` of weight `w j` on the
hermitian symmetric domain is recorded as the monomial `F X ^ j`. A polynomial with holomorphic
coefficients is a function on the cone `D.domain × ℂˣ`: at `(y, s)` evaluate the coefficients at `y`
and the variable at `s` (`evalAtCone`). It is determined by these values (`ext_evalAtCone`).

Reference: Baily, Borel, Compactification of arithmetic quotients of bounded symmetric domains,
1966, §10 (as stated in Milne, Shimura varieties and moduli, 2011, Thm 4.2; Introduction to Shimura
varieties, Thm 3.12).
-/

open Matrix Polynomial

noncomputable section

namespace HermitianDatum

variable {n j : ℕ} {D : HermitianDatum n}

/-- The value at a point `(y, s)` of the cone `D.domain × ℂˣ` of a polynomial with holomorphic
coefficients: the coefficients are evaluated at `y` and the variable at `s`. -/
def evalAtCone (z : D.domain × ℂˣ) : D.holomorphic[X] →ₐ[ℂ] ℂ := aevalTower (evalAtPoint z.1) z.2

@[simp] theorem evalAtCone_monomial {F : D.holomorphic} (z : D.domain × ℂˣ) :
    evalAtCone z (monomial j F) = z.2 ^ j * F.1 z.1 :=
  (eval₂_monomial ..).trans (mul_comm ..)

/-- The value at `(y, s)` is that of the complex polynomial of the coefficients at `y`, taken at
`s`. -/
theorem evalAtCone_eq_eval_map (y : D.domain) (s : ℂˣ) (p : D.holomorphic[X]) :
    evalAtCone (y, s) p = (p.map (evalAtPoint y :)).eval (s : ℂ) :=
  (eval_map ..).symm

/-- Two polynomials with holomorphic coefficients that have the same values on the cone are
equal. -/
theorem ext_evalAtCone {p q : D.holomorphic[X]} (eq : ∀ z, evalAtCone z p = evalAtCone z q) :
    p = q := by
  ext j y
  have same : p.map (evalAtPoint y).toRingHom = q.map (evalAtPoint y).toRingHom :=
    eq_of_infinite_eval_eq _ _ <| (Set.finite_singleton 0).infinite_compl.mono fun s hs => by
      simpa [evalAtCone_eq_eval_map] using! eq (y, .mk0 s hs)
  simpa using congr(($same).coeff j)

attribute [irreducible] evalAtCone

end HermitianDatum
