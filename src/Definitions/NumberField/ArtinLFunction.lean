import Mathlib

/-!
# Euler factors of Artin L-functions

Let `L / K` be a Galois extension of number fields and `ρ` a complex representation of
`Gal(L/K)` on a space `V` of finite dimension. Artin's L-function of `ρ` is, for `Re s > 1`, the
product of `P_v(N v ^ (-s))⁻¹` over the primes `v` of `K`, where `N v` is the absolute norm and
`P_v(z) = det (1 - z Frob_v)` is taken on the vectors fixed by inertia at `v`. This file defines
the polynomial functions `P_v` (`Representation.IsArtinEulerFactor`).
-/

open IsDedekindDomain NumberField

namespace Representation

variable {K L V : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module ℂ V]

/-- The subspace `V ^ I` of the vectors fixed by the inertia group `I` of a prime `Q` of `L`, the
group of all `σ ∈ Gal(L/K)` with `σ x ≡ x` modulo `Q` for all integers `x` of `L`. It is all of
`V` if `Q` is unramified over `K`. -/
noncomputable def inertiaInvariants (ρ : Representation ℂ Gal(L/K) V) (Q : Ideal (𝓞 L)) :
    Submodule ℂ V :=
  invariants (ρ.comp (Q.inertia Gal(L/K)).subtype)

/-- `P` is the Euler factor of Artin's L-function of `ρ` at the prime `v` of `K`: for some prime
`Q` of `L` above `v` and some Frobenius element `σ` at `Q` (that is, `σ x ≡ x ^ N v` modulo `Q`
for all integers `x` of `L`), `P z = det (1 - z F)`, where `F` is the restriction of `ρ σ` to the
vectors fixed by the inertia group of `Q`. Such a `P` exists, and classically it does not depend on
`Q` and `σ`. Its zeros are roots of unity, so `P (N v ^ (-s)) ≠ 0` for `Re s > 0`. For the
trivial representation on `ℂ` it is `1 - z`. The notion is meant for `V` of finite dimension, as
Mathlib's determinant is `1` in infinite dimension. -/
def IsArtinEulerFactor [NumberField K] [NumberField L] [IsGalois K L]
    (ρ : Representation ℂ Gal(L/K) V) (v : HeightOneSpectrum (𝓞 K)) (P : ℂ → ℂ) : Prop :=
  ∃ (Q : Ideal (𝓞 L)) (σ : Gal(L/K)) (F : Module.End ℂ (ρ.inertiaInvariants Q)),
    Q.IsPrime ∧ Q.LiesOver v.asIdeal ∧ IsArithFrobAt (𝓞 K) σ Q ∧
      (∀ x, (F x : V) = ρ σ x) ∧ ∀ z, P z = LinearMap.det (1 - z • F)

end Representation
