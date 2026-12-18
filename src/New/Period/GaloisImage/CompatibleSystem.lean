import New.Period.AlgebraicPoint.InnerMarking
import New.Period.GaloisImage.Tate
import New.Period.ToralLift.Main
import Lib.LinearAlgebra.Aeval

/-!
# Independence of `l` for logarithms of Frobenius

The conjugacy class of a Frobenius element at `p` is known to be independent of the prime `l ≠ p` at
which it is read. This file proves the part of that compatibility by which `Frobenius` tests
regularity at `l = 2` alone: the minimal polynomial of `ad (log u)` has the same degree at all
`l ≠ p` (`minpolyDegree_log_le`, an inequality for any two such primes). Here `𝔤` is the Lie algebra
of an adjoint Shimura datum with a lattice (`HermitianDatum`). The point `y` reduces modulo a large
split prime `p` of good reduction to a point over `𝔽_p`, on whose level structures Frobenius acts by
`u ∈ Aut(𝔤 ⊗ 𝔸_f)` (`HasReductionAt`). A *place* over `l` is an isomorphism `ℂ ≃ ℂ_l`; it puts the
logarithm of `u` at `l` into `𝔤_ℂ` (`logAt`).

The reduction of `y` is isogenous to that of a point fixed by a rational torus `𝔷` (`ToralLift`), as
an ordinary elliptic curve lifts to one with complex multiplication. At each `l ≠ p` the isogeny
carries `𝔷` onto the space of the `h` for which `ad h` is a polynomial in `ad (log u)`. Its
components at all places are inner automorphisms of `𝔤_ℂ`, so each member of one such space is
conjugate to a member of any other (`exists_mem_polynomialsIn_logAt_mem_orbit`).

Reference: Klevdal, Patrikis, Compatibility of canonical l-adic local systems on adjoint Shimura
varieties, 2023, Thm 1.1; Patrikis, part II, 2025, Thm 1.1, Cor 1.2; Bakker, Shankar, Tsimerman,
arXiv 2405.12392, 2024, Thm 1.4.
-/

open Matrix MulAction NumberField

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ}
variable {T : D.CongruenceTower} {p : ℕ} [Fact p.Prime] {v : PadicPlace p} {u : T.K}

/-! ### Logarithms of Frobenius elements -/

namespace CongruenceTower.HasReductionAt

variable {l q : ℕ} [Fact l.Prime] [Fact q.Prime]
  (reduces : T.HasReductionAt v y u) (l_ne : l ≠ p) (q_ne : q ≠ p)
include reduces l_ne q_ne

/-- **Compatibility of the tori of Frobenius at two primes.** Let `w`, `w'` be places over primes
`l, q ≠ p`. If `ad h` is a polynomial in `ad (log u)` at `w`, then `h` has a conjugate `h'` under an
inner automorphism of `𝔤_ℂ` such that `ad h'` is a polynomial in `ad (log u)` at `w'`.
Here `polynomialsIn A` is the space of the `h` with `ad h` a polynomial in `A`. -/
theorem exists_mem_polynomialsIn_logAt_mem_orbit (w : PadicPlace l) (w' : PadicPlace q)
    {h : Fin n → ℂ} (hh : h ∈ D.polynomialsIn (D.ad ℂ (T.logAt w u))) :
    ∃ h' ∈ D.polynomialsIn (D.ad ℂ (T.logAt w' u)),
      h' ∈ orbit (D.elementaryGroup (R := ℂ) ⊤) h := by
  -- Both spaces of polynomials are images of the torus `𝔷` of a lift under components of its level
  -- structure. These are inner, as components of a marking. So `h` and `h'` come from one `a ∈ 𝔷`.
  obtain ⟨L, -, torus_eq⟩ := reduces.exists_torusAt_eq_polynomialsIn
  obtain ⟨φ, z, marking : T.Marking φ z z L.w⟩ := L.exists_marking
  obtain ⟨a, ha, rfl : L.transport w a = h⟩ := (torus_eq l w l_ne).ge hh
  exact ⟨L.transport w' a, (torus_eq q w' q_ne).le ⟨a, ha, rfl⟩,
    smul_mem_orbit_smul (G := D.elementaryGroup ⊤) ⟨_, marking.actionAt_mem_elementaryGroup w'⟩
      ⟨_, marking.actionAt_mem_elementaryGroup w⟩ a⟩

/-- **The degree of Frobenius does not depend on `l`.** For primes `l, q ≠ p`, the minimal
polynomial of `ad (log u)` at `l` has at most the degree of that at `q`; by symmetry the degrees are
equal. -/
theorem minpolyDegree_log_le :
    (D.ad ℚ_[l] (T.log l u)).minpolyDegree ≤ (D.ad ℚ_[q] (T.log q u)).minpolyDegree := by
  let w : PadicPlace l := Classical.ofNonempty
  let w' : PadicPlace q := Classical.ofNonempty
  -- A conjugate `g X` of the logarithm `X` at `w` is a polynomial in the logarithm `X'` at `w'`.
  let X := T.logAt w u
  let X' := T.logAt w' u
  obtain ⟨Y, polynomial : Y ∈ D.polynomialsIn (D.ad ℂ X'), ⟨g, hg⟩, rfl : g.1 *ᵥ X = Y⟩ :=
    reduces.exists_mem_polynomialsIn_logAt_mem_orbit l_ne q_ne w w' (D.self_mem_polynomialsIn X)
  have conj : D.ad ℂ (g.1 *ᵥ X) = g.1 * D.ad ℂ X * g⁻¹.1 :=
    (D.elementaryGroup_le_autGroup hg).ad_mulVec_eq_conj X g.mul_inv
  calc _ = (D.ad ℂ X).minpolyDegree := by rw [← D.map_ad, minpolyDegree_map]
    _ = (D.ad ℂ (g.1 *ᵥ X)).minpolyDegree := by rw [conj, minpolyDegree_conj]
    _ ≤ (D.ad ℂ X').minpolyDegree := minpolyDegree_le_of_mem_adjoin polynomial
    _ = _ := by rw [← D.map_ad, minpolyDegree_map]

end CongruenceTower.HasReductionAt

end HermitianDatum

