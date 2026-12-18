import Lib.Chevalley.Building.Neighbour
import Lib.Padic.Display.Ordinary

/-!
# Conjugating an element of `G(ℚ_p)` into `μ(p) M(ℤ_p)`

This file gives a criterion for an element `b` of a `p`-adic group to have the shape of the
Frobenius of an ordinary abelian variety: the value `μ(p)` of a minuscule cocharacter `μ`, times an
integral element that commutes with `μ`. Here `G` is the group of automorphisms of a split
semisimple Lie algebra that preserve the conjugacy class of `μ`, the Levi subgroup `M` is the
centraliser of `μ`, and `p` is large. In the statements, the matrix `μ(p)⁻¹` is called `stepDown`.

If `b ∈ g μ(p) G(ℤ_p)` and `b⁻¹ ∈ g μ(p)⁻¹ G(ℤ_p)` for one and the same `g ∈ G(ℤ_p)`, then `b` is
conjugate under `G(ℤ_p)` into `μ(p) M(ℤ_p)` (`exists_conj_mem_levi_of_inv_mem_bigCell`). The idea is
that `g⁻¹ b g = u μ(p)`, where `u` is integral and its block in degree `-1` for `μ` is invertible;
such a matrix can be made block diagonal, with one block for each valuation of its eigenvalues.
Used in `New.Period.IntegralModel.Frobenius.GenericPoint`.

Reference: Chen, Kisin, Viehmann, Connected components of affine Deligne-Lusztig varieties in mixed
characteristic, 2013, Prop. 2.5.4 (Hodge-Newton decomposition, after Kottwitz 2003; Katz 1979).
-/

open Matrix

noncomputable section

namespace MinusculeChevalleyLattice

variable {n d p : ℕ} {H : MinusculeChevalleyLattice n d} [Fact p.Prime] {b : GL (Fin n) ℚ_[p]}

open PadicInt ChevalleyLattice AbsoluteValue

/-- Let `p` exceed the characteristic bound of the lattice. Suppose that, for some `g` in `G(ℤ_p)`,
the element `b` lies in `g μ(p) G(ℤ_p)` and `b⁻¹` lies in `g μ(p)⁻¹ G(ℤ_p)`; this is the meaning of
the hypothesis on `bigCell`. Then `a⁻¹ b a` lies in `μ(p) M(ℤ_p)` for some `a` in `G(ℤ_p)`, where
`M` is the Levi subgroup of `μ`. -/
theorem exists_conj_mem_levi_of_inv_mem_bigCell (good : H.IsLargeCharacteristic ℤ_[p])
    (opposite : (↑b⁻¹ : H.Vertex p) ∈ H.bigCell ↑(1 : GL (Fin n) ℚ_[p]) ↑b) :
    ∃ a ∈ H.padicIntegralGroup p,
      a⁻¹ * b * a * H.stepDown p ∈ H.padicIntegralLevi p := by
  -- Let the two neighbours be the cosets of `g μ(p)` and `g μ(p)⁻¹`. By the second,
  -- `g⁻¹ b g = k μ(p)` with `k` integral.
  obtain ⟨g, origin, forwards, backwards⟩ := opposite
  have hg : g ∈ H.padicIntegralGroup p := by simpa using QuotientGroup.eq.1 origin
  obtain ⟨k, hk, k_eq : k.rationalize = _⟩ :
      g⁻¹ * b * g * H.stepDown p ∈ H.padicIntegralGroup p := by
    simpa [mul_assoc] using mul_mem (inv_mem hg) (QuotientGroup.eq.1 backwards.symm)
  -- By the first, `k` fixes the vertex of `μ(p)`. Modulo `p` it lies in the opposite parabolic
  -- subgroup, so `k μ(p)` is an ordinary display, for the trivial Frobenius.
  have lower : k.map toZMod ∈ H.parabolic (ZMod p) (-H.μ) :=
    (good.mk_eq_mk_mul_iff (g := g) H.opposite.mem_minuscule hk).1 <| by
      simpa [k_eq, mul_assoc] using forwards.trans (QuotientGroup.mk_mul_of_mem b hg).symm
  have unit : IsUnit (H.hasseInvariant k.1) := .of_map toZMod _ <|
    map_hasseInvariant (H := H) toZMod k.1 ▸ isUnit_hasseInvariant_of_mem_opposite lower
  -- In a frame `exp (p Y)` it is filtered, and in a further frame `u` it is some `m μ(p)`.
  obtain ⟨Y, filtered⟩ := exists_inv_mul_mul_mem (p := p) good (.id _) hk.1 unit
  obtain ⟨u, ⟨hu, -⟩, m, hm, slope⟩ := exists_slope_decomposition (p := p) good (.id _) filtered
  let t := H.translation ((p : ℤ_[p]) • Y) * u
  have conj : t.rationalize⁻¹ * (k.rationalize * (H.stepDown p)⁻¹) * t.rationalize =
      m.rationalize * (H.stepDown p)⁻¹ := by
    simpa [t, cocharacter_neg, mul_assoc, ← cocharacterAtPrime_mul_translation good] using! slope
  -- Take `a = g t`.
  refine ⟨g * t.rationalize, mul_mem hg ⟨t, mul_mem translation_mem_classStabilizer
    (identityComponent_le_classStabilizer hu), rfl⟩, ?_⟩
  convert_to m.rationalize ∈ _
  · simpa [k_eq, mul_assoc] using congr($conj * H.stepDown p)
  · exact ⟨⟨m, gradedAut_le_classStabilizer hm, rfl⟩, map_mem_gradedAut _ hm⟩

end MinusculeChevalleyLattice
