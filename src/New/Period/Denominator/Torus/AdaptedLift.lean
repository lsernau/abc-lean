import New.Period.Denominator.Torus.SelfNormalizing
import New.Period.AlgebraicPoint.InnerMarking
import New.Period.AlgebraicPoint.Continuity
import Lib.Lie.Root.RegularGrading
import New.Period.GaloisImage.ShortGrading.Part
import New.Period.Translates.FewLattices.CommonDenominator

/-!
# Lifts with a torus adapted to the envelope

The Galois image at `y` gives a maximal torus at each prime `l`, and the period bound has to compare
different primes. This file defines the data that replace these tori by one rational torus at
another point. The model is an ordinary elliptic curve over `𝔽_p`: the complex multiplication of its
canonical lift gives the centraliser of Frobenius at every `l ≠ p`. The notation is that of
`Denominator.CrudeDenominator`. `M ⊇ [mt, mt]` is a small semisimple algebra, the *envelope*, and
`V = M + Z(V)` a small algebra that contains `mt` (`HasSmallEnvelope`). A *grading* is the
derivative `h` of a cocharacter: `ad h` is diagonalisable with integer eigenvalues, the *degrees*.

A *lift* is a point isogenous to `y` modulo a prime `p` and fixed by a rational torus `𝔷`
(`ToralLift`). The isogeny acts by an automorphism `w` of `𝔤 ⊗ 𝔸_f`; at a place `v` over `l ≠ p`,
`Λ.transport v` applies `w`, and `Λ.torusAt v` is `w 𝔷_ℂ`. In an `AdaptedLift` `Λ`, which
`Torus.Existence` constructs, `w 𝔷_ℂ` is the centraliser in `V_ℂ` of a regular element of the Lie
algebra of the `l`-adic Galois image. So it is a Cartan subalgebra of `V_ℂ` (`isCartanIn_torusAt`),
and the lift is adapted to `M` in the sense that the count of lattices needs (`isAdapted`). The
folder `Parabolic` works with such a lift.
-/

open Matrix Submodule AbsoluteValue

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n l : ℕ} [Fact l.Prime] {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale}
    {s : ℕ}
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ} {M V : Submodule ℚ (Fin n → ℚ)}

/-- The bounds of a small envelope persist at a higher level of the scale. -/
theorem HasSmallEnvelope.mono {t} (h : T.HasSmallEnvelope σ τ s k y M V) (le : s ≤ t) :
    T.HasSmallEnvelope σ τ t k y M V :=
  { h.toHasCrudeDenominator.mono le, h with
    den_envelope_le := h.den_envelope_le.trans (τ.mono le)
    spanSizeLE_sup := h.spanSizeLE_sup.mono (by small) }

variable (T y σ τ s k) in
/-- A *lift* of `y`, a point isogenous to it modulo a prime `p` and fixed by a rational torus `𝔷`
(`ToralLift`), whose torus is tied to the Galois image. The point `y` is defined over `k` and has
the small envelope `M ⊇ [mt, mt]`, with `mt` its Mumford–Tate algebra, and `V = M + Z(V)` contains
`mt` (`HasSmallEnvelope`). For all `l ≠ p` the isogeny takes `𝔷_ℂ` to the centraliser in `V_ℂ` of a
regular element `X` of the complex Lie algebra of the `l`-adic Galois image at `y`, in the
construction the logarithm of a Frobenius element at `p`. This centraliser contains a maximal torus
of that image. The term `σ s` of a growth scale bounds the level and equations of the tower, and
`τ s` the degree and height of `y`, the data of `M` and `V`, and the size of the lift.
The model is an ordinary elliptic curve with its canonical lift, where `𝔷` is
spanned by an endomorphism of trace zero. The lift has the weaker property `ToralLift.IsAdapted`
(`isAdapted`). -/
structure AdaptedLift (M V : Submodule ℚ (Fin n → ℚ))
    extends T.ToralLift y, T.HasSmallEnvelope σ τ s k y M V where
  /-- The size of the lift, a common multiple of `p` and the denominators of the torus and the
  isogeny, is at most `τ s`. -/
  size_le : toToralLift.size ≤ τ s
  /-- The prime does not divide the denominator of the projection onto `[mt, mt]`. -/
  not_dvd : ¬ p ∣ D.den (D.derivedMumfordTateAlgebra y)
  /-- Off `p` the image of the torus under the isogeny is the centraliser in `V_ℂ` of a semisimple
  regular element of the Lie algebra of the `l`-adic Galois image. -/
  exists_isRegularIn {l : ℕ} [Fact l.Prime] (v : PadicPlace l) : l ≠ p →
    ∃ X, D.IsRegularIn (T.galoisLieAlgebraAt v y) X ∧
      toToralLift.torusAt v = V.complexSpan ⊓ D.kerAd X

namespace AdaptedLift

variable (Λ : T.AdaptedLift σ τ s k y M V)

/-- The point, prime and torus of `Λ` do not depend on the field `k` or the bound `τ s`. So `Λ` is
also an adapted lift over another field of definition `k'` of `y` and for a later and larger term
`τ' t` of a scale with the same exponents, if `τ' t` bounds the degree and height of `y` over `k'`.
`ModulusBound` passes so to the field over which Galois keeps a second lattice. -/
abbrev ofLE {τ' t k'} (dim_eq : τ'.dim = τ.dim) (later : s ≤ t) (hy : T.DegreeHeightLE k' y (τ' t))
    (le : τ s ≤ τ' t) : T.AdaptedLift σ τ' t k' y M V :=
  { Λ.toHasCrudeDenominator.of_le dim_eq later le, Λ with
    degreeHeightLE := hy
    den_envelope_le := Λ.den_envelope_le.trans le
    spanSizeLE_sup := Λ.spanSizeLE_sup.mono le
    size_le := Λ.size_le.trans le }

/-- Each small `m > 0` has a small multiple that clears the projection onto `M` and is a common
denominator for the torus (`IsCommonDenominator`). -/
theorem exists_den_dvd_isCommonDenominator {m} (pos : 0 < m) (m_le : m ≤ τ (s + 1000)) :
    ∃ N ≤ τ (s + 1051), m ∣ N ∧ D.den M ∣ N ∧ Λ.IsCommonDenominator (τ.dim (s + 10 ^ 3)) N := by
  obtain ⟨N, N_le, dvd, common⟩ :=
    Λ.exists_isCommonDenominator Λ.isBoundedQuasiSplit (s + 10 ^ 3) (t := s + 1001)
      (by small [Λ.size_le]) (mul_pos pos (den_pos (D.proj M))) (by small [Λ.den_envelope_le])
  exact ⟨N, N_le, dvd_of_mul_right_dvd dvd, dvd_of_mul_left_dvd dvd, common⟩

/-- Off `p` the image of the torus is a Cartan subalgebra of `V_ℂ`. -/
theorem isCartanIn_torusAt (v : PadicPlace l) (l_ne : l ≠ Λ.p) :
    D.IsCartanIn V.complexSpan (Λ.torusAt v) := by
  obtain ⟨X, regular, torus⟩ := Λ.exists_isRegularIn v l_ne
  rw [torus]
  exact Λ.isCartanIn_sup regular

/-- The lift is adapted to the algebra `M ⊇ [mt, mt]` (`IsAdapted`). Off `p` the image of its torus
lies in `V_ℂ`, which normalises `M_ℂ`, and is the centraliser in `V_ℂ` of a regular element. -/
theorem isAdapted : Λ.IsAdapted M where
  toIsEnvelope := Λ.toIsEnvelope
  le_normalizer v l_ne := (Λ.isCartanIn_torusAt v l_ne).le.trans Λ.complexSpan_sup_le_normalizer
  exists_isRegularIn v l_ne := by
    obtain ⟨X, regular, torus : Λ.torusAt v = V.complexSpan ⊓ D.kerAd X⟩ :=
      Λ.exists_isRegularIn v l_ne
    refine ⟨X, torus.ge ⟨Λ.mem_complexSpan_sup regular, lie_self X⟩, regular, ?_⟩
    -- The torus is commutative and contains the centraliser of `X` in `M_ℂ`.
    have contains : M.complexSpan ⊓ D.kerAd X ≤ Λ.torusAt v :=
      (inf_le_inf_right _ Λ.envelope_le).trans torus.ge
    exact (Λ.isCartanIn_torusAt v l_ne).le_centralizer.trans (centralizer_antitone contains)

end AdaptedLift

end HermitianDatum.CongruenceTower
