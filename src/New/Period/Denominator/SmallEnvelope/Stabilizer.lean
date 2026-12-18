import Lib.Hermitian.Slice.Denominator
import Lib.Hermitian.SpecialPoint.SplittingField
import Lib.Lie.Norm.Grading
import Lib.Lie.Norm.TraceForm
import Lib.NumberField.Place.NormOne
import New.Period.GaloisImage.Frobenius

/-!
# The denominator of the centraliser of the Mumford–Tate algebra

This file passes from `U = [mt, mt]`, for the Mumford–Tate algebra `mt` of a point `y ∈ 𝔤_ℝ`, to the
centraliser `Z(mt)`. It equals `D.stabilizer y`, the rational vectors that commute with `y`. The
period bound needs this to enlarge the envelope to an algebra that contains `mt`
(`SmallEnvelope.Main`), and at the end to bound the complexity of `y` (`Denominator.Main`). The
*denominator* `den V` is that of the Killing projection onto `V`. The number `σ s` bounds the
constants of the tower `T` and `τ s` the degree and height of `y`; *small* means at most
`τ (s + c)`, where the numeral `c` counts steps. A *place* is an isomorphism `ℂ ≃ ℂ_l`, a *grading*
`h` has `ad h` diagonalisable with integer eigenvalues (*degrees*), and `kerAd h` is its
centraliser.

Main result (`IsBoundedQuasiSplit.den_stabilizer_le`): if `𝔤` is quasi-split at all primes and
`Z(U)` has a small denominator, so has `Z(mt)`. For an elliptic curve `Z(mt)` is zero, or with
complex multiplication the line `mt`, whose denominator measures the discriminant. By the analogue
of Faltings's theorem on the Tate module (`GaloisImage.Tate`),
`Z(mt)` is the part of `Z(U)` that commutes with the logarithm `X` of a regular Frobenius element.
At each place `X` has the centraliser of a grading `h` with `q h` integral, for one small `q`, and
the projection onto degree zero is a polynomial in `ad h`.
-/

open Matrix Submodule Size

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale} {s : ℕ}
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ}

namespace CongruenceTower

/-- Let `y` be defined over the number field `k`, in a small tower (`IsSmall`: `𝔤` is quasi-split at
all primes and `σ s` bounds the level and equations). Let `v` be a place of `ℂ` over a prime `l`,
and `X` a regular element of the Lie algebra of the `l`-adic Galois image, read in `𝔤_ℂ` by `v`:
`ad X` is semisimple with a minimal polynomial of largest degree (`IsRegularIn`). Then `Z(mt)_ℂ`
consists of the vectors that commute with `[mt, mt]` and with `X`. -/
theorem _root_.LieLattice.IsRegularIn.complexSpan_stabilizer {l : ℕ} [Fact l.Prime]
    {v : PadicPlace l} {X} (regular : D.IsRegularIn (T.galoisLieAlgebraAt v y) X)
    (hT : T.IsSmall σ s) (hy : T.IsDefinedOver k y) : (D.stabilizer y).complexSpan =
      (D.derivedMumfordTateAlgebra y).centralizer.complexSpan ⊓ D.kerAd X := by
  -- By the theorem of Tate type the stabiliser is the centraliser of the Galois Lie algebra.
  have tate : (T.galoisLieAlgebraAt v y).centralizer = (D.stabilizer y).complexSpan :=
    centralizer_galoisLieAlgebraAt hT hy
  have le_central : (D.stabilizer y).complexSpan ≤
      (D.derivedMumfordTateAlgebra y).centralizer.complexSpan :=
    piBaseChange_mono (centralizer_antitone derivedMumfordTateAlgebra_le)
  have le_ker : (D.stabilizer y).complexSpan ≤ D.kerAd X :=
    tate.ge.trans (D.centralizer_le_kerAd regular.mem)
  refine le_antisymm (le_inf le_central le_ker) fun z ⟨central, commute⟩ ↦ ?_
  -- Conversely let `z` commute with `[mt, mt]` and `X`, and let `b` lie in the Galois Lie algebra.
  suffices ∀ b ∈ T.galoisLieAlgebraAt v y, ⁅b, z⁆ = 0 from tate.le (mem_centralizer_iff.2 this)
  intro b hb
  -- Write `b = a + c` with `a ∈ [mt, mt]_ℂ` and `c` central, so in the centraliser of `X`.
  obtain ⟨a, ha, c, hc, rfl⟩ := mem_sup.1 (galoisLieAlgebraAt_le_sup hy hb)
  have a_commutes : ⁅a, z⁆ = 0 :=
    D.lie_eq_zero_of_le_centralizer le_rfl
      (derivedGaloisLieAlgebra_le_complexSpan hy.mem ha) central
  have c_commutes : ⁅z, c⁆ = 0 := regular.kerAd_le_centralizer le_rfl commute c
    ⟨(add_mem_cancel_left (isIdeal_derivedGaloisLieAlgebra.le ha)).1 hb,
      D.centralizer_le_kerAd regular.mem hc⟩
  rw [add_lie, a_commutes, zero_add, lie_eq_zero_comm, c_commutes]

namespace IsBoundedQuasiSplit

variable (hT : T.IsBoundedQuasiSplit σ τ s)
include hT

/-- In a Siegel set a small denominator gives a small basis. Let the tower be bounded and
quasi-split (`hT`), and let `y` lie in the Siegel set with the constant `τ s`. If `y` normalises the
subalgebra `V` and `τ t`, `t > s`, bounds its denominator, then integer vectors with entries at most
`τ (t + 30)` span `V`. -/
theorem spanSizeLE_of_den_le (reduced : y ∈ D.siegelSet 1 (τ s)) {V t}
    (hV : D.IsNormalisedSubalgebra V y) (den : D.den V ≤ τ t) (lt : s < t := by omega) :
    V.SpanSizeLE (τ (t + 30)) :=
  hV.spanSizeLE_of_mem_siegelSet_one (hT.sizeLE_dim.dim_le.trans (τ.dim_mono lt))
    (siegelSet_mono (mod_cast τ.mono lt.le) reduced) den

/-- **The centraliser of `mt` is as small as that of `[mt, mt]`.** Let the Lie algebra be
quasi-split at all primes and the constants of the tower at most `σ s` (`IsBoundedQuasiSplit`). Let
`τ s` bound the degree and height of `y` and the denominator of the Killing projection onto the
centraliser of `[mt, mt]`. Then the projection onto `Z(mt)` has a denominator at most
`τ (s + 10 ^ 13)`. The offset is not sharp; `3 · 10 ^ 12` of it pays for regular Frobenius elements
at small primes (`exists_forall_isRegularIn`). -/
theorem den_stabilizer_le (hy : T.DegreeHeightLE k y (τ s))
    (den : D.den (D.derivedMumfordTateAlgebra y).centralizer ≤ τ s) :
    D.den (D.stabilizer y) ≤ τ (s + 10 ^ 13) := by
  -- At each place the stabiliser is the centraliser in `Z = Z(U)` of a grading, so the denominator
  -- of its projection divides `N ^ (4 d) * den Z`. Here `d = 8 ^ n` bounds the degrees, and `N`
  -- clears the primes up to `2 d`, the Killing discriminant and a small denominator `q` that
  -- regular elements have at all places.
  set Z := (D.derivedMumfordTateAlgebra y).centralizer
  have hZ : D.IsNormalisedSubalgebra Z y :=
    (isNormalisedSubalgebra_derivedMumfordTateAlgebra hy.mem).centralizer
  obtain ⟨q, ⟨q_pos, q_le⟩, regular⟩ := exists_forall_isRegularIn hT hy
  let d := 8 ^ n
  let N := (2 * d).factorial * (D.killing ℤ).det.natAbs * q
  have pos : 0 < N := by positivity [D.isKilling.det_ne_zero]
  -- This multiple is a power, with a bounded exponent, of a product of small numbers.
  have small : N ^ (4 * d) * D.den Z ≤ τ (s + 10 ^ 13) := by
    norm_num only [N, d] at q_le ⊢
    small [hT.sizeLE_dim.dim_le, hT.dimAbsorbs_two_pow, hT.discrLE.natAbs_det_le]
  refine (Nat.le_of_dvd (mul_pos (pow_pos pos _) (D.proj Z).den_pos) ?_).trans small
  refine D.den_dvd_of_locally_integral fun l _ ↦ Nonempty.elim inferInstance fun v ↦ ⟨v, ?_⟩
  -- At the place `v` take a regular `X`, and a grading `h` with `ℂ[ad h] = ℂ[ad X]`.
  obtain ⟨X, regular, integral⟩ := regular l v
  obtain ⟨h, graded : D.IsBoundedGrading d h, adjoin_eq, ker_eq : D.kerAd h = D.kerAd X⟩ :=
    D.isKilling.exists_isBoundedGrading regular.isSemisimple
  have polynomial : D.ad ℂ h ∈ Algebra.adjoin ℂ {D.ad ℂ X} := adjoin_eq.le (by simp)
  have normal : h ∈ Z.complexSpan.normalizer :=
    mulVec_mem_of_mem_adjoin_singleton polynomial (galoisLieAlgebraAt_le_normalizer hZ regular.mem)
  -- As `q h` is integral and `d` exceeds `n`, the passage from `Z` to the centraliser of `h`
  -- costs the factor `N ^ (4 d)`.
  have h_le : v.abs.supNorm h ≤ (v.abs q)⁻¹ := integral h (graded.mem_cocharacters polynomial)
  have good : D.HasGoodReductionUpTo v.abs d (v.abs N)⁻¹ :=
    .of_factorial_mul_det_killing_dvd (Nat.lt_pow_self (by norm_num)) pos (dvd_mul_right ..)
  have product : v.abs.matrixNorm (D.proj (Z.complexSpan ⊓ D.kerAd h)) ≤
      (v.abs N)⁻¹ ^ (4 * d) * v.abs.matrixNorm (D.proj Z.complexSpan) :=
    good.matrixNorm_proj_inf_kerAd_le (h_le.trans (v.inv_abs_le_of_dvd (dvd_mul_left ..) pos))
      graded (D.nondegenerateOn_piBaseChange hZ.nondegenerateOn_killing ℂ) normal
  grw [regular.complexSpan_stabilizer hT.toIsSmall hy.1, ← ker_eq, product,
    D.matrixNorm_proj_le Z v]
  simp [field, div_self_le_one]

end IsBoundedQuasiSplit

end CongruenceTower

end HermitianDatum

