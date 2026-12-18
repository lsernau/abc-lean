import New.Period.Denominator.SmallEnvelope.SmallHull
import New.Period.Denominator.SmallEnvelope.Stabilizer
import New.Period.Denominator.Envelope.OrbitNearParabolic

/-!
# The envelope and the centraliser of `mt` are small

The period bound needs an algebra of small denominator in which the Galois image determines a
maximal torus. For `U = [mt, mt]` the denominator is not yet known to be small, so this file
provides a substitute, an *envelope* `M`. A *hull* is a rational semisimple `E ⊇ U` that has the
centraliser of `U` and normalises those of the Hodge ideals (`IsHull`). It is an envelope if no
inner automorphism of `E_ℂ` but `1` fixes `U` pointwise (`IsEnvelope`). For two isogenous elliptic
curves without complex multiplication, `U` is the graph of the isogeny in the envelope
`𝔤 = 𝔰𝔩₂ ⊕ 𝔰𝔩₂`; the hull `𝔰𝔭(2 a + 2 b) ⊇ 𝔰𝔭(2 a) × 𝔰𝔭(2 b)` is no envelope.
The *denominator* is that of the
Killing projection, `τ s` bounds the degree and height of `y`, *small* means at most `τ (s + c)` for
a numeral `c`, and `Z(mt) = D.stabilizer y` is the centraliser of `mt`
(`Denominator.CrudeDenominator`).

Main result (`HasCrudeDenominator.exists_hasSmallEnvelope`): under the standing assumptions
`HasCrudeDenominator`, `y` has an envelope `M` of small denominator, and `mt` lies in a space
`V = M + Z(V)` that is spanned by small integer vectors. It is the sum of `M` and a small maximal
torus in the centraliser of `mt`, and it replaces `mt` in the folder `Torus`.
The small hull `E` of `SmallHull` contains an envelope of the same rank (`Envelope.Existence`), so
the two share a Cartan subalgebra. A pole of the projection onto `M` would give a grading in it that
lies outside `M`; so at each prime this projection is nearly as integral as that onto `E`
(`IsRegularIn.exists_orbitNearParabolic`). The centraliser of `mt` is small with that of `E`, by
`Stabilizer` (`HasCrudeDenominator.den_stabilizer_le_size`).
-/

open Matrix Submodule

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale} {s : ℕ}
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ}

namespace CongruenceTower

variable (T y σ τ s k) in
/-- The point `y` satisfies the standing assumptions `HasCrudeDenominator`; among them, it lies in a
Siegel set and has degree and height at most `τ s`, and `U = [mt, mt]` has a denominator at most
`2 ^ τ s`.
Besides, `M` is an *envelope*: a hull of `U` (`IsHull`) such that no inner
automorphism of `M_ℂ` but `1` fixes `U` pointwise (`IsEnvelope`). `V` contains `mt` and serves in
its place. It is the sum of `M` and its own centraliser `Z(V)`, so a reductive algebra with derived
algebra `M` and centre `Z(V)`. The number `τ s` bounds the denominator of `M` and the entries of
integer vectors that span `V`. At a special point, where `mt` is commutative, `M` is zero and `V`
is its own centraliser, so commutative. -/
structure HasSmallEnvelope (M V : Submodule ℚ (Fin n → ℚ)) : Prop
    extends T.HasCrudeDenominator y σ τ s k, D.IsEnvelope y M where
  /-- The projection onto the envelope has a denominator at most `τ s`. -/
  den_envelope_le : D.den M ≤ τ s
  mumfordTateAlgebra_le : D.mumfordTateAlgebra y ≤ V
  /-- `V` is the sum of the envelope and of the rational vectors that commute with `V`. -/
  sup_centralizer : M ⊔ V.centralizer = V
  /-- The sum `V` is spanned by integer vectors with entries at most `τ s`. -/
  spanSizeLE_sup : V.SpanSizeLE (τ s)

section

variable (hT : T.IsBoundedQuasiSplit σ τ s) (hy : T.DegreeHeightLE k y (τ s))
include hT hy

/-- **A small hull gives a small envelope.** Let `𝔤` be quasi-split at all primes and let `σ s`
bound the constants of the tower (`hT`). Let `E ⊇ [mt, mt]` be a hull of `y` (`IsHull`, a semisimple
algebra that has the centraliser of `[mt, mt]` and normalises those of the Hodge ideals).
If `τ s` bounds the degree and height of `y` and the
entries of integer vectors that span `E`, then some envelope (`IsEnvelope`) has a projection of
denominator at most `τ (s + 10 ^ 13)`. The offset is not sharp. -/
theorem _root_.HermitianDatum.IsHull.exists_isEnvelope_den_le {E} (hE : D.IsHull y E)
    (small : E.SpanSizeLE (τ s)) : ∃ M, D.IsEnvelope y M ∧ D.den M ≤ τ (s + 10 ^ 13) := by
  -- The denominator of `E` is small. Take the envelope `M ≤ E` of full rank. Up to a constant its
  -- denominator divides a power of `q * den E`, where `q` is a small denominator for the tori
  -- of regular elements.
  have den : D.den E ≤ τ (s + 11) := D.den_le_of_spanSizeLE hT.sizeLE_dim (small.mono (by small))
  obtain ⟨M, le, envelope, full⟩ := hE.exists_isEnvelope hT.toIsSmall hy.toIsDefinedOver
  obtain ⟨q, ⟨pos, q_le : q ≤ τ (s + 3 * 10 ^ 12)⟩, regular⟩ := exists_forall_isRegularIn hT hy
  let N := (σ (s + 500)).factorial * q * D.den E
  have N_pos : 0 < N := by positivity [(D.proj E).den_pos]
  have dvd : D.den M ∣ N ^ σ (s + 450) := D.den_dvd_of_locally_integral fun l _ ↦ by
    -- Suppose that `N ^ σ (s + 450)` times the projection onto `M` has a pole at a place `v`.
    obtain ⟨v⟩ : Nonempty (PadicPlace l) := inferInstance
    refine ⟨v, le_of_not_gt fun pole ↦ ?_⟩
    -- Take a regular `X` for whose torus `q` is a denominator. As `M` has full rank, it holds
    -- `Z_E(X)`; but the pole gives a vector of `Z_E(X)` outside `M`.
    obtain ⟨X, hX : D.IsRegularIn (T.galoisLieAlgebraAt v y) X, clears⟩ := regular l v
    have torus_le : E.complexSpan ⊓ D.kerAd X ≤ M.complexSpan := full hX
    obtain ⟨h, mem : h ∈ E.complexSpan ⊓ D.kerAd X, not_mem : h ∉ M.complexSpan, -⟩ :=
      hX.exists_orbitNearParabolic clears hT.toIsSmall hy.1 hE envelope.toIsHull le dvd_rfl pole
    exact not_mem (torus_le mem)
  refine ⟨M, envelope, ?_⟩
  calc D.den M ≤ N ^ σ (s + 450) := Nat.le_of_dvd (by positivity) dvd
    _ ≤ τ (s + 10 ^ 13) := by
      -- The factors `q` and `den E` are small; the factorial and the exponent are constants.
      norm_num only [N] at q_le ⊢
      small [hT.dimAbsorbs_two_pow, hT.size_le_dim (s + 450), hT.size_le_dim (s + 500)]

end

/-- **The centraliser of `mt` is small.** Let `y` satisfy the standing assumptions
`HasCrudeDenominator`; among them, `τ s` bounds the degree and height of `y`, and `2 ^ τ s` the
denominators of `[mt, mt]` and of `Z(mt)`. Then the projection onto `Z(mt) = D.stabilizer y` has a
denominator at most `τ (s + 12 * 10 ^ 13)`; the offset is not sharp. -/
theorem HasCrudeDenominator.den_stabilizer_le_size (h : T.HasCrudeDenominator y σ τ s k) :
    D.den (D.stabilizer y) ≤ τ (s + 12 * 10 ^ 13) := by
  -- The centraliser of a small hull `E` is small, and it is that of `[mt, mt]`.
  obtain ⟨E, hE, hull_small⟩ := h.exists_isHull_spanSizeLE
  obtain ⟨t, level⟩ : ∃ t, s + 10 ^ 14 = t := exists_eq'
  rw [level] at hull_small
  have den_centralizer : D.den E.centralizer ≤ τ (t + 19) :=
    h.isBoundedQuasiSplit.sizeIn.den_centralizer_le hull_small
  rw [← hE.centralizer_eq] at den_centralizer
  obtain ⟨hT, hy, -⟩ := h.mono (t := t + 19) (by omega)
  exact (hT.den_stabilizer_le hy den_centralizer).trans (τ.mono (by omega))

/-- **A small envelope exists.** Let `y` be defined over the number field `k`, lie in the Siegel set
with the constant `τ s` and have degree and height at most `τ s`, and let the projection onto
`[mt, mt]` have a denominator at most `2 ^ τ s`; these are the main
conditions of the hypothesis `HasCrudeDenominator`. Put `t = s + 2 * 10 ^ 14`; the offset is not
sharp. Then some envelope `M`, a semisimple algebra over `[mt, mt]` in which no inner automorphism
but `1` fixes `[mt, mt]` (`IsEnvelope`), has a projection of denominator at most `τ t`. Some
`V ⊇ mt` with `V = M + Z(V)` is spanned by integer vectors with entries at most `τ t`. -/
theorem HasCrudeDenominator.exists_hasSmallEnvelope (h : T.HasCrudeDenominator y σ τ s k) :
    ∃ M V, T.HasSmallEnvelope σ τ (s + 2 * 10 ^ 14) k y M V := by
  -- A small hull `E` holds a small envelope `M`. It and `Z(mt)` have small bases.
  have hT := h.isBoundedQuasiSplit
  obtain ⟨E, hE, hull_small⟩ := h.exists_isHull_spanSizeLE
  obtain ⟨M, envelope, den_envelope : D.den M ≤ τ (s + 10 ^ 14 + 10 ^ 13)⟩ :=
    hE.exists_isEnvelope_den_le (hT.mono le_self_add) (h.mono le_self_add).degreeHeightLE hull_small
  have envelope_small : M.SpanSizeLE (τ (s + 10 ^ 14 + 10 ^ 13 + 30)) :=
    hT.spanSizeLE_of_den_le h.mem_siegelSet_one envelope.isNormalisedSubalgebra den_envelope
  have hS : D.IsNormalisedSubalgebra (D.stabilizer y) y :=
    (isNormalisedSubalgebra_mumfordTateAlgebra hE.mem).centralizer
  have stabilizer_small : (D.stabilizer y).SpanSizeLE (τ (s + 12 * 10 ^ 13 + 30)) :=
    hT.spanSizeLE_of_den_le h.mem_siegelSet_one hS h.den_stabilizer_le_size
  -- Let `𝔨` be a small maximal torus in `Z(mt)`, and `V = M + 𝔨`.
  obtain ⟨_, -, -, 𝔨, -, cartan : D.IsCartanIn (D.stabilizer y) 𝔨, cartan_small⟩ :=
    hS.exists_isTorusAt hT.sizeIn stabilizer_small
  -- The centre of `mt` commutes with `𝔨`, so lies in it. Hence `mt ≤ [mt, mt] + 𝔨 ≤ V`.
  have centre_le : D.stabilizer y ⊓ D.mumfordTateAlgebra y ≤ 𝔨 :=
    (inf_le_inf_left _ (le_transporter_comm.1 cartan.le)).trans cartan.inf_centralizer.le
  have mt_le := calc D.mumfordTateAlgebra y
    _ = D.derivedMumfordTateAlgebra y ⊔ D.stabilizer y ⊓ D.mumfordTateAlgebra y := by
      rw [← sup_inf_assoc_of_le _ derivedMumfordTateAlgebra_le,
        inf_of_le_right (mumfordTateAlgebra_le_sup hE.mem)]
    _ ≤ M ⊔ 𝔨 := sup_le_sup envelope.le centre_le
  -- The centre of `V` is `𝔨`.
  have centre : (M ⊔ 𝔨).centralizer = 𝔨 := by
    apply le_antisymm
    · -- What commutes with `V` lies in `Z(mt) ∩ Z(𝔨) = 𝔨`.
      exact (le_inf (centralizer_antitone mt_le) (centralizer_antitone le_sup_right)).trans
        cartan.inf_centralizer.le
    · -- The torus `𝔨` commutes with `mt`, hence with `M`, and with itself.
      rw [centralizer_sup]
      exact le_inf (cartan.le.trans envelope.stabilizer_le) cartan.le_centralizer
  exact ⟨M, M ⊔ 𝔨, {
    toHasCrudeDenominator := h.mono le_self_add
    toIsEnvelope := envelope
    den_envelope_le := τ.le_size_of_level_le den_envelope (by omega)
    mumfordTateAlgebra_le := mt_le
    sup_centralizer := by rw [centre]
    spanSizeLE_sup := (envelope_small.mono (mod_cast τ.mono (by omega))).sup
      (cartan_small.mono (mod_cast τ.mono (by omega))) }⟩

end CongruenceTower

end HermitianDatum
