import New.Period.Translates.FewLattices.DegreeDivisibility

/-!
# Simple ideals of the derived Galois algebra have disjoint supports

The Mumford–Tate conjecture predicts that the *derived Galois algebra* `𝔰` of a point `y`, the
semisimple part of the Lie algebra of its `l`-adic Galois image, is all of `𝔲 = [mt, mt]_ℂ`. This
file proves a weak substitute, from which `Envelope.Existence` builds the algebra that replaces
`[mt, mt]` in the period bound. Here `𝔤` is quasi-split at all primes (`CongruenceTower.IsSmall`)
and `y` is defined over a number field. A place `v` over `l` puts `𝔰` into `𝔲`
(`derivedGaloisLieAlgebra`); the other notation is that of `Denominator.CrudeDenominator`.
The *support* of an ideal of `𝔰` is the set of the simple ideals of `𝔲` with which it does not
commute.

Main result (`CongruenceTower.le_centralizer_or_of_isIdeal_derivedGaloisLie`): of two complementary
ideals `P`, `P'` of `𝔰`, one commutes with a given simple ideal `𝔢` of `𝔲`. This excludes, for
instance, `𝔰 = 𝔰𝔩₂ ⊕ 𝔰𝔩₂` in a simple `𝔲`. Idea: for a suitable prime `p`, one rational torus gives
at each place off `p` the torus of Frobenius at `p` (`exists_isAdapted`). At `v` it is the sum of a
part that commutes with `P` and a part that commutes with `P'`. If both ideals act on `𝔢`, there is
a place `r` off `p` at which both parts commute with `𝔢` (`FewLattices.DegreeDivisibility`), so the
whole torus does. But at `r` a grading in the torus has a nonzero degree on `𝔢`
(`IsAdapted.exists_mem_degreePart`), as by a theorem of Tate type only zero in `𝔲` commutes with the
derived Galois algebra at `r`.
-/

open Matrix Submodule

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ : GrowthScale} {s : ℕ}
  {k : IntermediateField ℚ ℂ} {y : Fin n → ℝ} {l : ℕ} [Fact l.Prime] {v : PadicPlace l}
  (hT : T.IsSmall σ s) (hy : T.IsDefinedOver k y)
include hT hy

local notation "𝔲" => complexSpan (derivedMumfordTateAlgebra D y)
local notation "𝔰" => derivedGaloisLieAlgebra T v y

variable (v) in
/-- **The torus of Frobenius is adapted to `[mt, mt]`**, the derived Mumford–Tate algebra of `y`.
Let `y` be defined over a number field, on a bounded quasi-split tower (`CongruenceTower.IsSmall`).
There are a prime `p ≠ l` and a *lift* `L`: a point isogenous to `y` modulo `p` and fixed by a
rational torus, like the canonical lift of an ordinary elliptic curve (`ToralLift`). Off `p` the
isogeny `L.w` takes the torus into the normaliser of `𝔲 = [mt, mt]_ℂ`, through a regular element of
the Galois Lie algebra (`IsAdapted`). At `v` the image consists of the `z` such that `ad z` is a
polynomial in `ad X`, for one such element `X`. -/
theorem exists_isAdapted : ∃ L : T.ToralLift y, l ≠ L.p ∧
    L.IsAdapted (D.derivedMumfordTateAlgebra y) ∧
    ∃ X, D.IsRegularIn (T.galoisLieAlgebraAt v y) X ∧ L.torusAt v = D.polynomialsIn (D.ad ℂ X) := by
  -- Take the torus of `log u`, for a regular Frobenius element `u`.
  obtain ⟨L₀, u, ⟨⟨v₀, reduces⟩, regular, -⟩, lt⟩ := hT.exists_lt_isRegularFrobenius hy l
  obtain ⟨L, same : L.p = L₀.p, torus⟩ := reduces.exists_torusAt_eq_polynomialsIn
  rw [← same] at regular lt torus
  have envelope := isEnvelope_derivedMumfordTateAlgebra hy.mem
  refine ⟨L, lt.ne,
    { envelope with
      le_normalizer {r} _ w off := ?_
      exists_isRegularIn {r} _ w off := ?_ }, _, regular l v lt.ne, torus l v lt.ne⟩
  all_goals rw [torus r w off]
  · -- Polynomials in `log u` keep what it keeps.
    exact fun _ polynomial ↦ mulVec_mem_of_mem_adjoin_singleton polynomial
      (galoisLieAlgebraAt_le_normalizer envelope.isNormalisedSubalgebra (regular r w off).mem)
  · -- They contain `log u` and commute with what it commutes with.
    exact ⟨T.logAt w u, D.self_mem_polynomialsIn _, regular r w off,
      fun _ polynomial _ hx ↦ D.kerAd_le_of_mem_adjoin polynomial hx.2⟩

/-- **Disjoint supports.** Let `y` be defined over a number field, on a bounded quasi-split tower
(`CongruenceTower.IsSmall`). Let `P` be an ideal of the derived Galois algebra `𝔰` at `v`. A simple
ideal `𝔢` of `𝔲 = [mt, mt]_ℂ` commutes with `P` or with the centraliser of `P` in `𝔰`, the
complementary ideal. So no two simple ideals of `𝔰` act nontrivially on `𝔢`. -/
theorem le_centralizer_or_of_isIdeal_derivedGaloisLie {𝔢 P} (ideal : D.IsSimpleIdeal 𝔲 𝔢)
    (normal : IsIdeal P 𝔰) :
    P ≤ 𝔢.centralizer ∨ 𝔰 ⊓ P.centralizer ≤ 𝔢.centralizer := by
  -- Suppose not. Let `P'` be the other ideal, and `L` a lift whose torus at `v` is that of `X`.
  by_contra! ⟨moves, moves'⟩
  let P' := 𝔰 ⊓ P.centralizer
  have h𝔰 := isSemisimpleSubalgebra_derivedGaloisLieAlgebra (v := v) hy
  have 𝔰_le : 𝔰 ≤ 𝔲 := derivedGaloisLieAlgebra_le_complexSpan hy.mem
  have hP := h𝔰.of_isIdeal normal
  have normal' : P'.IsIdeal 𝔰 :=
    h𝔰.ad_mem.isIdeal_inf (normal.normalizes.trans normalizer_le_normalizer_centralizer)
  obtain ⟨L, off, adapted, X, regular, torus⟩ := exists_isAdapted v hT hy
  have galois : P.IsIdeal (T.galoisLieAlgebraAt v y) :=
    h𝔰.isIdeal_trans normal isIdeal_derivedGaloisLieAlgebra
  have keeps : X ∈ P.normalizer := galois.normalizes regular.mem
  -- The part in `P` of a polynomial `t` in `X` commutes with `X`, so is such a polynomial, as
  -- `X` is regular. It commutes with `P'`, and the rest of `t` with `P`.
  have split : L.torusAt v ≤ L.torusAt v ⊓ P.centralizer ⊔ L.torusAt v ⊓ P'.centralizer := by
    rw [torus]
    intro t ht
    have part : D.proj P *ᵥ t ∈ P ⊓ D.kerAd X := D.proj_mem_inf_kerAd keeps
      (D.mem_kerAd_comm.1 (D.kerAd_le_of_mem_adjoin ht (lie_self X)))
    have toral : D.proj P *ᵥ t ∈ D.polynomialsIn (D.ad ℂ X) :=
      regular.ad_mem_adjoin ⟨galois.le part.1, part.2⟩
    have rest : t - D.proj P *ᵥ t ∈ P.centralizer :=
      hP.sub_proj_mem_centralizer (mulVec_mem_of_mem_adjoin_singleton ht keeps)
    exact mem_sup.2 ⟨_, ⟨sub_mem ht toral, rest⟩, _,
      ⟨toral, le_transporter_comm.1 inf_le_right part.1⟩, sub_add_cancel ..⟩
  -- Pull this back along the isogeny.
  have sum : L.𝔷.complexSpan ≤ L.centralizerAt v P ⊔ L.centralizerAt v P' := by
    rwa [map_inf_eq_map_inf_comap, map_inf_eq_map_inf_comap, ← Submodule.map_sup,
      map_le_map_iff_of_injective (mulVec_injective_of_isUnit (Units.isUnit _))] at split
  -- So at some place `r` off `p` the whole torus commutes with `𝔢`.
  have kills {Q} (hQ : IsIdeal Q 𝔰) (moved : ¬ Q ≤ 𝔢.centralizer) :
      ∀ᶠ r in σ.smallSplitFilter, L.centralizerAt v Q ≤ L.centralizerAt r.v 𝔢 :=
    adapted.eventually_centralizerAt_le hT hy ideal off hQ.normalizes moved (hQ.le.trans 𝔰_le)
  obtain ⟨r, off', le, le'⟩ := ((σ.eventually_ne_smallSplitFilter L.p).and <|
    (kills normal moves).and (kills normal' moves')).exists
  have all : L.torusAt r.v ≤ 𝔢.centralizer :=
    map_le_iff_le_comap.2 (sum.trans ((sup_le le le').trans inf_le_right))
  -- But some `h` in the torus has a degree `j ≠ 0` on `𝔢`, by Tate.
  obtain ⟨h, ⟨toral, -⟩, j, ne, x, ⟨hx, degree⟩, outside⟩ := adapted.exists_mem_degreePart hT hy
    off' ideal ((derivedGaloisLieAlgebra_le_complexSpan hy.mem).trans ideal.normalizes)
    ideal.not_le_centralizer ideal.le
  have zero : x = 0 := D.eq_zero_of_mem_degrees degree (D.mem_degreePart_zero.2 (all toral x hx))
  simp [zero] at outside

/-- Let `a` lie in an ideal `P` of the derived Galois algebra `𝔰` at `v`, and let it generate
(`adLieSpan`) the ideal `B` of `𝔲 = [mt, mt]_ℂ`. The centraliser of `P` in `𝔰`, the complementary
ideal, commutes with `B`. -/
theorem inf_centralizer_adLieSpan_le {P a} (hP : IsIdeal P 𝔰) (ha : a ∈ P) :
    𝔰 ⊓ P.centralizer ≤ (adLieSpan 𝔲 (ℂ ∙ a)).centralizer := by
  -- It suffices to commute with each simple ideal `𝔢` of `B`, which is one of `𝔲`.
  set B := adLieSpan 𝔲 (ℂ ∙ a)
  have h𝔲 := isSemisimpleSubalgebra_complexSpan_derivedMumfordTateAlgebra hy.mem
  have generated : B.IsIdeal 𝔲 :=
    h𝔲.ad_mem.isIdeal_adLieSpan (derivedGaloisLieAlgebra_le_complexSpan hy.mem (hP.le ha))
  have hB := h𝔲.of_isIdeal generated
  refine le_transporter_comm.1 (hB.le_of_forall_isSimpleIdeal fun 𝔢 h𝔢 ↦ le_transporter_comm.1 ?_)
  have ideal : D.IsSimpleIdeal 𝔲 𝔢 := h𝔢.trans hB generated
  -- Else `𝔢` commutes with `P`, so with `a` and with `B`, so with itself.
  refine (le_centralizer_or_of_isIdeal_derivedGaloisLie hT hy ideal hP).resolve_left fun kills ↦
    ideal.not_le_centralizer ?_
  calc 𝔢 ≤ B.centralizer := le_centralizer_adLieSpan ideal.normalizes (kills ha)
    _ ≤ 𝔢.centralizer := centralizer_antitone h𝔢.le

end HermitianDatum.CongruenceTower
